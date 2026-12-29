import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P16K3_Norm_cx_Budget
import CritFPTAS.CA1V2_P16K3_Norm_cx_Tilt

/-!
# Predictable load including the tilt on the full footprint

Adapt the PredSqDist, PredSqSlot and PredSq estimates to the local
Terminal series. The only two scalar tests are the forecast and
predictable caps. The latter uses the price at radius one.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.NormCX.Predictable

open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D4 P21 P12 P16
open altAgy altAgy.W2

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {d m : ℕ}

private def timeDist (a b : ℕ) : ℕ := max (a - b) (b - a)

/-- Weight from a terminal mark to a site in its time support. -/
def kernel (x : Instc d) (r : ℝ) (i : Site' x) (j : Fin x.t) : ℝ :=
  Sum.elim (fun k : Fin (x.t + 1) => Real.exp (-r * (timeDist k.val j.val : ℝ)))
    (fun _ => 0) i

lemma kernel_nn (x : Instc d) (r : ℝ) (i : Site' x) (j : Fin x.t) :
    0 ≤ kernel x r i j := by
  cases i with
  | inl k => exact (Real.exp_pos _).le
  | inr a => exact le_rfl

private lemma time_ray (N a : ℕ) {r : ℝ} (hr : 0 < r) (S : Finset (Fin N))
    (hinj : Set.InjOn (fun j : Fin N => timeDist a j.val) S) :
    ∑ j ∈ S, Real.exp (-r * (timeDist a j.val : ℝ)) ≤ (1 - Real.exp (-r))⁻¹ := by
  let D := S.image (fun j => timeDist a j.val)
  have hq := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr)
  calc
    _ = ∑ k ∈ D, Real.exp (-r) ^ k := by
      rw [show D = S.image (fun j => timeDist a j.val) from rfl, sum_image hinj]
      refine sum_congr rfl fun j _ => ?_
      rw [← Real.exp_nat_mul, mul_comm]
    _ ≤ ∑ k ∈ range (D.sup id + 1), Real.exp (-r) ^ k :=
      sum_le_sum_of_subset_of_nonneg
        (fun k hk => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hk)))
        (fun _ _ _ => pow_nonneg (Real.exp_pos _).le _)
    _ ≤ _ := geom_sum_le_inv (Real.exp_pos _).le hq _

private lemma time_sum (N a : ℕ) {r : ℝ} (hr : 0 < r) :
    ∑ j : Fin N, Real.exp (-r * (timeDist a j.val : ℝ)) ≤
      2 * (1 - Real.exp (-r))⁻¹ := by
  rw [← sum_filter_add_sum_filter_not univ (fun j : Fin N => j.val ≤ a), two_mul]
  refine add_le_add (time_ray N a hr _ ?_) (time_ray N a hr _ ?_)
  all_goals
    intro j hj k hk he
    have hj' := (mem_filter.mp hj).2
    have hk' := (mem_filter.mp hk).2
    apply Fin.ext
    dsimp only [timeDist] at he
    omega

/-- Both sides of the time kernel have the same summable envelope. -/
theorem kernel_sq (x : Instc d) {r : ℝ} (hr : 0 < r) (W : Fin x.t → ℝ)
    (hW : ∀ j, 0 ≤ W j) :
    ∑ i : Site' x, (∑ j, kernel x r i j * W j) ^ 2 ≤
      (2 * (1 - Real.exp (-r))⁻¹) ^ 2 * ∑ j, W j ^ 2 := by
  have ha : 0 ≤ 2 * (1 - Real.exp (-r))⁻¹ := mul_nonneg zero_le_two
    (inv_nonneg.mpr (sub_nonneg.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr)).le))
  rw [sq (2 * (1 - Real.exp (-r))⁻¹)]
  refine schur_sq_sum_le (kernel x r) W ha ha (kernel_nn x r) hW ?_ ?_
  · intro i
    cases i with
    | inl k => exact time_sum x.t k.val hr
    | inr a => simpa only [kernel, Sum.elim_inr, sum_const_zero] using ha
  · intro j
    rw [Fintype.sum_sum_type]
    have hsym (k : Fin (x.t + 1)) : timeDist k.val j.val = timeDist j.val k.val :=
      max_comm _ _
    simpa only [kernel, Sum.elim_inl, Sum.elim_inr, sum_const_zero, add_zero, hsym]
      using time_sum (x.t + 1) j.val hr

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)

/-- The singleton footprint can only use the anchor and the padded time interval. -/
private lemma fore_mem (p : Par) (x : Instc d) (hr : 1 ≤ p.R) (w : Word d x.t)
    {idx : P21.Path.Index d x.t} (hidx : idx ∈ P21.Path.indices (plan hd Q ε h) p x ∅)
    {I : Part d x.t} (hsp : [I] ∈ split (plan hd Q ε h) p x (P21.Path.replayAt (plan hd Q ε h) p x ∅ idx))
    (hdec : [I] ∈ D4.decorate (plan hd Q ε h) p x w [I.hist])
    (hof : isOptForePart (plan hd Q ε h) p x I)
    (i : Site' x) (hi : i ∈ footprint' (plan hd Q ε h) x [I]) :
    ∃ k : Fin (x.t + 1), i = Sum.inl k ∧
      (k.val = min x.t I.recd.base.term.s ∨ k.val ∈ I.recd.base.pad (plan hd Q ε h).block.toV1) := by
  let L := plan hd Q ε h
  obtain ⟨_, _, _, j, front, qb, _, _, _, _, _, _, _, _, _, _, hfa, hqb, heq⟩ :=
    optFore_part_structure hd L p x hr (two_le_plan_g hd Q ε h) w hidx hsp hdec hof
  have hm : matDarts x [I] = ∅ := by
    unfold matDarts P7.Matrix.darts P7.matrixRows P7.ordered
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map,
      Function.comp_def, List.toFinset_eq_empty_iff, List.filterMap_eq_nil_iff]
    intro r hr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    simp [isOptForeRow_no_mat (hof.2 q hq)]
  have hnil : ∀ r ∈ I.recd.base.rows, r.alt = none ∧ r.tgt = none := by
    have hrows : I.recd.base.rows = front.map Prod.fst ++ [qb.1] := by
      rw [heq, emit_nil_recd]; simp [D4.project]
    rw [hrows]
    intro r hr'
    rcases List.mem_append.mp hr' with hf | hb
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hf
      obtain ⟨_, _, _, rfl⟩ := forall2_mem_left'' hfa hq
      exact ⟨rfl, rfl⟩
    · rcases List.mem_singleton.mp hb with rfl
      rcases hqb with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact ⟨rfl, rfl⟩
  have hw : I.recd.base.wins = ∅ := by
    unfold IRec.wins
    generalize I.recd.base.rows = rows at hnil ⊢
    induction rows with
    | nil => rfl
    | cons r rs ih =>
      rw [List.map_cons, List.foldr_cons, ih (fun q hq => hnil q (List.mem_cons_of_mem _ hq)),
        union_empty, RowD.suppWin, (hnil r List.mem_cons_self).1]
  have ht : I.recd.base.tgts = ∅ := by
    unfold IRec.tgts
    rw [List.toFinset_eq_empty_iff, List.filterMap_eq_nil_iff]
    exact fun r hr' => (hnil r hr').2
  rw [footprint'_eq_union, hm, image_empty, union_empty] at hi
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hi
  refine ⟨k, rfl, ?_⟩
  simp only [Fibre.footprint, List.map_singleton, List.foldr_cons, List.foldr_nil,
    union_empty, Fibre.sites, mem_insert] at hk
  rcases hk with hk | hk
  · exact Or.inl (congrArg Fin.val hk)
  · exact Or.inr (by
      simpa only [IRec.supp, hw, ht, union_empty] using (mem_filter.mp hk).2)

/-- The terminal anchor is within one terminal word of the mark. The distance
from the rest of the footprint is bounded by the size of its padded interval. -/
private lemma time_bound (p : Par) (x : Instc d) (hr : 1 ≤ p.R)
    {idx : P21.Path.Index d x.t} {I : Part d x.t} (hF : FreeIso (plan hd Q ε h) p x idx I)
    (j : Fin x.t) (hj : I.recd.base.tmark = j.val)
    (k : Fin (x.t + 1)) (hk : k.val = min x.t I.recd.base.term.s ∨
      k.val ∈ I.recd.base.pad (plan hd Q ε h).block.toV1) :
    timeDist k.val j.val ≤ I.recd.base.Gst +
      (D0.span d (D0.small hd ε) + 2 * (plan hd Q ε h).block.g + 4) * I.recd.base.kDeg +
      I.recd.base.lCont + ((plan hd Q ε h).block.g + 1) + 1 := by
  set L₀ := plan hd Q ε h
  have hg : 2 ≤ L₀.block.g := (show 2 ≤ 6 by decide).trans (le_max_left _ _)
  obtain ⟨B, v, ha, _, _, _, _, _, hw, hterm₀, hstr₀, hpiv, hmark, _, _, _, hord⟩ :=
    free_one_part hd hr hg hF
  have hin := (P23.sentinel_valid L₀ p x (n := rounds L₀ p x ∅) hr hg ha).1
  obtain ⟨hm, hreach⟩ := P23.sentinel_reach L₀ p x (n := rounds L₀ p x ∅) ha
  have hP : ∀ i ∈ insert 0 (insert x.t (∅ : Finset ℕ)), i ≤ x.t := by simp
  have hn : L₀.block.g + 2 ≤ L₀.block.c1WL := by
    change L₀.block.g + 2 ≤ 4 * (d + 1) + L₀.block.g; omega
  have hinit := P21.initial_span hm hr (le_trans (by decide : 1 ≤ 2) hg) hP
    (mem_insert_self ..) (mem_insert_of_mem (mem_insert_self ..)) hn
  obtain ⟨he, _, _, _⟩ := P21.split_segment hF.2.1 List.mem_cons_self hF.2.2
  have hsp_all := SC.Words.span_free hinit hg (P21.final_of_reach hinit hg hreach he)
  have hsp_word : ∀ u ∈ B.stretch ++ [v],
      u.e - u.s ≤ (D0.span d (D0.small hd ε) + 2 * L₀.block.g + 4) * u.deg + u.l := by
    intro u hu
    have h1 := hsp_all u (hw.symm ▸ hu)
    have hle : u.s ≤ u.e := hin.lohi _ (SC.Phi.N.lemmaN_mem_words.mp (hw.symm ▸ hu))
    have hc1 : L₀.block.c1WL = D0.span d (D0.small hd ε) := rfl
    change u.e + 1 - u.s ≤ (L₀.block.c1WL + 2 * L₀.block.g + 4) * u.deg + u.l at h1
    rw [hc1] at h1
    omega
  have hpiv_in : ∀ u ∈ B.stretch ++ [v], u.s ≤ P12.pivot u ∧ P12.pivot u ≤ u.e := by
    intro u hu
    have hmem := SC.Phi.N.lemmaN_mem_words.mp (hw.symm ▸ hu)
    have hle : u.s ≤ u.e := hin.lohi _ hmem
    have hpos := (hin.pos u (hw.symm ▸ hu)).2
    unfold WWord.StPos at hpos
    unfold P12.pivot
    cases hst : u.st <;> simp [hst, WSt.cdPiv, hle] at hpos ⊢
    exact hpos
  have hv := hpiv_in v (by simp)
  have hvj : P12.pivot v = j.val := hmark.symm.trans hj
  unfold timeDist
  rcases hk with hk | hk
  · have hvsp := hsp_word v (by simp)
    have hk_eq : I.recd.base.kDeg = (B.stretch.map (·.deg)).sum + v.deg := by
      rw [IRec.kDeg, hstr₀, hterm₀]; simp [Function.comp_def]
    have hl_eq : I.recd.base.lCont = (B.stretch.map (·.l)).sum + v.l := by
      rw [IRec.lCont, hstr₀, hterm₀]; simp [Function.comp_def]
    have hm := Nat.mul_le_mul_left
      (D0.span d (D0.small hd ε) + 2 * L₀.block.g + 4)
      (show v.deg ≤ I.recd.base.kDeg by omega)
    rw [hterm₀] at hk
    change k.val = min x.t v.s at hk
    omega
  · have hf : I.recd.base.first ≤ j.val := by
      cases hBs : B.stretch with
      | nil => rw [IRec.first, hstr₀, hBs, hterm₀]; exact hv.1.trans hvj.le
      | cons w0 ws =>
        rw [IRec.first, hstr₀, hBs]
        change w0.s ≤ j.val
        have hw0 := hpiv_in w0 (by rw [hBs]; simp)
        rw [hBs] at hord
        have hlt : P12.pivot w0 < P12.pivot v := (List.pairwise_cons.mp hord).1 _ (by simp)
        omega
    have hl : j.val ≤ I.recd.base.last := by
      rw [IRec.last, hterm₀]
      exact hvj.symm.le.trans hv.2
    have hcard := free_pad_card_le hd Q ε h p x hr hF
    dsimp only at hcard
    have heq : (I.recd.base.pad L₀.block.toV1).card =
        I.recd.base.last + L₀.block.g - 1 + 1 - (I.recd.base.first - 1) := by
      simp only [IRec.pad, padIv, ell0, Nat.card_Icc]; rfl
    rw [heq] at hcard
    have hmem := mem_Icc.mp hk
    change I.recd.base.first - 1 ≤ k.val ∧ k.val ≤ I.recd.base.last + L₀.block.g - 1 at hmem
    dsimp only [L₀] at hg hcard hmem ⊢
    omega

/-- A distance tilt pays for the time decay at each site of this component. -/
theorem kernel_pay (p : Par) (x : Instc d) (hr : 1 ≤ p.R) (w : Word d x.t)
    {idx : P21.Path.Index d x.t} (hidx : idx ∈ P21.Path.indices (plan hd Q ε h) p x ∅)
    {I : Part d x.t} (hsp : [I] ∈ split (plan hd Q ε h) p x (P21.Path.replayAt (plan hd Q ε h) p x ∅ idx))
    (hdec : [I] ∈ D4.decorate (plan hd Q ε h) p x w [I.hist])
    (hof : isOptForePart (plan hd Q ε h) p x I)
    (j : Fin x.t) (hj : I.recd.base.tmark = j.val)
    (i : Site' x) (hi : i ∈ footprint' (plan hd Q ε h) x [I]) (r : ℝ) (hr0 : 0 ≤ r) :
    1 ≤ kernel x r i j * Real.exp (r * ((I.recd.base.Gst +
      (D0.span d (D0.small hd ε) + 2 * (plan hd Q ε h).block.g + 4) * I.recd.base.kDeg +
      I.recd.base.lCont + ((plan hd Q ε h).block.g + 1) + 1 : ℕ) : ℝ)) := by
  obtain ⟨k, rfl, hk⟩ := fore_mem hd Q ε h p x hr w hidx hsp hdec hof i hi
  have hF := (optFore_part_structure hd (plan hd Q ε h) p x hr (two_le_plan_g hd Q ε h)
    w hidx hsp hdec hof).1
  have hb := time_bound hd Q ε h p x hr hF j hj k hk
  simp only [kernel, Sum.elim_inl, ← Real.exp_add, neg_mul, neg_add_eq_sub]
  exact Real.one_le_exp (sub_nonneg.mpr
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hb) hr0))

end CritFPTAS.CA1V2J.P16.P16K3.NormCX.Predictable
end

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.NormCX.Predictable
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D4 P21 P12 P12.altCodex P16
open altAgy altAgy.W2 altAgyR2
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)

theorem tilted_slot (p : Par) (x : Instc d)
    (hr : 1 ≤ p.R) (ht : (plan hd Q ε h).block.g + 1 < x.t)
    (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    {u : U3} (hu : ∀ i, ‖u i‖ ≤ (plan hd Q ε h).K.ρu)
    {zv : ℂ} (hzv : ‖zv‖ ≤ Real.exp (plan hd Q ε h).K.ν)
    (hTube : D0.tube hd ε h * Terminal.base hd ε h ≤ 1 / 2)
    (j : Fin x.t) (s : Fin d) :
    let L₀ := plan hd Q ε h
    ∑ xI ∈ (emptyPredPlaced hd Q ε h p x w).filter
        (fun xI => xI.2.recd.base.tmark = j.val ∧ xI.2.recd.base.tslot = s),
      Real.exp (2 * D0.small hd ε * (Terminal.pad hd ε xI.2.recd.base : ℝ)) * ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ ≤
      Terminal.series hd ε h * n16ASumConst hd ε h * L₀.K.ρu *
        (altNamed.Wone hd Q ε h p x w η (Fin.rev j) +
          altAgyR2.bStat hd Q ε h p x w η (Fin.rev j)) := by
  classical
  dsimp only
  have hg : 2 ≤ (plan hd Q ε h).block.g := two_le_plan_g hd Q ε h
  have ht1 : 1 ≤ x.t := by omega
  set Sjs := (emptyPredPlaced hd Q ε h p x w).filter
    (fun xI => xI.2.recd.base.tmark = j.val ∧ xI.2.recd.base.tslot = s)
  set R := D4.depth x w j.val s
  -- Every `xI ∈ Sjs` has terminal row term either `.static` or `.n16A r` (`r < R`)
  have hterm_mem : ∀ xI ∈ Sjs,
      xI.2.recd.base.rows.getLast?.map RowD.term = some .static ∨
      ∃ r < R, xI.2.recd.base.rows.getLast?.map RowD.term = some (.n16A r) := by
    intro xI hxI
    obtain ⟨hmem, htm, hts⟩ := mem_filter.mp hxI
    obtain ⟨hiso, hpred, hdec, _, _, _⟩ := mem_filter.mp hmem
    obtain ⟨hidx, hsp⟩ := (P21.Occurrence.isolated_mem (plan hd Q ε h) p x).mp (List.mem_toFinset.mp hiso)
    obtain ⟨_, _, _, j0, front, q_back, _, _, _, _, _, _, _, htm0, _, _, _, hqb, hIeq⟩ :=
      optFore_part_structure hd (plan hd Q ε h) p x hr hg w hidx hsp hdec (isOptForePart_of_isPredPart hpred)
    have hj0 : j0 = j.val := htm0.symm.trans htm
    have hrows_list : xI.2.recd.base.rows = front.map Prod.fst ++ [q_back.1] := by
      rw [hIeq, emit_nil_recd]; simp [D4.project]
    rw [hrows_list, List.getLast?_append_of_ne_nil _ (by simp)]
    simp only [List.getLast?_singleton, Option.map_some]
    rw [hj0, hts] at hqb
    rcases hqb with rfl | ⟨r, hr_lt, rfl⟩ | ⟨r, _, hqe⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨r, hr_lt, rfl⟩
    · exfalso
      have hqb_pred : isPredRow q_back := hpred.2 q_back (by
        rw [hIeq, emit_nil_recd, rows_project_eq']; simp)
      rw [hqe] at hqb_pred
      rcases hqb_pred.2.2 with ⟨_, h1 | ⟨_, h2⟩⟩ | ⟨h3, _⟩
      · cases h1
      · cases h2
      · cases h3
  have hsplit_S :
      ∑ xI ∈ Sjs, Real.exp (2 * D0.small hd ε * (Terminal.pad hd ε xI.2.recd.base : ℝ)) * ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ ≤
      (∑ xI ∈ Sjs.filter (fun xI => xI.2.recd.base.rows.getLast?.map RowD.term = some .static),
          Real.exp (2 * D0.small hd ε * (Terminal.pad hd ε xI.2.recd.base : ℝ)) * ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖) +
      ∑ r ∈ range R,
        ∑ xI ∈ Sjs.filter (fun xI => xI.2.recd.base.rows.getLast?.map RowD.term = some (.n16A r)),
          Real.exp (2 * D0.small hd ε * (Terminal.pad hd ε xI.2.recd.base : ℝ)) * ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ :=
    sum_le_filter_add_range_filter Sjs (fun xI => xI.2.recd.base.rows.getLast?.map RowD.term)
      (some .static) R (fun r => some (.n16A r)) _ (fun _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) hterm_mem
  have hS_hyp (t_back : CTerm) :
      ∀ xI ∈ Sjs.filter (fun xI => xI.2.recd.base.rows.getLast?.map RowD.term = some t_back),
        xI.1 ∈ P21.Path.indices (plan hd Q ε h) p x ∅ ∧
        [xI.2] ∈ split (plan hd Q ε h) p x (P21.Path.replayAt (plan hd Q ε h) p x ∅ xI.1) ∧
        [xI.2] ∈ D4.decorate (plan hd Q ε h) p x w [xI.2.hist] ∧
        isOptForePart (plan hd Q ε h) p x xI.2 ∧
        xI.2.recd.base.tmark = j.val ∧
        xI.2.recd.base.tslot = s ∧
        xI.2.recd.base.rows.getLast?.map RowD.term = some t_back := by
    intro xI hxI
    obtain ⟨hxSjs, htb⟩ := mem_filter.mp hxI
    obtain ⟨hmem, htm, hts⟩ := mem_filter.mp hxSjs
    obtain ⟨hiso, hpred, hdec, _, _, _⟩ := mem_filter.mp hmem
    obtain ⟨hidx, hsp⟩ := (P21.Occurrence.isolated_mem (plan hd Q ε h) p x).mp (List.mem_toFinset.mp hiso)
    exact ⟨hidx, hsp, hdec, isOptForePart_of_isPredPart hpred, htm, hts, htb⟩
  obtain ⟨hstat_dir, hn16A_dir⟩ := foreTerm_dir_le hd Q ε h p x ht1 w hw η j s
  have hst_bd := Terminal.pad_slot_le hd Q ε h p x hr ht w η a hu hzv hTube j s .static
    _ (hS_hyp .static)
  dsimp only at hst_bd
  simp only [foreTermKappa, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at hst_bd
  have hst_bd' :
      ∑ xI ∈ Sjs.filter (fun xI => xI.2.recd.base.rows.getLast?.map RowD.term = some .static),
        Real.exp (2 * D0.small hd ε * (Terminal.pad hd ε xI.2.recd.base : ℝ)) * ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ ≤
      Terminal.series hd ε h * (plan hd Q ε h).K.ρu *
        (altNamed.Wone hd Q ε h p x w η (Fin.rev j) +
          Real.sqrt (altAgyR2.statConst hd ε h) * altAgyR2.bStat hd Q ε h p x w η (Fin.rev j)) :=
    hst_bd.trans (mul_le_mul_of_nonneg_left hstat_dir
      (mul_nonneg (Terminal.series_nn hd ε h) (D0.tube_pos hd ε h).le))
  have hδW : 0 < (D0.stops hd ε h).δW := by
    change 0 < D0.levelRate hd / 16; linarith [D0.levelRate_pos hd]
  have hq_lt : Real.exp (-((D0.stops hd ε h).δW / 2)) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith)
  have h16_each (r : ℕ) :
      ∑ xI ∈ Sjs.filter (fun xI => xI.2.recd.base.rows.getLast?.map RowD.term = some (.n16A r)),
        Real.exp (2 * D0.small hd ε * (Terminal.pad hd ε xI.2.recd.base : ℝ)) * ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ ≤
      Terminal.series hd ε h * (plan hd Q ε h).K.ρu * Real.exp (D0.tube hd ε h) *
        altNamed.Wone hd Q ε h p x w η (Fin.rev j) *
        (Real.exp (-((D0.stops hd ε h).δW / 2))) ^ r := by
    have hbd := Terminal.pad_slot_le hd Q ε h p x hr ht w η a hu hzv hTube j s (.n16A r)
      _ (hS_hyp (.n16A r))
    dsimp only at hbd
    have hmul := hbd.trans (mul_le_mul_of_nonneg_left (hn16A_dir r)
      (mul_nonneg (mul_nonneg (Terminal.series_nn hd ε h) (D0.tube_pos hd ε h).le)
        (Real.exp_pos _).le))
    refine hmul.trans ?_
    have hexp_le : Real.exp (D0.tube hd ε h * (foreTermKappa (.n16A r) : ℝ)) *
        Real.exp (-((D0.stops hd ε h).δW * (r : ℝ))) ≤
        Real.exp (D0.tube hd ε h) * (Real.exp (-((D0.stops hd ε h).δW / 2))) ^ r := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have ht_le := tube_le_deltaW_half hd ε h
      simp only [foreTermKappa, Nat.cast_add, Nat.cast_one]
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      linarith only [mul_le_mul_of_nonneg_right ht_le hr0]
    have hnn := mul_nonneg (mul_nonneg (Terminal.series_nn hd ε h) (D0.tube_pos hd ε h).le)
      (altNamed.Wone_nonneg hd Q ε h p x w η (Fin.rev j))
    calc Terminal.series hd ε h * (plan hd Q ε h).K.ρu * Real.exp (D0.tube hd ε h * (foreTermKappa (.n16A r) : ℝ)) *
            (Real.exp (-((D0.stops hd ε h).δW * (r : ℝ))) * altNamed.Wone hd Q ε h p x w η (Fin.rev j))
        = (Terminal.series hd ε h * (plan hd Q ε h).K.ρu * altNamed.Wone hd Q ε h p x w η (Fin.rev j)) *
            (Real.exp (D0.tube hd ε h * (foreTermKappa (.n16A r) : ℝ)) *
              Real.exp (-((D0.stops hd ε h).δW * (r : ℝ)))) := by ring
      _ ≤ (Terminal.series hd ε h * (plan hd Q ε h).K.ρu * altNamed.Wone hd Q ε h p x w η (Fin.rev j)) *
            (Real.exp (D0.tube hd ε h) * (Real.exp (-((D0.stops hd ε h).δW / 2))) ^ r) :=
          mul_le_mul_of_nonneg_left hexp_le hnn
      _ = _ := by ring
  have h16_sum :
      ∑ r ∈ range R,
        ∑ xI ∈ Sjs.filter (fun xI => xI.2.recd.base.rows.getLast?.map RowD.term = some (.n16A r)),
          Real.exp (2 * D0.small hd ε * (Terminal.pad hd ε xI.2.recd.base : ℝ)) * ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ ≤
      Terminal.series hd ε h * (plan hd Q ε h).K.ρu *
        (Real.exp (D0.tube hd ε h) * (1 - Real.exp (-((D0.stops hd ε h).δW / 2)))⁻¹) *
        altNamed.Wone hd Q ε h p x w η (Fin.rev j) := by
    refine (sum_le_sum fun r _ => h16_each r).trans ?_
    rw [← Finset.mul_sum]
    have hgeo := geom_sum_le_inv (Real.exp_pos _).le hq_lt R
    have hnn : 0 ≤ Terminal.series hd ε h * (plan hd Q ε h).K.ρu * Real.exp (D0.tube hd ε h) *
        altNamed.Wone hd Q ε h p x w η (Fin.rev j) :=
      mul_nonneg (mul_nonneg (mul_nonneg (Terminal.series_nn hd ε h) (D0.tube_pos hd ε h).le)
        (Real.exp_pos (D0.tube hd ε h)).le) (altNamed.Wone_nonneg hd Q ε h p x w η (Fin.rev j))
    exact (mul_le_mul_of_nonneg_left hgeo hnn).trans (le_of_eq (by ring))
  refine hsplit_S.trans ((add_le_add hst_bd' h16_sum).trans ?_)
  have hW_nn := altNamed.Wone_nonneg hd Q ε h p x w η (Fin.rev j)
  have hB_nn := altAgyR2.bStat_nonneg hd Q ε h p x w η (Fin.rev j)
  have hO_nn := mul_nonneg (Terminal.series_nn hd ε h) (D0.tube_pos hd ε h).le
  have hM1 : 1 + Real.exp (D0.tube hd ε h) * (1 - Real.exp (-((D0.stops hd ε h).δW / 2)))⁻¹ ≤
      n16ASumConst hd ε h := le_max_left _ _
  have hM2 : Real.sqrt (altAgyR2.statConst hd ε h) ≤ n16ASumConst hd ε h := le_max_right _ _
  calc Terminal.series hd ε h * (plan hd Q ε h).K.ρu *
          (altNamed.Wone hd Q ε h p x w η (Fin.rev j) +
            Real.sqrt (altAgyR2.statConst hd ε h) * altAgyR2.bStat hd Q ε h p x w η (Fin.rev j)) +
        Terminal.series hd ε h * (plan hd Q ε h).K.ρu *
          (Real.exp (D0.tube hd ε h) * (1 - Real.exp (-((D0.stops hd ε h).δW / 2)))⁻¹) *
          altNamed.Wone hd Q ε h p x w η (Fin.rev j)
      = Terminal.series hd ε h * (plan hd Q ε h).K.ρu *
          ((1 + Real.exp (D0.tube hd ε h) * (1 - Real.exp (-((D0.stops hd ε h).δW / 2)))⁻¹) *
              altNamed.Wone hd Q ε h p x w η (Fin.rev j) +
            Real.sqrt (altAgyR2.statConst hd ε h) * altAgyR2.bStat hd Q ε h p x w η (Fin.rev j)) := by ring
    _ ≤ Terminal.series hd ε h * (plan hd Q ε h).K.ρu *
          (n16ASumConst hd ε h * altNamed.Wone hd Q ε h p x w η (Fin.rev j) +
            n16ASumConst hd ε h * altAgyR2.bStat hd Q ε h p x w η (Fin.rev j)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hO_nn
        · exact mul_le_mul_of_nonneg_right hM1 hW_nn
        · exact mul_le_mul_of_nonneg_right hM2 hB_nn
    _ = _ := by ring

end CritFPTAS.CA1V2J.P16.P16K3.NormCX.Predictable
end

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.NormCX.Predictable
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D4 P21 P16
open altAgy altAgy.W2 P16K P16K.P3acx
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)
local notation "δ₀" => (δK hd ε h)
local notation "ρ₀" => (D0.tube hd ε h)
local notation "σ₀" => (D0.small hd ε)
local notation "F₀" => (V2CX.sites hd Q ε h p x w)
local notation "S₀" => (V2CX.Markers.sys F₀ (V2CX.occupied hd Q ε h p x w))
local notation "C₀" => (predOptComps hd Q ε h p x w)
local notation "P₀" => (emptyPredPlaced hd Q ε h p x w)
local notation "H₀" => (D6.Sample L₀ p x)
local notation "A₀" => (D7.Cover L₀ p x)

open private blockOfWork blockOfWork_restrictTo transport_part_self cutConnected_singleton from CritFPTAS.CA1V2_P16_alt_agy_OptPolicy

/-- Transport preserves the extended footprint and the complex activity. -/
theorem transfer (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (η : H₀) (a : A₀) (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)
    (F : Finset (Site' x) → ℂ → ℝ) (hF : ∀ A b, 0 ≤ F A b) :
    ∑ γ ∈ C₀, F (F₀ γ) (cutOptW hd Q ε h p x w η a u z v θ γ) ≤
    ∑ xI ∈ P₀, F (footprint' L₀ x [xI.2]) (rawExact hd Q ε h p x w η a u z v θ [xI.2]) := by
  classical
  have hr : 1 ≤ p.R := hx.1
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  let P := permanents x.P w
  obtain ⟨uEmpty⟩ := empty_grouped_unique hd Q ε h p x hx w hw
  -- For each non-wall block `b` cleared from `P`, choose ONE fixed equivalence
  -- `Grouped L₀ p x P [b] ≃ Grouped L₀ p x ∅ [b]` with `Slice.Cut` witness.
  let OkBlock (b : D4.Block d) : Prop :=
    D4.kind b.terminal ≠ .wall ∧ P21.Gap.Fits (L₀).block.g P [] b []
  have hfac : ∀ b : D4.Block d, OkBlock b →
      ∃ e : P21.Slice.Grouped L₀ p x P [b] ≃ P21.Slice.Grouped L₀ p x ∅ [b],
        ∀ gP, P21.Slice.Cut L₀ p x P b gP.val uEmpty.default.val (e gP).val := by
    intro b hb
    obtain ⟨er, hcut⟩ := P21.Gap.factor_fits (L := L₀) (p := p) (x := x) (w := w)
      (U := []) (V := []) (B := b) hd hr hg hb.1 hb.2
    let e0 : P21.Slice.Grouped L₀ p x P ([] ++ []) × P21.Slice.Grouped L₀ p x ∅ [b] ≃
        P21.Slice.Grouped L₀ p x ∅ [b] :=
      ⟨fun pr => pr.2, fun g => (uEmpty.default, g),
        fun ⟨a, g⟩ => Prod.ext (uEmpty.uniq a).symm rfl, fun _ => rfl⟩
    refine ⟨er.trans e0, fun gP => ?_⟩
    have heq1 : (er gP).1 = uEmpty.default := uEmpty.uniq _
    have hcut' := hcut gP
    rw [heq1] at hcut'
    exact hcut'
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun xI => D4.obstacles (L₀).block P xI.2.recd) P₀)
    (fun _ _ _ => hF _ _))
  -- Helper: extract block, `Grouped`, `OkBlock` from `γ ∈ predOptComps`
  have hγ_data : ∀ γ ∈ predOptComps hd Q ε h p x w,
      ∃ (I : Part d x.t) (gP : P21.Slice.Grouped L₀ p x P [blockOfWork I.hist.work]),
        γ.1.1.2 = [I] ∧ gP.val = γ.1.1.1 ∧
        I.hist = D4.restrictTo (L₀).block.g p.R (P21.Path.replayAt L₀ p x P gP.val)
          (blockOfWork I.hist.work) ∧
        OkBlock (blockOfWork I.hist.work) := by
    intro γ hγ
    obtain ⟨_, hlen, hpr⟩ := mem_filter.mp hγ
    obtain ⟨I, hIeq⟩ := List.length_eq_one_iff.mp hlen
    have hpl := (P21.Occurrence.placed_mem L₀ p x w).mp γ.1.2
    rw [hIeq] at hpl
    obtain ⟨⟨hiP, hspP⟩, hcomp⟩ := hpl
    obtain ⟨bs, hbs, hlay⟩ := P21.Occurrence.layout_of_split (P3.perm_bound x w) hiP hspP
    have hbs1 : bs.length = 1 := by
      have := congrArg List.length hlay
      simp only [List.length_map] at this
      exact this.symm
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hbs1
    have hhist : I.hist = D4.restrictTo (L₀).block.g p.R (P21.Path.replayAt L₀ p x P γ.1.1.1) b :=
      (List.cons.inj hlay).1
    have hbw : blockOfWork I.hist.work = b := by
      rw [hhist, blockOfWork_restrictTo]
    have hdec : [I] ∈ D4.decorate L₀ p x w [I.hist] := (hcomp.resolve_left (by simp)).1
    have hval : D4.valid L₀ x w [I] := (hcomp.resolve_left (by simp)).2
    obtain ⟨hf, hl, htk, _, _, _⟩ := P21.Extraction.shape hdec List.mem_cons_self hhist
    have hpredI : isPredPart L₀ p x I := hpr I (hIeq ▸ List.mem_cons_self)
    have hnw : I.recd.base.tkind ≠ .wall := by rw [hpredI.1.1]; decide
    have hnw_b : D4.kind b.terminal ≠ .wall := htk ▸ hnw
    have hobsI := hval.1 I List.mem_cons_self
    have hcl := W2.clear_of_ne_wall hg hf hl hnw hobsI.1 hobsI.2
    refine ⟨I, ⟨γ.1.1.1, hiP, hbw.symm ▸ hbs⟩, hIeq, rfl, hbw.symm ▸ hhist, ?_⟩
    rw [hbw]
    exact ⟨hnw_b, hcl, by simp, by simp⟩
  -- Helper: extract `Grouped`, `OkBlock` from `xI ∈ (emptyPredPlaced w).filter (D4.obstacles ...)`
  have hxI_data : ∀ xI ∈ (emptyPredPlaced hd Q ε h p x w).filter
        (fun xI => D4.obstacles (L₀).block P xI.2.recd),
      ∃ g0 : P21.Slice.Grouped L₀ p x ∅ [blockOfWork xI.2.hist.work],
        g0.val = xI.1 ∧
        xI.2.hist = D4.restrictTo (L₀).block.g p.R (P21.Path.replayAt L₀ p x ∅ g0.val)
          (blockOfWork xI.2.hist.work) ∧
        OkBlock (blockOfWork xI.2.hist.work) := by
    intro xI hxI
    obtain ⟨hmem, hobs⟩ := mem_filter.mp hxI
    obtain ⟨hiso, hpred, hdec, hwf, _, _⟩ := mem_filter.mp hmem
    obtain ⟨hidx, hsp⟩ := (P21.Occurrence.isolated_mem L₀ p x).mp (List.mem_toFinset.mp hiso)
    obtain ⟨bs, hbs, hlay⟩ := P21.Occurrence.layout_of_split
      (fun n hn => by simp at hn) hidx hsp
    have hbs1 : bs.length = 1 := by
      have := congrArg List.length hlay
      simp only [List.length_map] at this
      exact this.symm
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hbs1
    have hhist : xI.2.hist = D4.restrictTo (L₀).block.g p.R (P21.Path.replayAt L₀ p x ∅ xI.1) b :=
      (List.cons.inj hlay).1
    have hbw : blockOfWork xI.2.hist.work = b := by rw [hhist, blockOfWork_restrictTo]
    obtain ⟨hf, hl, htk, _, _, _⟩ := P21.Extraction.shape hdec List.mem_cons_self hhist
    have hnw : xI.2.recd.base.tkind ≠ .wall := by rw [hpred.1.1]; decide
    have hnw_b : D4.kind b.terminal ≠ .wall := htk ▸ hnw
    have hcl := W2.clear_of_ne_wall hg hf hl hnw hwf hobs
    refine ⟨⟨xI.1, hidx, hbw.symm ▸ hbs⟩, rfl, hbw.symm ▸ hhist, ?_⟩
    rw [hbw]
    exact ⟨hnw_b, hcl, by simp, by simp⟩
  -- Define the forward map `Φ` on `γ ∈ predOptComps`
  let Φ : ∀ γ ∈ predOptComps hd Q ε h p x w, P21.Path.Index d x.t × Part d x.t :=
    fun γ hγ =>
      let hd1 := hγ_data γ hγ
      let I := hd1.choose
      let gP := hd1.choose_spec.choose
      let hok := hd1.choose_spec.choose_spec.2.2.2
      let e := (hfac (blockOfWork I.hist.work) hok).choose
      let g0 := e gP
      (g0.val, P21.Transport.part (P21.Path.replayAt L₀ p x ∅ g0.val) I)
  refine Finset.sum_bij Φ ?_ ?_ ?_ ?_
  · -- Maps into `(emptyPredPlaced w).filter (D4.obstacles ...)`
    intro γ hγ
    dsimp only [Φ]
    let I := (hγ_data γ hγ).choose
    let gP := (hγ_data γ hγ).choose_spec.choose
    obtain ⟨hIeq, hgPval, hhist, hok⟩ := (hγ_data γ hγ).choose_spec.choose_spec
    let b := blockOfWork I.hist.work
    let e := (hfac b hok).choose
    have hcut := (hfac b hok).choose_spec gP
    let g0 := e gP
    let aP := P21.Path.replayAt L₀ p x P gP.val
    let u0 := P21.Path.replayAt L₀ p x ∅ g0.val
    obtain ⟨hct, heqH⟩ := W2.histEquiv_of_cut_internal hd Q L₀ p x hr hg w θ hok.1 hok.2
      gP uEmpty.default g0 hcut
    have hpe : altAgy.PartEquiv L₀ p x w I (P21.Transport.part u0 I) :=
      (W2.PartEquiv.of_changeTape hhist hct heqH).toSites
    have hpl := (P21.Occurrence.placed_mem L₀ p x w).mp γ.1.2
    rw [hIeq] at hpl
    have hcomp := hpl.2
    have hdecP : [I] ∈ D4.decorate L₀ p x w [I.hist] := (hcomp.resolve_left (by simp)).1
    have hvalP : D4.valid L₀ x w [I] := (hcomp.resolve_left (by simp)).2
    have hI0_hist : (P21.Transport.part u0 I).hist = D4.restrictTo (L₀).block.g p.R u0 b := by
      change P21.Transport.changeTape u0 I.hist = _; rw [hhist]; exact hct
    have hdec0 : [P21.Transport.part u0 I] ∈ D4.decorate L₀ p x w [(P21.Transport.part u0 I).hist] := by
      have hd0 := P21.Transport.decorate L₀ p x w u0 hdecP
      simpa [P21.Transport.part] using hd0
    have hval0 : D4.valid L₀ x w [P21.Transport.part u0 I] := by
      have hv0 := (P21.Transport.valid L₀ x w u0).mpr hvalP
      simpa using hv0
    have hlay0 : P21.Occurrence.Layout L₀ p u0 [b] [P21.Transport.part u0 I] := by
      unfold P21.Occurrence.Layout; simp [hI0_hist]
    have hsp0 : [P21.Transport.part u0 I] ∈ split L₀ p x u0 :=
      P21.Occurrence.split_of_nonempty (fun n hn => by simp at hn) g0 hlay0 (by simp)
        (mem_biUnion.mpr ⟨w, mem_univ _, List.mem_toFinset.mpr (by simpa using hdec0)⟩)
    have hiso0 : (g0.val, P21.Transport.part u0 I) ∈ P21.Occurrence.isolated L₀ p x :=
      (P21.Occurrence.isolated_mem L₀ p x).mpr ⟨g0.property.1, hsp0⟩
    have hpredI : isPredPart L₀ p x I := (mem_filter.mp hγ).2.2 I (hIeq ▸ List.mem_cons_self)
    have hpred0 : isPredPart L₀ p x (P21.Transport.part u0 I) :=
      (isPredPart_of_partEquiv hpe).mp hpredI
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨List.mem_toFinset.mpr hiso0, hpred0, hdec0,
      (hval0.1 _ List.mem_cons_self).1, hval0.2.1, hval0.2.2⟩,
      (hval0.1 _ List.mem_cons_self).2⟩
  · -- Injective
    intro γ₁ hγ₁ γ₂ hγ₂ heqΦ
    dsimp only [Φ] at heqΦ
    let I₁ := (hγ_data γ₁ hγ₁).choose
    let gP₁ := (hγ_data γ₁ hγ₁).choose_spec.choose
    obtain ⟨hIeq₁, hgPval₁, hhist₁, hok₁⟩ := (hγ_data γ₁ hγ₁).choose_spec.choose_spec
    let I₂ := (hγ_data γ₂ hγ₂).choose
    let gP₂ := (hγ_data γ₂ hγ₂).choose_spec.choose
    obtain ⟨hIeq₂, hgPval₂, hhist₂, hok₂⟩ := (hγ_data γ₂ hγ₂).choose_spec.choose_spec
    have hbw_eq : blockOfWork I₁.hist.work = blockOfWork I₂.hist.work := by
      have hpart := congrArg Prod.snd heqΦ
      have hwork := congrArg (fun J : Part d x.t => blockOfWork J.hist.work) hpart
      exact hwork
    have hgP_eq : gP₁.val = gP₂.val := by
      have h0eq : ((hfac (blockOfWork I₁.hist.work) hok₁).choose gP₁).val =
          ((hfac (blockOfWork I₂.hist.work) hok₂).choose gP₂).val := congrArg Prod.fst heqΦ
      have heq_inj : ∀ {b₁ b₂ : D4.Block d} (hb : b₁ = b₂) (h1 : OkBlock b₁) (h2 : OkBlock b₂)
          (x₁ : P21.Slice.Grouped L₀ p x P [b₁]) (x₂ : P21.Slice.Grouped L₀ p x P [b₂]),
          ((hfac b₁ h1).choose x₁).val = ((hfac b₂ h2).choose x₂).val → x₁.val = x₂.val := by
        intro b₁ b₂ hb h1 h2 x₁ x₂ h
        subst hb
        exact congrArg Subtype.val ((hfac b₁ h1).choose.injective (Subtype.ext h))
      exact heq_inj hbw_eq hok₁ hok₂ gP₁ gP₂ h0eq
    have hidx_eq : γ₁.1.1.1 = γ₂.1.1.1 := hgPval₁.symm.trans (hgP_eq.trans hgPval₂)
    have hI_eq : I₁ = I₂ := by
      have hpart : P21.Transport.part (P21.Path.replayAt L₀ p x ∅
            ((hfac (blockOfWork I₁.hist.work) hok₁).choose gP₁).val) I₁ =
          P21.Transport.part (P21.Path.replayAt L₀ p x ∅
            ((hfac (blockOfWork I₂.hist.work) hok₂).choose gP₂).val) I₂ :=
        congrArg Prod.snd heqΦ
      let aP := P21.Path.replayAt L₀ p x P gP₁.val
      have h1 : P21.Transport.part aP (P21.Transport.part (P21.Path.replayAt L₀ p x ∅
          ((hfac (blockOfWork I₁.hist.work) hok₁).choose gP₁).val) I₁) = I₁ := by
        rw [P21.Transport.twice_part]
        exact transport_part_self hhist₁
      have h2 : P21.Transport.part aP (P21.Transport.part (P21.Path.replayAt L₀ p x ∅
          ((hfac (blockOfWork I₂.hist.work) hok₂).choose gP₂).val) I₂) = I₂ := by
        rw [P21.Transport.twice_part]
        have haP : aP = P21.Path.replayAt L₀ p x P gP₂.val :=
          congrArg (P21.Path.replayAt L₀ p x P) hgP_eq
        rw [haP]
        exact transport_part_self hhist₂
      rw [← h1, hpart, h2]
    exact Subtype.ext (Subtype.ext (Prod.ext hidx_eq
      (hIeq₁.trans ((congrArg (fun J => [J]) hI_eq).trans hIeq₂.symm))))
  · -- Surjective
    intro xI hxI
    obtain ⟨g0, hg0val, hhist0, hok⟩ := hxI_data xI hxI
    let b := blockOfWork xI.2.hist.work
    let e := (hfac b hok).choose
    let gP := e.symm g0
    have hegP : e gP = g0 := e.apply_symm_apply g0
    have hcut := (hfac b hok).choose_spec gP
    let aP := P21.Path.replayAt L₀ p x P gP.val
    let u0 := P21.Path.replayAt L₀ p x ∅ g0.val
    have ⟨hct, heqH⟩ := W2.histEquiv_of_cut_internal hd Q L₀ p x hr hg w θ hok.1 hok.2
      gP uEmpty.default (e gP) hcut
    rw [hegP] at hct heqH
    have hct_rev : P21.Transport.changeTape aP (D4.restrictTo (L₀).block.g p.R u0 b) =
        D4.restrictTo (L₀).block.g p.R aP b := by
      rw [← hct, P21.Transport.twice, P21.Transport.change_restrict]
    let I := P21.Transport.part aP xI.2
    have hI_hist : I.hist = D4.restrictTo (L₀).block.g p.R aP b := by
      change P21.Transport.changeTape aP xI.2.hist = _
      rw [hhist0]
      exact hct_rev
    have hpe : altAgy.PartEquiv L₀ p x w xI.2 I :=
      (W2.PartEquiv.of_changeTape hhist0 hct_rev heqH.symm).toSites
    obtain ⟨hmem, hobs⟩ := mem_filter.mp hxI
    obtain ⟨_, hpred0, hdec0, hwf0, hsn0, hval0⟩ := mem_filter.mp hmem
    have hdecP : [I] ∈ D4.decorate L₀ p x w [I.hist] := by
      have := P21.Transport.decorate L₀ p x w aP hdec0
      simpa [I, P21.Transport.part] using this
    have hvalP : D4.valid L₀ x w [I] := by
      have hv0 : D4.valid L₀ x w [xI.2] :=
        ⟨fun J hJ => (List.mem_singleton.mp hJ) ▸ ⟨hwf0, hobs⟩, hsn0, hval0⟩
      have := (P21.Transport.valid L₀ x w aP).mpr hv0
      simpa [I] using this
    have hcompP : compatible L₀ p x w [I] := Or.inr ⟨hdecP, hvalP⟩
    have hlayP : P21.Occurrence.Layout L₀ p aP [b] [I] := by
      unfold P21.Occurrence.Layout; simp [hI_hist]
    have hspP : [I] ∈ split L₀ p x aP :=
      P21.Occurrence.split_of_compatible hd hr hg gP hlayP hcompP
    have hplP : (gP.val, [I]) ∈ P21.Occurrence.placed L₀ p x w :=
      (P21.Occurrence.placed_mem L₀ p x w).mpr ⟨⟨gP.property.1, hspP⟩, hcompP⟩
    have hpredP : isPredPart L₀ p x I := (isPredPart_of_partEquiv hpe).mp hpred0
    let γ : CutOptComp hd Q ε h p x w :=
      ⟨⟨(gP.val, [I]), hplP⟩, fun J hJ => (List.mem_singleton.mp hJ) ▸ hpredP.1,
        cutConnected_singleton L₀ I⟩
    have hγ_mem : γ ∈ predOptComps hd Q ε h p x w :=
      mem_filter.mpr ⟨mem_univ _, rfl, fun J hJ => (List.mem_singleton.mp hJ) ▸ hpredP⟩
    refine ⟨γ, hγ_mem, ?_⟩
    -- Show `Φ γ hγ_mem = xI`
    dsimp only [Φ]
    let I' := (hγ_data γ hγ_mem).choose
    let gP' := (hγ_data γ hγ_mem).choose_spec.choose
    obtain ⟨hIeq', hgPval', _, hok'⟩ := (hγ_data γ hγ_mem).choose_spec.choose_spec
    have hII' : I' = I := (List.cons.inj hIeq').1.symm
    have hb' : blockOfWork I'.hist.work = b := by
      rw [hII', hI_hist, blockOfWork_restrictTo]
    have hg0_eq : ((hfac (blockOfWork I'.hist.work) hok').choose gP').val = xI.1 := by
      have heq_apply : ∀ {b' : D4.Block d} (hb : b' = b) (h' : OkBlock b')
          (x' : P21.Slice.Grouped L₀ p x P [b']),
          x'.val = gP.val → ((hfac b' h').choose x').val = xI.1 := by
        intro b' hb h' x' hx'
        subst hb
        have : x' = gP := Subtype.ext hx'
        rw [this]
        exact (congrArg Subtype.val hegP).trans hg0val
      exact heq_apply hb' hok' gP' hgPval'
    refine Prod.ext hg0_eq ?_
    dsimp only
    rw [hg0_eq]
    change P21.Transport.part (P21.Path.replayAt L₀ p x ∅ xI.1) I' = xI.2
    rw [hII', ← hg0val]
    change P21.Transport.part u0 (P21.Transport.part aP xI.2) = xI.2
    rw [P21.Transport.twice_part]
    exact transport_part_self hhist0
  · -- Values match
    intro γ hγ
    dsimp only [Φ, cutOptW]
    let I := (hγ_data γ hγ).choose
    let gP := (hγ_data γ hγ).choose_spec.choose
    obtain ⟨hIeq, _, hhist, hok⟩ := (hγ_data γ hγ).choose_spec.choose_spec
    let b := blockOfWork I.hist.work
    let e := (hfac b hok).choose
    have hcut := (hfac b hok).choose_spec gP
    let g0 := e gP
    let aP := P21.Path.replayAt L₀ p x P gP.val
    let u0 := P21.Path.replayAt L₀ p x ∅ g0.val
    obtain ⟨hct, heqH⟩ := W2.histEquiv_of_cut_internal hd Q L₀ p x hr hg w θ hok.1 hok.2
      gP uEmpty.default g0 hcut
    have hpe : altAgy.PartEquiv L₀ p x w I (P21.Transport.part u0 I) :=
      (W2.PartEquiv.of_changeTape hhist hct heqH).toSites
    have hc : footprint' L₀ x γ.1.1.2 = footprint' L₀ x [P21.Transport.part u0 I] := by
      rw [hIeq]
      simp only [footprint', List.map_singleton, List.foldr_cons, List.foldr_nil, union_empty]
      exact hpe.sites'_eq
    exact congrArg₂ F hc ((congrArg (rawExact hd Q ε h p x w η a u z v θ) hIeq).trans
      (listForall2_rawExact hd Q ε h p x w η a u z v θ (.cons hpe .nil)))

def uRad : U3 := fun _ => (ρ₀ : ℂ)

theorem uRad_le (i : Fin 3) : ‖uRad hd ε h i‖ ≤ ρ₀ := by
  rw [uRad, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (D0.tube_pos hd ε h)]

theorem atRadius_eq (η : H₀) (a : A₀) (γ : CutOptComp hd Q ε h p x w) :
    atRadius hd Q ε h p x w η a γ =
      ‖cutOptW hd Q ε h p x w η a (uRad hd ε h) (Real.exp (L₀).K.ν : ℂ) 0 (firstOrder Q x.t) γ‖ := by
  rw [component_factor hd Q ε h p x w γ η a (uRad hd ε h) (Real.exp (L₀).K.ν : ℂ) 0 (firstOrder Q x.t),
    norm_mul, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), atRadius]
  unfold mon altAgy.degTotal uRad
  rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, pow_add, pow_add,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (D0.tube_pos hd ε h)]

def atSite (i : Site' x) (F : Finset (Site' x)) (b : ℂ) : ℝ :=
  if i ∈ F then Real.exp (δ₀ * F.card) * ‖b‖ else 0

theorem load_le (hx : OK (L₀).K ε p x) (hw : x.P.live w) (η : H₀) (a : A₀) (i : Site' x) :
    (S₀).load δ₀ (atRadius hd Q ε h p x w η a) C₀ i ≤
    ∑ xI ∈ P₀, atSite hd ε h x i (footprint' L₀ x [xI.2])
      (rawExact hd Q ε h p x w η a (uRad hd ε h) (Real.exp (L₀).K.ν : ℂ) 0 (firstOrder Q x.t) [xI.2]) := by
  refine le_trans (le_of_eq ?_) (transfer hd Q ε h p x w hx hw η a _ _ _ _ (atSite hd ε h x i)
    (fun F b => by unfold atSite; split_ifs <;> positivity))
  unfold SCCube.PlacementSys.load SCCube.PlacementSys.vw atSite
  rw [sum_filter]
  simp_rw [atRadius_eq hd Q ε h p x w η a]
  rfl

/-! The predictable square charge. Half the padding exponent covers the
extended footprint. The other half pays the distance from the issuing mark
to the occupied site. A Schur estimate sums the resulting time kernel. -/

variable (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
local notation "u₀" => (uRad hd ε h)
local notation "R₀" => (atRadius hd Q ε h p x w η a)
local notation "E₀" => (P16K.scoreE hd Q ε h p x w η a)
local notation "K₀" => (kernel x σ₀)
local notation "T₀" => (Terminal.series hd ε h * n16ASumConst hd ε h)
local notation "D₀" => ((d : ℝ) - 1)
local notation "c₀" => (D₀ * ((d : ℝ) * Terminal.series hd ε h * n16ASumConst hd ε h) * ρ₀)

def profile (j : Fin x.t) : ℝ :=
  altNamed.Wone hd Q ε h p x w η j.rev + altAgyR2.bStat hd Q ε h p x w η j.rev

local notation "W₀" => (profile hd Q ε h p x w η)

theorem profile_nn (j : Fin x.t) : 0 ≤ W₀ j :=
  add_nonneg (altNamed.Wone_nonneg hd Q ε h p x w η _) (altAgyR2.bStat_nonneg hd Q ε h p x w η _)

theorem profile_sq (ht1 : 1 ≤ x.t) (hbr : (x.P.bareRun w).isSome) :
    ∑ j : Fin x.t, (W₀ j)^2 ≤ 2 * (D0.envelope hd ε h + 1) * E₀ := by
  have hpt (j : Fin x.t) : W₀ j ^ 2 ≤
      2 * (altNamed.Wone hd Q ε h p x w η (Fin.rev j) ^ 2 +
        altAgyR2.bStat hd Q ε h p x w η (Fin.rev j) ^ 2) := by
    unfold profile
    exact add_sq_le (a := altNamed.Wone hd Q ε h p x w η (Fin.rev j))
      (b := altAgyR2.bStat hd Q ε h p x w η (Fin.rev j))
  refine (sum_le_sum fun j _ => hpt j).trans ?_
  have hrev1 : ∑ j : Fin x.t, altNamed.Wone hd Q ε h p x w η j.rev ^ 2 =
      ∑ j : Fin x.t, altNamed.Wone hd Q ε h p x w η j ^ 2 :=
    Equiv.sum_comp Fin.revPerm (fun j => altNamed.Wone hd Q ε h p x w η j ^ 2)
  have hrev2 : ∑ j : Fin x.t, altAgyR2.bStat hd Q ε h p x w η j.rev ^ 2 =
      ∑ j : Fin x.t, altAgyR2.bStat hd Q ε h p x w η j ^ 2 :=
    Equiv.sum_comp Fin.revPerm (fun j => altAgyR2.bStat hd Q ε h p x w η j ^ 2)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hrev1, hrev2]
  have hE1 := altNamed.envelope_paid hd Q ε h p x ht1 w hbr η a
  have hE2 := (altAgyR2.bStat_paid1 hd Q ε h p x ht1 w hbr η a).2
  change 2 * (_ + _) ≤ _
  linarith only [hE1, hE2]

def weighted (i : Site' x) (xI : (P21.Path.Index d x.t × Part d x.t)) : ℝ :=
  atSite hd ε h x i (footprint' L₀ x [xI.2])
    (rawExact hd Q ε h p x w η a u₀ (Real.exp (L₀).K.ν : ℂ) 0 (firstOrder Q x.t) [xI.2])

def tilted (xI : (P21.Path.Index d x.t × Part d x.t)) : ℝ :=
  Real.exp (2 * σ₀ * (Terminal.pad hd ε xI.2.recd.base : ℝ)) *
    ‖rawExactNoMul hd Q ε h p x w η a u₀ (Real.exp (L₀).K.ν : ℂ) xI.2‖

local notation "w₀" => (weighted hd Q ε h p x w η a)
local notation "t₀" => (tilted hd Q ε h p x w η a)

theorem weighted_nn (i : Site' x) (xI : (P21.Path.Index d x.t × Part d x.t)) : 0 ≤ w₀ i xI := by
  unfold weighted atSite
  split_ifs <;> positivity

/-- Spend one padding exponent on the support, and one on the distance. -/
theorem weighted_le (hr : 1 ≤ p.R) (i : Site' x) (j : Fin x.t)
    (xI : (P21.Path.Index d x.t × Part d x.t)) (hm : xI ∈ P₀) (hj : xI.2.recd.base.tmark = j.val) :
    w₀ i xI ≤ D₀ * K₀ i j * t₀ xI := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : 0 ≤ D₀ := by linarith only [hd']
  have hk := kernel_nn x σ₀ i j
  unfold weighted atSite tilted
  split_ifs with hi
  · obtain ⟨hiso, hpred, hdec, _, _, _⟩ := mem_filter.mp hm
    obtain ⟨hidx, hsp⟩ := (P21.Occurrence.isolated_mem L₀ p x).mp (List.mem_toFinset.mp hiso)
    have hof := isOptForePart_of_isPredPart hpred
    let B : ℝ := (Terminal.pad hd ε xI.2.recd.base : ℝ)
    have hsmall := D0.small_pos hd h
    have hcard : ((footprint' L₀ x [xI.2]).card : ℝ) ≤ B :=
      Nat.cast_le.mpr (Terminal.footprint_le hd Q ε h p x hr w hidx hsp hdec hof)
    have hdist : 1 ≤ K₀ i j * Real.exp (σ₀ * B) :=
      kernel_pay hd Q ε h p x hr w hidx hsp hdec hof j hj i hi σ₀ hsmall.le
    have ha : Real.exp (δ₀ * (footprint' L₀ x [xI.2]).card) ≤
        K₀ i j * Real.exp (2 * σ₀ * B) := by
      calc _ ≤ Real.exp (σ₀ * B) :=
            Real.exp_le_exp.mpr (mul_le_mul (show δ₀ ≤ σ₀ from D0.etaE_le_small hd ε h (D0.tolerance hd ε h)) hcard
              (Nat.cast_nonneg _) hsmall.le)
        _ ≤ (K₀ i j * Real.exp (σ₀ * B)) * Real.exp (σ₀ * B) :=
            le_mul_of_one_le_left (Real.exp_pos _).le hdist
        _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hjt := emptyPredPlaced_tmark_lt hd Q ε h p x hr w hm
    rw [rawExact_eq_slotMul_mul_noMul hd Q ε h p x hr w η a u₀ (Real.exp (L₀).K.ν : ℂ) 0 (firstOrder Q x.t)
      hidx hsp hdec hpred hjt, norm_mul]
    have hsm : ‖SCB25.slotMul d (rawSlot (letterAt w ⟨xI.2.recd.base.tmark, hjt⟩))
        xI.2.recd.base.tslot‖ ≤ (d : ℝ) - 1 := by
      unfold SCB25.slotMul
      by_cases he : rawSlot (letterAt w ⟨xI.2.recd.base.tmark, hjt⟩) = xI.2.recd.base.tslot
      · rw [if_pos he, mul_one, show (1 : ℂ) - (d : ℂ) = ((1 - (d : ℝ) : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith only [hd'])]; linarith only [hd']
      · rw [if_neg he, mul_zero, sub_zero, norm_one]; linarith only [hd']
    refine (mul_le_mul ha (mul_le_mul_of_nonneg_right hsm (norm_nonneg _))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg hk (Real.exp_pos _).le)).trans ?_
    unfold B
    exact le_of_eq (by ring)
  · exact mul_nonneg (mul_nonneg hd0 hk) (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))

theorem tilted_at_time (hTube : ρ₀ * Terminal.base hd ε h ≤ 1 / 2)
    (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t) (hw : (x.P.bareRun w).isSome)
    (j : Fin x.t) :
    ∑ xI ∈ (P₀).filter (fun xI => xI.2.recd.base.tmark = j.val), t₀ xI ≤
      (d : ℝ) * (T₀ * ρ₀ * W₀ j) := by
  let S := (P₀).filter (fun xI => xI.2.recd.base.tmark = j.val)
  have hz : ‖(Real.exp (L₀).K.ν : ℂ)‖ ≤ Real.exp (L₀).K.ν := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have ht0 : ∀ xI, 0 ≤ t₀ xI := fun _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  refine (sum_le_sum_filter_of_exists S (univ : Finset (Fin d))
    (fun s xI => xI.2.recd.base.tslot = s) t₀ ht0
    (fun xI _ => ⟨_, mem_univ _, rfl⟩)).trans ?_
  calc _ ≤ ∑ _s : Fin d, (T₀ * ρ₀ * W₀ j) := by
          refine sum_le_sum fun s _ => ?_
          dsimp only [S]
          rw [filter_filter]
          exact tilted_slot hd Q ε h p x hr ht w hw η a (uRad_le hd ε h) hz hTube j s
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem load_kernel (hTube : ρ₀ * Terminal.base hd ε h ≤ 1 / 2)
    (hx : OK (L₀).K ε p x) (ht : (L₀).block.g + 1 < x.t) (hw : x.P.live w)
    (i : Site' x) :
    (S₀).load δ₀ R₀ C₀ i ≤ c₀ * ∑ j, K₀ i j * W₀ j := by
  have hbr := x.P.sdl_bareLive_of_live w hw
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : 0 ≤ D₀ := by linarith only [hd']
  refine (load_le hd Q ε h p x w hx hw η a i).trans ?_
  refine (sum_le_sum_filter_of_exists P₀ (univ : Finset (Fin x.t))
    (fun j xI => xI.2.recd.base.tmark = j.val) (w₀ i) (weighted_nn hd Q ε h p x w η a i)
    (fun xI hI => ⟨⟨_, emptyPredPlaced_tmark_lt hd Q ε h p x hx.1 w hI⟩, mem_univ _, rfl⟩)).trans ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  have hk := kernel_nn x σ₀ i j
  refine (sum_le_sum fun xI hI => weighted_le hd Q ε h p x w η a hx.1 i j xI
    (mem_filter.mp hI).1 (mem_filter.mp hI).2).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left
    (tilted_at_time hd Q ε h p x w η a hTube hx.1 ht hbr j) (mul_nonneg hd0 hk)).trans ?_
  exact le_of_eq (by ring)

theorem predictableSq_le (hTube : ρ₀ * Terminal.base hd ε h ≤ 1 / 2)
    (hx : OK (L₀).K ε p x) (ht : (L₀).block.g + 1 < x.t) (hw : x.P.live w) :
    predictableSq hd Q ε h p x w η a ≤
      c₀ ^ 2 * (2 * (1 - Real.exp (-σ₀))⁻¹) ^ 2 * (2 * (D0.envelope hd ε h + 1)) * E₀ := by
  have hbr := x.P.sdl_bareLive_of_live w hw
  have hl (i : Site' x) : 0 ≤ (S₀).load δ₀ R₀ C₀ i :=
    sum_nonneg fun γ _ => mul_nonneg (Real.exp_pos _).le (atRadius_nn hd Q ε h p x w η a γ)
  unfold predictableSq SCCube.PlacementSys.Qsum
  refine (sum_le_sum fun i _ => pow_le_pow_left₀ (hl i)
    (load_kernel hd Q ε h p x w η a hTube hx ht hw i) 2).trans ?_
  simp_rw [mul_pow c₀]
  rw [← Finset.mul_sum]
  have hkernel := kernel_sq x (D0.small_pos hd h) W₀ (profile_nn hd Q ε h p x w η)
  have hprof := profile_sq hd Q ε h p x w η a (by omega) hbr
  refine (mul_le_mul_of_nonneg_left (hkernel.trans
    (mul_le_mul_of_nonneg_left hprof (sq_nonneg _))) (sq_nonneg c₀)).trans ?_
  exact le_of_eq (by ring)

/-- The pure price at an upper bound on the tilted variation coefficient. -/
def price (B : ℝ) : ℝ :=
  SCCube.b20C δ₀ * (D₀ * B) ^ 2 * (2 * (1 - Real.exp (-σ₀))⁻¹) ^ 2 *
    (2 * (D0.envelope hd ε h + 1))

/-- Install the price bound before the quadrature or the instance is chosen. -/
theorem bound {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε) (B : ℝ)
    (hTube : D0.tube hd ε h * Terminal.base hd ε h ≤ 1 / 2)
    (hVar : (d : ℝ) * Terminal.series hd ε h * n16ASumConst hd ε h ≤ B)
    (hCap : D0.tube hd ε h ≤ Real.sqrt
      ((D0.tolerance hd ε h).χ / (1024 * (1 + |price hd ε h B|))))
    {m : ℕ} (Q : Quadrature d m) (p : Par) (x : Instc d)
    (hx : OK (plan hd Q ε h).K ε p x) (ht : (plan hd Q ε h).block.g + 1 < x.t)
    (w : Word d x.t) (hw : x.P.live w)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x) :
    SCCube.b20C (δK hd ε h) * predictableSq hd Q ε h p x w η a ≤
      (D0.tolerance hd ε h).χ * P16K.scoreE hd Q ε h p x w η a / 1024 := by
  let C := (d : ℝ) * Terminal.series hd ε h * n16ASumConst hd ε h
  have hc : 0 ≤ C :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Terminal.series_nn hd ε h)) (n16ASumConst_nonneg hd ε h)
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : 0 ≤ (d : ℝ) - 1 := by linarith only [hd']
  have hb := (P16K2.b20C_pos _ (δK_pos hd ε h)).le
  have hp : price hd ε h C ≤ price hd ε h B := by
    unfold price
    have he := D0.envelope_pos hd ε h
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hd0 hc)
        (mul_le_mul_of_nonneg_left hVar hd0) 2) hb) (sq_nonneg _)) (by positivity)
  have hcB : D0.tube hd ε h ^ 2 * price hd ε h C ≤ (D0.tolerance hd ε h).χ / 1024 := by
    have hχ := (D0.tolerance_pos hd ε h).1
    have ht2 := pow_le_pow_left₀ (D0.tube_pos hd ε h).le hCap 2
    rw [Real.sq_sqrt (by positivity)] at ht2
    have hdv := (le_div_iff₀ (by positivity)).mp ht2
    refine (mul_le_mul_of_nonneg_left (hp.trans ((le_abs_self _).trans
      (le_add_of_nonneg_left zero_le_one))) (sq_nonneg _)).trans ?_
    linarith only [hdv]
  have hs : 0 ≤ P16K.scoreE hd Q ε h p x w η a :=
    zero_le_one.trans (SCB25.scoreB26_ge_one _ _ _ _
      (fun w _ _ a => altAgy.euStatic_nonneg hd Q ε h p x w a _) (P16.obstacle_ge hd ε) w η a)
  refine (mul_le_mul_of_nonneg_left (predictableSq_le hd Q ε h p x w η a hTube hx ht hw) hb).trans ?_
  rw [mul_div_right_comm]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hcB hs)
  unfold price C
  ring


def cap : ℝ := Real.sqrt ((D0.tolerance hd ε h).χ /
  (1024 * (1 + |price hd ε h (V2CX.Rates.pred hd ε h 1)|)))

theorem calibrated (hcap : ρ₀ ≤ Issuer.cap hd ε h)
    (hpred : ρ₀ ≤ cap hd ε h)
    (hx : OK (L₀).K ε p x) (ht : (L₀).block.g + 1 < x.t) (hw : x.P.live w) :
    SCCube.b20C δ₀ * predictableSq hd Q ε h p x w η a ≤
      (D0.tolerance hd ε h).χ * P16K.scoreE hd Q ε h p x w η a / 1024 :=
  bound hd ε h _ (Terminal.tube_base hd ε h hcap) (Terminal.var_le hd ε h hcap)
    hpred Q p x hx ht w hw η a

end CritFPTAS.CA1V2J.P16.P16K3.NormCX.Predictable
end
