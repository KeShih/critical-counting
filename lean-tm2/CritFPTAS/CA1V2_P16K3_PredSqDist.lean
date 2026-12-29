import CritFPTAS.CA1V2_P16_alt_agy_OptVar

/-!
The time kernel for predictable components. The two rays from each time
give the same geometric bound for rows and columns, independently of the
size of the instance. Forecast records have no matrix output.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.NormCX.PredSq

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

end CritFPTAS.CA1V2J.P16.P16K3.NormCX.PredSq
end
