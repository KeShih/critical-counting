import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P16K3_Norm_cx_Caps

/-!
# Single terminal profile at the footprint tilt

The profile is the one from P16K3_ETilt. We use the rates at radius
one for calibration, so this can be applied with the explicit cap
in NormCX.Issuer without projections from later versions of D0.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.NormCX.Terminal
open CritFPTAS.CA1V2J.P16.altAgy
open P16K.V2CX
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D4 P21 P12 P12.altCodex P16
open AH.N.RD8S (slotL)
open CritFPTAS.CA1V2J.P16.altAgy.W2
open CritFPTAS.CA1V2J.P16.altAgyR2

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option autoImplicit false

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)

def base : ℝ :=
  let g := D0.gap d (D0.small hd ε)
  let spanK := D0.span d (D0.small hd ε) + 2 * g + 4
  optDegBase hd ε h * Real.exp (2 * D0.small hd ε * (spanK : ℝ))

def pref : ℝ :=
  let g := D0.gap d (D0.small hd ε)
  optPref hd ε h * Real.exp (2 * D0.small hd ε * ((g + 1 + 1 : ℕ) : ℝ))

def cont : ℝ := optLRate hd ε * Real.exp (2 * D0.small hd ε)
def gapRate : ℝ := optGRate hd ε * Real.exp (2 * D0.small hd ε)

def series : ℝ :=
  2 * pref hd ε h * base hd ε h * (1 - cont hd ε)⁻¹ * (1 - gapRate hd ε)⁻¹

def price : ℝ := ((d : ℝ) - 1) * series hd ε h * Real.exp (D0.tube hd ε h)

theorem base_nn : 0 ≤ base hd ε h :=
  mul_nonneg (optDegBase_nonneg hd ε h) (Real.exp_pos _).le

theorem pref_pos : 0 < pref hd ε h :=
  mul_pos (optPref_pos hd ε h) (Real.exp_pos _)

private theorem rate_bound (r a b : ℝ) (hr : 0 ≤ r) (hb : 0 ≤ b) (hba : b ≤ 2 * a)
    (ha : r + 16 * a ≤ 1) (h : r * Real.exp (2 * a) < 1) :
    r * Real.exp (2 * a) * Real.exp b < 1 ∧
    (1 - r * Real.exp (2 * a) * Real.exp b)⁻¹ ≤ 2 * (1 - r * Real.exp (2 * a))⁻¹ := by
  have h0 : 0 ≤ a := by linarith
  have hr1 : r ≤ 1 := by linarith
  have hh : r ≤ (1 + r) / 2 * Real.exp (-(2 * a + b)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp (-(2 * a + b))) (by positivity : 0 ≤ (1 + r) / 2))
    have hx := mul_le_mul_of_nonneg_right hr1 (show 0 ≤ 2 * a + b by positivity)
    linarith
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _),
    Real.exp_add, ← mul_assoc] at hh
  have h1 : r ≤ r * Real.exp (2 * a) :=
    le_mul_of_one_le_right hr (Real.one_le_exp (by positivity))
  have h2 : r * Real.exp (2 * a) * Real.exp b < 1 := by linarith
  refine ⟨h2, ?_⟩
  rw [inv_eq_one_div, ← div_eq_mul_inv, div_le_div_iff₀ (sub_pos.mpr h2) (sub_pos.mpr h)]
  linarith

include h in
theorem rates :
    (cont hd ε < 1 ∧ (1 - cont hd ε)⁻¹ ≤ 2 * (1 - optLRate hd ε)⁻¹) ∧
    (gapRate hd ε < 1 ∧ (1 - gapRate hd ε)⁻¹ ≤ 2 * (1 - optGRate hd ε)⁻¹) := by
  have hs := (D0.small_pos hd h).le
  have he := D0.small_le_early hd h
  have hm : D0.early hd ε ≤ (1 - thetaW d * Real.sqrt d) / 64 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hθ := thetaW_pos hd
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hθ1 := le_mul_of_one_le_right hθ.le (Real.one_le_sqrt.mpr (by linarith : (1 : ℝ) ≤ d))
  constructor
  · exact rate_bound _ (D0.small hd ε) (2 * D0.small hd ε) hθ.le (by positivity) le_rfl (by linarith) (optLRate_lt_one hd ε h)
  · have hi : (d : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_eq_one_div]; gcongr
    exact rate_bound (d : ℝ)⁻¹ (D0.early hd ε) (2 * D0.small hd ε) (by positivity) (by positivity) (by linarith) (by linarith) (optGRate_lt_one hd ε)

theorem series_nn : 0 ≤ series hd ε h := by
  have h₁ := pref_pos hd ε h
  have h₂ := base_nn hd ε h
  have h₃ := sub_pos.mpr (rates hd ε h).1.1
  have h₄ := sub_pos.mpr (rates hd ε h).2.1
  unfold series; positivity

theorem price_nn : 0 ≤ price hd ε h := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact mul_nonneg (mul_nonneg (by linarith) (series_nn hd ε h)) (Real.exp_pos _).le

/-- A forecast component has no matrix output, no contact arrows and no
alternative windows. Count the extra anchor in the time support separately. -/
theorem footprint_le (p : Par) (x : Instc d) (hr : 1 ≤ p.R) (w : Word d x.t)
    {idx : P21.Path.Index d x.t} (hidx : idx ∈ P21.Path.indices (plan hd Q ε h) p x ∅)
    {I : Part d x.t} (hsp : [I] ∈ split (plan hd Q ε h) p x (P21.Path.replayAt (plan hd Q ε h) p x ∅ idx))
    (hdec : [I] ∈ D4.decorate (plan hd Q ε h) p x w [I.hist])
    (hof : isOptForePart (plan hd Q ε h) p x I) :
    let L := plan hd Q ε h
    (footprint' L x [I]).card ≤ I.recd.base.Gst +
      (D0.span d (D0.small hd ε) + 2 * L.block.g + 4) * I.recd.base.kDeg +
      I.recd.base.lCont + (L.block.g + 1) + 1 := by
  let L := plan hd Q ε h
  obtain ⟨hF, _, _, j, front, qb, _, _, _, _, _, _, _, _, _, _, hfa, hqb, heq⟩ :=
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
  have hsub : ((univ.filter fun i : Fin (x.t + 1) =>
      i.val ∈ I.recd.base.supp L.block.toV1).image Fin.val) ⊆ I.recd.base.pad L.block.toV1 := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    simpa only [IRec.supp, hw, ht, union_empty] using (mem_filter.mp hj).2
  dsimp only
  rw [footprint'_eq_union, hm, image_empty, union_empty, card_image_of_injective _ Sum.inl_injective]
  simp only [Fibre.footprint, List.map_singleton, List.foldr_cons, List.foldr_nil, union_empty]
  unfold Fibre.sites
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  rw [← card_image_of_injective _ Fin.val_injective]
  exact (card_le_card hsub).trans (free_pad_card_le hd Q ε h p x hr hF)

/-- The padded span plus one anchor, priced solely by the degree, continuation and gap counts. -/
def pad (I : IRec d) : ℕ :=
  let g := D0.gap d (D0.small hd ε)
  I.Gst + (D0.span d (D0.small hd ε) + 2 * g + 4) * I.kDeg + I.lCont + (g + 1) + 1

/-- A fixed-profile estimate for any finite set of free forecast pieces.
The extra tilt covers both the footprint and the distance from an occupied site. -/
theorem pad_slice_le (p : Par) (x : Instc d)
    (hr : 1 ≤ p.R) (ht : (plan hd Q ε h).block.g + 1 < x.t)
    (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    {u : U3} (hu : ∀ i, ‖u i‖ ≤ (plan hd Q ε h).K.ρu)
    {zv : ℂ} (hzv : ‖zv‖ ≤ Real.exp (plan hd Q ε h).K.ν)
    (j : Fin x.t) (s : Fin d) (t_back : CTerm)
    (S : Finset (P21.Path.Index d x.t × Part d x.t))
    (hS : ∀ xI ∈ S,
      xI.1 ∈ P21.Path.indices (plan hd Q ε h) p x ∅ ∧
      [xI.2] ∈ split (plan hd Q ε h) p x (P21.Path.replayAt (plan hd Q ε h) p x ∅ xI.1) ∧
      [xI.2] ∈ D4.decorate (plan hd Q ε h) p x w [xI.2.hist] ∧
      isOptForePart (plan hd Q ε h) p x xI.2 ∧
      xI.2.recd.base.tmark = j.val ∧
      xI.2.recd.base.tslot = s ∧
      xI.2.recd.base.rows.getLast?.map RowD.term = some t_back) (k l G : ℕ) :
  let F : ℝ := Real.exp (D0.tube hd ε h * (foreTermKappa t_back : ℝ)) *
    |altAgy.foreTerm x (plan hd Q ε h) w (D6.observed x (plan hd Q ε h) p η) (.inr (j.castSucc, s))
      { D4.vacant j.val s .fore with term := t_back }|
  ∑ xI ∈ S.filter (fun xI =>
          xI.2.recd.base.kDeg = k ∧ xI.2.recd.base.lCont = l ∧ xI.2.recd.base.Gst = G),
        Real.exp (2 * D0.small hd ε * (pad hd ε xI.2.recd.base : ℝ)) * ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ ≤
      (if 1 ≤ k then
        pref hd ε h * (D0.tube hd ε h * base hd ε h) ^ k *
          (cont hd ε) ^ l * (gapRate hd ε) ^ G * F
      else 0) := by
  classical
  dsimp only
  have hg : 2 ≤ (plan hd Q ε h).block.g := two_le_plan_g hd Q ε h
  set F : ℝ := Real.exp (D0.tube hd ε h * (foreTermKappa t_back : ℝ)) *
    |altAgy.foreTerm x (plan hd Q ε h) w (D6.observed x (plan hd Q ε h) p η) (.inr (j.castSucc, s))
      { D4.vacant j.val s .fore with term := t_back }|
  have hF0 : 0 ≤ F := mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  have hslice (k l G : ℕ) :
      ∑ xI ∈ S.filter (fun xI =>
          xI.2.recd.base.kDeg = k ∧ xI.2.recd.base.lCont = l ∧ xI.2.recd.base.Gst = G),
        ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ ≤
      (if 1 ≤ k then
        optPref hd ε h * (D0.tube hd ε h * optDegBase hd ε h) ^ k *
          (optLRate hd ε) ^ l * (optGRate hd ε) ^ G * F
      else 0) := by
    set SklG := S.filter (fun xI =>
      xI.2.recd.base.kDeg = k ∧ xI.2.recd.base.lCont = l ∧ xI.2.recd.base.Gst = G)
    by_cases hk : 1 ≤ k
    · rw [if_pos hk]
      have h1 : ∑ xI ∈ SklG, ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ ≤
          ∑ z ∈ P12.profiles hd ε h k l G,
            ∑ xI ∈ SklG.filter (fun xI => P12.FitsProfile xI.2 z),
              ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ :=
        sum_le_sum_filter_of_exists SklG (P12.profiles hd ε h k l G)
          (fun z xI => P12.FitsProfile xI.2 z) _ (fun _ => norm_nonneg _) fun xI hxI => by
            obtain ⟨hxS, hk', hl', hG'⟩ := mem_filter.mp hxI
            obtain ⟨hidx, hsp, _, hof, _, _, _⟩ := hS xI hxS
            have hF : FreeIso (plan hd Q ε h) p x xI.1 xI.2 := ⟨hidx, hsp, by rw [hof.1.1]; decide⟩
            obtain ⟨_, z, hz, hfit⟩ := free_has_profile hd Q ε h p x hr hF
            rw [hk', hl', hG'] at hz
            exact ⟨z, hz, hfit⟩
      set padB : ℕ := G + (D0.span d (D0.small hd ε) + 2 * (plan hd Q ε h).block.g + 4) * k + l + ((plan hd Q ε h).block.g + 1)
      have hz_bd (z : Profile d) (_hz : z ∈ P12.profiles hd ε h k l G) :
          ∑ xI ∈ SklG.filter (fun xI => P12.FitsProfile xI.2 z),
            ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ ≤
          P12.altCodex.routeCount hd Q ε h k z *
            P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l *
            (∏ i : Fin z.1,
              ((d : ℝ) - 1) * |D0.proj5 hd ε| *
                ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ (z.2.2.2.1 i)) *
            Real.exp ((D0.small hd ε / 2) * (padB : ℝ) +
              D0.tube hd ε h * ((2 * k + l + padB : ℕ) : ℝ)) *
            (D0.tube hd ε h) ^ k * F := by
        set Sz := SklG.filter (fun xI => P12.FitsProfile xI.2 z)
        have hterm : ∀ xI ∈ Sz,
            ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ ≤
            (D0.tube hd ε h) ^ k *
              P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l *
              (∏ i : Fin z.1,
                ((d : ℝ) - 1) * |D0.proj5 hd ε| *
                  ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ (z.2.2.2.1 i)) *
              Real.exp ((D0.small hd ε / 2) * (padB : ℝ) +
                D0.tube hd ε h * ((2 * k + l + padB : ℕ) : ℝ)) * F := by
          intro xI hxI
          obtain ⟨hxklG, hfit⟩ := mem_filter.mp hxI
          obtain ⟨hxS, hk', hl', hG'⟩ := mem_filter.mp hxklG
          obtain ⟨hidx, hsp, hdec, hof, htm, hts, htb⟩ := hS xI hxS
          have hbd := optFore_rawExactNoMul_le hd Q ε h p x hr ht w η a hu hzv hidx hsp hdec hof
            hfit htm hts htb
          dsimp only at hbd
          rw [hk', hl', hG'] at hbd
          refine hbd.trans (le_of_eq ?_)
          unfold F padB; ring
        have hsum_card : ∑ xI ∈ Sz, ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ ≤
            (Sz.card : ℝ) *
              ((D0.tube hd ε h) ^ k *
                P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l *
                (∏ i : Fin z.1,
                  ((d : ℝ) - 1) * |D0.proj5 hd ε| *
                    ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ (z.2.2.2.1 i)) *
                Real.exp ((D0.small hd ε / 2) * (padB : ℝ) +
                  D0.tube hd ε h * ((2 * k + l + padB : ℕ) : ℝ)) * F) := by
          calc ∑ xI ∈ Sz, ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖
              ≤ ∑ _xI ∈ Sz, _ := sum_le_sum hterm
            _ = _ := by rw [sum_const, nsmul_eq_mul]
        -- Cardinality bound: `(idx, I) ↦ idx` is injective on `Sz` by `optFore_unique_of_idx_tslot_term`
        have hinj : Set.InjOn Prod.fst (Sz : Set (P21.Path.Index d x.t × Part d x.t)) := by
          intro x₁ hx₁ x₂ hx₂ heq
          obtain ⟨hx₁', _⟩ := mem_filter.mp hx₁
          obtain ⟨hx₂', _⟩ := mem_filter.mp hx₂
          obtain ⟨hidx₁, hsp₁, hdec₁, hof₁, _, hts₁, htb₁⟩ := hS x₁ (mem_filter.mp hx₁').1
          obtain ⟨hidx₂, hsp₂, hdec₂, hof₂, _, hts₂, htb₂⟩ := hS x₂ (mem_filter.mp hx₂').1
          have h12 : x₁.1 = x₂.1 := heq
          have hrows_eq : x₁.2.recd.base.rows.getLast? = x₂.2.recd.base.rows.getLast? := by
            obtain ⟨_, _, _, j₁, f₁, qb₁, _, _, _, _, _, _, _, htm₁, _, _, _, hqb₁, hI₁⟩ :=
              optFore_part_structure hd (plan hd Q ε h) p x hr hg w hidx₁ hsp₁ hdec₁ hof₁
            obtain ⟨_, _, _, j₂, f₂, qb₂, _, _, _, _, _, _, _, htm₂, _, _, _, hqb₂, hI₂⟩ :=
              optFore_part_structure hd (plan hd Q ε h) p x hr hg w hidx₂ hsp₂ hdec₂ hof₂
            have htm12 : j₁ = j.val := htm₁.symm.trans (hS x₁ (mem_filter.mp hx₁').1).2.2.2.2.1
            have htm22 : j₂ = j.val := htm₂.symm.trans (hS x₂ (mem_filter.mp hx₂').1).2.2.2.2.1
            have hr1 : x₁.2.recd.base.rows = f₁.map Prod.fst ++ [qb₁.1] := by
              rw [hI₁, emit_nil_recd]; simp [D4.project]
            have hr2 : x₂.2.recd.base.rows = f₂.map Prod.fst ++ [qb₂.1] := by
              rw [hI₂, emit_nil_recd]; simp [D4.project]
            rw [hr1, List.getLast?_append_of_ne_nil _ (by simp)] at htb₁ ⊢
            rw [hr2, List.getLast?_append_of_ne_nil _ (by simp)] at htb₂ ⊢
            have ht1 : qb₁.1.term = t_back := by simpa using htb₁
            have ht2 : qb₂.1.term = t_back := by simpa using htb₂
            have hqb1_eq : qb₁.1 = { D4.vacant j.val s .fore with term := t_back } := by
              rw [htm12, hts₁] at hqb₁
              rcases hqb₁ with rfl | ⟨r, _, rfl⟩ | ⟨r, _, rfl⟩ <;> rw [← ht1] <;> rfl
            have hqb2_eq : qb₂.1 = { D4.vacant j.val s .fore with term := t_back } := by
              rw [htm22, hts₂] at hqb₂
              rcases hqb₂ with rfl | ⟨r, _, rfl⟩ | ⟨r, _, rfl⟩ <;> rw [← ht2] <;> rfl
            simp [hqb1_eq, hqb2_eq]
          refine Prod.ext h12 ?_
          exact optFore_unique_of_idx_tslot_term hd (plan hd Q ε h) p x hr hg w hidx₂ (h12 ▸ hsp₁) hsp₂
            hdec₁ hdec₂ hof₁ hof₂ (hts₁.trans hts₂.symm) hrows_eq
        have hcard_le : (Sz.card : ℝ) ≤ P12.altCodex.routeCount hd Q ε h k z := by
          rw [← Finset.card_image_of_injOn hinj]
          refine free_count_routes_tmark hd Q ε h p x hr ht (j := j.val) (k := k) (z := z)
            (Sz.image Prod.fst) fun idx0 hidx0 => ?_
          obtain ⟨xI, hxI, rfl⟩ := mem_image.mp hidx0
          obtain ⟨hxklG, hfit⟩ := mem_filter.mp hxI
          obtain ⟨hxS, hk', _, _⟩ := mem_filter.mp hxklG
          obtain ⟨hidx, hsp, _, hof, htm, _, _⟩ := hS xI hxS
          exact ⟨xI.2, ⟨hidx, hsp, by rw [hof.1.1]; decide⟩, htm, hk', hfit⟩
        have hfac_nn : 0 ≤ (D0.tube hd ε h) ^ k *
            P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l *
            (∏ i : Fin z.1,
              ((d : ℝ) - 1) * |D0.proj5 hd ε| *
                ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ (z.2.2.2.1 i)) *
            Real.exp ((D0.small hd ε / 2) * (padB : ℝ) +
              D0.tube hd ε h * ((2 * k + l + padB : ℕ) : ℝ)) * F := by
          have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
          have hsc : 0 ≤ P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l := by
            unfold P12.altCodex.scale; have := (thetaW_pos hd).le; have := zero_le_one.trans (stagePrice_one d); positivity
          have hpr : 0 ≤ ∏ i : Fin z.1, ((d : ℝ) - 1) * |D0.proj5 hd ε| *
              ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ (z.2.2.2.1 i) :=
            prod_nonneg fun _ _ => mul_nonneg (mul_nonneg (by linarith) (abs_nonneg _)) (by positivity)
          exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (D0.tube_pos hd ε h).le _) hsc) hpr)
            (Real.exp_pos _).le) hF0
        exact hsum_card.trans ((mul_le_mul_of_nonneg_right hcard_le hfac_nn).trans (le_of_eq (by ring)))
      have h2 := h1.trans (sum_le_sum hz_bd)
      have hprof := profile_weighted_sum_le hd ε h Q (k := k) (l := l) (G := G) hk
      dsimp only at hprof
      refine h2.trans ?_
      have hfact : ∑ z ∈ P12.profiles hd ε h k l G,
          P12.altCodex.routeCount hd Q ε h k z *
            P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l *
            (∏ i : Fin z.1,
              ((d : ℝ) - 1) * |D0.proj5 hd ε| *
                ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ (z.2.2.2.1 i)) *
            Real.exp ((D0.small hd ε / 2) * (padB : ℝ) +
              D0.tube hd ε h * ((2 * k + l + padB : ℕ) : ℝ)) *
            (D0.tube hd ε h) ^ k * F =
          ((∑ z ∈ P12.profiles hd ε h k l G,
            P12.altCodex.routeCount hd Q ε h k z *
              P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l *
              (∏ i : Fin z.1,
                ((d : ℝ) - 1) * |D0.proj5 hd ε| *
                  ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ (z.2.2.2.1 i))) *
            Real.exp ((D0.small hd ε / 2) * (padB : ℝ) +
              D0.tube hd ε h * ((2 * k + l + padB : ℕ) : ℝ))) *
          ((D0.tube hd ε h) ^ k * F) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
        ring
      rw [hfact]
      have h3 := mul_le_mul_of_nonneg_right hprof (mul_nonneg (pow_nonneg (D0.tube_pos hd ε h).le k) hF0)
      refine h3.trans (le_of_eq ?_)
      rw [mul_pow]; ring
    · rw [if_neg hk]
      have hemp : SklG = ∅ := eq_empty_of_forall_notMem fun xI hxI => by
        obtain ⟨hxS, hk', _, _⟩ := mem_filter.mp hxI
        obtain ⟨hidx, hsp, _, hof, _, _, _⟩ := hS xI hxS
        have h1 := (free_has_profile hd Q ε h p x hr ⟨hidx, hsp, by rw [hof.1.1]; decide⟩).1
        omega
      rw [hemp, sum_empty]

  let g := (plan hd Q ε h).block.g
  let spanK := D0.span d (D0.small hd ε) + 2 * g + 4
  let padB := G + spanK * k + l + (g + 1)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (hslice k l G)
    (Real.exp_pos (2 * D0.small hd ε * ((padB + 1 : ℕ) : ℝ))).le).trans_eq ?_)
  · rw [Finset.mul_sum]
    refine le_of_eq (sum_congr rfl fun xI hxI => ?_)
    obtain ⟨_, hk', hl', hG'⟩ := mem_filter.mp hxI
    unfold pad
    dsimp only
    rw [hk', hl', hG']
    rfl
  · by_cases hk : 1 ≤ k
    · have hexp : Real.exp (2 * D0.small hd ε * ((padB + 1 : ℕ) : ℝ)) =
          Real.exp (2 * D0.small hd ε * ((g + 1 + 1 : ℕ) : ℝ)) *
          Real.exp (2 * D0.small hd ε * (spanK : ℝ)) ^ k *
          Real.exp (2 * D0.small hd ε) ^ l * Real.exp (2 * D0.small hd ε) ^ G := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
          ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        simp only [padB, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
        ring
      rw [if_pos hk, if_pos hk, hexp]
      change _ = optPref hd ε h * Real.exp (2 * D0.small hd ε * ((g + 1 + 1 : ℕ) : ℝ)) *
        (D0.tube hd ε h * (optDegBase hd ε h * Real.exp (2 * D0.small hd ε * (spanK : ℝ)))) ^ k *
        (optLRate hd ε * Real.exp (2 * D0.small hd ε)) ^ l *
        (optGRate hd ε * Real.exp (2 * D0.small hd ε)) ^ G * F
      simp only [mul_pow]
      ring
    · rw [if_neg hk, if_neg hk, mul_zero]

/-- The full slot sum after weighting each component by its padded support. -/
theorem pad_slot_le (p : Par) (x : Instc d)
    (hr : 1 ≤ p.R) (ht : (plan hd Q ε h).block.g + 1 < x.t)
    (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    {u : U3} (hu : ∀ i, ‖u i‖ ≤ (plan hd Q ε h).K.ρu)
    {zv : ℂ} (hzv : ‖zv‖ ≤ Real.exp (plan hd Q ε h).K.ν)
    (hTube : D0.tube hd ε h * base hd ε h ≤ 1 / 2)
    (j : Fin x.t) (s : Fin d) (t_back : CTerm)
    (S : Finset (P21.Path.Index d x.t × Part d x.t))
    (hS : ∀ xI ∈ S,
      xI.1 ∈ P21.Path.indices (plan hd Q ε h) p x ∅ ∧
      [xI.2] ∈ split (plan hd Q ε h) p x (P21.Path.replayAt (plan hd Q ε h) p x ∅ xI.1) ∧
      [xI.2] ∈ D4.decorate (plan hd Q ε h) p x w [xI.2.hist] ∧
      isOptForePart (plan hd Q ε h) p x xI.2 ∧
      xI.2.recd.base.tmark = j.val ∧
      xI.2.recd.base.tslot = s ∧
      xI.2.recd.base.rows.getLast?.map RowD.term = some t_back) :
    let L₀ := plan hd Q ε h
    ∑ xI ∈ S, Real.exp (2 * D0.small hd ε * (pad hd ε xI.2.recd.base : ℝ)) * ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ ≤
      series hd ε h * L₀.K.ρu *
        Real.exp (D0.tube hd ε h * (foreTermKappa t_back : ℝ)) *
        |altAgy.foreTerm x L₀ w (D6.observed x L₀ p η) (.inr (j.castSucc, s))
          { D4.vacant j.val s .fore with term := t_back }| := by
  classical
  dsimp only
  set F : ℝ := Real.exp (D0.tube hd ε h * (foreTermKappa t_back : ℝ)) *
    |altAgy.foreTerm x (plan hd Q ε h) w (D6.observed x (plan hd Q ε h) p η) (.inr (j.castSucc, s))
      { D4.vacant j.val s .fore with term := t_back }|
  have hF0 : 0 ≤ F := mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  set Kmax : ℕ := S.sup (fun xI => xI.2.recd.base.kDeg) + 1
  set Lmax : ℕ := S.sup (fun xI => xI.2.recd.base.lCont) + 1
  set Gmax : ℕ := S.sup (fun xI => xI.2.recd.base.Gst) + 1
  -- Partition `S` by `(kDeg, lCont, Gst)`
  have hpart : ∑ xI ∈ S, Real.exp (2 * D0.small hd ε * (pad hd ε xI.2.recd.base : ℝ)) * ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ =
      ∑ k ∈ range Kmax, ∑ l ∈ range Lmax, ∑ G ∈ range Gmax,
        ∑ xI ∈ S.filter (fun xI =>
            xI.2.recd.base.kDeg = k ∧ xI.2.recd.base.lCont = l ∧ xI.2.recd.base.Gst = G),
          Real.exp (2 * D0.small hd ε * (pad hd ε xI.2.recd.base : ℝ)) * ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ := by
    let key : P21.Path.Index d x.t × Part d x.t → ℕ × ℕ × ℕ := fun xI =>
      (xI.2.recd.base.kDeg, xI.2.recd.base.lCont, xI.2.recd.base.Gst)
    have hfib := Finset.sum_fiberwise_of_maps_to (s := S)
      (t := (range Kmax) ×ˢ ((range Lmax) ×ˢ (range Gmax))) (g := key)
      (f := fun xI => Real.exp (2 * D0.small hd ε * (pad hd ε xI.2.recd.base : ℝ)) * ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖)
      (fun xI hxI => mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := fun y : P21.Path.Index d x.t × Part d x.t => y.2.recd.base.kDeg) hxI)),
        mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := fun y : P21.Path.Index d x.t × Part d x.t => y.2.recd.base.lCont) hxI)),
          mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := fun y : P21.Path.Index d x.t × Part d x.t => y.2.recd.base.Gst) hxI))⟩⟩)
    rw [← hfib, sum_product]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_product]
    refine sum_congr rfl fun l _ => sum_congr rfl fun G _ => ?_
    refine sum_congr ?_ fun _ _ => rfl
    ext xI; simp [key]
  have hslice := pad_slice_le hd Q ε h p x hr ht w η a hu hzv j s t_back S hS
  -- Sum over `(k, l, G)` via `triple_geom_sum_le`
  rw [hpart]
  refine (sum_le_sum fun k _ => sum_le_sum fun l _ => sum_le_sum fun G _ => hslice k l G).trans ?_
  have hpull :
      ∑ k ∈ range Kmax, ∑ l ∈ range Lmax, ∑ G ∈ range Gmax,
        (if 1 ≤ k then
          pref hd ε h * (D0.tube hd ε h * base hd ε h) ^ k *
            (cont hd ε) ^ l * (gapRate hd ε) ^ G * F
        else 0) =
      pref hd ε h * F *
        ∑ k ∈ range Kmax, ∑ l ∈ range Lmax, ∑ G ∈ range Gmax,
          (if 1 ≤ k then
            (D0.tube hd ε h * base hd ε h) ^ k * (cont hd ε) ^ l * (gapRate hd ε) ^ G
          else 0) := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun G _ => ?_
    by_cases hk : 1 ≤ k
    · simp only [hk, ↓reduceIte]; ring
    · simp only [hk, ↓reduceIte, mul_zero]
  rw [hpull]
  have htrip := triple_geom_sum_le
    (mul_nonneg (D0.tube_pos hd ε h).le (base_nn hd ε h)) hTube
    (mul_pos (optLRate_pos hd ε) (Real.exp_pos _)).le (rates hd ε h).1.1
    (mul_pos (optGRate_pos hd ε) (Real.exp_pos _)).le (rates hd ε h).2.1 Kmax Lmax Gmax
  refine (mul_le_mul_of_nonneg_left htrip (mul_nonneg (pref_pos hd ε h).le hF0)).trans (le_of_eq ?_)
  unfold series F cont gapRate
  change pref hd ε h * _ * _ = _ * D0.tube hd ε h * _ * _
  ring


/-- The same estimate applied directly to the cardinality of a footprint. -/
theorem slot_le (δ : ℝ) (hδ : δ ≤ 2 * D0.small hd ε) (p : Par) (x : Instc d)
    (hr : 1 ≤ p.R) (ht : (plan hd Q ε h).block.g + 1 < x.t)
    (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    {u : U3} (hu : ∀ i, ‖u i‖ ≤ (plan hd Q ε h).K.ρu)
    {zv : ℂ} (hzv : ‖zv‖ ≤ Real.exp (plan hd Q ε h).K.ν)
    (hTube : D0.tube hd ε h * base hd ε h ≤ 1 / 2)
    (j : Fin x.t) (s : Fin d) (t_back : CTerm)
    (S : Finset (P21.Path.Index d x.t × Part d x.t))
    (hS : ∀ xI ∈ S,
      xI.1 ∈ P21.Path.indices (plan hd Q ε h) p x ∅ ∧
      [xI.2] ∈ split (plan hd Q ε h) p x (P21.Path.replayAt (plan hd Q ε h) p x ∅ xI.1) ∧
      [xI.2] ∈ D4.decorate (plan hd Q ε h) p x w [xI.2.hist] ∧
      isOptForePart (plan hd Q ε h) p x xI.2 ∧
      xI.2.recd.base.tmark = j.val ∧
      xI.2.recd.base.tslot = s ∧
      xI.2.recd.base.rows.getLast?.map RowD.term = some t_back) :
    let L₀ := plan hd Q ε h
    ∑ xI ∈ S, Real.exp (δ * ((footprint' (plan hd Q ε h) x [xI.2]).card : ℝ)) * ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ ≤
      series hd ε h * L₀.K.ρu *
        Real.exp (D0.tube hd ε h * (foreTermKappa t_back : ℝ)) *
        |altAgy.foreTerm x L₀ w (D6.observed x L₀ p η) (.inr (j.castSucc, s))
          { D4.vacant j.val s .fore with term := t_back }| := by
  refine le_trans ?_ (pad_slot_le hd Q ε h p x hr ht w η a hu hzv hTube j s t_back S hS)
  refine sum_le_sum fun xI hxI => ?_
  obtain ⟨hidx, hsp, hdec, hof, _, _, _⟩ := hS xI hxI
  have hf : (footprint' (plan hd Q ε h) x [xI.2]).card ≤ pad hd ε xI.2.recd.base :=
    footprint_le hd Q ε h p x hr w hidx hsp hdec hof
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul hδ (Nat.cast_le.mpr hf) (Nat.cast_nonneg _) (by have := D0.small_pos hd h; positivity))) (norm_nonneg _)

private theorem tube_small (Hcap : D0.tube hd ε h ≤ Issuer.cap hd ε h) :
    D0.tube hd ε h ≤ 1 / 2 ∧ D0.small hd ε ≤ 1 / 64 := by
  have hcap : D0.tube hd ε h ≤ 1 / (2 * (1 + |Rates.degree hd ε 1|)) :=
    (Hcap).trans ((min_le_right _ _).trans (min_le_left _ _))
  have he := D0.small_le_early hd h
  have hm : D0.early hd ε ≤ (1 - thetaW d * Real.sqrt d) / 64 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨hcap.trans ?_, ?_⟩
  · exact one_div_le_one_div_of_le (by norm_num) (by linarith only [abs_nonneg (Rates.degree hd ε 1)])
  · linarith only [he, hm, mul_nonneg (thetaW_pos hd).le (Real.sqrt_nonneg (d : ℝ))]

theorem base_le (Hcap : D0.tube hd ε h ≤ Issuer.cap hd ε h) : base hd ε h ≤ Rates.degree hd ε 1 := by
  obtain ⟨ht, hsm⟩ := tube_small hd ε h Hcap
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hs := optTilt_pos hd ε
  have hs1 := sub_pos.mpr (optTilt_lt_one hd ε h)
  have hB : 0 ≤ ((d : ℝ) - 1) * |D0.proj5 hd ε| :=
    mul_nonneg (sub_nonneg.mpr hd') (abs_nonneg _)
  unfold base optDegBase Rates.degree
  dsimp only
  rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have h0 : D0.tube hd ε h + 2 * D0.small hd ε ≤ 1 := by linarith only [ht, hsm]
  have h1 := mul_le_mul_of_nonneg_right h0 (Nat.cast_nonneg (α := ℝ) (D0.span d (D0.small hd ε) + 2 * D0.gap d (D0.small hd ε) + 4))
  linarith only [h1, ht]

theorem pref_le (Hcap : D0.tube hd ε h ≤ Issuer.cap hd ε h) : 4 * pref hd ε h ≤ Rates.pref hd ε 1 := by
  obtain ⟨ht, hsm⟩ := tube_small hd ε h Hcap
  have hs1 := sub_pos.mpr (optTilt_lt_one hd ε h)
  let g := D0.gap d (D0.small hd ε)
  have hg₀ : 6 ≤ g := by unfold g D0.gap; exact le_max_left _ _
  have hg : (6 : ℝ) ≤ g := by exact_mod_cast hg₀
  have h4 : (4 : ℝ) ≤ Real.exp 3 := by linarith only [Real.add_one_le_exp 3]
  have hn := mul_nonneg (optPref_pos hd ε h).le
    (Real.exp_pos (2 * D0.small hd ε * ((g + 1 + 1 : ℕ) : ℝ))).le
  refine le_trans (mul_le_mul_of_nonneg_right h4 hn) ?_
  unfold pref optPref Rates.pref
  dsimp only
  rw [mul_assoc _ (Real.exp _) (Real.exp _), mul_left_comm, ← Real.exp_add, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have ht' := mul_le_mul_of_nonneg_right ht (show (0 : ℝ) ≤ g by positivity)
  have hs' := mul_le_mul_of_nonneg_right hsm (show (0 : ℝ) ≤ g by positivity)
  simp only [Nat.cast_add, Nat.cast_one]
  unfold g at *
  linarith only [ht, hsm, hg, ht', hs']

theorem tube_base (Hcap : D0.tube hd ε h ≤ Issuer.cap hd ε h) : D0.tube hd ε h * base hd ε h ≤ 1 / 2 := by
  have hcap : D0.tube hd ε h ≤ 1 / (2 * (1 + |Rates.degree hd ε 1|)) :=
    (Hcap).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hm := (le_div_iff₀ (by positivity)).mp hcap
  have h1 := (base_le hd ε h Hcap).trans (le_abs_self _)
  have hx := mul_le_mul_of_nonneg_left h1 (D0.tube_pos hd ε h).le
  linarith only [hm, hx, D0.tube_pos hd ε h]

theorem series_le (Hcap : D0.tube hd ε h ≤ Issuer.cap hd ε h) :
    series hd ε h ≤ 2 * Rates.pref hd ε 1 * Rates.degree hd ε 1 *
      (1 - optLRate hd ε)⁻¹ * (1 - optGRate hd ε)⁻¹ := by
  obtain ⟨⟨h₁, hL⟩, ⟨h₂, hG⟩⟩ := rates hd ε h
  have h3 := inv_pos.mpr (sub_pos.mpr h₁)
  have h4 := inv_pos.mpr (sub_pos.mpr h₂)
  have h5 := inv_pos.mpr (sub_pos.mpr (optLRate_lt_one hd ε h))
  have h6 := inv_pos.mpr (sub_pos.mpr (optGRate_lt_one hd ε))
  have h7 := pref_pos hd ε h
  have h8 := base_nn hd ε h
  have h9 := h8.trans (base_le hd ε h Hcap)
  have h10 : 0 ≤ Rates.pref hd ε 1 := le_trans (by positivity) (pref_le hd ε h Hcap)
  unfold series
  calc
    _ ≤ 2 * pref hd ε h * base hd ε h * (2 * (1 - optLRate hd ε)⁻¹) *
        (2 * (1 - optGRate hd ε)⁻¹) := by gcongr
    _ = 2 * (4 * pref hd ε h) * base hd ε h * (1 - optLRate hd ε)⁻¹ *
          (1 - optGRate hd ε)⁻¹ := by ring
    _ ≤ _ := by gcongr; exacts [pref_le hd ε h Hcap, base_le hd ε h Hcap]

theorem n16_le (Hcap : D0.tube hd ε h ≤ Issuer.cap hd ε h) : Real.exp (D0.tube hd ε h) ≤ n16ASumConst hd ε h ∧
    n16ASumConst hd ε h ≤ Rates.levels hd ε h 1 := by
  have hδ : 0 < (D0.stops hd ε h).δW := by
    change 0 < D0.levelRate hd / 16
    exact div_pos (D0.levelRate_pos hd) (by norm_num)
  have hq := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (half_pos hδ)))
  have hq1 := (one_le_inv₀ hq).mpr (sub_le_self _ (Real.exp_pos _).le)
  have ht : D0.tube hd ε h ≤ 1 := (Hcap).trans (min_le_left _ _)
  unfold n16ASumConst Rates.levels
  constructor
  · refine le_trans ?_ (le_max_left _ _)
    refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
    exact le_mul_of_one_le_right (Real.exp_pos _).le hq1
  · exact max_le_max (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr ht) (inv_pos.mpr hq).le)) le_rfl

theorem var_le (Hcap : D0.tube hd ε h ≤ Issuer.cap hd ε h) : (d : ℝ) * series hd ε h * n16ASumConst hd ε h ≤ Rates.pred hd ε h 1 :=
  mul_le_mul (mul_le_mul_of_nonneg_left (series_le hd ε h Hcap) (Nat.cast_nonneg _))
    (n16_le hd ε h Hcap).2 (n16ASumConst_nonneg hd ε h)
    (mul_nonneg (Nat.cast_nonneg _) ((series_nn hd ε h).trans (series_le hd ε h Hcap)))

/-- The permanent collision kernel dominates 50 times the tilted N16E price. -/
theorem price_le (Hcap : D0.tube hd ε h ≤ Issuer.cap hd ε h) : 50 * price hd ε h ≤ Rates.loss hd ε h 1 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : 0 ≤ (d : ℝ) - 1 := by linarith only [hd']
  have hs := series_nn hd ε h
  have hn := (n16_le hd ε h Hcap).1
  have hpf : 0 ≤ Rates.pref hd ε 1 := (show 0 ≤ 4 * pref hd ε h by
    have := pref_pos hd ε h
    positivity).trans (pref_le hd ε h Hcap)
  have hdeg := (base_nn hd ε h).trans (base_le hd ε h Hcap)
  have hn' := (n16ASumConst_nonneg hd ε h).trans (n16_le hd ε h Hcap).2
  let L := (1 - optLRate hd ε)⁻¹
  let G := (1 - optGRate hd ε)⁻¹
  have hL : 0 < L := inv_pos.mpr (sub_pos.mpr (optLRate_lt_one hd ε h))
  have hG : 0 < G := inv_pos.mpr (sub_pos.mpr (optGRate_lt_one hd ε))
  let g := D0.gap d (D0.small hd ε)
  let k := D0.span d (D0.small hd ε) + 2 * g + 4
  let K := Rates.degree hd ε 1 *
    (8 * (k : ℝ) * L * G + 4 * L ^ 2 * G + 4 * L * G ^ 2 +
      2 * (4 * (g : ℝ) + 1) * L * G)
  have hk : 50 * Rates.degree hd ε 1 * L * G ≤ K := by
    have hg₀ : 6 ≤ g := by unfold g D0.gap; exact le_max_left _ _
    have hg : (6 : ℝ) ≤ g := by exact_mod_cast hg₀
    have h50 : 50 ≤ 2 * (4 * (g : ℝ) + 1) := by linarith only [hg]
    calc
      _ = Rates.degree hd ε 1 * (50 * L * G) := by ring
      _ ≤ Rates.degree hd ε 1 * (2 * (4 * (g : ℝ) + 1) * L * G) := by gcongr
      _ ≤ K := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hdeg
  have hc : 1 ≤ SCB25.cPiB25 d := by
    unfold SCB25.cPiB25
    exact_mod_cast (by omega : 1 ≤ 2 + SCB25.piCountCK d)
  have hsq : 1 ≤ Real.sqrt (2 * SCB25.cPiB25 d * (D0.envelope hd ε h + 1)) :=
    Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hc)
      (le_add_of_nonneg_left (D0.envelope_pos hd ε h).le))
  have hsn : 2 * series hd ε h * Real.exp (D0.tube hd ε h) ≤ Rates.pred hd ε h 1 := by
    refine le_trans ?_ (var_le hd ε h Hcap)
    gcongr
  have hK : 0 ≤ K := by unfold K; positivity
  calc
    _ = 25 * ((d : ℝ) - 1) * (2 * series hd ε h * Real.exp (D0.tube hd ε h)) := by
      unfold price; ring
    _ ≤ 25 * ((d : ℝ) - 1) * Rates.pred hd ε h 1 :=
      mul_le_mul_of_nonneg_left hsn (by positivity)
    _ = ((d : ℝ) - 1) * (d : ℝ) * Rates.pref hd ε 1 * Rates.levels hd ε h 1 *
          (50 * Rates.degree hd ε 1 * L * G) * 1 := by
      change 25 * ((d : ℝ) - 1) *
        ((d : ℝ) * (2 * Rates.pref hd ε 1 * Rates.degree hd ε 1 * L * G) *
          Rates.levels hd ε h 1) = _
      ring
    _ ≤ Rates.loss hd ε h 1 := mul_le_mul
      (mul_le_mul_of_nonneg_left hk (by positivity)) hsq zero_le_one (mul_nonneg (by positivity) hK)

/-- With the factor-four transfer to the enlarged score the N16E cost is below χ/400. -/
theorem price_cap (Hcap : D0.tube hd ε h ≤ Issuer.cap hd ε h) :
    4 * (price hd ε h * D0.tube hd ε h) ≤ (D0.tolerance hd ε h).χ / 400 := by
  have hcap := Hcap
  unfold Issuer.cap at hcap
  simp only [le_min_iff] at hcap
  have hh := (le_div_iff₀ (by positivity)).mp hcap.2.2.2
  have hm := mul_le_mul_of_nonneg_left
    ((price_le hd ε h Hcap).trans (le_abs_self _)) (D0.tube_pos hd ε h).le
  linarith only [hh, hm, D0.tube_pos hd ε h]

end CritFPTAS.CA1V2J.P16.P16K3.NormCX.Terminal
end
