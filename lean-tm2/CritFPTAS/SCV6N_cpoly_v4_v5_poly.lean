import CritFPTAS.SCV6Defs

/-!
# SC-V6 node `cpoly_v4_v5_poly`: `(V4)+(V5)` rewrite of `Cpoly` as `pivPoly` of bit degree `≤ (8d+2)R` (`proof/pivots.md:74–78`)
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCV6
namespace N

open Finset AH MvPolynomial

/-! ### Part 1: Degree helpers for `pivPoly` -/

private lemma degreeOf_prod_le {σ R : Type*} [CommSemiring R] [DecidableEq σ]
    {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ R) (q : σ) :
    (∏ i ∈ s, f i).degreeOf q ≤ ∑ i ∈ s, (f i).degreeOf q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.degreeOf_mul_le q _ _).trans (Nat.add_le_add_left ih _)

private lemma degreeOf_sub_le {σ R : Type*} [CommRing R] [DecidableEq σ]
    (p₁ p₂ : MvPolynomial σ R) (q : σ) :
    (p₁ - p₂).degreeOf q ≤ max (p₁.degreeOf q) (p₂.degreeOf q) := by
  rw [sub_eq_add_neg]
  refine (MvPolynomial.degreeOf_add_le q p₁ (-p₂)).trans ?_
  have hneg : (-p₂).degreeOf q ≤ p₂.degreeOf q := by
    rw [neg_eq_neg_one_mul, show (-1 : MvPolynomial σ R) = MvPolynomial.C (-1 : R) by simp]
    exact (MvPolynomial.degreeOf_mul_le q _ _).trans (by rw [MvPolynomial.degreeOf_C, zero_add])
  exact max_le_max le_rfl hneg

private lemma degreeOf_winMonom_le (t R : ℕ) (k : Fin t) (q : Fin (t + R)) :
    (winMonom t R k).degreeOf q ≤ if k.1 ≤ q.1 ∧ q.1 < k.1 + R then 1 else 0 := by
  unfold winMonom
  refine (degreeOf_prod_le univ _ q).trans ?_
  have hX : ∀ r : Fin R, (MvPolynomial.X (R := ℂ) (⟨k.1 + r.1, by omega⟩ : Fin (t + R))).degreeOf q =
      if k.1 + r.1 = q.1 then 1 else 0 := by
    intro r
    rw [MvPolynomial.degreeOf_X]
    simp [Fin.ext_iff, eq_comm]
  simp_rw [hX]
  split_ifs with hkq
  · set r0 : Fin R := ⟨q.1 - k.1, by omega⟩
    rw [Finset.sum_eq_single r0]
    · rw [if_pos (by dsimp only [r0]; omega)]
    · intro r _ hr
      have hne : k.1 + r.1 ≠ q.1 := by
        intro heq; apply hr; ext; simp [r0]; omega
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ r0) h
  · rw [Finset.sum_eq_zero]
    intro r _
    have hne : k.1 + r.1 ≠ q.1 := by intro heq; exact hkq ⟨by omega, by omega⟩
    simp [hne]

private lemma degreeOf_maskSpinP_le (t R : ℕ) (k : Fin t) (Ik : Bool) (q : Fin (t + R)) :
    (maskSpinP t R k Ik).degreeOf q ≤ if k.1 ≤ q.1 ∧ q.1 < k.1 + R then 1 else 0 := by
  unfold maskSpinP
  refine (MvPolynomial.degreeOf_mul_le q _ _).trans ?_
  rw [MvPolynomial.degreeOf_C, add_zero]
  refine (degreeOf_sub_le 1 (winMonom t R k) q).trans ?_
  have h1 : (1 : MvPolynomial (Fin (t + R)) ℂ).degreeOf q = 0 := by
    rw [show (1 : MvPolynomial (Fin (t + R)) ℂ) = MvPolynomial.C 1 by simp, MvPolynomial.degreeOf_C]
  rw [h1, Nat.zero_max]
  exact degreeOf_winMonom_le t R k q

private lemma degreeOf_ordFacP_le (d t R : ℕ) (k : Fin t) (Ik σi : Bool) (Di Ei : ℝ)
    (x y : ℂ) (q : Fin (t + R)) :
    (ordFacP d (winMonom t R k) Ik σi Di Ei x y).degreeOf q ≤
      if k.1 ≤ q.1 ∧ q.1 < k.1 + R then 1 else 0 := by
  unfold ordFacP
  dsimp only
  have h1 : (1 : MvPolynomial (Fin (t + R)) ℂ).degreeOf q = 0 := by
    rw [show (1 : MvPolynomial (Fin (t + R)) ℂ) = MvPolynomial.C 1 by simp, MvPolynomial.degreeOf_C]
  refine (MvPolynomial.degreeOf_add_le q 1 _).trans ?_
  rw [h1, Nat.zero_max]
  refine (MvPolynomial.degreeOf_mul_le q _ _).trans ?_
  rw [MvPolynomial.degreeOf_C, add_zero]
  refine (MvPolynomial.degreeOf_add_le q _ _).trans ?_
  rw [MvPolynomial.degreeOf_C, Nat.zero_max]
  refine (MvPolynomial.degreeOf_mul_le q _ _).trans ?_
  rw [MvPolynomial.degreeOf_C, zero_add]
  refine (degreeOf_sub_le 1 (winMonom t R k) q).trans ?_
  rw [h1, Nat.zero_max]
  exact degreeOf_winMonom_le t R k q

private lemma degreeOf_sideFacP_le (d t R : ℕ) (k : Fin t) (Ik : Bool)
    (σP : MvPolynomial (Fin (t + R)) ℂ) (D E x y : ℂ) (q : Fin (t + R)) :
    (sideFacP d (winMonom t R k) (maskSpinP t R k Ik) σP D E x y).degreeOf q ≤
      (if k.1 ≤ q.1 ∧ q.1 < k.1 + R then 2 else 0) + σP.degreeOf q := by
  unfold sideFacP
  dsimp only
  have h1 : (1 : MvPolynomial (Fin (t + R)) ℂ).degreeOf q = 0 := by
    rw [show (1 : MvPolynomial (Fin (t + R)) ℂ) = MvPolynomial.C 1 by simp, MvPolynomial.degreeOf_C]
  set ind : ℕ := if k.1 ≤ q.1 ∧ q.1 < k.1 + R then 1 else 0
  have hB : (winMonom t R k).degreeOf q ≤ ind := degreeOf_winMonom_le t R k q
  have ha : (maskSpinP t R k Ik).degreeOf q ≤ ind := degreeOf_maskSpinP_le t R k Ik q
  have hL : (winMonom t R k * MvPolynomial.C ((AH.p0 d : ℂ) + (x * D + y * E)) +
      (1 - winMonom t R k) * MvPolynomial.C ((((1 - AH.p0 d)⁻¹ : ℝ) : ℂ) * (x * D + y * E))).degreeOf q ≤ ind := by
    refine (MvPolynomial.degreeOf_add_le q _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.degreeOf_mul_le q _ _).trans (by rw [MvPolynomial.degreeOf_C, add_zero]; exact hB)
    · refine (MvPolynomial.degreeOf_mul_le q _ _).trans ?_
      rw [MvPolynomial.degreeOf_C, add_zero]
      exact (degreeOf_sub_le 1 _ q).trans (by rw [h1, Nat.zero_max]; exact hB)
  have hR : ((MvPolynomial.C (AH.pd d : ℂ) * (1 - maskSpinP t R k Ik) - σP) *
      MvPolynomial.C ((qd d : ℂ)⁻¹)).degreeOf q ≤ ind + σP.degreeOf q := by
    refine (MvPolynomial.degreeOf_mul_le q _ _).trans ?_
    rw [MvPolynomial.degreeOf_C, add_zero]
    refine (degreeOf_sub_le _ σP q).trans (max_le ?_ (Nat.le_add_left _ _))
    refine (MvPolynomial.degreeOf_mul_le q _ _).trans ?_
    rw [MvPolynomial.degreeOf_C, zero_add]
    refine (degreeOf_sub_le 1 _ q).trans ?_
    rw [h1, Nat.zero_max]
    exact ha.trans (Nat.le_add_right _ _)
  refine (MvPolynomial.degreeOf_add_le q 1 _).trans ?_
  rw [h1, Nat.zero_max]
  refine (MvPolynomial.degreeOf_mul_le q _ _).trans ?_
  have h2 : ind + (ind + σP.degreeOf q) = (if k.1 ≤ q.1 ∧ q.1 < k.1 + R then 2 else 0) + σP.degreeOf q := by
    dsimp only [ind]; split_ifs <;> omega
  omega

private lemma card_winSet_le (t R : ℕ) (hR : 1 ≤ R) (q : Fin (t + R)) :
    ((univ : Finset (Fin t)).filter (fun k => k.1 ≤ q.1 ∧ q.1 < k.1 + R)).card ≤ R := by
  let f : Fin t → Fin R := fun k => if h : k.1 ≤ q.1 ∧ q.1 < k.1 + R then ⟨q.1 - k.1, by omega⟩ else ⟨0, by omega⟩
  have hcard : ((univ : Finset (Fin t)).filter (fun k => k.1 ≤ q.1 ∧ q.1 < k.1 + R)).card ≤
      (univ : Finset (Fin R)).card := by
    refine Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
    intro k1 hk1 k2 hk2 heq
    have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hk1)).2
    have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hk2)).2
    dsimp only [f] at heq
    rw [dif_pos h1, dif_pos h2] at heq
    have hv : q.1 - k1.1 = q.1 - k2.1 := congrArg Fin.val heq
    exact Fin.ext (by omega)
  simpa using hcard

/-! ### Part 2: `chainDensity` congruence and `eval` helpers -/

private lemma cWin_congr (d : ℕ) (a B₁ B₂ : ℕ → ℝ) (k : ℕ)
    (hB : ∀ j ≤ k + 1, B₁ j = B₂ j) : cWin d a B₁ k = cWin d a B₂ k := by
  unfold cWin
  rw [hB (k + 1) le_rfl, hB k (by omega)]
  congr 1
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrk : r < k := Finset.mem_range.1 hr
  rw [hB r (by omega)]
  congr 2
  refine Finset.prod_congr rfl fun j hj => hB j (by have := (Finset.mem_Ioc.1 hj).2; omega)

private lemma chainDensity_congr (d t : ℕ) (ht : 1 ≤ t) (a₁ a₂ B₁ B₂ : ℕ → ℝ)
    (ha : ∀ k < t, a₁ k = a₂ k) (hB : ∀ k < t, B₁ k = B₂ k) :
    chainDensity d t a₁ B₁ = chainDensity d t a₂ B₂ := by
  cases t with
  | zero => omega
  | succ t' =>
    unfold chainDensity
    rw [ha 0 (Nat.succ_pos t'), hB 0 (Nat.succ_pos t')]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    have hk' : k < t' := by have := Finset.mem_range.1 hk; omega
    have hcw : cWin d a₁ B₁ k = cWin d a₂ B₂ k := by
      rw [cWin_congr d a₁ B₁ B₂ k (fun j hj => hB j (by omega))]
      unfold cWin
      congr 1
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr' : r < k := Finset.mem_range.1 hr
      rw [ha r (by omega)]
    rw [hcw, ha k (by omega), ha (k + 1) (by omega)]

private lemma eval_ordFacP (d M : ℕ) (BkP : MvPolynomial (Fin M) ℂ) (Ik σi : Bool)
    (Di Ei : ℝ) (x y : ℂ) (z : Fin M → ℂ) :
    MvPolynomial.eval z (ordFacP d BkP Ik σi Di Ei x y) =
      SCSparse.ellC d (yTildeAt d (MvPolynomial.eval z BkP) Ik Di Ei x y) σi := by
  unfold ordFacP yTildeAt SCSparse.ellC
  simp only [map_add, map_mul, map_sub, map_one, eval_C]
  ring

private lemma eval_sideFacP (d M : ℕ) (BkP akP σP : MvPolynomial (Fin M) ℂ)
    (D E x y : ℂ) (z : Fin M → ℂ) :
    MvPolynomial.eval z (sideFacP d BkP akP σP D E x y) =
      sideFacC d (MvPolynomial.eval z BkP) (MvPolynomial.eval z akP) D E (MvPolynomial.eval z σP) x y := by
  unfold sideFacP sideFacC
  simp only [map_add, map_mul, map_sub, map_one, eval_C]
  ring

private lemma aeval_sideFac_eq_sideFacC {d : ℕ} (Bk ak D E σ : ℝ) (ζ x y : ℂ) :
    AH.evalC3 ζ x y (AH.sideFac (d := d) Bk ak D E σ) =
      sideFacC d (Bk : ℂ) (ak : ℂ) (D : ℂ) (E : ℂ) (σ : ℂ) x y := by
  unfold AH.evalC3 AH.sideFac sideFacC
  simp only [map_add, map_mul, map_one, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Complex.coe_algebraMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  push_cast
  ring

private lemma aeval_bitW_eq (ζ x y : ℂ) (b : Bool) :
    AH.evalC3 ζ x y (AH.bitW b) = if b then ζ else 1 - ζ := by
  cases b <;> simp [AH.evalC3, AH.bitW]

private lemma winB_eq_b2r {t R : ℕ} (β : Fin (t + R) → Bool) (k : Fin t) :
    AH.winB R (AH.boolSeq β) k.1 = AH.b2r (decide (∀ r : Fin R, β ⟨k.1 + r.1, by omega⟩ = true)) := by
  unfold AH.winB
  rw [← Fin.prod_univ_eq_prod_range]
  by_cases hall : ∀ r : Fin R, β ⟨k.1 + r.1, by omega⟩ = true
  · rw [decide_eq_true hall]
    simp only [AH.b2r, ↓reduceIte]
    refine Finset.prod_eq_one fun r _ => ?_
    have hlt : k.1 + r.1 < t + R := by omega
    simp [AH.boolSeq, hlt, hall r]
  · rw [decide_eq_false hall]
    simp only [AH.b2r, Bool.false_eq_true, ↓reduceIte]
    push Not at hall
    obtain ⟨r, hr⟩ := hall
    refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
    have hlt : k.1 + r.1 < t + R := by omega
    simp [AH.boolSeq, hlt, hr]

private lemma eval_winMonom_b2c {t R : ℕ} (β : Fin (t + R) → Bool) (k : Fin t) :
    MvPolynomial.eval (fun q => AH.b2c (β q)) (winMonom t R k) =
      AH.b2c (decide (∀ r : Fin R, β ⟨k.1 + r.1, by omega⟩ = true)) := by
  unfold winMonom
  rw [map_prod]
  simp only [eval_X]
  by_cases hall : ∀ r : Fin R, β ⟨k.1 + r.1, by omega⟩ = true
  · rw [decide_eq_true hall]
    simp only [AH.b2c, ↓reduceIte]
    exact Finset.prod_eq_one fun r _ => by simp [hall r]
  · rw [decide_eq_false hall]
    simp only [AH.b2c, Bool.false_eq_true, ↓reduceIte]
    push Not at hall
    obtain ⟨r, hr⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])

private lemma eval_maskSpinP_b2c {t R : ℕ} (β : Fin (t + R) → Bool) (I_piv : Fin t → Bool) (k : Fin t) :
    MvPolynomial.eval (fun q => AH.b2c (β q)) (maskSpinP t R k (I_piv k)) =
      AH.b2c (!(decide (∀ r : Fin R, β ⟨k.1 + r.1, by omega⟩ = true)) && I_piv k) := by
  unfold maskSpinP
  rw [map_mul, map_sub, map_one, eval_C, eval_winMonom_b2c]
  cases decide (∀ r : Fin R, β ⟨k.1 + r.1, by omega⟩ = true) <;> cases I_piv k <;> simp [AH.b2c]

private lemma pivPoly_degreeOf_le {d m t R : ℕ} (hd : 2 ≤ d) (hR : 1 ≤ R)
    {V : Type*} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (Qd : AH.Quadrature d m) (ht : 1 ≤ t) (w : Word d t) (ρ : Fin t → Fin m) (Y' : Finset V)
    (hpiv_inj : Function.Injective (AH.pivAt P w))
    (hpiv_mem : ∀ k : Fin t, AH.pivAt P w k ∈ P.S)
    (hlt : ∀ i ∈ Y', ordOwnerNat P w i < t)
    (hordDeg_le : ∀ k : Fin t, ordDeg P w Y' k ≤ d - 1)
    (hX_ext : SCForest.exX P (SCGreen.barePath P w) ⊆ P.S \ (SCGreen.barePath P w).toFinset)
    (hslot_adj_GS : ∀ (k : Fin t) (s : Fin d) (v : V), AH.slotAt P w k s = some v → v ∈ P.S →
      P.GS.Adj (AH.pivAt P w k) v)
    (hslot_inj_at : ∀ (k : Fin t) (s₁ s₂ : Fin d) (v : V),
      AH.slotAt P w k s₁ = some v → AH.slotAt P w k s₂ = some v → s₁ = s₂)
    (x y : ℂ) (I_piv : Fin t → Bool) (σ_term : Bool) (J : Finset V) (q : Fin (t + R)) :
    (pivPoly P Qd R w ht ρ Y' x y I_piv σ_term J).degreeOf q ≤ bitDegBound d R := by
  set X := SCForest.exX P (SCGreen.barePath P w)
  set Wq : Finset (Fin t) := univ.filter (fun k : Fin t => k.1 ≤ q.1 ∧ q.1 < k.1 + R)
  have hWq_card : Wq.card ≤ R := card_winSet_le t R hR q
  have hind_mem : ∀ k : Fin t, (k.1 ≤ q.1 ∧ q.1 < k.1 + R) ↔ k ∈ Wq := fun k => by
    simp [Wq]
  have h1 : (1 : MvPolynomial (Fin (t + R)) ℂ).degreeOf q = 0 := by
    rw [show (1 : MvPolynomial (Fin (t + R)) ℂ) = MvPolynomial.C 1 by simp, MvPolynomial.degreeOf_C]
  -- 1. Ordinary `Y'` product: `≤ (d - 1) * Wq.card`.
  have hd_Y' : (∏ i ∈ Y', ordFacP d (winMonom t R (ordOwnerFin P w ht i))
      (I_piv (ordOwnerFin P w ht i)) (decide (i ∈ J))
      (SCInterp.dirD P Qd w ρ i) (SCInterp.dirE P Qd w ρ i) x y).degreeOf q ≤ (d - 1) * Wq.card := by
    refine (degreeOf_prod_le Y' _ q).trans ?_
    calc _ ≤ ∑ i ∈ Y', if ordOwnerFin P w ht i ∈ Wq then 1 else 0 := by
          refine Finset.sum_le_sum fun i _ => ?_
          simpa [hind_mem] using degreeOf_ordFacP_le d t R (ordOwnerFin P w ht i) _ _ _ _ x y q
      _ = ∑ k : Fin t, ∑ i ∈ Y'.filter (fun i => ordOwnerFin P w ht i = k),
            if ordOwnerFin P w ht i ∈ Wq then 1 else 0 :=
          (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
      _ = ∑ k : Fin t, if k ∈ Wq then ordDeg P w Y' k else 0 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hfeq : Y'.filter (fun i => ordOwnerFin P w ht i = k) =
              Y'.filter (fun i => ordOwnerNat P w i = k.1) := by
            ext i; simp only [Finset.mem_filter]
            exact and_congr_right fun hi => by unfold ordOwnerFin; rw [dif_pos (hlt i hi), Fin.ext_iff]
          split_ifs with hk
          · rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.1 hi).2, if_pos hk]),
              Finset.sum_const, smul_eq_mul, mul_one, hfeq]; rfl
          · exact Finset.sum_eq_zero fun i hi => by rw [(Finset.mem_filter.1 hi).2, if_neg hk]
      _ = ∑ k ∈ Wq, ordDeg P w Y' k := by
          rw [← Finset.sum_filter]
          congr 1; ext k; simp
      _ ≤ ∑ _k ∈ Wq, (d - 1) := Finset.sum_le_sum fun k _ => hordDeg_le k
      _ = (d - 1) * Wq.card := by simp [Nat.mul_comm]
  -- 2. `excPureP` degree.
  have hd_def : (∏ k : Fin t, (1 + MvPolynomial.C ((((qd d)⁻¹ ^ pivDeficit P w Y' k - 1 : ℝ) : ℂ)) *
      maskSpinP t R k (I_piv k))).degreeOf q ≤ Wq.card := by
    refine (degreeOf_prod_le univ _ q).trans ?_
    calc _ ≤ ∑ k : Fin t, if k ∈ Wq then 1 else 0 := by
          refine Finset.sum_le_sum fun k _ => ?_
          refine (MvPolynomial.degreeOf_add_le q 1 _).trans ?_
          rw [h1, Nat.zero_max]
          refine (MvPolynomial.degreeOf_mul_le q _ _).trans ?_
          rw [MvPolynomial.degreeOf_C, zero_add]
          simpa [hind_mem] using degreeOf_maskSpinP_le t R k (I_piv k) q
      _ = Wq.card := by simp
  have hd_chords : (∏ kk ∈ pivChords P w,
      (1 - maskSpinP t R kk.1 (I_piv kk.1) * maskSpinP t R kk.2 (I_piv kk.2))).degreeOf q ≤
      (d + 1) * Wq.card := by
    refine (degreeOf_prod_le (pivChords P w) _ q).trans ?_
    have hterm : ∀ kk ∈ pivChords P w,
        (1 - maskSpinP t R kk.1 (I_piv kk.1) * maskSpinP t R kk.2 (I_piv kk.2)).degreeOf q ≤
          (if kk.1 ∈ Wq then 1 else 0) + (if kk.2 ∈ Wq then 1 else 0) := by
      intro kk _
      refine (degreeOf_sub_le 1 _ q).trans ?_
      rw [h1, Nat.zero_max]
      refine (MvPolynomial.degreeOf_mul_le q _ _).trans ?_
      exact Nat.add_le_add (by simpa [hind_mem] using degreeOf_maskSpinP_le t R kk.1 (I_piv kk.1) q)
        (by simpa [hind_mem] using degreeOf_maskSpinP_le t R kk.2 (I_piv kk.2) q)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib]
    have h1_eq : ∑ kk ∈ pivChords P w, (if kk.1 ∈ Wq then 1 else 0) =
        ∑ k ∈ Wq, ((pivChords P w).filter (fun kk => kk.1 = k)).card := by
      rw [← Finset.sum_filter]
      have hrew : (pivChords P w).filter (fun kk => kk.1 ∈ Wq) =
          Wq.biUnion (fun k => (pivChords P w).filter (fun kk => kk.1 = k)) := by
        ext kk; simp [and_comm]
      rw [Finset.sum_const, smul_eq_mul, mul_one, hrew, Finset.card_biUnion]
      intro k₁ _ k₂ _ hne
      exact Finset.disjoint_left.2 fun kk h1 h2 =>
        hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
    have h2_eq : ∑ kk ∈ pivChords P w, (if kk.2 ∈ Wq then 1 else 0) =
        ∑ k ∈ Wq, ((pivChords P w).filter (fun kk => kk.2 = k)).card := by
      rw [← Finset.sum_filter]
      have hrew : (pivChords P w).filter (fun kk => kk.2 ∈ Wq) =
          Wq.biUnion (fun k => (pivChords P w).filter (fun kk => kk.2 = k)) := by
        ext kk; simp [and_comm]
      rw [Finset.sum_const, smul_eq_mul, mul_one, hrew, Finset.card_biUnion]
      intro k₁ _ k₂ _ hne
      exact Finset.disjoint_left.2 fun kk h1 h2 =>
        hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
    rw [h1_eq, h2_eq, ← Finset.sum_add_distrib]
    calc _ ≤ ∑ _k ∈ Wq, (d + 1) := by
          refine Finset.sum_le_sum fun k _ => ?_
          set S1 := ((pivChords P w).filter (fun kk => kk.1 = k)).image (fun kk => AH.pivAt P w kk.2)
          set S2 := ((pivChords P w).filter (fun kk => kk.2 = k)).image (fun kk => AH.pivAt P w kk.1)
          have hc1 : S1.card = ((pivChords P w).filter (fun kk => kk.1 = k)).card :=
            Finset.card_image_of_injOn fun a ha b hb heq => by
              have ha1 := (Finset.mem_filter.1 ha).2
              have hb1 := (Finset.mem_filter.1 hb).2
              exact Prod.ext (ha1.trans hb1.symm) (hpiv_inj heq)
          have hc2 : S2.card = ((pivChords P w).filter (fun kk => kk.2 = k)).card :=
            Finset.card_image_of_injOn fun a ha b hb heq => by
              have ha2 := (Finset.mem_filter.1 ha).2
              have hb2 := (Finset.mem_filter.1 hb).2
              exact Prod.ext (hpiv_inj heq) (ha2.trans hb2.symm)
          have hdisj : Disjoint S1 S2 := Finset.disjoint_left.2 fun v hv1 hv2 => by
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv1
            obtain ⟨b, hb, heq⟩ := Finset.mem_image.1 hv2
            have ha' := (Finset.mem_filter.1 (Finset.mem_filter.1 ha).1).2.1
            have hb' := (Finset.mem_filter.1 (Finset.mem_filter.1 hb).1).2.1
            have ha1 := (Finset.mem_filter.1 ha).2
            have hb2 := (Finset.mem_filter.1 hb).2
            have : b.1 = a.2 := hpiv_inj heq
            omega
          have hsub : S1 ∪ S2 ⊆ P.S.filter (fun u => P.GS.Adj (AH.pivAt P w k) u) := by
            intro v hv
            rcases Finset.mem_union.1 hv with h1 | h2
            · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h1
              have ha1 := (Finset.mem_filter.1 ha).2
              have hadj := (Finset.mem_filter.1 (Finset.mem_filter.1 ha).1).2.2
              exact Finset.mem_filter.2 ⟨hpiv_mem a.2, ha1 ▸ hadj⟩
            · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h2
              have hb2 := (Finset.mem_filter.1 hb).2
              have hadj := (Finset.mem_filter.1 (Finset.mem_filter.1 hb).1).2.2
              exact Finset.mem_filter.2 ⟨hpiv_mem b.1, (hb2 ▸ hadj).symm⟩
          rw [← hc1, ← hc2, ← Finset.card_union_of_disjoint hdisj]
          exact (Finset.card_le_card hsub).trans (deg_GS_le P (AH.pivAt P w k))
      _ = (d + 1) * Wq.card := by simp [Nat.mul_comm]
  have hd_term : (∏ k ∈ termPivEdges P w,
      (1 - MvPolynomial.C (AH.b2c σ_term) * maskSpinP t R k (I_piv k))).degreeOf q ≤ Wq.card := by
    refine (degreeOf_prod_le (termPivEdges P w) _ q).trans ?_
    calc _ ≤ ∑ k ∈ termPivEdges P w, if k ∈ Wq then 1 else 0 := by
          refine Finset.sum_le_sum fun k _ => ?_
          refine (degreeOf_sub_le 1 _ q).trans ?_
          rw [h1, Nat.zero_max]
          refine (MvPolynomial.degreeOf_mul_le q _ _).trans ?_
          rw [MvPolynomial.degreeOf_C, zero_add]
          simpa [hind_mem] using degreeOf_maskSpinP_le t R k (I_piv k) q
      _ ≤ ∑ k : Fin t, if k ∈ Wq then 1 else 0 :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = Wq.card := by simp
  have hside_card : ∀ k : Fin t, (AH.sideSlots (AH.letterAt w k)).card = d - 1 := fun k => by
    unfold AH.sideSlots
    have : (univ : Finset (Fin d)).filter (fun s => s ≠ (AH.letterAt w k).1 (AH.letterAt w k).2) =
        univ.erase ((AH.letterAt w k).1 (AH.letterAt w k).2) := by ext s; simp [Finset.mem_erase]
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hd_side_k : ∀ (T : Finset (Fin t × Fin d)),
      (∀ ks ∈ T, ks.2 ∈ AH.sideSlots (AH.letterAt w ks.1)) →
      ∑ ks ∈ T, (if ks.1 ∈ Wq then 2 else 0) ≤ 2 * (d - 1) * Wq.card := by
    intro T hT
    have hsub : T ⊆ univ.filter (fun ks : Fin t × Fin d => ks.2 ∈ AH.sideSlots (AH.letterAt w ks.1)) :=
      fun ks hks => Finset.mem_filter.2 ⟨Finset.mem_univ _, hT ks hks⟩
    calc ∑ ks ∈ T, (if ks.1 ∈ Wq then 2 else 0)
        ≤ ∑ ks ∈ univ.filter (fun ks : Fin t × Fin d => ks.2 ∈ AH.sideSlots (AH.letterAt w ks.1)),
            (if ks.1 ∈ Wq then 2 else 0) := Finset.sum_le_sum_of_subset hsub
      _ = ∑ k : Fin t, ∑ _s ∈ AH.sideSlots (AH.letterAt w k), (if k ∈ Wq then 2 else 0) := by
          rw [Finset.sum_filter, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only; rw [← Finset.sum_filter]; congr 1; ext s; simp
      _ = ∑ k : Fin t, if k ∈ Wq then 2 * (d - 1) else 0 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs <;> simp [hside_card k, Nat.mul_comm]
      _ = ∑ k ∈ Wq, 2 * (d - 1) := by rw [← Finset.sum_filter]; congr 1; ext k; simp
      _ = 2 * (d - 1) * Wq.card := by simp [Nat.mul_comm]
  have hd_pure_slots : (∏ ks ∈ excSideSlotsPure P w Y',
      sideFacP d (winMonom t R ks.1) (maskSpinP t R ks.1 (I_piv ks.1))
        (pureSlotSpinP P w R I_piv σ_term ks.1 ks.2)
        (SCInterp.dirDs Qd ρ ks.1 : ℂ) (SCInterp.dirEs Qd w ρ ks.1 ks.2 : ℂ) x y).degreeOf q ≤
      2 * (d - 1) * Wq.card + (d + 1) * Wq.card := by
    refine (degreeOf_prod_le (excSideSlotsPure P w Y') _ q).trans ?_
    have hterm : ∀ ks ∈ excSideSlotsPure P w Y',
        (sideFacP d (winMonom t R ks.1) (maskSpinP t R ks.1 (I_piv ks.1))
          (pureSlotSpinP P w R I_piv σ_term ks.1 ks.2)
          (SCInterp.dirDs Qd ρ ks.1 : ℂ) (SCInterp.dirEs Qd w ρ ks.1 ks.2 : ℂ) x y).degreeOf q ≤
        (if ks.1 ∈ Wq then 2 else 0) +
          (if ∃ k' ∈ Wq, AH.slotAt P w ks.1 ks.2 = some (AH.pivAt P w k') then 1 else 0) := by
      intro ks _
      refine (degreeOf_sideFacP_le d t R ks.1 (I_piv ks.1) _ _ _ x y q).trans ?_
      refine Nat.add_le_add (by simp [hind_mem]) ?_
      unfold pureSlotSpinP
      cases hsat : AH.slotAt P w ks.1 ks.2 with
      | none => rw [MvPolynomial.degreeOf_zero]; exact Nat.zero_le _
      | some v =>
        dsimp only
        by_cases h1p : ∃ k' : Fin t, AH.pivAt P w k' = v
        · rw [dif_pos h1p]
          refine (degreeOf_maskSpinP_le t R h1p.choose (I_piv h1p.choose) q).trans ?_
          by_cases hm : h1p.choose ∈ Wq
          · rw [if_pos ((hind_mem _).2 hm), if_pos ⟨h1p.choose, hm, congrArg some h1p.choose_spec.symm⟩]
          · rw [if_neg (mt (hind_mem _).1 hm)]; exact Nat.zero_le _
        · rw [dif_neg h1p]
          by_cases h2p : v = SCInterp.termV P w
          · rw [if_pos h2p, MvPolynomial.degreeOf_C]; exact Nat.zero_le _
          · rw [if_neg h2p, MvPolynomial.degreeOf_zero]; exact Nat.zero_le _
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib]
    refine Nat.add_le_add
      (hd_side_k _ fun ks hks => by
        simp only [excSideSlotsPure, excSideSlots, Finset.mem_filter, Finset.mem_univ, true_and] at hks
        exact hks.1.1) ?_
    calc ∑ ks ∈ excSideSlotsPure P w Y',
            (if ∃ k' ∈ Wq, AH.slotAt P w ks.1 ks.2 = some (AH.pivAt P w k') then 1 else 0)
        ≤ ∑ ks : Fin t × Fin d,
            (if ∃ k' ∈ Wq, AH.slotAt P w ks.1 ks.2 = some (AH.pivAt P w k') then 1 else 0) :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ ≤ ∑ ks : Fin t × Fin d,
            ∑ k' ∈ Wq, (if AH.slotAt P w ks.1 ks.2 = some (AH.pivAt P w k') then 1 else 0) := by
          refine Finset.sum_le_sum fun ks _ => ?_
          split_ifs with hex
          · obtain ⟨k', hk', heq⟩ := hex
            calc (1 : ℕ) = (if AH.slotAt P w ks.1 ks.2 = some (AH.pivAt P w k') then 1 else 0) := by simp [heq]
              _ ≤ _ := Finset.single_le_sum
                  (f := fun k' => if AH.slotAt P w ks.1 ks.2 = some (AH.pivAt P w k') then 1 else 0)
                  (fun _ _ => Nat.zero_le _) hk'
          · exact Nat.zero_le _
      _ = ∑ k' ∈ Wq, ((univ : Finset (Fin t × Fin d)).filter
            (fun ks => AH.slotAt P w ks.1 ks.2 = some (AH.pivAt P w k'))).card := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k' _ => by simp
      _ ≤ ∑ _k' ∈ Wq, (d + 1) := by
          refine Finset.sum_le_sum fun k' _ => ?_
          have hinj : ((univ : Finset (Fin t × Fin d)).filter
              (fun ks => AH.slotAt P w ks.1 ks.2 = some (AH.pivAt P w k'))).card ≤
              (P.S.filter (fun u => P.GS.Adj (AH.pivAt P w k') u)).card := by
            refine Finset.card_le_card_of_injOn (fun ks => AH.pivAt P w ks.1) (fun ks hks => ?_)
              (fun a ha b hb heq => ?_)
            · have hsat := (Finset.mem_filter.1 hks).2
              exact Finset.mem_filter.2 ⟨hpiv_mem ks.1, (hslot_adj_GS ks.1 ks.2 _ hsat (hpiv_mem k')).symm⟩
            · have hk : a.1 = b.1 := hpiv_inj heq
              have ha' := (Finset.mem_filter.1 ha).2
              have hb' := (Finset.mem_filter.1 hb).2
              rw [hk] at ha'
              exact Prod.ext hk (hslot_inj_at b.1 a.2 b.2 _ ha' hb')
          exact hinj.trans (deg_GS_le P (AH.pivAt P w k'))
      _ = (d + 1) * Wq.card := by simp [Nat.mul_comm]
  have hd_pure : (excPureP P Qd R w ρ Y' x y I_piv σ_term).degreeOf q ≤
      Wq.card + (d + 1) * Wq.card + Wq.card + (2 * (d - 1) * Wq.card + (d + 1) * Wq.card) := by
    unfold excPureP
    refine (MvPolynomial.degreeOf_mul_le q _ _).trans (Nat.add_le_add ?_ hd_pure_slots)
    refine (MvPolynomial.degreeOf_mul_le q _ _).trans (Nat.add_le_add ?_ hd_term)
    refine (MvPolynomial.degreeOf_mul_le q _ _).trans (Nat.add_le_add ?_ hd_chords)
    refine (MvPolynomial.degreeOf_mul_le q _ _).trans ?_
    rw [MvPolynomial.degreeOf_C, zero_add]
    exact hd_def
  -- 3. `∏ v ∈ X \ Y', excSiteP` degree.
  have hd_sites : (∏ v ∈ X \ Y', excSiteP P Qd R w ρ Y' x y I_piv σ_term v (decide (v ∈ J))).degreeOf q ≤
      (d + 1) * Wq.card + 2 * (d - 1) * Wq.card := by
    refine (degreeOf_prod_le (X \ Y') _ q).trans ?_
    have hsite : ∀ v ∈ X \ Y',
        (excSiteP P Qd R w ρ Y' x y I_piv σ_term v (decide (v ∈ J))).degreeOf q ≤
          (∑ k ∈ univ.filter (fun k : Fin t => P.GS.Adj (AH.pivAt P w k) v),
            if k ∈ Wq then 1 else 0) +
          (∑ ks ∈ excSideSlotsAt P w Y' v, if ks.1 ∈ Wq then 2 else 0) := by
      intro v _
      unfold excSiteP
      refine (MvPolynomial.degreeOf_mul_le q _ _).trans (Nat.add_le_add ?_ ?_)
      · refine (MvPolynomial.degreeOf_mul_le q _ _).trans ?_
        have hconst0 : (1 - if P.GS.Adj (SCInterp.termV P w) v then
            MvPolynomial.C (AH.b2c σ_term * AH.b2c (decide (v ∈ J))) else (0 : MvPolynomial (Fin (t + R)) ℂ)).degreeOf q = 0 := by
          split_ifs
          · have : (1 - MvPolynomial.C (AH.b2c σ_term * AH.b2c (decide (v ∈ J))) :
              MvPolynomial (Fin (t + R)) ℂ) = MvPolynomial.C (1 - AH.b2c σ_term * AH.b2c (decide (v ∈ J))) := by simp
            rw [this, MvPolynomial.degreeOf_C]
          · simp [h1]
        rw [hconst0, zero_add]
        refine (degreeOf_prod_le _ _ q).trans (Finset.sum_le_sum fun k _ => ?_)
        refine (degreeOf_sub_le 1 _ q).trans ?_
        rw [h1, Nat.zero_max]
        refine (MvPolynomial.degreeOf_mul_le q _ _).trans ?_
        rw [MvPolynomial.degreeOf_C, add_zero]
        simpa [hind_mem] using degreeOf_maskSpinP_le t R k (I_piv k) q
      · refine (degreeOf_prod_le _ _ q).trans (Finset.sum_le_sum fun ks _ => ?_)
        refine (degreeOf_sideFacP_le d t R ks.1 (I_piv ks.1) _ _ _ x y q).trans ?_
        rw [MvPolynomial.degreeOf_C, add_zero]
        simp [hind_mem]
    refine (Finset.sum_le_sum hsite).trans ?_
    rw [Finset.sum_add_distrib]
    refine Nat.add_le_add ?_ ?_
    · have hswap : ∑ v ∈ X \ Y', ∑ k ∈ univ.filter (fun k : Fin t => P.GS.Adj (AH.pivAt P w k) v),
            (if k ∈ Wq then 1 else 0) =
          ∑ k ∈ Wq, ((X \ Y').filter (fun v => P.GS.Adj (AH.pivAt P w k) v)).card := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        have h1s : (∑ k : Fin t, ∑ v ∈ X \ Y', if P.GS.Adj (AH.pivAt P w k) v then if k ∈ Wq then 1 else 0 else 0) =
            ∑ k : Fin t, if k ∈ Wq then ((X \ Y').filter (fun v => P.GS.Adj (AH.pivAt P w k) v)).card else 0 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs with hk
          · simp
          · simp
        rw [h1s, ← Finset.sum_filter]
        congr 1; ext k; simp
      rw [hswap]
      calc _ ≤ ∑ _k ∈ Wq, (d + 1) := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hsub : (X \ Y').filter (fun v => P.GS.Adj (AH.pivAt P w k) v) ⊆
                P.S.filter (fun u => P.GS.Adj (AH.pivAt P w k) u) := fun v hv =>
              Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 (hX_ext (Finset.mem_sdiff.1 (Finset.mem_filter.1 hv).1).1)).1,
                (Finset.mem_filter.1 hv).2⟩
            exact (Finset.card_le_card hsub).trans (deg_GS_le P (AH.pivAt P w k))
        _ = (d + 1) * Wq.card := by simp [Nat.mul_comm]
    · have hdisj : Set.PairwiseDisjoint ((X \ Y' : Finset V) : Set V) (fun v => excSideSlotsAt P w Y' v) := by
        intro v1 _ v2 _ hne
        exact Finset.disjoint_left.2 fun ks h1 h2 =>
          hne (Option.some.inj ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2))
      rw [← Finset.sum_biUnion hdisj]
      refine hd_side_k _ fun ks hks => ?_
      obtain ⟨v, -, hv⟩ := Finset.mem_biUnion.1 hks
      simp only [excSideSlotsAt, excSideSlots, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact hv.1.1
  -- Combine all three bounds.
  unfold pivPoly bitDegBound
  change ((∏ i ∈ Y', ordFacP d (winMonom t R (ordOwnerFin P w ht i)) (I_piv (ordOwnerFin P w ht i))
        (decide (i ∈ J)) (SCInterp.dirD P Qd w ρ i) (SCInterp.dirE P Qd w ρ i) x y) *
      excPureP P Qd R w ρ Y' x y I_piv σ_term *
      (∏ v ∈ X \ Y', excSiteP P Qd R w ρ Y' x y I_piv σ_term v (decide (v ∈ J)))).degreeOf q ≤
      (8 * d + 2) * R
  have hm1 := MvPolynomial.degreeOf_mul_le q
    ((∏ i ∈ Y', ordFacP d (winMonom t R (ordOwnerFin P w ht i)) (I_piv (ordOwnerFin P w ht i))
        (decide (i ∈ J)) (SCInterp.dirD P Qd w ρ i) (SCInterp.dirE P Qd w ρ i) x y) *
      excPureP P Qd R w ρ Y' x y I_piv σ_term)
    (∏ v ∈ X \ Y', excSiteP P Qd R w ρ Y' x y I_piv σ_term v (decide (v ∈ J)))
  have hm2 := MvPolynomial.degreeOf_mul_le q
    (∏ i ∈ Y', ordFacP d (winMonom t R (ordOwnerFin P w ht i)) (I_piv (ordOwnerFin P w ht i))
        (decide (i ∈ J)) (SCInterp.dirD P Qd w ρ i) (SCInterp.dirE P Qd w ρ i) x y)
    (excPureP P Qd R w ρ Y' x y I_piv σ_term)
  have hsum_coeff : (d - 1) * Wq.card +
      (Wq.card + (d + 1) * Wq.card + Wq.card + (2 * (d - 1) * Wq.card + (d + 1) * Wq.card)) +
      ((d + 1) * Wq.card + 2 * (d - 1) * Wq.card) ≤ (8 * d + 2) * Wq.card := by
    have : 5 * (d - 1) + 2 + 3 * (d + 1) ≤ 8 * d + 2 := by omega
    have heq : (d - 1) * Wq.card +
        (Wq.card + (d + 1) * Wq.card + Wq.card + (2 * (d - 1) * Wq.card + (d + 1) * Wq.card)) +
        ((d + 1) * Wq.card + 2 * (d - 1) * Wq.card) =
        (5 * (d - 1) + 2 + 3 * (d + 1)) * Wq.card := by ring
    rw [heq]
    exact Nat.mul_le_mul_right Wq.card this
  have hmulR : (8 * d + 2) * Wq.card ≤ (8 * d + 2) * R := Nat.mul_le_mul_left _ hWq_card
  omega

private abbrev winBBool {t R : ℕ} (β : Fin (t + R) → Bool) (k : Fin t) : Bool :=
  decide (∀ r : Fin R, β ⟨k.1 + r.1, by omega⟩ = true)

private def mkKP {V : Type*} [Fintype V] [DecidableEq V] {d t : ℕ}
    (P : DirectedProblem V d) (w : Word d t) (a : Fin t → Bool) (σ_term : Bool) (J : Finset V) :
    Finset V :=
  ((univ.filter (fun k : Fin t => a k = true)).image (AH.pivAt P w)) ∪
    (if σ_term then {SCInterp.termV P w} else ∅) ∪ J

private def IndepTP {V : Type*} [Fintype V] [DecidableEq V] {d t : ℕ}
    (P : DirectedProblem V d) (w : Word d t) (ht : 1 ≤ t) (Y' : Finset V)
    (a : Fin t → Bool) (σ_term : Bool) (J : Finset V) : Prop :=
  (∀ k : Fin (t - 1), ¬ (a ⟨k.1, by omega⟩ = true ∧ a ⟨k.1 + 1, by omega⟩ = true)) ∧
  (∀ kk ∈ pivChords P w, ¬ (a kk.1 = true ∧ a kk.2 = true)) ∧
  (∀ k ∈ termPivEdges P w, ¬ (σ_term = true ∧ a k = true)) ∧
  (∀ i ∈ Y', ¬ (a (ordOwnerFin P w ht i) = true ∧ i ∈ J)) ∧
  (∀ v ∈ SCForest.exX P (SCGreen.barePath P w) \ Y',
    (P.GS.Adj (SCInterp.termV P w) v → ¬ (σ_term = true ∧ v ∈ J)) ∧
    ∀ k : Fin t, P.GS.Adj (AH.pivAt P w k) v → ¬ (a k = true ∧ v ∈ J))

private lemma cpoly_indep_decomp {V : Type*} [Fintype V] [DecidableEq V] {d t : ℕ}
    (P : DirectedProblem V d) (w : Word d t) (ht : 1 ≤ t) (Y' : Finset V)
    [∀ a σ J, Decidable (IndepTP P w ht Y' a σ J)]
    (hY'ord : Y' ⊆ SCInterp.ordRoots P w)
    (hY'X : Y' ⊆ SCForest.exX P (SCGreen.barePath P w))
    (hpiv_inj : Function.Injective (AH.pivAt P w))
    (hterm_not : SCInterp.termV P w ∉ univ.image (AH.pivAt P w))
    (hvs_eq : (SCGreen.barePath P w).toFinset = insert (SCInterp.termV P w) (univ.image (AH.pivAt P w)))
    (hconsec : ∀ k : Fin (t - 1), P.GS.Adj (AH.pivAt P w ⟨k.1, by omega⟩) (AH.pivAt P w ⟨k.1 + 1, by omega⟩))
    (hadj_iff : ∀ i ∈ Y', ∀ v ∈ (SCGreen.barePath P w).toFinset,
      P.GS.Adj v i ↔ v = AH.pivAt P w (ordOwnerFin P w ht i))
    (hpiv_mem : ∀ k : Fin t, AH.pivAt P w k ∈ P.S)
    (hterm_mem : SCInterp.termV P w ∈ P.S)
    (hX_ext : SCForest.exX P (SCGreen.barePath P w) ⊆ P.S \ (SCGreen.barePath P w).toFinset) :
    (∀ (a : Fin t → Bool) (σ_term : Bool) (J : Finset V), J ⊆ P.S \ (SCGreen.barePath P w).toFinset →
      ∀ k : Fin t, AH.pivAt P w k ∈ mkKP P w a σ_term J ↔ a k = true) ∧
    (∀ (a : Fin t → Bool) (σ_term : Bool) (J : Finset V), J ⊆ P.S \ (SCGreen.barePath P w).toFinset →
      (SCInterp.termV P w ∈ mkKP P w a σ_term J ↔ σ_term = true)) ∧
    (∀ (a : Fin t → Bool) (σ_term : Bool) (J : Finset V), J ⊆ P.S \ (SCGreen.barePath P w).toFinset →
      ∀ v : V, v ∉ (SCGreen.barePath P w).toFinset → (v ∈ mkKP P w a σ_term J ↔ v ∈ J)) ∧
    (∀ (a : Fin t → Bool) (σ_term : Bool) (J : Finset V), J ⊆ P.S \ (SCGreen.barePath P w).toFinset →
      (mkKP P w a σ_term J).card =
        (univ.filter (fun k : Fin t => a k = true)).card + (if σ_term then 1 else 0) + J.card) ∧
    (∀ F_K : Finset V → ℂ,
      ∑ K ∈ indepSets P.G P.S, F_K K =
        ∑ a : Fin t → Bool, ∑ σ_term : Bool,
          ∑ J ∈ indepSets (SCForest.exH P (SCGreen.barePath P w)) (P.S \ (SCGreen.barePath P w).toFinset),
            if IndepTP P w ht Y' a σ_term J then F_K (mkKP P w a σ_term J) else 0) := by
  set l := SCGreen.barePath P w
  set vs := l.toFinset
  set H := SCForest.exH P l
  set X := SCForest.exX P l
  have hmkK_piv : ∀ (a : Fin t → Bool) (σ_term : Bool) (J : Finset V), J ⊆ P.S \ vs →
      ∀ k : Fin t, AH.pivAt P w k ∈ mkKP P w a σ_term J ↔ a k = true := by
    intro a σ_term J hJ k
    simp only [mkKP, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ((⟨k', hk', heq⟩ | ht_mem) | hJ_mem)
      · rw [← hpiv_inj heq]; exact hk'
      · split_ifs at ht_mem with hst'
        · rw [Finset.mem_singleton] at ht_mem
          exact absurd (Finset.mem_image.2 ⟨k, Finset.mem_univ _, ht_mem⟩) hterm_not
        · exact absurd ht_mem (Finset.notMem_empty _)
      · exfalso; apply (Finset.mem_sdiff.1 (hJ hJ_mem)).2
        rw [hvs_eq]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k))
    · intro hak; exact Or.inl (Or.inl ⟨k, hak, rfl⟩)
  have hmkK_term : ∀ (a : Fin t → Bool) (σ_term : Bool) (J : Finset V), J ⊆ P.S \ vs →
      (SCInterp.termV P w ∈ mkKP P w a σ_term J ↔ σ_term = true) := by
    intro a σ_term J hJ
    simp only [mkKP, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ((⟨k', -, heq⟩ | ht_mem) | hJ_mem)
      · exact absurd (Finset.mem_image.2 ⟨k', Finset.mem_univ _, heq⟩) hterm_not
      · cases σ_term <;> simp at ht_mem ⊢
      · exfalso; apply (Finset.mem_sdiff.1 (hJ hJ_mem)).2
        rw [hvs_eq]; exact Finset.mem_insert_self _ _
    · intro hst'; subst hst'; exact Or.inl (Or.inr (by simp))
  have hmkK_ext : ∀ (a : Fin t → Bool) (σ_term : Bool) (J : Finset V), J ⊆ P.S \ vs →
      ∀ v : V, v ∉ vs → (v ∈ mkKP P w a σ_term J ↔ v ∈ J) := by
    intro a σ_term J _ v hv
    simp only [mkKP, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ((⟨k', -, rfl⟩ | ht_mem) | hJ_mem)
      · exact absurd (by rw [hvs_eq]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k'))) hv
      · split_ifs at ht_mem
        · rw [Finset.mem_singleton] at ht_mem
          exact absurd (by rw [ht_mem, hvs_eq]; exact Finset.mem_insert_self _ _) hv
        · exact absurd ht_mem (Finset.notMem_empty _)
      · exact hJ_mem
    · exact Or.inr
  have hmkK_card : ∀ (a : Fin t → Bool) (σ_term : Bool) (J : Finset V), J ⊆ P.S \ vs →
      (mkKP P w a σ_term J).card =
        (univ.filter (fun k : Fin t => a k = true)).card + (if σ_term then 1 else 0) + J.card := by
    intro a σ_term J hJ
    have hd1 : Disjoint ((univ.filter (fun k : Fin t => a k = true)).image (AH.pivAt P w))
        (if σ_term then {SCInterp.termV P w} else ∅) := by
      refine Finset.disjoint_left.2 fun v hv1 hv2 => ?_
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hv1
      split_ifs at hv2
      · rw [Finset.mem_singleton] at hv2
        exact hterm_not (Finset.mem_image.2 ⟨k, Finset.mem_univ _, hv2⟩)
      · exact Finset.notMem_empty _ hv2
    have hd2 : Disjoint (((univ.filter (fun k : Fin t => a k = true)).image (AH.pivAt P w)) ∪
        (if σ_term then {SCInterp.termV P w} else ∅)) J := by
      refine Finset.disjoint_left.2 fun v hv1 hv2 => ?_
      apply (Finset.mem_sdiff.1 (hJ hv2)).2
      rw [hvs_eq]
      rcases Finset.mem_union.1 hv1 with h1 | h2
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 h1
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k))
      · split_ifs at h2
        · rw [Finset.mem_singleton] at h2; rw [h2]; exact Finset.mem_insert_self _ _
        · exact absurd h2 (Finset.notMem_empty _)
    dsimp only [mkKP]
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_image_of_injective _ hpiv_inj]
    cases σ_term <;> simp
  have hmkK_indep_iff : ∀ (a : Fin t → Bool) (σ_term : Bool) (J : Finset V),
      J ∈ indepSets H (P.S \ vs) → (mkKP P w a σ_term J ∈ indepSets P.G P.S ↔ IndepTP P w ht Y' a σ_term J) := by
    intro a σ_term J hJ
    obtain ⟨hJsub, hJind⟩ := SCClock.mem_indepSets.1 hJ
    have hKsub : mkKP P w a σ_term J ⊆ P.S := by
      intro v hv
      rcases Finset.mem_union.1 hv with h1 | h2
      · rcases Finset.mem_union.1 h1 with h11 | h12
        · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 h11; exact hpiv_mem k
        · split_ifs at h12
          · rw [Finset.mem_singleton] at h12; rw [h12]; exact hterm_mem
          · exact absurd h12 (Finset.notMem_empty _)
      · exact (Finset.mem_sdiff.1 (hJsub h2)).1
    constructor
    · intro hK
      have hKind := (SCClock.mem_indepSets.1 hK).2
      refine ⟨fun k ⟨h1, h2⟩ => ?_, fun kk hkk ⟨h1, h2⟩ => ?_, fun k hk ⟨h1, h2⟩ => ?_,
        fun i hi ⟨h1, h2⟩ => ?_, fun v hv => ⟨fun hadj ⟨h1, h2⟩ => ?_, fun k hadj ⟨h1, h2⟩ => ?_⟩⟩
      · exact hKind _ ((hmkK_piv a σ_term J hJsub _).2 h1) _ ((hmkK_piv a σ_term J hJsub _).2 h2) (hconsec k).1
      · exact hKind _ ((hmkK_piv a σ_term J hJsub _).2 h1) _ ((hmkK_piv a σ_term J hJsub _).2 h2)
          (Finset.mem_filter.1 hkk).2.2.1
      · exact hKind _ ((hmkK_term a σ_term J hJsub).2 h1) _ ((hmkK_piv a σ_term J hJsub _).2 h2)
          (Finset.mem_filter.1 hk).2.1
      · have hpi_vs : AH.pivAt P w (ordOwnerFin P w ht i) ∈ vs := by
          rw [hvs_eq]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        have hadj := (hadj_iff i hi _ hpi_vs).2 rfl
        have hi_nv : i ∉ vs := (Finset.mem_sdiff.1 (hX_ext (hY'X hi))).2
        exact hKind _ ((hmkK_piv a σ_term J hJsub _).2 h1) _ ((hmkK_ext a σ_term J hJsub i hi_nv).2 h2) hadj.1
      · have hv_nv : v ∉ vs := (Finset.mem_sdiff.1 (hX_ext (Finset.mem_sdiff.1 hv).1)).2
        exact hKind _ ((hmkK_term a σ_term J hJsub).2 h1) _ ((hmkK_ext a σ_term J hJsub v hv_nv).2 h2) hadj.1
      · have hv_nv : v ∉ vs := (Finset.mem_sdiff.1 (hX_ext (Finset.mem_sdiff.1 hv).1)).2
        exact hKind _ ((hmkK_piv a σ_term J hJsub _).2 h1) _ ((hmkK_ext a σ_term J hJsub v hv_nv).2 h2) hadj.1
    · intro hT
      refine SCClock.mem_indepSets.2 ⟨hKsub, fun u hu v hv hadj => ?_⟩
      have hGS : P.GS.Adj u v := ⟨hadj, hKsub hu, hKsub hv⟩
      have mem_cases : ∀ z ∈ mkKP P w a σ_term J,
          (∃ k : Fin t, z = AH.pivAt P w k ∧ a k = true) ∨
          (z = SCInterp.termV P w ∧ σ_term = true) ∨
          (z ∈ J) := by
        intro z hz
        rcases Finset.mem_union.1 hz with h1 | h2
        · rcases Finset.mem_union.1 h1 with h11 | h12
          · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 h11
            exact Or.inl ⟨k, rfl, (Finset.mem_filter.1 hk).2⟩
          · split_ifs at h12 with hst'
            · exact Or.inr (Or.inl ⟨Finset.mem_singleton.1 h12, hst'⟩)
            · exact absurd h12 (Finset.notMem_empty _)
        · exact Or.inr (Or.inr h2)
      have hpiv_J : ∀ (k : Fin t) (z : V), a k = true → z ∈ J → P.GS.Adj (AH.pivAt P w k) z → False := by
        intro k z hak hzJ hGSkz
        have hz_nv : z ∉ vs := (Finset.mem_sdiff.1 (hJsub hzJ)).2
        have hk_vs : AH.pivAt P w k ∈ vs := by
          rw [hvs_eq]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k))
        have hzX : z ∈ X := Finset.mem_filter.2 ⟨Finset.mem_univ _, hz_nv, AH.pivAt P w k, hk_vs, hGSkz⟩
        by_cases hzY' : z ∈ Y'
        · have heq := hpiv_inj ((hadj_iff z hzY' _ hk_vs).1 hGSkz)
          exact hT.2.2.2.1 z hzY' ⟨heq ▸ hak, hzJ⟩
        · exact (hT.2.2.2.2 z (Finset.mem_sdiff.2 ⟨hzX, hzY'⟩)).2 k hGSkz ⟨hak, hzJ⟩
      have hterm_J : ∀ (z : V), σ_term = true → z ∈ J → P.GS.Adj (SCInterp.termV P w) z → False := by
        intro z hst' hzJ hGStz
        have hz_nv : z ∉ vs := (Finset.mem_sdiff.1 (hJsub hzJ)).2
        have ht_vs : SCInterp.termV P w ∈ vs := by rw [hvs_eq]; exact Finset.mem_insert_self _ _
        have hzX : z ∈ X := Finset.mem_filter.2 ⟨Finset.mem_univ _, hz_nv, SCInterp.termV P w, ht_vs, hGStz⟩
        by_cases hzY' : z ∈ Y'
        · exact (Finset.mem_filter.1 (hY'ord hzY')).2.2 hGStz
        · exact (hT.2.2.2.2 z (Finset.mem_sdiff.2 ⟨hzX, hzY'⟩)).1 hGStz ⟨hst', hzJ⟩
      rcases mem_cases u hu with ⟨k1, rfl, ha1⟩ | ⟨rfl, hst1⟩ | huJ <;>
        rcases mem_cases v hv with ⟨k2, rfl, ha2⟩ | ⟨rfl, hst2⟩ | hvJ
      · have hne : k1 ≠ k2 := fun h => P.G.loopless.irrefl _ (h ▸ hadj)
        by_cases h12 : k1.1 + 1 = k2.1
        · exact hT.1 ⟨k1.1, by omega⟩ ⟨ha1, by convert ha2 using 2; ext; exact h12⟩
        · by_cases h21 : k2.1 + 1 = k1.1
          · exact hT.1 ⟨k2.1, by omega⟩ ⟨ha2, by convert ha1 using 2; ext; exact h21⟩
          · by_cases hlt12 : k1.1 + 1 < k2.1
            · exact hT.2.1 (k1, k2) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt12, hGS⟩) ⟨ha1, ha2⟩
            · have hlt21 : k2.1 + 1 < k1.1 := by
                have : k1.1 ≠ k2.1 := fun h => hne (Fin.ext h)
                omega
              exact hT.2.1 (k2, k1) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt21, hGS.symm⟩) ⟨ha2, ha1⟩
      · exact hT.2.2.1 k1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hGS.symm⟩) ⟨hst2, ha1⟩
      · exact hpiv_J k1 v ha1 hvJ hGS
      · exact hT.2.2.1 k2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hGS⟩) ⟨hst1, ha2⟩
      · exact P.G.loopless.irrefl _ hadj
      · exact hterm_J v hst1 hvJ hGS
      · exact hpiv_J k2 u ha2 huJ hGS.symm
      · exact hterm_J u hst2 huJ hGS.symm
      · exact hJind u huJ v hvJ ⟨hGS, (Finset.mem_sdiff.1 (hJsub huJ)).2, (Finset.mem_sdiff.1 (hJsub hvJ)).2⟩
  refine ⟨hmkK_piv, hmkK_term, hmkK_ext, hmkK_card, fun F_K => ?_⟩
  let dom := ((univ : Finset (Fin t → Bool)) ×ˢ (univ : Finset Bool)) ×ˢ indepSets H (P.S \ vs)
  have hdom_eq : (∑ a : Fin t → Bool, ∑ σ_term : Bool, ∑ J ∈ indepSets H (P.S \ vs),
        if IndepTP P w ht Y' a σ_term J then F_K (mkKP P w a σ_term J) else 0) =
      ∑ p ∈ dom.filter (fun p => IndepTP P w ht Y' p.1.1 p.1.2 p.2), F_K (mkKP P w p.1.1 p.1.2 p.2) := by
    rw [Finset.sum_filter]
    dsimp only [dom]
    rw [Finset.sum_product, Finset.sum_product]
  rw [hdom_eq]
  symm
  refine Finset.sum_bij (fun p _ => mkKP P w p.1.1 p.1.2 p.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    have hp' := Finset.mem_filter.1 hp
    exact (hmkK_indep_iff p.1.1 p.1.2 p.2 (Finset.mem_product.1 hp'.1).2).2 hp'.2
  · intro p1 hp1 p2 hp2 heq
    have hJ1 : p1.2 ⊆ P.S \ vs := (SCClock.mem_indepSets.1 (Finset.mem_product.1 (Finset.mem_filter.1 hp1).1).2).1
    have hJ2 : p2.2 ⊆ P.S \ vs := (SCClock.mem_indepSets.1 (Finset.mem_product.1 (Finset.mem_filter.1 hp2).1).2).1
    have ha : p1.1.1 = p2.1.1 := by
      funext k
      have h1 := hmkK_piv p1.1.1 p1.1.2 p1.2 hJ1 k
      have h2 := hmkK_piv p2.1.1 p2.1.2 p2.2 hJ2 k
      rw [heq] at h1
      have hiff : p1.1.1 k = true ↔ p2.1.1 k = true := h1.symm.trans h2
      cases c1 : p1.1.1 k <;> cases c2 : p2.1.1 k
      · rfl
      · exact absurd (hiff.2 c2) (by simp [c1])
      · exact absurd (hiff.1 c1) (by simp [c2])
      · rfl
    have hst' : p1.1.2 = p2.1.2 := by
      have h1 := hmkK_term p1.1.1 p1.1.2 p1.2 hJ1
      have h2 := hmkK_term p2.1.1 p2.1.2 p2.2 hJ2
      rw [heq] at h1
      have hiff : p1.1.2 = true ↔ p2.1.2 = true := h1.symm.trans h2
      cases c1 : p1.1.2 <;> cases c2 : p2.1.2
      · rfl
      · exact absurd (hiff.2 c2) (by simp [c1])
      · exact absurd (hiff.1 c1) (by simp [c2])
      · rfl
    have hJeq : p1.2 = p2.2 := by
      ext v
      by_cases hv : v ∈ vs
      · exact ⟨fun h => absurd hv (Finset.mem_sdiff.1 (hJ1 h)).2,
               fun h => absurd hv (Finset.mem_sdiff.1 (hJ2 h)).2⟩
      · rw [← hmkK_ext p1.1.1 p1.1.2 p1.2 hJ1 v hv, heq, hmkK_ext p2.1.1 p2.1.2 p2.2 hJ2 v hv]
    exact Prod.ext (Prod.ext ha hst') hJeq
  · intro K hK
    obtain ⟨hKsub, hKind⟩ := SCClock.mem_indepSets.1 hK
    let a0 : Fin t → Bool := fun k => decide (AH.pivAt P w k ∈ K)
    let σ0 : Bool := decide (SCInterp.termV P w ∈ K)
    let J0 : Finset V := K \ vs
    have hJ0_mem : J0 ∈ indepSets H (P.S \ vs) := SCClock.mem_indepSets.2
      ⟨Finset.sdiff_subset_sdiff hKsub subset_rfl,
        fun u hu v hv hadj => hKind u (Finset.mem_sdiff.1 hu).1 v (Finset.mem_sdiff.1 hv).1 hadj.1.1⟩
    have hK_eq : mkKP P w a0 σ0 J0 = K := by
      ext v
      simp only [mkKP, a0, σ0, J0, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, decide_eq_true_eq, Finset.mem_sdiff]
      constructor
      · rintro ((⟨k, hk, rfl⟩ | htm) | ⟨hvK, -⟩)
        · exact hk
        · split_ifs at htm with htK
          · rw [Finset.mem_singleton] at htm; rwa [htm]
          · exact absurd htm (Finset.notMem_empty _)
        · exact hvK
      · intro hvK
        by_cases hvv : v ∈ vs
        · rw [hvs_eq, Finset.mem_insert] at hvv
          rcases hvv with rfl | himg
          · exact Or.inl (Or.inr (by simp [hvK]))
          · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 himg
            exact Or.inl (Or.inl ⟨k, hvK, rfl⟩)
        · exact Or.inr ⟨hvK, hvv⟩
    refine ⟨((a0, σ0), J0), Finset.mem_filter.2 ⟨Finset.mem_product.2
      ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hJ0_mem⟩,
      (hmkK_indep_iff a0 σ0 J0 hJ0_mem).1 (hK_eq.symm ▸ hK)⟩, hK_eq⟩

private lemma cpoly_side_part {V : Type*} [Fintype V] [DecidableEq V] {d m t : ℕ}
    (P : DirectedProblem V d) (Qd : AH.Quadrature d m) (w : Word d t) (ht : 1 ≤ t)
    (ρ : Fin t → Fin m) (Y' : Finset V) (hY'ord : Y' ⊆ SCInterp.ordRoots P w)
    (huniq_slot : ∀ i ∈ Y', ∃! s, s ∈ AH.sideSlots (AH.letterAt w (ordOwnerFin P w ht i)) ∧
      AH.slotAt P w (ordOwnerFin P w ht i) s = some i)
    (slotOf : V → Fin d) (hslotOf : ∀ i (hi : i ∈ Y'), slotOf i = (huniq_slot i hi).choose) :
    (∀ (f : Fin t → Fin d → ℂ),
      (∏ k : Fin t, ∏ s ∈ AH.sideSlots (AH.letterAt w k), f k s) =
        (∏ i ∈ Y', f (ordOwnerFin P w ht i) (slotOf i)) *
        (∏ ks ∈ excSideSlotsPure P w Y', f ks.1 ks.2) *
        (∏ v ∈ SCForest.exX P (SCGreen.barePath P w) \ Y', ∏ ks ∈ excSideSlotsAt P w Y' v, f ks.1 ks.2)) ∧
    (∀ i ∈ Y',
      SCInterp.dirD P Qd w ρ i = SCInterp.dirDs Qd ρ (ordOwnerFin P w ht i) ∧
      SCInterp.dirE P Qd w ρ i = SCInterp.dirEs Qd w ρ (ordOwnerFin P w ht i) (slotOf i)) := by
  set X := SCForest.exX P (SCGreen.barePath P w)
  constructor
  · intro f
    set All := (univ : Finset (Fin t × Fin d)).filter (fun ks => ks.2 ∈ AH.sideSlots (AH.letterAt w ks.1))
    have hAll_prod : (∏ k : Fin t, ∏ s ∈ AH.sideSlots (AH.letterAt w k), f k s) =
        ∏ ks ∈ All, f ks.1 ks.2 := by
      rw [Finset.prod_filter, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun k _ => ?_
      dsimp only; rw [← Finset.prod_filter]; congr 1; ext s; simp
    set OrdSlots := All.filter (fun ks => ∃ i ∈ Y', AH.slotAt P w ks.1 ks.2 = some i)
    have hAll_split1 : All = OrdSlots ∪ excSideSlots P w Y' := by
      ext ks
      simp only [All, OrdSlots, excSideSlots, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h : ∃ i ∈ Y', AH.slotAt P w ks.1 ks.2 = some i
      · simp [h]
      · push Not at h
        have h' : ¬ ∃ i ∈ Y', AH.slotAt P w ks.1 ks.2 = some i := by push Not; exact h
        simp [h']
        exact fun _ => h
    have hdisj1 : Disjoint OrdSlots (excSideSlots P w Y') := Finset.disjoint_left.2 fun ks h1 h2 => by
      obtain ⟨-, i, hi, hsat⟩ := Finset.mem_filter.1 h1
      simp only [excSideSlots, Finset.mem_filter, Finset.mem_univ, true_and] at h2
      exact h2.2 i hi hsat
    have hExc_split : excSideSlots P w Y' =
        excSideSlotsPure P w Y' ∪ (X \ Y').biUnion (fun v => excSideSlotsAt P w Y' v) := by
      ext ks
      simp only [Finset.mem_union, excSideSlotsPure, excSideSlotsAt, Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hks
        by_cases hex : ∃ v ∈ X \ Y', AH.slotAt P w ks.1 ks.2 = some v
        · obtain ⟨v, hv, hsat⟩ := hex
          exact Or.inr ⟨v, hv, hks, hsat⟩
        · push Not at hex
          exact Or.inl ⟨hks, hex⟩
      · rintro (⟨hks, -⟩ | ⟨v, -, hks, -⟩) <;> exact hks
    have hdisj2 : Disjoint (excSideSlotsPure P w Y') ((X \ Y').biUnion (fun v => excSideSlotsAt P w Y' v)) :=
      Finset.disjoint_left.2 fun ks h1 h2 => by
        obtain ⟨v, hv, hks_at⟩ := Finset.mem_biUnion.1 h2
        exact (Finset.mem_filter.1 h1).2 v hv (Finset.mem_filter.1 hks_at).2
    have hdisj_at : Set.PairwiseDisjoint ((X \ Y' : Finset V) : Set V) (fun v => excSideSlotsAt P w Y' v) := by
      intro v1 _ v2 _ hne
      exact Finset.disjoint_left.2 fun ks h1 h2 =>
        hne (Option.some.inj ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2))
    rw [hAll_prod, hAll_split1, Finset.prod_union hdisj1, hExc_split, Finset.prod_union hdisj2,
      Finset.prod_biUnion hdisj_at, ← mul_assoc]
    congr 2
    symm
    refine Finset.prod_bij (fun i _ => (ordOwnerFin P w ht i, slotOf i)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i hi
      rw [hslotOf i hi]
      have hsp := (huniq_slot i hi).choose_spec.1
      exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hsp.1⟩, i, hi, hsp.2⟩
    · intro i1 hi1 i2 hi2 heq
      rw [hslotOf i1 hi1, hslotOf i2 hi2] at heq
      have hk : ordOwnerFin P w ht i1 = ordOwnerFin P w ht i2 := congrArg Prod.fst heq
      have hs : (huniq_slot i1 hi1).choose = (huniq_slot i2 hi2).choose := congrArg Prod.snd heq
      have h1 := (huniq_slot i1 hi1).choose_spec.1.2
      have h2 := (huniq_slot i2 hi2).choose_spec.1.2
      rw [hs] at h1
      rw [hk] at h1
      exact Option.some.inj (h1.symm.trans h2)
    · intro ks hks
      obtain ⟨hAll_ks, i, hi, hsat⟩ := Finset.mem_filter.1 hks
      have hside_ks := (Finset.mem_filter.1 hAll_ks).2
      have hmem : ks.2 ∈ SCInterp.slotsTo P w ks.1 i := Finset.mem_filter.2 ⟨hside_ks, hsat⟩
      have hown : ks.1 = ordOwnerFin P w ht i := by
        have hac : SCInterp.addrCount P w i = 1 := (Finset.mem_filter.1 (hY'ord hi)).2.1
        have hsp := (huniq_slot i hi).choose_spec.1
        have hmem0 : (huniq_slot i hi).choose ∈ SCInterp.slotsTo P w (ordOwnerFin P w ht i) i :=
          Finset.mem_filter.2 hsp
        by_contra hne
        have hle : (SCInterp.slotsTo P w ks.1 i).card +
            (SCInterp.slotsTo P w (ordOwnerFin P w ht i) i).card ≤ SCInterp.addrCount P w i := by
          unfold SCInterp.addrCount
          have hsub : ({ks.1, ordOwnerFin P w ht i} : Finset (Fin t)) ⊆ univ := Finset.subset_univ _
          have hs := Finset.sum_le_sum_of_subset (f := fun k => (SCInterp.slotsTo P w k i).card) hsub
          rwa [Finset.sum_pair hne] at hs
        have hp1 : 0 < (SCInterp.slotsTo P w ks.1 i).card := Finset.card_pos.2 ⟨_, hmem⟩
        have hp2 : 0 < (SCInterp.slotsTo P w (ordOwnerFin P w ht i) i).card := Finset.card_pos.2 ⟨_, hmem0⟩
        omega
      have hs_eq : slotOf i = ks.2 := by
        rw [hslotOf i hi]
        exact ((huniq_slot i hi).choose_spec.2 ks.2 ⟨hown ▸ hside_ks, hown ▸ hsat⟩).symm
      exact ⟨i, hi, Prod.ext hown.symm hs_eq⟩
  · intro i hi
    rw [hslotOf i hi]
    have hsp := (huniq_slot i hi).choose_spec
    have hslots1 : SCInterp.slotsTo P w (ordOwnerFin P w ht i) i = {(huniq_slot i hi).choose} := by
      ext s
      simp only [SCInterp.slotsTo, Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun hs => hsp.2 s hs, fun hs => hs ▸ hsp.1⟩
    have hslots0 : ∀ k : Fin t, k ≠ ordOwnerFin P w ht i → SCInterp.slotsTo P w k i = ∅ := by
      intro k hk
      have hac : SCInterp.addrCount P w i = 1 := (Finset.mem_filter.1 (hY'ord hi)).2.1
      unfold SCInterp.addrCount at hac
      have hle : (SCInterp.slotsTo P w k i).card +
          (SCInterp.slotsTo P w (ordOwnerFin P w ht i) i).card ≤ ∑ j : Fin t, (SCInterp.slotsTo P w j i).card := by
        have hsub : ({k, ordOwnerFin P w ht i} : Finset (Fin t)) ⊆ univ := Finset.subset_univ _
        have hs := Finset.sum_le_sum_of_subset (f := fun j => (SCInterp.slotsTo P w j i).card) hsub
        rwa [Finset.sum_pair hk] at hs
      rw [hslots1, Finset.card_singleton] at hle
      exact Finset.card_eq_zero.1 (by omega)
    constructor
    · unfold SCInterp.dirD
      rw [Finset.sum_eq_single (ordOwnerFin P w ht i) (fun k _ hk => by rw [hslots0 k hk]; simp)
        (fun h => absurd (Finset.mem_univ _) h), hslots1]
      simp
    · unfold SCInterp.dirE
      rw [Finset.sum_eq_single (ordOwnerFin P w ht i) (fun k _ hk => by rw [hslots0 k hk]; simp)
        (fun h => absurd (Finset.mem_univ _) h), hslots1]
      simp

private lemma cpoly_step_a {V : Type*} [Fintype V] [DecidableEq V] {d m t R : ℕ}
    (hd : 2 ≤ d) (hPath : StatLawPathActStmt d)
    (P : DirectedProblem V d) (Qd : AH.Quadrature d m) (w : Word d t) (ht : 1 ≤ t)
    (ρ : Fin t → Fin m) (Y' : Finset V) [∀ a σ J, Decidable (IndepTP P w ht Y' a σ J)]
    (hY'X : Y' ⊆ SCForest.exX P (SCGreen.barePath P w))
    (hlt : ∀ i ∈ Y', ordOwnerNat P w i < t)
    (hordDeg_le : ∀ k : Fin t, ordDeg P w Y' k ≤ d - 1)
    (huniq_slot : ∀ i ∈ Y', ∃! s, s ∈ AH.sideSlots (AH.letterAt w (ordOwnerFin P w ht i)) ∧
      AH.slotAt P w (ordOwnerFin P w ht i) s = some i)
    (hX_ext : SCForest.exX P (SCGreen.barePath P w) ⊆ P.S \ (SCGreen.barePath P w).toFinset)
    (slotOf : V → Fin d) (hslotOf : ∀ i (hi : i ∈ Y'), slotOf i = (huniq_slot i hi).choose)
    (hmkK_piv : ∀ (a : Fin t → Bool) (σ_term : Bool) (J : Finset V), J ⊆ P.S \ (SCGreen.barePath P w).toFinset →
      ∀ k : Fin t, AH.pivAt P w k ∈ mkKP P w a σ_term J ↔ a k = true)
    (hmkK_ext : ∀ (a : Fin t → Bool) (σ_term : Bool) (J : Finset V), J ⊆ P.S \ (SCGreen.barePath P w).toFinset →
      ∀ v : V, v ∉ (SCGreen.barePath P w).toFinset → (v ∈ mkKP P w a σ_term J ↔ v ∈ J))
    (hmkK_card : ∀ (a : Fin t → Bool) (σ_term : Bool) (J : Finset V), J ⊆ P.S \ (SCGreen.barePath P w).toFinset →
      (mkKP P w a σ_term J).card =
        (univ.filter (fun k : Fin t => a k = true)).card + (if σ_term then 1 else 0) + J.card)
    (hside_part : ∀ (f : Fin t → Fin d → ℂ),
      (∏ k : Fin t, ∏ s ∈ AH.sideSlots (AH.letterAt w k), f k s) =
        (∏ i ∈ Y', f (ordOwnerFin P w ht i) (slotOf i)) *
        (∏ ks ∈ excSideSlotsPure P w Y', f ks.1 ks.2) *
        (∏ v ∈ SCForest.exX P (SCGreen.barePath P w) \ Y', ∏ ks ∈ excSideSlotsAt P w Y' v, f ks.1 ks.2))
    (hdir_at : ∀ i ∈ Y',
      SCInterp.dirD P Qd w ρ i = SCInterp.dirDs Qd ρ (ordOwnerFin P w ht i) ∧
      SCInterp.dirE P Qd w ρ i = SCInterp.dirEs Qd w ρ (ordOwnerFin P w ht i) (slotOf i))
    (x y : ℂ) (β : Fin (t + R) → Bool) (a : Fin t → Bool) (σ_term : Bool) (J : Finset V)
    (hJ : J ∈ indepSets (SCForest.exH P (SCGreen.barePath P w)) (P.S \ (SCGreen.barePath P w).toFinset)) :
    (if IndepTP P w ht Y' a σ_term J then
      ((lamc d ^ (mkKP P w a σ_term J).card : ℝ) : ℂ) *
        ((AH.chainDensity d t (fun i => if h : i < t then AH.spinV (mkKP P w a σ_term J) (AH.pivAt P w ⟨i, h⟩) else 0)
          (AH.winB R (AH.boolSeq β)) : ℝ) : ℂ) *
        ∏ k : Fin t, ∏ s ∈ AH.sideSlots (AH.letterAt w k),
          sideFacC d ((AH.winB R (AH.boolSeq β) k.1 : ℝ) : ℂ)
            ((AH.spinV (mkKP P w a σ_term J) (AH.pivAt P w k) : ℝ) : ℂ)
            (SCInterp.dirDs Qd ρ k : ℂ) (SCInterp.dirEs Qd w ρ k s : ℂ)
            ((AH.spinO (mkKP P w a σ_term J) (AH.slotAt P w k s) : ℝ) : ℂ) x y else 0) =
    ((((qd d)⁻¹ ^ t / AH.cstar d : ℝ) : ℂ) *
      ((AH.statLaw d t a * AH.chainDensity d t (AH.boolSeq a) (AH.boolSeq (winBBool β)) : ℝ) : ℂ)) *
      (((lamc d ^ J.card : ℝ) : ℂ) * (if σ_term then (lamc d : ℂ) else 1) *
        (∏ k : Fin t, (1 + (((qd d)⁻¹ ^ pivDeficit P w Y' k - 1 : ℝ) : ℂ) * AH.b2c (a k))) *
        (∏ kk ∈ pivChords P w, (1 - AH.b2c (a kk.1) * AH.b2c (a kk.2))) *
        (∏ k ∈ termPivEdges P w, (1 - AH.b2c σ_term * AH.b2c (a k))) *
        (∏ i ∈ Y', (if a (ordOwnerFin P w ht i) then ((qd d)⁻¹ : ℂ) else 1) *
          (1 - AH.b2c (a (ordOwnerFin P w ht i)) * AH.b2c (decide (i ∈ J))) *
          sideFacC d (AH.b2c (winBBool β (ordOwnerFin P w ht i))) (AH.b2c (a (ordOwnerFin P w ht i)))
            (SCInterp.dirD P Qd w ρ i : ℂ) (SCInterp.dirE P Qd w ρ i : ℂ)
            (AH.b2c (decide (i ∈ J))) x y) *
        (∏ ks ∈ excSideSlotsPure P w Y',
          sideFacC d (AH.b2c (winBBool β ks.1)) (AH.b2c (a ks.1))
            (SCInterp.dirDs Qd ρ ks.1 : ℂ) (SCInterp.dirEs Qd w ρ ks.1 ks.2 : ℂ)
            ((AH.spinO (mkKP P w a σ_term J) (AH.slotAt P w ks.1 ks.2) : ℝ) : ℂ) x y) *
        (∏ v ∈ SCForest.exX P (SCGreen.barePath P w) \ Y',
          (1 - if P.GS.Adj (SCInterp.termV P w) v then AH.b2c σ_term * AH.b2c (decide (v ∈ J)) else 0) *
          (∏ k ∈ univ.filter (fun k : Fin t => P.GS.Adj (AH.pivAt P w k) v),
            (1 - AH.b2c (a k) * AH.b2c (decide (v ∈ J)))) *
          (∏ ks ∈ excSideSlotsAt P w Y' v,
            sideFacC d (AH.b2c (winBBool β ks.1)) (AH.b2c (a ks.1))
              (SCInterp.dirDs Qd ρ ks.1 : ℂ) (SCInterp.dirEs Qd w ρ ks.1 ks.2 : ℂ)
              (AH.b2c (decide (v ∈ J))) x y))) := by
  set vs := (SCGreen.barePath P w).toFinset
  set X := SCForest.exX P (SCGreen.barePath P w)
  have hJsub : J ⊆ P.S \ vs := (SCClock.mem_indepSets.1 hJ).1
  have hsp_piv : ∀ k : Fin t, AH.spinV (mkKP P w a σ_term J) (AH.pivAt P w k) = AH.b2r (a k) := fun k => by
    simp only [AH.spinV, AH.b2r, hmkK_piv a σ_term J hJsub k]
  have hsp_pivC : ∀ k : Fin t, ((AH.spinV (mkKP P w a σ_term J) (AH.pivAt P w k) : ℝ) : ℂ) = AH.b2c (a k) := fun k => by
    rw [hsp_piv k]; cases a k <;> simp [AH.b2r, AH.b2c]
  have hwinC : ∀ k : Fin t, ((AH.winB R (AH.boolSeq β) k.1 : ℝ) : ℂ) = AH.b2c (winBBool β k) := fun k => by
    rw [winB_eq_b2r β k]
    unfold winBBool
    cases decide (∀ r : Fin R, β ⟨k.1 + r.1, by omega⟩ = true) <;> simp [AH.b2r, AH.b2c]
  have hcd : AH.chainDensity d t
        (fun i => if h : i < t then AH.spinV (mkKP P w a σ_term J) (AH.pivAt P w ⟨i, h⟩) else 0)
        (AH.winB R (AH.boolSeq β)) =
      AH.chainDensity d t (AH.boolSeq a) (AH.boolSeq (winBBool β)) :=
    chainDensity_congr d t ht _ _ _ _
      (fun k hk => by simp [AH.boolSeq, hk, hsp_piv ⟨k, hk⟩, AH.b2r])
      (fun k hk => by rw [winB_eq_b2r β ⟨k, hk⟩]; simp [AH.boolSeq, hk, AH.b2r, winBBool])
  have hlam_split : ((lamc d ^ (mkKP P w a σ_term J).card : ℝ) : ℂ) =
      ((lamc d ^ J.card : ℝ) : ℂ) * (if σ_term then (lamc d : ℂ) else 1) *
      ((∏ k : Fin t, if a k then lamc d * qd d ^ (d + 1 - nPathNb t k) else 1 : ℝ) : ℂ) *
      (∏ k : Fin t, (1 + (((qd d)⁻¹ ^ pivDeficit P w Y' k - 1 : ℝ) : ℂ) * AH.b2c (a k))) *
      (∏ i ∈ Y', if a (ordOwnerFin P w ht i) then ((qd d)⁻¹ : ℂ) else 1) := by
    have hqne : (qd d : ℂ) ≠ 0 := by exact_mod_cast (qd_pos hd).ne'
    rw [hmkK_card a σ_term J hJsub, pow_add, pow_add, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_pow]
    have h1 : (lamc d : ℂ) ^ (univ.filter (fun k : Fin t => a k = true)).card =
        ∏ k : Fin t, if a k then (lamc d : ℂ) else 1 := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have h2 : (lamc d : ℂ) ^ (if σ_term then 1 else 0) = if σ_term then (lamc d : ℂ) else 1 := by
      cases σ_term <;> simp
    have hord_q : (∏ i ∈ Y', if a (ordOwnerFin P w ht i) then ((qd d)⁻¹ : ℂ) else 1) =
        ∏ k : Fin t, if a k then ((qd d)⁻¹ : ℂ) ^ ordDeg P w Y' k else 1 := by
      rw [← Finset.prod_fiberwise_of_maps_to (g := ordOwnerFin P w ht) (fun _ _ => Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun k _ => ?_
      have hfilt : Y'.filter (fun i => ordOwnerFin P w ht i = k) =
          Y'.filter (fun i => ordOwnerNat P w i = k.1) := by
        ext i; simp only [Finset.mem_filter]
        exact and_congr_right fun hi => by unfold ordOwnerFin; rw [dif_pos (hlt i hi), Fin.ext_iff]
      rw [hfilt, Finset.prod_congr rfl (fun i hi => by
        have : ordOwnerFin P w ht i = k := by
          unfold ordOwnerFin; rw [dif_pos (hlt i (Finset.mem_filter.1 hi).1)]
          exact Fin.ext (Finset.mem_filter.1 hi).2
        rw [this]), Finset.prod_const]
      unfold ordDeg; cases a k <;> simp
    rw [h1, h2, hord_q]
    have hprod_id : ((∏ k : Fin t, if a k then lamc d * qd d ^ (d + 1 - nPathNb t k) else 1 : ℝ) : ℂ) *
          (∏ k : Fin t, (1 + (((qd d)⁻¹ ^ pivDeficit P w Y' k - 1 : ℝ) : ℂ) * AH.b2c (a k))) *
          (∏ k : Fin t, if a k then ((qd d)⁻¹ : ℂ) ^ ordDeg P w Y' k else 1) =
        ∏ k : Fin t, if a k then (lamc d : ℂ) else 1 := by
      rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      cases a k
      · simp [AH.b2c]
      · simp only [↓reduceIte, AH.b2c, mul_one]
        push_cast
        rw [add_sub_cancel]
        have hnb : nPathNb t k ≤ 2 := by unfold nPathNb; split_ifs <;> omega
        have hdeg : ordDeg P w Y' k ≤ d + 1 - nPathNb t k := by have := hordDeg_le k; omega
        have hadd : pivDeficit P w Y' k + ordDeg P w Y' k = d + 1 - nPathNb t k := by
          unfold pivDeficit; omega
        rw [mul_assoc, mul_assoc, ← pow_add, hadd, ← mul_pow, mul_inv_cancel₀ hqne, one_pow, mul_one]
    rw [← hprod_id]; ring
  have hind_all : (if IndepTP P w ht Y' a σ_term J then (1 : ℂ) else 0) =
      ((∏ k : Fin (t - 1), if a ⟨k.1, by omega⟩ && a ⟨k.1 + 1, by omega⟩ then (0 : ℝ) else 1 : ℝ) : ℂ) *
      (∏ kk ∈ pivChords P w, (1 - AH.b2c (a kk.1) * AH.b2c (a kk.2))) *
      (∏ k ∈ termPivEdges P w, (1 - AH.b2c σ_term * AH.b2c (a k))) *
      (∏ i ∈ Y', (1 - AH.b2c (a (ordOwnerFin P w ht i)) * AH.b2c (decide (i ∈ J)))) *
      (∏ v ∈ X \ Y',
        (1 - if P.GS.Adj (SCInterp.termV P w) v then AH.b2c σ_term * AH.b2c (decide (v ∈ J)) else 0) *
        (∏ k ∈ univ.filter (fun k : Fin t => P.GS.Adj (AH.pivAt P w k) v),
          (1 - AH.b2c (a k) * AH.b2c (decide (v ∈ J))))) := by
    have hp1 : ((∏ k : Fin (t - 1), if a ⟨k.1, by omega⟩ && a ⟨k.1 + 1, by omega⟩ then (0 : ℝ) else 1 : ℝ) : ℂ) =
        if ∀ k : Fin (t - 1), ¬ (a ⟨k.1, by omega⟩ = true ∧ a ⟨k.1 + 1, by omega⟩ = true) then 1 else 0 := by
      by_cases h : ∀ k : Fin (t - 1), ¬ (a ⟨k.1, by omega⟩ = true ∧ a ⟨k.1 + 1, by omega⟩ = true)
      · rw [if_pos h]; push_cast
        refine Finset.prod_eq_one fun k _ => ?_
        have hk := h k; cases c1 : a ⟨k.1, by omega⟩ <;> cases c2 : a ⟨k.1 + 1, by omega⟩
        · simp
        · simp
        · simp
        · exact absurd ⟨c1, c2⟩ hk
      · rw [if_neg h]; push Not at h; obtain ⟨k, h1, h2⟩ := h
        rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [h1, h2])]; simp
    have hp2 : (∏ kk ∈ pivChords P w, (1 - AH.b2c (a kk.1) * AH.b2c (a kk.2))) =
        if ∀ kk ∈ pivChords P w, ¬ (a kk.1 = true ∧ a kk.2 = true) then 1 else 0 := by
      by_cases h : ∀ kk ∈ pivChords P w, ¬ (a kk.1 = true ∧ a kk.2 = true)
      · rw [if_pos h]; refine Finset.prod_eq_one fun kk hkk => ?_
        have hk := h kk hkk; cases c1 : a kk.1 <;> cases c2 : a kk.2
        · simp [AH.b2c]
        · simp [AH.b2c]
        · simp [AH.b2c]
        · exact absurd ⟨c1, c2⟩ hk
      · rw [if_neg h]; push Not at h; obtain ⟨kk, hkk, h1, h2⟩ := h
        exact Finset.prod_eq_zero hkk (by simp [AH.b2c, h1, h2])
    have hp3 : (∏ k ∈ termPivEdges P w, (1 - AH.b2c σ_term * AH.b2c (a k))) =
        if ∀ k ∈ termPivEdges P w, ¬ (σ_term = true ∧ a k = true) then 1 else 0 := by
      by_cases h : ∀ k ∈ termPivEdges P w, ¬ (σ_term = true ∧ a k = true)
      · rw [if_pos h]; refine Finset.prod_eq_one fun k hk => ?_
        have hk' := h k hk; cases c1 : σ_term <;> cases c2 : a k
        · simp [AH.b2c]
        · simp [AH.b2c]
        · simp [AH.b2c]
        · exact absurd ⟨c1, c2⟩ hk'
      · rw [if_neg h]; push Not at h; obtain ⟨k, hk, h1, h2⟩ := h
        exact Finset.prod_eq_zero hk (by simp [AH.b2c, h1, h2])
    have hp4 : (∏ i ∈ Y', (1 - AH.b2c (a (ordOwnerFin P w ht i)) * AH.b2c (decide (i ∈ J)))) =
        if ∀ i ∈ Y', ¬ (a (ordOwnerFin P w ht i) = true ∧ i ∈ J) then 1 else 0 := by
      by_cases h : ∀ i ∈ Y', ¬ (a (ordOwnerFin P w ht i) = true ∧ i ∈ J)
      · rw [if_pos h]; refine Finset.prod_eq_one fun i hi => ?_
        have hi' := h i hi; cases c1 : a (ordOwnerFin P w ht i) <;> by_cases c2 : i ∈ J
        · simp [AH.b2c]
        · simp [AH.b2c]
        · exact absurd ⟨c1, c2⟩ hi'
        · simp [AH.b2c, c2]
      · rw [if_neg h]; push Not at h; obtain ⟨i, hi, h1, h2⟩ := h
        exact Finset.prod_eq_zero hi (by simp [AH.b2c, h1, h2])
    have hp5 : (∏ v ∈ X \ Y',
          (1 - if P.GS.Adj (SCInterp.termV P w) v then AH.b2c σ_term * AH.b2c (decide (v ∈ J)) else 0) *
          (∏ k ∈ univ.filter (fun k : Fin t => P.GS.Adj (AH.pivAt P w k) v),
            (1 - AH.b2c (a k) * AH.b2c (decide (v ∈ J))))) =
        if ∀ v ∈ X \ Y', (P.GS.Adj (SCInterp.termV P w) v → ¬ (σ_term = true ∧ v ∈ J)) ∧
          ∀ k : Fin t, P.GS.Adj (AH.pivAt P w k) v → ¬ (a k = true ∧ v ∈ J) then 1 else 0 := by
      have hfac : ∀ v ∈ X \ Y',
          (1 - if P.GS.Adj (SCInterp.termV P w) v then AH.b2c σ_term * AH.b2c (decide (v ∈ J)) else 0) *
          (∏ k ∈ univ.filter (fun k : Fin t => P.GS.Adj (AH.pivAt P w k) v),
            (1 - AH.b2c (a k) * AH.b2c (decide (v ∈ J)))) =
          if (P.GS.Adj (SCInterp.termV P w) v → ¬ (σ_term = true ∧ v ∈ J)) ∧
            ∀ k : Fin t, P.GS.Adj (AH.pivAt P w k) v → ¬ (a k = true ∧ v ∈ J) then 1 else 0 := by
        intro v _
        have ha1 : (1 - if P.GS.Adj (SCInterp.termV P w) v then AH.b2c σ_term * AH.b2c (decide (v ∈ J)) else 0) =
            if P.GS.Adj (SCInterp.termV P w) v → ¬ (σ_term = true ∧ v ∈ J) then 1 else 0 := by
          by_cases hadj : P.GS.Adj (SCInterp.termV P w) v <;> cases σ_term <;>
            by_cases hvJ : v ∈ J <;> simp [hadj, hvJ, AH.b2c]
        have ha2 : (∏ k ∈ univ.filter (fun k : Fin t => P.GS.Adj (AH.pivAt P w k) v),
              (1 - AH.b2c (a k) * AH.b2c (decide (v ∈ J)))) =
            if ∀ k : Fin t, P.GS.Adj (AH.pivAt P w k) v → ¬ (a k = true ∧ v ∈ J) then 1 else 0 := by
          by_cases h : ∀ k : Fin t, P.GS.Adj (AH.pivAt P w k) v → ¬ (a k = true ∧ v ∈ J)
          · rw [if_pos h]; refine Finset.prod_eq_one fun k hk => ?_
            have hk' := h k (Finset.mem_filter.1 hk).2
            cases c1 : a k <;> by_cases hvJ : v ∈ J
            · simp [AH.b2c]
            · simp [AH.b2c]
            · exact absurd ⟨c1, hvJ⟩ hk'
            · simp [AH.b2c, hvJ]
          · rw [if_neg h]; push Not at h; obtain ⟨k, hadj, h1, h2⟩ := h
            exact Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj⟩) (by simp [AH.b2c, h1, h2])
        rw [ha1, ha2]
        by_cases hA : P.GS.Adj (SCInterp.termV P w) v → ¬ (σ_term = true ∧ v ∈ J)
        · by_cases hB : ∀ k : Fin t, P.GS.Adj (AH.pivAt P w k) v → ¬ (a k = true ∧ v ∈ J)
          · rw [if_pos hA, if_pos hB, mul_one, if_pos ⟨hA, hB⟩]
          · rw [if_pos hA, if_neg hB, mul_zero, if_neg (fun h => hB h.2)]
        · rw [if_neg hA, zero_mul, if_neg (fun h => hA h.1)]
      rw [Finset.prod_congr rfl hfac]
      by_cases h : ∀ v ∈ X \ Y', (P.GS.Adj (SCInterp.termV P w) v → ¬ (σ_term = true ∧ v ∈ J)) ∧
          ∀ k : Fin t, P.GS.Adj (AH.pivAt P w k) v → ¬ (a k = true ∧ v ∈ J)
      · rw [if_pos h]; exact Finset.prod_eq_one fun v hv => if_pos (h v hv)
      · rw [if_neg h]; push Not at h; obtain ⟨v, hv, hnv⟩ := h
        exact Finset.prod_eq_zero hv (if_neg (by tauto))
    rw [hp1, hp2, hp3, hp4, hp5]
    by_cases h1 : ∀ k : Fin (t - 1), ¬ (a ⟨k.1, by omega⟩ = true ∧ a ⟨k.1 + 1, by omega⟩ = true)
    · by_cases h2 : ∀ kk ∈ pivChords P w, ¬ (a kk.1 = true ∧ a kk.2 = true)
      · by_cases h3 : ∀ k ∈ termPivEdges P w, ¬ (σ_term = true ∧ a k = true)
        · by_cases h4 : ∀ i ∈ Y', ¬ (a (ordOwnerFin P w ht i) = true ∧ i ∈ J)
          · by_cases h5 : ∀ v ∈ X \ Y', (P.GS.Adj (SCInterp.termV P w) v → ¬ (σ_term = true ∧ v ∈ J)) ∧
              ∀ k : Fin t, P.GS.Adj (AH.pivAt P w k) v → ¬ (a k = true ∧ v ∈ J)
            · have hT : IndepTP P w ht Y' a σ_term J := ⟨h1, h2, h3, h4, h5⟩
              rw [if_pos h1, if_pos h2, if_pos h3, if_pos h4, if_pos h5, if_pos hT]; ring
            · simp only [if_pos h1, if_pos h2, if_pos h3, if_pos h4, if_neg h5, mul_zero]
              rw [if_neg (fun (h : IndepTP P w ht Y' a σ_term J) => h5 h.2.2.2.2)]
          · simp only [if_pos h1, if_pos h2, if_pos h3, if_neg h4, mul_zero, zero_mul]
            rw [if_neg (fun (h : IndepTP P w ht Y' a σ_term J) => h4 h.2.2.2.1)]
        · simp only [if_pos h1, if_pos h2, if_neg h3, mul_zero, zero_mul]
          rw [if_neg (fun (h : IndepTP P w ht Y' a σ_term J) => h3 h.2.2.1)]
      · simp only [if_pos h1, if_neg h2, mul_zero, zero_mul]
        rw [if_neg (fun (h : IndepTP P w ht Y' a σ_term J) => h2 h.2.1)]
    · simp only [if_neg h1, zero_mul]
      rw [if_neg (fun (h : IndepTP P w ht Y' a σ_term J) => h1 h.1)]
  have hside_eq := hside_part (fun k s =>
    sideFacC d ((AH.winB R (AH.boolSeq β) k.1 : ℝ) : ℂ)
      ((AH.spinV (mkKP P w a σ_term J) (AH.pivAt P w k) : ℝ) : ℂ)
      (SCInterp.dirDs Qd ρ k : ℂ) (SCInterp.dirEs Qd w ρ k s : ℂ)
      ((AH.spinO (mkKP P w a σ_term J) (AH.slotAt P w k s) : ℝ) : ℂ) x y)
  have hside_Y' : (∏ i ∈ Y',
        sideFacC d ((AH.winB R (AH.boolSeq β) (ordOwnerFin P w ht i).1 : ℝ) : ℂ)
          ((AH.spinV (mkKP P w a σ_term J) (AH.pivAt P w (ordOwnerFin P w ht i)) : ℝ) : ℂ)
          (SCInterp.dirDs Qd ρ (ordOwnerFin P w ht i) : ℂ)
          (SCInterp.dirEs Qd w ρ (ordOwnerFin P w ht i) (slotOf i) : ℂ)
          ((AH.spinO (mkKP P w a σ_term J) (AH.slotAt P w (ordOwnerFin P w ht i) (slotOf i)) : ℝ) : ℂ) x y) =
      ∏ i ∈ Y', sideFacC d (AH.b2c (winBBool β (ordOwnerFin P w ht i))) (AH.b2c (a (ordOwnerFin P w ht i)))
        (SCInterp.dirD P Qd w ρ i : ℂ) (SCInterp.dirE P Qd w ρ i : ℂ)
        (AH.b2c (decide (i ∈ J))) x y := by
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [hwinC, hsp_pivC, (hdir_at i hi).1, (hdir_at i hi).2, hslotOf i hi, (huniq_slot i hi).choose_spec.1.2]
    have hi_nv : i ∉ vs := (Finset.mem_sdiff.1 (hX_ext (hY'X hi))).2
    have hsp : ((AH.spinO (mkKP P w a σ_term J) (some i) : ℝ) : ℂ) = AH.b2c (decide (i ∈ J)) := by
      simp only [AH.spinO, AH.spinV, hmkK_ext a σ_term J hJsub i hi_nv]
      by_cases h : i ∈ J <;> simp [h, AH.b2c]
    rw [hsp]
  have hside_pure : (∏ ks ∈ excSideSlotsPure P w Y',
        sideFacC d ((AH.winB R (AH.boolSeq β) ks.1.1 : ℝ) : ℂ)
          ((AH.spinV (mkKP P w a σ_term J) (AH.pivAt P w ks.1) : ℝ) : ℂ)
          (SCInterp.dirDs Qd ρ ks.1 : ℂ) (SCInterp.dirEs Qd w ρ ks.1 ks.2 : ℂ)
          ((AH.spinO (mkKP P w a σ_term J) (AH.slotAt P w ks.1 ks.2) : ℝ) : ℂ) x y) =
      ∏ ks ∈ excSideSlotsPure P w Y',
        sideFacC d (AH.b2c (winBBool β ks.1)) (AH.b2c (a ks.1))
          (SCInterp.dirDs Qd ρ ks.1 : ℂ) (SCInterp.dirEs Qd w ρ ks.1 ks.2 : ℂ)
          ((AH.spinO (mkKP P w a σ_term J) (AH.slotAt P w ks.1 ks.2) : ℝ) : ℂ) x y :=
    Finset.prod_congr rfl fun ks _ => by rw [hwinC, hsp_pivC]
  have hside_at : (∏ v ∈ X \ Y', ∏ ks ∈ excSideSlotsAt P w Y' v,
        sideFacC d ((AH.winB R (AH.boolSeq β) ks.1.1 : ℝ) : ℂ)
          ((AH.spinV (mkKP P w a σ_term J) (AH.pivAt P w ks.1) : ℝ) : ℂ)
          (SCInterp.dirDs Qd ρ ks.1 : ℂ) (SCInterp.dirEs Qd w ρ ks.1 ks.2 : ℂ)
          ((AH.spinO (mkKP P w a σ_term J) (AH.slotAt P w ks.1 ks.2) : ℝ) : ℂ) x y) =
      ∏ v ∈ X \ Y', ∏ ks ∈ excSideSlotsAt P w Y' v,
        sideFacC d (AH.b2c (winBBool β ks.1)) (AH.b2c (a ks.1))
          (SCInterp.dirDs Qd ρ ks.1 : ℂ) (SCInterp.dirEs Qd w ρ ks.1 ks.2 : ℂ)
          (AH.b2c (decide (v ∈ J))) x y := by
    refine Finset.prod_congr rfl fun v hv => Finset.prod_congr rfl fun ks hks => ?_
    rw [hwinC, hsp_pivC, (Finset.mem_filter.1 hks).2]
    have hv_nv : v ∉ vs := (Finset.mem_sdiff.1 (hX_ext (Finset.mem_sdiff.1 hv).1)).2
    have hsp : ((AH.spinO (mkKP P w a σ_term J) (some v) : ℝ) : ℂ) = AH.b2c (decide (v ∈ J)) := by
      simp only [AH.spinO, AH.spinV, hmkK_ext a σ_term J hJsub v hv_nv]
      by_cases h : v ∈ J <;> simp [h, AH.b2c]
    rw [hsp]
  have hPathC : ((∏ k : Fin (t - 1), if a ⟨k.1, by omega⟩ && a ⟨k.1 + 1, by omega⟩ then (0 : ℝ) else 1 : ℝ) : ℂ) *
        ((∏ k : Fin t, if a k then lamc d * qd d ^ (d + 1 - nPathNb t k) else 1 : ℝ) : ℂ) =
      (((qd d)⁻¹ ^ t / AH.cstar d : ℝ) : ℂ) * (AH.statLaw d t a : ℂ) := by
    exact_mod_cast hPath t ht a
  have hite_mul : ∀ c : ℂ,
      (if IndepTP P w ht Y' a σ_term J then c else 0) =
      (if IndepTP P w ht Y' a σ_term J then (1 : ℂ) else 0) * c := by
    intro c; split_ifs <;> ring
  rw [hite_mul, hind_all, hcd, hlam_split, hside_eq, hside_Y', hside_pure, hside_at]
  have hY'_comb : (∏ i ∈ Y', if a (ordOwnerFin P w ht i) then ((qd d)⁻¹ : ℂ) else 1) *
        (∏ i ∈ Y', (1 - AH.b2c (a (ordOwnerFin P w ht i)) * AH.b2c (decide (i ∈ J)))) *
        (∏ i ∈ Y', sideFacC d (AH.b2c (winBBool β (ordOwnerFin P w ht i))) (AH.b2c (a (ordOwnerFin P w ht i)))
          (SCInterp.dirD P Qd w ρ i : ℂ) (SCInterp.dirE P Qd w ρ i : ℂ)
          (AH.b2c (decide (i ∈ J))) x y) =
      ∏ i ∈ Y', (if a (ordOwnerFin P w ht i) then ((qd d)⁻¹ : ℂ) else 1) *
        (1 - AH.b2c (a (ordOwnerFin P w ht i)) * AH.b2c (decide (i ∈ J))) *
        sideFacC d (AH.b2c (winBBool β (ordOwnerFin P w ht i))) (AH.b2c (a (ordOwnerFin P w ht i)))
          (SCInterp.dirD P Qd w ρ i : ℂ) (SCInterp.dirE P Qd w ρ i : ℂ)
          (AH.b2c (decide (i ∈ J))) x y := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  have hXY'_comb : (∏ v ∈ X \ Y',
        (1 - if P.GS.Adj (SCInterp.termV P w) v then AH.b2c σ_term * AH.b2c (decide (v ∈ J)) else 0) *
        (∏ k ∈ univ.filter (fun k : Fin t => P.GS.Adj (AH.pivAt P w k) v),
          (1 - AH.b2c (a k) * AH.b2c (decide (v ∈ J))))) *
        (∏ v ∈ X \ Y', ∏ ks ∈ excSideSlotsAt P w Y' v,
          sideFacC d (AH.b2c (winBBool β ks.1)) (AH.b2c (a ks.1))
            (SCInterp.dirDs Qd ρ ks.1 : ℂ) (SCInterp.dirEs Qd w ρ ks.1 ks.2 : ℂ)
            (AH.b2c (decide (v ∈ J))) x y) =
      ∏ v ∈ X \ Y',
        (1 - if P.GS.Adj (SCInterp.termV P w) v then AH.b2c σ_term * AH.b2c (decide (v ∈ J)) else 0) *
        (∏ k ∈ univ.filter (fun k : Fin t => P.GS.Adj (AH.pivAt P w k) v),
          (1 - AH.b2c (a k) * AH.b2c (decide (v ∈ J)))) *
        (∏ ks ∈ excSideSlotsAt P w Y' v,
          sideFacC d (AH.b2c (winBBool β ks.1)) (AH.b2c (a ks.1))
            (SCInterp.dirDs Qd ρ ks.1 : ℂ) (SCInterp.dirEs Qd w ρ ks.1 ks.2 : ℂ)
            (AH.b2c (decide (v ∈ J))) x y) := by
    rw [← Finset.prod_mul_distrib]
  have hRHS_path : (((qd d)⁻¹ ^ t / AH.cstar d : ℝ) : ℂ) *
        ((AH.statLaw d t a * AH.chainDensity d t (AH.boolSeq a) (AH.boolSeq (winBBool β)) : ℝ) : ℂ) =
      ((∏ k : Fin (t - 1), if a ⟨k.1, by omega⟩ && a ⟨k.1 + 1, by omega⟩ then (0 : ℝ) else 1 : ℝ) : ℂ) *
      ((∏ k : Fin t, if a k then lamc d * qd d ^ (d + 1 - nPathNb t k) else 1 : ℝ) : ℂ) *
      (AH.chainDensity d t (AH.boolSeq a) (AH.boolSeq (winBBool β)) : ℂ) := by
    rw [Complex.ofReal_mul, ← mul_assoc, ← hPathC]
  rw [hRHS_path, ← hY'_comb, ← hXY'_comb]
  ring

set_option maxHeartbeats 600000 in
/-- `(V4)+(V5)` rewrite of `Cpoly` as Bernoulli(`ζ`) average of `pivPoly` of bit degree `≤ (8d+2)R` (`proof/pivots.md:74–78`). -/
theorem cpoly_v4_v5_poly_proof {d : ℕ} (hd : 2 ≤ d)
    (hPath : StatLawPathActStmt d) (hDecomp : BarePathDecompStmt d) :
    CpolyV4V5PolyStmt d := by
  intro m Qd R hR V _ _ P t ht w hlive ρ Y' hY'ord
  dsimp only
  intro ζ x y
  set l := SCGreen.barePath P w
  set vs := l.toFinset
  set H := SCForest.exH P l
  set X := SCForest.exX P l
  have hY'X : Y' ⊆ X := hY'ord.trans (SCInterp.ordRoots_subset P w)
  have hD := hDecomp V P ht w hlive
  have hpiv_inj : Function.Injective (AH.pivAt P w) := hD.1
  have hterm_not : SCInterp.termV P w ∉ univ.image (AH.pivAt P w) := hD.2.1
  have hvs_eq : vs = insert (SCInterp.termV P w) (univ.image (AH.pivAt P w)) := hD.2.2.1
  have hvs_sub : vs ⊆ P.S := hD.2.2.2.1
  have hconsec := hD.2.2.2.2.1
  have hDY' := hD.2.2.2.2.2.1 Y' hY'ord
  have hlt := hDY'.1
  have hordDeg_le := hDY'.2.1
  have huniq_slot := hDY'.2.2.1
  have hadj_iff : ∀ i ∈ Y', ∀ v ∈ vs, P.GS.Adj v i ↔ v = AH.pivAt P w (ordOwnerFin P w ht i) :=
    hDY'.2.2.2.1
  have hpiv_mem : ∀ k : Fin t, AH.pivAt P w k ∈ P.S := fun k =>
    hvs_sub (by rw [hvs_eq]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
  have hterm_mem : SCInterp.termV P w ∈ P.S :=
    hvs_sub (by rw [hvs_eq]; exact Finset.mem_insert_self _ _)
  have hX_ext : X ⊆ P.S \ vs := fun v hv => by
    obtain ⟨hv_not, u, -, hadj⟩ := (Finset.mem_filter.1 hv).2
    exact Finset.mem_sdiff.2 ⟨hadj.2.2, hv_not⟩
  -- Auxiliary: `slotAt P w k s = some v` with `v ∈ P.S` gives `P.GS.Adj (pivAt k) v`.
  obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hlive
  obtain ⟨bs, hbs, -⟩ := P.live_bare w st hst
  have hbare : (P.bareRun w).isSome = true := by simp [hbs]
  have hslot_adj_GS : ∀ (k : Fin t) (s : Fin d) (v : V), AH.slotAt P w k s = some v → v ∈ P.S →
      P.GS.Adj (AH.pivAt P w k) v := by
    intro k s v hsat hvS
    unfold AH.slotAt at hsat
    cases hba : AH.bareAt P w k with
    | none => simp [hba] at hsat
    | some bsk =>
      rw [hba] at hsat
      have hcur_eq : bsk.cur = AH.pivAt P w k := by unfold AH.pivAt; rw [hba]
      exact ⟨hcur_eq ▸ (P.slot_adj bsk.cur bsk.pred s v hsat).1, hpiv_mem k, hvS⟩
  have hslot_inj_at : ∀ (k : Fin t) (s₁ s₂ : Fin d) (v : V),
      AH.slotAt P w k s₁ = some v → AH.slotAt P w k s₂ = some v → s₁ = s₂ := by
    intro k s₁ s₂ v h1 h2
    unfold AH.slotAt at h1 h2
    cases hba : AH.bareAt P w k with
    | none => simp [hba] at h1
    | some bsk =>
      rw [hba] at h1 h2
      exact P.slot_inj bsk.cur bsk.pred s₁ s₂ v h1 h2
  -- Conjunct 3: Evaluation factorization.
  have hEvalFac : ∀ (I_piv : Fin t → Bool) (σ_term : Bool) (J : Finset V) (z : Fin (t + R) → ℂ),
      MvPolynomial.eval z (pivPoly P Qd R w ht ρ Y' x y I_piv σ_term J) =
        (∏ i ∈ Y', SCSparse.ellC d
            (yTildeAt d (winC R z (ordOwnerFin P w ht i)) (I_piv (ordOwnerFin P w ht i))
              (SCInterp.dirD P Qd w ρ i) (SCInterp.dirE P Qd w ρ i) x y)
            (decide (i ∈ J))) *
          excPureEval P Qd R w ρ Y' x y z I_piv σ_term *
          (∏ v ∈ X \ Y', excSiteEval P Qd R w ρ Y' x y z I_piv σ_term v (decide (v ∈ J))) := by
    intro I_piv σ_term J z
    unfold pivPoly excPureEval excSiteEval
    rw [map_mul, map_mul, map_prod, map_prod]
    refine congrArg₂ (fun a b : ℂ => a * b) ?_ rfl
    refine congrArg₂ (fun a b : ℂ => a * b) ?_ rfl
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [eval_ordFacP]
    have hwin : MvPolynomial.eval z (winMonom t R (ordOwnerFin P w ht i)) =
        winC R z (ordOwnerFin P w ht i) := by
      unfold winMonom winC; simp [map_prod]
    rw [hwin]
  -- Conjunct 2: Degree bound `≤ (8 * d + 2) * R`.
  have hDegBd : ∀ (I_piv : Fin t → Bool) (σ_term : Bool) (J : Finset V) (q : Fin (t + R)),
      (pivPoly P Qd R w ht ρ Y' x y I_piv σ_term J).degreeOf q ≤ bitDegBound d R :=
    fun I_piv σ_term J q =>
      pivPoly_degreeOf_le hd hR P Qd ht w ρ Y' hpiv_inj hpiv_mem hlt hordDeg_le
        hX_ext hslot_adj_GS hslot_inj_at x y I_piv σ_term J q
  -- Conjunct 1: Exact algebraic `(V4)+(V5)` rewrite of `AH.evalC3 ζ x y (AH.Cpoly P Qd R t w ρ)`.
  refine ⟨?_, hDegBd, hEvalFac⟩
  -- Unfold `Cpoly` and swap the `β` sum outside.
  have hCpoly_expand : AH.evalC3 ζ x y (AH.Cpoly P Qd R t w ρ) =
      (((Z P.G (lamc d) P.S)⁻¹ : ℝ) : ℂ) *
        ∑ β : Fin (t + R) → Bool, (∏ q : Fin (t + R), if β q then ζ else 1 - ζ) *
          ∑ K ∈ indepSets P.G P.S, ((lamc d ^ K.card : ℝ) : ℂ) *
            ((AH.chainDensity d t (fun i => if h : i < t then AH.spinV K (AH.pivAt P w ⟨i, h⟩) else 0)
              (AH.winB R (AH.boolSeq β)) : ℝ) : ℂ) *
            ∏ k : Fin t, ∏ s ∈ AH.sideSlots (AH.letterAt w k),
              sideFacC d ((AH.winB R (AH.boolSeq β) k.1 : ℝ) : ℂ)
                ((AH.spinV K (AH.pivAt P w k) : ℝ) : ℂ)
                (SCInterp.dirDs Qd ρ k : ℂ) (SCInterp.dirEs Qd w ρ k s : ℂ)
                ((AH.spinO K (AH.slotAt P w k s) : ℝ) : ℂ) x y := by
    unfold AH.Cpoly
    rw [if_neg (by omega), if_pos hbare]
    unfold AH.evalC3
    rw [map_sum]
    have hgibbs : ∀ K : Finset V, ((AH.gibbsW P K : ℝ) : ℂ) =
        (((Z P.G (lamc d) P.S)⁻¹ : ℝ) : ℂ) * ((lamc d ^ K.card : ℝ) : ℂ) := fun K => by
      unfold AH.gibbsW; push_cast; rw [div_eq_inv_mul]
    have hterm : ∀ K ∈ indepSets P.G P.S,
        aeval ![ζ, x, y] (MvPolynomial.C (AH.gibbsW P K) *
          ∑ β : Fin (t + R) → Bool, (∏ q : Fin (t + R), AH.bitW (β q)) * AH.cIntegrand P Qd R w ρ K β) =
        (((Z P.G (lamc d) P.S)⁻¹ : ℝ) : ℂ) *
          ∑ β : Fin (t + R) → Bool, (∏ q : Fin (t + R), if β q then ζ else 1 - ζ) *
            (((lamc d ^ K.card : ℝ) : ℂ) *
              ((AH.chainDensity d t (fun i => if h : i < t then AH.spinV K (AH.pivAt P w ⟨i, h⟩) else 0)
                (AH.winB R (AH.boolSeq β)) : ℝ) : ℂ) *
              ∏ k : Fin t, ∏ s ∈ AH.sideSlots (AH.letterAt w k),
                sideFacC d ((AH.winB R (AH.boolSeq β) k.1 : ℝ) : ℂ)
                  ((AH.spinV K (AH.pivAt P w k) : ℝ) : ℂ)
                  (SCInterp.dirDs Qd ρ k : ℂ) (SCInterp.dirEs Qd w ρ k s : ℂ)
                  ((AH.spinO K (AH.slotAt P w k s) : ℝ) : ℂ) x y) := by
      intro K _
      rw [map_mul, MvPolynomial.aeval_C, Complex.coe_algebraMap, hgibbs, map_sum, mul_assoc, Finset.mul_sum]
      refine congrArg₂ (fun a b : ℂ => a * b) rfl ?_
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [map_mul, map_prod]
      have hbw : ∏ q : Fin (t + R), aeval ![ζ, x, y] (AH.bitW (β q)) =
          ∏ q : Fin (t + R), if β q then ζ else 1 - ζ :=
        Finset.prod_congr rfl fun q _ => aeval_bitW_eq ζ x y (β q)
      rw [hbw]
      unfold AH.cIntegrand
      rw [map_mul, MvPolynomial.aeval_C, Complex.coe_algebraMap, map_prod]
      have hsf : ∏ k : Fin t, aeval ![ζ, x, y] (∏ s ∈ AH.sideSlots (AH.letterAt w k),
            AH.sideFac (d := d) (AH.winB R (AH.boolSeq β) k.1) (AH.spinV K (AH.pivAt P w k))
              (Qd.node (ρ (Fin.rev k)) - AH.p0 d)
              (AH.markOf (AH.letterAt w k) s - Qd.node (ρ (Fin.rev k)))
              (AH.spinO K (AH.slotAt P w k s))) =
          ∏ k : Fin t, ∏ s ∈ AH.sideSlots (AH.letterAt w k),
            sideFacC d ((AH.winB R (AH.boolSeq β) k.1 : ℝ) : ℂ)
              ((AH.spinV K (AH.pivAt P w k) : ℝ) : ℂ)
              (SCInterp.dirDs Qd ρ k : ℂ) (SCInterp.dirEs Qd w ρ k s : ℂ)
              ((AH.spinO K (AH.slotAt P w k s) : ℝ) : ℂ) x y :=
        Finset.prod_congr rfl fun k _ => by
          rw [map_prod]
          exact Finset.prod_congr rfl fun s _ => aeval_sideFac_eq_sideFacC _ _ _ _ _ ζ x y
      rw [hsf]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
    refine congrArg₂ (fun a b : ℂ => a * b) rfl ?_
    refine Finset.sum_congr rfl fun β _ => by rw [← Finset.mul_sum]
  -- Swap `∑ β` to the outside on the RHS as well, and prove pointwise equality for every fixed `β`.
  have hRHS_swap : (((qd d)⁻¹ ^ t / (AH.cstar d * Z P.G (lamc d) P.S) : ℝ) : ℂ) *
        ∑ I_piv : Fin t → Bool, (AH.statLaw d t I_piv : ℂ) *
          ∑ J ∈ indepSets H (P.S \ vs), ((lamc d ^ J.card : ℝ) : ℂ) *
            ∑ σ_term : Bool, ∑ β : Fin (t + R) → Bool,
              (∏ q : Fin (t + R), if β q then ζ else 1 - ζ) *
                MvPolynomial.eval (fun q => AH.b2c (β q))
                  (pivPoly P Qd R w ht ρ Y' x y I_piv σ_term J) =
      (((Z P.G (lamc d) P.S)⁻¹ : ℝ) : ℂ) *
        ∑ β : Fin (t + R) → Bool, (∏ q : Fin (t + R), if β q then ζ else 1 - ζ) *
          ((((qd d)⁻¹ ^ t / AH.cstar d : ℝ) : ℂ) *
            ∑ I_piv : Fin t → Bool, (AH.statLaw d t I_piv : ℂ) *
              ∑ J ∈ indepSets H (P.S \ vs), ((lamc d ^ J.card : ℝ) : ℂ) *
                ∑ σ_term : Bool, MvPolynomial.eval (fun q => AH.b2c (β q))
                  (pivPoly P Qd R w ht ρ Y' x y I_piv σ_term J)) := by
    have hpref : (((qd d)⁻¹ ^ t / (AH.cstar d * Z P.G (lamc d) P.S) : ℝ) : ℂ) =
        (((Z P.G (lamc d) P.S)⁻¹ : ℝ) : ℂ) * (((qd d)⁻¹ ^ t / AH.cstar d : ℝ) : ℂ) := by
      push_cast; ring
    rw [hpref, mul_assoc]
    refine congrArg₂ (fun a b : ℂ => a * b) rfl ?_
    -- Pull `∑ β` out of `∑ I_piv, ∑ J, ∑ σ_term`.
    have hinner : ∀ (I_piv : Fin t → Bool) (J : Finset V),
        ∑ σ_term : Bool, ∑ β : Fin (t + R) → Bool,
            (∏ q : Fin (t + R), if β q then ζ else 1 - ζ) *
              MvPolynomial.eval (fun q => AH.b2c (β q)) (pivPoly P Qd R w ht ρ Y' x y I_piv σ_term J) =
          ∑ β : Fin (t + R) → Bool, (∏ q : Fin (t + R), if β q then ζ else 1 - ζ) *
            ∑ σ_term : Bool, MvPolynomial.eval (fun q => AH.b2c (β q))
              (pivPoly P Qd R w ht ρ Y' x y I_piv σ_term J) := fun I_piv J => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun β _ => (Finset.mul_sum _ _ _).symm
    have hswap1 : ∀ I_piv : Fin t → Bool,
        (∑ J ∈ indepSets H (P.S \ vs), ((lamc d ^ J.card : ℝ) : ℂ) *
            ∑ σ_term : Bool, ∑ β : Fin (t + R) → Bool,
              (∏ q : Fin (t + R), if β q then ζ else 1 - ζ) *
                MvPolynomial.eval (fun q => AH.b2c (β q))
                  (pivPoly P Qd R w ht ρ Y' x y I_piv σ_term J)) =
          ∑ β : Fin (t + R) → Bool, (∏ q : Fin (t + R), if β q then ζ else 1 - ζ) *
            ∑ J ∈ indepSets H (P.S \ vs), ((lamc d ^ J.card : ℝ) : ℂ) *
              ∑ σ_term : Bool, MvPolynomial.eval (fun q => AH.b2c (β q))
                (pivPoly P Qd R w ht ρ Y' x y I_piv σ_term J) := fun I_piv => by
      simp_rw [hinner, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => ?_
      exact Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun σ_term _ => by ring
    simp_rw [hswap1, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    exact Finset.sum_congr rfl fun I_piv _ => Finset.sum_congr rfl fun J _ =>
      Finset.sum_congr rfl fun σ_term _ => by ring
  rw [hCpoly_expand, hRHS_swap]
  refine congrArg₂ (fun a b : ℂ => a * b) rfl ?_
  classical
  obtain ⟨hmkK_piv, hmkK_term, hmkK_ext, hmkK_card, hsum_K⟩ :=
    cpoly_indep_decomp P w ht Y' hY'ord hY'X hpiv_inj hterm_not hvs_eq hconsec hadj_iff
      hpiv_mem hterm_mem hX_ext
  let slotOf : V → Fin d := fun i => if hi : i ∈ Y' then (huniq_slot i hi).choose else ⟨0, by omega⟩
  have hslotOf : ∀ i (hi : i ∈ Y'), slotOf i = (huniq_slot i hi).choose := fun i hi => dif_pos hi
  obtain ⟨hside_part, hdir_at⟩ := cpoly_side_part P Qd w ht ρ Y' hY'ord huniq_slot slotOf hslotOf
  refine Finset.sum_congr rfl fun β _ => ?_
  refine congrArg₂ (fun a b : ℂ => a * b) rfl ?_
  rw [hsum_K]
  -- Apply `cpoly_step_a`, pull out `(qd d)⁻¹^t / cstar`, and apply `AH.v4_law` + `AH.v5_side`!
  let G_a : (Fin t → Bool) → ℂ := fun a =>
    ∑ J ∈ indepSets H (P.S \ vs), ((lamc d ^ J.card : ℝ) : ℂ) *
      ∑ σ_term : Bool,
        (if σ_term then (lamc d : ℂ) else 1) *
          (∏ k : Fin t, (1 + (((qd d)⁻¹ ^ pivDeficit P w Y' k - 1 : ℝ) : ℂ) * AH.b2c (a k))) *
          (∏ kk ∈ pivChords P w, (1 - AH.b2c (a kk.1) * AH.b2c (a kk.2))) *
          (∏ k ∈ termPivEdges P w, (1 - AH.b2c σ_term * AH.b2c (a k))) *
          (∏ i ∈ Y', (if a (ordOwnerFin P w ht i) then ((qd d)⁻¹ : ℂ) else 1) *
            (1 - AH.b2c (a (ordOwnerFin P w ht i)) * AH.b2c (decide (i ∈ J))) *
            sideFacC d (AH.b2c (winBBool β (ordOwnerFin P w ht i))) (AH.b2c (a (ordOwnerFin P w ht i)))
              (SCInterp.dirD P Qd w ρ i : ℂ) (SCInterp.dirE P Qd w ρ i : ℂ)
              (AH.b2c (decide (i ∈ J))) x y) *
          (∏ ks ∈ excSideSlotsPure P w Y',
            sideFacC d (AH.b2c (winBBool β ks.1)) (AH.b2c (a ks.1))
              (SCInterp.dirDs Qd ρ ks.1 : ℂ) (SCInterp.dirEs Qd w ρ ks.1 ks.2 : ℂ)
              ((AH.spinO (mkKP P w a σ_term J) (AH.slotAt P w ks.1 ks.2) : ℝ) : ℂ) x y) *
          (∏ v ∈ X \ Y',
            (1 - if P.GS.Adj (SCInterp.termV P w) v then AH.b2c σ_term * AH.b2c (decide (v ∈ J)) else 0) *
            (∏ k ∈ univ.filter (fun k : Fin t => P.GS.Adj (AH.pivAt P w k) v),
              (1 - AH.b2c (a k) * AH.b2c (decide (v ∈ J)))) *
            (∏ ks ∈ excSideSlotsAt P w Y' v,
              sideFacC d (AH.b2c (winBBool β ks.1)) (AH.b2c (a ks.1))
                (SCInterp.dirDs Qd ρ ks.1 : ℂ) (SCInterp.dirEs Qd w ρ ks.1 ks.2 : ℂ)
                (AH.b2c (decide (v ∈ J))) x y))
  have hL_G : (∑ a : Fin t → Bool, ∑ σ_term : Bool, ∑ J ∈ indepSets H (P.S \ vs),
      if IndepTP P w ht Y' a σ_term J then
        ((lamc d ^ (mkKP P w a σ_term J).card : ℝ) : ℂ) *
          ((AH.chainDensity d t (fun i => if h : i < t then AH.spinV (mkKP P w a σ_term J) (AH.pivAt P w ⟨i, h⟩) else 0)
            (AH.winB R (AH.boolSeq β)) : ℝ) : ℂ) *
          ∏ k : Fin t, ∏ s ∈ AH.sideSlots (AH.letterAt w k),
            sideFacC d ((AH.winB R (AH.boolSeq β) k.1 : ℝ) : ℂ)
              ((AH.spinV (mkKP P w a σ_term J) (AH.pivAt P w k) : ℝ) : ℂ)
              (SCInterp.dirDs Qd ρ k : ℂ) (SCInterp.dirEs Qd w ρ k s : ℂ)
              ((AH.spinO (mkKP P w a σ_term J) (AH.slotAt P w k s) : ℝ) : ℂ) x y else 0) =
      (((qd d)⁻¹ ^ t / AH.cstar d : ℝ) : ℂ) *
        ∑ a : Fin t → Bool,
          ((AH.statLaw d t a * AH.chainDensity d t (AH.boolSeq a) (AH.boolSeq (winBBool β)) : ℝ) : ℂ) * G_a a := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    dsimp only [G_a]
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J hJ => ?_
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ_term _ => ?_
    rw [cpoly_step_a hd hPath P Qd w ht ρ Y' hY'X hlt hordDeg_le huniq_slot hX_ext slotOf hslotOf
      hmkK_piv hmkK_ext hmkK_card hside_part hdir_at x y β a σ_term J hJ]
    ring
  rw [hL_G]
  refine congrArg₂ (fun a b : ℂ => a * b) rfl ?_
  -- Apply `AH.v4_law hd (winBBool β)`.
  have hv4_sum : ∑ a : Fin t → Bool,
        ((AH.statLaw d t a * AH.chainDensity d t (AH.boolSeq a) (AH.boolSeq (winBBool β)) : ℝ) : ℂ) * G_a a =
      ∑ I_piv : Fin t → Bool, (AH.statLaw d t I_piv : ℂ) *
        G_a (fun k => !(winBBool β k) && I_piv k) := by
    have hv4C : ∀ a : Fin t → Bool,
        ((AH.statLaw d t a * AH.chainDensity d t (AH.boolSeq a) (AH.boolSeq (winBBool β)) : ℝ) : ℂ) =
          ∑ I_piv : Fin t → Bool, if (∀ k, a k = (!(winBBool β k) && I_piv k)) then (AH.statLaw d t I_piv : ℂ) else 0 := by
      intro a
      have h := congrArg ((↑) : ℝ → ℂ) (AH.v4_law hd (winBBool β) a)
      rw [Complex.ofReal_sum] at h
      exact h.trans (Finset.sum_congr rfl fun I_piv _ => by split_ifs <;> simp)
    simp_rw [hv4C, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I_piv _ => ?_
    have hcond : ∀ a : Fin t → Bool,
        (if (∀ k, a k = (!(winBBool β k) && I_piv k)) then (AH.statLaw d t I_piv : ℂ) else 0) * G_a a =
          if a = (fun k => !(winBBool β k) && I_piv k) then (AH.statLaw d t I_piv : ℂ) * G_a a else 0 := by
      intro a
      by_cases h : a = (fun k => !(winBBool β k) && I_piv k)
      · rw [if_pos h, if_pos (fun k => congrFun h k)]
      · rw [if_neg h, if_neg (fun hall => h (funext hall)), zero_mul]
    simp_rw [hcond]
    rw [Finset.sum_ite_eq' univ (fun k => !(winBBool β k) && I_piv k)]
    simp
  rw [hv4_sum]
  -- Match `G_a (fun k => !winBBool β k && I_piv k)` with `∑ J, ∑ σ_term, eval (b2c ∘ β) (pivPoly ...)`.
  refine Finset.sum_congr rfl fun I_piv _ => ?_
  refine congrArg₂ (fun a b : ℂ => a * b) rfl ?_
  dsimp only [G_a]
  refine Finset.sum_congr rfl fun J hJ => ?_
  refine congrArg₂ (fun a b : ℂ => a * b) rfl ?_
  have hJsub : J ⊆ P.S \ vs := (SCClock.mem_indepSets.1 hJ).1
  refine Finset.sum_congr rfl fun σ_term _ => ?_
  set aI : Fin t → Bool := fun k => !(winBBool β k) && I_piv k
  rw [hEvalFac I_piv σ_term J (fun q => AH.b2c (β q))]
  have hqne : (qd d : ℂ) ≠ 0 := by exact_mod_cast (qd_pos hd).ne'
  have hY'_v5 : (∏ i ∈ Y', (if aI (ordOwnerFin P w ht i) then ((qd d)⁻¹ : ℂ) else 1) *
        (1 - AH.b2c (aI (ordOwnerFin P w ht i)) * AH.b2c (decide (i ∈ J))) *
        sideFacC d (AH.b2c (winBBool β (ordOwnerFin P w ht i))) (AH.b2c (aI (ordOwnerFin P w ht i)))
          (SCInterp.dirD P Qd w ρ i : ℂ) (SCInterp.dirE P Qd w ρ i : ℂ)
          (AH.b2c (decide (i ∈ J))) x y) =
      ∏ i ∈ Y', SCSparse.ellC d
        (yTildeAt d (winC R (fun q => AH.b2c (β q)) (ordOwnerFin P w ht i))
          (I_piv (ordOwnerFin P w ht i)) (SCInterp.dirD P Qd w ρ i) (SCInterp.dirE P Qd w ρ i) x y)
        (decide (i ∈ J)) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    set k := ordOwnerFin P w ht i
    have hwin_eq : winC R (fun q => AH.b2c (β q)) k = AH.b2c (winBBool β k) := by
      have h := eval_winMonom_b2c β k
      unfold winMonom at h
      unfold winC winBBool
      simpa [map_prod] using h
    rw [hwin_eq]
    have hv5 := AH.v5_side hd (winBBool β k) (I_piv k) (decide (i ∈ J))
      (x * (SCInterp.dirD P Qd w ρ i : ℂ) + y * (SCInterp.dirE P Qd w ρ i : ℂ))
    have hsf_eq : sideFacC d (AH.b2c (winBBool β k)) (AH.b2c (aI k))
          (SCInterp.dirD P Qd w ρ i : ℂ) (SCInterp.dirE P Qd w ρ i : ℂ)
          (AH.b2c (decide (i ∈ J))) x y =
        1 + (AH.b2c (winBBool β k) * ((AH.p0 d : ℂ) + (x * (SCInterp.dirD P Qd w ρ i : ℂ) + y * (SCInterp.dirE P Qd w ρ i : ℂ))) +
          (1 - AH.b2c (winBBool β k)) * ((x * (SCInterp.dirD P Qd w ρ i : ℂ) + y * (SCInterp.dirE P Qd w ρ i : ℂ)) / (1 - (AH.p0 d : ℂ)))) *
          (((AH.pd d : ℂ) * (1 - AH.b2c (aI k)) - AH.b2c (decide (i ∈ J))) / (qd d : ℂ)) := by
      unfold sideFacC; push_cast; ring
    have hXsp : (1 - AH.b2c (decide (i ∈ J))) / (qd d : ℂ) - 1 = (SCSparse.xSpin d (decide (i ∈ J)) : ℂ) := by
      have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hd1 : (d : ℂ) - 1 ≠ 0 := by exact_mod_cast (by linarith : (d : ℝ) - 1 ≠ 0)
      have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (d : ℝ) ≠ 0)
      cases decide (i ∈ J) <;> simp only [AH.b2c, SCSparse.xSpin, qd, Bool.false_eq_true, ↓reduceIte] <;>
        push_cast <;> field_simp <;> ring
    rw [hsf_eq, mul_assoc, hv5, hXsp]
    unfold SCSparse.ellC yTildeAt
    dsimp only [aI]
    by_cases hb : (!winBBool β k && I_piv k) = true
    · simp only [if_pos hb, pow_one, ← mul_assoc, inv_mul_cancel₀ hqne, one_mul]
    · simp only [if_neg hb, pow_zero, one_mul]
  -- Check `excPureEval` at `b2c ∘ β`.
  have hpure_eq : excPureEval P Qd R w ρ Y' x y (fun q => AH.b2c (β q)) I_piv σ_term =
      (if σ_term then (lamc d : ℂ) else 1) *
        (∏ k : Fin t, (1 + (((qd d)⁻¹ ^ pivDeficit P w Y' k - 1 : ℝ) : ℂ) * AH.b2c (aI k))) *
        (∏ kk ∈ pivChords P w, (1 - AH.b2c (aI kk.1) * AH.b2c (aI kk.2))) *
        (∏ k ∈ termPivEdges P w, (1 - AH.b2c σ_term * AH.b2c (aI k))) *
        (∏ ks ∈ excSideSlotsPure P w Y',
          sideFacC d (AH.b2c (winBBool β ks.1)) (AH.b2c (aI ks.1))
            (SCInterp.dirDs Qd ρ ks.1 : ℂ) (SCInterp.dirEs Qd w ρ ks.1 ks.2 : ℂ)
            ((AH.spinO (mkKP P w aI σ_term J) (AH.slotAt P w ks.1 ks.2) : ℝ) : ℂ) x y) := by
    unfold excPureEval excPureP
    simp only [map_mul, map_prod, map_add, map_sub, map_one, eval_C, eval_maskSpinP_b2c, eval_sideFacP,
      eval_winMonom_b2c]
    refine congrArg₂ (fun a b : ℂ => a * b) rfl ?_
    refine Finset.prod_congr rfl fun ks hks => ?_
    refine congrArg (fun z : ℂ => sideFacC d (AH.b2c (winBBool β ks.1)) (AH.b2c (aI ks.1))
      (SCInterp.dirDs Qd ρ ks.1 : ℂ) (SCInterp.dirEs Qd w ρ ks.1 ks.2 : ℂ) z x y) ?_
    unfold pureSlotSpinP
    cases hsat : AH.slotAt P w ks.1 ks.2 with
    | none => simp [AH.spinO]
    | some v =>
      dsimp only
      split_ifs with hpiv htm
      · rw [eval_maskSpinP_b2c]
        have hv_eq : v = AH.pivAt P w hpiv.choose := hpiv.choose_spec.symm
        conv_rhs => rw [hv_eq]
        simp only [AH.spinO, AH.spinV, hmkK_piv aI σ_term J hJsub]
        change AH.b2c (aI hpiv.choose) = _
        cases aI hpiv.choose <;> simp [AH.b2c]
      · rw [eval_C, htm]
        simp only [AH.spinO, AH.spinV, hmkK_term aI σ_term J hJsub]
        cases σ_term <;> simp [AH.b2c]
      · simp only [map_zero, AH.spinO, AH.spinV]
        have hv_not_vs : v ∉ vs := by
          rw [hvs_eq, Finset.mem_insert, Finset.mem_image]
          rintro (rfl | ⟨k', -, rfl⟩)
          · exact htm rfl
          · exact hpiv ⟨k', rfl⟩
        have hv_not_S : v ∉ P.S := by
          intro hvS
          have hadj := hslot_adj_GS ks.1 ks.2 v hsat hvS
          have hk_vs : AH.pivAt P w ks.1 ∈ vs := by
            rw [hvs_eq]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          have hvX : v ∈ X := Finset.mem_filter.2 ⟨Finset.mem_univ _, hv_not_vs, AH.pivAt P w ks.1, hk_vs, hadj⟩
          simp only [excSideSlotsPure, excSideSlots, Finset.mem_filter, Finset.mem_univ, true_and] at hks
          by_cases hvY' : v ∈ Y'
          · exact hks.1.2 v hvY' hsat
          · exact hks.2 v (Finset.mem_sdiff.2 ⟨hvX, hvY'⟩) hsat
        have hv_not_K : v ∉ mkKP P w aI σ_term J := by
          rw [hmkK_ext aI σ_term J hJsub v hv_not_vs]
          intro hvJ; exact hv_not_S (Finset.mem_sdiff.1 (hJsub hvJ)).1
        simp [hv_not_K]
  -- Check `excSiteEval` at `b2c ∘ β`.
  have hsite_eq : (∏ v ∈ X \ Y', excSiteEval P Qd R w ρ Y' x y (fun q => AH.b2c (β q)) I_piv σ_term v (decide (v ∈ J))) =
      ∏ v ∈ X \ Y',
        (1 - if P.GS.Adj (SCInterp.termV P w) v then AH.b2c σ_term * AH.b2c (decide (v ∈ J)) else 0) *
        (∏ k ∈ univ.filter (fun k : Fin t => P.GS.Adj (AH.pivAt P w k) v),
          (1 - AH.b2c (aI k) * AH.b2c (decide (v ∈ J)))) *
        (∏ ks ∈ excSideSlotsAt P w Y' v,
          sideFacC d (AH.b2c (winBBool β ks.1)) (AH.b2c (aI ks.1))
            (SCInterp.dirDs Qd ρ ks.1 : ℂ) (SCInterp.dirEs Qd w ρ ks.1 ks.2 : ℂ)
            (AH.b2c (decide (v ∈ J))) x y) := by
    refine Finset.prod_congr rfl fun v _ => ?_
    unfold excSiteEval excSiteP
    simp only [map_mul, map_prod, map_sub, map_one, eval_C, eval_maskSpinP_b2c, eval_sideFacP,
      eval_winMonom_b2c]
    refine congrArg₂ (fun a b : ℂ => a * b) ?_ rfl
    refine congrArg₂ (fun a b : ℂ => a * b) ?_ rfl
    split_ifs <;> simp
  rw [← hY'_v5, hpure_eq, hsite_eq]
  ring

end N
end SCV6
end CritFPTAS
