import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CritFPTAS.IntegT14A2
import CritFPTAS.AHBern
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# SNCUBE definitions and proved infrastructure, part P: placement systems, (B24), (B21) helpers

Workstream `sncube`; design log `reports/SCCUBE-design.md` (§10, round-1 plan).  **Sorry-free.**
Split out of the frozen `SCCubePlace.lean` in round 1 (2026-12-23): every definition and every proved
lemma of that file, verbatim (same names, namespace, statements and bodies), so that provers can
import them without importing an open `sorry`.  The open (B20) nodes and the assembled targets
`PlacementSys.b20`, `PlacementSys.b21` stay in the frozen skeleton `SCCubePlace.lean`.

Sources: `proof/placement.md` §§1, 2, 4 (quoted in `SCCubePlace.lean`).

Contents (all PROVED, standard axioms).  (B24) `b24` with `b24C`, `row_sum_pow_natAbs_le`,
`exp_neg_mul_abs_int`, `row_sum_exp_abs_le` (reuses `CritFPTAS.I14.schur_bound`).  Placement
systems: `PlacementSys` (+ `Allowed`, `partSum`, `partSumPoly`, `vw`, `load`, `Qsum`), `b20C`.
(B21) helpers: `PlacementSys.b21_linear`, `PlacementSys.max_pow_le_exp`, `coeff_le_of_torus`,
`norm_eval_le_of_coeff`, `poly_growth` (reuses `AH.sum_circPt_inv_pow_mul_pow`, `AH.norm_circPt`
and the tensor-power limit `tendsto_pow_const_div_const_pow_of_one_lt`).
-/

namespace CritFPTAS.SCCube

open Finset

/-! ## (B24): the Schur load bound -/

/-- The constant of (B24): `((1 + e^{−η})/(1 − e^{−η}))²`. -/
noncomputable def b24C (η : ℝ) : ℝ := ((1 + Real.exp (-η)) / (1 - Real.exp (-η))) ^ 2

/-- Row sums of the kernel `r^{|i−j|}` over any finite set of integers are at most
`(1+r)/(1−r)`. -/
theorem row_sum_pow_natAbs_le (F : Finset ℤ) (i : ℤ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑ j ∈ F, r ^ (i - j).natAbs ≤ (1 + r) / (1 - r) := by
  have h1r : 0 < 1 - r := by linarith
  rw [← Finset.sum_filter_add_sum_filter_not F (fun j => i ≤ j)]
  -- the part `j ≥ i`
  have hA : ∑ j ∈ F.filter (fun j => i ≤ j), r ^ (i - j).natAbs ≤ 1 / (1 - r) := by
    have hinj : Set.InjOn (fun j : ℤ => (j - i).toNat) (F.filter (fun j => i ≤ j) : Set ℤ) := by
      intro x hx y hy hxy
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
      simp only at hxy
      omega
    have e : ∑ j ∈ F.filter (fun j => i ≤ j), r ^ (i - j).natAbs =
        ∑ n ∈ (F.filter (fun j => i ≤ j)).image (fun j => (j - i).toNat), r ^ n := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun j hj => ?_
      have := (Finset.mem_filter.1 hj).2
      congr 1
      omega
    rw [e]
    set S := (F.filter (fun j => i ≤ j)).image (fun j => (j - i).toNat)
    have hsub : S ⊆ Finset.Ico 0 (S.sup id + 1) := by
      intro n hn
      simp only [Finset.mem_Ico, zero_le, true_and]
      exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)
    calc ∑ n ∈ S, r ^ n ≤ ∑ n ∈ Finset.Ico 0 (S.sup id + 1), r ^ n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => pow_nonneg hr0 n
      _ ≤ r ^ 0 / (1 - r) := geom_sum_Ico_le_of_lt_one hr0 hr1
      _ = 1 / (1 - r) := by rw [pow_zero]
  -- the part `j < i`
  have hB : ∑ j ∈ F.filter (fun j => ¬ i ≤ j), r ^ (i - j).natAbs ≤ r / (1 - r) := by
    have hinj : Set.InjOn (fun j : ℤ => (i - j).toNat) (F.filter (fun j => ¬ i ≤ j) : Set ℤ) := by
      intro x hx y hy hxy
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
      simp only at hxy
      omega
    have e : ∑ j ∈ F.filter (fun j => ¬ i ≤ j), r ^ (i - j).natAbs =
        ∑ n ∈ (F.filter (fun j => ¬ i ≤ j)).image (fun j => (i - j).toNat), r ^ n := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun j hj => ?_
      have := (Finset.mem_filter.1 hj).2
      congr 1
      omega
    rw [e]
    set S := (F.filter (fun j => ¬ i ≤ j)).image (fun j => (i - j).toNat)
    have hsub : S ⊆ Finset.Ico 1 (S.sup id + 1) := by
      intro n hn
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hn
      have := (Finset.mem_filter.1 hj).2
      simp only [Finset.mem_Ico]
      exact ⟨by omega, Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)⟩
    calc ∑ n ∈ S, r ^ n ≤ ∑ n ∈ Finset.Ico 1 (S.sup id + 1), r ^ n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => pow_nonneg hr0 n
      _ ≤ r ^ 1 / (1 - r) := geom_sum_Ico_le_of_lt_one hr0 hr1
      _ = r / (1 - r) := by rw [pow_one]
  calc _ ≤ 1 / (1 - r) + r / (1 - r) := add_le_add hA hB
    _ = (1 + r) / (1 - r) := (add_div _ _ _).symm

/-- `e^{−η|k|} = (e^{−η})^{|k|}` on integers. -/
theorem exp_neg_mul_abs_int (η : ℝ) (k : ℤ) :
    Real.exp (-η * |((k : ℤ) : ℝ)|) = Real.exp (-η) ^ k.natAbs := by
  rw [← Real.exp_nat_mul]
  congr 1
  rw [Nat.cast_natAbs, Int.cast_abs]
  ring

/-- Row sums of the (B24) kernel `e^{−η|i−j|}` are at most `(1+e^{−η})/(1−e^{−η})`. -/
theorem row_sum_exp_abs_le (F : Finset ℤ) (i : ℤ) {η : ℝ} (hη : 0 < η) :
    ∑ j ∈ F, Real.exp (-η * |((i - j : ℤ) : ℝ)|) ≤
      (1 + Real.exp (-η)) / (1 - Real.exp (-η)) := by
  have hr1 : Real.exp (-η) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  simp_rw [exp_neg_mul_abs_int]
  exact row_sum_pow_natAbs_le F i (Real.exp_pos _).le hr1

/-- **(B24)** (`proof/placement.md` §4): if every item's support is covered by intervals of radius
`rad C j` around its issuing positions `j ∈ P C`, and `p j` bounds the load at `j` priced by
`e^{η rad}`, then `q_i ≤ Σ_j e^{−η|i−j|} p_j` and `Σ_{i∈T} q_i² ≤ C_η Σ_j p_j²` for every finite
`T`, with `C_η = b24C η`. -/
theorem b24 {ι : Type*} [Fintype ι] (supp P : ι → Finset ℤ) (rad : ι → ℤ → ℝ) (v : ι → ℝ)
    (η : ℝ) (hη : 0 < η) (hv : ∀ C, 0 ≤ v C)
    (hcover : ∀ C, ∀ i ∈ supp C, ∃ j ∈ P C, |((i - j : ℤ) : ℝ)| ≤ rad C j)
    (p : ℤ → ℝ)
    (hp : ∀ j, ∑ C, (if j ∈ P C then v C * Real.exp (η * rad C j) else 0) ≤ p j) :
    (∀ i : ℤ, (∑ C, if i ∈ supp C then v C else 0) ≤
        ∑ j ∈ Finset.univ.biUnion P, Real.exp (-η * |((i - j : ℤ) : ℝ)|) * p j) ∧
    ∀ T : Finset ℤ, ∑ i ∈ T, (∑ C, if i ∈ supp C then v C else 0) ^ 2 ≤
        b24C η * ∑ j ∈ Finset.univ.biUnion P, p j ^ 2 := by
  classical
  set Pall := Finset.univ.biUnion P with hPall
  set q : ℤ → ℝ := fun i => ∑ C, if i ∈ supp C then v C else 0 with hq
  have hp0 : ∀ j, 0 ≤ p j := fun j =>
    le_trans (Finset.sum_nonneg fun C _ => by
      split_ifs
      · exact mul_nonneg (hv C) (Real.exp_pos _).le
      · exact le_rfl) (hp j)
  have hq0 : ∀ i, 0 ≤ q i := fun i => Finset.sum_nonneg fun C _ => by
    split_ifs
    · exact hv C
    · exact le_rfl
  -- part 1
  have part1 : ∀ i : ℤ, q i ≤ ∑ j ∈ Pall, Real.exp (-η * |((i - j : ℤ) : ℝ)|) * p j := by
    intro i
    have hC : ∀ C, (if i ∈ supp C then v C else 0) ≤
        ∑ j ∈ Pall, Real.exp (-η * |((i - j : ℤ) : ℝ)|) *
          (if j ∈ P C then v C * Real.exp (η * rad C j) else 0) := by
      intro C
      split_ifs with hi
      · obtain ⟨j₀, hj₀, hrad⟩ := hcover C i hi
        have hj₀' : j₀ ∈ Pall := Finset.mem_biUnion.2 ⟨C, Finset.mem_univ _, hj₀⟩
        have hterm : v C ≤ Real.exp (-η * |((i - j₀ : ℤ) : ℝ)|) *
            (if j₀ ∈ P C then v C * Real.exp (η * rad C j₀) else 0) := by
          rw [if_pos hj₀, ← mul_assoc, mul_comm _ (v C), mul_assoc, ← Real.exp_add]
          have : 0 ≤ -η * |((i - j₀ : ℤ) : ℝ)| + η * rad C j₀ := by nlinarith
          calc v C = v C * 1 := (mul_one _).symm
            _ ≤ v C * Real.exp (-η * |((i - j₀ : ℤ) : ℝ)| + η * rad C j₀) :=
              mul_le_mul_of_nonneg_left (Real.one_le_exp this) (hv C)
        refine le_trans hterm (Finset.single_le_sum (f := fun j =>
          Real.exp (-η * |((i - j : ℤ) : ℝ)|) *
            (if j ∈ P C then v C * Real.exp (η * rad C j) else 0)) (fun j _ => ?_) hj₀')
        refine mul_nonneg (Real.exp_pos _).le ?_
        split_ifs
        · exact mul_nonneg (hv C) (Real.exp_pos _).le
        · exact le_rfl
      · refine Finset.sum_nonneg fun j _ => mul_nonneg (Real.exp_pos _).le ?_
        split_ifs
        · exact mul_nonneg (hv C) (Real.exp_pos _).le
        · exact le_rfl
    calc q i ≤ ∑ C, ∑ j ∈ Pall, Real.exp (-η * |((i - j : ℤ) : ℝ)|) *
          (if j ∈ P C then v C * Real.exp (η * rad C j) else 0) := Finset.sum_le_sum fun C _ => hC C
      _ = ∑ j ∈ Pall, Real.exp (-η * |((i - j : ℤ) : ℝ)|) *
          ∑ C, (if j ∈ P C then v C * Real.exp (η * rad C j) else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
      _ ≤ ∑ j ∈ Pall, Real.exp (-η * |((i - j : ℤ) : ℝ)|) * p j :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hp j) (Real.exp_pos _).le
  refine ⟨part1, fun T => ?_⟩
  -- part 2: Schur on the finite set `T ∪ Pall`
  set U := T ∪ Pall with hU
  set s := (1 + Real.exp (-η)) / (1 - Real.exp (-η)) with hs
  have hr1 : Real.exp (-η) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hs0 : 0 ≤ s := div_nonneg (by linarith [Real.exp_pos (-η)]) (by linarith)
  let Kk : U → U → ℝ := fun a b => Real.exp (-η * |(((a : ℤ) - (b : ℤ) : ℤ) : ℝ)|)
  let x : U → ℝ := fun a => if (a : ℤ) ∈ T then q a else 0
  let y : U → ℝ := fun b => if (b : ℤ) ∈ Pall then p b else 0
  have hK0 : ∀ a b, 0 ≤ Kk a b := fun a b => (Real.exp_pos _).le
  have hsumU : ∀ (f : ℤ → ℝ), ∑ a : U, f a = ∑ a ∈ U, f a := fun f =>
    Finset.sum_coe_sort U f
  have hrow : ∀ a, ∑ b, Kk a b ≤ s := by
    intro a
    rw [hsumU (fun b => Real.exp (-η * |(((a : ℤ) - b : ℤ) : ℝ)|))]
    exact row_sum_exp_abs_le U a hη
  have hcol : ∀ b, ∑ a, Kk a b ≤ s := by
    intro b
    have e : ∀ a : U, Kk a b = Real.exp (-η * |(((b : ℤ) - (a : ℤ) : ℤ) : ℝ)|) := by
      intro a
      simp only [Kk]
      congr 2
      push_cast
      rw [abs_sub_comm]
    simp_rw [e]
    rw [hsumU (fun a => Real.exp (-η * |(((b : ℤ) - a : ℤ) : ℝ)|))]
    exact row_sum_exp_abs_le U b hη
  have hx0 : ∀ a, 0 ≤ x a := fun a => by
    simp only [x]; split_ifs
    · exact hq0 _
    · exact le_rfl
  have hy0 : ∀ b, 0 ≤ y b := fun b => by
    simp only [y]; split_ifs
    · exact hp0 _
    · exact le_rfl
  have hschur := CritFPTAS.I14.schur_bound Kk s hK0 hrow hcol x y hx0 hy0
  -- `x a ≤ Σ_b K a b y b`
  have hxK : ∀ a, x a ≤ ∑ b, Kk a b * y b := by
    intro a
    simp only [x]
    split_ifs with ha
    · calc q a ≤ ∑ j ∈ Pall, Real.exp (-η * |(((a : ℤ) - j : ℤ) : ℝ)|) * p j := part1 a
        _ = ∑ b ∈ U, Real.exp (-η * |(((a : ℤ) - b : ℤ) : ℝ)|) *
              (if b ∈ Pall then p b else 0) := by
            rw [← Finset.sum_subset (Finset.subset_union_right (s₁ := T))]
            · refine Finset.sum_congr rfl fun j hj => ?_
              rw [if_pos hj]
            · intro j _ hj
              rw [if_neg hj, mul_zero]
        _ = ∑ b, Kk a b * y b := by
            rw [← hsumU (fun b => Real.exp (-η * |(((a : ℤ) - b : ℤ) : ℝ)|) *
              (if b ∈ Pall then p b else 0))]
    · exact Finset.sum_nonneg fun b _ => mul_nonneg (hK0 a b) (hy0 b)
  set A := ∑ a, x a ^ 2 with hA
  set B := ∑ b, y b ^ 2 with hB
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun b _ => sq_nonneg _
  have hAle : A ≤ s * Real.sqrt A * Real.sqrt B := by
    calc A = ∑ a, x a * x a := by simp only [hA, sq]
      _ ≤ ∑ a, x a * ∑ b, Kk a b * y b :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hxK a) (hx0 a)
      _ = ∑ a, ∑ b, x a * Kk a b * y b := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by ring
      _ ≤ s * Real.sqrt A * Real.sqrt B := hschur
  have hsqA : Real.sqrt A ≤ s * Real.sqrt B := by
    rcases (Real.sqrt_nonneg A).eq_or_lt with h | h
    · rw [← h]; exact mul_nonneg hs0 (Real.sqrt_nonneg _)
    · have : Real.sqrt A * Real.sqrt A ≤ (s * Real.sqrt B) * Real.sqrt A := by
        rw [Real.mul_self_sqrt hA0]; linarith [hAle]
      exact le_of_mul_le_mul_right this h
  have hAB : A ≤ s ^ 2 * B := by
    have h2 := mul_self_le_mul_self (Real.sqrt_nonneg A) hsqA
    rw [Real.mul_self_sqrt hA0] at h2
    calc A ≤ s * Real.sqrt B * (s * Real.sqrt B) := h2
      _ = s ^ 2 * (Real.sqrt B * Real.sqrt B) := by ring
      _ = s ^ 2 * B := by rw [Real.mul_self_sqrt hB0]
  have hAT : ∑ i ∈ T, q i ^ 2 = A := by
    rw [hA, hsumU (fun a => (if a ∈ T then q a else 0) ^ 2)]
    rw [← Finset.sum_subset (Finset.subset_union_left (s₂ := Pall))]
    · exact Finset.sum_congr rfl fun i hi => by rw [if_pos hi]
    · intro i _ hi; rw [if_neg hi]; ring
  have hBP : B = ∑ j ∈ Pall, p j ^ 2 := by
    rw [hB, hsumU (fun b => (if b ∈ Pall then p b else 0) ^ 2)]
    rw [← Finset.sum_subset (Finset.subset_union_right (s₁ := T))]
    · exact Finset.sum_congr rfl fun j hj => by rw [if_pos hj]
    · intro j _ hj; rw [if_neg hj]; ring
  calc ∑ i ∈ T, q i ^ 2 = A := hAT
    _ ≤ s ^ 2 * B := hAB
    _ = b24C η * ∑ j ∈ Pall, p j ^ 2 := by rw [hBP, b24C]

/-! ## (B20), (B21): the placement system -/

/-- A finite placement system (`proof/placement.md` §1): items with nonempty finite supports in a
finite set of sites, and a symmetric reflexive conflict relation requiring intersecting
supports. -/
structure PlacementSys (Site Item : Type*) [DecidableEq Site] where
  /-- the support `S_C` -/
  supp : Item → Finset Site
  supp_nonempty : ∀ C, (supp C).Nonempty
  /-- the conflict relation -/
  conflict : Item → Item → Prop
  conflict_refl : ∀ C, conflict C C
  conflict_symm : ∀ C C', conflict C C' → conflict C' C
  conflict_meet : ∀ C C', conflict C C' → (supp C ∩ supp C').Nonempty

namespace PlacementSys

variable {Site Item : Type*} [Fintype Site] [DecidableEq Site] [Fintype Item] [DecidableEq Item]
variable (S : PlacementSys Site Item)

/-- An allowed placement: a set of items without conflicts. -/
def Allowed (A : Finset Item) : Prop := ∀ C ∈ A, ∀ C' ∈ A, C ≠ C' → ¬ S.conflict C C'

open Classical in
/-- The placement sum over a sublist `L`: `Σ_{A ⊆ L allowed} ∏_{C∈A} a_C` (empty placement
included). -/
noncomputable def partSum (a : Item → ℂ) (L : Finset Item) : ℂ :=
  ∑ A ∈ L.powerset.filter S.Allowed, ∏ C ∈ A, a C

open Classical in
/-- The same sum as a polynomial (for (B21)): `Σ_{A ⊆ L allowed} ∏_{C∈A} a_C(z)`. -/
noncomputable def partSumPoly (a : Item → MvPolynomial Site ℂ) (L : Finset Item) :
    MvPolynomial Site ℂ :=
  ∑ A ∈ L.powerset.filter S.Allowed, ∏ C ∈ A, a C

/-- `v_C = e^{η|S_C|} w_C`. -/
noncomputable def vw (η : ℝ) (w : Item → ℝ) (C : Item) : ℝ :=
  Real.exp (η * (S.supp C).card) * w C

open Classical in
/-- The load `q_i = Σ_{C ∈ L : i ∈ S_C} v_C` of the items of `L` at site `i`. -/
noncomputable def load (η : ℝ) (w : Item → ℝ) (L : Finset Item) (i : Site) : ℝ :=
  ∑ C ∈ L.filter (fun C => i ∈ S.supp C), S.vw η w C

/-- `Q = Σ_i q_i²` for the items of `L`. -/
noncomputable def Qsum (η : ℝ) (w : Item → ℝ) (L : Finset Item) : ℝ :=
  ∑ i, (S.load η w L i) ^ 2

end PlacementSys

/-- The constant of (B20): `C_η = 4 + 2/δ`, `δ = min(1/8, η/4)` (`placement.md:21–31`). -/
noncomputable def b20C (η : ℝ) : ℝ := 4 + 2 / min (1 / 8) (η / 4)

namespace PlacementSys

variable {Site Item : Type*} [Fintype Site] [DecidableEq Site] [Fintype Item] [DecidableEq Item]
variable (S : PlacementSys Site Item)

omit [DecidableEq Item] in
/-- **Node B21-LINEAR** (`placement.md:45`): "(B20) on the unit polydisk costs at most
`Σ_i q_i αH_i ≤ Q + α² Σ H_i²` more than at zero in its linear sum." -/
theorem b21_linear (a : Item → MvPolynomial Site ℂ) (w : Item → ℝ) (η α : ℝ) (hη : 0 ≤ η)
    (hα : 0 < α) (H : Site → ℝ) (hH : ∀ i, 0 ≤ H i) (z : Site → ℂ)
    (hw0 : ∀ C, 0 ≤ w C)
    (hdiff : ‖∑ C, (MvPolynomial.eval z (a C) - MvPolynomial.eval 0 (a C))‖ ≤
      ∑ C, w C * ∑ i ∈ S.supp C, min 1 (α * H i)) :
    (∑ C, MvPolynomial.eval z (a C)).re ≤
      (∑ C, MvPolynomial.eval 0 (a C)).re + S.Qsum η w Finset.univ + α ^ 2 * ∑ i, H i ^ 2 := by
  classical
  have h1 : (∑ C, MvPolynomial.eval z (a C)).re - (∑ C, MvPolynomial.eval 0 (a C)).re ≤
      ∑ C, w C * ∑ i ∈ S.supp C, min 1 (α * H i) := by
    rw [← Complex.sub_re, ← Finset.sum_sub_distrib]
    exact (Complex.re_le_norm _).trans hdiff
  -- exchange the sums: `Σ_C w_C Σ_{i∈S_C} m_i = Σ_i (Σ_{C∋i} w_C) m_i`
  have h2 : ∑ C, w C * ∑ i ∈ S.supp C, min 1 (α * H i) =
      ∑ i, (∑ C ∈ Finset.univ.filter (fun C => i ∈ S.supp C), w C) * min 1 (α * H i) := by
    have e1 : ∀ C, w C * ∑ i ∈ S.supp C, min 1 (α * H i) =
        ∑ i, if i ∈ S.supp C then w C * min 1 (α * H i) else 0 := by
      intro C
      rw [Finset.mul_sum, ← Finset.sum_filter]
      congr 1
      ext i; simp
    simp_rw [e1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Finset.sum_filter]
  have h3 : ∀ i, (∑ C ∈ Finset.univ.filter (fun C => i ∈ S.supp C), w C) ≤
      S.load η w Finset.univ i := by
    intro i
    refine Finset.sum_le_sum fun C _ => ?_
    have : 1 ≤ Real.exp (η * (S.supp C).card) := Real.one_le_exp (by positivity)
    simp only [vw]
    nlinarith [hw0 C]
  have hload0 : ∀ i, 0 ≤ S.load η w Finset.univ i := fun i =>
    Finset.sum_nonneg fun C _ => mul_nonneg (Real.exp_pos _).le (hw0 C)
  have h4 : ∀ i, (∑ C ∈ Finset.univ.filter (fun C => i ∈ S.supp C), w C) * min 1 (α * H i) ≤
      S.load η w Finset.univ i ^ 2 + α ^ 2 * H i ^ 2 := by
    intro i
    have hm0 : 0 ≤ min 1 (α * H i) := le_min zero_le_one (mul_nonneg hα.le (hH i))
    have hm : min 1 (α * H i) ≤ α * H i := min_le_right _ _
    have hw' : 0 ≤ ∑ C ∈ Finset.univ.filter (fun C => i ∈ S.supp C), w C :=
      Finset.sum_nonneg fun C _ => hw0 C
    calc (∑ C ∈ Finset.univ.filter (fun C => i ∈ S.supp C), w C) * min 1 (α * H i)
        ≤ S.load η w Finset.univ i * (α * H i) :=
          mul_le_mul (h3 i) hm hm0 (hload0 i)
      _ ≤ S.load η w Finset.univ i ^ 2 + α ^ 2 * H i ^ 2 := by
          nlinarith [sq_nonneg (S.load η w Finset.univ i - α * H i)]
  have h5 : ∑ i, (∑ C ∈ Finset.univ.filter (fun C => i ∈ S.supp C), w C) * min 1 (α * H i) ≤
      S.Qsum η w Finset.univ + α ^ 2 * ∑ i, H i ^ 2 := by
    calc _ ≤ ∑ i, (S.load η w Finset.univ i ^ 2 + α ^ 2 * H i ^ 2) := Finset.sum_le_sum fun i _ => h4 i
      _ = S.Qsum η w Finset.univ + α ^ 2 * ∑ i, H i ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
  linarith [h1, h2 ▸ h5]

/-- `max(1, x)^D ≤ e^{D x²}` for `x ≥ 0`: the source's "adds at most `D Σ log b_i`" with
`log b_i ≤ α²H_i²`. -/
theorem max_pow_le_exp (x : ℝ) (hx : 0 ≤ x) (D : ℕ) :
    (max 1 x) ^ D ≤ Real.exp (D * x ^ 2) := by
  rw [show (D : ℝ) * x ^ 2 = D * (x ^ 2) from rfl, Real.exp_nat_mul]
  refine pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) ?_ D
  rcases le_total x 1 with h | h
  · rw [max_eq_left h]; exact Real.one_le_exp (sq_nonneg x)
  · rw [max_eq_right h]
    have := Real.add_one_le_exp (x ^ 2)
    nlinarith

end PlacementSys

/-- Coefficients of a polynomial of degree `≤ E` per variable are bounded by its maximum on the
torus (exact averaging over `(E+1)`-th roots of unity, `AH.sum_circPt_inv_pow_mul_pow`). -/
theorem coeff_le_of_torus {Site : Type*} [Fintype Site] [DecidableEq Site]
    (R : MvPolynomial Site ℂ) (E : ℕ) (hdeg : ∀ i, MvPolynomial.degreeOf i R ≤ E) (M : ℝ)
    (hM : ∀ z : Site → ℂ, (∀ i, ‖z i‖ = 1) → ‖MvPolynomial.eval z R‖ ≤ M) (d : Site →₀ ℕ) :
    ‖AddMonoidAlgebra.coeff R d‖ ≤ M := by
  classical
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (fun _ => 1) (fun _ => by simp))
  by_cases hd : ∀ i, d i ≤ E
  swap
  · push Not at hd
    obtain ⟨i, hi⟩ := hd
    have h0 : AddMonoidAlgebra.coeff R d = 0 := by
      by_contra h
      have := MvPolynomial.monomial_le_degreeOf i (MvPolynomial.mem_support_iff.2 h)
      have := hdeg i
      omega
    rw [h0, norm_zero]
    exact hM0
  set N := E + 1 with hN
  let z : (Site → Fin N) → Site → ℂ := fun k i => CritFPTAS.AH.circPt N (k i)
  have hz1 : ∀ k i, ‖z k i‖ = 1 := fun k i => CritFPTAS.AH.norm_circPt N _
  have hterm : ∀ s ∈ R.support, ∑ k : Site → Fin N, (∏ i, (z k i)⁻¹ ^ d i) *
      (AddMonoidAlgebra.coeff R s * ∏ i, z k i ^ s i) =
        AddMonoidAlgebra.coeff R s * ∏ i, (if s i = d i then (N : ℂ) else 0) := by
    intro s hs
    have hs' : ∀ i, s i < N := fun i =>
      Nat.lt_succ_of_le ((MvPolynomial.monomial_le_degreeOf i hs).trans (hdeg i))
    have hd' : ∀ i, d i < N := fun i => Nat.lt_succ_of_le (hd i)
    calc ∑ k : Site → Fin N, (∏ i, (z k i)⁻¹ ^ d i) * (AddMonoidAlgebra.coeff R s * ∏ i, z k i ^ s i)
        = AddMonoidAlgebra.coeff R s * ∑ k : Site → Fin N, ∏ i, ((z k i)⁻¹ ^ d i * z k i ^ s i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.prod_mul_distrib]
          ring
      _ = AddMonoidAlgebra.coeff R s * ∏ i, ∑ j : Fin N,
            ((CritFPTAS.AH.circPt N j)⁻¹ ^ d i * CritFPTAS.AH.circPt N j ^ s i) := by
          rw [Fintype.prod_sum]
      _ = AddMonoidAlgebra.coeff R s * ∏ i, (if s i = d i then (N : ℂ) else 0) := by
          congr 1
          refine Finset.prod_congr rfl fun i _ => ?_
          exact CritFPTAS.AH.sum_circPt_inv_pow_mul_pow (hd' i) (hs' i)
  have key : ∑ k : Site → Fin N, (∏ i, (z k i)⁻¹ ^ d i) * MvPolynomial.eval (z k) R =
      (N : ℂ) ^ Fintype.card Site * AddMonoidAlgebra.coeff R d := by
    simp_rw [MvPolynomial.eval_eq', Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_congr rfl hterm]
    rw [Finset.sum_eq_single d]
    · rw [Finset.prod_congr rfl fun i _ => if_pos rfl, Finset.prod_const, Finset.card_univ]
      ring
    · intro s _ hsd
      obtain ⟨i, hi⟩ : ∃ i, s i ≠ d i := by
        by_contra h
        push Not at h
        exact hsd (Finsupp.ext h)
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi), mul_zero]
    · intro hdn
      rw [MvPolynomial.notMem_support_iff.1 hdn, zero_mul]
  have hNpos : (0 : ℝ) < (N : ℝ) ^ Fintype.card Site := pow_pos (by positivity) _
  have hbound : ‖(N : ℂ) ^ Fintype.card Site * AddMonoidAlgebra.coeff R d‖ ≤
      (N : ℝ) ^ Fintype.card Site * M := by
    rw [← key]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k : Site → Fin N, ‖(∏ i, (z k i)⁻¹ ^ d i) * MvPolynomial.eval (z k) R‖
        ≤ ∑ _k : Site → Fin N, M := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul, norm_prod]
          simp only [norm_pow, norm_inv, hz1, inv_one, one_pow, Finset.prod_const_one, one_mul]
          exact hM (z k) (hz1 k)
      _ = (N : ℝ) ^ Fintype.card Site * M := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  rw [norm_mul, norm_pow, Complex.norm_natCast] at hbound
  exact le_of_mul_le_mul_left hbound hNpos

/-- From coefficient bounds to growth: `|R(b)| ≤ (E+1)^n M ∏ max(1,|b_i|)^E`. -/
theorem norm_eval_le_of_coeff {Site : Type*} [Fintype Site] [DecidableEq Site]
    (R : MvPolynomial Site ℂ) (E : ℕ) (hdeg : ∀ i, MvPolynomial.degreeOf i R ≤ E) (M : ℝ)
    (hcoef : ∀ d, ‖AddMonoidAlgebra.coeff R d‖ ≤ M) (b : Site → ℂ) :
    ‖MvPolynomial.eval b R‖ ≤ ((E + 1 : ℕ) : ℝ) ^ Fintype.card Site * M *
      ∏ i, (max 1 ‖b i‖) ^ E := by
  classical
  have hmax1 : ∀ i, 1 ≤ max 1 ‖b i‖ := fun i => le_max_left _ _
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hcoef 0)
  rw [MvPolynomial.eval_eq']
  have hterm : ∀ s ∈ R.support, ‖AddMonoidAlgebra.coeff R s * ∏ i, b i ^ s i‖ ≤
      M * ∏ i, (max 1 ‖b i‖) ^ E := by
    intro s hs
    rw [norm_mul, norm_prod]
    refine mul_le_mul (hcoef s) (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_)
      (Finset.prod_nonneg fun i _ => norm_nonneg _) hM0
    rw [norm_pow]
    calc ‖b i‖ ^ s i ≤ (max 1 ‖b i‖) ^ s i :=
          pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _
      _ ≤ (max 1 ‖b i‖) ^ E :=
          pow_le_pow_right₀ (hmax1 i) ((MvPolynomial.monomial_le_degreeOf i hs).trans (hdeg i))
  have hcard : (R.support.card : ℝ) ≤ ((E + 1 : ℕ) : ℝ) ^ Fintype.card Site := by
    have h : R.support.card ≤ (Finset.univ : Finset (Site → Fin (E + 1))).card := by
      refine Finset.card_le_card_of_injOn
        (fun s i => (⟨min (s i) E, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (E + 1)))
        (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
      intro s hs t ht hst
      have hs' : ∀ i, s i ≤ E := fun i =>
        (MvPolynomial.monomial_le_degreeOf i (Finset.mem_coe.1 hs)).trans (hdeg i)
      have ht' : ∀ i, t i ≤ E := fun i =>
        (MvPolynomial.monomial_le_degreeOf i (Finset.mem_coe.1 ht)).trans (hdeg i)
      ext i
      have := congrArg (fun f => (f i : ℕ)) hst
      simp only at this
      rw [min_eq_left (hs' i), min_eq_left (ht' i)] at this
      exact this
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h
    exact_mod_cast h
  calc ‖∑ s ∈ R.support, AddMonoidAlgebra.coeff R s * ∏ i, b i ^ s i‖
      ≤ ∑ s ∈ R.support, ‖AddMonoidAlgebra.coeff R s * ∏ i, b i ^ s i‖ := norm_sum_le _ _
    _ ≤ ∑ _s ∈ R.support, M * ∏ i, (max 1 ‖b i‖) ^ E := Finset.sum_le_sum hterm
    _ = (R.support.card : ℝ) * (M * ∏ i, (max 1 ‖b i‖) ^ E) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((E + 1 : ℕ) : ℝ) ^ Fintype.card Site * (M * ∏ i, (max 1 ‖b i‖) ^ E) :=
        mul_le_mul_of_nonneg_right hcard
          (mul_nonneg hM0 (Finset.prod_nonneg fun i _ => pow_nonneg (le_trans zero_le_one (hmax1 i)) _))
    _ = ((E + 1 : ℕ) : ℝ) ^ Fintype.card Site * M * ∏ i, (max 1 ‖b i‖) ^ E := by ring

/-- **Node POLY-GROWTH** (`placement.md:45`: "The one-variable maximum modulus principle on the
reciprocal polynomial, successively in each variable, adds at most `D Σ log b_i`"): a polynomial of
degree `≤ D` in each variable that is bounded by `M` on the closed unit polydisk satisfies
`|P(b)| ≤ M ∏_i max(1,|b_i|)^D`.  Proof (round 0): tensor-power trick on the exact
roots-of-unity coefficient averaging (`coeff_le_of_torus`, via `AH.sum_circPt_inv_pow_mul_pow`,
`AH.norm_circPt`) and `norm_eval_le_of_coeff` (no complex analysis). -/
theorem poly_growth {Site : Type*} [Fintype Site] [DecidableEq Site] (P : MvPolynomial Site ℂ)
    (D : ℕ) (hdeg : ∀ i, MvPolynomial.degreeOf i P ≤ D) (M : ℝ)
    (hM : ∀ z : Site → ℂ, (∀ i, ‖z i‖ ≤ 1) → ‖MvPolynomial.eval z P‖ ≤ M) (b : Site → ℂ) :
    ‖MvPolynomial.eval b P‖ ≤ M * ∏ i, (max 1 ‖b i‖) ^ D := by
  classical
  set n := Fintype.card Site
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (fun _ => by simp))
  have hmax1 : ∀ i, 1 ≤ max 1 ‖b i‖ := fun i => le_max_left _ _
  set B := M * ∏ i, (max 1 ‖b i‖) ^ D with hB
  set A := ‖MvPolynomial.eval b P‖ with hA
  have hB0 : 0 ≤ B :=
    mul_nonneg hM0 (Finset.prod_nonneg fun i _ => pow_nonneg (le_trans zero_le_one (hmax1 i)) _)
  -- the tensor powers
  have hpow : ∀ m : ℕ, A ^ m ≤ ((m * D + 1 : ℕ) : ℝ) ^ n * B ^ m := by
    intro m
    have hdeg' : ∀ i, MvPolynomial.degreeOf i (P ^ m) ≤ m * D := fun i =>
      (MvPolynomial.degreeOf_pow_le i P m).trans (Nat.mul_le_mul_left m (hdeg i))
    have htor : ∀ z : Site → ℂ, (∀ i, ‖z i‖ = 1) → ‖MvPolynomial.eval z (P ^ m)‖ ≤ M ^ m := by
      intro z hz
      rw [map_pow, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hM z fun i => (hz i).le) m
    have h := norm_eval_le_of_coeff (P ^ m) (m * D) hdeg' (M ^ m)
      (coeff_le_of_torus (P ^ m) (m * D) hdeg' (M ^ m) htor) b
    rw [map_pow, norm_pow] at h
    calc A ^ m ≤ ((m * D + 1 : ℕ) : ℝ) ^ n * M ^ m * ∏ i, (max 1 ‖b i‖) ^ (m * D) := h
      _ = ((m * D + 1 : ℕ) : ℝ) ^ n * B ^ m := by
          rw [hB, mul_pow, ← Finset.prod_pow]
          simp_rw [← pow_mul]
          rw [mul_assoc]
          congr 2
          exact Finset.prod_congr rfl fun i _ => by rw [mul_comm m D]
  by_contra hAB
  push Not at hAB
  rcases hB0.eq_or_lt with hB0' | hBpos
  · have h1 := hpow 1
    rw [← hB0'] at h1
    simp at h1
    linarith [norm_nonneg (MvPolynomial.eval b P)]
  · set x := A / B with hx
    have hx1 : 1 < x := (one_lt_div hBpos).2 hAB
    have hlim := tendsto_pow_const_div_const_pow_of_one_lt n hx1
    have hev : ∀ᶠ m : ℕ in Filter.atTop, (m : ℝ) ^ n / x ^ m < 1 / ((D + 1 : ℕ) : ℝ) ^ n :=
      (tendsto_order.1 hlim).2 _ (by positivity)
    obtain ⟨m, hm⟩ := (hev.and (Filter.eventually_ge_atTop 1)).exists
    obtain ⟨hm1, hm2⟩ := hm
    have hxm : x ^ m ≤ ((m * D + 1 : ℕ) : ℝ) ^ n := by
      rw [hx, div_pow, div_le_iff₀ (pow_pos hBpos m)]
      exact hpow m
    have hpoly : ((m * D + 1 : ℕ) : ℝ) ^ n ≤ ((D + 1 : ℕ) : ℝ) ^ n * (m : ℝ) ^ n := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ n
      have : (m * D + 1 : ℕ) ≤ (D + 1) * m := by nlinarith
      exact_mod_cast this
    have hxpos : 0 < x ^ m := pow_pos (by linarith) m
    have hDpos : (0 : ℝ) < ((D + 1 : ℕ) : ℝ) ^ n := by positivity
    rw [div_lt_div_iff₀ hxpos hDpos, one_mul] at hm1
    linarith

end CritFPTAS.SCCube
