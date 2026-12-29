import CritFPTAS.SCCubeDefsPlace

/-!
# SNCUBE round 1, node B20-SMALL: `PlacementSys.b20_small`

Workstream `sncube`; design log `reports/SCCUBE-design.md` §10 (node 9, `may_assume` =
`PlacementSys.partSum_split`).  Frozen statement: `SCCubePlace.lean:73`
(`CritFPTAS.SCCube.PlacementSys.b20_small`).  Imports only the sorry-free `SCCubeDefsPlace`
(never the skeleton `SCCubePlace`); the splitting identity PS-SPLIT enters only as the explicit
hypothesis `h_split` of the template.

Source (`proof/placement.md:23–25`): "The other items have loads `q_i⁰ ≤ δ` at every site. For a
sublist `A` of these others let `Z₀(A)` be its unrestricted partition sum. For `C ∈ A` the ratios
`r_C(A) = Z₀(A)/Z₀(A∖{C}) − 1` are well defined and `|r_C(A)| ≤ v_C`. … `|log(1+r_C(A)) − a_C| ≤
4v_C Σ_{i∈S_C} q_i⁰`. Telescope to obtain `|Z₀(A)| ≤ exp(Re Σ_{C∈A} a_C + 4Q)`."  To see the ratio
bound, "separate terms containing `C`, then delete its incompatible items one at a time from the
denominator list" (`placement.md:23–29`).

## Proof (log-free form of the source's argument)

Fix the list `L` (all loads `q_i = load L i ≤ δ ≤ 1/8`, `2δ ≤ η`) and write `Z(A) = partSum a A`,
`s_C = Σ_{i∈S_C} q_i`.  All sub-lists `A ⊆ L` have loads at most those of `L`.

1. `N_b20_small.Good A`: `Z(A) ≠ 0` and `‖Z(A) − Z(A∖C)‖ ≤ v_C ‖Z(A∖C)‖` for `C ∈ A`
   (the source's `|r_C(A)| ≤ v_C`, division-free).
2. `N_b20_small.deletion`: if every sub-list of `A` is good, then for `D ⊆ A`,
   `‖Z(A∖D) − Z(A)‖ ≤ (exp((8/7) Σ_{C∈D} v_C) − 1)‖Z(A)‖` (items deleted one at a time,
   `Finset.induction_on`; uses `1 ≤ (1−v)e^{(8/7)v}` for `0 ≤ v ≤ 1/8`).
3. `N_b20_small.step`: for `C ∈ A ⊆ L` with every sub-list of `A∖C` good, `h_split` with
   `B = {C}` gives `Z(A) = Z(A∖C) + a_C Z(A∖N[C])`; with `D` the items of `A∖C` conflicting with
   `C` (union bound `Σ_{C'∈D} v_{C'} ≤ s_C ≤ δ|S_C|`, supports meet) and step 2,
   `Z(A) = Z(A∖C)(1+r)` with `‖r‖ ≤ v_C` and `‖r − a_C‖ ≤ (8/7) s_C v_C`
   (`(8/7)δ ≤ 2δ ≤ η`, `e^x − 1 ≤ x e^x`).
4. `N_b20_small.good_all`: every `A ⊆ L` is good (`Finset.strongInduction`).
5. `N_b20_small.telescope`: `‖Z(A)‖ ≤ exp(Σ_{C∈A} (Re a_C + 4 v_C s_C))` for `A ⊆ L`
   (`Finset.induction_on`; `‖1+r‖ ≤ exp(Re r + ‖r‖²/2)`, `v_C ≤ s_C`, `8/7 + 1/2 ≤ 4`).
6. `Σ_{C∈L} v_C s_C = Σ_i q_i² = Qsum` (`N_b20_small.sum_vw_mul_s_eq`, `Finset.sum_comm`).

Declarations: `PlacementSys.b20_small_node` (template signature, `plan/SCCubeNodeTemplates.lean`),
`PlacementSys.b20_small_proof` (the frozen statement of `b20_small`, with the frozen statement of
`partSum_split` for the same system `S` as the explicit hypothesis `h_split`).  Helpers live in
`CritFPTAS.SCCube.N_b20_small`.  No hypotheses beyond the frozen statement and `h_split`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCCube

open Finset

namespace N_b20_small

/-! ### Real and complex inequalities -/

/-- `1 ≤ (1 − v) e^{(8/7) v}` for `0 ≤ v ≤ 1/8`. -/
theorem one_le_one_sub_mul_exp {v : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ 1 / 8) :
    1 ≤ (1 - v) * Real.exp (8 / 7 * v) := by
  have h := Real.add_one_le_exp (8 / 7 * v)
  have h1 : 0 ≤ 1 - v := by linarith
  calc (1 : ℝ) ≤ (1 - v) * (8 / 7 * v + 1) := by nlinarith
    _ ≤ (1 - v) * Real.exp (8 / 7 * v) := mul_le_mul_of_nonneg_left h h1

/-- `e^x − 1 ≤ x e^x`. -/
theorem exp_sub_one_le_mul_exp (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  have he : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  rw [he] at h
  linarith

/-- Log-free bound `‖1 + r‖ ≤ exp(Re r + ‖r‖²/2)`. -/
theorem norm_one_add_le_exp (r : ℂ) : ‖1 + r‖ ≤ Real.exp (r.re + ‖r‖ ^ 2 / 2) := by
  have hsq : ‖1 + r‖ ^ 2 = 1 + 2 * r.re + ‖r‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im]
    ring
  have hexp : Real.exp (r.re + ‖r‖ ^ 2 / 2) ^ 2 = Real.exp (2 * r.re + ‖r‖ ^ 2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h := Real.add_one_le_exp (2 * r.re + ‖r‖ ^ 2)
  have h2 : ‖1 + r‖ ^ 2 ≤ Real.exp (r.re + ‖r‖ ^ 2 / 2) ^ 2 := by
    rw [hsq, hexp]
    linarith
  exact le_of_pow_le_pow_left₀ two_ne_zero (Real.exp_pos _).le h2

/-! ### Placement sums and loads -/

variable {Site Item : Type*} [Fintype Site] [DecidableEq Site] [Fintype Item] [DecidableEq Item]
variable (S : PlacementSys Site Item)

/-- The empty sub-list has placement sum `1` (only the empty placement). -/
theorem partSum_empty (a : Item → ℂ) : S.partSum a ∅ = 1 := by
  unfold PlacementSys.partSum
  rw [Finset.powerset_empty, Finset.filter_singleton, if_pos]
  · simp
  · intro C hC
    simp at hC

open Classical in
/-- `h_split` with `B = {C}`: `Z(A) = Z(A∖C) + a_C Z(A∖N[C])` for `C ∈ A`. -/
theorem split_one (a : Item → ℂ)
    (h_split : ∀ L' B : Finset Item, S.partSum a L' = ∑ B' ∈ (L' ∩ B).powerset.filter S.Allowed,
      (∏ C ∈ B', a C) *
        S.partSum a ((L' \ B).filter (fun C => ∀ C' ∈ B', ¬ S.conflict C C')))
    {A : Finset Item} {C : Item} (hC : C ∈ A) :
    S.partSum a A = S.partSum a (A.erase C) +
      a C * S.partSum a ((A.erase C).filter (fun C' => ¬ S.conflict C' C)) := by
  have hP : ({C} : Finset Item).powerset.filter S.Allowed = {∅, {C}} := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_singleton_iff,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun h => h.1
    · rintro (rfl | rfl)
      · refine ⟨Or.inl rfl, fun x hx => absurd hx (Finset.notMem_empty x)⟩
      · refine ⟨Or.inr rfl, fun x hx y hy hne => absurd ?_ hne⟩
        rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy]
  rw [h_split A {C}, Finset.inter_singleton_of_mem hC, hP,
    Finset.sum_pair (Finset.singleton_ne_empty C).symm, Finset.prod_empty, one_mul,
    Finset.prod_singleton, Finset.sdiff_singleton_eq_erase]
  have h1 : (A.erase C).filter (fun x => ∀ C' ∈ (∅ : Finset Item), ¬ S.conflict x C') =
      A.erase C := Finset.filter_true_of_mem fun x _ C' hC' => absurd hC' (Finset.notMem_empty C')
  have h2 : (A.erase C).filter (fun x => ∀ C' ∈ ({C} : Finset Item), ¬ S.conflict x C') =
      (A.erase C).filter (fun x => ¬ S.conflict x C) :=
    Finset.filter_congr fun x _ => by simp
  rw [h1, h2]

variable {S}

/-- `v_C ≥ 0`. -/
theorem vw_nonneg {η : ℝ} {w : Item → ℝ} (hw0 : ∀ C, 0 ≤ w C) (C : Item) : 0 ≤ S.vw η w C :=
  mul_nonneg (Real.exp_pos _).le (hw0 C)

/-- Loads are nonnegative. -/
theorem load_nonneg {η : ℝ} {w : Item → ℝ} (hw0 : ∀ C, 0 ≤ w C) (L : Finset Item) (i : Site) :
    0 ≤ S.load η w L i :=
  Finset.sum_nonneg fun C _ => vw_nonneg hw0 C

/-- An item of `L` contributes `v_C` to the load of `L` at each site of its support. -/
theorem vw_le_load {η : ℝ} {w : Item → ℝ} (hw0 : ∀ C, 0 ≤ w C) {L : Finset Item} {C : Item}
    (hC : C ∈ L) {i : Site} (hi : i ∈ S.supp C) : S.vw η w C ≤ S.load η w L i := by
  unfold PlacementSys.load
  exact Finset.single_le_sum (f := fun C => S.vw η w C) (fun C' _ => vw_nonneg hw0 C')
    (Finset.mem_filter.2 ⟨hC, hi⟩)

/-- `v_C ≤ s_C = Σ_{i∈S_C} q_i` for `C ∈ L` (supports are nonempty). -/
theorem vw_le_s {η : ℝ} {w : Item → ℝ} (hw0 : ∀ C, 0 ≤ w C) {L : Finset Item} {C : Item}
    (hC : C ∈ L) : S.vw η w C ≤ ∑ i ∈ S.supp C, S.load η w L i := by
  obtain ⟨i, hi⟩ := S.supp_nonempty C
  exact (vw_le_load hw0 hC hi).trans
    (Finset.single_le_sum (f := fun j => S.load η w L j) (fun j _ => load_nonneg hw0 L j) hi)

/-- Union bound: items of `L` whose supports meet `S_C` have total weight at most `s_C`. -/
theorem sum_vw_le_of_meet {η : ℝ} {w : Item → ℝ} (hw0 : ∀ C, 0 ≤ w C) {L D : Finset Item}
    (hD : D ⊆ L) (C : Item) (hmeet : ∀ C' ∈ D, (S.supp C' ∩ S.supp C).Nonempty) :
    ∑ C' ∈ D, S.vw η w C' ≤ ∑ i ∈ S.supp C, S.load η w L i := by
  calc ∑ C' ∈ D, S.vw η w C'
      ≤ ∑ C' ∈ D, ∑ i ∈ S.supp C, (if i ∈ S.supp C' then S.vw η w C' else 0) := by
        refine Finset.sum_le_sum fun C' hC' => ?_
        obtain ⟨i, hi⟩ := hmeet C' hC'
        rw [Finset.mem_inter] at hi
        have h := Finset.single_le_sum
          (f := fun j => if j ∈ S.supp C' then S.vw η w C' else 0)
          (fun j _ => by
            by_cases hj : j ∈ S.supp C'
            · simp only [hj, if_true]; exact vw_nonneg hw0 C'
            · simp only [hj, if_false]; exact le_rfl) hi.2
        simpa only [hi.1, if_true] using h
    _ = ∑ i ∈ S.supp C, ∑ C' ∈ D.filter (fun C' => i ∈ S.supp C'), S.vw η w C' := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_filter]
    _ ≤ ∑ i ∈ S.supp C, S.load η w L i := by
        refine Finset.sum_le_sum fun i _ => ?_
        unfold PlacementSys.load
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hD)
          fun C' _ _ => vw_nonneg hw0 C'

/-- `Σ_{C∈L} v_C Σ_{i∈S_C} q_i = Σ_i q_i²`. -/
theorem sum_vw_mul_s_eq (η : ℝ) (w : Item → ℝ) (L : Finset Item) :
    ∑ C ∈ L, S.vw η w C * ∑ i ∈ S.supp C, S.load η w L i = S.Qsum η w L := by
  unfold PlacementSys.Qsum
  calc ∑ C ∈ L, S.vw η w C * ∑ i ∈ S.supp C, S.load η w L i
      = ∑ C ∈ L, ∑ i, (if i ∈ S.supp C then S.vw η w C * S.load η w L i else 0) := by
        refine Finset.sum_congr rfl fun C _ => ?_
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
    _ = ∑ i, ∑ C ∈ L, (if i ∈ S.supp C then S.vw η w C * S.load η w L i else 0) :=
        Finset.sum_comm
    _ = ∑ i, S.load η w L i ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_filter, ← Finset.sum_mul, sq]
        rfl

/-! ### The ratio induction -/

variable (S)

/-- Goodness of a sub-list `A`: `Z(A) ≠ 0` and, for `C ∈ A`, `‖Z(A) − Z(A∖C)‖ ≤ v_C ‖Z(A∖C)‖`
(the source's `|r_C(A)| ≤ v_C`, division-free). -/
def Good (a : Item → ℂ) (η : ℝ) (w : Item → ℝ) (A : Finset Item) : Prop :=
  S.partSum a A ≠ 0 ∧
    ∀ C ∈ A, ‖S.partSum a A - S.partSum a (A.erase C)‖ ≤ S.vw η w C * ‖S.partSum a (A.erase C)‖

/-- Deleting items one at a time: if all sub-lists of `A` are good and `0 ≤ v_C ≤ 1/8` on `A`, then
`‖Z(A∖D) − Z(A)‖ ≤ (exp((8/7) Σ_{C∈D} v_C) − 1)‖Z(A)‖` for every `D ⊆ A`. -/
theorem deletion (a : Item → ℂ) (η : ℝ) (w : Item → ℝ) (A : Finset Item)
    (hgood : ∀ A' ⊆ A, Good S a η w A')
    (hv : ∀ C ∈ A, 0 ≤ S.vw η w C ∧ S.vw η w C ≤ 1 / 8) :
    ∀ D ⊆ A, ‖S.partSum a (A \ D) - S.partSum a A‖ ≤
      (Real.exp (8 / 7 * ∑ C ∈ D, S.vw η w C) - 1) * ‖S.partSum a A‖ := by
  intro D
  induction D using Finset.induction_on with
  | empty => intro _; simp
  | insert C D₀ hC ih =>
    intro hD
    have hD₀ : D₀ ⊆ A := (Finset.subset_insert C D₀).trans hD
    have hCA : C ∈ A := hD (Finset.mem_insert_self C D₀)
    have ih' := ih hD₀
    rw [Finset.sdiff_insert, Finset.sum_insert hC]
    have hCA₁ : C ∈ A \ D₀ := Finset.mem_sdiff.2 ⟨hCA, hC⟩
    have hg := (hgood (A \ D₀) Finset.sdiff_subset).2 C hCA₁
    obtain ⟨hv0, hv1⟩ := hv C hCA
    have hK := one_le_one_sub_mul_exp hv0 hv1
    have hexp : Real.exp (8 / 7 * (S.vw η w C + ∑ C ∈ D₀, S.vw η w C)) =
        Real.exp (8 / 7 * S.vw η w C) * Real.exp (8 / 7 * ∑ C ∈ D₀, S.vw η w C) := by
      rw [mul_add, Real.exp_add]
    rw [hexp]
    set v := S.vw η w C
    set E := Real.exp (8 / 7 * ∑ C ∈ D₀, S.vw η w C)
    set K := Real.exp (8 / 7 * v)
    set Z := S.partSum a A
    set Z₁ := S.partSum a (A \ D₀)
    set Z₂ := S.partSum a ((A \ D₀).erase C)
    have hE0 : 0 ≤ E := (Real.exp_pos _).le
    have hK0 : 0 ≤ K := (Real.exp_pos _).le
    have hN0 : 0 ≤ ‖Z‖ := norm_nonneg _
    have hN₂0 : 0 ≤ ‖Z₂‖ := norm_nonneg _
    have hN₁ : ‖Z₁‖ ≤ E * ‖Z‖ := by
      have := norm_sub_norm_le Z₁ Z
      linarith
    have hN₂ : ‖Z₂‖ ≤ K * E * ‖Z‖ := by
      have h0 := norm_sub_norm_le Z₂ Z₁
      rw [norm_sub_rev] at h0
      have h1 : (1 - v) * ‖Z₂‖ ≤ ‖Z₁‖ := by linarith
      calc ‖Z₂‖ ≤ (1 - v) * K * ‖Z₂‖ := by nlinarith
        _ = K * ((1 - v) * ‖Z₂‖) := by ring
        _ ≤ K * ‖Z₁‖ := mul_le_mul_of_nonneg_left h1 hK0
        _ ≤ K * (E * ‖Z‖) := mul_le_mul_of_nonneg_left hN₁ hK0
        _ = K * E * ‖Z‖ := by ring
    have htri : ‖Z₂ - Z‖ ≤ v * ‖Z₂‖ + (E - 1) * ‖Z‖ := by
      calc ‖Z₂ - Z‖ = ‖(Z₂ - Z₁) + (Z₁ - Z)‖ := by congr 1; ring
        _ ≤ ‖Z₂ - Z₁‖ + ‖Z₁ - Z‖ := norm_add_le _ _
        _ ≤ v * ‖Z₂‖ + (E - 1) * ‖Z‖ := by
          rw [norm_sub_rev]
          exact add_le_add hg ih'
    have hEN := mul_le_mul_of_nonneg_right hK (mul_nonneg hE0 hN0)
    have hvN := mul_le_mul_of_nonneg_left hN₂ hv0
    nlinarith

variable {S}

open Classical in
/-- The single-item step: for `C ∈ A ⊆ L` with all sub-lists of `A∖C` good,
`Z(A) = Z(A∖C)(1 + r)` with `‖r‖ ≤ v_C` and `‖r − a_C‖ ≤ (8/7) s_C v_C`. -/
theorem step (a : Item → ℂ) (w : Item → ℝ) (hw : ∀ C, ‖a C‖ ≤ w C) (η δ : ℝ)
    (_hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) (hδη : 2 * δ ≤ η) (L : Finset Item)
    (hload : ∀ i, S.load η w L i ≤ δ)
    (h_split : ∀ L' B : Finset Item, S.partSum a L' = ∑ B' ∈ (L' ∩ B).powerset.filter S.Allowed,
      (∏ C ∈ B', a C) *
        S.partSum a ((L' \ B).filter (fun C => ∀ C' ∈ B', ¬ S.conflict C C')))
    {A : Finset Item} (hAL : A ⊆ L) {C : Item} (hCA : C ∈ A)
    (hgood : ∀ A' ⊆ A.erase C, Good S a η w A') :
    ∃ r : ℂ, S.partSum a A = S.partSum a (A.erase C) * (1 + r) ∧ ‖r‖ ≤ S.vw η w C ∧
      ‖r - a C‖ ≤ 8 / 7 * (∑ i ∈ S.supp C, S.load η w L i) * S.vw η w C := by
  classical
  have hw0 : ∀ C, 0 ≤ w C := fun C => (norm_nonneg _).trans (hw C)
  have hCL : C ∈ L := hAL hCA
  set A₀ := A.erase C with hA₀
  have hA₀L : A₀ ⊆ L := (Finset.erase_subset C A).trans hAL
  set D := A₀.filter (fun C' => S.conflict C' C) with hDdef
  have hDA₀ : D ⊆ A₀ := Finset.filter_subset _ _
  -- the splitting identity
  have hsplit := split_one S a h_split hCA
  have hfilt : A₀.filter (fun C' => ¬ S.conflict C' C) = A₀ \ D := Finset.filter_not _ _
  rw [← hA₀, hfilt] at hsplit
  -- `v ≤ 1/8` on `L`
  have hvL : ∀ C' ∈ L, 0 ≤ S.vw η w C' ∧ S.vw η w C' ≤ 1 / 8 := by
    intro C' hC'
    obtain ⟨i, hi⟩ := S.supp_nonempty C'
    exact ⟨vw_nonneg hw0 C', ((vw_le_load hw0 hC' hi).trans (hload i)).trans hδ⟩
  have hdel := deletion S a η w A₀ hgood (fun C' hC' => hvL C' (hA₀L hC')) D hDA₀
  -- the deleted weight
  set s' := ∑ C' ∈ D, S.vw η w C' with hs'def
  set sC := ∑ i ∈ S.supp C, S.load η w L i with hsCdef
  have hs'0 : 0 ≤ s' := Finset.sum_nonneg fun C' _ => vw_nonneg hw0 C'
  have hs's : s' ≤ sC := sum_vw_le_of_meet hw0 (hDA₀.trans hA₀L) C fun C' hC' =>
    S.conflict_meet C' C (Finset.mem_filter.1 hC').2
  have hsδ : sC ≤ (S.supp C).card * δ := by
    have := Finset.sum_le_card_nsmul (S.supp C) (fun i => S.load η w L i) δ fun i _ => hload i
    rwa [nsmul_eq_mul] at this
  have hcard0 : (0 : ℝ) ≤ (S.supp C).card := Nat.cast_nonneg _
  have hκ : 8 / 7 * s' ≤ η * (S.supp C).card := by nlinarith
  have hwe : w C * Real.exp (8 / 7 * s') ≤ S.vw η w C := by
    unfold PlacementSys.vw
    rw [mul_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hκ) (hw0 C)
  have hv0 : 0 ≤ S.vw η w C := vw_nonneg hw0 C
  -- the ratio
  have hZ0 : S.partSum a A₀ ≠ 0 := (hgood A₀ subset_rfl).1
  have hN0 : 0 < ‖S.partSum a A₀‖ := norm_pos_iff.2 hZ0
  set e := Real.exp (8 / 7 * s') with he
  have he1 : e - 1 ≤ 8 / 7 * s' * e := exp_sub_one_le_mul_exp _
  have hND : ‖S.partSum a (A₀ \ D)‖ ≤ e * ‖S.partSum a A₀‖ := by
    have := norm_sub_norm_le (S.partSum a (A₀ \ D)) (S.partSum a A₀)
    linarith
  refine ⟨a C * S.partSum a (A₀ \ D) / S.partSum a A₀, ?_, ?_, ?_⟩
  · have hmul : S.partSum a A₀ * (a C * S.partSum a (A₀ \ D) / S.partSum a A₀) =
        a C * S.partSum a (A₀ \ D) := by
      field_simp
    rw [hsplit, mul_add, mul_one, hmul]
  · rw [norm_div, norm_mul, div_le_iff₀ hN0]
    calc ‖a C‖ * ‖S.partSum a (A₀ \ D)‖ ≤ w C * (e * ‖S.partSum a A₀‖) :=
          mul_le_mul (hw C) hND (norm_nonneg _) (hw0 C)
      _ = w C * e * ‖S.partSum a A₀‖ := by ring
      _ ≤ S.vw η w C * ‖S.partSum a A₀‖ := mul_le_mul_of_nonneg_right hwe hN0.le
  · have hr : a C * S.partSum a (A₀ \ D) / S.partSum a A₀ - a C =
        a C * (S.partSum a (A₀ \ D) - S.partSum a A₀) / S.partSum a A₀ := by
      field_simp
    rw [hr, norm_div, norm_mul, div_le_iff₀ hN0]
    calc ‖a C‖ * ‖S.partSum a (A₀ \ D) - S.partSum a A₀‖
        ≤ w C * ((e - 1) * ‖S.partSum a A₀‖) := mul_le_mul (hw C) hdel (norm_nonneg _) (hw0 C)
      _ ≤ w C * ((8 / 7 * s' * e) * ‖S.partSum a A₀‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he1 hN0.le) (hw0 C)
      _ = 8 / 7 * s' * (w C * e) * ‖S.partSum a A₀‖ := by ring
      _ ≤ 8 / 7 * sC * S.vw η w C * ‖S.partSum a A₀‖ := by
          refine mul_le_mul_of_nonneg_right ?_ hN0.le
          have h1 : 8 / 7 * s' * (w C * e) ≤ 8 / 7 * s' * S.vw η w C :=
            mul_le_mul_of_nonneg_left hwe (by positivity)
          have h2 : 8 / 7 * s' * S.vw η w C ≤ 8 / 7 * sC * S.vw η w C :=
            mul_le_mul_of_nonneg_right (by linarith) hv0
          linarith

open Classical in
/-- Every sub-list of `L` is good (strong induction on sub-lists). -/
theorem good_all (a : Item → ℂ) (w : Item → ℝ) (hw : ∀ C, ‖a C‖ ≤ w C) (η δ : ℝ)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) (hδη : 2 * δ ≤ η) (L : Finset Item)
    (hload : ∀ i, S.load η w L i ≤ δ)
    (h_split : ∀ L' B : Finset Item, S.partSum a L' = ∑ B' ∈ (L' ∩ B).powerset.filter S.Allowed,
      (∏ C ∈ B', a C) *
        S.partSum a ((L' \ B).filter (fun C => ∀ C' ∈ B', ¬ S.conflict C C'))) :
    ∀ A ⊆ L, Good S a η w A := by
  have hw0 : ∀ C, 0 ≤ w C := fun C => (norm_nonneg _).trans (hw C)
  intro A
  induction A using Finset.strongInduction with
  | H A ih =>
    intro hAL
    have hsub : ∀ C ∈ A, ∀ A' ⊆ A.erase C, Good S a η w A' := fun C hC A' hA' =>
      ih A' (Finset.ssubset_of_subset_of_ssubset hA' (Finset.erase_ssubset hC))
        (hA'.trans ((Finset.erase_subset C A).trans hAL))
    have hv8 : ∀ C ∈ A, S.vw η w C ≤ 1 / 8 := by
      intro C hC
      obtain ⟨i, hi⟩ := S.supp_nonempty C
      exact ((vw_le_load hw0 (hAL hC) hi).trans (hload i)).trans hδ
    refine ⟨?_, fun C hC => ?_⟩
    · rcases A.eq_empty_or_nonempty with hA | ⟨C, hC⟩
      · rw [hA, partSum_empty]
        exact one_ne_zero
      · obtain ⟨r, hr, hr1, -⟩ :=
          step a w hw η δ hδ0 hδ hδη L hload h_split hAL hC (hsub C hC)
        rw [hr]
        refine mul_ne_zero (hsub C hC _ subset_rfl).1 ?_
        intro h0
        have hr' : r = -1 := by linear_combination h0
        rw [hr', norm_neg, norm_one] at hr1
        linarith [hv8 C hC]
    · obtain ⟨r, hr, hr1, -⟩ :=
        step a w hw η δ hδ0 hδ hδη L hload h_split hAL hC (hsub C hC)
      have h : S.partSum a A - S.partSum a (A.erase C) = S.partSum a (A.erase C) * r := by
        rw [hr]; ring
      rw [h, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right hr1 (norm_nonneg _)

open Classical in
/-- Telescoping: `‖Z(A)‖ ≤ exp(Σ_{C∈A} (Re a_C + 4 v_C s_C))` for every sub-list `A ⊆ L`. -/
theorem telescope (a : Item → ℂ) (w : Item → ℝ) (hw : ∀ C, ‖a C‖ ≤ w C) (η δ : ℝ)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) (hδη : 2 * δ ≤ η) (L : Finset Item)
    (hload : ∀ i, S.load η w L i ≤ δ)
    (h_split : ∀ L' B : Finset Item, S.partSum a L' = ∑ B' ∈ (L' ∩ B).powerset.filter S.Allowed,
      (∏ C ∈ B', a C) *
        S.partSum a ((L' \ B).filter (fun C => ∀ C' ∈ B', ¬ S.conflict C C'))) :
    ∀ A ⊆ L, ‖S.partSum a A‖ ≤
      Real.exp (∑ C ∈ A, ((a C).re + 4 * (S.vw η w C * ∑ i ∈ S.supp C, S.load η w L i))) := by
  have hw0 : ∀ C, 0 ≤ w C := fun C => (norm_nonneg _).trans (hw C)
  intro A
  induction A using Finset.induction_on with
  | empty => intro _; rw [partSum_empty]; simp
  | insert C A hC ih =>
    intro hAL
    have hA : A ⊆ L := (Finset.subset_insert C A).trans hAL
    have hCL : C ∈ L := hAL (Finset.mem_insert_self C A)
    have hgood : ∀ A' ⊆ (insert C A).erase C, Good S a η w A' := by
      rw [Finset.erase_insert hC]
      intro A' hA'
      exact good_all a w hw η δ hδ0 hδ hδη L hload h_split A' (hA'.trans hA)
    obtain ⟨r, hr, hr1, hr2⟩ :=
      step a w hw η δ hδ0 hδ hδη L hload h_split hAL (Finset.mem_insert_self C A) hgood
    rw [Finset.erase_insert hC] at hr
    rw [hr, norm_mul, Finset.sum_insert hC, Real.exp_add, mul_comm (Real.exp _)]
    refine mul_le_mul (ih hA) ?_ (norm_nonneg _) (Real.exp_pos _).le
    refine (norm_one_add_le_exp r).trans (Real.exp_le_exp.2 ?_)
    have hre : r.re ≤ (a C).re + ‖r - a C‖ := by
      have := Complex.re_le_norm (r - a C)
      rw [Complex.sub_re] at this
      linarith
    have hv0 : 0 ≤ S.vw η w C := vw_nonneg hw0 C
    have hvs : S.vw η w C ≤ ∑ i ∈ S.supp C, S.load η w L i := vw_le_s hw0 hCL
    have hr0 : 0 ≤ ‖r‖ := norm_nonneg _
    have hrsq : ‖r‖ ^ 2 ≤ S.vw η w C * ∑ i ∈ S.supp C, S.load η w L i := by
      rw [sq]
      exact (mul_le_mul hr1 hr1 hr0 hv0).trans (mul_le_mul_of_nonneg_left hvs hv0)
    have hvs0 : 0 ≤ S.vw η w C * ∑ i ∈ S.supp C, S.load η w L i :=
      mul_nonneg hv0 (hv0.trans hvs)
    nlinarith

end N_b20_small

namespace PlacementSys

variable {Site Item : Type*} [Fintype Site] [DecidableEq Site] [Fintype Item] [DecidableEq Item]
variable (S : PlacementSys Site Item)

open Classical in
/-- **Node B20-SMALL** (template signature, `plan/SCCubeNodeTemplates.lean`; frozen statement
`PlacementSys.b20_small`, `placement.md:23–25`), with the may-assume node PS-SPLIT
(`partSum_split`, same weights `a`) as the explicit hypothesis `h_split`. -/
theorem b20_small_node (a : Item → ℂ) (w : Item → ℝ) (hw : ∀ C, ‖a C‖ ≤ w C) (η δ : ℝ)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) (hδη : 2 * δ ≤ η) (L : Finset Item)
    (hload : ∀ i, S.load η w L i ≤ δ)
    -- may_assume: partSum_split (same weights `a`)
    (h_split : ∀ L' B : Finset Item, S.partSum a L' = ∑ B' ∈ (L' ∩ B).powerset.filter S.Allowed,
      (∏ C ∈ B', a C) *
        S.partSum a ((L' \ B).filter (fun C => ∀ C' ∈ B', ¬ S.conflict C C'))) :
    ‖S.partSum a L‖ ≤ Real.exp ((∑ C ∈ L, a C).re + 4 * S.Qsum η w L) := by
  refine (N_b20_small.telescope a w hw η δ hδ0 hδ hδη L hload h_split L subset_rfl).trans
    (Real.exp_le_exp.2 (le_of_eq ?_))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, N_b20_small.sum_vw_mul_s_eq, Complex.re_sum]

open Classical in
/-- **Node B20-SMALL** under the task's name: the conclusion and binders are verbatim the frozen
statement of `PlacementSys.b20_small` (`SCCubePlace.lean:73`); the frozen statement of the
may-assume node `PlacementSys.partSum_split` (`SCCubePlace.lean:61`), for the same system `S`, is
the explicit hypothesis `h_split` (discharged in the assembly by `S.partSum_split`). -/
theorem b20_small_proof
    (h_split : ∀ (a : Item → ℂ) (L B : Finset Item),
      S.partSum a L = ∑ B' ∈ (L ∩ B).powerset.filter S.Allowed,
        (∏ C ∈ B', a C) *
          S.partSum a ((L \ B).filter (fun C => ∀ C' ∈ B', ¬ S.conflict C C')))
    (a : Item → ℂ) (w : Item → ℝ) (hw : ∀ C, ‖a C‖ ≤ w C) (η δ : ℝ)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) (hδη : 2 * δ ≤ η) (L : Finset Item)
    (hload : ∀ i, S.load η w L i ≤ δ) :
    ‖S.partSum a L‖ ≤ Real.exp ((∑ C ∈ L, a C).re + 4 * S.Qsum η w L) :=
  S.b20_small_node a w hw η δ hδ0 hδ hδη L hload (h_split a)

end PlacementSys

end CritFPTAS.SCCube
