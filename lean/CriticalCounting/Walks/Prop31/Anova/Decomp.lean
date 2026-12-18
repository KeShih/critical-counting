import CriticalCounting.Walks.Prop31.Anova.Basic
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Nat.Choose.Sum

/-!
# The Hoeffding (ANOVA) decomposition on a finite product space

Paper (§4, "Replacing intervals"): *"Here `f_A` denotes the orthogonal component centered in the
coordinates of `A` and constant in the rest."*

For `f : (∀ i, Ω i) → ℂ` and `A : Finset ι` we define
`anova A f = ∑_{B ⊆ A} (-1)^{|A|+|B|} E[f | coordinates in B]`, where the conditional
expectation `E[f | coordinates in B]` is `P.avg (univ \ B) f` (integrate out the coordinates
outside `B`).  Since `|A| + |B| ≡ |A| - |B| (mod 2)` this is the formula
`f_A = ∑_{B ⊆ A} (-1)^{|A|-|B|} E[f | B]` of the brief.

Main results.
* `anova_eq`: the same with the sign `(-1)^{|A|-|B|}`.
* `anova_insert`: for `j ∉ A`, `f_{A ∪ {j}} = g - (integrate out j) g` for an explicit `g`.
* `intOut_anova`: `f_A` integrates to zero in every coordinate of `A` (centered).
* `depOn_anova`: `f_A` depends only on the coordinates of `A`.
* `anova_of_pure`: a function depending only on `S` and centered in every coordinate of `S`
  has `S`-component itself and no other component (uniqueness of the decomposition).
* `sum_anova`: `f = ∑_A f_A`.
* `ip_anova_ne`: components of different sets are orthogonal.
* `ip_eq_sum_anova`, `nsq_eq_sum_anova`: Parseval, `‖f‖² = ∑_A ‖f_A‖²`.

Here `P.ip f g = E[f · conj g]` and `P.nsq f = E|f|²` (squared `L²(P)` norm).
No deviations from the paper.
-/

namespace CriticalCounting.Walks.Prop31.Anova

open Finset Function

set_option linter.unusedSectionVars false

universe u v

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {Ω : ι → Type v} [∀ i, Fintype (Ω i)]

namespace PW

variable (P : PW Ω)

local notation "cj" => starRingEnd ℂ

/-- The `L²(P)` inner product `E[f · conj g]`. -/
noncomputable def ip (f g : (∀ i, Ω i) → ℂ) : ℂ := P.E (fun ω => f ω * cj (g ω))

/-- The squared `L²(P)` norm `E|f|²`. -/
noncomputable def nsq (f : (∀ i, Ω i) → ℂ) : ℝ := P.E (fun ω => Complex.normSq (f ω))

lemma ofReal_E (g : (∀ i, Ω i) → ℝ) : ((P.E g : ℝ) : ℂ) = P.E (fun ω => (g ω : ℂ)) := by
  simp [E, Complex.real_smul]

lemma E_ofReal_re (g : (∀ i, Ω i) → ℂ) : (P.E g).re = P.E (fun ω => (g ω).re) := by
  simp [E, Complex.re_sum, Complex.real_smul]

lemma ofReal_nsq (f : (∀ i, Ω i) → ℂ) : ((P.nsq f : ℝ) : ℂ) = P.ip f f := by
  simp only [nsq, ip, ofReal_E, Complex.mul_conj]

lemma nsq_nonneg (f : (∀ i, Ω i) → ℂ) : 0 ≤ P.nsq f :=
  sum_nonneg fun ω _ => mul_nonneg (P.wt_nonneg ω) (Complex.normSq_nonneg _)

lemma E_nonneg {g : (∀ i, Ω i) → ℝ} (hg : ∀ ω, 0 ≤ g ω) : 0 ≤ P.E g :=
  sum_nonneg fun ω _ => mul_nonneg (P.wt_nonneg ω) (hg ω)

lemma E_mono {g h : (∀ i, Ω i) → ℝ} (hgh : ∀ ω, g ω ≤ h ω) : P.E g ≤ P.E h :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hgh ω) (P.wt_nonneg ω)

lemma conj_ip (f g : (∀ i, Ω i) → ℂ) : cj (P.ip f g) = P.ip g f := by
  simp only [ip, E, map_sum, Complex.real_smul, map_mul, Complex.conj_ofReal,
    Complex.conj_conj]
  exact sum_congr rfl fun ω _ => by ring

lemma ip_sum_sum {κ κ' : Type*} (s : Finset κ) (t : Finset κ') (u : κ → (∀ i, Ω i) → ℂ)
    (v : κ' → (∀ i, Ω i) → ℂ) :
    P.ip (fun ω => ∑ a ∈ s, u a ω) (fun ω => ∑ b ∈ t, v b ω) =
      ∑ a ∈ s, ∑ b ∈ t, P.ip (u a) (v b) := by
  simp only [ip, map_sum, sum_mul_sum]
  rw [P.E_sum]
  exact sum_congr rfl fun a _ => P.E_sum _ _

lemma nsq_eq_re_ip (f : (∀ i, Ω i) → ℂ) : P.nsq f = (P.ip f f).re := by
  rw [← ofReal_nsq, Complex.ofReal_re]

lemma nsq_congr {f g : (∀ i, Ω i) → ℂ} (h : ∀ ω, f ω = g ω) : P.nsq f = P.nsq g := by
  simp [nsq, h]

/-- Pythagoras-type bound `‖f + g‖² ≤ 2‖f‖² + 2‖g‖²`. -/
lemma nsq_add_le (f g : (∀ i, Ω i) → ℂ) :
    P.nsq (fun ω => f ω + g ω) ≤ 2 * P.nsq f + 2 * P.nsq g := by
  simp only [nsq, E, smul_eq_mul, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun ω _ => ?_
  have h := Complex.normSq_add (f ω) (g ω)
  have h2 : 0 ≤ Complex.normSq (f ω - g ω) := Complex.normSq_nonneg _
  rw [Complex.normSq_sub] at h2
  nlinarith [P.wt_nonneg ω]

/-- Weighted Jensen: `|∑ w z|² ≤ ∑ w |z|²` for probability weights. -/
lemma normSq_wsum_le {κ : Type*} (s : Finset κ) (w : κ → ℝ) (z : κ → ℂ)
    (hw : ∀ k ∈ s, 0 ≤ w k) (hw1 : ∑ k ∈ s, w k = 1) :
    Complex.normSq (∑ k ∈ s, w k • z k) ≤ ∑ k ∈ s, w k * Complex.normSq (z k) := by
  set m := ∑ k ∈ s, w k • z k with hm
  have h0 : 0 ≤ ∑ k ∈ s, w k * Complex.normSq (z k - m) :=
    sum_nonneg fun k hk => mul_nonneg (hw k hk) (Complex.normSq_nonneg _)
  have hexp : ∑ k ∈ s, w k * Complex.normSq (z k - m) =
      ∑ k ∈ s, w k * Complex.normSq (z k) - Complex.normSq m := by
    simp only [Complex.normSq_sub, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
    have h1 : ∑ k ∈ s, w k * Complex.normSq m = Complex.normSq m := by
      rw [← sum_mul, hw1, one_mul]
    have h2 : ∑ k ∈ s, w k * (2 * (z k * cj m).re) = 2 * Complex.normSq m := by
      have : ∑ k ∈ s, w k * (2 * (z k * cj m).re) = 2 * (m * cj m).re := by
        rw [hm, sum_mul, Complex.re_sum, mul_sum]
        refine sum_congr rfl fun k _ => ?_
        simp [Complex.real_smul]
        ring
      rw [this, Complex.mul_conj, Complex.ofReal_re]
    rw [h1, h2]
    ring
  linarith

/-- Conditional expectation is an `L²` contraction. -/
lemma nsq_avg_le (T : Finset ι) (f : (∀ i, Ω i) → ℂ) : P.nsq (P.avg T f) ≤ P.nsq f := by
  have hpt : ∀ ω, Complex.normSq (P.avg T f ω) ≤
      P.avg T (fun ω => Complex.normSq (f ω)) ω := fun ω =>
    normSq_wsum_le _ _ _ (fun η _ => P.wt_nonneg η) P.sum_wt
  calc P.nsq (P.avg T f) ≤ P.E (P.avg T (fun ω => Complex.normSq (f ω))) := P.E_mono hpt
    _ = P.nsq f := P.E_avg T _

/-! ### The components -/

/-- The ANOVA component `f_A = ∑_{B ⊆ A} (-1)^{|A|+|B|} E[f | coordinates in B]`. -/
noncomputable def anova (A : Finset ι) (f : (∀ i, Ω i) → ℂ) (ω : ∀ i, Ω i) : ℂ :=
  ∑ B ∈ A.powerset, (-1 : ℂ) ^ (A.card + B.card) * P.avg (univ \ B) f ω

/-- The brief's sign convention `(-1)^{|A|-|B|}`. -/
lemma anova_eq (A : Finset ι) (f : (∀ i, Ω i) → ℂ) (ω : ∀ i, Ω i) :
    P.anova A f ω = ∑ B ∈ A.powerset, (-1 : ℂ) ^ (A.card - B.card) * P.avg (univ \ B) f ω := by
  unfold anova
  refine sum_congr rfl fun B hB => ?_
  have := card_le_card (mem_powerset.1 hB)
  rw [show A.card + B.card = (A.card - B.card) + 2 * B.card by omega, pow_add, pow_mul]
  simp

/-- Auxiliary function in `anova_insert`. -/
noncomputable def dpart (j : ι) (A : Finset ι) (f : (∀ i, Ω i) → ℂ) (ω : ∀ i, Ω i) : ℂ :=
  ∑ B ∈ A.powerset, (-1 : ℂ) ^ (A.card + B.card) * P.avg (univ \ insert j B) f ω

lemma intOut_const_mul (j : ι) (c : ℂ) (g : (∀ i, Ω i) → ℂ) :
    P.intOut j (fun ω => c * g ω) = fun ω => c * P.intOut j g ω :=
  P.intOut_mul_left (g := fun _ => c) (fun _ _ => rfl) g

lemma anova_insert {j : ι} {A : Finset ι} (hj : j ∉ A) (f : (∀ i, Ω i) → ℂ) :
    P.anova (insert j A) f = fun ω => P.dpart j A f ω - P.intOut j (P.dpart j A f) ω := by
  funext ω
  have hint : P.intOut j (P.dpart j A f) ω = ∑ B ∈ A.powerset,
      (-1 : ℂ) ^ (A.card + B.card) * P.avg (univ \ B) f ω := by
    unfold dpart
    rw [P.intOut_sum]
    refine sum_congr rfl fun B hB => ?_
    have hjB : j ∉ B := fun h => hj (mem_powerset.1 hB h)
    have hU : univ \ B = insert j (univ \ insert j B) := by
      ext i; by_cases hi : i = j <;> simp [hi, hjB]
    rw [P.intOut_const_mul, hU, P.avg_insert (by simp)]
  rw [hint]
  unfold anova dpart
  rw [sum_powerset_insert hj, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun B hB => ?_
  have hjB : j ∉ B := fun h => hj (mem_powerset.1 hB h)
  rw [card_insert_of_notMem hj, card_insert_of_notMem hjB]
  ring

lemma intOut_anova {j : ι} {A : Finset ι} (hj : j ∈ A) (f : (∀ i, Ω i) → ℂ) :
    P.intOut j (P.anova A f) = fun _ => 0 := by
  rw [← insert_erase hj, P.anova_insert (notMem_erase j A), P.intOut_sub,
    P.intOut_intOut_self]
  simp

lemma depOn_anova (A : Finset ι) (f : (∀ i, Ω i) → ℂ) : DepOn A (P.anova A f) := by
  intro ω ω' h
  simp only [anova]
  refine sum_congr rfl fun B hB => ?_
  rw [P.depOn_avg (univ \ B) f ω ω' fun j hj => h j (mem_powerset.1 hB (by simpa using hj))]

lemma anova_eq_zero_of_indep {j : ι} {A : Finset ι} (hj : j ∈ A) {f : (∀ i, Ω i) → ℂ}
    (h : IndepOf j f) : P.anova A f = fun _ => 0 := by
  rw [← insert_erase hj, P.anova_insert (notMem_erase j A)]
  have hd : IndepOf j (P.dpart j (A.erase j) f) := by
    intro ω b
    simp only [dpart]
    exact sum_congr rfl fun B _ => by rw [PW.IndepOf.avg P h _ ω b]
  rw [P.intOut_of_indep hd]
  simp

lemma anova_of_depOn {S A : Finset ι} {f : (∀ i, Ω i) → ℂ} (hf : DepOn S f) (hA : ¬ A ⊆ S) :
    P.anova A f = fun _ => 0 := by
  obtain ⟨j, hjA, hjS⟩ := not_subset.1 hA
  exact P.anova_eq_zero_of_indep hjA (hf.indepOf hjS)

/-- Uniqueness: a function depending only on `S` and centered in each coordinate of `S`
is its own `S`-component and has no other component. -/
lemma anova_of_pure {S : Finset ι} {g : (∀ i, Ω i) → ℂ} (hd : DepOn S g)
    (hc : ∀ j ∈ S, P.intOut j g = fun _ => 0) (A : Finset ι) :
    P.anova A g = if A = S then g else fun _ => 0 := by
  by_cases hAS : A ⊆ S
  · -- every `B ⊊ S` gives a vanishing conditional expectation
    have hz : ∀ B, B ⊆ A → B ≠ S → P.avg (univ \ B) g = fun _ => 0 := by
      intro B hBA hBS
      have : ¬ S ⊆ B := fun h => hBS (Subset.antisymm (hBA.trans hAS) h)
      obtain ⟨j, hjS, hjB⟩ := not_subset.1 this
      exact P.avg_eq_zero_of_intOut (by simp [hjB]) (hc j hjS)
    by_cases hA : A = S
    · subst hA
      rw [if_pos rfl]
      funext ω
      simp only [anova]
      rw [sum_eq_single_of_mem A (mem_powerset_self A)]
      · have : P.avg (univ \ A) g = g :=
          P.avg_of_indep fun j hj => hd.indepOf (by simpa using hj)
        rw [this, ← two_mul, pow_mul]
        simp
      · intro B hB hBA
        rw [hz B (mem_powerset.1 hB) hBA]
        simp
    · rw [if_neg hA]
      funext ω
      simp only [anova]
      refine sum_eq_zero fun B hB => ?_
      rw [hz B (mem_powerset.1 hB) (fun (h : B = S) => hA (Subset.antisymm hAS
        (by rw [← h]; exact mem_powerset.1 hB)))]
      simp
  · rw [if_neg (fun (h : A = S) => hAS (by rw [h])), P.anova_of_depOn hd hAS]

lemma anova_add (A : Finset ι) (f g : (∀ i, Ω i) → ℂ) :
    P.anova A (fun ω => f ω + g ω) = fun ω => P.anova A f ω + P.anova A g ω := by
  funext ω
  simp only [anova, P.avg_add, mul_add, sum_add_distrib]

lemma anova_sub (A : Finset ι) (f g : (∀ i, Ω i) → ℂ) :
    P.anova A (fun ω => f ω - g ω) = fun ω => P.anova A f ω - P.anova A g ω := by
  funext ω
  simp only [anova, P.avg_sub, mul_sub, sum_sub_distrib]

lemma anova_sum {κ : Type*} (A : Finset ι) (s : Finset κ) (F : κ → (∀ i, Ω i) → ℂ) :
    P.anova A (fun ω => ∑ k ∈ s, F k ω) = fun ω => ∑ k ∈ s, P.anova A (F k) ω := by
  funext ω
  simp only [anova, P.avg_sum, mul_sum]
  exact sum_comm

lemma anova_const_mul (A : Finset ι) (c : ℂ) (f : (∀ i, Ω i) → ℂ) :
    P.anova A (fun ω => c * f ω) = fun ω => c * P.anova A f ω := by
  funext ω
  have : ∀ T, P.avg T (fun ω => c * f ω) = fun ω => c * P.avg T f ω := fun T =>
    P.avg_mul_left (g := fun _ => c) (fun _ _ _ _ => rfl) f
  simp only [anova, this, mul_sum]
  exact sum_congr rfl fun B _ => by ring

lemma anova_zero (A : Finset ι) : P.anova A (fun _ : (∀ i, Ω i) => (0 : ℂ)) = fun _ => 0 := by
  funext ω; simp [anova, avg]

/-- Alternating sum over the supersets of `B`. -/
lemma sum_supsets_neg_one (B : Finset ι) :
    ∑ A ∈ univ.filter (fun A => B ⊆ A), (-1 : ℂ) ^ (A.card + B.card) =
      if B = univ then 1 else 0 := by
  have h : ∑ A ∈ univ.filter (fun A => B ⊆ A), (-1 : ℂ) ^ (A.card + B.card) =
      ∑ C ∈ (univ \ B).powerset, (-1 : ℂ) ^ C.card := by
    refine sum_nbij' (fun A => A \ B) (fun C => C ∪ B) ?_ ?_ ?_ ?_ ?_
    · intro A _; simp only [mem_powerset]; exact sdiff_subset_sdiff (subset_univ _) le_rfl
    · intro C _; simp
    · intro A hA
      simp only [mem_filter] at hA
      exact sdiff_union_of_subset hA.2
    · intro C hC
      simp only [mem_powerset] at hC
      ext i; by_cases hi : i ∈ B
      · have : i ∉ C := fun hiC => by simpa [hi] using hC hiC
        simp [hi, this]
      · simp [hi]
    · intro A hA
      simp only [mem_filter] at hA
      rw [← card_sdiff_add_card_eq_card hA.2, add_assoc, ← two_mul, pow_add, pow_mul]
      simp
  rw [h]
  have := Finset.sum_powerset_neg_one_pow_card (x := univ \ B)
  have h2 : ∑ C ∈ (univ \ B).powerset, (-1 : ℂ) ^ C.card =
      ((∑ C ∈ (univ \ B).powerset, (-1 : ℤ) ^ C.card : ℤ) : ℂ) := by push_cast; rfl
  rw [h2, this]
  by_cases hB : B = univ
  · subst hB; simp
  · have hne : univ \ B ≠ ∅ := by rwa [Ne, sdiff_eq_empty_iff_subset, univ_subset_iff]
    simp [hB, hne]

/-- The decomposition: `f = ∑_A f_A`. -/
lemma sum_anova (f : (∀ i, Ω i) → ℂ) (ω : ∀ i, Ω i) : ∑ A, P.anova A f ω = f ω := by
  simp only [anova]
  rw [sum_comm' (t' := univ) (s' := fun B => univ.filter (fun A => B ⊆ A))
    (by intro A B; simp)]
  simp only [← sum_mul, sum_supsets_neg_one]
  rw [sum_eq_single_of_mem univ (mem_univ _) (fun B _ hB => by simp [hB])]
  simp [avg_empty]

lemma sum_anova_fun (f : (∀ i, Ω i) → ℂ) : (fun ω => ∑ A, P.anova A f ω) = f :=
  funext (P.sum_anova f)

/-- Components of a component. -/
lemma anova_anova (A B : Finset ι) (f : (∀ i, Ω i) → ℂ) :
    P.anova B (P.anova A f) = if B = A then P.anova A f else fun _ => 0 :=
  P.anova_of_pure (P.depOn_anova A f) (fun _ hj => P.intOut_anova hj f) B

/-! ### Orthogonality and Parseval -/

lemma ip_eq_zero_of_centered {j : ι} {u v : (∀ i, Ω i) → ℂ} (hu : P.intOut j u = fun _ => 0)
    (hv : IndepOf j v) : P.ip u v = 0 := by
  have hv' : IndepOf j (fun ω => cj (v ω)) := fun ω a => by simp only [hv ω a]
  simp only [ip]
  simp_rw [mul_comm (u _)]
  exact P.E_mul_eq_zero hv' hu

lemma ip_anova_ne {A B : Finset ι} (h : A ≠ B) (f g : (∀ i, Ω i) → ℂ) :
    P.ip (P.anova A f) (P.anova B g) = 0 := by
  by_cases hAB : A ⊆ B
  · have hBA : ¬ B ⊆ A := fun h' => h (Subset.antisymm hAB h')
    obtain ⟨j, hjB, hjA⟩ := not_subset.1 hBA
    rw [← conj_ip, P.ip_eq_zero_of_centered (P.intOut_anova hjB g)
      ((P.depOn_anova A f).indepOf hjA), map_zero]
  · obtain ⟨j, hjA, hjB⟩ := not_subset.1 hAB
    exact P.ip_eq_zero_of_centered (P.intOut_anova hjA f) ((P.depOn_anova B g).indepOf hjB)

/-- Parseval for the inner product. -/
lemma ip_eq_sum_anova (f g : (∀ i, Ω i) → ℂ) :
    P.ip f g = ∑ A, P.ip (P.anova A f) (P.anova A g) := by
  conv_lhs => rw [← P.sum_anova_fun f, ← P.sum_anova_fun g]
  rw [P.ip_sum_sum]
  refine sum_congr rfl fun A _ => ?_
  rw [sum_eq_single_of_mem A (mem_univ _) (fun B _ hBA => P.ip_anova_ne (Ne.symm hBA) f g)]

/-- Parseval: `‖f‖² = ∑_A ‖f_A‖²`. -/
lemma nsq_eq_sum_anova (f : (∀ i, Ω i) → ℂ) : P.nsq f = ∑ A, P.nsq (P.anova A f) := by
  apply Complex.ofReal_injective
  rw [ofReal_nsq, ip_eq_sum_anova, Complex.ofReal_sum]
  simp only [ofReal_nsq]

end PW

end CriticalCounting.Walks.Prop31.Anova
