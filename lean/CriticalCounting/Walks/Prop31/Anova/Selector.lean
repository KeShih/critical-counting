import CriticalCounting.Walks.Prop31.Anova.Double
import CriticalCounting.Walks.Prop31.Anova.Order

/-!
# The fair-bit selector: bit components of `b ↦ g(sel b ω₀ ω₁)`

Paper (§4, "Restoring legality"): *"For general coordinates, draw two independent values each and
choose one by a fair bit. For a centered orthonormal basis the average and half-difference of the
two evaluations each have covariance `I/2` and mean zero. Tensoring shows that after averaging the
pairs, squared mass of order `a` goes to selector degree `Bin(a,1/2)` without cross terms."*

This file computes, for a fixed pair `(ω₀, ω₁)`, the ANOVA decomposition on the fair-bit space
`fair ι` (coordinates `Bool`, weights `1/2`) of the function `b ↦ g(sel b ω₀ ω₁)` when `g`
depends only on the coordinates of `A`.  The `S`-component is
`b ↦ E_c[χ_S(c,b) g(sel c ω₀ ω₁)]` for `S ⊆ A` (and `0` otherwise), where
`χ_S(c,b) = ∏_{j∈S} (±1)` (`+1` iff `c j = b j`).  This is the paper's "average and
half-difference" tensor expansion written without bases: on bit `j` the average is
`E_{c_j}[·]` and the half-difference is `E_{c_j}[±·]`.

Main results.
* `anova_of_decomp`: uniqueness of the decomposition for an explicit sum of pure parts.
* `fair_E_agree`: `P(c = b on A) = 2^{-|A|}`.
* `fair_anova_sel`: the bit components of `b ↦ g(sel b ω₀ ω₁)`.

No deviations.
-/

namespace CriticalCounting.Walks.Prop31.Anova

open Finset Function

set_option linter.unusedSectionVars false

universe u v u' v'

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {Ω : ι → Type v} [∀ i, Fintype (Ω i)]

local notation "cj" => starRingEnd ℂ

namespace PW

variable (P : PW Ω)

/-- Uniqueness of the decomposition: if `g = ∑_{S ∈ 𝒮} K_S` with `K_S` depending only on `S` and
centered in each coordinate of `S`, then `g_T = K_T` for `T ∈ 𝒮` and `g_T = 0` otherwise. -/
lemma anova_of_decomp {𝒮 : Finset (Finset ι)} {K : Finset ι → (∀ i, Ω i) → ℂ}
    {g : (∀ i, Ω i) → ℂ} (hK : ∀ S ∈ 𝒮, DepOn S (K S))
    (hK' : ∀ S ∈ 𝒮, ∀ j ∈ S, P.intOut j (K S) = fun _ => 0)
    (hg : ∀ ω, g ω = ∑ S ∈ 𝒮, K S ω) (T : Finset ι) :
    P.anova T g = if T ∈ 𝒮 then K T else fun _ => 0 := by
  have : g = fun ω => ∑ S ∈ 𝒮, K S ω := funext hg
  rw [this, P.anova_sum]
  funext ω
  rw [sum_congr rfl fun S hS => by rw [P.anova_of_pure (hK S hS) (hK' S hS) T]]
  split_ifs with hT
  · rw [sum_eq_single_of_mem T hT (fun S _ hST => by simp [Ne.symm hST])]
    simp
  · exact sum_eq_zero fun S hS => by
      have : T ≠ S := fun h => hT (h ▸ hS)
      simp [this]

/-- Fubini for `intOut` and an expectation on another product space. -/
lemma intOut_E_comm {M : Type*} [AddCommGroup M] [Module ℝ M] {ι' : Type u'} [Fintype ι']
    [DecidableEq ι'] {Ω' : ι' → Type v'} [∀ i, Fintype (Ω' i)] (Q : PW Ω') (j : ι)
    (F : (∀ i, Ω' i) → (∀ i, Ω i) → M) :
    P.intOut j (fun x => Q.E (fun y => F y x)) = fun x => Q.E (fun y => P.intOut j (F y) x) := by
  funext x
  simp only [intOut, E, smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun a _ => smul_comm _ _ _

end PW

/-- The fair-bit product space on `ι`. -/
noncomputable def fair (ι : Type u) [Fintype ι] [DecidableEq ι] : PW (fun _ : ι => Bool) where
  p _ _ := 1 / 2
  nonneg _ _ := by norm_num
  sum_one _ := by simp

/-- `χ_S(c, b) = ∏_{j ∈ S} (+1 if c j = b j, -1 otherwise)`. -/
def chi (S : Finset ι) (c b : ι → Bool) : ℂ := ∏ j ∈ S, (if c j = b j then 1 else -1)

lemma chi_mul_self (S : Finset ι) (c b : ι → Bool) : chi S c b * chi S c b = 1 := by
  rw [chi, ← prod_mul_distrib]
  exact prod_eq_one fun j _ => by split_ifs <;> norm_num

lemma chi_congr_left {S : Finset ι} {c c' : ι → Bool} (h : ∀ j ∈ S, c j = c' j) (b : ι → Bool) :
    chi S c b = chi S c' b := prod_congr rfl fun j hj => by rw [h j hj]

lemma chi_congr_right {S : Finset ι} (c : ι → Bool) {b b' : ι → Bool}
    (h : ∀ j ∈ S, b j = b' j) : chi S c b = chi S c b' :=
  prod_congr rfl fun j hj => by rw [h j hj]

lemma conj_chi (S : Finset ι) (c b : ι → Bool) : cj (chi S c b) = chi S c b := by
  simp only [chi, map_prod]
  exact prod_congr rfl fun j _ => by split_ifs <;> simp

lemma chi_update {S : Finset ι} {j : ι} (hj : j ∈ S) (c b : ι → Bool) (a : Bool) :
    chi S c (update b j a) = (if c j = a then 1 else -1) * chi (S.erase j) c b := by
  rw [chi, ← mul_prod_erase S _ hj, update_self]
  congr 1
  exact prod_congr rfl fun i hi => by rw [update_of_ne (ne_of_mem_erase hi)]

lemma sum_chi_update {S : Finset ι} {j : ι} (hj : j ∈ S) (c b : ι → Bool) :
    ∑ a : Bool, (1 / 2 : ℝ) • chi S c (update b j a) = 0 := by
  simp only [chi_update hj, Fintype.sum_bool]
  cases c j <;> simp [Complex.real_smul]

/-- `∑_{S ⊆ A} χ_S(c,b) = 2^{|A|} [c = b on A]`. -/
lemma sum_powerset_chi (A : Finset ι) (c b : ι → Bool) :
    ∑ S ∈ A.powerset, chi S c b = if ∀ j ∈ A, c j = b j then (2 : ℂ) ^ A.card else 0 := by
  simp only [chi]
  rw [← prod_one_add]
  have : ∀ j ∈ A, (1 + if c j = b j then (1 : ℂ) else -1) = if c j = b j then 2 else 0 :=
    fun j _ => by split_ifs <;> norm_num
  rw [prod_congr rfl this, prod_ite_zero, prod_const]
  by_cases h : ∀ j ∈ A, c j = b j <;> simp [h]

/-- `P(c = b on A) = 2^{-|A|}` for fair bits. -/
lemma fair_E_agree (A : Finset ι) (b : ι → Bool) :
    (fair ι).E (fun c => if ∀ j ∈ A, c j = b j then (1 : ℂ) else 0) = (1 / 2 : ℂ) ^ A.card := by
  have hpt : ∀ c : ι → Bool, (if ∀ j ∈ A, c j = b j then (1 : ℂ) else 0) =
      (((∏ j, (if j ∈ A then (if c j = b j then 1 else 0) else 1 : ℝ)) : ℝ) : ℂ) := by
    intro c
    rw [Fintype.prod_ite_mem, prod_boole]
    split_ifs <;> simp
  simp only [hpt]
  rw [← PW.ofReal_E]
  rw [PW.E_prod_coord (fair ι) (fun j a => if j ∈ A then (if a = b j then 1 else 0) else 1)]
  have : ∀ j, ∑ a, (fair ι).p j a * (if j ∈ A then (if a = b j then (1 : ℝ) else 0) else 1) =
      if j ∈ A then 1 / 2 else 1 := by
    intro j
    simp only [fair]
    split_ifs with hj
    · cases b j <;> simp
    · simp
  simp only [this]
  rw [Fintype.prod_ite_mem, prod_const]
  push_cast
  ring

/-- The bit components of `b ↦ g(sel b ω₀ ω₁)` for `g` depending only on `A`. -/
theorem fair_anova_sel {A : Finset ι} {g : (∀ i, Ω i) → ℂ} (hg : DepOn A g)
    (ω₀ ω₁ : ∀ i, Ω i) (S : Finset ι) :
    (fair ι).anova S (fun b => g (sel b ω₀ ω₁)) =
      if S ⊆ A then (fun b => (fair ι).E (fun c => chi S c b * g (sel c ω₀ ω₁)))
      else fun _ => 0 := by
  set B := fair ι
  set G : (ι → Bool) → ℂ := fun c => g (sel c ω₀ ω₁) with hG
  have hGA : ∀ c c' : ι → Bool, (∀ j ∈ A, c j = c' j) → G c = G c' := by
    intro c c' h
    exact hg _ _ fun j hj => by simp [sel, h j hj]
  have key := B.anova_of_decomp (𝒮 := A.powerset)
    (K := fun S b => B.E (fun c => chi S c b * G c)) (g := fun b => G b) ?_ ?_ ?_ S
  · simpa [mem_powerset] using key
  · -- each part depends only on `S`
    intro S _ b b' h
    simp only
    congr 1
    funext c
    rw [chi_congr_right c h]
  · -- each part is centered in the coordinates of `S`
    intro S _ j hj
    rw [B.intOut_E_comm B j (fun c b => chi S c b * G c)]
    funext b
    have : ∀ c, B.intOut j (fun b => chi S c b * G c) b = 0 := by
      intro c
      simp only [PW.intOut]
      rw [show ∑ a : Bool, B.p j a • (chi S c (update b j a) * G c) =
          (∑ a : Bool, (1 / 2 : ℝ) • chi S c (update b j a)) * G c by
            simp only [sum_mul, smul_mul_assoc]; rfl, sum_chi_update hj, zero_mul]
    simp only [this]
    exact B.E_zero
  · -- the parts sum to the function
    intro b
    rw [← B.E_sum]
    simp only [← sum_mul, sum_powerset_chi]
    have : ∀ c : ι → Bool, (if ∀ j ∈ A, c j = b j then (2 : ℂ) ^ A.card else 0) * G c =
        (if ∀ j ∈ A, c j = b j then (1 : ℂ) else 0) * ((2 : ℂ) ^ A.card * G b) := by
      intro c
      split_ifs with h
      · rw [hGA c b h]; ring
      · ring
    simp only [this]
    rw [B.E_mul_const, fair_E_agree, ← mul_assoc, ← mul_pow]
    norm_num

end CriticalCounting.Walks.Prop31.Anova
