import CriticalCounting.Ising.PortEvents.FiniteTape
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Explicit denominators for the single-cycle plan

Kernels (including killed mass) are cleared by 3·d!; all pair entries
(orientation, residual support, endpoint and signs) by d!·D_t, for any
positive D_t clearing every external edge parameter. d=Δ−1.

Integration notes (review). Scope and reading notes (review). `Denominators.Clears D x` has the same body as `Integration.Tapes.Compact.Clears` (GramBounds) but is a separate constant. To feed `atom_kernel` / `atom_factors` into `Compact.book` / `integer_error` (as hA with A = kernelDen Δ and hB with B = factorDen Δ D), one needs `Iff.rfl` or an unfolding step. That instantiation is not carried out here. `Clears 0 x` holds for every x, so the factor statements have content only for D > 0. Downstream positivity comes from `factorDen_pos`, which needs D > 0, for example D = the product (or lcm) of the denominators of the rational input parameters t_e (Theorem 1). The scales are convenient common denominators, not least ones. Proposal entries are num(f)/hNum(e) and need only lcm(1..d). Root entries need 3d. Endpoint entries 1/hNum(f) need no D. External signs d·t_e need only D. All of this concerns only the raw single-cycle tape of Raw/FiniteTape for fixed U, x, rank and static blocks. Child batches, rounded child masses, logarithmic counters and the cap, ancestor masks, and retained laws are not treated. No bit-length, operand-size or running-time statement is made here, and the project formalizes no cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-atom-denominators (sha256 4b96f1c5...); rechecked here.
-/

noncomputable section
set_option linter.unusedSectionVars false
open Finset
open CriticalCounting.Integration.Tapes

namespace CriticalCounting.Ising.PortEvents.Denominators

open CriticalCounting.Ising.Proposal Raw FiniteTape

/-- Written in the same order as the downstream compact Gram certificate. -/
def Clears (D : ℕ) (x : ℝ) : Prop := ∃ a : ℤ, x * (D : ℝ) = (a : ℝ)

section Arithmetic

variable {D B : ℕ} {x y : ℝ}

theorem clears_zero (D : ℕ) : Clears D 0 := ⟨0, by simp⟩
theorem clears_one (D : ℕ) : Clears D 1 := ⟨D, by simp⟩

theorem clears_dvd (h : Clears B x) (hBD : B ∣ D) : Clears D x := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨k, rfl⟩ := hBD
  refine ⟨a * k, ?_⟩
  push_cast
  rw [← mul_assoc, ha]

theorem clears_nat_mul (h : Clears D x) (k : ℕ) : Clears D ((k : ℝ) * x) := by
  obtain ⟨a, ha⟩ := h
  refine ⟨k * a, ?_⟩
  push_cast
  rw [mul_assoc, ha]

theorem clears_sub (hx : Clears D x) (hy : Clears D y) : Clears D (x-y) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  exact ⟨a-b, by rw [sub_mul, ha, hb, Int.cast_sub]⟩

theorem clears_sum {ι : Type*} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, Clears D (f i)) :
    Clears D (∑ i, f i) := by
  unfold Clears at hf
  choose a ha using hf
  exact ⟨∑ i, a i, by rw [sum_mul, Int.cast_sum]; exact sum_congr rfl fun i _ => ha i⟩

theorem clears_frac (a : ℕ) (hb : 0 < B) (hBD : B ∣ D) :
    Clears D ((a : ℝ) / (B : ℝ)) := by
  refine clears_dvd ⟨a, ?_⟩ hBD
  rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hb.ne'), Int.cast_natCast]

end Arithmetic

def kernelDen (Δ : ℕ) := 3 * Nat.factorial (Δ - 1)
def factorDen (Δ D : ℕ) := Nat.factorial (Δ - 1) * D

theorem kernelDen_pos (Δ : ℕ) : 0 < kernelDen Δ :=
  Nat.mul_pos (by decide) (Nat.factorial_pos _)

theorem factorDen_pos (Δ : ℕ) {D : ℕ} (hD : 0 < D) : 0 < factorDen Δ D :=
  Nat.mul_pos (Nat.factorial_pos _) hD

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {Δ : ℕ} {D : ℕ}
  (H : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (U : Finset (V × Fin Δ)) (x : V × Fin Δ)
  (hΔ : 2 ≤ Δ) (hinj : Function.Injective (H.endPort pf ps))
  (ht : ∀ e, |H.t e| ≤ 1 / dR Δ)
  (rank : XDart V E Δ → ℕ)
  (blockV : Finset (V × Fin Δ)) (blockE : Finset (XEdge V E Δ))

local notation "Dart" => XDart V E Δ
local notation "Letter" => Option (XDart V E Δ)

/-- Internal darts have numerator hNum, external darts have numerator 1. -/
def num (f : Dart) : ℕ := if f.1.isRight then 1 else hNum f

include hΔ in
theorem wh_eq_frac (f : Dart) : w f * h f = (num f : ℝ) / dR Δ := by
  obtain ⟨p | e,b⟩ := f
  · rw [h_eq hΔ]
    simp [w, num]
  · simp [w, h, num]

include hΔ in
theorem root_clears (f : Dart) : Clears (kernelDen Δ) (rootLaw H pf ps U x f) := by
  unfold rootLaw
  split_ifs
  · rw [wh_eq_frac hΔ]
    have eq : (num f : ℝ) / dR Δ / 3 = (num f : ℝ) / ((3 * (Δ-1) : ℕ) : ℝ) := by
      unfold dR
      push_cast
      ring
    rw [eq]
    exact clears_frac _ (by omega) (Nat.mul_dvd_mul_left 3 (Nat.dvd_factorial (by omega) le_rfl))
  · exact clears_zero _

include hΔ in
theorem step_clears (e f : Dart) : Clears (kernelDen Δ) (proposal H pf ps U e f) := by
  unfold proposal
  split_ifs
  · rw [wh_eq_frac hΔ, h_eq hΔ]
    have hd := (dR_pos hΔ).ne'
    have eq : (num f : ℝ) / dR Δ / ((hNum e : ℝ) / dR Δ) =
        (num f : ℝ) / (hNum e : ℝ) := by
      rw [div_div_div_cancel_right₀ hd]
    rw [eq]
    have he : 0 < hNum e := one_le_hNum hΔ _
    exact clears_frac _ he (dvd_mul_of_dvd_right (Nat.dvd_factorial he (hNum_le e)) 3)
  · exact clears_zero _

include hΔ in
theorem live_clears (p : Option Letter) (f : Dart) :
    Clears (kernelDen Δ) (live H pf ps U x p f) := by
  rcases p with _ | (_ | e)
  · exact root_clears H pf ps U x hΔ _
  · exact clears_zero _
  · exact step_clears H pf ps U hΔ e f

include hΔ in
theorem row_clears (p : Option Letter) (a : Letter) :
    Clears (kernelDen Δ) (row H pf ps U x p a) := by
  cases a with
  | some f => exact live_clears H pf ps U x hΔ p f
  | none =>
    exact clears_sub (clears_one _) (clears_sum _ (live_clears H pf ps U x hΔ p))

include hΔ in
theorem endpoint_clears (f : Dart) :
    Clears (factorDen Δ D) (endpoint f) := by
  rw [endpoint, h_eq hΔ]
  have hd := (dR_pos hΔ).ne'
  have he : dR Δ * ((hNum f : ℝ) / dR Δ) = (hNum f : ℝ) := by field_simp
  rw [he, ← Nat.cast_one]
  have hp : 0 < hNum f := one_le_hNum hΔ _
  exact clears_frac _ hp (dvd_mul_of_dvd_left (Nat.dvd_factorial hp (hNum_le f)) D)

theorem signed_clears (hD : ∀ e, Clears D (H.t e)) (a : Letter) :
    Clears (factorDen Δ D) (signed H pf ps a) := by
  rcases a with _ | ⟨p | e,b⟩
  · exact clears_zero _
  · change Clears _ ((1 : ℝ) / 1)
    rw [div_one]
    exact clears_one _
  · change Clears _ (H.t e / (1 / dR Δ))
    have he : H.t e / (1 / dR Δ) = dR Δ * H.t e := by
      rw [one_div, div_inv_eq_mul, mul_comm]
    rw [he]
    exact clears_dvd (clears_nat_mul (hD e) (Δ-1)) (dvd_mul_left _ _)

theorem checks_clears (n : ℕ) (i : Fin ((n+1)*(n+1)+1)) (s t : Letter) :
    Clears (factorDen Δ D) ((checks H pf ps U x rank blockV blockE hΔ n i).φ s t) := by
  refine Fin.cases ?_ (fun k => ?_) i
  · rw [checks, Fin.cons_zero]
    change Clears (factorDen Δ D) (lastWeight s)
    cases s
    · exact clears_zero _
    · exact endpoint_clears hΔ _
  · rw [checks, Fin.cons_succ]
    simp only [factors, queries, pairAt]
    split_ifs
    · exact clears_one _
    · exact clears_zero _

theorem signedChecks_clears (hD : ∀ e, Clears D (H.t e)) (n : ℕ)
    (i : Fin ((n+1)*(n+1)+1+(n+1))) (s t : Letter) :
    Clears (factorDen Δ D)
      ((signedChecks H pf ps U x rank blockV blockE hΔ ht n i).φ s t) := by
  unfold signedChecks
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    exact checks_clears H pf ps U x hΔ rank blockV blockE n j s t
  · rw [Fin.append_right]
    exact signed_clears H pf ps hD s

/-- This is the actual Fin-coded kernel consumed by the binary Gram algorithm. -/
theorem atom_kernel (n : ℕ) (v : Fin (n+1)) (p : Option (Fin (width V E Δ + 1)))
    (s : Fin (width V E Δ + 1)) :
    Clears (kernelDen Δ)
      ((atom H pf ps U x rank blockV blockE hΔ hinj ht n).tree.κ v p s) :=
  row_clears H pf ps U x hΔ (p.map (code V E Δ).symm) ((code V E Δ).symm s)

/-- This includes the sign and all static tests after alphabet transport. -/
theorem atom_factors (hD : ∀ e, Clears D (H.t e)) (n : ℕ)
    (i : Fin ((n+1)*(n+1)+1+(n+1))) (s t : Fin (width V E Δ + 1)) :
    Clears (factorDen Δ D)
      (((atom H pf ps U x rank blockV blockE hΔ hinj ht n).fs i).φ s t) :=
  signedChecks_clears H pf ps U x hΔ ht rank blockV blockE hD n i
    ((code V E Δ).symm s) ((code V E Δ).symm t)

end CriticalCounting.Ising.PortEvents.Denominators

