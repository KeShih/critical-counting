import CriticalCounting.Walks.Prop31.Anova.Decomp
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp

/-!
# Conditioning a product law on a product event (blueprint lemma A8)

Paper (§4, "One scale"): *"If a conditional pass probability is below `e^{-L^2}`, discard the
passing data there. Otherwise condition the intervals independently on passing."* and
("Restoring legality") *"With the exact indicator the conditional errors have their actual
passing masses."*

Blueprint `B1-sec4.md`, A8: events `E_a ⊆ Ω_a` with `π_a = ν_a(E_a) > 0`,
`ν^E = ⊗_a ν_a(· | E_a)`; then `ν(E ∩ ∏_a E_a) = (∏_a π_a) ν^E(E)` and
`E_ν[∏_a 1_{E_a} |φ|²] = (∏_a π_a) E_{ν^E}|φ|²`.

Events are Boolean predicates `Ev a : Ω a → Bool`.  `P.mass Ev a = ν_a(E_a)`,
`P.cond Ev hπ` is the conditioned product law.  The general identity `E_mul_ind` holds for
every function with values in a real vector space; `E_mul_ind_real` and `nsq_mul_ind` are the two
forms of A8.
-/

namespace CriticalCounting.Walks.Prop31.Anova

open Finset Function

set_option linter.unusedSectionVars false

universe u v

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {Ω : ι → Type v} [∀ i, Fintype (Ω i)]

namespace PW

variable (P : PW Ω)

/-- The mass `ν_a(E_a)` of an event of coordinate `a`. -/
def mass (Ev : ∀ a, Ω a → Bool) (a : ι) : ℝ := ∑ x, if Ev a x then P.p a x else 0

/-- The product law conditioned on the product event `∏_a E_a`. -/
noncomputable def cond (Ev : ∀ a, Ω a → Bool) (hπ : ∀ a, 0 < P.mass Ev a) : PW Ω where
  p a x := if Ev a x then P.p a x / P.mass Ev a else 0
  nonneg a x := by
    split_ifs
    · exact div_nonneg (P.nonneg a x) (hπ a).le
    · exact le_rfl
  sum_one a := by
    have : ∑ x, (if Ev a x then P.p a x / P.mass Ev a else 0) =
        (∑ x, if Ev a x then P.p a x else 0) / P.mass Ev a := by
      rw [sum_div]
      exact sum_congr rfl fun x _ => by split_ifs <;> simp
    rw [this]
    exact div_self (hπ a).ne'

/-- The indicator `∏_a 1_{E_a}(ω_a)`. -/
def indEv (Ev : ∀ a, Ω a → Bool) (ω : ∀ i, Ω i) : ℝ := ∏ a, if Ev a (ω a) then 1 else 0

lemma wt_cond (Ev : ∀ a, Ω a → Bool) (hπ : ∀ a, 0 < P.mass Ev a) (ω : ∀ i, Ω i) :
    (∏ a, P.mass Ev a) * (P.cond Ev hπ).wt ω = indEv Ev ω * P.wt ω := by
  unfold wt indEv
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun a _ => ?_
  have := (hπ a).ne'
  show P.mass Ev a * (if Ev a (ω a) then P.p a (ω a) / P.mass Ev a else 0) = _
  split_ifs
  · field_simp
  · simp

/-- A8, general form: `E_ν[∏_a 1_{E_a} · g] = (∏_a π_a) E_{ν^E}[g]`. -/
theorem E_mul_ind {M : Type*} [AddCommGroup M] [Module ℝ M] (Ev : ∀ a, Ω a → Bool)
    (hπ : ∀ a, 0 < P.mass Ev a) (g : (∀ i, Ω i) → M) :
    P.E (fun ω => indEv Ev ω • g ω) = (∏ a, P.mass Ev a) • (P.cond Ev hπ).E g := by
  unfold E
  rw [smul_sum]
  refine sum_congr rfl fun ω _ => ?_
  rw [smul_smul, smul_smul, P.wt_cond Ev hπ, mul_comm]

/-- A8 for real functions (with `g = 1_E` this is `ν(E ∩ ∏_a E_a) = (∏_a π_a) ν^E(E)`). -/
theorem E_mul_ind_real (Ev : ∀ a, Ω a → Bool) (hπ : ∀ a, 0 < P.mass Ev a)
    (g : (∀ i, Ω i) → ℝ) :
    P.E (fun ω => indEv Ev ω * g ω) = (∏ a, P.mass Ev a) * (P.cond Ev hπ).E g :=
  P.E_mul_ind Ev hπ g

/-- A8: `E_ν[∏_a 1_{E_a} |φ|²] = (∏_a π_a) E_{ν^E}|φ|²`. -/
theorem nsq_mul_ind (Ev : ∀ a, Ω a → Bool) (hπ : ∀ a, 0 < P.mass Ev a)
    (φ : (∀ i, Ω i) → ℂ) :
    P.E (fun ω => indEv Ev ω * Complex.normSq (φ ω)) = (∏ a, P.mass Ev a) * (P.cond Ev hπ).nsq φ :=
  P.E_mul_ind Ev hπ _

end PW

end CriticalCounting.Walks.Prop31.Anova
