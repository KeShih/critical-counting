import CritFPTAS.SCGenADLDefs

/-!
# SCGEN node `massOn_eq_sum_pin` (obligation `sngen`, ADL family, round 1 parallel proving)

Proof of the frozen statement `CritFPTAS.SCGen.massOn_eq_sum_pin` (`SCGenADL.lean:154`, node
**ADL-PIN**; `may_assume`: none).  Node-file convention of `reports/SCGEN-design.md` §12.2:
imports the sorry-free family module `CritFPTAS.SCGenADLDefs` only (never the template
`SCGenADL`), namespace `CritFPTAS.SCGen.N`, the family's `open`/`variable` lines.

Source (template docstring, quoted): "**ADL-PIN** (v1; geometry §3 "Distinguish `v`, and let
`F_v(λ_v)` be the sum with that label held fixed, integrating every other label"; (G6)
"Multiplication by the supremum"): for `v ∈ T` the `μ_v`-integral of the pinned mass is the total
mass, `mass(T) = Σ_λ μ_v(λ) F_v(λ)`."

Proof: expand the right side (`Finset.mul_sum`) and exchange the two sums (`Finset.sum_comm`).
For a fixed labeling `ℓ`, the term at `l` is `μ_v(l) · ∏_{u ∈ T} μ^{(l)}_u(ℓ_u) A_u(…)` with
`μ^{(l)} = update μ v (Pi.single l 1)`.  If `l ≠ ℓ_v` the `v` factor `Pi.single l 1 (ℓ_v)` vanishes
(`Finset.prod_eq_zero hv`); if `l = ℓ_v` split off the `v` factor (`Finset.mul_prod_erase T _ hv`):
it is `1 · A_v(…)`, and off `v` the pinned measure is `μ` (`Function.update_of_ne`), so the term is
the summand of the left side.  The `l`-sum then collapses (`Finset.sum_ite_eq'`).

Reused (exact names): `CritFPTAS.SCGen.Diagram.massOn`, `CritFPTAS.SCGen.Diagram.pin`
(SCGenADLDefs); Mathlib `Finset.mul_sum`, `Finset.sum_comm`, `Finset.sum_congr`,
`Finset.mul_prod_erase`, `Finset.prod_congr`, `Finset.prod_eq_zero`, `Finset.ne_of_mem_erase`,
`Finset.sum_ite_eq'`, `Function.update_self`, `Function.update_of_ne`, `Pi.single_eq_same`,
`Pi.single_eq_of_ne`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCGen.N

open Finset

variable {ι Λ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]

/-- **ADL-PIN** (v1; geometry §3 "Distinguish `v`, and let `F_v(λ_v)` be the sum with that label
held fixed, integrating every other label"; (G6) "Multiplication by the supremum"): for `v ∈ T`
the `μ_v`-integral of the pinned mass is the total mass, `mass(T) = Σ_λ μ_v(λ) F_v(λ)`.
(Proof of the frozen statement `CritFPTAS.SCGen.massOn_eq_sum_pin`, `SCGenADL.lean:154`; type
verbatim.) -/
theorem massOn_eq_sum_pin_proof (D : Diagram ι Λ) (ℓ₀ : Λ) {T : Finset ι} {v : ι} (hv : v ∈ T) :
    D.massOn ℓ₀ T = ∑ ℓ, D.μ v ℓ * (D.pin v ℓ).massOn ℓ₀ T := by
  -- the summand of the left side at a labeling `ℓ`
  set P : (ι → Λ) → ℝ := fun ℓ => ∏ u ∈ T, D.μ u (ℓ u) * D.A u (ℓ u) (ℓ (D.π u)) with hP
  -- the pinned summand, weighted by `μ_v(l)`, is `P ℓ` at `l = ℓ_v` and `0` otherwise
  have key : ∀ (ℓ : ι → Λ) (l : Λ),
      D.μ v l * ∏ u ∈ T, Function.update D.μ v (Pi.single l 1) u (ℓ u) *
        D.A u (ℓ u) (ℓ (D.π u)) = if l = ℓ v then P ℓ else 0 := by
    intro ℓ l
    by_cases hl : l = ℓ v
    · subst hl
      rw [if_pos rfl, hP]
      dsimp only
      rw [← mul_prod_erase T _ hv, ← mul_prod_erase T _ hv]
      have hrest : ∏ u ∈ T.erase v, Function.update D.μ v (Pi.single (ℓ v) 1) u (ℓ u) *
            D.A u (ℓ u) (ℓ (D.π u)) =
          ∏ u ∈ T.erase v, D.μ u (ℓ u) * D.A u (ℓ u) (ℓ (D.π u)) :=
        prod_congr rfl fun u hu => by rw [Function.update_of_ne (ne_of_mem_erase hu)]
      rw [hrest, Function.update_self, Pi.single_eq_same]
      ring
    · rw [if_neg hl]
      have h0 : ∏ u ∈ T, Function.update D.μ v (Pi.single l 1) u (ℓ u) *
          D.A u (ℓ u) (ℓ (D.π u)) = 0 := by
        refine prod_eq_zero hv ?_
        rw [Function.update_self, Pi.single_eq_of_ne (Ne.symm hl), zero_mul]
      rw [h0, mul_zero]
  unfold Diagram.massOn Diagram.pin
  dsimp only
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun ℓ _ => ?_
  rw [sum_congr rfl fun l _ => key ℓ l, sum_ite_eq', if_pos (mem_univ _)]

/-- **ADL-PIN** (node name of the §12.2 convention, used by the assembly `sngenFinal` as
`N.massOn_eq_sum_pin`; type verbatim the frozen statement `CritFPTAS.SCGen.massOn_eq_sum_pin`). -/
theorem massOn_eq_sum_pin (D : Diagram ι Λ) (ℓ₀ : Λ) {T : Finset ι} {v : ι} (hv : v ∈ T) :
    D.massOn ℓ₀ T = ∑ ℓ, D.μ v ℓ * (D.pin v ℓ).massOn ℓ₀ T :=
  massOn_eq_sum_pin_proof D ℓ₀ hv

end CritFPTAS.SCGen.N
