import CriticalCounting.Walks.Prop31.Away.Return
import CriticalCounting.Walks.Prop31.Away.Terms

/-!
# Away/RetTerm: the bound of the two return terms (B4.3.6, assembly)

Lane L14 (paper §9.3 "The two return terms", blueprint B4.3.6, review R-B4b). Paper (§9.3):

> [...] Summing over `j` costs at most a constant times the two sums in (eq:hazard), one in each
> direction. The remaining mass after integration over launches is at most `(G s̄)(x) ≤ P`. For
> exceptional `ω` use the individual bound and at most `n` splits. Exceptional `ξ` in either
> direction have mass `e^{-cL⁴}` even after summing over starting points and lengths, up to
> polynomial factors in `n`. Floors and discarded paths are paid as in (eq:join).

## The weighted join (I7(b), cross-lane) as a hypothesis
`hJW`: for every word type `j`, word `χ`, ordinary departure `t`, continuation length `s` and live
continuation word `γ` (of the `p`-independent root `cst j χ t`), the `p`-sum of the return
integrand `Ret p j χ t s γ` (paper: `1[s<σ(p,γ)] (r_s(γ) + q_p(y_s)) ‖Z_s‖²`) is at most
`M Σ_{ω : x → y_s} d^{-|ω|} Fret(g_γ, ω) + E_b`. This is L9's `join_weighted` (B3 S8.30) applied
with `φ = Fret(g_γ, ·)`, which is legitimate because by `twohaz_free` (B4.3.5) and `Fret`'s
definition the `p`-dependent weight is dominated by `Fret(g_γ, p·π)` for every residual path `π`
(Rep-5: the `p`-dependent indicator is kept inside the weight); `E_b` collects the bad-prefix,
bad-word and `δ` errors of S8.30.

## Result
**`return_terms_le`**:
`Σ_p P(p) contSum(Ret p) ≤ M Σ_j Σ_χ ρ Σ_t (3(c₀+7)L⁴W G(x,a_t) + 12 n² e^{-c₀L⁴}) + E_b · contSum(1)`,
and with the pivot masses `Σ_j Σ_χ ρ Σ_t G(a_t, x) ≤ S` (`b(s̄) ≤ S`):
`≤ M (3(c₀+7)L⁴W S + 12 n² e^{-c₀L⁴} Σ_j Σ_χ ρ |T_t|) + E_b · contSum(1)` (**`return_terms_le_S`**).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalCounting.Walks.Prop31.Away

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Scale
  CriticalCounting.HardCore.Walk CriticalCounting.HardCore.Geometry CriticalCounting.Walks.Prop31.Geom

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d)

variable {m : ℕ} {ℓ : Fin m → ℕ} {ρw : ∀ j, Word d (ℓ j) → ℝ} {Tt : ∀ j, Word d (ℓ j) → Finset ℕ}
  {cst : ∀ j, Word d (ℓ j) → ℕ → HState V d} {N : ℕ} {Sst : Finset V} {Pr : Type*}
  {Pre : Finset Pr} {Pw : Pr → ℝ}

/-- The continuation state `g_γ = [y_s, …, y_0]` of a continuation word from the root `cst`. -/
def gOf (cst : ∀ j, Word d (ℓ j) → ℕ → HState V d) (qf : ∀ j, Word d (ℓ j) → ℕ → V)
    (j : Fin m) (χ : Word d (ℓ j)) (t s : ℕ) (γ : Word d s) : List V :=
  eOf P (cst j χ t).x (qf j χ t) (cst j χ t).inc s γ ++ [(cst j χ t).x]

/-- **The two return terms** (B4.3.6). -/
theorem return_terms_le (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (hinj : PortInj P)
    (hρ : ∀ j χ, 0 ≤ ρw j χ) (hPw : ∀ p ∈ Pre, 0 ≤ Pw p) (qf : ∀ j, Word d (ℓ j) → ℕ → V)
    (hroot : ∀ j χ t, t ∈ Tt j χ → (cst j χ t).S ⊆ Sst ∧ (cst j χ t).x ∈ (cst j χ t).S ∧
      P.nbr (cst j χ t).x (cst j χ t).inc = some (qf j χ t) ∧ qf j χ t ∉ (cst j χ t).S)
    (x : V) {W : ℕ} (hW : 1 ≤ W) {L c₀ M Eb : ℝ}
    (hL : 2 + Real.log ((Fintype.card V : ℝ) + 2) ≤ L) (hc₀ : 0 ≤ c₀) (hM : 0 ≤ M)
    (Ret : Pr → ∀ j, Word d (ℓ j) → ℕ → ∀ s, Word d s → ℝ)
    (hJW : ∀ j χ t, t ∈ Tt j χ → ∀ s (γ : Word d s),
      ∑ p ∈ Pre, Pw p * Ret p j χ t s γ ≤
        M * ∑ ω ∈ Wd (Geom.onSet G Sst) x (endV P (cst j χ t) s γ),
          ((d : ℝ) ^ (ω.length - 1))⁻¹ * Fret (Geom.onSet G Sst) d W (gOf P cst qf j χ t s γ) ω +
        Eb) :
    ∑ p ∈ Pre, Pw p * contSum P ρw Tt cst N (Ret p) ≤
      M * ∑ j, ∑ χ : Word d (ℓ j), ρw j χ * ∑ t ∈ Tt j χ,
        (3 * ((c₀ + 7) * L ^ 4 * W) * green (Geom.onSet G Sst) d x (cst j χ t).x +
          12 * (Fintype.card V : ℝ) ^ 2 * Real.exp (-(c₀ * L ^ 4))) +
      Eb * contSum P ρw Tt cst N (fun _ _ _ _ _ => 1) := by
  set H := Geom.onSet G Sst
  have hdegH := Geom.onSet_degree (G := G) hdeg Sst
  rw [contSum_sum]
  refine (contSum_mono P hρ (Y := fun j χ t s γ => M * ∑ ω ∈ Wd H x (endV P (cst j χ t) s γ),
      ((d : ℝ) ^ (ω.length - 1))⁻¹ * Fret H d W (gOf P cst qf j χ t s γ) ω + Eb * 1)
    (fun j χ t ht s γ => by rw [mul_one]; exact hJW j χ t ht s γ)).trans ?_
  have hsplit : contSum P ρw Tt cst N (fun j χ t s γ => M * ∑ ω ∈ Wd H x (endV P (cst j χ t) s γ),
      ((d : ℝ) ^ (ω.length - 1))⁻¹ * Fret H d W (gOf P cst qf j χ t s γ) ω + Eb * 1) =
      M * contSum P ρw Tt cst N (fun j χ t s γ => ∑ ω ∈ Wd H x (endV P (cst j χ t) s γ),
        ((d : ℝ) ^ (ω.length - 1))⁻¹ * Fret H d W (gOf P cst qf j χ t s γ) ω) +
      Eb * contSum P ρw Tt cst N (fun _ _ _ _ _ => 1) := by
    rw [← contSum_mul, ← contSum_mul]
    unfold contSum
    simp only [mul_add, sum_add_distrib]
  rw [hsplit]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ hM) le_rfl
  unfold contSum
  refine sum_le_sum fun j _ => sum_le_sum fun χ _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun t ht => ?_) (hρ j χ)
  obtain ⟨hRS, ha, hq, hqR⟩ := hroot j χ t ht
  have h1 := joined_le P hd hdeg hinj hRS ha hq hqR x N W
  have h2 := hazard_paths_le (H := H) hd hdegH x (cst j χ t).x hW hL hc₀
  exact h1.trans h2

/-- **The two return terms with the pivot masses** (`b(s̄) ≤ S`). -/
theorem return_terms_le_S (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (hinj : PortInj P)
    (hρ : ∀ j χ, 0 ≤ ρw j χ) (hPw : ∀ p ∈ Pre, 0 ≤ Pw p) (qf : ∀ j, Word d (ℓ j) → ℕ → V)
    (hroot : ∀ j χ t, t ∈ Tt j χ → (cst j χ t).S ⊆ Sst ∧ (cst j χ t).x ∈ (cst j χ t).S ∧
      P.nbr (cst j χ t).x (cst j χ t).inc = some (qf j χ t) ∧ qf j χ t ∉ (cst j χ t).S)
    (x : V) {W : ℕ} (hW : 1 ≤ W) {L c₀ M Eb S : ℝ}
    (hL : 2 + Real.log ((Fintype.card V : ℝ) + 2) ≤ L) (hc₀ : 0 ≤ c₀) (hM : 0 ≤ M)
    (hpivS : ∀ y, ∑ j, ∑ χ : Word d (ℓ j), ρw j χ * ∑ t ∈ Tt j χ,
      green (Geom.onSet G Sst) d (cst j χ t).x y ≤ S)
    (Ret : Pr → ∀ j, Word d (ℓ j) → ℕ → ∀ s, Word d s → ℝ)
    (hJW : ∀ j χ t, t ∈ Tt j χ → ∀ s (γ : Word d s),
      ∑ p ∈ Pre, Pw p * Ret p j χ t s γ ≤
        M * ∑ ω ∈ Wd (Geom.onSet G Sst) x (endV P (cst j χ t) s γ),
          ((d : ℝ) ^ (ω.length - 1))⁻¹ * Fret (Geom.onSet G Sst) d W (gOf P cst qf j χ t s γ) ω +
        Eb) :
    ∑ p ∈ Pre, Pw p * contSum P ρw Tt cst N (Ret p) ≤
      M * (3 * ((c₀ + 7) * L ^ 4 * W) * S + 12 * (Fintype.card V : ℝ) ^ 2 *
        Real.exp (-(c₀ * L ^ 4)) * ∑ j, ∑ χ : Word d (ℓ j), ρw j χ * (Tt j χ).card) +
      Eb * contSum P ρw Tt cst N (fun _ _ _ _ _ => 1) := by
  refine (return_terms_le P hd hdeg hinj hρ hPw qf hroot x hW hL hc₀ hM Ret hJW).trans ?_
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ hM) le_rfl
  set c3 := 3 * ((c₀ + 7) * L ^ 4 * W)
  set c12 := 12 * (Fintype.card V : ℝ) ^ 2 * Real.exp (-(c₀ * L ^ 4))
  have e : ∑ j, ∑ χ : Word d (ℓ j), ρw j χ * ∑ t ∈ Tt j χ,
      (c3 * green (Geom.onSet G Sst) d x (cst j χ t).x + c12) =
      c3 * (∑ j, ∑ χ : Word d (ℓ j), ρw j χ * ∑ t ∈ Tt j χ,
        green (Geom.onSet G Sst) d (cst j χ t).x x) +
      c12 * ∑ j, ∑ χ : Word d (ℓ j), ρw j χ * (Tt j χ).card := by
    simp only [sum_add_distrib, mul_add, mul_sum, sum_const, nsmul_eq_mul]
    congr 1
    · refine sum_congr rfl fun j _ => sum_congr rfl fun χ _ => sum_congr rfl fun t _ => ?_
      rw [HardCore.Geometry.green_symm]; ring
    · exact sum_congr rfl fun j _ => sum_congr rfl fun χ _ => by ring
  rw [e]
  have hc3 : 0 ≤ c3 := by
    have : (0 : ℝ) ≤ W := by positivity
    have : 0 ≤ L ^ 4 := by positivity
    positivity
  have := mul_le_mul_of_nonneg_left (hpivS x) hc3
  linarith

end CriticalCounting.Walks.Prop31.Away
