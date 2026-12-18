import CriticalCounting.Walks.Prop31.Glue.AOW
import CriticalCounting.Walks.Prop31.Sec8.ChordT

/-!
# Glue/ChordAO: L8's hypothesis `hAO` (chord rows) from L7's analytic observation

Lane L12 (glue). Paper (§8, "Comparing two recursions", tex 627–629):

> Conditions (eq:row)–(eq:car) hold with `B² = B_0² + J`, by the analytic observation with offsets
> `y_i − y_*, y'_i − y_*, J`.

L8's `chord_THyp`, `chord_transport`, `individual_bound`, `lemma81`, `lemma81_L` carry the hypothesis
`hAO : ∀ p, P.stop p = false → PertHyp w C_p γ (chordR hw Λ s P p)`. Its seminorm `chordD` is the sum
of the norms of all input errors (`chordErr`, both signs). Here `PertHyp` for a chord row is derived
from `pertHyp_of_ao_w` when the inputs of the analytic observation are chord inputs (`chordIn`:
`J_p`, `y_{pi}`, `y'_{pi}`) and the Taylor offsets are inputs minus real constants (`y − y_*`, …);
the domination of the offset errors by `chordD` (the hypothesis `hD` of `pertHyp_of_ao`) is then
proved, not assumed.

## Main statements
* `chordIn`, `chordErr_eq` (`chordErr (σ, x) = Λ.err σ (chordIn x)`), `errC_sub_const`.
* **`pertHyp_chordR`**: `PertHyp w (aoConst …) γ (chordR hw Λ s P p)` from: a similarity sign `s` of
  `Λ`; boxes and input closeness `OpLe w (Λ.err s (chordIn (inp l))) γ`, `γ ≤ r/4`; L7's analytic data
  (`TaylorData`, `κ_i` analytic on `U ⊇ polyRect r`, `|κ_i| ≤ M`, (H0), (H1)); `κ_i ∘ z = K^{ch}_i`;
  offsets `ξ_j ∘ z = z_{off j} − c_j`; `c_B |ξ_j ∘ z| ≤ B`, `c_B l ≤ B` with `B = Bch`.

## What remains (not glue)
The analytic data themselves — the holomorphic extension of the chord coefficient `(1−J²) b_i`
(B3 S8.3(g)) with its bound, (H0) at the centre `p(ζ)`, the derivative condition (H1) (S8.7(B)), and
`B² ≥ c(|X|² + l²)` — are §8-specific and are being formalized by lane L8 (`Sec8/Holo*.lean`).

## Deviations
None.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset ComplexConjugate

namespace CriticalCounting.Walks.Prop31.Glue

open Transport Sec8 FC

variable {ι : Type} [Fintype ι] [DecidableEq ι] {w : ι → ℝ} {d : ℕ}

/-- The inputs of a chord row: `none ↦ J_p`, `(i, false) ↦ y_{pi}`, `(i, true) ↦ y'_{pi}`. -/
def chordIn (P : CmpData d ι) (p : Word d) : Option (Fin d × Bool) → ι → ℝ
  | none => P.J p
  | some (i, false) => P.Y1 (p ++ [i])
  | some (i, true) => P.Y2 (p ++ [i])

lemma chordErr_eq (Λ : LiftSys ι w) (P : CmpData d ι) (p : Word d) (σ : Bool)
    (x : Option (Fin d × Bool)) : chordErr Λ P p (σ, x) = Λ.err σ (chordIn P p x) := by
  rcases x with _ | ⟨i, _ | _⟩ <;> rfl

/-- Constants do not change a lift error. -/
lemma errC_sub_const (Λ : LiftSys ι w) (s : Bool) (g : ι → ℂ) (c : ℂ) :
    errC Λ s (fun a => g a - c) = errC Λ s g := by
  have e : (fun a => g a - c) = g - fun _ => c := rfl
  rw [errC, errC, e, Λ.map_sub, Λ.map_const]
  refine LinearMap.ext fun u => funext fun a => ?_
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, mulL_apply]
  ring

/-- **`PertHyp` of a chord row from the analytic observation** (L8's `hAO` at the row `p`). -/
theorem pertHyp_chordR (hw : ∀ a, 0 < w a) {Λ : LiftSys ι w} {s : Bool}
    {Ψ : EuclideanSpace ℂ ι ≃L[ℂ] EuclideanSpace ℂ ι} (hΨ : IsSimLift Λ s Ψ)
    (P : CmpData d ι) (p : Word d) (hd : 0 < d) {N n : ℕ} (lo hi : Fin N → ℝ) {r γ : ℝ}
    (hr : 0 < r) (hγ0 : 0 ≤ γ) (hγ : γ ≤ r / 4) (hlh : ∀ l, lo l ≤ hi l)
    (inp : Fin N → Option (Fin d × Bool))
    (hz : ∀ l a, chordIn P p (inp l) a ∈ Set.Icc (lo l) (hi l))
    (hzw : ∀ l, OpLe w (Λ.err s (chordIn P p (inp l))) γ)
    (T : TaylorData lo hi r n) (off : Fin n → Fin N) (c : Fin n → ℝ)
    (hξ : ∀ j a, symOf (fun l => chordIn P p (inp l)) (T.ξ j) a =
      ((chordIn P p (inp (off j)) a - c j : ℝ) : ℂ))
    {U : Set (Fin N → ℂ)} (hU : IsOpen U) (hRU : polyRect lo hi r ⊆ U)
    (κ : Fin d → (Fin N → ℂ) → ℂ) (hκ : ∀ i, AnalyticOnNhd ℂ (κ i) U) {M : ℝ}
    (hM : ∀ i, ∀ ζ ∈ polyRect lo hi r, ‖κ i ζ‖ ≤ M) (κ0 : Fin d → ℂ)
    (h0 : ∀ i, ∀ ζ ∈ polyRect lo hi (r / 2), κ i (T.p ζ) = κ0 i)
    {V : ℝ} (hV0 : 0 ≤ V) (hV : ∀ j, l1n (T.v j) ≤ V) {C l : ℝ} (hC : 0 ≤ C) (hl : 0 ≤ l)
    (hH1 : ∀ j, ∀ ζ ∈ polyBdry lo hi (r / 2),
      ‖T.c (fun y => (d : ℂ)⁻¹ * ∑ i, κ i y) j ζ‖ ≤ C * l)
    (hK : ∀ i a, symOf (fun l => chordIn P p (inp l)) (κ i) a = (P.Kch p i a : ℂ))
    {cB : ℝ} (hcB : 0 < cB)
    (hB : ∀ a j, cB * ‖symOf (fun l => chordIn P p (inp l)) (T.ξ j) a‖ ≤ P.Bch p a)
    (hBl : ∀ a, cB * l ≤ P.Bch p a) :
    PertHyp w (aoConst n (K0 lo hi (r / 2)) (K1 lo hi (r / 2)) V M r C cB) γ
      (chordR (fun a => (hw a).le) Λ s P p) := by
  have hw0 : ∀ a, 0 ≤ w a := fun a => (hw a).le
  set z : Fin N → ι → ℝ := fun l => chordIn P p (inp l) with hzdef
  have hsym : ∀ j, symOf z (T.ξ j) = fun a => cx (z (off j)) a - (c j : ℂ) := by
    intro j; funext a; rw [hξ j a]; push_cast; rfl
  have hD : ∀ j u, nrm w (errC Λ s (symOf z (T.ξ j)) u) ≤ (chordR hw0 Λ s P p).D u ∧
      nrm w (errC Λ (!s) (star (symOf z (T.ξ j))) u) ≤ (chordR hw0 Λ s P p).D u := by
    intro j u
    have hstar : star (symOf z (T.ξ j)) = fun a => cx (z (off j)) a - (c j : ℂ) := by
      rw [hsym]; funext a; simp [cx]
    rw [hstar, hsym, errC_sub_const, errC_sub_const, ← err_eq_errC, ← err_eq_errC]
    have e1 : Λ.err s (z (off j)) = chordErr Λ P p (s, inp (off j)) := (chordErr_eq _ _ _ _ _).symm
    have e2 : Λ.err (!s) (z (off j)) = chordErr Λ P p (!s, inp (off j)) :=
      (chordErr_eq _ _ _ _ _).symm
    rw [e1, e2]
    exact ⟨nrm_le_sumSN hw0 (chordErr Λ P p) (mem_univ _) u,
      nrm_le_sumSN hw0 (chordErr Λ P p) (mem_univ _) u⟩
  exact pertHyp_of_ao_w hw hΨ hd lo hi hr hγ0 hγ hlh z hz hzw T hU hRU κ hκ hM κ0 h0 hV0 hV hC hl
    hH1 (chordR hw0 Λ s P p) hK (fun _ => rfl) (fun _ => rfl) hcB hB hBl hD

end CriticalCounting.Walks.Prop31.Glue
