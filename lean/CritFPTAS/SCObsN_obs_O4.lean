import CritFPTAS.SCObsDefsPlan
import CritFPTAS.SCObsBasic

/-!
# SC-OBS (obligation `scobs`): node `obs_O4` (node file, sorry-free)

Round-1 parallel proving plan (report `formalization/reports/SCOBS-design.md` §11, §12.obs_O4).
Frozen statement: `SCObsNodes.lean:211` (`CritFPTAS.SCObs.obs_O4`). May assume (report §11.3,
superseding the frozen docstring's "May assume: none"): `o4_first`, `o4_schur`, `o4_sq`, `o4_q`,
entering as the explicit hypotheses `H_o4_first : O4FirstStmt`, `H_o4_schur : O4SchurStmt`,
`H_o4_sq : O4SqStmt`, `H_o4_q : O4QStmt` (propositions of the sorry-free `SCObsDefsPlan.lean`).

Proof (combination only, the planner's hint): take `(h₀¹, C¹)` from `o4_first`, `(h₀², b₀²)` from
`o4_sq`, `(h₀³, b₀³)` from `o4_q`; set `b = max b₀² b₀³ + 1` (so `2 < b`, `b₀² < b`, `b₀³ < b`),
get `C²` from `o4_sq` and `(c, C₂)` from `o4_q` at this `b`. Export `h₀ = min h₀¹ (min h₀² h₀³)`
and `C₁ = max C¹ C²`. The tilt box is monotone in `h₀` because `w ≥ 0`. Bound (ii) of
`O4Bounds` is `o4_schur` at the activities `actObs lam D t h` (nonnegative) fed with the all-`z`
row bound of `o4_first`; bound (i) is that row bound restricted to `z ∈ D`; (iii) is `o4_sq` with
`C² ≤ C₁` and `J ≥ 0` (`Jobs_nonneg`, `SCObsBasic`); (iv) is `o4_q`.

Main theorem `CritFPTAS.SCObs.N.obs_O4` (§11.2 convention); `N.obs_O4_proof` is the same theorem
under the name requested by the prover task. Both have the type
`O4FirstStmt → O4SchurStmt → O4SqStmt → O4QStmt → <frozen statement of obs_O4, verbatim>`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCObs.N

open Finset SimpleGraph Walks SCGreen SCClock

/-- The tilt box is monotone in its radius (`w ≥ 0`). -/
theorem obs_O4_inBox_mono {V : Type} {h₀ h₀' : ℝ} {w h : V → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hle : h₀ ≤ h₀') (hb : inBox h₀ w h) : inBox h₀' w h :=
  fun i => (hb i).trans (mul_le_mul_of_nonneg_right hle (hw i))

/-- The tilted activities are nonnegative. -/
theorem obs_O4_actObs_nonneg {V : Type} [DecidableEq V] {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v)
    (D : Finset V) (t : ℝ) (h : V → ℝ) (v : V) : 0 ≤ actObs lam D t h v :=
  mul_nonneg (hlam v) (Real.exp_pos _).le

/-- **(O4)** (observations.md §2), the four bounds at every available set, time and tilt, with one
fixed `b > 2`: "Run independent rate-one exponential clocks only at occupied sites in `D` … On the
available graph, after deleting the announcing sites and their neighbors, the activities are
multiplied by `exp(−t1_D)`. We may additionally multiply by `e^{h_i}` with `|h_i| ≤ h_0 w_i` …
We claim `sup_z Σ_i w_i|u_i^z(t,h)| + ‖diag(√w)C_{t,h}diag(√w)‖_op ≤ C`, `|u_i^z(t,h)|² ≤ CJ_i`
(`z∈D`), `Σ_{z∈D} p_z(t,h)|u_i^z(t,h)|² ≤ q_i(t)` … The bounds will hold for an appropriate fixed
`b>2` in §1." Node-file form: the frozen statement from the four sub-nodes it may assume. -/
theorem obs_O4 (H_o4_first : O4FirstStmt) (H_o4_schur : O4SchurStmt) (H_o4_sq : O4SqStmt) (H_o4_q : O4QStmt) {d : ℕ} (hd : 2 ≤ d) (C₀ : ℝ) :
    ∃ h₀ b C₁ c C₂ : ℝ, 0 < h₀ ∧ 2 < b ∧ 0 ≤ C₁ ∧ 0 < c ∧ 0 ≤ C₂ ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj],
        (∀ v, H.degree v ≤ d + 1) → ∀ (lam : V → ℝ), (∀ v, 0 ≤ lam v ∧ lam v ≤ lamc d) →
        ∀ (D : Finset V) (w : V → ℝ), (∀ i, 0 ≤ w i) →
        (∀ x, ∑ y, greenFn H d x y * w y ≤ C₀) →
          O4Bounds H lam D w h₀ C₁ (Jobs H d D b) (qObs H d D b C₂ c) := by
  -- constants (P16: all chosen from `d, C₀` before the graph)
  obtain ⟨h₀a, Ca, hh₀a, hCa, hfirst⟩ := H_o4_first hd C₀
  obtain ⟨h₀b, b₀b, hh₀b, hb₀b, hsq⟩ := H_o4_sq hd C₀
  obtain ⟨h₀c, b₀c, hh₀c, hb₀c, hq⟩ := H_o4_q hd C₀
  have hbb : b₀b < max b₀b b₀c + 1 := by
    have := le_max_left b₀b b₀c; linarith
  have hbc : b₀c < max b₀b b₀c + 1 := by
    have := le_max_right b₀b b₀c; linarith
  obtain ⟨Cb, hCb, hsqb⟩ := hsq (max b₀b b₀c + 1) hbb
  obtain ⟨c, C₂, hc, hC₂, hqb⟩ := hq (max b₀b b₀c + 1) hbc
  refine ⟨min h₀a (min h₀b h₀c), max b₀b b₀c + 1, max Ca Cb, c, C₂,
    lt_min hh₀a (lt_min hh₀b hh₀c), by linarith, le_trans hCa (le_max_left _ _), hc, hC₂, ?_⟩
  intro V _ _ H _ hdeg lam hlam D w hw hG T t h ht hbox
  have hboxa : inBox h₀a w h := obs_O4_inBox_mono hw (min_le_left _ _) hbox
  have hboxb : inBox h₀b w h :=
    obs_O4_inBox_mono hw ((min_le_right _ _).trans (min_le_left _ _)) hbox
  have hboxc : inBox h₀c w h :=
    obs_O4_inBox_mono hw ((min_le_right _ _).trans (min_le_right _ _)) hbox
  have hact : ∀ v, 0 ≤ actObs lam D t h v :=
    obs_O4_actObs_nonneg (fun v => (hlam v).1) D t h
  -- the row bound of `o4_first`, for every `z`, with the exported constant
  have hrow : ∀ z, ∑ i, w i * |inflObs H (actObs lam D t h) T z i| ≤ max Ca Cb := fun z =>
    (hfirst H hdeg lam hlam D w hw hG T t h ht hboxa z).trans (le_max_left _ _)
  refine ⟨fun z _ => hrow z, ?_, ?_, ?_⟩
  · -- (ii): symmetry and the Schur test
    exact H_o4_schur H (actObs lam D t h) T w (max Ca Cb) hact hw hrow
  · -- (iii)
    intro z hz i
    exact (hsqb H hdeg lam hlam D w hw hG T t h ht hboxb z hz i).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Jobs_nonneg H d D _ i))
  · -- (iv)
    exact hqb H hdeg lam hlam D w hw hG T t h ht hboxc

/-- The node theorem under the name requested by the prover task (same type as `N.obs_O4`). -/
theorem obs_O4_proof (H_o4_first : O4FirstStmt) (H_o4_schur : O4SchurStmt) (H_o4_sq : O4SqStmt) (H_o4_q : O4QStmt) {d : ℕ} (hd : 2 ≤ d) (C₀ : ℝ) :
    ∃ h₀ b C₁ c C₂ : ℝ, 0 < h₀ ∧ 2 < b ∧ 0 ≤ C₁ ∧ 0 < c ∧ 0 ≤ C₂ ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj],
        (∀ v, H.degree v ≤ d + 1) → ∀ (lam : V → ℝ), (∀ v, 0 ≤ lam v ∧ lam v ≤ lamc d) →
        ∀ (D : Finset V) (w : V → ℝ), (∀ i, 0 ≤ w i) →
        (∀ x, ∑ y, greenFn H d x y * w y ≤ C₀) →
          O4Bounds H lam D w h₀ C₁ (Jobs H d D b) (qObs H d D b C₂ c) :=
  obs_O4 H_o4_first H_o4_schur H_o4_sq H_o4_q hd C₀

end CritFPTAS.SCObs.N
