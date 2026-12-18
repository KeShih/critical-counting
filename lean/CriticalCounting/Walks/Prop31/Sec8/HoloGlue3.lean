import CriticalCounting.Walks.Prop31.Sec8.HoloGlue2
import CriticalCounting.Walks.Prop31.Sec8.HoloSecond

/-!
# Sec8/HoloGlue3: the analytic observation with separately perturbed inputs

Lane L8 (analytic inputs of §8). Paper (§8, tex 678):

> For the second, write the denominator as `K_i(v + w)`, with `w` centered, initially zero and
> replaced by (eq:offset) in the lifted formula. All input operators of one sign commute.

and §7: "Replace the inputs by commuting operators differing by at most `γ ≤ r/4` in norm".
L7's `LiftSetting` (`FC/AO.lean`) has *separate* original inputs `z_l` (real, in boxes) and lifted
symbols `w_l` with `‖lift w_l − diag z_l‖ ≤ γ`; L12's `pertHyp_of_ao_w` only uses `w_l = z_l`.
Here:

* **`pertHyp_of_ao_gen`**: L7 S7.4 ⇒ L8 `PertHyp` for real original inputs `z_l` and real lifted
  symbols `zw_l` (closeness `OpLe w (Λ.Lr s (zw l) − dgL (z l)) γ`), rows with
  `A_i = Λ.L s (κ_i ∘ zw) − (κ_i ∘ z)`, `A_i^* = Λ.L (¬s) (κ_i ∘ zw)^* − (κ_i ∘ z)^*`, and `D`
  dominating the offset errors `Λ.L s (ξ_j ∘ zw) − (ξ_j ∘ z)` (both signs);
* `W2_ofReal_gen`, `Q2_ofReal_gen`: the second-factor ratio at real points with arbitrary real
  `ω`: `Q2 = (1−J²) b_i / Kf(π b + π ω)` (when the radicand is `≥ 0`).

## Deviations

None (this is the form B2 S7.2 states; review R-B3 m4).
-/

noncomputable section

namespace CriticalCounting.Walks.Prop31.Sec8.Holo

open Complex Set CriticalCounting CriticalCounting.AngularLoss CriticalCounting.Walks.Prop31.FC
open CriticalCounting.AngularLoss.Chord CriticalCounting.Walks.Prop31.Glue Transport

variable {ι : Type} [Fintype ι] [DecidableEq ι] {w : ι → ℝ}

local notation "E" => EuclideanSpace ℂ ι

/-- **The analytic observation with separately given lifted symbols ⇒ `PertHyp`.** -/
theorem pertHyp_of_ao_gen (hw : ∀ a, 0 < w a) {Λ : LiftSys ι w} {s : Bool} {Ψ : E ≃L[ℂ] E}
    (hΨ : IsSimLift Λ s Ψ) {N n d : ℕ} (hd : 0 < d) (lo hi : Fin N → ℝ) {r γ : ℝ} (hr : 0 < r)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ r / 4) (hlh : ∀ l, lo l ≤ hi l) (z zw : Fin N → ι → ℝ)
    (hz : ∀ l a, z l a ∈ Set.Icc (lo l) (hi l))
    (hzw : ∀ l, OpLe w (Λ.Lr s (zw l) - dgL (z l)) γ)
    (T : TaylorData lo hi r n) {U : Set (Fin N → ℂ)} (hU : IsOpen U)
    (hRU : polyRect lo hi r ⊆ U) (κ : Fin d → (Fin N → ℂ) → ℂ)
    (hκ : ∀ i, AnalyticOnNhd ℂ (κ i) U) {M : ℝ}
    (hM : ∀ i, ∀ ζ ∈ polyRect lo hi r, ‖κ i ζ‖ ≤ M) (κ0 : Fin d → ℂ)
    (h0 : ∀ i, ∀ ζ ∈ polyRect lo hi (r / 2), κ i (T.p ζ) = κ0 i)
    {V : ℝ} (hV0 : 0 ≤ V) (hV : ∀ j, l1n (T.v j) ≤ V) {C l : ℝ} (hC : 0 ≤ C) (hl : 0 ≤ l)
    (hH1 : ∀ j, ∀ ζ ∈ polyBdry lo hi (r / 2),
      ‖T.c (fun y => (d : ℂ)⁻¹ * ∑ i, κ i y) j ζ‖ ≤ C * l)
    (R : Row d ι)
    (hA : ∀ i, R.A i = Λ.L s (symOf zw (κ i)) - mulL (symOf z (κ i)))
    (hAs : ∀ i, R.As i = Λ.L (!s) (star (symOf zw (κ i))) - mulL (star (symOf z (κ i))))
    {cB : ℝ} (hcB : 0 < cB) (hB : ∀ a j, cB * ‖symOf z (T.ξ j) a‖ ≤ R.B a)
    (hBl : ∀ a, cB * l ≤ R.B a)
    (hD : ∀ j u, nrm w ((Λ.L s (symOf zw (T.ξ j)) - mulL (symOf z (T.ξ j))) u) ≤ R.D u ∧
      nrm w ((Λ.L (!s) (star (symOf zw (T.ξ j))) - mulL (star (symOf z (T.ξ j)))) u) ≤
        R.D u) :
    PertHyp w (aoConst n (FC.K0 lo hi (r / 2)) (FC.K1 lo hi (r / 2)) V M r C cB) γ R := by
  have key : ∀ l, pullOp w (liftCLM Ψ (cx (zw l)) - diagCLM (cx (z l))) =
      Λ.Lr s (zw l) - dgL (z l) := by
    intro l; rw [pullOp_sub, ← hΨ, pullOp_diagCLM_cx hw]; rfl
  let S : LiftSetting ι N :=
    { Ψ := Ψ, lo := lo, hi := hi, ρ := r / 2, γ := γ, z := z, w := fun l a => (zw l a : ℂ)
      hρ := by positivity, hγ0 := hγ0, hγ := by linarith, hlh := hlh, hz := hz
      hzw := fun l => (opLe_pullOp_iff hw hγ0).1 (by have h := hzw l; rw [← key l] at h; exact h) }
  have hL : ∀ f, pullOp w (S.lift f - S.diag f) = Λ.L s (symOf zw f) - mulL (symOf z f) := by
    intro f
    have e1 : S.lift f = liftCLM Ψ (symOf zw f) := rfl
    have e2 : S.diag f = diagCLM (symOf z f) := rfl
    rw [e1, e2, pullOp_sub, ← hΨ, pullOp_diagCLM hw]
  have hLa : ∀ f, pullOp w (ContinuousLinearMap.adjoint (S.lift f - S.diag f)) =
      Λ.L (!s) (star (symOf zw f)) - mulL (star (symOf z f)) := by
    intro f
    have e1 : S.lift f = liftCLM Ψ (symOf zw f) := rfl
    have e2 : S.diag f = diagCLM (symOf z f) := rfl
    rw [e1, e2, map_sub, adjoint_liftCLM, FC.adjoint_diagCLM, pullOp_sub,
      ← isSimLift_not hw hΨ, pullOp_diagCLM hw]
    rfl
  set D : E → ℝ := fun x => R.D (ofW w x) with hDdef
  have hD0 : ∀ x, 0 ≤ D x := fun x => apply_nonneg _ _
  have hDE : ∀ j x, ‖(S.lift (T.ξ j) - S.diag (T.ξ j)) x‖ ≤ D x ∧
      ‖ContinuousLinearMap.adjoint (S.lift (T.ξ j) - S.diag (T.ξ j)) x‖ ≤ D x := by
    intro j x
    have h1 := hD j (ofW w x)
    rw [← hL, ← hLa, nrm_pullOp hw, nrm_pullOp hw, toW_ofW hw] at h1
    exact h1
  obtain ⟨ao1, ao2⟩ := analytic_observation S rfl hd T hU hRU κ hκ hM κ0 h0 hV0 hV hC hl hH1
    R.B hcB hB hBl D hD0 hDE
  have hAi : ∀ i, R.A i = pullOp w (S.lift (κ i) - S.diag (κ i)) := fun i => by rw [hA, hL]
  have hAsi : ∀ i, R.As i =
      pullOp w (ContinuousLinearMap.adjoint (S.lift (κ i) - S.diag (κ i))) := fun i => by
    rw [hAs, hLa]
  have hDu : ∀ u, D (toW w u) = R.D u := fun u => by rw [hDdef]; simp only [ofW_toW hw]
  have hBu : ∀ u, ‖diagCLM (fun a => (R.B a : ℂ)) (toW w u)‖ = nrm w (dg R.B u) :=
    fun u => (nrm_dg_eq hw R.B u).symm
  refine ⟨fun i u => ?_, fun z' u => ?_⟩
  · have h := ao1 i (toW w u)
    rw [hDu, hBu, ← nrm_pullOp hw, ← nrm_pullOp hw, ← hAi, ← hAsi] at h
    exact h
  · have h := ao2 (toW w u) (toW w z')
    rw [hDu, hDu, hBu, hBu, ← ip_pullOp_right hw] at h
    have hbar : R.Abar u = pullOp w ((d : ℂ)⁻¹ • ∑ i, (S.lift (κ i) - S.diag (κ i))) u := by
      rw [Row.Abar, ← vavg_pullOp]
      congr 1; funext i; rw [hAi]
    rw [hbar]
    exact h

/-! ### The second-factor ratio at real points with arbitrary real `ω` -/

variable {d : ℕ}

/-- The `ω` components of a real input vector. -/
def ωR (x : Fin (2 * d + 1 + d) → ℝ) : Fin d → ℝ := fun k => x (Fin.natAdd (2 * d + 1) k)

lemma ofRealV_add {N : ℕ} (a b : Fin N → ℝ) : ofRealV (a + b) = ofRealV a + ofRealV b := by
  funext l; simp [ofRealV]

lemma W2_ofReal_gen (x : Fin (2 * d + 1 + d) → ℝ) :
    W2 d (ofRealV x) =
      ofRealV (Sec8.center (RealPair.secant (yR x) (y'R x)) + Sec8.center (ωR x)) := by
  have e1 : Pc (ofRealV x) = ofRealV (fun l => x (Fin.castAdd d l)) := rfl
  have e2 : ωOf (ofRealV x) = ofRealV (ωR x) := rfl
  rw [W2, e1, e2, bvec_ofReal, centerC_ofReal, centerC_ofReal, ofRealV_add]
  rfl

theorem Q2_ofReal_gen {x : Fin (2 * d + 1 + d) → ℝ}
    (hrad : 0 ≤ rad d (Sec8.center (RealPair.secant (yR x) (y'R x)) + Sec8.center (ωR x)))
    (i : Fin d) :
    Q2 d i (ofRealV x) = (((1 - JR x ^ 2) * RealPair.secant (yR x) (y'R x) i /
      Kf d (Sec8.center (RealPair.secant (yR x) (y'R x)) + Sec8.center (ωR x)) i : ℝ) : ℂ) := by
  have e1 : Pc (ofRealV x) = ofRealV (fun l => x (Fin.castAdd d l)) := rfl
  rw [Q2, W2_ofReal_gen, e1, kch_ofReal, KC_ofReal hrad]
  push_cast; rfl

/-- A centred real vector is its own centring. -/
lemma center_of_mean_zero {v : Fin d → ℝ} (h : slotAvg v = 0) : Sec8.center v = v := by
  funext i; simp [Sec8.center, h]

end CriticalCounting.Walks.Prop31.Sec8.Holo
