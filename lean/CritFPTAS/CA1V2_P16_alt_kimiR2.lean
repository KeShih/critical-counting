import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P16_alt_kimiR2_Required
import CritFPTAS.CA1V2_P16_alt_kimiR2_Aggregates

/-!
# P16 (`altKimiR2`). Concrete R2 constants and the remaining interior bounds

This module records the exact constants supplied by the proved all-channel
bounds and the single Revision-4 tube inequality. It also constructs a second
class-1 envelope directly from `altNamed.Wone`.

The requested `altNamed.ProductBound` is not proved. The sibling modules show
why the singleton/product form is not the right multi-site estimate: a marked
word can have two centred times but only one terminal row and one envelope
factor. `altAgyR2.productBound_pair_obstruction` proves the abstract asymptotic
obstruction and `altAgyR2.concrete_two_site_marked_word` constructs the source
word. Neither result evaluates the signed D8 coefficient sum, so neither is a
concrete refutation of `altNamed.ProductBound`.

The supported replacement is `altAgyR2.PolymerJointR2Indep`. The required
components form an explicit polymer by `joint_le_reqPoly_cost`. Its two numerical
estimates, including the demand and `.z4` class-1 envelopes, are still inputs to
`out.kbd_proof` below.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altKimiR2
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words Predict
open P16 altNamed altAgy altAgyR2

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

/-- The exact all-channel ceiling, depending only on `(d, ε)`. -/
def C {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε) : ℝ := altAgyR2.C_chan hd ε h

/-- The exact `(W3)` span coefficient, depending only on `(d, ε)`. -/
def G {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) : ℕ := altAgyR2.G_R2 hd ε

/-- The non-stage per-degree reserve used in the Revision-4 tube cap. -/
def Γ : ℝ := 1

theorem C_pos {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε) : 0 < C hd ε h :=
  altAgyR2.C_chan_pos hd ε h

theorem C_one {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε) : 1 ≤ C hd ε h := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hle := altAgyR2.C_fore_z4_le_C_chan hd ε h
  change 6 * ((d : ℝ) - 1) ≤ C hd ε h at hle
  linarith

theorem G_eq_namedG {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) : G hd ε = altNamed.namedG hd ε := rfl

/-- The one named Revision-4 tube inequality required at these constants. -/
def TubeHyp : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε),
    altAgyR2.TubeDomR4 hd ε h (C hd ε h) Γ

/-- The remaining concrete required-component sums. -/
def RequiredHyp : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d), OK (plan hd Q ε h).K ε p x →
    (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
    (∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0) →
    ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu) →
    ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν →
    ∀ v ∈ InterpLog.tube (plan hd Q ε h).K.rv,
    ∃ r : Input hd Q ε h p x, ReqBounds hd Q ε h p x u z v r (C hd ε h) Γ (G hd ε)

section Envelope
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)

/-- The forecast envelope normalized to have square sum at most the B26 score. -/
def bWone (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x) (j : Fin x.t) : ℝ :=
  altNamed.Wone hd Q ε h p x w η j / Real.sqrt (D0.envelope hd ε h)

lemma bWone_nonneg (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x) (j : Fin x.t) :
    0 ≤ bWone hd Q ε h p x w η j :=
  div_nonneg (altNamed.Wone_nonneg hd Q ε h p x w η j) (Real.sqrt_nonneg _)

/-- `bWone` is a concrete `Paid1` envelope by the proved `(M3)` estimate. -/
theorem bWone_paid1 (ht : 1 ≤ x.t) (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x) :
    altNamed.Paid1 hd Q ε h p x w η a (bWone hd Q ε h p x w η) := by
  refine ⟨bWone_nonneg hd Q ε h p x w η, ?_⟩
  have he : 0 < D0.envelope hd ε h := D0.envelope_pos hd ε h
  have hsq (j : Fin x.t) : bWone hd Q ε h p x w η j ^ 2 =
      altNamed.Wone hd Q ε h p x w η j ^ 2 / D0.envelope hd ε h := by
    rw [bWone, div_pow, Real.sq_sqrt he.le]
  simp_rw [hsq]
  rw [← Finset.sum_div]
  exact (div_le_iff₀ he).mpr (by
    simpa [mul_comm] using altNamed.envelope_paid hd Q ε h p x ht w hw η a)

/-- Combine the existing `stat`, demand, and `.z4` class-1 envelopes. -/
theorem class1_combine (ht : 1 ≤ x.t) (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    {bDemand bZ4 : Fin x.t → ℝ}
    (hD : altNamed.Paid1 hd Q ε h p x w η a bDemand)
    (hZ : altNamed.Paid1 hd Q ε h p x w η a bZ4) :
    ∃ b : Fin x.t → ℝ, altNamed.Paid1 hd Q ε h p x w η a b ∧
      (∀ j, altAgyR2.bStat hd Q ε h p x w η j ≤ Real.sqrt 3 * b j) ∧
      (∀ j, bDemand j ≤ Real.sqrt 3 * b j) ∧
      (∀ j, bZ4 j ≤ Real.sqrt 3 * b j) :=
  altAgyR2.paid1_combine_three hd Q ε h p x w η a
    (altAgyR2.bStat_paid1 hd Q ε h p x ht w hw η a) hD hZ

end Envelope

/-- The tube cap with the `max` normalizations evaluated at `C` and `Γ = 1`. -/
theorem tubeCap_expanded {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε) :
    altAgyR2.tubeCapR4 hd ε h (C hd ε h) Γ =
      min (1 / (6 * altAgy.replayUnit d))
        (altAgyR2.tubeR2 hd ε h (C hd ε h) (G hd ε)) := by
  unfold altAgyR2.tubeCapR4
  rw [max_eq_right (C_one hd ε h), show max 1 Γ = 1 by norm_num [Γ]]
  congr 1; ring

/-- The exact expanded `D0.tube` inequality at the reported constants. -/
theorem tubeHyp_expanded (hT : TubeHyp) {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε) :
    D0.tube hd ε h ≤ min (1 / (6 * altAgy.replayUnit d))
      (altAgyR2.tubeR2 hd ε h (C hd ε h) (G hd ε)) :=
  (hT hd ε h).trans_eq (tubeCap_expanded hd ε h)

/-- Revision 4 implies the per-degree inequality at `Γ = 1`. -/
theorem degreeTube_of_tubeHyp (hT : TubeHyp) {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε) :
    altNamed.DegreeTube hd ε h Γ :=
  altAgyR2.degreeTube_of_tubeDomR4 hd ε h (hT hd ε h)

/-- Revision 4 implies the original named Schur constant inequality. -/
theorem namedConst_of_tubeHyp (hT : TubeHyp) {d m : ℕ} (hd : 2 ≤ d)
    (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) :
    altNamed.NamedConst hd Q ε h (C hd ε h) (G hd ε) :=
  altAgyR2.namedConst_of_tubeDomR4 hd ε h Q (C_pos hd ε h).le (hT hd ε h)

/-- Revision 4 also implies the unified `thetaR2` constant inequality. -/
theorem constR2_of_tubeHyp (hT : TubeHyp) {d m : ℕ} (hd : 2 ≤ d)
    (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) :
    altAgyR2.ConstR2 hd Q ε h (1 / 2) (C hd ε h) (G hd ε) :=
  altAgyR2.constR2_of_tubeDomR4 hd ε h Q (C_pos hd ε h).le (hT hd ε h)

/-- The old product route, retained only as an explicit conditional interface. -/
theorem productBound_of_joint {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m)
    (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d) (hx : OK (plan hd Q ε h).K ε p x)
    {r : Input hd Q ε h p x} {u : U3} {z v : ℂ}
    (hJ : altNamed.JointNamed hd Q ε h p x r u z v (C hd ε h) (G hd ε)) :
    altNamed.ProductBound hd Q ε h p x r u z v (C hd ε h) (G hd ε) :=
  altNamed.bound_of_joint hd Q ε h p x hx hJ

/-- The selected `out.kbd` field from the one tube inequality and the concrete
required-component estimates. -/
theorem out.kbd_proof (hT : TubeHyp) (hR : RequiredHyp) : P16.KbdGoal :=
  altAgyR2.kbdGoal_of_polymerR2_indep C (fun _ _ _ => Γ)
    (fun hd ε h => (C_pos hd ε h).le) (fun _ _ _ => by norm_num [Γ])
    (fun hd ε h => hT hd ε h) (fun hd Q ε h p x hx h1 h2 h3 u hu hu' z hz hz' v hv => by
      obtain ⟨r, hr⟩ := hR hd Q ε h p x hx h1 h2 h3 u hu hu' z hz hz' v hv
      exact ⟨r, polymerJointR2Indep_of_reqBounds hd Q ε h p x u z v r (C hd ε h) Γ (G hd ε) hr⟩)

end CritFPTAS.CA1V2J.P16.altKimiR2
end
