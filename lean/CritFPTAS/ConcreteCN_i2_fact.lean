import CritFPTAS.ConcreteCDefs

/-!
# ConcreteC node `i2_fact` (proof, sorry-free)

R04 §5.2 ("`n(A) ≤ λ + B + 1 ≤ g − (4B_buf + 3 − B)`"); `d6phiDefs.lean:499` (`i2_buffer`);
`ProbeG9Core.lean:96` (`ParamOK`: `0 < δ`, `2δ ≤ ω`, so `0 ≤ ω`).
-/

namespace CritFPTAS.ConcreteC.N

open CritFPTAS.SC.Phi

variable {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}

/-- Proof of the node `i2_fact`. -/
theorem i2_fact_proof (K : PhiConst2) (hK : K.Ok) (P : DirectedProblem V d) (w : Word d t)
    (R : Finset (IRec2 d)) (hD : DecorX K (fgeom P w R)) :
    let X := fgeom P w R
    ∀ r A, A ∈ X.succSlot r → X.nrun r A ≤ X.stop r - X.pos r - βc K := by
  intro X r A hA
  obtain ⟨hl1, hn⟩ := hD.succ_k4 r A hA
  set gap := X.stop r - X.pos r with hgap
  set lam := Probe2Layout.lamK K.omegaK4 gap K.Bbuf with hlamdef
  have hpar := hK.param
  have hω : 0 ≤ K.omegaK4 := by linarith [hpar.pos, hpar.two_le]
  have hg0 : (0 : ℝ) ≤ gap := Nat.cast_nonneg gap
  have hlam_le : lam ≤ (gap : ℝ) - 4 * K.Bbuf - 4 := by
    rw [hlamdef]
    unfold Probe2Layout.lamK
    nlinarith [mul_nonneg hω hg0]
  have hfl : ((⌊lam⌋₊ : ℕ) : ℝ) ≤ lam := Nat.floor_le (by linarith)
  have hnat : ⌊lam⌋₊ + 4 * K.Bbuf + 4 ≤ gap := by
    have h : ((⌊lam⌋₊ + 4 * K.Bbuf + 4 : ℕ) : ℝ) ≤ gap := by
      push_cast
      linarith
    exact_mod_cast h
  have hb := SC.Phi.i2_buffer K.toV1 hK.v1 ⌊lam⌋₊ (X.nrun r A) gap hnat hn
  unfold βc
  omega

end CritFPTAS.ConcreteC.N
