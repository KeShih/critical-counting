import CritFPTAS.ConcreteCDefs

/-!
# ConcreteC node `const_facts` (proof, sorry-free)

`SCPhiPlace.lean:87` (`PhiConst.Ok`: `4B_buf + 4 < g`, `1 ≤ D_c`, `B + D_c ≤ B_buf`), R04 §2.3.
-/

namespace CritFPTAS.ConcreteC.N

open CritFPTAS.SC.Phi

/-- Proof of the node `const_facts`. -/
theorem const_facts_proof (K : PhiConst2) (hK : K.Ok) :
    1 ≤ K.Dc ∧ K.Dc + 1 ≤ G0c K ∧ K.Dc + 2 ≤ βc K := by
  obtain ⟨h6, hgb, hdc, hbd, -⟩ := hK.v1
  have h6' : 6 ≤ K.g := h6
  have hgb' : 4 * K.Bbuf + 4 < K.g := hgb
  have hdc' : 1 ≤ K.Dc := hdc
  have hbd' : K.Blast + K.Dc ≤ K.Bbuf := hbd
  refine ⟨hdc', ?_, ?_⟩
  · unfold G0c; omega
  · unfold βc PhiConst.beta
    show K.Dc + 2 ≤ 4 * K.Bbuf + 3 - K.Blast
    omega

end CritFPTAS.ConcreteC.N
