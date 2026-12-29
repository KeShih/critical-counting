import CritFPTAS.ConcreteCDefs

/-!
# ConcreteC node `stopRootsOK_stoppedFn` (proof, sorry-free)

`SCShortDefs.lean:156` (`stopSet ⊆ regRootsT0`), `:825` (`StopRootsOK`); `shortening.md:13`.
-/

namespace CritFPTAS.ConcreteC.N

variable {n : ℕ}

/-- Proof of the node `stopRootsOK_stoppedFn`. -/
theorem stopRootsOK_stoppedFn_proof (L b : ℕ) (T0 : Probe2Layout.PTree n)
    (W θ : SC.Proj.Pos n → ℝ) :
    SCShort.StopRootsOK L b T0 (SCShort.stoppedFn L b T0 W θ) := by
  classical
  intro r hr
  unfold SCShort.stoppedFn at hr
  have hmem : r ∈ SCShort.stopSet L b T0 W θ := of_decide_eq_true hr
  unfold SCShort.stopSet at hmem
  have hreg := (Finset.mem_filter.mp hmem).1
  unfold SCShort.regRootsT0 at hreg
  rw [List.mem_toFinset, List.mem_map] at hreg
  obtain ⟨x, hx, hxr⟩ := hreg
  rw [List.mem_filter] at hx
  obtain ⟨hx1, hx2⟩ := hx
  have hk : x.2 = Probe2Layout.PieceKind.regular := by simpa using hx2
  have : x = (r, Probe2Layout.PieceKind.regular) := by
    rw [← hxr, ← hk]
  rw [← this]
  exact hx1

end CritFPTAS.ConcreteC.N
