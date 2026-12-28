import CritFPTAS.d6phi4Defs

/-!
# Node proof `sentinel_t0` (d6phi4; frozen statement in `d6phi4Nodes`)

Proves the frozen node verbatim as `CritFPTAS.SC.Phi.N4.sentinel_t0`; imports the sorry-free
`d6phi4Defs` only.  Under `Z3Gen` the v4 piece set at `t = 0` is `{W₀}` (the sentinel satisfies
`SuppOK4` at `0`), the name set is empty (walls are not implicit), and both placements `(∅, ∅)` and
`({W₀}, ∅)` are v4-valid against `Π = {0}` (`pvalidR4_empty`, `pvalidR4_wallRun`).
-/

namespace CritFPTAS.SC.Phi.N4

open Finset

/-- **Node SENTINEL-t0** (frozen statement, verbatim; **proved**). -/
theorem sentinel_t0 (K : PhiConst2) (hg : 1 ≤ K.g) {d : ℕ} (hd : 0 < d) {Pth : Type}
    (In : PhiIn4 d Pth) (Gn : UnivGen d) (hU : In.toIn2.U = univ4 K Gn 0) (hZ : Z3Gen K Gn hd)
    (p : Pth) (hPi : In.perm p = {0}) (η : In.toIn2.Hid) (a : In.toIn2.A20H K) (v : ℂ)
    (hf : In.toIn2.filt p η (sentW0 hd) (sentW0 hd)) :
    In.phiPoly K 0 p η a v = 1 + In.toIn2.wFun K p (sentW0 hd) η a v := by
  classical
  have hS : SuppOK4 K 0 (sentW0 hd) := (wf4_wallRun hg).2.2.2.2.2.2.2.1
  have hP : In.pieceSet4 K 0 = {sentW0 hd} := by
    unfold PhiIn4.pieceSet4
    rw [hU]
    unfold Z3Gen at hZ
    rw [hZ]
    ext I
    simp only [mem_filter, mem_singleton]
    constructor
    · exact fun h => h.1
    · intro h; subst h; exact ⟨rfl, hS⟩
  have hN : In.nameSet4 K 0 = ∅ := by
    unfold PhiIn4.nameSet4
    rw [hP]
    ext I
    simp only [mem_filter, mem_singleton, Finset.notMem_empty, iff_false, not_and]
    intro h
    subst h
    unfold sentW0
    rw [wallRun_implicit]
    simp
  have hne : (∅ : Finset (IRec2 d)) ≠ {sentW0 hd} := (Finset.singleton_ne_empty _).symm
  have hv0 : PValidR4 K id id (In.toIn2.filt p η) (In.perm p) (∅ : Finset (IRec2 d))
      (∅ : Finset (IRec2 d)) := pvalidR4_empty _ _
  have hv1 : PValidR4 K id id (In.toIn2.filt p η) (In.perm p) {sentW0 hd}
      (∅ : Finset (IRec2 d)) := by
    rw [hPi]
    exact pvalidR4_wallRun (mem_singleton_self 0) (by simp) _ hf
  have hps : ({sentW0 hd} : Finset (IRec2 d)).powerset = {∅, {sentW0 hd}} := by
    ext s
    simp [Finset.subset_singleton_iff]
  unfold PhiIn4.phiPoly
  rw [hP, hN, hps, Finset.powerset_empty, Finset.sum_pair hne,
    Finset.sum_singleton, Finset.sum_singleton, if_pos hv0, if_pos hv1]
  simp

end CritFPTAS.SC.Phi.N4
