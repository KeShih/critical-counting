import CritFPTAS.MSADefs

/-!
# MS-A node N3 `fptasEst_eq` (proof, assuming N2 `repZhat_eq`)

Frozen statement: `MSANodes.lean` (N3). The two estimators are `zEstQ` of `zhatFamE` and of
`zhatFamT` at `epsRound ε ∈ (0,1]`; the per-problem values agree by N2.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.MSA.N

open Finset
open CritFPTAS.MSA

theorem epsRound_le_one {ε : ℚ} (hε : 0 < ε) : epsRound ε ≤ 1 := by
  unfold epsRound
  have h1 : (1 : ℚ) ≤ ((⌈ε⁻¹⌉₊ : ℕ) : ℚ) := by
    have : 0 < ⌈ε⁻¹⌉₊ := Nat.ceil_pos.2 (inv_pos.2 hε)
    exact_mod_cast this
  exact inv_le_one_of_one_le₀ h1

theorem fptasEst_eq
    (H2 : ∀ {d : ℕ} (T : TabFamE d) (K : MSAConsts d) (hKop : 1 ≤ K.c.Kop)
      (hKb : 1 ≤ K.c.Kb) (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
      (ε : ℚ) (hε : 0 < ε) (hε1 : ε ≤ 1),
      repZhatE T K V P (Fintype.card V) ε =
        repZhatT K.c (tabsH T K.tp) DampQ.dampQ (compressP T K) LOPerc.lmoPerc (contactP T K) V P
          (Fintype.card V) ε)
    {d : ℕ} (T : TabFamE d) (K : MSAConsts d) (hKop : 1 ≤ K.c.Kop)
    (hKb : 1 ≤ K.c.Kb) {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u)
    (hnodup : ∀ v, (nbl v).Nodup) (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V)
    (ε : ℚ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    fptasEstE T K G nbl hnbl hnodup hdeg order ε =
      fptasEstT K.c (tabsH T K.tp) DampQ.dampQ (compressP T K) LOPerc.lmoPerc (contactP T K) G
        nbl hnbl hnodup hdeg order ε := by
  have hz : zhatFamE T K G nbl hnbl hnodup hdeg (epsRound ε) =
      zhatFamT K.c (tabsH T K.tp) DampQ.dampQ (compressP T K) LOPerc.lmoPerc (contactP T K) G
        nbl hnbl hnodup hdeg (epsRound ε) := by
    funext T' u
    unfold zhatFamE zhatFamT
    split_ifs with h
    · exact H2 T K hKop hKb V _ (epsRound ε) (epsRound_pos hε) (epsRound_le_one hε)
    · rfl
  unfold fptasEstE fptasEstT
  rw [hz]

end CritFPTAS.MSA.N
