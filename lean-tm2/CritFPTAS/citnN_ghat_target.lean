import CritFPTAS.citnDefsNodes

/-!
# citn node `ghat_target` (Node CN-F1: Proposition 11 for the centre Gram)

Frozen statement: `lean/CritFPTAS/CITNNodes.lean`, theorem `CritFPTAS.CITN.ghat_target` (v1); its
type is `P_ghat_target` (`citnDefsNodes.lean`).  Proved here as `N.ghat_target`, assuming the two
frozen sub-nodes of `may_assume`: CN-F0 `cinst_target` (`P_cinst_target`) and CN-F0b `crun_live`
(`P_crun_live`), taken as explicit hypotheses.

Source (contact.md Theorem 5 (1)): "This is an Engine-A integral: the extra state is the pair of
capped counters, the final weight is `φ/B² ∈ [0,1]`, and the counters count against the
**explicit** words `p` and `p'`."

## Proof

`cinst_target` at the specification `cs = ⟨J, D, D', [], none⟩`, tracker cap `K = 0`, final weight
`cgFin θ B J` turns the target into `Σ_q lm q · unary(q) · cgFin(state(q))` along the run `cRun`.
Term by term (`ghat_target_term`):
- on a dead word `lm q = 0`, both sides vanish;
- on a live word (end state `st`) `crun_live` gives the walk component `.dart st.pred st.cur`, the
  counters `a = min(nCnt q D, J+1)`, `b = min(nCnt q D', J+1)`, and — the tracker list is empty and
  no vertex is avoided, so all premises of its last clause are trivial — unary product `1`.  Then
  `cgFin = if a = b ∧ a ≤ J then (1+θ)^{2a}/B² else 0`, and `(a = b ∧ a ≤ J) ↔ (nCnt q D =
  nCnt q D' ∧ nCnt q D ≤ J)` with `a = nCnt q D` in that case (`omega`); the cast `ℚ → ℝ` by
  `push_cast`.

## Reuse

Hypotheses `P_cinst_target`, `P_crun_live` (frozen sub-nodes, `citnDefsNodes.lean`); core/Mathlib
`Option.isSome_iff_exists`, `Fin.ext_iff`, `Finset.sum_congr`, `Rat.cast_*` (via `push_cast`).
-/

namespace CritFPTAS.CITN.N

open CritFPTAS CritFPTAS.CITN CritFPTAS.EngA CritFPTAS.KEnum

/-- **One word of the centre-Gram target** (CN-F1, term by term): along the run of the counter
automaton of `⟨J, D, D', [], none⟩` (tracker cap `0`), `lm · unary · cgFin` is the `gExact`
integrand. -/
theorem ghat_target_term (H_crun_live : P_crun_live) {V : Type} [Fintype V] [DecidableEq V]
    {d : ℕ} (P : DirectedProblem V d) (θ B : ℚ) (J : ℕ) {s : ℕ}
    (D D' : List (V × MoveType V d)) (q : Word d s) :
    lm P q * ((cRun P ⟨J, D, D', [], none⟩ 0 q).2.2 : ℝ) *
        (cgFin θ B J (cRun P ⟨J, D, D', [], none⟩ 0 q).1 : ℝ) =
      lm P q * (if nCnt P q D = nCnt P q D' ∧ nCnt P q D ≤ J then
        (1 + (θ : ℝ)) ^ (2 * nCnt P q D) / (B : ℝ) ^ 2 else 0) := by
  by_cases hl : P.live q
  · obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hl
    obtain ⟨h1, h2, h3, -, h5⟩ := H_crun_live P ⟨J, D, D', [], none⟩ 0 q st hst
    have hw : (cRun P ⟨J, D, D', [], none⟩ 0 q).2.2 = 1 :=
      ((h5 (by simp) (by simp) (by simp)).2 ⟨by simp, by simp⟩).1
    rw [hw]
    generalize (cRun P ⟨J, D, D', [], none⟩ 0 q).1 = u at h1 h2 h3 ⊢
    rcases u with ⟨w, a, b, t⟩
    simp only at h1 h2 h3
    subst h1
    have hiff : (a = b ∧ a.val ≤ J) ↔ (nCnt P q D = nCnt P q D' ∧ nCnt P q D ≤ J) := by
      rw [Fin.ext_iff, h2, h3]
      omega
    simp only [cgFin]
    by_cases hc : nCnt P q D = nCnt P q D' ∧ nCnt P q D ≤ J
    · have ha : a.val = nCnt P q D := by rw [h2]; omega
      rw [if_pos (hiff.2 hc), if_pos hc, ha]
      push_cast
      ring
    · rw [if_neg (fun h => hc (hiff.1 h)), if_neg hc]
      simp
  · have h0 : lm P q = 0 := by simp [lm, hl]
    rw [h0]
    simp

/-- **Node CN-F1 (Proposition 11 for the centre Gram)**, from CN-F0 (`cinst_target`) and CN-F0b
(`crun_live`).  Source (Theorem 5 (1)): "This is an Engine-A integral: the extra state is the pair
of capped counters, the final weight is `φ/B² ∈ [0,1]`, and the counters count against the
**explicit** words `p` and `p'`." -/
theorem ghat_target (H_cinst_target : P_cinst_target) (H_crun_live : P_crun_live) :
    P_ghat_target := by
  intro V _ _ d hd P θ B J s D D'
  refine (H_cinst_target hd P ⟨J, D, D', [], none⟩ 0 s (cgFin θ B J)).trans ?_
  unfold gExact
  exact Finset.sum_congr rfl fun q _ => ghat_target_term H_crun_live P θ B J D D' q

section Verbatim

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- The frozen statement `CritFPTAS.CITN.ghat_target` (`CITNNodes.lean:161`, v1), restated
verbatim with the assumed frozen sub-nodes `cinst_target` (`P_cinst_target`) and `crun_live`
(`P_crun_live`) as explicit hypotheses. -/
theorem ghat_target_proof (H_cinst_target : P_cinst_target) (H_crun_live : P_crun_live)
    (hd : 1 ≤ d) (P : DirectedProblem V d) (θ B : ℚ) (J s : ℕ)
    (D D' : List (V × MoveType V d)) :
    (target (cInst P ⟨J, D, D', [], none⟩ 0 s (cgFin θ B J)) [cStart P J 0] : ℝ) =
      gExact P θ B J s D D' :=
  ghat_target H_cinst_target H_crun_live hd P θ B J s D D'

end Verbatim

end CritFPTAS.CITN.N
