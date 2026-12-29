import CritFPTAS.ConcreteCDefs

/-!
# ConcreteC node `layout_root_len` (proof, sorry-free)

`SCPhi2Filter.lean:197` (`layoutAux`: a regular root starts a block of depth `L` and the recursion
restarts at the shell sites `pathsLen L`); `projection.md:19`.
-/

set_option linter.unusedVariables false

namespace CritFPTAS.ConcreteC.N

open CritFPTAS.SC.Phi

variable {n : ℕ}

theorem pathsLen_length_cc : ∀ (k : ℕ) (q : List (Fin (n + 1))),
    q ∈ Layout2.pathsLen (n := n) k → q.length = k
  | 0, q, h => by
    simp only [Layout2.pathsLen, List.mem_singleton] at h
    simp [h]
  | k + 1, q, h => by
    simp only [Layout2.pathsLen, List.mem_flatMap, List.mem_map] at h
    obtain ⟨i, -, q', hq', rfl⟩ := h
    simp [pathsLen_length_cc k q' hq']

theorem layoutAux_root_cc {L b : ℕ} : ∀ (f : ℕ) (T : Probe2Layout.PTree n)
    (x : List (Fin (n + 1)) × Probe2Layout.PieceKind),
    x ∈ Layout2.layoutAux L b f T → x.1 = [] ∨ L ≤ x.1.length
  | 0, T, x, h => by
    simp only [Layout2.layoutAux, List.mem_singleton] at h
    left
    rw [h]
  | f + 1, T, x, h => by
    unfold Layout2.layoutAux at h
    split_ifs at h with hc
    · simp only [List.mem_cons, List.mem_flatMap] at h
      rcases h with rfl | ⟨p, hp, hx⟩
      · left
        rfl
      · right
        split at hx
        · simp only [List.mem_map] at hx
          obtain ⟨q, -, rfl⟩ := hx
          simp [pathsLen_length_cc L p hp]
        · simp at hx
    · simp only [List.mem_singleton] at h
      left
      rw [h]

/-- Proof of the node `layout_root_len`. -/
theorem layout_root_len_proof {L b : ℕ} (hL : 1 ≤ L) (T0 : Probe2Layout.PTree n)
    (p : List (Fin (n + 1))) (k : Probe2Layout.PieceKind)
    (hp : (p, k) ∈ Layout2.layoutT0 L b T0) (hne : p ≠ []) : L ≤ p.length := by
  unfold Layout2.layoutT0 at hp
  rcases layoutAux_root_cc _ T0 (p, k) hp with h | h
  · exact absurd h hne
  · exact h

end CritFPTAS.ConcreteC.N
