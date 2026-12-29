import CritFPTAS.d6phi2Defs

/-!
# Node proof `layoutT0_last_le` (d6phi2; frozen statement in `d6phi2Nodes`, sha256 in the design log)

Proves the frozen node verbatim in namespace `CritFPTAS.SC.Phi.N2` (the assembly restates it).
Imports only the sorry-free `d6phi2Defs`.  Reused: `Probe2Layout.PTree.Balanced.mx_le`,
`PTree.Balanced.sub` (probe round 2).
-/

namespace CritFPTAS.SC.Phi.N2

open Probe2Layout

variable {n : ℕ}

/-- Subtrees along concatenated paths. -/
theorem sub_append : ∀ (t : PTree n) (p q : List (Fin (n + 1))),
    t.sub (p ++ q) = (t.sub p).bind fun s => s.sub q
  | t, [], q => by simp
  | .leaf, _ :: _, _ => by simp [PTree.sub]
  | .node c, i :: p, q => by
      simp only [List.cons_append, PTree.sub]
      exact sub_append (c i) p q

/-- A last piece of the fuelled layout of a 4-balanced tree has depth at most `B_last`. -/
theorem layoutAux_last {L b : ℕ} (hL : 1 ≤ L) : ∀ (f : ℕ) (t : PTree n), PTree.Balanced 4 t →
    ∀ p, (p, PieceKind.last) ∈ Layout2.layoutAux L b f t → ∀ s, t.sub p = some s →
      s.mx ≤ Blast L b
  | 0, t, hb, p, hp, s, hs => by
      simp only [Layout2.layoutAux, List.mem_singleton, Prod.mk.injEq] at hp
      obtain ⟨rfl, hk⟩ := hp
      simp only [PTree.sub_nil, Option.some.injEq] at hs
      subst hs
      have hmn : t.mn < L + b + 2 := by
        unfold Layout2.blockKind at hk
        by_contra h
        rw [if_pos (by omega)] at hk
        cases hk
      have := hb.mx_le
      unfold Blast
      omega
  | f + 1, t, hb, p, hp, s, hs => by
      unfold Layout2.layoutAux at hp
      split_ifs at hp with hc
      · rcases List.mem_cons.mp hp with h | h
        · simp at h
        · rw [List.mem_flatMap] at h
          obtain ⟨q, -, hq⟩ := h
          cases hsq : t.sub q with
          | none => rw [hsq] at hq; simp at hq
          | some s' =>
            rw [hsq] at hq
            simp only [List.mem_map, Prod.mk.injEq] at hq
            obtain ⟨⟨q', k'⟩, hq', rfl, rfl⟩ := hq
            have hs' : s'.sub q' = some s := by
              rw [sub_append, hsq] at hs
              simpa using hs
            exact layoutAux_last hL f s' (PTree.Balanced.sub q hb hsq) q' hq' s hs'
      · simp only [List.mem_singleton, Prod.mk.injEq] at hp
        obtain ⟨rfl, -⟩ := hp
        simp only [PTree.sub_nil, Option.some.injEq] at hs
        subst hs
        have hmn : t.mn < L + b + 2 := by
          by_contra h
          exact hc ⟨hL, by omega⟩
        have := hb.mx_le
        unfold Blast
        omega

/-- **Node LAYOUT-LAST** (proved; frozen statement in `d6phi2Nodes`). -/
theorem layoutT0_last_le {n L b : ℕ} (hL : 1 ≤ L) {t : Probe2Layout.PTree n}
    (hbal : Probe2Layout.PTree.Balanced 4 t) {p : List (Fin (n + 1))}
    (hp : (p, Probe2Layout.PieceKind.last) ∈ Layout2.layoutT0 L b t) {s : Probe2Layout.PTree n}
    (hs : t.sub p = some s) : s.mx ≤ Probe2Layout.Blast L b :=
  layoutAux_last hL t.mx t hbal p hp s hs

end CritFPTAS.SC.Phi.N2
