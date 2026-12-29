import CritFPTAS.SCHrelLib

/-!
# schrel nodes `hrel_star_core`, `hrel_str_core` (genuine shifted witnesses pass (G3) test 2)

Frozen statements: `lean/CritFPTAS/SCHrelNodes.lean`, theorems `CritFPTAS.SC.Hrel.hrel_star_core`
and `CritFPTAS.SC.Hrel.hrel_str_core` (frozen v1, sha256 `00f6ae21…cb8c`).  Proved here as
`CritFPTAS.SC.Hrel.N.hrel_star_core`, `N.hrel_str_core` with the verbatim types; `may_assume`: none.

Source: `cover.md:60`: "Reject `i=k` and reject a reach of `k` in the initial natural run of the
arriving arm. This suffices for the second test of (G3), since the last pivot of that run differs
from `k`"; R04 F3: "Star bases are `k′` for an off-path or chord neighbour (the chord is a length-1
offshoot), `k′ ± 1` for `ω = v_{k′±1}`, and `k′` for `ω = v_{k′}`".

Proof: the arm is a genuine main leg (`arm_of_leg`); the root FILTER lemmas give `F_sh`:
`Filter.filter_b` (R04 Lemma F (b): star witnesses and stretches of other intervals) and
`Filter.filter_c` (Lemma F (c): the own stretch, `k < i`), so `i + n(A) ≠ k`.  The offshoot is `[v_k]`
when the tag is `v_k`, and for a star witness otherwise the one-edge offshoot `[v_k, z]`, which omits
both backbone edges by the base rule; for a stretch hit it is the recorded side route.
-/

namespace CritFPTAS.SC.Hrel.N

open CritFPTAS.SC.Phi.Filter (FGeom IsWalk splice natRun)

variable {V : Type} [DecidableEq V]

omit [DecidableEq V] in
/-- The trivial offshoot `[v_k]`. -/
theorem offshoot_triv (X : FGeom V) (D k : ℕ) : IsOffshoot X D k [X.v k] :=
  ⟨rfl, List.nodup_singleton _, List.isChain_singleton _, by simp, by simp, by simp⟩

/-- **Node `hrel_star_core`** (proof of the frozen statement). -/
theorem hrel_star_core (X : FGeom V) {Dc G0 β : ℕ} (hX : X.FFacts Dc G0 β) (r : X.Row)
    (A : List V) (k : ℕ) (Ω : X.Own) (hw : X.IsStarW r A k Ω) (hk : k ≤ X.N) :
    G3Sh X Dc (X.pos r) k A := by
  have hFsh := (Phi.Filter.filter_b X hX r A k Ω).1 hw
  obtain ⟨hAm, -, -, k', z, -, -, hz, hzadj, hbase⟩ := hw
  have hAl : A ∈ X.legs r := hX.main_sub r hAm
  refine ⟨pos_le_N X hX r, hk, arm_of_leg X hX r A hAl, ?_, ?_⟩
  · by_cases hzk : z = X.v k
    · exact ⟨[X.v k], z, offshoot_triv X Dc k, hz, by simp [hzk]⟩
    · rcases hbase with ⟨hz1, hk1⟩ | ⟨h1, hz1, hk1⟩ | ⟨hz1, hz2, hk1⟩
      · exact absurd (by rw [hz1, hk1]) hzk
      · exact absurd (by rw [hz1]; congr 1; omega) hzk
      · subst hk1
        have hadj : X.G.Adj (X.v k) z := hzadj.resolve_left hzk
        have hDc := hX.c_Dc
        refine ⟨[X.v k, z], z, ⟨rfl, ?_, ?_, by simp; omega, ?_, ?_⟩, hz, by simp⟩
        · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
            List.nodup_nil, and_true]
          exact fun h => hzk h.symm
        · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
          exact hadj
        · intro _
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, ne_eq, Option.some.injEq]
          exact hz1
        · intro h1
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, ne_eq, Option.some.injEq]
          rcases hz2 with h0 | h0
          · omega
          · exact h0
  · unfold Phi.Filter.FGeom.Fsh at hFsh
    show X.pos r + X.nrun r A ≠ k
    omega

/-- **Node `hrel_str_core`** (proof of the frozen statement). -/
theorem hrel_str_core (X : FGeom V) {Dc G0 β : ℕ} (hX : X.FFacts Dc G0 β) (r : X.Row)
    (A : List V) (k : ℕ) (Ω : X.Own) (hw : IsStrHit X Dc r A k Ω) :
    G3Sh X Dc (X.pos r) k A := by
  obtain ⟨hs, O, z, hO, hz, hzO⟩ := hw
  have hFsh : X.Fsh r A k := by
    by_cases hΩ : Ω = X.owner r
    · subst hΩ
      exact Or.inl (Phi.Filter.filter_c X hX r A k hs)
    · exact (Phi.Filter.filter_b X hX r A k Ω).2 hs hΩ
  obtain ⟨hAm, -, hkμ, -⟩ := hs
  have hAl : A ∈ X.legs r := hX.main_sub r hAm
  have hk : k ≤ X.N := le_trans hkμ (le_trans (hX.d5_mark Ω).2 (hX.span_le Ω))
  refine ⟨pos_le_N X hX r, hk, arm_of_leg X hX r A hAl, ⟨O, z, hO, hz, hzO⟩, ?_⟩
  unfold Phi.Filter.FGeom.Fsh at hFsh
  show X.pos r + X.nrun r A ≠ k
  omega

end CritFPTAS.SC.Hrel.N
