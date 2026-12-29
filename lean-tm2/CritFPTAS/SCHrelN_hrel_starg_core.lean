import CritFPTAS.SCHrelN_hrel_sh_core

/-!
# schrel node `hrel_starg_core` (a guarded star witness passes (G3) test 2)

Frozen statement: `lean/CritFPTAS/SCHrelNodes.lean`, theorem `CritFPTAS.SC.Hrel.hrel_starg_core`
(frozen v2, Nodes sha256 `7d1c1830…aaab`; definition `IsStarWg` in `SCHrelDefs.lean` v2, sha256
`a06efb5a…5d33`).  Proved here as `CritFPTAS.SC.Hrel.N.hrel_starg_core` (and its alias
`N.hrel_starg_core_proof`) with the verbatim type; `may_assume`: none.

Source: `cover.md:60`: "Reject `i=k` and reject a reach of `k` in the initial natural run of the
arriving arm. This suffices for the second test of (G3), since the last pivot of that run differs
from `k`"; R04 F3: "Star bases are `k′` for an off-path or chord neighbour (the chord is a length-1
offshoot), `k′ ± 1` for `ω = v_{k′±1}`, and `k′` for `ω = v_{k′}`"; R04 §1.1 "Integers in `[0, N]`
are *positions*".

Proof.
1. **Root case** (guarded rule (a), rule (b), and rule (c) with `z ≠ v_{k′+1}`): the same fields
   form a root witness `X.IsStarW r A k Ω` and the base is a position (`span_le`), so the proved
   `N.hrel_star_core` applies.
2. **Position-end case** (rule (c) with `N < k′ + 1` and `z = v_{k′+1}`): then `k = k′ = N`.  The
   arm is a genuine main leg (`arm_of_leg`); the offshoot is `[v_N]` if `z = v_N` and otherwise the
   one-edge offshoot `[v_N, z]` (at `k = N` only the edge to `v_{N−1}` is a backbone edge, and it is
   omitted by the base rule).  The run clause `i + n(A) ≠ N`: the owner of the row is free and `N`
   is an obstacle, so (D2) gives `i + G₀ + 1 ≤ N`; off the successor slot `n(A) = 0` (R04 Lemma A,
   `filterA_runs`), and on it the row is D, (D4) gives `s_i ≤ N` and (I2) gives
   `n(A) ≤ s_i − i − β` with `β ≥ D_c + 2 ≥ 3`.

Reused (exact names): `CritFPTAS.SC.Hrel.N.hrel_star_core`, `CritFPTAS.SC.Hrel.N.offshoot_triv`
(`SCHrelN_hrel_sh_core`); `CritFPTAS.SC.Hrel.pos_le_N`, `CritFPTAS.SC.Hrel.arm_of_leg`
(`SCHrelLib`); `CritFPTAS.SC.Phi.Filter.filterA_runs` (root `d6phiDefs`); the `FFacts` fields
`main_sub`, `span_le`, `d2_obs`, `d3`, `d3_free`, `obs_end`, `succ_D`, `d4_obs`, `c_Dc`, `c_β`
(root `SCPhiFilter`).
-/

namespace CritFPTAS.SC.Hrel.N

open CritFPTAS.SC.Phi.Filter (FGeom IsWalk splice natRun)

variable {V : Type} [DecidableEq V]

/-- The run clause at the backbone end: the initial natural run of a genuine main leg never reaches
the end position `N` (the owner is free, `N` is an obstacle: (D2), R04 Lemma A, (D4), (I2)). -/
theorem nrun_ne_end (X : FGeom V) {Dc G0 β : ℕ} (hX : X.FFacts Dc G0 β) (r : X.Row)
    (A : List V) (hA : A ∈ X.main r) : X.pos r + natRun X.v X.N (X.pos r) A ≠ X.N := by
  have hAl : A ∈ X.legs r := hX.main_sub r hA
  have hpos : X.pos r ≤ X.ω (X.owner r) := (hX.d3 r).2
  have hpos' : X.α (X.owner r) ≤ X.pos r := (hX.d3 r).1
  have hspan := hX.span_le (X.owner r)
  have hd2 := hX.d2_obs (X.owner r) X.N (hX.d3_free r) hX.obs_end.2
  have hβ := hX.c_β
  have hDc := hX.c_Dc
  have hlt : X.pos r < X.N := by omega
  show X.pos r + X.nrun r A ≠ X.N
  by_cases hs : A ∈ X.succSlot r
  · have hrun := (Phi.Filter.filterA_runs X hX r A hAl).2 hs
    have hD := hX.succ_D r A hs
    have hstop := hX.d4_obs r X.N hD hX.obs_end.2 hlt
    omega
  · have hrun := (Phi.Filter.filterA_runs X hX r A hAl).1 hs
    omega

/-- The position-end case of the guarded rule (c): base `k = N`, tag `z`, `z = v_N` or `z` adjacent
to `v_N`, and `z ≠ v_{N−1}` when `1 ≤ N`.  The arm passes (G3) test 2 with the trivial offshoot or
the one-edge offshoot `[v_N, z]`. -/
theorem g3Sh_end (X : FGeom V) {Dc G0 β : ℕ} (hX : X.FFacts Dc G0 β) (r : X.Row)
    (A : List V) (k : ℕ) (z : V) (hA : A ∈ X.main r) (hkN : k = X.N) (hz : A.getLast? = some z)
    (hzadj : z = X.v k ∨ X.G.Adj (X.v k) z) (hz2 : k = 0 ∨ z ≠ X.v (k - 1)) :
    G3Sh X Dc (X.pos r) k A := by
  refine ⟨pos_le_N X hX r, hkN.le, arm_of_leg X hX r A (hX.main_sub r hA), ?_, ?_⟩
  · by_cases hzk : z = X.v k
    · exact ⟨[X.v k], z, offshoot_triv X Dc k, hz, by simp [hzk]⟩
    · have hadj : X.G.Adj (X.v k) z := hzadj.resolve_left hzk
      have hDc := hX.c_Dc
      refine ⟨[X.v k, z], z, ⟨rfl, ?_, ?_, by simp; omega, ?_, ?_⟩, hz, by simp⟩
      · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
          List.nodup_nil, and_true]
        exact fun h => hzk h.symm
      · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        exact hadj
      · intro h
        omega
      · intro h1
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, ne_eq, Option.some.injEq]
        rcases hz2 with h0 | h0
        · omega
        · exact h0
  · rw [hkN]
    exact nrun_ne_end X hX r A hA

/-- **Node `hrel_starg_core`** (proof of the frozen v2 statement). -/
theorem hrel_starg_core (X : FGeom V) {Dc G0 β : ℕ} (hX : X.FFacts Dc G0 β) (r : X.Row)
    (A : List V) (k : ℕ) (Ω : X.Own) (hw : IsStarWg X r A k Ω) :
    G3Sh X Dc (X.pos r) k A := by
  obtain ⟨hA, hne, hkD, k', z, h1, h2, hz, hzadj, hbase⟩ := hw
  have hωN := hX.span_le Ω
  rcases hbase with ⟨hk0, hz1, hk1⟩ | hb | ⟨hz1, hz2, hk1⟩
  · -- guarded rule (a): a root rule (a) witness
    exact N.hrel_star_core X hX r A k Ω
      ⟨hA, hne, hkD, k', z, h1, h2, hz, hzadj, Or.inl ⟨hz1, hk1⟩⟩ (by omega)
  · -- rule (b): a root rule (b) witness
    have hk : k ≤ X.N := by omega
    exact N.hrel_star_core X hX r A k Ω
      ⟨hA, hne, hkD, k', z, h1, h2, hz, hzadj, Or.inr (Or.inl hb)⟩ hk
  · by_cases hz' : z = X.v (k' + 1)
    · -- position-end case: `N < k′ + 1`, so `k = k′ = N`
      have hNk : X.N < k' + 1 := hz1.resolve_right (not_not.mpr hz')
      subst hk1
      exact g3Sh_end X hX r A k z hA (by omega) hz hzadj hz2
    · -- rule (c) with `z ≠ v_{k′+1}`: a root rule (c) witness
      exact N.hrel_star_core X hX r A k Ω
        ⟨hA, hne, hkD, k', z, h1, h2, hz, hzadj, Or.inr (Or.inr ⟨hz', hz2, hk1⟩)⟩ (by omega)

/-- The proof under the name requested by the obligation plan (verbatim frozen v2 type). -/
theorem hrel_starg_core_proof (X : FGeom V) {Dc G0 β : ℕ} (hX : X.FFacts Dc G0 β) (r : X.Row)
    (A : List V) (k : ℕ) (Ω : X.Own) (hw : IsStarWg X r A k Ω) :
    G3Sh X Dc (X.pos r) k A :=
  hrel_starg_core X hX r A k Ω hw

end CritFPTAS.SC.Hrel.N

#print axioms CritFPTAS.SC.Hrel.N.hrel_starg_core
#print axioms CritFPTAS.SC.Hrel.N.hrel_starg_core_proof
