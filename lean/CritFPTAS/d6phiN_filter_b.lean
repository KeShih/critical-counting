import CritFPTAS.d6phiDefs

/-!
# d6phi node `filter_b` (Lemma F (b), shifted witnesses into other owners) — round 1, node prover

Frozen statement: `lean/CritFPTAS/SCPhiNodes.lean:329`, theorem `Filter.filter_b` (v1; the file's
sha256 `0598cc6e…d9a8` equals the frozen copies in `frozen/d6phi/`). Proved here as
`Filter.N.filter_b` (alias `Filter.N.filter_b_proof`) with the frozen type verbatim;
**`may_assume`: none**.

Source (R04 §3): "For every shifted witness (A, k, ω) … into a set not owned by the preceding
stretch of the row's own interval: `k ∉ {i, …, i + n(A)}`", for star witnesses (F2/F3) and
stretch witnesses of other intervals.

## Proof (design log §12.5.4, hint `filter_b`)

Write `W` for the owner of the row `r`, `i = pos r ∈ [α_W, ω_W]` ((D3)); `W` is free.
By R04 Lemma A (`filterA_runs`) the main leg `A` has `n(A) = 0` off the designated successor slot;
on it the row is D (`succ_D`) and (I2) gives `n(A) ≤ s_i − i − β` (truncated subtraction:
`n(A) = 0` when `s_i < i + β`). This is `filter_b_nrun`.
1. **Star** (`filter_b_star`). The base satisfies `α_Ω − 1 ≤ k ≤ ω_Ω + 1` (the three base rules
   of F3). (D2) for `W ≠ Ω` gives either `ω_W + G₀ + 1 ≤ α_Ω` or `ω_Ω + G₀ + 1 ≤ α_W`.
   In the second case `k ≤ ω_Ω + 1 < α_W ≤ i`. In the first case `k ≥ α_Ω − 1 ≥ ω_W + G₀ ≥ i + 2`;
   off the successor slot `i + n(A) = i < k`; on it (D4*) for the O/P word or wall `Ω` with
   `α_Ω > i` (`d4_star`) gives `s_i + 1 ≤ α_Ω`, hence `i + n(A) ≤ s_i − β < α_Ω − 1 ≤ k`.
2. **Stretch** (`filter_b_str`), `Ω ≠ W`, `i₁ ≤ k ≤ μ_Ω`. If `W` were a stretch member of `Ω`, it
   would have no legs (`d3_str`), but `A ∈ main ⊆ legs` (`main_sub`). Otherwise (D5) (`d5_run`)
   gives `ω_W < i₁` or `ω_Ω < α_W`. In the second case `k ≤ μ_Ω ≤ ω_Ω < α_W ≤ i` (`d5_mark`). In
   the first case `i ≤ ω_W < i₁ ≤ k`; off the successor slot done, on it (D4*) for the later
   stretch (`d4_str`) gives `s_i ≤ i₁`, hence `i + n(A) ≤ s_i − β < i₁ ≤ k`.

Helpers are `private` and prefixed `filter_b_`.
-/

namespace CritFPTAS.SC.Phi.Filter.N

variable {V : Type*} [DecidableEq V]

/-- R04 Lemma A for a main leg, in the form used by both cases: the natural run is `0`, or the row
is D and the natural run is at most `s_i − i − β` (truncated). -/
private theorem filter_b_nrun (X : FGeom V) {Dc G0 β : ℕ} (hX : X.FFacts Dc G0 β) (r : X.Row)
    (A : List V) (hA : A ∈ X.main r) :
    X.nrun r A = 0 ∨ (X.isD r ∧ X.nrun r A ≤ X.stop r - X.pos r - β) := by
  have hL : A ∈ X.legs r := hX.main_sub r hA
  by_cases hs : A ∈ X.succSlot r
  · exact Or.inr ⟨hX.succ_D r A hs, (filterA_runs X hX r A hL).2 hs⟩
  · exact Or.inl ((filterA_runs X hX r A hL).1 hs)

/-- **Star witnesses** (F2/F3): `k ∉ {i, …, i + n(A)}`. -/
private theorem filter_b_star (X : FGeom V) {Dc G0 β : ℕ} (hX : X.FFacts Dc G0 β) (r : X.Row)
    (A : List V) (k : ℕ) (Ω : X.Own) (hw : X.IsStarW r A k Ω) : X.Fsh r A k := by
  obtain ⟨hA, hne, hkD, k', z, hk1, hk2, -, -, hbase⟩ := hw
  -- the base lies in `[α_Ω − 1, ω_Ω + 1]`
  have hk : X.α Ω ≤ k + 1 ∧ k ≤ X.ω Ω + 1 := by
    rcases hbase with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> omega
  have hG := hX.c_G0
  have hDc := hX.c_Dc
  have hβ := hX.c_β
  obtain ⟨hp1, hp2⟩ := hX.d3 r
  unfold FGeom.Fsh
  rcases hX.d2 (X.owner r) Ω (Ne.symm hne) (hX.d3_free r) with hsep | hsep
  · -- `Ω` lies to the right of the owner's span: `k ≥ i + 2`
    right
    rcases filter_b_nrun X hX r A hA with h0 | ⟨hD, hn⟩
    · omega
    · have hst := hX.d4_star r Ω hD hkD (by omega)
      omega
  · -- `Ω` lies to the left of the owner's span: `k < i`
    left
    omega

/-- **Stretch witnesses of other intervals**: `k ∉ {i, …, i + n(A)}` when `Ω` is not the owner. -/
private theorem filter_b_str (X : FGeom V) {Dc G0 β : ℕ} (hX : X.FFacts Dc G0 β) (r : X.Row)
    (A : List V) (k : ℕ) (Ω : X.Own) (hw : X.IsStrW r A k Ω) (hne : Ω ≠ X.owner r) :
    X.Fsh r A k := by
  obtain ⟨hA, hk1, hk2, -⟩ := hw
  have hβ := hX.c_β
  obtain ⟨hp1, hp2⟩ := hX.d3 r
  have hmk := hX.d5_mark Ω
  by_cases hmem : X.owner r ∈ X.strMem Ω
  · -- a stretch member has no legs, but `A ∈ main ⊆ legs`
    exfalso
    have hL : A ∈ X.legs r := hX.main_sub r hA
    rw [hX.d3_str Ω (X.owner r) r hmem rfl] at hL
    exact Set.notMem_empty A hL
  unfold FGeom.Fsh
  rcases hX.d5_run Ω (X.owner r) (by omega) (Ne.symm hne) hmem with hlt | hlt
  · -- the owner lies before the stretch: `i < i₁ ≤ k`
    right
    rcases filter_b_nrun X hX r A hA with h0 | ⟨hD, hn⟩
    · omega
    · have hst := hX.d4_str r Ω hD (by omega) (by omega)
      omega
  · -- the owner lies after the terminal: `k ≤ μ_Ω ≤ ω_Ω < α_W ≤ i`
    left
    omega

/-- **Lemma F (b) — shifted, other owners** (R04 §3: "For every shifted witness (A, k, ω) … into a
set not owned by the preceding stretch of the row's own interval: `k ∉ {i, …, i + n(A)}`"), for
star witnesses (F2/F3) and stretch witnesses of other intervals. The frozen statement of
`SCPhiNodes.lean:329`, verbatim. -/
theorem filter_b (X : FGeom V) {Dc G0 β : ℕ} (hX : X.FFacts Dc G0 β) (r : X.Row) (A : List V)
    (k : ℕ) (Ω : X.Own) :
    (X.IsStarW r A k Ω → X.Fsh r A k) ∧ (X.IsStrW r A k Ω → Ω ≠ X.owner r → X.Fsh r A k) :=
  ⟨filter_b_star X hX r A k Ω, filter_b_str X hX r A k Ω⟩

/-- The node theorem under the task's name (`filter_b_proof`); identical to `filter_b`. -/
theorem filter_b_proof (X : FGeom V) {Dc G0 β : ℕ} (hX : X.FFacts Dc G0 β) (r : X.Row)
    (A : List V) (k : ℕ) (Ω : X.Own) :
    (X.IsStarW r A k Ω → X.Fsh r A k) ∧ (X.IsStrW r A k Ω → Ω ≠ X.owner r → X.Fsh r A k) :=
  filter_b X hX r A k Ω

end CritFPTAS.SC.Phi.Filter.N
