import CritFPTAS.SCForestForeWalk
import CritFPTAS.SCForestN_same_charged
import CritFPTAS.SCForestN_ext_full

/-!
# SC-FOREST node [FD-WALK] `fore_walk` (obligation `scforest`, round 2, deterministic)

Frozen statement: `lean/CritFPTAS/SCForestSubNodes.lean` (template, l. 57), theorem
`fore_walk {d : ℕ} (hd : 2 ≤ d) : ForeWalkStmt d`; the proposition `ForeWalkStmt` and the objects
`fdEarSeq`, `fdEarExt`, `FdWitWalk`, `FdConn`, `ForeConnStmt` are in `SCForestForeWalk.lean`.
Proved here as `CritFPTAS.SCForest.N.fore_walk` (node-file convention, report §11.2 / §15.4) with the
single `may_assume` hypothesis `(H_fore_conn : ForeConnStmt)` ([FD-CONN]), and restated as
`CritFPTAS.SCForest.fore_walk_proof` with the same type.

Source (forest.md §2.1 ¶2): "Let `w` be the closest common ancestor … It lies on the ear within `h+1`
of its middle edge. From `w`, follow the tree to `y`, take `f`, then follow the tree and assignment to
a pivot `v_k`. This gives a nonbacktracking walk of length at most `N/2+C_0h` whose first edge is
different from both edges of the ear at `w`."

## Proof

[FD-CONN] gives an endpoint `x̃ ∈ e`, a chord `f = s(ỹ, ỹ') ≠ e` and a depth `δ` with
`w = up^[r x̃ - δ] x̃ = up^[r ỹ - δ] ỹ`, `(r x̃ - δ) + (r ỹ - δ) ≤ h` and distinct children of `w`
towards `x̃` and `ỹ`. Put `kx = r x̃ - δ`, `ky = r ỹ - δ` and
`γ = (fdArm par ky ỹ).reverse ++ (fdArm par (r ỹ') ỹ' ++ [asg (treeRoot ỹ')])`
(`fore_walk_gamma`): from `w` down to `ỹ`, across `f`, up to the root of `ỹ'` and to its pivot.

* `fore_walk_wit` (orientation free, `o` = the other endpoint of `e`): `γ` starts at `w`, is a
  nonbacktracking `G[S]`-chain (the two blocks are nodup, `fore_walk_nb_append`; the junctions use
  that `f` is not a forest edge and that pivots are not exterior), has `ky + r(ỹ') + 3` vertices,
  ends at the pivot `asg (treeRoot ỹ') ∈ l`, and its second vertex `u` is exterior and differs from
  the child of `w` towards `x̃` (if `kx > 0`; distinct children, or `f` not a forest edge), from `o`
  (if `kx = 0`; `e` not a forest edge, or `f ≠ e`) and from the parent of `w` (if `δ > 0`; depths,
  or `f` not a forest edge). The `G[S]`-walk `x̃ ↑ w` then `γ` is `Walk.append` of two
  `Walk.ofSupport` walks (`fore_walk_walk_of_chain`), the first mapped by `ext_full_le`.
* `fore_walk_caseX` (`x̃ = x`, position `q = r(y) + 1 + kx`) and `fore_walk_caseY` (`x̃ = y`,
  `q = δ`): the ear neighbours `E'[q]`, `E'[q+2]` are read off with `fore_walk_seq_left/right`,
  `fore_walk_ext_succ/zero/last`; the window and the length bounds are linear arithmetic from
  `|r(x) - r(y)| ≤ 1` (`fd_depth_adj_le`), `r(ỹ') ≤ r(ỹ) + 1` and `kx + ky ≤ h`.

Reused: `fdArm`, `fd_arm_spec`, `fd_arm_cons`, `fd_arm_length`, `fd_arm_getElem?`,
`fd_depth_adj_le` (`SCForestForeDefs`); `same_charged_chord`, `same_charged_iter`,
`same_charged_iter_step`, `same_charged_step`, `same_charged_root_mem`,
`same_charged_rooted_not_mem` (`SCForestN_same_charged`); `ext_full_le` (`SCForestN_ext_full`);
Mathlib/core `SimpleGraph.Walk.ofSupport`, `Walk.length_ofSupport`, `Walk.copy`,
`Walk.length_copy`, `Walk.mapLe`, `Walk.length_mapLe`, `Walk.append`, `Walk.length_append`,
`List.isChain_append`, `List.isChain_reverse`, `List.IsChain.take`, `List.nodup_append`,
`List.nodup_reverse`, `List.Nodup.sublist`, `List.take_sublist`, `List.getElem?_inj`,
`List.getElem?_append_left/right`, `List.getElem?_reverse`, `List.getElem?_cons_succ`,
`List.head?_eq_getElem?`, `List.getLast?_eq_getElem?`, `List.getLast?_reverse`,
`Function.iterate_succ_apply'`, `Sym2.mem_iff`, `Sym2.eq_swap`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS
namespace SCForest
namespace N

open Finset Walks SimpleGraph SCGreen

/-! ## 1. Lists and walks -/

section fwLists

/-- **Nonbacktracking across a junction.** The concatenation of two nodup lists has no
`k, k + 2` repetition once the two triples straddling the junction are checked. -/
lemma fore_walk_nb_append {α : Type*} {L₁ L₂ : List α} (h₁ : L₁.Nodup) (h₂ : L₂.Nodup)
    (hj₁ : ∀ a, 2 ≤ L₁.length → L₁[L₁.length - 2]? = some a → L₂[0]? ≠ some a)
    (hj₂ : ∀ a, L₁[L₁.length - 1]? = some a → L₂[1]? ≠ some a) :
    ∀ (k : ℕ) (a : α), (L₁ ++ L₂)[k]? = some a → (L₁ ++ L₂)[k + 2]? ≠ some a := by
  intro k a hk hk2
  by_cases c1 : k + 2 < L₁.length
  · rw [List.getElem?_append_left (by omega)] at hk
    rw [List.getElem?_append_left c1] at hk2
    have := (List.getElem?_inj (by omega) h₁).1 (hk.trans hk2.symm)
    omega
  by_cases c2 : L₁.length ≤ k
  · rw [List.getElem?_append_right c2] at hk
    rw [List.getElem?_append_right (by omega)] at hk2
    have hlt : k - L₁.length < L₂.length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at hk
      simp at hk
    have := (List.getElem?_inj hlt h₂).1 (hk.trans hk2.symm)
    omega
  by_cases c3 : k + 2 = L₁.length
  · rw [List.getElem?_append_left (by omega)] at hk
    rw [List.getElem?_append_right (by omega)] at hk2
    have e1 : k = L₁.length - 2 := by omega
    have e2 : k + 2 - L₁.length = 0 := by omega
    rw [e1] at hk
    rw [e2] at hk2
    exact hj₁ a (by omega) hk hk2
  · rw [List.getElem?_append_left (by omega)] at hk
    rw [List.getElem?_append_right (by omega)] at hk2
    have e1 : k = L₁.length - 1 := by omega
    have e2 : k + 2 - L₁.length = 1 := by omega
    rw [e1] at hk
    rw [e2] at hk2
    exact hj₂ a hk hk2

/-- A chain with given first and last vertices is the support of a walk (`Walk.ofSupport`). -/
lemma fore_walk_walk_of_chain {V : Type*} {G : SimpleGraph V} {L : List V} {a b : V}
    (hc : L.IsChain G.Adj) (ha : L.head? = some a) (hb : L.getLast? = some b) :
    ∃ W : G.Walk a b, W.length = L.length - 1 := by
  have hne : L ≠ [] := by
    rintro rfl
    simp at ha
  have e1 : L.head hne = a := by
    rw [List.head?_eq_some_head hne] at ha
    exact Option.some.inj ha
  have e2 : L.getLast hne = b := by
    rw [List.getLast?_eq_some_getLast hne] at hb
    exact Option.some.inj hb
  exact ⟨(Walk.ofSupport L hne hc).copy e1 e2, by rw [Walk.length_copy, Walk.length_ofSupport]⟩

end fwLists

/-! ## 2. Partial arms of a breadth-first forest (generic graph `H`, root set `X`) -/

section fwArms

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {X : Finset V}

/-- A shorter arm is a prefix of a longer one. -/
lemma fore_walk_arm_take (par : V → Option V) : ∀ (k m : ℕ) (x : V), k ≤ m →
    fdArm par k x = (fdArm par m x).take (k + 1)
  | 0, m, x, _ => by
    obtain ⟨rest, h⟩ := fd_arm_cons par m x
    rw [h]
    rfl
  | k + 1, 0, x, h => absurd h (by omega)
  | k + 1, m + 1, x, h => by
    simp only [fdArm, List.take_succ_cons]
    exact congrArg _ (fore_walk_arm_take par k m _ (by omega))

/-- **Partial arms.** For `k ≤ r(x)` the arm `[x, …, up^[k] x]` is a nodup `H`-chain of rooted
vertices. -/
lemma fore_walk_arm_part {par : V → Option V} (hpar : IsBFSForest H X par) {k : ℕ} {x : V}
    (hx : Rooted H X x) (hk : k ≤ depth H X x) :
    (fdArm par k x).IsChain H.Adj ∧ (fdArm par k x).Nodup ∧ ∀ v ∈ fdArm par k x, Rooted H X v := by
  obtain ⟨-, hch, hnd, -, -, hmem⟩ := fd_arm_spec hpar _ x hx rfl
  rw [fore_walk_arm_take par k (depth H X x) x hk]
  exact ⟨hch.take _, hnd.sublist (List.take_sublist _ _),
    fun v hv => (hmem v (List.mem_of_mem_take hv)).1⟩

/-- The `i`-th vertex of an arm (`i ≤ k`). -/
lemma fore_walk_arm_get (par : V → Option V) (k : ℕ) (x : V) {i : ℕ} (hi : i ≤ k) :
    (fdArm par k x)[i]? = some ((fun z => (par z).getD z)^[i] x) := by
  rw [fd_arm_getElem?, if_pos hi]

/-- The `i`-th vertex of a reversed arm (`i ≤ k`). -/
lemma fore_walk_rev_get (par : V → Option V) (k : ℕ) (x : V) {i : ℕ} (hi : i ≤ k) :
    (fdArm par k x).reverse[i]? = some ((fun z => (par z).getD z)^[k - i] x) := by
  rw [List.getElem?_reverse (by rw [fd_arm_length]; omega), fd_arm_length, Nat.add_sub_cancel,
    fore_walk_arm_get par k x (Nat.sub_le k i)]

/-- Iterated parents (`same_charged_iter`, stated with the explicit parent step). -/
lemma fore_walk_iter {par : V → Option V} (hpar : IsBFSForest H X par) {v : V}
    (hv : Rooted H X v) {q : ℕ} (hq : q ≤ depth H X v) :
    Rooted H X ((fun z => (par z).getD z)^[q] v) ∧
      depth H X ((fun z => (par z).getD z)^[q] v) + q = depth H X v :=
  same_charged_iter hpar hv q hq

/-- Parent edges along iterated parents (`same_charged_iter_step`). -/
lemma fore_walk_iter_step {par : V → Option V} (hpar : IsBFSForest H X par) {v : V}
    (hv : Rooted H X v) {q : ℕ} (hq : q < depth H X v) :
    par ((fun z => (par z).getD z)^[q] v) = some ((fun z => (par z).getD z)^[q + 1] v) ∧
      H.Adj ((fun z => (par z).getD z)^[q] v) ((fun z => (par z).getD z)^[q + 1] v) :=
  same_charged_iter_step hpar hv hq

/-- One parent step (`same_charged_step`). -/
lemma fore_walk_step0 {par : V → Option V} (hpar : IsBFSForest H X par) {v : V}
    (hv : Rooted H X v) (h0 : 0 < depth H X v) :
    par v = some ((par v).getD v) ∧ H.Adj v ((par v).getD v) ∧
      depth H X ((par v).getD v) + 1 = depth H X v := by
  obtain ⟨h1, h2, h3, -⟩ := same_charged_step hpar hv h0
  exact ⟨h1, h2, h3⟩

end fwArms

/-! ## 3. Positions in the ear, the test walk and its properties -/

section fwExt

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d) (l : List V)

lemma fore_walk_seq_length (a : ExtData V) (x y : V) :
    (fdEarSeq P l a x y).length =
      depth (exH P l) (exX P l) x + depth (exH P l) (exX P l) y + 2 := by
  simp only [fdEarSeq, List.length_append, List.length_reverse, fd_arm_length]
  omega

/-- The arm of `y` part of the ear interior. -/
lemma fore_walk_seq_left (a : ExtData V) (x y : V) {i : ℕ}
    (hi : i ≤ depth (exH P l) (exX P l) y) :
    (fdEarSeq P l a x y)[i]? =
      some ((fun z => (a.1 z).getD z)^[depth (exH P l) (exX P l) y - i] y) := by
  rw [fdEarSeq, List.getElem?_append_left (by rw [List.length_reverse, fd_arm_length]; omega),
    fore_walk_rev_get _ _ _ hi]

/-- The arm of `x` part of the ear interior. -/
lemma fore_walk_seq_right (a : ExtData V) (x y : V) {i : ℕ}
    (hi : i ≤ depth (exH P l) (exX P l) x) :
    (fdEarSeq P l a x y)[depth (exH P l) (exX P l) y + 1 + i]? =
      some ((fun z => (a.1 z).getD z)^[i] x) := by
  rw [fdEarSeq, List.getElem?_append_right (by rw [List.length_reverse, fd_arm_length]; omega),
    List.length_reverse, fd_arm_length, Nat.add_sub_cancel_left, fore_walk_arm_get _ _ _ hi]

lemma fore_walk_ext_zero (a : ExtData V) (x y : V) :
    (fdEarExt P l a x y)[0]? = some (a.2 (treeRoot (exH P l) (exX P l) a.1 y)) := rfl

lemma fore_walk_ext_succ (a : ExtData V) (x y : V) {i : ℕ}
    (hi : i < depth (exH P l) (exX P l) x + depth (exH P l) (exX P l) y + 2) :
    (fdEarExt P l a x y)[i + 1]? = (fdEarSeq P l a x y)[i]? := by
  rw [fdEarExt, List.getElem?_cons_succ,
    List.getElem?_append_left (by rw [fore_walk_seq_length]; exact hi)]

lemma fore_walk_ext_last (a : ExtData V) (x y : V) :
    (fdEarExt P l a x y)[depth (exH P l) (exX P l) x + depth (exH P l) (exX P l) y + 2 + 1]? =
      some (a.2 (treeRoot (exH P l) (exX P l) a.1 x)) := by
  rw [fdEarExt, List.getElem?_cons_succ,
    List.getElem?_append_right (by rw [fore_walk_seq_length]), fore_walk_seq_length, Nat.sub_self]
  rfl

/-- **The test walk** from `w`: down the arm of `ỹ` (`k` steps), across `f = s(ỹ, ỹ')`, up the arm
of `ỹ'` and to the pivot of its tree (forest.md §2.1 ¶2: "From `w`, follow the tree to `y`, take `f`,
then follow the tree and assignment to a pivot `v_k`"). -/
noncomputable def fore_walk_gamma (par : V → Option V) (asg : V → V) (k : ℕ) (yt yt' : V) :
    List V :=
  (fdArm par k yt).reverse ++
    (fdArm par (depth (exH P l) (exX P l) yt') yt' ++
      [asg (treeRoot (exH P l) (exX P l) par yt')])

/-- **The witness walk, orientation free.** For a chord `s(x̃, o)`, a chord `f = s(ỹ, ỹ') ≠ s(x̃, o)`
and the common ancestor `w = up^[kx] x̃ = up^[ky] ỹ` at depth `δ` with distinct children (the
conclusion of [FD-CONN]): the test walk `γ` and the `G[S]`-walk `x̃ ↑ w` then `γ`. -/
lemma fore_walk_wit {par : V → Option V} {asg : V → V}
    (hpar : IsBFSForest (exH P l) (exX P l) par)
    (hasg : IsAssignment P.GS l.toFinset (exX P l) asg)
    {xt o yt yt' : V} {δ kx ky : ℕ}
    (hxo : s(xt, o) ∈ chords (exH P l) (exX P l) par)
    (hf : s(yt, yt') ∈ chords (exH P l) (exX P l) par) (hfe : s(yt, yt') ≠ s(xt, o))
    (hkx : kx + δ = depth (exH P l) (exX P l) xt) (hky : ky + δ = depth (exH P l) (exX P l) yt)
    (hw : (fun z => (par z).getD z)^[kx] xt = (fun z => (par z).getD z)^[ky] yt)
    (hlow : 0 < kx → 0 < ky →
      (fun z => (par z).getD z)^[kx - 1] xt ≠ (fun z => (par z).getD z)^[ky - 1] yt) :
    ∃ γ : List V, γ.head? = some ((fun z => (par z).getD z)^[kx] xt) ∧ NBChain P.GS γ ∧
      γ.length = ky + depth (exH P l) (exX P l) yt' + 3 ∧
      depth (exH P l) (exX P l) yt' ≤ ky + δ + 1 ∧
      (∃ u, γ[1]? = some u ∧ u ∉ l.toFinset ∧
        (0 < kx → u ≠ (fun z => (par z).getD z)^[kx - 1] xt) ∧ (kx = 0 → u ≠ o) ∧
        (0 < δ → u ≠ (fun z => (par z).getD z)^[kx + 1] xt)) ∧
      ∃ v ∈ l, γ.getLast? = some v ∧ ∃ W : P.GS.Walk xt v, W.length = kx + (γ.length - 1) := by
  obtain ⟨hxo_adj, hxtr, hor, hpxo, hpox⟩ := same_charged_chord hxo
  obtain ⟨hyy, hytr, hyt'r, hpyy, hpyy'⟩ := same_charged_chord hf
  have hdy' : depth (exH P l) (exX P l) yt' ≤ ky + δ + 1 := by
    have := fd_depth_adj_le hytr hyy.symm
    omega
  have hnot : ∀ u, Rooted (exH P l) (exX P l) u → u ∉ l.toFinset :=
    fun u hu => same_charged_rooted_not_mem P l hu
  obtain ⟨hAch, hAnd, hAmem⟩ := fore_walk_arm_part hpar hytr (k := ky) (by omega)
  obtain ⟨hBlen, hBch, hBnd, hBlast, hBX, hBmem⟩ := fd_arm_spec hpar _ yt' hyt'r rfl
  have hvl : asg (treeRoot (exH P l) (exX P l) par yt') ∈ l.toFinset := (hasg _ hBX).1
  have hvadj : P.GS.Adj (asg (treeRoot (exH P l) (exX P l) par yt'))
      (treeRoot (exH P l) (exX P l) par yt') := (hasg _ hBX).2
  have hAlen : (fdArm par ky yt).reverse.length = ky + 1 := by
    rw [List.length_reverse, fd_arm_length]
  have hB0 : (fdArm par (depth (exH P l) (exX P l) yt') yt' ++
      [asg (treeRoot (exH P l) (exX P l) par yt')])[0]? = some yt' := by
    rw [List.getElem?_append_left (by rw [fd_arm_length]; omega),
      fore_walk_arm_get _ _ _ (Nat.zero_le _)]
    rfl
  have hB1 : ∀ b, (fdArm par (depth (exH P l) (exX P l) yt') yt' ++
      [asg (treeRoot (exH P l) (exX P l) par yt')])[1]? = some b → b ≠ yt := by
    intro b hb
    rcases Nat.eq_zero_or_pos (depth (exH P l) (exX P l) yt') with h0 | h0
    · rw [List.getElem?_append_right (by rw [fd_arm_length]; omega), fd_arm_length, h0] at hb
      simp only [Nat.zero_add, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hb
      intro hby
      rw [← hb] at hby
      exact hnot yt hytr (hby ▸ hvl)
    · rw [List.getElem?_append_left (by rw [fd_arm_length]; omega),
        fore_walk_arm_get _ _ _ h0] at hb
      obtain ⟨h1, -, -⟩ := fore_walk_step0 hpar hyt'r h0
      intro hby
      apply hpyy'
      rw [h1, ← hby, ← Option.some.inj hb]
      rfl
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = fore_walk_gamma P l par asg ky yt yt' := ⟨_, rfl⟩
  have hγhead : γ.head? = some ((fun z => (par z).getD z)^[kx] xt) := by
    rw [hγ, fore_walk_gamma, List.head?_eq_getElem?,
      List.getElem?_append_left (by rw [hAlen]; omega), fore_walk_rev_get _ _ _ (Nat.zero_le _),
      Nat.sub_zero, hw]
  have hγlen : γ.length = ky + depth (exH P l) (exX P l) yt' + 3 := by
    rw [hγ, fore_walk_gamma]
    simp only [List.length_append, List.length_reverse, fd_arm_length, List.length_singleton]
    omega
  have hγlast : γ.getLast? = some (asg (treeRoot (exH P l) (exX P l) par yt')) := by
    rw [hγ, fore_walk_gamma]
    simp
  have hγch : γ.IsChain P.GS.Adj := by
    rw [hγ, fore_walk_gamma, List.isChain_append, List.isChain_append]
    refine ⟨List.isChain_reverse.2 (hAch.imp fun a b h => h.1.symm),
      ⟨hBch.imp fun a b h => h.1, List.isChain_singleton _, ?_⟩, ?_⟩
    · intro a ha b hb
      rw [hBlast] at ha
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha hb
      subst ha hb
      exact hvadj.symm
    · intro a ha b hb
      rw [List.getLast?_reverse, List.head?_eq_getElem?,
        fore_walk_arm_get _ _ _ (Nat.zero_le _)] at ha
      rw [List.head?_eq_getElem?, hB0] at hb
      simp only [Option.mem_def, Option.some.injEq] at ha hb
      subst ha hb
      exact hyy.1
  have hγnb : ∀ (k : ℕ) (b : V), γ[k]? = some b → γ[k + 2]? ≠ some b := by
    rw [hγ, fore_walk_gamma]
    apply fore_walk_nb_append (List.nodup_reverse.2 hAnd)
    · rw [List.nodup_append]
      refine ⟨hBnd, List.nodup_singleton _, ?_⟩
      intro a ha b hb hab
      rw [List.mem_singleton] at hb
      subst hb
      exact hnot a (hBmem a ha).1 (by rw [hab]; exact hvl)
    · intro b h2 hb
      rw [hAlen] at h2 hb
      rw [hB0]
      have e : ky + 1 - 2 = ky - 1 := by omega
      rw [e, fore_walk_rev_get _ _ _ (by omega)] at hb
      have e2 : ky - (ky - 1) = 1 := by omega
      rw [e2] at hb
      obtain ⟨h1, -, -⟩ := fore_walk_step0 hpar hytr (by omega)
      intro hyb
      apply hpyy
      rw [h1, Option.some.inj hyb, ← Option.some.inj hb]
      rfl
    · intro b hb hb1
      rw [hAlen, Nat.add_sub_cancel, fore_walk_rev_get _ _ _ le_rfl, Nat.sub_self] at hb
      exact hB1 b hb1 (Option.some.inj hb).symm
  have hγ1 : ∃ u, γ[1]? = some u ∧ u ∉ l.toFinset ∧
      (0 < kx → u ≠ (fun z => (par z).getD z)^[kx - 1] xt) ∧ (kx = 0 → u ≠ o) ∧
      (0 < δ → u ≠ (fun z => (par z).getD z)^[kx + 1] xt) := by
    rcases Nat.eq_zero_or_pos ky with hk0 | hk0
    · refine ⟨yt', ?_, hnot yt' hyt'r, ?_, ?_, ?_⟩
      · rw [hγ, fore_walk_gamma, List.getElem?_append_right (by rw [hAlen]; omega), hAlen]
        have e : 1 - (ky + 1) = 0 := by omega
        rw [e, hB0]
      · intro hkx0 heq
        obtain ⟨h1, -⟩ := fore_walk_iter_step hpar hxtr (q := kx - 1) (by omega)
        apply hpyy'
        rw [heq, h1]
        have e : kx - 1 + 1 = kx := by omega
        rw [e, hw, hk0]
        rfl
      · intro hkx0 heq
        apply hfe
        have hxy : xt = yt := by
          have h' := hw
          rw [hkx0, hk0] at h'
          exact h'
        rw [heq, hxy]
      · intro hδ heq
        obtain ⟨h1, -, -⟩ := fore_walk_step0 hpar hytr (by omega)
        apply hpyy
        rw [h1, heq, Function.iterate_succ_apply', hw, hk0]
        rfl
    · obtain ⟨hu_r, hu_d⟩ := fore_walk_iter hpar hytr (q := ky - 1) (by omega)
      obtain ⟨hu_p, -⟩ := fore_walk_iter_step hpar hytr (q := ky - 1) (by omega)
      refine ⟨_, ?_, hnot _ hu_r, ?_, ?_, ?_⟩
      · rw [hγ, fore_walk_gamma, List.getElem?_append_left (by rw [hAlen]; omega),
          fore_walk_rev_get par ky yt hk0]
      · intro hkx0
        exact (hlow hkx0 hk0).symm
      · intro hkx0 heq
        apply hpox
        rw [← heq, hu_p]
        have e : ky - 1 + 1 = ky := by omega
        rw [e, ← hw, hkx0]
        rfl
      · intro hδ heq
        obtain ⟨-, hd2⟩ := fore_walk_iter hpar hxtr (q := kx + 1) (by omega)
        have := congrArg (depth (exH P l) (exX P l)) heq
        omega
  obtain ⟨hXch, -, -⟩ := fore_walk_arm_part hpar hxtr (k := kx) (by omega)
  have hXhead : (fdArm par kx xt).head? = some xt := by
    rw [List.head?_eq_getElem?, fore_walk_arm_get _ _ _ (Nat.zero_le _)]
    rfl
  have hXlast : (fdArm par kx xt).getLast? = some ((fun z => (par z).getD z)^[kx] xt) := by
    rw [List.getLast?_eq_getElem?, fd_arm_length, Nat.add_sub_cancel,
      fore_walk_arm_get _ _ _ le_rfl]
  obtain ⟨W1, hW1⟩ := fore_walk_walk_of_chain hXch hXhead hXlast
  obtain ⟨W2, hW2⟩ := fore_walk_walk_of_chain hγch hγhead hγlast
  refine ⟨γ, hγhead, ⟨hγch, hγnb⟩, hγlen, hdy', hγ1, _, List.mem_toFinset.1 hvl, hγlast,
    (W1.mapLe (ext_full_le P l.toFinset)).append W2, ?_⟩
  rw [Walk.length_append, Walk.length_mapLe, hW1, hW2, fd_arm_length]
  omega

/-- **Case `x̃ = x`**: position `q = r(y) + 1 + (r(x) - δ)` (on the arm of `x`). -/
lemma fore_walk_caseX (a : ExtData V) (hpar : IsBFSForest (exH P l) (exX P l) a.1)
    (hasg : IsAssignment P.GS l.toFinset (exX P l) a.2) {h : ℕ} {x y yt yt' : V} {δ : ℕ}
    (hc : s(x, y) ∈ chords (exH P l) (exX P l) a.1)
    (hf : s(yt, yt') ∈ chords (exH P l) (exX P l) a.1) (hfe : s(yt, yt') ≠ s(x, y))
    (hδx : δ ≤ depth (exH P l) (exX P l) x) (hδy : δ ≤ depth (exH P l) (exX P l) yt)
    (hdist : depth (exH P l) (exX P l) x - δ + (depth (exH P l) (exX P l) yt - δ) ≤ h)
    (hw : (fun z => (a.1 z).getD z)^[depth (exH P l) (exX P l) x - δ] x =
      (fun z => (a.1 z).getD z)^[depth (exH P l) (exX P l) yt - δ] yt)
    (hlow : δ < depth (exH P l) (exX P l) x → δ < depth (exH P l) (exX P l) yt →
      (fun z => (a.1 z).getD z)^[depth (exH P l) (exX P l) x - δ - 1] x ≠
        (fun z => (a.1 z).getD z)^[depth (exH P l) (exX P l) yt - δ - 1] yt) :
    FdWitWalk P l a h x y := by
  obtain ⟨hxy, hxr, hyr, -, -⟩ := same_charged_chord hc
  have hd1 := fd_depth_adj_le hyr hxy
  have hd2 := fd_depth_adj_le hxr hxy.symm
  obtain ⟨γ, hhead, hnb, hlen, hdy', ⟨u, hu1, hul, hc1, hc2, hc3⟩, v, hvl, hlast, W, hW⟩ :=
    fore_walk_wit P l hpar hasg (o := y) (δ := δ) (kx := depth (exH P l) (exX P l) x - δ)
      (ky := depth (exH P l) (exX P l) yt - δ) hc hf hfe (by omega) (by omega) hw
      (fun h1 h2 => hlow (by omega) (by omega))
  refine ⟨depth (exH P l) (exX P l) y + 1 + (depth (exH P l) (exX P l) x - δ), γ, by omega,
    by omega, by omega, ?_, hnb, by omega, by omega, ?_, ?_, v, hvl, hlast, x,
    Sym2.mem_mk_left x y, W, by omega⟩
  · rw [hhead, fore_walk_seq_right P l a x y (Nat.sub_le _ _)]
  · rw [hu1]
    rcases Nat.eq_zero_or_pos (depth (exH P l) (exX P l) x - δ) with hk | hk
    · have e : depth (exH P l) (exX P l) y + 1 + (depth (exH P l) (exX P l) x - δ) =
          depth (exH P l) (exX P l) y + 1 := by omega
      rw [e, fore_walk_ext_succ P l a x y (by omega), fore_walk_seq_left P l a x y le_rfl,
        Nat.sub_self]
      exact fun h' => hc2 hk (Option.some.inj h')
    · have e : depth (exH P l) (exX P l) y + 1 + (depth (exH P l) (exX P l) x - δ) =
          depth (exH P l) (exX P l) y + 1 + (depth (exH P l) (exX P l) x - δ - 1) + 1 := by
        omega
      rw [e, fore_walk_ext_succ P l a x y (by omega), fore_walk_seq_right P l a x y (by omega)]
      exact fun h' => hc1 hk (Option.some.inj h')
  · rw [hu1]
    rcases Nat.eq_zero_or_pos δ with hδ | hδ
    · have e : depth (exH P l) (exX P l) y + 1 + (depth (exH P l) (exX P l) x - δ) + 2 =
          depth (exH P l) (exX P l) x + depth (exH P l) (exX P l) y + 2 + 1 := by omega
      rw [e, fore_walk_ext_last]
      intro h'
      exact hul (by rw [Option.some.inj h']; exact (hasg _ (same_charged_root_mem hpar hxr)).1)
    · have e : depth (exH P l) (exX P l) y + 1 + (depth (exH P l) (exX P l) x - δ) + 2 =
          depth (exH P l) (exX P l) y + 1 + (depth (exH P l) (exX P l) x - δ + 1) + 1 := by
        omega
      rw [e, fore_walk_ext_succ P l a x y (by omega), fore_walk_seq_right P l a x y (by omega)]
      exact fun h' => hc3 hδ (Option.some.inj h')

/-- **Case `x̃ = y`**: position `q = δ` (on the arm of `y`). -/
lemma fore_walk_caseY (a : ExtData V) (hpar : IsBFSForest (exH P l) (exX P l) a.1)
    (hasg : IsAssignment P.GS l.toFinset (exX P l) a.2) {h : ℕ} {x y yt yt' : V} {δ : ℕ}
    (hc : s(x, y) ∈ chords (exH P l) (exX P l) a.1)
    (hf : s(yt, yt') ∈ chords (exH P l) (exX P l) a.1) (hfe : s(yt, yt') ≠ s(x, y))
    (hδx : δ ≤ depth (exH P l) (exX P l) y) (hδy : δ ≤ depth (exH P l) (exX P l) yt)
    (hdist : depth (exH P l) (exX P l) y - δ + (depth (exH P l) (exX P l) yt - δ) ≤ h)
    (hw : (fun z => (a.1 z).getD z)^[depth (exH P l) (exX P l) y - δ] y =
      (fun z => (a.1 z).getD z)^[depth (exH P l) (exX P l) yt - δ] yt)
    (hlow : δ < depth (exH P l) (exX P l) y → δ < depth (exH P l) (exX P l) yt →
      (fun z => (a.1 z).getD z)^[depth (exH P l) (exX P l) y - δ - 1] y ≠
        (fun z => (a.1 z).getD z)^[depth (exH P l) (exX P l) yt - δ - 1] yt) :
    FdWitWalk P l a h x y := by
  obtain ⟨hxy, hxr, hyr, -, -⟩ := same_charged_chord hc
  have hd1 := fd_depth_adj_le hyr hxy
  have hd2 := fd_depth_adj_le hxr hxy.symm
  have hc' : s(y, x) ∈ chords (exH P l) (exX P l) a.1 := by
    rw [Sym2.eq_swap]
    exact hc
  have hfe' : s(yt, yt') ≠ s(y, x) := by
    rw [Sym2.eq_swap (a := y)]
    exact hfe
  obtain ⟨γ, hhead, hnb, hlen, hdy', ⟨u, hu1, hul, hc1, hc2, hc3⟩, v, hvl, hlast, W, hW⟩ :=
    fore_walk_wit P l hpar hasg (o := x) (δ := δ) (kx := depth (exH P l) (exX P l) y - δ)
      (ky := depth (exH P l) (exX P l) yt - δ) hc' hf hfe' (by omega) (by omega) hw
      (fun h1 h2 => hlow (by omega) (by omega))
  refine ⟨δ, γ, by omega, by omega, by omega, ?_, hnb, by omega, by omega, ?_, ?_, v, hvl, hlast,
    y, Sym2.mem_mk_right x y, W, by omega⟩
  · rw [hhead, fore_walk_seq_left P l a x y hδx]
  · rw [hu1]
    rcases Nat.eq_zero_or_pos δ with hδ | hδ
    · rw [hδ, fore_walk_ext_zero]
      intro h'
      exact hul (by rw [Option.some.inj h']; exact (hasg _ (same_charged_root_mem hpar hyr)).1)
    · have e : δ = (δ - 1) + 1 := by omega
      rw [e, fore_walk_ext_succ P l a x y (by omega), fore_walk_seq_left P l a x y (by omega)]
      have e2 : depth (exH P l) (exX P l) y - (δ - 1) = depth (exH P l) (exX P l) y - δ + 1 := by
        omega
      rw [e2]
      exact fun h' => hc3 hδ (Option.some.inj h')
  · rw [hu1]
    rcases Nat.eq_zero_or_pos (depth (exH P l) (exX P l) y - δ) with hk | hk
    · have e : δ + 2 = depth (exH P l) (exX P l) y + 1 + 0 + 1 := by omega
      rw [e, fore_walk_ext_succ P l a x y (by omega),
        fore_walk_seq_right P l a x y (Nat.zero_le _)]
      exact fun h' => hc2 hk (Option.some.inj h')
    · have e : δ + 2 = (δ + 1) + 1 := rfl
      rw [e, fore_walk_ext_succ P l a x y (by omega), fore_walk_seq_left P l a x y (by omega)]
      have e2 : depth (exH P l) (exX P l) y - (δ + 1) = depth (exH P l) (exX P l) y - δ - 1 := by
        omega
      rw [e2]
      exact fun h' => hc1 hk (Option.some.inj h')

end fwExt

/-- **[FD-WALK]** forest.md §2.1 ¶2: "It lies on the ear within `h+1` of its middle edge. From `w`,
follow the tree to `y`, take `f`, then follow the tree and assignment to a pivot `v_k`. This gives a
nonbacktracking walk of length at most `N/2+C_0h` whose first edge is different from both edges of
the ear at `w`." Proved from [FD-CONN] (`H_fore_conn`, the only `may_assume` input). -/
theorem fore_walk {d : ℕ} (hd : 2 ≤ d) (H_fore_conn : ForeConnStmt) : ForeWalkStmt d := by
  intro V _ _ P l hl a ha h hh x y hc hcr htr
  obtain ⟨hpar, hasg⟩ := ha
  obtain ⟨xt, yt, yt', δ, hxt, hf, hfe, hδx, hδy, hdist, hw, hlow⟩ :=
    H_fore_conn V (exH P l) (exX P l) a.1 hpar h s(x, y) hc hcr
  rcases Sym2.mem_iff.1 hxt with rfl | rfl
  · exact fore_walk_caseX P l a hpar hasg hc hf hfe hδx hδy hdist hw hlow
  · exact fore_walk_caseY P l a hpar hasg hc hf hfe hδx hδy hdist hw hlow

end N

open N

/-- **[FD-WALK]**, restated with the frozen template type (plus the `may_assume` hypothesis
[FD-CONN]). forest.md §2.1 ¶2: "From `w`, follow the tree to `y`, take `f`, then follow the tree and
assignment to a pivot `v_k`. This gives a nonbacktracking walk of length at most `N/2+C_0h` whose
first edge is different from both edges of the ear at `w`." -/
theorem fore_walk_proof {d : ℕ} (hd : 2 ≤ d) (H_fore_conn : ForeConnStmt) : ForeWalkStmt d :=
  N.fore_walk hd H_fore_conn

end SCForest
end CritFPTAS
