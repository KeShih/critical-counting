import CritFPTAS.SCForestForeBase

/-!
# SC-FOREST [F-FORE]: definitions and frozen sub-statements of `ForeDetStmt` (round 2, sorry-free)

Design report: `formalization/reports/SCFOREST-design.md` §15 (round-2 plan). This module splits the
deterministic half `ForeDetStmt` of [F-FORE] (`SCForestForeBase.lean`) into five frozen
sub-statements, one per round-2 node, and supplies the shared forest tools.

## 1–3. Forest tools (public copies, round-2 planner)

Breadth-first forests (depths, arms `fdArm`, `fd_arm_spec`), the ear `fdEar` of a different-owner
chord (`fd_ear_inj`, `fd_ear_spec`) and live lists (`fd_live_mem_S`, `fd_live_length_le`). These are
**verbatim copies** of the `private` lemmas of the proved node file `SCForestN_short_charged.lean`
(sections 1–2 and the first two lemmas of section 3), renamed with the prefix `fd`/`fd_` and made
public so that every sub-node can use them (private lemmas cannot be reused across files; report
§12.x [F-FORE] FD-1). `fdEar` is definitionally the `ear` of that file.

## 4. Positions in arms and ears (new): `fd_arm_length`, `fd_arm_getElem?`, `fd_ear_reverse`,
`fd_ear_length`.

## 5. Objects of the split (new definitions)

* `fdEarF P l a x y` / `fdEarR P l a x y`: the forward and reversed stopped paths of the chord
  `s(x, y)` oriented `ownIdx x < ownIdx y`.
* `FdPassF`, `FdPassR`: success at the own departure (forward; reversed with removed vertex `v_t`).
* `FdCntF`, `FdCntR`: the chord's stopped path is a *counted* success at its own departure.
* `FdLast`: the chord meets a tree assigned to the newest pivot.
* `FdF7Wit`: the (F7) witness of an unpaid ear.

## 6. The five frozen sub-statements (round-2 nodes)

| label | proposition | node theorem (`CritFPTAS.SCForest.N`) |
|---|---|---|
| [FD-CLASS] | `ForeClassStmt d` | `fore_class (hd : 2 ≤ d) : ForeClassStmt d` |
| [FD-F7] | `ForeF7Stmt d` | `fore_f7 (hd : 2 ≤ d) : ForeF7Stmt d` |
| [FD-PAID] | `ForePaidStmt d` | `fore_paid (hd : 2 ≤ d) : ForePaidStmt d` |
| [FD-SUM] | `ForeSumStmt d` | `fore_sum (hd : 2 ≤ d) : ForeSumStmt d` |
| [FD-LAST] | `ForeLastStmt d` | `fore_last (hd : 2 ≤ d) : ForeLastStmt d` |

[FD-ASM] `fore_det (hd : 2 ≤ d) (H_fore_class …) (H_fore_f7 …) (H_fore_paid …) (H_fore_sum …)
(H_fore_last …) : ForeDetStmt d` combines them (constants `C₀ = 5`, `K₁ = 10`, `C₂ = 6`,
`ε = 1/20`, `C₃ = d⁴`, `C₄` of [FD-LAST], `C'` of [FD-SUM] at `C₀ = 5`, `A₀ = 510`).

Every proposition here is a closed statement on concrete objects (fixed definitions), constants
first; none mentions a charge or a probability; each is to be proved, never assumed (the final
assembly discharges every `H_…` hypothesis with a proved node).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS
namespace SCForest
namespace N

open Finset Walks SimpleGraph SCGreen

/-! ## 1. Breadth-first forests: depths and arms (generic graph `H`, root set `X`) -/

section bfs

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {X : Finset V}

lemma fd_depth_spec {x : V} (hx : Rooted H X x) :
    ∃ i ∈ X, ∃ p : H.Walk x i, p.length = depth H X x := by
  obtain ⟨i₀, hi₀, hr⟩ := hx
  have hne : {r : ℕ | ∃ i ∈ X, ∃ p : H.Walk x i, p.length = r}.Nonempty :=
    ⟨_, i₀, hi₀, hr.some, rfl⟩
  exact Nat.sInf_mem hne

lemma fd_depth_le_walk {x i : V} (hi : i ∈ X) (p : H.Walk x i) : depth H X x ≤ p.length :=
  Nat.sInf_le ⟨i, hi, p, rfl⟩

lemma fd_depth_mem {i : V} (hi : i ∈ X) : depth H X i = 0 :=
  Nat.eq_zero_of_le_zero (fd_depth_le_walk hi Walk.nil)

lemma fd_mem_of_depth_zero {x : V} (hx : Rooted H X x) (h0 : depth H X x = 0) : x ∈ X := by
  obtain ⟨i, hi, p, hp⟩ := fd_depth_spec hx
  rw [h0] at hp
  have := Walk.eq_of_length_eq_zero hp
  subst this
  exact hi

lemma fd_rooted_of_adj {x y : V} (hx : Rooted H X x) (hxy : H.Adj y x) : Rooted H X y := by
  obtain ⟨i, hi, hr⟩ := hx
  exact ⟨i, hi, hxy.reachable.trans hr⟩

/-- Adjacent vertices have depths differing by at most one. -/
lemma fd_depth_adj_le {x y : V} (hx : Rooted H X x) (hxy : H.Adj y x) :
    depth H X y ≤ depth H X x + 1 := by
  obtain ⟨i, hi, p, hp⟩ := fd_depth_spec hx
  have := fd_depth_le_walk hi (Walk.cons hxy p)
  simp only [Walk.length_cons] at this
  omega

/-- The arm `[x, par x, …]` with `k + 1` vertices (used with `k = r(x)`). -/
def fdArm (par : V → Option V) : ℕ → V → List V
  | 0, x => [x]
  | k + 1, x => x :: fdArm par k ((par x).getD x)

lemma fd_arm_cons (par : V → Option V) (k : ℕ) (x : V) : ∃ rest, fdArm par k x = x :: rest := by
  cases k <;> exact ⟨_, rfl⟩

lemma fd_treeRoot_step {par : V → Option V} {x p : V} (hp : par x = some p)
    (hdep : depth H X p + 1 = depth H X x) :
    treeRoot H X par x = treeRoot H X par p := by
  unfold treeRoot
  rw [← hdep, Function.iterate_succ_apply]
  simp [hp]

/-- **Arms.** For a rooted `x` of depth `k`, the arm has `k+1` vertices, is a nodup `H`-chain ending
at `treeRoot x ∈ X`, and all its vertices are rooted, of depth `≤ k`, in the tree of `x`. -/
lemma fd_arm_spec {par : V → Option V} (hpar : IsBFSForest H X par) :
    ∀ (k : ℕ) (x : V), Rooted H X x → depth H X x = k →
      (fdArm par k x).length = k + 1 ∧ (fdArm par k x).IsChain H.Adj ∧ (fdArm par k x).Nodup ∧
      (fdArm par k x).getLast? = some (treeRoot H X par x) ∧ treeRoot H X par x ∈ X ∧
      (∀ v ∈ fdArm par k x, Rooted H X v ∧ treeRoot H X par v = treeRoot H X par x ∧
        depth H X v ≤ k)
  | 0, x, hx, h0 => by
    have hX : x ∈ X := fd_mem_of_depth_zero hx h0
    have htr : treeRoot H X par x = x := by simp [treeRoot, h0]
    refine ⟨rfl, List.isChain_singleton _, List.nodup_singleton _, by simp [fdArm, htr],
      by rw [htr]; exact hX, ?_⟩
    intro v hv
    simp only [fdArm, List.mem_singleton] at hv
    subst hv
    exact ⟨hx, rfl, h0.le⟩
  | k + 1, x, hx, hk => by
    have hxX : x ∉ X := fun h => by rw [fd_depth_mem h] at hk; omega
    obtain ⟨p, hp, hadj, hdep⟩ := (hpar x).1 ⟨hx, hxX⟩
    have hpr : Rooted H X p := fd_rooted_of_adj hx hadj.symm
    have hpk : depth H X p = k := by omega
    have htr := fd_treeRoot_step hp hdep
    obtain ⟨hlen, hch, hnd, hlast, hX, hmem⟩ := fd_arm_spec hpar k p hpr hpk
    have harm : fdArm par (k + 1) x = x :: fdArm par k p := by simp [fdArm, hp]
    obtain ⟨rest, hrest⟩ := fd_arm_cons par k p
    rw [harm]
    refine ⟨by simp [hlen], ?_, ?_, ?_, by rw [htr]; exact hX, ?_⟩
    · rw [hrest] at hch ⊢
      exact List.isChain_cons_cons.2 ⟨hadj, hch⟩
    · refine List.nodup_cons.2 ⟨fun hm => ?_, hnd⟩
      have := (hmem x hm).2.2
      omega
    · rw [hrest] at hlast ⊢
      rw [List.getLast?_cons_cons, hlast, htr]
    · intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · exact ⟨hx, rfl, hk.le⟩
      · obtain ⟨h1, h2, h3⟩ := hmem v hv
        exact ⟨h1, h2.trans htr.symm, by omega⟩

end bfs

/-! ## 2. The ear of a different-owner chord -/

section fdEar

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {X : Finset V}
  {par : V → Option V}

/-- The ear from the later owner: `(arm x).reverse ++ arm y ++ P_j` (newest first), i.e. the walk
`v_j → treeRoot y → ⋯ → y → x → ⋯ → treeRoot x` appended to the prefix `P_j`. -/
noncomputable def fdEar (H : SimpleGraph V) (X : Finset V) (par : V → Option V) (x y : V)
    (Pj : List V) : List V :=
  (fdArm par (depth H X x) x).reverse ++ (fdArm par (depth H X y) y ++ Pj)

/-- Two splittings of one list into tree-constant blocks with different trees coincide. -/
lemma fd_split_unique {α β : Type*} (f : α → β) {A B A' B' : List α} {a b a' b' : β}
    (hA : ∀ v ∈ A, f v = a) (hB : ∀ v ∈ B, f v = b) (hA' : ∀ v ∈ A', f v = a')
    (hB' : ∀ v ∈ B', f v = b') (hab : a ≠ b) (hab' : a' ≠ b') (hA0 : A ≠ []) (hA0' : A' ≠ [])
    (h : A ++ B = A' ++ B') : A = A' ∧ B = B' := by
  rcases List.append_eq_append_iff.1 h with ⟨c, hc1, hc2⟩ | ⟨c, hc1, hc2⟩
  · cases c with
    | nil => simp only [List.append_nil, List.nil_append] at hc1 hc2; exact ⟨hc1.symm, hc2⟩
    | cons v c =>
      exfalso
      obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil A hA0
      have h1 : f u = a := hA u hu
      have h2 : f u = a' := hA' u (by rw [hc1]; exact List.mem_append_left _ hu)
      have h3 : f v = b := hB v (by rw [hc2]; simp)
      have h4 : f v = a' := hA' v (by rw [hc1]; simp)
      exact hab (by rw [← h1, h2, ← h4, h3])
  · cases c with
    | nil => simp only [List.append_nil, List.nil_append] at hc1 hc2; exact ⟨hc1, hc2.symm⟩
    | cons v c =>
      exfalso
      obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil A' hA0'
      have h1 : f u = a' := hA' u hu
      have h2 : f u = a := hA u (by rw [hc1]; exact List.mem_append_left _ hu)
      have h3 : f v = b' := hB' v (by rw [hc2]; simp)
      have h4 : f v = a := hA v (by rw [hc1]; simp)
      exact hab' (by rw [← h1, h2, ← h4, h3])

/-- **Distinct chords give distinct ears.** -/
lemma fd_ear_inj (hpar : IsBFSForest H X par) {x y x' y' : V} (hx : Rooted H X x)
    (hy : Rooted H X y) (hx' : Rooted H X x') (hy' : Rooted H X y')
    (hne : treeRoot H X par x ≠ treeRoot H X par y)
    (hne' : treeRoot H X par x' ≠ treeRoot H X par y') {Pj : List V}
    (h : fdEar H X par x y Pj = fdEar H X par x' y' Pj) : x = x' ∧ y = y' := by
  obtain ⟨-, -, -, -, -, mx⟩ := fd_arm_spec hpar _ x hx rfl
  obtain ⟨-, -, -, -, -, my⟩ := fd_arm_spec hpar _ y hy rfl
  obtain ⟨-, -, -, -, -, mx'⟩ := fd_arm_spec hpar _ x' hx' rfl
  obtain ⟨-, -, -, -, -, my'⟩ := fd_arm_spec hpar _ y' hy' rfl
  obtain ⟨rx, hrx⟩ := fd_arm_cons par (depth H X x) x
  obtain ⟨ry, hry⟩ := fd_arm_cons par (depth H X y) y
  obtain ⟨rx', hrx'⟩ := fd_arm_cons par (depth H X x') x'
  obtain ⟨ry', hry'⟩ := fd_arm_cons par (depth H X y') y'
  have h1 : ((fdArm par (depth H X x) x).reverse ++ fdArm par (depth H X y) y) ++ Pj =
      ((fdArm par (depth H X x') x').reverse ++ fdArm par (depth H X y') y') ++ Pj := by
    simpa only [fdEar, List.append_assoc] using h
  have h2 := List.append_cancel_right h1
  obtain ⟨e1, e2⟩ := fd_split_unique (treeRoot H X par)
    (fun v hv => (mx v (List.mem_reverse.1 hv)).2.1) (fun v hv => (my v hv).2.1)
    (fun v hv => (mx' v (List.mem_reverse.1 hv)).2.1) (fun v hv => (my' v hv).2.1) hne hne'
    (by simp [hrx]) (by simp [hrx']) h2
  have e1' := List.reverse_injective e1
  rw [hrx, hrx'] at e1'
  rw [hry, hry'] at e2
  exact ⟨(List.cons.inj e1').1, (List.cons.inj e2).1⟩

/-- **The ear is a failing extension of `P_j`** ([EAR-TRAJ] hypotheses), of length
`r(x) + r(y) + 2 + |P_j|`. -/
lemma fd_ear_spec {d : ℕ} (P : DirectedProblem V d) (hpar : IsBFSForest H X par)
    (hHG : ∀ a b, H.Adj a b → P.GS.Adj a b) (vs : List V) (hout : ∀ v, Rooted H X v → v ∉ vs)
    (asg : V → V) (hasg : ∀ i ∈ X, asg i ∈ vs ∧ P.GS.Adj (asg i) i)
    {x y : V} (hxy : H.Adj x y) (hx : Rooted H X x) (hy : Rooted H X y)
    (hne : treeRoot H X par x ≠ treeRoot H X par y)
    {Pj : List V} (hPj : IsLive P.GS P.root Pj) (hsub : ∀ v ∈ Pj, v ∈ vs)
    (hhead : Pj.head? = some (asg (treeRoot H X par y)))
    (hz : asg (treeRoot H X par x) ∈ Pj) :
    fdEar H X par x y Pj ∈ liveSet P.GS P.root ∧ Pj <:+ fdEar H X par x y Pj ∧
      asg (treeRoot H X par x) ∈ fdEar H X par x y Pj ∧
      (∀ v, (fdEar H X par x y Pj).head? = some v → P.GS.Adj v (asg (treeRoot H X par x))) ∧
      (fdEar H X par x y Pj).tail.head? ≠ some (asg (treeRoot H X par x)) ∧
      (fdEar H X par x y Pj).length = depth H X x + depth H X y + 2 + Pj.length := by
  obtain ⟨lx, cx, nx, gx, Xx, mx⟩ := fd_arm_spec hpar _ x hx rfl
  obtain ⟨ly, cy, ny, gy, Xy, my⟩ := fd_arm_spec hpar _ y hy rfl
  obtain ⟨rx, hrx⟩ := fd_arm_cons par (depth H X x) x
  obtain ⟨ry, hry⟩ := fd_arm_cons par (depth H X y) y
  have hσ : fdEar H X par x y Pj =
      (fdArm par (depth H X x) x).reverse ++ (fdArm par (depth H X y) y ++ Pj) := rfl
  have hA0 : (fdArm par (depth H X x) x).reverse ≠ [] := by simp [hrx]
  have hPj0 : Pj ≠ [] := by intro h; rw [h] at hhead; simp at hhead
  obtain ⟨hPlast, hPnd, hPch⟩ := hPj
  have hAout : ∀ v ∈ fdArm par (depth H X x) x, v ∉ vs := fun v hv => hout v (mx v hv).1
  have hBout : ∀ v ∈ fdArm par (depth H X y) y, v ∉ vs := fun v hv => hout v (my v hv).1
  have hzvs : asg (treeRoot H X par x) ∈ vs := hsub _ hz
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Walks.mem_liveSet]
    refine ⟨?_, ?_, ?_⟩
    · rw [hσ, List.getLast?_append_of_ne_nil _ (by simp [hPj0]),
        List.getLast?_append_of_ne_nil _ hPj0, hPlast]
    · rw [hσ, List.nodup_append, List.nodup_append]
      refine ⟨List.nodup_reverse.2 nx, ⟨ny, hPnd, ?_⟩, ?_⟩
      · intro a ha b hb hab
        subst hab
        exact hBout a ha (hsub a hb)
      · intro a ha b hb hab
        subst hab
        rw [List.mem_reverse] at ha
        rcases List.mem_append.1 hb with hb | hb
        · exact hne (((mx a ha).2.1).symm.trans ((my a hb).2.1))
        · exact hAout a ha (hsub a hb)
    · rw [hσ, List.isChain_append, List.isChain_append]
      refine ⟨?_, ⟨cy.imp (fun a b h => hHG a b h), hPch, ?_⟩, ?_⟩
      · rw [List.isChain_reverse]
        exact cx.imp (fun a b h => (hHG a b h).symm)
      · intro a ha b hb
        rw [gy] at ha
        rw [hhead] at hb
        simp only [Option.mem_def, Option.some.injEq] at ha hb
        subst ha hb
        exact (hasg _ Xy).2.symm
      · intro a ha b hb
        rw [List.getLast?_reverse, hrx] at ha
        rw [List.head?_append, hry] at hb
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq, Option.some_or] at ha hb
        subst ha hb
        exact hHG _ _ hxy
  · rw [hσ, ← List.append_assoc]
    exact List.suffix_append _ _
  · rw [hσ]
    exact List.mem_append_right _ (List.mem_append_right _ hz)
  · intro v hv
    rw [hσ, List.head?_append, List.head?_reverse, gx] at hv
    simp only [Option.some_or, Option.some.injEq] at hv
    subst hv
    exact (hasg _ Xx).2.symm
  · intro hv
    rw [hσ, List.tail_append_of_ne_nil hA0, List.head?_append] at hv
    cases hT : (fdArm par (depth H X x) x).reverse.tail with
    | nil =>
      rw [hT, hry] at hv
      simp only [List.head?_nil, List.cons_append, List.head?_cons, Option.none_or,
        Option.some.injEq] at hv
      exact hBout y (by rw [hry]; exact List.mem_cons_self) (hv ▸ hzvs)
    | cons a rest =>
      rw [hT] at hv
      simp only [List.head?_cons, Option.some_or, Option.some.injEq] at hv
      have ha : a ∈ (fdArm par (depth H X x) x).reverse :=
        List.mem_of_mem_tail (by rw [hT]; exact List.mem_cons_self)
      exact hAout a (List.mem_reverse.1 ha) (hv ▸ hzvs)
  · rw [hσ]
    simp only [List.length_append, List.length_reverse, lx, ly]
    omega

end fdEar

section walk

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

lemma fd_live_mem_S (P : DirectedProblem V d) : ∀ (σ : List V), σ.IsChain P.GS.Adj →
    σ.getLast? = some P.root → ∀ v ∈ σ, v ∈ P.S
  | [], _, _, v, hv => by simp at hv
  | [a], _, hl, v, hv => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    simp only [List.mem_singleton] at hv
    rw [hv, hl]
    exact P.root_mem
  | a :: b :: rest, hc, hl, v, hv => by
    rw [List.isChain_cons_cons] at hc
    rw [List.getLast?_cons_cons] at hl
    rcases List.mem_cons.1 hv with rfl | hv
    · exact hc.1.2.1
    · exact fd_live_mem_S P (b :: rest) hc.2 hl v hv

/-- A live list of `G[S]` has at most `|S|` vertices. -/
lemma fd_live_length_le (P : DirectedProblem V d) {σ : List V}
    (hσ : IsLive P.GS P.root σ) : σ.length ≤ P.S.card := by
  have hsub : ∀ v ∈ σ, v ∈ P.S := fd_live_mem_S P σ hσ.2.2 hσ.1
  rw [← List.toFinset_card_of_nodup hσ.2.1]
  exact Finset.card_le_card (fun v hv => hsub v (List.mem_toFinset.1 hv))


end walk

/-! ## 4. Arms and ears: positions (new, round-2 planner) -/

section positions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The arm has `k + 1` vertices. -/
lemma fd_arm_length (par : V → Option V) : ∀ (k : ℕ) (x : V), (fdArm par k x).length = k + 1
  | 0, _ => rfl
  | k + 1, x => by simp [fdArm, fd_arm_length par k]

/-- The `i`-th vertex of the arm is the `i`-th iterated parent. -/
lemma fd_arm_getElem? (par : V → Option V) : ∀ (k : ℕ) (x : V) (i : ℕ),
    (fdArm par k x)[i]? = if i ≤ k then some ((fun z => (par z).getD z)^[i] x) else none
  | 0, x, 0 => by simp [fdArm]
  | 0, x, i + 1 => by simp [fdArm]
  | k + 1, x, 0 => by simp [fdArm]
  | k + 1, x, i + 1 => by
    rw [fdArm, List.getElem?_cons_succ, fd_arm_getElem? par k _ i, Function.iterate_succ_apply]
    by_cases hik : i ≤ k
    · rw [if_pos hik, if_pos (by omega)]
    · rw [if_neg hik, if_neg (by omega)]

/-- The chronological order of an ear: the base `τ` (oldest first), then the arm of `y` from its root
up to `y`, then the arm of `x` from `x` down to its root. -/
lemma fd_ear_reverse (H : SimpleGraph V) (X : Finset V) (par : V → Option V) (x y : V)
    (τ : List V) :
    (fdEar H X par x y τ).reverse =
      τ.reverse ++ ((fdArm par (depth H X y) y).reverse ++ fdArm par (depth H X x) x) := by
  simp [fdEar, List.reverse_append, List.append_assoc]

/-- The length of an ear. -/
lemma fd_ear_length (H : SimpleGraph V) (X : Finset V) (par : V → Option V) (x y : V)
    (τ : List V) :
    (fdEar H X par x y τ).length = depth H X x + depth H X y + 2 + τ.length := by
  simp [fdEar, fd_arm_length]
  omega

end positions

/-! ## 5. The two stopped paths of a different-owner chord, and the classes of `ForeDetStmt`
(new, round-2 planner; report `SCFOREST-design.md` §15.2) -/

section fdClasses

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- **The forward stopped path** of the chord `s(x, y)` with owners at the chronological indices
`i = ownIdx x < j = ownIdx y`: the ear `(arm x).reverse ++ arm y ++ P_j` (newest first) of
`SCForestN_short_charged.lean`, i.e. the walk `v_0, …, v_j, treeRoot y, …, y, x, …, treeRoot x`,
which fails at `v_i` (forest.md §2.1: "Given `j`, the ear specifies one attempted trajectory of mass
`d^{-N}`, first failing on the terminal pivot"). `P_j = l.drop (t - j)`, `t = |l| - 1`. -/
noncomputable def fdEarF (P : DirectedProblem V d) (l : List V) (a : ExtData V) (x y : V) :
    List V :=
  fdEar (exH P l) (exX P l) a.1 x y
    (l.drop (l.length - 1 - ownIdx (exH P l) (exX P l) l a.1 a.2 y))

/-- **The reversed stopped path** of the chord `s(x, y)` (`i = ownIdx x < j = ownIdx y`): in the
reversed problem `revProblem P (v_t, v_{t-1})`, whose path is `π = [v_0, …, v_{t-1}]` (newest first,
`π = l.reverse.dropLast`), the walk `v_{t-1}, …, v_i, treeRoot x, …, x, y, …, treeRoot y` (newest
first `(arm y).reverse ++ arm x ++ π.drop i`), which fails at `v_j` (forest.md §2.3 "Combine the two
orientations"). -/
noncomputable def fdEarR (P : DirectedProblem V d) (l : List V) (a : ExtData V) (x y : V) :
    List V :=
  fdEar (exH P l) (exX P l) a.1 y x
    (l.reverse.dropLast.drop (ownIdx (exH P l) (exX P l) l a.1 a.2 x))

/-- **Forward success at the own departure**: the success test of forest.md §2.3 (`foreTest`, no
removed vertices) holds for the forward stopped path at the departure `j = ownIdx y`, with terminal
index `i = ownIdx x`. -/
def FdPassF (P : DirectedProblem V d) (C₀ K₁ h : ℕ) (l : List V) (a : ExtData V) (x y : V) :
    Prop :=
  foreTest P.GS ∅ C₀ K₁ h (fdEarF P l a x y) (ownIdx (exH P l) (exX P l) l a.1 a.2 x)
    (ownIdx (exH P l) (exX P l) l a.1 a.2 y)

/-- **Reversed success at the own departure**: `j < t`, and the success test with the removed
vertex `v_t` (`l.head?.toFinset = {v_t}`, the removed start of `revProblem P (v_t, v_{t-1})`) holds
for the reversed stopped path at the reversed departure `t - 1 - i`, with terminal index `t - 1 - j`
(`t = |l| - 1`). -/
def FdPassR (P : DirectedProblem V d) (C₀ K₁ h : ℕ) (l : List V) (a : ExtData V) (x y : V) :
    Prop :=
  ownIdx (exH P l) (exX P l) l a.1 a.2 y + 1 < l.length ∧
    foreTest P.GS l.head?.toFinset C₀ K₁ h (fdEarR P l a x y)
      (l.length - 2 - ownIdx (exH P l) (exX P l) l a.1 a.2 y)
      (l.length - 2 - ownIdx (exH P l) (exX P l) l a.1 a.2 x)

/-- **Paid forward**: a different-owner chord, oriented `ownIdx x < ownIdx y`, whose forward stopped
path is a *counted* success at its own departure (forest.md §2.3: "Only count successful departures
with no later successful departure `j'` satisfying `D=(j'−j)/2>Ah` … This pays for those ears whose
success is counted"). -/
def FdCntF (P : DirectedProblem V d) (C₀ K₁ A h : ℕ) (l : List V) (a : ExtData V) (e : Sym2 V) :
    Prop :=
  ∃ x y, e = s(x, y) ∧ ¬ SameOwner (exH P l) (exX P l) a.1 a.2 e ∧
    ownIdx (exH P l) (exX P l) l a.1 a.2 x < ownIdx (exH P l) (exX P l) l a.1 a.2 y ∧
    foreCounted (foreTest P.GS ∅ C₀ K₁ h) (2 * A * h) (fdEarF P l a x y)
      (ownIdx (exH P l) (exX P l) l a.1 a.2 x) (ownIdx (exH P l) (exX P l) l a.1 a.2 y)

/-- **Paid reversed**: as `FdCntF`, for the reversed stopped path (`j < t`). -/
def FdCntR (P : DirectedProblem V d) (C₀ K₁ A h : ℕ) (l : List V) (a : ExtData V) (e : Sym2 V) :
    Prop :=
  ∃ x y, e = s(x, y) ∧ ¬ SameOwner (exH P l) (exX P l) a.1 a.2 e ∧
    ownIdx (exH P l) (exX P l) l a.1 a.2 x < ownIdx (exH P l) (exX P l) l a.1 a.2 y ∧
    ownIdx (exH P l) (exX P l) l a.1 a.2 y + 1 < l.length ∧
    foreCounted (foreTest P.GS l.head?.toFinset C₀ K₁ h) (2 * A * h) (fdEarR P l a x y)
      (l.length - 2 - ownIdx (exH P l) (exX P l) l a.1 a.2 y)
      (l.length - 2 - ownIdx (exH P l) (exX P l) l a.1 a.2 x)

/-- **Last pivot**: the chord has an endpoint in a tree whose root is assigned to the newest pivot
`v_t` (the ears lost by the reversal at the prefix itself; report J-F2). -/
def FdLast (P : DirectedProblem V d) (l : List V) (a : ExtData V) (e : Sym2 V) : Prop :=
  ∃ u ∈ e, l.head? = some (a.2 (treeRoot (exH P l) (exX P l) a.1 u))

end fdClasses

/-- **The (F7) witness of an unpaid ear** (forest.md §2.3: "Consider any unpaid ear, with later
success `j'` on this prescribed continuation. Its witness `w'` lies on the return arm at distance
about `D` from `e`. Its nonbacktracking test walk leaves the ear and goes down `a` tree steps into a
different branch before taking its first nonforest edge `g` … Both cases of (F6) give (F7)
`a≤(1/2−ε)D+O(h)` … So `g` is a chord crowded at scale `⌈3D⌉` … for fixed `g` and `a`, the possible
`e` lie among `O(d^{D})` descendants … `d^{-2r_e} ≤ C d^{-2r_g} d^{-2D+2a+O(h)}`"). With `D = m/2`:
a later departure `m > 2Ah` steps after the own departure (`m ≤ |V|`); a chord `g` crowded at scale
`⌈3m/2⌉ = (3m+1)/2`; a vertex `c ∈ g` whose `b`-th ancestor `w'` has depth `≥ 1`, with
`40b ≤ 9m + 40C₀h + 80` ((F7) with `ε = 1/20`); an endpoint `u ∈ e` that is a descendant of `w'`
`κ` levels below it, `2κ ≤ m + 2C₀h + 6`; and the depth comparison
`2r_g + m ≤ 2r_e + 2b + 2C₀h + 8`. All objects are those of the exterior forest. -/
def FdF7Wit {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (X : Finset V)
    (par : V → Option V) (C₀ A h : ℕ) (e : Sym2 V) : Prop :=
  ∃ m : ℕ, 2 * A * h < m ∧ m ≤ Fintype.card V ∧
    ∃ (g : Sym2 V) (c : V) (b : ℕ) (u : V) (κ : ℕ),
      g ∈ chords H X par ∧ Crowded H X par ((3 * m + 1) / 2) g ∧ c ∈ g ∧
      40 * b ≤ 9 * m + 40 * C₀ * h + 80 ∧
      1 ≤ depth H X ((fun z => (par z).getD z)^[b] c) ∧
      u ∈ e ∧ (fun z => (par z).getD z)^[κ] u = (fun z => (par z).getD z)^[b] c ∧
      depth H X u = depth H X ((fun z => (par z).getD z)^[b] c) + κ ∧
      2 * κ ≤ m + 2 * C₀ * h + 6 ∧
      2 * edgeDepth H X g + m ≤ 2 * edgeDepth H X e + 2 * b + 2 * C₀ * h + 8

/-! ## 6. The five frozen sub-statements of `ForeDetStmt` (round 2) -/

/-- **[FD-CLASS] Witness and classification** (forest.md §2.1 ¶2 and §2.3; deterministic). Every chord
counted in `foreW` (crowded at scale `h`, different owners, `r_e > K₁h`, failing `MidTest` at `C₂`),
oriented `i = ownIdx x < j = ownIdx y` with `j < t`, passes the success test at its own departure in
the forward or in the reversed orientation. Source: "Fix a chord counted in `W_h` and choose another
one `f` at minimum distance among the other chords. A shortest connector from `e` to `f` uses only
forest edges … Let `w` be the closest common ancestor … It lies on the ear within `h+1` of its middle
edge. From `w`, follow the tree to `y`, take `f`, then follow the tree and assignment to a pivot `v_k`.
This gives a nonbacktracking walk of length at most `N/2+C_0h` whose first edge is different from both
edges of the ear at `w`" (§2.1 ¶2); "It satisfies the success test by (F2) and the exclusion of (F3)"
(§2.3). Constants: any `C₀ ≥ 5`, any `K₁`, any `C₂ ≥ C₀ + 1`. -/
def ForeClassStmt (d : ℕ) : Prop :=
  ∀ (C₀ K₁ : ℕ) (C₂ : ℝ), 5 ≤ C₀ → (C₀ : ℝ) + 1 ≤ C₂ →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (l : List V),
      IsLive P.GS P.root l → ∀ a : ExtData V, extAdm d V P l a → ∀ h : ℕ, 1 ≤ h →
      ∀ x y : V, s(x, y) ∈ chords (exH P l) (exX P l) a.1 →
        Crowded (exH P l) (exX P l) a.1 h s(x, y) →
        ¬ SameOwner (exH P l) (exX P l) a.1 a.2 s(x, y) →
        K₁ * h < edgeDepth (exH P l) (exX P l) s(x, y) →
        ¬ MidTest (exH P l) (exX P l) P.GS l a.1 a.2 C₂ h s(x, y) →
        ownIdx (exH P l) (exX P l) l a.1 a.2 x < ownIdx (exH P l) (exX P l) l a.1 a.2 y →
        ownIdx (exH P l) (exX P l) l a.1 a.2 y + 1 < l.length →
        FdPassF P C₀ K₁ h l a x y ∨ FdPassR P C₀ K₁ h l a x y

/-- **[FD-F7] A later success yields the (F7) witness** (forest.md §2.3, "Consider any unpaid ear,
with later success `j'` on this prescribed continuation … (F7) … So `g` is a chord crowded at scale
`⌈3D⌉`"; with `CORRECTIONS.md` R-P11, "`A` large enough that `w'` lies beyond `e`"; deterministic).
For any chord `s(x, y)` joining two trees and any ear `fdEar x y τ` over a base `τ` of pivots (the
history up to the departure `s₀ = |τ| - 1`; the forward base `P_j` or the reversed base `π.drop i`),
any removed set `Rm` of pivots, and any terminal index `i ≤ s₀`: a success of the test at a departure
`s > s₀ + 2Ah` gives the witness `FdF7Wit` (with `m = s - s₀`). Constants: any `C₀`, `K₁ ≥ C₀ + 5`,
`A ≥ 100 C₀ + 10`. -/
def ForeF7Stmt (d : ℕ) : Prop :=
  ∀ (C₀ K₁ A : ℕ), C₀ + 5 ≤ K₁ → 100 * C₀ + 10 ≤ A →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (l : List V),
      IsLive P.GS P.root l → ∀ a : ExtData V, extAdm d V P l a → ∀ h : ℕ, 1 ≤ h →
      ∀ x y : V, s(x, y) ∈ chords (exH P l) (exX P l) a.1 →
        treeRoot (exH P l) (exX P l) a.1 x ≠ treeRoot (exH P l) (exX P l) a.1 y →
      ∀ τ : List V, τ ≠ [] → (∀ v ∈ τ, v ∈ l) →
      ∀ Rm : Finset V, Rm ⊆ l.toFinset →
      ∀ i s : ℕ, i < τ.length → τ.length - 1 + 2 * A * h < s →
        foreTest P.GS Rm C₀ K₁ h (fdEar (exH P l) (exX P l) a.1 x y τ) i s →
        FdF7Wit (exH P l) (exX P l) a.1 C₀ A h s(x, y)

open Classical in
/-- **[FD-PAID] Counted successes are paid by the path functionals** (forest.md §2.3: "On the actual
pivot prefix charge each remaining ear to its prescribed forecast … The mass is `d^{-N}` and the
multiplicity is bounded as in §2.1. This pays for those ears whose success is counted"; deterministic).
The chords whose forward (reversed) stopped path is a counted success at its own departure have total
weight at most `d⁴ Ψ_fwd` (`d⁴ Ψ_rev`): each is one term `d^{-N}`, `N = r(x)+r(y)+3 ≤ 2r_e + 4`, of the
path functional, and the ear determines the chord. -/
def ForePaidStmt (d : ℕ) : Prop :=
  ∀ (C₀ K₁ A : ℕ) (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (l : List V), IsLive P.GS P.root l → ∀ a : ExtData V, extAdm d V P l a → ∀ h : ℕ, 1 ≤ h →
    (∑ e ∈ (chords (exH P l) (exX P l) a.1).filter (FdCntF P C₀ K₁ A h l a),
        ((d : ℝ)⁻¹) ^ (2 * edgeDepth (exH P l) (exX P l) e) ≤
      (d : ℝ) ^ 4 * forePsi (foreT P C₀ K₁ h) (2 * A * h) P l) ∧
    (∑ e ∈ (chords (exH P l) (exX P l) a.1).filter (FdCntR P C₀ K₁ A h l a),
        ((d : ℝ)⁻¹) ^ (2 * edgeDepth (exH P l) (exX P l) e) ≤
      (d : ℝ) ^ 4 * revPsi P (forePsi (foreT P C₀ K₁ h) (2 * A * h)) l)

/-- **[FD-SUM] Summation of the unpaid ears** (forest.md §2.3: "Thus the total unpaid cost is bounded
by `Σ_{D>Ah} Σ_{0≤a≤(1/2−ε)D+O(h)} C d^{-D+2a+O(h)} W_{⌈3D⌉} ≤ Σ_{D>Ah} C d^{-εD} W_{⌈3D⌉}`, where `D`
ranges over positive half-integers and `A` is increased as needed"; deterministic). Any set of chords
each carrying an (F7) witness has total weight at most `C'·remW` at `ε = 1/20`; `C'` depends only on
`d` and `C₀` (fixed before `A`), and `A ≥ 100 C₀` absorbs the `O(h)` exponents. -/
def ForeSumStmt (d : ℕ) : Prop :=
  ∀ C₀ : ℕ, ∃ C' : ℝ, 0 ≤ C' ∧ ∀ A : ℕ, 100 * C₀ ≤ A →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (l : List V),
      IsLive P.GS P.root l → ∀ a : ExtData V, extAdm d V P l a → ∀ h : ℕ, 1 ≤ h →
      ∀ E : Finset (Sym2 V), E ⊆ chords (exH P l) (exX P l) a.1 →
        (∀ e ∈ E, FdF7Wit (exH P l) (exX P l) a.1 C₀ A h e) →
        ∑ e ∈ E, ((d : ℝ)⁻¹) ^ (2 * edgeDepth (exH P l) (exX P l) e) ≤
          C' * remW (exH P l) (exX P l) d a.1 (1 / 20) A h

open Classical in
/-- **[FD-LAST] The last pivot** (forest.md §1: "counting at most `C d^r` descendants at depth `r`";
deterministic). The chords with an endpoint in a tree whose root is assigned to the newest pivot `v_t`
have total weight at most a constant `C₄` depending only on `d`: at most `d+1` such roots, at most
`(d+1)^r` vertices at depth `r` per tree, at most `d+1` chords per vertex, `r_e ≥ r(u) - 1`. -/
def ForeLastStmt (d : ℕ) : Prop :=
  ∃ C₄ : ℝ, 0 ≤ C₄ ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (l : List V), IsLive P.GS P.root l → ∀ a : ExtData V, extAdm d V P l a →
      ∑ e ∈ (chords (exH P l) (exX P l) a.1).filter (FdLast P l a),
        ((d : ℝ)⁻¹) ^ (2 * edgeDepth (exH P l) (exX P l) e) ≤ C₄

end N
end SCForest
end CritFPTAS
