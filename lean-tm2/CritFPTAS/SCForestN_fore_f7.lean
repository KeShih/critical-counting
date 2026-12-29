import CritFPTAS.SCForestForeDefs
import CritFPTAS.SCForestN_same_charged
import CritFPTAS.SCForestN_ext_full
import CritFPTAS.SCForestN_f10_of_f8

/-!
# SC-FOREST round-2 node [FD-F7] `fore_f7` (obligation `scforest`, deterministic leaf)

Frozen statement: `lean/CritFPTAS/SCForestForeDefs.lean:509` (`def ForeF7Stmt d`; the witness
`FdF7Wit` at l. 464); template `lean/CritFPTAS/SCForestSubNodes.lean:73`,
`theorem fore_f7 {d : ℕ} (hd : 2 ≤ d) : ForeF7Stmt d`. Proved here as
`CritFPTAS.SCForest.N.fore_f7` (node-file convention, report `SCFOREST-design.md` §15.4) and
restated as `CritFPTAS.SCForest.fore_f7_proof`, both with the verbatim frozen type. No `may_assume`
hypothesis.

Source (forest.md §2.3): "Consider any unpaid ear, with later success `j'` on this prescribed
continuation. Its witness `w'` lies on the return arm at distance about `D` from `e`. Its
nonbacktracking test walk leaves the ear and goes down `a` tree steps into a different branch before
taking its first nonforest edge `g` … Both cases of (F6) give (F7) `a≤(1/2−ε)D+O(h)` … So `g` is a
chord crowded at scale `⌈3D⌉`"; `CORRECTIONS.md` R-P11 ("`A` large enough that `w'` lies beyond
`e`").

## Proof (all deterministic)

Write `H = G[S] − V(l)`, `X` its roots, `up = par.getD`, `σ = fdEar x y τ`, `T = |τ|`,
`s₀ = T − 1`, `m = s − s₀`, `L = |σ| = r(x) + r(y) + 2 + T`. Chronologically
`σ.reverse = τ.reverse ++ (arm y).reverse ++ arm x` (`fd_ear_reverse`): positions `< T` are pivots,
positions `T … T + r(y)` are `up^[T + r(y) − k] y`, positions from `pos_x = T + r(y) + 1` on are
`up^[k − pos_x] x` (`fore_f7_ear_cases`).

1. *The witness `w'` is on the return arm, deep.* From `m > 2Ah ≥ 2C₀h + 20` the witness index `p`
   of the test satisfies `p > pos_x`, so `σ.reverse[p] = w' = up^[κ] x`, `κ = p − pos_x ≥ 1`; from
   `L − s > 2K₁h ≥ 2C₀h + 10h` its depth is `r(w') = L − 1 − p ≥ 2`. Its ear neighbours are
   `up^[κ−1] x` (the arm child) and `up w'` (its parent).
2. *Descent.* With `c t = γ[t]`, let `b` be the first index at which `γ` does not take a child step
   (`Nat.find`). Then `c b` lies `b` levels below `w'` in its tree (`fore_f7_desc`), and `c b` is not
   an arm vertex `up^[j] x` with `j < κ` (the first step avoids the arm child; `not_arm` in the proof),
   not in the tree of `y`, and not a pivot (it is rooted). So the walk does not end at `c b`: its allowed
   ends are pivots, vertices of `y`'s tree, or arm vertices `up^[j] x` with `j < κ`. Hence
   `b + 1 < |γ|`, and `g = s(c b, c (b+1))` is not a forest edge (no child step by minimality of
   `b`; no parent step by the first-edge condition at `b = 0`, by nonbacktracking at `b ≥ 1`). It is
   an `H`-edge since `r(c b) ≥ 1` (`fore_f7_ext_adj`), hence a chord.
3. *Distance.* `δ(v) = 0` on `V(l)` and `r(v) + 1` off it is `1`-Lipschitz along `G[S]`-edges
   (`fore_f7_dl_adj`: the one-step form of `dist_G(v, V(l)) ≥ r(v) + 1`; it replaces the explicit
   `G[S]`-walk plus `ext_full_split` of the hint, and needs no walk along the ear or `τ` to be a
   path). Along `γ` from `c b` to its end `E`: `r(w') + b + 1 ≤ δ(E) + |γ| − 1 − b`, and
   `δ(E) ≤ q = (k − s₀)₊` for an end `E = σ.reverse[k]`, `δ(E) = 0` for an end in `Rm`. With the
   test bounds this is `4b ≤ 2q + 4C₀h + 6`.
4. *(F7).* The two cases of (F6), with `ℓ = s₀ − i ≥ 0`: `20q ≤ 9m`, or (`10ℓ < m`)
   `1000(L − s) < 11m` together with `2b ≤ L − s + 2C₀h`. Either way `40b ≤ 9m + 40C₀h + 80`.
5. *The witness.* `u = x`, `up^[κ] x = w' = up^[b] (c b)`, `2κ ≤ m + 2C₀h + 6`,
   `2r_g + m ≤ 2r_e + 2b + 2C₀h + 8` (`r_g ≤ r(c b) = r(w') + b`, `|r(x) − r(y)| ≤ 1`), crowding of
   `g` at `(3m+1)/2` via `e` (the `H`-walk `c b ↑ w' ↓ x` of length `b + κ ≤ 3m/2`, and `e ≠ g`
   since `c b ∉ e`), and `m ≤ r(x) + r(y) + 2 ≤ |V|` (the two arms are disjoint).

## Reuse

`f10_par_some`, `f10_arm` (`SCForestN_f10_of_f8`; `f10_it par` is definitionally `same_charged_up par`);
`same_charged_up`, `same_charged_step`, `same_charged_iter`, `same_charged_chord`,
`same_charged_depth_mem`, `same_charged_depth_le_of_adj`, `same_charged_rooted_of_adj`,
`same_charged_rooted_not_mem` (`SCForestN_same_charged`); `ext_full_memX`, `ext_full_adj`
(`SCForestN_ext_full`); `fd_arm_spec`, `fd_arm_getElem?`, `fd_arm_length`, `fd_ear_reverse`,
`fd_ear_length`, `fd_treeRoot_step` (`SCForestForeDefs`); `foreTest`, `foreF6`, `NBChain`
(`SCForestForeBase`); Mathlib/core `List.IsChain.getElem`, `List.getElem?_append_left/right`,
`List.getElem?_reverse`, `List.getElem?_eq_none`, `List.getLast?_eq_getElem?`,
`List.head?_eq_getElem?`, `List.mem_of_getElem?`, `List.nodup_append`, `List.Nodup.length_le_card`,
`Nat.find`, `Nat.sInf_eq_zero`, `Function.iterate_add_apply`, `Function.iterate_succ_apply(')`,
`SimpleGraph.Walk.append`, `Walk.reverse`, `Walk.copy`, `Sym2.lift_mk`, `Sym2.eq_iff`, `Sym2.mem_iff`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS
namespace SCForest
namespace N

open Finset Walks SimpleGraph SCGreen

/-! ## 1. Breadth-first forests: parent edges and descents (generic `H`, `X`) -/

section gen

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {X : Finset V}
  {par : V → Option V}

/-- A parent edge `par v = some u`: the child is a rooted non-root, adjacent to its parent and one
level deeper; `up v = u`. -/
lemma fore_f7_par_some (hpar : IsBFSForest H X par) {v u : V} (h : par v = some u) :
    Rooted H X v ∧ v ∉ X ∧ H.Adj v u ∧ depth H X u + 1 = depth H X v ∧
      same_charged_up par v = u := by
  obtain ⟨hadj, hdep, hX, hR⟩ := f10_par_some hpar h
  exact ⟨hR, hX, hadj, hdep, by simp [same_charged_up, h]⟩

/-- Depths of adjacent vertices differ by at most one (also for unrooted vertices, of depth `0`). -/
lemma fore_f7_depth_adj {x y : V} (hxy : H.Adj x y) : depth H X x ≤ depth H X y + 1 := by
  by_cases hy : Rooted H X y
  · exact same_charged_depth_le_of_adj H X hxy hy
  · have h0 : depth H X x = 0 := by
      unfold depth
      rw [Nat.sInf_eq_zero]
      right
      apply Set.eq_empty_iff_forall_notMem.2
      rintro r ⟨i, hi, p, -⟩
      exact hy ⟨i, hi, hxy.symm.reachable.trans ⟨p⟩⟩
    omega

/-- Iterated parents stay in the tree. -/
lemma fore_f7_iter_root (hpar : IsBFSForest H X par) {v : V} (hv : Rooted H X v) {q : ℕ}
    (hq : q ≤ depth H X v) :
    treeRoot H X par ((same_charged_up par)^[q] v) = treeRoot H X par v := by
  obtain ⟨-, -, -, -, -, hmem⟩ := fd_arm_spec hpar _ v hv rfl
  have h := fd_arm_getElem? par (depth H X v) v q
  rw [if_pos hq] at h
  exact (hmem _ (List.mem_of_getElem? h)).2.1

/-- **Descent.** If `c (t+1)` is a child of `c t` for all `t < b`, then for `t ≤ b` the vertex
`c t` is rooted, `t` levels below `c 0 = w`, in the tree of `w`, and its `j`-fold parent is
`c (t - j)`. -/
lemma fore_f7_desc (hpar : IsBFSForest H X par) (c : ℕ → V) (b : ℕ) {w : V} (hc0 : c 0 = w)
    (hw : Rooted H X w) (hD : ∀ t < b, par (c (t + 1)) = some (c t)) : ∀ t ≤ b,
    Rooted H X (c t) ∧ depth H X (c t) = depth H X w + t ∧
      treeRoot H X par (c t) = treeRoot H X par w ∧
      ∀ j ≤ t, (same_charged_up par)^[j] (c t) = c (t - j)
  | 0, _ => by
    subst hc0
    refine ⟨hw, rfl, rfl, fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    rfl
  | t + 1, ht => by
    obtain ⟨h1, h2, h3, h4⟩ := fore_f7_desc hpar c b hc0 hw hD t (by omega)
    have hp := hD t (by omega)
    obtain ⟨r1, -, -, r4, r5⟩ := fore_f7_par_some hpar hp
    refine ⟨r1, by omega, (fd_treeRoot_step hp r4).trans h3, fun j hj => ?_⟩
    cases j with
    | zero => rfl
    | succ j =>
      rw [Function.iterate_succ_apply, r5, h4 j (by omega), show t + 1 - (j + 1) = t - j by omega]

end gen

/-! ## 2. Positions in the ear (generic `H`, `X`) -/

section ear

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (X : Finset V)
  (par : V → Option V)

lemma fore_f7_iter_some {f : V → V} {a b : ℕ} (v : V) (hab : a = b) :
    some (f^[a] v) = some (f^[b] v) := by rw [hab]

/-- Positions `< |τ|` of the chronological ear are those of `τ.reverse`. -/
lemma fore_f7_ear_tau (x y : V) (τ : List V) {k : ℕ} (h1 : k < τ.length) :
    (fdEar H X par x y τ).reverse[k]? = τ.reverse[k]? := by
  rw [fd_ear_reverse]
  exact List.getElem?_append_left (by simpa using h1)

/-- Positions `|τ| … |τ| + r(y)` of the chronological ear: the arm of `y`, from its root up. -/
lemma fore_f7_ear_y (x y : V) (τ : List V) {k : ℕ} (h1 : τ.length ≤ k)
    (h2 : k ≤ τ.length + depth H X y) :
    (fdEar H X par x y τ).reverse[k]? =
      some ((same_charged_up par)^[τ.length + depth H X y - k] y) := by
  rw [fd_ear_reverse]
  have e1 : τ.reverse.length ≤ k := by simp; omega
  rw [List.getElem?_append_right e1]
  have e2 : k - τ.reverse.length < (fdArm par (depth H X y) y).reverse.length := by
    simp [fd_arm_length]; omega
  rw [List.getElem?_append_left e2]
  have e3 : k - τ.reverse.length < (fdArm par (depth H X y) y).length := by
    simp [fd_arm_length]; omega
  rw [List.getElem?_reverse e3, fd_arm_getElem?]
  simp only [List.length_reverse, fd_arm_length]
  split_ifs with hc
  · exact fore_f7_iter_some _ (by omega)
  · exact absurd (by omega) hc

/-- Positions from `|τ| + r(y) + 1` on: the arm of `x`, from `x` down. -/
lemma fore_f7_ear_x (x y : V) (τ : List V) {k : ℕ} (h1 : τ.length + depth H X y + 1 ≤ k)
    (h2 : k ≤ τ.length + depth H X y + 1 + depth H X x) :
    (fdEar H X par x y τ).reverse[k]? =
      some ((same_charged_up par)^[k - (τ.length + depth H X y + 1)] x) := by
  rw [fd_ear_reverse]
  have e1 : τ.reverse.length ≤ k := by simp; omega
  rw [List.getElem?_append_right e1]
  have e2 : (fdArm par (depth H X y) y).reverse.length ≤ k - τ.reverse.length := by
    simp [fd_arm_length]; omega
  rw [List.getElem?_append_right e2, fd_arm_getElem?]
  simp only [List.length_reverse, fd_arm_length]
  split_ifs with hc
  · exact fore_f7_iter_some _ (by omega)
  · exact absurd (by omega) hc

/-- **The three kinds of ear vertices**: pivots of `τ`, the arm of `y`, the arm of `x`. -/
lemma fore_f7_ear_cases (x y : V) (τ : List V) {k : ℕ} {E : V}
    (hE : (fdEar H X par x y τ).reverse[k]? = some E) :
    (k < τ.length ∧ E ∈ τ) ∨
    (τ.length ≤ k ∧ k ≤ τ.length + depth H X y ∧
      E = (same_charged_up par)^[τ.length + depth H X y - k] y) ∨
    (τ.length + depth H X y + 1 ≤ k ∧ k ≤ τ.length + depth H X y + 1 + depth H X x ∧
      E = (same_charged_up par)^[k - (τ.length + depth H X y + 1)] x) := by
  by_cases h1 : k < τ.length
  · left
    rw [fore_f7_ear_tau H X par x y τ h1] at hE
    exact ⟨h1, List.mem_reverse.1 (List.mem_of_getElem? hE)⟩
  · by_cases h2 : k ≤ τ.length + depth H X y
    · right; left
      rw [fore_f7_ear_y H X par x y τ (by omega) h2] at hE
      exact ⟨by omega, h2, (Option.some.inj hE).symm⟩
    · by_cases h3 : k ≤ τ.length + depth H X y + 1 + depth H X x
      · right; right
        rw [fore_f7_ear_x H X par x y τ (by omega) h3] at hE
        exact ⟨by omega, h3, (Option.some.inj hE).symm⟩
      · exfalso
        have hlen : (fdEar H X par x y τ).reverse.length ≤ k := by
          rw [List.length_reverse, fd_ear_length]; omega
        rw [List.getElem?_eq_none hlen] at hE
        simp at hE

end ear

/-! ## 3. The exterior at a prefix: distance to the path -/

section ext

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d) (l : List V)

/-- A `G[S]`-neighbour of a rooted exterior vertex of depth `≥ 1` is an exterior neighbour. -/
lemma fore_f7_ext_adj {u v : V} (hu : Rooted (exH P l) (exX P l) u)
    (h1 : 1 ≤ depth (exH P l) (exX P l) u) (h : P.GS.Adj u v) : (exH P l).Adj u v := by
  have hul : u ∉ l.toFinset := same_charged_rooted_not_mem P l hu
  have hvl : v ∉ l.toFinset := by
    intro hv
    have hX : u ∈ exX P l := (ext_full_memX P l.toFinset).2 ⟨hul, v, hv, h.symm⟩
    rw [same_charged_depth_mem _ _ hX] at h1
    omega
  exact (ext_full_adj P l.toFinset).2 ⟨h, hul, hvl⟩

/-- The distance bound to the path: `0` on `V(l)`, `r(v) + 1` off it (forest.md line 3,
"`dist_G(x,P_t)=r(x)+1`"). -/
noncomputable def fore_f7_dl (v : V) : ℕ :=
  if v ∈ l then 0 else depth (exH P l) (exX P l) v + 1

/-- `fore_f7_dl` is `1`-Lipschitz along `G[S]`-edges. -/
lemma fore_f7_dl_adj {u v : V} (h : P.GS.Adj u v) : fore_f7_dl P l u ≤ fore_f7_dl P l v + 1 := by
  unfold fore_f7_dl
  by_cases hu : u ∈ l
  · rw [if_pos hu]; omega
  · rw [if_neg hu]
    by_cases hv : v ∈ l
    · rw [if_pos hv]
      have hX : u ∈ exX P l :=
        (ext_full_memX P l.toFinset).2 ⟨by simpa using hu, v, by simpa using hv, h.symm⟩
      rw [same_charged_depth_mem _ _ hX]
    · rw [if_neg hv]
      have hH : (exH P l).Adj u v :=
        (ext_full_adj P l.toFinset).2 ⟨h, by simpa using hu, by simpa using hv⟩
      have := fore_f7_depth_adj (X := exX P l) hH
      omega

/-- Along a `G[S]`-chain, `fore_f7_dl` grows by at most one per step. -/
lemma fore_f7_dl_chain {γ : List V} (hγ : γ.IsChain P.GS.Adj) (c : ℕ → V)
    (hc : ∀ t, t < γ.length → γ[t]? = some (c t)) :
    ∀ n t, t + n < γ.length → fore_f7_dl P l (c t) ≤ fore_f7_dl P l (c (t + n)) + n
  | 0, t, _ => by simp
  | n + 1, t, hlt => by
    have hadj : P.GS.Adj (c t) (c (t + 1)) := by
      have h' := hγ.getElem t (by omega)
      have e1 := hc t (by omega)
      have e2 := hc (t + 1) (by omega)
      rw [List.getElem?_eq_getElem (by omega)] at e1
      rw [List.getElem?_eq_getElem (by omega)] at e2
      rw [← Option.some.inj e1, ← Option.some.inj e2]
      exact h'
    have h1 := fore_f7_dl_adj P l hadj
    have h2 := fore_f7_dl_chain hγ c hc n (t + 1) (by omega)
    rw [show t + 1 + n = t + (n + 1) by omega] at h2
    omega

end ext

/-! ## 4. The node -/

/-- **[FD-F7] A later success yields the (F7) witness** (forest.md §2.3: "Consider any unpaid ear,
with later success `j'` on this prescribed continuation. Its witness `w'` lies on the return arm at
distance about `D` from `e`. Its nonbacktracking test walk leaves the ear and goes down `a` tree steps
into a different branch before taking its first nonforest edge `g` … Both cases of (F6) give (F7)
`a≤(1/2−ε)D+O(h)` … So `g` is a chord crowded at scale `⌈3D⌉`"; `CORRECTIONS.md` R-P11, "`A` large
enough that `w'` lies beyond `e`"). Frozen statement `SCForestSubNodes.lean:73`, verbatim type. -/
theorem fore_f7 {d : ℕ} (hd : 2 ≤ d) : ForeF7Stmt d := by
  intro C₀ K₁ A hK₁ hA V _ _ P l hl a ha h hh x y he hroot τ hτ hτl Rm hRm i s hiτ hs htest
  classical
  obtain ⟨hpar, -⟩ := ha
  obtain ⟨hxy, hxR, hyR, -, -⟩ := same_charged_chord he
  have hrxy := same_charged_depth_le_of_adj _ _ hxy hyR
  have hryx := same_charged_depth_le_of_adj _ _ hxy.symm hxR
  have hT : 1 ≤ τ.length := List.length_pos_iff.2 hτ
  have hσlen := fd_ear_length (exH P l) (exX P l) a.1 x y τ
  have hRlen : (fdEar (exH P l) (exX P l) a.1 x y τ).reverse.length =
      depth (exH P l) (exX P l) x + depth (exH P l) (exX P l) y + 2 + τ.length := by
    rw [List.length_reverse, hσlen]
  obtain ⟨hi_s, hsL, hK, p, hsp, hpL, hp3, hp4, γ, hNB, hγ2, hγhead, hγlen, hγ1a, hγ1b, hend⟩ :=
    htest
  rw [hσlen] at hsL hK hpL hp3 hp4 hγlen hend
  -- the constants as atoms
  obtain ⟨C0h, hC0h⟩ : ∃ n, n = C₀ * h := ⟨_, rfl⟩
  obtain ⟨Ah, hAh⟩ : ∃ n, n = A * h := ⟨_, rfl⟩
  obtain ⟨K1h, hK1h⟩ : ∃ n, n = K₁ * h := ⟨_, rfl⟩
  have hCK : C0h + 5 * h ≤ K1h := by
    have := Nat.mul_le_mul_right h hK₁
    rw [add_mul, ← hC0h, ← hK1h] at this
    exact this
  have hCA : 100 * C0h + 10 * h ≤ Ah := by
    have := Nat.mul_le_mul_right h hA
    rw [add_mul, mul_assoc, ← hC0h, ← hAh] at this
    exact this
  rw [mul_assoc, ← hAh] at hs
  rw [mul_assoc, ← hK1h] at hK
  rw [← hC0h] at hp3 hp4 hγlen
  -- 1. the witness `w'` on the return arm
  have hκ1 : τ.length + depth (exH P l) (exX P l) y + 1 < p := by omega
  have hκ2 : p + 2 < τ.length + depth (exH P l) (exX P l) y + 2 + depth (exH P l) (exX P l) x := by
    omega
  obtain ⟨κ, hκ⟩ : ∃ k, k = p - (τ.length + depth (exH P l) (exX P l) y + 1) := ⟨_, rfl⟩
  have hRp : (fdEar (exH P l) (exX P l) a.1 x y τ).reverse[p]? =
      some ((same_charged_up a.1)^[κ] x) := by
    rw [fore_f7_ear_x (exH P l) (exX P l) a.1 x y τ (by omega) (by omega), hκ]
  have hRp1 : (fdEar (exH P l) (exX P l) a.1 x y τ).reverse[p - 1]? =
      some ((same_charged_up a.1)^[κ - 1] x) := by
    rw [fore_f7_ear_x (exH P l) (exX P l) a.1 x y τ (by omega) (by omega)]
    exact fore_f7_iter_some _ (by omega)
  have hRp2 : (fdEar (exH P l) (exX P l) a.1 x y τ).reverse[p + 1]? =
      some ((same_charged_up a.1)^[κ + 1] x) := by
    rw [fore_f7_ear_x (exH P l) (exX P l) a.1 x y τ (by omega) (by omega)]
    exact fore_f7_iter_some _ (by omega)
  obtain ⟨w, hw⟩ : ∃ w, w = (same_charged_up a.1)^[κ] x := ⟨_, rfl⟩
  have hwit := same_charged_iter hpar hxR κ (by omega)
  rw [← hw] at hwit
  have hwroot : treeRoot (exH P l) (exX P l) a.1 w = treeRoot (exH P l) (exX P l) a.1 x := by
    rw [hw]; exact fore_f7_iter_root hpar hxR (by omega)
  -- 2. the descent of the test walk
  obtain ⟨c, hc_def⟩ : ∃ c : ℕ → V, c = fun t => (γ[t]?).getD w := ⟨_, rfl⟩
  have hc : ∀ t, t < γ.length → γ[t]? = some (c t) := by
    intro t ht
    subst hc_def
    simp [List.getElem?_eq_getElem ht]
  have hc0 : c 0 = w := by
    have h0 : γ[0]? = some w := by rw [← List.head?_eq_getElem?, hγhead, hRp, hw]
    rw [hc_def]
    simp only [h0, Option.getD_some]
  have hex : ∃ t, ¬ (t + 1 < γ.length ∧ a.1 (c (t + 1)) = some (c t)) :=
    ⟨γ.length, fun h' => absurd h'.1 (by omega)⟩
  obtain ⟨b, hbD, hbmin⟩ : ∃ b, ¬ (b + 1 < γ.length ∧ a.1 (c (b + 1)) = some (c b)) ∧
      ∀ t < b, (t + 1 < γ.length ∧ a.1 (c (t + 1)) = some (c t)) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun t ht => not_not.1 (Nat.find_min hex ht)⟩
  have hdesc := fore_f7_desc hpar c b hc0 hwit.1 (fun t ht => (hbmin t ht).2)
  have hb0 : b < γ.length := by
    rcases Nat.eq_zero_or_pos b with hb | hb
    · omega
    · have := (hbmin (b - 1) (by omega)).1
      omega
  obtain ⟨hcbR, hcbdep, hcbroot, hcbup⟩ := hdesc b le_rfl
  have hcb_notl : c b ∉ l := fun h' =>
    same_charged_rooted_not_mem P l hcbR (List.mem_toFinset.2 h')
  -- `c b` is not on the arm of `x` below `w'`
  have not_arm : ∀ j < κ, c b ≠ (same_charged_up a.1)^[j] x := by
    intro j hj heq
    have hdj := (same_charged_iter hpar hxR j (by omega)).2
    rw [← heq] at hdj
    have h1 := hcbup (b - 1) (by omega)
    rw [heq, ← Function.iterate_add_apply, show b - 1 + j = κ - 1 by omega,
      show b - (b - 1) = 1 by omega] at h1
    apply hγ1a
    rw [hc 1 (by omega), hRp1, h1]
  have hcb_ne_x : c b ≠ x := not_arm 0 (by omega)
  have hcb_ne_y : c b ≠ y := by
    intro heq
    apply hroot
    rw [← hwroot, ← hcbroot, heq]
  -- the walk does not end at `c b`
  have hlast : γ.getLast? = some (c (γ.length - 1)) := by
    rw [List.getLast?_eq_getElem?]
    exact hc _ (by omega)
  have hb1 : b + 1 < γ.length := by
    by_contra hcon
    have hbeq : b = γ.length - 1 := by omega
    rw [← hbeq] at hlast
    rcases hend with ⟨k, hk, hkE, -⟩ | ⟨v, hv, hvE⟩
    · rw [hlast] at hkE
      rcases fore_f7_ear_cases _ _ _ x y τ hkE.symm with ⟨-, hm⟩ | ⟨h1', h2', hE⟩ |
          ⟨h1', h2', hE⟩
      · exact hcb_notl (hτl _ hm)
      · apply hroot
        rw [← hwroot, ← hcbroot, hE]
        exact fore_f7_iter_root hpar hyR (by omega)
      · exact not_arm _ (by omega) hE
    · rw [hlast] at hvE
      obtain rfl : c b = v := Option.some.inj hvE
      exact hcb_notl (List.mem_toFinset.1 (hRm hv))
  have hbE : a.1 (c (b + 1)) ≠ some (c b) := fun h' => hbD ⟨hb1, h'⟩
  have hbU : a.1 (c b) ≠ some (c (b + 1)) := by
    intro h'
    rcases Nat.eq_zero_or_pos b with hb | hb
    · rw [hb, hc0] at h'
      obtain ⟨hs1, -, -, -⟩ := same_charged_step hpar hwit.1 (by omega)
      rw [hs1] at h'
      have h1 : same_charged_up a.1 w = c 1 := Option.some.inj h'
      apply hγ1b
      rw [List.getElem?_append_left (by rw [hRlen]; omega), hc 1 (by omega), hRp2,
        Function.iterate_succ_apply', ← hw, h1]
    · have h2 := (hbmin (b - 1) (by omega)).2
      rw [show b - 1 + 1 = b by omega, h'] at h2
      have h3 : c (b + 1) = c (b - 1) := Option.some.inj h2
      apply hNB.2 (b - 1) (c (b - 1)) (hc (b - 1) (by omega))
      rw [show b - 1 + 2 = b + 1 by omega, hc (b + 1) hb1, h3]
  -- the chord `g`
  have hGadj : P.GS.Adj (c b) (c (b + 1)) := by
    have h' := hNB.1.getElem b hb1
    have e1 := hc b (by omega)
    have e2 := hc (b + 1) hb1
    rw [List.getElem?_eq_getElem (by omega)] at e1
    rw [List.getElem?_eq_getElem hb1] at e2
    rw [← Option.some.inj e1, ← Option.some.inj e2]
    exact h'
  have hHadj : (exH P l).Adj (c b) (c (b + 1)) := fore_f7_ext_adj P l hcbR (by omega) hGadj
  have hg : s(c b, c (b + 1)) ∈ chords (exH P l) (exX P l) a.1 := by
    unfold chords
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, hHadj, ?_, ?_⟩
    · intro z hz
      rcases Sym2.mem_iff.1 hz with rfl | rfl
      · exact hcbR
      · exact same_charged_rooted_of_adj _ _ hHadj.symm hcbR
    · rintro ⟨u, v, huv, hp⟩
      rcases Sym2.eq_iff.1 huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hbU hp
      · exact hbE hp
  -- 3. distance: `r(w') + b + 1 ≤ δ(E) + |γ| - 1 - b`
  have hlip := fore_f7_dl_chain P l hNB.1 c hc (γ.length - 1 - b) b (by omega)
  rw [show b + (γ.length - 1 - b) = γ.length - 1 by omega] at hlip
  have hdlb : fore_f7_dl P l (c b) = depth (exH P l) (exX P l) (c b) + 1 := by
    unfold fore_f7_dl
    rw [if_neg hcb_notl]
  have h4b : ∀ q, fore_f7_dl P l (c (γ.length - 1)) ≤ q → 4 * b ≤ 2 * q + 4 * C0h + 6 := by
    intro q hq
    omega
  -- 4. (F7)
  have h40 : 40 * b ≤ 9 * (s - (τ.length - 1)) + 40 * C0h + 80 := by
    rcases hend with ⟨k, hk, hkE, hF6⟩ | ⟨v, hv, hvE⟩
    · rw [hlast] at hkE
      have hdlE : fore_f7_dl P l (c (γ.length - 1)) ≤ k + 1 - τ.length := by
        rcases fore_f7_ear_cases _ _ _ x y τ hkE.symm with ⟨-, hm⟩ | ⟨h1', h2', hE⟩ |
            ⟨h1', h2', hE⟩
        · unfold fore_f7_dl
          rw [if_pos (hτl _ hm)]
          exact Nat.zero_le _
        · have hit := same_charged_iter hpar hyR
            (τ.length + depth (exH P l) (exX P l) y - k) (by omega)
          rw [← hE] at hit
          have hnl : c (γ.length - 1) ∉ l := fun h' =>
            same_charged_rooted_not_mem P l hit.1 (List.mem_toFinset.2 h')
          unfold fore_f7_dl
          rw [if_neg hnl]
          omega
        · have hit := same_charged_iter hpar hxR
            (k - (τ.length + depth (exH P l) (exX P l) y + 1)) (by omega)
          rw [← hE] at hit
          have hnl : c (γ.length - 1) ∉ l := fun h' =>
            same_charged_rooted_not_mem P l hit.1 (List.mem_toFinset.2 h')
          unfold fore_f7_dl
          rw [if_neg hnl]
          omega
      have := h4b _ hdlE
      unfold foreF6 at hF6
      omega
    · rw [hlast] at hvE
      have hvE' : c (γ.length - 1) = v := Option.some.inj hvE
      have hdlE : fore_f7_dl P l (c (γ.length - 1)) ≤ 0 := by
        unfold fore_f7_dl
        rw [if_pos (by rw [hvE']; exact List.mem_toFinset.1 (hRm hv))]
      have := h4b _ hdlE
      omega
  -- 5. the witness
  have hκb : 2 * κ ≤ s - (τ.length - 1) + 2 * C0h + 6 := by omega
  have hupb : (same_charged_up a.1)^[b] (c b) = w := by
    have := hcbup b le_rfl
    rw [Nat.sub_self, hc0] at this
    exact this
  obtain ⟨W1, hW1, -, -⟩ := f10_arm hpar hcbR b (by omega)
  obtain ⟨W2, hW2, -, -⟩ := f10_arm hpar hxR κ (by omega)
  have hupb' : (f10_it a.1)^[b] (c b) = w := hupb
  have hw' : (f10_it a.1)^[κ] x = w := hw.symm
  have hne : s(x, y) ≠ s(c b, c (b + 1)) := by
    intro heq
    have hmem : c b ∈ s(x, y) := by rw [heq]; exact Sym2.mem_mk_left _ _
    rcases Sym2.mem_iff.1 hmem with h' | h'
    · exact hcb_ne_x h'
    · exact hcb_ne_y h'
  have hcrowd : Crowded (exH P l) (exX P l) a.1 ((3 * (s - (τ.length - 1)) + 1) / 2)
      s(c b, c (b + 1)) := by
    refine ⟨s(x, y), he, hne, c b, Sym2.mem_mk_left _ _, x, Sym2.mem_mk_left _ _,
      (W1.copy rfl hupb').append (W2.copy rfl hw').reverse, ?_⟩
    simp only [Walk.length_append, Walk.length_reverse, Walk.length_copy, hW1, hW2]
    omega
  have hmin : depth (exH P l) (exX P l) x + depth (exH P l) (exX P l) y ≤
      2 * min (depth (exH P l) (exX P l) x) (depth (exH P l) (exX P l) y) + 1 := by omega
  have hcard : depth (exH P l) (exX P l) x + depth (exH P l) (exX P l) y + 2 ≤
      Fintype.card V := by
    obtain ⟨lx, -, nx, -, -, mx⟩ := fd_arm_spec hpar _ x hxR rfl
    obtain ⟨ly, -, ny, -, -, my⟩ := fd_arm_spec hpar _ y hyR rfl
    have hnd : (fdArm a.1 (depth (exH P l) (exX P l) x) x ++
        fdArm a.1 (depth (exH P l) (exX P l) y) y).Nodup := by
      rw [List.nodup_append]
      refine ⟨nx, ny, fun u hu v hv huv => ?_⟩
      subst huv
      exact hroot (((mx u hu).2.1).symm.trans ((my u hv).2.1))
    have := hnd.length_le_card
    rw [List.length_append, lx, ly] at this
    omega
  refine ⟨s - (τ.length - 1), ?_, ?_, s(c b, c (b + 1)), c b, b, x, κ, hg, hcrowd,
    Sym2.mem_mk_left _ _, ?_, ?_, Sym2.mem_mk_left _ _, ?_, ?_, ?_, ?_⟩
  · rw [mul_assoc, ← hAh]
    omega
  · omega
  · rw [show 40 * C₀ * h = 40 * C0h by rw [hC0h, mul_assoc]]
    exact h40
  · show 1 ≤ depth (exH P l) (exX P l) ((same_charged_up a.1)^[b] (c b))
    rw [hupb]
    omega
  · show (same_charged_up a.1)^[κ] x = (same_charged_up a.1)^[b] (c b)
    rw [hupb, hw]
  · show depth (exH P l) (exX P l) x =
      depth (exH P l) (exX P l) ((same_charged_up a.1)^[b] (c b)) + κ
    rw [hupb]
    omega
  · rw [show 2 * C₀ * h = 2 * C0h by rw [hC0h, mul_assoc]]
    exact hκb
  · rw [show 2 * C₀ * h = 2 * C0h by rw [hC0h, mul_assoc]]
    simp only [edgeDepth, Sym2.lift_mk]
    have hm1 := min_le_left (depth (exH P l) (exX P l) (c b))
      (depth (exH P l) (exX P l) (c (b + 1)))
    omega

end N

open N in
/-- **[FD-F7]** restated under the name of the task (`fore_f7_proof`), verbatim frozen type. -/
theorem fore_f7_proof {d : ℕ} (hd : 2 ≤ d) : ForeF7Stmt d := N.fore_f7 hd

end SCForest
end CritFPTAS
