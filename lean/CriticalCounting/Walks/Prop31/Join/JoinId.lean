import CriticalCounting.Walks.Prop31.Join.Tree

/-!
# Join/JoinId: the join identity (paper §8 "Joining two paths"; B3 S8.28)

Paper (`critical-counting-walks.tex`, §8, "Joining two paths"):

> For a prefix `p : x → v` let `U_p` be the lifted change at a fixed directed site `y` from deleting
> `v`, retaining the earlier emissions of `p` and any common fixed restrictions. … Indeed put
> `A_p = ‖U_p u‖²/(h_p + δ)` with `h_p` the residual Green entry as in Lemma 8.1. … Expand `h_p`
> into paths from `v` to `y`. Joining one to `p` gives a vertex-simple word, since every earlier
> pivot has been erased. … Each joined word has weight `d^{-length}`. … In the expanded sum one may
> multiply the split sum by any common nonnegative function of the joined word.

Blueprint B3 **S8.28** (join identity): for every `A : T_x → [0,∞)` and `φ : SP(x,y) → [0,∞)`,
`Σ_{p ∈ T_x} d^{-|p|} A_p Σ_{π ∈ SP_{V∖(D₀∪E_p)}(v_p, y)} d^{-|π|} φ(p·π)
   = Σ_{ω ∈ SP(x,y)} d^{-|ω|} φ(ω) Σ_{k ∈ adm(ω)} A_{p(ω,k)}`,
and with `φ ≡ 1` the inner sum on the left is `h_p`.
Proof: `(p, π) ↦ (p·π, |p|)` is a bijection onto the admitted splits.

## Lean

Start state `s₀` (blueprint: `⟨univ, x, ι⟩`), common fixed prior `D₀`, target vertex `y`.
Tree words are pairs `p = ⟨t, w⟩ : Σ t, Word d t` with `Live P s₀ t w`; `tree P s₀` is the finite
set of them (`t < |V|` is automatic, `live_lt_card`).

* `resSet P s₀ D₀ p = S_p ∖ D₀` (blueprint `V ∖ (D₀ ∪ E_p)` when `s₀.S = univ`), `vx P s₀ p = v_p`.
* `pathsIn G W a b`: simple paths of `G` from `a` to `b` with all vertices in `W` (head first,
  so `l.getLast? = some a`, `l.head? = some b`); `resG G d W a b = Σ_{π ∈ pathsIn W a b} d^{-|π|}`
  is the path matrix of `G[W]` (`G_W(a,b)`, `0` unless `a, b ∈ W`); `resG_symm` (reversal),
  `resG_univ` (`= green G d a b`), `resG_le_green`.
* `joinW P s₀ p π = π ++ (vlist p).tail` (the joined word `p·π`, head first).
* `splits P s₀ D₀ ω`: the admitted splits of `ω`, i.e. the tree words `p = ⟨k, w⟩` whose vertex
  list is the initial segment `ω_{≤k}` of `ω` and such that `ω_{≥k} ⊆ S_p ∖ D₀`. By `vlist_inj`
  there is at most one per `k` (`splits_fst_inj`, `card_splits_le`), so this is the blueprint's
  `{(k, p(ω,k)) : k ∈ adm(ω)}`.
* **`join_identity`** (S8.28, any real `A`, `φ`):
  `Σ_{p ∈ tree} d^{-|p|} A_p Σ_{π ∈ pathsIn (S_p∖D₀) v_p y} d^{-|π|} φ(p·π)
     = Σ_{ω ∈ pathsIn univ x y} d^{-|ω|} φ(ω) Σ_{p ∈ splits ω} A_p`.
  No port injectivity is needed for the identity itself (the split position and the tree word are
  both recorded); `PortInj` only makes the split at a given position unique (`card_splits_le`).
* `join_identity_one`: the case `φ ≡ 1`, with the inner sum `resG (S_p∖D₀) v_p y = h_p`.
* `sum_pathsIn_univ`: `Σ_{ω ∈ SP(x,y)} d^{-|ω|} = G(x,y)` (`green G d x y`).

## Deviations

* Real-valued `A`, `φ` (no sign condition is needed for an identity).
* `h_p` is written with paths from `v_p` to `y`; Lemma 8.1's `h` (from `y` to the target) is the
  same number by `resG_symm`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Prop31.Join

open Finset CriticalCounting CriticalCounting.Walks.HardCore
open CriticalCounting.HardCore.Walk CriticalCounting.HardCore.Geometry

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-! ### Simple paths inside a set and the residual Green entry -/

variable (G) in
/-- Simple paths of `G` from `a` to `b` (head first) with all vertices in `W`. -/
def pathsIn (W : Finset V) (a b : V) : Finset (List V) :=
  (SP G).filter fun l => l.getLast? = some a ∧ l.head? = some b ∧ ∀ v ∈ l, v ∈ W

variable (G d) in
/-- The path matrix of `G[W]`: `G_W(a, b) = Σ_{π : a → b simple in W} d^{-|π|}`. -/
def resG (W : Finset V) (a b : V) : ℝ := ∑ l ∈ pathsIn G W a b, wt d l

lemma mem_pathsIn {W : Finset V} {a b : V} {l : List V} :
    l ∈ pathsIn G W a b ↔
      l ∈ SP G ∧ l.getLast? = some a ∧ l.head? = some b ∧ ∀ v ∈ l, v ∈ W := by
  simp [pathsIn]

lemma resG_nonneg (W : Finset V) (a b : V) : 0 ≤ resG G d W a b :=
  sum_nonneg fun _ _ => wt_nonneg d _

lemma resG_eq_sum_SP (W : Finset V) (a b : V) :
    resG G d W a b = ∑ l ∈ SP G,
      if l.getLast? = some a ∧ l.head? = some b ∧ ∀ v ∈ l, v ∈ W then wt d l else 0 := by
  rw [resG, pathsIn, sum_filter]

/-- **Reversal**: `G_W(a, b) = G_W(b, a)`. -/
theorem resG_symm (W : Finset V) (a b : V) : resG G d W a b = resG G d W b a := by
  rw [resG_eq_sum_SP, resG_eq_sum_SP, ← sum_SP_reverse]
  refine sum_congr rfl fun l _ => ?_
  simp only [List.getLast?_reverse, List.head?_reverse, List.mem_reverse, wt, List.length_reverse]
  by_cases h1 : l.head? = some a <;> by_cases h2 : l.getLast? = some b <;> simp [h1, h2, and_comm]

/-- With no deletions, `G_V(a, b) = G(a, b)`. -/
theorem resG_univ (a b : V) : resG G d univ a b = green G d a b := by
  rw [resG_eq_sum_SP, green_eq_sum_SP]
  refine sum_congr rfl fun l _ => ?_
  simp

lemma resG_le_green (W : Finset V) (a b : V) : resG G d W a b ≤ green G d a b := by
  rw [resG_eq_sum_SP, green_eq_sum_SP]
  refine sum_le_sum fun l _ => ?_
  by_cases h : l.getLast? = some a ∧ l.head? = some b
  · rw [if_pos h]; split_ifs
    · exact le_rfl
    · exact wt_nonneg d l
  · rw [if_neg h, if_neg fun h' => h ⟨h'.1, h'.2.1⟩]

/-- Monotonicity in the set. -/
lemma resG_mono {W W' : Finset V} (hW : W ⊆ W') (a b : V) : resG G d W a b ≤ resG G d W' a b := by
  rw [resG_eq_sum_SP, resG_eq_sum_SP]
  refine sum_le_sum fun l _ => ?_
  by_cases h : l.getLast? = some a ∧ l.head? = some b ∧ ∀ v ∈ l, v ∈ W
  · rw [if_pos h, if_pos ⟨h.1, h.2.1, fun v hv => hW (h.2.2 v hv)⟩]
  · rw [if_neg h]; split_ifs
    · exact wt_nonneg d l
    · exact le_rfl

/-- A blocked endpoint gives zero: `a ∉ W ⇒ G_W(a, b) = 0`. -/
lemma resG_of_not_mem {W : Finset V} {a : V} (ha : a ∉ W) (b : V) : resG G d W a b = 0 := by
  rw [resG]
  refine sum_eq_zero fun l hl => ?_
  obtain ⟨-, h1, -, h3⟩ := mem_pathsIn.mp hl
  exact absurd (h3 a (List.mem_of_getLast? h1)) ha

/-- `Σ_{ω ∈ SP(x,y)} d^{-|ω|} = G(x, y)`. -/
theorem sum_pathsIn_univ (a b : V) : ∑ l ∈ pathsIn G univ a b, wt d l = green G d a b :=
  resG_univ a b

/-! ### The tree, joined words, admitted splits -/

variable (P : PortNumbering G d) (s₀ : HState V d) (D₀ : Finset V)

/-- The prefix tree of `s₀` as a finite set of words `⟨t, w⟩`. -/
def tree : Finset (Σ t, Word d t) :=
  (range (Fintype.card V)).sigma fun t => univ.filter (Live P s₀ t)

/-- The last vertex `v_p` of a tree word. -/
def vx (p : Σ t, Word d t) : V := (stOf P s₀ p.1 p.2).x

/-- The residual set `S_p ∖ D₀` (blueprint `V ∖ (D₀ ∪ E_p)` for `s₀.S = univ`). -/
def resSet (p : Σ t, Word d t) : Finset V := (stOf P s₀ p.1 p.2).S \ D₀

/-- The joined word `p·π` (head first): `π` from `v_p` to `y`, then the strict prefix of `p`. -/
def joinW (p : Σ t, Word d t) (π : List V) : List V := π ++ (vlist P s₀ p.1 p.2).tail

/-- The admitted splits of a word `ω` (head first): tree words `p = ⟨k, w⟩` whose vertex list is
the initial segment `ω_{≤k}` and with `ω_{≥k} ⊆ S_p ∖ D₀`. -/
def splits (ω : List V) : Finset (Σ t, Word d t) :=
  (range ω.length).sigma fun k => univ.filter fun w =>
    Live P s₀ k w ∧ vlist P s₀ k w = ω.drop (ω.length - 1 - k) ∧
      ∀ v ∈ ω.take (ω.length - k), v ∈ (stOf P s₀ k w).S \ D₀

variable {P s₀ D₀}

lemma mem_tree {p : Σ t, Word d t} : p ∈ tree P s₀ ↔ Live P s₀ p.1 p.2 := by
  simp only [tree, mem_sigma, mem_range, mem_filter, mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨live_lt_card h, h⟩⟩

lemma mem_splits {ω : List V} {p : Σ t, Word d t} :
    p ∈ splits P s₀ D₀ ω ↔ p.1 < ω.length ∧ Live P s₀ p.1 p.2 ∧
      vlist P s₀ p.1 p.2 = ω.drop (ω.length - 1 - p.1) ∧
      ∀ v ∈ ω.take (ω.length - p.1), v ∈ resSet P s₀ D₀ p := by
  simp [splits, resSet]

/-- At most one admitted split per position (`PortInj`). -/
lemma splits_fst_inj (hinj : PortInj P) {ω : List V} {p q : Σ t, Word d t}
    (hp : p ∈ splits P s₀ D₀ ω) (hq : q ∈ splits P s₀ D₀ ω) (h : p.1 = q.1) : p = q := by
  obtain ⟨t, w⟩ := p
  obtain ⟨t', w'⟩ := q
  simp only at h
  subst h
  obtain ⟨-, hl, hv, -⟩ := mem_splits.mp hp
  obtain ⟨-, hl', hv', -⟩ := mem_splits.mp hq
  have : w = w' := vlist_inj hinj hl hl' (hv.trans hv'.symm)
  rw [this]

lemma card_splits_le (hinj : PortInj P) (ω : List V) : (splits P s₀ D₀ ω).card ≤ ω.length := by
  have := card_le_card_of_injOn (fun p : Σ t, Word d t => p.1) (s := splits P s₀ D₀ ω)
    (t := range ω.length)
    (fun p hp => mem_range.mpr (mem_splits.mp hp).1)
    (fun p hp q hq h => splits_fst_inj hinj hp hq h)
  simpa using this

/-! ### The bijection -/

lemma join_eq_dropLast_append {p : Σ t, Word d t} {π : List V}
    (hπ : π.getLast? = some (vx P s₀ p)) :
    joinW P s₀ p π = π.dropLast ++ vlist P s₀ p.1 p.2 := by
  have hne : π ≠ [] := by rintro rfl; simp at hπ
  have hl : π.getLast hne = vx P s₀ p := by
    rw [List.getLast?_eq_some_getLast hne] at hπ; exact Option.some.inj hπ
  rw [joinW, vlist_tail p.1 p.2]
  conv_lhs => rw [← List.dropLast_concat_getLast hne, hl]
  simp [vx]

/-- Joining gives a simple path from `x` to `y`, and `|p|` is an admitted split of it. -/
lemma join_mem {p : Σ t, Word d t} (hp : p ∈ tree P s₀) {y : V} {π : List V}
    (hπ : π ∈ pathsIn G (resSet P s₀ D₀ p) (vx P s₀ p) y) :
    joinW P s₀ p π ∈ pathsIn G univ s₀.x y ∧ p ∈ splits P s₀ D₀ (joinW P s₀ p π) := by
  have hlive := mem_tree.mp hp
  obtain ⟨hSP, hlast, hhead, hW⟩ := mem_pathsIn.mp hπ
  obtain ⟨hne, hnd, hch⟩ := mem_SP.mp hSP
  have hjd := join_eq_dropLast_append (P := P) (s₀ := s₀) hlast
  have hlenπ : 0 < π.length := List.length_pos_of_ne_nil hne
  have hlen : (joinW P s₀ p π).length = π.length + p.1 := by
    rw [joinW, List.length_append, List.length_tail, length_vlist]; omega
  have hdl : π.dropLast.length = π.length - 1 := List.length_dropLast
  refine ⟨mem_pathsIn.mpr ⟨mem_SP.mpr ⟨?_, ?_, ?_⟩, ?_, ?_, fun _ _ => mem_univ _⟩, ?_⟩
  · intro h; rw [joinW] at h; exact hne (List.append_eq_nil_iff.mp h).1
  · rw [joinW, List.nodup_append]
    refine ⟨hnd, (vlist_nodup hlive).sublist (List.tail_sublist _), fun a ha b hb hab => ?_⟩
    subst hab
    exact vlist_tail_not_mem hlive a hb (mem_sdiff.mp (hW a ha)).1
  · rw [joinW, List.isChain_append]
    refine ⟨hch, (vlist_chain hlive).infix (List.tail_suffix _).isInfix, fun a ha b hb => ?_⟩
    rw [hlast] at ha
    obtain rfl := Option.mem_some_iff.mp ha |>.symm
    have hc := vlist_chain hlive (P := P) (s₀ := s₀)
    rw [vlist_tail] at hc
    rcases htl : (vlist P s₀ p.1 p.2).tail with _ | ⟨c, l⟩
    · rw [htl] at hb; simp at hb
    · rw [htl] at hb hc
      obtain rfl : b = c := (Option.mem_some_iff.mp hb).symm
      exact (List.isChain_cons_cons.mp hc).1
  · rw [hjd, List.getLast?_append_of_ne_nil _ (vlist_ne_nil _ _), vlist_getLast]
  · rw [joinW, List.head?_append, hhead]; rfl
  · refine mem_splits.mpr ⟨by omega, hlive, ?_, ?_⟩
    · rw [hjd, List.drop_left']
      rw [List.length_append, length_vlist, hdl]; omega
    · intro v hv
      rw [hlen, show π.length + p.1 - p.1 = π.length by omega, joinW, List.take_left' rfl] at hv
      exact hW v hv

/-- Splitting an admitted word gives back a tree word and a path inside its residual set. -/
lemma split_mem {y : V} {ω : List V} (hω : ω ∈ pathsIn G univ s₀.x y) {p : Σ t, Word d t}
    (hp : p ∈ splits P s₀ D₀ ω) :
    p ∈ tree P s₀ ∧ ω.take (ω.length - p.1) ∈ pathsIn G (resSet P s₀ D₀ p) (vx P s₀ p) y ∧
      joinW P s₀ p (ω.take (ω.length - p.1)) = ω := by
  obtain ⟨hk, hlive, hv, hW⟩ := mem_splits.mp hp
  obtain ⟨hSP, -, hhead, -⟩ := mem_pathsIn.mp hω
  obtain ⟨hne, hnd, hch⟩ := mem_SP.mp hSP
  set m := ω.length - 1 - p.1 with hm
  have hn : ω.length - p.1 = m + 1 := by omega
  -- ω = ω.take m ++ (v_p :: tail)
  have hsplit : ω = ω.take m ++ vx P s₀ p :: (vlist P s₀ p.1 p.2).tail := by
    conv_lhs => rw [← List.take_append_drop m ω]
    rw [← hv, vlist_tail]; rfl
  have htake_len : (ω.take m).length = m := by
    rw [List.length_take]; omega
  have htake : ω.take (m + 1) = ω.take m ++ [vx P s₀ p] := by
    conv_lhs => rw [hsplit]
    rw [List.take_append, htake_len, List.take_of_length_le (by simp),
      show m + 1 - m = 1 by omega]
    simp
  refine ⟨mem_tree.mpr hlive, mem_pathsIn.mpr ⟨mem_SP.mpr ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · rw [hn, htake]; simp
  · exact hnd.sublist (List.take_sublist _ _)
  · exact hch.take _
  · rw [hn, htake]; simp
  · rw [List.head?_take, if_neg (by omega), hhead]
  · exact hW
  · rw [joinW, hv, List.tail_drop, show m + 1 = ω.length - p.1 by omega, List.take_append_drop]

/-- **S8.28 (join identity)**. For all real `A` on tree words and `φ` on words:
`Σ_{p ∈ T} d^{-|p|} A_p Σ_{π ∈ SP_{S_p∖D₀}(v_p, y)} d^{-|π|} φ(p·π)
   = Σ_{ω ∈ SP(x, y)} d^{-|ω|} φ(ω) Σ_{p ∈ splits ω} A_p`. -/
theorem join_identity (y : V) (A : (Σ t, Word d t) → ℝ) (φ : List V → ℝ) :
    ∑ p ∈ tree P s₀, ((d : ℝ) ^ p.1)⁻¹ * A p *
        ∑ π ∈ pathsIn G (resSet P s₀ D₀ p) (vx P s₀ p) y, wt d π * φ (joinW P s₀ p π)
      = ∑ ω ∈ pathsIn G univ s₀.x y, wt d ω * φ ω * ∑ p ∈ splits P s₀ D₀ ω, A p := by
  simp_rw [mul_sum]
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun a => ⟨joinW P s₀ a.1 a.2, a.1⟩)
    (fun b => ⟨b.2, b.1.take (b.1.length - b.2.1)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨p, π⟩ h
    obtain ⟨hp, hπ⟩ := mem_sigma.mp h
    exact mem_sigma.mpr (join_mem hp hπ)
  · rintro ⟨ω, p⟩ h
    obtain ⟨hω, hp⟩ := mem_sigma.mp h
    obtain ⟨h1, h2, -⟩ := split_mem hω hp
    exact mem_sigma.mpr ⟨h1, h2⟩
  · rintro ⟨p, π⟩ h
    obtain ⟨-, hπ⟩ := mem_sigma.mp h
    have hlen : (joinW P s₀ p π).length - p.1 = π.length := by
      rw [joinW, List.length_append, List.length_tail, length_vlist]; omega
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
    rw [hlen, joinW, List.take_left' rfl]
  · rintro ⟨ω, p⟩ h
    obtain ⟨hω, hp⟩ := mem_sigma.mp h
    obtain ⟨-, -, h3⟩ := split_mem hω hp
    simp only [h3]
  · rintro ⟨p, π⟩ h
    obtain ⟨-, hπ⟩ := mem_sigma.mp h
    obtain ⟨hSP, -, -, -⟩ := mem_pathsIn.mp hπ
    have hpos : 0 < π.length := List.length_pos_of_ne_nil (mem_SP.mp hSP).1
    have hlen : (joinW P s₀ p π).length - 1 = (π.length - 1) + p.1 := by
      rw [joinW, List.length_append, List.length_tail, length_vlist]; omega
    simp only [wt, hlen, pow_add, mul_inv]
    ring

/-- **S8.28 with `φ ≡ 1`**: the inner sum is the residual Green entry `h_p = G_{S_p∖D₀}(v_p, y)`. -/
theorem join_identity_one (y : V) (A : (Σ t, Word d t) → ℝ) :
    ∑ p ∈ tree P s₀, ((d : ℝ) ^ p.1)⁻¹ * A p * resG G d (resSet P s₀ D₀ p) (vx P s₀ p) y
      = ∑ ω ∈ pathsIn G univ s₀.x y, wt d ω * ∑ p ∈ splits P s₀ D₀ ω, A p := by
  have h := join_identity (P := P) (s₀ := s₀) (D₀ := D₀) y A (fun _ => 1)
  simp only [mul_one] at h
  rw [← h]
  rfl

end CriticalCounting.Walks.Prop31.Join
