import CritFPTAS.d6phiDefs

/-!
# d6phi node `filter_splice` (R04 Lemma C, the splice lemma)

Frozen statement: `lean/CritFPTAS/SCPhiNodes.lean:307`, theorem `CritFPTAS.SC.Phi.Filter.filter_splice`
(v1). Proved here as `Filter.N.filter_splice` (and the alias `Filter.N.filter_splice_proof`) with the
verbatim type; `may_assume`: none.

Source (R04 Lemma C): "Let e < l. Let E be a walk issued at e and L a walk issued at l, with: L empty
or L_1 ≠ v_{l−1}; n(E) ≤ l − e − D − 1. Then for all p ≤ |E|, q ≤ |L| and every walk κ from E_p to
L_q with |κ| ≤ D, the walk R := E[0..p] ⋆ κ ⋆ L[0..q]^rev is not the natural route
N := (v_e, …, v_l)."

## Proof

Suppose `R = splice E κ L p q = natRoute v e l`.

1. Lengths: `|R| = (p+1) + (|κ|−1) + q` and `|natRoute v e l| = l+1−e`.
2. `q = 0`. Then `R = E[0..p] ⋆ κ`, so `E_r = v_{e+r}` for `r ≤ p` and `e + p ≤ l ≤ N`; hence
   `n(E) ≥ p` (`filter_splice_natRun_ge`, the converse of `filter_d_natRun_prefix`). With
   `|κ| ≤ D + 1` the lengths give `l − e ≤ p + D ≤ n(E) + D`, against `n(E) + D + 1 ≤ l − e`.
3. `q ≥ 1`. Rewrite `R = E[0..p−1] ++ κ.dropLast ++ L[0..q]^rev` (`filter_splice_eq`, using
   `κ_0 = E_p` and `κ_last = L_q`); its element before last is `L_1`, while that of the natural
   route is `v_{l−1}`: against `hLa` (here `|L| ≥ 2`).

The hypotheses `hvinj`, `hE0` and `hL0` are not needed.
-/

namespace CritFPTAS.SC.Phi.Filter.N

variable {V : Type*}

/-- The length of the natural route. -/
private theorem filter_splice_natRoute_length (v : ℕ → V) (e l : ℕ) :
    (natRoute v e l).length = l + 1 - e := by
  simp [natRoute]

/-- The entries of the natural route. -/
private theorem filter_splice_natRoute_get (v : ℕ → V) (e l r : ℕ) (hr : r < l + 1 - e) :
    (natRoute v e l)[r]? = some (v (e + r)) := by
  simp [natRoute, List.getElem?_range' hr]

/-- The length of the splice. -/
private theorem filter_splice_length (E κ L : List V) (p q : ℕ) (hp : p < E.length)
    (hq : q < L.length) : (splice E κ L p q).length = (p + 1) + (κ.length - 1) + q := by
  simp only [splice, List.length_append, List.length_take, List.length_tail, List.length_reverse]
  omega

variable [DecidableEq V]

/-- The converse of `filter_d_natRun_prefix`: a leg that follows the backbone on `[i, i + p]`
(with `i + p ≤ N`) has natural run at least `p`. -/
private theorem filter_splice_natRun_ge (v : ℕ → V) (N : ℕ) :
    ∀ (p : ℕ) (E : List V) (i : ℕ), p < E.length →
      (∀ r, 1 ≤ r → r ≤ p → E[r]? = some (v (i + r))) → i + p ≤ N → p ≤ natRun v N i E
  | 0, _, _, _, _, _ => Nat.zero_le _
  | p + 1, E, i, hp, hE, hN => by
    match E, hp, hE with
    | [], hp, _ => simp only [List.length_nil] at hp; omega
    | [_], hp, _ => simp only [List.length_singleton] at hp; omega
    | a :: b :: rest, hp, hE =>
      have hb : b = v (i + 1) := by
        have h := hE 1 le_rfl (by omega)
        simpa using h
      have e : natRun v N i (a :: b :: rest) = natRun v N (i + 1) (b :: rest) + 1 := by
        simp only [natRun]; rw [if_pos ⟨hb, by omega⟩]
      rw [e]
      have ih := filter_splice_natRun_ge v N p (b :: rest) (i + 1)
        (by simp only [List.length_cons] at hp ⊢; omega)
        (fun r hr1 hrp => by
          have h := hE (r + 1) (by omega) (by omega)
          rw [List.getElem?_cons_succ] at h
          rw [h]
          congr 2
          omega)
        (by omega)
      omega

omit [DecidableEq V] in
/-- The splice with its two junctions absorbed: `E[0..p] ⋆ κ ⋆ L[0..q]^rev =
E[0..p−1] ++ κ.dropLast ++ L[0..q]^rev` for a walk `κ` from `E_p` to `L_q`. -/
private theorem filter_splice_eq (E κ L : List V) (p q : ℕ) (hp : p < E.length)
    (hq : q < L.length) (hκ0 : κ.head? = E[p]?) (hκ1 : κ.getLast? = L[q]?) (hκ : κ ≠ []) :
    splice E κ L p q = E.take p ++ κ.dropLast ++ (L.take (q + 1)).reverse := by
  have h1 : E.take (p + 1) = E.take p ++ [E[p]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hp]; rfl
  have h2 : E[p] :: κ.tail = κ :=
    List.cons_head?_tail (by rw [hκ0, List.getElem?_eq_getElem hp]; rfl)
  have h3 : κ.dropLast ++ [L[q]] = κ := by
    have hd := List.dropLast_append_getLast hκ
    have hl : κ.getLast hκ = L[q] := by
      have hs := List.getLast?_eq_some_getLast hκ
      rw [hκ1, List.getElem?_eq_getElem hq] at hs
      exact (Option.some.inj hs).symm
    rw [hl] at hd
    exact hd
  have h4 : L.take (q + 1) = L.take q ++ [L[q]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hq]; rfl
  unfold splice
  rw [h1, h4, List.reverse_append, List.reverse_singleton, List.singleton_append, List.tail_cons]
  calc E.take p ++ [E[p]] ++ κ.tail ++ (L.take q).reverse
      = E.take p ++ (E[p] :: κ.tail) ++ (L.take q).reverse := by
        simp only [List.append_assoc, List.cons_append, List.nil_append]
    _ = E.take p ++ κ ++ (L.take q).reverse := by rw [h2]
    _ = E.take p ++ (κ.dropLast ++ [L[q]]) ++ (L.take q).reverse := by rw [h3]
    _ = E.take p ++ κ.dropLast ++ (L[q] :: (L.take q).reverse) := by
        simp only [List.append_assoc, List.cons_append, List.nil_append]

omit [DecidableEq V] in
/-- The entry of `L[0..q]^rev` before its last one is `L_1` (for `1 ≤ q < |L|`). -/
private theorem filter_splice_rev_get (L : List V) (q : ℕ) (hq1 : 1 ≤ q) (hq : q < L.length) :
    ((L.take (q + 1)).reverse)[q - 1]? = L[1]? := by
  have hm : (L.take (q + 1)).length = q + 1 := by
    rw [List.length_take]; omega
  rw [List.getElem?_reverse (by rw [hm]; omega), List.getElem?_take, hm, if_pos (by omega)]
  congr 1
  omega

-- `hvinj`, `hE0` and `hL0` are not used; the frozen statement is kept verbatim.
set_option linter.unusedVariables false in
/-- **R04 Lemma C (splice lemma)**: "Let e < l. Let E be a walk issued at e and L a walk issued at l,
with: L empty or L_1 ≠ v_{l−1}; n(E) ≤ l − e − D − 1. Then for all p ≤ |E|, q ≤ |L| and every walk κ
from E_p to L_q with |κ| ≤ D, the walk R := E[0..p] ⋆ κ ⋆ L[0..q]^rev is not the natural route
N := (v_e, …, v_l)." -/
theorem filter_splice (v : ℕ → V) (N e l D : ℕ) (E L κ : List V) (p q : ℕ) (hel : e < l)
    (hlN : l ≤ N) (hvinj : ∀ k k', k ≤ N → k' ≤ N → v k = v k' → k = k')
    (hE0 : E.head? = some (v e)) (hL0 : L.head? = some (v l))
    (hLa : L.length ≤ 1 ∨ L[1]? ≠ some (v (l - 1))) (hEb : natRun v N e E + D + 1 ≤ l - e)
    (hp : p < E.length) (hq : q < L.length) (hκ0 : κ.head? = E[p]?) (hκ1 : κ.getLast? = L[q]?)
    (hκ : κ ≠ []) (hκl : κ.length ≤ D + 1) :
    splice E κ L p q ≠ natRoute v e l := by
  intro h
  have hlen := congrArg List.length h
  rw [filter_splice_length E κ L p q hp hq, filter_splice_natRoute_length] at hlen
  have hκpos : 1 ≤ κ.length := List.length_pos_iff.mpr hκ
  rcases Nat.eq_zero_or_pos q with hq0 | hq1
  · -- `q = 0`: the splice is `E[0..p] ⋆ κ`, so `n(E) ≥ p`, and the lengths do not match
    subst hq0
    have hrun : p ≤ natRun v N e E := by
      refine filter_splice_natRun_ge v N p E e hp (fun r _ hrp => ?_) (by omega)
      have h1 : (splice E κ L p 0)[r]? = (natRoute v e l)[r]? := by rw [h]
      rw [filter_splice_natRoute_get v e l r (by omega)] at h1
      unfold splice at h1
      rw [List.getElem?_append_left
          (by simp only [List.length_append, List.length_take, List.length_tail]; omega),
        List.getElem?_append_left (by simp only [List.length_take]; omega), List.getElem?_take,
        if_pos (by omega)] at h1
      exact h1
    omega
  · -- `q ≥ 1`: the entry before last is `L_1 = v_{l−1}`
    rw [filter_splice_eq E κ L p q hp hq hκ0 hκ1 hκ] at h
    have hX : (E.take p ++ κ.dropLast).length = p + (κ.length - 1) := by
      simp only [List.length_append, List.length_take, List.length_dropLast]; omega
    have key : L[1]? = some (v (l - 1)) := by
      have h1 : (E.take p ++ κ.dropLast ++ (L.take (q + 1)).reverse)[p + (κ.length - 1) + (q - 1)]?
          = (natRoute v e l)[p + (κ.length - 1) + (q - 1)]? := by rw [h]
      rw [List.getElem?_append_right (by rw [hX]; omega), hX,
        show p + (κ.length - 1) + (q - 1) - (p + (κ.length - 1)) = q - 1 by omega,
        filter_splice_rev_get L q hq1 hq, filter_splice_natRoute_get v e l _ (by omega),
        show e + (p + (κ.length - 1) + (q - 1)) = l - 1 by omega] at h1
      exact h1
    rcases hLa with h' | h'
    · omega
    · exact h' key

set_option linter.unusedVariables false in
/-- The node under the task's name (`filter_splice_proof`): the same theorem. -/
theorem filter_splice_proof (v : ℕ → V) (N e l D : ℕ) (E L κ : List V) (p q : ℕ) (hel : e < l)
    (hlN : l ≤ N) (hvinj : ∀ k k', k ≤ N → k' ≤ N → v k = v k' → k = k')
    (hE0 : E.head? = some (v e)) (hL0 : L.head? = some (v l))
    (hLa : L.length ≤ 1 ∨ L[1]? ≠ some (v (l - 1))) (hEb : natRun v N e E + D + 1 ≤ l - e)
    (hp : p < E.length) (hq : q < L.length) (hκ0 : κ.head? = E[p]?) (hκ1 : κ.getLast? = L[q]?)
    (hκ : κ ≠ []) (hκl : κ.length ≤ D + 1) :
    splice E κ L p q ≠ natRoute v e l :=
  filter_splice v N e l D E L κ p q hel hlN hvinj hE0 hL0 hLa hEb hp hq hκ0 hκ1 hκ hκl

end CritFPTAS.SC.Phi.Filter.N
