import CritFPTAS.SCHrelLib

/-!
# schrel node `g3Sh_counted` (the route of (G3) test 2 is a `pairLen` summand)

Frozen statement: `lean/CritFPTAS/SCHrelNodes.lean`, theorem `CritFPTAS.SC.Hrel.g3Sh_counted`
(frozen v2; v1 sha256 `00f6ae21…cb8c`).  Proved here as `CritFPTAS.SC.Hrel.N.g3Sh_counted` with the
verbatim v2 type; `may_assume`: none.  (v2, statement review v1 P7: the v1 premise `hinj` was never
needed — the degenerate one-vertex route is excluded by a length count — and is dropped; the proof
body is unchanged.)

Source: `geometry.md:42`: "For the shifted test fix the initial natural length on the arriving
side. Its end is an injective translate of the issuer. The remaining arm and the offshoot intersect
at least at the endpoint. Splice at the first intersection on the remaining arm. A nonempty part
starting off the backbone survives at one of the two ends since these starts differ."

## Proof

Write `n = n(A)`, `a = i + n`, `A' = A[n..]` (the remaining arm, from `v_a`).  Let `p` be the first
index of `A'` on the offshoot `O` (it exists: the endpoint is on `O`) and `O_q = A'_p`.  The route is
`π = A'[0..p] ++ O[0..q)^rev`, from `v_a` to `v_k`, simple (first intersection) and of `p + q` edges.
If `π` were the natural route (of `|k − a| ≥ 1` edges):
* `p ≥ 1`: its second vertex `A_{n+1}` would be `v_{a+1}` (impossible by maximality of the natural
  run, `natRun_max`) or `v_{a−1}` (impossible: for `n = 0` by (I1a), for `n ≥ 1` since
  `A_{n−1} = v_{a−1}` and `A` is simple);
* `p = 0`: then `π = O[0..q]^rev`; `q = 0` is excluded by length, and for `q ≥ 1` its vertex before
  `v_k` is `O_1`, which is neither `v_{k−1}` nor `v_{k+1}` (the offshoot omits both backbone edges).
The split data: `A[0..n+p] = (v_i, …, v_a) ++ A'[1..p]` (`natRun_prefix`).
-/

namespace CritFPTAS.SC.Hrel.N

open CritFPTAS.SC.Phi.Filter (FGeom IsWalk splice natRun)

variable {V : Type} [DecidableEq V]

/-- The arm's first `n(A)+1` vertices are the natural route `(v_i, …, v_{i+n(A)})`. -/
theorem take_natRun (v : ℕ → V) (N i : ℕ) (A : List V) (hA0 : A.head? = some (v i)) :
    A.take (natRun v N i A + 1) = Phi.Filter.natRoute v i (i + natRun v N i A) := by
  apply List.ext_getElem?
  intro r
  rw [List.getElem?_take]
  by_cases hr : r < natRun v N i A + 1
  · rw [if_pos hr, natRun_prefix v N A i hA0 r (by omega), natRoute_getElem? _ _ _ _ (by omega)]
  · rw [if_neg hr, List.getElem?_eq_none]
    rw [natRoute_length]; omega

/-- **Node `g3Sh_counted`** (proof of the frozen v2 statement). -/
theorem g3Sh_counted [Fintype V] (X : FGeom V) [DecidableRel X.G.Adj] {D i k : ℕ} {A : List V}
    (h : G3Sh X D i k A) :
    ∃ (p q : ℕ) (π : List V), natRun X.v X.N i A + p < A.length ∧ q ≤ D ∧
      CoreCounted X.G (bb X) (p + q) (i + natRun X.v X.N i A) k π ∧
      A.take (natRun X.v X.N i A + p + 1) =
        Phi.Filter.natRoute X.v i (i + natRun X.v X.N i A) ++ (π.take (p + 1)).tail := by
  classical
  obtain ⟨hi, hk, ⟨hA0, hAnd, hAch, hA1⟩, ⟨O, z, ⟨hO0, hOnd, hOch, hOl, hOk1, hOk2⟩, hz, hzO⟩,
    hne⟩ := h
  set n := natRun X.v X.N i A with hn
  have hAne : A ≠ [] := by intro h; rw [h] at hA0; simp at hA0
  have hnA : n < A.length := natRun_lt X.v X.N A i hAne
  have ha : i + n ≤ X.N := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0]; simpa using hi
    · exact natRun_pos_le X.v X.N A i h0
  have hpre : ∀ r ≤ n, A[r]? = some (X.v (i + r)) := natRun_prefix X.v X.N A i hA0
  set A' := A.drop n with hA'
  have hA'len : A'.length = A.length - n := List.length_drop
  have hA'get : ∀ j, A'[j]? = A[n + j]? := fun j => List.getElem?_drop
  -- the first index of the remaining arm on the offshoot
  have hex : ∃ j, ∃ hj : j < A'.length, A'[j] ∈ O := by
    refine ⟨A'.length - 1, by omega, ?_⟩
    have h1 : A'[A'.length - 1]? = some z := by
      rw [← List.getLast?_eq_getElem?, hA', List.getLast?_drop, if_neg (by omega), hz]
    rw [List.getElem?_eq_getElem (by omega)] at h1
    rw [Option.some.inj h1]
    exact hzO
  have hspec := Nat.find_spec hex
  have hmin' : ∀ j, j < Nat.find hex → ¬ ∃ hj : j < A'.length, A'[j] ∈ O := fun j hj =>
    Nat.find_min hex hj
  generalize hpdef : Nat.find hex = p at hspec hmin'
  obtain ⟨hp, hpO⟩ := hspec
  have hpmin : ∀ j < p, ∀ hj : j < A'.length, A'[j] ∉ O := fun j hj hj' hmem =>
    hmin' j hj ⟨hj', hmem⟩
  obtain ⟨q, hq, hqe⟩ := List.mem_iff_getElem.1 hpO
  have hOq : q ≤ D := by omega
  have hA'ne : A' ≠ [] := by simp only [hA', ne_eq, List.drop_eq_nil_iff]; omega
  have hA'0 : A'[0]? = some (X.v (i + n)) := by rw [hA'get, Nat.add_zero, hpre n le_rfl]
  -- the route
  set π := A'.take (p + 1) ++ (O.take q).reverse with hπ
  have hπlen : π.length = p + q + 1 := by
    simp only [hπ, List.length_append, List.length_take, List.length_reverse]; omega
  have hπtake : π.take (p + 1) = A'.take (p + 1) := by
    rw [hπ, List.take_append_of_le_length (by rw [List.length_take]; omega)]
    exact List.take_of_length_le (List.length_take_le _ _)
  have hπhead : π.head? = some (X.v (i + n)) := by
    rw [hπ, List.head?_append_of_ne_nil _ (by
      intro h; rw [List.take_eq_nil_iff] at h; rcases h with h | h
      · omega
      · exact hA'ne h), List.head?_take, if_neg (by omega), List.head?_eq_getElem?, hA'0]
  have hO0' : O[0]? = some (X.v k) := by rw [← List.head?_eq_getElem?, hO0]
  have hπlast : π.getLast? = some (X.v k) := by
    rcases Nat.eq_zero_or_pos q with hq0 | hq0
    · subst hq0
      have e : (O.take 0).reverse = [] := rfl
      rw [hπ, e, List.append_nil, List.getLast?_take, if_neg (by omega), Nat.add_sub_cancel,
        List.getElem?_eq_getElem hp, Option.some_or, ← hqe, ← List.getElem?_eq_getElem hq]
      exact hO0'
    · rw [hπ, List.getLast?_append_of_ne_nil _ (by
        simp only [ne_eq, List.reverse_eq_nil_iff, List.take_eq_nil_iff]
        rintro (h | h)
        · omega
        · subst h; simp at hq), List.getLast?_reverse, List.head?_take, if_neg (by omega), hO0]
  -- the route as a reversed offshoot prefix when `p = 0`
  have hπ0 : p = 0 → π = (O.take (q + 1)).reverse := by
    intro hp0
    subst hp0
    have e1 : A'.take (0 + 1) = [O[q]] := by
      rw [hqe, List.take_one, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      rfl
    rw [hπ, e1, ← List.take_concat_get' O q hq, List.reverse_concat]
    rfl
  -- simple
  have hπnd : π.Nodup := by
    rw [hπ, List.nodup_append]
    refine ⟨(hAnd.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _),
      List.nodup_reverse.2 (hOnd.sublist (List.take_sublist _ _)), ?_⟩
    intro x hx y hy hxy
    subst hxy
    obtain ⟨j, hj, hje⟩ := List.mem_take_iff_getElem.1 hx
    obtain ⟨i', hi', hie⟩ := List.mem_take_iff_getElem.1 (List.mem_reverse.1 hy)
    by_cases hjp : j < p
    · exact hpmin j hjp (by omega) (hje ▸ List.mem_of_mem_take (List.mem_reverse.1 hy))
    · have hj' : j = p := by omega
      subst hj'
      have hiq : i' < q := by omega
      have := List.nodup_iff_getElem?_ne_getElem?.1 hOnd i' q hiq hq
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hq, hie, hqe, hje] at this
      exact this rfl
  -- a walk
  have hπch : List.IsChain X.G.Adj π := by
    have hA : List.IsChain X.G.Adj (A'.take p ++ [O[q]]) := by
      rw [hqe, List.take_concat_get' A' p hp]
      exact (hAch.drop n).take _
    have hB : List.IsChain X.G.Adj ([O[q]] ++ (O.take q).reverse) := by
      have h1 : List.IsChain X.G.Adj (O.take (q + 1)).reverse := by
        rw [List.isChain_reverse]
        exact (hOch.take _).imp fun a b hab => hab.symm
      rwa [← List.take_concat_get' O q hq, List.reverse_concat] at h1
    have := hA.append_overlap hB (List.cons_ne_nil _ _)
    rw [hπ]
    have e : A'.take (p + 1) = A'.take p ++ [O[q]] := by
      rw [hqe]; exact (List.take_concat_get' A' p hp).symm
    rw [e, List.append_assoc, List.singleton_append]
    rw [List.append_assoc, List.singleton_append] at this
    exact this
  -- nonnatural
  have hnat : π ≠ SCPathCount.natRoute (bb X) (i + n, none) (k, none) := by
    intro hEq
    have hlenEq := congrArg List.length hEq
    rcases lt_or_gt_of_ne hne with hak | hak
    · rw [natRoute_bb X hak.le hk] at hEq hlenEq
      rw [natRoute_length, hπlen] at hlenEq
      rcases Nat.eq_zero_or_pos p with hp0 | hp1
      · rw [hπ0 hp0] at hEq
        have hq1 : 1 ≤ q := by omega
        have h1 := congrArg (fun l => l[q - 1]?) hEq
        rw [List.getElem?_reverse (by rw [List.length_take]; omega), List.length_take,
          List.getElem?_take, if_pos (by omega),
          natRoute_getElem? _ _ _ _ (by omega)] at h1
        have e : min (q + 1) O.length - 1 - (q - 1) = 1 := by omega
        rw [e] at h1
        exact hOk2 (by omega) (by rw [h1]; congr 2; omega)
      · have h1 := congrArg (fun l => l[1]?) hEq
        rw [hπ, List.getElem?_append_left (by rw [List.length_take]; omega), List.getElem?_take,
          if_pos (by omega), hA'get, natRoute_getElem? _ _ _ _ (by omega)] at h1
        exact natRun_max X.v X.N A i (by omega) ⟨by rw [← hn, h1], by omega⟩
    · rw [natRoute_bb_rev X hak ha] at hEq hlenEq
      rw [List.length_reverse, natRoute_length, hπlen] at hlenEq
      rcases Nat.eq_zero_or_pos p with hp0 | hp1
      · rw [hπ0 hp0] at hEq
        have hq1 : 1 ≤ q := by omega
        have h1 := congrArg (fun l => l[q - 1]?) hEq
        rw [List.getElem?_reverse (by rw [List.length_take]; omega), List.length_take,
          List.getElem?_take, if_pos (by omega),
          List.getElem?_reverse (by rw [natRoute_length]; omega), natRoute_length,
          natRoute_getElem? _ _ _ _ (by omega)] at h1
        have e : min (q + 1) O.length - 1 - (q - 1) = 1 := by omega
        rw [e] at h1
        exact hOk1 (by omega) (by rw [h1]; congr 2; omega)
      · have h1 := congrArg (fun l => l[1]?) hEq
        rw [hπ, List.getElem?_append_left (by rw [List.length_take]; omega), List.getElem?_take,
          if_pos (by omega), hA'get, List.getElem?_reverse (by rw [natRoute_length]; omega),
          natRoute_length, natRoute_getElem? _ _ _ _ (by omega)] at h1
        rcases Nat.eq_zero_or_pos n with hn0 | hn1
        · rw [hn0] at h1
          exact hA1 (by omega) (by rw [h1]; congr 2; omega)
        · have h2 := hpre (n - 1) (by omega)
          have h3 := List.nodup_iff_getElem?_ne_getElem?.1 hAnd (n - 1) (n + 1) (by omega)
            (by omega)
          exact h3 (by rw [h2, h1]; congr 2; omega)
  refine ⟨p, q, π, by omega, hOq, ?_, ?_⟩
  · exact coreCounted_of X ha hk hne hπhead hπlast hπnd hπch (by rw [hπlen]) hnat
  · have htn := take_natRun X.v X.N i A hA0
    rw [← hn] at htn
    rw [hπtake, show n + p + 1 = (n + 1) + p by omega, List.take_add, htn]
    congr 1
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_take, List.getElem?_tail, List.getElem?_take, List.getElem?_drop, hA'get]
    by_cases hj : j < p
    · rw [if_pos hj, if_pos (by omega)]
      congr 1
      omega
    · rw [if_neg hj, if_neg (by omega)]
end CritFPTAS.SC.Hrel.N
