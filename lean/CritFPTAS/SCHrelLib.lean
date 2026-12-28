import CritFPTAS.SCHrelDefs

/-!
# H-rel: proved list and backbone helpers (`SCHrelLib`, sorry-free)

Obligation `schrel`.  Design log: `formalization/reports/SCHREL-design.md` §5.  Helpers shared by
the node proof files `SCHrelN_*.lean`; every declaration is **proved**.

* natural runs: `natRun_max`, `natRun_prefix` (adapted, with credit, from the root's private
  `Filter.N.filter_d_natRun_max`/`filter_d_natRun_prefix`, `d6phiN_filter_d.lean`), `natRun_lt`,
  `natRun_pos_le`, `natRun_take`;
* the backbone list: `bb_length`, `bb_getElem?`, `natRoute_bb` (the two natural routes agree),
  `natRoute_bb_rev`;
* splices: `splice_eq_of`, `splice_length`, `splice_take`, `splice_drop_rev`, `splice_head`,
  `splice_getLast`;
* `coreCounted_of`: a simple nonnatural route between two distinct backbone positions is a `pairLen`
  summand.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.SC.Hrel

open Finset
open CritFPTAS.SC.Phi.Filter (FGeom IsWalk splice natRun)

variable {V : Type} [DecidableEq V]

/-! ## Natural runs -/

/-- Maximality of the natural run (adapted from the root's private `filter_d_natRun_max`). -/
theorem natRun_max (v : ℕ → V) (N : ℕ) :
    ∀ (A : List V) (i : ℕ), natRun v N i A + 1 < A.length →
      ¬ (A[natRun v N i A + 1]? = some (v (i + natRun v N i A + 1)) ∧
        i + natRun v N i A + 1 ≤ N)
  | [], _, h => by simp at h
  | [_], _, h => by simp [natRun] at h
  | a :: b :: rest, i, h => by
      by_cases hc : b = v (i + 1) ∧ i + 1 ≤ N
      · have e : natRun v N i (a :: b :: rest) = natRun v N (i + 1) (b :: rest) + 1 := by
          simp only [natRun]; rw [if_pos hc]
        rw [e] at h ⊢
        have h' : natRun v N (i + 1) (b :: rest) + 1 < (b :: rest).length := by
          simp only [List.length_cons] at h ⊢; omega
        have ih := natRun_max v N (b :: rest) (i + 1) h'
        have e1 : i + (natRun v N (i + 1) (b :: rest) + 1) + 1 =
            i + 1 + natRun v N (i + 1) (b :: rest) + 1 := by omega
        rw [e1]
        simpa only [List.getElem?_cons_succ] using ih
      · have e : natRun v N i (a :: b :: rest) = 0 := by
          simp only [natRun]; rw [if_neg hc]
        rw [e]
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Nat.add_zero, zero_add]
        exact hc

/-- The natural run follows the backbone (adapted from the root's private
`filter_d_natRun_prefix`). -/
theorem natRun_prefix (v : ℕ → V) (N : ℕ) :
    ∀ (A : List V) (i : ℕ), A.head? = some (v i) →
      ∀ r ≤ natRun v N i A, A[r]? = some (v (i + r))
  | [], _, h, _, _ => by simp at h
  | [a], i, h, r, hr => by
      simp only [natRun, Nat.le_zero] at hr
      subst hr
      simpa using h
  | a :: b :: rest, i, h, r, hr => by
      by_cases hc : b = v (i + 1) ∧ i + 1 ≤ N
      · have e : natRun v N i (a :: b :: rest) = natRun v N (i + 1) (b :: rest) + 1 := by
          simp only [natRun]; rw [if_pos hc]
        rw [e] at hr
        cases r with
        | zero => simpa using h
        | succ s =>
          have ih := natRun_prefix v N (b :: rest) (i + 1) (by simp [hc.1]) s (by omega)
          rw [List.getElem?_cons_succ, ih]
          congr 2
          omega
      · have e : natRun v N i (a :: b :: rest) = 0 := by
          simp only [natRun]; rw [if_neg hc]
        rw [e, Nat.le_zero] at hr
        subst hr
        simpa using h

/-- The natural run of a nonempty list is shorter than the list. -/
theorem natRun_lt (v : ℕ → V) (N : ℕ) :
    ∀ (A : List V) (i : ℕ), A ≠ [] → natRun v N i A < A.length
  | [], _, h => absurd rfl h
  | [_], _, _ => by simp [natRun]
  | a :: b :: rest, i, _ => by
      by_cases hc : b = v (i + 1) ∧ i + 1 ≤ N
      · have e : natRun v N i (a :: b :: rest) = natRun v N (i + 1) (b :: rest) + 1 := by
          simp only [natRun]; rw [if_pos hc]
        rw [e]
        have := natRun_lt v N (b :: rest) (i + 1) (List.cons_ne_nil _ _)
        simp only [List.length_cons] at this ⊢
        omega
      · have e : natRun v N i (a :: b :: rest) = 0 := by
          simp only [natRun]; rw [if_neg hc]
        rw [e]
        simp

/-- A positive natural run stays on the backbone positions `≤ N`. -/
theorem natRun_pos_le (v : ℕ → V) (N : ℕ) :
    ∀ (A : List V) (i : ℕ), 1 ≤ natRun v N i A → i + natRun v N i A ≤ N
  | [], _, h => by simp [natRun] at h
  | [_], _, h => by simp [natRun] at h
  | a :: b :: rest, i, h => by
      by_cases hc : b = v (i + 1) ∧ i + 1 ≤ N
      · have e : natRun v N i (a :: b :: rest) = natRun v N (i + 1) (b :: rest) + 1 := by
          simp only [natRun]; rw [if_pos hc]
        rw [e] at h ⊢
        by_cases h0 : natRun v N (i + 1) (b :: rest) = 0
        · rw [h0]; omega
        · have := natRun_pos_le v N (b :: rest) (i + 1) (by omega)
          omega
      · have e : natRun v N i (a :: b :: rest) = 0 := by
          simp only [natRun]; rw [if_neg hc]
        rw [e] at h
        omega

/-! ## The backbone list -/

theorem bb_length (X : FGeom V) : (bb X).length = X.N + 1 := by
  simp [bb]

theorem bb_getElem? (X : FGeom V) {k : ℕ} (hk : k ≤ X.N) : (bb X)[k]? = some (X.v k) := by
  unfold bb
  rw [List.getElem?_map, List.getElem?_range (by omega)]
  rfl

theorem natRoute_length (v : ℕ → V) (e l : ℕ) :
    (Phi.Filter.natRoute v e l).length = l + 1 - e := by
  simp [Phi.Filter.natRoute]

theorem natRoute_getElem? (v : ℕ → V) (e l r : ℕ) (hr : r < l + 1 - e) :
    (Phi.Filter.natRoute v e l)[r]? = some (v (e + r)) := by
  simp [Phi.Filter.natRoute, List.getElem?_range' hr]

/-- The forward segment of the backbone list is the root natural route. -/
theorem drop_take_bb (X : FGeom V) {e l : ℕ} (hel : e ≤ l) (hl : l ≤ X.N) :
    ((bb X).drop e).take (l + 1 - e) = Phi.Filter.natRoute X.v e l := by
  apply List.ext_getElem?
  intro r
  rw [List.getElem?_take, List.getElem?_drop]
  by_cases hr : r < l + 1 - e
  · rw [if_pos hr, natRoute_getElem? _ _ _ _ hr, bb_getElem? X (by omega)]
  · rw [if_neg hr, List.getElem?_eq_none]
    rw [natRoute_length]; omega

/-- **The two natural routes agree** (forward orientation): the (N1) natural route between the core
labels `(e, none)`, `(l, none)` of `bb X` is the root's `natRoute v e l` (`e ≤ l ≤ N`). -/
theorem natRoute_bb (X : FGeom V) {e l : ℕ} (hel : e ≤ l) (hl : l ≤ X.N) :
    SCPathCount.natRoute (bb X) (e, none) (l, none) = Phi.Filter.natRoute X.v e l := by
  unfold SCPathCount.natRoute SCPathCount.seg
  simp only [Option.toList_none, List.nil_append, List.append_nil]
  rw [if_pos hel]
  exact drop_take_bb X hel hl

/-- The (N1) natural route in the backward orientation (`l < e ≤ N`). -/
theorem natRoute_bb_rev (X : FGeom V) {e l : ℕ} (hle : l < e) (he : e ≤ X.N) :
    SCPathCount.natRoute (bb X) (e, none) (l, none) = (Phi.Filter.natRoute X.v l e).reverse := by
  unfold SCPathCount.natRoute SCPathCount.seg
  simp only [Option.toList_none, List.nil_append, List.append_nil]
  rw [if_neg (by omega)]
  rw [drop_take_bb X hle.le he]

/-! ## Splices -/

/-- The splice with its junctions absorbed (the root's private `filter_splice_eq`, re-proved in the
form `E[0..p) ++ μ ++ L[0..q)^rev`). -/
theorem splice_eq_of (E μ L : List V) (p q : ℕ) (hp : p < E.length) (hq : q < L.length)
    (hμ0 : μ.head? = E[p]?) :
    splice E μ L p q = E.take p ++ μ ++ (L.take q).reverse := by
  have h1 : E.take (p + 1) = E.take p ++ [E[p]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hp]; rfl
  have h2 : E[p] :: μ.tail = μ :=
    List.cons_head?_tail (by rw [hμ0, List.getElem?_eq_getElem hp]; rfl)
  have h4 : L.take (q + 1) = L.take q ++ [L[q]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hq]; rfl
  unfold splice
  rw [h1, h4, List.reverse_append, List.reverse_singleton, List.singleton_append, List.tail_cons]
  calc E.take p ++ [E[p]] ++ μ.tail ++ (L.take q).reverse
      = E.take p ++ (E[p] :: μ.tail) ++ (L.take q).reverse := by
        simp only [List.append_assoc, List.cons_append, List.nil_append]
    _ = E.take p ++ μ ++ (L.take q).reverse := by rw [h2]

theorem splice_length (E μ L : List V) (p q : ℕ) (hp : p < E.length) (hq : q < L.length)
    (hμ0 : μ.head? = E[p]?) :
    (splice E μ L p q).length = p + μ.length + q := by
  rw [splice_eq_of E μ L p q hp hq hμ0]
  simp only [List.length_append, List.length_take, List.length_reverse]
  omega

theorem splice_take (E μ L : List V) (p q : ℕ) (hp : p < E.length) :
    (splice E μ L p q).take (p + 1) = E.take (p + 1) := by
  unfold splice
  rw [List.append_assoc, List.take_append_of_le_length (by rw [List.length_take]; omega)]
  exact List.take_of_length_le (List.length_take_le _ _)

theorem splice_drop_rev (E μ L : List V) (p q : ℕ) (hp : p < E.length) (hq : q < L.length)
    (hμ0 : μ.head? = E[p]?) (hμ1 : μ.getLast? = L[q]?) (hμ : μ ≠ []) :
    ((splice E μ L p q).drop (p + (μ.length - 1))).reverse = L.take (q + 1) := by
  rw [splice_eq_of E μ L p q hp hq hμ0]
  have hμd : μ = μ.dropLast ++ [L[q]] := by
    have hd := (List.dropLast_append_getLast hμ).symm
    have hl : μ.getLast hμ = L[q] := by
      have hs := List.getLast?_eq_some_getLast hμ
      rw [hμ1, List.getElem?_eq_getElem hq] at hs
      exact (Option.some.inj hs).symm
    rw [hl] at hd
    exact hd
  have hlen : (E.take p ++ μ.dropLast).length = p + (μ.length - 1) := by
    simp only [List.length_append, List.length_take, List.length_dropLast]; omega
  have e1 : E.take p ++ μ ++ (L.take q).reverse =
      (E.take p ++ μ.dropLast) ++ (L[q] :: (L.take q).reverse) := by
    conv_lhs => rw [hμd]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [e1, List.drop_append_of_le_length (by rw [hlen]), ← hlen, List.drop_length,
    List.nil_append]
  rw [List.take_add_one, List.getElem?_eq_getElem hq]
  simp

theorem splice_head (E μ L : List V) (p q : ℕ) (hp : p < E.length) :
    (splice E μ L p q).head? = E.head? := by
  unfold splice
  rw [List.append_assoc, List.head?_append_of_ne_nil _ (by
    intro h; rw [List.take_eq_nil_iff] at h; rcases h with h | h <;> simp_all)]
  rw [List.head?_take]
  simp

theorem splice_getLast (E μ L : List V) (p q : ℕ) (hp : p < E.length) (hq : q < L.length)
    (hμ0 : μ.head? = E[p]?) (hμ1 : μ.getLast? = L[q]?) (hμ : μ ≠ []) :
    (splice E μ L p q).getLast? = L.head? := by
  rw [splice_eq_of E μ L p q hp hq hμ0]
  cases q with
  | zero =>
    simp only [List.take_zero, List.reverse_nil, List.append_nil]
    rw [List.getLast?_append_of_ne_nil _ hμ, hμ1]
    cases L with
    | nil => simp at hq
    | cons a L => simp
  | succ q =>
    rw [List.getLast?_append_of_ne_nil _ (by
      simp only [ne_eq, List.reverse_eq_nil_iff, List.take_eq_nil_iff]
      rintro (h | h)
      · omega
      · subst h; simp at hq)]
    rw [List.getLast?_reverse, List.head?_take]
    simp

/-! ## Counted routes -/

/-- **A simple nonnatural route between two distinct backbone positions is a `pairLen` summand**
at their core labels. -/
theorem coreCounted_of [Fintype V] (X : FGeom V) [DecidableRel X.G.Adj] {a b n : ℕ}
    (ha : a ≤ X.N) (hb : b ≤ X.N) (hab : a ≠ b) {π : List V}
    (h0 : π.head? = some (X.v a)) (h1 : π.getLast? = some (X.v b)) (hnd : π.Nodup)
    (hch : List.IsChain X.G.Adj π) (hlen : π.length = n + 1)
    (hnat : π ≠ SCPathCount.natRoute (bb X) (a, none) (b, none)) :
    CoreCounted X.G (bb X) n a b π := by
  have hcore : ∀ k, k ≤ X.N → ((k, none) : SCPathCount.Label V) ∈ SCPathCount.labels X.G (bb X) :=
    fun k hk => Finset.mem_union_left _ (Finset.mem_image.2
      ⟨k, Finset.mem_range.2 (by rw [bb_length]; omega), rfl⟩)
  have himg : ∀ k, k ≤ X.N → SCPathCount.img (bb X) ((k, none) : SCPathCount.Label V) =
      some (X.v k) := fun k hk => by
    unfold SCPathCount.img; exact bb_getElem? X hk
  refine ⟨hcore a ha, Finset.mem_erase.2 ⟨fun h => hab (by simpa using h.symm), hcore b hb⟩,
    X.v a, X.v b, himg a ha, himg b hb, ?_⟩
  rw [Finset.mem_filter]
  exact ⟨Walks.mem_pl.2 ⟨h0, h1, hnd, hch⟩, hlen, hnat⟩

/-! ## Genuine legs -/

/-- A leg prefix (or the issuer itself) is a simple walk starting at the issuer (root invariants
`leg_head`, `i1c`). -/
theorem legPrefix_simple (X : FGeom V) {Dc G0 β : ℕ} (hX : X.FFacts Dc G0 β) (r : X.Row)
    (E : List V) (h : X.IsLegPrefix r E) :
    E.Nodup ∧ IsWalk X.G E ∧ E.head? = some (X.v (X.pos r)) := by
  rcases h with rfl | ⟨A, hA, hpre, hne⟩
  · exact ⟨List.nodup_singleton _, ⟨List.cons_ne_nil _ _, List.isChain_singleton _⟩, rfl⟩
  · obtain ⟨hnd, hwne, hch⟩ := hX.i1c r A hA
    have hh := hX.leg_head r A hA
    refine ⟨hnd.sublist hpre.sublist, ⟨hne, hch.prefix hpre⟩, ?_⟩
    obtain ⟨t, rfl⟩ := hpre
    cases E with
    | nil => exact absurd rfl hne
    | cons x xs => simpa using hh

/-- A genuine leg is an eligible arm at its issuing position (root invariants `leg_head`, `i1c`,
`i1a`). -/
theorem arm_of_leg (X : FGeom V) {Dc G0 β : ℕ} (hX : X.FFacts Dc G0 β) (r : X.Row) (A : List V)
    (hA : A ∈ X.legs r) : IsArm X (X.pos r) A :=
  ⟨hX.leg_head r A hA, (hX.i1c r A hA).1, (hX.i1c r A hA).2.2, fun h => hX.i1a r A hA h⟩

/-- The issuing position of a row is a backbone position (root `d3`, `span_le`). -/
theorem pos_le_N (X : FGeom V) {Dc G0 β : ℕ} (hX : X.FFacts Dc G0 β) (r : X.Row) :
    X.pos r ≤ X.N :=
  le_trans (hX.d3 r).2 (hX.span_le _)

end CritFPTAS.SC.Hrel
