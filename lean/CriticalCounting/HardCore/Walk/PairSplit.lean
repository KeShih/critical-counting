import CriticalCounting.HardCore.Walk.GreenCut
import Mathlib.Data.List.Induction

/-!
# Simple-path pairs: the shared-prefix and cycle split (Appendix C.2)

In an ordered pair of distinct simple paths x → w, retain the longest common
initial segment ending at u. Cut at the first vertex v on the first arm
past u that belongs to the other arm. The middle is a rooted, oriented
cycle; the remaining two arms from v to w are unrestricted in the bound.
No estimate on cycle occupation is assumed for the decoder.

The cycle is stored as the open list of ℓ distinct vertices ending at u,
and adding u at the head closes the cycle. Thus the cycle weight is d^(-ℓ),
with no quotient by orientation. The choice of v is among the first R
positions of the lap when the original paths have at most R edges.

Integration notes (review). Scope relative to the paper. This module covers Appendix C.2, the unnumbered display B_j(x) ≤ Cd^{-j/4} + Cj log(2n) Σ_{r,u} d^{-2r} m_r(x,u) c(u) and the two sentences before it (paper lines 710–723). It proves the display in finite, pointwise form for any finite simple graph. `window_pair_bound`, with I = Icc (j/4) (2j) and R = 2j, bounds Σ_w (Σ_{k∈I} G_k(x,w))² by κ Σ_{k∈I} d^{-k} + 2j·M·Σ_u (Σ_{k<n} d^{-k}G_k(x,u))·cycleCharge(u), where κ = (d+1)/d. Here d^{-k}G_k(x,u) = d^{-2k}m_k(x,u). cycleCharge(u) is the oriented cycle sum and equals 2c(u) in the paper's notation, so the constant is 4jM·c against the paper's 8j·C log(2n)·c. The diagonal κ Σ_{k∈I} d^{-k} is at most κ·d/(d−1)·d^{-⌊j/4⌋}, which is the paper's Cd^{-j/4} only for d ≥ 2. Hypotheses: `offMass_sum_le` needs only the row bubble `hB : ∀ u, Σ_w G(u,w)² ≤ M`. This is the last conjunct of `Walk.G1` / `G1_of_completion`, which rest on the unproved RestrictedVisitsMean/Tail. Any finite graph satisfies it with M = the maximum row bubble, so the content lies in the size of M. `window_pair_bound` adds d ≥ 1 and max degree ≤ d+1, and uses them only for the diagonal. Not covered, so (G2) stays open: no bound on cycleCharge here. The bridge cycleCharge = 2·`Geometry.cs` is not proved, although `Geometry.cs_le` gives c ≤ (d+1)²/(2d²) unconditionally. Combined, these give only a deterministic B_j(x) ≤ O(1) + O(jM), which is too weak for the paper once summed along a spine. Also not covered: the paper's sup (Gc) ≤ C log 2n, conditional in Geometry on the unproved Prop `AdditiveScore`; the nearest-site display; the reversal bound Σ_t m_r(X_t,u) ≤ Cd^r; E Σ_t B_j(X_t) ≤ C(nd^{-j/4} + j log³ 2n); B = Σ_{j≥j0} B_j/j, which feeds the first-moment hypothesis of `ScoreExp`; and the Cauchy–Schwarz cut bound G_{≥j0}(x,z) ≤ C√(B(x)B(z)). This is not a Gw or (G3)–(G5) statement, and no cost model is involved. Duplication: the private lemmas first_common_from_reverse, split_capPath, weighted_cover and sum_pairMass are verbatim copies of GreenCut's private lemmas. Σ_{k∈I} greenJ equals `Geometry.greenS G d I` by rfl, and `pathMass` equals `Geometry.wt`. `laps`/`cycleCharge` duplicate `Geometry.cycCond`/`cs` up to the factor 2. When the GreenCut and Geometry lanes merge, keep one copy and add the rfl/2× bridges.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-pair-split/fix1 (sha256 35ece6b7...); rechecked here.
-/

noncomputable section

open Finset
open scoped Classical

namespace CriticalCounting.HardCore.Walk.PairSplit

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (d : ℕ)

/-- Rooted oriented cycles represented by the simple open lap, with
an extra closing edge and at least three edges including that edge. -/
def laps (u : V) : Finset (List V) :=
  ((range (Fintype.card V)).biUnion fun k => spaths G k u).filter fun p =>
    3 ≤ p.length ∧ (u :: p).IsChain G.Adj

/-- The extra closing edge is charged as well. -/
def lapMass (p : List V) : ℝ := ((d : ℝ) ^ p.length)⁻¹

/-- This charge counts both orientations of every unoriented simple cycle. -/
def cycleCharge (u : V) : ℝ := ∑ p ∈ laps G u, lapMass d p

/-- Off-diagonal ordered pairs in the full upper cap. -/
def offPairs (R : ℕ) (x w : V) : Finset (List V × List V) :=
  (capPaths G R x w).offDiag

/-- The total weight of those pairs. -/
def offMass (R : ℕ) (x w : V) : ℝ :=
  ∑ t ∈ offPairs G R x w, pathMass d t.1 * pathMass d t.2

variable {G d} {a b R : ℕ} {x y w c u v : V} {p q : List V}

lemma mem_laps :
    p ∈ laps G u ↔ 3 ≤ p.length ∧ [u] <:+ p ∧ p.Nodup ∧ (u :: p).IsChain G.Adj := by
  rw [laps, mem_filter, mem_biUnion]
  constructor
  · rintro ⟨⟨_, _, hp⟩, hl, hc⟩
    obtain ⟨-, hs, hn, -⟩ := mem_spaths.1 hp
    exact ⟨hl, hs, hn, hc⟩
  · rintro ⟨hl, hs, hn, hc⟩
    have hcard := hn.length_le_card
    exact ⟨⟨p.length - 1, mem_range.2 (by omega),
      mem_spaths.2 ⟨by omega, hs, hn, hc.tail⟩⟩, hl, hc⟩

/- Two local helpers below are private in GreenCut. Keep them local
here until a shared source entry is available. -/
omit [Fintype V] in
/-- Scan A in the order A.reverse. The suffix u on the start side of
the first intersection contains no vertex of the other list. -/
private lemma first_common_from_reverse {A B : List V} (h : ∃ z ∈ A, z ∈ B) :
    ∃ (c : V) (r u : List V), A = r ++ c :: u ∧ c ∈ B ∧ List.Disjoint u B := by
  induction A with
  | nil => simp at h
  | cons z A ih =>
    by_cases ht : ∃ t ∈ A, t ∈ B
    · obtain ⟨c, r, u, hr, hc, hu⟩ := ih ht
      exact ⟨c, z :: r, u, congrArg (List.cons z) hr, hc, hu⟩
    · refine ⟨z, [], A, rfl, ?_, fun t ha hb => ht ⟨t, ha, hb⟩⟩
      obtain ⟨t, htA, htB⟩ := h
      rcases List.mem_cons.1 htA with rfl | ha
      · exact htB
      · exact (ht ⟨t, ha, htB⟩).elim

private lemma split_capPath {r u : List V} (hp : r ++ c :: u ∈ capPaths G R x w) :
    r ++ [c] ∈ capPaths G (Fintype.card V) c w ∧ c :: u ∈ capPaths G R x c := by
  obtain ⟨hl, hs, hn, hc, he⟩ := mem_capPaths.1 hp
  have hpre : r ++ [c] <+: r ++ c :: u := ⟨u, by simp⟩
  have hnr := hn.sublist hpre.sublist
  obtain ⟨hc₁, hc₂⟩ := List.isChain_split.1 hc
  constructor
  · refine mem_capPaths.2 ⟨hnr.length_le_card.trans (Nat.le_succ _),
      List.suffix_append _ _, hnr, hc₁, ?_⟩
    simpa only [List.head?_append, List.head?_cons] using he
  · refine mem_capPaths.2 ⟨?_, ?_, hn.of_append_right, hc₂, rfl⟩
    · rw [List.length_append] at hl
      omega
    · rw [List.singleton_suffix_iff_getLast?_eq_some, List.getLast?_append_cons] at hs
      exact List.singleton_suffix_iff_getLast?_eq_some.2 hs


omit [Fintype V] [DecidableEq V] in
/-- The largest chronological common prefix is the longest suffix of the
stored lists. The remaining arms cannot have a common last entry. -/
private lemma maximal_suffix (p q : List V) :
    ∃ A B T : List V, p = A ++ T ∧ q = B ++ T ∧
      ∀ z, [z] <:+ A → [z] <:+ B → False := by
  induction p using List.reverseRecOn generalizing q with
  | nil => exact ⟨[], q, [], by simp, by simp, by simp⟩
  | append_singleton p z ih =>
    by_cases hz : [z] <:+ q
    · obtain ⟨q', rfl⟩ := hz
      obtain ⟨A, B, T, ha, hb, hd⟩ := ih q'
      exact ⟨A, B, T ++ [z], by rw [ha, List.append_assoc],
        by rw [hb, List.append_assoc], hd⟩
    · refine ⟨p ++ [z], q, [], by simp, by simp, ?_⟩
      intro t ht hu
      have hz' : z = t := by
        rw [List.singleton_suffix_iff_getLast?_eq_some] at ht
        simpa using ht
      exact hz (hz'.symm ▸ hu)

omit [Fintype V] [DecidableEq V] in
private lemma arms_meet {A B T : List V}
    (hna : (A ++ T).Nodup) (hnb : (B ++ T).Nodup)
    (hea : (A ++ T).head? = some w) (heb : (B ++ T).head? = some w)
    (hne : A ++ T ≠ B ++ T) : ∃ z ∈ A, z ∈ B := by
  have atHead (U : List V) (he : (U ++ T).head? = some w) (hu : U ≠ []) : w ∈ U := by
    cases U with
    | nil => exact (hu rfl).elim
    | cons t L =>
      have : t = w := by simpa using he
      subst t
      exact List.mem_cons_self
  have hw : w ∉ T := by
    intro ht
    have ha : A = [] := by
      by_contra h
      exact hna.disjoint (atHead A hea h) ht
    have hb : B = [] := by
      by_contra h
      exact hnb.disjoint (atHead B heb h) ht
    exact hne (by rw [ha, hb])
  exact ⟨w, (List.mem_append.1 (List.mem_of_head? hea)).resolve_right hw,
    (List.mem_append.1 (List.mem_of_head? heb)).resolve_right hw⟩

private lemma lap_of_two_arms {A B : List V}
    (ha : v :: (A ++ [u]) ∈ capPaths G (Fintype.card V) u v)
    (hb : v :: (B ++ [u]) ∈ capPaths G (Fintype.card V) u v)
    (hd : List.Disjoint A (v :: B)) (hne : 0 < A.length + B.length) :
    A.reverse ++ v :: (B ++ [u]) ∈ laps G u := by
  obtain ⟨-, -, hn₁, hc₁, -⟩ := mem_capPaths.1 ha
  obtain ⟨-, -, hn₂, hc₂, -⟩ := mem_capPaths.1 hb
  refine mem_laps.2 ⟨?_, ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
    omega
  · exact ⟨A.reverse ++ v :: B, by simp⟩
  · refine List.Nodup.append (List.nodup_reverse.2 hn₁.of_cons.of_append_left) hn₂ ?_
    intro t hA hB
    have ht := List.mem_reverse.1 hA
    rcases List.mem_cons.1 hB with rfl | h
    · exact hd ht List.mem_cons_self
    · rcases List.mem_append.1 h with h | h
      · exact hd ht (List.mem_cons_of_mem _ h)
      · exact hn₁.of_cons.disjoint ht h
  · change ((u :: A.reverse) ++ v :: (B ++ [u])).IsChain G.Adj
    refine List.isChain_split.2 ⟨?_, hc₂⟩
    have hrev : (v :: (A ++ [u])).reverse.IsChain G.Adj := by
      rw [List.isChain_reverse]
      exact hc₁.imp fun _ _ h => h.symm
    simpa only [List.reverse_cons, List.reverse_append, List.reverse_nil,
      List.cons_append, List.nil_append] using hrev

private abbrev Ticket (V : Type*) :=
  Σ _u : V, Σ _initial : List V, Σ _lap : List V, Σ _v : V, List V × List V

private def tickets (G : SimpleGraph V) [DecidableRel G.Adj] (R : ℕ) (x w : V) :
    Finset (Ticket V) :=
  univ.sigma fun u => (capPaths G (Fintype.card V) x u).sigma fun _initial =>
    (laps G u).sigma fun L => (L.take R).toFinset.sigma fun v =>
      (capPaths G (Fintype.card V) v w).product (capPaths G (Fintype.card V) v w)

private def decode (t : Ticket V) : List V × List V :=
  let i := t.2.2.1.idxOf t.2.2.2.1
  (t.2.2.2.2.1 ++ (t.2.2.1.take i).reverse ++ t.2.1,
   t.2.2.2.2.2 ++ (t.2.2.1.drop i).tail.dropLast ++ t.2.1)

private def ticketMass (d : ℕ) (t : Ticket V) : ℝ :=
  pathMass d t.2.1 ^ 2 * (lapMass d t.2.2.1 *
    (pathMass d t.2.2.2.2.1 * pathMass d t.2.2.2.2.2))

omit [Fintype V] in
private lemma decode_mk (A B r s l : List V) (h : v ∉ A) :
    decode ⟨u, u :: l, A.reverse ++ v :: (B ++ [u]), v, r ++ [v], s ++ [v]⟩ =
      ((r ++ v :: A) ++ u :: l, (s ++ v :: B) ++ u :: l) := by
  have hi : (A.reverse ++ v :: (B ++ [u])).idxOf v = A.reverse.length := by
    rw [List.idxOf_append_of_notMem (by simpa using h : v ∉ A.reverse),
      List.idxOf_cons_self, Nat.add_zero]
  dsimp only [decode]
  rw [hi, List.drop_left, List.take_left]
  simp

/-- Every distinct pair has a ticket with exactly its product mass.
The decoder is single-valued; no classification of all tickets is needed. -/
private lemma split_distinct (hp : p ∈ capPaths G R x w) (hq : q ∈ capPaths G R x w)
    (hne : p ≠ q) :
    ∃ t ∈ tickets G R x w, decode t = (p,q) ∧
      pathMass d p * pathMass d q = ticketMass d t := by
  obtain ⟨A, B, T, rfl, rfl, hdiff⟩ := maximal_suffix p q
  have hm := arms_meet (mem_capPaths.1 hp).2.2.1 (mem_capPaths.1 hq).2.2.1
    (mem_capPaths.1 hp).2.2.2.2 (mem_capPaths.1 hq).2.2.2.2 hne
  cases T with
  | nil =>
    rw [List.append_nil] at hp hq
    exact (hdiff x (mem_capPaths.1 hp).2.1 (mem_capPaths.1 hq).2.1).elim
  | cons u l =>
    obtain ⟨hA, hroot⟩ := split_capPath hp
    obtain ⟨hB, -⟩ := split_capPath hq
    obtain ⟨v, r, a, rfl, hv, hdis⟩ := first_common_from_reverse hm
    obtain ⟨s, b, rfl⟩ := List.append_of_mem hv
    have hne' : 0 < a.length + b.length := by
      by_contra hh
      have ha : a = [] := List.length_eq_zero_iff.1 (by omega)
      have hb : b = [] := List.length_eq_zero_iff.1 (by omega)
      subst a; subst b
      exact hdiff v (List.suffix_append _ _) (List.suffix_append _ _)
    have hd : List.Disjoint a (v :: b) := by
      intro t ht hu
      exact hdis ht (List.mem_append.2 (Or.inr hu))
    simp only [List.append_assoc, List.cons_append] at hA hB
    obtain ⟨hr, ha⟩ := split_capPath hA
    obtain ⟨hs, hb⟩ := split_capPath hB
    have hL := lap_of_two_arms ha hb hd hne'
    have hmark : v ∈ ((a.reverse ++ v :: (b ++ [u])).take R).toFinset := by
      have hlen := (mem_capPaths.1 hp).1
      simp only [List.length_append, List.length_cons] at hlen
      rw [List.mem_toFinset, List.take_append]
      refine List.mem_append.2 (Or.inr ?_)
      obtain ⟨k, hk⟩ : ∃ k, R - a.reverse.length = k + 1 :=
        ⟨R - a.length - 1, by rw [List.length_reverse]; omega⟩
      rw [hk, List.take_succ_cons]
      exact List.mem_cons_self
    have hroot' : u :: l ∈ capPaths G (Fintype.card V) x u := by
      obtain ⟨-, hsu, hnu, hcu, he⟩ := mem_capPaths.1 hroot
      exact mem_capPaths.2 ⟨hnu.length_le_card.trans (Nat.le_succ _), hsu, hnu, hcu, he⟩
    refine ⟨⟨u, u :: l, a.reverse ++ v :: (b ++ [u]), v, r ++ [v], s ++ [v]⟩, ?_, ?_, ?_⟩
    · exact mem_sigma.2 ⟨mem_univ _, mem_sigma.2 ⟨hroot', mem_sigma.2 ⟨hL,
        mem_sigma.2 ⟨hmark, mem_product.2 ⟨hr, hs⟩⟩⟩⟩⟩
    · exact decode_mk _ _ _ _ _ (fun h => hd h List.mem_cons_self)
    · simp only [ticketMass, pathMass, lapMass, pow_two, ← mul_inv, ← pow_add]
      apply congrArg (fun i : ℕ => ((d : ℝ) ^ i)⁻¹)
      simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
      omega

/-- A finite multiplicity-free cover: every source has some decoder preimage,
and each ticket decodes into only one source. -/
private lemma weighted_cover {α β : Type*} [DecidableEq α] (s : Finset α) (t : Finset β)
    (f : α → ℝ) (g : β → ℝ) (D : β → α) (hg : ∀ b, 0 ≤ g b)
    (h : ∀ a ∈ s, ∃ b ∈ t, D b = a ∧ f a = g b) :
    ∑ a ∈ s, f a ≤ ∑ b ∈ t, g b := by
  calc
    _ ≤ ∑ a ∈ s, ∑ b ∈ t, if D b = a then g b else 0 := by
      refine sum_le_sum ?_
      intro a ha
      obtain ⟨b, hb, hd, he⟩ := h a ha
      have hs := single_le_sum (s := t) (f := fun z => if D z = a then g z else 0)
        (fun z _ => by split_ifs; exact hg z; exact le_rfl) hb
      simpa only [hd, if_true, he] using hs
    _ = ∑ b ∈ t, ∑ a ∈ s, if D b = a then g b else 0 := sum_comm
    _ ≤ _ := by
      refine sum_le_sum ?_
      intro b _
      rw [Finset.sum_ite_eq s (D b) (fun _ => g b)]
      split_ifs
      · exact le_rfl
      · exact hg b

omit [Fintype V] [DecidableEq V] in
private lemma sum_pairMass (d : ℕ) (S T : Finset (List V)) :
    (∑ t ∈ S.product T, pathMass d t.1 * pathMass d t.2) =
      (∑ p ∈ S, pathMass d p) * ∑ q ∈ T, pathMass d q := by
  exact (Finset.sum_product' S T (fun p q => pathMass d p * pathMass d q)).trans
    (Finset.sum_mul_sum S T (pathMass d) (pathMass d)).symm


private lemma ticket_evaluation (R : ℕ) (x w : V) :
    (∑ t ∈ tickets G R x w, ticketMass d t) =
      ∑ u, ∑ P ∈ capPaths G (Fintype.card V) x u, pathMass d P ^ 2 *
        ∑ L ∈ laps G u, lapMass d L * ∑ v ∈ (L.take R).toFinset, green G d v w ^ 2 := by
  rw [tickets, sum_sigma]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_sigma]
  refine sum_congr rfl fun P _ => ?_
  rw [sum_sigma, mul_sum]
  refine sum_congr rfl fun L _ => ?_
  rw [sum_sigma, mul_sum, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  dsimp only [ticketMass]
  rw [← mul_sum, ← mul_sum, sum_pairMass, ← greenCap_eq_sum,
    greenCap_eq_green (Nat.le_succ _), sq (green G d v w)]

private lemma offMass_le (R : ℕ) (x w : V) :
    offMass G d R x w ≤
      ∑ u, ∑ P ∈ capPaths G (Fintype.card V) x u, pathMass d P ^ 2 *
        ∑ L ∈ laps G u, lapMass d L * ∑ v ∈ (L.take R).toFinset, green G d v w ^ 2 := by
  rw [offMass, ← ticket_evaluation]
  refine weighted_cover _ _ _ _ decode ?_ ?_
  · intro t
    unfold ticketMass pathMass lapMass
    positivity
  · intro t ht
    obtain ⟨ha, hb, hne⟩ := mem_offDiag.1 ht
    exact split_distinct ha hb hne

private def byLengths (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset ℕ) (x w : V) :
    Finset (List V) :=
  I.biUnion fun k => (spaths G k x).filter fun p => p.head? = some w

private lemma byLengths_mass (I : Finset ℕ) (x w : V) (f : ℕ → ℝ) :
    (∑ p ∈ byLengths G I x w, f (p.length - 1) * pathMass d p) =
      ∑ k ∈ I, f k * greenJ G d k x w := by
  rw [byLengths, sum_biUnion]
  · refine sum_congr rfl fun k _ => ?_
    rw [greenJ, ← sum_filter, mul_sum]
    refine sum_congr rfl fun p hp => ?_
    have hl := (mem_spaths.1 (mem_filter.1 hp).1).1
    simp only [pathMass, hl, Nat.add_sub_cancel]
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro p hi hj
    have h₁ := (mem_spaths.1 (mem_filter.1 hi).1).1
    have h₂ := (mem_spaths.1 (mem_filter.1 hj).1).1
    omega

private lemma byLengths_square (I : Finset ℕ) (x w : V) :
    (∑ p ∈ byLengths G I x w, pathMass d p ^ 2) =
      ∑ k ∈ I, ((d : ℝ) ^ k)⁻¹ * greenJ G d k x w := by
  simpa only [pathMass, sq] using
    byLengths_mass (G := G) (d := d) I x w (fun k => ((d : ℝ) ^ k)⁻¹)

private lemma initial_square (x u : V) :
    (∑ P ∈ capPaths G (Fintype.card V) x u, pathMass d P ^ 2) =
      ∑ k ∈ range (Fintype.card V), ((d : ℝ) ^ k)⁻¹ * greenJ G d k x u := by
  change (∑ P ∈ byLengths G (range (Fintype.card V + 1)) x u, pathMass d P ^ 2) = _
  rw [byLengths_square, sum_range_succ, greenJ_eq_zero_of_card_le le_rfl, mul_zero, add_zero]

/-- The bubble pays the two unrestricted tails. The only remaining
geometric quantity is occupation of rooted oriented cycles. -/
theorem offMass_sum_le {M : ℝ} (hB : ∀ u, ∑ w, green G d u w ^ 2 ≤ M) (R : ℕ) (x : V) :
    (∑ w, offMass G d R x w) ≤ ((R : ℝ) * M) *
      ∑ u, (∑ k ∈ range (Fintype.card V), ((d : ℝ) ^ k)⁻¹ * greenJ G d k x u) *
        cycleCharge G d u := by
  have hM : 0 ≤ M := le_trans (sum_nonneg fun w _ => sq_nonneg _) (hB x)
  calc
    _ ≤ ∑ w, ∑ u, ∑ P ∈ capPaths G (Fintype.card V) x u, pathMass d P ^ 2 *
        ∑ L ∈ laps G u, lapMass d L * ∑ v ∈ (L.take R).toFinset, green G d v w ^ 2 :=
      sum_le_sum fun w _ => offMass_le R x w
    _ = ∑ u, ∑ P ∈ capPaths G (Fintype.card V) x u, pathMass d P ^ 2 *
        ∑ L ∈ laps G u, lapMass d L * ∑ v ∈ (L.take R).toFinset, ∑ w, green G d v w ^ 2 := by
      rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun P _ => ?_
      rw [← mul_sum, sum_comm]
      refine congrArg (fun r => pathMass d P ^ 2 * r) ?_
      refine sum_congr rfl fun L _ => ?_
      rw [← mul_sum, sum_comm]
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun u _ => ?_
      rw [← initial_square, mul_comm ((R : ℝ) * M), mul_assoc, sum_mul]
      refine sum_le_sum fun P _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [cycleCharge, sum_mul]
      refine sum_le_sum fun L _ => mul_le_mul_of_nonneg_left ?_ (by unfold lapMass; positivity)
      calc
        _ ≤ ∑ _v ∈ (L.take R).toFinset, M := sum_le_sum fun v _ => hB v
        _ ≤ (R : ℝ) * M := by
          rw [sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ hM
          have hc : (L.take R).toFinset.card ≤ R :=
            (List.toFinset_card_le _).trans (by rw [List.length_take]; exact min_le_left _ _)
          exact_mod_cast hc

private lemma window_bound (I : Finset ℕ) (hI : I ⊆ range (R + 1)) (x w : V) :
    (∑ k ∈ I, greenJ G d k x w) ^ 2 ≤
      (∑ k ∈ I, ((d : ℝ) ^ k)⁻¹ * greenJ G d k x w) + offMass G d R x w := by
  have h : (∑ p ∈ byLengths G I x w, pathMass d p) = ∑ k ∈ I, greenJ G d k x w := by
    simpa only [one_mul] using byLengths_mass (G := G) (d := d) I x w (fun _ => 1)
  have hs : byLengths G I x w ⊆ capPaths G R x w := by
    intro p hp
    obtain ⟨k, hk, hp⟩ := mem_biUnion.1 hp
    exact mem_biUnion.2 ⟨k, hI hk, hp⟩
  have hprod : (byLengths G I x w).product (byLengths G I x w) =
      (byLengths G I x w).diag ∪ (byLengths G I x w).offDiag :=
    (diag_union_offDiag (byLengths G I x w)).symm
  rw [← h, sq, ← sum_pairMass, hprod, sum_union (disjoint_diag_offDiag _),
    sum_diag, ← byLengths_square]
  refine add_le_add (le_of_eq ?_) ?_
  · simp only [sq]
  · unfold offMass offPairs
    exact sum_le_sum_of_subset_of_nonneg (offDiag_mono hs) fun _ _ _ => by
      unfold pathMass
      positivity

/-- The finite two-path estimate of Appendix C.2, retaining the exact
diagonal sum. Take I = [j/4, 2j], R = 2j; no lower length bound is needed
for the off-diagonal estimate. No assumption on the size of cycleCharge. -/
theorem window_pair_bound (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {M : ℝ} (hB : ∀ u, ∑ w, green G d u w ^ 2 ≤ M)
    (I : Finset ℕ) (hI : I ⊆ range (R + 1)) (x : V) :
    (∑ w, (∑ k ∈ I, greenJ G d k x w) ^ 2) ≤
      (((d : ℝ) + 1) / d) * (∑ k ∈ I, ((d : ℝ) ^ k)⁻¹) +
      ((R : ℝ) * M) * ∑ u, (∑ k ∈ range (Fintype.card V),
        ((d : ℝ) ^ k)⁻¹ * greenJ G d k x u) * cycleCharge G d u := by
  refine le_trans (sum_le_sum fun w _ => window_bound (G := G) (d := d) I hI x w) ?_
  rw [sum_add_distrib]
  refine add_le_add ?_ (offMass_sum_le hB R x)
  rw [sum_comm, mul_comm (((d : ℝ) + 1) / d), sum_mul]
  refine sum_le_sum fun k _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_greenJ_le hd hdeg k x) (by positivity)

end CriticalCounting.HardCore.Walk.PairSplit
