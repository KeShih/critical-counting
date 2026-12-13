import CriticalCounting.HardCore.Walk.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup

/-!
# First-intersection cuts for weighted vertex-simple paths

The stored lists run from the current endpoint back to the start.  If the
two walks end at w, take the first common vertex seen from x (the LAST
common entry in the first stored list).  The trunk starts at x, ends at y,
and its marker lies in its first b+1 stored entries when the y arm has
length at most b. A finite cover proves the inequality without a choice of
canonical path for any endpoint or any normalization by survival.

Only the final corollaries take an analytic hypothesis: the row bubble,
the last conjunct of Walk.G1 or Walk.G1_of_completion. No other part
of (G1), score process, masks, histories or conditioned law is used.

Integration notes (review). Scope relative to the paper. In Appendix C.2 this module proves only the first inequality of (G3), and only in kernel form. `green_one_cap_G3` gives `Σ_w G(x,w) G_{≤R}(y,w) ≤ (R+1)·B·G(x,y)`. By `greenCap_symm`, `G_{≤R}(y,w) = G_{≤R}(w,y)`, so this is the paper's `GG_{≤r}(x,z) ≤ C(r+1) log(2n) G(x,z)` once `B = C log(2n)`. The module also proves the general two-cap forms. `greenCap_mul_le_of_bubble` is the fixed-endpoint cut with no length factor; the proof of (G5) uses it as 'the first-intersection convolution costs only the bubble'. `sum_greenCap_mul_le_of_bubble` carries the factor `b+1`. `greenCap R = Σ_{j≤R} G_j` is inclusive, so the paper's `G_{<r₀}` is `greenCap (r₀-1)`. Not covered: the second inequality of (G3), `G_{≤r}(x',z') ≤ C G_{≤r+2}(x,z)` for `x' ∈ N[x]`, `z' ∈ N[z]`; any closed-neighbourhood summed form; and (G4), (G5) and the deterministic half of (G2). The shifted-endpoint bound `H_R(x,w) ≤ (d + G(y,w)) H_{R+1}(x,y)` in the handoff's Integration.md is argued on paper only and is not in Lean. Hypotheses: the only analytic input is the row bubble `hB : ∀ x, Σ_y G(x,y)² ≤ B`, and `B` is free. For any finite graph some `B` satisfies it, namely the maximum row bubble. So every theorem here is unconditional combinatorics, and its content lies in the size of `B`. The paper's size `B = C log(2n)` comes from `bubble_log_two_mul`. That lemma needs only `RestrictedVisitsMean`, or `RestrictedVisitsTail` via `bubble_of_tail`, or the cube versions via `sum_green_sq_le_of_hom`. `HeatBound` is not needed, though taking `hB` from `G1.2.2` / `G1_of_completion.2.2` brings it in. `RestrictedVisitsMean`/`Tail` remain unproved. No cost model is involved. Duplication: the wave-4 lane `HardCore/Geometry/` proves the same objects independently. `greenCap G d R` equals `Geometry.greenS G d (range (R+1))` by rfl, and `pathMass` equals `Geometry.wt`. `greenCap_symm` and `green_symm` duplicate `Geometry.greenS_symm` and `Geometry.green_symm`; the two `green_symm` share a short name in different namespaces, so a file outside both namespaces that opens both will get an ambiguous name. `greenCap_first_common` is the same first-meeting decomposition as `Geometry.meet_le`. Its markers form a Finset of vertices on the trunk; `meet_le` uses indices `c ≤ b` instead, and the two are equivalent because trunks are Nodup. The bubble corollaries here are not yet in Geometry. Before the lanes are merged, keep one copy of the decomposition and of the symmetry lemmas.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-green-cut (sha256 dca036c9...); rechecked here.

Update (wave-4 integration, 2026-12-13): `RestrictedVisitsTail G d (3e¹²) (1/(16(4d+5)))` is proved for every graph of maximum degree `≤ d + 1` with `d ≥ 2` (`Visits.restrictedVisitsTail`, `Walk/Visits/Tail.lean`; `RestrictedVisitsMean` follows, `Visits.restrictedVisitsMean`). With the heat bound this gives (G1) unconditionally (`Visits.G1_unconditional`). In particular the row bubble `B = C log(2n)` used here is now available from `G1_unconditional`.
-/

noncomputable section

open Finset

namespace CriticalCounting.HardCore.Walk

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (d : ℕ)

/-- The upper bound is inclusive, so cap zero still has the diagonal. -/
def greenCap (R : ℕ) (x y : V) : ℝ :=
  ∑ j ∈ range (R + 1), greenJ G d j x y

/-- A finite set of stored vertex lists, not a multiset of slot words. -/
def capPaths (R : ℕ) (x y : V) : Finset (List V) :=
  (range (R + 1)).biUnion fun j => (spaths G j x).filter fun p => p.head? = some y

def pathMass (p : List V) : ℝ := ((d : ℝ) ^ (p.length - 1))⁻¹

variable {G d} {a b R : ℕ} {x y w c : V} {p q : List V}

lemma mem_capPaths :
    p ∈ capPaths G R x y ↔ p.length ≤ R + 1 ∧ [x] <:+ p ∧ p.Nodup ∧
      p.IsChain G.Adj ∧ p.head? = some y := by
  rw [capPaths, mem_biUnion]
  constructor
  · rintro ⟨j, hj, hp⟩
    obtain ⟨hp, he⟩ := mem_filter.1 hp
    obtain ⟨hlen, hs, hn, hc⟩ := mem_spaths.1 hp
    have := mem_range.1 hj
    exact ⟨by omega, hs, hn, hc, he⟩
  · rintro ⟨hl, hs, hn, hc, he⟩
    have hpos : 1 ≤ p.length := by simpa using hs.length_le
    exact ⟨p.length - 1, mem_range.2 (by omega),
      mem_filter.2 ⟨mem_spaths.2 ⟨by omega, hs, hn, hc⟩, he⟩⟩

lemma greenCap_eq_sum (R : ℕ) (x y : V) :
    greenCap G d R x y = ∑ p ∈ capPaths G R x y, pathMass d p := by
  unfold greenCap capPaths
  rw [sum_biUnion]
  · refine sum_congr rfl ?_
    intro j _
    rw [greenJ, ← sum_filter]
    refine sum_congr rfl ?_
    intro p hp
    have hl := (mem_spaths.1 (mem_filter.1 hp).1).1
    simp only [pathMass, hl, Nat.add_sub_cancel]
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro p hi hj
    have h₁ := (mem_spaths.1 (mem_filter.1 hi).1).1
    have h₂ := (mem_spaths.1 (mem_filter.1 hj).1).1
    omega

lemma greenCap_eq_green (hR : Fintype.card V ≤ R + 1) (x y : V) :
    greenCap G d R x y = green G d x y := by
  unfold greenCap green
  symm
  refine sum_subset (range_mono hR) ?_
  intro j _ hj
  exact greenJ_eq_zero_of_card_le (Nat.le_of_not_gt (fun h => hj (mem_range.2 h))) x y

lemma reverse_mem_capPaths (hp : p ∈ capPaths G R x y) :
    p.reverse ∈ capPaths G R y x := by
  obtain ⟨hl, hs, hn, hc, he⟩ := mem_capPaths.1 hp
  refine mem_capPaths.2 ⟨by simpa using hl, ?_, List.nodup_reverse.2 hn, ?_, ?_⟩
  · have := List.reverse_suffix.2 (List.singleton_prefix_iff_head?_eq_some.2 he)
    simpa only [List.reverse_singleton] using this
  · rw [List.isChain_reverse]
    exact hc.imp fun _ _ h => h.symm
  · apply List.singleton_prefix_iff_head?_eq_some.1
    simpa only [List.reverse_singleton] using List.reverse_prefix.2 hs

theorem greenCap_symm (R : ℕ) (x y : V) : greenCap G d R x y = greenCap G d R y x := by
  rw [greenCap_eq_sum, greenCap_eq_sum]
  refine sum_bij (fun p _ => p.reverse) (fun _ hp => reverse_mem_capPaths hp)
    (fun _ _ _ _ h => List.reverse_injective h) ?_ ?_
  · exact fun q hq => ⟨q.reverse, reverse_mem_capPaths hq, List.reverse_reverse q⟩
  · intro p _
    simp [pathMass]

theorem green_symm (x y : V) : green G d x y = green G d y x := by
  have h : Fintype.card V ≤ Fintype.card V + 1 := Nat.le_succ _
  rw [← greenCap_eq_green h, ← greenCap_eq_green h y x]
  exact greenCap_symm _ _ _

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

private lemma join_capPath {u v : List V} (hu : c :: u ∈ capPaths G a x c)
    (hv : c :: v ∈ capPaths G b y c) (hdis : List.Disjoint u v) :
    v.reverse ++ c :: u ∈ capPaths G (a + b) x y ∧
      c ∈ ((v.reverse ++ c :: u).take (b + 1)).toFinset := by
  obtain ⟨lu, su, nu, cu, -⟩ := mem_capPaths.1 hu
  obtain ⟨lv, sv, nv, cv, -⟩ := mem_capPaths.1 hv
  rw [List.length_cons] at lu lv
  constructor
  · refine mem_capPaths.2 ⟨?_, List.suffix_append_of_suffix su, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_reverse]
      omega
    · refine List.Nodup.append (List.nodup_reverse.2 nv.of_cons) nu ?_
      intro t htv htu
      have ht := List.mem_reverse.1 htv
      rcases List.mem_cons.1 htu with rfl | hm
      · exact nv.notMem ht
      · exact hdis hm ht
    · refine List.isChain_split.2 ⟨?_, cu⟩
      have hr : (c :: v).reverse.IsChain G.Adj := by
        rw [List.isChain_reverse]
        exact cv.imp fun _ _ h => h.symm
      simpa only [List.reverse_cons] using hr
    · have hr := List.reverse_prefix.2 sv
      rw [List.reverse_singleton, List.reverse_cons] at hr
      have hpre : [y] <+: (v.reverse ++ [c]) ++ u := List.prefix_append_of_prefix hr
      exact List.singleton_prefix_iff_head?_eq_some.1 (by simpa using hpre)
  · rw [List.mem_toFinset, List.take_append]
    refine List.mem_append.2 (Or.inr ?_)
    obtain ⟨k, hk⟩ : ∃ k, b + 1 - v.reverse.length = k + 1 :=
      ⟨b - v.length, by rw [List.length_reverse]; omega⟩
    rw [hk, List.take_succ_cons]
    exact List.mem_cons_self

/-- Trunk, cut vertex, and two independent tails, each ending at w.
Allow all physical lengths of the tails. Extra tickets only increase
the output sum. -/
private abbrev CutTicket (V : Type*) := Σ _p : List V, Σ _c : V, List V × List V

private def cutTickets (G : SimpleGraph V) [DecidableRel G.Adj] (a b : ℕ) (x y w : V) :
    Finset (CutTicket V) :=
  (capPaths G (a + b) x y).sigma fun p =>
    (p.take (b + 1)).toFinset.sigma fun c =>
      (capPaths G (Fintype.card V) c w).product (capPaths G (Fintype.card V) c w)

private def decodeCut (t : CutTicket V) : List V × List V :=
  let k := t.1.idxOf t.2.1
  (t.2.2.1 ++ (t.1.drop k).tail, t.2.2.2 ++ (t.1.take k).reverse)

private def ticketMass (d : ℕ) (t : CutTicket V) : ℝ :=
  pathMass d t.1 * (pathMass d t.2.2.1 * pathMass d t.2.2.2)

omit [Fintype V] in
private lemma decodeCut_mk (r s u v : List V) (h : c ∉ v) :
    decodeCut ⟨v.reverse ++ c :: u, c, r ++ [c], s ++ [c]⟩ =
      (r ++ c :: u, s ++ c :: v) := by
  have hi : (v.reverse ++ c :: u).idxOf c = v.reverse.length := by
    rw [List.idxOf_append_of_notMem (by simpa using h : c ∉ v.reverse),
      List.idxOf_cons_self, Nat.add_zero]
  dsimp only [decodeCut]
  rw [hi, List.drop_left, List.take_left]
  simp

private lemma first_common_cut (hp : p ∈ capPaths G a x w) (hq : q ∈ capPaths G b y w) :
    ∃ t ∈ cutTickets G a b x y w, decodeCut t = (p,q) ∧
      pathMass d p * pathMass d q = ticketMass d t := by
  have hm : ∃ z ∈ p, z ∈ q :=
    ⟨w, List.mem_of_head? (mem_capPaths.1 hp).2.2.2.2,
      List.mem_of_head? (mem_capPaths.1 hq).2.2.2.2⟩
  obtain ⟨c, r, u, rfl, hc, hdis⟩ := first_common_from_reverse hm
  obtain ⟨s, v, rfl⟩ := List.append_of_mem hc
  obtain ⟨hr, hu⟩ := split_capPath hp
  obtain ⟨hs, hv⟩ := split_capPath hq
  have hd : List.Disjoint u v := by
    intro z hz h
    exact hdis hz (List.mem_append.2 (Or.inr (List.mem_cons_of_mem _ h)))
  obtain ⟨ht, hcut⟩ := join_capPath hu hv hd
  refine ⟨⟨v.reverse ++ c :: u, c, r ++ [c], s ++ [c]⟩, ?_, ?_, ?_⟩
  · exact mem_sigma.2 ⟨ht, mem_sigma.2 ⟨hcut, mem_product.2 ⟨hr, hs⟩⟩⟩
  · exact decodeCut_mk _ _ _ _ (mem_capPaths.1 hv).2.2.1.notMem
  · simp only [ticketMass, pathMass, ← mul_inv, ← pow_add]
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

private lemma sum_ticketMass (a b : ℕ) (x y w : V) :
    (∑ t ∈ cutTickets G a b x y w, ticketMass d t) =
      ∑ p ∈ capPaths G (a + b) x y, pathMass d p *
        ∑ c ∈ (p.take (b + 1)).toFinset, green G d c w ^ 2 := by
  rw [cutTickets, sum_sigma]
  refine sum_congr rfl ?_
  intro p _
  rw [sum_sigma, mul_sum]
  refine sum_congr rfl ?_
  intro c _
  dsimp only [ticketMass]
  rw [← mul_sum, sum_pairMass, ← greenCap_eq_sum, greenCap_eq_green (Nat.le_succ _), sq]

/-- The first-common-vertex bound, retaining the marked trunk. -/
theorem greenCap_first_common (a b : ℕ) (x y w : V) :
    greenCap G d a x w * greenCap G d b y w ≤
      ∑ p ∈ capPaths G (a + b) x y, pathMass d p *
        ∑ c ∈ (p.take (b + 1)).toFinset, green G d c w ^ 2 := by
  rw [greenCap_eq_sum, greenCap_eq_sum, ← sum_pairMass, ← sum_ticketMass]
  refine weighted_cover _ _ _ _ decodeCut ?_ ?_
  · intro t
    unfold ticketMass pathMass
    positivity
  · intro t ht
    exact first_common_cut (mem_product.1 ht).1 (mem_product.1 ht).2

/-- Fixed w: charge distinct marker vertices to one column of the
Green kernel. In particular there is NO factor b+1 in this bound. -/
theorem greenCap_mul_le_of_bubble {B : ℝ}
    (hB : ∀ x, ∑ y, green G d x y ^ 2 ≤ B) (a b : ℕ) (x y w : V) :
    greenCap G d a x w * greenCap G d b y w ≤ B * greenCap G d (a + b) x y := by
  refine (greenCap_first_common a b x y w).trans ?_
  rw [greenCap_eq_sum, mul_sum]
  refine sum_le_sum ?_
  intro p _
  rw [mul_comm B]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold pathMass; positivity)
  calc
    _ ≤ ∑ c, green G d c w ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    _ = ∑ c, green G d w c ^ 2 := by
      refine sum_congr rfl ?_
      intro c _
      rw [green_symm c w]
    _ ≤ B := hB w

/-- Moving w: marker positions are counted from y, hence the factor
b+1 rather than a+b+1. No division by d or positivity of d is needed. -/
theorem sum_greenCap_mul_le_of_bubble {B : ℝ}
    (hB : ∀ x, ∑ y, green G d x y ^ 2 ≤ B) (a b : ℕ) (x y : V) :
    ∑ w, greenCap G d a x w * greenCap G d b y w ≤
      ((b : ℝ) + 1) * B * greenCap G d (a + b) x y := by
  have hB0 : 0 ≤ B := le_trans (b := ∑ w, green G d x w ^ 2)
    (sum_nonneg fun _ _ => sq_nonneg _) (hB x)
  calc
    _ ≤ ∑ w, ∑ p ∈ capPaths G (a + b) x y, pathMass d p *
        ∑ c ∈ (p.take (b + 1)).toFinset, green G d c w ^ 2 :=
      sum_le_sum fun w _ => greenCap_first_common a b x y w
    _ = ∑ p ∈ capPaths G (a + b) x y, pathMass d p *
        ∑ c ∈ (p.take (b + 1)).toFinset, ∑ w, green G d c w ^ 2 := by
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro p _
      rw [← mul_sum]
      exact congrArg (fun t : ℝ => pathMass d p * t) sum_comm
    _ ≤ _ := by
      rw [greenCap_eq_sum, mul_sum]
      refine sum_le_sum ?_
      intro p _
      rw [mul_comm (((b : ℝ) + 1) * B)]
      refine mul_le_mul_of_nonneg_left ?_ (by unfold pathMass; positivity)
      calc
        _ ≤ ∑ _c ∈ (p.take (b + 1)).toFinset, B := sum_le_sum fun c _ => hB c
        _ ≤ ((b : ℝ) + 1) * B := by
          rw [sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ hB0
          have hc : (p.take (b + 1)).toFinset.card ≤ b + 1 :=
            (List.toFinset_card_le (p.take (b + 1))).trans (by rw [List.length_take]; exact min_le_left _ _)
          exact_mod_cast hc

/-- The one-cap core of (G3), without neighborhood shifts. -/
theorem green_one_cap_G3 {B : ℝ} (hB : ∀ x, ∑ y, green G d x y ^ 2 ≤ B)
    (R : ℕ) (x y : V) :
    ∑ w, green G d x w * greenCap G d R y w ≤ ((R : ℝ) + 1) * B * green G d x y := by
  have h := sum_greenCap_mul_le_of_bubble hB (Fintype.card V) R x y
  have h₀ : Fintype.card V ≤ Fintype.card V + 1 := Nat.le_succ _
  have h₁ : Fintype.card V ≤ Fintype.card V + R + 1 := by omega
  simpa only [greenCap_eq_green h₀, greenCap_eq_green h₁] using h

end CriticalCounting.HardCore.Walk
