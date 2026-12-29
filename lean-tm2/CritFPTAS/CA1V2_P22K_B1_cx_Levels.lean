import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P22K_Rows_cx_Menu
import CritFPTAS.CA1V2_P22K_B1_cx_Changes

/-!
# P22K. Realized probes, their levels, and the frozen rank

The first bounds use the actual order of the D11 dictionary. A second
estimate counts *all* tests realizable at a specified local price.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.B1.CX
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open private Changes.walks Changes.walks_card Changes.band_mem Changes.positive
  Changes.positive_mem from CritFPTAS.CA1V2_P22K_B1_cx_Changes
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
variable {d : ℕ} {L : Plan d} {p : Par} {x : Instc d}

/-! ## Counting realized cap probes

The bad set of a cap is specified by two walks of length at most the radius,
a threshold and at most one positive vertex. We include all padded walks,
so this estimate is independent of the order of the dictionary.
-/

section Windows

variable (x : Instc d)

private def tracks (u : x.V) (h : ℕ) : Finset (Finset x.V) :=
  (Changes.walks x u h).image List.toFinset

private theorem tracks_card (u : x.V) (h : ℕ) :
    (tracks x u h).card ≤ (d + 2)^h :=
  card_image_le.trans (Changes.walks_card x u h)

variable {x}

private theorem band_mem {w : Word d x.t} (hw : x.P.live w) {i : ℕ} (hi : i ≤ x.t) (h : ℕ) :
    ∃ A ∈ tracks x (D6.vertex x w i) h, ∃ B ∈ tracks x (D6.vertex x w i) h,
      D11.sites x w (D11.band x.t i h) = A ∪ B := by
  let f := fun k => D6.vertex x w (i-k)
  let g := fun k => D6.vertex x w (min x.t (i+k))
  obtain ⟨hf,hg⟩ := Changes.band_mem hw hi h
  refine ⟨_,mem_image_of_mem List.toFinset hf,_,mem_image_of_mem List.toFinset hg,?_⟩
  change _ = ((List.range (h+1)).map f).toFinset ∪ ((List.range (h+1)).map g).toFinset
  ext z
  simp only [D11.sites,D11.band,mem_union,mem_image,mem_Icc,List.mem_toFinset,List.mem_map,List.mem_range,f,g]
  constructor
  · rintro ⟨k,hk,rfl⟩
    by_cases hki : k ≤ i
    · exact Or.inl ⟨i-k,by omega,congrArg _ (by omega : i-(i-k) = k)⟩
    · exact Or.inr ⟨k-i,by omega,congrArg _ (by omega : min x.t (i+(k-i)) = k)⟩
  · rintro (⟨k,hk,rfl⟩ | ⟨k,hk,rfl⟩)
    · exact ⟨i-k,by omega,rfl⟩
    · exact ⟨min x.t (i+k),by omega,rfl⟩

open ConcreteC (vEnc)

private def caps (x : Instc d) (u : x.V) (h : ℕ) : Finset (Finset x.V) :=
  (range (h+1) ×ˢ tracks x u h ×ˢ tracks x u h ×ˢ Changes.positive x u h).image fun z =>
    (x.P.gsBall z.1 u \ (z.2.1 ∪ z.2.2.1)).filter fun v =>
      ∀ y ∈ z.2.2.2, vEnc v < vEnc y

private theorem boundary_le (U : ℕ → Finset x.V) (F : Finset x.V) {k h : ℕ}
    (hk : k ∈ Dictionary.boundary U h F) : k ≤ h := by
  unfold Dictionary.boundary at hk
  split at hk
  · exact (List.mem_singleton.mp hk).le
  · rename_i r he
    have hm := List.mem_range'.mp (List.mem_of_find?_eq_some he)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    omega

private theorem cap_mem {w : Word d x.t} (hw : x.P.live w) {i : ℕ} (hi : i ≤ x.t)
    {h : ℕ} {c : D11.Claim x.V} (hc : c ∈ D11.capClaims x w i h) :
    c.test.bad ∈ caps x c.test.center c.test.radius := by
  obtain ⟨A,hA,B,hB,hN⟩ := band_mem hw hi h
  rw [Dictionary.capClaims_eq] at hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hc
    have hle := boundary_le _ _ hk
    have hs : Dictionary.far x w i h k ⊆ x.P.gsBall h (D6.vertex x w i) :=
      sdiff_subset.trans (x.P.gsBall_mono hle _)
    refine mem_image.mpr ⟨(k,A,B,D11.firstPresent x w (Dictionary.far x w i h k)),
      mem_product.mpr ⟨mem_range.mpr (by exact Nat.lt_succ_of_le hle),
        mem_product.mpr ⟨hA,mem_product.mpr ⟨hB,Changes.positive_mem hs⟩⟩⟩,?_⟩
    rw [← hN]
    rfl
  · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hc
    have hle := boundary_le _ _ hk
    refine mem_image.mpr ⟨(k,A,B,∅),mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle),
      mem_product.mpr ⟨hA,mem_product.mpr ⟨hB,mem_insert_self _ _⟩⟩⟩,?_⟩
    simp [Dictionary.far,hN]

def capExponent (d h : ℕ) :=
  let a := (d + 2) * h
  h + (a + (a + (a + 1)))

private theorem caps_card (u : x.V) (h : ℕ) :
    (caps x u h).card ≤ 2 ^ capExponent d h := by
  let a := (d + 2) * h
  have hd : (d+2)^h ≤ 2^a := by
    rw [show a = (d+2)*h from rfl,pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have hp : (Changes.positive x u h).card ≤ 2^(a+1) := by
    have ht : (Changes.positive x u h).card ≤ (x.P.gsBall h u).card + 1 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)
    have hh := (x.P.gsBall_card_le h u).trans hd
    have hn : 0 < 2^a := by positivity
    rw [pow_succ]
    omega
  apply card_image_le.trans
  simp only [card_product,card_range]
  change _ ≤ 2^(h+(a+(a+(a+1))))
  rw [pow_add, pow_add _ a (a+(a+1)), pow_add _ a (a+1)]
  exact Nat.mul_le_mul (Nat.lt_two_pow_self (n := h))
    (Nat.mul_le_mul ((tracks_card _ _ _).trans hd)
      (Nat.mul_le_mul ((tracks_card _ _ _).trans hd) hp))

end Windows

section Rank
open D11 (Probe)
variable (L p x)

def group (a : Probe x.V) := (D11.probes L p x).filter fun b =>
  b.center = a.center ∧ b.radius = a.radius ∧ b.full = a.full

/-- Use the prefix of the actual enumeration (D11's level-ordered rank: cheaper levels
first, then the frozen order inside one level). Tests after the demand are free. -/
def earlier (a : Probe x.V) :=
  ((group L p x a).filter fun b => D11.testLevel L p x b < D11.testLevel L p x a) ∪
    let l := ((group L p x a).filter fun b =>
      D11.testLevel L p x b = D11.testLevel L p x a).toList
    (l.take (l.idxOf a)).toFinset

def extra (a : Probe x.V) :=
  ((earlier L p x a).image Probe.bad) \ caps x a.center a.radius

private theorem earlier_mem {a b : Probe x.V} (hb : b ∈ earlier L p x a) :
    b ∈ group L p x a := by
  rcases mem_union.mp hb with hb | hb
  · exact (mem_filter.mp hb).1
  · exact (mem_filter.mp (mem_toList.mp
      ((List.take_sublist _ _).subset (List.mem_toFinset.mp hb)))).1

theorem earlier_card (a : Probe x.V) :
    (earlier L p x a).card = D11.testRank L p x (group L p x a) a := by
  unfold earlier D11.testRank
  rw [card_union_of_disjoint]
  · congr 1
    rw [List.toFinset_card_of_nodup ((nodup_toList _).sublist (List.take_sublist _ _)),
      List.length_take, min_eq_left List.idxOf_le_length]
  · rw [disjoint_left]
    intro b h₁ h₂
    have h₃ := (mem_filter.mp (mem_toList.mp
      ((List.take_sublist _ _).subset (List.mem_toFinset.mp h₂)))).2
    have h₄ := (mem_filter.mp h₁).2
    omega

private theorem rank_le (a : Probe x.V) :
    D11.testRank L p x (group L p x a) a ≤
      (extra L p x a).card + 2 ^ capExponent d a.radius := by
  let E := earlier L p x a
  have he : D11.testRank L p x (group L p x a) a = E.card := (earlier_card L p x a).symm
  rw [he]
  have hi : E.card ≤ (E.image Probe.bad).card := by
    apply card_le_card_of_injOn Probe.bad
    · exact fun _ hb => mem_image_of_mem _ hb
    · intro b hb c hc h
      obtain ⟨hb₁,hb₂,hb₃⟩ := (mem_filter.mp (earlier_mem L p x hb)).2
      obtain ⟨hc₁,hc₂,hc₃⟩ := (mem_filter.mp (earlier_mem L p x hc)).2
      cases b; cases c
      simp only [Probe.mk.injEq]
      exact ⟨hb₁.trans hc₁.symm,hb₂.trans hc₂.symm,hb₃.trans hc₃.symm,h⟩
  exact hi.trans (card_le_card_sdiff_add_card.trans
    (Nat.add_le_add_left (caps_card a.center a.radius) _))

/-- Beyond radius two, every unaccounted earlier test is realized by some
Z4 change claim, possibly in a different record and a different word. -/
theorem extra_origin (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (a : Probe x.V)
    (ha : a.radius ≠ 2) (S : Finset x.V) (hS : S ∈ extra L p x a) :
    a.full = true ∧
    ∃ (w : Word d x.t) (r : D11.Record L p x) (I : Part d x.t)
        (q : D4.Inc d) (c : D11.Claim x.V),
      x.P.live w ∧ r ∈ D11.records L p x w ∧ I ∈ r.parts ∧ q ∈ D4.rows I.recd ∧
      q.1.term = .z4 ∧ c ∈ D11.changeClaims L x w I.recd q ∧
      c.test ∈ earlier L p x a ∧ c.test.bad = S := by
  obtain ⟨hS,hno⟩ := mem_sdiff.mp hS
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hS
  obtain ⟨hp,hu,hr,hf⟩ := mem_filter.mp (earlier_mem L p x hb)
  obtain ⟨w,r,c,hw,hrec,hc,rfl,_⟩ := altKimi.probe_spec b hp
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hc
    exact (ha hr.symm).elim
  obtain ⟨I,hI,hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨q,hq,hc⟩ := List.mem_flatMap.mp hc
  rcases List.mem_append.mp hc with hc | hc
  · split at hc
    · exact (List.not_mem_nil hc).elim
    have hi := Dictionary.row_pos L p x w hR hg _ (Contour.record_data p x L w r hrec).1 I hI q hq
    exact (hno (by rw [← hu,← hr]; exact cap_mem hw hi hc)).elim
  · have hc' := hc
    unfold D11.changeClaims at hc'
    split at hc'
    · rename_i hz
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hc'
      exact ⟨hf.symm,w,r,I,q,_,hw,hrec,hI,hq,hz,hc,hb,rfl⟩
    · exact (List.not_mem_nil hc').elim

/-- The part of the bound that depends only on the radius. -/
def baseBits (d h : ℕ) : ℕ :=
  if h = 2 then 2 + (d+2)^2 + 3 else h + capExponent d h + 3

/-- Only charge for the binary length of the number of earlier additional
tests. The fixed radius two is covered by the generic ball argument. -/
def changeBits (a : Probe x.V) : ℕ :=
  if a.radius = 2 then 0 else (Nat.digits 2 (extra L p x a).card).length

theorem spelling_bound (a : Probe x.V) :
    (D11.spelling L p x a).length ≤ baseBits d a.radius + changeBits L p x a := by
  by_cases h : a.radius = 2
  · simpa [baseBits,changeBits,h] using
      (altKimi.spelling_length_le_ball (L := L) (p := p) (x := x) a)
  let n := (extra L p x a).card
  let k := (Nat.digits 2 n).length
  let b := capExponent d a.radius
  have hn : n < 2^k := (Nat.digits_length_le_iff (by decide) n).mp le_rfl
  have h₁ : n < 2^(b+k) := hn.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have h₂ : 2^b ≤ 2^(b+k) := Nat.pow_le_pow_right (by decide) (by omega)
  have hlt : D11.testRank L p x (group L p x a) a < 2^(b+k+1) := by
    refine (rank_le L p x a).trans_lt ?_
    change n + 2^b < _
    rw [pow_succ]
    omega
  have hd := (Nat.digits_length_le_iff (by decide) _).mpr hlt
  rw [altKimi.spelling_length]
  simp only [baseBits,changeBits,if_neg h]
  change a.radius + (Nat.digits 2 (D11.testRank L p x (group L p x a) a)).length + 2 ≤
    a.radius + b + 3 + k
  omega

theorem early_bound (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (a : Probe x.V)
    (ha : a.full = false) : (D11.spelling L p x a).length ≤ baseBits d a.radius := by
  have hz : changeBits L p x a = 0 := by
    unfold changeBits
    split
    · rfl
    · rename_i h
      have he : extra L p x a = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro S hs
        have hh := (extra_origin L p x hR hg a h S hs).1
        rw [ha] at hh
        contradiction
      simp [he]
  simpa only [hz,add_zero] using spelling_bound L p x a

end Rank

section Exceptions
open scoped Classical

open D11 (Probe)
variable (L p x)

/-- A distinct bad set in front of the requested test for which there
is no short realization, even after changing word and record. -/
def outliers (a : Probe x.V) (n : ℕ) :=
  (extra L p x a).filter fun S => ¬ Changes.Small L p a.center a.radius n S

theorem outliers_origin (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (a : Probe x.V) (ha : a.radius ≠ 2) (n : ℕ)
    (S : Finset x.V) (hs : S ∈ outliers L p x a n) :
    a.full = true ∧
    ∃ (w : Word d x.t) (r : D11.Record L p x) (I : Part d x.t)
        (q : D4.Inc d) (c : D11.Claim x.V),
      x.P.live w ∧ r ∈ D11.records L p x w ∧ I ∈ r.parts ∧ q ∈ D4.rows I.recd ∧
      q.1.term = .z4 ∧ q.2.nm.isSome ∧ n < I.recd.base.term.span ∧
      c ∈ D11.changeClaims L x w I.recd q ∧ c.test ∈ earlier L p x a ∧ c.test.bad = S := by
  obtain ⟨hm,hno⟩ := mem_filter.mp hs
  obtain ⟨hf,w,r,I,q,c,hw,hr,hi,hq,hz,hc,he,rfl⟩ := extra_origin L p x hR hg a ha S hm
  obtain ⟨hu,ht,_⟩ := (mem_filter.mp (earlier_mem L p x he)).2
  rw [← hu,← ht] at hno
  have hb := mt (Changes.small_of_change hw hr hi hq hc) hno
  push Not at hb
  exact ⟨hf,w,r,I,q,c,hw,hr,hi,hq,hz,hb.1,hb.2,hc,he,rfl⟩

theorem extra_card (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hδ : L.block.deltaZ1 ≤ 1)
    (a : Probe x.V) (n : ℕ) (hn : a.radius ≤ n) :
    (extra L p x a).card ≤ 2^((3*d+11)*n+d+2) + (outliers L p x a n).card := by
  refine card_le_card_sdiff_add_card.trans (Nat.add_le_add_right
    (Changes.changes_card hR hg hδ a.center a.radius n hn _ ?_) _)
  intro S hs
  obtain ⟨hm,hno⟩ := mem_sdiff.mp hs
  by_contra hc
  exact hno (mem_filter.mpr ⟨hm,hc⟩)

end Exceptions

/-! ## Ranking by least realizing price

These definitions mirror the proposed D11 revision in a separate namespace.
The old and revised dictionaries have exactly the same tests. Only the
permutation of indices within a group changes.
-/

namespace ByPrice
open D11 (Claim Probe)
variable (L p x)

def testPrices (w : Word d x.t) (r : D11.Record L p x) : List (Probe x.V × ℕ) :=
  (D11.margin L p x w r.parts r.neg).toList.map (fun i => ((D11.starClaim x w i).test, 2)) ++
    r.parts.flatMap fun I => (D4.rows I.recd).flatMap fun q =>
      (D11.rowClaims L x w I.recd q).map fun c =>
        (c.test, c.test.radius + if q.2.nm.isSome then I.recd.base.term.span else 0)

def prices (a : Probe x.V) :=
  (D11.liveWords x).flatMap fun w => (D11.records L p x w).flatMap fun r =>
    (testPrices L p x w r).filterMap fun z => if z.1 = a then some z.2 else none

def testLevel (a : Probe x.V) := (prices L p x a).min?.getD 0

def testRank (G : Finset (Probe x.V)) (a : Probe x.V) :=
  (G.filter fun b => testLevel L p x b < testLevel L p x a).card +
    (G.filter fun b => testLevel L p x b = testLevel L p x a).toList.idxOf a

variable {L p x} {a : Probe x.V} {n : ℕ} {w : Word d x.t} {r : D11.Record L p x}

private theorem price_mem (hw : x.P.live w) (hr : r ∈ D11.records L p x w)
    (ha : (a,n) ∈ testPrices L p x w r) : n ∈ prices L p x a := by
  classical
  refine List.mem_flatMap.mpr ⟨w,mem_toList.mpr (mem_filter.mpr ⟨mem_univ _,hw⟩),
    List.mem_flatMap.mpr ⟨r,hr,List.mem_filterMap.mpr ⟨(a,n),ha,?_⟩⟩⟩
  exact if_pos rfl

private theorem price_exists (ha : a ∈ D11.probes L p x) :
    ∃ n, n ∈ prices L p x a := by
  obtain ⟨w,r,c,hw,hr,hc,rfl,_⟩ := altKimi.probe_spec a ha
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
    exact ⟨2,price_mem hw hr (List.mem_append_left _ (List.mem_map.mpr ⟨i,hi,rfl⟩))⟩
  · obtain ⟨I,hi,hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨q,hq,hc⟩ := List.mem_flatMap.mp hc
    exact ⟨_,price_mem hw hr (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨I,hi,List.mem_flatMap.mpr ⟨q,hq,List.mem_map.mpr ⟨c,hc,rfl⟩⟩⟩))⟩

theorem level_mem (ha : a ∈ D11.probes L p x) :
    testLevel L p x a ∈ prices L p x a := by
  unfold testLevel
  cases he : (prices L p x a).min? with
  | none =>
    obtain ⟨n,hn⟩ := price_exists ha
    rw [List.min?_eq_none_iff.mp he] at hn
    exact (List.not_mem_nil hn).elim
  | some n => exact List.min?_mem he

theorem level_le (hn : n ∈ prices L p x a) : testLevel L p x a ≤ n := by
  unfold testLevel
  cases he : (prices L p x a).min? with
  | none => exact Nat.zero_le _
  | some y => exact (List.min?_eq_some_iff.mp he).2 _ hn

theorem level_row {I : Part d x.t} {q : D4.Inc d} {c : Claim x.V}
    (hw : x.P.live w) (hr : r ∈ D11.records L p x w)
    (hi : I ∈ r.parts) (hq : q ∈ D4.rows I.recd) (hc : c ∈ D11.rowClaims L x w I.recd q) :
    testLevel L p x c.test ≤ c.test.radius +
      if q.2.nm.isSome then I.recd.base.term.span else 0 :=
  level_le (price_mem hw hr (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨I,hi,List.mem_flatMap.mpr ⟨q,hq,List.mem_map.mpr ⟨c,hc,rfl⟩⟩⟩)))

private theorem price_cases (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hn : n ∈ prices L p x a) :
    a.radius ≤ n ∧ (a.radius = 2 ∨ a.bad ∈ caps x a.center a.radius ∨
      Changes.Small L p a.center a.radius n a.bad) := by
  classical
  obtain ⟨w,hw,hn⟩ := List.mem_flatMap.mp hn
  have hw' := (mem_filter.mp (mem_toList.mp hw)).2
  obtain ⟨r,hr,hn⟩ := List.mem_flatMap.mp hn
  obtain ⟨⟨b,k⟩,hb,he⟩ := List.mem_filterMap.mp hn
  have hk : b = a ∧ k = n := by
    change (if b = a then some k else none) = some n at he
    split at he
    · exact ⟨by assumption,Option.some.inj he⟩
    · cases he
  clear he
  obtain ⟨rfl,rfl⟩ := hk
  rcases List.mem_append.mp hb with hb | hb
  · obtain ⟨i,_,he⟩ := List.mem_map.mp hb
    cases he
    exact ⟨le_rfl,Or.inl rfl⟩
  obtain ⟨I,hi,hb⟩ := List.mem_flatMap.mp hb
  obtain ⟨q,hq,hb⟩ := List.mem_flatMap.mp hb
  obtain ⟨c,hc,he⟩ := List.mem_map.mp hb
  cases he
  refine ⟨Nat.le_add_right _ _,Or.inr ?_⟩
  rcases List.mem_append.mp hc with hc | hc
  · split at hc
    · exact (List.not_mem_nil hc).elim
    have ht := Dictionary.row_pos L p x w hR hg _ (Contour.record_data p x L w r hr).1 I hi q hq
    exact Or.inl (cap_mem hw' ht hc)
  · exact Or.inr (Changes.small_of_change hw' hr hi hq hc fun hm => by rw [if_pos hm]; omega)

theorem small_at_level (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (ha : a ∈ D11.probes L p x) (hl : testLevel L p x a ≤ n)
    (hr : a.radius ≠ 2) (hc : a.bad ∉ caps x a.center a.radius) :
    Changes.Small L p a.center a.radius n a.bad := by
  obtain ⟨q,hw,hi,hj,hu,hh,hs,he⟩ :=
    ((price_cases hR hg (level_mem ha)).2.resolve_left hr).resolve_left hc
  exact ⟨q,hw,hi,hj,hu,hh,fun hm => (hs hm).trans hl,he⟩

/-- A sufficient exponent, including the fixed radius two. -/
def exponent (d n : ℕ) := (d+2)^2 + (3*d+11)*n + d + 3

theorem level_card (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hδ : L.block.deltaZ1 ≤ 1)
    (a : Probe x.V) (n : ℕ) :
    ((group L p x a).filter fun b => testLevel L p x b ≤ n).card ≤ 2 ^ exponent d n := by
  classical
  let G := (group L p x a).filter fun b => testLevel L p x b ≤ n
  by_cases hr : a.radius = 2
  · refine (card_filter_le _ _).trans ((altKimi.probeGroup_card_le a).trans ?_)
    apply Nat.pow_le_pow_right (by decide)
    rw [hr]
    exact (x.P.gsBall_card_le 2 _).trans (by unfold exponent; omega)
  rcases G.eq_empty_or_nonempty with he | ⟨b,hb⟩
  · change G.card ≤ _
    rw [he,card_empty]
    exact Nat.zero_le _
  have spec (c : Probe x.V) (hc : c ∈ G) :
      c ∈ D11.probes L p x ∧ c.center = a.center ∧ c.radius = a.radius ∧ c.full = a.full ∧
        testLevel L p x c ≤ n := by
    obtain ⟨hh,hl⟩ := mem_filter.mp hc
    obtain ⟨hm,hu,hr,hf⟩ := mem_filter.mp hh
    exact ⟨hm,hu,hr,hf,hl⟩
  obtain ⟨hm,_,he,_,hl⟩ := spec b hb
  have hn : a.radius ≤ n := by
    rw [← he]
    exact (price_cases hR hg (level_mem hm)).1.trans hl
  have hinj : G.card ≤ (G.image Probe.bad).card := by
    apply card_le_card_of_injOn Probe.bad
    · exact fun _ hh => mem_image_of_mem _ hh
    · intro u hu v hv h
      obtain ⟨_,hu₁,hu₂,hu₃,_⟩ := spec u hu
      obtain ⟨_,hv₁,hv₂,hv₃,_⟩ := spec v hv
      cases u; cases v
      simp only [Probe.mk.injEq]
      exact ⟨hu₁.trans hv₁.symm,hu₂.trans hv₂.symm,hu₃.trans hv₃.symm,h⟩
  have hc : ((G.image Probe.bad) \ caps x a.center a.radius).card ≤ 2^((3*d+11)*n+d+2) := by
    apply Changes.changes_card hR hg hδ a.center a.radius n hn
    intro S hS
    obtain ⟨hs,hno⟩ := mem_sdiff.mp hS
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hs
    obtain ⟨hm,hu,ht,_,hl⟩ := spec c hc
    rw [← hu,← ht] at hno ⊢
    exact small_at_level hR hg hm hl (by rw [ht]; exact hr) hno
  have hcap : capExponent d a.radius ≤ (3*d+11)*n+d+2 := by
    have := Nat.mul_le_mul_left d hn
    unfold capExponent
    dsimp only
    simp only [add_mul,mul_assoc]
    omega
  have hu := (caps_card a.center a.radius).trans (Nat.pow_le_pow_right (by decide) hcap)
  refine hinj.trans (card_le_card_sdiff_add_card.trans ((Nat.add_le_add hc hu).trans ?_))
  rw [← two_mul,← pow_succ']
  apply Nat.pow_le_pow_right (by decide)
  unfold exponent
  omega

theorem rank_lt {G : Finset (Probe x.V)} (ha : a ∈ G) (hn : testLevel L p x a ≤ n) :
    testRank L p x G a < (G.filter fun b => testLevel L p x b ≤ n).card := by
  let f := testLevel L p x
  let lo := G.filter fun b => f b < f a
  let eq := G.filter fun b => f b = f a
  have hd : Disjoint lo eq := by
    unfold lo eq
    rw [disjoint_filter]
    exact fun b _ hb he => hb.ne he
  have hi : a ∈ eq.toList := mem_toList.mpr (mem_filter.mpr ⟨ha,rfl⟩)
  have hh := List.idxOf_lt_length_of_mem hi
  rw [length_toList] at hh
  refine lt_of_lt_of_le ?_ (card_le_card (show lo ∪ eq ⊆ G.filter fun b => f b ≤ n from ?_))
  · rw [card_union_of_disjoint hd]
    exact Nat.add_lt_add_left hh _
  intro b hb
  rcases mem_union.mp hb with hb | hb
  · obtain ⟨hb,hl⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hb,hl.le.trans hn⟩
  · obtain ⟨hb,hl⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hb,hl.le.trans hn⟩

theorem rank_digits (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hδ : L.block.deltaZ1 ≤ 1)
    (ha : a ∈ D11.probes L p x) (hn : testLevel L p x a ≤ n) :
    (Nat.digits 2 (testRank L p x (group L p x a) a)).length ≤ exponent d n := by
  have hm : a ∈ group L p x a := mem_filter.mpr ⟨ha,rfl,rfl,rfl⟩
  exact (Nat.digits_length_le_iff (by decide) _).mpr
    ((rank_lt hm hn).trans_le (level_card hR hg hδ a n))

end ByPrice

end CritFPTAS.CA1V2J.P22.K.B1.CX
end
