import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D8
import CritFPTAS.CA1V2_D13
import CritFPTAS.CA1V2_P3_Geometry
import CritFPTAS.AHRDv2N_fold_hyps
import CritFPTAS.RD12LN_mono_l1

/-!
# P5. Paying the local hulls and grading the jets

D4 includes all potential parts before compatibility. We use the
interval and barrier lemmas of the replay even on a failed path.
A band of idle permanent sites survives each gap closure, bounding
the terminal by the local input degree, nonpermanent decoration
and a fixed margin (packets.md:86–94).

The assembly interfaces include the upstream fields `h_missing`,
`h_origin`, `h_walls`. The bounds on the larger universe are independent
of the tests on live placements in those fields.
-/

noncomputable section
namespace CritFPTAS.CA1V2J
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words
variable {d m t g R : ℕ}

namespace P5
open D2
set_option maxHeartbeats 800000

private def total (a : A3) := a.1 + a.2.1 + a.2.2

/-! ## The charged positions of a restricted source (pivots.md:122–137)

Keep both the physical bit position and its successor. The last bit of
a window at k can then pay for k too, including at the left sentinel.
-/

private def axes (s : Source d t) (b : Bool) : Finset ℕ :=
  (univ.filter fun k => (axisLabels (row s k) b).Nonempty).image Fin.val

private def marks (R : ℕ) (s : Source d t) : Finset ℕ :=
  ((raw R s).image fun q => q - R) ∪ ((raw R s).image fun q => q + 1 - R) ∪
    (axes s false ∪ axes s true)

private theorem axes_card (s : Source d t) (b : Bool) :
    (axes s b).card ≤ ∑ k, (axisLabels (row s k) b).card := by
  unfold axes
  refine card_image_le.trans ?_
  let f := fun k => (axisLabels (row s k) b).card
  let U := univ.filter fun k => (axisLabels (row s k) b).Nonempty
  calc
    U.card = ∑ _k ∈ U, 1 := by simp
    _ ≤ ∑ k ∈ U, f k := sum_le_sum fun _ h => card_pos.mpr (mem_filter.mp h).2
    _ ≤ ∑ k, f k := sum_le_sum_of_subset (subset_univ _)

private theorem marks_card (s : Source d t) (z : D2.Span) (R : ℕ) :
    (marks R (D4.restrictSource s z)).card ≤ 2 * total ((D4.restrictSource s z).degree R) := by
  let a := D4.restrictSource s z
  have hx : (axes a false).card ≤ a.xdegree := by
    refine (axes_card a false).trans ?_
    simp only [a,D4.restrictSource,row_source]
    exact le_rfl
  have hw : (axes a true).card ≤ a.wdegree := by
    refine (axes_card a true).trans ?_
    simp only [a,D4.restrictSource,row_source]
    exact le_rfl
  unfold marks
  refine (card_union_le _ _).trans ((Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
    ((card_union_le _ _).trans (Nat.add_le_add hx hw))).trans ?_)
  change (raw R a).card + (raw R a).card + (a.xdegree + a.wdegree) ≤
    2 * ((raw R a).card + a.xdegree + a.wdegree)
  omega

private theorem mark_need {s : Source d t} (hr : 1 ≤ R) {i : ℕ} (hi : i ∈ s.need) :
    i ∈ marks R s ∧ i - 1 ∈ marks R s := by
  have hq : i + R - 1 ∈ raw R s := mem_biUnion.mpr ⟨i,hi,mem_Ico.mpr ⟨by omega,by omega⟩⟩
  exact ⟨mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨_,hq,by omega⟩)),
    mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨_,hq,by omega⟩))⟩

private theorem arm_interval {k j : ℕ} {e : Ends} {f : Option ℕ}
    (hv : ∀ r, f = some (r+2) → r < k) (h : j ∈ armNeed k e f) :
    j ≤ k + 1 ∧ Icc j k ⊆ armSites k f := by
  rcases f with _ | (_ | _ | r) <;> simp only [armNeed,D2.optional,armSites] at h ⊢ <;>
    (try split_ifs at h)
  all_goals try have hlt := hv _ rfl
  all_goals simp at h <;> constructor
  all_goals first | omega | (intro i hi; simp only [mem_Icc,mem_singleton] at hi ⊢; omega)

variable {s : Source d t} {z : D2.Span}

private theorem owner_le (hz : P3.Interval g t (insert 0 (insert t (support R s))) z)
    {i : ℕ} (hi : i ≤ z.2) {k : Fin t} (hsub : Icc i k.val ⊆ support R s) :
    k.val ≤ z.2 := by
  by_contra hk
  have hm := hsub (mem_Icc.mpr ⟨by omega,by omega⟩ : z.2+1 ∈ Icc i k.val)
  have h' : z.2+1 ∈ insert 0 (insert t (support R s)) := by simp [hm]
  exact hz.succ (mem_filter.mpr ⟨mem_range.mpr (by omega),_,h',_,h',le_rfl,le_rfl,by omega⟩)

/-- A fixed interval contains the owner of each of its raw positions.
The part of a long arm after the window is contiguous (words.md:136). -/
private theorem raw_owner (hz : P3.Interval g t (insert 0 (insert t (support R s))) z)
    {q j : ℕ} (hi : q - R ≤ z.2) (hj : j ∈ s.need) (hq : q ∈ Ico j (j+R))
    {k : Fin t} (hle : j ≤ k.val + 1) (hsub : Icc j k.val ⊆ support R s) :
    q - R ≤ k.val ∧ k.val ≤ z.2 := by
  rw [mem_Ico] at hq
  refine ⟨by omega,owner_le hz hi ?_⟩
  intro i h
  rw [mem_Icc] at h
  by_cases hv : j ≤ i
  · exact hsub (mem_Icc.mpr ⟨hv,h.2⟩)
  have hq' : i + R ∈ raw R s := mem_biUnion.mpr ⟨j,hj,mem_Ico.mpr ⟨by omega,by omega⟩⟩
  exact mem_union_left _ (mem_union_left _ (mem_union_right _
    (mem_image.mpr ⟨_,hq',by omega⟩)))

private theorem ends_read (e : Ends) (v : Row d) :
    (decide ((branch e v)[0]? = some 1), decide ((branch e v)[1]? = some 1)) = e := by
  rcases e with ⟨a,b⟩
  cases a <;> cases b <;> rfl

private theorem support_mark (hs : s ∈ sources d t) (hr : 1 ≤ R)
    (hz : P3.Interval g t (insert 0 (insert t (support R s))) z)
    {l b i : ℕ} (hb : z.2 ≤ b) (hi : i ∈ support R s) (hlo : l ≤ i) (hhi : i ≤ z.2) :
    i = 0 ∨ i ∈ marks R (D4.restrictSource s (l,b)) := by
  obtain ⟨pin,f,e,v,C,rfl,_,_⟩ := P3.source_mem hs
  let s := source pin f e v C
  let a := D4.restrictSource s (l,b)
  have arm (k : Fin t) (hk : l ≤ k.val ∧ k.val ≤ b) {j} (hj : j ∈ armNeed k.val (e k) (f k)) :
      j ∈ a.need := by
    refine mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨k,mem_univ _,?_⟩))
    have ht : D4.inside (l,b) k.val = true := decide_eq_true hk
    simp only [ht,ite_true]
    change j ∈ armNeed k.val (_,_) (f k)
    simp only [s,source,ends_read]
    exact hj
  have side (k : Fin t) (hk : l ≤ k.val ∧ k.val ≤ b) {j} (hj : j ∈ sideNeed k.val (v k)) :
      j ∈ a.need := by
    refine mem_union_right _ (mem_biUnion.mpr ⟨k,mem_univ _,?_⟩)
    have ht : D4.inside (l,b) k.val = true := decide_eq_true hk
    simp only [s,row_source,ht,ite_true]
    exact hj
  have armSub (k : Fin t) : armSites k.val (f k) ⊆ support R s :=
    fun _ hj => mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨k,mem_univ _,hj⟩))
  by_cases h0 : i = 0
  · exact Or.inl h0
  right
  change i ∈ marks R a
  change i ∈ support R s at hi
  simp only [support,mem_union,mem_image,mem_biUnion,mem_univ,true_and] at hi
  rcases hi with ((hi | ⟨q,hq,rfl⟩) | ⟨k,hk⟩) | ⟨k,hk⟩
  · unfold D2.optional at hi
    split at hi <;> simp [h0] at hi
  · obtain ⟨j,hj,hq⟩ := mem_biUnion.mp hq
    have owner (k : Fin t) := raw_owner hz hhi hj hq (k := k)
    refine mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨q,mem_biUnion.mpr ⟨j,?_,hq⟩,rfl⟩))
    change j ∈ requested pin f e v at hj
    simp only [requested,mem_union,mem_biUnion,mem_univ,true_and] at hj
    rcases hj with (hj | ⟨k,hk⟩) | ⟨k,hk⟩
    · unfold D2.optional at hj
      rw [mem_Ico] at hq
      split at hj <;> simp at hj; omega
    · obtain ⟨hj,ht⟩ := arm_interval (fun r h => P3.long_valid hs k h) hk
      have ho := owner k hj (ht.trans (armSub k))
      exact arm k ⟨by omega,by omega⟩ hk
    · have he : j = k.val := by
        unfold sideNeed at hk
        split at hk <;> simp at hk
        exact hk
      have hlabel : (D2.labels (row s k)).Nonempty := by
        unfold sideNeed at hk
        split at hk
        · rename_i hh
          obtain ⟨u,hu⟩ := hh
          simp only [s,row_source]
          exact ⟨u,mem_filter.mpr ⟨mem_univ _,by simp [selected,hu]⟩⟩
        · simp at hk
      have ho := owner k (by omega) (by
        rw [he,Icc_self,singleton_subset_iff]
        exact mem_union_right _ (mem_biUnion.mpr ⟨k,mem_univ _,by simp [s,row_source] at hlabel ⊢; simp [hlabel]⟩))
      exact side k ⟨by omega,by omega⟩ hk
  · change i ∈ armSites k.val (f k) at hk
    have hv : i ≤ k.val ∧ Icc i k.val ⊆ armSites k.val (f k) := by
      rcases hf : f k with _ | (_ | _ | r) <;> simp [armSites,hf] at hk ⊢
      all_goals simp [hk]
      exact Icc_subset_Icc_left hk.1
    have ho := owner_le hz hhi (k := k) (hv.2.trans (armSub k))
    have hh (j : ℕ) := arm k ⟨by omega,by omega⟩ (j := j)
    rcases hf : f k with _ | (_ | _ | r) <;> simp [armSites,hf] at hk
    · simpa [hk] using (mark_need hr (hh (k.val+1) (by simp [hf,armNeed]))).2
    · simpa [hk] using (mark_need hr (hh k.val (by simp [hf,armNeed]))).1
    · by_cases h : i = r
      · have hl := P3.long_valid hs k (r := r) hf
        have hp := (mark_need hr (hh (r+1) (by simp [hf,armNeed,hl]))).2
        simpa [h] using hp
      · exact (mark_need hr (hh i (by simp [hf,armNeed]; omega))).1
  · split at hk
    · rename_i hv
      rw [mem_singleton] at hk
      subst i
      have hv' : (D2.labels (v k)).Nonempty := by simpa only [s,row_source] using hv
      obtain ⟨j,hj⟩ := hv'
      have hin : l ≤ k.val ∧ k.val ≤ b := ⟨hlo,by omega⟩
      by_cases h : (v k j).1 = true
      · exact (mark_need hr (side k hin (j := k.val) (by
          rw [sideNeed,if_pos ⟨j,h⟩]; exact mem_singleton_self _))).1
      · have hc := (mem_filter.mp hj).2
        rcases he : (v k j).2 with _ | u
        · simp [selected,h,he] at hc
        have he' : row a k = v k := by
          have ht : D4.inside (l,b) k.val = true := decide_eq_true hin
          simp only [a,D4.restrictSource,row_source,s,ht,ite_true]
        have ha : k.val ∈ axes a u :=
          mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,j,
            mem_filter.mpr ⟨mem_univ _,by rw [he',he]⟩⟩,rfl⟩
        exact mem_union_right _ (by cases u <;> simp [ha])
    · simp at hk

/-! ## Merging participating spans (CA1V2A-design.md:58)

Fix a possible right endpoint b. If an input interval reaches past b,
every merged interval meeting it reaches past b too (up to truncation
at t). Thus in bounding a slice we may use the degree restricted at b
from the very first stage. -/

private def Safe (g t u b : ℕ) (z : D2.Span) : Prop :=
  (z.2 ≤ b ∨ t ≤ b) → ∀ i ∈ Icc z.1 z.2, i + g < u ∨ u + g < i

private theorem safe_spans {u b : ℕ} {U : Finset ℕ}
    (hc : ∀ i ∈ U, ∃ a : D2.Span, i ∈ Icc a.1 a.2 ∧ Icc a.1 a.2 ⊆ U ∧ Safe g t u b a)
    (hz : z ∈ spans g t U) : Safe g t u b z := by
  intro hb i hi
  have h := P3.mem_spans.mp hz
  obtain ⟨l,hl,r,hr,hl',hr',hgap⟩ := (mem_filter.mp (h.fill hi)).2
  have hle : i ≤ z.2 := (mem_Icc.mp hi).2
  have prop (j : ℕ) (hj : j ∈ U) (hj' : j ≤ z.2) : j+g < u ∨ u+g < j := by
    obtain ⟨a,ha,hsub,hs⟩ := hc j hj
    apply hs _ j ha
    by_contra hnb
    have he : z.2+1 ∈ Icc a.1 a.2 := by
      rw [mem_Icc] at ha ⊢
      omega
    have hm := hsub he
    exact h.succ (mem_filter.mpr ⟨mem_range.mpr (by omega),_,hm,_,hm,le_rfl,le_rfl,by omega⟩)
  have hrle : r ≤ z.2 ∨ t ≤ b := by
    by_contra hn
    exact h.succ (mem_filter.mpr ⟨mem_range.mpr (by omega),l,hl,r,hr,by omega,by omega,hgap⟩)
  have h₁ := prop _ hl (by omega)
  have h₂ : r+g < u ∨ u+g < r := by
    rcases hrle with hrle|ht
    · exact prop _ hr hrle
    obtain ⟨a,ha,_,hs⟩ := hc r hr
    exact hs (Or.inr ht) _ ha
  omega

private theorem safe_union {u b : ℕ} {S : Finset D2.Span}
    (h : ∀ a ∈ S, Safe g t u b a)
    (hz : z ∈ spans g t (S.biUnion fun a => Icc a.1 a.2)) : Safe g t u b z := by
  refine safe_spans ?_ hz
  intro i hi
  obtain ⟨a,ha,hi⟩ := mem_biUnion.mp hi
  exact ⟨a,hi,fun _ hj => mem_biUnion.mpr ⟨a,ha,hj⟩,h a ha⟩

private def radius (g : ℕ) := 3*g+1

private def Away (g u i : ℕ) := i + radius g < u ∨ u + radius g < i

private theorem safe_start {u b l : ℕ} {P : Finset ℕ} (hs : s ∈ sources d t)
    (hr : 1 ≤ R) (ht : Away g u t) (hl : l + radius g < u)
    (hm : ∀ i ∈ marks R (D4.restrictSource s (l,b)), Away g u i)
    (hz : z ∈ (beginReplay g R P s).walls) : Safe g t u b z := by
  refine safe_spans ?_ hz
  intro i hi
  obtain ⟨a,ha,hi⟩ := mem_biUnion.mp hi
  have hA := P3.mem_spans.mp (List.mem_filter.mp (List.mem_toFinset.mp ha)).1
  split at hi
  · simp at hi
  rename_i hn
  split at hi
  · rename_i o ho
    have he : InEnl g a o := by
      unfold witOf at ho
      split at ho
      · rename_i h
        obtain rfl := Option.some.inj ho
        exact (mem_filter.mp (min'_mem _ h)).2
      · contradiction
    refine ⟨(min a.1 o,max a.2 o),hi,?_,?_⟩
    · intro j hj
      exact mem_biUnion.mpr ⟨a,ha,by rw [if_neg hn,ho]; exact hj⟩
    intro hb j hj
    change max a.2 o ≤ b ∨ t ≤ b at hb
    change j ∈ Icc (min a.1 o) (max a.2 o) at hj
    rw [mem_Icc] at hj
    have ha' : a.2 ≤ b := by have := hA.le; omega
    let k := min (max a.1 j) a.2
    have hk : k ∈ Icc a.1 a.2 := by
      have := hA.ord
      simp only [k,mem_Icc]
      omega
    have hn' : k ≤ j + g ∧ j ≤ k + g := by
      unfold InEnl at he
      unfold k
      omega
    obtain ⟨v,hv,w,_,hv',hw',hw⟩ := (mem_filter.mp (hA.fill hk)).2
    unfold Away radius at ht
    unfold radius at hl
    by_cases hvl : l ≤ v
    · rcases mem_insert.mp hv with rfl|hv
      · omega
      rcases mem_insert.mp hv with rfl|hv
      · omega
      rcases support_mark hs hr hA ha' hv hvl (le_trans hv' (mem_Icc.mp hk).2) with h|h
      · omega
      have := hm _ h
      unfold Away radius at this
      omega
    · omega
  · simp at hi


open P3 P3.Barrier SC.Phi.N SC.Phi.N.lemmaB_inj_aux

private theorem ob_bounds {a : Item d} {i : ℕ} (h : Holds a i) :
    isOb a = true ∧ a.lo ≤ i ∧ i ≤ a.hi := by
  cases a
  · exact ⟨rfl,h⟩
  · contradiction

variable {x : Instc d} {w : Word d x.t} {u b : ℕ}

private def Band (x : Instc d) (w : Word d x.t) (g u : ℕ) :=
  ∀ i, u ≤ i + g + 1 → i ≤ u + g + 1 → i ∈ permanents x.P w

/-- Inside the band an old obstacle cannot be touched even at its edge:
the next permanent index would lie in the clear window. -/
private theorem safe_hull (r : D3.Move d)
    (hp : Protected (insert 0 (insert x.t (permanents x.P w))) x.t
      (r.pre ++ r.left :: .wd r.word :: r.right :: r.post))
    (hc : Clear x w g r.left r.word r.right)
    (hb : r.left.lo ≤ r.left.hi) (hv : r.word.s ≤ r.word.e) (hd : r.right.lo ≤ r.right.hi)
    (old : (r.pre ++ r.left :: .wd r.word :: r.right :: r.post).Pairwise
      (fun a z => a.hi + g < z.lo))
    (new : r.work.Pairwise (fun a z => a.hi + g < z.lo))
    (hs : Band x w g u) : Safe g x.t u b r.hull := by
  intro _ i hi
  by_contra hn
  have hmem := hs i (by omega) (by omega)
  obtain ⟨z,hz,hzi⟩ := hp.holds i (mem_insert_of_mem (mem_insert_of_mem hmem))
  obtain ⟨hob,hlo,hhi⟩ := ob_bounds hzi
  have hl := hc.left
  have hr := hc.right
  have h₁ : r.left.hi ≠ i := by
    intro he
    exact hc.free (i+1) (by omega) (by omega) (hs _ (by omega) (by omega))
  have h₂ : r.right.lo ≠ i := by
    intro he
    exact hc.free (i-1) (by omega) (by omega) (hs _ (by omega) (by omega))
  let ls := if jLE r.events then [] else [r.left]
  let rs := if jRE r.events then [] else [r.right]
  have hn' : ((r.pre ++ ls) ++ r.result :: (rs ++ r.post)).Pairwise
      (fun a z => a.hi + g < z.lo) := by
    simpa only [ls,rs,D3.Move.work,wrap,List.append_assoc,List.cons_append,List.nil_append]
      using new
  have left : z ∈ r.pre ++ ls → z.hi + g < r.result.lo :=
    fun hz => (List.pairwise_append.mp hn').2.2 z hz r.result List.mem_cons_self
  have right : z ∈ rs ++ r.post → r.result.hi + g < z.lo :=
    (List.pairwise_cons.mp (List.pairwise_append.mp hn').2.1).1 z
  simp only [D3.Move.hull,mem_Icc,Bool.and_eq_true] at hi
  simp only [List.mem_append,List.mem_cons] at hz
  rcases hz with hpre | rfl | rfl | rfl | hpost
  · have := left (List.mem_append_left _ hpre)
    have ht := (List.pairwise_append.mp old).2.2 z hpre r.left List.mem_cons_self
    split_ifs at hi <;> omega
  · by_cases h : jLE r.events = true
    · simp [h,hob] at hi
      omega
    have := left (by simp [ls,h])
    rw [if_neg (by simp [h])] at hi
    omega
  · exact hzi
  · by_cases h : jRE r.events = true
    · simp [h,hob] at hi
      omega
    have := right (by simp [rs,h])
    simp [h] at hi
    omega
  · have := right (List.mem_append_right _ hpost)
    have ht := (List.pairwise_append.mp old).2.1
    have hu := (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp ht).2).2).1 z hpost
    split_ifs at hi <;> omega

variable (p : Par) (x : Instc d) (L : Plan d) (w : Word d x.t)
    {n : ℕ} {a : Replay d x.t} {l : ℕ}

private theorem layer_safe (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (ha : a ∈ layer L p x w n) (hl : l + radius L.block.g < u) (ht : Away L.block.g u x.t)
    (hm : ∀ i ∈ marks p.R (D4.restrictSource a.src (l,b)), Away L.block.g u i)
    (hs : Band x w L.block.g u) :
    ∀ z ∈ a.walls, Safe L.block.g x.t u b z := by
  induction n generalizing a with
  | zero =>
    obtain ⟨s,hs',rfl⟩ := List.mem_map.mp ha
    exact fun _ hz => safe_start (P := permanents x.P w) hs' hr ht hl hm hz
  | succ n ih =>
    have hi := (layer_valid p x L w hr hg ha).1
    have nwgap := all_gaps hi.gap hi.lohi
    rw [layer_succ] at ha
    obtain ⟨a',ha',h⟩ := List.mem_flatMap.mp ha
    unfold reduce at h
    split at h
    · obtain ⟨⟨r,i⟩,hzip,rfl⟩ := List.mem_map.mp h
      have hw : r ∈ D3.moves L.block.g a'.work :=
        List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hzip)
      unfold D3.moves at hw
      cases hf : focus a'.work with
      | none => simp [hf] at hw
      | some win =>
        obtain ⟨pre,y,v,c,post⟩ := win
        rw [hf] at hw
        obtain ⟨es,_,hy0⟩ := List.mem_filterMap.mp hw
        obtain ⟨q,_,rfl⟩ := Option.map_eq_some_iff.mp hy0
        let r : D3.Move d := ⟨pre,y,v,c,post,es,q⟩
        have he := (focus_spec hf).1
        have hv := (layer_valid p x L w hr hg ha').1
        have old := all_gaps hv.gap hv.lohi
        have hp := layer_protected p x L w hr hg ha'
        rw [he] at old hp
        have hsafe : Safe L.block.g x.t u b r.hull :=
          safe_hull r hp (layer_clear p x L w hr hg ha' hf)
            (hv.lohi y (by rw [he]; simp)) (hv.lohi (.wd v) (by rw [he]; simp))
            (hv.lohi c (by rw [he]; simp)) old nwgap hs
        change ∀ z ∈ r.walls L.block.g x.t a'.walls, _
        have hprev := ih ha' hm
        unfold D3.Move.walls
        split
        · intro z hz
          refine safe_union ?_ hz
          simp only [List.mem_toFinset,List.mem_cons]
          rintro z (rfl|hz)
          · exact hsafe
          · exact hprev z hz
        · exact hprev
    · rw [List.mem_singleton] at h
      subst a
      exact ih ha' hm

/-! ## Pricing an individual slice -/

private theorem take_blockers (P : Finset ℕ) (l r : ℕ) (tail : List ℕ) :
    let tape := [l,r,P.card] ++ P.sort ++ tail
    ((tape.drop 3).take (tape[2]?.getD 0)).toFinset = P := by
  change ((P.sort ++ tail).take P.card).toFinset = P
  have hh := List.take_left (l₁ := P.sort) (l₂ := tail)
  rw [length_sort] at hh
  rw [hh,sort_toFinset]

private theorem layer_blockers (ha : a ∈ layer L p x w n) :
    D4.blockers a = insert 0 (insert x.t (permanents x.P w)) := by
  induction n generalizing a with
  | zero =>
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp ha
    exact take_blockers _ 0 x.t _
  | succ n ih =>
    rw [layer_succ] at ha
    obtain ⟨a',ha',h⟩ := List.mem_flatMap.mp ha
    unfold reduce at h
    split at h
    · obtain ⟨⟨r,i⟩,_,rfl⟩ := List.mem_map.mp h
      exact ih (a := a') ha'
    · rw [List.mem_singleton] at h
      subst a
      exact ih ha'

private theorem restrict_blockers (a : Replay d t) (B : D4.Block d) :
    D4.blockers (D4.restrictTo g R a B) ⊆ D4.blockers a := by
  let P := (D4.blockers a).filter (D4.inside B.span ·)
  have he : D4.blockers (D4.restrictTo g R a B) = P := by
    unfold D4.blockers D4.restrictTo D4.boundary
    dsimp only
    rw [List.append_assoc]
    exact take_blockers P _ _ _
  rw [he]
  exact filter_subset _ _

private theorem wall_bounds {a : Replay d t} {lo hi : ℕ} {stop : Bool}
    (hz : z ∈ D4.wallSpans g a lo hi stop) :
    lo ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ t := by
  have h := P3.mem_spans.mp hz
  refine ⟨?_,h.ord,h.le⟩
  obtain ⟨j,hj,_,_,hj',_⟩ := (mem_filter.mp (h.fill (mem_Icc.mpr ⟨le_rfl,h.ord⟩))).2
  apply le_trans _ hj'
  have paid (hj : j ∈ (a.walls.filter (D4.enclosed (lo,hi))).toFinset.biUnion
      fun u => Icc u.1 u.2) : lo ≤ j := by
    obtain ⟨u,hu,hju⟩ := mem_biUnion.mp hj
    have he := (List.mem_filter.mp (List.mem_toFinset.mp hu)).2
    exact (of_decide_eq_true he).1.trans (mem_Icc.mp hju).1
  split at hj
  · rcases mem_insert.mp hj with rfl | hj
    · exact le_rfl
    · exact paid hj
  · exact paid hj

private theorem wall_safe (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (ha : a ∈ layer L p x w n) {lo hi f : ℕ} {stop : Bool}
    (hz : (f,b) ∈ D4.wallSpans L.block.g a lo hi stop)
    (hl : l ≤ f) (hf : f + radius L.block.g < u) (hb : u + radius L.block.g < b)
    (hm : ∀ i ∈ marks p.R (D4.restrictSource a.src (l,b)), Away L.block.g u i)
    (hs : Band x w L.block.g u) : False := by
  obtain ⟨hlo,_,ht⟩ := wall_bounds hz
  change lo ≤ f at hlo
  change b ≤ x.t at ht
  have hw := layer_safe p x L w hr hg ha (l := l) (by omega) (Or.inr (by omega)) hm hs
  have h : Safe L.block.g x.t u b (f,b) := by
    refine safe_spans ?_ hz
    intro i hi'
    have paid (hh : i ∈ (a.walls.filter (D4.enclosed (lo,hi))).toFinset.biUnion
        fun u => Icc u.1 u.2) :
        ∃ z : D2.Span, i ∈ Icc z.1 z.2 ∧ Icc z.1 z.2 ⊆
          ((a.walls.filter (D4.enclosed (lo,hi))).toFinset.biUnion fun u => Icc u.1 u.2) ∧
          Safe L.block.g x.t u b z := by
      obtain ⟨z,hz',hj⟩ := mem_biUnion.mp hh
      exact ⟨z,hj,fun _ hk => mem_biUnion.mpr ⟨z,hz',hk⟩,
        hw _ (List.mem_filter.mp (List.mem_toFinset.mp hz')).1⟩
    by_cases hstop : stop = true <;> simp only [hstop,if_true,if_false,Bool.false_eq_true] at hi' ⊢
    · rcases mem_insert.mp hi' with rfl|hh
      · refine ⟨(i,i),by simp,by simp,?_⟩
        intro _ j hj
        simp only [Icc_self,mem_singleton] at hj
        unfold radius at hf
        exact Or.inl (by omega)
      obtain ⟨z,hz',hsub,hzsafe⟩ := paid hh
      exact ⟨z,hz',hsub.trans (subset_insert ..),hzsafe⟩
    · exact paid hi'
  unfold radius at hf hb
  have hn := h (Or.inl le_rfl) u (mem_Icc.mpr ⟨by dsimp; omega,by dsimp; omega⟩)
  omega

private theorem wall_card (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (ha : a ∈ layer L p x w n) {lo hi f : ℕ} {stop : Bool}
    (hz : (f,b) ∈ D4.wallSpans L.block.g a lo hi stop)
    (hl : l ≤ f) {P : Finset ℕ} (hP : P ⊆ D4.blockers a) :
    (Icc f b).card ≤ (2 + 2 * total ((D4.restrictSource a.src (l,b)).degree p.R) +
        (Icc f b \ P).card) * (2 * radius L.block.g + 1) := by
  let g := L.block.g
  let M := marks p.R (D4.restrictSource a.src (l,b))
  let S := insert f (insert b (M ∪ (Icc f b \ P)))
  let N := fun i => Icc (i - radius g) (i + radius g)
  have hsub : Icc f b ⊆ S.biUnion N := by
    intro u hu
    rw [mem_Icc] at hu
    by_contra hn
    have far (i) (hi : i ∈ S) : Away g u i := by
      have hh : u ∉ N i := fun h => hn (mem_biUnion.mpr ⟨i,hi,h⟩)
      simp only [N,mem_Icc] at hh
      unfold Away
      omega
    have hf := far f (by simp [S])
    have hb := far b (by simp [S])
    unfold Away at hf hb
    refine wall_safe p x L w hr hg ha hz hl (u := u) (by change f + radius g < _; omega) (by change u + radius g < _; omega)
      (fun i hi => far i (by simp [S,M,hi])) ?_
    intro j h₁ h₂
    have ht : b ≤ x.t := (wall_bounds hz).2.2
    change u ≤ j + g + 1 at h₁
    change j ≤ u + g + 1 at h₂
    unfold radius at hf hb
    have hj : j ∈ P := by
      by_contra hh
      have hm : j ∈ Icc f b \ P := mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hh⟩
      have := far j (by simp [S,hm])
      unfold Away radius at this
      omega
    have hj' := hP hj
    rw [layer_blockers p x L w ha] at hj'
    simp only [mem_insert] at hj'
    exact hj'.resolve_left (by omega) |>.resolve_left (by omega)
  refine (card_le_card hsub).trans ((card_biUnion_le_card_mul S N (2 * radius g + 1)
    (by intro i _; simp only [N,Nat.card_Icc]; omega)).trans (Nat.mul_le_mul_right _ ?_))
  unfold S
  have h := card_insert_le f (insert b (M ∪ (Icc f b \ P)))
  have h' := card_insert_le b (M ∪ (Icc f b \ P))
  have hh := card_union_le M (Icc f b \ P)
  have hm : M.card ≤ _ := marks_card a.src (l,b) p.R
  omega


/-! ## Shapes selected by the grouping and decoration routines -/
open D4

private def Before (ws : List (WWord d)) (xs : List (Item d)) : Prop :=
  ∀ v ∈ ws, ∀ y ∈ xs, v.s ≤ y.lo

private def Proper (g : ℕ) (a : Replay d t) (B : Block d) : Prop :=
  B.span.1 ≤ B.terminal.lo ∧
  match B.terminal with
  | .wd v => v.s ≤ v.e ∧ kindOf v.st ≠ .wall
  | .ob f e _ => ∃ lo hi stop, (f,e) ∈ wallSpans g a lo hi stop

private theorem start_le {ws : List (WWord d)} {j : ℕ} (h : ∀ v ∈ ws, v.s ≤ j) :
    (ws.head?.map (·.s)).getD j ≤ j := by
  cases ws with
  | nil => exact le_rfl
  | cons v _ => exact h v List.mem_cons_self

private theorem wall_proper (g : ℕ) (a : Replay d t) (lo hi : ℕ)
    (att : List (SC.Phi.Rec d)) (ws : List (WWord d)) (h : ∀ v ∈ ws, v.s ≤ lo) :
    ∀ B ∈ wallBlocks g a lo hi att ws, Proper g a B := by
  unfold wallBlocks
  split
  · simp
  · rename_i z zs he
    intro B hB
    rcases List.mem_cons.mp hB with rfl|hB
    · have hz : z ∈ wallSpans g a lo hi (!ws.isEmpty) := by simp [he]
      exact ⟨start_le (ws := ws) (fun v hv => (h v hv).trans (wall_bounds hz).1),
        lo,hi,_,hz⟩
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hB
      exact ⟨le_rfl,lo,hi,!ws.isEmpty,by change u ∈ _; simp [he,hu]⟩

private theorem group_proper {a : Replay d t} {xs : List (Item d)}
    (hp : xs.Pairwise fun u v => u.hi + g < v.lo)
    (ho : ∀ v ∈ xs, v.lo ≤ v.hi)
    {ws : List (WWord d)} (hw : Before ws xs) :
    ∀ bs ∈ group g a xs ws, ∀ B ∈ bs, Proper g a B := by
  induction xs generalizing ws with
  | nil =>
    rw [group]
    split <;> simp
  | cons y ys ih =>
    obtain ⟨hgap,hpair⟩ := List.pairwise_cons.mp hp
    have rest {vs : List (WWord d)} (h : Before vs ys) :=
      ih hpair (fun z hz => ho z (List.mem_cons_of_mem y hz)) h
    have hrest := rest (vs := []) (by simp [Before])
    cases y with
    | ob lo hi att =>
      intro bs hbs B hB
      rw [group] at hbs
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hbs
      exact (List.mem_append.mp hB).elim
        (wall_proper _ _ _ _ _ _ (fun v hv => hw v hv _ List.mem_cons_self) B) (hrest l hl B)
    | wd v =>
      have hv : v.s ≤ v.e := ho _ List.mem_cons_self
      rw [group]
      split
      · simp
      rename_i hf
      have hclose : ∀ bs ∈ (group g a ys []).map (⟨ws,.wd v⟩ :: ·),
          ∀ B ∈ bs, Proper g a B := by
        intro bs hbs B hB
        obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hbs
        rcases List.mem_cons.mp hB with rfl | hB
        · refine ⟨start_le (ws := ws) (fun u hu => hw u hu _ List.mem_cons_self),hv,?_⟩
          cases he : v.st <;> simp [he,WSt.unfinished,kindOf] at hf ⊢
        · exact hrest l hl B hB
      split
      · have hnext : Before (ws ++ [v]) ys := by
          intro u hu y hy
          rcases List.mem_append.mp hu with hu|hu
          · exact hw u hu y (List.mem_cons_of_mem _ hy)
          rw [List.mem_singleton] at hu
          subst u
          have : v.e + g < y.lo := hgap y hy
          omega
        intro bs hbs
        exact (List.mem_append.mp hbs).elim (hclose bs) (rest hnext bs)
      · exact hclose


private theorem in_product {α β : Type} {f : α → List β}
    {xs : List α} {ys : List β} (h : ys ∈ D4.product (xs.map f)) {y : β} (hy : y ∈ ys) :
    ∃ a ∈ xs, y ∈ f a := by
  induction xs generalizing ys with
  | nil => simp [D4.product] at h; simp [h] at hy
  | cons a xs ih =>
    rw [List.map_cons,D4.product] at h
    obtain ⟨v,hv,h⟩ := List.mem_flatMap.mp h
    obtain ⟨vs,hvs,rfl⟩ := List.mem_map.mp h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨a,List.mem_cons_self,hv⟩
    · obtain ⟨z,hz,h⟩ := ih hvs hy
      exact ⟨z,List.mem_cons_of_mem _ hz,h⟩

private structure Shape (L : Plan d) (p : Par) (a : Replay d t) (B : Block d)
    (I : Part d t) : Prop where
  cost : I.cost = I.recd.base.cost L.block.toV1
  depends : I.depends = D4.depends L.block t I.recd
  aux : I.aux = I.recd.base.aux
  sum : I.aux = (I.recd.base.rows.map auxGrade).sum
  intrinsic : I.intrinsic = I.recd.base.udeg
  degree : I.recd.base.udeg = (restrictSource a.src B.span).degree p.R
  first : I.recd.base.first = B.span.1
  last : I.recd.base.last = B.span.2
  mark : I.recd.base.tmark = D4.mark B.terminal
  kind : I.recd.base.tkind = D4.kind B.terminal
  dec : I.recd.base.dec = added (restrictTo L.block.g p.R a B)

private theorem terminal_local (g R : ℕ) (a : Replay d t) (B : Block d) :
    terminal (restrictTo g R a B) = B.terminal := by
  change (B.stretch.map Item.wd ++ [B.terminal]).getLast?.getD _ = _
  simp

private theorem shape_of_frame (a : Replay d x.t) (B : Block d) (qs ms : List (Inc d))
    {F : Frame d x.t} (hF : F ∈ frames L p x w (restrictTo L.block.g p.R a B)) :
    Shape L p a B (emit L x w ms {F with recd := project F.recd.base qs}) := by
  obtain ⟨slot,_,hh⟩ := List.mem_flatMap.mp hF
  obtain ⟨front,_,hh⟩ := List.mem_flatMap.mp hh
  obtain ⟨back,_,rfl⟩ := List.mem_map.mp hh
  let a' := restrictTo L.block.g p.R a B
  have hs : stretch a' = B.stretch := by
    change SC.Phi.words (B.stretch.map Item.wd ++ [B.terminal]).dropLast = _
    rw [List.dropLast_concat]
    simp [SC.Phi.words,List.filterMap_map]
  have ht : terminal a' = B.terminal := terminal_local ..
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,?_,?_,rfl⟩
  · change (skeleton p.R a' slot).first = _
    simp only [IRec.first,skeleton,ht,hs,Block.span]
    cases B.stretch <;> cases B.terminal <;> rfl
  · change (termRec p.R a'.src (terminal a')).e = _
    rw [ht]
    unfold Block.span
    cases B.terminal <;> rfl
  · exact congrArg D4.mark ht
  · exact congrArg D4.kind ht

private theorem part_shape (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {I : Part d x.t} (hm : I ∈ parts L p x) :
    ∃ (v : Word d x.t) (n : ℕ) (a : Replay d x.t) (B : Block d),
      a ∈ layer L p x v n ∧ Proper L.block.g a B ∧ Shape L p a B I := by
  classical
  obtain ⟨v,_,hv⟩ := mem_biUnion.mp hm
  obtain ⟨c,hc,hi⟩ := List.mem_flatten.mp (List.mem_toFinset.mp hv)
  obtain ⟨a,ha,hc⟩ := List.mem_flatMap.mp hc
  let n := rounds L p x (permanents x.P v)
  have hInv := (layer_valid p x L v (n := n) hr hg ha).1
  unfold split at hc
  split at hc
  · simp at hc
  split at hc
  · simp at hc; simp [hc] at hi
  obtain ⟨bs,hbs,hm⟩ := List.mem_flatMap.mp hc
  obtain ⟨w,_,hw⟩ := mem_biUnion.mp (mem_toList.mp (List.mem_filter.mp hm).1)
  obtain ⟨fs,hfs,hw⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hw)
  obtain ⟨wired,hwire,he⟩ := List.mem_filterMap.mp hw
  dsimp only at he
  split at he
  · cases he
    obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hi
    obtain ⟨F,hF,hG⟩ := in_product hwire hG
    obtain ⟨a',ha',hF⟩ := in_product hfs hF
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp ha'
    obtain ⟨qs,_,rfl⟩ := List.mem_map.mp hG
    exact ⟨v,n,a,B,ha,group_proper (all_gaps hInv.gap hInv.lohi) hInv.lohi
      (by simp [Before]) bs hbs B hB,shape_of_frame p x L w a B qs _ hF⟩
  · contradiction

/-! ## Cost of the pad and the dependence set (SCPhiPlace.lean:309) -/

/-- The endpoints cost two positions per part, and every other centre
is charged to the input degree or to a nonpermanent site. -/
private theorem wall_price {k f e i dec deg site : ℕ}
    (hsite : g + 4 * (2 * radius g + 1) ≤ site)
    (hle : i ≤ f) (hc : deg + (f + 1 - i) + dec ≤ k)
    (hw : (Icc f e).card ≤ (2 + 2 * deg + dec) * (2 * radius g + 1)) :
    0 < k ∧ (padIv g i e).card ≤ site * k := by
  have hk : 1 ≤ k := by omega
  refine ⟨hk,?_⟩
  have ha : 2 + 2 * deg + dec ≤ 2 * k := by omega
  have hb := hw.trans (Nat.mul_le_mul_right _ ha)
  rw [Nat.mul_right_comm, Nat.mul_assoc] at hb
  have hg : g ≤ g * k := by simpa using Nat.mul_le_mul_left g hk
  have hk' : k ≤ (2 * radius g + 1) * k := by
    simpa using Nat.mul_le_mul_right k (show 1 ≤ 2 * radius g + 1 by omega)
  have hs := Nat.mul_le_mul_right k hsite
  rw [Nat.add_mul, Nat.mul_assoc 4] at hs
  simp only [padIv,ell0,Nat.card_Icc] at hb ⊢
  omega

private theorem pad_cost (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hsite : L.block.g + 4 * (2 * radius L.block.g + 1) ≤ L.site)
    (ha : a ∈ layer L p x w n) {B : Block d} (hb : Proper L.block.g a B)
    {I : Part d x.t} (hs : Shape L p a B I) :
    0 < I.cost ∧ (I.recd.base.pad L.block.toV1).card ≤ L.site * I.cost := by
  have hle := hb.1
  have ht := hb.2
  have hk := hs.kind
  have hm := hs.mark
  have he : B.span.2 = B.terminal.hi := rfl
  have hp : I.recd.base.pad L.block.toV1 = padIv L.block.g B.span.1 B.terminal.hi := by
    rw [IRec.pad,hs.first,hs.last,he]
    rfl
  cases he' : B.terminal with
  | ob f e att =>
    rw [he'] at hle ht hk hm hp
    change B.span.1 ≤ f at hle
    change I.recd.base.tkind = .wall at hk
    change I.recd.base.tmark = f at hm
    obtain ⟨lo,hi,stop,hz⟩ := ht
    have hw := wall_card p x L w hr hg ha hz hle
      (restrict_blockers (g := L.block.g) (R := p.R) a B)
    have hspan : (B.span.1,e) = B.span := by rw [he'] at he; exact Prod.ext rfl he.symm
    have hd := hs.dec
    rw [added,terminal_local,he'] at hd
    change I.recd.base.dec = (Icc f e \ blockers (restrictTo L.block.g p.R a B)).card at hd
    rw [hspan,← hs.degree,← hd] at hw
    rw [hp]
    refine wall_price hsite hle ?_ hw
    rw [hs.cost,IRec.cost,if_pos hk,hm,hs.first]
    unfold total ell0
    omega
  | wd v =>
    rw [he'] at hle ht hk hp
    change B.span.1 ≤ v.s at hle
    obtain ⟨hve,hkind⟩ := ht
    have hne : I.recd.base.tkind ≠ .wall := by rw [hk]; exact hkind
    have hpos : 0 < (I.recd.base.pad L.block.toV1).card := by
      rw [hp]
      change 0 < (padIv L.block.g B.span.1 v.e).card
      rw [padIv, Nat.card_Icc]
      unfold ell0
      omega
    have hcost : (I.recd.base.pad L.block.toV1).card ≤ I.cost := by
      rw [hs.cost,IRec.cost,if_neg hne]
      omega
    exact ⟨hpos.trans_le hcost,hcost.trans (by
      simpa using Nat.mul_le_mul_right I.cost (show 1 ≤ L.site by omega))⟩

private theorem test_card (rs : List RowD) :
    ((rs.filterMap testAt).toFinset.biUnion fun z => Ico (z.1+1) (z.1+1+z.2)).card ≤
      (rs.map RowD.kappa).sum := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [List.map_cons,List.sum_cons,List.filterMap_cons]
    cases ht : testAt r with
    | none => exact ih.trans (Nat.le_add_left _ _)
    | some z =>
      simp only [List.toFinset_cons,biUnion_insert]
      refine (card_union_le _ _).trans (Nat.add_le_add ?_ ih)
      cases he : r.term <;> simp [testAt,he] at ht <;> subst z <;>
        simp only [RowD.kappa,he,Nat.card_Ico] <;> omega

private theorem depends_card (K : PhiConst2) (t : ℕ) (I : IRec2 d) :
    (D4.depends K t I).card ≤ (I.base.pad K.toV1).card + 2 * I.base.cost K.toV1 := by
  have ht : I.base.tgts.card ≤ I.base.rows.length :=
    (List.toFinset_card_le _).trans (List.length_filterMap_le _ _)
  have hw : I.base.wins.card ≤ (I.base.rows.map RowD.kappa).sum :=
    SlotD7Diag.windows_card _
  have hs : ((receipts I).map fun r => r.2.2.unpair.1).toFinset.card ≤ I.base.rows.length := by
    refine (List.toFinset_card_le _).trans ?_
    rw [List.length_map]
    apply (List.length_filterMap_le _ _).trans
    rw [D4.rows,List.length_zip]
    exact min_le_left _ _
  unfold D4.depends IRec.supp
  refine (card_le_card inter_subset_left).trans ((card_union_le _ _).trans
    ((Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) ht)) hs))
      (test_card _)).trans ?_))
  unfold IRec.cost
  omega

private theorem aux_card (rs : List RowD) :
    (rs.map auxGrade).sum ≤ (rs.map RowD.kappa).sum := by
  induction rs with
  | nil => exact le_rfl
  | cons r rs ih =>
    simp only [List.map_cons,List.sum_cons]
    refine Nat.add_le_add ?_ ih
    cases he : r.term <;> simp [auxGrade,RowD.kappa,he]


/-- Monomial support is taken before summation cancellations
(RD12LN_mono_l1.lean:14). -/
private theorem jet_support (Q : Quadrature d m) (ρ : Fin x.t → Fin m) (η : Ω L p x)
    (I : Part d x.t) :
    ∀ μ ∈ (jet Q L p x w ρ η I).support,
      (μ 0, μ 1, μ 2) = I.intrinsic ∧ μ 3 = I.cost ∧ μ 4 ≤ H p x ∧ μ 5 = I.aux := by
  intro μ hμ
  simp only [jet] at hμ
  split at hμ
  · obtain ⟨j,hj,hterm⟩ := mem_biUnion.mp (MvPolynomial.support_sum hμ)
    have hm := AH.N2.fold_support_C_mul _ _ hterm
    rw [RD12L.N.d7Mono_eq] at hm
    obtain rfl := mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
    simpa using Nat.le_of_lt_succ (mem_range.mp hj)
  · simp at hμ

private theorem site_price (d : ℕ) (δ : ℝ) :
    D0.gap d δ + 4 * (2 * radius (D0.gap d δ) + 1) ≤ D0.sitePrice d δ := by
  unfold D0.sitePrice
  refine le_trans (b := 4 * (D0.gap d δ + 1) * 9) ?_
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by unfold D0.roles; omega))
  unfold radius
  omega

end P5

open P5
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "D₀" => (make hd Q ε h p x)

set_option linter.unusedVariables false in
/-- Prices for all potential parts, including those outside live placements. -/
theorem paid_proof (hx : OK (L₀).K ε p x) (h_missing : Missing D₀)
    (h_origin : Provenance D₀) (h_walls : Walls D₀) : Paid D₀ := by
  intro I hi
  have hg : 2 ≤ (L₀).block.g := by
    change 2 ≤ D0.gap d (D0.small hd ε)
    unfold D0.gap
    omega
  obtain ⟨w,n,a,B,ha,hB,hs⟩ := part_shape p x L₀ hx.1 hg hi
  obtain ⟨hpos,hpad⟩ := pad_cost p x L₀ w hx.1 hg
    (site_price d (D0.small hd ε)) ha hB hs
  refine ⟨hpos,?_,?_⟩
  · change (I.recd.base.pad (L₀).block.toV1).card ≤ ((L₀).site + 1) * I.cost
    exact hpad.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  · rw [hs.depends]
    refine (depends_card _ _ _).trans ?_
    rw [← hs.cost]
    refine le_trans ?_ (Nat.mul_le_mul_left ((L₀).site + 2) (Nat.le_add_right I.cost I.aux))
    rw [Nat.add_mul]
    exact Nat.add_le_add_right hpad _

set_option linter.unusedVariables false in
/-- The exported grades are exactly the ones used in the jet. -/
theorem graded_proof (hx : OK (L₀).K ε p x) (h_missing : Missing D₀)
    (h_origin : Provenance D₀) (h_walls : Walls D₀) : Graded D₀ := by
  intro I hi
  have hg : 2 ≤ (L₀).block.g := by
    change 2 ≤ D0.gap d (D0.small hd ε)
    unfold D0.gap
    omega
  obtain ⟨_,_,_,_,_,_,hs⟩ := part_shape p x L₀ hx.1 hg hi
  refine ⟨hs.cost,hs.aux,hs.intrinsic,?_,fun w _ ρ η => jet_support p x L₀ w Q ρ η I⟩
  have haux : 1 ≤ (L₀).K.Caux := by
    change 1 ≤ D0.auxPrice d (D0.small hd ε)
    unfold D0.auxPrice
    omega
  refine le_trans (b := I.cost) ?_ (by simpa using Nat.mul_le_mul_right I.cost haux)
  rw [hs.sum,hs.cost]
  exact (aux_card _).trans (Nat.le_add_left _ _)

end CritFPTAS.CA1V2J
