import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P4
import CritFPTAS.CA1V2_P6
import CritFPTAS.d6phiFinal

/-!
# P21. The length bound at the projected name

P3 uses a temporary span bound of t+1 to obtain the reduction invariants.
For an actual free interval we can instead use g+2 per degree. Charge a
support point to itself or its predecessor, and cover the filled gaps
by extending each charge to the right. This gives the original-word
hypothesis of the root LENGTH theorem even for long transition arms.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P21
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D2 P3
set_option maxHeartbeats 400000
variable {d m t g R : ℕ} {s : Source d t} {P : Finset ℕ} {z : D2.Span}

section Length

/-- The local charge argument of P3.initial_ok, with the location retained. -/
private theorem used_charge (hs : s ∈ sources d t) {k : Fin t} (hk : Used s k) :
    k.val ∈ s.need ∨ k.val+1 ∈ s.need ∨ ∃ b, (axisLabels (row s k) b).Nonempty := by
  obtain ⟨pin,f,e,v,C,rfl,_,_⟩ := source_mem hs
  rcases hk with h | h
  · change f k ≠ none at h
    have hn (i : ℕ) (hi : i ∈ armNeed k.val (e k) (f k)) :
        i ∈ (source pin f e v C).need :=
      mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨k,mem_univ _,hi⟩))
    rcases he : f k with _ | (_ | _ | r)
    · contradiction
    · exact Or.inr (Or.inl (hn _ (by simp [he,armNeed])))
    · exact Or.inl (hn _ (by simp [he,armNeed]))
    · have hl := long_valid hs k (r := r) he
      exact Or.inl (hn _ (by simp [he,armNeed,hl]))
  · rw [row_source] at h ⊢
    obtain ⟨j,hj⟩ := h
    by_cases hj' : (v k j).1 = true
    · left
      exact mem_union_right _ (mem_biUnion.mpr ⟨k,mem_univ _,by
        rw [sideNeed, if_pos (show ∃ a, (v k a).1 = true from ⟨j,hj'⟩)]
        exact mem_singleton_self _⟩)
    · have hu := (mem_filter.mp hj).2
      rcases hv : (v k j).2 with _ | b
      · simp [selected,hj',hv] at hu
      · exact Or.inr (Or.inr ⟨b,j,mem_filter.mpr ⟨mem_univ _,hv⟩⟩)

private theorem support_charge (hs : s ∈ sources d t) (hr : 1 ≤ R)
    {i : ℕ} (hi : i ∈ support R s) (h0 : i ≠ 0) :
    (∃ q ∈ raw R s, q - R ≤ i ∧ i ≤ q - R + 1) ∨
    ∃ k : Fin t, i = k.val ∧ ∃ b, (axisLabels (row s k) b).Nonempty := by
  have pay (j : ℕ) (hj : j ∈ s.need) (hij : i ≤ j) (hji : j ≤ i+1) :
      ∃ q ∈ raw R s, q - R ≤ i ∧ i ≤ q - R + 1 :=
    ⟨j+R-1,mem_biUnion.mpr ⟨j,hj,mem_Ico.mpr ⟨by omega,by omega⟩⟩,by omega,by omega⟩
  have use (k : Fin t) (hk : i = k.val) (hu : Used s k) :
      (∃ q ∈ raw R s, q - R ≤ i ∧ i ≤ q - R + 1) ∨
      ∃ k : Fin t, i = k.val ∧ ∃ b, (axisLabels (row s k) b).Nonempty := by
    rcases used_charge hs hu with h | h | h
    · exact .inl (pay _ h (by omega) (by omega))
    · exact .inl (pay _ h (by omega) (by omega))
    · exact .inr ⟨k,hk,h⟩
  simp only [support,mem_union,mem_biUnion,mem_univ,true_and,mem_image] at hi
  rcases hi with ((hi|⟨q,hq,he⟩)|⟨k,hk⟩)|⟨k,hk⟩
  · unfold D2.optional at hi
    split at hi <;> simp_all only [mem_singleton,notMem_empty]
  · exact .inl ⟨q,hq,he.le,by omega⟩
  · have hu : Used s k := .inl (by intro he; simp [he,armSites] at hk)
    by_cases he : i = k.val
    · exact use k he hu
    left
    apply pay (i+1) _ (by omega) le_rfl
    obtain ⟨pin,f,e,v,C,rfl,_,_⟩ := source_mem hs
    change i ∈ armSites k.val (f k) at hk
    refine mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨k,mem_univ _,?_⟩))
    rcases ha : f k with _ | (_ | _ | r) <;> simp [ha,armSites,he] at hk
    exact mem_union_left _ (mem_union_left _ (mem_Ioc.mpr ⟨by omega,by omega⟩))
  · split at hk
    · rename_i h
      exact use k (mem_singleton.mp hk) (.inr h)
    · contradiction

private def owners (t : ℕ) (z : D2.Span) :=
  univ.filter fun k : Fin t => k.val ∈ Icc z.1 z.2

private def axisStarts (s : Source d t) (z : D2.Span) (b : Bool) :=
  ((owners t z).filter fun k => (axisLabels (row s k) b).Nonempty).image Fin.val

private theorem axisStarts_bound (s : Source d t) (z : D2.Span) (b : Bool) :
    (axisStarts s z b).card ≤ ∑ k ∈ owners t z, (axisLabels (row s k) b).card := by
  refine card_image_le.trans ?_
  refine le_trans (b := ∑ k ∈ owners t z, if (axisLabels (row s k) b).Nonempty then 1 else 0) ?_ ?_
  · simp
  exact sum_le_sum fun k _ => by
    split
    · exact card_pos.mpr (by assumption)
    · exact Nat.zero_le _

private def bitOwners (R : ℕ) (s : Source d t) (z : D2.Span) :=
  (raw R s).filter fun q => q - R ∈ Icc z.1 z.2

private def starts (R : ℕ) (s : Source d t) (z : D2.Span) :=
  ((bitOwners R s z).image fun q => q - R) ∪ axisStarts s z false ∪ axisStarts s z true

private theorem starts_bound :
    (starts R s z).card ≤ (freeWord R s z).deg :=
  (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le (axisStarts_bound s z false)))
    (axisStarts_bound s z true))

theorem free_span (hs : s ∈ sources d t) (hr : 1 ≤ R) (hg : 1 ≤ g)
    (hp : ∀ i ∈ P, i ≤ t) (h0 : 0 ∈ P)
    (hi : Interval g t (support R s ∪ P) z) (hf : Disjoint P (Icc z.1 z.2)) :
    (freeWord R s z).osp ≤ (g + 2) * (freeWord R s z).deg := by
  have hu : ∀ i ∈ support R s ∪ P, i ≤ t :=
    fun i h => (mem_union.mp h).elim (support_bound hs i) (hp i)
  have hcover : Icc z.1 z.2 ⊆ (starts R s z).biUnion (fun q => Icc q (q+g+1)) := by
    intro x hx
    obtain ⟨a,ha,b,_,h₁,h₂,h₃⟩ := (mem_filter.mp (hi.fill hx)).2
    rw [mem_Icc] at hx
    have haz := hi.gap hu ha ⟨by omega,by omega⟩
    have hn : a ∉ P := fun h => disjoint_left.mp hf h haz
    obtain h | ⟨k,hk,b,hb⟩ := support_charge hs hr ((mem_union.mp ha).resolve_right hn)
      (by rintro rfl; contradiction)
    · obtain ⟨q,hq,hqa,haq⟩ := h
      have hm : q-R ∈ support R s := mem_union_left _ (mem_union_left _
        (mem_union_right _ (mem_image.mpr ⟨q,hq,rfl⟩)))
      rw [mem_Icc] at haz
      have hz := hi.gap hu (mem_union_left _ hm) ⟨by omega,by omega⟩
      exact mem_biUnion.mpr ⟨q-R,mem_union_left _ (mem_union_left _
        (mem_image.mpr ⟨q,mem_filter.mpr ⟨hq,hz⟩,rfl⟩)),mem_Icc.mpr ⟨by omega,by omega⟩⟩
    · have hm : a ∈ axisStarts s z b :=
        mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hk ▸ haz⟩,hb⟩,hk.symm⟩
      refine mem_biUnion.mpr ⟨a,?_,mem_Icc.mpr ⟨h₁,by omega⟩⟩
      cases b
      · exact mem_union_left _ (mem_union_right _ hm)
      · exact mem_union_right _ hm
  have hcard := (card_le_card hcover).trans
    (card_biUnion_le_card_mul _ _ (g+2) fun q _ => by rw [Nat.card_Icc]; omega)
  rw [Nat.card_Icc,mul_comm] at hcard
  exact hcard.trans (Nat.mul_le_mul_left _ starts_bound)

theorem initial_span (hs : s ∈ sources d t) (hr : 1 ≤ R) (hg : 1 ≤ g)
    (hp : ∀ i ∈ P, i ≤ t) (h0 : 0 ∈ P) (ht : t ∈ P) {c₁ : ℕ} (hc : g + 2 ≤ c₁) :
    InitOK g c₁ ((spans g t (support R s ∪ P)).map (item R s P)) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := initial_ok hs hr hg hp h0 ht
  refine ⟨h₁,h₂,h₃,fun y hy => ?_⟩
  have hy' := h₄ y hy
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
  unfold item at hy' ⊢
  split at hy' <;> rename_i hf
  · rw [if_pos hf]
    obtain ⟨a,b,c,d,_,e⟩ := hy'
    exact ⟨a,b,c,d,(free_span hs hr hg hp h0 (mem_spans.mp hz) hf).trans
      (Nat.mul_le_mul_right _ hc),e⟩
  · rw [if_neg hf]
    exact hy'

end Length

section Provenance
open D4

/-- A completed root path is still present when run with potential fuel. -/
theorem final_of_reach {c₁ : ℕ} {xs ys : List (Item d)} (h : InitOK g c₁ xs)
    (hg : 2 ≤ g) (hr : SC.Phi.Reach g xs ys) (hu : unfinishedAny ys = false) :
    some ys ∈ SC.Phi.finals g xs := by
  suffices hh : ∀ f, (∀ n, pot ys ≤ n → some f ∈ exec g n ys) →
      ∀ n, pot xs ≤ n → some f ∈ exec g n xs by
    refine hh ys ?_ _ le_rfl
    rintro (_ | n) _ <;> simp [exec,hu]
  clear hu
  induction hr with
  | refl => exact fun _ hf => hf
  | @tail y z hr hm ih =>
    intro f hf
    apply ih f
    have hp := lemmaT_pot h hg hr hm
    have hy : unfinishedAny y = true := by
      by_contra hn
      simp [SC.Phi.step,hn] at hm
    rintro (_|n) hn
    · omega
    rw [exec,if_pos hy]
    exact List.mem_flatMap.mpr ⟨some z,hm,hf n (by omega)⟩

/-- A free block, unlike a sliced wall, is an actual contiguous segment. -/
theorem grouped_segment {a : Replay d t} {ys : List (Item d)} {ws : List (WWord d)}
    {bs : List (Block d)} {b : Block d} (hs : bs ∈ group g a ys ws)
    (hb : b ∈ bs) (hf : D4.kind b.terminal ≠ .wall) :
    ∃ l r, ws.map Item.wd ++ ys = l ++ b.work ++ r := by
  induction ys generalizing ws bs with
  | nil =>
    rw [group] at hs
    split at hs <;> simp_all
  | cons y ys ih =>
    have later (u : Item d) {rs : List (Block d)} (he : rs ∈ group g a ys []) (hm : b ∈ rs) :
        ∃ l r, ws.map Item.wd ++ u :: ys = l ++ b.work ++ r := by
      obtain ⟨l,r,eq⟩ := ih he hm
      change ys = _ at eq
      exact ⟨ws.map Item.wd ++ u :: l,r,by simp [eq,List.append_assoc]⟩
    cases y with
    | ob lo hi att =>
      rw [group] at hs
      obtain ⟨rs,hr,rfl⟩ := List.mem_map.mp hs
      rcases List.mem_append.mp hb with h|h
      · unfold wallBlocks at h
        split at h
        · contradiction
        rcases List.mem_cons.mp h with rfl|h
        · exact (hf rfl).elim
        obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
        exact (hf rfl).elim
      · exact later _ hr h
    | wd v =>
      have close {us : List (Block d)}
          (hu : us ∈ (group g a ys []).map (⟨ws,.wd v⟩ :: ·)) (h : b ∈ us) :
          ∃ l r, ws.map Item.wd ++ .wd v :: ys = l ++ b.work ++ r := by
        obtain ⟨rs,hr,rfl⟩ := List.mem_map.mp hu
        rcases List.mem_cons.mp h with rfl|h
        · exact ⟨[],ys,by simp [Block.work]⟩
        · exact later _ hr h
      rw [group] at hs
      split at hs
      · contradiction
      split at hs
      · rcases List.mem_append.mp hs with h|h
        · exact close h hb
        · simpa only [List.map_append,List.map_singleton,List.append_assoc,
            List.singleton_append] using ih h hb
      · exact close hs hb

theorem from_segment {I : IRec d} {ys xs : List (Item d)}
    (hi : I.FromFinal ys) (hf : I.tkind ≠ .wall) (he : ∃ l r, xs = l ++ ys ++ r) :
    I.FromFinal xs := by
  obtain ⟨l,r,rfl⟩ := he
  obtain ⟨hd,pre,suf,ws,hw,hs,hp,ht⟩ := hi
  rcases ht with ⟨v,hv,hu⟩|⟨_,_,_,_,hk,_⟩
  · exact ⟨hd,l ++ pre,suf ++ r,ws,hw,hs,hp,.inl ⟨v,by simp [hv,List.append_assoc],hu⟩⟩
  · exact (hf hk).elim

/-- Every frame emitted from a split still refers to its input history. -/
private lemma member_product {α β : Type} {f : α → List β}
    {xs : List α} {ys : List β} (h : ys ∈ D4.product (xs.map f)) {y : β} (hy : y ∈ ys) :
    ∃ a ∈ xs, y ∈ f a := by
  induction xs generalizing ys with
  | nil => simp [D4.product] at h; simp [h] at hy
  | cons a xs ih =>
    rw [List.map_cons,D4.product] at h
    obtain ⟨b,hb,hbs⟩ := List.mem_flatMap.mp h
    obtain ⟨bs,hs,rfl⟩ := List.mem_map.mp hbs
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨a,List.mem_cons_self,hb⟩
    · obtain ⟨i,hi,he⟩ := ih hs hy
      exact ⟨i,List.mem_cons_of_mem _ hi,he⟩

theorem split_block {L : Plan d} {p : Par} {x : Instc d} {a : Replay d x.t}
    {c : List (Part d x.t)} {I : Part d x.t}
    (hc : c ∈ split L p x a) (hi : I ∈ c) (hf : I.recd.base.tkind ≠ .wall) :
    unfinishedAny a.work = false ∧ ∃ bs ∈ group L.block.g a a.work [], ∃ b ∈ bs,
      I.hist = restrictTo L.block.g p.R a b ∧ D4.kind b.terminal ≠ .wall := by
  classical
  unfold split at hc
  split at hc
  · contradiction
  refine ⟨by simp_all only [Bool.not_eq_true],?_⟩
  split at hc
  · simp at hc; simp [hc] at hi
  obtain ⟨bs,hbs,hm⟩ := List.mem_flatMap.mp hc
  obtain ⟨w,_,hw⟩ := Finset.mem_biUnion.mp (Finset.mem_toList.mp (List.mem_filter.mp hm).1)
  obtain ⟨fs,hfs,hw⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hw)
  obtain ⟨wired,hwire,he⟩ := List.mem_filterMap.mp hw
  dsimp only at he
  split at he
  · cases he
    obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hi
    obtain ⟨F,hF,hG⟩ := member_product hwire hG
    obtain ⟨r,hr,hF⟩ := member_product hfs hF
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hr
    obtain ⟨qs,_,rfl⟩ := List.mem_map.mp hG
    obtain ⟨s,_,hs⟩ := List.mem_flatMap.mp hF
    obtain ⟨front,_,hF⟩ := List.mem_flatMap.mp hs
    obtain ⟨back,_,rfl⟩ := List.mem_map.mp hF
    have ht : terminal (restrictTo L.block.g p.R a b) = b.terminal := by
      change (b.stretch.map Item.wd ++ [b.terminal]).getLast?.getD _ = _
      simp
    change D4.kind (terminal (restrictTo L.block.g p.R a b)) ≠ .wall at hf
    rw [ht] at hf
    exact ⟨bs,hbs,b,hb,rfl,hf⟩
  · contradiction

theorem split_segment {L : Plan d} {p : Par} {x : Instc d} {a : Replay d x.t}
    {c : List (Part d x.t)} {I : Part d x.t}
    (hc : c ∈ split L p x a) (hi : I ∈ c) (hf : I.recd.base.tkind ≠ .wall) :
    unfinishedAny a.work = false ∧ ∃ l r, a.work = l ++ I.hist.work ++ r := by
  obtain ⟨hu,_,hbs,b,hb,he,hk⟩ := split_block hc hi hf
  rw [he]
  exact ⟨hu,grouped_segment hbs hb hk⟩

end Provenance

section Legal

private lemma mark_in_span {K : PhiConst} (hg : 2 ≤ K.g)
    {I : IRec d} (hi : I.ProvOK K) (hk : I.tkind = .D) :
    I.first ≤ I.tmark ∧ I.tmark ≤ I.last := by
  obtain ⟨xs,ys,hx,hy,_,l,r,ws,_,hs,_,ht⟩ := hi
  rcases ht with ⟨v,he,hv,_,ht,hm⟩ | ⟨_,_,_,_,ht,_⟩
  swap
  · rw [hk] at ht; contradiction
  have ha := final_facts hx hg hy
  have hw : v ∈ SC.Phi.words ys := mem_words (by rw [he]; simp)
  have hp := (ha.pos v hw).2
  have hmark : v.s ≤ I.tmark ∧ I.tmark ≤ v.e := by
    unfold WWord.StPos at hp
    rw [hk] at ht
    cases e : v.st <;> simp [e,kindOf,WSt.cdPiv] at hp ht hm
    rw [hm]
    exact hp
  have hend : I.last = v.e := by unfold IRec.last; rw [← hv]
  rw [hend]
  refine ⟨le_trans ?_ hmark.1,hmark.2⟩
  unfold IRec.first
  rw [hs,← hv]
  cases ws with
  | nil => exact le_rfl
  | cons u us =>
    have hu : u.s ≤ u.e := ha.lohi (.wd u) (by rw [he]; simp)
    have hgap := P3.separated ha.gap ha.lohi
    rw [he] at hgap
    have h : u.e + K.g < v.s := (List.pairwise_append.mp hgap).2.2
      (.wd u) (by simp) (.wd v) List.mem_cons_self
    change u.s ≤ v.s
    omega

private lemma legal_of_prov {K : PhiConst2} {H C : ℕ} {I : IRec2 d}
    (hK : K.toV1.Ok) (hc : K.c1WL + 2 * K.g + 4 ≤ C)
    (hw : WF4 K t I) (hf : I.base.tkind ≠ .wall)
    (hi : I.base.ProvOK K.toV1) (hz : I.base.cost K.toV1 ≤ H) :
    D7.legal t H C (I.key K) := by
  obtain ⟨hk,hG,hL,hd⟩ := length_name K.toV1 hK I.base hi hf
  have hg : 2 ≤ K.g := (show 2 ≤ 6 by decide).trans hK.1
  have ho := hw.2.2.1
  have hu := (suppOK4_iff_of_ne_wall hf).mp hw.2.2.2.2.2.2.2.1
  have ht : I.base.last + K.g - ell0 < t+1 := by
    refine mem_range.mp (hu (mem_union_left _ (mem_union_left _ ?_)))
    change _ ∈ padIv K.g _ _
    exact mem_Icc.mpr ⟨by omega,le_rfl⟩
  have hn : 1 ≤ I.base.padLen K.toV1 ∧
      I.base.padStart + I.base.padLen K.toV1 ≤ t + 1 := by
    change 1 ≤ I.base.last + K.g - ell0 + 1 - (I.base.first - ell0) ∧
      I.base.first - ell0 + (I.base.last + K.g - ell0 + 1 - (I.base.first - ell0)) ≤ t+1
    omega
  have hc' : I.base.padLen K.toV1 ≤ H := by
    unfold IRec.cost at hz
    rw [if_neg hf,IRec.pad,padIv,Nat.card_Icc] at hz
    unfold IRec.padLen IRec.padStart
    omega
  have hd' (he : I.base.tkind = .D) :
      I.base.padStart + I.base.offS K.toV1 = I.base.tmark ∧
      I.base.tmark < t ∧ I.base.offS K.toV1 < I.base.padLen K.toV1 := by
    have hm := mark_in_span hg hi he
    rw [IRec.offS,if_pos he]
    change I.base.padStart + (I.base.tmark - I.base.padStart) = I.base.tmark ∧
      I.base.tmark < t ∧ I.base.tmark - I.base.padStart <
        I.base.last + K.g - ell0 + 1 - I.base.padStart
    unfold IRec.padStart ell0 at *
    omega
  have hoff : I.base.offS K.toV1 < I.base.padLen K.toV1 := by
    by_cases h : I.base.tkind = .D
    · exact (hd' h).2.2
    rw [IRec.offS,if_neg h]
    omega
  refine ⟨?_,hk,hG,le_trans hL (Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _),?_⟩
  · unfold NameKey.schedIv
    rw [dif_pos]
    · rfl
    · exact ⟨by change I.base.padStart < t+1; omega,hn.1,hc',hoff,hn.2⟩
  · have hS (he : I.base.tkind ≠ .D) : I.base.offS K.toV1 + 1 = I.base.padLen K.toV1 := by
      rw [IRec.offS,if_neg he]
      omega
    simp only [IRec2.key,IRec.nk]
    cases he : I.base.tkind with
    | D => exact ⟨(hd' he).1,(hd' he).2.1,hd he⟩
    | O | P | wall => exact hS (by simp [he])

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => plan hd Q ε h

theorem projected_length_price :
    (L₀).block.c1WL + 2 * (L₀).block.g + 4 ≤ (L₀).K.Clen := by
  let y := D0.small hd ε
  let A := D0.span d y + 2 * D0.gap d y + 4
  have ha : A ≤ D0.sitePrice d y :=
    le_trans (Nat.le_mul_of_pos_right A (Nat.succ_pos _)) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  change A ≤ D0.lengthPrice hd ε
  unfold D0.lengthPrice D0.padding
  change A ≤ 2 * (D0.sitePrice d y + _ + 4) + _ + 1
  omega

theorem placement_provenance (hx : OK (L₀).K ε p x) {w : Word d x.t} (hw : x.P.live w)
    {c : List (Part d x.t)} (hc : c ∈ D8.placements L₀ p x w) {I : Part d x.t} (hi : I ∈ c)
    (hf : I.recd.base.tkind ≠ .wall) :
    I.recd.base.ProvOK (L₀).block.toV1 := by
  classical
  obtain ⟨ha,hb⟩ := List.mem_filter.mp hc
  obtain ⟨a,ha,hs⟩ := List.mem_flatMap.mp ha
  have hu : I.recd.base.FromFinal I.hist.work :=
    ((origin_proof hd Q ε h p x hx w hw a ha c hs (of_decide_eq_true hb)).2 I hi).1
  obtain ⟨he,hseg⟩ := split_segment hs hi hf
  have hg : 2 ≤ (L₀).block.g := (show 2 ≤ 6 by decide).trans (le_max_left _ _)
  have hP : ∀ i ∈ insert 0 (insert x.t (permanents x.P w)), i ≤ x.t := by
    simp only [mem_insert]
    rintro i (rfl|rfl|hi)
    · exact Nat.zero_le _
    · exact le_rfl
    · exact perm_bound x w i hi
  have hn : (L₀).block.g + 2 ≤ (L₀).block.c1WL := by
    change (L₀).block.g + 2 ≤ 4 * (d+1) + (L₀).block.g
    omega
  obtain ⟨hm,hr⟩ := layer_reach p x L₀ w (n := rounds L₀ p x (permanents x.P w)) ha
  have hinit := initial_span hm hx.1 (Nat.le_trans (by decide : 1 ≤ 2) hg) hP
    (mem_insert_self ..) (mem_insert_of_mem (mem_insert_self ..)) hn
  exact ⟨_,a.work,hinit,final_of_reach hinit hg hr he,from_segment hu hf hseg⟩

theorem placement_legal (hx : OK (L₀).K ε p x) {w : Word d x.t} (hw : x.P.live w)
    {c : List (Part d x.t)} (hc : c ∈ D8.placements L₀ p x w) {I : Part d x.t} (hi : I ∈ c)
    (hv : WF4 (L₀).block x.t I.recd) (hf : I.recd.base.tkind ≠ .wall)
    (hz : I.recd.base.cost (L₀).block.toV1 ≤ H p x) :
    D7.legal x.t (H p x) (L₀).K.Clen (I.recd.key (D6.Grid L₀ p x)) :=
  legal_of_prov (K := (L₀).block) (P6.grid hd Q ε h p x).2.1.1
    (projected_length_price hd Q ε h) hv hf
    (placement_provenance hd Q ε h p x hx hw hc hi hf) hz

end Legal
end CritFPTAS.CA1V2J.P21
end
