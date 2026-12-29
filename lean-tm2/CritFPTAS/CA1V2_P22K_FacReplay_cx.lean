import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P22K_A1_2_Local
import CritFPTAS.CA1V2_P7_Init
import CritFPTAS.CA1V2_P3_Transport
import CritFPTAS.CA1V2_P21_Source
import CritFPTAS.CA1V2_P21_Extraction
import CritFPTAS.CA1V2_P3_Intervals
import CritFPTAS.CA1V2_P3_Pairs

/-!
# P22. Replay factors of shifted jet twins

Compare successful traces on the genuine local work lists (words.md:110–116).
The frontier may change. Only the free words and the ordered sequence of
obstacles are compared, and the spin tables are transported by pullback.

The source placement supplies a genuine global path via P21 and P7. Its
move windows justify each translation. The anchored window identifies the
departure keys, so a single permutation of times transports both the
slot indicator and the spin evaluation in the same summand. This proves
`facReplay_proof_cx` with no additional hypotheses.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2
open Finset AH AH.N ReadoutAsm CA2 SC.Phi SC.Words SC.Phi.N.lemmaB_inj_aux
open P3 P3.Cut P7.Shuffle
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

namespace ReplayCx
variable {d m t g R k : ℕ}

/-! ## Transport of the initial source (CA1V2_D2.lean:125–283) -/

open D2 D3
variable {z u : D2.Span} {s : Source d t}

structure Room (g t k : ℕ) (z : D2.Span) : Prop where
  order : z.1 ≤ z.2
  bound : z.2 ≤ t
  gap : 2 ≤ g
  interior : k = 0 ∨ (g < z.1 ∧ z.2 + k + g < t)

theorem Room.lt (h : Room g t k z) {i : Fin t} (hi : i.val ≤ z.2) : i.val + k < t := by
  have := h.interior
  omega

theorem reindex_eq {α : Type*} (v : α) (f : Fin t → α) (i j : Fin t)
    (he : j.val = i.val + k) : reindex k v f j = f i := by
  unfold reindex
  rw [dif_pos (by omega)]
  exact congrArg f (Fin.ext (by dsimp; omega))

theorem centered_eq (s : Source d t) {i j : Fin t} (he : j.val = i.val + k) :
    j ∈ (srcShift k s).centered ↔ i ∈ s.centered := by
  simp only [srcShift,source,mem_filter,mem_univ,true_and,reindex_eq _ _ i j he,
    decide_eq_true_eq]

theorem row_eq (s : Source d t) {i j : Fin t} (he : j.val = i.val + k) :
    D2.row (srcShift k s) j = D2.row s i := by
  rw [srcShift,row_source,reindex_eq _ _ i j he]

theorem arm_eq (s : Source d t) {i j : Fin t} (he : j.val = i.val + k) :
    (srcShift k s).transition j = (s.transition i).map (codeShift k) :=
  reindex_eq _ (fun a => (s.transition a).map (codeShift k)) i j he

theorem ends_eq (s : Source d t) {i j : Fin t} (he : j.val = i.val + k) :
    ends (srcShift k s) j = ends s i := by
  unfold ends srcShift
  simp only [source,read_ends,reindex_eq _ _ i j he]
  rfl

theorem requested_eq (hs : s ∈ sources d t) :
    s.need = requested s.initial s.transition (ends s) (D2.row s) := by
  obtain ⟨p,f,e,v,c,rfl,_⟩ := source_mem hs
  have ht : ends (source p f e v c) = e := funext fun i => read_ends _ (v i)
  rw [ht,show row (source p f e v c) = v from funext (row_source p f e v c)]
  rfl

theorem requested_shift (k : ℕ) (s : Source d t) :
    (srcShift k s).need = requested s.initial (srcShift k s).transition
      (ends (srcShift k s)) (row (srcShift k s)) := by
  have ht (p : Bool) (f : Transitions t) (e : Fin t → Ends) (v : Sides d t) (c) :
      ends (source p f e v c) = e := funext fun i => read_ends _ (v i)
  simp only [srcShift,ht,show ∀ p f e v c, row (source (d := d) (t := t) p f e v c) = v
    from fun p f e v c => funext (row_source p f e v c)]
  rfl

theorem unused_low (s : Source d t) (j : Fin t) (hj : j.val < k) :
    ¬ Used (srcShift k s) j := by
  rw [Used,srcShift,row_source]
  simp [source,reindex,not_le.mpr hj,D2.labels,selected]

theorem owner_image (h : Room g t k z) (hs : s ∈ sources d t)
    (hl : ∀ a ∈ support R s, a ∈ Icc z.1 z.2)
    (F : Source d t → Fin t → Finset ℕ)
    (hempty : ∀ s i, ¬ Used s i → F s i = ∅)
    (he : ∀ i j : Fin t, j.val = i.val + k →
      F (srcShift k s) j = (F s i).image (· + k)) :
    (univ.biUnion (F (srcShift k s))) = (univ.biUnion (F s)).image (· + k) := by
  ext n
  rw [biUnion_image]
  simp only [mem_biUnion,mem_univ,true_and]
  constructor
  · rintro ⟨j,hj⟩
    by_cases hj' : j.val < k
    · rw [hempty _ _ (unused_low s j hj')] at hj
      contradiction
    · let i : Fin t := ⟨j.val-k,by omega⟩
      exact ⟨i,he i j (by dsimp [i]; omega) ▸ hj⟩
  · rintro ⟨i,hi⟩
    have hu : Used s i := by
      by_contra hn
      rw [hempty _ _ hn,image_empty] at hi
      contradiction
    have hi' := h.lt (i := i) (mem_Icc.mp (hl _ (used_mem hs i hu))).2
    exact ⟨⟨_,hi'⟩,(he i ⟨_,hi'⟩ rfl).symm ▸ hi⟩

theorem pin_image (h : Room g t k z) (hl : ∀ a ∈ support R s, a ∈ Icc z.1 z.2) :
    D2.optional s.initial 0 = (D2.optional s.initial 0).image (· + k) := by
  rcases h.interior with rfl|hi
  · simp
  have hn : s.initial ≠ true := by
    intro hp
    have h0 : 0 ∈ support R s :=
      mem_union_left _ (mem_union_left _ (mem_union_left _ (by simp [D2.optional,hp])))
    have := mem_Icc.mp (hl _ h0)
    omega
  simp [D2.optional,hn]

theorem need_image (h : Room g t k z) (hs : s ∈ sources d t)
    (hl : ∀ a ∈ support R s, a ∈ Icc z.1 z.2) :
    (srcShift k s).need = s.need.image (· + k) := by
  rw [requested_shift,requested_eq hs,requested,requested,image_union,image_union,← pin_image h hl]
  congr 1
  · congr 1
    refine owner_image h hs hl (fun s i => armNeed i.val (ends s i) (s.transition i)) ?_ ?_
    · intro a i hu
      rw [show a.transition i = none from by by_contra hn; exact hu (.inl hn)]
      rfl
    · intro i j he
      rw [arm_eq _ he,ends_eq _ he,he]
      rcases s.transition i with _|(_|_|r)
      · simp [armNeed]
      · simp [armNeed,codeShift,Nat.add_right_comm]
      · simp [armNeed,codeShift,D2.optional]; split <;> simp [Nat.add_right_comm]
      · have hI : Ioc (r+k) (i.val+k) = (Ioc r i.val).image (· + k) := by
          ext n
          simp only [mem_Ioc,mem_image]
          exact ⟨fun hn => ⟨n-k,by omega,by omega⟩, by rintro ⟨a,ha,rfl⟩; omega⟩
        simp only [Option.map_some,codeShift,armNeed,hI,image_union,D2.optional]
        split_ifs <;> simp [Nat.add_right_comm]
  · refine owner_image h hs hl (fun s i => sideNeed i.val (row s i)) ?_ ?_
    · intro a i hu
      unfold sideNeed
      split
      · rename_i hv
        obtain ⟨j,hj⟩ := hv
        exact (hu (.inr ⟨j,mem_filter.mpr ⟨mem_univ _,by simp [selected,hj]⟩⟩)).elim
      · rfl
    · intro i j he
      rw [row_eq _ he,he,sideNeed,sideNeed]
      split <;> simp

theorem raw_image (h : Room g t k z) (hs : s ∈ sources d t)
    (hl : ∀ a ∈ support R s, a ∈ Icc z.1 z.2) :
    raw R (srcShift k s) = (raw R s).image (· + k) := by
  rw [raw,raw,need_image h hs hl,image_biUnion,biUnion_image]
  apply biUnion_congr rfl
  intro i _
  ext n
  simp only [mem_Ico,mem_image]
  exact ⟨fun hn => ⟨n-k,by omega,by omega⟩, by rintro ⟨a,ha,rfl⟩; omega⟩

theorem bit_shift (h : Room g t k z) (hl : ∀ a ∈ support R s, a ∈ Icc z.1 z.2)
    (q : ℕ) (hq : q ∈ raw R s) : q + k - R = q - R + k := by
  have hq' : q - R ∈ support R s :=
    mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hq)))
  have := mem_Icc.mp (hl _ hq')
  have := h.interior
  omega

theorem support_image (h : Room g t k z) (hs : s ∈ sources d t)
    (hl : ∀ a ∈ support R s, a ∈ Icc z.1 z.2) :
    support R (srcShift k s) = (support R s).image (· + k) := by
  have hb : ((raw R (srcShift k s)).image (· - R)) =
      ((raw R s).image (· - R)).image (· + k) := by
    rw [raw_image h hs hl,image_image,image_image]
    exact image_congr (bit_shift h hl)
  rw [support,support,image_union,image_union,image_union,hb,← pin_image h hl]
  congr 1
  · congr 1
    refine owner_image h hs hl (fun s i => armSites i.val (s.transition i)) ?_ ?_
    · intro a i hu
      rw [show a.transition i = none from by by_contra hn; exact hu (.inl hn)]
      rfl
    · intro i j he
      rw [arm_eq _ he,he]
      rcases s.transition i with _|(_|_|r)
      · simp [armSites]
      · simp [armSites,codeShift]
      · simp [armSites,codeShift]
      · simp only [Option.map_some,codeShift,armSites]
        ext n
        simp only [mem_Icc,mem_image]
        exact ⟨fun hn => ⟨n-k,by omega,by omega⟩, by rintro ⟨a,ha,rfl⟩; omega⟩
  · refine owner_image h hs hl
      (fun s i => if (D2.labels (row s i)).Nonempty then {i.val} else ∅) ?_ ?_
    · intro a i hu
      exact if_neg (fun h => hu (.inr h))
    · intro i j he
      rw [row_eq _ he,he]
      split <;> simp

/-- A cyclic shift, used only at times where the addition does not wrap. -/
theorem rotation (t k : ℕ) :
    ∃ e : Equiv.Perm (Fin t), ∀ i : Fin t, i.val + k < t → (e i).val = i.val + k := by
  by_cases hk : k < t
  · let : NeZero t := ⟨by omega⟩
    refine ⟨Equiv.addRight ⟨k,hk⟩, fun i hi => ?_⟩
    change (i + (⟨k,hk⟩ : Fin t)).val = _
    exact (Fin.val_add ..).trans (Nat.mod_eq_of_lt hi)
  · exact ⟨Equiv.refl _,fun _ hi => by omega⟩

variable {e : Equiv.Perm (Fin t)}
def Rot (k : ℕ) (e : Equiv.Perm (Fin t)) : Prop :=
  ∀ i : Fin t, i.val + k < t → (e i).val = i.val + k

theorem interval (h : Room g t k z) (he : Rot k e) (hu : u.2 ≤ z.2) (i : Fin t) :
    (e i).val ∈ Icc (u.1+k) (u.2+k) ↔ i.val ∈ Icc u.1 u.2 := by
  simp only [mem_Icc]
  constructor
  · intro hi
    let j : Fin t := ⟨(e i).val-k,by omega⟩
    have hj : j.val = (e i).val-k := rfl
    have hij : j = i := e.injective (Fin.ext ((he j (by omega)).trans (by omega)))
    have := congrArg Fin.val hij
    omega
  · intro hi
    rw [he i (h.lt (hi.2.trans hu))]
    omega

theorem degree_eq (h : Room g t k z) (he : Rot k e) (hs : s ∈ sources d t)
    (hl : ∀ a ∈ support R s, a ∈ Icc z.1 z.2) (hu : u.2 ≤ z.2) :
    degreeAt R (srcShift k s) (spanShift k u) = degreeAt R s u := by
  have ax (c : Bool) :
      (∑ j : Fin t with j.val ∈ Icc (u.1+k) (u.2+k),
        (axisLabels (row (srcShift k s) j) c).card) =
      ∑ i : Fin t with i.val ∈ Icc u.1 u.2, (axisLabels (row s i) c).card := by
    symm
    refine sum_equiv e (by simp only [mem_filter,interval h he hu,mem_univ,implies_true]) fun i hi => ?_
    rw [row_eq _ (he i (h.lt ((mem_Icc.mp (mem_filter.mp hi).2).2.trans hu)))]
  have inj : Function.Injective (fun q : ℕ => q+k) := fun _ _ => Nat.add_right_cancel
  simp only [degreeAt,spanShift,raw_image h hs hl,filter_image,card_image_of_injective _ inj]
  have hq : ((raw R s).filter fun q => q+k-R ∈ Icc (u.1+k) (u.2+k)) =
      (raw R s).filter fun q => q-R ∈ Icc u.1 u.2 := by
    exact filter_congr fun q hmem => by simp [bit_shift h hl q hmem]
  rw [hq]
  exact congrArg₂ Prod.mk rfl (congrArg₂ Prod.mk (ax false) (ax true))

theorem free_eq (h : Room g t k z) (he : Rot k e) (hs : s ∈ sources d t)
    (hl : ∀ a ∈ support R s, a ∈ Icc z.1 z.2) (hu : u.2 ≤ z.2) :
    freeWord R (srcShift k s) (spanShift k u) = shW k (freeWord R s u) := by
  have ht : lastState (srcShift k s) (u.2+k) = shSt k (lastState s u.2) := by
    by_cases hb : u.2 < t
    · have hbk : u.2+k < t := h.lt (i := ⟨_,hb⟩) hu
      have hr := row_eq s (i := ⟨_,hb⟩) (j := ⟨_,hbk⟩) (k := k) rfl
      simp only [lastState,dif_pos hbk,dif_pos hb,hr]
      split <;> rfl
    · rw [lastState,lastState,dif_neg hb,dif_neg (by omega)]
      rfl
  have hc : (∃ j ∈ (srcShift k s).centered, j.val ∈ Icc (u.1+k) (u.2+k)) ↔
      ∃ i ∈ s.centered, i.val ∈ Icc u.1 u.2 := by
    rw [e.surjective.exists]
    apply exists_congr
    intro i
    rw [interval h he hu]
    by_cases hi : i.val ∈ Icc u.1 u.2
    · rw [centered_eq s (he i (h.lt ((mem_Icc.mp hi).2.trans hu)))]
    · simp [hi]
  simp only [freeWord,degree_eq h he hs hl hu]
  simp only [spanShift,ht,hc,shW,shR,List.map_nil,
    show u.2+k+1-(u.1+k) = u.2+1-u.1 by omega]

theorem spans_inside {U : Finset ℕ} (h : Room g t k z)
    (hl : ∀ a ∈ U, a ∈ Icc z.1 z.2) :
    spans g t (U.image (· + k)) = (spans g t U).map (spanShift k) := by
  induction k with
  | zero =>
    have h0 : spanShift 0 = id := rfl
    simp [h0]
  | succ k ih =>
    obtain ⟨h1,h2⟩ := h.interior.resolve_left (by omega)
    let C : P3.Cut := ⟨z.1+k,z.2+k⟩
    have hc : C.proper g t := by
      have := h.order
      simp only [proper,C]
      omega
    let M := Motion.up hc h.gap
    have hm (i) (hi : i ∈ U) : M.pos (i+k) = i+(k+1) := by
      obtain ⟨ha,hb⟩ := mem_Icc.mp (hl _ hi)
      exact M.inside _ (by change z.1+k+0 ≤ _; omega) (by change _ ≤ z.2+k+0; omega)
    have hs : ∀ i ∈ U.image (· + k), C.site g 0 i := by
      intro i hi
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
      have := mem_Icc.mp (hl _ ha)
      exact Or.inr (Or.inr (by dsimp [C]; omega))
    have him : U.image (· + (k+1)) = (U.image (· + k)).image M.pos := by
      rw [image_image]
      exact image_congr fun i hi => (hm i hi).symm
    rw [him,M.spans_image hs,ih ⟨h.order,h.bound,h.gap,.inr ⟨h1,by omega⟩⟩,List.map_map]
    refine List.map_congr_left fun v hv => ?_
    have hu : ∀ a ∈ U, a ≤ t := fun _ ha => (mem_Icc.mp (hl _ ha)).2.trans h.bound
    obtain ⟨ha,hb⟩ := (mem_spans.mp hv).ends hu
    exact Prod.ext (hm _ ha) (hm _ hb)

def faces (xs : List (Item d)) := xs.map face

theorem inner_faces {U P : Finset ℕ} (h : Room g t k z) (he : Rot k e)
    (hs : s ∈ sources d t) (hl : ∀ a ∈ support R s, a ∈ Icc z.1 z.2)
    (hU : ∀ i ∈ U, i ∈ Icc z.1 z.2) :
    faces ((spans g t (U.image (· + k))).map
        (item R (srcShift k s) (insert 0 (insert t (P.image (· + k)))))) =
      (faces ((spans g t U).map (item R s (insert 0 (insert t P))))).map
        (Option.map (shW k)) := by
  rw [spans_inside h hU]
  simp only [faces,List.map_map,Function.comp_def]
  refine List.map_congr_left fun v hv => ?_
  have ht : ∀ i ∈ U, i ≤ t := fun i hi => (mem_Icc.mp (hU i hi)).2.trans h.bound
  obtain ⟨ha,hb⟩ := (mem_spans.mp hv).ends ht
  have ha' := mem_Icc.mp (hU _ ha)
  have hb' := mem_Icc.mp (hU _ hb)
  have hd : Disjoint (insert 0 (insert t (P.image (· + k))))
      (Icc (v.1+k) (v.2+k)) ↔ Disjoint (insert 0 (insert t P)) (Icc v.1 v.2) := by
    rcases h.interior with rfl|hi
    · simp
    simp only [disjoint_left,mem_insert,mem_image,mem_Icc]
    constructor
    · intro hh i hi' hi''
      exact hh (a := i+k) (Or.inr (Or.inr ⟨i,hi'.resolve_left (by omega) |>.resolve_left (by omega),rfl⟩)) (by omega)
    · rintro hh i (hi'|hi'|⟨j,hj,rfl⟩) hi''
      · omega
      · omega
      · exact hh (Or.inr (Or.inr hj)) (by omega)
  have hf := free_eq h he hs hl (u := v) hb'.2
  simp only [item,hf,show (spanShift k v).1 = v.1+k from rfl,
    show (spanShift k v).2 = v.2+k from rfl,hd]
  split <;> rfl

theorem endpoints (s : Source d t) (R : ℕ) (U P : Finset ℕ)
    (hg : 1 ≤ g) (ha : g < z.1) (hb : z.2 + g < t) (ho : z.1 ≤ z.2)
    (hl : ∀ i ∈ U, i ∈ Icc z.1 z.2) :
    faces ((spans g t (insert 0 (insert t U))).map (item R s (insert 0 (insert t P)))) =
      none :: (faces ((spans g t U).map (item R s (insert 0 (insert t P)))) ++ [none]) := by
  have he : insert 0 (insert t U) = ({0} : Finset ℕ) ∪ (U ∪ {t}) := by
    ext; simp; tauto
  have hspan := P21.SourceCut.spans_union (U := {0}) (V := U ∪ {t}) (t := t) hg
    (a := 0) (b := z.1) (by omega) (by simp) (by
      intro i hi
      rcases mem_union.mp hi with hi|hi
      · have := mem_Icc.mp (hl _ hi)
        omega
      · rw [mem_singleton.mp hi]
        omega)
  rw [he,hspan,P21.SourceCut.spans_union hg hb (by
      intro i hi
      have := mem_Icc.mp (hl _ hi)
      omega) (by simp),P21.SourceCut.spans_one _ (Nat.zero_le t),
      P21.SourceCut.spans_one _ (le_refl t)]
  simp [faces,item,face,jw]

theorem work_eq (h : Room g t k z) (he : Rot k e) (hs : s ∈ sources d t)
    (hl : ∀ a ∈ support R s, a ∈ Icc z.1 z.2)
    {P : Finset ℕ} (hp : ∀ i ∈ P, i ∈ Icc z.1 z.2) :
    faces (beginReplay g R (P.image (· + k)) (srcShift k s)).work =
      (faces (beginReplay g R P s).work).map (Option.map (shW k)) := by
  let U := support R s ∪ P
  have hU : ∀ i ∈ U, i ∈ Icc z.1 z.2 := fun i hi => (mem_union.mp hi).elim (hl i) (hp i)
  have hV : ∀ i ∈ U.image (· + k), i ∈ Icc (z.1+k) (z.2+k) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_Icc.mpr (by have := mem_Icc.mp (hU _ hj); omega)
  have aux (A B : Finset ℕ) : A ∪ insert 0 (insert t B) = insert 0 (insert t (A ∪ B)) := by
    ext; simp
  simp only [beginReplay,support_image h hs hl,aux,← image_union]
  change faces ((spans g t (insert 0 (insert t (U.image (· + k))))).map _) =
    (faces ((spans g t (insert 0 (insert t U))).map _)).map _
  rcases h.interior with h0|⟨ha,hb⟩
  · subst k
    have heq : srcShift 0 s = s := by
      obtain ⟨pin,f,v,r,C,rfl,_⟩ := source_mem hs
      have hc : codeShift 0 = id := by funext i; rcases i with _|_|i <;> rfl
      have hr {α : Type} (a : α) (f : Fin t → α) : reindex 0 a f = f :=
        funext fun i => reindex_eq _ _ i i rfl
      have hend : ends (source pin f v r C) = v := funext fun i => read_ends _ (r i)
      have hrow : row (source pin f v r C) = r := funext (row_source pin f v r C)
      simp only [srcShift,hr,hc,hend,hrow,Option.map_id_fun]
      have hcen : (univ.filter fun i => decide (i ∈ C) = true) = C := by ext; simp
      rw [show (source pin f v r C).centered = C from rfl,hcen]
      rfl
    simp [heq,show shW (d := d) 0 = id from funext shW_zero]
  · have hg : 1 ≤ g := by have := h.gap; omega
    have ho := h.order
    rw [endpoints _ _ _ _ hg ha (by omega) ho hU,
      endpoints _ _ _ _ hg (z := (z.1+k,z.2+k)) (by dsimp; omega) hb (by dsimp; omega) hV,
      inner_faces h he hs hl hU,List.map_cons,List.map_append]
    rfl

/-! ## Transport of the initial tables -/

open SC.Phi.N AH.N.RD8S
variable {η θ : D3.Draw d m t} (Q : Quadrature d m)

def DrawEq (k : ℕ) (z : D2.Span) (η θ : D3.Draw d m t) : Prop :=
  ∀ i j : Fin t, i.val ∈ Icc z.1 z.2 → j.val = i.val+k → θ j = η i

theorem table_eq (h : Room g t k z) (he : Rot k e) (hd : DrawEq k z η θ)
    (hu : D4.enclosed z u = true) (s : Source d t) (xs : List (Side d))
    (ys : List (ℕ × FM)) (σ : Spins d) :
    initialTable Q (srcShift k s) θ (spanShift k u) (xs.map (shS k)) (ys.map (shF k)) σ =
      initialTable Q s η u xs ys (pull k σ) := by
  have hz := of_decide_eq_true hu
  have prod_eq (f f' : Fin t → ℝ)
      (hh : ∀ i j : Fin t, i.val ∈ Icc z.1 z.2 → j.val = i.val+k → f' j = f i) :
      (∏ i : Fin t with i.val ∈ Icc (u.1+k) (u.2+k), f' i) =
        ∏ i : Fin t with i.val ∈ Icc u.1 u.2, f i := by
    rw [prod_filter,prod_filter,← Equiv.prod_comp e]
    refine prod_congr rfl fun i _ => ?_
    simp only [interval h he hz.2]
    split
    · rename_i hi
      have hi' := mem_Icc.mp hi
      exact hh _ _ (mem_Icc.mpr (by omega)) (he _ (h.lt (hi'.2.trans hz.2)))
    · rfl
  have hi : (if u.1+k = 0 then initialVal d (σ.a 0) (srcShift k s).initial else 1) =
      if u.1 = 0 then initialVal d ((pull k σ).a 0) s.initial else 1 := by
    rcases h.interior with rfl|hh
    · rfl
    · rw [if_neg (by omega),if_neg (by omega)]
  simp only [initialTable,spanShift]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) hi (prod_eq _ _ ?_)) (prod_eq _ _ ?_)
  · intro i j hi' hj
    have hf : Function.Injective (shF k) := by rintro ⟨_,_⟩ ⟨_,_⟩; simp [shF]
    have hm : (j.val, FM.F) ∈ ys.map (shF k) ↔ (i.val, FM.F) ∈ ys := by
      rw [hj]
      exact List.mem_map_of_injective (a := (i.val, FM.F)) (l := ys) hf
    have ht : j.val+1 < t ↔ i.val+1 < t := by
      have := h.interior
      have := h.gap
      have := mem_Icc.mp hi'
      omega
    have hv (v : ℕ) : armVal d σ.a j.val (codeShift k v) = armVal d (pull k σ).a i.val v := by
      rcases v with _|_|v
      · rfl
      · rfl
      · simp [codeShift,armVal,hj,pull,Nat.add_sub_add_right]
    simp only [armWeight,arm_eq s hj,hm]
    cases s.transition i <;> simp only [Option.map_none,Option.map_some,transitionVal,ht,hv]
    all_goals simp only [hj,pull,show i.val+k+1 = i.val+1+k by omega]
  · intro i j hi' hj
    have hf : Function.Injective (shS (d := d) k) := by rintro ⟨_,_⟩ ⟨_,_⟩; simp [shS]
    have hm (a : Fin (d-1)) :
        (⟨j.val,a⟩ : Side d) ∈ xs.map (shS k) ↔ (⟨i.val,a⟩ : Side d) ∈ xs := by
      rw [hj]
      exact List.mem_map_of_injective (a := ⟨i.val,a⟩) (l := xs) hf
    simp only [rowWeight,row_eq s hj,centered_eq s hj,hd i j hi' hj,hm]
    simp only [hj,pull]

structure Sync (k : ℕ) (z : D2.Span) (l l' : Layer d) : Prop where
  work : faces l'.work = (faces l.work).map (Option.map (shW k))
  free : ∀ v : WWord d, D4.enclosed z (v.s,v.e) = true →
    ∀ σ, l'.free (shW k v) σ = l.free v (pull k σ)
  frozen : ∀ σ, (l'.frozen.map fun a => a.2 σ).prod =
    (l.frozen.map fun a => a.2 (pull k σ)).prod

def start (g R : ℕ) (η : D3.Draw d m t) (a : CA2.Replay d t) :=
  D3.initial Q η {beginReplay g R (D4.blockers a) a.src with fixed := a.fixed}

theorem start_sync {a b : CA2.Replay d t} (h : Room g t k z) (he : Rot k e)
    (hd : DrawEq k z η θ) (hs : a.src ∈ sources d t)
    (hl : ∀ i ∈ support R a.src, i ∈ Icc z.1 z.2)
    (hp : ∀ i ∈ D4.blockers a, i ∈ Icc z.1 z.2)
    (hf : ∀ v ∈ a.fixed, D4.enclosed z v = true)
    (hs' : b.src = srcShift k a.src) (hp' : D4.blockers b = (D4.blockers a).image (· + k))
    (hf' : b.fixed = a.fixed.map (spanShift k)) :
    Sync k z (start Q g R η a) (start Q g R θ b) := by
  constructor
  · simp only [start,D3.initial,hs',hp']
    exact work_eq h he hs hl hp
  · intro v hv σ
    simp only [start,D3.initial,hs',shW_st,keptS,keptF]
    exact table_eq Q h he hd hv _ _ _ _
  · intro σ
    simp only [start,D3.initial,hs',hf',List.map_map,Function.comp_def]
    apply congrArg List.prod
    exact List.map_congr_left fun v hv => table_eq Q h he hd (hf v hv) _ [] [] _

end ReplayCx

namespace ReplayCx
variable {d m t g R k : ℕ}

open D2 D3 SC.Phi.N
variable {z : D2.Span} {η θ : D3.Draw d m t}

/-! ## Synchronising the two decoders -/

open private P3.Cut.focus_of from CritFPTAS.CA1V2_P3_Cuts
open P3.Coordinates
variable {xs ys : List (Item d)} {q q' r : Move d} {st st' : CA2.Step}
  {B : D4.Block d} {l l' : Layer d}

theorem decode (h : D4.localMove g xs st = some q) :
    ∃ left right, focus xs = some (q.pre,left,q.word,right,q.post) ∧
      face q.left = face left ∧ face q.right = face right ∧
      q.events.flatMap D3.eventTape = D4.events st ∧
      nw g q.left q.word q.right q.events = some q.result := by
  unfold D4.localMove at h
  cases hf : focus xs with
  | none => simp [hf] at h
  | some c =>
    obtain ⟨pre,left,w,right,post⟩ := c
    rw [hf] at h
    simp only [Option.bind_eq_bind,Option.bind_some] at h
    obtain ⟨b,hb,he⟩ := Option.bind_eq_some_iff.mp h
    cases (Option.some.inj he)
    have ht₀ := List.find?_some hb
    have ht := (of_decide_eq_true ht₀).2.1
    obtain ⟨hf',_,hn⟩ := move_focus (l := ⟨_,fun _ _ => 0,[]⟩) (List.mem_of_find?_eq_some hb)
    have hw := (focus_spec hf').1
    have hl := congrArg List.length hw
    simp only [List.length_append,List.length_cons,List.length_nil] at hl
    rw [List.length_eq_zero_iff.mp (show b.pre.length = 0 by omega),List.nil_append] at hw
    obtain ⟨hl,hw⟩ := List.cons.inj hw
    obtain ⟨hv,hw⟩ := List.cons.inj hw
    obtain ⟨hr,_⟩ := List.cons.inj hw
    cases Item.wd.inj hv
    exact ⟨left,right,rfl,(congrArg face hl.symm).trans (neighbour_face ..),
      (congrArg face hr.symm).trans (neighbour_face ..),ht,hn⟩

theorem unf_of_face {i j : Item d} (he : face j = (face i).map (shW k)) :
    j.isUnf = i.isUnf := by
  cases i with
  | ob => cases j <;> first | rfl | cases he
  | wd w =>
    rw [face_eq.mp (show face j = some (shW k w) from he)]
    exact shSt_unf ..

theorem paired (hd : 2 ≤ d) (h : faces ys = (faces xs).map (Option.map (shW k)))
    (he : D4.events st' = D4.events st)
    (hq : D4.localMove g xs st = some q) (hq' : D4.localMove g ys st' = some q') :
    q'.word = shW k q.word ∧ q'.events = q.events ∧
      face q'.left = (face q.left).map (shW k) ∧ face q'.right = (face q.right).map (shW k) ∧
      faces q'.pre = (faces q.pre).map (Option.map (shW k)) ∧
      faces q'.post = (faces q.post).map (Option.map (shW k)) ∧
      nw g q'.left q'.word q'.right q'.events = some q'.result := by
  obtain ⟨a,b,hf,ha,hb,ht,_⟩ := decode hq
  obtain ⟨a',b',hf',ha',hb',ht',hn⟩ := decode hq'
  obtain ⟨hw,hu,hr⟩ := focus_spec hf
  rw [hw] at h
  simp only [faces,List.map_append,List.map_cons] at h
  obtain ⟨pre,suf,hw',hp,hs⟩ := List.map_eq_append_iff.mp h
  rcases suf with _|⟨A,_|⟨V,_|⟨B,post⟩⟩⟩
  · simp at hs
  · simp at hs
  · simp at hs
  simp only [List.map_cons,List.cons.injEq] at hs
  obtain ⟨hA,hV,hB,hs⟩ := hs
  have hv : V = .wd (shW k q.word) := face_eq.mp hV
  subst V
  have ht'' : ∀ i ∈ B :: post, i.isUnf = false := by
    intro i hi
    have hh : face i ∈ ((b :: q.post).map face).map (Option.map (shW k)) := by
      rw [List.map_cons,List.map_cons,← hs,← hB]
      exact List.mem_map_of_mem (f := face) hi
    obtain ⟨_,hj₀,hh⟩ := List.mem_map.mp hh
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hj₀
    exact (unf_of_face hh.symm).trans (hr _ hj)
  rw [hw',P3.Cut.focus_of (by simpa using hu) ht''] at hf'
  simp only [Option.some.injEq,Prod.mk.injEq] at hf'
  obtain ⟨rfl,rfl,hv',rfl,rfl⟩ := hf'
  exact ⟨hv'.symm,P7.events_injective hd (ht'.trans (he.trans ht.symm)),
    by rw [ha',ha,hA],by rw [hb',hb,hB],hp,hs,hn⟩

theorem face_of_iff {i j : Item d} (h : ∀ v, i = .wd v ↔ j = .wd v) :
    face i = face j := by
  cases i with
  | wd v => exact (face_eq.mpr ((h _).mp rfl)).symm
  | ob =>
    cases j with
    | ob => rfl
    | wd v => cases (h _).mpr rfl

theorem out_face {a b a' b' y y' : Item d} {w : WWord d} {E : List (Ev d)}
    (h : nw g a w b E = some y) (h' : nw g a' w b' E = some y')
    (ha : jLE E = true → face a = face a') (hb : jRE E = true → face b = face b') :
    face y = face y' := by
  have obs {i i' : Item d} {j : Bool} (hi : j = true → face i = face i') :
      (j && isOb i) = (j && isOb i') := by
    cases j
    · rfl
    · cases i <;> cases i' <;> first | rfl | cases hi rfl
  have ho := (nw_key h).1.1
  have ho' := (nw_key h').1.1
  by_cases hy : isOb y = true
  · have hy' : isOb y' = true := by rw [ho',← obs ha,← obs hb,← ho,hy]
    cases y <;> cases y' <;> first | rfl | solve | cases hy | cases hy'
  · have aux {i j : Item d} (hi : face i = face j) (hn : isOb i ≠ true) : i = j := by
      cases i with
      | ob => exact False.elim (hn rfl)
      | wd => exact (face_eq.mp hi.symm).symm
    apply congrArg face
    apply nw_ind h h'
    · intro hj
      exact aux (ha hj) fun hh => hy (by simp [ho,hj,hh])
    · intro hj
      exact aux (hb hj) fun hh => hy (by simp [ho,hj,hh])

theorem shW_injective (k : ℕ) : Function.Injective (shW (d := d) k) := by
  have hS : Function.Injective (shS (d := d) k) := by
    rintro ⟨_,_⟩ ⟨_,_⟩
    simp [shS]
  have hst : Function.Injective (shSt (d := d) k) := by
    intro a b
    cases a <;> cases b <;> simp [shSt,hS.eq_iff]
  have hspan : Function.Injective (spanShift k) := by
    rintro ⟨_,_⟩ ⟨_,_⟩
    simp [spanShift]
  have hmap : Function.Injective (List.map (fun u : D2.Span => (u.1+k,u.2+k))) :=
    List.map_injective_iff.mpr hspan
  have hr : Function.Injective (shR (d := d) k) := by
    intro a b
    cases a; cases b
    simp only [shR,SC.Phi.Rec.mk.injEq,Nat.add_right_cancel_iff,hmap.eq_iff]
    exact id
  rintro ⟨_,_,_⟩ ⟨_,_,_⟩
  simp [shW,hr.eq_iff,hst.eq_iff]

theorem Sync.neighbor (h : Sync k z l l') {a b c : Item d} {j : Bool}
    (hb : face c = (face b).map (shW k))
    (ha : j = true → (∀ v, a = .wd v ↔ b = .wd v) ∧
      ∀ v, a = .wd v → D4.enclosed z (v.s,v.e) = true) :
    l'.neighbor j c = transport k (l.neighbor j b) := by
  cases j with
  | false => rfl
  | true =>
    cases b with
    | ob => cases c <;> first | rfl | cases hb
    | wd v =>
      have hv := (ha rfl).2 v (((ha rfl).1 v).mpr rfl)
      rw [face_eq.mp (show face c = some (shW k v) from hb)]
      simp only [Layer.neighbor,shW_st,funext (h.free v hv),trans_expose]

theorem Sync.update (h : Sync k z l l')
    (hw : faces q'.work = (faces q.work).map (Option.map (shW k)))
    (hp : l'.product q' = transport k (l.product q))
    (hy : face q'.result = (face q.result).map (shW k)) :
    Sync k z (l.applyMove q) (l'.applyMove q') := by
  have H (l : Layer d) (q : Move d) : (l.applyMove q).work = q.work := by
    unfold Layer.applyMove
    cases q.result <;> rfl
  constructor
  · rwa [H,H]
  · intro v hv σ
    unfold Layer.applyMove
    rw [hp]
    cases hq : q.result with
    | ob =>
      rw [hq] at hy
      cases hq' : q'.result <;> rw [hq'] at hy
      · exact h.free v hv σ
      · cases hy
    | wd u =>
      rw [hq] at hy
      rw [face_eq.mp (show face q'.result = some (shW k u) from hy)]
      by_cases he : v = u
      · subst v
        simp only [Function.update_self,shW_st,sh_multiplier]
      · simp only [Function.update_of_ne he,Function.update_of_ne ((shW_injective k).ne he)]
        exact h.free v hv σ
  · intro σ
    unfold Layer.applyMove
    rw [hp]
    cases hq : q.result <;> cases hq' : q'.result <;> rw [hq,hq'] at hy <;> try cases hy
    · simp only [List.map_cons,List.prod_cons,sh_eval,h.frozen]
    · exact h.frozen σ

theorem Sync.step (hd : 2 ≤ d) (h : Sync k B.span l l')
    (he : StepShift k st st') (hq : D4.localMove g l.work st = some q)
    (hq' : D4.localMove g l'.work st' = some q')
    (hc : Corresponds B r q) (hw : Window g r.left r.word r.right)
    (hn : nw g r.left r.word r.right r.events = some r.result) :
    Sync k B.span (l.applyMove q) (l'.applyMove q') := by
  obtain ⟨hv,ht,ha,hb,hp,hs,hn'⟩ := paired hd h.work he.events hq hq'
  have hg := hw.g2
  have h1 : 1 ≤ r.word.s := by have := hw.left; omega
  have h2 : 1 ≤ r.right.lo := by have := hw.right; omega
  have hy : face q'.result = (face q.result).map (shW k) := by
    have hy := nw_sh k g r.left r.word r.right r.events (by omega) h1 hw.pos h2
    rw [hn,Option.map_some] at hy
    rw [hv,ht,hc.issuer,hc.same] at hn'
    have sh (v : Item d) : face (shI k v) = (face v).map (shW k) := by cases v <;> rfl
    rw [← face_of_iff hc.output,← sh]
    apply out_face hn' hy
    · intro hj
      rw [ha,sh,face_of_iff (hc.left hj).1]
    · intro hj
      rw [hb,sh,face_of_iff (hc.right hj).1]
  refine h.update ?_ ?_ hy
  · unfold faces at hp hs ⊢
    simp only [Move.work,wrap,List.map_append,hp,hs,ht]
    cases jLE q.events <;> cases jRE q.events <;>
      simp only [Bool.false_eq_true,if_false,if_true,List.map_cons,List.map_nil,ha,hb,hy]
  · have hsafe := runs_safe hg h1 hw.pos hn
    have hp' := h.neighbor ha hc.left
    have hs' := h.neighbor hb hc.right
    have peq (l : Layer d) (b : Move d) :
        l.product b = (((primary b.word (l.free b.word) b.events).times
          (runProduct (eventRuns b.word b.events))).times
          (l.neighbor (jRE b.events) b.right)).times (l.neighbor (jLE b.events) b.left) := rfl
    rw [peq,peq,hv,ht,hc.issuer,hc.same,hp',hs',funext (h.free _ hc.held),
      runs_shift,trans_runProduct _ hsafe,primary_shift _ h1 hw.pos,trans_times,trans_times,trans_times]

/-! ## Safety information from the genuine global path -/

inductive Guided (g : ℕ) (B : D4.Block d) :
    List (Item d) → List CA2.Step → List (Item d) → Prop
  | nil (xs : List (Item d)) : Guided g B xs [] xs
  | snoc {xs ys : List (Item d)} {ss : List CA2.Step} (prev : Guided g B xs ss ys) {q r : Move d} {st : CA2.Step}
      (hq : D4.localMove g ys st = some q) (hc : Corresponds B r q)
      (hw : Window g r.left r.word r.right)
      (hn : nw g r.left r.word r.right r.events = some r.result) :
      Guided g B xs (ss ++ [st]) q.work

theorem guided (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) {a : CA2.Replay d x.t}
    (h : Follows L.block.g p.R (permanents x.P w) B a ys) :
    (∃ n, a ∈ layer L p x w n) ∧
    let c := D4.restrictTo L.block.g p.R a B
    Guided L.block.g B (D2.beginReplay L.block.g p.R (D4.blockers c) c.src).work c.steps ys := by
  induction h with
  | first s hs => exact ⟨⟨0,List.mem_map_of_mem hs⟩,.nil _⟩
  | @step a ys _ r i hi _ _ ys' hm ih =>
    obtain ⟨⟨n,ha⟩,hi'⟩ := ih
    obtain ⟨hf,_,hn⟩ := move_focus (l := ⟨a.work,fun _ _ => 0,[]⟩) (List.mem_of_getElem? hi)
    have hw := win hg (layer_valid p x L w hr hg ha).1 hf
    constructor
    · refine ⟨n+1,?_⟩
      rw [layer_succ]
      refine List.mem_flatMap.mpr ⟨a,ha,?_⟩
      rw [reduce,if_pos (unf_of_focus hf)]
      exact List.mem_map.mpr ⟨(r,i),List.mem_zipIdx_iff_getElem?.mpr hi,rfl⟩
    · let c := D4.restrictTo L.block.g p.R a B
      let st := r.record L.block.g (insert 0 (insert x.t (permanents x.P w))) i
      have hs : D4.restrictTo L.block.g p.R (advance L.block.g (permanents x.P w) a r i) B =
          { c with steps := c.steps ++ if swept B r then [st] else [] } := by
        change {c with steps := (a.steps ++ [st]).filter (fun e => D4.inside B.span e.origin)} = _
        rw [List.filter_append,List.filter_cons,List.filter_nil]
        rfl
      rw [hs]
      split at hm
      · rename_i hh
        rw [if_pos hh]
        obtain ⟨q,hq,hc,rfl⟩ := hm
        exact .snoc hi' hq hc hw hn
      · rename_i hh
        rw [if_neg hh,List.append_nil,hm]
        exact hi'

theorem unsnoc {ss ts : List CA2.Step} (h : List.Forall₂ (StepShift k) (ss ++ [st]) ts) :
    ∃ us u, ts = us ++ [u] ∧ List.Forall₂ (StepShift k) ss us ∧ StepShift k st u := by
  induction ss generalizing ts with
  | nil =>
    cases h with
    | cons ha hh =>
      cases hh
      exact ⟨[],_,rfl,.nil,ha⟩
  | cons a ss ih =>
    cases h with
    | cons ha hh =>
      obtain ⟨us,u,rfl,hu,hv⟩ := ih hh
      exact ⟨_ :: us,u,rfl,.cons ha hu,hv⟩

def play (g : ℕ) (l : Layer d) (st : CA2.Step) :=
  (D4.localMove g l.work st).map l.applyMove

theorem play_snoc {ss : List CA2.Step} {l₀ : Layer d}
    (h : (ss ++ [st]).foldlM (play g) l₀ = some l) :
    ∃ a q, ss.foldlM (play g) l₀ = some a ∧ D4.localMove g a.work st = some q ∧
      l = a.applyMove q := by
  rw [List.foldlM_append] at h
  obtain ⟨a,ha,hh⟩ := Option.bind_eq_some_iff.mp h
  cases hm : D4.localMove g a.work st with
  | none => simp [List.foldlM_cons,play,hm] at hh
  | some q =>
    exact ⟨a,q,ha,hm,by simpa [List.foldlM_cons,play,hm] using hh.symm⟩

theorem Guided.fold (hd : 2 ≤ d) {l₀ l₁ : Layer d} {ss ts : List CA2.Step}
    (h : Guided g B xs ss ys) (hinit : Sync k B.span l₀ l₁) (hx : l₀.work = xs)
    (ht : List.Forall₂ (StepShift k) ss ts)
    (ha : ss.foldlM (play g) l₀ = some l) (hb : ts.foldlM (play g) l₁ = some l') :
    Sync k B.span l l' ∧ l.work = ys := by
  induction h generalizing ts l l' with
  | nil =>
    cases ht
    change some l₀ = some l at ha
    change some l₁ = some l' at hb
    cases ha; cases hb
    exact ⟨hinit,hx⟩
  | snoc prev hq hc hw hn ih =>
    obtain ⟨us,u,rfl,hu,he⟩ := unsnoc ht
    obtain ⟨a,b,ha₀,hm,rfl⟩ := play_snoc ha
    obtain ⟨a',b',hb₀,hm',rfl⟩ := play_snoc hb
    obtain ⟨hs,hy⟩ := ih hu ha₀ hb₀
    rw [hy,hq] at hm
    cases Option.some.inj hm
    refine ⟨hs.step hd he (by rwa [hy]) hm' hc hw hn,?_⟩
    unfold Layer.applyMove
    split <;> rfl

/-! ## Locality on a genuine placed part -/

open private P4.Has P4.region P4.loc P4.at_ob P4.Ob P4.Apart P4.Account P4.Account.cover
  P4.Account.paid P4.accounts from CritFPTAS.CA1V2_P4

def value (h : CA2.Replay d t) (l : Layer d) (σ : Spins d) : ℝ :=
  ((SC.Phi.words h.work).map fun wd => l.free wd σ).prod *
    (l.frozen.map fun a => a.2 σ).prod

theorem uses_piece {bs : List (D4.Block d)} {a : CA2.Replay d t}
    (hal : Allocation g a l bs) (hb : B ∈ bs) :
    OnSpan B.span (fun σ => P7.Shuffle.piece l σ B) := by
  intro σ τ ha hz
  apply congrArg₂ (· * ·)
  · apply congrArg List.prod
    refine List.map_congr_left fun v hv => ?_
    obtain ⟨hw,hl,hr⟩ := hal.word hb hv
    exact hal.valid.mult v hw σ τ (fun i h₁ h₂ _ => ha i (hl.trans h₁)
      (by omega) (by simp)) (fun i j h₁ h₂ _ _ => hz i j (hl.trans h₁) (h₂.trans hr)
        (by simp) (by simp))
  · apply congrArg List.prod
    refine List.map_congr_left fun v hv => ?_
    obtain ⟨hm,he⟩ := List.mem_filter.mp hv
    obtain ⟨hl,hr⟩ := of_decide_eq_true he
    exact (hal.valid.fixed v hm).1 σ τ (fun i h₁ h₂ _ => ha i (hl.trans h₁)
      (by omega) (by simp)) (fun i j h₁ h₂ _ _ => hz i j (hl.trans h₁) (h₂.trans hr)
        (by simp) (by simp))

structure LocalData (g R : ℕ) (z : D2.Span) (a : CA2.Replay d t) (l : Layer d) : Prop where
  source : a.src ∈ sources d t
  supp : ∀ i ∈ support R a.src, i ∈ Icc z.1 z.2
  walls : ∀ i ∈ D4.blockers a, i ∈ Icc z.1 z.2
  fixed : ∀ u ∈ a.fixed, D4.enclosed z u = true
  word : ∀ v ∈ SC.Phi.words a.work, D4.enclosed z (v.s,v.e) = true
  side : ∀ j ∈ D8.sides a, j.piv ∈ Icc z.1 z.2
  uses : OnSpan z (value a l)
  guide : ∃ B : D4.Block d, B.span = z ∧ ∃ ys,
    Guided g B (D2.beginReplay g R (D4.blockers a) a.src).work a.steps ys

variable (L : Plan d) (p : Par) (x : Instc d) (a : Word d x.t) (Q : Quadrature d m)

theorem local_data_of_block (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (ρ : Fin x.t → Fin m) {r : CA2.Replay d x.t} {bs : List (D4.Block d)}
    (ha : r ∈ finals L p x (permanents x.P a)) (hbs : bs ∈ D4.group L.block.g r r.work [])
    (hb : B ∈ bs) (hl : D4.localLayer Q L.block.g p.R (draw a ρ)
      (D4.restrictTo L.block.g p.R r B) = some l) :
    LocalData L.block.g p.R B.span (D4.restrictTo L.block.g p.R r B) l := by
  obtain ⟨l₀,_,hrep,_,_⟩ := P7.local_replay Q hd L p x _ (draw a ρ) r ha
  have hal := allocate hd hr hg Q ρ ha hrep hbs
  have hc := hal.covers_work hd hr hg ha hbs
  have ha' : r ∈ layer L p x a (rounds L p x (permanents x.P a)) := ha
  obtain ⟨ys,hy,_⟩ := follows_induction hd hr hg hal.sorted hb
    (fun s hs hcs => init_tracks hd hr hg hal.sorted hb hs hcs) ha' hc
  obtain ⟨l',hl',ht⟩ := tables_of_follows Q x a L p ρ hy hrep (hal.inside B hb)
  cases Option.some.inj (hl'.symm.trans hl)
  constructor
  · have hs := hal.source_mem
    change D4.restrictSource r.src B.span ∈ sources d x.t
    rw [← Recipe.all_map] at hs
    obtain ⟨s,hs,he⟩ := List.mem_map.mp hs
    rw [← he,← P21.SourceCut.mask_src]
    exact (P21.SourceCut.mask_valid _ (Recipe.mem_all.mp hs)).mem
  · have hacc : P4.Account p.R r := P4.accounts hd p x L a hr hg ha'
    have hcover : ∀ i ∈ support p.R r.src, P4.Has (bs.map D4.Block.span) i := by
      intro i hi
      obtain ⟨_,hm,hiy⟩ := P4.Account.cover hacc i hi
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hm
      cases y with
      | wd v => exact hc.free v hy i hiy
      | ob lo hi' att =>
        exact hc.paid i (P4.Account.paid hacc i hi ⟨_,hy,P4.at_ob.mpr ⟨rfl,hiy⟩⟩)
    intro i hi
    exact ((support_restrict hal.source_mem (by omega) hal.sorted hcover
      (List.mem_map_of_mem hb) i).mp hi).2
  · rw [P7.Shuffle.blockers_restrict]
    exact fun i hi => mem_Icc.mpr (of_decide_eq_true (mem_filter.mp hi).2)
  · exact fun _ hu => (Bool.and_eq_true_iff.mp (List.mem_filter.mp hu).2).1
  · intro v hv
    obtain ⟨_,hl,hr⟩ := hal.word hb hv
    exact decide_eq_true ⟨hl,hr⟩
  · intro j hj
    have hterm : D4.terminal (D4.restrictTo L.block.g p.R r B) = B.terminal := by
      simp [D4.terminal,D4.restrictTo,D4.Block.work]
    rw [D8.sides,hterm] at hj
    cases he : B.terminal with
    | ob => simp [he] at hj
    | wd v =>
      rw [he] at hj
      exact hal.issuer hb (v := v) (mem_words (by simp [D4.Block.work,he])) hj
  · rw [show value (D4.restrictTo L.block.g p.R r B) l = fun σ => P7.Shuffle.piece l₀ σ B from funext ht]
    exact uses_piece hal hb
  · exact ⟨B,rfl,ys,(guided L p x a hr hg hy).2⟩

def spanOf (I : CA2.Part d t) : D2.Span := (I.recd.base.first,I.recd.base.last)

theorem local_data (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (ρ : Fin x.t → Fin m) {c : List (CA2.Part d x.t)} {I : CA2.Part d x.t}
    (hc : c ∈ D8.placements L p x a) (hi : I ∈ c)
    (hl : D4.localLayer Q L.block.g p.R (draw a ρ) I.hist = some l) :
    LocalData L.block.g p.R (spanOf I) I.hist l := by
  rw [← P21.Occurrence.placed_map] at hc
  obtain ⟨⟨i,u⟩,hz,rfl⟩ := List.mem_map.mp hc
  obtain ⟨⟨hj,hc⟩,ha⟩ := (P21.Occurrence.placed_mem L p x a).mp hz
  obtain ⟨bs,hbs,hL⟩ := P21.Occurrence.layout_of_split (perm_bound x a) hj hc
  have hd' := (ha.resolve_left (List.ne_nil_of_mem hi)).1
  have hm : I.hist ∈ u.map CA2.Part.hist := List.mem_map_of_mem hi
  rw [show u.map CA2.Part.hist = _ from hL] at hm
  obtain ⟨B,hB,he⟩ := List.mem_map.mp hm
  obtain ⟨hf,hlast,_⟩ := P21.Extraction.shape hd' hi he.symm
  have hz' : spanOf I = B.span := Prod.ext hf hlast
  rw [he.symm] at hl
  rw [hz',he.symm]
  exact local_data_of_block L p x a Q hd hr hg ρ (P21.Slice.final_mem hj) hbs hB hl

/-! ## The common window and the actual side permutations -/

variable {I J : CA2.Part d x.t} (b : Word d x.t)

def Keys (k : ℕ) (z : D2.Span) : Prop :=
  ∀ i j : Fin x.t, z.1 ≤ i.val+1 → i.val ≤ z.2+1 → j.val = i.val+k →
    depKey x.P a i.rev = depKey x.P b j.rev

theorem room_keys (hg : 2 ≤ L.block.g) (ha : x.P.live a) (hb : x.P.live b)
    {ctx : D11.Context x} {s : D10.Code d} {q r : D11.Record L p x}
    (hq : q ∈ D11.matching L p x a ctx s) (hr : r ∈ D11.matching L p x b ctx s)
    (hI : I ∈ q.parts) (hk : Anchored x a b I k) :
    Room L.block.g x.t k (spanOf I) ∧ Keys x a b k (spanOf I) := by
  have hg' : 1 ≤ L.block.g := by omega
  have hw := wf4_of_records L p x hg' (records_of_matching L p x hq) hI
  have ho : I.recd.base.first ≤ I.recd.base.last := hw.2.2.1
  have ht := hw.last_le hg'
  have hrw := fun {i : ℕ} (h₁ : lo L I ≤ i) (h₂ : i ≤ hi L x.t I) =>
    window_raw L p x hg' ha hb hq hr hI hk h₁ h₂
  constructor
  · refine ⟨ho,ht,hg,?_⟩
    by_cases h0 : k = 0
    · exact .inl h0
    have h₁ := lo_pos L p x hg' ha hb hq hr hI hk (by omega)
    have h₂ := (hrw (i := hi L x.t I) (by unfold lo hi; omega) le_rfl).1
    unfold lo at h₁
    unfold hi at h₂
    right
    dsimp [spanOf]
    omega
  · intro i j h₁ h₂ he
    dsimp [spanOf] at h₁ h₂
    obtain ⟨ht,hkey⟩ := Dictionary.key_of_raw x b a hb ha i.isLt
      (hrw (by unfold lo; omega) (by unfold hi; omega)).2
    have hj : (⟨i.val+k,ht⟩ : Fin x.t) = j := Fin.ext he.symm
    rw [hj] at hkey
    exact hkey

theorem live_addresses (ha : x.P.live a) (i : Fin x.t) :
    pivAt x.P a i = (depKey x.P a i.rev).1 ∧
    ∀ j, slotAt x.P a i j = x.P.slots (depKey x.P a i.rev).1 (depKey x.P a i.rev).2.1 j := by
  obtain ⟨v,_,hv,_⟩ := AH.N.revLab_law_live_step x.P a ha i.rev
  obtain ⟨z,hz,hc,hp,_⟩ := x.P.live_bare _ _ hv
  simp [pivAt,slotAt,bareAt,depKey,hv,hz,hc,hp]

theorem letter_eq {i j : Fin x.t} (he : depKey x.P a i.rev = depKey x.P b j.rev) :
    letterAt b j = letterAt a i := by
  unfold letterAt
  rw [← depKey_letter x.P b,← depKey_letter x.P a,he]

theorem draw_eq (hk : Keys x a b k z) (f : D11.Priorities x m) :
    DrawEq k z (draw a (prio x a f)) (draw b (prio x b f)) := by
  intro i j hi he
  have := mem_Icc.mp hi
  have hh := hk i j (by omega) (by omega) he
  exact Prod.ext (letter_eq x a b hh) (congrArg f hh.symm)

def rotate (e : Equiv.Perm (Fin t)) : Equiv.Perm (D3.Beta d t) :=
  Equiv.arrowCongr e (Equiv.refl _)

theorem rotate_eq {e : Equiv.Perm (Fin t)} (he : Rot k e) (β : D3.Beta d t)
    {i j : Fin t} (hj : j.val = i.val+k) : rotate e β j = β i := by
  have hm : e i = j := Fin.ext ((he i (by omega)).trans hj.symm)
  change β (e.symm j) = β i
  rw [← hm,e.symm_apply_apply]

theorem spin_eq (ha : x.P.live a) (hb : x.P.live b)
    (h : Room g x.t k z) (hk : Keys x a b k z) {e : Equiv.Perm (Fin x.t)} (he : Rot k e)
    (s : Source d x.t) (β : D3.Beta d x.t) (σ : Finset x.V) (F : Table d)
    (hu : OnSpan z F) :
    F (pull k (physical x b (srcShift k s) (rotate e β) σ)) =
      F (physical x a s β σ) := by
  apply hu
  · intro n hn hn' _
    simp only [pull,physical]
    by_cases hi : n < x.t
    · have hj : n+k < x.t := by have := h.gap; have := h.interior; omega
      let i : Fin x.t := ⟨n,hi⟩
      let j : Fin x.t := ⟨n+k,hj⟩
      rw [dif_pos hj,dif_pos hi,(live_addresses x b hb j).1,(live_addresses x a ha i).1,
        hk i j hn hn' rfl]
    · rw [dif_neg hi,dif_neg (by omega)]
  · intro n u hn hn' _ _
    simp only [pull,physical]
    by_cases hi : n < x.t
    · have hj : n+k < x.t := h.lt (i := ⟨n,hi⟩) hn'
      have hj' : (⟨n+k,hj⟩ : Fin x.t).val = (⟨n,hi⟩ : Fin x.t).val+k := rfl
      have hh := hk _ _ (by dsimp; omega) (by dsimp; omega) hj'
      simp only [dif_pos hj,dif_pos hi,centered_eq s hj',rotate_eq he β hj',letter_eq x a b hh,
        (live_addresses x b hb ⟨_,hj⟩).2,(live_addresses x a ha ⟨_,hi⟩).2,hh]
    · rw [dif_neg hi,dif_neg (by omega)]

theorem image_eq (hk : Keys x a b k z) (h : Room g x.t k z)
    {e : Equiv.Perm (Fin x.t)} (he : Rot k e) (s : Source d x.t) (β : D3.Beta d x.t)
    (j : Side d) (hj : j.piv ∈ Icc z.1 z.2) :
    D8.imageSlot x b (srcShift k s) (rotate e β) (shS k j) = D8.imageSlot x a s β j := by
  by_cases hi : j.piv < x.t
  · simp only [D8.imageSlot,shS_piv,shS_lab]
    have hj' := mem_Icc.mp hj
    have ht : j.piv+k < x.t := h.lt (i := ⟨_,hi⟩) hj'.2
    have hu : (⟨j.piv+k,ht⟩ : Fin x.t).val = (⟨j.piv,hi⟩ : Fin x.t).val+k := rfl
    have hh := hk _ _ (by dsimp; omega) (by dsimp; omega) hu
    simp only [dif_pos ht,dif_pos hi,centered_eq s hu,rotate_eq he β hu,letter_eq x a b hh]
  · have hh : ¬ (shS k j).piv < x.t := by rw [shS_piv]; omega
    simp only [D8.imageSlot,dif_neg hi,dif_neg hh]

theorem side_shift {I J : CA2.Part d t} (ht : JetTwin k I J) :
    D8.sides J.hist = (D8.sides I.hist).map (shS k) := by
  unfold D8.sides D4.terminal
  rw [ht.work,List.getLast?_map]
  cases I.hist.work.getLast? with
  | none => rfl
  | some item =>
    cases item with
    | ob => rfl
    | wd w => exact keptS k w.st

theorem resolved_eq {I J : CA2.Part d t} (ht : JetTwin k I J) :
    D8.resolved J = D8.resolved I := by
  let read := fun q : D4.Inc d => if q.2.nm.isSome then q.1.slot else none
  have core (R : IRec2 d) :
      (D4.rows (recdCore R)).filterMap read = (D4.rows R).filterMap read := by
    rw [rows_core,List.filterMap_map]
    rfl
  change (D4.rows J.recd).filterMap read = (D4.rows I.recd).filterMap read
  rw [← core J.recd,ht.recd,core,rows_shift,List.filterMap_map]
  apply List.filterMap_congr rfl
  intro q _
  simp [read,rxShift,rowShift]

theorem Sync.value_eq {I J : CA2.Part d t} (hs : Sync k z l l') (ht : JetTwin k I J)
    (hw : ∀ v ∈ SC.Phi.words I.hist.work, D4.enclosed z (v.s,v.e) = true) (σ : Spins d) :
    value J.hist l' σ = value I.hist l (pull k σ) := by
  have hm : SC.Phi.words J.hist.work = (SC.Phi.words I.hist.work).map (shW k) := by
    rw [ht.work,SC.Phi.words,SC.Phi.words,List.filterMap_map,List.map_filterMap]
    exact List.filterMap_congr rfl fun v _ => by cases v <;> rfl
  rw [value,value,hm,List.map_map,hs.frozen]
  exact congrArg (· * _) (congrArg List.prod (List.map_congr_left fun v hv => hs.free v (hw _ hv) σ))

theorem sync_end (hd : 2 ≤ d) {I J : CA2.Part d t} (h : Room g t k z)
    {e : Equiv.Perm (Fin t)} (he : Rot k e) (hdraw : DrawEq k z η θ)
    (ht : JetTwin k I J) (hc : LocalData g R z I.hist l)
    (hl : D4.localLayer Q g R η I.hist = some l) (hl' : D4.localLayer Q g R θ J.hist = some l') :
    Sync k z l l' := by
  have hinit := start_sync Q h he hdraw hc.source hc.supp hc.walls hc.fixed
    ht.src ht.blockers ht.fixed
  obtain ⟨B,rfl,ys,hy⟩ := hc.guide
  exact (hy.fold hd hinit rfl ht.steps hl hl').1

def term (I : CA2.Part d x.t) (l : Layer d) (σ : Finset x.V) (β : D3.Beta d x.t) : ℝ :=
  if (D8.sides I.hist).map (D8.imageSlot x a I.hist.src β) = (D8.resolved I).map some then
    value I.hist l (physical x a I.hist.src β σ)
  else 0

theorem sum_eq (ha : x.P.live a) (hb : x.P.live b)
    (h : Room g x.t k z) (hk : Keys x a b k z) {e : Equiv.Perm (Fin x.t)} (he : Rot k e)
    (ht : JetTwin k I J) (hs : Sync k z l l') (hc : LocalData g R z I.hist l)
    (σ : Finset x.V) :
    (∑ β, term x a I l σ β) = ∑ β, term x b J l' σ β := by
  refine Fintype.sum_equiv (rotate e) _ _ fun β => ?_
  have hside : (D8.sides J.hist).map (D8.imageSlot x b J.hist.src (rotate e β)) =
      (D8.sides I.hist).map (D8.imageSlot x a I.hist.src β) := by
    rw [side_shift ht,ht.src,List.map_map]
    exact List.map_congr_left fun j hj => image_eq x a b hk h he I.hist.src β j (hc.side j hj)
  simp only [term,hside,resolved_eq ht]
  split
  · rw [hs.value_eq ht hc.word,ht.src,spin_eq x a b ha hb h hk he _ _ σ _ hc.uses]
  · rfl

end ReplayCx

open ReplayCx

/-- The replay factor is transported by a jet twin on its anchored window.
The hypothesis of simultaneous success supplies both actual decodings. -/
theorem facReplay_proof_cx : FacReplay := by
  intro d m hd Q ε h p x u a b I J k H f
  obtain ⟨hx,ha,hb,⟨w,v,n,hn,s,tr,-,-,-,-,-,-,-,-,-,⟨q,hqm,hI⟩,⟨r,hrm,_⟩⟩,hk,ht,hs⟩ := H
  let L := plan hd Q ε h
  have hg : 2 ≤ L.block.g := (show 2 ≤ 6 by decide).trans (le_max_left _ _)
  have he := hs f
  unfold D8.replayFactor
  cases hl : D4.localLayer Q (plan hd Q ε h).block.g p.R (D3.draw a (prio x a f)) I.hist with
  | none =>
    cases hl' : D4.localLayer Q (plan hd Q ε h).block.g p.R (D3.draw b (prio x b f)) J.hist with
    | none => rfl
    | some l' => simp [hl,hl'] at he
  | some l =>
    cases hl' : D4.localLayer Q (plan hd Q ε h).block.g p.R (D3.draw b (prio x b f)) J.hist with
    | none => simp [hl,hl'] at he
    | some l' =>
      obtain ⟨hroom,hkeys⟩ := room_keys L p x a b hg ha hb hqm hrm hI hk
      obtain ⟨e,he'⟩ := rotation x.t k
      have hd' := local_data L p x a Q hd hx.1 hg (prio x a f)
        (placement_of_records L p x (records_of_matching L p x hqm)) hI hl
      have hsync := sync_end Q hd hroom (e := e) he' (draw_eq x a b hkeys f) ht hd' hl hl'
      have hsum := ReplayCx.sum_eq x a b ha hb hroom hkeys (e := e) he' ht hsync hd' u.fixed.1.1
      have hsgn : J.recd.base.sgn = I.recd.base.sgn := by
        have hbase := congrArg (fun R : IRec2 d => R.base.sgn) ht.recd
        exact hbase
      change PhiIn.sgnC I.recd.base.sgn *
        (((∑ β, term x a I l u.fixed.1.1 β) / Fintype.card (D3.Beta d x.t) : ℝ) : ℂ) =
        PhiIn.sgnC J.recd.base.sgn *
        (((∑ β, term x b J l' u.fixed.1.1 β) / Fintype.card (D3.Beta d x.t) : ℝ) : ℂ)
      rw [hsum,hsgn]

#print axioms facReplay_proof_cx
end CritFPTAS.CA1V2J.P22.K.A1.P2
