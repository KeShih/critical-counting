import CritFPTAS.CA1V2_P22K_A2_2b2_cx_Base

/-! D2 setup. Only active fixed spans pay for their witnesses (words.md:136). -/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A22.Back
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words P21 P21.Path P3.Cut
open SC.Phi.N.lemmaB_inj_aux P7.Shuffle P16.altAgy.W2
open private P4.Has P4.region P4.Apart P4.contains_of_cover P4.compare_spans
  P4.Account P4.Account.inside P4.accounts P4.cover_spans P4.at_ob P4.Ob
  from CritFPTAS.CA1V2_P4
open private P21.Path.move_spec from CritFPTAS.CA1V2_P21_Path
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
variable {d m t g R : ℕ} {P : Finset ℕ} {L : Plan d} {p : Par} {x : Instc d}
  {w : Word d x.t} {bs cs : List (D4.Block d)}

open D2 P21.SourceCut
open private P21.SourceCut.lift_span from CritFPTAS.CA1V2_P21_Source
open private P3.freeSpans P3.work_words from CritFPTAS.CA1V2_P3_Initial

variable {U V W D : Finset ℕ} {z : D2.Span}

theorem has_spans {n : ℕ} : P4.Has (spans g t U) n ↔ n ∈ closeSet g t U :=
  ⟨by rintro ⟨_,hz,h⟩; exact (P3.mem_spans.mp hz).fill h, P3.exists_interval⟩

theorem split_close (hg : Remote g bs cs) (hu : ∀ i ∈ U, InBlocks bs i)
    (hv : ∀ i ∈ V, InBlocks cs i) (n : ℕ) :
    n ∈ closeSet g t (U ∪ V) ↔ n ∈ closeSet g t U ∨ n ∈ closeSet g t V := by
  simp only [closeSet,mem_filter,mem_union]
  constructor
  · rintro ⟨ht,i,hi,j,hj,h⟩
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact .inl ⟨ht,i,hi,j,hj,h⟩
    · have := hg (hu i hi) (hv j hj); omega
    · have := hg (hu j hj) (hv i hi); omega
    · exact .inr ⟨ht,i,hi,j,hj,h⟩
  · rintro (⟨ht,i,hi,j,hj,h⟩|⟨ht,i,hi,j,hj,h⟩)
    · exact ⟨ht,i,.inl hi,j,.inl hj,h⟩
    · exact ⟨ht,i,.inr hi,j,.inr hj,h⟩

def Far (g : ℕ) (U V : Finset ℕ) := ∀ i ∈ U, ∀ j ∈ V, i+g < j ∨ j+g < i

theorem Far.symm (h : Far g U V) : Far g V U :=
  fun i hi j hj => (h j hj i hi).symm

private theorem lift_active (hg : 1 ≤ g) (hu : ∀ i ∈ U, i ≤ t) (hv : ∀ i ∈ V, i ≤ t)
    (hf : Far g U V) (hd : ∀ i ∈ D, i = 0 ∨ i = t)
    (hz : z ∈ spans g t (D ∪ U)) {n : ℕ} (hn : n ∈ U) (hnz : n ∈ Icc z.1 z.2) :
    z ∈ spans g t (D ∪ (U ∪ V)) := by
  rw [← union_assoc]
  have ht (i) (hi : i ∈ D ∪ U) : i ≤ t := (mem_union.mp hi).elim
    (fun h => by have := hd i h; omega) (hu i)
  apply P21.SourceCut.lift_span hg ht hv hz
  intro j hj he
  have h := P3.mem_spans.mp hz
  have hjt := hv j hj
  obtain ⟨h₁,h₂⟩ := he
  rw [mem_Icc] at hnz
  have side (i) (hi : i ∈ D ∪ U) : i = 0 ∨ i = t ∨ i+g < j ∨ j+g < i :=
    (mem_union.mp hi).elim (fun e => (hd i e).imp_right Or.inl) (fun e => .inr (.inr (hf i e j hj)))
  rcases hf n hn j hj with hnj|hnj
  · obtain ⟨_,i,hi,k,hk,hik⟩ := mem_filter.mp
      (h.fill (mem_Icc.mpr (show z.1 ≤ j-g ∧ j-g ≤ z.2 by omega)))
    have := side i hi
    have := side k hk
    omega
  · have := hu n hn
    obtain ⟨_,i,hi,k,hk,hik⟩ := mem_filter.mp
      (h.fill (mem_Icc.mpr (show z.1 ≤ j+g ∧ j+g ≤ z.2 by omega)))
    have := side i hi
    have := side k hk
    omega

private theorem spans_active (hg : 1 ≤ g) (hu : ∀ i ∈ U, i ≤ t) (hv : ∀ i ∈ V, i ≤ t)
    (hf : Far g U V) (hd : ∀ i ∈ D, i = 0 ∨ i = t) {n : ℕ} (hn : n ∈ U)
    (hnz : n ∈ Icc z.1 z.2) :
    z ∈ spans g t (D ∪ (U ∪ V)) ↔ z ∈ spans g t (D ∪ U) := by
  refine ⟨fun hz => ?_,fun hz => lift_active hg hu hv hf hd hz hn hnz⟩
  obtain ⟨y,hy,hy'⟩ := P3.Cut.containing_span (mem_union_right D hn) (hu n hn) g
  have h := lift_active hg hu hv hf hd hy hn hy'
  have := (P3.mem_spans.mp hz).unique (P3.mem_spans.mp h) hnz hy'
  rwa [this]

private theorem span_split (hg : 1 ≤ g) (hu : ∀ i ∈ U, i ≤ t) (hv : ∀ i ∈ V, i ≤ t)
    (hf : Far g U V) :
    z ∈ spans g t (U ∪ V) ↔ z ∈ spans g t U ∨ z ∈ spans g t V := by
  have one {A B : Finset ℕ} (ha : ∀ i ∈ A, i ≤ t) (hb : ∀ i ∈ B, i ≤ t)
      (hf : Far g A B) (hz : z ∈ spans g t A) : z ∈ spans g t (A ∪ B) := by
    have h := P3.mem_spans.mp hz
    simpa using lift_active hg ha hb hf (D := ∅) (by simp)
      (z := z) (by simpa using hz) (h.ends ha).1 (mem_Icc.mpr ⟨le_rfl,h.ord⟩)
  constructor
  · intro hz
    have h := P3.mem_spans.mp hz
    have hm := (h.ends (fun i hi => (mem_union.mp hi).elim (hu i) (hv i))).1
    rcases mem_union.mp hm with hm|hm
    · left
      simpa using (spans_active hg hu hv hf (D := ∅) (by simp) hm
        (z := z) (mem_Icc.mpr ⟨le_rfl,h.ord⟩)).mp (by simpa using hz)
    · right
      rw [union_comm] at hz
      simpa using (spans_active hg hv hu hf.symm (D := ∅) (by simp) hm
        (z := z) (mem_Icc.mpr ⟨le_rfl,h.ord⟩)).mp (by simpa using hz)
  · rintro (h|h)
    · exact one hu hv hf h
    · rw [union_comm]; exact one hv hu hf.symm h

private def active (g t : ℕ) (P U : Finset ℕ) :=
  (fixedSpans g t P U).toFinset.biUnion fun a =>
    if Disjoint U (Icc a.1 a.2) then ∅
    else match witOf g P a with
      | some o => Icc (min a.1 o) (max a.2 o)
      | none => ∅

private theorem active_iff {k : ℕ} :
    k ∈ active g t P U ↔ ∃ z ∈ spans g t ({0,t} ∪ U), ∃ n ∈ U, n ∈ Icc z.1 z.2 ∧
      ∃ o, witOf g P z = some o ∧ k ∈ Icc (min z.1 o) (max z.2 o) := by
  simp only [active,mem_biUnion,List.mem_toFinset,fixedSpans,List.mem_filter,insert_union,
    singleton_union]
  constructor
  · rintro ⟨z,⟨hz,hw⟩,hk⟩
    split at hk
    · contradiction
    rename_i hn
    obtain ⟨n,hn,hn'⟩ := not_disjoint_iff.mp hn
    obtain ⟨o,ho⟩ := Option.isSome_iff_exists.mp hw
    rw [ho] at hk
    exact ⟨z,hz,n,hn,hn',o,ho,hk⟩
  · rintro ⟨z,hz,n,hn,hz',o,ho,hk⟩
    refine ⟨z,⟨hz,by simp [ho]⟩,?_⟩
    rw [if_neg (not_disjoint_iff.mpr ⟨n,hn,hz'⟩),ho]
    exact hk

private theorem active_le (hp : ∀ i ∈ P, i ≤ t) {k : ℕ} (h : k ∈ active g t P U) : k ≤ t := by
  obtain ⟨z,hz,_,_,_,o,ho,hk⟩ := active_iff.mp h
  have hm : o ∈ P := by
    unfold witOf at ho
    split at ho
    · rename_i h
      obtain rfl := Option.some.inj ho
      exact (mem_filter.mp (min'_mem _ h)).1
    contradiction
  exact (mem_Icc.mp hk).2.trans (max_le (P3.mem_spans.mp hz).le (hp o hm))

private theorem active_split (hg : 1 ≤ g) (hu : ∀ i ∈ U, i ≤ t) (hv : ∀ i ∈ V, i ≤ t)
    (hf : Far g U V) : active g t P (U ∪ V) = active g t P U ∪ active g t P V := by
  have hd : ∀ i ∈ ({0,t} : Finset ℕ), i = 0 ∨ i = t := by simp
  ext k
  simp only [mem_union,active_iff]
  constructor
  · rintro ⟨z,hz,n,hn,hn',h⟩
    rcases hn with hn|hn
    · exact .inl ⟨z,(spans_active hg hu hv hf hd hn hn').mp hz,n,hn,hn',h⟩
    · rw [union_comm U V] at hz
      exact .inr ⟨z,(spans_active hg hv hu hf.symm hd hn hn').mp hz,n,hn,hn',h⟩
  · rintro (⟨z,hz,n,hn,hn',h⟩|⟨z,hz,n,hn,hn',h⟩)
    · exact ⟨z,(spans_active hg hu hv hf hd hn hn').mpr hz,n,.inl hn,hn',h⟩
    · have := (spans_active hg hv hu hf.symm hd hn hn').mpr hz
      rw [union_comm V U] at this
      exact ⟨z,this,n,.inr hn,hn',h⟩

private theorem free_iff {s : Source d t} {v : WWord d} (hg : 1 ≤ g)
    (hp : ∀ i ∈ insert 0 (insert t P), i ≤ t) (hs : s ∈ sources d t) :
    Item.wd v ∈ (beginReplay g R P s).work ↔
      ∃ z ∈ spans g t (support R s), ¬ (witOf g (insert 0 (insert t P)) z).isSome ∧
        freeWord R s z = v := by
  have hw : ∀ ys, Item.wd v ∈ ys ↔ v ∈ words ys := by
    intro ys
    simp only [words,List.mem_filterMap]
    constructor
    · exact fun h => ⟨_,h,rfl⟩
    · rintro ⟨y,hy,h⟩
      cases y <;> simp_all
  rw [hw]
  change v ∈ words ((spans g t (support R s ∪ insert 0 (insert t P))).map _) ↔ _
  rw [P3.work_words]
  simp only [List.mem_map,P3.freeSpans,List.mem_filter,decide_eq_true_eq,
    P3.free_iff hg (P3.support_bound hs) hp,and_assoc]



private theorem coherent {f : ℕ → Bool} (hg : 1 ≤ g) (hf : Far g U V)
    (hu : ∀ i ∈ U, f i = true) (hv : ∀ i ∈ V, f i = false) : Coherent f (U ∪ V) := by
  intro i j hij h
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    have h₁ := h (mem_Icc.mpr ⟨hij,Nat.le_succ _⟩)
    have h₂ := h (mem_Icc.mpr ⟨show i ≤ j+1 by omega,le_rfl⟩)
    rw [ih (fun k hk => h (mem_Icc.mpr ⟨(mem_Icc.mp hk).1,Nat.le_succ_of_le (mem_Icc.mp hk).2⟩))]
    rcases mem_union.mp h₁ with ha|ha <;> rcases mem_union.mp h₂ with hb|hb
    · rw [hu _ ha,hu _ hb]
    · have := hf _ ha _ hb; omega
    · have := hf _ hb _ ha; omega
    · rw [hv _ ha,hv _ hb]

private theorem match_free {r u : Recipe d t} {f : ℕ → Bool}
    (hg : 1 ≤ g) (hp : ∀ i ∈ insert 0 (insert t P), i ≤ t)
    (hr : r.Valid) (hu : u.Valid) (hm : mask f u = r)
    (hc : Coherent f (support R u.src)) (ha : Covers bs (beginReplay g R P r.src))
    (hh : ∀ i, InBlocks bs i → f i = true) (hz : z ∈ spans g t (support R r.src))
    (hw : ¬ (witOf g (insert 0 (insert t P)) z).isSome) :
    freeWord R r.src z = freeWord R u.src z := by
  have hv := (free_iff (R := R) hg hp hr.mem).mpr ⟨z,hz,hw,rfl⟩
  have h := mask_word hu hc (P3.mem_spans.mp hz).ord
    (fun i hi => hh i (ha.free _ hv i hi))
  rwa [hm] at h

private theorem no_att (s : Source d t) (r : SC.Phi.Rec d) :
    r ∉ attached (beginReplay g R P s).work := by
  intro h
  obtain ⟨y,hy,hy'⟩ := List.mem_flatMap.mp h
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hy
  by_cases he : Disjoint (insert 0 (insert t P)) (Icc z.1 z.2) <;> simp [D2.item,he] at hy'

theorem joint_start {r s : Recipe d t}
    (hg : 1 ≤ g) (hp : ∀ i ∈ insert 0 (insert t P), i ≤ t)
    (hr : r.Valid) (hs : s.Valid) (hd : Remote g bs cs)
    (h₁ : Confined R (owns bs) r) (h₂ : Confined R (owns cs) s)
    (ha : Covers bs (beginReplay g R P r.src)) (hb : Covers cs (beginReplay g R P s.src)) :
    Joint (beginReplay g R P r.src) (beginReplay g R P s.src)
      (beginReplay g R P (SourceCut.merge (owns bs) r s).src) := by
  let U := support R r.src
  let V := support R s.src
  let f := owns bs
  let u := SourceCut.merge f r s
  let M := insert 0 (insert t P)
  have hu : ∀ i ∈ U, i ≤ t := P3.support_bound hr.mem
  have hv : ∀ i ∈ V, i ≤ t := P3.support_bound hs.mem
  have hf : Far g U V := fun i hi j hj => hd (in_iff.mpr (h₁ i hi)) (in_iff.mpr (h₂ j hj))
  have hneg (i) (hi : InBlocks cs i) : f i = false := by
    by_contra! ne
    have := hd (in_iff.mpr (Bool.eq_true_of_not_eq_false ne : owns bs i = true)) hi
    omega
  have h₂' : Confined R (SourceCut.compl f) s := fun i hi =>
    by simp [SourceCut.compl,hneg i (in_iff.mpr (h₂ i hi))]
  have he : support R u.src = U ∪ V := support_merge hr hs h₁ h₂'
  have hc : Coherent f (support R u.src) := by
    rw [he]
    exact coherent hg hf h₁ (fun i hi => hneg i (in_iff.mpr (h₂ i hi)))
  have hval : u.Valid := merge_valid hr hs h₁ h₂'
  refine ⟨?_,?_,?_⟩
  · intro v
    have hl {z : D2.Span} := match_free (z := z) hg hp hr hval ((mask_merge f r s).1.trans (mask_self hr h₁))
      hc ha (fun _ h => in_iff.mp h)
    have hr' {z : D2.Span} := match_free (z := z) hg hp hs hval ((mask_merge f r s).2.trans (mask_self hs h₂'))
      hc.neg hb (fun _ h => by simp [SourceCut.compl,hneg _ h])
    rw [free_iff hg hp hval.mem,free_iff hg hp hr.mem,free_iff hg hp hs.mem,he]
    simp only [span_split hg hu hv hf]
    constructor
    · rintro ⟨z,hz|hz,hw,heq⟩
      · exact .inl ⟨z,hz,hw,(hl hz hw).trans heq⟩
      · exact .inr ⟨z,hz,hw,(hr' hz hw).trans heq⟩
    · rintro (⟨z,hz,hw,heq⟩|⟨z,hz,hw,heq⟩)
      · exact ⟨z,.inl hz,hw,(hl hz hw).symm.trans heq⟩
      · exact ⟨z,.inr hz,hw,(hr' hz hw).symm.trans heq⟩
  · intro n
    change P4.Has (spans g t (active g t M (support R u.src))) n ↔
      P4.Has (spans g t (active g t M U)) n ∨ P4.Has (spans g t (active g t M V)) n
    rw [he,active_split hg hu hv hf,has_spans,has_spans,has_spans]
    exact split_close hd (fun i hi => ha.paid i (P4.cover_spans _ hi (active_le hp hi)))
      (fun i hi => hb.paid i (P4.cover_spans _ hi (active_le hp hi))) n
  · intro v
    simp only [no_att,or_self]
end CritFPTAS.CA1V2J.P22.K.A22.Back
end
