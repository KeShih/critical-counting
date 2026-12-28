import CritFPTAS.CA1V2_P16K3_ReqRoleRows
import CritFPTAS.CA1V2_P16K3_Arrow
import CritFPTAS.CA1V2_P16K3_ReqLand

/-! Group the two possible roles by their common mark, order by the
first position, restore names and then restore scalar witnesses. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4096

variable {d t m : ℕ}

def pack (u : CanonPart d t) := (header u,(back u).map clip)

theorem primary_eq {u v : CanonPart d t} (hm : atoms u ⊆ atoms v) : primary u = primary v := by
  rcases mem_atoms.mp (hm (primary_mem u)) with h | ⟨q,_,h⟩
  · exact h
  · have he := congrArg Atom.hdr h
    contradiction

theorem second_eq {u v : CanonPart d t} (hm : atoms u ⊆ atoms v) {q : D4.Inc d}
    (hq : (back u)[1]? = some q) : (back v)[1]?.map clip = some (clip q) := by
  have hz : secondary u q ∈ atoms u := mem_atoms.mpr (.inr ⟨q,hq,rfl⟩)
  rcases mem_atoms.mp (hm hz) with h | ⟨r,hr,h⟩
  · have he := congrArg Atom.hdr h
    contradiction
  · rw [hr]
    exact congrArg Atom.row h

theorem pack_eq {u v : CanonPart d t} (hu : (back u).length ≤ 2)
    (hv : (back v).length ≤ 2) (hm : atoms u = atoms v) : pack u = pack v := by
  have he := primary_eq hm.subset
  refine Prod.ext (Option.some.inj (congrArg Atom.hdr he)) ?_
  change (back u).map clip = (back v).map clip
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map,List.getElem?_map]
  match i with
  | 0 =>
    rw [← List.head?_eq_getElem?,← List.head?_eq_getElem?]
    exact congrArg Atom.row he
  | 1 =>
    cases hq : (back u)[1]? with
    | some q => exact (second_eq hm.subset hq).symm
    | none =>
      cases hr : (back v)[1]? with
      | none => rfl
      | some r =>
        have hf := second_eq hm.symm.subset hr
        rw [hq] at hf
        contradiction
  | i+2 => rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

section Place
variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {c : List (Part d x.t)} {hs : List (Replay d x.t)} {I : Part d x.t}

def grouped (L : Plan d) (p : Par) (c : List (Part d t)) :=
  (c.map (canonPart L p)).toFinset.biUnion atoms

theorem group_at (hv : D4.valid L x w c) (hi : I ∈ c) :
    (grouped L p c).filter (fun a => a.mark = I.recd.base.tmark) = atoms (canonPart L p I) := by
  ext a
  constructor
  · intro h
    obtain ⟨h,he⟩ := mem_filter.mp h
    obtain ⟨u,hu,h⟩ := mem_biUnion.mp h
    obtain ⟨J,hj,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hi
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hj
    have hij := hv.2.2.2.2.2.2.2.2.2.2.1 j (mem_univ _) i (mem_univ _) ((mark_eq h).symm.trans he)
    rw [← hij]
    exact h
  · intro h
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr (List.mem_map_of_mem hi),h⟩,
      mark_eq h⟩

theorem pack_sub {c' : List (Part d x.t)} {hs' : List (Replay d x.t)}
    (hc : c ∈ D4.decorate L p x w hs) (hv : D4.valid L x w c)
    (hc' : c' ∈ D4.decorate L p x w hs') (hv' : D4.valid L x w c')
    (he : grouped L p c = grouped L p c') :
    (c.map (pack ∘ canonPart L p)).toFinset ⊆ (c'.map (pack ∘ canonPart L p)).toFinset := by
  intro z hz
  obtain ⟨I,hi,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
  have ha : primary (canonPart L p I) ∈ grouped L p c' := by
    rw [← he]
    exact mem_biUnion.mpr
      ⟨_,List.mem_toFinset.mpr (List.mem_map_of_mem hi),primary_mem _⟩
  obtain ⟨u,hu,ha⟩ := mem_biUnion.mp ha
  obtain ⟨J,hj,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
  have hm : I.recd.base.tmark = J.recd.base.tmark := mark_eq ha
  refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨J,hj,?_⟩)
  change pack (canonPart L p J) = pack (canonPart L p I)
  apply pack_eq (u := canonPart L p J) (v := canonPart L p I) (back_len hc' hj) (back_len hc hi)
  rw [← group_at (p := p) hv' hj,← group_at (p := p) hv hi,hm,he]

theorem paired_eq {A B C D : Type} {l r : List A} {a : A → B} {b : A → C} {k : A → D}
    (ha : l.map a = r.map a) (hb : l.map b = r.map b)
    (hk : ∀ i ∈ l, ∀ j ∈ r, a i = a j → b i = b j → k i = k j) :
    l.map k = r.map k := by
  refine Classical.byContradiction fun hn => hn ?_
  clear hn
  induction l generalizing r with
  | nil => cases r <;> first | rfl | contradiction
  | cons i l ih =>
    cases r with
    | nil => contradiction
    | cons j r =>
      obtain ⟨hi,ha⟩ := List.cons.inj ha
      obtain ⟨hj,hb⟩ := List.cons.inj hb
      exact congrArg₂ List.cons (hk _ List.mem_cons_self _ List.mem_cons_self hi hj)
        (ih ha hb (fun x hx y hy => hk x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)))

theorem tail_eq {c' : List (Part d x.t)} {hs' : List (Replay d x.t)}
    (hc : c ∈ D4.decorate L p x w hs) (hv : D4.valid L x w c)
    (hc' : c' ∈ D4.decorate L p x w hs')
    (he : c.map (pack ∘ canonPart L p) = c'.map (pack ∘ canonPart L p))
    (hh : c.map Part.hist = c'.map Part.hist) :
    c.map ReqLayout.back = c'.map ReqLayout.back := by
  have hclip : c.map (fun I => (ReqLayout.back I).map clip) =
      c'.map (fun I => (ReqLayout.back I).map clip) := by
    have h := congrArg (List.map Prod.snd) he
    rw [List.map_map,List.map_map] at h
    exact h
  have hb : c.map (fun I => (ReqLayout.back I).map ReqLayout.scal) =
      c'.map (fun I => (ReqLayout.back I).map ReqLayout.scal) := by
    refine paired_eq hh hclip ?_
    intro I hi J hj hh he
    apply scal_eq he
    rw [back_names hc hi,back_names hc' hj,hh]
  have hdecl : (c.flatMap ReqLayout.back).map (fun q => q.1.decl) =
      (c'.flatMap ReqLayout.back).map (fun q => q.1.decl) := by
    have he' : (c.flatMap ReqLayout.back).map clip = (c'.flatMap ReqLayout.back).map clip := by
      rw [List.map_flatMap,List.map_flatMap,List.flatMap_def,List.flatMap_def,hclip]
    have he'' := congrArg (List.map (fun q : D4.Inc d => q.1.decl)) he'
    rw [List.map_map,List.map_map] at he''
    exact he''
  have he' := ReqScalar.ds_eq hc hc' hh hb
  have hr := ReqScalar.resolved hc'
  rw [← he'] at hr
  refine ReqScalar.unflatten hb
    (ReqScalar.recover_flat (ReqScalar.ids_nodup hv) (ReqScalar.resolved hc) hr ?_ hdecl)
  rw [List.map_flatMap,List.map_flatMap,List.flatMap_def,List.flatMap_def,hb]

theorem restore {c' : List (Part d x.t)} {hs' : List (Replay d x.t)}
    (hc : c ∈ D4.decorate L p x w hs) (hv : D4.valid L x w c)
    (hc' : c' ∈ D4.decorate L p x w hs')
    (he : c.map (pack ∘ canonPart L p) = c'.map (pack ∘ canonPart L p))
    (hh : c.map Part.hist = c'.map Part.hist) :
    c = c' := by
  have hb := tail_eq hc hv hc' he hh
  have ht : c.map ReqLayout.tailCode = c'.map ReqLayout.tailCode := by
    refine paired_eq he hb ?_
    intro I _ J _ hi hj
    exact Prod.ext (congrArg (fun z => z.1.slot) hi) hj
  have hf : ReqLayout.samples c = ReqLayout.samples c' := by
    have h := congrArg (List.map (fun z => z.1.front)) he
    rw [List.map_map,List.map_map] at h
    exact congrArg List.flatten h
  apply ReqLayout.restore hc hc'
  refine ReqLayout.samples_recover ?_ ?_ hh ht hf p
  · intro I hi
    exact (ReqLayout.front_spec hc hi).1.length_eq.symm.trans (ReqLayout.links_length _)
  · intro I hi
    exact (ReqLayout.front_spec hc' hi).1.length_eq.symm.trans (ReqLayout.links_length _)

end Place

section Canon
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "Ω₀" => (P16K.Comp hd Q ε h p x w)
local notation "E₀" => (P16K.P1.ePl hd Q ε h p x w hx)
local notation "G₀" => (ReqSelf.goodSelf hd Q ε h p x w η)
local notation "c₀" => (fun γ : Ω₀ => List.get C₀ (Subtype.val γ))
local notation "u₀" => (canonPart L₀ p)

include hx in
theorem sorted (γ : Ω₀) :
    ((c₀ γ).map (pack ∘ u₀)).Pairwise (fun a b => a.1.first < b.1.first) := by
  have he := placed_canon_pairwise_lt hd Q ε h p x w hx (E₀ γ.1)
  rw [P16K.P1.ePl_spec,List.pairwise_map] at he
  rw [List.pairwise_map]
  exact he

include hx in
theorem valid (γ : Ω₀) : D4.valid L₀ x w (c₀ γ) := by
  have hpl := (P21.Occurrence.placed_mem L₀ p x w).mp (E₀ γ.1).2
  rw [P16K.P1.ePl_spec] at hpl
  exact (hpl.2.resolve_left γ.2.1).2

include hx in
theorem comp_eq {γ β : Ω₀} (he : grouped L₀ p (c₀ γ) = grouped L₀ p (c₀ β)) :
    c₀ γ = c₀ β := by
  have hc := ReqLayout.decorated hd Q ε h p x w hx γ
  have hc' := ReqLayout.decorated hd Q ε h p x w hx β
  have hv := valid hd Q ε h p x w hx γ
  have hv' := valid hd Q ε h p x w hx β
  have hp := list_eq_of_pairwise_lt_toFinset_eq (fun z => z.1.first)
    (sorted hd Q ε h p x w hx γ) (sorted hd Q ε h p x w hx β)
    (Subset.antisymm (pack_sub hc hv hc' hv' he) (pack_sub hc' hv' hc hv he.symm))
  have hh := header_recovery hd Q ε h p x w hx (z₁ := E₀ γ.1) (z₂ := E₀ β.1)
  rw [P16K.P1.ePl_spec,P16K.P1.ePl_spec] at hh
  apply restore hc hv hc' hp
  apply And.right ∘ hh
  have hs := congrArg (List.map Prod.fst) hp
  rw [List.map_map,List.map_map] at hs
  exact hs

include hx hw in
theorem injective : Set.InjOn encode {γ : CanonComp d x.t | G₀ γ} := by
  intro γ hγ β hβ he
  obtain ⟨j,hj,_⟩ := ReqSelf.rep hd Q ε h p x w η hx hw hγ
  obtain ⟨k,hk,_⟩ := ReqSelf.rep hd Q ε h p x w η hx hw hβ
  apply ReqSelf.injective hd Q ε h p x w η hγ hβ
  unfold encode at he
  change γ.image Prod.fst = β.image Prod.fst
  rw [← hj,← hk] at he ⊢
  have ht := comp_eq hd Q ε h p x w hx (γ := j) (β := k) he
  exact congrArg (fun l => (l.map u₀).toFinset) ht

end Canon
end CritFPTAS.CA1V2J.P16.P16K3.ReqRole
end

/-! Site multiplicity for individual roles. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K2Skeptic.DartCX
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4096

variable {d t m : ℕ} {L : Plan d} {p : Par}

theorem g_mem {a : Atom d t} {i : Fin (t+1)} : i ∈ g L a ↔
    i.val ∈ (a.hdr.map (fun k => padIv L.block.g k.first k.last)).getD {a.mark} ∨
      ∃ q, a.row = some q ∧ i.val ∈ q.1.suppWin := by
  cases h : a.row <;> simp [g,h]

theorem f_mem {a : Atom d t} {i : Fin (t+1)} : i ∈ f L a ↔
    i ∈ g L a ∨ ∃ q, a.row = some q ∧ q.1.tgt = some i.val := by
  cases h : a.row <;> simp [f,h]

theorem marked {I : Part d t} (hp : InPad L I) {a : Atom d t}
    (ha : a ∈ atoms (canonPart L p I)) {i : Fin (t+1)} (hi : i.val = I.recd.base.tmark) :
    i ∈ g L a := by
  apply g_mem.mpr
  left
  rw [hi]
  rcases mem_atoms.mp ha with rfl | ⟨q,_,rfl⟩
  · exact hp.marks_sub _ (mem_insert_self _ _)
  · exact mem_singleton_self _

theorem win_sub {R : IRec d} {r : RowD} (hr : r ∈ R.rows) : r.suppWin ⊆ R.wins := by
  refine Classical.byContradiction fun hn => hn ?_
  clear hn
  unfold IRec.wins
  generalize R.rows = rs at hr ⊢
  induction rs with
  | nil => contradiction
  | cons s rs ih =>
    simp only [List.map_cons,List.foldr_cons]
    rcases List.mem_cons.mp hr with rfl | ht
    · exact subset_union_left
    · exact (ih ht).trans subset_union_right

theorem local_sub {u : CanonPart d t} (hp : InPad L u.core)
    {a : Atom d t} (ha : a ∈ atoms u) : g L a ⊆ Arrow.localSites L u := by
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rcases g_mem.mp hi with hi | ⟨z,hz,hi⟩
  · apply mem_union_left
    rcases mem_atoms.mp ha with rfl | ⟨q,_,rfl⟩
    · exact hi
    · exact hp.marks_sub _ (mem_insert.mpr (.inl (mem_singleton.mp hi)))
  · obtain ⟨q,hq,rfl⟩ := row_of_atom ha hz
    have hm : q ∈ D4.rows u.core.recd := List.mem_of_mem_drop hq
    exact mem_union_right _ (win_sub (List.of_mem_zip hm).1 hi)

theorem full_sub {u : CanonPart d t} (hp : InPad L u.core)
    {a : Atom d t} (ha : a ∈ atoms u) : f L a ⊆ Arrow.sites L u := by
  intro i hi
  refine mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,?_⟩)
  rcases f_mem.mp hi with hi | ⟨z,hz,hi⟩
  · exact mem_union_left _ (mem_filter.mp (local_sub hp ha hi)).2
  · obtain ⟨q,hq,rfl⟩ := row_of_atom ha hz
    have hm : q ∈ D4.rows u.core.recd := List.mem_of_mem_drop hq
    exact mem_union_right _ (List.mem_toFinset.mpr
      (List.mem_filterMap.mpr ⟨_,(List.of_mem_zip hm).1,hi⟩))

section Place
variable {x : Instc d} {w : Word d x.t} {c : List (Part d x.t)}
  {idx : P21.Path.Index d x.t} {I : Part d x.t}

theorem sites_eq (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hpl : (idx,c) ∈ P21.Occurrence.placed L p x w) (hi : I ∈ c) :
    (atoms (canonPart L p I)).biUnion (f L) = Arrow.sites L (canonPart L p I) := by
  have hp := inPad_of_placed hr hg hpl hi
  obtain ⟨hc,_⟩ := ((P21.Occurrence.placed_mem L p x w).mp hpl).2.resolve_left
    (List.ne_nil_of_mem hi)
  refine Subset.antisymm (biUnion_subset.mpr ?_) ?_
  · intro a ha
    exact full_sub (u := canonPart L p I) (L := L) ⟨hp.marks_sub,hp.pos_sub,hp.rid_div,hp.words_sub⟩ ha
  intro i hit
  have hpiv (h : i.val ∈ I.recd.base.pad L.block.toV1) :
      i ∈ (atoms (canonPart L p I)).biUnion (f L) :=
    mem_biUnion.mpr ⟨_,primary_mem _,f_mem.mpr (.inl (g_mem.mpr (.inl h)))⟩
  change i ∈ Fibre.sites L I at hit
  rcases mem_insert.mp hit with he | hit
  · apply hpiv
    rw [he]
    exact Arrow.anchor hr hg hpl hi
  have row (r : RowD) (hr : r ∈ I.recd.base.rows) :
      ∃ q ∈ D4.rows I.recd, q.1 = r := by
    rw [← P7K.S3w.rows_fst (ReqScalar.row_parts hc hi).1] at hr
    exact List.mem_map.mp hr
  rcases mem_union.mp (mem_filter.mp hit).2 with h | h
  · rcases mem_union.mp h with h | h
    · exact hpiv h
    obtain ⟨r,hr,hr'⟩ := Arrow.mem_wins h
    obtain ⟨q,hq,rfl⟩ := row _ hr
    rw [ReqScalar.row_split] at hq
    rcases List.mem_append.mp hq with hq | hq
    · simp [RowD.suppWin,(front_fields hc hi hq).2.1] at hr'
    obtain ⟨a,ha,hqa⟩ := atom_of_row (u := canonPart L p I) (back_len hc hi) hq
    exact mem_biUnion.mpr ⟨a,ha,f_mem.mpr (.inl (g_mem.mpr (.inr ⟨_,hqa,hr'⟩)))⟩
  · obtain ⟨r,hr,hr'⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp h)
    obtain ⟨q,hq,rfl⟩ := row _ hr
    rw [ReqScalar.row_split] at hq
    rcases List.mem_append.mp hq with hq | hq
    · rw [(front_fields hc hi hq).2.2] at hr'
      contradiction
    obtain ⟨a,ha,hqa⟩ := atom_of_row (u := canonPart L p I) (back_len hc hi) hq
    exact mem_biUnion.mpr ⟨a,ha,f_mem.mpr (.inr ⟨_,hqa,hr'⟩)⟩

theorem four (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hpl : (idx,c) ∈ P21.Occurrence.placed L p x w) (hne : c ≠ []) (i : Fin (x.t+1)) :
    (((Arrow.records L p c).biUnion atoms).filter (fun a => i ∈ g L a)).card ≤ 4 := by
  let B := (Arrow.records L p c).filter fun u => i ∈ Arrow.localSites L u
  have hs : ((Arrow.records L p c).biUnion atoms).filter (fun a => i ∈ g L a) ⊆
      B.biUnion atoms := by
    intro a ha
    obtain ⟨ha,hi⟩ := mem_filter.mp ha
    obtain ⟨u,hu,ha⟩ := mem_biUnion.mp ha
    refine mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨hu,local_sub ?_ ha hi⟩,ha⟩
    obtain ⟨I,hI,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
    have hp := inPad_of_placed hr hg hpl hI
    exact ⟨hp.marks_sub,hp.pos_sub,hp.rid_div,hp.words_sub⟩
  calc
    _ ≤ (B.biUnion atoms).card := card_le_card hs
    _ ≤ ∑ u ∈ B, (atoms u).card := card_biUnion_le
    _ ≤ ∑ _u ∈ B, 2 := sum_le_sum (fun _ _ => card_atoms _)
    _ ≤ 4 := by
      have hb : B.card ≤ 2 := Arrow.records_two hr hg hpl hne i
      rw [sum_const,smul_eq_mul]
      omega

theorem closed (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hpl : (idx,c) ∈ P21.Occurrence.placed L p x w)
    {B : Finset (Atom d x.t)}
    (hb : Cluster.Closed adj ((Arrow.records L p c).biUnion atoms) B) :
    B.biUnion (f L) ⊆ B.biUnion (g L) := by
  intro i hip
  obtain ⟨a,ha,hi⟩ := mem_biUnion.mp hip
  rcases f_mem.mp hi with hi | ⟨r,hr',ht⟩
  · exact mem_biUnion.mpr ⟨_,ha,hi⟩
  obtain ⟨u,hu,hau⟩ := mem_biUnion.mp (hb.1 ha)
  obtain ⟨I,hI,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
  obtain ⟨q,hq,rfl⟩ := row_of_atom hau hr'
  have hc : c ∈ D8.placements L p x w := by
    rw [← P21.Occurrence.placed_map]
    exact List.mem_map_of_mem hpl
  have hdec := (((P21.Occurrence.placed_mem L p x w).mp hpl).2.resolve_left
    (List.ne_nil_of_mem hI)).1
  have hqr : q ∈ D4.rows I.recd := List.mem_of_mem_drop hq
  obtain ⟨J,hJ,he,hrecv⟩ := ReqLand.receiver hd hr hg hc hI hqr (k := i.val) ht
  have htarget : ∃ b ∈ atoms (canonPart L p J),
      ∀ y, b.row = some y → q.2.rcv = some y.2.rid := by
    by_cases hj : J.recd.base.tkind = .wall
    · refine ⟨_,primary_mem _,fun y h => ?_⟩
      rw [(row_empty hdec hJ (primary_mem (canonPart L p J))).mpr hj] at h
      contradiction
    obtain ⟨y,hy,hs,hry⟩ := hrecv hj
    rw [ReqScalar.row_split] at hy
    rcases List.mem_append.mp hy with hy | hy
    · exact (hs (front_fields hdec hJ hy).1).elim
    obtain ⟨b,hb,hby⟩ := atom_of_row (u := canonPart L p J) (back_len hdec hJ) hy
    refine ⟨b,hb,fun z hz => ?_⟩
    rw [← Option.some.inj (hby.symm.trans hz)]
    exact hry
  obtain ⟨b,hb',hrc⟩ := htarget
  have hn : b ∈ (Arrow.records L p c).biUnion atoms :=
    mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr (List.mem_map_of_mem hJ),hb'⟩
  have he' : b.mark = i.val := (mark_eq hb').trans he
  have hs : sends a b := ⟨_,hr',by rw [he']; exact ht,hrc⟩
  exact mem_biUnion.mpr ⟨_,hb.2 _ ha _ hn (.inl hs),
    marked (inPad_of_placed hr hg hpl hJ) hb' he.symm⟩

end Place

section Real
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "Ω₀" => (P16K.Comp hd Q ε h p x w)
local notation "E₀" => (P16K.P1.ePl hd Q ε h p x w hx)
local notation "G₀" => (ReqSelf.goodSelf hd Q ε h p x w η)
local notation "c₀" => (fun γ : Ω₀ => List.get C₀ (Subtype.val γ))
local notation "u₀" => (canonPart L₀ p)
variable {γ : CanonComp d x.t}
include hx hw

theorem real_rep (hγ : G₀ γ) :
    ∃ j : Ω₀, ∃ idx, (idx,c₀ j) ∈ P21.Occurrence.placed L₀ p x w ∧
      Arrow.records L₀ p (c₀ j) = γ.image Prod.fst := by
  obtain ⟨j,hj,_⟩ := ReqSelf.rep hd Q ε h p x w η hx hw hγ
  refine ⟨j,(E₀ j.1).val.1,?_,hj⟩
  have hp := (E₀ j.1).property
  change ((E₀ j.1).val.1,(C₀).get j.1) ∈ _
  rw [← P16K.P1.ePl_spec hd Q ε h p x w hx j.1]
  exact hp

theorem multiplicity (hγ : G₀ γ) (i : Fin (x.t+1)) :
    ((encode γ).filter (fun a => i ∈ g L₀ a)).card ≤ 4 := by
  obtain ⟨j,idx,hpl,hj⟩ := real_rep hd Q ε h x w η hx hw hγ
  unfold encode
  rw [← hj]
  exact four hx.1 (P16K.P1.g_two hd Q ε h) hpl j.2.1 i

theorem closed_union (hγ : G₀ γ) {B : Finset (Atom d x.t)}
    (hb : Cluster.Closed adj (encode γ) B) :
    B.biUnion (f L₀) = B.biUnion (g L₀) := by
  obtain ⟨j,idx,hpl,hj⟩ := real_rep hd Q ε h x w η hx hw hγ
  unfold encode at hb
  rw [← hj] at hb
  refine Subset.antisymm (closed hd hx.1 (P16K.P1.g_two hd Q ε h) hpl hb) ?_
  intro i hi
  obtain ⟨a,ha,hi⟩ := mem_biUnion.mp hi
  exact mem_biUnion.mpr ⟨a,ha,mem_union_left _ hi⟩

theorem group_sites (hγ : G₀ γ) {u : CanonPart d x.t} (hu : u ∈ γ.image Prod.fst) :
    (atoms u).biUnion (f L₀) = Arrow.sites L₀ u ∧
      ∃ i, ∀ a ∈ atoms u, i ∈ g L₀ a := by
  obtain ⟨j,idx,hpl,hj⟩ := real_rep hd Q ε h x w η hx hw hγ
  rw [← hj] at hu
  obtain ⟨I,hI,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
  have ht : I.recd.base.tmark ≤ x.t := by
    have hc := ReqLayout.decorated hd Q ε h p x w hx j
    rw [(ReqLayout.front_spec hc hI).2.2.1]
    exact (ReqLayout.arranged hd Q ε h p x w hx j I hI).2.2
  have hg := P16K.P1.g_two hd Q ε h
  exact ⟨sites_eq hx.1 hg hpl hI,⟨I.recd.base.tmark,Nat.lt_succ_of_le ht⟩,
    fun _ ha => marked (inPad_of_placed hx.1 hg hpl hI) ha rfl⟩

theorem site_union (hγ : G₀ γ) :
    (encode γ).biUnion (f L₀) = (γ.image Prod.fst).biUnion (Arrow.sites L₀) := by
  unfold encode
  rw [biUnion_biUnion]
  exact biUnion_congr rfl fun _ hu => (group_sites hd Q ε h x w η hx hw hγ hu).1

theorem mark_inj (hγ : G₀ γ) {u v : CanonPart d x.t} (hu : u ∈ γ.image Prod.fst)
    (hv : v ∈ γ.image Prod.fst) (he : u.core.recd.base.tmark = v.core.recd.base.tmark) : u = v := by
  obtain ⟨j,idx,hpl,hj⟩ := real_rep hd Q ε h x w η hx hw hγ
  rw [← hj] at hu hv
  obtain ⟨I,hI,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
  obtain ⟨J,hJ,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  exact congrArg u₀ (ReqLand.owner_unique (Arrow.valid_of_records hpl j.2.1) hI hJ he)

theorem disjoint (hγ : G₀ γ) :
    Set.PairwiseDisjoint (γ.image Prod.fst : Set (CanonPart d x.t)) atoms := by
  intro u hu v hv hne
  refine disjoint_left.mpr fun a ha ha' => ?_
  exact hne (mark_inj hd Q ε h x w η hx hw hγ hu hv ((mark_eq ha).symm.trans (mark_eq ha')))

theorem prod_eq (hγ : G₀ γ) {A : Type} [CommMonoid A] (v : Atom d x.t → A) :
    ∏ a ∈ encode γ, v a = ∏ u ∈ γ.image Prod.fst, ∏ a ∈ atoms u, v a :=
  Finset.prod_biUnion (disjoint hd Q ε h x w η hx hw hγ)

theorem sum_eq (hγ : G₀ γ) {A : Type} [AddCommMonoid A] (v : Atom d x.t → A) :
    ∑ a ∈ encode γ, v a = ∑ u ∈ γ.image Prod.fst, ∑ a ∈ atoms u, v a :=
  Finset.sum_biUnion (disjoint hd Q ε h x w η hx hw hγ)

end Real
end CritFPTAS.CA1V2J.P16.P16K3.ReqRole
end

/-! Time connectedness survives the splitting of a record into roles. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K2Skeptic.DartCX
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4096
variable {d t m : ℕ}

theorem split_joined {L : Plan d} {S : Finset (CanonPart d t)}
    (hs : Cluster.Joined (Arrow.sites L) S)
    (hg : ∀ u ∈ S, (atoms u).biUnion (f L) = Arrow.sites L u ∧
      ∃ i, ∀ a ∈ atoms u, i ∈ g L a) :
    Cluster.Joined (f L) (S.biUnion atoms) := by
  intro T hT hn hd
  let U := S.filter fun u => ∃ a ∈ atoms u, a ∈ T
  have hU : U ⊆ S := filter_subset _ _
  have hu : U.Nonempty := by
    obtain ⟨a,ha⟩ := hn
    obtain ⟨u,hu,hau⟩ := mem_biUnion.mp (hT ha)
    exact ⟨_,mem_filter.mpr ⟨hu,_,hau,ha⟩⟩
  by_cases hsplit : ∃ u ∈ U, ∃ b ∈ atoms u, b ∉ T
  · obtain ⟨u,hu,b,hb,hbt⟩ := hsplit
    obtain ⟨hsu,a,ha,hat⟩ := mem_filter.mp hu
    obtain ⟨i,hi⟩ := (hg u hsu).2
    refine ⟨i,mem_biUnion.mpr ⟨a,hat,mem_union_left _ (hi a ha)⟩,?_⟩
    exact mem_biUnion.mpr ⟨b,mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨u,hsu,hb⟩,hbt⟩,
      mem_union_left _ (hi b hb)⟩
  have hall {u} (hu : u ∈ U) : atoms u ⊆ T := by
    intro a ha
    exact Classical.byContradiction fun hn => hsplit ⟨_,hu,_,ha,hn⟩
  have hv : (S \ U).Nonempty := by
    obtain ⟨b,hb⟩ := hd
    obtain ⟨hb,hbt⟩ := mem_sdiff.mp hb
    obtain ⟨u,hu,hub⟩ := mem_biUnion.mp hb
    exact ⟨u,mem_sdiff.mpr ⟨hu,fun h => hbt (hall h hub)⟩⟩
  obtain ⟨i,h1,h2⟩ := hs U hU hu hv
  refine ⟨i,?_,?_⟩
  · obtain ⟨u,hu,hi⟩ := mem_biUnion.mp h1
    rw [← (hg _ (hU hu)).1] at hi
    obtain ⟨a,ha,hi⟩ := mem_biUnion.mp hi
    exact mem_biUnion.mpr ⟨a,hall hu ha,hi⟩
  · obtain ⟨u,hu,hi⟩ := mem_biUnion.mp h2
    obtain ⟨hu,hnu⟩ := mem_sdiff.mp hu
    rw [← (hg _ hu).1] at hi
    obtain ⟨a,ha,hi⟩ := mem_biUnion.mp hi
    exact mem_biUnion.mpr ⟨a,mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨_,hu,ha⟩,
      fun ht => hnu (mem_filter.mpr ⟨hu,_,ha,ht⟩)⟩,hi⟩

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
local notation "L₀" => (plan hd Q ε h)
local notation "G₀" => (ReqSelf.goodSelf hd Q ε h p x w η)
variable {γ : CanonComp d x.t}

theorem record_joined (hγ : G₀ γ) :
    Cluster.Joined (Arrow.sites L₀) (γ.image Prod.fst) := by
  obtain ⟨r,hγ⟩ := hγ
  obtain ⟨k,_,rfl⟩ := mem_image.mp hγ
  let loop := ReqSelf.loop hd Q ε h p x w η r
  let M := mkNode hd Q ε h p x w r loop
  let E := eqClass hd Q ε h p x w r loop k
  let U := fun i => (M i).1
  let R := partReach hd Q ε h p x w r loop
  intro T ht hn hd'
  have htake {u : CanonPart d x.t} (hu : u ∈ (E.image M).image Prod.fst) :
      ∃ i, R k i ∧ U i = u := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact ⟨_,(mem_filter.mp hi).2,rfl⟩
  obtain ⟨a,ha⟩ := hn
  obtain ⟨b,hb⟩ := hd'
  obtain ⟨i,hki,rfl⟩ := htake (ht ha)
  obtain ⟨hb,hbt⟩ := mem_sdiff.mp hb
  obtain ⟨j,hkj,rfl⟩ := htake hb
  have hij := partReach_trans hd Q ε h p x w r loop
    (partReach_symm hd Q ε h p x w r loop hki) hkj
  refine Classical.byContradiction fun hn => ?_
  have hprop : ∀ l, R i l → U l ∈ T := by
    intro l hil
    induction hil with
    | refl => exact ha
    | @tail l l' hil hstep ih =>
      refine Classical.byContradiction fun hlt => ?_
      have hkl : R k l := partReach_trans hd Q ε h p x w r loop hki hil
      have hkl' : R k l' := Relation.ReflTransGen.tail hkl hstep
      have hmem : U l' ∈ (E.image M).image Prod.fst :=
        mem_image_of_mem _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hkl'⟩))
      obtain ⟨z,hz,hz'⟩ := not_disjoint_iff.mp
        ((ReqSelf.adjacency hd Q ε h p x w η r l l').mp hstep)
      exact hn ⟨z,mem_biUnion.mpr ⟨_,ih,hz⟩,mem_biUnion.mpr
        ⟨_,mem_sdiff.mpr ⟨hmem,hlt⟩,hz'⟩⟩
  exact hbt (hprop j hij)

include hx hw in
theorem joined (hγ : G₀ γ) : Cluster.Joined (f L₀) (encode γ) :=
  split_joined (record_joined hd Q ε h p x w η hγ)
    (fun _ hu => group_sites hd Q ε h x w η hx hw hγ hu)

end CritFPTAS.CA1V2J.P16.P16K3.ReqRole
end
