import CritFPTAS.CA1V2_P16K3_ReqLand
import CritFPTAS.CA1V2_P16K3_ReqSelfQuiet

/-! # Scalar arrows at the first selected face

The same face witnesses both the incidence id on the wire and the G9 filter.
A shift has receiving depth zero. In the unshifted case even the untrimmed
path of the selected face fits the G9 bound for a named sending row.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqLand
open Finset AH AH.N ReadoutAsm CA2 SC.Phi ConcreteD SCLevels Walks ConcreteC
open P7K P7K.S1 P22.K.A2.CX
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d : ℕ} {x : Instc d} {w : Word d x.t} {L : Plan d} {p : Par}
  {c : List (Part d x.t)} {I J : Part d x.t} {q y : D4.Inc d}
  {f : D4.Face x.V} {a : Key x.V}

/-- Strengthen CX.land_record by retaining the actual carrier and the same-word guard. -/
theorem selected (hc : c ∈ D8.placements L p x w)
    (hI : I ∈ c) (hq : q ∈ D4.rows I.recd) (hd : D4.demand q.1 = true) :
    ∃ J ∈ c, ∃ (a : Key x.V) (D : D4.Declaration x.V) (f : D4.Face x.V) (n : ℕ),
      D4.tagOf x q.1 = some a ∧
      D.faces.zipIdx.find? (fun t => decide (a ∈ t.1.tags)) = some (f,n) ∧
      q.1.tgt = some J.recd.base.tmark ∧ q.1.wit = some (Nat.pair (D4.baseAt x w a f) n) ∧
      q.2.rcv = f.carrier ∧ D.owner = J.recd.base.tmark ∧ (q.2.wd ≠ D.owner ∨ D.str = true) ∧
      D.wall = decide (J.recd.base.tkind = .wall) ∧
      q.2.out = (if D.wall then OutK.wall else if D.str then .dstr D.owner else .dset D.owner) ∧
      ((D.str = true ∧ ∃ i rest, J.recd.base.strPiv = i :: rest ∧
         D.faces = D4.stretchFaces L x w
           ((firstOfWord J.recd.rx J.recd.base.tmark).map (·.rid)) i J.recd.base.tmark) ∨
        J.recd.base.tkind = .wall ∨ (D.str = false ∧ D.faces = D4.terminalFaces L x w J.recd)) := by
  classical
  have hdec := ((of_decide_eq_true (List.mem_filter.mp hc).2).resolve_left
    (List.ne_nil_of_mem hI)).1
  obtain ⟨fs,wired,hF,hW,_,he⟩ := mem_decorate.mp hdec
  have hw : List.Forall₂ (fun F W => W ∈ D4.wire x w (S3w.dsOf L x w fs) (S3w.rsOf fs) F)
      fs wired := hW
  rw [he] at hI ⊢
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hI
  have hi : i.val < fs.length := by have := i.isLt; simp at this; rw [hw.length_eq]; exact this
  obtain ⟨q₀,_,ha⟩ := C1c.row_land hw (D4.matrix wired) i hi hq
  have hd₀ : D4.demand q₀.1 = true := by
    unfold D4.demand at hd ⊢
    rwa [(S3w.arrows_same ha).ch] at hd
  rcases S3w.arrows_cases ha with ⟨hm,_⟩|⟨_,a,D,f,n,hta,hD,hguard,hfind,rfl⟩|⟨_,hn,_⟩
  · simp [D4.demand,hm] at hd₀
  · obtain ⟨G,hG,hDG⟩ := List.mem_flatMap.mp hD
    obtain ⟨_,_,hframe⟩ := S3w.forall₂_mem hF hG
    obtain ⟨W,hW',hw'⟩ := S3w.forall₂_mem_left hw hG
    obtain ⟨qs,hqs,hWq⟩ := S3w.wire_rows hw'
    have hg := S3w.frame_gen hframe
    have hdg := S3w.decl_facts hg hDG
    let J := D4.emit L x w (D4.matrix wired) W
    have hsame : S3w.RecSame J.recd G.recd := by
      change S3w.RecSame (D4.signed (D4.matrix wired) W.recd) _
      rw [hWq]
      exact (S3w.recSame_signed _ _).trans (S3w.recSame_wired hg
        (S3w.forall₂_imp hqs fun _ _ _ _ h => S3w.arrows_same h))
    refine ⟨J,List.mem_map.mpr ⟨W,hW',rfl⟩,a,D,f,n,hta,hfind,
      congrArg some (hdg.owner.trans hsame.tmark.symm),rfl,rfl,hdg.owner.trans hsame.tmark.symm,
      hguard,?_,rfl,?_⟩
    · rw [hsame.tkind,hdg.wall]
    rcases C1c.decl_cases hDG with ⟨hs,k,rest,hpiv,h⟩|⟨_,lo,hi,att,ht,_⟩|⟨hs,u,ht,h⟩
    · refine .inl ⟨hs,k,rest,hsame.strPiv.trans hpiv,?_⟩
      rw [hsame.tmark,hsame.firstOfWord]
      exact h
    · right; left
      rw [hsame.tkind,hg.kind,ht]
      rfl
    · exact .inr (.inr ⟨hs,h.trans (hsame.terminalFaces L).symm⟩)
  · rw [hn] at hd₀; contradiction


/-- G9 bounds persist if a receiving prefix is shortened. The
condition is either on the source record, or on the source row alone. -/
theorem g9_prefix (hc : c ∈ D8.placements L p x w) (hi : I ∈ c) (hq : q ∈ D4.rows I.recd)
    {m t : ℕ} (h : I.recd.base.tkind ≠ .D → SC.Phi.Filter.FGeom.FG9s L.block.S9 L.block.K9 m t)
    (hn : I.recd.base.tkind ≠ .D ∨ q.2.nm ≠ none) :
    ∀ t' ≤ t, t' ≤ L.block.S9 * (m + L.block.K9) := by
  have hdec := ((of_decide_eq_true (List.mem_filter.mp hc).2).resolve_left
    (List.ne_nil_of_mem hi)).1
  have hk : I.recd.base.tkind ≠ .D := hn.elim id fun he hk => he (ReqRead.D_unnamed hdec hi hk hq)
  exact fun _ hle => hle.trans (h hk)

theorem face_row_hit (hc : c ∈ D8.placements L p x w) (hJ : J ∈ c)
    (hy : y ∈ D4.rows J.recd) {z : x.V} (ha : AtSite x a z)
    (hf : f ∈ D4.rowFaces L x w y) (ht : a ∈ f.tags)
    (hD : 1 ≤ L.block.Dc) :
    f.base = y.1.pos ∧ f.shifted = false ∧
      x.P.GS.edist z (lastSite x f.path) ≤ (L.block.Dc : ℕ∞) ∧
      (y.1.ch = .fore ∧ f.path = [vEnc (D6.vertex x w y.1.pos)] ∨
       f.path ≠ [] ∧ ∃ l ∈ y.1.legs, f.path <+: l) := by
  have h1 : (1 : ℕ∞) ≤ (L.block.Dc : ℕ∞) := by exact_mod_cast hD
  by_cases hfore : y.1.ch = .fore
  · simp only [D4.rowFaces,hfore,List.mem_singleton] at hf
    subst f
    refine ⟨rfl,rfl,le_trans ?_ h1,.inl ⟨hfore,rfl⟩⟩
    simpa [lastSite] using ha.ball (k := 1)
      (u := (some (vEnc (D6.vertex x w y.1.pos)) |>.map (vDec x.P) |>.getD
        (D6.vertex x w y.1.pos))) ht
  have hs : D4.short y.1 = true := by
    cases he : y.1.ch <;> first | contradiction | solve | simp [D4.short,he] | simp [D4.rowFaces,he] at hf
  have hh : f ∈ (y.1.legs.flatMap fun path =>
        (List.range' 1 path.length).map fun k =>
          ⟨D4.physicalSet (SC.Cover.declBalls x.P.GS (L.block.Dc - 1)
            [((path.take k).getLast?.map (vDec x.P)).getD (D6.vertex x w y.1.pos)]),
           y.1.pos, false, false, some y.2.rid, path.take k⟩) ++
      ((match y.1.ch with
        | .mat => y.1.matIO.map fun io : ℕ × ℕ => D4.phase (D4.undart x io.1)
        | _ => D4.tagOf x y.1).map fun b =>
          (⟨{b},y.1.pos,false,false,some y.2.rid,
            y.1.legs.head?.getD [vEnc (D6.vertex x w y.1.pos)]⟩ : D4.Face x.V)).toList := by
    unfold D4.rowFaces at hf
    cases he : y.1.ch <;> simp only [D4.short,he] at hs
    all_goals first | contradiction | (simp only [he] at hf ⊢; exact hf)
  rcases List.mem_append.mp hh with hp|ho
  · obtain ⟨l,hl,hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hp
    obtain ⟨hk1,hk2⟩ := List.mem_range'_1.mp hk
    have hne : l.take k ≠ [] := by
      intro hn
      have hh := congrArg List.length hn
      rw [List.length_take,List.length_nil] at hh
      omega
    have he := ha.ball (k := L.block.Dc-1)
      (u := ((l.take k).getLast?.map (vDec x.P)).getD (D6.vertex x w y.1.pos)) ht
    rw [endpoint_value _ hne] at he
    exact ⟨rfl,rfl,he.trans (ENat.natCast_le_natCast.mpr (by omega)),
      .inr ⟨hne,l,hl,List.take_prefix k l⟩⟩
  obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp ho)
  have he : y.1.legs.head?.getD [vEnc (D6.vertex x w y.1.pos)] = D4.mainLeg y.1 := by
    have hl := main_mem hc hJ hy hs
    unfold D4.mainLeg
    cases h : y.1.legs with
    | nil => simp [h] at hl
    | cons => rfl
  have hab : a = b := mem_singleton.mp ht
  subst b
  dsimp only
  rw [he]
  have hne : D4.mainLeg y.1 ≠ [] := by
    obtain ⟨_,hn,-⟩ := main_last hc hJ hy hs
    have he := (label_data hc hJ hy hs).1.2.1
    rw [hn] at he
    intro hnil
    simp [hnil] at he
  refine ⟨rfl,rfl,le_trans (ha.near ?_) h1,
    .inr ⟨hne,_,main_mem hc hJ hy hs,List.prefix_refl _⟩⟩
  by_cases hmat : y.1.ch = .mat
  · rw [hmat] at hb
    obtain ⟨⟨u,v⟩,hu,rfl⟩ := Option.map_eq_some_iff.mp hb
    exact .inr ⟨_,rfl,(row_ports hc hJ hy u v hu).2.1⟩
  refine tagged hc hJ hy hs ?_
  cases e : y.1.ch <;> first | contradiction | (rw [e] at hb; exact hb)

/-- The actual base of a shifted hit is either on the preceding stretch or
within one step of the terminal span. -/
def ShiftWindow (J : IRec2 d) (k : ℕ) : Prop :=
  (k ≤ J.base.tmark ∧ J.base.tmark - k ≤ J.base.Gst) ∨
  ((J.base.tkind = .O ∨ J.base.tkind = .P) ∧ J.base.term.s ≤ k + 1 ∧ k ≤ J.base.term.e + 1)

/-- Reconstruct the first tagged face on the declaration wired to the
specified receiver. A shifted hit uses an offshoot from its true base.
Otherwise the receiving incidence itself supplies the face. -/
theorem scalar_face (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hdc : 1 ≤ L.block.Dc)
    (hc : c ∈ D8.placements L p x w) (hi : I ∈ c) (hq : q ∈ D4.rows I.recd)
    (hd : D4.demand q.1 = true) (hj : J ∈ c) (hy : y ∈ D4.rows J.recd)
    (hrc : q.2.rcv = some y.2.rid) (hn : J.recd.base.tkind ≠ .wall) :
    ∃ (a : Key x.V) (D : D4.Declaration x.V) (f : D4.Face x.V) (n : ℕ),
      D4.tagOf x q.1 = some a ∧
      D.faces.zipIdx.find? (fun t => decide (a ∈ t.1.tags)) = some (f,n) ∧
      q.1.wit = some (Nat.pair (D4.baseAt x w a f) n) ∧ f.carrier = some y.2.rid ∧
      D.owner = J.recd.base.tmark ∧ (q.2.wd ≠ D.owner ∨ D.str = true) ∧
      ((D4.shifted x w q.1.pos (D4.mainLeg q.1) (D4.baseAt x w a f) ∧
          D4.baseAt x w a f ≤ x.t ∧ (D.str = true ∨ f.shifted = true) ∧
          ShiftWindow J.recd (D4.baseAt x w a f) ∧
          (firstOfWord J.recd.rx J.recd.base.tmark).map (·.rid) = some y.2.rid ∧
          Side x w L.block.Dc (D4.baseAt x w a f) (lastSite x (D4.mainLeg q.1))) ∨
       (D.str = false ∧ f.shifted = false ∧ f ∈ D4.rowFaces L x w y ∧
          f.base = y.1.pos ∧ FaceLeg x w y.1.pos y.1.traj f.path ∧
          D4.unshifted L.block x w q.1.pos y.1.pos (D4.mainLeg q.1) f.path ∧
          x.P.GS.edist (lastSite x (D4.mainLeg q.1)) (lastSite x f.path) ≤
            (L.block.Dc : ℕ∞) ∧
          (y.1.ch = .fore ∧ f.path = [vEnc (D6.vertex x w y.1.pos)] ∨
            f.path ≠ [] ∧ ∃ l ∈ y.1.legs, f.path <+: l) ∧
          (I.recd.base.tkind ≠ .D ∨ q.2.nm ≠ none →
           ∀ t ≤ f.path.length - 1, t ≤ L.block.S9 * ((D4.mainLeg q.1).length - 1 + L.block.K9)))) := by
  have hv := P7.valid_of_placement L p x w hc (List.ne_nil_of_mem hi)
  obtain ⟨J',hj',a,D,f,n,hta,hfind,he,hwit,hcarr,howner,hguard,hwall,hout,hcase⟩ :=
    selected hc hi hq hd
  have htarget := (rcv_target hv hi hq hj hy hrc).1
  have hJJ := owner_unique hv hj' hj (Option.some.inj (he.symm.trans htarget))
  subst J'
  have hnow : D.wall = false := by simp [hwall,hn]
  have hcar := hcarr.symm.trans hrc
  refine ⟨a,D,f,n,hta,hfind,hwit,hcar,howner,hguard,?_⟩
  obtain ⟨k,n',hw,test⟩ := scalar_test hc hi hq hd hj he
  obtain ⟨rfl,rfl⟩ := Nat.pair_eq_pair.mp (Option.some.inj (hwit.symm.trans hw))
  rw [hout,if_neg (by simp [hnow])] at test
  have ha := tagged hc hi hq (short_of_target hv hi hq he) hta
  have htag : a ∈ f.tags := by simpa using List.find?_some hfind
  rcases hcase with ⟨hs,k,rest,hpiv,hfaces⟩|hj'|⟨hs,hfaces⟩
  · rw [if_pos hs] at test
    rw [hfaces] at hfind
    obtain ⟨hle,hph,hside⟩ := side_stretch (P22.K.A1.P2.CX.mark_le hr hg hc hj) hfind
    have hm := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some hfind))
    obtain ⟨hstar,hlo,hhi,_⟩ := C1c.stretchFaces_mem hm
    refine .inl ⟨test,hle,.inl hs,.inl ?_,(S3w.stretchFaces_carrier hm).symm.trans hcar,?_⟩
    · rw [C1c.baseAt_nonstar _ hstar,IRec.Gst,hpiv]
      exact ⟨hhi,Nat.sub_le_sub_left hlo _⟩
    rw [ha.eq hph]
    exact hside
  · contradiction
  rw [if_neg (by simp [hs])] at test
  obtain ⟨b,hb,hb'⟩ := test
  have hfn : D.faces[n]? = some f :=
    List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some hfind)
  rw [hfaces] at hfn
  have hbf := Option.some.inj (hb.symm.trans hfn)
  subst b
  have hmem := List.mem_of_getElem? hfn
  cases hshift : f.shifted with
  | true =>
    rw [if_pos hshift] at hb'
    obtain ⟨hkind,rcv,hstar⟩ := C1c.terminalFaces_shifted hmem hshift
    have hlast : J.recd.base.term.e ≤ x.t := (hv.1 J hj).1.last_le (by omega)
    obtain ⟨hle,hph,hside⟩ := side_star hlast hdc hstar htag
    obtain ⟨_,_,hlo,hhi⟩ := C1c.stars_mem hstar
    obtain ⟨hlo',hhi'⟩ := C1c.baseAt_star (x := x) (w := w) a f
    refine .inl ⟨hb',hle,.inr rfl,.inr ⟨hkind,hlo.trans hlo',hhi'.trans (Nat.add_le_add_right hhi _)⟩,?_,?_⟩
    · unfold D4.terminalFaces at hmem
      dsimp only at hmem
      have hx := (List.mem_append.mp hmem).resolve_left fun hh => by
        obtain ⟨_,_,hfy⟩ := List.mem_flatMap.mp hh
        rw [C1c.rowFaces_unshifted hfy] at hshift
        contradiction
      rcases hkind with he|he <;> rw [he] at hx <;> exact (S3w.stars_carrier hx).symm.trans hcar
    rw [ha.eq hph]
    exact hside
  | false =>
    rw [if_neg (by simp [hshift])] at hb'
    obtain ⟨z,hz,hfz⟩ := unshifted_row (J := J) hmem hshift
    have hrid := Option.some.inj ((S3w.rowFaces_carrier hfz).1.symm.trans hcar)
    have heq := rid_unique hc hj hz hj hy hrid
    subst z
    obtain ⟨_,hleg,_⟩ := row_hit hc hj hy ha hfz htag (fun _ => le_rfl)
    obtain ⟨hpos,_,hnear,hpath⟩ := face_row_hit hc hj hy ha hfz htag hdc
    rw [hpos] at hb'
    exact .inr ⟨hs,rfl,hfz,hpos,hleg,hb'.1,hnear,hpath,g9_prefix hc hi hq hb'.2⟩

/-- An actual same-word reception must be a hit on a nonempty preceding
stretch, and its id is forced by the word's carrier. Self hits are allowed. -/
theorem same_word (hc : c ∈ D8.placements L p x w) (hi : I ∈ c) (hq : q ∈ D4.rows I.recd)
    (hj : J ∈ c) (hy : y ∈ D4.rows J.recd) (hy' : y.1.ch ≠ .stop)
    (hr : q.2.rcv = some y.2.rid) (he : q.2.wd = y.2.wd) :
    I = J ∧ q.2.out = .dstr y.2.wd ∧ I.recd.base.str ≠ [] ∧
      (Sum.inl y.2.rid : ℕ ⊕ ℕ) = (arrowView (rowsOf (D4.placed c) univ)).carrier y.2.wd := by
  have hv := P7.valid_of_placement L p x w hc (List.ne_nil_of_mem hi)
  have hdec := ((of_decide_eq_true (List.mem_filter.mp hc).2).resolve_left
    (List.ne_nil_of_mem hi)).1
  have ht := (rcv_target hv hi hq hj hy hr).1
  have hs := short_of_target hv hi hq ht
  have hi' := ((fields hdec hi hq).1 (by intro h; simp [D4.short,h] at hs)).2
  obtain ⟨hn,hj'⟩ := (fields hdec hj hy).1 hy'
  have hIJ := owner_unique hv hi hj (hi'.symm.trans (he.trans hj'))
  have hview := view_edge hv hi hq hj hy hn hr
  subst J
  obtain ⟨_,_,_,_,_,hids,hsep,_,_,_,_,hconv⟩ := hv.2.2
  have hnd := rowsOf_nodup hids hsep
  have ha := lookupR_of_mem hnd (row_mem hi hq)
  have hb := lookupR_of_mem hnd (row_mem hi hy)
  have hed := lemmaE2 hnd hconv (by simp [arrowView,viewWord,ha,hb,he]) hview
  have hw : (arrowView (rowsOf (D4.placed c) univ)).word (.inl y.2.rid) = y.2.wd :=
    by simp [arrowView,viewWord,hb]
  rw [hw] at hed
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hi
  obtain ⟨hout,hstr⟩ := hv.2.1 i (mem_univ _) q hq ht
  exact ⟨rfl,hout.trans (congrArg OutK.dstr hj'.symm),hstr,hed⟩

/-- The actual matrix receiver is also the one checked by the unshifted
filter. Distinct dart incidences are paired across different words. -/
theorem matrix_pair (hc : c ∈ D8.placements L p x w) (hi : I ∈ c) (hq : q ∈ D4.rows I.recd)
    (hm : q.1.ch = .mat) (hj : J ∈ c) (hy : y ∈ D4.rows J.recd)
    (hr : q.2.rcv = some y.2.rid) :
    q.2.wd ≠ y.2.wd ∧ y.1.ch = .mat ∧
      (∃ a b e, q.1.matIO = some (a,e) ∧ y.1.matIO = some (e,b)) ∧
      D4.unshifted L.block x w q.1.pos y.1.pos (D4.testLeg q.1) (D4.mainLeg y.1) := by
  have hv := P7.valid_of_placement L p x w hc (List.ne_nil_of_mem hi)
  have ht := (rcv_target hv hi hq hj hy hr).1
  obtain ⟨a,b,e,hq',hy'⟩ := matrix_ports hc hi hq hm hj hy hr
  refine ⟨matrix_diff hv hi hq hj hy hm hr,(row_ports hc hj hy e b hy').1,⟨a,b,e,hq',hy'⟩,?_⟩
  obtain ⟨_,_,_,_,hf,_⟩ := hv.2.2
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hi
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hj
  have hmem : (D4.placed c j).base.tmark ∈ (D4.placed c i).base.tgts :=
    List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,(List.of_mem_zip hq).1,ht⟩)
  have h := hf i (mem_univ _) j (mem_univ _) (.inr hmem) q hq ht
  rw [if_pos hm] at h
  obtain ⟨v,hv',hr',hu⟩ := h
  have hj := c.get_mem j
  have he := rid_unique hc hj hv' hj hy (Option.some.inj (hr'.symm.trans hr))
  subst v
  exact hu

/-- A scalar reception by a wall has a shifted test at the exact base
and index selected on its declaration, regardless of its carrier. -/
theorem wall_hit (hc : c ∈ D8.placements L p x w) (hi : I ∈ c) (hq : q ∈ D4.rows I.recd)
    (hd : D4.demand q.1 = true) (hj : J ∈ c) (ht : q.1.tgt = some J.recd.base.tmark)
    (hw : J.recd.base.tkind = .wall) :
    ∃ (a : Key x.V) (D : D4.Declaration x.V) (f : D4.Face x.V) (n : ℕ),
      D4.tagOf x q.1 = some a ∧
      D.faces.zipIdx.find? (fun t => decide (a ∈ t.1.tags)) = some (f,n) ∧
      q.1.wit = some (Nat.pair (D4.baseAt x w a f) n) ∧ D.owner = J.recd.base.tmark ∧
      D.wall = true ∧ D4.shifted x w q.1.pos (D4.mainLeg q.1) (D4.baseAt x w a f) := by
  have hv := P7.valid_of_placement L p x w hc (List.ne_nil_of_mem hi)
  obtain ⟨J',hj',a,D,f,n,hta,hfind,he,hwit,_,howner,_,hwall,hout,_⟩ :=
    selected hc hi hq hd
  have hJJ := owner_unique hv hj' hj (Option.some.inj (he.symm.trans ht))
  subst J'
  have hnow : D.wall = true := by simp [hwall,hw]
  refine ⟨a,D,f,n,hta,hfind,hwit,howner,hnow,?_⟩
  obtain ⟨k,n',hw',test⟩ := scalar_test hc hi hq hd hj he
  obtain ⟨rfl,rfl⟩ := Nat.pair_eq_pair.mp (Option.some.inj (hwit.symm.trans hw'))
  rw [hout,if_pos hnow] at test
  exact test

end CritFPTAS.CA1V2J.P16.P16K3.ReqLand
