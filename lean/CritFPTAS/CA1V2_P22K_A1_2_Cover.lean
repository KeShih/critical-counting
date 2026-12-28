import CritFPTAS.CA1V2_P22K_A1_2_Factors

/-!
# CA-1 v2, P22K-A1_2. The cover factor of jet twins

Status report: `scratch/p7k-status/P22-A1_2.md`.

`D8.coverFactor` reads the part only through `D5.tags`, i.e. the demanded and offered key sets
of `D4.declarations`. These are physical (`D4.physicalSet` of graph balls and of path vertices),
so the tag lists of two jet twins agree as soon as the path vertices at the times read agree
at offset `k`. The times read are the stretch range, the fixed and attached spans of a wall
terminal, the row positions and the terminal span (`CoverLocal`); all of them lie in the
window of `window_vertex`.

Proved here:
* `declTags_eq`: equality of the tag lists of the declarations of two shifted records, under
  vertex agreement on the times read (pure computation, no dictionary);
* `facCover_of_local : CoverLocalAll → FacCover`, where `CoverLocalAll` states the structural
  containments for every part of a record (proved for the pad clauses; see below).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open D10 (Trial Code)
open ConcreteC (vEnc vDec)
open SC.Phi.N.lemmaB_inj_aux (shR shR_s shR_e shI shW)
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

section Faces
variable {d : ℕ} (L : Plan d) (x : Instc d) (a b : Word d x.t) (k : ℕ)

private theorem range'_shift {β : Type*} (f g : ℕ → β) (i n : ℕ)
    (h : ∀ m < n, f (i + k + m) = g (i + m)) :
    (List.range' (i + k) n).map f = (List.range' i n).map g := by
  rw [List.range'_eq_map_range,List.range'_eq_map_range,List.map_map,List.map_map]
  exact List.map_congr_left fun m hm => h m (List.mem_range.mp hm)

theorem strSet_shift (D₀ : ℕ) (i₁ j' : ℕ)
    (hv : ∀ m, i₁ - 1 ≤ m → m ≤ j' → SCB25.bareVtx x.P b (m + k) = SCB25.bareVtx x.P a m)
    (h0 : k = 0 ∨ 1 ≤ i₁) :
    SC.Cover.strSet x.P.GS D₀ (SCB25.bareVtx x.P b) (i₁ + k) (j' + k) =
      SC.Cover.strSet x.P.GS D₀ (SCB25.bareVtx x.P a) i₁ j' := by
  classical
  unfold SC.Cover.strSet
  congr 1
  · rw [show j' + k + 1 - (i₁ + k) = j' + 1 - i₁ by omega]
    congr 1
    refine range'_shift k _ _ _ _ fun m hm => ?_
    rw [show i₁ + k + m = (i₁ + m) + k by omega]
    exact hv _ (by omega) (by omega)
  · have hI : Finset.Ico (i₁ + k) (j' + k) = (Finset.Ico i₁ j').image (· + k) := by
      ext z
      simp only [Finset.mem_Ico,Finset.mem_image]
      constructor
      · intro hz
        exact ⟨z - k,by omega,by omega⟩
      · rintro ⟨y,hy,rfl⟩
        omega
    rw [hI,Finset.image_biUnion]
    apply Finset.biUnion_congr rfl
    intro m hm
    have hm' := Finset.mem_Ico.mp hm
    ext y
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    rw [hv m (by omega) (by omega),show m + k + 1 = (m + 1) + k by omega,
      hv (m+1) (by omega) (by omega)]
    by_cases hm0 : m = 0
    · have hk0 : k = 0 := by omega
      subst hk0
      simp [hm0]
    · rw [show m + k - 1 = (m - 1) + k by omega,hv (m-1) (by omega) (by omega)]
      simp [hm0]

theorem stretchFaces_tags (rcv rcv' : Option ℕ) (i j : ℕ)
    (hv : ∀ m, i - 1 ≤ m → m ≤ j → SCB25.bareVtx x.P b (m + k) = SCB25.bareVtx x.P a m)
    (h0 : k = 0 ∨ 1 ≤ i) :
    (D4.stretchFaces L x b rcv' (i + k) (j + k)).map D4.Face.tags =
      (D4.stretchFaces L x a rcv i j).map D4.Face.tags := by
  unfold D4.stretchFaces
  simp only [List.map_append,List.map_map]
  congr 1
  · rw [show j + k + 1 - (i + k) = j + 1 - i by omega]
    refine range'_shift k _ _ _ _ fun m hm => ?_
    simp only [Function.comp]
    rw [show i + k + m = (i + m) + k by omega,hv _ (by omega) (by omega)]
  · rw [show j + k - (i + k) = j - i by omega]
    refine range'_shift k _ _ _ _ fun m hm => ?_
    simp only [Function.comp]
    rw [show i + k + m = (i + m) + k by omega,show i + m + k + 1 = (i + m + 1) + k by omega,
      strSet_shift x a b k _ (i + m) (i + m + 1) (fun m' h1 h2 => hv m' (by omega) (by omega))
        (by omega)]

theorem stars_tags (rcv rcv' : Option ℕ) (z : ℕ × ℕ)
    (hv : ∀ m, z.1 ≤ m → m ≤ z.2 → SCB25.bareVtx x.P b (m + k) = SCB25.bareVtx x.P a m) :
    (D4.stars x b rcv' (z.1 + k, z.2 + k)).map D4.Face.tags =
      (D4.stars x a rcv z).map D4.Face.tags := by
  unfold D4.stars
  simp only [List.map_map]
  rw [show z.2 + k + 1 - (z.1 + k) = z.2 + 1 - z.1 by omega]
  refine range'_shift k _ _ _ _ fun m hm => ?_
  simp only [Function.comp]
  rw [show z.1 + k + m = (z.1 + m) + k by omega,hv _ (by omega) (by omega)]

/-- The faces of a row read the row only through its core fields and the path vertex at its
position. -/
theorem rowFaces_tags (q q' : D4.Inc d) (hq : rowCore q'.1 = rowCore (rowShift k q.1))
    (hv : SCB25.bareVtx x.P b (q.1.pos + k) = SCB25.bareVtx x.P a q.1.pos) :
    (D4.rowFaces L x b q').map D4.Face.tags = (D4.rowFaces L x a q).map D4.Face.tags := by
  have hch : q'.1.ch = q.1.ch := (congrArg RowD.ch hq :)
  have hlegs : q'.1.legs = q.1.legs := (congrArg RowD.legs hq :)
  have hio : q'.1.matIO = q.1.matIO := (congrArg RowD.matIO hq :)
  have hsite : q'.1.site = q.1.site := (congrArg RowD.site hq :)
  have hph : q'.1.phase = q.1.phase := (congrArg RowD.phase hq :)
  have hpos : q'.1.pos = q.1.pos + k := (congrArg RowD.pos hq :)
  have htag : D4.tagOf x q'.1 = D4.tagOf x q.1 := by
    unfold D4.tagOf
    rw [hch,hsite,hph]
  unfold D4.rowFaces
  simp only [hch,hlegs,hio,htag,hpos,hv]
  cases q.1.ch <;> simp [List.map_flatMap,List.map_map,Function.comp_def,Option.toList_map]

end Faces

section Declarations
variable {d : ℕ} (L : Plan d) (x : Instc d) (a b : Word d x.t) (k : ℕ)

/-- The tags of a declaration read only its faces' tags and its demands. -/
theorem decl_tags_congr {D D' : D4.Declaration x.V} (hf : D'.faces.map D4.Face.tags = D.faces.map D4.Face.tags)
    (hd : D'.demands = D.demands) : D'.tags = D.tags := by
  simp only [D4.Declaration.tags,D4.Declaration.whole,hf,hd]

/-- Structural data relating two shifted records and replays, as read by the declarations. -/
structure DeclShift (hI hJ : CA2.Replay d x.t) (RI RJ : IRec2 d) : Prop where
  mark : RJ.base.tmark = RI.base.tmark + k
  kind : RJ.base.tkind = RI.base.tkind
  piv : RJ.base.strPiv = RI.base.strPiv.map (· + k)
  term : RJ.base.term = shR k RI.base.term
  rows : (D4.rows RJ).map (fun q => rowCore q.1) = (D4.rows RI).map (fun q => rowCore (rowShift k q.1))
  tagRows : RJ.base.rows.filterMap (D4.tagOf x) = RI.base.rows.filterMap (D4.tagOf x)
  fixed : hJ.fixed = hI.fixed.map (spanShift k)
  terminal : (∃ f e f' e' att, D4.terminal hI = .ob f e att ∧
      D4.terminal hJ = .ob f' e' (att.map (shR k))) ∨
    (∃ u u', D4.terminal hI = .wd u ∧ D4.terminal hJ = .wd u')

/-- The times read by the declarations, with the vertex agreement there. -/
structure DeclReads (hI : CA2.Replay d x.t) (RI : IRec2 d) : Prop where
  stretch : ∀ i ∈ RI.base.strPiv.head?, (k = 0 ∨ 1 ≤ i) ∧ ∀ m, i - 1 ≤ m → m ≤ RI.base.tmark →
    SCB25.bareVtx x.P b (m + k) = SCB25.bareVtx x.P a m
  fixed : ∀ z ∈ hI.fixed, ∀ m, z.1 ≤ m → m ≤ z.2 →
    SCB25.bareVtx x.P b (m + k) = SCB25.bareVtx x.P a m
  att : ∀ f e att, D4.terminal hI = .ob f e att → ∀ r ∈ att, ∀ m, r.s ≤ m → m ≤ r.e →
    SCB25.bareVtx x.P b (m + k) = SCB25.bareVtx x.P a m
  rows : ∀ q ∈ D4.rows RI, SCB25.bareVtx x.P b (q.1.pos + k) = SCB25.bareVtx x.P a q.1.pos
  term : ∀ m, RI.base.term.s ≤ m → m ≤ RI.base.term.e →
    SCB25.bareVtx x.P b (m + k) = SCB25.bareVtx x.P a m

private theorem flatMap_rowFaces : ∀ (l₁ l₂ : List (D4.Inc d)),
    l₁.map (fun q => rowCore q.1) = l₂.map (fun q => rowCore (rowShift k q.1)) →
    (∀ q ∈ l₂, SCB25.bareVtx x.P b (q.1.pos + k) = SCB25.bareVtx x.P a q.1.pos) →
    l₁.flatMap (fun q => (D4.rowFaces L x b q).map D4.Face.tags) =
      l₂.flatMap (fun q => (D4.rowFaces L x a q).map D4.Face.tags)
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | q' :: qs', q :: qs, h, hv => by
    simp only [List.map_cons,List.cons.injEq] at h
    rw [List.flatMap_cons,List.flatMap_cons,
      rowFaces_tags L x a b k q q' h.1 (hv q List.mem_cons_self),
      flatMap_rowFaces qs' qs h.2 fun z hz => hv z (List.mem_cons_of_mem _ hz)]

theorem terminalFaces_tags (RI RJ : IRec2 d)
    (hk : RJ.base.tkind = RI.base.tkind) (ht : RJ.base.term = shR k RI.base.term)
    (hr : (D4.rows RJ).map (fun q => rowCore q.1) =
      (D4.rows RI).map (fun q => rowCore (rowShift k q.1)))
    (hv : ∀ q ∈ D4.rows RI, SCB25.bareVtx x.P b (q.1.pos + k) = SCB25.bareVtx x.P a q.1.pos)
    (hs : ∀ m, RI.base.term.s ≤ m → m ≤ RI.base.term.e →
      SCB25.bareVtx x.P b (m + k) = SCB25.bareVtx x.P a m) :
    (D4.terminalFaces L x b RJ).map D4.Face.tags = (D4.terminalFaces L x a RI).map D4.Face.tags := by
  unfold D4.terminalFaces
  simp only [List.map_append,List.map_flatMap]
  congr 1
  · exact flatMap_rowFaces L x a b k _ _ hr hv
  · rw [hk,ht]
    cases RI.base.tkind <;> simp only [shR_s,shR_e] <;> first | rfl |
      exact stars_tags x a b k _ _ (RI.base.term.s,RI.base.term.e) hs

/-- **Tag lists of shifted declarations.** -/
theorem declTags_eq (hI hJ : CA2.Replay d x.t) (RI RJ : IRec2 d)
    (hs : DeclShift x k hI hJ RI RJ) (hr : DeclReads x a b k hI RI) :
    (D4.declarations L x b hJ RJ).map D4.Declaration.tags =
      (D4.declarations L x a hI RI).map D4.Declaration.tags := by
  unfold D4.declarations
  simp only [List.map_append]
  congr 1
  · rw [hs.piv]
    cases hp : RI.base.strPiv with
    | nil => rfl
    | cons i is =>
      obtain ⟨h0,hv⟩ := hr.stretch i (by simp [hp])
      simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true]
      apply decl_tags_congr
      · rw [hs.mark]
        exact stretchFaces_tags L x a b k _ _ i RI.base.tmark hv h0
      · rfl
  · rcases hs.terminal with ⟨f,e,f',e',att,h1,h2⟩|⟨u,u',h1,h2⟩
    · rw [h1,h2]
      simp only [List.map_map,hs.fixed]
      let sp : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun z => (z.1, z.2.1 + k, z.2.2 + k)
      have e1 : List.map ((fun z => ((2 : ℕ), z)) ∘ spanShift k) hI.fixed ++
          List.map ((fun r : SC.Phi.Rec d => ((3 : ℕ), r.s, r.e)) ∘ shR k) att =
          (List.map (fun z => ((2 : ℕ), z)) hI.fixed ++
            List.map (fun r : SC.Phi.Rec d => ((3 : ℕ), r.s, r.e)) att).map sp := by
        simp only [List.map_append,List.map_map]
        rfl
      rw [e1,List.zipIdx_map,List.map_map]
      apply List.map_congr_left
      rintro ⟨⟨kind,z⟩,n⟩ hm
      have hz := List.fst_mem_of_mem_zipIdx hm
      simp only [Function.comp,Prod.map,id]
      apply decl_tags_congr
      swap
      · rfl
      change (D4.stars x b none (z.1 + k, z.2 + k)).map D4.Face.tags =
        (D4.stars x a none z).map D4.Face.tags
      apply stars_tags x a b k
      rcases List.mem_append.mp hz with hz|hz
      · obtain ⟨y,hy,he⟩ := List.mem_map.mp hz
        cases he
        exact hr.fixed z hy
      · obtain ⟨y,hy,he⟩ := List.mem_map.mp hz
        simp only [Prod.mk.injEq] at he
        obtain ⟨-,rfl⟩ := he
        exact hr.att f e att h1 y hy
    · rw [h1,h2]
      simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true]
      apply decl_tags_congr
      · exact terminalFaces_tags L x a b k RI RJ hs.kind hs.term hs.rows hr.rows hr.term
      · simp only [hs.tagRows]

end Declarations

/-! ## From jet twins and the window to the tag lists -/

section Twins
variable {d : ℕ} (x : Instc d) (k : ℕ)

theorem tagOf_core (r : RowD) : D4.tagOf x (rowCore r) = D4.tagOf x r := rfl
theorem tagOf_shift (r : RowD) : D4.tagOf x (rowShift k r) = D4.tagOf x r := rfl

/-- The declaration data of a jet twin are those of its source, moved by `k`. -/
theorem declShift_of_twin {I J : CA2.Part d x.t} (ht : JetTwin k I J) :
    DeclShift x k I.hist J.hist I.recd J.recd := by
  have hr := ht.recd
  have hb := congrArg IRec2.base hr
  refine ⟨(congrArg IRec.tmark hb :), (congrArg IRec.tkind hb :), (congrArg IRec.strPiv hb :),
    (congrArg IRec.term hb :), ?_, ?_, ht.fixed, ?_⟩
  · have e := congrArg (fun R => (D4.rows R).map Prod.fst) hr
    simp only [rows_core,rows_shift,List.map_map] at e
    exact e
  · have e := congrArg (fun R : IRec2 d => R.base.rows.filterMap (D4.tagOf x)) hr
    simp only [recdCore,recdShift,irecShift,List.filterMap_map] at e
    exact e
  · unfold D4.terminal
    rw [ht.work]
    cases hw : I.hist.work.getLast? with
    | none =>
      rw [List.getLast?_map,hw]
      exact Or.inl ⟨0,0,0,0,[],rfl,rfl⟩
    | some y =>
      rw [List.getLast?_map,hw]
      cases y with
      | ob f e att => exact Or.inl ⟨f,e,f+k,e+k,att,rfl,rfl⟩
      | wd u => exact Or.inr ⟨u,shW k u,rfl,rfl⟩

end Twins

section Local
variable {d : ℕ} (L : Plan d) (x : Instc d)

/-- The times read by the declarations of a part lie in `[first-1, last+g-1] ∩ [0,t]`. -/
structure CoverLocal (I : CA2.Part d x.t) : Prop where
  piv : ∀ i ∈ I.recd.base.strPiv.head?, I.recd.base.first - 1 ≤ i
  mark : I.recd.base.tmark ≤ I.recd.base.last + L.block.g - 1
  fixed : ∀ z ∈ I.hist.fixed, I.recd.base.first ≤ z.1 ∧ z.2 ≤ I.recd.base.last
  att : ∀ f e att, D4.terminal I.hist = .ob f e att → ∀ r ∈ att,
    I.recd.base.first ≤ r.s ∧ r.e ≤ I.recd.base.last
  rows : ∀ q ∈ D4.rows I.recd, I.recd.base.first - 1 ≤ q.1.pos ∧
    q.1.pos ≤ I.recd.base.last + L.block.g - 1
  term : I.recd.base.first ≤ I.recd.base.term.s
  last : I.recd.base.last ≤ x.t

end Local

/-- **CoverLocalAll** (structural, open): every part of a record satisfies `CoverLocal`. -/
def CoverLocalAll : Prop :=
  ∀ {d : ℕ} (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t) (q : D11.Record L p x),
    1 ≤ p.R → 2 ≤ L.block.g → q ∈ D11.records L p x w → ∀ I ∈ q.parts, CoverLocal L x I

/-- With `k > 0` the window of an anchored part avoids time `0`. -/
theorem lo_pos {d : ℕ} (L : Plan d) (p : Par) (x : Instc d) (hg : 1 ≤ L.block.g)
    {a b : Word d x.t} (ha : x.P.live a) (hb : x.P.live b)
    {g : D11.Context x} {s : Code d} {q r : D11.Record L p x}
    (hq : q ∈ D11.matching L p x a g s) (hr : r ∈ D11.matching L p x b g s)
    {I : CA2.Part d x.t} (hI : I ∈ q.parts) {k : ℕ} (hk : Anchored x a b I k) (h0 : 0 < k) :
    1 ≤ lo L I := by
  by_contra hl
  have hl0 : lo L I = 0 := by omega
  have hw := window_raw L p x hg ha hb hq hr hI hk (τ := lo L I) le_rfl
    (by
      have hwf := wf4_of_records L p x hg (records_of_matching L p x hq) hI
      unfold lo hi
      have := hwf.2.2.1
      have := hwf.last_le hg
      apply le_min <;> omega)
  rw [hl0] at hw
  have := (Dictionary.left_edge x b a hw.2).mp rfl
  omega

/-- **FacCover from structural locality.** -/
theorem facCover_of_local (hloc : CoverLocalAll) : FacCover := by
  intro d m hd Q ε h p x u a b I J k H
  obtain ⟨hx,ha,hb,⟨w,v,n,hn,s,tr,-,-,-,-,-,-,-,-,-,⟨q,hqm,hI⟩,⟨r,hrm,hJ⟩⟩,hk,ht,-⟩ := H
  have hg : 2 ≤ (plan hd Q ε h).block.g := (show 2 ≤ 6 by decide).trans (le_max_left _ _)
  have hrec := records_of_matching _ p x hqm
  have hl := hloc _ p x a q hx.1 hg hrec I hI
  have hwf := wf4_of_records _ p x (by omega) hrec hI
  have hfl : I.recd.base.first ≤ I.recd.base.last := hwf.2.2.1
  have hgg : (plan hd Q ε h).block.toV1.g = (plan hd Q ε h).block.g := rfl
  have hv : ∀ τ, I.recd.base.first - 2 ≤ τ → τ ≤ I.recd.base.last + (plan hd Q ε h).block.g - 1 →
      SCB25.bareVtx x.P b (τ + k) = SCB25.bareVtx x.P a τ := by
    intro τ h1 h2
    by_cases ht : τ ≤ x.t
    · exact window_vertex _ p x (by omega) ha hb hqm hrm hI hk (by unfold lo; omega)
        (by unfold hi; apply le_min <;> omega)
    · simp only [SCB25.bareVtx,dif_neg ht,dif_neg (show ¬ τ + k ≤ x.t by omega)]
  have hreads : DeclReads x a b k I.hist I.recd := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro i hi
      have hpi := hl.piv i hi
      refine ⟨?_,fun m h1 h2 => hv m (by omega) (by have := hl.mark; omega)⟩
      by_cases hk0 : k = 0
      · exact Or.inl hk0
      · right
        have := lo_pos _ p x (by omega) ha hb hqm hrm hI hk (by omega)
        unfold lo at this
        omega
    · intro z hz m h1 h2
      have := hl.fixed z hz
      exact hv m (by omega) (by omega)
    · intro f e att he r hr' m h1 h2
      have := hl.att f e att he r hr'
      exact hv m (by omega) (by omega)
    · intro q' hq'
      have := hl.rows q' hq'
      exact hv _ (by omega) (by omega)
    · intro m h1 h2
      have := hl.term
      have hte : I.recd.base.term.e = I.recd.base.last := rfl
      exact hv m (by omega) (by omega)
  have htags := declTags_eq (plan hd Q ε h) x a b k I.hist J.hist I.recd J.recd
    (declShift_of_twin x k ht) hreads
  unfold D8.coverFactor tags D4.tagSets
  rw [htags]

#print axioms declTags_eq
#print axioms facCover_of_local

end CritFPTAS.CA1V2J.P22.K.A1.P2
end
