import CritFPTAS.CA1V2_P22K_TransitI

/-! # Matching a transported record at the original report (packets.md:106–123)

The current site belongs to the observation, so the issuer on the new path
is exactly the report time. A contour uses the ordered names at each site,
allowing the order between distinct sites to change.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open D5 (Bits)
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
variable {d : ℕ} {L : Plan d} {p : Par} {x : Instc d} {v w : Word d x.t}
  {σ : Equiv.Perm ℕ} {q : D11.Record L p x}

private theorem frame_congr {a b : D11.Names x}
    (hnames : ∀ u : x.V, (a.filter fun z => z.1 == u) = (b.filter fun z => z.1 == u))
    {u : x.V} {need clash : Finset x.V} {tail : Bits} {data : x.V → Bits} :
    D11.frame p x u need clash a tail data = D11.frame p x u need clash b tail data := by
  have sites : (a.map Prod.fst).toFinset = (b.map Prod.fst).toFinset := by
    ext z
    simp only [List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨r,hr,rfl⟩
      have hh : r ∈ a.filter (fun y => y.1 == r.1) := List.mem_filter.mpr ⟨hr,beq_self_eq_true _⟩
      rw [hnames] at hh
      exact ⟨r,(List.mem_filter.mp hh).1,rfl⟩
    · rintro ⟨r,hr,rfl⟩
      have hh : r ∈ b.filter (fun y => y.1 == r.1) := List.mem_filter.mpr ⟨hr,beq_self_eq_true _⟩
      rw [← hnames] at hh
      exact ⟨r,(List.mem_filter.mp hh).1,rfl⟩
  simp only [D11.frame,sites,hnames]

private theorem seen_issuer (hw : x.P.live w) {n : ℕ} {hn : n ≤ x.t} {s : D10.Code d}
    (hp : D11.pieces s = [s]) :
    D11.issuer x w ((D11.seen x (Reports.snap x w n hn s) s).image Prod.fst) = n := by
  have hs := Reports.seen_sub x w hw n hn s s (by simp [hp])
  refine le_antisymm (Finset.sup_le ?_) ?_
  · intro a ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (hs hz)
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    exact (atSite_vertex x w hw ⟨i,Nat.lt_succ_of_le (hi'.trans hn)⟩).le.trans hi'
  · have hmem : D6.vertex x w n ∈ (D11.seen x (Reports.snap x w n hn s) s).image Prod.fst :=
      mem_image_of_mem _ (mem_insert_self _ _)
    exact (atSite_vertex x w hw ⟨n,Nat.lt_succ_of_le hn⟩).ge.trans (Finset.le_sup hmem)

private theorem records_mem (P : Pass L p x v w q σ) {c : D11.Parts x}
    (hc : c ∈ recorded L p x w) (hsub : q.neg ∈ D11.subsets L p x w c)
    (hfoot : (D11.footprints L p x w c q.neg).toFinset =
      (D11.footprints L p x v q.parts q.neg).toFinset)
    : (⟨c,q.neg⟩ : D11.Record L p x) ∈ D11.records L p x w := by
  classical
  have hconn : D11.connected (D11.footprints L p x w c q.neg) := by
    unfold D11.connected
    rw [hfoot]
    exact (Contour.record_data p x L v q P.record).2.2
  refine List.mem_flatMap.mpr ⟨c,hc,List.mem_filterMap.mpr
    ⟨q.neg,mem_toList.mpr hsub,?_⟩⟩
  simp only [if_pos hconn]

private theorem footprint_marks {c : D11.Parts x}
    (hfoot : (D11.footprints L p x w c q.neg).toFinset =
      (D11.footprints L p x v q.parts q.neg).toFinset)
    : D11.marks L p x w ⟨c,q.neg⟩ = D11.marks L p x v q := by
  ext u
  have he (A : Finset x.V) : A ∈ D11.footprints L p x w c q.neg ↔
      A ∈ D11.footprints L p x v q.parts q.neg := by
    rw [← List.mem_toFinset,hfoot,List.mem_toFinset]
  simp only [D11.marks,List.mem_toFinset,List.mem_flatMap,he]

private theorem code_frame (r : D11.Record L p x) :
    D11.recordCode L p x w r =
    D11.frame p x (D6.vertex x w (D11.issuer x w (D11.required L p x w r.parts r.neg)))
      (D11.required L p x w r.parts r.neg) (D11.marks L p x w r)
      (Dictionary.namesOf L p x w r) (Dictionary.tailOf L p x w r)
      (D11.details x w r.parts) := rfl

private theorem code_match {g : D11.Context x} {s : D10.Code d}
    (hq : q ∈ D11.matching L p x v g s) {c : D11.Parts x}
    (hi : D6.vertex x w (D11.issuer x w (D11.required L p x w c q.neg)) = g.site)
    (hgrade : D8.zGrade c = D8.zGrade q.parts)
    (hreq : D11.required L p x w c q.neg = D11.required L p x v q.parts q.neg)
    (hfoot : (D11.footprints L p x w c q.neg).toFinset =
      (D11.footprints L p x v q.parts q.neg).toFinset)
    (hdem : D11.demands L p x w ⟨c,q.neg⟩ = D11.demands L p x v q)
    (hdata : ∀ u, D11.details x w c u = D11.details x v q.parts u ∧
      (((D11.baseReads L x w c).map (Dictionary.readLabel x w)).filter fun a => a.1 == u) =
      (((D11.baseReads L x v q.parts).map (Dictionary.readLabel x v)).filter fun a => a.1 == u)) :
    D11.recordCode L p x w ⟨c,q.neg⟩ = some s := by
  have hmarks := footprint_marks (q := q) hfoot
  have hnames (u : x.V) :
      ((Dictionary.namesOf L p x w ⟨c,q.neg⟩).filter fun a => a.1 == u) =
      ((Dictionary.namesOf L p x v q).filter fun a => a.1 == u) := by
    simp only [Dictionary.namesOf,hdem,List.filter_append,(hdata u).2]
  have htail : Dictionary.tailOf L p x w ⟨c,q.neg⟩ = Dictionary.tailOf L p x v q := by
    simp only [Dictionary.tailOf,hdem,hgrade]
  have hdetails : D11.details x w c = D11.details x v q.parts := funext fun u => (hdata u).1
  rw [code_frame]
  dsimp only
  rw [hi,hreq,hmarks,htail,hdetails,frame_congr hnames]
  exact Dictionary.frame_of_match L p x v _ _ _ hq

/-- If the transported parts pass the correction and observation tests, their
site data determine the same contour and hence the same matching piece. -/
theorem matching_record (P : Pass L p x v w q σ)
    {n : ℕ} {hn : n ≤ x.t} {s : D10.Code d} (hp : D11.pieces s = [s])
    (hq : q ∈ D11.matching L p x v (Reports.snap x w n hn s) s) {c : D11.Parts x}
    (hc : c ∈ recorded L p x w) (hsub : q.neg ∈ D11.subsets L p x w c)
    (hgrade : D8.zGrade c = D8.zGrade q.parts)
    (hreq : D11.required L p x w c q.neg = D11.required L p x v q.parts q.neg)
    (hfoot : (D11.footprints L p x w c q.neg).toFinset =
      (D11.footprints L p x v q.parts q.neg).toFinset)
    (hdem : D11.demands L p x w ⟨c,q.neg⟩ = D11.demands L p x v q)
    (hdata : ∀ u, D11.details x w c u = D11.details x v q.parts u ∧
      (((D11.baseReads L x w c).map (Dictionary.readLabel x w)).filter fun a => a.1 == u) =
      (((D11.baseReads L x v q.parts).map (Dictionary.readLabel x v)).filter fun a => a.1 == u)) :
    (⟨c,q.neg⟩ : D11.Record L p x) ∈ D11.matching L p x w (Reports.snap x w n hn s) s := by
  classical
  have hrec := records_mem P hc hsub hfoot
  obtain ⟨_,_,hu,_,_⟩ := of_decide_eq_true (List.mem_filter.mp hq).2
  have hi := seen_issuer (hn := hn) P.liveW hp
  rw [hu,← hreq] at hi
  refine List.mem_filter.mpr ⟨hrec,decide_eq_true ⟨hi,rfl,hu.trans hreq.symm,
    Reports.seen_sub x w P.liveW n hn s s (by simp [hp]),?_⟩⟩
  exact code_match hq (congrArg (D6.vertex x w) hi) hgrade hreq hfoot hdem hdata

#print axioms matching_record
end CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
end
