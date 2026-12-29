import CritFPTAS.CA1V2_P22K_TransitFirst
import CritFPTAS.CA1V2_P22K_TransitClock
import CritFPTAS.CA1V2_P22K_A2_2b2_cx_Merge

/-! # P22. Retiming both geometric cap thresholds

Compare all far tests through the reach of a row, using the two tested
radii on each side. This recovers both lists of radii, including the
predecessor of the first failure. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
open Finset AH ReadoutAsm CA2 SC.Phi D11
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {d : ℕ} {L : Plan d} {p : Par} {x : Instc d}
  {v w : Word d x.t} {q : D11.Record L p x} {σ : Equiv.Perm ℕ}

private theorem boundary_eq {V : Type} [DecidableEq V] {U : ℕ → Finset V} {H : ℕ}
    {F G : Finset V}
    (h : ∀ k, 1 ≤ k → k ≤ H → (Disjoint (U k) F ↔ Disjoint (U k) G)) :
    Dictionary.boundary U H F = Dictionary.boundary U H G := by
  have hh : (List.range' 1 H).find? (fun k => !decide (Disjoint (U k) F)) =
      (List.range' 1 H).find? (fun k => !decide (Disjoint (U k) G)) := by
    apply List.find?_congr rfl
    intro k hk
    obtain ⟨j,hj,rfl⟩ := List.mem_range'.mp hk
    simp only [Nat.one_mul]
    simp only [h (1+j) (by omega) (by omega)]
  unfold Dictionary.boundary
  rw [hh]

variable (P : Pass L p x v w q σ)
include P

theorem Pass.cap_transport {i H : ℕ} (hi : i ≤ x.t)
    (hu : sites x v (D11.band x.t i H) ⊆ D11.required L p x v q.parts q.neg)
    (ha : capClaims x v i H ⊆ claims L p x v q.parts q.neg) :
    (capClaims x v i H).map (retime σ) = capClaims x w (σ i) H := by
  have hu' : i ∈ D11.band x.t i H := mem_Icc.mpr (by omega)
  obtain ⟨hj,he⟩ := P.clock i hi (hu (mem_image_of_mem _ hu'))
  have hv : D6.vertex x v i = D6.vertex x w (σ i) := congrArg Prod.fst he
  have hF : Dictionary.far x v i H = Dictionary.far x w (σ i) H := by
    funext k
    unfold Dictionary.far
    rw [hv, Dictionary.Aligned.sites_eq x w v
      (Dictionary.aligned_band x w v P.liveW P.liveV P.agree hi hj hu hv)]
  have ht := Dictionary.far_tests L p x w v P.liveW P.liveV q P.agree P.verdict hi hj hv ha
  have hfull := boundary_eq (H := H) fun k hk hk' => (ht k hk hk').1
  have hpast := boundary_eq (H := H) fun k hk hk' => (ht k hk hk').2
  rw [Dictionary.capClaims_eq] at ha
  rw [Dictionary.capClaims_eq,Dictionary.capClaims_eq,← hF,← hfull,← hpast]
  rw [List.map_append,List.map_map,List.map_map]
  congr 1
  · apply List.map_congr_left
    intro k hk
    exact P.first_transport hv (ha (List.mem_append_left _ (List.mem_map.mpr ⟨k,hk,rfl⟩)))
  · rw [hv]
    rfl

end CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
end


/-! # P22. Locality of the full required set and its subfamilies

The clock of the whole record also works on a subfamily. In particular,
the required sites of a single part can be compared before evaluating
the connectivity of the target record. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
open Finset AH ReadoutAsm CA2 SC.Phi D11
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {d : ℕ} {L : Plan d} {p : Par} {x : Instc d}
  {v w : Word d x.t} {q : D11.Record L p x} {σ : Equiv.Perm ℕ}
  {u b : D11.Parts x} {T : D11.Signs L p x}

private theorem map_finite {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → β) (l : List α) :
    (l.map f).toFinset = l.toFinset.image f := by
  ext z
  simp

/-- Core times contributed by the parts before adjoining sign pads. -/
def partRaw (L : Plan d) (x : Instc d) (u : D11.Parts x) : Finset ℕ :=
  (u.flatMap fun I => (D11.raw L x I).toList).toFinset

def partExtra (L : Plan d) (x : Instc d) (I : Part d x.t) : List ℕ :=
  I.recd.base.rows.flatMap fun r => (D11.rowBand L x I.recd r).toList

def partQueries (L : Plan d) (x : Instc d) (v : Word d x.t) (I : Part d x.t) :
    List (Claim x.V) :=
  (D4.rows I.recd).flatMap (D11.rowClaims L x v I.recd)

private theorem margin_sub (h : u ⊆ q.parts) (hT : T ⊆ q.neg) :
    margin L p x v u T ⊆ margin L p x v q.parts q.neg := by
  intro z hz
  obtain ⟨i,hi,hz⟩ := mem_biUnion.mp hz
  refine mem_biUnion.mpr ⟨i,?_,hz⟩
  rcases mem_union.mp hi with hm | hm
  · obtain ⟨I,hI,hm⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hm)
    exact mem_union_left _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨I,h hI,hm⟩))
  · obtain ⟨a,ha,hm⟩ := mem_biUnion.mp hm
    exact mem_union_right _ (mem_biUnion.mpr ⟨a,hT ha,hm⟩)

private theorem claims_sub (h : u ⊆ q.parts) (hT : T ⊆ q.neg) :
    claims L p x v u T ⊆ claims L p x v q.parts q.neg := by
  intro z hz
  rcases List.mem_append.mp hz with hm | hm
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    exact List.mem_append_left _ (List.mem_map.mpr
      ⟨i,mem_toList.mpr (margin_sub (v := v) h hT (mem_toList.mp hi)),rfl⟩)
  · obtain ⟨I,hI,hm⟩ := List.mem_flatMap.mp hm
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨I,h hI,hm⟩)

private theorem margin_required (h : u ⊆ q.parts) (hT : T ⊆ q.neg) :
    sites x v (margin L p x v u T) ⊆ D11.required L p x v q.parts q.neg := by
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  exact mem_union_left _ (mem_image_of_mem _ (mem_union_left _ (mem_union_left _
    (margin_sub (v := v) h hT hi))))

variable (P : Pass L p x v w q σ)
include P

theorem Pass.sites_transport {A B : Finset ℕ} (he : A.image σ = B)
    (ht : A ⊆ range (x.t+1)) (hu : sites x v A ⊆ D11.required L p x v q.parts q.neg) :
    sites x v A = sites x w B := by
  unfold sites
  rw [← he,image_image]
  apply image_congr
  intro i hi
  exact congrArg Prod.fst (P.clock i (Nat.le_of_lt_succ (mem_range.mp (ht hi)))
    (hu (mem_image_of_mem _ hi))).2

private theorem Pass.margin_transport (h : u ⊆ q.parts) (hT : T ⊆ q.neg)
    (hp : ∀ a ∈ T, D11.pad x w a.val = (D11.pad x v a.val).image σ)
    (hraw : (partRaw L x u).image σ = partRaw L x b)
    (ht : partRaw L x u ⊆ range (x.t+1)) :
    (margin L p x v u T).image σ = margin L p x w b T := by
  have hcore : (core L p x v u T).image σ = core L p x w b T := by
    unfold core
    rw [image_union,biUnion_image]
    exact congrArg₂ (· ∪ ·) hraw (biUnion_congr rfl fun a ha => (hp a ha).symm)
  unfold margin
  rw [biUnion_image,← hcore,image_biUnion]
  apply biUnion_congr rfl
  intro i hi
  have hit : i ≤ x.t := by
    apply Nat.le_of_lt_succ
    apply mem_range.mp
    rcases mem_union.mp hi with hm | hm
    · exact ht hm
    · obtain ⟨a,ha,hi⟩ := mem_biUnion.mp hm
      exact (Dictionary.aligned_pad L p x w v P.liveW P.liveV q
        P.record P.agree P.sign a (hT ha)).2.1 hi
  apply P.band hit
  intro z hz
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
  exact margin_required h hT (mem_image_of_mem _ (mem_biUnion.mpr ⟨i,hi,hj⟩))

private theorem Pass.claims_transport (h : u ⊆ q.parts) (hT : T ⊆ q.neg)
    (hm : (margin L p x v u T).image σ = margin L p x w b T)
    (hrow : (u.flatMap (partQueries L x v)).toFinset.image (retime σ) =
        (b.flatMap (partQueries L x w)).toFinset) :
    (claims L p x v u T).toFinset.image (retime σ) = (claims L p x w b T).toFinset := by
  simp only [claims,List.toFinset_append,image_union,map_finite,toList_toFinset]
  refine congrArg₂ (· ∪ ·) ?_ hrow
  rw [← hm,image_image,image_image]
  apply image_congr
  intro i hi
  obtain ⟨_,_,hband⟩ := mem_biUnion.mp hi
  have ht := (mem_Icc.mp hband).2.trans (min_le_left _ _)
  have he := (P.clock i ht (margin_required h hT (mem_image_of_mem _ hi))).2
  obtain ⟨h₁,h₂⟩ := Dictionary.star_eq L p x w v P.liveW q P.agree P.verdict
    (margin_sub h hT hi) he
  change Claim.mk (σ i) (starClaim x v i).test (starClaim x v i).positive = _
  rw [h₁,h₂]
  rfl

omit P in
private theorem flat_set {α β : Type} [DecidableEq α] [DecidableEq β] (l : List α)
    (f : α → Finset β) :
    (l.flatMap fun a => (f a).toList).toFinset = l.toFinset.biUnion f := by
  ext z
  simp

/-- Recover the physical requirements and probes of any matching subfamily,
including the singleton subfamilies used by the footprint test. -/
theorem Pass.sites_and_tests (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (h : u ⊆ q.parts) (hT : T ⊆ q.neg)
    (hp : ∀ a ∈ T, D11.pad x w a.val = (D11.pad x v a.val).image σ)
    (hraw : (partRaw L x u).image σ = partRaw L x b)
    (ht : partRaw L x u ⊆ range (x.t+1))
    (hextra : (u.flatMap (partExtra L x)).toFinset.image σ =
        (b.flatMap (partExtra L x)).toFinset)
    (hrow : (u.flatMap (partQueries L x v)).toFinset.image (retime σ) =
        (b.flatMap (partQueries L x w)).toFinset) :
    D11.required L p x v u T = D11.required L p x w b T ∧
    ((claims L p x v u T).map Claim.test).toFinset =
      ((claims L p x w b T).map Claim.test).toFinset := by
  have hm := P.margin_transport h hT hp hraw ht
  have hc := P.claims_transport h hT hm hrow
  have htst := congrArg (Finset.image Claim.test) hc
  rw [image_image] at htst
  refine ⟨?_,by rw [map_finite,map_finite]; exact htst⟩
  let window := fun a : Claim x.V => D11.band x.t a.anchor a.test.width
  have hwins : ((claims L p x v u T).toFinset.biUnion window).image σ =
      (claims L p x w b T).toFinset.biUnion window := by
    rw [biUnion_image,← hc,image_biUnion]
    apply biUnion_congr rfl
    intro a ha
    have ha' := claims_sub h hT (List.mem_toFinset.mp ha)
    have hat := (Dictionary.claim_anchor L p x v hr hg q P.record a ha').1
    apply P.band hat
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact mem_union_left _ (mem_image_of_mem _ (mem_union_left _ (mem_union_right _
      (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨a,ha',mem_toList.mpr hi⟩)))))
  unfold D11.required
  dsimp only
  rw [flat_set _ window,flat_set _ window,flat_set _ Claim.positive,flat_set _ Claim.positive]
  refine congrArg₂ (fun a b : Finset x.V => a ∪ b) ?_ ?_
  · refine P.sites_transport ?_ ?_ ?_
    · rw [image_union,image_union,hm,hwins]
      exact congrArg₂ (fun a b : Finset ℕ => a ∪ b) rfl hextra
    · intro i hi
      rcases mem_union.mp hi with hi|hi
      · rcases mem_union.mp hi with hi|hi <;>
          obtain ⟨_,_,hi⟩ := mem_biUnion.mp hi <;>
          exact mem_range.mpr (Nat.lt_succ_of_le ((mem_Icc.mp hi).2.trans (min_le_left _ _)))
      · obtain ⟨I,_,hI⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hi)
        obtain ⟨r,_,hr⟩ := List.mem_flatMap.mp hI
        exact mem_range.mpr (Nat.lt_succ_of_le ((mem_Icc.mp (mem_toList.mp hr)).2.trans (min_le_left _ _)))
    · intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      rcases mem_union.mp hi with hi|hi
      · rcases mem_union.mp hi with hi|hi
        · exact margin_required h hT (mem_image_of_mem _ hi)
        · obtain ⟨a,ha,hi⟩ := mem_biUnion.mp hi
          have ha' := claims_sub h hT (List.mem_toFinset.mp ha)
          exact mem_union_left _ (mem_image_of_mem _ (mem_union_left _ (mem_union_right _
            (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨a,ha',mem_toList.mpr hi⟩)))))
      · obtain ⟨I,hI,hi⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hi)
        obtain ⟨r,hr,hi⟩ := List.mem_flatMap.mp hi
        exact rowBand_required (h hI) hr (mem_image_of_mem _ (mem_toList.mp hi))
  · rw [← hc,image_biUnion]
    rfl

end CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
end


/-! # P22. Retiming row bands and row queries -/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
open Finset AH ReadoutAsm CA2 SC.Phi D11
open private A22.Back.term_span from CritFPTAS.CA1V2_P22K_A2_2b2_cx_Merge
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {d : ℕ} {L : Plan d} {p : Par} {x : Instc d}
  {v w : Word d x.t} {q : D11.Record L p x} {σ : Equiv.Perm ℕ}
  {I J : Part d x.t}

variable (P : Pass L p x v w q σ)
include P

private theorem Pass.reach_transport (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hI : I ∈ q.parts) (hIJ : Rel σ I J) (r : RowD) :
    reach L J.recd (row σ r) = reach L I.recd r := by
  obtain ⟨z,hz,hzc⟩ := List.mem_map.mp ((P21.Occurrence.placed_map L p x v).symm ▸
    placement_of_records L p x P.record :
    q.parts ∈ (P21.Occurrence.placed L p x v).map Prod.snd)
  have hpl : (z.1,q.parts) ∈ P21.Occurrence.placed L p x v := by rw [← hzc]; exact hz
  obtain ⟨h₁,h₂⟩ := A22.Back.term_span hr hg hpl hI
  have h₃ := (wf4_of_records L p x (by omega) P.record hI).last_le (by omega : 1 ≤ L.block.g)
  have hstart := (P.window (by omega) hI (i := I.recd.base.term.s) (by omega) (by omega)).2.2.1
  have hstop := (P.window (by omega) hI (i := I.recd.base.last) (by omega) (by omega)).2.2.1
  have hspan : J.recd.base.term.span = I.recd.base.term.span := by
    rw [hIJ.recEq]
    change σ I.recd.base.last + 1 - σ I.recd.base.term.s =
      I.recd.base.last + 1 - I.recd.base.term.s
    omega
  have htest : (D4.testAt (row σ r)).map Prod.snd = (D4.testAt r).map Prod.snd := by
    simp only [D4.testAt,row]
    cases r.term <;> rfl
  unfold reach
  rw [hspan,htest]
  rfl

theorem Pass.extra_transport (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hI : I ∈ q.parts) (hIJ : Rel σ I J) :
    (partExtra L x I).toFinset.image σ = (partExtra L x J).toFinset := by
  have hlen := (wf4_of_records L p x (by omega) P.record hI).1
  have hmap : (D4.rows I.recd).map Prod.fst = I.recd.base.rows := by
    unfold D4.rows
    rw [List.map_fst_zip]
    omega
  have hrows : J.recd.base.rows = I.recd.base.rows.map (row σ) := by rw [hIJ.recEq]; rfl
  have hband (r : RowD) (hrI : r ∈ I.recd.base.rows) :
      (D11.rowBand L x I.recd r).image σ = D11.rowBand L x J.recd (row σ r) := by
    have hin := hrI
    rw [← hmap] at hin
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hin
    have hit := Dictionary.row_pos L p x v hr hg _ (Contour.record_data p x L v q P.record).1 I hI a ha
    unfold D11.rowBand
    rw [P.reach_transport hr hg hI hIJ a.1]
    exact P.band hit (rowBand_required hI hrI)
  unfold partExtra
  rw [hrows,List.flatMap_map]
  ext j
  simp only [mem_image,List.mem_toFinset,List.mem_flatMap,mem_toList]
  constructor
  · rintro ⟨i,⟨r,hrI,hi⟩,rfl⟩
    exact ⟨r,hrI,(hband r hrI) ▸ mem_image_of_mem σ hi⟩
  · rintro ⟨r,hrI,hj⟩
    rw [← hband r hrI] at hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact ⟨i,⟨r,hrI,hi⟩,rfl⟩

theorem Pass.queries_transport (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hI : I ∈ q.parts) (hIJ : Rel σ I J)
    (hchange : ∀ r ∈ D4.rows I.recd, (D11.changeClaims L x v I.recd r).map (retime σ) =
      D11.changeClaims L x w J.recd (inc σ r)) :
    (partQueries L x v I).map (retime σ) = partQueries L x w J := by
  have hrows : D4.rows J.recd = (D4.rows I.recd).map (inc σ) := by
    rw [hIJ.recEq]
    simp only [D4.rows,recd,base,List.zip_map]
    rfl
  unfold partQueries
  rw [hrows,List.flatMap_map,List.map_flatMap]
  apply List.flatMap_congr
  intro r hrI
  have hit := Dictionary.row_pos L p x v hr hg _ (Contour.record_data p x L v q P.record).1 I hI r hrI
  have he : reach L J.recd (inc σ r).1 = reach L I.recd r.1 :=
    P.reach_transport hr hg hI hIJ r.1
  simp only [rowClaims,List.map_append,he,hchange r hrI]
  congr 1
  split
  · rfl
  rename_i hn
  apply P.cap_transport hit
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    apply rowBand_required hI (List.of_mem_zip hrI).1
    have := mem_Icc.mp hi
    exact mem_image_of_mem _ (mem_Icc.mpr (by omega))
  · intro z hz
    refine List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨I,hI,List.mem_flatMap.mpr ⟨r,hrI,List.mem_append_left _ ?_⟩⟩)
    rw [if_neg hn]
    exact hz

end CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
end


/-! # P22. Collecting local observations over the matched occurrences -/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
open Finset AH ReadoutAsm CA2 SC.Phi D11
open scoped Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
variable {d : ℕ} {L : Plan d} {p : Par} {x : Instc d}
  {v w : Word d x.t} {q : D11.Record L p x} {σ : Equiv.Perm ℕ}
  {c u b : D11.Parts x} {I J : Part d x.t} {T : D11.Signs L p x}

private theorem Matches.partners (hm : Matches σ u b) :
    (∀ I ∈ u, ∃ J ∈ b, Rel σ I J) ∧ (∀ J ∈ b, ∃ I ∈ u, Rel σ I J) := by
  obtain ⟨l,hp,hr⟩ := hm
  obtain ⟨f,hf,h⟩ := (T3.lands_iff_inject (Rel σ) u b).mp ⟨l,hp.subperm,hr⟩
  have he : u.length = b.length := hr.length_eq.trans hp.length_eq
  have hb := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,by simp [he]⟩
  constructor
  · intro I hI
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hI
    exact ⟨_,List.get_mem _ _,h i⟩
  · intro J hJ
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hJ
    obtain ⟨i,rfl⟩ := hb.2 j
    exact ⟨_,List.get_mem _ _,h i⟩

private theorem Matches.collect {α : Type} [DecidableEq α]
    (hm : Matches σ u b) (f g : Part d x.t → List α) (φ : α → α)
    (hh : ∀ I ∈ u, ∀ J ∈ b, Rel σ I J → (f I).toFinset.image φ = (g J).toFinset) :
    (u.flatMap f).toFinset.image φ = (b.flatMap g).toFinset := by
  obtain ⟨h₁,h₂⟩ := hm.partners
  ext z
  constructor
  · intro hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨I,hI,ha⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp ha)
    obtain ⟨J,hJ,hIJ⟩ := h₁ I hI
    have he := mem_image_of_mem φ (List.mem_toFinset.mpr ha)
    rw [hh I hI J hJ hIJ] at he
    exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨J,hJ,List.mem_toFinset.mp he⟩)
  · intro hz
    obtain ⟨J,hJ,hz⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hz)
    obtain ⟨I,hI,hIJ⟩ := h₂ J hJ
    have he := List.mem_toFinset.mpr hz
    rw [← hh I hI J hJ hIJ] at he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    exact mem_image.mpr ⟨a,List.mem_toFinset.mpr (List.mem_flatMap.mpr
      ⟨I,hI,List.mem_toFinset.mp ha⟩),rfl⟩

private def tags (L : Plan d) (x : Instc d) (v : Word d x.t) (I : Part d x.t) :=
  (((D4.declarations L x v I.hist I.recd).flatMap fun z => z.whole.toList).map Prod.fst).toFinset

variable (P : Pass L p x v w q σ)
include P

private theorem Pass.subfamily (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hu : u ⊆ q.parts) (hT : T ⊆ q.neg) (hm : Matches σ u b)
    (hpad : ∀ a ∈ T, D11.pad x w a.val = (D11.pad x v a.val).image σ)
    (hraw : ∀ I ∈ u, ∀ J ∈ b, Rel σ I J →
      (D11.raw L x I).image σ = D11.raw L x J ∧ D11.raw L x I ⊆ range (x.t+1))
    (hchange : ∀ I ∈ u, ∀ J ∈ b, Rel σ I J → ∀ r ∈ D4.rows I.recd,
      (D11.changeClaims L x v I.recd r).map (retime σ) =
        D11.changeClaims L x w J.recd (inc σ r)) :
    D11.required L p x v u T = D11.required L p x w b T ∧
    ((claims L p x v u T).map Claim.test).toFinset =
      ((claims L p x w b T).map Claim.test).toFinset := by
  refine P.sites_and_tests hr hg hu hT hpad ?_ ?_ ?_ ?_
  · unfold partRaw
    apply hm.collect
    intro I hI J hJ hIJ
    simpa using (hraw I hI J hJ hIJ).1
  · intro i hi
    obtain ⟨I,hI,hi⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hi)
    obtain ⟨J,hJ,hIJ⟩ := hm.partners.1 I hI
    exact (hraw I hI J hJ hIJ).2 (mem_toList.mp hi)
  · exact hm.collect _ _ _ (fun _ hI _ _ hIJ => P.extra_transport hr hg (hu hI) hIJ)
  · apply hm.collect
    intro I hI J hJ hIJ
    rw [← map_finite,P.queries_transport hr hg (hu hI) hIJ (hchange I hI J hJ hIJ)]

private theorem Pass.support_eq (hI : I ∈ q.parts) (hIJ : Rel σ I J)
    (hraw : (D11.raw L x I).image σ = D11.raw L x J) (ht : D11.raw L x I ⊆ range (x.t+1)) :
    D11.support L x v I = D11.support L x w J := by
  have hs := P.sites_transport hraw ht (by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact Contour.core_mem p x L v _ _ i (Nat.le_of_lt_succ (mem_range.mp (ht hi)))
      (mem_union_left _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr
        ⟨I,hI,mem_toList.mpr hi⟩))))
  unfold D11.support
  dsimp only
  rw [hs]
  refine congrArg₂ (fun a b : Finset x.V => a ∪ b) rfl ?_
  rw [hIJ.recEq]
  simp only [recd,base,List.flatMap_map,row]

private theorem Pass.demands_transport
    (htst : ((claims L p x v q.parts q.neg).map Claim.test).toFinset =
      ((claims L p x w c q.neg).map Claim.test).toFinset) :
    demands L p x v q = demands L p x w ⟨c,q.neg⟩ := by
  unfold demands
  dsimp only
  rw [← htst]
  apply List.map_congr_left
  intro a ha
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp
    (List.mem_toFinset.mp (mem_filter.mp (mem_toList.mp ha)).1)
  exact congrArg (Prod.mk z.test) ((Dictionary.verdict_iff L p x w v q).mp P.verdict _ hz)

/-- The positive and negative components use the same sites even when
the order of the components changes. -/
theorem Pass.record_view (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hm : Matches σ q.parts c)
    (hpad : ∀ a ∈ q.neg, D11.pad x w a.val = (D11.pad x v a.val).image σ)
    (hraw : ∀ I ∈ q.parts, ∀ J ∈ c, Rel σ I J →
      (D11.raw L x I).image σ = D11.raw L x J ∧ D11.raw L x I ⊆ range (x.t+1) ∧
      (((D4.declarations L x v I.hist I.recd).flatMap fun z => z.whole.toList).map Prod.fst).toFinset =
        (((D4.declarations L x w J.hist J.recd).flatMap fun z => z.whole.toList).map Prod.fst).toFinset)
    (hchange : ∀ I ∈ q.parts, ∀ J ∈ c, Rel σ I J → ∀ r ∈ D4.rows I.recd,
      (D11.changeClaims L x v I.recd r).map (retime σ) =
        D11.changeClaims L x w J.recd (inc σ r)) :
    D11.required L p x w c q.neg = D11.required L p x v q.parts q.neg ∧
    (D11.footprints L p x w c q.neg).toFinset =
      (D11.footprints L p x v q.parts q.neg).toFinset ∧
    D11.demands L p x w ⟨c,q.neg⟩ = D11.demands L p x v q := by
  have hsub {u b : D11.Parts x} (hu : u ⊆ q.parts) (hb : b ⊆ c) (h : Matches σ u b)
      {T : D11.Signs L p x} (hT : T ⊆ q.neg) :=
    P.subfamily hr hg hu hT h (fun a ha => hpad a (hT ha))
      (fun I hI J hJ hIJ =>
        ⟨(hraw I (hu hI) J (hb hJ) hIJ).1,(hraw I (hu hI) J (hb hJ) hIJ).2.1⟩)
      (fun I hI J hJ hIJ => hchange I (hu hI) J (hb hJ) hIJ)
  obtain ⟨hrq,htst⟩ := hsub (List.Subset.refl _) (List.Subset.refl _) hm (Subset.refl _)
  refine ⟨hrq.symm,?_,(P.demands_transport htst).symm⟩
  symm
  let F (a : Word d x.t) (I : Part d x.t) :=
    D11.required L p x a [I] ∅ ∪ D11.support L x a I ∪ tags L x a I
  have hf : (q.parts.map (F v)).toFinset = (c.map (F w)).toFinset := by
    have hp : ∀ I ∈ q.parts, ∀ J ∈ c, Rel σ I J → F v I = F w J := by
      intro I hI J hJ hIJ
      have h₀ : Matches σ [I] [J] := ⟨[J],List.Perm.refl _,.cons hIJ .nil⟩
      have hu : [I] ⊆ q.parts := by
        intro K hK
        rcases List.mem_singleton.mp hK with rfl
        exact hI
      have hb : [J] ⊆ c := by
        intro K hK
        rcases List.mem_singleton.mp hK with rfl
        exact hJ
      have he := (hsub hu hb h₀ (empty_subset q.neg)).1
      obtain ⟨h₁,h₂,h₃⟩ := hraw I hI J hJ hIJ
      exact congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·) he (P.support_eq hI hIJ h₁ h₂)) h₃
    obtain ⟨h₁,h₂⟩ := hm.partners
    ext z
    simp only [List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨I,hI,rfl⟩
      obtain ⟨J,hJ,hIJ⟩ := h₁ I hI
      exact ⟨J,hJ,(hp I hI J hJ hIJ).symm⟩
    · rintro ⟨J,hJ,rfl⟩
      obtain ⟨I,hI,hIJ⟩ := h₂ J hJ
      exact ⟨I,hI,hp I hI J hJ hIJ⟩
  simp only [footprints,List.toFinset_append]
  refine congrArg₂ (· ∪ ·) hf ?_
  have he := Dictionary.transfer_footprints L p x w v P.liveW P.liveV q P.record
    P.agree P.verdict P.sign (Subset.refl _)
  simp only [footprints,List.map_nil,List.nil_append] at he
  exact congrArg List.toFinset he

end CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
end
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
#print axioms boundary_eq
#print axioms Pass.cap_transport
#print axioms map_finite
#print axioms margin_sub
#print axioms claims_sub
#print axioms margin_required
#print axioms Pass.sites_transport
#print axioms Pass.margin_transport
#print axioms Pass.claims_transport
#print axioms flat_set
#print axioms Pass.sites_and_tests
#print axioms Pass.reach_transport
#print axioms Pass.extra_transport
#print axioms Pass.queries_transport
#print axioms Matches.partners
#print axioms Matches.collect
#print axioms Pass.subfamily
#print axioms Pass.support_eq
#print axioms Pass.demands_transport
#print axioms Pass.record_view
end CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
