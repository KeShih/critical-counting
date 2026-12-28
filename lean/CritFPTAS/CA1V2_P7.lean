import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P7_Reduction
import CritFPTAS.CA1V2_P7_Trials
import CritFPTAS.CA1V2_P7_Ordinary
import CritFPTAS.CA1V2_P7_Matrix
import CritFPTAS.CA1V2_P7_Stretches
import CritFPTAS.CA1V2_P7_Matching
import CritFPTAS.CA1V2_P7_Init

/-!
# CA-1 v2, P7. Signed placement averages

First integrate all trials and Fourier variables with the emission factors
of the entire placement present. Tag moments are external to this step.
-/

noncomputable section
namespace CritFPTAS.CA1V2J
namespace P7
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi SC.Words D8

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {d m : ℕ} (L : Plan d) (p : Par) (x : Instc d)
local notation "X₀" => (Hid3.HidIdx3.toV2 (D6.hidden x L p))
local notation "K₀" => (D6.Grid L p x)
local notation "Ω₁" => (Hid2.Z12Om K₀ X₀)

section Ordered
variable (w : Word d x.t) (c : List (Part d x.t)) (hd : 2 ≤ d)

abbrev Entry (d : ℕ) := IRec2 d × D4.Inc d

/-- Order the incidences by their position in the placement, keeping
both labels of a same-pivot pair. -/
def ordered := c.flatMap fun I => (D4.rows I.recd).map (I.recd,·)

abbrev Occ := Fin (ordered x c).length

def ask (a : Entry d) : Request x :=
  ⟨w,a.1,a.2,(D6.index x a.1 a.2).getD (.inr (0,slot0 hd))⟩

def reader (j : Occ x c) : Request x := ask x w hd ((ordered x c).get j)

def Active (η : Ω L p x) (a : Entry d) : Prop :=
  let b := ask x w hd a
  (D6.index x a.1 a.2).isSome ∧ a.2.1.term = .z4 ∧
    a.2.1.rho = D6.cap x w L (D6.actual x w L (D6.observed x L p η.1).status) b.idx ∧
    possible L x b

open Classical in
def activeReaders (η : Ω L p x) : Finset (Occ x c) :=
  univ.filter fun j => Active L p x w hd η ((ordered x c).get j)

theorem reader_issued (hc : c ∈ placements L p x w) (η : Ω L p x)
    {j : Occ x c} (hj : j ∈ activeReaders L p x w c hd η) :
    Issued L p x (reader x w c hd j) ∧
    D6.index x (reader x w c hd j).recd (reader x w c hd j).inc =
      some (reader x w c hd j).idx := by
  classical
  have ht := (mem_filter.mp hj).2
  have h := List.get_mem (ordered x c) j
  unfold reader
  generalize (ordered x c).get j = a at h ht ⊢
  obtain ⟨I,hI,h⟩ := List.mem_flatMap.mp h
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
  refine ⟨⟨c,hc,I,hI,rfl,hq,ht.2.1⟩,?_⟩
  have hi : (D6.index x I.recd q).isSome := ht.1
  cases he : D6.index x I.recd q <;> simp [ask,he] at hi ⊢

private theorem indexed_prod {α : Type} (l : List α) (f : α → ℂ) :
    (l.map f).prod = ∏ i : Fin l.length, f (l.get i) := by
  rw [← List.ofFn_getElem_eq_map,Fin.prod_ofFn]
  rfl

private theorem ordered_prod (η : Ω L p x) :
    (c.map (rowProduct L p x w η)).prod =
      (∏ k : Fin c.length, D8.emit L p x w η (c.get k)) *
      ∏ j : Occ x c, let a := (ordered x c).get j
                     D8.row L p x w η a.1 a.2 1 := by
  let f := fun a : Entry d => D8.row L p x w η a.1 a.2 1
  change _ = _ * ∏ j : Occ x c, f ((ordered x c).get j)
  rw [← indexed_prod,← indexed_prod]
  induction c with
  | nil => simp [ordered]
  | cons I c ih =>
    simp only [List.map_cons,List.prod_cons,rowProduct,ih,ordered,List.flatMap_cons,
      List.map_append,List.prod_append,List.map_map,Function.comp_def,f] at *
    ac_rfl

open Classical in
def fixedRow (η : Ω L p x) (a : Entry d) : ℂ :=
  match D6.index x a.1 a.2 with
  | none => 0
  | some i =>
    multiplier x w a.2 *
      (if a.2.1.term = .z4 then (if Active L p x w hd η a then 1 else 0)
       else before L p x w η a.1 a.2.1 i)

def averagedRow (η : Ω L p x) (a : Entry d) (D : Labels x) : ℂ :=
  match D6.index x a.1 a.2 with
  | none => 0
  | some i => multiplier x w a.2 * lawRow L p x w η a.1 i a.2 D 1

open Classical in
private theorem row_extract (η : Ω L p x) (a : Entry d) (r : D7.Fourier L p x) (ω : Ω₁) :
    D8.row L p x w (withTrials L p x (withDraw L p x η r) ω) a.1 a.2 1 =
      fixedRow L p x w hd η a *
        if Active L p x w hd η a then rawChange L p x η r (ask x w hd a) 1 ω else 1 := by
  cases hi : D6.index x a.1 a.2 with
  | none => simp [fixedRow,D8.row,hi]
  | some i =>
    by_cases ht : a.2.1.term = .z4
    · let b : D8.Request x := ⟨w,a.1,a.2,i⟩
      have he : ask x w hd a = b := by simp [ask,hi,b]
      by_cases ha : Active L p x w hd η a
      · have h' := ha
        simp only [Active,he] at h'
        simp only [D8.row,fixedRow,hi,ht,ha,he,↓reduceIte,mul_one,deformation]
        exact congrArg (multiplier x w a.2 * ·) (if_pos h'.2.2)
      · have h' : ¬(a.2.1.rho =
            D6.cap x w L (D6.actual x w L (D6.observed x L p η.1).status) i ∧ possible L x b) :=
          fun h => ha (by unfold Active; rw [he]; exact ⟨by simp [hi],ht,h⟩)
        simp only [D8.row,fixedRow,hi,ht,ha,↓reduceIte,mul_one,deformation]
        exact congrArg (multiplier x w a.2 * ·) (if_neg h')
    · have ha : ¬ Active L p x w hd η a := fun h => ht h.2.1
      simp only [D8.row,fixedRow,hi,ht,ha,↓reduceIte,mul_one]
      rfl

open Classical in
private theorem mean_extract (η : Ω L p x) (a : Entry d) (D : Labels x) :
    averagedRow L p x w η a D =
      fixedRow L p x w hd η a *
        if Active L p x w hd η a then
          ∑ B ∈ (roots L x (ask x w hd a)).powerset,
            (stoppedProb L x (ask x w hd a) D B : ℂ) *
              D8.change L p x η (ask x w hd a) B 1
        else 1 := by
  cases hi : D6.index x a.1 a.2 with
  | none => simp [averagedRow,fixedRow,hi]
  | some i =>
    simp only [averagedRow,fixedRow,hi,lawRow,meanChange,Active,ask,Option.getD_some,
      Option.isSome_some,true_and]
    split_ifs <;> simp_all only [mul_one,mul_zero,true_and,not_true_eq_false]

end Ordered

section Inside
variable (w : Word d x.t) (c : List (Part d x.t)) (hd : 2 ≤ d) (η : Ω L p x)

def sent : Finset ℕ := univ.biUnion fun j : Fin c.length => emitsAt x w (c.get j)

theorem sent_inj : Set.InjOn (decodeLabel x) ↑(sent x w c) := by
  apply emit_injective x w c
  intro j hj
  obtain ⟨k,_,hk⟩ := mem_biUnion.mp hj
  exact List.mem_toFinset.mpr (List.mem_flatMap.mpr
    ⟨_,List.get_mem c k,List.mem_toFinset.mp hk⟩)

def deliveries := (sent x w c).image (decodeLabel x)

def meanProduct :=
  ∏ j : Occ x c, averagedRow L p x w η ((ordered x c).get j) (deliveries x w c)

def fixedProduct :=
  ∏ j : Occ x c, fixedRow L p x w hd η ((ordered x c).get j)

theorem mean_product :
    meanProduct L p x w c η =
      fixedProduct L p x w c hd η *
        ∏ j ∈ activeReaders L p x w c hd η,
          ∑ B ∈ (roots L x (reader x w c hd j)).powerset,
            (stoppedProb L x (reader x w c hd j) (deliveries x w c) B : ℂ) *
            D8.change L p x η (reader x w c hd j) B 1 := by
  classical
  unfold meanProduct
  simp_rw [mean_extract L p x w hd η]
  rw [prod_mul_distrib,activeReaders,prod_filter]
  rfl

theorem row_trial (r : D7.Fourier L p x) (ω : Ω₁) :
    let y := withTrials L p x (withDraw L p x η r) ω
    (Hid2.z12Law K₀ X₀ ω : ℂ) * (c.map (rowProduct L p x w y)).prod =
      fixedProduct L p x w c hd η *
        (trialWeight L p x w (withDraw L p x η r) univ c.get ω *
          ∏ j ∈ activeReaders L p x w c hd η,
            rawChange L p x η r (reader x w c hd j) 1 ω) := by
  classical
  dsimp only
  rw [ordered_prod]
  simp_rw [row_extract L p x w hd η _ r ω]
  rw [prod_mul_distrib,activeReaders,prod_filter]
  unfold trialWeight fixedProduct reader
  ac_rfl

def Separated : Prop :=
  ((univ : Finset (Fin c.length)) : Set (Fin c.length)).PairwiseDisjoint (fun j => emitsAt x w (c.get j))

def Distinct : Prop :=
  (activeReaders L p x w c hd η : Set (Occ x c)).PairwiseDisjoint
    (fun j => allAddresses L p x (reader x w c hd j))

def Coherent : Prop :=
  ∀ r, ∀ j ∈ activeReaders L p x w c hd η, Matches L p x (withDraw L p x η r)
    (sent x w c) (reader x w c hd j) (sent x w c)

/-- The conditional average of every scalar row of the placement.
Each surviving row uses the complete physical emission set. -/
theorem rows_integral (hk : (K₀).Ok) (hc : c ∈ placements L p x w)
    (he : Separated x w c) (hu : Distinct L p x w c hd η) (hm : Coherent L p x w c hd η) :
    (∫ r, ∑ ω, (Hid2.z12Law K₀ X₀ ω : ℂ) *
        (c.map (rowProduct L p x w (withTrials L p x (withDraw L p x η r) ω))).prod
        ∂D7.fourierLaw L p x) = meanProduct L p x w c η := by
  have hρ : SCShort.ThDensOK L.block.thDens := by
    obtain ⟨_,_,_,_,_,_,_,_,h1,h2,h3,h4,_⟩ := hk
    exact ⟨h1,h2,h3,h4⟩
  have hl : 1 ≤ L.block.Lblk := hk.2.1
  have hj := integrated_changes L p x η hk hρ hl w univ c.get he
    (activeReaders L p x w c hd η) (reader x w c hd) (fun _ => sent x w c)
    (fun _ h => (reader_issued L p x w c hd hc η h).1)
    (fun _ _ => sent_inj x w c) hu hm 1
  simp_rw [row_trial L p x w c hd η,← mul_sum]
  rw [integral_const_mul,hj,mean_product L p x w c hd,deliveries]

end Inside

section Averaged
variable (Q : Quadrature d m) (w : Word d x.t) (ρ : Fin x.t → Fin m) (c : List (Part d x.t))

def embed (z : D6.Sample L p x) (t : Tail L p x) : Ω L p x :=
  (z,(fun _ => (0,0)),(fun _ _ => 0),t)

def averagedTarget :=
  (c.map (cycleSign x)).prod *
    (∫ z, (c.map (slotProduct L p x Q w ρ z.1)).prod *
      (∫ t, meanProduct L p x w c (embed L p x z t) ∂tailLaw L p x)
      ∂D7.sampleLaw L p x) * moments x (c.flatMap (tags L x w))

variable (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)

/-- All trial and frequency coordinates have been integrated out of
the placement. Its remaining factors are the local slot coefficients,
the averaged probes, the determinant sign, and the tag moments. -/
theorem split_average (hc : c ∈ placements L₀ p x w)
    (he : Separated x w c)
    (hu : ∀ η, Distinct L₀ p x w c hd η) (hm : ∀ η, Coherent L₀ p x w c hd η) :
    splitTarget L₀ p x Q w ρ c = averagedTarget L₀ p x Q w ρ c := by
  unfold splitTarget averagedTarget
  rw [trial_integral L₀ p x hd (P6.grid hd Q ε h p x).2.1 _ (reduced_bm p x hd Q ε h w ρ c)]
  refine congrArg (· * _) (congrArg (_ * ·)
    (integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)))
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  let η := embed L₀ p x z t
  let S := (c.map (slotProduct L₀ p x Q w ρ z.1)).prod
  change (∫ r, ∑ ω, (Hid2.z12Law (D6.Grid L₀ p x) ((D6.hidden x L₀ p).toV2) ω : ℂ) *
    (S * (c.map (rowProduct L₀ p x w (withTrials L₀ p x (withDraw L₀ p x η r) ω))).prod)
      ∂D7.fourierLaw L₀ p x) = _
  simp_rw [mul_left_comm _ S,← mul_sum,integral_const_mul]
  rw [rows_integral L₀ p x w c hd η (P6.grid hd Q ε h p x).2.1 hc he (hu η) (hm η)]

theorem accepted_placement {a : Replay d x.t} (ha : a ∈ residual L p x w)
    (hc : c ∈ accepted L p x w a) : c ∈ placements L p x w := by
  classical
  obtain ⟨hs,ht⟩ := List.mem_filter.mp hc
  exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨a,(List.mem_filter.mp ha).1,hs⟩,ht⟩

end Averaged

section Address
variable (w : Word d x.t) (c : List (Part d x.t)) (hd : 2 ≤ d)

theorem reader_info (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hc : c ∈ placements L p x w) (j : Occ x c) :
    Labelled (reader x w c hd j).inc ∧ (reader x w c hd j).inc.1.pos ≤ x.t := by
  have h := List.get_mem (ordered x c) j
  unfold reader
  generalize (ordered x c).get j = a at h ⊢
  obtain ⟨I,hI,h⟩ := List.mem_flatMap.mp h
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
  obtain ⟨hl,ht,_⟩ := placement_info L p x w hr hg hc hI hq
  exact ⟨hl,ht⟩

theorem separate_readers (hw : x.P.live w) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hc : c ∈ placements L p x w) :
    (Set.univ : Set (Occ x c)).PairwiseDisjoint
      (fun i => allAddresses L p x (reader x w c hd i)) := by
  intro i _ j _ hij
  refine Set.disjoint_left.mpr fun n hi hj => hij ?_
  obtain ⟨hl,ht⟩ := reader_info L p x w c hd hr hg hc i
  obtain ⟨hl',ht'⟩ := reader_info L p x w c hd hr hg hc j
  have he := rid_eq L p x w hw (a := reader x w c hd i) (a' := reader x w c hd j)
    rfl rfl hl hl' ht ht' hi hj
  let ids := (ordered x c).map fun a => a.2.2.rid
  have hn : ids.Nodup := distinct_rids L p x w hc
  let f (k : Occ x c) : Fin ids.length := ⟨k.val,by simp only [ids,List.length_map]; exact k.isLt⟩
  have hf (k : Occ x c) : ids.get (f k) = (reader x w c hd k).inc.2.rid := by
    simp [ids,f,reader,ask,List.get_eq_getElem]
  have hij' := (List.nodup_iff_injective_get.mp hn) ((hf i).trans (he.trans (hf j).symm))
  exact Fin.ext (congrArg (fun z : Fin ids.length => z.val) hij')

theorem distinct_of_placement (hw : x.P.live w) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hc : c ∈ placements L p x w) (η : Ω L p x) : Distinct L p x w c hd η := by
  intro i _ j _ hij
  exact separate_readers L p x w c hd hw hr hg hc (Set.mem_univ i) (Set.mem_univ j) hij


theorem coherent_of_mass (hw : x.P.live w) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hl : 1 ≤ L.block.Lblk) (hδ : L.block.deltaZ1 ≤ 1)
    (hc : c ∈ placements L p x w) (hm : MassAgreement L p x) (η : Ω L p x) :
    Coherent L p x w c hd η := by
  classical
  intro r j hj
  obtain ⟨ha,hi⟩ := reader_issued L p x w c hd hc η hj
  have ht := (reader_info L p x w c hd hr hg hc j).2
  apply matches_of_mass L p x hl hδ hm _ _ ha hw hi (mem_filter.mp hj).2.2.2.2 ht
  intro n hn
  obtain ⟨k,_,hk⟩ := mem_biUnion.mp hn
  exact emission_on_path L p x w hr hg hc (List.get_mem c k) hk

end Address

section Erase
open D4
variable (w : Word d x.t)

/-- A change of scalar destination keeps all matrix and physical data. -/
def reducedInc (q : D4.Inc d) : D4.Inc d := (eraseRow q.1,eraseOut q.2)

theorem rows_strip (I : Part d x.t) :
    D4.rows (strip L I).recd = (D4.rows I.recd).map reducedInc := by
  change (I.recd.base.rows.map eraseRow).zip (I.recd.rx.map eraseOut) =
    (I.recd.base.rows.zip I.recd.rx).map reducedInc
  generalize I.recd.base.rows = rs
  generalize I.recd.rx = os
  induction rs generalizing os with
  | nil => rfl
  | cons r rs ih =>
    cases os with
    | nil => rfl
    | cons o os =>
      simp only [List.map_cons,List.zip_cons_cons,ih,reducedInc]

private theorem erase_out_data (o : RowX d) : (eraseOut o).nm = o.nm ∧
    (eraseOut o).rid = o.rid ∧ (eraseOut o).wd = o.wd := by
  unfold eraseOut
  split <;> exact ⟨rfl,rfl,rfl⟩

private theorem erase_row_data (r : RowD) :
    (eraseRow r).slot = r.slot ∧ (eraseRow r).pos = r.pos ∧ tagOf x (eraseRow r) = tagOf x r := by
  unfold eraseRow
  split <;> exact ⟨rfl,rfl,rfl⟩

private theorem first_strip (rs : List (RowX d)) (i : ℕ) :
    (firstOfWord (rs.map eraseOut) i).map (·.rid) = (firstOfWord rs i).map (·.rid) := by
  unfold firstOfWord
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons,List.find?_cons,(erase_out_data r).2.2]
    split <;> first | exact ih | exact congrArg some (erase_out_data r).2.1

private theorem face_strip (q : Inc d) :
    rowFaces L x w (reducedInc q) = rowFaces L x w q := by
  simp only [reducedInc,rowFaces,(erase_out_data q.2).2.1]
  unfold eraseRow
  cases h : demand q.1 <;> rfl

theorem terminal_strip (I : Part d x.t) :
    terminalFaces L x w (strip L I).recd = terminalFaces L x w I.recd := by
  unfold terminalFaces
  rw [rows_strip]
  have he (l : List (Inc d)) : (l.map reducedInc).flatMap (rowFaces L x w) =
      l.flatMap (rowFaces L x w) := by
    induction l with
    | nil => rfl
    | cons q l ih => simp only [List.map_cons,List.flatMap_cons,face_strip,ih]
  rw [he]
  simp only [strip,first_strip]

theorem tags_strip (I : Part d x.t) : tags L x w (strip L I) = tags L x w I := by
  have he (l : List RowD) : (l.map eraseRow).filterMap (tagOf x) = l.filterMap (tagOf x) := by
    induction l with
    | nil => rfl
    | cons q l ih => simp only [List.map_cons,List.filterMap_cons,(erase_row_data x q).2.2,ih]
  simp only [tags,tagSets,declarations,terminal_strip]
  simp only [strip,first_strip,he]
  rfl

theorem emissions_strip (I : Part d x.t) : emissions x (strip L I) = emissions x I := by
  unfold emissions
  rw [rows_strip]
  generalize D4.rows I.recd = l
  induction l with
  | nil => rfl
  | cons q l ih =>
    have h : D5.emission (reducedInc q) = D5.emission q := by
      simp only [D5.emission,reducedInc,(erase_out_data q.2).1,(erase_row_data x q.1).2.1]
    simp only [List.map_cons,List.filterMap_cons,h,ih]

theorem resolved_strip (I : Part d x.t) : resolved (strip L I) = resolved I := by
  unfold resolved
  rw [rows_strip]
  generalize D4.rows I.recd = l
  induction l with
  | nil => rfl
  | cons q l ih =>
    simp only [List.map_cons,List.filterMap_cons,reducedInc,(erase_out_data q.2).1,
      (erase_row_data x q.1).1] at *
    rw [ih]

theorem index_strip (I : Part d x.t) (q : Inc d) :
    D6.index x (strip L I).recd (reducedInc q) = D6.index x I.recd q := by
  simp only [D6.index,reducedInc,(erase_out_data q.2).1,(erase_row_data x q.1).1,
    (erase_row_data x q.1).2.1]
  rfl

end Erase

section MeanStrip
open D4
variable (w : Word d x.t) (η : Ω L p x)

theorem law_strip (I : Part d x.t) (q : Inc d) (i : D6.Index d x.t)
    (D : Labels x) :
    lawRow L p x w η (strip L I).recd i (reducedInc q) D 1 =
      lawRow L p x w η I.recd i q D 1 := by
  have he : exempt x ⟨w,(strip L I).recd,reducedInc q,i⟩ =
      exempt x ⟨w,I.recd,q,i⟩ := by
    change (if (reducedInc q).2.nm.isSome then
        (emissions x (strip L I)).toFinset.image (D5.emEnc x w) else ∅) = _
    rw [emissions_strip]
    simp only [exempt,reducedInc,(erase_out_data q.2).1]
    rfl
  simp only [lawRow,meanChange,stoppedProb,massAt,he]
  unfold reducedInc eraseRow
  cases h : demand q.1 <;> rfl

theorem averagedRow_strip (I : Part d x.t) (q : Inc d) (D : Labels x) :
    averagedRow L p x w η ((strip L I).recd,reducedInc q) D =
      averagedRow L p x w η (I.recd,q) D := by
  have hmul : D8.multiplier x w (reducedInc q) = D8.multiplier x w q := by
    simp only [multiplier,reducedInc,(erase_out_data q.2).1]
    unfold eraseRow
    cases h : demand q.1 <;> rfl
  simp only [averagedRow,index_strip,hmul,law_strip]

def stripped (c : List (Part d x.t)) := c.map (D4.strip L)

theorem delivered_mem (c : List (Part d x.t)) (k : ℕ) :
    k ∈ sent x w c ↔ ∃ I ∈ c, k ∈ emitsAt x w I := by
  simp only [sent,mem_biUnion,mem_univ,true_and]
  constructor
  · rintro ⟨j,h⟩
    exact ⟨_,List.get_mem c j,h⟩
  · rintro ⟨I,hI,h⟩
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hI
    exact ⟨j,h⟩

theorem deliveries_strip (c : List (Part d x.t)) :
    deliveries x w (stripped L x c) = deliveries x w c := by
  unfold deliveries
  apply congrArg (Finset.image (decodeLabel x))
  ext k
  rw [delivered_mem,delivered_mem]
  constructor
  · rintro ⟨I,hI,hi⟩
    obtain ⟨J,hJ,rfl⟩ := List.mem_map.mp hI
    exact ⟨J,hJ,by simpa only [emitsAt,emissions_strip] using hi⟩
  · rintro ⟨I,hI,hi⟩
    exact ⟨_,List.mem_map.mpr ⟨I,hI,rfl⟩,by simpa only [emitsAt,emissions_strip] using hi⟩

theorem mean_strip (c : List (Part d x.t)) :
    meanProduct L p x w (stripped L x c) η = meanProduct L p x w c η := by
  let d0 := deliveries x w c
  let f (a : Entry d) := averagedRow L p x w η a d0
  unfold meanProduct
  rw [deliveries_strip]
  change (∏ j : Occ x (stripped L x c), f ((ordered x (stripped L x c)).get j)) =
    ∏ j : Occ x c, f ((ordered x c).get j)
  rw [← indexed_prod,← indexed_prod]
  apply congrArg List.prod
  have h (l : List (Part d x.t)) :
      (ordered x (stripped L x l)).map f = (ordered x l).map f := by
    induction l with
    | nil => rfl
    | cons I l ih =>
      simp only [ordered,stripped,List.map_cons,List.flatMap_cons,List.map_append,rows_strip,
        List.map_map,Function.comp_def] at ih ⊢
      rw [ih]
      exact congrArg (· ++ _) (List.map_congr_left fun q _ => averagedRow_strip L p x w η I q d0)
  exact h c

theorem tags_many (c : List (Part d x.t)) :
    (stripped L x c).flatMap (tags L x w) = c.flatMap (tags L x w) := by
  induction c with
  | nil => rfl
  | cons I c ih =>
    simp only [stripped,List.map_cons,List.flatMap_cons,tags_strip] at ih ⊢
    rw [ih]

theorem target_strip (Q : Quadrature d m) (ρ : Fin x.t → Fin m) (c : List (Part d x.t)) :
    averagedTarget L p x Q w ρ (stripped L x c) = averagedTarget L p x Q w ρ c := by
  have hs (σ : Finset x.V) : (stripped L x c).map (slotProduct L p x Q w ρ σ) =
      c.map (slotProduct L p x Q w ρ σ) := by
    rw [stripped,List.map_map]
    refine List.map_congr_left fun I _ => ?_
    simp only [Function.comp_apply,slotProduct,resolved_strip]
    rfl
  have he : (stripped L x c).map (cycleSign x) = c.map (cycleSign x) := by
    rw [stripped,List.map_map]
    rfl
  simp only [averagedTarget,tags_many,he,hs,mean_strip]

end MeanStrip

section Fibre
variable (Q : Quadrature d m) (w : Word d x.t) (ρ : Fin x.t → Fin m)

/-- The factor left after removing A20. -/
def rawAverage (c : List (Part d x.t)) : ℂ :=
  (c.map (cycleSign x)).prod *
    (∫ z, (c.map (slotProduct L p x Q w ρ z.1)).prod *
      (∫ t, meanProduct L p x w c (embed L p x z t) ∂tailLaw L p x)
      ∂D7.sampleLaw L p x)

/-- The denominator is the unrestricted number of choices. The numerator
is the number of occurrences surviving the contact checks. -/
def fibreWeight (c : List (Part d x.t)) (n : ℕ) : ℂ :=
  (n : ℂ) / (choices x (c.flatMap (tags L x w)) : ℂ)

theorem moments_inverse (es : List (Pair x)) : moments x es = (choices x es : ℂ)⁻¹ := by
  by_cases hs : supplied x es
  · exact (inv_eq_of_mul_eq_one_right (choices_moments x es hs)).symm
  rw [lone_zero x hs]
  unfold supplied at hs
  obtain ⟨a,ha⟩ := not_forall.mp hs
  obtain ⟨hr,hk⟩ := not_not.mp ha
  have he : choices x es = 0 := prod_eq_zero (mem_univ a) (by simp [hr,hk])
  rw [he,Nat.cast_zero,inv_zero]

open Classical in
def fibreSum (cs : List (List (Part d x.t))) : ℂ :=
  letI : BEq (List (Part d x.t)) := instBEqOfDecidableEq
  let ds := cs.map (stripped L x)
  ∑ c ∈ ds.toFinset, fibreWeight L x w c (ds.count c) * rawAverage L p x Q w ρ c

theorem group_scalar (cs : List (List (Part d x.t))) :
    (cs.map (averagedTarget L p x Q w ρ)).sum = fibreSum L p x Q w ρ cs := by
  classical
  let : BEq (List (Part d x.t)) := instBEqOfDecidableEq
  let ds := cs.map (stripped L x)
  have he : (cs.map (averagedTarget L p x Q w ρ)) =
      ds.map (averagedTarget L p x Q w ρ) := by
    unfold ds
    rw [List.map_map]
    exact List.map_congr_left fun c _ => (target_strip L p x w Q ρ c).symm
  rw [he,Finset.sum_list_map_count]
  unfold fibreSum
  refine sum_congr rfl fun c _ => ?_
  change ds.count c • (rawAverage L p x Q w ρ c * moments x (c.flatMap (tags L x w))) =
    fibreWeight L x w c (ds.count c) * _
  rw [nsmul_eq_mul,moments_inverse,fibreWeight,div_eq_mul_inv]
  ring

theorem full_fibre (c : List (Part d x.t)) (hs : supplied x (c.flatMap (tags L x w))) :
    fibreWeight L x w c (choices x (c.flatMap (tags L x w))) = 1 := by
  rw [fibreWeight,div_eq_mul_inv,← moments_inverse]
  exact choices_moments x _ hs

end Fibre

section Classes
variable (w : Word d x.t)

private theorem in_alphabet {c : List (Part d x.t)} (hc : c ∈ placements L p x w)
    (I : Part d x.t) (hI : I ∈ c) : I ∈ parts L p x := by
  classical
  obtain ⟨a,ha,hs⟩ := List.mem_flatMap.mp (List.mem_filter.mp hc).1
  exact mem_biUnion.mpr ⟨w,mem_univ _,List.mem_toFinset.mpr
    (List.mem_flatten.mpr ⟨c,List.mem_flatMap.mpr ⟨a,ha,hs⟩,hI⟩)⟩

private theorem idx_map_inj {α : Type} [BEq α] [LawfulBEq α]
    (alphabet : List α) (l r : List α)
    (hl : ∀ x ∈ l, x ∈ alphabet)
    (h : l.map (alphabet.idxOf ·) = r.map (alphabet.idxOf ·)) : l = r := by
  induction l generalizing r with
  | nil => simpa using h.symm
  | cons a l ih =>
    cases r with
    | nil => contradiction
    | cons b r =>
      obtain ⟨he,ht⟩ := List.cons.inj h
      exact congrArg₂ List.cons ((List.idxOf_inj (hl a (List.mem_cons_self ..))).mp he)
        (ih r (fun x hx => hl x (List.mem_cons_of_mem _ hx)) ht)

/-- On the pre-grid alphabet the coded scalar class is precisely the
ordered list of stripped parts, including repetitions. -/
theorem class_iff {c e : List (Part d x.t)} (hc : c ∈ placements L p x w) :
    classKey L p x c = classKey L p x e ↔ stripped L x c = stripped L x e := by
  classical
  let α := (parts L p x).toList.map (D4.strip L)
  have he (l : List (Part d x.t)) :
      classKey L p x l = (stripped L x l).map (α.idxOf ·) := by
    rw [stripped,List.map_map]
    rfl
  rw [he,he]
  refine ⟨idx_map_inj α _ _ ?_,congrArg (List.map (α.idxOf ·))⟩
  intro I hi
  obtain ⟨J,hj,rfl⟩ := List.mem_map.mp hi
  exact List.mem_map.mpr ⟨J,mem_toList.mpr (in_alphabet L p x w hc _ hj),rfl⟩

theorem class_value (Q : Quadrature d m) (ρ : Fin x.t → Fin m)
    {c e : List (Part d x.t)} (hc : c ∈ placements L p x w)
    (he : classKey L p x c = classKey L p x e) :
    averagedTarget L p x Q w ρ c = averagedTarget L p x Q w ρ e := by
  rw [← target_strip L p x w Q ρ c,(class_iff L p x w hc).mp he,target_strip]

end Classes

section MatrixRows

variable (w : Word d x.t) (z : D6.Sample L p x) (t : Tail L p x)
local notation "E" => embed L p x z t
local notation "E₀" => embed L p x z (Matrix.initial L p x)

def matrixRows (c : List (Part d x.t)) := (ordered x c).map fun e => e.2.1

theorem matrix_length (c : List (Part d x.t)) :
    (matrixRows x c).length = (c.flatMap fun I => D4.rows I.recd).length := by
  induction c with
  | nil => rfl
  | cons I c ih =>
    simp only [matrixRows,List.length_map,ordered,List.flatMap_cons,List.length_append] at ih ⊢
    rw [ih]

theorem strip_length (c : List (Part d x.t)) :
    (matrixRows x (stripped L x c)).length = (matrixRows x c).length := by
  induction c with
  | nil => rfl
  | cons I c ih =>
    simp only [matrix_length,stripped,List.map_cons,List.flatMap_cons,List.length_append,
      rows_strip,List.length_map] at ih ⊢
    rw [ih]

theorem matrix_bound {c : List (Part d x.t)} (hc : c ∈ placements L p x w) :
    (matrixRows x c).length ≤ D7.occurrences L p x := by
  obtain ⟨a,ha,hs⟩ := List.mem_flatMap.mp (List.mem_filter.mp hc).1
  have hb := D5.le_preGridMax L p x (fun _ => D7.syntaxCount L p x) w ha hs
  rw [matrix_length]
  exact le_trans (Nat.le_add_left ..) (hb.trans (le_max_left ..))

theorem row_scale (a : Entry d) (D : Labels x) :
    averagedRow L p x w E a D =
      Matrix.ratio L p x t a.2.1 * averagedRow L p x w E₀ a D := by
  unfold averagedRow
  split
  · rw [mul_zero]
  · rename_i i _
    rw [show lawRow L p x w E a.1 i a.2 D 1 = _ from
      Matrix.law_scale L p x z t w a.1 a.2 i D]
    exact mul_left_comm ..

theorem matrix_scale (c : List (Part d x.t)) :
    meanProduct L p x w c E = ((matrixRows x c).map (Matrix.ratio L p x t)).prod *
      meanProduct L p x w c E₀ := by
  unfold meanProduct
  simp_rw [row_scale L p x w z t]
  rw [prod_mul_distrib,matrixRows,List.map_map,indexed_prod]
  rfl

theorem matrix_integral (c : List (Part d x.t))
    (hc : (matrixRows x c).length ≤ D7.occurrences L p x) :
    (∫ u, meanProduct L p x w c (embed L p x z u) ∂tailLaw L p x) =
      Matrix.factor L p x (matrixRows x c) * meanProduct L p x w c E₀ := by
  rw [← Matrix.integrate_ratio L p x _ hc,← integral_mul_const]
  exact integral_congr_ae (Filter.Eventually.of_forall fun u => matrix_scale L p x w z u c)

variable (Q : Quadrature d m) (ρ : Fin x.t → Fin m)

/-- Average with the private matrix variables already eliminated.
The zero atom multiplies each matrix entry by 2, so the factor divides
by the same power of 2 when all matrix outputs are distinct. -/
def matrixAverage (c : List (Part d x.t)) : ℂ :=
  (c.map (cycleSign x)).prod * Matrix.factor L p x (matrixRows x c) *
    (∫ z, (c.map (slotProduct L p x Q w ρ z.1)).prod *
      meanProduct L p x w c (embed L p x z (Matrix.initial L p x)) ∂D7.sampleLaw L p x)

theorem raw_matrix (c : List (Part d x.t))
    (hc : (matrixRows x c).length ≤ D7.occurrences L p x) :
    rawAverage L p x Q w ρ c = matrixAverage L p x w Q ρ c := by
  unfold rawAverage matrixAverage
  rw [mul_assoc]
  apply congrArg (_ * ·)
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  dsimp only
  rw [matrix_integral L p x w a c hc,mul_left_comm]

open Classical in
def matrixSum (cs : List (List (Part d x.t))) : ℂ :=
  letI : BEq (List (Part d x.t)) := instBEqOfDecidableEq
  let ds := cs.map (stripped L x)
  ∑ c ∈ ds.toFinset, fibreWeight L x w c (ds.count c) * matrixAverage L p x w Q ρ c

theorem fibre_matrix (cs : List (List (Part d x.t)))
    (hc : ∀ c ∈ cs, c ∈ placements L p x w) :
    fibreSum L p x Q w ρ cs = matrixSum L p x w Q ρ cs := by
  classical
  unfold fibreSum matrixSum
  refine sum_congr rfl fun c h => ?_
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  rw [raw_matrix L p x w Q ρ _ (by rw [strip_length]; exact matrix_bound L p x w (hc e he))]

end MatrixRows

namespace Matrix
open D7
local notation "Id₀" => Identifier L p x
open ConcreteC (vEnc vDec vDec_vEnc)

/-- The reserved code fits even when the last vertex has the largest
possible rank. The short suffix has value 2 in the D6 alphabet. -/
theorem reserved (q : D8.Dart x) :
    Nat.pair (vEnc q.1) (Nat.pair (vEnc q.2 + 1) 2) ∈ (D6.hidden x L p).toV2.Ard := by
  change _ ∈ D6.addresses x (horizon L p x)
  have hl : vEnc q.2 + 1 ≤ Fintype.card x.V := (Fintype.equivFin x.V q.2).isLt
  have hlen : vEnc q.2 + 1 ≤ horizon L p x :=
    hl.trans ((le_max_right ..).trans (le_max_left ..))
  refine mem_biUnion.mpr ⟨q.1,mem_univ _,mem_biUnion.mpr
    ⟨vEnc q.2 + 1,mem_Icc.mpr ⟨by omega,hlen⟩,mem_image.mpr ⟨2,mem_range.mpr ?_,rfl⟩⟩⟩
  have hb : 2 < ConcreteCA1.L.codeAT d :=
    lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_left (by omega : 2 ≤ d+2) 2)
  exact hb.trans_le (Nat.le_self_pow (by omega) _)

def dartId (q : D8.Dart x) : Id₀ :=
  .inr (.inr (.inl ⟨_,reserved L p x q⟩))

theorem coord_dart (q : D8.Dart x) : coord L p x q = some (dartId L p x q) := by
  simp only [coord,dif_pos (reserved L p x q),dartId]

theorem dart_inj : Function.Injective (dartId L p x) := by
  intro q r h
  have he := congrArg Subtype.val (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h)))
  change Nat.pair (vEnc q.1) (Nat.pair (vEnc q.2 + 1) 2) =
    Nat.pair (vEnc r.1) (Nat.pair (vEnc r.2 + 1) 2) at he
  have hd := congrArg (fun n : ℕ =>
    (vDec x.P n.unpair.1,vDec x.P (n.unpair.2.unpair.1-1))) he
  simpa only [Nat.unpair_pair,Nat.add_sub_cancel,vDec_vEnc,Prod.mk.eta] using hd

def darts (rs : List RowD) : List (D8.Dart x) :=
  rs.filterMap fun r =>
    if r.ch = .mat then some (D4.undart x (r.matIO.getD (0,0)).1) else none

theorem ids_eq (rs : List RowD) :
    ids L p x rs = (darts x rs).map (dartId L p x) := by
  unfold ids darts
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    by_cases h : r.ch = .mat <;> simp [outId,h,coord_dart,ih]

open Classical in
theorem factor_eq (rs : List RowD) :
    factor L p x rs = if (darts x rs).Nodup then 1 / 2 ^ (darts x rs).length else 0 := by
  have he : ((darts x rs).map (dartId L p x)).Nodup ↔ (darts x rs).Nodup :=
    ⟨List.Nodup.of_map _, List.Nodup.map (dart_inj L p x)⟩
  simp only [factor,ids_eq,List.length_map,he]

end Matrix

theorem repeated_matrix (w : Word d x.t) (Q : Quadrature d m) (ρ : Fin x.t → Fin m)
    (c : List (Part d x.t)) (h : ¬ (Matrix.darts x (matrixRows x c)).Nodup) :
    matrixAverage L p x w Q ρ c = 0 := by
  simp only [matrixAverage,Matrix.factor_eq,if_neg h,mul_zero,zero_mul]


section Groups

open Stretch

variable (w : Word d x.t) (Q : Quadrature d m) (ρ : Fin x.t → Fin m)

def projected (r : Replay d x.t) (bs : List (D4.Block d)) :=
  matrixSum L p x w Q ρ (fromBlocks L p x w r bs)

def groupDifference (U : Replay d x.t → Links x) (r : Replay d x.t) :=
  ((D4.group L.block.g r r.work []).map fun bs =>
    projected L p x w Q ρ r bs - Stretch.test L p x w Q ρ r (U r) bs).sum

theorem projected_sum {r : Replay d x.t} (hr : r ∈ residual L p x w) :
    ((D4.group L.block.g r r.work []).map (projected L p x w Q ρ r)).sum =
      ((accepted L p x w r).map (averagedTarget L p x Q w ρ)).sum := by
  rw [accepted_eq L p x w hr,SCGen.sum_map_flatMap]
  apply congrArg List.sum
  refine List.map_congr_left fun bs hbs => ?_
  rw [group_scalar,projected]
  symm
  refine fibre_matrix L p x w Q ρ _ ?_
  intro c hc
  apply accepted_placement L p x w c hr
  rw [accepted_eq L p x w hr]
  exact List.mem_flatMap.mpr ⟨bs,hbs,hc⟩

theorem difference_eq (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (U : Replay d x.t → Links x) {r : Replay d x.t} (ha : r ∈ residual L p x w) :
    groupDifference L p x w Q ρ U r =
      ((accepted L p x w r).map (averagedTarget L p x Q w ρ)).sum - spinTarget L p x Q w ρ r := by
  rw [← projected_sum L p x w Q ρ ha,
    ← test_sum L p x w Q ρ r hd hr hg (List.mem_filter.mp ha).1 (U r)]
  unfold groupDifference
  generalize D4.group L.block.g r r.work [] = bs
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    ring

end Groups

section Assembly
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)

/-- At each positive degree, compare the unsplit replay with the signed
sum using the averaged deformation of each issued row. All incidences
are counted in their original list order. -/
theorem agreement_of_averages (ho : OK (L₀).K ε p x)
    (hm : BoundaryMass L₀ p x)
    (he : ∀ w : Word d x.t, x.P.live w → ∀ ρ (δ : A3), δ ≠ 0 →
      let l := (residual L₀ p x w).filter fun a => decide (a.src.degree p.R = δ)
      ((l.flatMap (accepted L₀ p x w)).map (averagedTarget L₀ p x Q w ρ)).sum =
      (l.map (spinTarget L₀ p x Q w ρ)).sum) :
    Agreement (make hd Q ε h p x) := by
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  apply agreement_of_slots p x hd Q ε h ho
  intro w hw ρ δ hδ
  dsimp only
  refine Eq.trans ?_ (he w hw ρ δ hδ)
  apply congrArg List.sum
  apply List.map_congr_left
  intro c hc
  obtain ⟨a,ha,hc⟩ := List.mem_flatMap.mp hc
  have hp := accepted_placement L₀ p x w c (List.mem_filter.mp ha).1 hc
  exact split_average p x Q w ρ c hd ε h hp (separate_emitters L₀ p x w hw ho.1 hg hp)
    (distinct_of_placement L₀ p x w c hd hw ho.1 hg hp)
    (coherent_of_mass L₀ p x w c hd hw ho.1 hg (P6.grid hd Q ε h p x).2.1.2.1
      (delta_le hd Q ε h) hp (mass_of_boundary L₀ p x ho.1 hg (delta_le hd Q ε h) hm))

/-- Regroup with exact scalar-arrow multiplicities. The right side
retains the joint spin and permutation averages of the original packets. -/
theorem agreement_of_fibres (ho : OK (L₀).K ε p x)
    (hm : BoundaryMass L₀ p x)
    (he : ∀ w : Word d x.t, x.P.live w → ∀ ρ (δ : A3), δ ≠ 0 →
      let l := (residual L₀ p x w).filter fun a => decide (a.src.degree p.R = δ)
      fibreSum L₀ p x Q w ρ (l.flatMap (accepted L₀ p x w)) =
      (l.map (spinTarget L₀ p x Q w ρ)).sum) :
    Agreement (make hd Q ε h p x) := by
  apply agreement_of_averages p x hd Q ε h ho hm
  intro w hw ρ δ hδ
  dsimp only
  rw [group_scalar]
  exact he w hw ρ δ hδ

/-- With scalar destinations and the matrix multiplicity law integrated
out, only the signed projection identity and exposed boundary reads remain. -/
theorem agreement_of_matrix (ho : OK (L₀).K ε p x)
    (hm : BoundaryMass L₀ p x)
    (he : ∀ w : Word d x.t, x.P.live w → ∀ ρ (δ : A3), δ ≠ 0 →
      let l := (residual L₀ p x w).filter fun a => decide (a.src.degree p.R = δ)
      matrixSum L₀ p x w Q ρ (l.flatMap (accepted L₀ p x w)) =
      (l.map (spinTarget L₀ p x Q w ρ)).sum) :
    Agreement (make hd Q ε h p x) := by
  apply agreement_of_fibres p x hd Q ε h ho hm
  intro w hw ρ δ hδ
  dsimp only
  refine Eq.trans (fibre_matrix L₀ p x w Q ρ _ ?_) (he w hw ρ δ hδ)
  intro c hc
  obtain ⟨a,ha,hc⟩ := List.mem_flatMap.mp hc
  exact accepted_placement L₀ p x w c (List.mem_filter.mp ha).1 hc


/-- Signed cancellation may still pair different histories or groups.
Each grouping uses the actual path's declarations. Its comparison term
uses the same D3 permutation at every leaf and every free table. -/
theorem agreement_of_groups (ho : OK (L₀).K ε p x) (hm : BoundaryMass L₀ p x)
    (he : ∀ w : Word d x.t, x.P.live w → ∀ ρ (δ : A3), δ ≠ 0 →
      let l := (residual L₀ p x w).filter fun a => decide (a.src.degree p.R = δ)
      ∃ U, (l.map (groupDifference L₀ p x w Q ρ U)).sum = 0) :
    Agreement (make hd Q ε h p x) := by
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  apply agreement_of_averages p x hd Q ε h ho hm
  intro w hw ρ δ hδ
  let l := (residual L₀ p x w).filter fun a => decide (a.src.degree p.R = δ)
  obtain ⟨U,hu⟩ := he w hw ρ δ hδ
  have aux (s : List (Replay d x.t)) (hs : ∀ r ∈ s, r ∈ residual L₀ p x w) :
      (s.map (groupDifference L₀ p x w Q ρ U)).sum =
        ((s.flatMap (accepted L₀ p x w)).map (averagedTarget L₀ p x Q w ρ)).sum -
          (s.map (spinTarget L₀ p x Q w ρ)).sum := by
    induction s with
    | nil => simp
    | cons r s ih =>
      rw [List.map_cons,List.sum_cons,
        difference_eq L₀ p x w Q ρ hd ho.1 hg U (hs r List.mem_cons_self),
        ih (fun y hy => hs y (List.mem_cons_of_mem _ hy))]
      simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
      ring
  exact sub_eq_zero.mp ((aux l (fun _ hr => (List.mem_filter.mp hr).1)).symm.trans hu)

end Assembly

section Restricted
open Shuffle D4

variable (w : Word d x.t) (Q : Quadrature d m) (ρ : Fin x.t → Fin m)

/-- At the start of every source, the words visible in a block are those
of the restricted start, up to collapsing runs of obstacles
(`Shuffle.init_tracks`). -/
theorem test_restricted (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {a : Replay d x.t} (ha : a ∈ finals L p x (permanents x.P w))
    {bs : List (Block d)} (hbs : bs ∈ D4.group L.block.g a a.work []) (U : Stretch.Links x) :
    Stretch.test L p x w Q ρ a U bs = restricted x w L p Q ρ a U bs := by
  symm
  refine restricted_of_follows Q x w L p ρ hd hr hg ha hbs U fun b hb => ?_
  obtain ⟨l,_,he,_⟩ := P7.local_replay Q hd L p x _ (D3.draw w ρ) a ha
  have hal := allocate hd hr hg Q ρ ha he hbs
  have hc := hal.covers_work hd hr hg ha hbs
  have ha' : a ∈ P3.layer L p x w (rounds L p x (permanents x.P w)) := ha
  obtain ⟨ys,hy,_⟩ := follows_induction hd hr hg hal.sorted hb
    (fun s hs hcs => init_tracks hd hr hg hal.sorted hb hs hcs) ha' hc
  exact ⟨ys,hy⟩

variable (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)

/-- The comparison of each grouping is now with the product of the local
slot sums of its blocks, one restricted replay per block. -/
theorem agreement_of_restricted (ho : OK (L₀).K ε p x) (hm : BoundaryMass L₀ p x)
    (he : ∀ w : Word d x.t, x.P.live w → ∀ ρ (δ : A3), δ ≠ 0 →
      let l := (residual L₀ p x w).filter fun a => decide (a.src.degree p.R = δ)
      ∃ U : Replay d x.t → Stretch.Links x, (l.map fun r =>
        ((D4.group (L₀).block.g r r.work []).map fun bs =>
          projected L₀ p x w Q ρ r bs - restricted x w L₀ p Q ρ r (U r) bs).sum).sum = 0) :
    Agreement (make hd Q ε h p x) := by
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  apply agreement_of_groups p x hd Q ε h ho hm
  intro w hw ρ δ hδ
  obtain ⟨U,hU⟩ := he w hw ρ δ hδ
  refine ⟨U,Eq.trans ?_ hU⟩
  apply congrArg List.sum
  refine List.map_congr_left fun r hr => ?_
  have hf := (List.mem_filter.mp (List.mem_filter.mp hr).1).1
  unfold groupDifference
  apply congrArg List.sum
  refine List.map_congr_left fun bs hbs => ?_
  rw [test_restricted L₀ p x w Q ρ hd ho.1 hg hf hbs]

end Restricted

end P7
end CritFPTAS.CA1V2J
