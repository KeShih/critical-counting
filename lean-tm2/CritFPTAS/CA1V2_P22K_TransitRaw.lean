import CritFPTAS.CA1V2_P22K_TransitWins
import CritFPTAS.CA1V2_P22K_A1_2_Local

/-! # P22K. Transport of raw dependencies, including both signed windows (packets.md:106–123). -/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open private P5.part_shape P5.Shape.depends from CritFPTAS.CA1V2_P5
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {d : ℕ} {L : Plan d} {p : Par} {x : Instc d}
  {v w : Word d x.t} {q : D11.Record L p x} {σ : Equiv.Perm ℕ}
  {I J : Part d x.t} {i : ℕ} (P : Pass L p x v w q σ)

namespace Support

private theorem raw_eq (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {c : D11.Parts x} (hc : c ∈ recorded L p x v) (hi : I ∈ c) :
    D11.raw L x I = D4.depends L.block x.t I.recd := by
  classical
  have hpl : c ∈ D8.placements L p x v := (List.mem_filter.mp hc).1
  have hm : I ∈ parts L p x := mem_biUnion.mpr ⟨v,mem_univ _,List.mem_toFinset.mpr
    (List.mem_flatten.mpr ⟨_,(List.mem_filter.mp hpl).1,hi⟩)⟩
  obtain ⟨_,_,_,_,_,_,hs⟩ := P5.part_shape p x L hr hg hm
  obtain ⟨z,hz,hzc⟩ := List.mem_map.mp ((P21.Occurrence.placed_map L p x v).symm ▸ hpl :
    c ∈ (P21.Occurrence.placed L p x v).map Prod.snd)
  have hp := P16.altAgy.W2.inPad_of_placed hr hg
    (show (z.1,c) ∈ P21.Occurrence.placed L p x v by rw [← hzc]; exact hz) hi
  unfold D11.raw
  rw [P5.Shape.depends hs]
  apply union_eq_left.mpr
  intro k hk
  obtain ⟨hk,ht⟩ := mem_inter.mp hk
  refine mem_inter.mpr ⟨mem_union_left _ (mem_union_left _ ?_),ht⟩
  rcases mem_union.mp hk with h|h
  · exact h
  exact mem_union_left _ (mem_union_left _ (hp.marks_sub _ h))

private theorem receipt_times (R : IRec2 d) (σ : Equiv.Perm ℕ) :
    (D4.receipts (recd σ R)).map (fun r => r.2.2.unpair.1) =
      ((D4.receipts R).map fun r => r.2.2.unpair.1).map σ := by
  simp only [D4.receipts,D4.rows,recd,base,List.zip_map,List.map_filterMap,
    List.filterMap_map]
  congr 1
  funext r
  cases hd : r.1.decl <;> cases hw : r.1.wit <;>
    simp [Prod.map,Function.comp,row,hd,hw,paired]

private theorem test_mem (R : IRec d) (i : ℕ) :
    i ∈ (R.rows.filterMap D4.testAt).toFinset.biUnion (fun z =>
        Ico (z.1+1) (z.1+1+z.2)) ↔
    ∃ r ∈ R.rows, ∃ n, D4.testAt r = some (r.pos,n) ∧ r.pos < i ∧ i ≤ r.pos+n := by
  constructor
  · intro hi
    obtain ⟨z,hz,hi⟩ := mem_biUnion.mp hi
    obtain ⟨r,hr,he⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hz)
    have e : z.1 = r.pos := by
      unfold D4.testAt at he
      split at he <;> first | contradiction | (cases he; rfl)
    have hm := mem_Ico.mp hi
    exact ⟨r,hr,z.2,by rw [← e]; exact he,by omega,by omega⟩
  · rintro ⟨r,hr,n,he,hl,hu⟩
    exact mem_biUnion.mpr ⟨(r.pos,n),List.mem_toFinset.mpr
      (List.mem_filterMap.mpr ⟨r,hr,he⟩),mem_Ico.mpr (by dsimp only; omega)⟩

private theorem row_test (r : RowD) (σ : Equiv.Perm ℕ) (n : ℕ) :
    D4.testAt (row σ r) = some ((row σ r).pos,n) ↔ D4.testAt r = some (r.pos,n) := by
  cases ht : r.term <;> simp [D4.testAt,row,ht]

private theorem tgt_mem (R : IRec d) (σ : Equiv.Perm ℕ) (i : ℕ) :
    i ∈ R.tgts ↔ σ i ∈ (base σ R).tgts := by
  simp [IRec.tgts,base,List.mem_filterMap,row,Option.map_eq_some_iff]

include P

private theorem clip {a b i : ℕ} (hab : a ≤ b) (hit : i ≤ x.t)
    (hu : ∀ k, a ≤ k → k ≤ b → k ≤ x.t →
      D6.vertex x v k ∈ D11.required L p x v q.parts q.neg) :
    (a ≤ i ∧ i ≤ b) ↔ (σ a ≤ σ i ∧ σ i ≤ σ a + (b-a)) := by
  have hσ := P.le hit
  by_cases ha : a ≤ x.t
  swap
  · have := P.outside a (by omega)
    omega
  have hs : D11.sites x v (Icc a (min x.t b)) ⊆ D11.required L p x v q.parts q.neg := by
    intro z hz
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    have := mem_Icc.mp hk
    exact hu k (by omega) (by omega) (by omega)
  have shift (k : ℕ) (hl : a ≤ k) (hr : k ≤ b) (ht : k ≤ x.t) : σ k + a = σ a + k :=
    P.interval (min_le_left _ _) hs (mem_Icc.mpr (by omega)) (mem_Icc.mpr (by omega))
  constructor
  · rintro ⟨hl,hr⟩
    have := shift i hl hr hit
    omega
  · rintro ⟨hl,hr⟩
    let k := σ i + a - σ a
    have hk : k ≤ x.t := by
      by_contra! ht
      have hbt : x.t ≤ b := by unfold k at ht; omega
      obtain ⟨h₁,h₂⟩ := P.clock x.t le_rfl (hu x.t ha hbt le_rfl)
      have h₃ := Dictionary.right_edge x w v h₂
      have h₄ := shift x.t ha hbt le_rfl
      unfold k at ht
      omega
    have hsk := shift k (by unfold k; omega) (by unfold k; omega) hk
    have e : k = i := σ.injective (by unfold k at hsk ⊢; omega)
    unfold k at e
    omega

private theorem forward {r : RowD} {n : ℕ} (hI : I ∈ q.parts)
    (hr : r ∈ I.recd.base.rows) (hit : i ≤ x.t)
    (hu : ∀ k, r.pos < k → k ≤ r.pos+n → k ≤ x.t → k ∈ D11.raw L x I) :
    (r.pos < i ∧ i ≤ r.pos+n) ↔ (σ r.pos < σ i ∧ σ i ≤ σ r.pos+n) := by
  have hs : r.pos ≠ i ↔ σ r.pos ≠ σ i := not_congr σ.injective.eq_iff.symm
  have hc := clip P (Nat.le_add_right r.pos n) hit (by
    intro k hl hu' ht
    rcases hl.eq_or_lt with e|hl'
    · subst k
      exact rowBand_required (v := v) hI hr (mem_image_of_mem _ (mem_Icc.mpr (by omega)))
    exact Contour.core_mem p x L v _ _ k ht (mem_union_left _
      (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨I,hI,mem_toList.mpr (hu k hl' hu' ht)⟩))))
  omega

private theorem pad_iff (hg : 1 ≤ L.block.g) (hI : I ∈ q.parts) (hit : i ≤ x.t) :
    i ∈ I.recd.base.pad L.block.toV1 ↔ σ i ∈ (base σ I.recd.base).pad L.block.toV1 := by
  have hf : (base σ I.recd.base).first = σ I.recd.base.first := by
    unfold IRec.first base
    cases I.recd.base.str <;> rfl
  have hl : (base σ I.recd.base).last = σ I.recd.base.last := rfl
  have hwf := wf4_of_records L p x hg P.record hI
  have hfl : I.recd.base.first ≤ I.recd.base.last := hwf.2.2.1
  have hlt := hwf.last_le hg
  have ha := P.window hg hI (i := I.recd.base.first-1) (by omega) (by omega)
  have hb := P.window hg hI (i := I.recd.base.last) (by omega) (by omega)
  have hz := P.window hg hI (i := I.recd.base.first) (by omega) (by omega)
  have he := Dictionary.left_edge x w v hz.2.1
  have h1 := ha.2.2.1
  have h2 := hb.2.2.1
  have hc := clip P (a := I.recd.base.first-1) (b := I.recd.base.last + L.block.g - 1)
    (by omega) hit (fun _ _ _ _ => required_window L p x hg P.record hI (by omega) (by omega))
  simp only [IRec.pad,padIv,ell0,hf,hl,mem_Icc]
  change (_ ∧ i ≤ I.recd.base.last + L.block.g - 1) ↔
    (_ ∧ σ i ≤ σ I.recd.base.last + L.block.g - 1)
  omega

private theorem tests_iff (hI : I ∈ q.parts) (hit : i ≤ x.t)
    (hdep : D11.raw L x I = D4.depends L.block x.t I.recd) :
    (∃ r ∈ I.recd.base.rows, ∃ n, D4.testAt r = some (r.pos,n) ∧ r.pos < i ∧ i ≤ r.pos+n) ↔
    (∃ r ∈ (base σ I.recd.base).rows, ∃ n, D4.testAt r = some (r.pos,n) ∧
        r.pos < σ i ∧ σ i ≤ r.pos+n) := by
  simp only [base,List.mem_map,exists_exists_and_eq_and,row_test]
  refine exists_congr fun r => and_congr_right fun hr =>
    exists_congr fun n => and_congr_right fun hn => ?_
  exact forward P (n := n) hI hr hit (by
    intro k hl hu ht
    rw [hdep]
    exact mem_inter.mpr ⟨mem_union_right _ ((test_mem _ _).mpr ⟨r,hr,n,hn,hl,hu⟩),
      mem_range.mpr (by omega)⟩)

private theorem dep_iff (hg : 1 ≤ L.block.g) (hI : I ∈ q.parts)
    (hdep : D11.raw L x I = D4.depends L.block x.t I.recd) (i : ℕ) :
    i ∈ D4.depends L.block x.t I.recd ↔ σ i ∈ D4.depends L.block x.t (recd σ I.recd) := by
  by_cases hit : i ≤ x.t
  swap
  · simp [D4.depends,P.outside i (by omega),show ¬ i < x.t + 1 by omega]
  have hσ := P.le hit
  simp only [D4.depends,IRec.supp,mem_inter,mem_range,mem_union,
    Nat.lt_succ_of_le hit,Nat.lt_succ_of_le hσ,and_true,test_mem,receipt_times]
  refine or_congr (or_congr (or_congr (or_congr (pad_iff P hg hI hit) (by simp [recd,P.wins_eq hg hI,mem_image]))
    (tgt_mem _ σ i)) ?_) (tests_iff P hI hit hdep)
  simp

end Support

include P in
theorem Pass.raw_transport (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hI : I ∈ q.parts)
    (hIJ : Rel σ I J) {c : D11.Parts x} (hc : c ∈ recorded L p x w) (hJ : J ∈ c) :
    (D11.raw L x I).image σ = D11.raw L x J ∧ D11.raw L x I ⊆ range (x.t+1) := by
  have he := Support.raw_eq hr hg (Contour.record_data p x L v q P.record).1 hI
  rw [he,Support.raw_eq hr hg hc hJ,hIJ.recEq]
  refine ⟨?_,fun _ h => (mem_inter.mp h).2⟩
  ext j
  obtain ⟨i,rfl⟩ := σ.surjective j
  simpa [mem_image] using Support.dep_iff P (by omega) hI he i

#print axioms Pass.raw_transport
end CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
end
