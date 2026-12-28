import CritFPTAS.CA1V2_P22K_TransitI

/-! # P22K. Local clocks on supported reports (packets.md:106–123) -/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
open Finset AH AH.N ReadoutAsm CA2 SC.Phi P21 SC.Phi.N.lemmaB_inj_aux
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {d t : ℕ} {L : Plan d} {p : Par} {x : Instc d}
  {v w : Word d x.t} {q : D11.Record L p x} {σ : Equiv.Perm ℕ}
  {I : Part d x.t} {r : RowD} {i j a b R : ℕ}
variable (P : Pass L p x v w q σ)
include P

theorem Pass.le (hi : i ≤ x.t) : σ i ≤ x.t := by
  by_contra! h
  have ht := σ.injective (P.outside _ h)
  omega

theorem Pass.interval (hb : b ≤ x.t)
    (hu : D11.sites x v (Icc a b) ⊆ D11.required L p x v q.parts q.neg)
    (hi : i ∈ Icc a b) (hj : j ∈ Icc a b) : σ i + j = σ j + i := by
  simp only [mem_Icc] at hi hj
  have get (k : ℕ) (hk : a ≤ k ∧ k ≤ b) :=
    P.clock k (by omega) (hu (mem_image_of_mem _ (mem_Icc.mpr hk)))
  have hu' : D11.sites x v (Ico a (a + (b+1-a))) ⊆ D11.required L p x v q.parts q.neg := by
    convert hu using 2
    ext k
    simp only [mem_Icc,mem_Ico]
    omega
  obtain ⟨ha,ea⟩ := get a (by omega)
  have shift (k : ℕ) (hk : a ≤ k ∧ k ≤ b) : σ k = σ a + (k-a) := by
    obtain ⟨hk',ek⟩ := get k hk
    obtain ⟨hm,em⟩ := Dictionary.interval_shift x w v P.liveW P.agree
      (by omega) hu' (k-a) (by omega) ha (congrArg Prod.fst ea)
    rw [show a + (k-a) = k by omega] at em
    exact Reports.simple x w P.liveW _ _ hk' hm (congrArg Prod.fst (ek.symm.trans em))
  rw [shift i hi, shift j hj]
  omega

theorem Pass.window (hg : 1 ≤ L.block.g) (hI : I ∈ q.parts)
    (hl : I.recd.base.first - (L.block.g+3) ≤ i)
    (hr : i ≤ min x.t (I.recd.base.last + 2*L.block.g + 1)) :
    σ i ≤ x.t ∧ Reports.raw x v i = Reports.raw x w (σ i) ∧
    σ i + I.recd.base.first = σ I.recd.base.first + i ∧
    (i ∈ permanents x.P v ↔ σ i ∈ permanents x.P w) := by
  obtain ⟨hσ,he⟩ := P.clock i (hr.trans (min_le_left _ _))
    (required_window L p x hg P.record hI hl hr)
  have hm := T3.margin_window L p x hg P.record hI hl hr
  refine ⟨hσ,he,?_,Dictionary.permanent L p x w v P.liveW P.liveV q P.agree
    P.verdict i hm _ hσ (congrArg Prod.fst he)⟩
  have hwf := wf4_of_records L p x hg P.record hI
  have hfl : I.recd.base.first ≤ I.recd.base.last := hwf.2.2.1
  have hlt := hwf.last_le hg
  refine P.interval (min_le_left _ _) ?_ (mem_Icc.mpr ⟨hl,hr⟩) (mem_Icc.mpr (by omega))
  intro z hz
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
  exact required_window L p x hg P.record hI (mem_Icc.mp hk).1 (mem_Icc.mp hk).2

omit P in
theorem rowBand_required (hI : I ∈ q.parts) (hr : r ∈ I.recd.base.rows) :
    D11.sites x v (D11.rowBand L x I.recd r) ⊆ D11.required L p x v q.parts q.neg := by
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  exact mem_union_left _ (mem_image_of_mem _ (mem_union_right _ (List.mem_toFinset.mpr
    (List.mem_flatMap.mpr ⟨I,hI,List.mem_flatMap.mpr ⟨r,hr,mem_toList.mpr hi⟩⟩))))

theorem Pass.rowBand (hI : I ∈ q.parts) (hr : r ∈ I.recd.base.rows) (ht : r.pos ≤ x.t)
    (hi : i ∈ D11.rowBand L x I.recd r) :
    σ i ≤ x.t ∧ Reports.raw x v i = Reports.raw x w (σ i) ∧
    σ i + r.pos = σ r.pos + i := by
  have hu := rowBand_required (v := v) hI hr
  have hit := (mem_Icc.mp hi).2.trans (min_le_left _ _)
  obtain ⟨h,e⟩ := P.clock i hit (hu (mem_image_of_mem _ hi))
  refine ⟨h,e,P.interval (min_le_left _ _) hu hi (mem_Icc.mpr (by omega))⟩

theorem Pass.band (hi : i ≤ x.t)
    (hu : D11.sites x v (D11.band x.t i R) ⊆ D11.required L p x v q.parts q.neg) :
    (D11.band x.t i R).image σ = D11.band x.t (σ i) R := by
  have hh : i ∈ D11.band x.t i R := mem_Icc.mpr (by omega)
  obtain ⟨hs,he⟩ := P.clock i hi (hu (mem_image_of_mem _ hh))
  have hb := Dictionary.before_len x w v P.liveW P.agree hi hs hu (congrArg Prod.fst he)
  have tr := Dictionary.transport_band x w v P.liveW P.liveV P.agree hi hs hu (congrArg Prod.fst he)
  have shift (k : ℕ) (hk : k ∈ D11.band x.t i R) := P.interval (min_le_left _ _) hu hh hk
  ext k
  rw [mem_image]
  constructor
  · rintro ⟨j,hj,rfl⟩
    have := shift j hj
    exact (tr _ _ (by omega)).1.mp hj
  · intro hk
    have h' := (mem_Icc.mp hk).1
    have heq : k+i-σ i+σ i = k+i := by omega
    have hk' := (tr _ _ heq).1.mpr hk
    have := shift _ hk'
    exact ⟨_,hk',by omega⟩

#print axioms Pass.band
#print axioms Pass.interval
#print axioms Pass.window
#print axioms Pass.rowBand
#print axioms Pass.le
#print axioms rowBand_required
end CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
end
