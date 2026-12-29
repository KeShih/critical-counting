import CritFPTAS.CA1V2_P22K_TransitClock

/-! # P22K. Transporting B22 windows on supported reports

The interval from the issuing position through the end of a nonempty
support window is reported in full. The positive alternative forbids
marks only up to the penultimate site of that same interval.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
open Finset AH AH.N ReadoutAsm CA2 SC.Phi P21 SC.Phi.N.lemmaB_inj_aux
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {d : ℕ} {L : Plan d} {p : Par} {x : Instc d}
  {v w : Word d x.t} {q : D11.Record L p x} {σ : Equiv.Perm ℕ}
  {I : Part d x.t} {r : RowD}

private theorem suppWin_sub {rs : List RowD} (hr : r ∈ rs) :
    r.suppWin ⊆ (rs.map RowD.suppWin).foldr (· ∪ ·) ∅ := by
  induction rs with
  | nil => contradiction
  | cons s rs ih =>
    simp only [List.map_cons,List.foldr_cons]
    rcases List.mem_cons.mp hr with rfl | ht
    · exact subset_union_left
    · exact (ih ht).trans subset_union_right

private theorem rows_image (rs : List RowD) (f : RowD → Finset ℕ)
    (hf : ∀ r ∈ rs, f (row σ r) = (f r).image σ) :
    ((rs.map (row σ)).map f).foldr (· ∪ ·) ∅ =
      ((rs.map f).foldr (fun a b : Finset ℕ => a ∪ b) (∅ : Finset ℕ)).image σ := by
  induction rs with
  | nil => simp
  | cons s rs ih =>
    simp only [List.map_cons,List.foldr_cons,image_union]
    rw [hf s List.mem_cons_self, ih (fun r hr => hf r (List.mem_cons_of_mem s hr))]

variable (P : Pass L p x v w q σ)
include P

private theorem Pass.rowWindow_eq (hg : 1 ≤ L.block.g) (hI : I ∈ q.parts)
    (hr : r ∈ I.recd.base.rows) {k : ℕ} {b : Bool} (ha : r.alt = some (k,b)) (u : ℕ) :
    Icc (σ r.pos + 1) (σ r.pos + k - u) = (Icc (r.pos + 1) (r.pos + k - u)).image σ := by
  have hs : Icc (r.pos + 1) (r.pos + k) ⊆ I.recd.base.wins := by
    have hrow := suppWin_sub hr
    simpa only [RowD.suppWin,ha,IRec.wins] using hrow
  have ht : I.recd.base.wins ⊆ range (x.t+1) := by
    have hw := (wf4_of_records L p x hg P.record hI).2.2.2.2.2.2.2.1
    unfold SuppOK4 at hw
    split_ifs at hw
    · exact subset_union_left.trans hw.2
    · exact (subset_union_right.trans subset_union_left).trans hw
  by_cases hk : k = 0
  · ext i
    simp only [mem_Icc,mem_image]
    constructor
    · intro hi
      omega
    · rintro ⟨j,hj,rfl⟩
      omega
  have hb : r.pos + k ≤ x.t :=
    Nat.le_of_lt_succ (mem_range.mp (ht (hs (mem_Icc.mpr (by omega)))))
  have hu : D11.sites x v (Icc r.pos (r.pos+k)) ⊆ D11.required L p x v q.parts q.neg := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    simp only [mem_Icc] at hi
    by_cases he : i = r.pos
    · subst i
      exact rowBand_required hI hr (mem_image_of_mem _ (mem_Icc.mpr (by omega)))
    have hw := hs (mem_Icc.mpr (show r.pos+1 ≤ i ∧ i ≤ r.pos+k by omega))
    refine Contour.core_mem p x L v _ _ i (by omega) ?_
    exact mem_union_left _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr
      ⟨I,hI,mem_toList.mpr (mem_union_right _ (mem_inter.mpr
       ⟨mem_union_left _ (mem_union_left _ (mem_union_right _ hw)),ht hw⟩))⟩))
  have shift (j : ℕ) (hj : r.pos ≤ j ∧ j ≤ r.pos+k) :
      σ j + r.pos = σ r.pos + j := P.interval hb hu (mem_Icc.mpr hj) (mem_Icc.mpr (by omega))
  ext i
  rw [mem_image]
  constructor
  · intro hi
    simp only [mem_Icc] at hi
    have he := shift (r.pos + (i - σ r.pos)) (by omega)
    exact ⟨r.pos + (i - σ r.pos),mem_Icc.mpr (by omega),by omega⟩
  · rintro ⟨j,hj,rfl⟩
    simp only [mem_Icc] at hj ⊢
    have := shift j (by omega)
    omega

theorem Pass.wins_eq (hg : 1 ≤ L.block.g) (hI : I ∈ q.parts) :
    (base σ I.recd.base).wins = I.recd.base.wins.image σ := by
  apply rows_image I.recd.base.rows RowD.suppWin
  intro r hr
  cases ha : r.alt with
  | none => simp [RowD.suppWin,row,ha]
  | some z =>
    obtain ⟨k,b⟩ := z
    simpa only [RowD.suppWin,row,ha,Nat.sub_zero] using P.rowWindow_eq hg hI hr ha 0

theorem Pass.forb_eq (hg : 1 ≤ L.block.g) (hI : I ∈ q.parts) :
    (base σ I.recd.base).forb = I.recd.base.forb.image σ := by
  apply rows_image I.recd.base.rows RowD.forbWin
  intro r hr
  cases ha : r.alt with
  | none => simp [RowD.forbWin,row,ha]
  | some z =>
    obtain ⟨k,b⟩ := z
    cases b
    · simpa only [RowD.forbWin,row,ha,Nat.sub_zero] using P.rowWindow_eq hg hI hr ha 0
    · simpa only [RowD.forbWin,row,ha] using P.rowWindow_eq hg hI hr ha 1

#print axioms Pass.wins_eq
#print axioms Pass.forb_eq

end CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
end
