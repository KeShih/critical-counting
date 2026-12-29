import CritFPTAS.CA1V2_P22K_TransitI
import CritFPTAS.CA1V2_P22_Caps

/-! # P22. Retiming the canonical positive witness of a remote test

The tested absence of every strictly smaller candidate and the positive
report for the minimum recover the minimum on the observed path. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
open Finset AH ReadoutAsm CA2 SC.Phi D11
open ConcreteC (vEnc vDec)
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {d : ℕ} {L : Plan d} {p : Par} {x : Instc d}
  {v w : Word d x.t} {q : D11.Record L p x} {σ : Equiv.Perm ℕ}

/-- Only the auxiliary timestamp of a claim changes. -/
def retime {V : Type} (σ : Equiv.Perm ℕ) (z : D11.Claim V) : D11.Claim V :=
  ⟨σ z.anchor,z.test,z.positive⟩

private theorem present_cases (x : Instc d) (v : Word d x.t) (U : Finset x.V) :
    (firstPresent x v U = ∅ ∧ Disjoint U (path x v)) ∨
    ∃ z ∈ U, z ∈ path x v ∧ firstPresent x v U = {z} ∧
      ∀ y ∈ U, y ∈ path x v → vEnc z ≤ vEnc y := by
  let l := (U ∩ path x v).toList.mergeSort (fun u v => decide (vEnc u ≤ vEnc v))
  have hm (y : x.V) : y ∈ l ↔ y ∈ U ∧ y ∈ path x v := by simp [l]
  have hs : l.Pairwise (fun a b => vEnc a ≤ vEnc b) := by
    simpa [l] using List.pairwise_mergeSort
      (le := fun a b : x.V => decide (vEnc a ≤ vEnc b))
      (by intro a b c; simp only [decide_eq_true_eq]; exact le_trans)
      (by intro a b; simpa using le_total (vEnc a) (vEnc b)) (U ∩ path x v).toList
  change (l.head?.toFinset = ∅ ∧ _) ∨ ∃ z ∈ U, z ∈ path x v ∧ l.head?.toFinset = {z} ∧ _
  cases he : l with
  | nil =>
    left
    refine ⟨rfl,disjoint_left.mpr fun y hy hv => ?_⟩
    have := (hm y).mpr ⟨hy,hv⟩
    simp [he] at this
  | cons z ys =>
    right
    obtain ⟨hz,hv⟩ := (hm z).mp (by simp [he])
    refine ⟨z,hz,hv,rfl,fun y hy hp => ?_⟩
    have hy' := (hm y).mpr ⟨hy,hp⟩
    rw [he] at hs hy'
    rcases List.mem_cons.mp hy' with rfl|h
    · exact le_rfl
    · exact (List.pairwise_cons.mp hs).1 _ h

variable (P : Pass L p x v w q σ)
include P

theorem Pass.first_transport {i H : ℕ} {U : Finset x.V}
    (he : D6.vertex x v i = D6.vertex x w (σ i))
    (ha : D11.firstClaim x v i H U ∈ D11.claims L p x v q.parts q.neg) :
    retime σ (D11.firstClaim x v i H U) = D11.firstClaim x w (σ i) H U := by
  suffices firstPresent x v U = firstPresent x w U by
    simp only [retime,firstClaim,he,this]
  rcases present_cases x v U with ⟨hv,hd⟩|⟨z,hz,hv,hz',hmin⟩
  · have hd' := (Dictionary.first_disjoint L p x w v q P.agree P.verdict i H U ha).mp hd
    rw [hv]
    simp [firstPresent,disjoint_iff_inter_eq_empty.mp hd']
  have hzW : z ∈ path x w := by
    apply Dictionary.positive_path L p x w v q P.agree _ ha
    · change firstPresent x v U ⊆ _
      exact hz'.symm ▸ singleton_subset_iff.mpr hv
    · change z ∈ firstPresent x v U
      simp [hz']
  let F := U.filter (fun y => vEnc y < vEnc z)
  have hD : Disjoint F (path x v) :=
    disjoint_left.mpr fun y hy hp => (not_lt_of_ge (hmin y (mem_filter.mp hy).1 hp)) (mem_filter.mp hy).2
  have hb : (firstClaim x v i H U).test.bad = F := by simp [F,firstClaim,hz']
  have hV := (Dictionary.verdict_iff L p x w v q).mp P.verdict _ ha
  change decide (Disjoint (firstClaim x v i H U).test.bad (path x v)) =
    decide (Disjoint (firstClaim x v i H U).test.bad (path x w)) at hV
  rw [hb] at hV
  have hD' := of_decide_eq_true (hV.symm.trans (decide_eq_true hD))
  rcases present_cases x w U with ⟨_,hd⟩|⟨y,hy,hw,hy',hmin'⟩
  · exact (disjoint_left.mp hd hz hzW).elim
  have hzy : vEnc z ≤ vEnc y :=
    le_of_not_gt fun h => disjoint_left.mp hD' (mem_filter.mpr ⟨hy,h⟩) hw
  have hze := congrArg (vDec x.P) (le_antisymm hzy (hmin' z hz hzW))
  rw [ConcreteC.vDec_vEnc,ConcreteC.vDec_vEnc] at hze
  rw [hz',hy',hze]

#print axioms present_cases
#print axioms Pass.first_transport
end CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
end
