import CritFPTAS.CA1V2_P22K_TransitClock
import CritFPTAS.CA1V2_P22K_A1_2_Local
import CritFPTAS.CA1V2_P7K_S1_1c_Faces

/-! # P22K. The actual base of a declaration under retiming (cover.md:60). -/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
open Finset AH AH.N ReadoutAsm CA2 SC.Phi P7K.S1.C1c
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {d : ℕ} {L : Plan d} {p : Par} {x : Instc d} {v w : Word d x.t}
  {q : D11.Record L p x} {σ : Equiv.Perm ℕ} {I : Part d x.t}
  (P : Pass L p x v w q σ)

private theorem row_nonstar {r : D4.Inc d} {f : D4.Face x.V} (hf : f ∈ D4.rowFaces L x v r) :
    f.star = false := by
  unfold D4.rowFaces at hf
  dsimp only at hf
  split at hf
  · rcases List.mem_singleton.mp hf with rfl
    rfl
  · simp at hf
  · rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨path, -, hp⟩ := List.mem_flatMap.mp hf
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hp
      rfl
    · obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp hf)
      rfl

include P

theorem Pass.star_bounds (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hI : I ∈ q.parts) {D : D4.Declaration x.V}
    (hD : D ∈ D4.declarations L x v I.hist I.recd)
    {f : D4.Face x.V} (hf : f ∈ D.faces) (hstar : f.star = true) :
    I.recd.base.first ≤ f.base ∧ f.base ≤ I.recd.base.last := by
  have hl := coverLocalAll L p x v q hr hg P.record I hI
  rcases decl_cases hD with ⟨-,i,is,-,he⟩|⟨-,a,b,att,hT,z,hz,he⟩|⟨-,u,-,he⟩
  · rw [he] at hf
    rw [(stretchFaces_mem hf).1] at hstar
    contradiction
  · rw [he] at hf
    obtain ⟨-, -, hlo, hhi⟩ := stars_mem hf
    have hlim : I.recd.base.first ≤ z.1 ∧ z.2 ≤ I.recd.base.last := by
      rcases hz with h|⟨r,hr,rfl⟩
      · exact hl.fixed z h
      exact hl.att a b att hT r hr
    exact ⟨hlim.1.trans hlo,hhi.trans hlim.2⟩
  · rw [he] at hf
    unfold D4.terminalFaces at hf
    dsimp only at hf
    rcases List.mem_append.mp hf with hf|hf
    · obtain ⟨r,_,hr⟩ := List.mem_flatMap.mp hf
      rw [row_nonstar hr] at hstar
      contradiction
    split at hf
    · have ht := (stars_mem hf).2.2
      exact ⟨hl.term.trans ht.1,ht.2⟩
    · have ht := (stars_mem hf).2.2
      exact ⟨hl.term.trans ht.1,ht.2⟩
    · contradiction

theorem Pass.baseAt (hg : 1 ≤ L.block.g) (hI : I ∈ q.parts)
    {f f' : D4.Face x.V} (hs : f'.star = f.star) (hb : f'.base = σ f.base)
    (hz : f.star = true → I.recd.base.first ≤ f.base ∧ f.base ≤ I.recd.base.last)
    (a : Key x.V) :
    D4.baseAt x w a f' = σ (D4.baseAt x v a f) := by
  by_cases hst : f.star = true
  swap
  · simp [D4.baseAt,hs,hb,Bool.eq_false_iff.mpr hst]
  obtain ⟨h₁,h₂⟩ := hz hst
  have hlast := (wf4_of_records L p x hg P.record hI).last_le hg
  have hget (k : ℕ) (hk : f.base-1 ≤ k) (hk' : k ≤ f.base+1) (ht : k ≤ x.t) :=
    P.window hg hI (i := k) (by omega) (by omega)
  obtain ⟨_,he,hs0,_⟩ := hget f.base (by omega) (by omega) (by omega)
  have hr := Dictionary.right_edge x w v he
  have hl := Dictionary.left_edge x w v he
  have hp (h : f.base < x.t) :
      σ (f.base+1) = σ f.base+1 ∧
      SCB25.bareVtx x.P v (f.base+1) = SCB25.bareVtx x.P w (σ f.base+1) := by
    obtain ⟨_,hv,hshift,_⟩ := hget (f.base+1) (by omega) (by omega) (by omega)
    have e : σ (f.base+1) = σ f.base+1 := by omega
    rw [e] at hv
    exact ⟨e,congrArg Prod.fst hv⟩
  have hm (h : 0 < f.base) :
      σ (f.base-1) = σ f.base-1 ∧
      SCB25.bareVtx x.P v (f.base-1) = SCB25.bareVtx x.P w (σ f.base-1) := by
    obtain ⟨_,hv,hshift,_⟩ := hget (f.base-1) (by omega) (by omega) (by omega)
    have e : σ (f.base-1) = σ f.base-1 := by omega
    rw [e] at hv
    exact ⟨e,congrArg Prod.fst hv⟩
  simp only [D4.baseAt,hs,hb,hst,Bool.not_true,Bool.false_eq_true,if_false]
  have hpos : 0 < f.base ↔ 0 < σ f.base := by omega
  simp only [← hr,← hpos]
  have eplus : (f.base < x.t ∧ a.1 = SCB25.bareVtx x.P w (σ f.base + 1)) ↔
      (f.base < x.t ∧ a.1 = SCB25.bareVtx x.P v (f.base + 1)) :=
    and_congr_right fun h => by rw [(hp h).2]
  have eminus : (0 < f.base ∧ a.1 = SCB25.bareVtx x.P w (σ f.base - 1)) ↔
      (0 < f.base ∧ a.1 = SCB25.bareVtx x.P v (f.base - 1)) :=
    and_congr_right fun h => by rw [(hm h).2]
  simp only [eplus,eminus]
  split
  · rename_i h
    exact (hp h.1).1.symm
  split
  · rename_i h
    exact (hm h.1).1.symm
  rfl

#print axioms Pass.baseAt
#print axioms Pass.star_bounds

end CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
end
