import CritFPTAS.CA1V2_P16K3_InwardTable
import CritFPTAS.CA1V2_P16_alt_agy_W2Decor

/-! A test at i can only see placements with a time site in the short pad around i. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Inward
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2 P21
open Classical P16K P16K.P3acx P16K.V2CX
open private altAgy.W2.block_bounds_of_group from CritFPTAS.CA1V2_P16_alt_agy_W2Decor
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 4096

variable {d m : ℕ}
section Geometry
variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t} {z : Tag d x.t}

theorem Allowed.tmark_pad (hz : Allowed L p x w z)
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) {I : Part d x.t} (hI : I ∈ z.2) :
    I.recd.base.tmark ∈ I.recd.base.pad L.block.toV1 := by
  obtain ⟨b,idx,he⟩ := hz.source hI
  obtain ⟨v,ht,hv,-⟩ := hz.frame hI
  obtain ⟨hlo,hhi,-⟩ := P21.Extraction.shape hz.decor hI he
  rw [he, RiskD9.terminal_restrict] at ht
  let a := P21.Path.replayAt L p x ∅ idx.val
  have ha : a ∈ P23.sentinel L p x (rounds L p x ∅) := P21.Slice.final_mem idx.property.1
  have hi := (P23.sentinel_valid L p x hr hg ha).1
  obtain ⟨-,hw,-⟩ := altAgy.W2.block_bounds_of_group a a.work []
    (P3.separated hi.gap hi.lohi) hi.lohi (fun u hu => (hi.pos u hu).2)
    (by simp) (by simp) (by simp) idx.property.2 b List.mem_cons_self
  have hm : v ∈ SC.Phi.words b.work := by
    simp [D4.Block.work,SC.Phi.words,ht]
  obtain ⟨hp,hl,hu⟩ := hw v hm
  unfold WWord.StPos at hp
  rw [hv] at hp
  exact mem_pad_of_Icc (le_trans (by decide : 1 ≤ 2) hg)
    (hlo.le.trans (hl.trans hp.1)) (hp.2.trans (hu.trans hhi.ge))

theorem Allowed.witness (hz : Allowed L p x w z) (hd : 2 ≤ d)
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (i : Fin (x.t+1))
    (hi : lastMark z.2 = i.val ∨ i.val ∈ hits L x z) :
    ∃ j ∈ Fibre.footprint L z.2, j.val ∈ padIv L.block.g i.val i.val := by
  have hmem : i.val ∈ padIv L.block.g i.val i.val :=
    mem_pad_of_Icc (by omega) le_rfl le_rfl
  rcases hi with hi|hi
  · obtain ⟨-,k,hk,-⟩ := hz.last_row hd hr hg
    obtain ⟨I,hI,q,hq,he⟩ := P7K.S4c.mem_ordered x (List.get_mem _ k)
    rw [he] at hk
    have ht := le_antisymm (le_lastMark hI) (hk.ge.trans (hz.row hd hr hg hI hq).1)
    have hs := hz.tmark_pad hr hg hI
    rw [ht,hi] at hs
    exact ⟨i,footprint_subset_of_mem hI (sites_mem_of_supp (Nat.le_of_lt_succ i.isLt)
      (mem_union_left _ (mem_union_left _ hs))),hmem⟩
  obtain ⟨I,hI,hbad⟩ := (mem_filter.mp hi).2
  have hn : I.recd.base.tkind ≠ .wall := by rw [(hz.opt I hI).1]; decide
  unfold D4.obstacles at hbad
  rw [if_neg hn] at hbad
  by_cases hf : Disjoint I.recd.base.forb (wallMk {i.val})
  · obtain ⟨j,hj,hh⟩ := not_disjoint_iff.mp fun h => hbad ⟨hf,h⟩
    obtain ⟨k,hk,hk'⟩ := mem_biUnion.mp hh
    obtain rfl := mem_singleton.mp hk
    have hsup : j ∈ I.recd.base.supp L.block.toV1 := mem_union_left _ (mem_union_left _ hj)
    have hwf : WF4 L.block x.t I.recd := hz.2.2.2.2.2.2.2.2.2.2.1 I hI
    have ht : j < x.t+1 := mem_range.mp
      (((suppOK4_iff_of_ne_wall hn).mp hwf.2.2.2.2.2.2.2.1) hsup)
    exact ⟨⟨j,ht⟩,footprint_subset_of_mem hI (sites_mem_of_supp (Nat.le_of_lt_succ ht) hsup),hk'⟩
  · obtain ⟨j,hj,hj'⟩ := not_disjoint_iff.mp hf
    rw [show j = i.val from mem_singleton.mp hj'] at hj
    exact ⟨i,footprint_subset_of_mem hI (sites_mem_of_supp (Nat.le_of_lt_succ i.isLt)
      (mem_union_left _ (mem_union_right _ (forb_subset_wins _ hj)))),hmem⟩
end Geometry

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
  (F : List (Part d x.t) → Prop)
local notation "L₀" => (plan hd Q ε h)
local notation "W₀" => (Word d x.t)
local notation "H₀" => (D6.Sample L₀ p x)
local notation "A₀" => (D7.Cover L₀ p x)

def near (w : W₀) (i : Fin (x.t+1)) : Finset (Tag d x.t) :=
  (universeW L₀ p x w).filter fun z => Inside F z.2 ∧
    ∃ j ∈ Fibre.footprint L₀ z.2, j.val ∈ padIv (L₀).block.g i.val i.val

theorem load_le_near (hr : 1 ≤ p.R) (w : W₀) (η : H₀) (a : A₀) (i : Fin (x.t+1)) :
    load hd Q ε h p x F w η a i.val ≤
      ∑ z ∈ near hd Q ε h p x F w i, rawCost hd Q ε h p x w η a z := by
  refine (load_le hd Q ε h p x F hr w η a i.val).trans
    (sum_le_sum_of_subset_of_nonneg ?_ ?_)
  · intro z hz
    obtain ⟨ha,hf,hi⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨ha,hf,
      ((mem_universe L₀ p x w z).mp ha).witness hd hr (padded hd Q ε h) i hi⟩
  · intro z _ _
    have := D0.tube_pos hd ε h
    unfold rawCost
    positivity

end CritFPTAS.CA1V2J.P16.P16K3.Inward
end
