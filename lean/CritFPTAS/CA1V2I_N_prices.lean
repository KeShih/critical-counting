import CritFPTAS.CA1V2I_PriceSupport

noncomputable section
namespace CritFPTAS.CA1V2J
open AH CA2 CA2.Test ConcreteCA1.L SC.Phi
set_option maxHeartbeats 3200000

def Grids {d : ℕ} (L : Plan d) : Prop :=
  ∀ H need : ℕ, ∃ M : ℕ, 1 ≤ M ∧ need ≤ M ∧
    ({L.block with Hc := H, M20 := M} : PhiConst2).Ok

theorem grids_proof {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ) (H need : ℕ) :
    ∃ M : ℕ, 1 ≤ M ∧ need ≤ M ∧
      ({K2TrueAt d δ with Hc := H, M20 := M} : PhiConst2).Ok := by
  let M := max (max 1 need) (M20At (eps0At d δ))
  have hM : M20At (eps0At d δ) ≤ M := le_max_right _ _
  obtain ⟨ha,hb,hc,he,hf,hg,hh,hi,hj,hk,hl,hm,hn,_,ho⟩ := K2TrueAt_ok hd hδ
  refine ⟨M,(le_max_left _ _).trans (le_max_left _ _),
    (le_max_right _ _).trans (le_max_left _ _),?_,hb,hc,he,hf,hg,hh,hi,hj,hk,hl,hm,hn,?_,ho⟩
  · exact ha
  · exact M20At_spec (eps0At_pos (by omega) hδ) _ hM

-- This witnesses the side conditions. It does not supply any uniform estimator bound.
theorem prices_proof {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε)
    (Z : SCTransport.PathFam) (hz : SCTransport.IsPathCost d Z) {g u : ℝ} (hg : 0 ≤ g)
    (hu : 0 ≤ u) (base radius mult a : ℕ) (ha : 1 ≤ a) :
    ∃ L : Plan d, Prices ε g u L Z ∧ Grids L ∧
      L.trialBase = base ∧ L.stepRadius = radius ∧ L.multiplicity = mult ∧ L.charge = a ∧
      13*(1-alphaK5T d L.lossTag*(1-omegaT d L.lossTag)) < 1 := by
  obtain ⟨B,C,hBC⟩ := rates hd Z hz base radius mult g u hg hu
  obtain ⟨ht,ht',hs⟩ := internal hd hε
  let δ := loss d ε
  let K := {toyK a with B10 := B, C10 := C, Caux := CauxT d δ}
  have hk : K.Ok := by
    have hC := hBC.1
    norm_num [RDConst.Ok,K,toyK]
    exact hC
  let L : Plan d := ⟨K2TrueAt d δ,97,97,1,1,δ,δ,CtagT d δ,1,a,radius,mult,base,
    (fun n => 1/(16*((n:ℝ)+1))),K⟩
  refine ⟨L,⟨hk,?_,rfl,hz,hg,hu,hBC⟩,grids_proof hd ht,rfl,rfl,rfl,rfl,hs⟩
  refine ⟨?_,ha,le_rfl,ht,ht',ht,ht',CtagT_pos (by omega) _,one_pos,le_rfl,?_⟩
  · exact le_trans (by decide : 1 ≤ 2) (two_le_gT d δ)
  · intro n
    exact ⟨by change (0:ℝ) < 1/(16*((n:ℝ)+1)); positivity,le_rfl⟩

theorem prices_edge_proof (b : ℕ) :
    ∃ (ε : ℝ) (L : Plan 2), 0 < ε ∧ b < RThrT 2 ε ∧
      Prices ε 1 1 L (SCB26.zN5Fam 2) ∧ Grids L ∧
      let p := exPar L.K ε 1
      OK L.K ε p bright ∧ p.R = 1 ∧ edge.live first ∧ maskV edge 2 maskOn 1 first = 1 ∧
      L.charge * H p bright ≤ cutL p.CQ bright.n bright.s := by
  obtain ⟨ε,hε,hb⟩ := Adv.unbounded b
  obtain ⟨L,hp,hm,_⟩ := prices_proof (d := 2) le_rfl hε _ (zN5Fam_isPathCost le_rfl)
    zero_le_one zero_le_one 4 1 5 1 le_rfl
  have hx := guardOn L.K ε (R := 1) le_rfl
  exact ⟨ε,L,hε,hb,hp,hm,hx,rfl,live,exterior,(fits hx hp.budget.2.2.1).1⟩
#print axioms grids_proof
#print axioms prices_proof
#print axioms prices_edge_proof
end CritFPTAS.CA1V2J
end
