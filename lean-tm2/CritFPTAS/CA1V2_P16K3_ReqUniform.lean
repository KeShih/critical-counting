import CritFPTAS.CA1V2_P16K3_ReqRich

/-! A uniform price for an active reader. A newly pinned terminal is charged
on both routes even before averaging over the stopping masks. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRich
open Finset AH ReadoutAsm CA2 SC.Phi SC.Proj SCShort D8 P8 P16 altAgy
open SCCutsPre (IsCut)
open Probe2Layout Probe2Layout.PTree
open altAgyR2 altNamed
open private altAgyR2.arm_inj_nodes_of_cut from CritFPTAS.CA1V2_P16_alt_agyR2_Z4Mat
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 2400

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "K₀" => (D6.Grid L₀ p x)
local notation "s₀" => (D0.small hd ε)
local notation "Lblk" => (D0.len d (D0.small hd ε))
local notation "bblk" => (ConcreteCA1.L.bblkT d (D0.small hd ε))

local notation "lam" => (epsZ8 hd ε)
local notation "oldL" => (reqShortLabel hd Q ε h p x)

local notation "P₀" => (fresh hd Q ε h p x)
local notation "ℓ₀" => (label hd Q ε h p x)

def uniform (a : D8.Request x) : ℝ :=
  match ℓ₀ a with
  | none => 0
  | some ℓ => ((d : ℝ) - 1) * (Cz4All hd ε h *
      dpow (d - 1) ((1 - lam) * (ℓ.m0 : ℝ)))

theorem uniform_nn (a : D8.Request x) : 0 ≤ uniform hd Q ε h p x a := by
  unfold uniform
  cases ℓ₀ a with
  | none => exact le_rfl
  | some ℓ =>
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    exact mul_nonneg (by linarith) (mul_nonneg (Cz4All_nonneg hd ε h) (SC.Proj.dpow_nonneg _ _))

private theorem fresh_uniform (η : D6.Sample L₀ p x) (a : D8.Request x)
    {u : x.V} (hbal : Balanced 4 (D8.T0D (D8.tree x a)))
    (hcut : IsCut x.P.GS (d - 1 + 1) u (some (D8.tree x a).u) (D8.tree x a).c)
    {B : D8.Mask d} (hsp : P8.Sparse L₀ x a (D8.stopped L₀ x a B))
    {v : ℂ} (hv : v ∈ dom L₀)
    {z γ : Pos (d - 1)} (hp : P₀ a z γ) :
    ‖unitChange L₀ p x η a B v‖ ≤ Cz4All hd ε h *
      dpow (d - 1) ((1 - lam) * ((pairLabel a.inc.1 z γ).m0 : ℝ)) := by
  obtain ⟨hm,hz,ha,hn,h0,hγ,hγa,⟨b,hb⟩,_⟩ := hp
  rcases MatJoint.pin_change hd Q ε h p x η a hbal hcut hsp hv hm hz ha hn h0 with
    he | ⟨δ,hδ,hδa,_,hval⟩
  · rw [he,norm_zero]
    exact mul_nonneg (Cz4All_nonneg hd ε h)
      (SC.Proj.dpow_nonneg _ _)
  have he := altAgyR2.arm_inj_nodes_of_cut x hcut hδ hγ (hδa.trans hb) (hγa.trans hb)
  subst δ
  have hroute : (pairLabel a.inc.1 z γ).routes = [z,γ] := by
    unfold pairLabel
    split <;> rfl
  unfold ShortLabel.m0
  rw [hroute]
  refine hval.trans (mul_le_mul_of_nonneg_left ?_ (Cz4All_nonneg hd ε h))
  unfold dpow
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ d - 1 + 1))
  exact neg_le_neg (mul_le_mul_of_nonneg_right
    (by linarith only [epsZ8_pos hd ε h]) (Nat.cast_nonneg _))

private theorem one_mask_uniform (ht : 1 ≤ x.t) (w : Word d x.t)
    (hw : (x.P.bareRun w).isSome) (η : D6.Sample L₀ p x)
    (hη : η.1 ∈ indepSets x.P.G x.P.S) (a : D8.Request x) (hap : a.path = w)
    (B : D8.Mask d) (hB : B ⊆ D8.roots L₀ x a)
    (hsp : P8.Sparse L₀ x a (D8.stopped L₀ x a B))
    {v : ℂ} (hv : v ∈ dom L₀) :
    ((d : ℝ) - 1) * ‖altAgy.unitChange L₀ p x η a B v‖ ≤ uniform hd Q ε h p x a := by
  have htriv_case : (D8.tree x a).c.S = ∅ →
      ((d : ℝ) - 1) * ‖altAgy.unitChange L₀ p x η a B v‖ ≤ uniform hd Q ε h p x a := by
    intro hS
    have hleaf : D8.T0D (D8.tree x a) = PTree.leaf := by
      unfold D8.T0D CompT11.layT; simp [CompT11.treeOf, hS]
    have hroots : D8.roots L₀ x a = ∅ := by
      unfold D8.roots; rw [hleaf]
      ext y; simp only [Finset.notMem_empty, iff_false]
      intro hy
      have hL1 : 1 ≤ Lblk := le_trans (by decide : 1 ≤ 8) (le_max_left 8 _)
      obtain ⟨sy, hsy, hmn⟩ := (regRootsT0_sub hL1 hy).2
      cases y with
      | nil => cases hsy; simp [PTree.mn] at hmn
      | cons _ _ => simp [PTree.sub] at hsy
    have hB_empty : B = ∅ := Finset.subset_empty.mp (hroots ▸ hB)
    rw [hB_empty, unitChange_empty_eq_zero hd Q ε h p x η a v, norm_zero, mul_zero]
    exact uniform_nn hd Q ε h p x a
  have hS_triv : a.inc.1.rho = 0 ∨ D6.physical x a.path a.idx = none ∨
      (∃ j s, D6.physical x a.path a.idx = some (j, s) ∧
        (D4.slotRoot x a.path j s = none ∨ D6.weight x a.path a.idx (some (j, s)) = 1)) →
      (D8.tree x a).c.S = ∅ := by
    intro htriv
    have hDc : (D8.tree x a).c =
        D8.cutC x.P (SCLevels.truncCut (D6.cut x a.path a.idx (D6.physical x a.path a.idx)) a.inc.1.rho) := rfl
    rw [hDc]
    apply P7.altAgy.cutC_S_empty x hd
    rcases htriv with h0 | hnone | ⟨j, s, hphys, htr⟩
    · rw [h0]; ext γ; simp [SCLevels.truncCut]
    · rw [hnone]; ext γ; simp [D6.cut, D6.pin, SCLevels.truncCut]
    · rw [hphys]
      have hw1 : D6.weight x a.path a.idx (some (j, s)) = 1 := by
        rcases htr with hr | hw1
        · simp [D6.weight, hr]
        · exact hw1
      ext γ; simp [D6.cut, hw1, D6.pin, SCLevels.truncCut]
  by_cases hn : a.inc.1.rho = 0
  · exact htriv_case (hS_triv (Or.inl hn))
  cases hphys : D6.physical x a.path a.idx with
  | none => exact htriv_case (hS_triv (Or.inr (Or.inl hphys)))
  | some js =>
    rcases js with ⟨j, s⟩
    cases hroot : D4.slotRoot x a.path j s with
    | none => exact htriv_case (hS_triv (Or.inr (Or.inr ⟨j, s, hphys, Or.inl hroot⟩)))
    | some u =>
      by_cases hw1 : D6.weight x a.path a.idx (some (j, s)) = 1
      · exact htriv_case (hS_triv (Or.inr (Or.inr ⟨j, s, hphys, Or.inr hw1⟩)))
      · have hjle := d6_physical_pos_le x a.path a.idx hphys
        have hadj : x.P.GS.Adj (D6.vertex x a.path j) u :=
          (P15.chosen_adj x ht a.path (hap ▸ hw) (j, s) u hroot hjle).1
        obtain ⟨_, hcut, _, hbal, hR⟩ :=
          P7.altAgy.slot_geom x a.path hd a.idx hphys hroot hadj hw1 (n := a.inc.1.rho) (by omega)
        have hlen := allPos_slot_length_le hd x a.path a.idx a.inc.1.rho
        have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
        have hpos : (0 : ℝ) ≤ d - 1 := by linarith
        unfold uniform label
        by_cases hnew : ∃ z γ, P₀ a z γ
        · rw [dif_pos hnew]
          exact mul_le_mul_of_nonneg_left (fresh_uniform hd Q ε h p x η a hbal hcut hsp
            hv hnew.choose_spec.choose_spec) hpos
        · rw [dif_neg hnew]
          have hall := unitChange_all_z4_bounds hd Q ε h p x η a hbal hR hcut hη hsp hv hlen
          cases hlbl : oldL a with
          | none =>
            rw [hlbl] at hall
            rw [hall,norm_zero,mul_zero]
          | some ℓ =>
            rw [hlbl] at hall
            exact mul_le_mul_of_nonneg_left hall.2.2.2 hpos

theorem active_z4_row_uniform (ht : 1 ≤ x.t) (w : Word d x.t)
    (hw : (x.P.bareRun w).isSome) (c : List (Part d x.t))
    (η : D6.Sample L₀ p x) (hη : η.1 ∈ indepSets x.P.G x.P.S)
    {v : ℂ} (hv : v ∈ InterpLog.tube (L₀).K.rv)
    (e : P7.Entry d)
    (hact : P7.Active L₀ p x w hd (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) e) :
    ‖altAgy.unitFixedRow L₀ p x w hd η e *
      ∑ B ∈ (D8.roots L₀ x (P7.ask x w hd e)).powerset,
        (D8.stoppedProb L₀ x (P7.ask x w hd e) (P7.deliveries x w c) B : ℂ) *
        altAgy.unitChange L₀ p x η (P7.ask x w hd e) B v‖ ≤
      uniform hd Q ε h p x (P7.ask x w hd e) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hr := thDens_ok hd Q ε h p x
  set a := P7.ask x w hd e
  set D := P7.deliveries x w c
  obtain ⟨B₀, hB₀_mem, hB₀_pos⟩ := Readers.positive_mask L₀ x a D
  let S := (D8.roots L₀ x a).powerset.filter fun B => 0 < D8.stoppedProb L₀ x a D B
  have hS_ne : S.Nonempty := ⟨B₀, Finset.mem_filter.mpr ⟨hB₀_mem, hB₀_pos⟩⟩
  obtain ⟨B, hB_mem, hB_max⟩ :=
    Finset.exists_max_image S (fun B => ‖altAgy.unitChange L₀ p x η a B v‖) hS_ne
  obtain ⟨hB_pow, hB_pos⟩ := Finset.mem_filter.mp hB_mem
  have hB_sub : B ⊆ D8.roots L₀ x a := Finset.mem_powerset.mp hB_pow
  have hB_sp : P8.Sparse L₀ x a (D8.stopped L₀ x a B) :=
    P8.sparse_stopped L₀ x a D B hd (P8.plan_decay hd Q ε h) hr hB_pos.ne'
  have hsum_le_B : ‖∑ A ∈ (D8.roots L₀ x a).powerset,
      (D8.stoppedProb L₀ x a D A : ℂ) * altAgy.unitChange L₀ p x η a A v‖ ≤
      ‖altAgy.unitChange L₀ p x η a B v‖ := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ A ∈ (D8.roots L₀ x a).powerset,
          ‖(D8.stoppedProb L₀ x a D A : ℂ) * altAgy.unitChange L₀ p x η a A v‖
        ≤ ∑ A ∈ (D8.roots L₀ x a).powerset,
            D8.stoppedProb L₀ x a D A * ‖altAgy.unitChange L₀ p x η a B v‖ := by
          refine Finset.sum_le_sum fun A hA => ?_
          have hc := Readers.prob_nn L₀ x a D hr A
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
          rcases hc.eq_or_lt with h0 | hpos
          · rw [← h0, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (hB_max A (Finset.mem_filter.mpr ⟨hA, hpos⟩)) hc
      _ = (∑ A ∈ (D8.roots L₀ x a).powerset, D8.stoppedProb L₀ x a D A) *
            ‖altAgy.unitChange L₀ p x η a B v‖ := (Finset.sum_mul _ _ _).symm
      _ = ‖altAgy.unitChange L₀ p x η a B v‖ := by rw [Readers.prob_one, one_mul]
  have hfix : ‖altAgy.unitFixedRow L₀ p x w hd η e‖ ≤ (d : ℝ) - 1 :=
    altAgy.unitFixedRow_z4_norm_le hd Q ε h p x w η e hact.2.1
  rw [norm_mul]
  refine (mul_le_mul hfix hsum_le_B (norm_nonneg _) (by linarith)).trans ?_
  exact one_mask_uniform hd Q ε h p x ht w hw η hη a rfl B
    hB_sub hB_sp ((P8.dom_tube hd Q ε h).2 hv)

end CritFPTAS.CA1V2J.P16.P16K3.ReqRich
end
