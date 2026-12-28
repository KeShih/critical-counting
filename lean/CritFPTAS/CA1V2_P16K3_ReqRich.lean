import CritFPTAS.CA1V2_P16K3_MatZ4
import CritFPTAS.CA1V2_P16_alt_agyR2_Z4Edge

/-! Keep both matrix routes for a newly created terminal.
Choose the label and the coupling price before the stopping mask. -/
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

def pairLabel {n : ℕ} (r : RowD) (z γ : Pos n) : ShortLabel n :=
  match r.alt with
  | none => .unswitched z (some γ)
  | some (k,_) => .switchDiff z (some γ) k

def fresh (a : D8.Request x) (z γ : Pos (d-1)) : Prop :=
  let D := D8.tree x a
  let r := a.inc.1
  let e := D4.undart x (r.matIO.getD (0,0)).2
  r.ch = .mat ∧ z ∈ nodes (D8.T0D D) ∧ D8.arm x D z = some (D4.mainLeg r) ∧
    e ∉ SC.Cover.incTags x.P.GS (D8.zVD D z) ∧
    (¬ ∃ δ ∈ D8.terminals x K₀ D none, D8.occEdgeD D δ = e ∧ D8.arm x D δ = r.legs[1]?) ∧
    γ ∈ nodes (D8.T0D D) ∧ D8.arm x D γ = r.legs[1]? ∧ (∃ b, r.legs[1]? = some b) ∧
    ∃ ℓ, oldL a = some ℓ ∧ ℓ.routes = [z]

local notation "P₀" => (fresh hd Q ε h p x)

def label (a : D8.Request x) : Option (ShortLabel (d - 1)) :=
  if hnew : ∃ z γ, P₀ a z γ then
    some (pairLabel a.inc.1 hnew.choose hnew.choose_spec.choose)
  else oldL a

local notation "ℓ₀" => (label hd Q ε h p x)

include h in
theorem eps_le : lam ≤ 1 := (epsZ8_le_decRate hd ε h).trans (by
  have hb := beta_le_tiny_log hd ε h
  have hlog := ConcreteCA1.L.log_pos_of_two_le hd
  unfold decRate
  rw [div_le_one (by positivity)]
  linarith)

theorem fresh_price (η : D6.Sample L₀ p x) (a : D8.Request x)
    {u : x.V} (hbal : Balanced 4 (D8.T0D (D8.tree x a)))
    (hcut : IsCut x.P.GS (d - 1 + 1) u (some (D8.tree x a).u) (D8.tree x a).c)
    {B : D8.Mask d} (hsp : P8.Sparse L₀ x a (D8.stopped L₀ x a B))
    {v : ℂ} (hv : v ∈ dom L₀)
    {z γ : Pos (d - 1)} (hp : P₀ a z γ) :
    ‖unitChange L₀ p x η a B v‖ ≤ Cz4All hd ε h * ∑ y ∈ B,
      dpow (d - 1) ((1 - lam) * (unionLen (y :: (pairLabel a.inc.1 z γ).routes) : ℝ)) := by
  obtain ⟨hm,hz,ha,hn,h0,hγ,hγa,⟨b,hb⟩,_⟩ := hp
  rcases MatJoint.pin_change hd Q ε h p x η a hbal hcut hsp hv hm hz ha hn h0 with
    he | ⟨δ,hδ,hδa,⟨y,hy,hpy⟩,hval⟩
  · rw [he,norm_zero]
    exact mul_nonneg (Cz4All_nonneg hd ε h)
      (sum_nonneg fun _ _ => SC.Proj.dpow_nonneg _ _)
  have he := altAgyR2.arm_inj_nodes_of_cut x hcut hδ hγ (hδa.trans hb) (hγa.trans hb)
  subst δ
  have hroute : (pairLabel a.inc.1 z γ).routes = [z,γ] := by
    unfold pairLabel
    split <;> rfl
  have hu : unionLen [y,z,γ] ≤ unionLen [z,γ] := by
    have hi : routeE y ⊆ routeE z ∪ routeE γ := by
      intro u hu
      obtain ⟨hm,hp⟩ := (mem_routeE_iff y u).mp hu
      exact mem_union_right _ ((mem_routeE_iff γ u).mpr ⟨hm, hp.trans hpy⟩)
    simp [unionLen, Finset.union_eq_right.mpr hi]
  rw [hroute]
  refine hval.trans (mul_le_mul_of_nonneg_left ?_ (Cz4All_nonneg hd ε h))
  refine le_trans ?_ (single_le_sum (f := fun b => dpow (d - 1)
    ((1 - lam) * (unionLen [b,z,γ] : ℝ))) (fun _ _ => SC.Proj.dpow_nonneg _ _) hy)
  unfold dpow
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ d - 1 + 1))
  exact neg_le_neg ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu)
    (sub_nonneg.mpr (eps_le hd ε h))).trans (mul_le_mul_of_nonneg_right
      (by linarith only [epsZ8_pos hd ε h]) (Nat.cast_nonneg _)))

theorem linear (η : D6.Sample L₀ p x) (a : D8.Request x)
    {u : x.V} (hbal : Balanced 4 (D8.T0D (D8.tree x a)))
    (hR : CompT11.IsRealize x.P.GS (D8.tree x a).u (D8.T0D (D8.tree x a)) (CompT11.layLab (D8.tree x a).c))
    (hcut : IsCut x.P.GS (d - 1 + 1) u (some (D8.tree x a).u) (D8.tree x a).c)
    (hη : (D6.observed x L₀ p η).spin ∈ indepSets x.P.G x.P.S)
    {B : D8.Mask d} (hsp : P8.Sparse L₀ x a (D8.stopped L₀ x a B))
    {v : ℂ} (hv : v ∈ dom L₀)
    {R : ℕ} (hRlen : ∀ q ∈ allPos (D8.T0D (D8.tree x a)), q.length ≤ R) :
    match ℓ₀ a with
    | none => unitChange L₀ p x η a B v = 0
    | some ℓ =>
      ‖unitChange L₀ p x η a B v‖ ≤ Cz4All hd ε h * ∑ y ∈ B,
        dpow (d - 1) ((1 - lam) * (unionLen (y :: ℓ.routes) : ℝ)) := by
  unfold label
  by_cases ht : ∃ z γ, P₀ a z γ
  · rw [dif_pos ht]
    exact fresh_price hd Q ε h p x η a hbal hcut hsp hv ht.choose_spec.choose_spec
  · rw [dif_neg ht]
    have hu := unitChange_all_z4_bounds hd Q ε h p x η a hbal hR hcut hη hsp hv hRlen
    cases hL : oldL a with
    | none => rw [hL] at hu; exact hu
    | some ℓ => rw [hL] at hu; exact hu.2.2.1

def edgeW (w : Word d x.t) (e : P7.Entry d) (tgt : W2.CanonPart d x.t) : ℝ :=
  let a := P7.ask x w hd e
  match label hd Q ε h p x a with
  | none => 0
  | some ℓ =>
    2 * ((d : ℝ) - 1) * Cz4All hd ε h *
      ∑ lab ∈ canonDeliveries x w tgt, edgeMass hd Q ε h x a lab ℓ

lemma edgeW_nonneg (w : Word d x.t) (e : P7.Entry d) (tgt : W2.CanonPart d x.t) :
    0 ≤ edgeW hd Q ε h p x w e tgt := by
  unfold edgeW; dsimp only
  cases label hd Q ε h p x (P7.ask x w hd e) with
  | none => exact le_rfl
  | some ℓ =>
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Cz4All_nonneg hd ε h))
      (Finset.sum_nonneg fun lab _ => edgeMass_nonneg hd Q ε h x _ lab ℓ)

theorem one_mask (ht : 1 ≤ x.t) (w : Word d x.t)
    (hw : (x.P.bareRun w).isSome) (η : D6.Sample L₀ p x)
    (hη : η.1 ∈ indepSets x.P.G x.P.S) (a : D8.Request x) (hap : a.path = w)
    (D : D8.Labels x) (B : D8.Mask d) (hB : B ⊆ D8.roots L₀ x a)
    (hprob : D8.stoppedProb L₀ x a D B ≠ 0)
    (hsp : P8.Sparse L₀ x a (D8.stopped L₀ x a B))
    {v : ℂ} (hv : v ∈ dom L₀) :
    ‖altAgy.unitChange L₀ p x η a B v‖ ≤
      match label hd Q ε h p x a with
      | none => 0
      | some ℓ => 2 * Cz4All hd ε h * ∑ lab ∈ D, edgeMass hd Q ε h x a lab ℓ := by
  have hRHS_nn : 0 ≤ match label hd Q ε h p x a with
      | none => 0
      | some ℓ => 2 * Cz4All hd ε h * ∑ lab ∈ D, edgeMass hd Q ε h x a lab ℓ := by
    cases label hd Q ε h p x a with
    | none => exact le_rfl
    | some ℓ =>
      exact mul_nonneg (mul_nonneg (by norm_num) (Cz4All_nonneg hd ε h))
        (Finset.sum_nonneg fun lab _ => edgeMass_nonneg hd Q ε h x a lab ℓ)
  have htriv_case : (D8.tree x a).c.S = ∅ →
      ‖altAgy.unitChange L₀ p x η a B v‖ ≤
        match label hd Q ε h p x a with
        | none => 0
        | some ℓ => 2 * Cz4All hd ε h * ∑ lab ∈ D, edgeMass hd Q ε h x a lab ℓ := by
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
    rw [hB_empty, unitChange_empty_eq_zero hd Q ε h p x η a v, norm_zero]
    exact hRHS_nn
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
        have hall := linear hd Q ε h p x η a hbal hR hcut hη hsp hv hlen
        cases hlbl : label hd Q ε h p x a with
        | none =>
          rw [hlbl] at hall; rw [hall, norm_zero]
        | some ℓ =>
          rw [hlbl] at hall
          have hlin := hall
          have hr := thDens_ok hd Q ε h p x
          have hmass_ge : ∀ y ∈ B, (1 : ℝ) ≤ 2 * ∑ lab ∈ D, D8.massAt L₀ x a y lab := fun y hy => by
            have hm := (P8.mask_iff L₀ x a D B hr hprob y (hB hy)).mp hy
            have h12 : (1 / 2 : ℝ) ≤ P8.mass L₀ x a D y := by simpa [P8.threshold, hy] using hm
            change (1 / 2 : ℝ) ≤ ∑ lab ∈ D, D8.massAt L₀ x a y lab at h12
            linarith
          have hsum_le : ∑ y ∈ B, dpow (d - 1) ((1 - epsZ8 hd ε) * (unionLen (y :: ℓ.routes) : ℝ)) ≤
              2 * ∑ lab ∈ D, edgeMass hd Q ε h x a lab ℓ := by
            calc ∑ y ∈ B, dpow (d - 1) ((1 - epsZ8 hd ε) * (unionLen (y :: ℓ.routes) : ℝ))
                ≤ ∑ y ∈ B, (2 * ∑ lab ∈ D, D8.massAt L₀ x a y lab) *
                    dpow (d - 1) ((1 - epsZ8 hd ε) * (unionLen (y :: ℓ.routes) : ℝ)) :=
                  Finset.sum_le_sum fun y hy =>
                    le_mul_of_one_le_left (SC.Proj.dpow_nonneg _ _) (hmass_ge y hy)
              _ ≤ ∑ y ∈ D8.roots L₀ x a, (2 * ∑ lab ∈ D, D8.massAt L₀ x a y lab) *
                    dpow (d - 1) ((1 - epsZ8 hd ε) * (unionLen (y :: ℓ.routes) : ℝ)) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hB fun y _ _ =>
                    mul_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun lab _ => by
                      unfold D8.massAt; split_ifs
                      · exact le_rfl
                      · unfold z1W; exact mul_nonneg (by positivity)
                          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)))
                      (SC.Proj.dpow_nonneg _ _)
              _ = 2 * ∑ lab ∈ D, edgeMass hd Q ε h x a lab ℓ := by
                  unfold edgeMass
                  calc ∑ y ∈ D8.roots L₀ x a, (2 * ∑ lab ∈ D, D8.massAt L₀ x a y lab) *
                         dpow (d - 1) ((1 - epsZ8 hd ε) * (unionLen (y :: ℓ.routes) : ℝ))
                      = ∑ y ∈ D8.roots L₀ x a, ∑ lab ∈ D,
                          2 * (D8.massAt L₀ x a y lab * dpow (d - 1) ((1 - epsZ8 hd ε) * (unionLen (y :: ℓ.routes) : ℝ))) :=
                        Finset.sum_congr rfl fun y _ => by
                          rw [Finset.mul_sum, Finset.sum_mul]
                          exact Finset.sum_congr rfl fun lab _ => by ring
                    _ = ∑ lab ∈ D, ∑ y ∈ D8.roots L₀ x a,
                          2 * (D8.massAt L₀ x a y lab * dpow (d - 1) ((1 - epsZ8 hd ε) * (unionLen (y :: ℓ.routes) : ℝ))) :=
                        Finset.sum_comm
                    _ = 2 * ∑ lab ∈ D, ∑ y ∈ D8.roots L₀ x a,
                          D8.massAt L₀ x a y lab * dpow (d - 1) ((1 - epsZ8 hd ε) * (unionLen (y :: ℓ.routes) : ℝ)) := by
                        rw [Finset.mul_sum]
                        exact Finset.sum_congr rfl fun lab _ => (Finset.mul_sum ..).symm
          calc ‖altAgy.unitChange L₀ p x η a B v‖
              ≤ Cz4All hd ε h * ∑ y ∈ B, dpow (d - 1) ((1 - epsZ8 hd ε) * (unionLen (y :: ℓ.routes) : ℝ)) := hlin
            _ ≤ Cz4All hd ε h * (2 * ∑ lab ∈ D, edgeMass hd Q ε h x a lab ℓ) :=
                mul_le_mul_of_nonneg_left hsum_le (Cz4All_nonneg hd ε h)
            _ = 2 * Cz4All hd ε h * ∑ lab ∈ D, edgeMass hd Q ε h x a lab ℓ := by ring

theorem active_z4_row_le_sum_edgeW (ht : 1 ≤ x.t) (w : Word d x.t)
    (hw : (x.P.bareRun w).isSome) (c : List (Part d x.t))
    (η : D6.Sample L₀ p x) (hη : η.1 ∈ indepSets x.P.G x.P.S)
    {v : ℂ} (hv : v ∈ InterpLog.tube (L₀).K.rv)
    (e : P7.Entry d)
    (hact : P7.Active L₀ p x w hd (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) e) :
    ‖altAgy.unitFixedRow L₀ p x w hd η e *
      ∑ B ∈ (D8.roots L₀ x (P7.ask x w hd e)).powerset,
        (D8.stoppedProb L₀ x (P7.ask x w hd e) (P7.deliveries x w c) B : ℂ) *
        altAgy.unitChange L₀ p x η (P7.ask x w hd e) B v‖ ≤
      ∑ j : Fin c.length, edgeW hd Q ε h p x w e (W2.canonPart L₀ p (c.get j)) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hr := thDens_ok hd Q ε h p x
  set a := P7.ask x w hd e
  set D := P7.deliveries x w c
  -- Pick the maximizing supported mask `B` via `Readers.select_mask` (applied to `unitChange`)!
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
  have huc := one_mask hd Q ε h p x ht w hw η hη a rfl D B
    hB_sub hB_pos.ne' hB_sp ((P8.dom_tube hd Q ε h).2 hv)
  rw [norm_mul]
  have h1 : ‖altAgy.unitFixedRow L₀ p x w hd η e‖ *
      ‖∑ A ∈ (D8.roots L₀ x a).powerset,
        (D8.stoppedProb L₀ x a D A : ℂ) * altAgy.unitChange L₀ p x η a A v‖ ≤
      ((d : ℝ) - 1) * ‖altAgy.unitChange L₀ p x η a B v‖ :=
    mul_le_mul hfix hsum_le_B (norm_nonneg _) (by linarith)
  refine h1.trans ?_
  unfold edgeW; dsimp only
  change ((d : ℝ) - 1) * ‖altAgy.unitChange L₀ p x η a B v‖ ≤ _
  cases hlbl : label hd Q ε h p x a with
  | none =>
    rw [hlbl] at huc
    simp only [Finset.sum_const_zero]
    have : ‖altAgy.unitChange L₀ p x η a B v‖ = 0 := le_antisymm huc (norm_nonneg _)
    rw [this, mul_zero]
  | some ℓ =>
    rw [hlbl] at huc
    have hD_le : ∑ lab ∈ D, edgeMass hd Q ε h x a lab ℓ ≤
        ∑ j : Fin c.length, ∑ lab ∈ canonDeliveries x w (W2.canonPart L₀ p (c.get j)),
          edgeMass hd Q ε h x a lab ℓ := by
      have hbi : ∀ (s : Finset (Fin c.length)) (g : Fin c.length → Finset (D8.Label x)),
          ∑ lab ∈ s.biUnion g, edgeMass hd Q ε h x a lab ℓ ≤
            ∑ j ∈ s, ∑ lab ∈ g j, edgeMass hd Q ε h x a lab ℓ := by
        intro s g
        induction s using Finset.induction_on with
        | empty => simp
        | insert j s hj ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert hj]
          have hu := Finset.sum_union_inter (s₁ := g j) (s₂ := s.biUnion g)
            (f := fun lab => edgeMass hd Q ε h x a lab ℓ)
          have hi : 0 ≤ ∑ lab ∈ g j ∩ s.biUnion g, edgeMass hd Q ε h x a lab ℓ :=
            Finset.sum_nonneg fun lab _ => edgeMass_nonneg hd Q ε h x a lab ℓ
          linarith
      exact (Finset.sum_le_sum_of_subset_of_nonneg (deliveries_subset_biUnion_canon hd Q ε h p x w c)
        fun lab _ _ => edgeMass_nonneg hd Q ε h x a lab ℓ).trans (hbi Finset.univ _)
    rw [← Finset.mul_sum]
    calc ((d : ℝ) - 1) * ‖altAgy.unitChange L₀ p x η a B v‖
        ≤ ((d : ℝ) - 1) * (2 * Cz4All hd ε h * ∑ lab ∈ D, edgeMass hd Q ε h x a lab ℓ) :=
          mul_le_mul_of_nonneg_left huc (by linarith)
      _ = 2 * ((d : ℝ) - 1) * Cz4All hd ε h * ∑ lab ∈ D, edgeMass hd Q ε h x a lab ℓ := by ring
      _ ≤ 2 * ((d : ℝ) - 1) * Cz4All hd ε h *
            ∑ j : Fin c.length, ∑ lab ∈ canonDeliveries x w (W2.canonPart L₀ p (c.get j)),
              edgeMass hd Q ε h x a lab ℓ :=
          mul_le_mul_of_nonneg_left hD_le
            (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Cz4All_nonneg hd ε h))

theorem edgeW_le (w : Word d x.t) (e : P7.Entry d) (tgt : W2.CanonPart d x.t) :
    edgeW hd Q ε h p x w e tgt ≤ z4EdgeW hd Q ε h p x w e tgt := by
  unfold edgeW z4EdgeW
  dsimp only
  unfold label
  by_cases hn : ∃ z γ, P₀ (P7.ask x w hd e) z γ
  · rw [dif_pos hn]
    let z := hn.choose
    let γ := hn.choose_spec.choose
    obtain ⟨_,_,_,_,_,_,_,_,ℓ,hℓ,hr⟩ := hn.choose_spec.choose_spec
    rw [hℓ]
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun b _ => ?_)
      (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Cz4All_nonneg hd ε h))
    unfold edgeMass
    refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ ?_
    · have hh : (pairLabel (P7.ask x w hd e).inc.1 z γ).routes = [z,γ] := by
        unfold pairLabel
        split <;> rfl
      dsimp [z,γ] at hh
      rw [hh,hr]
      have hsub : unionLen [y,z] ≤ unionLen [y,z,γ] := by
        simp only [unionLen,List.foldr_cons,List.foldr_nil,union_empty]
        exact card_le_card (union_subset_union (Subset.refl _) subset_union_left)
      unfold dpow
      apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ d - 1 + 1))
      exact neg_le_neg (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hsub) (sub_nonneg.mpr (eps_le hd ε h)))
    · unfold D8.massAt
      split_ifs
      · exact le_rfl
      · unfold z1W
        exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity)
  · rw [dif_neg hn]
    exact le_rfl

end CritFPTAS.CA1V2J.P16.P16K3.ReqRich
end
