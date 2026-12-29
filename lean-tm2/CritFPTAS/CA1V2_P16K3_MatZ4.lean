import CritFPTAS.CA1V2_P16K3_MatPaid
import CritFPTAS.CA1V2_P16_alt_agyR2_Z4Env

/-! # The second arm of a stopped matrix row

An output pin in the stopped tree need not have been terminal in the
unstopped tree. In this case the old output is zero and we keep the
whole route to the new terminal when using the flip estimate. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.MatJoint
open Finset AH ReadoutAsm CA2 SC.Phi SC.Proj SCShort D8 P8 P16 altAgy
open SCCutsPre (IsCut)
open Probe2Layout Probe2Layout.PTree
open altAgyR2 P7K.S1
open private altAgyR2.arm_inj_nodes_of_cut altAgyR2.heatE_mat
  altAgyR2.heatE_mat_end_eq altAgyR2.heatE_mat_flip_s from CritFPTAS.CA1V2_P16_alt_agyR2_Z4Mat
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

include h in
private theorem pay_length (r : RowD) (l : ℕ) (hf : Fork r (l+1))
    (t : ℝ) (ht : (1 - lam) * (l:ℝ) ≤ t) :
    dpow (d - 1) t ≤ dpow (d - 1) ((1 - lam) * ((length r - 1 : ℕ) : ℝ)) := by
  have hle : lam ≤ 1 := (epsZ8_le_decRate hd ε h).trans (by
    have hb := beta_le_tiny_log hd ε h
    have hlog := ConcreteCA1.L.log_pos_of_two_le hd
    unfold decRate
    rw [div_le_one (by positivity)]
    linarith)
  have hl := (length_le hf).1
  have hl' : ((length r - 1 : ℕ):ℝ) ≤ l := by exact_mod_cast (by omega : length r - 1 ≤ l)
  unfold dpow
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ d - 1 + 1))
  exact neg_le_neg ((mul_le_mul_of_nonneg_left hl' (sub_nonneg.mpr hle)).trans ht)

/-- The occurrence absent from the old terminal list is directly
accounted for by a stopping root on its second route. -/
theorem pin_change (η : D6.Sample L₀ p x) (a : D8.Request x)
    {u : x.V} (hbal : Balanced 4 (D8.T0D (D8.tree x a)))
    (hcut : IsCut x.P.GS (d - 1 + 1) u (some (D8.tree x a).u) (D8.tree x a).c)
    {B : D8.Mask d} (hsp : P8.Sparse L₀ x a (D8.stopped L₀ x a B))
    {v : ℂ} (hv : v ∈ dom L₀)
    (hch : a.inc.1.ch = .mat)
    {z : Pos (d - 1)} (hz : z ∈ nodes (D8.T0D (D8.tree x a)))
    (harm : D8.arm x (D8.tree x a) z = some (D4.mainLeg a.inc.1))
    (hnotQ : D4.undart x (a.inc.1.matIO.getD (0, 0)).2 ∉
      SC.Cover.incTags x.P.GS (D8.zVD (D8.tree x a) z))
    (hnot0 : ¬ ∃ γ ∈ D8.terminals x K₀ (D8.tree x a) none,
      D8.occEdgeD (D8.tree x a) γ = D4.undart x (a.inc.1.matIO.getD (0, 0)).2 ∧
      D8.arm x (D8.tree x a) γ = a.inc.1.legs[1]?) :
    unitChange L₀ p x η a B v = 0 ∨
    ∃ γ ∈ nodes (D8.T0D (D8.tree x a)), D8.arm x (D8.tree x a) γ = a.inc.1.legs[1]? ∧
      (∃ y ∈ B, y <+: γ) ∧
      ‖unitChange L₀ p x η a B v‖ ≤
        Cz4All hd ε h * dpow (d - 1) ((1 - lam / 2) * (unionLen [z, γ] : ℝ)) := by
  classical
  have hlam0 := epsZ8_pos hd ε h
  have hlam_le : lam ≤ D8.decay L₀ := epsZ8_le_decRate hd ε h
  have h150 := small_150_le_epsZ8_log hd ε h
  have hC : CmatZ4 hd ε h ≤ Cz4All hd ε h := le_max_right _ _
  set r := a.inc.1
  set D := D8.tree x a
  set T0 := D8.T0D D
  set sp := D8.stopped L₀ x a B
  set e := D4.undart x (r.matIO.getD (0, 0)).2
  set pins₀ := D8.terminals x K₀ D none
  have hmat : r.ch = .mat := hch
  set σ := (D6.observed x L₀ p η).spin
  have hd0 : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hnodes_sub : nodes (shortAt bblk T0 sp) ⊆ nodes T0 := nodes_shortAt_subset bblk T0 sp
  set pins₁ := D8.terminals x K₀ D (some (sp, v))
  set pm := D8.status L₀ p x a.path (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) a.idx
  have hat_eq : ∀ (s : D8.Deform d),
      unitAtDepth L₀ p x a.path η a.recd r a.idx r.rho s =
      ∑ z ∈ nodes (D8.layout x K₀ D s),
        if D8.arm x D z = some (D4.mainLeg r) then
          D8.endpoint x a.path r fun g =>
            unitOutput L₀ p x η r D (D8.terminals x K₀ D s) z pm
              (D8.heat x K₀ D s (D8.terminals x K₀ D s) σ g z)
        else 0 := fun s => by
    unfold unitAtDepth
    rw [hmat]
    rfl
  let heatE := altAgyR2.heatE_mat hd Q ε h p x a.path r D σ
  have hend_eq := fun s pins z => altAgyR2.heatE_mat_end_eq hd Q ε h p x η a.path r D pm s pins z
  have hheatE_flip_s : ∀ (z : Pos (d - 1)) (e : D8.Dart x) {γ₀ : Pos (d - 1)},
      γ₀ ∈ pins₁ → D8.occEdgeD D γ₀ = e →
      ‖heatE (some (sp, v)) pins₁ z (Function.update pm e true) -
        heatE (some (sp, v)) pins₁ z (Function.update pm e false)‖ ≤
      2 * CflipC hd ε h * dpow (d - 1) ((1 - lam / 2) * (unionLen [z, γ₀] : ℝ)) :=
    fun z e {_} hγ₀ hocc =>
      altAgyR2.heatE_mat_flip_s hd Q ε h p x hlam0 hlam_le h150 η a hbal hcut hsp hv pm z e hγ₀ hocc
  have huniq : ∀ z' ∈ nodes T0, D8.arm x D z' = some (D4.mainLeg r) → z' = z := fun z' hz' h' =>
    altAgyR2.arm_inj_nodes_of_cut x hcut hz' hz h' harm
  -- Collapse `unitChange` to the single node `z`:
  have huc_eq : unitChange L₀ p x η a B v =
      (if z ∈ nodes (shortAt bblk T0 sp) then
        unitOutput L₀ p x η r D pins₁ z pm (heatE (some (sp, v)) pins₁ z)
       else 0) -
      unitOutput L₀ p x η r D pins₀ z pm (heatE none pins₀ z) := by
    unfold unitChange; dsimp only; rw [hat_eq, hat_eq]
    have hsum0 : ∑ z' ∈ nodes T0,
        (if D8.arm x D z' = some (D4.mainLeg r) then
          D8.endpoint x a.path r fun g => unitOutput L₀ p x η r D pins₀ z' pm (D8.heat x K₀ D none pins₀ σ g z')
         else 0) = unitOutput L₀ p x η r D pins₀ z pm (heatE none pins₀ z) := by
      rw [Finset.sum_eq_single_of_mem z hz]
      · rw [if_pos harm, hend_eq none pins₀ z]
      · intro z' hz' hne; exact if_neg fun h' => hne (huniq z' hz' h')
    have hsums : ∑ z' ∈ nodes (shortAt bblk T0 sp),
        (if D8.arm x D z' = some (D4.mainLeg r) then
          D8.endpoint x a.path r fun g => unitOutput L₀ p x η r D pins₁ z' pm (D8.heat x K₀ D (some (sp, v)) pins₁ σ g z')
         else 0) =
        if z ∈ nodes (shortAt bblk T0 sp) then
          unitOutput L₀ p x η r D pins₁ z pm (heatE (some (sp, v)) pins₁ z)
        else 0 := by
      by_cases hzs : z ∈ nodes (shortAt bblk T0 sp)
      · rw [if_pos hzs, Finset.sum_eq_single_of_mem z hzs]
        · rw [if_pos harm, hend_eq (some (sp, v)) pins₁ z]
        · intro z' hz' hne; exact if_neg fun h' => hne (huniq z' (hnodes_sub hz') h')
      · rw [if_neg hzs]
        exact Finset.sum_eq_zero fun z' hz' => if_neg fun h' => hzs (huniq z' (hnodes_sub hz') h' ▸ hz')
    have hlay1 : D8.layout x K₀ D (some (sp, v)) = shortAt bblk T0 sp := rfl
    have hlay0 : D8.layout x K₀ D none = T0 := rfl
    rw [hlay1, hlay0, hsums, hsum0]
  have hC_fl : 4 * outputConst d * (d : ℝ) * CflipC hd ε h ≤ CmatZ4 hd ε h := by
    unfold CmatZ4
    have h1 : 0 ≤ outputConst d * (d : ℝ) := mul_nonneg (outputConst_nonneg d) hd0.le
    have h2 := Cz4K_nonneg hd ε h; have h3 := CflipC_nonneg hd ε h; have h4 := CmixDO_nonneg hd ε h
    nlinarith only [h1, h2, h3, h4]
  have hout₀_zero : unitOutput L₀ p x η r D pins₀ z pm (heatE none pins₀ z) = 0 :=
    ((unitOutput_norm_le_parts hd Q ε h p x η r D pins₀ z pm (heatE none pins₀ z)).2 hmat hnotQ).2 hnot0
  rw [huc_eq,hout₀_zero,sub_zero]
  by_cases hzs : z ∈ nodes (shortAt bblk T0 sp)
  case neg =>
    exact .inl (if_neg hzs)
  rw [if_pos hzs]
  by_cases hex : ∃ γ ∈ pins₁, D8.occEdgeD D γ = e ∧ D8.arm x D γ = r.legs[1]?
  case neg =>
    exact .inl (((unitOutput_norm_le_parts hd Q ε h p x η r D pins₁ z pm
      (heatE (some (sp,v)) pins₁ z)).2 hmat hnotQ).2 hex)
  obtain ⟨γ₁,hγ₁_mem,hγ₁_occ,hγ₁_arm⟩ := hex
  have hbd1 : ‖unitOutput L₀ p x η r D pins₁ z pm (heatE (some (sp, v)) pins₁ z)‖ ≤
      2 * outputConst d * CflipC hd ε h * dpow (d - 1) ((1 - lam / 2) * (unionLen [z, γ₁] : ℝ)) := by
    have h1 := ((unitOutput_norm_le_parts hd Q ε h p x η r D pins₁ z pm (heatE (some (sp, v)) pins₁ z)).2 hmat hnotQ).1 ⟨γ₁, hγ₁_mem, hγ₁_occ, hγ₁_arm⟩
    have h2 := hheatE_flip_s z e hγ₁_mem hγ₁_occ
    calc _ ≤ outputConst d * (2 * CflipC hd ε h * dpow (d - 1) ((1 - lam / 2) * (unionLen [z, γ₁] : ℝ))) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (outputConst_nonneg d))
      _ = _ := by ring
  have h2c : 2 * outputConst d * CflipC hd ε h ≤ CmatZ4 hd ε h := by
    have hoc : 0 ≤ outputConst d * CflipC hd ε h := mul_nonneg (outputConst_nonneg d) (CflipC_nonneg hd ε h)
    exact (show 2 * outputConst d * CflipC hd ε h ≤ 4 * outputConst d * (d : ℝ) * CflipC hd ε h by nlinarith only [hd1, hoc]).trans hC_fl
  have hγ₁_not0 : γ₁ ∉ pins₀ := fun h0 => hnot0 ⟨γ₁, h0, hγ₁_occ, hγ₁_arm⟩
  have hγ₁_notl : γ₁ ∉ leaves T0 := fun hl =>
    hγ₁_not0 (Finset.mem_filter.mpr ⟨hl, (Finset.mem_filter.mp hγ₁_mem).2⟩)
  have hleaf : γ₁ ∈ leaves (shortAt bblk T0 sp) := (Finset.mem_filter.mp hγ₁_mem).1
  have hnode : γ₁ ∈ nodes T0 := (Finset.mem_union.mp
    ((P7.altAgy.allPos_shortAt_sub bblk sp T0).2 hleaf)).resolve_right hγ₁_notl
  obtain ⟨y0, hy0_pre, hy0_f⟩ :=
    leaves_shortAt_sdiff_exists_stop_prefix bblk T0 sp γ₁ hleaf hγ₁_notl
  have hy0 : y0 ∈ B :=
    stopSet_mask_subset (L := Lblk) (b := bblk) T0 B (of_decide_eq_true hy0_f)
  exact .inr ⟨γ₁, hnode, hγ₁_arm, ⟨y0, hy0, hy0_pre⟩, hbd1.trans
    (mul_le_mul_of_nonneg_right (h2c.trans hC) (SC.Proj.dpow_nonneg _ _))⟩

theorem unitChange_mat_le (η : D6.Sample L₀ p x) (a : D8.Request x)
    {u : x.V} (hbal : Balanced 4 (D8.T0D (D8.tree x a)))
    (hR : CompT11.IsRealize x.P.GS (D8.tree x a).u (D8.T0D (D8.tree x a)) (CompT11.layLab (D8.tree x a).c))
    (hcut : IsCut x.P.GS (d - 1 + 1) u (some (D8.tree x a).u) (D8.tree x a).c)
    (hη : (D6.observed x L₀ p η).spin ∈ indepSets x.P.G x.P.S)
    {B : D8.Mask d} (hsp : P8.Sparse L₀ x a (D8.stopped L₀ x a B))
    {v : ℂ} (hv : v ∈ dom L₀)
    (hch : a.inc.1.ch = .mat)
    (hs : ∃ s : Fin d, Geo.LegShape x a.path a.inc.1.pos s a.inc.1) :
    ‖unitChange L₀ p x η a B v‖ ≤ Cz4All hd ε h *
      dpow (d - 1) ((1 - lam) * ((length a.inc.1 - 1 : ℕ) : ℝ)) := by
  classical
  have hlam0 := epsZ8_pos hd ε h
  have hlam_le : lam ≤ D8.decay L₀ := epsZ8_le_decRate hd ε h
  have h150 := small_150_le_epsZ8_log hd ε h
  have hmain := unitChange_short_z4_linear_le_of_rate hd Q ε h p x hlam0 hlam_le h150 η a
    (.inr (.inr hch)) hbal hR hcut hη hsp hv
  have hC : CmatZ4 hd ε h ≤ Cz4All hd ε h := le_max_right _ _
  set r := a.inc.1
  set D := D8.tree x a
  set T0 := D8.T0D D
  have hnn : 0 ≤ Cz4All hd ε h * dpow (d - 1) ((1 - lam) * ((length r - 1 : ℕ) : ℝ)) :=
    mul_nonneg (Cz4All_nonneg hd ε h) (SC.Proj.dpow_nonneg _ _)
  by_cases hz' : ∃ z ∈ nodes T0, D8.arm x D z = some (D4.mainLeg r)
  case neg =>
    rw [hmain.1 fun z hz ha => hz' ⟨z,hz,ha⟩,norm_zero]
    exact hnn
  obtain ⟨z,hz,harm⟩ := hz'
  obtain ⟨s,hs⟩ := hs
  set e := D4.undart x (r.matIO.getD (0, 0)).2
  set pins₀ := D8.terminals x K₀ D none
  by_cases hp : ∀ b, r.legs[1]? = some b →
      r.ch = .mat ∧ e ∉ SC.Cover.incTags x.P.GS (D8.zVD D z) ∧
      ∃ γ ∈ pins₀, D8.occEdgeD D γ = e ∧ D8.arm x D γ = r.legs[1]?
  · have hf := Arms.joint_prefix hd Q ε h p x D r z harm hp
    exact (hmain.2 z hz harm).2.2.trans (mul_le_mul hC
      (pay_length hd ε h r _ hf _ le_rfl) (SC.Proj.dpow_nonneg _ _) (Cz4All_nonneg hd ε h))
  obtain ⟨b,hb,hno⟩ := not_forall.mp hp |>.imp fun _ => Classical.not_imp.mp
  have hmat : r.ch = .mat := hch
  have hnotQ : e ∉ SC.Cover.incTags x.P.GS (D8.zVD D z) :=
    hs.remote b hb _ (P7K.S1.Cut.arm_last x harm)
  have hnot0 : ¬ ∃ γ ∈ pins₀, D8.occEdgeD D γ = e ∧ D8.arm x D γ = r.legs[1]? :=
    fun hex => hno ⟨hmat, hnotQ, hex⟩
  rcases pin_change hd Q ε h p x η a hbal hcut hsp hv hmat hz harm hnotQ hnot0 with
    hzero | ⟨γ₁, _, hγ₁_arm, _, hbd1⟩
  · rw [hzero,norm_zero]
    exact hnn
  have htest : D8.arm x D γ₁ = some (D4.testLeg r) := by
    rw [hγ₁_arm]
    change r.legs[1]? = some (D4.testLeg r)
    simp [D4.testLeg,hb]
  have hf : Fork r (unionLen [z,γ₁] + 1) := Arms.fork x D z γ₁ harm htest
  refine hbd1.trans (mul_le_mul le_rfl (pay_length hd ε h r _ hf _ ?_)
    (SC.Proj.dpow_nonneg _ _) (Cz4All_nonneg hd ε h))
  exact mul_le_mul_of_nonneg_right (by linarith only [hlam0]) (Nat.cast_nonneg _)

end CritFPTAS.CA1V2J.P16.P16K3.MatJoint
end
