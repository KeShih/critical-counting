import CritFPTAS.CA1V2_P16_alt_agy_OptShortGeom
import CritFPTAS.CA1V2_P16_alt_agyR2_Z4Mat
import CritFPTAS.CA1V2_P7K_S1_1b_Remote
import CritFPTAS.CA1V2_P7K_S1_1b_Geo
import CritFPTAS.CA1V2_P16K3_TermScreen

/-!
# Joint route energy for undeformed determinant rows

The local case uses the one-route estimate. A remote input differentiates
the terminal status on the second route, so the leaf-flip estimate pays
for the union of the two routes. The length m0 starts at the cut root.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.MatJoint
section Joint

open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Proj SCShort P16 altAgy altAgyR2
open Probe2Layout Probe2Layout.PTree
open SCCutsPre (IsCut)
open private altAgyR2.heatE_mat altAgyR2.heatE_mat_end_eq altAgyR2.heatE_mat_norm_0
  altAgyR2.heatE_mat_flip_0 from CritFPTAS.CA1V2_P16_alt_agyR2_Z4Mat
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 115000
set_option maxRecDepth 1200

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "K₀" => (D6.Grid L₀ p x)
local notation "λ₀" => (epsZ8 hd ε)

def coeff : ℝ := outputConst d * (2 * Cz4K hd ε h + 2 * CflipC hd ε h)

theorem coeff_nonneg : 0 ≤ coeff hd ε h :=
  mul_nonneg (outputConst_nonneg d) (by linarith [Cz4K_nonneg hd ε h, CflipC_nonneg hd ε h])

/-- The actual signed endpoint channel at a node of the undeformed slot. -/
def channel (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x) (r : RowD)
    (D : D8.SlotD x.V d) (z : Pos (d - 1)) (pm : D8.Dart x → Bool) : ℂ :=
  let pins := D8.terminals x K₀ D none
  D8.endpoint x w r fun g =>
    unitOutput L₀ p x η r D pins z pm
      (D8.heat x K₀ D none pins (D6.observed x L₀ p η).spin g z)

/-- Joint energy before spending any length decay on the alternative window. -/
theorem channel_le (η : D6.Sample (plan hd Q ε h) p x) (a : D8.Request x)
    (hch : a.inc.1.ch = .phys ∨ a.inc.1.ch = .aux ∨ a.inc.1.ch = .mat)
    {u : x.V} (hbal : Balanced 4 (D8.T0D (D8.tree x a)))
    (hR : CompT11.IsRealize x.P.GS (D8.tree x a).u (D8.T0D (D8.tree x a)) (CompT11.layLab (D8.tree x a).c))
    (hcut : IsCut x.P.GS (d - 1 + 1) u (some (D8.tree x a).u) (D8.tree x a).c)
    (hη : η.1 ∈ indepSets x.P.G x.P.S) (z : Pos (d - 1)) (pm : D8.Dart x → Bool) :
    ‖channel hd Q ε h p x a.path η a.inc.1 (D8.tree x a) z pm‖ ≤
      coeff hd ε h * dpow (d - 1)
        ((1 - λ₀) * ((rowShortLabel hd Q ε h p x (D8.tree x a) a.inc.1 z).m0 : ℝ)) := by
  let r := a.inc.1
  let D := D8.tree x a
  let pins := D8.terminals x K₀ D none
  let e := D4.undart x (r.matIO.getD (0,0)).2
  let Qz := SC.Cover.incTags x.P.GS (D8.zVD D z)
  let R := altAgyR2.heatE_mat hd Q ε h p x a.path r D (D6.observed x L₀ p η).spin none pins z
  let ℓ := rowShortLabel hd Q ε h p x D r z
  have hend : channel hd Q ε h p x a.path η r D z pm = unitOutput L₀ p x η r D pins z pm R :=
    altAgyR2.heatE_mat_end_eq hd Q ε h p x η a.path r D pm none pins z
  rw [hend]
  change ‖unitOutput L₀ p x η r D pins z pm R‖ ≤ coeff hd ε h * dpow (d - 1) ((1 - λ₀) * (ℓ.m0 : ℝ))
  have hps := unitOutput_norm_le_parts hd Q ε h p x η r D pins z pm R
  have h150 := small_150_le_epsZ8_log hd ε h
  have hlam := epsZ8_pos hd ε h
  by_cases hr : r.ch = .mat ∧ e ∉ Qz ∧
      ∃ γ ∈ pins, D8.occEdgeD D γ = e ∧ D8.arm x D γ = r.legs[1]?
  · let γ := hr.2.2.choose
    have hγ : γ ∈ pins := hr.2.2.choose_spec.1
    have he : D8.occEdgeD D γ = e := hr.2.2.choose_spec.2.1
    have hroute : ℓ.routes = [z, γ] := by
      unfold ℓ rowShortLabel
      dsimp only
      rw [dif_pos hr]
      cases r.alt <;> rfl
    have hlen : ℓ.m0 = unionLen [z,γ] := by simp [ShortLabel.m0,hroute]
    have hflip := altAgyR2.heatE_mat_flip_0 hd Q ε h p x hlam (epsZ8_le_decRate hd ε h)
      h150 η a hbal hR hcut hη pm z e hγ he
    refine ((hps.2 hr.1 hr.2.1).1 hr.2.2).trans ?_
    unfold coeff
    rw [mul_assoc, hlen]
    apply mul_le_mul_of_nonneg_left _ (outputConst_nonneg d)
    refine hflip.trans (mul_le_mul ?_ ?_ (dpow_nonneg _ _) ?_)
    · linarith only [Cz4K_nonneg hd ε h]
    · exact dpow_mono_le (by omega) (mul_le_mul_of_nonneg_right (by linarith only [hlam]) (Nat.cast_nonneg _))
    · linarith only [Cz4K_nonneg hd ε h, CflipC_nonneg hd ε h]
  have hroute : ℓ.routes = [z] := by
    unfold ℓ rowShortLabel
    dsimp only
    rw [dif_neg hr]
    cases r.alt <;> rfl
  have hlen : ℓ.m0 = z.length := by simp [ShortLabel.m0,hroute,unionLen,routeE_card]
  by_cases hn : r.ch = .phys ∨ r.ch = .aux ∨ (r.ch = .mat ∧ e ∈ Qz)
  · have hnorm := altAgyR2.heatE_mat_norm_0 hd Q ε h p x h150 η a hbal hR hη z pm
    refine (hps.1 hn).trans ?_
    unfold coeff
    rw [mul_assoc, hlen]
    refine mul_le_mul_of_nonneg_left (hnorm.trans ?_) (outputConst_nonneg d)
    exact mul_le_mul_of_nonneg_right (by linarith only [CflipC_nonneg hd ε h]) (dpow_nonneg _ _)
  have hm : r.ch = .mat := (hch.resolve_left (fun hc => hn (.inl hc))).resolve_left
    (fun hc => hn (.inr (.inl hc)))
  have he : e ∉ Qz := fun h => hn (.inr (.inr ⟨hm,h⟩))
  rw [(hps.2 hm he).2 (fun h => hr ⟨hm,he,h⟩), norm_zero]
  exact mul_nonneg (coeff_nonneg hd ε h) (dpow_nonneg _ _)

theorem atDepth_node (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
    (I : IRec2 d) (r : RowD)
    (i : D6.Index d x.t) (n : ℕ)
    (hc : r.ch = .phys ∨ r.ch = .aux ∨ r.ch = .mat) (hn : (unitAtDepth L₀ p x w η I r i n none) ≠ 0) :
    ∃ z ∈ nodes (D8.T0D (D8.slot x w i n)), D8.arm x (D8.slot x w i n) z = some (D4.mainLeg r) := by
  by_contra! hno
  apply hn
  rcases hc with hc | hc | hc <;> simp only [unitAtDepth, hc, D8.layout] <;>
    exact sum_eq_zero fun z hz => if_neg (hno z hz)

theorem atDepth_channel (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
    (I : IRec2 d) (r : RowD)
    (i : D6.Index d x.t) (n : ℕ)
    (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hc : r.ch = .phys ∨ r.ch = .aux ∨ r.ch = .mat)
    (z : Pos (d - 1)) (hz : z ∈ nodes (D8.T0D (D8.slot x w i n)))
    (ha : D8.arm x (D8.slot x w i n) z = some (D4.mainLeg r)) :
    (unitAtDepth L₀ p x w η I r i n none) = channel hd Q ε h p x w η r (D8.slot x w i n) z (D8.status L₀ p x w (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) i) := by
  let S := (nodes (D8.T0D (D8.slot x w i n))).filter (fun v => D8.arm x (D8.slot x w i n) v = some (D4.mainLeg r))
  have he : (unitAtDepth L₀ p x w η I r i n none) = ∑ v ∈ S, channel hd Q ε h p x w η r (D8.slot x w i n) v (D8.status L₀ p x w (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) i) := by
    rcases hc with hc | hc | hc <;> simp only [unitAtDepth,hc,D8.layout,← sum_filter,S,channel]
  have hs : S = {z} := by
    have hzs : z ∈ S := mem_filter.mpr ⟨hz,ha⟩
    ext v
    rw [mem_singleton]
    exact ⟨fun h => card_le_one.mp (slot_arm_card_le_one hd x ht w hw i n (D4.mainLeg r)) v h z hzs,
      fun h => h.symm ▸ hzs⟩
  rw [he, hs, sum_singleton]

/-- A second leg in a genuine nonzero matrix label really is a terminal
of this cut, on the dart named by the input. -/
theorem remote (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
    (I : IRec2 d) (r : RowD)
    (i : D6.Index d x.t) (n : ℕ)
    (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hm : r.ch = .mat) {s : Fin d} (hs : P7K.S1.Geo.LegShape x w r.pos s r)
    (hn : (unitAtDepth L₀ p x w η I r i n none) ≠ 0) (z : Pos (d - 1)) (hz : z ∈ nodes (D8.T0D (D8.slot x w i n)))
    (ha : D8.arm x (D8.slot x w i n) z = some (D4.mainLeg r)) (b : List ℕ) (hb : r.legs[1]? = some b) :
    let e := D4.undart x (r.matIO.getD (0,0)).2
    e ∉ SC.Cover.incTags x.P.GS (D8.zVD (D8.slot x w i n) z) ∧
    ∃ γ ∈ D8.terminals x K₀ (D8.slot x w i n) none, D8.occEdgeD (D8.slot x w i n) γ = e ∧ D8.arm x (D8.slot x w i n) γ = r.legs[1]? := by
  have hr := hs.remote b hb _ (P7K.S1.Cut.arm_last x ha)
  refine ⟨hr, ?_⟩
  by_contra hno
  apply hn
  rw [atDepth_channel hd Q ε h p x w η I r i n ht hw (.inr (.inr hm)) z hz ha]
  unfold channel
  dsimp only
  rw [altAgyR2.heatE_mat_end_eq hd Q ε h p x η w r (D8.slot x w i n) (D8.status L₀ p x w (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) i) none (D8.terminals x K₀ (D8.slot x w i n) none) z]
  exact ((unitOutput_norm_le_parts hd Q ε h p x η r (D8.slot x w i n) (D8.terminals x K₀ (D8.slot x w i n) none) z (D8.status L₀ p x w (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) i)
    (altAgyR2.heatE_mat hd Q ε h p x w r (D8.slot x w i n) (D6.observed x L₀ p η).spin none (D8.terminals x K₀ (D8.slot x w i n) none) z)).2 hm hr).2 hno

include hd in
private lemma cut (w : Word d x.t) (i : D6.Index d x.t) (n : ℕ)
    (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (z : Pos (d - 1)) (hz : z ∈ nodes (D8.T0D (D8.slot x w i n))) :
    ∃ u, IsCut x.P.GS (d - 1 + 1) u (some ((D8.slot x w i n)).u) ((D8.slot x w i n)).c ∧
      Balanced 4 (D8.T0D (D8.slot x w i n)) ∧
      CompT11.IsRealize x.P.GS ((D8.slot x w i n)).u (D8.T0D (D8.slot x w i n)) (CompT11.layLab ((D8.slot x w i n)).c) := by
  have hnt := fun h => (show z ∉ (∅ : Finset (Pos (d - 1))) from notMem_empty _) <|
    (slot_nodes_empty_of_trivial hd x w i n h) ▸ hz
  have hn : n ≠ 0 := fun he => hnt (.inl he)
  cases hp : D6.physical x w i with
  | none => exact (hnt (.inr (.inl hp))).elim
  | some js =>
    obtain ⟨j,s⟩ := js
    cases hr : D4.slotRoot x w j s with
    | none => exact (hnt (.inr (.inr ⟨j,s,hp,.inl hr⟩))).elim
    | some u =>
      have h1 : D6.weight x w i (some (j,s)) ≠ 1 :=
        fun he => hnt (.inr (.inr ⟨j,s,hp,.inr he⟩))
      have hadj := (P15.chosen_adj x ht w hw (j,s) u hr (d6_physical_pos_le x w i hp)).1
      obtain ⟨_, hcut, _, hbal, hreal⟩ :=
        P7.altAgy.slot_geom x w hd i hp hr hadj h1 (n := n) (by omega)
      exact ⟨_, hcut, hbal, hreal⟩

private lemma channel_rho (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x) (r : RowD) (n : ℕ)
    (D : D8.SlotD x.V d) (z : Pos (d - 1))
    (pm : D8.Dart x → Bool) :
    channel hd Q ε h p x w η {r with rho := n} D z pm =
      channel hd Q ε h p x w η r D z pm := by
  simp only [channel, D8.endpoint, D8.successor, unitOutput]

private lemma label_rho (r : RowD) (n : ℕ)
    (D : D8.SlotD x.V d) (z : Pos (d - 1)) :
    rowShortLabel hd Q ε h p x D {r with rho := n} z =
      rowShortLabel hd Q ε h p x D r z := by
  simp only [rowShortLabel]

theorem atDepth_le (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
    (I : IRec2 d) (r : RowD)
    (i : D6.Index d x.t) (n : ℕ)
    (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hη : η.1 ∈ indepSets x.P.G x.P.S) (rx : RowX d)
    (hc : r.ch = .phys ∨ r.ch = .aux ∨ r.ch = .mat)
    (z : Pos (d - 1)) (hz : z ∈ nodes (D8.T0D (D8.slot x w i n)))
    (ha : D8.arm x (D8.slot x w i n) z = some (D4.mainLeg r)) :
    ‖(unitAtDepth L₀ p x w η I r i n none)‖ ≤ coeff hd ε h * dpow (d - 1) ((1 - λ₀) *
      ((rowShortLabel hd Q ε h p x (D8.slot x w i n) r z).m0 : ℝ)) := by
  rw [atDepth_channel hd Q ε h p x w η I r i n ht hw hc z hz ha]
  obtain ⟨_, hcut, hbal, hreal⟩ := cut hd x w i n ht hw z hz
  have hval := channel_le hd Q ε h p x η ⟨w,I,({r with rho := n},rx),i⟩
    hc hbal hreal hcut hη z (D8.status L₀ p x w (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) i)
  change ‖channel hd Q ε h p x w η {r with rho := n} (D8.slot x w i n) z (D8.status L₀ p x w (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) i)‖ ≤ coeff hd ε h *
    dpow (d-1) ((1-λ₀) * ((rowShortLabel hd Q ε h p x (D8.slot x w i n) {r with rho := n} z).m0 : ℝ)) at hval
  rw [channel_rho, label_rho] at hval
  exact hval


end Joint

section Window

open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Proj SCShort P16 altAgy altAgyR2
open private altAgy.shortAt_false_self altAgy.tfeas_of_realize_indep'
  altAgy.max_le_unionLen_pair from CritFPTAS.CA1V2_P16_alt_agy_OptShortGeom
open private altAgyR2.heatE_mat altAgyR2.heatE_mat_end_eq from CritFPTAS.CA1V2_P16_alt_agyR2_Z4Mat

open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 1400

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "K₀" => (D6.Grid L₀ p x)
local notation "λ₀" => (epsZ8 hd ε)
local notation "β₀" => (D0.beta hd ε)
set_option quotPrecheck false in
local notation "B₀" => (4 * ((D0.layout hd ε).Bbuf : ℝ) + ((D0.layout hd ε).Lblk : ℝ) + 5)

def window : ℝ := D0.reserve hd ε h * Real.exp (Real.log d / 2 * B₀)

theorem reserve_le_window : D0.reserve hd ε h ≤ window hd ε h :=
  le_mul_of_one_le_right (D0.reserve_pos hd h).le (Real.one_le_exp (by
    have := ConcreteCA1.L.log_pos_of_two_le hd
    positivity))

theorem window_pos : 0 < window hd ε h :=
  (D0.reserve_pos hd h).trans_le (reserve_le_window hd ε h)

/-- A K6 switch estimate using only the length of the switching arm. -/
theorem heat_window (D : D8.SlotD x.V d)
    (hbal : Probe2Layout.PTree.Balanced 4 (D8.T0D D))
    (hR : CompT11.IsRealize x.P.GS D.u (D8.T0D D) (CompT11.layLab D.c))
    (pins : D8.Mask d) {σ : Finset x.V} (hσ : σ ∈ indepSets x.P.G x.P.S)
    (g0 : ℕ) (z : SC.Proj.Pos (d - 1)) (pm : D8.Dart x → Bool) :
    ‖altAgy.heatCoef hd Q ε h p x D none pins σ (some g0) z pm -
      altAgy.heatCoef hd Q ε h p x D none pins σ none z pm‖ ≤
      window hd ε h * Real.exp (-(Real.log d / 4 * (g0 : ℝ))) := by
  have hk6 := (D0.proj6 hd ε h).choose_spec.2
  have hC6 : (D0.proj6 hd ε h).choose ≤ D0.reserve hd ε h := altAgyR2.proj6_const_le_reserve hd ε h
  have hStop : SC.Proj.StopOK (K₀).Lblk (K₀).bblk (D8.T0D D) (fun _ => false) := by
    intro r hr; simp at hr
  let st := D8.marks x D (pins ∪ D8.terminals x K₀ D none)
    (fun e => if e.2 = D8.zVD D z then false else pm e)
  have hfeas : SC.Proj.TFeas (SC.Proj.actT (K₀).bblk (D8.T0D D) (fun _ => false) st)
      (decide (D.u ∈ σ)) (D8.sigTD D σ) := by
    rw [SC.Proj.actT, altAgy.shortAt_false_self]
    exact altAgy.tfeas_of_realize_indep' x D hR st hσ
  have hL_eq : (K₀).Lblk = D0.len d (D0.small hd ε) := rfl
  have hb_eq : (K₀).bblk = ConcreteCA1.L.bblkT d (D0.small hd ε) := rfl
  have hB_eq : (K₀).Bbuf = (D0.layout hd ε).Bbuf := rfl
  have hL_eq' : (K₀).Lblk = (D0.layout hd ε).Lblk := rfl
  have hω_eq : (K₀).omegaK4 = ConcreteCA1.L.omegaT d (D0.early hd ε) := rfl
  have hα_half := alphaK5T_ge_half hd ε h
  have hω_half := one_sub_omegaT_ge_half hd ε
  have hlog := ConcreteCA1.L.log_pos_of_two_le hd
  have hd_eq : (d - 1 + 1 : ℕ) = d := by omega
  have hRHS_nn := mul_nonneg (window_pos hd ε h).le (Real.exp_pos (-(Real.log d / 4 * (g0 : ℝ)))).le
  have hpay (l : ℕ) (hl : (g0 : ℝ) / 2 - B₀ ≤ (l : ℝ)) :
      (D0.proj6 hd ε h).choose * dpow (d-1) (ConcreteCA1.L.alphaK5T d (D0.small hd ε) * (l : ℝ)) ≤
      window hd ε h * Real.exp (-(Real.log d / 4 * (g0 : ℝ))) := by
    unfold window
    rw [mul_assoc (D0.reserve hd ε h)]
    refine mul_le_mul hC6 ?_ (dpow_nonneg _ _) (D0.reserve_pos hd h).le
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    unfold dpow
    rw [hd_eq, Real.rpow_def_of_pos hd0, ← Real.exp_add, Real.exp_le_exp]
    have hmul := mul_le_mul_of_nonneg_right hα_half (Nat.cast_nonneg (α := ℝ) l)
    have hk : (g0 : ℝ) / 4 - B₀ / 2 ≤ ConcreteCA1.L.alphaK5T d (D0.small hd ε) * (l : ℝ) := by
      linarith only [hmul,hl]
    linarith only [mul_le_mul_of_nonneg_left hk hlog.le]
  -- Rewrite the norm of the difference of two real `z4KOrig` values
  unfold altAgy.heatCoef
  dsimp only [SCShort.z4KOrig]
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  unfold SC.Proj.k4C
  have hfalse : (fun _ : SC.Proj.Pos (d - 1) => (false : Bool) = true) = fun _ => False := by
    funext _; simp
  cases hc : SC.Phi.K4.k4case2 (K₀).Lblk (K₀).bblk (K₀).Bbuf (K₀).omegaK4 g0
      (D8.T0D D) D.J (fun _ => False) with
  | b | d =>
    simp only [sub_self, abs_zero]
    exact hRHS_nn
  | a =>
    -- Case `a`: `la Lblk (lamK ω g0 Bbuf) = 0`, so `(1 - ω) * g0 < 4 * Bbuf + Lblk + 5`,
    -- giving `g0 ≤ 2 * (4 * Bbuf + Lblk + 5)`.
    have hla0 : Probe2Layout.la (K₀).Lblk (Probe2Layout.lamK (K₀).omegaK4 g0 (K₀).Bbuf) = 0 := by
      unfold SC.Phi.K4.k4case2 at hc
      dsimp only at hc
      split_ifs at hc with h0
      exact h0
    have hg0_bd : (g0 : ℝ) ≤ 2 * (4 * ((D0.layout hd ε).Bbuf : ℝ) + ((D0.layout hd ε).Lblk : ℝ) + 5) := by
      have hL1 : 1 ≤ (K₀).Lblk := by
        rw [hL_eq]; unfold D0.len; exact le_trans (by decide : 1 ≤ 8) (le_max_left _ _)
      have hlam_lt : Probe2Layout.lamK (K₀).omegaK4 g0 (K₀).Bbuf < 1 + ((K₀).Lblk : ℝ) := by
        by_contra hge
        push Not at hge
        have h1 : 1 ≤ Probe2Layout.lamK (K₀).omegaK4 g0 (K₀).Bbuf := by
          have : (1 : ℝ) ≤ ((K₀).Lblk : ℝ) := by exact_mod_cast hL1
          linarith
        have hfl : 1 ≤ ⌊(Probe2Layout.lamK (K₀).omegaK4 g0 (K₀).Bbuf - 1) / ((K₀).Lblk : ℝ)⌋₊ := by
          rw [Nat.one_le_floor_iff, one_le_div (by exact_mod_cast hL1 : (0 : ℝ) < (K₀).Lblk)]
          linarith
        have hpos : 0 < Probe2Layout.la (K₀).Lblk (Probe2Layout.lamK (K₀).omegaK4 g0 (K₀).Bbuf) := by
          unfold Probe2Layout.la; exact Nat.mul_pos hL1 hfl
        omega
      unfold Probe2Layout.lamK at hlam_lt
      rw [hB_eq, hL_eq', hω_eq] at hlam_lt
      nlinarith
    simp only [zero_sub, abs_neg]
    have h1 := hk6.1 (D8.T0D D) hbal (fun _ => false) hStop st (decide (D.u ∈ σ))
      (D8.sigTD D σ) hfeas z
    simp only [SC.Proj.actT, altAgy.shortAt_false_self, hL_eq, hb_eq] at h1 ⊢
    exact h1.trans (hpay z.length (by linarith [Nat.cast_nonneg (α := ℝ) z.length]))
  | c =>
    -- Case `c`: apply `D0.proj6.2.2.1.2` (`unionLen [z, a] ≥ max z.length a.length`).
    set a := SC.Proj.k4a (K₀).Lblk (K₀).Bbuf (K₀).omegaK4 g0 D.J
    have hsw := (hk6.2.2.1 (D8.T0D D) hbal (fun _ => false) hStop st (decide (D.u ∈ σ))
      (D8.sigTD D σ) hfeas (K₀).Bbuf (K₀).omegaK4 g0 D.J
      (by rw [hfalse]; exact hc) z).2
    simp only [SC.Proj.actT, altAgy.shortAt_false_self, hL_eq, hb_eq] at hsw ⊢
    -- Lower bound `a.length = la Lblk (lamK ω g0 Bbuf)` in terms of `g0`:
    have hla_ne : Probe2Layout.la (K₀).Lblk (Probe2Layout.lamK (K₀).omegaK4 g0 (K₀).Bbuf) ≠ 0 :=
      SC.Phi.K4.k4case2_pos (by rw [hc]; decide)
    have hL1 : 1 ≤ (K₀).Lblk := by
      rw [hL_eq]; unfold D0.len; exact le_trans (by decide : 1 ≤ 8) (le_max_left _ _)
    have hlam1 : 1 ≤ Probe2Layout.lamK (K₀).omegaK4 g0 (K₀).Bbuf := by
      by_contra hlt
      push Not at hlt
      have hfl0 : ⌊(Probe2Layout.lamK (K₀).omegaK4 g0 (K₀).Bbuf - 1) / ((K₀).Lblk : ℝ)⌋₊ = 0 :=
        Nat.floor_eq_zero.mpr (by
          have : (0 : ℝ) < (K₀).Lblk := by exact_mod_cast hL1
          exact (div_lt_one this).mpr (by linarith))
      exact hla_ne (by unfold Probe2Layout.la; rw [hfl0, mul_zero])
    have hal_eq : a.length = Probe2Layout.la (K₀).Lblk (Probe2Layout.lamK (K₀).omegaK4 g0 (K₀).Bbuf) := by
      simp [a, SC.Proj.k4a, SC.Phi.K4.chainPath]
    have ha_ge : Probe2Layout.lamK (K₀).omegaK4 g0 (K₀).Bbuf - (1 + ((K₀).Lblk : ℝ)) ≤ (a.length : ℝ) := by
      have hsp := (Probe2Layout.la_spec hL1 hlam1).2
      rw [hal_eq]
      unfold Probe2Layout.la at hsp ⊢
      push_cast at hsp ⊢
      linarith
    have ha_ge' : (1 / 2 : ℝ) * (g0 : ℝ) -
        (4 * ((D0.layout hd ε).Bbuf : ℝ) + ((D0.layout hd ε).Lblk : ℝ) + 5) ≤ (a.length : ℝ) := by
      unfold Probe2Layout.lamK at ha_ge
      rw [hB_eq, hL_eq', hω_eq] at ha_ge
      nlinarith [Nat.cast_nonneg (α := ℝ) g0]
    have hmax : (a.length : ℝ) ≤ (unionLen [z,a] : ℝ) := by
      exact_mod_cast (le_max_right _ _).trans (altAgy.max_le_unionLen_pair z a)
    have hfin := hpay (unionLen [z,a]) (by linarith only [ha_ge', hmax])
    refine le_trans ?_ hfin
    simpa only [a, hL_eq] using hsw

/-- The same estimate after the spin sign and all matrix factors. -/
theorem channel_window (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
    (hη : η.1 ∈ indepSets x.P.G x.P.S) (r : RowD) (D : D8.SlotD x.V d)
    (hbal : Probe2Layout.PTree.Balanced 4 (D8.T0D D))
    (hR : CompT11.IsRealize x.P.GS D.u (D8.T0D D) (CompT11.layLab D.c))
    (z : Pos (d - 1)) (pm : D8.Dart x → Bool) :
    ‖channel hd Q ε h p x w η r D z pm‖ ≤
      outputConst d * (window hd ε h * Real.exp (-(Real.log d / 4 * ((r.alt.map Prod.fst).getD 0 : ℝ)))) := by
  let pins := D8.terminals x K₀ D none
  let b := decide (D.u ∈ η.1)
  let τ := D8.sigTD D η.1
  have htr : ‖(SC.Proj.trD b τ z : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact altAgy.trD_abs_le_one (by omega) b τ z
  unfold channel
  dsimp only
  rw [altAgyR2.heatE_mat_end_eq hd Q ε h p x η w r D pm none pins z]
  refine unitOutput_norm_le hd Q ε h p x η r D pins z pm
    (altAgyR2.heatE_mat hd Q ε h p x w r D (D6.observed x L₀ p η).spin none pins z)
    (mul_nonneg (window_pos hd ε h).le (Real.exp_pos _).le) ?_
  intro pm'
  have he (g : Option ℕ) :
      D8.heat x K₀ D none pins (D6.observed x L₀ p η).spin g z pm' =
        altAgy.heatCoef hd Q ε h p x D none pins η.1 g z pm' * (trD b τ z : ℂ) := rfl
  unfold altAgyR2.heatE_mat
  cases ha : r.alt with
  | none =>
    simp only [Option.map_none, Option.getD_none, Nat.cast_zero, mul_zero, neg_zero,
      Real.exp_zero, mul_one]
    rw [he, norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) htr).trans ?_
    refine (heatCoef_none_le_k6 hd Q ε h p x D hbal hR pins hη none z pm').trans ?_
    refine le_trans ?_ (reserve_le_window hd ε h)
    refine mul_le_of_le_one_right (D0.reserve_pos hd h).le ?_
    have hα : 0 ≤ ConcreteCA1.L.alphaK5T d (D0.small hd ε) :=
      by linarith only [alphaK5T_ge_half hd ε h]
    have hdp := dpow_mono_le (n := d-1) (by omega)
      (mul_nonneg hα (Nat.cast_nonneg (α := ℝ) z.length))
    simpa [dpow] using hdp
  | some t =>
    obtain ⟨g,sgn⟩ := t
    dsimp only
    split
    · simp only [he, ← sub_mul]
      split <;> simp only [norm_neg,norm_mul] <;>
        exact (mul_le_of_le_one_right (norm_nonneg _) htr).trans
          (heat_window hd Q ε h p x D hbal hR pins hη g z pm')
    · rw [norm_zero]
      exact mul_nonneg (window_pos hd ε h).le (Real.exp_pos _).le

def price : ℝ := coeff hd ε h + outputConst d * window hd ε h

theorem price_nonneg : 0 ≤ price hd ε h :=
  add_nonneg (coeff_nonneg hd ε h) (mul_nonneg (outputConst_nonneg d) (window_pos hd ε h).le)

def weight (l k : ℕ) : ℝ :=
  price hd ε h * dpow (d-1) (l : ℝ) * Real.exp (17 * β₀ * l) * Real.exp (-(4 * β₀ * k))

theorem weight_nonneg (l k : ℕ) : 0 ≤ weight hd ε h l k :=
  mul_nonneg (mul_nonneg (mul_nonneg (price_nonneg hd ε h) (dpow_nonneg _ _))
    (Real.exp_pos _).le) (Real.exp_pos _).le

/-- If the window is at most four times the joint length, its price fits in
the length loss. Beyond that point the K6 estimate is stronger. -/
theorem combine (y : ℝ) (l k : ℕ)
    (hy : y ≤ coeff hd ε h * dpow (d-1) ((1 - λ₀) * (l : ℝ)))
    (hw : y ≤ outputConst d * (window hd ε h * Real.exp (-(Real.log d / 4 * (k : ℝ))))) :
    y ≤ weight hd ε h l k := by
  have hb := D0.beta_pos hd h
  have hl := ConcreteCA1.L.log_pos_of_two_le hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have he : (d - 1 + 1 : ℕ) = d := by omega
  have hsmall : λ₀ * Real.log d ≤ β₀ := by
    have hq := epsZ8_le_decRate_half hd ε
    unfold decRate at hq
    have h1 := (le_div_iff₀ (by positivity : 0 < 4 * Real.log d)).mp
      (show 2 * λ₀ ≤ β₀ / (4 * Real.log d) by linarith only [hq])
    linarith only [h1, hb]
  unfold weight dpow
  rw [he, Real.rpow_def_of_pos hd0, mul_assoc (price hd ε h) _ _, mul_assoc (price hd ε h) _ _,
    ← Real.exp_add, ← Real.exp_add]
  by_cases hkl : (k : ℝ) ≤ 4 * (l : ℝ)
  · unfold dpow at hy
    rw [he, Real.rpow_def_of_pos hd0] at hy
    refine hy.trans (mul_le_mul (le_add_of_nonneg_right
      (mul_nonneg (outputConst_nonneg d) (window_pos hd ε h).le)) ?_ (Real.exp_pos _).le
      (price_nonneg hd ε h))
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left hkl hb.le,
      mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg (α := ℝ) l)]
  rw [← mul_assoc] at hw
  refine hw.trans (mul_le_mul (le_add_of_nonneg_left (coeff_nonneg hd ε h))
    ?_ (Real.exp_pos _).le (price_nonneg hd ε h))
  apply Real.exp_le_exp.mpr
  have hh : 0 ≤ Real.log d / 4 - 4 * β₀ := by linarith only [hl, beta_le_tiny_log hd ε h]
  linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge hkl) hh,
    mul_nonneg hb.le (Nat.cast_nonneg (α := ℝ) l)]

theorem atDepth_weight (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
    (I : IRec2 d) (r : RowD)
    (i : D6.Index d x.t) (n : ℕ) (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hη : η.1 ∈ indepSets x.P.G x.P.S) (rx : RowX d)
    (hc : r.ch = .phys ∨ r.ch = .aux ∨ r.ch = .mat)
    (z : Pos (d - 1)) (hz : z ∈ nodes (D8.T0D (D8.slot x w i n)))
    (ha : D8.arm x (D8.slot x w i n) z = some (D4.mainLeg r)) :
    ‖unitAtDepth L₀ p x w η I r i n none‖ ≤
      weight hd ε h (rowShortLabel hd Q ε h p x (D8.slot x w i n) r z).m0 ((r.alt.map Prod.fst).getD 0) := by
  refine combine hd ε h _ _ _ (atDepth_le hd Q ε h p x w η I r i n ht hw hη rx hc z hz ha) ?_
  rw [atDepth_channel hd Q ε h p x w η I r i n ht hw hc z hz ha]
  obtain ⟨_, _, hbal, hreal⟩ := cut hd x w i n ht hw z hz
  exact channel_window hd Q ε h p x w η hη r (D8.slot x w i n) hbal hreal z _

theorem static_depth (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
    (I : IRec2 d) (r : RowD)
    (i : D6.Index d x.t)
    (hc : r.ch = .phys ∨ r.ch = .aux ∨ r.ch = .mat) (hs : r.term = .static) :
    ∃ n : ℕ, unitBefore L₀ p x w η I r i = unitAtDepth L₀ p x w η I r i n none := by
  rcases hc with hc | hc | hc <;>
    simp only [unitBefore, hc, hs, if_true, SC.KID.RowSplitKind.termVal] <;>
    split_ifs <;> exact ⟨_,rfl⟩

/-- Every nonzero static row picks out an actual undeformed slot, a depth,
and a node. Its bound charges the union of both arms and the switch window. -/
theorem static_weight (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
    (I : IRec2 d) (r : RowD)
    (i : D6.Index d x.t) (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hη : η.1 ∈ indepSets x.P.G x.P.S) (rx : RowX d)
    (hc : r.ch = .phys ∨ r.ch = .aux ∨ r.ch = .mat) (hs : r.term = .static)
    (hn : unitBefore L₀ p x w η I r i ≠ 0) :
    ∃ (n : ℕ) (z : Pos (d-1)), z ∈ nodes (D8.T0D (D8.slot x w i n)) ∧
      D8.arm x (D8.slot x w i n) z = some (D4.mainLeg r) ∧
      unitBefore L₀ p x w η I r i = unitAtDepth L₀ p x w η I r i n none ∧
      ‖unitBefore L₀ p x w η I r i‖ ≤
        weight hd ε h (rowShortLabel hd Q ε h p x (D8.slot x w i n) r z).m0 ((r.alt.map Prod.fst).getD 0) := by
  obtain ⟨n,he⟩ := static_depth hd Q ε h p x w η I r i hc hs
  rw [he] at hn
  obtain ⟨z,hz,ha⟩ := atDepth_node hd Q ε h p x w η I r i n hc hn
  refine ⟨n,z,hz,ha,he,?_⟩
  rw [he]
  exact atDepth_weight hd Q ε h p x w η I r i n ht hw hη rx hc z hz ha

end Window

section Low


open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words ConcreteD SC.Proj
open P16 altAgy altAgy.ShiftedN15 altAgyR2 SCStops Terminal
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 280000
set_option maxRecDepth 1400

section Screen
variable {Ω ι Λ Y Ex P K : Type} [Fintype Λ] (X : Sys Ω ι Λ Y Ex P K)
  (i : ι) (M N CB m : ℕ)

theorem low_pick (β : ℝ) (hm : m ∈ X.sizes) (ℓ : ℕ) (A : ℕ → ℂ) :
    ∃ n : ℕ, ‖(SC.KID.RowSplitKind.u2 A (X.rho i) (X.S i) ℓ (Ng M N (gOf CB m))
      (X.R i)).termVal 0 .u2lo‖ ≤ ‖A n‖ * Real.exp (β * m) * X.dlo CB M N β i := by
  let S : Finset ℕ := {X.rho i, X.S i, ℓ}
  obtain ⟨n,_,hn⟩ := exists_max_image S (fun l => ‖A l‖) ⟨ℓ,by simp [S]⟩
  let A' := fun l => if l ∈ S then A l else 0
  have hA (l : ℕ) : ‖A' l‖ ≤ ‖A n‖ := by
    dsimp only [A']
    split
    · exact hn _ (by assumption)
    · rw [norm_zero]
      exact norm_nonneg _
  refine ⟨n,?_⟩
  have hv := low_le X i M N CB m β hm ℓ A' hA
  simpa [SC.KID.RowSplitKind.termVal,A',S] using hv
end Screen

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "D" => (D6.observed x L₀ p η)
local notation "α₀" => (auxSrc hd Q ε h x w (D6.Draw.status D))
set_option quotPrecheck false in
local notation "X₀" => (shSys hd Q ε h x (D0.layout hd ε).Dc (x.t + 2 * Fintype.card x.V + 4) w (D6.Draw.status D))
local notation "A₀" => (D6.actual x w L₀ (D6.Draw.status D))
local notation "Y₀" => (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x))

theorem low_depth (hw : (x.P.bareRun w).isSome)
    (I : IRec2 d) (r : RowD)
    (hch : r.ch = .phys ∨ r.ch = .aux ∨ r.ch = .mat) (hterm : r.term = .u2lo)
    (i : (α₀).ι) (a : D6.Label d) (ha : D6.physical x w i.1 = some a) (hpos : r.pos = a.1)
    (hsz : size r ≤ x.t + 2 * Fintype.card x.V + 4)
    (hn : unitBefore L₀ p x w η I r i.1 ≠ 0) :
    ∃ n : ℕ, unitAtDepth L₀ p x w η I r i.1 n none ≠ 0 ∧
      ‖unitBefore L₀ p x w η I r i.1‖ ≤ ‖unitAtDepth L₀ p x w η I r i.1 n none‖ *
        Real.exp (D0.beta hd ε * size r) * (X₀).dlo 3 (D0.stopSlope hd) (Nst_sh hd ε) (D0.beta hd ε) i := by
  let A := fun n => unitAtDepth L₀ p x w η I r i.1 n none
  let g := gOf 3 (size r)
  let ℓ := D8.first L₀ p x w Y₀ i.1 g ((A₀).F.R i.1) (g + (L₀).block.Dc)
  have hc : unitBefore L₀ p x w η I r i.1 =
      if (A₀).short i.1 then 0 else
        (SC.KID.RowSplitKind.u2 A (D6.cap x w L₀ A₀ i.1)
          ((min ((A₀).F.R i.1 : ℕ∞) (Geo3.capHi x.P.GS (D6.vertex x w) (L₀).Cm r.pos)).toNat)
          ℓ (D4.lowRange L₀ r) ((A₀).F.R i.1)).termVal 0 .u2lo := by
    rcases hch with he | he | he <;>
      simp only [unitBefore, he, hterm, reduceCtorEq, ↓reduceIte] <;> rfl
  have hh : ¬ (A₀).short i.1 = true := by
    intro hs
    exact hn (hc.trans (if_pos hs))
  rw [if_neg hh, row_rho hd Q ε h p x w η hw i a ha, row_S hd Q ε h p x w η hw i a ha r hpos,
    row_R hd Q ε h p x w η i a ha, lowRange_eq hd Q ε h r] at hc
  obtain ⟨n,hl⟩ := low_pick X₀ i (D0.stopSlope hd) (Nst_sh hd ε) 3 (size r) (D0.beta hd ε)
    (mem_sizes hd Q ε h p x w η i r hsz) ℓ A
  rw [← hc] at hl
  refine ⟨n,?_,hl⟩
  intro he
  change A n = 0 at he
  rw [he, norm_zero, zero_mul, zero_mul] at hl
  exact (not_lt_of_ge hl) (norm_pos_iff.mpr hn)

theorem low_weight (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hη : η.1 ∈ indepSets x.P.G x.P.S) (I : IRec2 d) (r : RowD)
    (hch : r.ch = .phys ∨ r.ch = .aux ∨ r.ch = .mat) (hterm : r.term = .u2lo)
    (rx : RowX d) (i : (α₀).ι) (a : D6.Label d) (ha : D6.physical x w i.1 = some a) (hpos : r.pos = a.1)
    (hsz : size r ≤ x.t + 2 * Fintype.card x.V + 4)
    (hn : unitBefore L₀ p x w η I r i.1 ≠ 0) :
    ∃ (n : ℕ) (z : Pos (d-1)), z ∈ nodes (D8.T0D (D8.slot x w i.1 n)) ∧
      D8.arm x (D8.slot x w i.1 n) z = some (D4.mainLeg r) ∧
      unitAtDepth L₀ p x w η I r i.1 n none ≠ 0 ∧
      ‖unitBefore L₀ p x w η I r i.1‖ ≤
        weight hd ε h (rowShortLabel hd Q ε h p x (D8.slot x w i.1 n) r z).m0
          ((r.alt.map Prod.fst).getD 0) *
        Real.exp (D0.beta hd ε * size r) * (X₀).dlo 3 (D0.stopSlope hd) (Nst_sh hd ε) (D0.beta hd ε) i := by
  obtain ⟨n,hne,hb⟩ := low_depth hd Q ε h p x w η hw I r hch hterm i a ha hpos hsz hn
  obtain ⟨z,hz,ha'⟩ := atDepth_node hd Q ε h p x w η I r i.1 n hch hne
  refine ⟨n,z,hz,ha',hne,hb.trans ?_⟩
  have hdlo : 0 ≤ (X₀).dlo 3 (D0.stopSlope hd) (Nst_sh hd ε) (D0.beta hd ε) i :=
    mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (atDepth_weight hd Q ε h p x w η I r i.1 n ht hw hη rx hch z hz ha') (Real.exp_pos _).le) hdlo

end Low

section Tilt


open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words ConcreteD SC.Proj
open P16 altAgy altAgy.ShiftedN15 altAgyR2 SCStops Terminal P16K
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1400

variable {d m : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)
local notation "s₀" => (D0.small hd ε)
local notation "ν₀" => (D0.tube hd ε h)
local notation "δ₀" => (δK hd ε h)
local notation "β₀" => (D0.beta hd ε)
local notation "M₀" => (D0.stopSlope hd)
local notation "N₀" => (Nst_sh hd ε)

def charge (r : RowD) : ℝ :=
  ν₀ * ((r.kappa + 1 : ℕ) : ℝ) +
    δ₀ * ((r.suppWin.card + 1 : ℕ) : ℝ) + 4 * s₀ * ((size r + 5 : ℕ) : ℝ)

include h in
private theorem slope_pay : (6 + (M₀ : ℝ)) * s₀ ≤ β₀ := by
  have hb := D0.beta_pos hd h
  have hc : (0 : ℝ) < D0.cap hd ε :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 97) (D0.cap_ge hd ε))
  have hl := ConcreteCA1.L.log_pos_of_two_le hd
  have hm := D0.upperB_lt hd h
  unfold D0.upperB at hm
  rw [div_mul_eq_mul_div, div_lt_iff₀ hc] at hm
  have hf : β₀ ≤ 3 * Real.log d := by linarith only [hl, beta_le_tiny_log hd ε h]
  have hle : (M₀ : ℝ) ≤ D0.cap hd ε := by
    apply le_of_mul_le_mul_left _ (show 0 < 3 * Real.log d by positivity)
    exact hm.le.trans (mul_le_mul_of_nonneg_right hf hc.le)
  unfold D0.small
  rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm β₀]
  exact mul_le_mul_of_nonneg_right (by linarith only [hle,hc]) hb.le

theorem charge_le (Q : Quadrature d m) (r : RowD)
    (ht : r.term = .static ∨ r.term = .u2lo ∧ r.qry = D4.lowRange (plan hd Q ε h) r) :
    charge hd ε h r ≤ β₀ * ((size r + 5 : ℕ) : ℝ) + s₀ * N₀ := by
  let k := size r + 5
  have hw : r.suppWin.card + 1 ≤ k := by
    unfold k size
    cases ha : r.alt <;> simp [RowD.suppWin,ha,Nat.card_Icc] <;> omega
  have hκ : r.kappa + 1 ≤ k + (M₀ * k + N₀) := by
    have hr : D4.lowRange (plan hd Q ε h) r = M₀ * k + N₀ := by
      rw [lowRange_eq hd Q ε h r]
      unfold Ng gOf k
      rw [show 1 + (1 + size r + 3) = size r + 5 by omega]
    rcases ht with ht | ⟨ht,hq⟩
    · refine le_trans ?_ (Nat.le_add_right k _)
      unfold k size
      cases ha : r.alt <;> simp [RowD.kappa,ha,ht] <;> omega
    · rw [← hr, ← hq]
      unfold k size
      cases ha : r.alt <;> simp [RowD.kappa,ha,ht] <;> omega
  have hs := D0.small_pos hd h
  have hν : ν₀ ≤ s₀ := by linarith only [tube_le_small_div_16 hd ε h,hs]
  have hδ : δ₀ ≤ s₀ := D0.etaE_le_small hd ε h (D0.tolerance hd ε h)
  have hb := mul_le_mul hν (Nat.cast_le (α:=ℝ) |>.mpr hκ) (by positivity) hs.le
  have ha := mul_le_mul hδ (Nat.cast_le (α:=ℝ) |>.mpr hw) (by positivity) hs.le
  unfold charge
  refine (add_le_add (add_le_add hb ha) (le_refl _)).trans ?_
  change _ ≤ β₀ * (k : ℝ) + s₀ * N₀
  dsimp only [k]
  push_cast
  have hp := mul_le_mul_of_nonneg_right (slope_pay hd ε h) (Nat.cast_nonneg (α:=ℝ) k)
  dsimp only [k] at hp
  push_cast at hp
  linarith only [hp]

def total : ℝ := price hd ε h * d * Real.exp (5 * β₀ + s₀ * N₀)

def paid (l k : ℕ) : ℝ :=
  total hd ε h * dpow (d-1) (l : ℝ) * Real.exp (19 * β₀ * l - 2 * β₀ * k)

/-- Inserting the pivot edge gives length `l + 1`. The same inequality
covers a static row by dropping the nonnegative low gate cost. -/
theorem pay (Q : Quadrature d m) (r : RowD) (l : ℕ)
    (ht : r.term = .static ∨ r.term = .u2lo ∧ r.qry = D4.lowRange (plan hd Q ε h) r)
    (hl : r.traj ≤ l + 1) :
    weight hd ε h l ((r.alt.map Prod.fst).getD 0) *
      Real.exp (β₀ * size r) * Real.exp (charge hd ε h r) ≤
      paid hd ε h (l+1) ((r.alt.map Prod.fst).getD 0) := by
  let k := (r.alt.map Prod.fst).getD 0
  have hb := D0.beta_pos hd h
  have hz : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hw : (r.traj : ℝ) ≤ (l : ℝ) + 1 := by exact_mod_cast hl
  have he := charge_le hd ε h Q r ht
  change charge hd ε h r ≤ β₀ * ((r.traj + k + 5 : ℕ) : ℝ) + s₀ * N₀ at he
  push_cast at he
  have hprice : dpow (d-1) (l : ℝ) = (d : ℝ) * dpow (d-1) ((l+1 : ℕ) : ℝ) := by
    unfold dpow
    rw [show d - 1 + 1 = d by omega, Nat.cast_add, Nat.cast_one,
      Real.rpow_def_of_pos hz, Real.rpow_def_of_pos hz, ← Real.exp_log hz]
    rw [Real.log_exp, ← Real.exp_add]
    congr 1
    ring
  have h0 : 0 ≤ price hd ε h * d * dpow (d-1) ((l+1 : ℕ) : ℝ) :=
    mul_nonneg (mul_nonneg (price_nonneg hd ε h) hz.le) (dpow_nonneg _ _)
  unfold weight paid total
  rw [hprice]
  calc
    _ = (price hd ε h * d * dpow (d-1) ((l+1 : ℕ) : ℝ)) *
        Real.exp (17 * β₀ * l + -(4 * β₀ * k) + β₀ * size r + charge hd ε h r) := by
          simp only [Real.exp_add, k]
          ring
    _ ≤ (price hd ε h * d * dpow (d-1) ((l+1 : ℕ) : ℝ)) *
        Real.exp (5 * β₀ + s₀ * N₀ + (19 * β₀ * ((l+1 : ℕ) : ℝ) - 2 * β₀ * k)) := by
          apply mul_le_mul_of_nonneg_left _ h0
          apply Real.exp_le_exp.mpr
          change 17 * β₀ * l + -(4 * β₀ * k) + β₀ * ((r.traj + k : ℕ) : ℝ) + charge hd ε h r ≤ _
          push_cast
          linarith only [hb,he,mul_le_mul_of_nonneg_left hw hb.le]
    _ = _ := by rw [Real.exp_add (5 * β₀ + _)]; dsimp only [k]; ring

theorem paid_nonneg (l k : ℕ) : 0 ≤ paid hd ε h l k :=
  mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (price_nonneg hd ε h) (Nat.cast_nonneg _))
    (Real.exp_pos _).le) (dpow_nonneg _ _)) (Real.exp_pos _).le

include h in
theorem loss_le : 19 * β₀ ≤ D0.gain hd ε / 3 := by
  have hb : β₀ ≤ D0.gain hd ε / 64 := min_le_right _ _
  linarith only [hb, D0.beta_pos hd h]

end Tilt

end CritFPTAS.CA1V2J.P16.P16K3.MatJoint
end
