import CritFPTAS.CA1V2_P16K3_ReqUniform
import CritFPTAS.CA1V2_P7K_S1_1b
import CritFPTAS.CA1V2_P16K3_ReqLayout
import CritFPTAS.CA1V2_P16K3_ShortMenu
import CritFPTAS.CA1V2_P16K3_ReqStop
import CritFPTAS.CA1V2_P16_alt_agyR2_Z4Col
import CritFPTAS.CA1V2_P7_Ordinary
import CritFPTAS.CA1V2_P16K3_TermHigh
import CritFPTAS.CA1V2_P16K3_MarkerScale
import CritFPTAS.CA1V2_P16K3_PredSqDist

/-! An explicit bound for the radius of a Z4 reader. The existential
choice of the Z10 exponent does not supply a lower bound relative to
the tube. The Z8 slot estimate and the raw Z2 estimate give a second
bound with a specified exponent. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRead
open Finset AH ReadoutAsm CA2 SC.Phi SC.Proj SCShort D8 P8 P16 altAgy altNamed altAgyR2
open Probe2Layout Probe2Layout.PTree
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "Lblk" => (D0.len d (D0.small hd ε))
local notation "bblk" => (ConcreteCA1.L.bblkT d (D0.small hd ε))
local notation "C₈" => (CetaZ8 hd ε (CgZ4 hd ε) * Cz4All hd ε h)
local notation "a₂" => (aZ2 hd ε)

def zRadius (r : ℕ) : ℝ :=
  ((d : ℝ) - 1) * C₈ * Real.exp (-(3 * a₂ / 4 * r))

theorem zRadius_nn (r : ℕ) : 0 ≤ zRadius hd ε h r := by
  unfold zRadius
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact mul_nonneg (mul_nonneg (by linarith only [hd2])
    (mul_nonneg (CetaZ8_nonneg hd ε (CgZ4 hd ε)) (Cz4All_nonneg hd ε h))) (Real.exp_pos _).le

theorem tube_le_aZ2 : D0.tube hd ε h ≤ a₂ / 4 := by
  have hc : 0 < (D0.cap hd ε : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 97) (D0.cap_ge hd ε)
  have hl := ConcreteCA1.L.log_pos_of_two_le hd
  refine (tube_le_small_div_16 hd ε h).trans ?_
  unfold D0.small aZ2
  have hb := beta_le_tiny_log hd ε h
  field_simp
  linarith only [hl,mul_le_mul_of_nonneg_right hb hc.le, mul_pos hl hc]

/-- Keep the complete distance and trajectory exponent from the slot estimate. -/
def zExponent (w : Word d x.t) (e : P7.Entry d) : ℝ :=
  match reqShortLabel hd Q ε h p x (P7.ask x w hd e) with
  | some ℓ => cZ8 hd ε (CgZ4 hd ε) * ((ℓ.m0 : ℝ) + (ℓ.gDist : ℝ))
  | none => 0

theorem zExponent_nn (w : Word d x.t) (e : P7.Entry d) :
    0 ≤ zExponent hd Q ε h p x w e := by
  unfold zExponent
  split
  · exact mul_nonneg (cZ8_pos hd ε _).le (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · exact le_rfl

def zEnvelope (w : Word d x.t) (e : P7.Entry d) : ℝ :=
  Real.exp (-zExponent hd Q ε h p x w e) * zRadius hd ε h e.2.1.rho

theorem zEnvelope_nn (w : Word d x.t) (e : P7.Entry d) :
    0 ≤ zEnvelope hd Q ε h p x w e :=
  mul_nonneg (Real.exp_pos _).le (zRadius_nn ..)

theorem zEnvelope_le (w : Word d x.t) (e : P7.Entry d) :
    zEnvelope hd Q ε h p x w e ≤ zRadius hd ε h e.2.1.rho :=
  mul_le_of_le_one_left (zRadius_nn ..)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (zExponent_nn ..)))

/-- A stopped difference vanishes past the affine threshold. The additive
constant is charged once per stop, independent of the length of the link. -/
def zRestricted (w : Word d x.t) (e : P7.Entry d) : ℝ :=
  if e.2.1.ch = .stop ∧ ¬D5.stopGap e.1.base e.2.1.pos ≤ CgZ4 hd ε + 2*e.2.1.rho
  then 0 else zEnvelope hd Q ε h p x w e

theorem zRestricted_nn (w : Word d x.t) (e : P7.Entry d) :
    0 ≤ zRestricted hd Q ε h p x w e := by
  unfold zRestricted
  split
  · exact le_rfl
  · exact zEnvelope_nn ..

theorem zRestricted_le (w : Word d x.t) (e : P7.Entry d) :
    zRestricted hd Q ε h p x w e ≤ zEnvelope hd Q ε h p x w e := by
  unfold zRestricted
  split
  · exact zEnvelope_nn ..
  · exact le_rfl

theorem affine_gap (ω : ℝ) (hω : ω ≤ 1/2) (g R : ℕ)
    (hla : la Lblk (lamK ω g (D0.buffer d (D0.small hd ε))) ≤ R) :
    (g : ℝ) ≤ (CgZ4 hd ε : ℝ) + 2 * R := by
  let B := D0.buffer d (D0.small hd ε)
  have hL : 1 ≤ Lblk := le_trans (by decide : 1 ≤ 8) (le_max_left 8 _)
  have hle : lamK ω g B ≤ 1 + (R : ℝ) + (Lblk : ℝ) := by
    by_cases hi : 1 ≤ lamK ω g B
    · have hs := (Probe2Layout.la_spec hL hi).2
      have hr : (la Lblk (lamK ω g B) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hla
      have he : (Lblk * (⌊(lamK ω g B - 1) / Lblk⌋₊ + 1) : ℝ) =
          (la Lblk (lamK ω g B) : ℝ) + (Lblk : ℝ) := by
        unfold la; push_cast; ring
      linarith only [hs,hr,he]
    · linarith only [hi,Nat.cast_nonneg (α := ℝ) R,Nat.cast_nonneg (α := ℝ) Lblk]
  have he : (CgZ4 hd ε : ℝ) = 2 * (Lblk : ℝ) + 8 * (B : ℝ) + 10 := by
    unfold CgZ4; push_cast; rfl
  unfold lamK at hle
  linarith only [hle,he,mul_le_mul_of_nonneg_right hω (Nat.cast_nonneg (α := ℝ) g)]

open SC.Words
/-- The uniform matrix estimate counts the projected union of both arms. -/
def matUniform (r : RowD) : ℝ :=
  ((d : ℝ) - 1) * (Cz4All hd ε h *
    dpow (d - 1) ((1 - epsZ8 hd ε) * ((MatJoint.length r - 1 : ℕ) : ℝ)))

theorem matUniform_nn (r : RowD) : 0 ≤ matUniform hd ε h r := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact mul_nonneg (by linarith only [hd2] : 0 ≤ (d : ℝ) - 1)
    (mul_nonneg (Cz4All_nonneg hd ε h) (dpow_nonneg _ _))

theorem matShape {w : Word d x.t} {c : List (Part d x.t)}
    (hc : c ∈ D8.placements L₀ p x w) {e : P7.Entry d} (he : e ∈ P7.ordered x c)
    (hm : e.2.1.ch = .mat) : ∃ s : Fin d, P7K.S1.Geo.LegShape x w e.2.1.pos s e.2.1 := by
  classical
  obtain ⟨I,hI,he⟩ := List.mem_flatMap.mp he
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
  have hdec := ((of_decide_eq_true (List.mem_filter.mp hc).2).resolve_left (List.ne_nil_of_mem hI)).1
  obtain ⟨fs,hfs,hlen,hpart⟩ := P7K.S1.P1b.part_frame hdec
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hI
  have hf : j < fs.length := by omega
  obtain ⟨q₀,hq₀,harr⟩ := P7K.S3w.forall₂_mem (hpart j hj hf).2.2 hq
  have hs := P7K.S3w.arrows_same harr
  obtain ⟨_,_,hF⟩ := P7K.S3w.forall₂_mem (P7K.S3w.product_map_iff.mp hfs) (List.getElem_mem hf)
  rcases P7K.S1.Geo.frame_row_shape x w hF hq₀ with ⟨hh,_⟩ | ⟨wd,name,s,hu,_⟩
  · change q.1.ch = .mat at hm
    rw [hs.ch,hh] at hm
    contradiction
  · refine ⟨s,?_⟩
    change P7K.S1.Geo.LegShape x w q.1.pos s q.1
    rw [hs.pos]
    exact P7K.S1.Geo.LegShape.of_eq x w (P7K.S1.Geo.atSlot_shape x w hu).1 hs.legs hs.matIO hs.ch

theorem active_z4_matrix
    (ht : 1 ≤ x.t) (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (η : D6.Sample L₀ p x) (hη : η.1 ∈ indepSets x.P.G x.P.S)
    {v : ℂ} (hv : v ∈ InterpLog.tube (L₀).K.rv)
    (D : D8.Labels x)
    (e : P7.Entry d)
    (hact : P7.Active L₀ p x w hd (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) e)
    (hm : e.2.1.ch = .mat)
    (hs : ∃ s : Fin d, P7K.S1.Geo.LegShape x w e.2.1.pos s e.2.1) :
    ‖altAgy.unitFixedRow L₀ p x w hd η e *
      ∑ B ∈ (D8.roots L₀ x (P7.ask x w hd e)).powerset,
        (D8.stoppedProb L₀ x (P7.ask x w hd e) D B : ℂ) *
        altAgy.unitChange L₀ p x η (P7.ask x w hd e) B v‖ ≤
      matUniform hd ε h e.2.1 := by
  classical
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hr := thDens_ok hd Q ε h p x
  set a := P7.ask x w hd e
  -- Pick the maximizing supported mask `B`:
  obtain ⟨B₀, hB₀_mem, hB₀_pos⟩ := Readers.positive_mask L₀ x a D
  let S := (D8.roots L₀ x a).powerset.filter fun B => 0 < D8.stoppedProb L₀ x a D B
  obtain ⟨B, hB_mem, hB_max⟩ :=
    Finset.exists_max_image S (fun B => ‖altAgy.unitChange L₀ p x η a B v‖)
      ⟨B₀, Finset.mem_filter.mpr ⟨hB₀_mem, hB₀_pos⟩⟩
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
  have h1 : ‖altAgy.unitFixedRow L₀ p x w hd η e‖ *
      ‖∑ A ∈ (D8.roots L₀ x a).powerset,
        (D8.stoppedProb L₀ x a D A : ℂ) * altAgy.unitChange L₀ p x η a A v‖ ≤
      ((d : ℝ) - 1) * ‖altAgy.unitChange L₀ p x η a B v‖ :=
    mul_le_mul hfix hsum_le_B (norm_nonneg _) (by linarith only [hd2])
  refine h1.trans ?_
  have hmatch := request_match_slotGood hd Q ε h p x w η a rfl hact.2.2.1
  rcases hmatch with ⟨hg, hch, hrho_eq, hT0_eq, hDu_eq⟩ | ⟨_, hroots0⟩
  · -- Use the actual depth of a nontrivial slot.
    set k := relKey x a.idx
    set j := posOf x a.idx
    set s := hg.choose_spec.choose
    set u := hg.choose_spec.choose_spec.choose
    obtain ⟨_, hphys, hroot, hw1, hcap1⟩ := hg.choose_spec.choose_spec.choose_spec
    have hjle : j ≤ x.t := (d6_physical_pos_eq_posOf x w hg.choose hphys).2
    have hadj : x.P.GS.Adj (D6.vertex x w j) u := (P15.chosen_adj x ht w hw (j, s) u hroot hjle).1
    have hcap_pos : 1 ≤ a.inc.1.rho := by rw [hrho_eq]; unfold slotCap; rw [dif_pos hg]; exact hcap1
    obtain ⟨hDu_s, hcut, _, hbal, hR_s⟩ :=
      P7.altAgy.slot_geom x w hd a.idx (hch ▸ hphys) hroot hadj (hch ▸ hw1) (n := a.inc.1.rho) hcap_pos
    have hDu_s' : (D8.tree x a).u = SCB25.bareVtx x.P w j := hDu_s
    exact mul_le_mul_of_nonneg_left
      (MatJoint.unitChange_mat_le hd Q ε h p x η a hbal hR_s hcut hη hB_sp
        ((P8.dom_tube hd Q ε h).2 hv) hm hs) (by linarith only [hd2])
  · have hB0 : B = ∅ := Finset.subset_empty.mp (hroots0 ▸ hB_sub)
    rw [hB0, unitChange_empty_eq_zero hd Q ε h p x η a v, norm_zero, mul_zero]
    exact matUniform_nn ..

/-- The Z2 theorem simultaneously controls all admissible trees, so the
vector can be selected before the sample and the cover are specified. -/
def GeomBound (w : Word d x.t) (bstar : ℕ → ℝ) : Prop :=
  (∀ i, 0 ≤ bstar i) ∧
  (∑ i ∈ range (x.t + 1), bstar i ^ 2 ≤
    C_Z2_D0 hd ε h * GeomG2.zG x.P.GS d (SCB25.bareVtx x.P w) x.t) ∧
  ∀ (Ostar : Finset ℕ) (_hOs : Ostar ⊆ range (x.t + 1))
      (T0 : ℕ → PTree (d - 1))
      (Rlab : ∀ i, SC.Proj.Realize x.P.GS (SCB25.bareVtx x.P w i) (T0 i))
      (rho : ℕ → ℕ),
      (∀ i ≤ x.t, SCShort.RealizeInj x.P.GS (SCB25.bareVtx x.P w i) (Rlab i)) →
      (∀ i ≤ x.t, (rho i : ℕ∞) ≤ SC.Phi.Geo3.capFi x.P.GS (SCB25.bareVtx x.P w) (D0.cap hd ε) x.t i) →
      (∀ i ≤ x.t, (rho i : ℕ∞) ≤ SC.Phi.Geo3.capHi x.P.GS (SCB25.bareVtx x.P w) ConcreteCA1.L.CmT i) →
      (∀ i ≤ x.t, ∀ q ∈ allPos (T0 i), q.length ≤ rho i) →
      let Wx : ℕ → ℝ := fun i =>
        z1W d (4 * (Lblk + bblk + 2)) (decRate hd ε) (T0 i) Ostar (fun _ => 2)
          (SCShort.IsWitness x.P.GS (SCB25.bareVtx x.P w) (D8.geodesic x)
            (L₀).block.deltaZ1 i (Rlab i)) []
      (∀ i ≤ x.t, Real.exp (aZ2 hd ε * ((1 + rho i : ℕ) : ℝ)) * Wx i ≤ bstar i) ∧
      (∑ i ∈ range (x.t + 1),
        Real.exp (aZ2 hd ε * ((1 + rho i : ℕ) : ℝ)) * Wx i ≤
          C_Z2_D0 hd ε h * (Ostar.card : ℝ))

open scoped Classical in
def geomStar (w : Word d x.t) : ℕ → ℝ :=
  if hG : ∃ b, GeomBound hd Q ε h x w b then hG.choose else fun _ => 0

theorem geomStar_nn (w : Word d x.t) (i : ℕ) : 0 ≤ geomStar hd Q ε h x w i := by
  unfold geomStar
  split
  · rename_i hG
    exact hG.choose_spec.1 i
  · exact le_rfl

theorem geomStar_spec (w : Word d x.t) (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x)
    (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome) :
    GeomBound hd Q ε h x w (geomStar hd Q ε h x w) := by
  have hG : ∃ b, GeomBound hd Q ε h x w b := by
    obtain ⟨b,_,hn,_,hsq,_,_,hZ⟩ := bstarZ4_exists hd Q ε h p x ht w hw η a
    exact ⟨b,hn,hsq,hZ⟩
  rw [geomStar,dif_pos hG]
  exact hG.choose_spec

theorem active_z4_radius (ht : 1 ≤ x.t) (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (η : D6.Sample L₀ p x) (hη : η.1 ∈ indepSets x.P.G x.P.S)
    {bstar : ℕ → ℝ} (hbstar_nn : ∀ i, 0 ≤ bstar i)
    (hbstar_z2 : ∀ (Ostar : Finset ℕ) (_hOs : Ostar ⊆ range (x.t + 1))
      (T0 : ℕ → PTree (d - 1))
      (Rlab : ∀ i, SC.Proj.Realize x.P.GS (SCB25.bareVtx x.P w i) (T0 i))
      (rho : ℕ → ℕ),
      (∀ i ≤ x.t, SCShort.RealizeInj x.P.GS (SCB25.bareVtx x.P w i) (Rlab i)) →
      (∀ i ≤ x.t, (rho i : ℕ∞) ≤ SC.Phi.Geo3.capFi x.P.GS (SCB25.bareVtx x.P w) (D0.cap hd ε) x.t i) →
      (∀ i ≤ x.t, (rho i : ℕ∞) ≤ SC.Phi.Geo3.capHi x.P.GS (SCB25.bareVtx x.P w) ConcreteCA1.L.CmT i) →
      (∀ i ≤ x.t, ∀ q ∈ allPos (T0 i), q.length ≤ rho i) →
      let Wx : ℕ → ℝ := fun i =>
        z1W d (4 * (Lblk + bblk + 2)) (decRate hd ε) (T0 i) Ostar (fun _ => 2)
          (SCShort.IsWitness x.P.GS (SCB25.bareVtx x.P w) (D8.geodesic x)
            (L₀).block.deltaZ1 i (Rlab i)) []
      (∀ i ≤ x.t, Real.exp (aZ2 hd ε * ((1 + rho i : ℕ) : ℝ)) * Wx i ≤ bstar i) ∧
      (∑ i ∈ range (x.t + 1),
        Real.exp (aZ2 hd ε * ((1 + rho i : ℕ) : ℝ)) * Wx i ≤
          C_Z2_D0 hd ε h * (Ostar.card : ℝ)))
    {v : ℂ} (hv : v ∈ InterpLog.tube (L₀).K.rv)
    (D : D8.Labels x) (hD : ∀ lab ∈ D, ∃ o ∈ range (x.t + 1), lab.1 = SCB25.bareVtx x.P w o)
    (e : P7.Entry d)
    (hact : P7.Active L₀ p x w hd (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) e)
    (hpos_eq : (P7.ask x w hd e).inc.1.pos = posOf x (P7.ask x w hd e).idx) :
    ‖altAgy.unitFixedRow L₀ p x w hd η e *
      ∑ B ∈ (D8.roots L₀ x (P7.ask x w hd e)).powerset,
        (D8.stoppedProb L₀ x (P7.ask x w hd e) D B : ℂ) *
        altAgy.unitChange L₀ p x η (P7.ask x w hd e) B v‖ ≤
      zRestricted hd Q ε h p x w e * bstar e.2.1.pos := by
  classical
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hr := thDens_ok hd Q ε h p x
  set a := P7.ask x w hd e
  -- Pick the maximizing supported mask `B`:
  obtain ⟨B₀, hB₀_mem, hB₀_pos⟩ := Readers.positive_mask L₀ x a D
  let S := (D8.roots L₀ x a).powerset.filter fun B => 0 < D8.stoppedProb L₀ x a D B
  obtain ⟨B, hB_mem, hB_max⟩ :=
    Finset.exists_max_image S (fun B => ‖altAgy.unitChange L₀ p x η a B v‖)
      ⟨B₀, Finset.mem_filter.mpr ⟨hB₀_mem, hB₀_pos⟩⟩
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
  have h1 : ‖altAgy.unitFixedRow L₀ p x w hd η e‖ *
      ‖∑ A ∈ (D8.roots L₀ x a).powerset,
        (D8.stoppedProb L₀ x a D A : ℂ) * altAgy.unitChange L₀ p x η a A v‖ ≤
      ((d : ℝ) - 1) * ‖altAgy.unitChange L₀ p x η a B v‖ :=
    mul_le_mul hfix hsum_le_B (norm_nonneg _) (by linarith only [hd2])
  refine h1.trans ?_
  have hnn := mul_nonneg (zRestricted_nn hd Q ε h p x w e) (hbstar_nn e.2.1.pos)
  have hmatch := request_match_slotGood hd Q ε h p x w η a rfl hact.2.2.1
  rcases hmatch with ⟨hg, hch, hrho_eq, hT0_eq, hDu_eq⟩ | ⟨_, hroots0⟩
  · -- Use the actual depth of a nontrivial slot.
    set k := relKey x a.idx
    set j := posOf x a.idx
    set s := hg.choose_spec.choose
    set u := hg.choose_spec.choose_spec.choose
    obtain ⟨_, hphys, hroot, hw1, hcap1⟩ := hg.choose_spec.choose_spec.choose_spec
    have hjle : j ≤ x.t := (d6_physical_pos_eq_posOf x w hg.choose hphys).2
    have hadj : x.P.GS.Adj (D6.vertex x w j) u := (P15.chosen_adj x ht w hw (j, s) u hroot hjle).1
    have hcap_pos : 1 ≤ a.inc.1.rho := by rw [hrho_eq]; unfold slotCap; rw [dif_pos hg]; exact hcap1
    obtain ⟨hDu_s, hcut, _, hbal, hR_s⟩ :=
      P7.altAgy.slot_geom x w hd a.idx (hch ▸ hphys) hroot hadj (hch ▸ hw1) (n := a.inc.1.rho) hcap_pos
    have hDu_s' : (D8.tree x a).u = SCB25.bareVtx x.P w j := hDu_s
    have hlen := allPos_slot_length_le hd x w a.idx a.inc.1.rho
    have hall := unitChange_all_z4_bounds hd Q ε h p x η a hbal hR_s hcut hη hB_sp
      ((P8.dom_tube hd Q ε h).2 hv) hlen
    cases hlbl : reqShortLabel hd Q ε h p x a with
    | none =>
      rw [hlbl] at hall; rw [hall, norm_zero, mul_zero]; exact hnn
    | some ℓ =>
      rw [hlbl] at hall
      obtain ⟨hroutes, hlarge_g, hlin_B, hunif⟩ := hall
      -- Case split on whether `CgZ4 * (1 + rho) < ℓ.gDist` (in which case `unitChange = 0`!):
      by_cases hgdist : CgZ4 hd ε * (1 + a.inc.1.rho) < ℓ.gDist
      · rw [hlarge_g hgdist, norm_zero, mul_zero]
        exact hnn
      have hgdist_le : ℓ.gDist ≤ CgZ4 hd ε * (1 + a.inc.1.rho) := not_lt.mp hgdist
      set T0 := slotTree hd Q ε h p x w η k
      set Rlab := slotRealize hd Q ε h p x ht w hw η k
      set rho := slotCap hd Q ε h p x w η k
      obtain ⟨hrow_z2, _⟩ := hbstar_z2 (range (x.t + 1)) Subset.rfl T0 Rlab rho
        (fun i _ => slotRealize_inj hd Q ε h p x ht w hw η k i)
        (fun i _ => (slotCap_le_caps hd Q ε h p x w η k i).1)
        (fun i _ => (slotCap_le_caps hd Q ε h p x w η k i).2)
        (fun i _ => slotTree_len_le hd Q ε h p x w η k i)
      set Wfn : Pos (d - 1) → ℝ :=
        z1W d (4 * (Lblk + bblk + 2)) (decRate hd ε) (T0 j) (range (x.t + 1)) (fun _ => 2)
          (SCShort.IsWitness x.P.GS (SCB25.bareVtx x.P w) (D8.geodesic x)
            (L₀).block.deltaZ1 j (Rlab j))
      have hWx_nn : 0 ≤ Wfn [] := by
        unfold Wfn z1W
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
          split_ifs <;> positivity)
      have hW_dom : ∀ z ∈ D8.roots L₀ x a, P8.mass L₀ x a D z ≤ Wfn z := by
        intro z _
        have hR_req : CompT11.IsRealize x.P.GS (SCB25.bareVtx x.P w a.inc.1.pos)
            (D8.T0D (D8.tree x a)) (CompT11.layLab (D8.tree x a).c) := by
          rw [hpos_eq, ← hDu_s']; exact hR_s
        have hDu_req : (D8.tree x a).u = SCB25.bareVtx x.P a.path a.inc.1.pos := by
          change (D8.tree x a).u = SCB25.bareVtx x.P w a.inc.1.pos
          rw [hpos_eq]; exact hDu_eq
        have hm := mass_le_z1W hd Q ε h x a D hDu_req hR_req (range (x.t + 1)) Subset.rfl hD z
        refine hm.trans_eq ?_
        have hcongr : ∀ {j₁ j₂ : ℕ} (hj_eq : j₁ = j₂)
            {T₁ T₂ : PTree (d - 1)} (hT : T₁ = T₂)
            (R₁ : SC.Proj.Realize x.P.GS (SCB25.bareVtx x.P w j₁) T₁)
            (R₂ : SC.Proj.Realize x.P.GS (SCB25.bareVtx x.P w j₂) T₂),
            (∀ q, R₁.lab q = R₂.lab q) →
            z1W d (4 * (Lblk + bblk + 2)) (decRate hd ε) T₁ (range (x.t + 1)) (fun _ => 2)
              (SCShort.IsWitness x.P.GS (SCB25.bareVtx x.P w) (D8.geodesic x)
                (L₀).block.deltaZ1 j₁ R₁) z =
            z1W d (4 * (Lblk + bblk + 2)) (decRate hd ε) T₂ (range (x.t + 1)) (fun _ => 2)
              (SCShort.IsWitness x.P.GS (SCB25.bareVtx x.P w) (D8.geodesic x)
                (L₀).block.deltaZ1 j₂ R₂) z := by
          rintro j₁ _ rfl T₁ _ rfl R₁ R₂ hlab
          have hEq : R₁ = R₂ := by cases R₁; cases R₂; congr; funext q; exact hlab q
          rw [hEq]
        refine hcongr hpos_eq hT0_eq (CompT11.mkRealize hR_req) (Rlab j) fun q => ?_
        rw [slotRealize_lab_of_good hd Q ε h p x ht w hw η k j hg q]
        have hts : D8.tree x a = D8.slot x w hg.choose (rho j) := by
          dsimp only [rho]; unfold D8.tree; rw [← hch, hrho_eq]; rfl
        change CompT11.layLab (D8.tree x a).c q = CompT11.layLab (D8.slot x w hg.choose (rho j)).c q
        rw [hts]
      have hB_half : B ⊆ (SCShort.halfSet Lblk bblk (T0 j) Wfn).filter (fun y => y.length ≤ rho j) := by
        rw [← hT0_eq, ← hrho_eq]
        exact stoppedProb_pos_subset_halfSet hd Q ε h p x a D B hB_sub hB_pos.ne' hlen Wfn hW_dom
      have hD_half : ‖altAgy.unitChange L₀ p x η a B v‖ ≤
          Cz4All hd ε h * ∑ y ∈ (SCShort.halfSet Lblk bblk (T0 j) Wfn).filter (fun y => y.length ≤ rho j),
            dpow (d - 1) ((1 - epsZ8 hd ε) * (unionLen (y :: ℓ.routes) : ℝ)) :=
        hlin_B.trans (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hB_half fun _ _ _ => SC.Proj.dpow_nonneg _ _)
          (Cz4All_nonneg hd ε h))
      have hZ8 := z8_slot_explicit hd ε h (CgZ4 hd ε) (4 * (Lblk + bblk + 2)) Lblk bblk
        (T0 j) (rho j) (slotTree_len_le hd Q ε h p x w η k j) (range (x.t + 1)) (fun _ => 2) _
        (fun _ _ => ⟨Nat.le_succ 1, le_rfl⟩) {ℓ} (fun _ => ‖altAgy.unitChange L₀ p x η a B v‖)
        (Cz4All hd ε h) (Cz4All_nonneg hd ε h)
        (fun ℓ' hℓ' => by
          rcases Finset.mem_singleton.mp hℓ' with rfl
          exact ⟨fun q hq => hT0_eq ▸ hroutes q hq, hrho_eq ▸ hgdist_le⟩)
        (fun ℓ' hℓ' => by
          rcases Finset.mem_singleton.mp hℓ' with rfl
          exact ⟨norm_nonneg _, hD_half⟩)
      let X := cZ8 hd ε (CgZ4 hd ε) * ((ℓ.m0 : ℝ) + (ℓ.gDist : ℝ))
      have hD_le_z8 : Real.exp X * ‖altAgy.unitChange L₀ p x η a B v‖ ≤
          (CetaZ8 hd ε (CgZ4 hd ε) * Cz4All hd ε h) *
            Real.exp ((aZ2 hd ε / 4) * (rho j : ℝ)) * Wfn [] := by
        simp only [z8Sum,Finset.sum_singleton] at hZ8
        exact hZ8
      have hexp_b : Real.exp (aZ2 hd ε * (rho j : ℝ)) * Wfn [] ≤ bstar j := by
        have h1 := hrow_z2 j hjle
        have h2 : Real.exp (aZ2 hd ε * (rho j : ℝ)) ≤
            Real.exp (aZ2 hd ε * ((1 + rho j : ℕ) : ℝ)) :=
          Real.exp_le_exp.mpr (by
            have ha0 := aZ2_pos hd ε
            push_cast; nlinarith only [ha0, Nat.cast_nonneg (α := ℝ) (rho j)])
        exact (mul_le_mul_of_nonneg_right h2 hWx_nn).trans h1
      have hc := mul_nonneg (CetaZ8_nonneg hd ε (CgZ4 hd ε)) (Cz4All_nonneg hd ε h)
      have hex : Real.exp X * ‖altAgy.unitChange L₀ p x η a B v‖ ≤
          C₈ * Real.exp (-(3 * a₂ / 4 * rho j)) * bstar j := by
        refine hD_le_z8.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hexp_b
          (mul_nonneg hc (Real.exp_pos _).le)))
        simp only [mul_assoc]
        rw [← mul_assoc (Real.exp (-(3 * a₂ / 4 * (rho j : ℝ)))) (Real.exp _), ← Real.exp_add]
        rw [show -(3 * a₂ / 4 * (rho j : ℝ)) + a₂ * (rho j : ℝ) =
          a₂ / 4 * (rho j : ℝ) by ring]
      have he : zExponent hd Q ε h p x w e = X := by
        unfold zExponent
        rw [show P7.ask x w hd e = a from rfl,hlbl]
      unfold zRestricted
      split
      · rename_i hz
        have hl : a.inc.1.rho < la Lblk (lamK (D6.Grid L₀ p x).omegaK4
            (D5.stopGap a.recd.base a.inc.1.pos) (D0.buffer d (D0.small hd ε))) := by
          refine lt_of_not_ge fun hle => hz.2 ?_
          have hbd := affine_gap hd ε _ (grid_omegaK4_le_half hd ε h Q p x)
            (D5.stopGap a.recd.base a.inc.1.pos) a.inc.1.rho hle
          change D5.stopGap a.recd.base a.inc.1.pos ≤ CgZ4 hd ε + 2*a.inc.1.rho
          exact_mod_cast hbd
        rw [unitChange_stop_eq_zero_large_g hd Q ε h p x η a hz.1 B v hlen hl,norm_zero,mul_zero,zero_mul]
      rw [zEnvelope,he,Real.exp_neg,mul_assoc,le_inv_mul_iff₀ (Real.exp_pos _)]
      change _ ≤ zRadius hd ε h a.inc.1.rho * bstar a.inc.1.pos
      rw [hrho_eq,hpos_eq,zRadius,mul_left_comm (Real.exp X)]
      exact (mul_le_mul_of_nonneg_left hex (by linarith only [hd2] :
        (0:ℝ) ≤ (d : ℝ) - 1)).trans_eq (by ring)
  · have hB0 : B = ∅ := Finset.subset_empty.mp (hroots0 ▸ hB_sub)
    rw [hB0, unitChange_empty_eq_zero hd Q ε h p x η a v, norm_zero, mul_zero]
    exact hnn

end CritFPTAS.CA1V2J.P16.P16K3.ReqRead
end

/-! Joint prices for reader factors. The Z10 envelope and the sum of
incoming edge weights bound the same mask average. All delivery labels
are kept until after this average. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRead
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K SC.Words
open Classical altAgy altAgy.W2 altAgyR2 ConcreteD
open private P7.named_position from CritFPTAS.CA1V2_P7_Window
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (v : ℂ) (c : List (Part d x.t))

local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "F₀" => (D6.auxiliary x w L₀ (D6.Draw.status (D6.observed x L₀ p η)))
local notation "A₀" => (P7.Active L₀ p x w hd (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)))
local notation "U₀" => (unitFixedRow L₀ p x w hd η)
local notation "E₀" => (scoreE hd Q ε h p x w η a)

/-- Every indexed placement incidence belongs to rowsV, even a dummy. -/
theorem valid_index (hr : 1 ≤ p.R) (hc : c ∈ C₀) {e : P7.Entry d}
    (he : e ∈ P7.ordered x c) {i : D6.Index d x.t} (hi : D6.index x e.1 e.2 = some i) :
    i ∈ rowsV d x.t 1 (D0.roles d) ∧ e.2.1.pos = posOf x i := by
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  obtain ⟨I,hI,he⟩ := List.mem_flatMap.mp he
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
  let b : D8.Request x := ⟨w,I.recd,q,i⟩
  change i ∈ rowsV d x.t 1 (D0.roles d) ∧ q.1.pos = posOf x i
  by_cases hn : q.2.nm.isSome
  · obtain ⟨j,hj,h₁,h₂,h₃,_⟩ := P7.ordinary_index x b hi hn
    change i = .inl j at hj
    change j.1.val = I.recd.base.term.s at h₁
    change j.2.1.val = I.recd.base.term.e + 1 - I.recd.base.term.s at h₂
    change j.2.2.1.val = q.1.pos - I.recd.base.term.s at h₃
    obtain ⟨hl,hu,_⟩ := P7.named_position L₀ p x hr hg w hc hI hq hn
    have ht : I.recd.base.term.e ≤ x.t :=
      ((P7.valid_of_placement L₀ p x w hc (List.ne_nil_of_mem hI)).1 I hI).1.last_le
        (by omega : 1 ≤ (L₀).block.g)
    rw [hj]
    simp only [rowsV,mem_filter,mem_univ,Idx13.valid,true_and,posOf,h₁,h₂,h₃]
    omega
  · obtain ⟨j,k,hj,heq,_⟩ := P7.directional_index x b hi (Option.not_isSome_iff_eq_none.mp hn)
    change i = .inr (j,k) at hj
    rw [hj]
    exact ⟨mem_filter.mpr ⟨mem_univ _, trivial⟩,heq.symm⟩

theorem deliveries (hr : 1 ≤ p.R) (hc : c ∈ C₀) :
    ∀ lab ∈ P7.deliveries x w c, ∃ o ∈ range (x.t+1), lab.1 = bareVtx x.P w o := by
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  intro lab hlab
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp (deliveries_subset_biUnion_canon hd Q ε h p x w c hlab)
  obtain ⟨o,ho,h1⟩ := canonDeliveries_covered_of_pos_le x w (canonPart L₀ p (c.get j))
    (fun _ hq _ => (P7.placement_info L₀ p x w hr hg hc (List.get_mem _ j) hq).2.1) lab hj
  exact ⟨o,canonEmitPivots_subset_range x _ ho,h1⟩

def response (e : P7.Entry d) : ℝ :=
  if A₀ e then
    ‖∑ B ∈ (D8.roots L₀ x (P7.ask x w hd e)).powerset,
      (D8.stoppedProb L₀ x (P7.ask x w hd e) (P7.deliveries x w c) B : ℂ) *
        unitChange L₀ p x η (P7.ask x w hd e) B v‖
  else 1

local notation "R₀" => (response hd Q ε h p x w η v c)

theorem response_nn (e : P7.Entry d) : 0 ≤ R₀ e := by
  unfold response
  split <;> positivity

theorem response_one (e : P7.Entry d) (hne : e.2.1.term ≠ .z4) : R₀ e = 1 :=
  if_neg fun ha => hne ha.2.1

theorem reader_cost_eq :
    NormCX.Stop.readerCost hd Q ε h p x w η v c =
      ∏ j : P7.Occ x c, R₀ ((P7.ordered x c).get j) := by
  rw [NormCX.Stop.readerCost, norm_prod, P7.activeReaders, prod_filter]
  rfl

theorem geomStar_sq (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome) :
    ∑ i ∈ range (x.t+1), geomStar hd Q ε h x w i ^ 2 ≤ C_Z2_D0 hd ε h * E₀ :=
  (geomStar_spec hd Q ε h p x w η a ht hw).2.1.trans (mul_le_mul_of_nonneg_left
    (zN5_le_scoreB26 hd Q ε h p x w hw η a) (C_Z2_D0_nonneg hd ε h))

/-- On the forecast channel retain the position coefficient as well as
the uniform cap. Both parts are independent of the internal emitter set. -/
def zChannelBound (e : P7.Entry d) : ℝ :=
  let U := ReqRich.uniform hd Q ε h p x (P7.ask x w hd e)
  if e.2.1.ch = .fore then
    min U (zRestricted hd Q ε h p x w e * geomStar hd Q ε h x w e.2.1.pos)
  else U

theorem zChannelBound_nn (e : P7.Entry d) : 0 ≤ zChannelBound hd Q ε h p x w e :=
  ite_nonneg (le_min (ReqRich.uniform_nn ..) (mul_nonneg (zRestricted_nn ..) (geomStar_nn ..)))
    (ReqRich.uniform_nn ..)

theorem zChannelBound_uniform (e : P7.Entry d) :
    zChannelBound hd Q ε h p x w e ≤ ReqRich.uniform hd Q ε h p x (P7.ask x w hd e) := by
  unfold zChannelBound
  dsimp only
  split
  · exact min_le_left _ _
  · exact le_rfl

def zEdgeCap (e : P7.Entry d) : ℝ :=
  let u := ∑ j : Fin c.length, ReqRich.edgeW hd Q ε h p x w e (canonPart L₀ p (c.get j))
  min (if e.2.1.ch = .mat then min u (matUniform hd ε h e.2.1) else u)
    (zChannelBound hd Q ε h p x w e)

theorem zEdgeCap_nn (e : P7.Entry d) : 0 ≤ zEdgeCap hd Q ε h p x w c e := by
  have hn : 0 ≤ ∑ j : Fin c.length, ReqRich.edgeW hd Q ε h p x w e (canonPart L₀ p (c.get j)) :=
    sum_nonneg fun _ _ => ReqRich.edgeW_nonneg ..
  exact le_min (ite_nonneg (le_min hn (matUniform_nn ..)) hn) (zChannelBound_nn ..)

def zPrice (b : ℕ → ℝ) (e : P7.Entry d) : ℝ :=
  min (z10RowBound hd Q ε h p x w b e)
    (min (zEdgeCap hd Q ε h p x w c e)
      (zRestricted hd Q ε h p x w e * b e.2.1.pos))

local notation "Z₀" => (zPrice hd Q ε h p x w c)

theorem zPrice_mat_le (b : ℕ → ℝ) (e : P7.Entry d) (hm : e.2.1.ch = .mat) :
    Z₀ b e ≤ matUniform hd ε h e.2.1 := by
  have he : Z₀ b e ≤ zEdgeCap hd Q ε h p x w c e :=
    (min_le_right _ _).trans (min_le_left _ _)
  simp only [zEdgeCap,if_pos hm] at he
  exact he.trans ((min_le_left _ _).trans (min_le_right _ _))

theorem zPrice_uniform (b : ℕ → ℝ) (e : P7.Entry d) :
    Z₀ b e ≤ ReqRich.uniform hd Q ε h p x (P7.ask x w hd e) := by
  have he : Z₀ b e ≤ zEdgeCap hd Q ε h p x w c e :=
    (min_le_right _ _).trans (min_le_left _ _)
  exact he.trans ((min_le_right _ _).trans (zChannelBound_uniform ..))

theorem zPrice_nn {b : ℕ → ℝ} (hb : ∀ j, 0 ≤ b j) (e : P7.Entry d) : 0 ≤ Z₀ b e :=
  le_min (z10RowBound_nonneg hd Q ε h p x w hb e)
    (le_min (zEdgeCap_nn ..)
      (mul_nonneg (zRestricted_nn hd Q ε h p x w e) (hb _)))

/-- A single vector and a single score bound simultaneously cover all
placements and all points of the interpolation tube. -/
theorem zPrice_exists (hr : 1 ≤ p.R) (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hη : η.1 ∈ indepSets x.P.G x.P.S) :
    ∃ b : ℕ → ℝ, (∀ i, 0 ≤ b i) ∧
      (∑ i ∈ range (x.t+1), b i ^ 2 ≤ C_Z2_D0 hd ε h * E₀) ∧
      ∀ v ∈ InterpLog.tube (L₀).K.rv, ∀ c ∈ C₀,
        ∀ e ∈ P7.ordered x c, e.2.1.term = .z4 →
          ‖U₀ e‖ * response hd Q ε h p x w η v c e ≤ zPrice hd Q ε h p x w c b e := by
  obtain ⟨hn,_,hZ⟩ := geomStar_spec hd Q ε h p x w η a ht hw
  refine ⟨geomStar hd Q ε h x w,hn,geomStar_sq hd Q ε h p x w η a ht hw,?_⟩
  intro t hv l hl e he hz
  by_cases ha : A₀ e
  · obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp ha.1
    have hpos := (valid_index hd Q ε h p x w l hr hl he hi).2
    have hp : (P7.ask x w hd e).inc.1.pos = posOf x (P7.ask x w hd e).idx := by
      simp only [P7.ask,hi,Option.getD_some]
      exact hpos
    rw [response, if_pos ha, ← norm_mul]
    have heg := ReqRich.active_z4_row_le_sum_edgeW hd Q ε h p x ht w hw l η hη hv e ha
    have hzR := active_z4_radius hd Q ε h p x ht w hw η hη hn hZ hv _
      (deliveries hd Q ε h p x w l hr hl) e ha hp
    have hzU := ReqRich.active_z4_row_uniform hd Q ε h p x ht w hw l η hη hv e ha
    refine le_min (active_z4_row_le_z10RowBound hd Q ε h p x ht w hw η hη hn hZ hv _
        (deliveries hd Q ε h p x w l hr hl) e ha hp)
      (le_min ?_ hzR)
    simp only [zEdgeCap]
    refine le_min ?_ ?_
    swap
    · simp only [zChannelBound]
      split
      · exact le_min hzU hzR
      · exact hzU
    split
    · rename_i hm
      exact le_min heg (active_z4_matrix hd Q ε h p x ht w hw η hη hv _ e ha hm
        (matShape hd Q ε h p x hl he hm))
    · exact heg
  · have hz0 : U₀ e = 0 := by
      unfold unitFixedRow
      cases D6.index x e.1 e.2 <;> simp [hz,ha]
    rw [hz0,norm_zero,zero_mul]
    exact zPrice_nn hd Q ε h p x w l hn e

end CritFPTAS.CA1V2J.P16.P16K3.ReqRead
end

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRead
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K SC.Words
open Classical altAgy altAgy.W2 altAgyR2 ConcreteD
open private NormCX.Stop.block_data from CritFPTAS.CA1V2_P16K3_Norm_cx
open P7K
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (v : ℂ) (c : List (Part d x.t))

local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "F₀" => (D6.auxiliary x w L₀ (D6.Draw.status (D6.observed x L₀ p η)))
local notation "A₀" => (P7.Active L₀ p x w hd (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)))
local notation "U₀" => (unitFixedRow L₀ p x w hd η)
local notation "E₀" => (scoreE hd Q ε h p x w η a)

/-- Every placement incidence occurs strictly before the end of the path.
This also treats a CD terminal, which need not carry a name. -/
theorem entry_lt (hr : 1 ≤ p.R) (hc : c ∈ C₀) {e : P7.Entry d}
    (he : e ∈ P7.ordered x c) :
    e.2.1.pos < x.t := by
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  obtain ⟨J,hJ,q,hq,rfl⟩ := S4c.mem_ordered x he
  change q.1.pos < x.t
  rw [← P21.Occurrence.placed_map] at hc
  obtain ⟨⟨idx,c'⟩,hpl,rfl⟩ := List.mem_map.mp hc
  obtain ⟨⟨hidx,hsp⟩,hco⟩ := (P21.Occurrence.placed_mem L₀ p x w).mp hpl
  obtain ⟨bs,hbs,hlo⟩ := P21.Occurrence.layout_of_split (CA1V2J.P3.perm_bound x w) hidx hsp
  have hdec := (hco.resolve_left (List.ne_nil_of_mem hJ)).1
  rw [hlo] at hdec
  obtain ⟨fs,wired,hfs,hw,_,heq⟩ := S1.mem_decorate.mp hdec
  rw [heq] at hJ
  obtain ⟨W,hW,rfl⟩ := List.mem_map.mp hJ
  obtain ⟨F,hF,hwF⟩ := S3w.forall₂_mem hw hW
  obtain ⟨b,hb,hFb⟩ := S3w.forall₂_mem hfs hF
  obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hb
  have hbo := NormCX.Stop.block_data hd Q ε h p x w hr hg (P21.Slice.final_mem hidx) hbs hB
  unfold D4.wire at hwF
  obtain ⟨qs,hqs,rfl⟩ := List.mem_map.mp hwF
  rw [S4c.rows_emit_project] at hq
  obtain ⟨o,ho,har⟩ := P7.component_mem hqs hq
  have hsame := S3w.arrows_same har
  have hFpos := S3w.frame_pos hbo hFb
  rw [hsame.pos]
  by_cases hn : o.1.ch = .stop
  · obtain ⟨_,front,hf,back,hback,hrows,_,_⟩ := S4c.frame_rows hFb
    rw [hrows] at ho
    have hfront := (List.mem_append.mp ho).resolve_right (fun hb => S4c.back_not_stop hback hb hn)
    unfold D4.stopMenus at hf
    obtain ⟨ij,_,hstp⟩ := P7.component_mem hf hfront
    obtain ⟨ht,hpos,_⟩ := S4c.stopped_data L₀ x _ hstp
    rw [hpos]
    exact ht
  · have hnot := (S2w.frame_ok hFb).dem o ho hn
    have hpos := (Nat.add_le_add_right (hFpos.pos o ho).2 _).trans (hFpos.lastG hnot)
    omega

/-- The booked forecast time is either the issuing time or the start
of the window. -/
theorem aux_pos (i : D6.Index d x.t) : (F₀).F.pos i = posOf x i ∨ (F₀).F.pos i = i.st := by
  change ((D6.book x w i).map Prod.fst).getD i.st = posOf x i ∨
    ((D6.book x w i).map Prod.fst).getD i.st = i.st
  cases i with
  | inr p => exact Or.inl rfl
  | inl p =>
    simp only [D6.book]
    split
    · exact Or.inr rfl
    · simp only [D6.fill]
      cases hreq : D6.request x w p with
      | none =>
        cases (List.finRange d).find? (fun k => decide (k ∈ D6.sides x w (p.1.val + p.2.2.1.val))) <;>
          first | exact Or.inl rfl | exact Or.inr rfl
      | some a =>
        rcases a with ⟨j,k⟩
        exact Or.inl (d6_physical_pos_eq_posOf x w (.inl p) (j := j) (s := k) hreq).1.symm

theorem aux_lt (hr : 1 ≤ p.R) (hc : c ∈ C₀) {e : P7.Entry d} (he : e ∈ P7.ordered x c)
    {i : D6.Index d x.t} (hi : D6.index x e.1 e.2 = some i) :
    (F₀).F.pos i < x.t := by
  have hc₁ := entry_lt hd Q ε h p x w c hr hc he
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hs : i.st ≤ posOf x i := by
    cases i <;> simp [posOf, Idx13.st]
  have hpos := (valid_index hd Q ε h p x w c hr hc he hi).2
  rcases aux_pos hd Q ε h p x w η i with h | h <;> omega

/-- P4cx's name is at the booked time, which can be the left endpoint
of a static side window. The vanishing test is retained in rootPrice. -/
def forePrice (o : P7.Occ x c) : ℝ :=
  let e := (P7.ordered x c).get o
  match D6.index x e.1 e.2 with
  | none => 0
  | some i =>
    if hp : (F₀).F.pos i < x.t then
      P4cx.rootPrice hd Q ε h p x w η c o i *
        (C_chan hd ε h * P4cx.name hd Q ε h p x w η (Fin.rev ⟨(F₀).F.pos i,hp⟩))
    else 0

theorem fore_price (hr : 1 ≤ p.R) (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hc : c ∈ C₀) (o : P7.Occ x c)
    (hch : ((P7.ordered x c).get o).2.1.ch = .fore)
    (hz : ((P7.ordered x c).get o).2.1.term ≠ .z4) :
    ‖U₀ ((P7.ordered x c).get o)‖ ≤ forePrice hd Q ε h p x w η c o := by
  let e := (P7.ordered x c).get o
  change ‖U₀ e‖ ≤ _
  cases hi : D6.index x e.1 e.2 with
  | none =>
    have hi' : D6.index x ((P7.ordered x c).get o).1 ((P7.ordered x c).get o).2 = none := hi
    simp only [e, unitFixedRow, forePrice, hi', norm_zero, le_refl]
  | some i =>
    have hp := aux_lt hd Q ε h p x w η c hr hc (List.get_mem _ o) hi
    have hval := (valid_index hd Q ε h p x w c hr hc (List.get_mem _ o) hi).1
    have ho : P4cx.IsRoot hd Q ε h p x w η c (Fin.rev ⟨(F₀).F.pos i,hp⟩) o i :=
      ⟨hch,hz,hi,hval, by rw [Fin.rev_rev]⟩
    have hi' : D6.index x ((P7.ordered x c).get o).1 ((P7.ordered x c).get o).2 = some i := hi
    simpa only [forePrice, hi', dif_pos hp, e] using P4cx.forecast_le hd Q ε h p x w η c ht hw ho

def shortPrice (r : RowD) : ℝ :=
  4 * ((d : ℝ) - 1) * outputConst d * D0.reserve hd ε h *
    thetaR2 hd ε ^ ((D4.mainLeg r).length - 2)

theorem short_price (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hη : η.1 ∈ indepSets x.P.G x.P.S) (o : P7.Occ x c)
    (hf : ((P7.ordered x c).get o).2.1.ch ≠ .fore)
    (hs : ((P7.ordered x c).get o).2.1.ch ≠ .stop)
    (hz : ((P7.ordered x c).get o).2.1.term ≠ .z4) :
    ‖U₀ ((P7.ordered x c).get o)‖ ≤ shortPrice hd ε h ((P7.ordered x c).get o).2.1 := by
  have hch : ((P7.ordered x c).get o).2.1.ch = .phys ∨
      ((P7.ordered x c).get o).2.1.ch = .aux ∨
      ((P7.ordered x c).get o).2.1.ch = .mat := by
    cases hc : ((P7.ordered x c).get o).2.1.ch
    · exact (hf hc).elim
    · exact (hs hc).elim
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hh := entryTotal_short_nonz4_le_k6_uncond hd Q ε h p x ht w hw c η hη 0
    (fun _ => ∅) o hch hz
  have ha : o ∉ P7.activeReaders L₀ p x w c hd (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) :=
    fun hm => hz (mem_filter.mp hm).2.2.1
  rw [entryTotal, if_neg ha, mul_one] at hh
  exact hh

end CritFPTAS.CA1V2J.P16.P16K3.ReqRead
end

/-! A static window can book a name away from the row position.
Spread its squared budget over the possible offsets using the time
kernel. Distinct incidence identifiers then suffice to charge every
row of a placement at once. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRead
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K SC.Words
open Classical altAgy altAgy.W2 altAgyR2 ConcreteD
open private NormCX.PredSq.timeDist NormCX.PredSq.time_sum from CritFPTAS.CA1V2_P16K3_PredSqDist
open P7K
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (b : ℕ → ℝ)

local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "F₀" => (D6.auxiliary x w L₀ (D6.Draw.status (D6.observed x L₀ p η)))
local notation "A₀" => (P7.Active L₀ p x w hd (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)))
local notation "U₀" => (unitFixedRow L₀ p x w hd η)
local notation "E₀" => (scoreE hd Q ε h p x w η a)

local notation "u₀" => (Stop.jointUnits hd Q ε h p x (shifted_mark hd) (shifted_slope hd))
local notation "E₁" => (scoreEOf hd Q ε h p x u₀ w η a)
local notation "χ₀" => (KBDTol.χ (D0.tolerance hd ε h))
local notation "N₀" => (P4cx.name hd Q ε h p x w η)
local notation "s₀" => (D0.small hd ε)
local notation "Γ₀" => (altOpusPI.Γ_PI hd ε h)
local notation "T₀" => (Fin (x.t+1))

def energy (i : T₀) : ℝ :=
  b i.val ^ 2 + ∑ j : Fin x.t,
    Real.exp (-s₀ * (NormCX.PredSq.timeDist j.val i.val : ℝ)) * N₀ (Fin.rev j) ^ 2

local notation "B₀" => (energy hd Q ε h p x w η b)

theorem energy_nn (i : T₀) : 0 ≤ B₀ i :=
  add_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))

def coef : ℝ := 2 * C_Z2_D0 hd ε h + 8 * (1 - Real.exp (-s₀))⁻¹ * Γ₀

theorem coef_pos : 0 < coef hd ε h := by
  have h1 := C_Z2_D0_nonneg hd ε h
  have h2 := P4cx.Γ_pos hd ε h
  have h3 : 0 < 1 - Real.exp (-s₀) := sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (D0.small_pos hd h)))
  unfold coef
  positivity

theorem energy_sum (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hb : ∑ i ∈ range (x.t+1), b i ^ 2 ≤ C_Z2_D0 hd ε h * E₀) :
    ∑ i, B₀ i ≤ coef hd ε h * E₁ := by
  let A := 2 * (1 - Real.exp (-s₀))⁻¹
  have ha : 0 ≤ A := mul_nonneg zero_le_two (inv_nonneg.mpr (sub_nonneg.mpr
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (D0.small_pos hd h))).le))
  have hJ : E₀ ≤ 2 * E₁ := Stop.static_le_jointUnits hd Q ε h p x
    (shifted_mark hd) (shifted_slope hd) w η a
  have hn := (P4cx.name_sq hd Q ε h p x w η ht hw a).trans
    (mul_le_mul_of_nonneg_left hJ (mul_nonneg zero_le_two (P4cx.Γ_pos hd ε h).le))
  have hb' : ∑ i : T₀, b i.val ^ 2 ≤ C_Z2_D0 hd ε h * (2 * E₁) := by
    rw [← Fin.sum_univ_eq_sum_range] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left hJ (C_Z2_D0_nonneg hd ε h))
  unfold energy
  rw [sum_add_distrib,sum_comm (s := (univ : Finset T₀)) (t := (univ : Finset (Fin x.t)))]
  have hk (j : Fin x.t) : ∑ i : T₀, Real.exp (-s₀ * (NormCX.PredSq.timeDist j.val i.val : ℝ)) *
      N₀ (Fin.rev j) ^ 2 ≤ A * N₀ (Fin.rev j) ^ 2 := by
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (NormCX.PredSq.time_sum _ _ (D0.small_pos hd h)) (sq_nonneg _)
  refine (add_le_add hb' (sum_le_sum (s := univ) (fun j _ => hk j))).trans ?_
  have hrev : ∑ j : Fin x.t, N₀ (Fin.rev j) ^ 2 = ∑ j, N₀ j ^ 2 :=
    Equiv.sum_comp Fin.revPerm (fun j => N₀ j ^ 2)
  rw [← mul_sum,hrev]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hn ha)).trans_eq ?_
  unfold coef A
  ring

def rate : ℝ := Real.sqrt ((χ₀ / 8) / (32 * coef hd ε h))
local notation "ρ₀" => (rate hd ε h)

theorem rate_pos : 0 < ρ₀ :=
  Real.sqrt_pos.mpr (div_pos (div_pos (D0.tolerance_pos hd ε h).1 (by norm_num))
    (mul_pos (by norm_num) (coef_pos hd ε h)))

def charge (j : T₀) := MarkerScale.price id B₀ ρ₀ j
local notation "J₀" => (charge hd Q ε h p x w η b)

theorem charge_nn (i : T₀) : 0 ≤ J₀ i :=
  MarkerScale.price_nn id B₀ ρ₀ (energy_nn hd Q ε h p x w η b) i

theorem charge_sum (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hb : ∑ i ∈ range (x.t+1), b i ^ 2 ≤ C_Z2_D0 hd ε h * E₀) :
    ∑ i, 4 * J₀ i ≤ χ₀ * E₁ / 128 := by
  have htau := div_pos (D0.tolerance_pos hd ε h).1 (by norm_num : (0:ℝ) < 8)
  have hh : ∑ i, J₀ i ≤ (χ₀ / 8) * E₁ / 64 :=
    MarkerScale.sum_at_scale id B₀ (energy_nn hd Q ε h p x w η b)
      (coef_pos hd ε h) htau (energy_sum hd Q ε h p x w η a b ht hw hb)
  rw [← mul_sum]
  linarith only [hh]

theorem discount_sqrt (i : T₀) : Real.exp (-(J₀ i)) * Real.sqrt (B₀ i) ≤ ρ₀⁻¹ := by
  have hc : ρ₀ * Real.sqrt (B₀ i) ≤ Real.exp (J₀ i) :=
    MarkerScale.charge_le id B₀ ρ₀ (energy_nn hd Q ε h p x w η b) i
  rw [← one_div, le_div_iff₀ (rate_pos hd ε h), mul_assoc, mul_comm _ ρ₀]
  exact (mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero])

theorem discount_z (i : T₀) : Real.exp (-(J₀ i)) * b i.val ≤ ρ₀⁻¹ := by
  have hb : b i.val ^ 2 ≤ B₀ i :=
    le_add_of_nonneg_right (sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  exact (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hb) (Real.exp_pos _).le).trans
    (discount_sqrt hd Q ε h p x w η b i)

theorem discount_name (i : T₀) (j : Fin x.t) (k : ℕ)
    (hk : j.val ≤ i.val ∧ i.val ≤ j.val + k) :
    Real.exp (-(J₀ i)) * N₀ (Fin.rev j) ≤ Real.exp (s₀ * k / 2) * ρ₀⁻¹ := by
  let n := N₀ (Fin.rev j)
  have ht : NormCX.PredSq.timeDist j.val i.val ≤ k := by
    unfold NormCX.PredSq.timeDist
    omega
  have hh : (Real.exp (-(s₀ * k / 2)) * n) ^ 2 ≤ B₀ i := by
    unfold energy
    refine le_add_of_nonneg_of_le (sq_nonneg _) (le_trans ?_
      (single_le_sum (f := fun l : Fin x.t => Real.exp (-s₀ *
        (NormCX.PredSq.timeDist l.val i.val : ℝ)) * N₀ (Fin.rev l) ^ 2)
        (fun _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (mem_univ j)))
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
    have ht' : (NormCX.PredSq.timeDist j.val i.val : ℝ) ≤ k := by exact_mod_cast ht
    linarith only [mul_le_mul_of_nonneg_left ht' (D0.small_pos hd h).le]
  have hc := (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hh)
    (Real.exp_pos _).le).trans (discount_sqrt hd Q ε h p x w η b i)
  rw [mul_left_comm, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at hc
  exact hc

theorem issue_pos (hr : 1 ≤ p.R) {c : List (Part d x.t)} (hc : c ∈ C₀)
    {e : P7.Entry d} (he : e ∈ P7.ordered x c) :
    (ReqStop.issuer x e).val = e.2.1.pos ∧ ReqStop.issuer x e ∈ Fibre.footprint L₀ c := by
  let j : Fin x.t := ⟨e.2.1.pos,entry_lt hd Q ε h p x w c hr hc he⟩
  have hp : e.2.1.pos = j.val := rfl
  rw [ReqStop.issuer_eq x hp]
  exact ⟨rfl,NormCX.Stop.pos_mem hd Q ε h p x w hr hc he hp⟩

theorem forecast_offset (hr : 1 ≤ p.R) {c : List (Part d x.t)} (hc : c ∈ C₀)
    {e : P7.Entry d} (he : e ∈ P7.ordered x c) {k : D6.Index d x.t}
    (hi : D6.index x e.1 e.2 = some k) :
    (F₀).F.pos k ≤ (ReqStop.issuer x e).val ∧
      (ReqStop.issuer x e).val ≤ (F₀).F.pos k + k.len := by
  obtain ⟨hv,hp⟩ := valid_index hd Q ε h p x w c hr hc he hi
  rw [(issue_pos hd Q ε h p x w hr hc he).1,hp]
  rcases aux_pos hd Q ε h p x w η k with ht | ht
  · rw [ht]
    exact ⟨le_rfl,Nat.le_add_right _ _⟩
  rw [ht]
  rcases k with ⟨j,l,o,r⟩ | ⟨j,r⟩ <;> simp only [rowsV,mem_filter,Idx13.valid,Idx13.st,Idx13.len,posOf] at hv ⊢ <;> omega

/-- Distinct row identifiers give an injection into four copies of the
time footprint, including both labels of a same-pivot pair. -/
theorem sum_issue (hr : 1 ≤ p.R) {c : List (Part d x.t)} (hc : c ∈ C₀)
    (J : T₀ → ℝ) (hJ : ∀ i, 0 ≤ J i) :
    (∑ o : P7.Occ x c, J (ReqStop.issuer x ((P7.ordered x c).get o))) ≤
      ∑ i ∈ Fibre.footprint L₀ c, 4 * J i := by
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have role_lt (q : D4.Inc d) : P7.roleField q < 4 := by
    unfold P7.roleField
    cases q.2.nm with
    | none => exact Nat.zero_lt_succ _
    | some n =>
      change D4.roleNo n.role < 4
      cases n.role <;> decide
  let e := fun o => (P7.ordered x c).get o
  let f := fun o => (ReqStop.issuer x (e o), (⟨P7.roleField (e o).2,role_lt _⟩ : Fin 4))
  let S := Fibre.footprint L₀ c ×ˢ (univ : Finset (Fin 4))
  have hf (o : P7.Occ x c) : (e o).2.2.rid = (f o).1.val * (d+5) + (f o).2.val := by
    have hm : e o ∈ P7.ordered x c := List.get_mem _ o
    change (e o).2.2.rid = (ReqStop.issuer x (e o)).val * (d+5) + P7.roleField (e o).2
    rw [(issue_pos hd Q ε h p x w hr hc hm).1]
    obtain ⟨I,hI,q,hq,he⟩ := S4c.mem_ordered x hm
    rw [he]
    exact (P7.placement_info L₀ p x w hr hg hc hI hq).1
  have hi : Set.InjOn f ↑(univ : Finset (P7.Occ x c)) := by
    intro i _ j _ hij
    have hn : ((P7.ordered x c).map fun u => u.2.2.rid).Nodup := P7.distinct_rids L₀ p x w hc
    apply Fin.ext
    apply (hn.getElem_inj_iff (i := i.val) (j := j.val)
      (hi := by simpa only [List.length_map] using i.isLt)
      (hj := by simpa only [List.length_map] using j.isLt)).mp
    simp only [List.getElem_map]
    exact (hf i).trans (by rw [hij]; exact (hf j).symm)
  have hsub : univ.image f ⊆ S := image_subset_iff.mpr fun o _ =>
    mem_product.mpr ⟨(issue_pos hd Q ε h p x w hr hc (List.get_mem _ o)).2,mem_univ _⟩
  have hsum := sum_le_sum_of_subset_of_nonneg (f := fun r : T₀ × Fin 4 => J r.1)
    hsub (fun _ _ _ => hJ _)
  rw [sum_image hi] at hsum
  refine hsum.trans_eq ?_
  simp [S, sum_product]

/-- Time prices for terminal screens. Group at the actual time of
issue, even for a row whose index also records a window start. -/
def terminalRate := Real.sqrt ((χ₀ / 16) / (32 * MarkerScale.coef hd ε h))
local notation "r₂" => (terminalRate hd ε h)

theorem terminalRate_pos : 0 < r₂ :=
  Real.sqrt_pos.mpr (div_pos (div_pos (D0.tolerance_pos hd ε h).1 (by norm_num))
    (mul_pos (by norm_num) (MarkerScale.coef_pos hd ε h)))

local notation "α₂" => (auxSrc hd Q ε h x w (D6.Draw.status (D6.observed x L₀ p η)))
local notation "ι₂" => (StopsSrc.ι α₂)
local notation "e₂" => (MarkerScale.energy hd Q ε h p x w η)

def atPos (i : ι₂) : T₀ :=
  (D6.atFin (x.t+1) (posOf x i.1)).getD (Fin.last x.t)

local notation "t₂" => (atPos hd Q ε h p x w η)

def terminalCharge :=
  @MarkerScale.price ι₂ T₀ (α₂).fι inferInstance t₂ e₂ r₂

local notation "M₂" => (terminalCharge hd Q ε h p x w η)

theorem terminalCharge_nn (i : T₀) : 0 ≤ M₂ i := by
  unfold terminalCharge
  with_reducible
    exact @MarkerScale.price_nn ι₂ T₀ (α₂).fι inferInstance t₂ e₂ r₂
      (MarkerScale.energy_nn hd Q ε h p x w η) i

theorem terminalCharge_sum (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome) :
    ∑ i, 4 * M₂ i ≤ χ₀ * E₁ / 128 := by
  let E := scoreEOf hd Q ε h p x (units hd Q ε h p x) w η a
  have htau := div_pos (D0.tolerance_pos hd ε h).1 (by norm_num : (0 : ℝ) < 16)
  have hsum : ∑ i, M₂ i ≤ (χ₀ / 16) * E / 64 := by
    unfold terminalCharge terminalRate
    with_reducible
      exact @MarkerScale.sum_at_scale ι₂ T₀ (α₂).fι inferInstance inferInstance t₂ e₂
        (MarkerScale.energy_nn hd Q ε h p x w η)
        (MarkerScale.coef hd ε h) (χ₀ / 16) E (MarkerScale.coef_pos hd ε h)
        htau
        (MarkerScale.energy_sum hd Q ε h p x w η a ht hw)
  have hh : E ≤ 2 * E₁ := Stop.units_le_jointUnits hd Q ε h p x
    (shifted_mark hd) (shifted_slope hd) w η a
  rw [← mul_sum]
  linarith only [hsum,mul_le_mul_of_nonneg_left hh (D0.tolerance_pos hd ε h).1.le]

theorem terminal_site (hr : 1 ≤ p.R) {c : List (Part d x.t)} (hc : c ∈ C₀)
    {e : P7.Entry d} (he : e ∈ P7.ordered x c) (i : ι₂)
    (hi : D6.index x e.1 e.2 = some i.1) : ReqStop.issuer x e = t₂ i := by
  have hp := (valid_index hd Q ε h p x w c hr hc he hi).2
  rw [ReqStop.issuer, hp]
  rfl

theorem terminal_discount (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hη : SampleGood hd Q ε h p x η) (I : IRec2 d) (r : RowD)
    (hch : r.ch = .phys ∨ r.ch = .aux ∨ r.ch = .mat)
    (i : ι₂) (u : D6.Label d) (hu : D6.physical x w i.1 = some u)
    (hpos : r.pos = u.1) (hlegs : ∀ leg ∈ r.legs, leg.length ≤ Terminal.size r + 6)
    (hsz : Terminal.size r ≤ x.t + 2 * Fintype.card x.V + 4) :
    Real.exp (-(M₂ (t₂ i))) * Terminal.corrections hd Q ε h p x w η I r i.1 ≤
      Terminal.price hd ε h r * (Real.exp (s₀ * (i.1.len : ℝ) / 2) / r₂) := by
  have hc := Terminal.joint_corrections hd Q ε h p x w η (shifted_mark hd) (shifted_slope hd)
    ht hw hη I r hch i u hu hpos hlegs hsz t₂ (terminalRate_pos hd ε h) {t₂ i} (mem_singleton_self _)
  rw [sum_singleton] at hc
  exact hc

def payment (j : T₀) := J₀ j + M₂ j
local notation "P₂" => (payment hd Q ε h p x w η b)

theorem payment_nn (i : T₀) : 0 ≤ P₂ i :=
  add_nonneg (charge_nn hd Q ε h p x w η b i) (terminalCharge_nn hd Q ε h p x w η i)

theorem payment_sum (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hb : ∑ i ∈ range (x.t+1), b i ^ 2 ≤ C_Z2_D0 hd ε h * E₀) :
    ∑ i, 4 * P₂ i ≤ χ₀ * E₁ / 64 := by
  simp only [payment,mul_add,sum_add_distrib]
  linarith only [charge_sum hd Q ε h p x w η a b ht hw hb,
    terminalCharge_sum hd Q ε h p x w η a ht hw]

variable (v : ℂ) (H : Fin (x.t+1) → ℝ) (c : List (Part d x.t))
local notation "R₀" => (response hd Q ε h p x w η v c)
local notation "Z₀" => (zPrice hd Q ε h p x w c)

/-- Keep the trajectory and cap decay of Z10 after removing the
sample-dependent coefficient. Keep the original edge constraint too. -/
theorem zPrice_discount (hr : 1 ≤ p.R) (hc : c ∈ C₀) {e : P7.Entry d}
    (he : e ∈ P7.ordered x c) (hb : ∀ i, 0 ≤ b i) :
    Real.exp (-(J₀ (ReqStop.issuer x e))) * Z₀ b e ≤ Z₀ (fun _ => ρ₀⁻¹) e := by
  let j := ReqStop.issuer x e
  let u := Real.exp (-(J₀ j))
  have hu : 0 ≤ u := (Real.exp_pos _).le
  have hu' : u ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (charge_nn hd Q ε h p x w η b j))
  have hbu : u * b (P7.ask x w hd e).inc.1.pos ≤ ρ₀⁻¹ := by
    change u * b e.2.1.pos ≤ _
    rw [← (issue_pos hd Q ε h p x w hr hc he).1]
    exact discount_z hd Q ε h p x w η b j
  have hplain : u * Z₀ b e ≤ Z₀ b e :=
    mul_le_of_le_one_left (zPrice_nn hd Q ε h p x w c hb e) hu'
  refine le_min ((mul_le_mul_of_nonneg_left (min_le_left _ _) hu).trans ?_)
    (le_min ((hplain.trans (min_le_right _ _)).trans (min_le_left _ _)) ?_)
  rotate_left
  · have huZ : u * Z₀ b e ≤ u * (zRestricted hd Q ε h p x w e * b e.2.1.pos) :=
      mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hu
    refine huZ.trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hbu (zRestricted_nn ..)
  have hbase : u * z10RowBound hd Q ε h p x w b e ≤ z10RowBound hd Q ε h p x w b e :=
    mul_le_of_le_one_left (z10RowBound_nonneg hd Q ε h p x w hb e) hu'
  unfold z10RowBound at hbase ⊢
  dsimp only at hbase ⊢
  cases hl : reqShortLabel hd Q ε h p x (P7.ask x w hd e) <;> rw [hl] at hbase
  · exact hbase
  · rename_i ℓ
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hk := mul_nonneg (mul_nonneg (show 0 ≤ (d : ℝ) - 1 by linarith only [hd2])
      (C_Z10_nonneg hd ε h)) (Real.exp_pos (-(tau2_Z10 hd ε h *
        ((P7.ask x w hd e).inc.1.rho : ℝ)))).le
    refine le_min (hbase.trans (min_le_left _ _))
      ((mul_le_mul_of_nonneg_left (min_le_right _ _) hu).trans ?_)
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left (le_min
      ((mul_le_mul_of_nonneg_left (min_le_left _ _) hu).trans ?_)
      ((mul_le_mul_of_nonneg_left (min_le_right _ _) hu).trans hbu)) hk
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (SC.Proj.dpow_nonneg _ _) (Real.exp_pos _).le)
    split
    · exact (mul_one u).le.trans hu'
    · exact hbu

def fixedForecast (o : P7.Occ x c) : ℝ :=
  let e := (P7.ordered x c).get o
  match D6.index x e.1 e.2 with
  | none => 0
  | some i =>
    P4cx.rootPrice hd Q ε h p x w η c o i *
      (C_chan hd ε h * (Real.exp (s₀ * (i.len : ℝ) / 2) * ρ₀⁻¹))

theorem fore_discount (hr : 1 ≤ p.R) (hc : c ∈ C₀) (o : P7.Occ x c) :
    let e := (P7.ordered x c).get o
    Real.exp (-(J₀ (ReqStop.issuer x e))) * forePrice hd Q ε h p x w η c o ≤
      fixedForecast hd Q ε h p x w η c o := by
  unfold forePrice fixedForecast
  dsimp only
  cases hi : D6.index x ((P7.ordered x c).get o).1 ((P7.ordered x c).get o).2 with
  | none => simp only [mul_zero,le_refl]
  | some k =>
    have hp := aux_lt hd Q ε h p x w η c hr hc (List.get_mem _ o) hi
    have ho := forecast_offset hd Q ε h p x w η hr hc (List.get_mem _ o) hi
    simp only [dif_pos hp]
    rw [mul_left_comm, mul_left_comm (Real.exp (-(J₀ _)))]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (discount_name hd Q ε h p x w η b _ ⟨(F₀).F.pos k,hp⟩ k.len ho)
      (C_chan_pos hd ε h).le) (P4cx.rootPrice_nonneg ..)

/-- The price used after discount. Keep the original atom on the stop
channel, including the separate U4 discount. -/
def capped (o : P7.Occ x c) : ℝ :=
  let e := (P7.ordered x c).get o
  if e.2.1.term = .z4 then Z₀ (fun _ => ρ₀⁻¹) e else
  if e.2.1.ch = .stop then ReqStop.row hd Q ε h p x w η H e else
  if e.2.1.ch = .fore then min ‖U₀ e‖ (fixedForecast hd Q ε h p x w η c o) else
    Real.exp (-(M₂ (ReqStop.issuer x e))) * min ‖U₀ e‖ (shortPrice hd ε h e.2.1)

local notation "K₀" => (capped hd Q ε h p x w η H c)
local notation "O₀" => (P7.Occ x c)
local notation "G₀" => (Comp hd Q ε h p x w)

theorem capped_le (hr : 1 ≤ p.R) (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hη : η.1 ∈ indepSets x.P.G x.P.S) (hc : c ∈ C₀)
    (hb : ∀ i, 0 ≤ b i) (hz : ∀ e ∈ P7.ordered x c, e.2.1.term = .z4 →
      ‖U₀ e‖ * R₀ e ≤ Z₀ b e) (o : O₀) :
    let e := (P7.ordered x c).get o
    Real.exp (-(P₂ (ReqStop.issuer x e))) * (ReqStop.row hd Q ε h p x w η H e * R₀ e) ≤ K₀ o := by
  let e := (P7.ordered x c).get o
  have hu : Real.exp (-(J₀ (ReqStop.issuer x e))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (charge_nn hd Q ε h p x w η b _))
  have hsplit : Real.exp (-(P₂ (ReqStop.issuer x e))) ≤ Real.exp (-(J₀ (ReqStop.issuer x e))) :=
    Real.exp_le_exp.mpr (neg_le_neg (le_add_of_nonneg_right (terminalCharge_nn hd Q ε h p x w η _)))
  unfold capped
  dsimp only
  by_cases h4 : e.2.1.term = .z4
  · have hn : ¬ NormCX.Stop.numerical e := by
      rintro ⟨_,g,j,hg⟩
      rw [h4] at hg
      contradiction
    rw [if_pos h4,ReqStop.row_eq hd Q ε h p x w η H e hn]
    refine (mul_le_mul_of_nonneg_right hsplit
      (mul_nonneg (norm_nonneg _) (response_nn ..))).trans ?_
    exact (mul_le_mul_of_nonneg_left (hz e (List.get_mem _ o) h4) (Real.exp_pos _).le).trans
      (zPrice_discount hd Q ε h p x w η b c hr hc (List.get_mem _ o) hb)
  rw [if_neg h4,response_one hd Q ε h p x w η v c e h4,mul_one]
  by_cases hs : e.2.1.ch = .stop
  · rw [if_pos hs]
    exact mul_le_of_le_one_left (ReqStop.row_nn ..) (hsplit.trans hu)
  rw [if_neg hs,ReqStop.row_eq hd Q ε h p x w η H e (fun h => hs h.1)]
  by_cases hf : e.2.1.ch = .fore
  · rw [if_pos hf]
    refine le_min (mul_le_of_le_one_left (norm_nonneg _) (hsplit.trans hu)) ?_
    refine (mul_le_mul_of_nonneg_right hsplit (norm_nonneg _)).trans ?_
    exact (mul_le_mul_of_nonneg_left (fore_price hd Q ε h p x w η c hr ht hw hc o hf h4)
      (Real.exp_pos _).le).trans (fore_discount hd Q ε h p x w η b c hr hc o)
  rw [if_neg hf,payment,neg_add,Real.exp_add,mul_comm (Real.exp (-(J₀ _))),mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_min (mul_le_of_le_one_left (norm_nonneg _) hu) ?_)
    (Real.exp_pos _).le
  exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans
    (short_price hd Q ε h p x w η c ht hw hη o hf hs h4)

/-- Any further nonnegative factors (in particular the exponentials
of local kappa) can be attached without spending another discount. -/
theorem product_le (hr : 1 ≤ p.R) (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hη : η.1 ∈ indepSets x.P.G x.P.S) (hc : c ∈ C₀)
    (hb : ∀ i, 0 ≤ b i) (hz : ∀ e ∈ P7.ordered x c, e.2.1.term = .z4 →
      ‖U₀ e‖ * R₀ e ≤ Z₀ b e) (A : O₀ → ℝ) (hA : ∀ o, 0 ≤ A o) :
    Real.exp (-(∑ i ∈ Fibre.footprint L₀ c, 4 * P₂ i)) *
      ((∏ o : O₀, A o * ReqStop.row hd Q ε h p x w η H ((P7.ordered x c).get o)) *
        NormCX.Stop.readerCost hd Q ε h p x w η v c) ≤
    ∏ o : O₀, A o * K₀ o := by
  rw [reader_cost_eq]
  have hi := sum_issue hd Q ε h p x w hr hc P₂ (payment_nn hd Q ε h p x w η b)
  refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hi))
    (mul_nonneg (prod_nonneg fun k _ => mul_nonneg (hA k) (ReqStop.row_nn ..))
      (prod_nonneg fun _ _ => response_nn ..))).trans ?_
  rw [← sum_neg_distrib, Real.exp_sum, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun i _ => mul_nonneg (Real.exp_pos _).le
    (mul_nonneg (mul_nonneg (hA i) (ReqStop.row_nn ..)) (response_nn ..))) (fun i _ => ?_)
  rw [mul_assoc (A i),mul_left_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_left
    (capped_le hd Q ε h p x w η b v H c hr ht hw hη hc hb hz i) (hA i)

def price (γ : G₀) : ℝ :=
  let l := (C₀).get γ.1
  D0.tube hd ε h ^ P4cx.degree hd Q ε h p x w γ *
    (P4cx.outside hd Q ε h p x w η a γ *
      (∏ o : P7.Occ x l, capped hd Q ε h p x w η H l o)) *
        altCore.cperm hd ε h ^ (sigC hd Q ε h p x w γ).card

/-- One affordable translation of the time prices pays both the
forecasts and the readers uniformly over the whole tube. The stop
prices H and all the matrix tests are retained. -/
theorem prices_exist (hr : 1 ≤ p.R) (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hη : η.1 ∈ indepSets x.P.G x.P.S) :
    ∃ X : T₀ → ℝ, (∀ i, 0 ≤ X i) ∧ (∑ i, X i ≤ χ₀ * E₁ / 64) ∧
      ∀ H : T₀ → ℝ, (∀ i, 0 ≤ H i) → ∀ v ∈ InterpLog.tube (L₀).K.rv, ∀ γ : G₀,
        NormCX.mass hd Q ε h p x v w η a (H + X) γ ≤ price hd Q ε h p x w η a H γ := by
  obtain ⟨b,hb,hb',hz⟩ := zPrice_exists hd Q ε h p x w η a hr ht hw hη
  let X := fun i => 4 * payment hd Q ε h p x w η b i
  refine ⟨X,fun i => mul_nonneg (by norm_num) (payment_nn hd Q ε h p x w η b i),
    payment_sum hd Q ε h p x w η a b ht hw hb',?_⟩
  intro H hH v hv γ
  let l := (C₀).get γ.1
  have hl : l ∈ C₀ := List.get_mem _ _
  have hp := product_le hd Q ε h p x w η b v H l hr ht hw hη hl hb (hz v hv l hl)
    (fun _ => 1) (fun _ => zero_le_one)
  simp only [one_mul] at hp
  refine (ReqStop.mass_add_le hd Q ε h p x w η a v H hr hH X γ).trans ?_
  unfold ReqStop.cost price
  dsimp only
  rw [← mul_assoc (Real.exp (-_)),mul_left_comm (Real.exp (-_)),mul_left_comm (Real.exp (-_))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    hp (P4cx.outside_nonneg ..)) (pow_nonneg (D0.tube_pos hd ε h).le _))
    (pow_nonneg (altCore.cperm_pos hd ε h).le _)

theorem shortPrice_nn (r : RowD) : 0 ≤ shortPrice hd ε h r := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg (by norm_num) (by linarith only [hd2])) (altAgy.outputConst_nonneg d))
      (D0.reserve_pos hd h).le) (pow_nonneg (thetaR2_pos hd ε).le _)

theorem fixedForecast_nn (o : O₀) : 0 ≤ fixedForecast hd Q ε h p x w η c o := by
  unfold fixedForecast
  dsimp only
  split
  · exact le_rfl
  · exact mul_nonneg (P4cx.rootPrice_nonneg ..)
      (mul_nonneg (C_chan_pos hd ε h).le (mul_nonneg (Real.exp_pos _).le
        (inv_nonneg.mpr (rate_pos hd ε h).le)))

theorem capped_nn (o : O₀) : 0 ≤ K₀ o := by
  unfold capped
  dsimp only
  split_ifs
  · exact zPrice_nn hd Q ε h p x w c (fun _ => inv_nonneg.mpr (rate_pos hd ε h).le) _
  · exact ReqStop.row_nn ..
  · exact le_min (norm_nonneg _) (fixedForecast_nn ..)
  · exact mul_nonneg (Real.exp_pos _).le (le_min (norm_nonneg _) (shortPrice_nn ..))

theorem price_nn (γ : G₀) : 0 ≤ price hd Q ε h p x w η a H γ :=
  mul_nonneg (mul_nonneg (pow_nonneg (D0.tube_pos hd ε h).le _)
    (mul_nonneg (P4cx.outside_nonneg ..) (prod_nonneg fun _ _ => capped_nn ..)))
    (pow_nonneg (altCore.cperm_pos hd ε h).le _)


local notation "τ₁" => (D0.tube hd ε h)

def decay : CTerm → ℝ
  | .n16A j | .n16E j => Real.exp (-(((D0.stops hd ε h).δW) * j))
  | .static | .shortJ => 1
  | _ => 0

theorem decay_nn (t : CTerm) : 0 ≤ decay hd ε h t := by
  cases t <;> simp only [decay] <;> positivity

def amplitude (k : ℕ) : ℝ :=
  Real.exp (s₀ * k) * (C_chan hd ε h * (Real.exp (s₀ * k / 2) * ρ₀⁻¹))

theorem amplitude_nn (k : ℕ) : 0 ≤ amplitude hd ε h k :=
  mul_nonneg (Real.exp_pos _).le (mul_nonneg (C_chan_pos hd ε h).le
    (mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (rate_pos hd ε h).le)))

theorem fixedForecast_le (o : O₀) (k : D6.Index d x.t)
    (hi : D6.index x ((P7.ordered x c).get o).1 ((P7.ordered x c).get o).2 = some k)
    (hch : ((P7.ordered x c).get o).2.1.ch = .fore)
    (hz : ((P7.ordered x c).get o).2.1.term ≠ .z4) :
    fixedForecast hd Q ε h p x w η c o ≤
      decay hd ε h ((P7.ordered x c).get o).2.1.term * amplitude hd ε h k.len := by
  have hf : (F₀).stat k → (D6.actual x w L₀ (D6.Draw.status (D6.observed x L₀ p η))).flat k := by
    intro hs
    simp only [RowRep.flat, P4cx.actual_stat hd Q ε h p x w η k hs,Bool.true_or]
  have hn : 0 ≤ s₀ * (k.len : ℝ) := mul_nonneg (D0.small_pos hd h).le (Nat.cast_nonneg _)
  have hhalf : Real.exp (s₀ * k.len / 2) ≤ Real.exp (s₀ * k.len) :=
    Real.exp_le_exp.mpr (by linarith only [hn])
  simp only [fixedForecast,hi,amplitude]
  rw [← mul_assoc (decay hd ε h _)]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (C_chan_pos hd ε h).le
    (mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (rate_pos hd ε h).le)))
  unfold P4cx.rootPrice
  dsimp only
  split
  · exact mul_nonneg (decay_nn hd ε h _) (Real.exp_pos _).le
  · rename_i hu
    cases ht : ((P7.ordered x c).get o).2.1.term with
    | static | shortJ =>
      by_cases hs : (F₀).stat k
      · simp only [if_pos hs,decay,one_mul,le_refl]
      · simpa only [if_neg hs,decay,one_mul] using hhalf
    | n16A j | n16E j =>
      by_cases hs : (F₀).stat k
      · exact (hu (by
          simp only [unitFixedRow,hi,ht,unitBefore,hch]
          simp [D6.incrementA,D6.incrementE,hf hs])).elim
      · simp only [if_neg hs,decay]
        exact mul_le_mul_of_nonneg_left hhalf (Real.exp_pos _).le
    | z4 => exact (hz ht).elim
    | u2lo | u2hi _ | u4E _ _ =>
      exact (hu (by
        simp only [unitFixedRow,hi,ht,unitBefore,hch]
        simp)).elim

def foreWeight (t : CTerm) :=
  Real.exp (τ₁ * (foreTermKappa t : ℝ)) * decay hd ε h t

theorem foreWeight_nn (t : CTerm) : 0 ≤ foreWeight hd ε h t :=
  mul_nonneg (Real.exp_pos _).le (decay_nn hd ε h _)

def foreMenu : ℝ := 2 + 2 * (Real.exp τ₁ * (1 - Real.exp (-(((D0.stops hd ε h).δW)/2)))⁻¹)

theorem foreWeight_sum (T : Finset CTerm) : ∑ t ∈ T, foreWeight hd ε h t ≤ foreMenu hd ε h := by
  let N := T.sup foreTermKappa
  let S := ({CTerm.static,CTerm.shortJ} : Finset CTerm) ∪
    ((range N).image CTerm.n16A ∪ (range N).image CTerm.n16E)
  let f := foreWeight hd ε h
  have ht : ∑ t ∈ T ∩ S, f t = ∑ t ∈ T, f t := by
    refine sum_subset inter_subset_left fun t h₁ h₂ => ?_
    have hn : t ∉ S := fun hm => h₂ (mem_inter.mpr ⟨h₁,hm⟩)
    have hle : foreTermKappa t ≤ N := le_sup (f := foreTermKappa) h₁
    cases t <;> simp [f,foreWeight,decay,S,foreTermKappa] at hn hle ⊢ <;> omega
  have hf := foreWeight_nn hd ε h
  have hδ : 0 < ((D0.stops hd ε h).δW) := by
    change 0 < D0.levelRate hd / 16
    exact div_pos (D0.levelRate_pos hd) (by norm_num)
  have hg : ∑ j ∈ range N, Real.exp (τ₁ * ((1+j:ℕ) : ℝ)) * Real.exp (-(((D0.stops hd ε h).δW) * j)) ≤
      Real.exp τ₁ * (1 - Real.exp (-(((D0.stops hd ε h).δW)/2)))⁻¹ := by
    have hq : Real.exp (-(((D0.stops hd ε h).δW)/2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hδ])
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (geom_sum_le_inv (Real.exp_pos _).le hq N) (Real.exp_pos _).le)
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    simp only [Nat.cast_add,Nat.cast_one]
    linarith only [mul_le_mul_of_nonneg_right (tube_le_deltaW_half hd ε h) (Nat.cast_nonneg (α := ℝ) j)]
  have hA : ∑ t ∈ (range N).image CTerm.n16A, f t ≤
      Real.exp τ₁ * (1 - Real.exp (-(((D0.stops hd ε h).δW)/2)))⁻¹ := by
    rw [sum_image (by intro i _ j _ he; exact CTerm.n16A.inj he)]
    exact hg
  have hE : ∑ t ∈ (range N).image CTerm.n16E, f t ≤
      Real.exp τ₁ * (1 - Real.exp (-(((D0.stops hd ε h).δW)/2)))⁻¹ := by
    rw [sum_image (by intro i _ j _ he; exact CTerm.n16E.inj he)]
    exact hg
  have hS : ∑ t ∈ ({CTerm.static,CTerm.shortJ} : Finset CTerm), f t ≤ 2 := by
    rw [sum_insert (by simp),sum_singleton]
    norm_num [f,foreWeight,foreTermKappa,decay]
  refine (le_of_eq ht.symm).trans ((sum_le_sum_of_subset_of_nonneg inter_subset_right
    (fun t _ _ => hf t)).trans ?_)
  have hunion {U V : Finset CTerm} :
      ∑ t ∈ U ∪ V, f t ≤ (∑ t ∈ U, f t) + ∑ t ∈ V, f t :=
    (le_add_of_nonneg_right (sum_nonneg (s := U ∩ V) (f := f) fun t _ => hf t)).trans_eq
      (sum_union_inter (s₁ := U) (s₂ := V) (f := f))
  unfold S
  refine hunion.trans ?_
  rw [foreMenu,two_mul]
  exact add_le_add hS (hunion.trans (add_le_add hA hE))

/-- Bound an arbitrary selected menu of actual forecast occurrences,
including both signs at each retained depth and their kappa exponent. -/
theorem forecast_menu {ι : Type*} (D : Finset ι)
    (l : ι → List (Part d x.t)) (k₀ : ∀ o, P7.Occ x (l o)) (n : ℕ)
    (hk : ∀ o ∈ D, ∃ k : D6.Index d x.t,
      D6.index x ((P7.ordered x (l o)).get (k₀ o)).1 ((P7.ordered x (l o)).get (k₀ o)).2 = some k ∧ k.len = n)
    (hch : ∀ o ∈ D, ((P7.ordered x (l o)).get (k₀ o)).2.1.ch = .fore)
    (hz : ∀ o ∈ D, ((P7.ordered x (l o)).get (k₀ o)).2.1.term ≠ .z4)
    (hi : Set.InjOn (fun o => ((P7.ordered x (l o)).get (k₀ o)).2.1.term) D) :
    ∑ o ∈ D, Real.exp (τ₁ * (foreTermKappa ((P7.ordered x (l o)).get (k₀ o)).2.1.term : ℝ)) *
      fixedForecast hd Q ε h p x w η (l o) (k₀ o) ≤ foreMenu hd ε h * amplitude hd ε h n := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (foreWeight_sum hd ε h (D.image fun o => ((P7.ordered x (l o)).get (k₀ o)).2.1.term))
    (amplitude_nn hd ε h n))
  rw [sum_image hi,sum_mul]
  refine sum_le_sum fun o ho => ?_
  obtain ⟨k,hk',hl⟩ := hk o ho
  rw [← hl]
  rw [foreWeight,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (fixedForecast_le hd Q ε h p x w η (l o) (k₀ o) k hk' (hch o ho) (hz o ho)) (Real.exp_pos _).le

def zMenu : ℝ :=
  Real.exp τ₁ * zRadius hd ε h 0 * (1 - Real.exp (-(aZ2 hd ε/2)))⁻¹ * ρ₀⁻¹

theorem zLevel_le (j : ℕ) :
    Real.exp (τ₁ * ((1+j : ℕ) : ℝ)) * zRadius hd ε h j ≤
    Real.exp τ₁ * zRadius hd ε h 0 * Real.exp (-(aZ2 hd ε / 2)) ^ j := by
  have h0 : zRadius hd ε h j = zRadius hd ε h 0 *
      Real.exp (-(3 * aZ2 hd ε / 4 * (j : ℝ))) := by
    simp [zRadius]
  rw [h0, mul_left_comm, mul_comm (Real.exp τ₁), mul_assoc, ← Real.exp_nat_mul,
    ← Real.exp_add, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (zRadius_nn ..)
  simp only [Nat.cast_add,Nat.cast_one]
  linarith only [mul_le_mul_of_nonneg_right (tube_le_aZ2 hd ε h) (Nat.cast_nonneg (α := ℝ) j)]

theorem zLevel_sum (T : Finset ℕ) :
    ∑ j ∈ T, Real.exp (τ₁ * ((1+j : ℕ) : ℝ)) * zRadius hd ε h j * ρ₀⁻¹ ≤
      zMenu hd ε h := by
  unfold zMenu
  rw [← sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (rate_pos hd ε h).le)
  refine (sum_le_sum fun j _ => zLevel_le hd ε h j).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.exp_pos _).le (zRadius_nn ..))
  have hx : Real.exp (-(aZ2 hd ε / 2)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (half_pos (aZ2_pos hd ε)))
  refine le_trans ?_ (geom_sum_le_inv (Real.exp_pos _).le hx (T.sup id + 1))
  exact sum_le_sum_of_subset_of_nonneg
    (fun j hj => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hj)))
    (fun _ _ _ => pow_nonneg (Real.exp_pos _).le _)

/-- All Z4 change radii under a fixed short label have a summable
kappa-weighted menu. The remaining trajectory cost is separate. -/
theorem zMenu_le {ι : Type*} (D : Finset ι) (l : ι → List (Part d x.t)) (e : ι → P7.Entry d)
    (hi : Set.InjOn (fun o => (e o).2.1.rho) D) :
    ∑ o ∈ D, Real.exp (τ₁ * ((1 + (e o).2.1.rho : ℕ) : ℝ)) *
      zPrice hd Q ε h p x w (l o) (fun _ => ρ₀⁻¹) (e o) ≤ zMenu hd ε h := by
  refine le_trans ?_ (zLevel_sum hd ε h (D.image fun o => (e o).2.1.rho))
  rw [sum_image hi]
  refine sum_le_sum fun o _ => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (((min_le_right _ _).trans (min_le_right _ _)).trans
    (mul_le_mul_of_nonneg_right ((zRestricted_le ..).trans (zEnvelope_le ..)) (inv_nonneg.mpr (rate_pos hd ε h).le)))
    (Real.exp_pos _).le

end CritFPTAS.CA1V2J.P16.P16K3.ReqRead
end


/-! The physical terminal menu under the same time charge as the
short-row branch of the component price. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRead
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words ConcreteD
open P16 altAgy altAgy.W2 altAgy.ShiftedN15 altAgyR2 SCStops ShortForm
open private ShortForm.triv_zero ShortForm.static_le ShortForm.outside_zero
  ShortForm.kappa_static ShortForm.kappa_low ShortForm.kappa_high from CritFPTAS.CA1V2_P16K3_ShortMenu
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4096
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
  (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
  (hw : (x.P.bareRun w).isSome) (hs : SampleGood hd Q ε h p x η)
local notation "L₀" => (plan hd Q ε h)
local notation "D₀" => (D6.observed x L₀ p η)
local notation "α₀" => (auxSrc hd Q ε h x w (D6.Draw.status D₀))
local notation "ι₀" => (StopsSrc.ι α₀)
local notation "A₀" => (D6.actual x w L₀ (D6.Draw.status D₀))
local notation "U₀" => (MarkerScale.energy hd Q ε h p x w η)
local notation "t₀" => (fun i : ι₀ => Stop.issuerTime (Subtype.val i))
local notation "τ₀" => (D0.tube hd ε h)

section
variable (J : IRec2 d) (j : Fin x.t) (s : Fin d) (r : RowD)
local notation "i₀" => (Sum.inr (Fin.castSucc j,s) : D6.Index d x.t)
local notation "R₀" => (SCLevels.LvRows.R (RowRep.F A₀) i₀)
local notation "N₀" => (D4.lowRange L₀ r)
local notation "B₀" => (queryPrice hd ε h (RowD.traj r) (Option.getD (Option.map Prod.fst (RowD.alt r)) 0))
local notation "P₀" => (Terminal.price hd ε h r)

local notation "T₀" => (terminalRate hd ε h)
local notation "L₂" => (Real.exp (-(terminalCharge hd Q ε h p x w η j.castSucc)))
variable (hch : r.ch = .phys)
include hch hw hs
variable (hpos : r.pos = j.val) (hlegs : ∀ leg ∈ r.legs, leg.length ≤ Terminal.size r + 6)
  (hsz : Terminal.size r ≤ x.t + 2 * Fintype.card x.V + 4)
include hpos hlegs hsz

theorem corr_discounted :
    L₂ * (‖unitBefore L₀ p x w η J (withTerm L₀ r .u2lo) i₀‖ +
      ∑ n ∈ Ico N₀ R₀, Real.exp (κ_sh_in hd * n) *
        ‖unitBefore L₀ p x w η J (withTerm L₀ r (.u2hi n)) i₀‖) ≤
      P₀ * T₀⁻¹ := by
  by_cases hm : i₀ ∈ rowsL (D6.auxiliary x w L₀ (D6.Draw.status D₀))
  · let i : ι₀ := ⟨i₀,hm⟩
    have ht : 1 ≤ x.t := Nat.succ_le_of_lt ((Nat.zero_le j.val).trans_lt j.isLt)
    have hb := terminal_discount hd Q ε h p x w η ht hw hs J r (Or.inl hch)
      i (j.val,s) rfl hpos hlegs hsz
    have hs' : atPos hd Q ε h p x w η i = j.castSucc := by
      change (D6.atFin (x.t+1) j.val).getD (Fin.last x.t) = j.castSucc
      rw [D6.atFin, dif_pos (Nat.lt_succ_of_lt j.isLt)]
      rfl
    have hi : i.1.len = 0 := rfl
    rw [hs', hi, Nat.cast_zero, mul_zero, zero_div, Real.exp_zero, one_div] at hb
    refine le_trans (le_of_eq ?_) hb
    have hlo : withTerm L₀ r .u2lo = {r with term := .u2lo, qry := N₀} := rfl
    have hhi (n : ℕ) : withTerm L₀ r (.u2hi n) = {r with term := .u2hi n} := rfl
    simp only [Terminal.corrections, i, before_initial, matScale, hch, reduceCtorEq,
      if_false, one_mul, hlo, hhi]
  · have hv := ShortForm.triv_zero hd Q ε h p x w η J j s r hch hm
    simp only [hv, norm_zero, mul_zero, sum_const_zero, add_zero]
    exact mul_nonneg (Terminal.price_nonneg hd ε h r) (inv_nonneg.mpr (terminalRate_pos hd ε h).le)

theorem row_discounted (T : Finset CTerm) (A : ℝ) (hA : 0 ≤ A) :
    L₂ * (∑ c ∈ T, (if c = .static then A else 1) *
      (Real.exp (τ₀ * ((withTerm L₀ r c).kappa : ℝ)) * ‖unitBefore L₀ p x w η J (withTerm L₀ r c) i₀‖)) ≤
      B₀ * P₀ * (A + T₀⁻¹) := by
  let f (c : CTerm) := (if c = .static then A else 1) *
    (Real.exp (τ₀ * ((withTerm L₀ r c).kappa : ℝ)) * ‖unitBefore L₀ p x w η J (withTerm L₀ r c) i₀‖)
  let S := insert CTerm.static (insert CTerm.u2lo ((Ico N₀ R₀).image CTerm.u2hi))
  have hf (c : CTerm) : 0 ≤ f c :=
    mul_nonneg (ite_nonneg hA zero_le_one) (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
  have ht : ∑ c ∈ T, f c ≤ ∑ c ∈ S, f c := by
    have he : ∑ c ∈ T ∩ S, f c = ∑ c ∈ T, f c := by
      refine sum_subset inter_subset_left ?_
      intro c hc hn
      have hn' : c ∉ S := fun hh => hn (mem_inter.mpr ⟨hc,hh⟩)
      simp only [f, ShortForm.outside_zero hd Q ε h p x w η J j s r hch c hn', norm_zero, mul_zero]
    rw [← he]
    exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun c _ _ => hf c
  refine (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le).trans ?_
  have hB := (queryPrice_pos hd ε h r.traj ((r.alt.map Prod.fst).getD 0)).le
  have hK : f .static ≤ B₀ * P₀ * A := by
    rw [mul_comm _ A]
    simp only [f, if_true]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (ShortForm.kappa_static hd Q ε h r)
      (ShortForm.static_le hd Q ε h p x w η hw hs J j s r hch) (norm_nonneg _) hB) hA
  unfold S
  rw [sum_insert (by simp [mem_image]), sum_insert (by simp [mem_image]), sum_image
    (show Set.InjOn CTerm.u2hi ↑(Ico N₀ R₀) from fun _ _ _ _ he => CTerm.u2hi.inj he),
    mul_add L₂, mul_add (B₀ * P₀)]
  have hL : L₂ ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (terminalCharge_nn hd Q ε h p x w η j.castSucc))
  refine add_le_add ((mul_le_of_le_one_left (hf _) hL).trans hK) ?_
  rw [mul_assoc B₀]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (corr_discounted hd Q ε h p x w η hw hs J j s r hch hpos hlegs hsz) hB)
  rw [mul_left_comm B₀ L₂]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [mul_add,mul_sum]
  apply add_le_add
  · simp only [f, reduceCtorEq, if_false, one_mul]
    exact mul_le_mul_of_nonneg_right (ShortForm.kappa_low hd Q ε h r) (norm_nonneg _)
  · refine sum_le_sum fun n _ => ?_
    simp only [f, reduceCtorEq, if_false, one_mul]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ShortForm.kappa_high hd Q ε h (shifted_mark hd) (shifted_slope hd) r n) (norm_nonneg _)
end

end CritFPTAS.CA1V2J.P16.P16K3.ReqRead
end

/-! Local prices of forecast and Z4 labels, including the full row degree.
On a stop, the distance supplied by the Z8 estimate is precisely its gap. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRead
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words SC.Proj SCShort P16 P16K
open Classical altAgy altAgy.W2 altAgyR2 ConcreteD
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (H : Fin (x.t+1) → ℝ)
  (c : List (Part d x.t)) (o : P7.Occ x c)
local notation "L₀" => (plan hd Q ε h)
local notation "s₀" => (D0.small hd ε)
local notation "β₀" => (D0.tube hd ε h)
local notation "a₀" => (cZ8 hd ε (CgZ4 hd ε))
local notation "ρ₀" => (rate hd ε h)
local notation "e₀" => (List.get (P7.ordered x c) o)
local notation "K₀" => (capped hd Q ε h p x w η H c o)
local notation "V₀" => (Real.exp (β₀ * (RowD.kappa (Prod.fst (Prod.snd e₀)) : ℝ)) * K₀)

/-- The tube also fits the distance exponent, with room for the stop gaps in baseGrade. -/
theorem tube_le_cZ8 : 256 * β₀ ≤ a₀ := by
  have hcost : CgZ4 hd ε + 2 ≤ 4 * D0.auxPrice d s₀ := by
    have hl : D0.len d s₀ ≤ D0.buffer d s₀ := by
      unfold D0.buffer D0.disp D0.last Probe2Layout.Blast
      omega
    have hs : 2 * D0.gap d s₀ + 4 ≤ D0.sitePrice d s₀ := by
      unfold D0.sitePrice
      exact le_trans (show _ ≤ D0.span d s₀ + 2 * D0.gap d s₀ + 4 by omega)
        ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
          (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
    unfold CgZ4 D0.auxPrice
    have hg : 4 * D0.buffer d s₀ + 5 ≤ D0.gap d s₀ := le_max_right _ _
    omega
  have hcost' : (CgZ4 hd ε : ℝ) + 2 ≤ 4 * (D0.auxPrice d s₀ : ℝ) := by exact_mod_cast hcost
  have ha : (D0.activity hd ε h).choose ≤ s₀ :=
    (altAgy.activity_le_small_div_envelope hd ε h).trans
      (div_le_self (D0.small_pos hd h).le (by linarith only [altOpusPI.envelope_ge_two hd ε h]))
  have hp : β₀ * ((CgZ4 hd ε : ℝ) + 2) ≤ 2 * s₀ := by
    have ht := D0.tube_pos hd ε h
    linarith only [mul_le_mul_of_nonneg_left hcost' ht.le,ht,
      mul_pos ht (D0.envelope_pos hd ε h), (D0.tube_mul_divisor_le hd ε h).trans ha]
  have hb : 1536 * s₀ ≤ etaZ8 hd ε := by
    have hc : 0 < (D0.cap hd ε : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (by decide : 0 < 97) (D0.cap_ge hd ε)
    have hl := ConcreteCA1.L.log_pos_of_two_le hd
    unfold D0.small etaZ8 aZ2
    field_simp
    linarith only [hl,mul_le_mul_of_nonneg_right (beta_le_tiny_log hd ε h) hc.le,mul_pos hl hc]
  unfold cZ8
  rw [le_div_iff₀ (by positivity)]
  linarith only [hp,hb]

def walkCost (r : RowD) : ℕ :=
  r.traj + match r.alt with | some (j,_) => 1 + j | none => 0

def foreLen (I : IRec2 d) (q : D4.Inc d) : ℕ :=
  if q.2.nm.isSome then I.base.term.span else 0

def foreCode (I : IRec2 d) (q : D4.Inc d) : ℝ :=
  Real.exp (β₀ * walkCost q.1) * foreWeight hd ε h q.1.term * amplitude hd ε h (foreLen I q)

theorem foreCode_nn (I : IRec2 d) (q : D4.Inc d) : 0 ≤ foreCode hd ε h I q :=
  mul_nonneg (mul_nonneg (Real.exp_pos _).le (foreWeight_nn ..)) (amplitude_nn ..)

theorem tilt_decay (r : RowD) :
    Real.exp (β₀ * (r.kappa : ℝ)) * decay hd ε h r.term =
      Real.exp (β₀ * walkCost r) * foreWeight hd ε h r.term := by
  cases ht : r.term <;> cases ha : r.alt <;> simp [ht,ha,RowD.kappa,walkCost,foreWeight,decay,foreTermKappa,
    mul_add,Real.exp_add,mul_assoc]

theorem capped_fore_le (hch : (e₀).2.1.ch = .fore) (hz : (e₀).2.1.term ≠ .z4) :
    K₀ ≤ ‖unitFixedRow L₀ p x w hd η e₀‖ := by
  have hs : (e₀).2.1.ch ≠ .stop := by rw [hch]; decide
  simp only [capped,if_neg hz,if_neg hs,if_pos hch]
  exact min_le_left _ _

theorem capped_fore (hch : (e₀).2.1.ch = .fore) (hz : (e₀).2.1.term ≠ .z4) :
    V₀ ≤ foreCode hd ε h (e₀).1 (e₀).2 := by
  have foreLen_eq (I : IRec2 d) (q : D4.Inc d) {i : D6.Index d x.t}
      (hi : D6.index x I q = some i) (w : Word d x.t) :
      foreLen I q = i.len := by
    let b : D8.Request x := ⟨w,I,q,i⟩
    by_cases hn : q.2.nm.isSome
    · obtain ⟨j,hj,_,hl,_⟩ := P7.ordinary_index x b hi hn
      change i = .inl j at hj
      rw [foreLen,if_pos hn,hj]
      exact hl.symm
    · obtain ⟨j,k,hj,_⟩ := P7.directional_index x b hi (Option.not_isSome_iff_eq_none.mp hn)
      change i = .inr (j,k) at hj
      rw [foreLen,if_neg hn,hj]
      rfl

  have hs : (e₀).2.1.ch ≠ .stop := by rw [hch]; decide
  simp only [capped,if_neg hz,if_neg hs,if_pos hch]
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.exp_pos _).le).trans ?_
  cases hi : D6.index x (e₀).1 (e₀).2 with
  | none =>
    simp only [fixedForecast,hi,mul_zero]
    exact foreCode_nn ..
  | some k =>
    refine (mul_le_mul_of_nonneg_left
      (fixedForecast_le hd Q ε h p x w η c o k hi hch hz) (Real.exp_pos _).le).trans_eq ?_
    rw [← mul_assoc,tilt_decay,foreCode,foreLen_eq _ _ hi w]

def zWeight (j : ℕ) :=
  Real.exp (β₀ * ((1+j : ℕ) : ℝ)) * zRadius hd ε h j * ρ₀⁻¹

theorem zWeight_nn (j : ℕ) : 0 ≤ zWeight hd ε h j :=
  mul_nonneg (mul_nonneg (Real.exp_pos _).le (zRadius_nn ..))
    (inv_nonneg.mpr (rate_pos ..).le)

def zCode (I : IRec2 d) (q : D4.Inc d) : ℝ :=
  match reqShortLabel hd Q ε h p x (P7.ask x w hd (I,q)) with
  | none => 0
  | some ℓ => Real.exp (β₀ * walkCost q.1 - a₀ * ((ℓ.m0 : ℝ) + (ℓ.gDist : ℝ))) *
      zWeight hd ε h q.1.rho

theorem zCode_nn (I : IRec2 d) (q : D4.Inc d) :
    0 ≤ zCode hd Q ε h p x w I q := by
  unfold zCode
  split
  · exact le_rfl
  · exact mul_nonneg (Real.exp_pos _).le (zWeight_nn ..)

theorem capped_z4 (hz : (e₀).2.1.term = .z4) :
    V₀ ≤ zCode hd Q ε h p x w (e₀).1 (e₀).2 := by
  have kappa_z4 (r : RowD) (hz : r.term = .z4) :
      r.kappa = walkCost r + (1 + r.rho) := by
    cases ha : r.alt <;> simp [RowD.kappa,hz,walkCost,ha]

  simp only [capped,if_pos hz]
  unfold zCode
  rw [show ((e₀).1,(e₀).2) = e₀ from rfl]
  cases ht : reqShortLabel hd Q ε h p x (P7.ask x w hd e₀) with
  | none =>
    refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.exp_pos _).le).trans_eq ?_
    simp only [z10RowBound,ht,mul_zero]
  | some ℓ =>
    have hb := mul_le_mul_of_nonneg_right (zRestricted_le hd Q ε h p x w e₀)
      (inv_nonneg.mpr (rate_pos hd ε h).le)
    refine (mul_le_mul_of_nonneg_left (((min_le_right _ _).trans (min_le_right _ _)).trans hb)
      (Real.exp_pos _).le).trans_eq ?_
    simp only [zEnvelope,zExponent,ht,zWeight,kappa_z4 _ hz,Nat.cast_add,mul_add,
      sub_eq_add_neg,Real.exp_add]
    ring

theorem zCode_stop (I : IRec2 d) (q : D4.Inc d) (hs : q.1.ch = .stop) :
    zCode hd Q ε h p x w I q =
      Real.exp (β₀ * walkCost q.1 - a₀ * D5.stopGap I.base q.1.pos) *
        zWeight hd ε h q.1.rho := by
  simp [zCode,reqShortLabel,P7.ask,hs,ShortLabel.m0,ShortLabel.routes,ShortLabel.gDist,unionLen]

theorem zCode_fore (I : IRec2 d) (q : D4.Inc d) (hs : q.1.ch = .fore) :
    zCode hd Q ε h p x w I q =
      Real.exp (β₀ * walkCost q.1) * zWeight hd ε h q.1.rho := by
  simp [zCode,reqShortLabel,P7.ask,hs,ShortLabel.m0,ShortLabel.routes,ShortLabel.gDist,unionLen]

/-- Erased input displayed in full to avoid a dependency on the matrix inversion module. -/
def entryCore (q : D4.Inc d) : D4.Inc d :=
  let a : D4.Inc d := (D4.eraseRow q.1,D4.eraseOut q.2)
  if a.1.ch = .mat then ({a.1 with tgt := none},{a.2 with rcv := none}) else a

theorem foreCode_congr (I J : IRec2 d) (q : D4.Inc d) (ht : I.base.term = J.base.term) :
    foreCode hd ε h I q = foreCode hd ε h J (entryCore q) := by
  have hj : foreCode hd ε h I q = foreCode hd ε h J q := by
    simp only [foreCode,foreLen,ht]
  refine hj.trans ?_
  simp only [entryCore]
  split <;> unfold D4.eraseRow D4.eraseOut <;> cases q.2.out <;> split_ifs <;> rfl

theorem zCode_congr (I J : IRec2 d) (q : D4.Inc d) (ht : I.base.term = J.base.term)
    (hm : I.base.tmark = J.base.tmark) (hp : I.base.strPiv = J.base.strPiv) :
    zCode hd Q ε h p x w I q = zCode hd Q ε h p x w J (entryCore q) := by
  have hi : D6.index x I q = D6.index x J q := by simp only [D6.index,ht]
  have hl : reqShortLabel hd Q ε h p x (P7.ask x w hd (I,q)) =
      reqShortLabel hd Q ε h p x (P7.ask x w hd (J,q)) := by
    cases hch : q.1.ch <;>
      simp only [reqShortLabel,D5.stopGap,D8.tree,P7.ask,hi,hm,hp,hch] <;> rfl
  calc
    _ = zCode hd Q ε h p x w J q := by rw [zCode,zCode,hl]
    _ = _ := by
      simp only [entryCore]
      split <;> unfold D4.eraseRow D4.eraseOut <;> cases q.2.out <;> split_ifs <;> rfl

def zJoint (I : IRec2 d) (q : D4.Inc d) : ℝ :=
  if q.1.ch = .mat then min (zCode hd Q ε h p x w I q)
    (Real.exp (β₀ * q.1.kappa) * matUniform hd ε h q.1)
  else zCode hd Q ε h p x w I q

theorem zJoint_nn (I : IRec2 d) (q : D4.Inc d) : 0 ≤ zJoint hd Q ε h p x w I q :=
  ite_nonneg (le_min (zCode_nn ..) (mul_nonneg (Real.exp_pos _).le (matUniform_nn ..))) (zCode_nn ..)

theorem zJoint_le (I : IRec2 d) (q : D4.Inc d) :
    zJoint hd Q ε h p x w I q ≤ zCode hd Q ε h p x w I q := by
  unfold zJoint
  split
  · exact min_le_left _ _
  · exact le_rfl

theorem zJoint_nonmat (I : IRec2 d) (q : D4.Inc d) (hm : q.1.ch ≠ .mat) :
    zJoint hd Q ε h p x w I q = zCode hd Q ε h p x w I q := if_neg hm

theorem zJoint_mat_le (I : IRec2 d) (q : D4.Inc d) (hm : q.1.ch = .mat) :
    zJoint hd Q ε h p x w I q ≤ Real.exp (β₀ * q.1.kappa) * matUniform hd ε h q.1 := by
  rw [zJoint,if_pos hm]
  exact min_le_right _ _

theorem zJoint_congr (I J : IRec2 d) (q : D4.Inc d) (ht : I.base.term = J.base.term)
    (hm : I.base.tmark = J.base.tmark) (hp : I.base.strPiv = J.base.strPiv) :
    zJoint hd Q ε h p x w I q = zJoint hd Q ε h p x w J (entryCore q) := by
  rw [zJoint,zJoint,zCode_congr hd Q ε h p x w I J q ht hm hp]
  have he : (entryCore q).1.ch = q.1.ch ∧ (entryCore q).1.kappa = q.1.kappa ∧
      matUniform hd ε h (entryCore q).1 = matUniform hd ε h q.1 := by
    simp only [entryCore,D4.eraseRow]
    split_ifs <;> exact ⟨rfl,rfl,rfl⟩
  rw [he.1,he.2.1,he.2.2]

theorem capped_zJoint (hz : (e₀).2.1.term = .z4) :
    V₀ ≤ zJoint hd Q ε h p x w (e₀).1 (e₀).2 := by
  have hc := capped_z4 hd Q ε h p x w η H c o hz
  unfold zJoint
  split
  · rename_i hm
    refine le_min hc (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    simp only [capped,if_pos hz]
    exact zPrice_mat_le hd Q ε h p x w c _ _ hm
  · exact hc

theorem zCode_le (I : IRec2 d) (q : D4.Inc d) :
    zCode hd Q ε h p x w I q ≤ Real.exp (β₀ * walkCost q.1) * zWeight hd ε h q.1.rho := by
  unfold zCode
  split
  · exact mul_nonneg (Real.exp_pos _).le (zWeight_nn ..)
  · refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (sub_le_self _ ?_)) (zWeight_nn ..)
    exact mul_nonneg (cZ8_pos hd ε _).le (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- A fixed list of legs and a fixed alternative can be charged just once
over every admissible depth. A single lower bound on distance is retained. -/
theorem zCode_sum (I : IRec2 d) (T : Finset (D4.Inc d))
    (N : ℕ) (B : ℝ) (hs : ∀ q ∈ T, walkCost q.1 = N)
    (hi : Set.InjOn (fun q : D4.Inc d => q.1.rho) T)
    (hb : ∀ q ∈ T, ∀ ℓ, reqShortLabel hd Q ε h p x (P7.ask x w hd (I,q)) = some ℓ →
      B ≤ (ℓ.m0 : ℝ) + (ℓ.gDist : ℝ)) :
    (∑ q ∈ T, zCode hd Q ε h p x w I q) ≤ Real.exp (β₀ * N - a₀ * B) * zMenu hd ε h := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (zLevel_sum hd ε h (T.image fun q => q.1.rho))
    (Real.exp_pos _).le)
  rw [sum_image hi,mul_sum]
  refine sum_le_sum fun q hq => ?_
  change _ ≤ _ * zWeight hd ε h q.1.rho
  unfold zCode
  split
  · exact mul_nonneg (Real.exp_pos _).le (zWeight_nn ..)
  · rename_i ℓ he
    rw [hs q hq]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (sub_le_sub_left
      (mul_le_mul_of_nonneg_left (hb q hq ℓ he) (cZ8_pos hd ε _).le) _)) (zWeight_nn ..)

theorem foreCode_sum (I : IRec2 d) (T : Finset (D4.Inc d))
    (n : ℕ) (hs : ∀ q ∈ T, walkCost q.1 = 0) (hn : ∀ q ∈ T, foreLen I q = n)
    (hi : Set.InjOn (fun q : D4.Inc d => q.1.term) T) :
    (∑ q ∈ T, foreCode hd ε h I q) ≤ foreMenu hd ε h * amplitude hd ε h n := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (foreWeight_sum hd ε h (T.image fun q => q.1.term))
    (amplitude_nn hd ε h n))
  rw [sum_image hi,sum_mul]
  refine sum_le_sum fun q hq => ?_
  simp only [foreCode,hs q hq,hn q hq,Nat.cast_zero,mul_zero,Real.exp_zero,one_mul,le_refl]

end CritFPTAS.CA1V2J.P16.P16K3.ReqRead
end

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRead
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words SC.Proj SCShort P16 P16K
open Classical altAgy altAgy.W2 altAgyR2 ConcreteD
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (H : Fin (x.t+1) → ℝ)
  (c : List (Part d x.t)) (F : IRec2 d → D4.Inc d → ℝ)
open ReqLayout (front back listEntries)
local notation "L₀" => (plan hd Q ε h)
local notation "β₀" => (D0.tube hd ε h)
local notation "a₀" => (cZ8 hd ε (CgZ4 hd ε))
local notation "e₀" => (List.get (P7.ordered x c))
local notation "K₀" => (capped hd Q ε h p x w η H c)
local notation "V₀" => (fun o => Real.exp (β₀ * (RowD.kappa (Prod.fst (Prod.snd (e₀ o))) : ℝ)) * K₀ o)

local notation "s₀" => (D0.small hd ε)
local notation "b₀" => (aZ2 hd ε)
local notation "ρ₀" => (rate hd ε h)
local notation "C₀" => (CgZ4 hd ε)

def frontFee (e : P7.Entry d) : ℝ :=
  if ReqLayout.live e then 1 else
  if (ReqLayout.query e).2 ≤ C₀ + 2*e.2.1.rho then
    Real.exp (-(a₀ * (ReqLayout.query e).2)) * zWeight hd ε h e.2.1.rho
  else 0

theorem frontFee_nn (e : P7.Entry d) : 0 ≤ frontFee hd ε h e :=
  ite_nonneg zero_le_one (ite_nonneg (mul_nonneg (Real.exp_pos _).le (zWeight_nn ..)) le_rfl)

theorem frontFee_le_gap (e : P7.Entry d) (hne : ReqLayout.live e = false) :
    frontFee hd ε h e ≤ Real.exp (-(a₀ * (ReqLayout.query e).2)) * zWeight hd ε h e.2.1.rho := by
  rw [frontFee, if_neg (by rw [hne]; decide)]
  split
  · exact le_rfl
  · exact mul_nonneg (Real.exp_pos _).le (zWeight_nn ..)

def zWeightTail (j : ℕ) :=
  Real.exp β₀ * zRadius hd ε h 0 * Real.exp (-(b₀/4) * j) * ρ₀⁻¹

theorem zWeightTail_nn (j : ℕ) : 0 ≤ zWeightTail hd ε h j :=
  mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (zRadius_nn ..)) (Real.exp_pos _).le)
    (inv_nonneg.mpr (rate_pos hd ε h).le)

theorem zWeightTail_sum (T : Finset ℕ) :
    (∑ j ∈ T, zWeightTail hd ε h j) ≤ Real.exp β₀ * zRadius hd ε h 0 *
      (1 - Real.exp (-(b₀/4)))⁻¹ * ρ₀⁻¹ := by
  unfold zWeightTail
  rw [← sum_mul,← mul_sum]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (Real.exp_pos _).le (zRadius_nn ..))) (inv_nonneg.mpr (rate_pos hd ε h).le)
  have hx : Real.exp (-(b₀/4)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos (aZ2_pos hd ε) (by norm_num)))
  refine le_trans ?_ (geom_sum_le_inv (Real.exp_pos _).le hx (T.sup id + 1))
  simp_rw [mul_comm (-(b₀/4)), Real.exp_nat_mul]
  exact sum_le_sum_of_subset_of_nonneg
    (fun j hj => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hj)))
    (fun _ _ _ => pow_nonneg (Real.exp_pos _).le _)

theorem frontFee_le_affine (e : P7.Entry d) (hne : ReqLayout.live e = false) :
    frontFee hd ε h e ≤ Real.exp (32*s₀*C₀ - 32*s₀*(ReqLayout.query e).2) *
      zWeightTail hd ε h e.2.1.rho := by
  let g := (ReqLayout.query e).2
  let j := e.2.1.rho
  by_cases hg : g ≤ C₀ + 2*j
  · have hr : 64*s₀ ≤ b₀/4 := by
      have hc : 0 < (D0.cap hd ε : ℝ) := by
        exact_mod_cast lt_of_lt_of_le (by decide : 0 < 97) (D0.cap_ge hd ε)
      have hl := ConcreteCA1.L.log_pos_of_two_le hd
      unfold D0.small aZ2
      field_simp
      linarith only [hl,mul_le_mul_of_nonneg_right (beta_le_tiny_log hd ε h) hc.le,mul_pos hl hc]
    have hk : (g : ℝ) ≤ (C₀ : ℝ) + 2*j := by exact_mod_cast hg
    have hx : Real.exp (-(a₀ * g)) * Real.exp (-(b₀/2)) ^ j ≤
        Real.exp (32*s₀*C₀ - 32*s₀*g) * Real.exp (-(b₀/4) * j) := by
      rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      linarith only [mul_le_mul_of_nonneg_left hk (D0.small_pos hd h).le,
        mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) j),
        mul_nonneg (cZ8_pos hd ε C₀).le (Nat.cast_nonneg (α := ℝ) g)]
    have hn := inv_nonneg.mpr (rate_pos hd ε h).le
    refine (frontFee_le_gap hd ε h e hne).trans ?_
    unfold zWeight zWeightTail
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (zLevel_le hd ε h j) hn) (Real.exp_pos _).le).trans ?_
    have hl := mul_le_mul_of_nonneg_left hx
      (mul_nonneg (mul_nonneg (Real.exp_pos β₀).le (zRadius_nn hd ε h 0)) hn)
    exact le_trans (le_of_eq (by dsimp only [g,j]; ring)) (hl.trans_eq (by dsimp only [g,j]; ring))
  · rw [frontFee, if_neg (by rw [hne]; decide), if_neg hg]
    exact mul_nonneg (Real.exp_pos _).le (zWeightTail_nn ..)

def leafFee (I : IRec2 d) (q : D4.Inc d) : ℝ :=
  if q.1.term = .z4 then
    if q.1.ch = .stop ∧ ¬D5.stopGap I.base q.1.pos ≤ C₀ + 2*q.1.rho then 0
    else zJoint hd Q ε h p x w I q
  else
  if q.1.ch = .fore then foreCode hd ε h I q else
  if q.1.ch = .stop then 1 else F I q

local notation "f₀" => (leafFee hd Q ε h p x w F)

theorem leafFee_nn (hf : ∀ I q, 0 ≤ F I q) (I : IRec2 d) (q : D4.Inc d) :
    0 ≤ f₀ I q :=
  ite_nonneg (ite_nonneg le_rfl (zJoint_nn ..)) (ite_nonneg (foreCode_nn ..) (ite_nonneg zero_le_one (hf I q)))

theorem leafFee_congr (hf : ∀ (I J : IRec2 d) (q : D4.Inc d), I.base.term = J.base.term →
    I.base.tmark = J.base.tmark → I.base.strPiv = J.base.strPiv → F I q = F J (entryCore q))
    (I J : IRec2 d) (q : D4.Inc d) (ht : I.base.term = J.base.term)
    (hm : I.base.tmark = J.base.tmark) (hp : I.base.strPiv = J.base.strPiv) :
    f₀ I q = f₀ J (entryCore q) := by
  have hq : (entryCore q).1.term = q.1.term ∧ (entryCore q).1.ch = q.1.ch ∧
      (entryCore q).1.pos = q.1.pos ∧ (entryCore q).1.rho = q.1.rho := by
    simp only [entryCore,D4.eraseRow]
    split_ifs <;> exact ⟨rfl,rfl,rfl,rfl⟩
  have hg : D5.stopGap I.base q.1.pos = D5.stopGap J.base q.1.pos := by
    simp only [D5.stopGap,hp,hm]
  rw [leafFee,leafFee,hq.1,hq.2.1,hq.2.2.1,hq.2.2.2,hg,zJoint_congr hd Q ε h p x w I J q ht hm hp,
    foreCode_congr hd ε h I J q ht,hf I J q ht hm hp]

theorem frontFee_eq {hist : List (Replay d x.t)} (hc : c ∈ D4.decorate L₀ p x w hist)
    {I : Part d x.t} (hI : I ∈ c) {q : D4.Inc d} (hq : q ∈ front I) :
    f₀ I.recd q = frontFee hd ε h (I.recd,q) := by
  obtain ⟨ij,_,hs⟩ := P7K.S3w.forall₂_mem (ReqLayout.front_spec hc hI).1 hq
  have hw : walkCost q.1 = 0 := by
    unfold D4.stopped at hs
    dsimp only at hs
    split at hs
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
      obtain ⟨_,_,_,rfl⟩ := P7K.S3w.terms_form hr
      rfl
    · simp at hs
  have hch := (P7K.S2w.stopped_facts hs).2
  by_cases hz : q.1.term = .z4
  · rw [leafFee,if_pos hz,zJoint_nonmat hd Q ε h p x w I.recd q (by rw [hch]; decide),
      zCode_stop hd Q ε h p x w I.recd q hch,hw]
    by_cases hle : D5.stopGap I.recd.base q.1.pos ≤ C₀ + 2*q.1.rho <;>
      simp [frontFee,ReqLayout.live,ReqLayout.query,hz,hch,hle]
  · simp [leafFee,frontFee,ReqLayout.live,hz,hch]

def tailEntries {t : ℕ} (l : List (Part d t)) : List (P7.Entry d) :=
  l.flatMap fun I => (back I).map (Prod.mk I.recd)

theorem split_leaf_product {hist : List (Replay d x.t)} (hc : c ∈ D4.decorate L₀ p x w hist) :
    ((P7.ordered x c).map (fun e => f₀ e.1 e.2)).prod =
      ((listEntries c).map (frontFee hd ε h)).prod *
        ((tailEntries c).map (fun e => f₀ e.1 e.2)).prod := by
  let u := fun e : P7.Entry d => f₀ e.1 e.2
  let v := frontFee hd ε h
  have part (I : Part d x.t) (hI : I ∈ c) :
      (((D4.rows I.recd).map (I.recd,·)).map u).prod =
        (((front I).map (I.recd,·)).map v).prod * (((back I).map (I.recd,·)).map u).prod := by
    have he : D4.rows I.recd = front I ++ back I := (List.take_append_drop _ _).symm
    rw [he,List.map_append,List.map_append,List.prod_append]
    refine congrArg (· * (((back I).map (I.recd,·)).map u).prod) (congrArg List.prod ?_)
    refine List.map_congr_left fun e he => ?_
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
    exact frontFee_eq hd Q ε h p x w c F hc hI hq
  suffices ∀ l ⊆ c, ((P7.ordered x l).map u).prod =
      ((listEntries l).map v).prod * ((tailEntries l).map u).prod from this c (List.Subset.refl _)
  intro l
  induction l with
  | nil => intro _; simp [P7.ordered,listEntries,tailEntries]
  | cons I l ih =>
    intro hl
    specialize ih (fun J hJ => hl (List.mem_cons_of_mem _ hJ))
    simp only [P7.ordered,listEntries,tailEntries,List.flatMap_cons,List.map_append,
      List.prod_append] at ih ⊢
    rw [part I (hl List.mem_cons_self),ih]
    ring

/-- The other channels are arbitrary, so their joint scalar and matrix
constraints can be imposed before applying a separate short-row bound. -/
theorem restRows_le {hist : List (Replay d x.t)} (hc : c ∈ D4.decorate L₀ p x w hist)
    (hF : ∀ o : P7.Occ x c, (e₀ o).2.1.term ≠ .z4 → (e₀ o).2.1.ch ≠ .stop →
      (e₀ o).2.1.ch ≠ .fore → V₀ o ≤ F (e₀ o).1 (e₀ o).2) :
    (∏ o : P7.Occ x c, if decide ((e₀ o).2.1.ch = .stop) && ReqLayout.live (e₀ o)
      then 1 else V₀ o) ≤
      ((listEntries c).map (frontFee hd ε h)).prod *
        ((tailEntries c).map (fun e => f₀ e.1 e.2)).prod := by
  rw [← split_leaf_product hd Q ε h p x w c F hc, ← List.ofFn_getElem_eq_map, Fin.prod_ofFn]
  have hn (o : P7.Occ x c) : 0 ≤ V₀ o :=
    mul_nonneg (Real.exp_pos _).le (capped_nn ..)
  refine prod_le_prod₀ (fun o _ => ite_nonneg zero_le_one (hn o)) ?_
  intro o _
  change (if decide ((e₀ o).2.1.ch = .stop) && ReqLayout.live (e₀ o)
    then 1 else V₀ o) ≤ f₀ (e₀ o).1 (e₀ o).2
  by_cases hz : (e₀ o).2.1.term = .z4
  · rw [leafFee,if_pos hz,if_neg (by simp only [ReqLayout.live,hz,ne_eq,not_true_eq_false,
      decide_false,Bool.and_false,Bool.false_eq_true,not_false_eq_true])]
    split
    · rename_i hb
      simp only [capped,if_pos hz]
      refine (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _))
        (Real.exp_pos _).le).trans_eq ?_
      simp only [zRestricted,if_pos hb,zero_mul,mul_zero]
    · exact capped_zJoint hd Q ε h p x w η H c o hz
  have he : ReqLayout.live (e₀ o) := decide_eq_true hz
  by_cases hs : (e₀ o).2.1.ch = .stop
  · have hf : (e₀ o).2.1.ch ≠ .fore := by rw [hs]; decide
    rw [leafFee,if_neg hz,if_neg hf,if_pos hs,if_pos (by rw [he,hs]; decide)]
  rw [leafFee,if_neg hz,if_neg hs,if_neg (by rw [he,decide_eq_false hs]; decide)]
  by_cases hf : (e₀ o).2.1.ch = .fore
  · rw [if_pos hf]; exact capped_fore hd Q ε h p x w η H c o hf hz
  · rw [if_neg hf]; exact hF o hz hs hf

end CritFPTAS.CA1V2J.P16.P16K3.ReqRead
end
