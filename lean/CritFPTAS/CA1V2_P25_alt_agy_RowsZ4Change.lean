import CritFPTAS.CA1V2_P25_alt_agy_RowsZ4Disk

/-!
# CA-1 v2, P25 (`altAgy`). Complex disk holomorphy and Cauchy bounds for `D8.change`

Extends the block-level disk holomorphy of `RowsZ4Disk` to `z4expQ`, `z4expC`, `z4K`, `z4U`,
`D8.output`, and `D8.change` for all 5 row channels and every mask `B : D8.Mask d`, yielding
the explicit Cauchy Taylor-coefficient bound `taylorCoef_change_norm_le`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P25.altAgy.RowsZ4Change

open Finset AH ReadoutAsm CA2 SC.Phi SC.Words SC.Proj SCShort
open Probe2Layout Probe2Layout.PTree
open CritFPTAS.CA1V2J.P25.altAgy.RowsBase
open CritFPTAS.CA1V2J.P25.altAgy.RowsBefore
open CritFPTAS.CA1V2J.P25.altAgy.RowsZ4Disk

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

section ChangeDisk

private lemma z4expQ_disk_props {n : ℕ} (hd : 2 ≤ n + 1) {L b : ℕ} (T0 : PTree n)
    (stopped st : Pos n → Bool) (hok : PiecesOK L (actT b T0 stopped st) (isRegOf L b T0 stopped))
    (ov : Option (Pos n × ℝ)) (hov : ∀ a pa, ov = some (a, pa) → 0 ≤ pa ∧ pa ≤ 4 / 5)
    (σu : Bool) (σ : Pos n → Bool) (a : Pos n) :
    ∀ (f : ℕ) (r : Pos n),
      DifferentiableOn ℂ (fun w => SCShort.z4expQ L b T0 stopped st ov σu σ w f r a)
        (Metric.ball (0 : ℂ) (2 * diskRad (n + 1) L)) ∧
      ∀ w ∈ Metric.ball (0 : ℂ) (2 * diskRad (n + 1) L),
        ‖SCShort.z4expQ L b T0 stopped st ov σu σ w f r a‖ ≤
          (400 * (10 : ℝ) ^ (n + 1)) ^ (a.length - r.length)
  | 0, _ => ⟨differentiableOn_const _, fun _ _ => by rw [SCShort.z4expQ, norm_zero]; positivity⟩
  | f + 1, r => by
      simp only [SCShort.z4expQ]
      by_cases heq : r = a
      · simp only [if_pos heq]
        refine ⟨differentiableOn_const _, fun _ _ => ?_⟩
        rw [norm_one]; exact one_le_pow₀ (by
          have : (1 : ℝ) ≤ (10 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num); linarith)
      · simp only [if_neg heq]
        by_cases hcond : r <+: a ∧ isRegOf L b T0 stopped r = true ∧ r.length + L ≤ a.length
        · simp only [if_pos hcond]
          obtain ⟨_, hreg, hlen⟩ := hcond
          have hstep := z4bA_disk_props hd T0 stopped st hok ov hov σu σ hreg
            ((a.take (r.length + L)).drop r.length)
          have hih := z4expQ_disk_props hd T0 stopped st hok ov hov σu σ a f (a.take (r.length + L))
          have htake_len : (a.take (r.length + L)).length = r.length + L := by
            rw [List.length_take]; omega
          refine ⟨hstep.1.mul hih.1, fun w hw => ?_⟩
          rw [norm_mul]
          have hih' := hih.2 w hw
          rw [htake_len] at hih'
          calc _ ≤ (400 * (10 : ℝ) ^ (n + 1)) ^ L *
                (400 * (10 : ℝ) ^ (n + 1)) ^ (a.length - (r.length + L)) :=
                mul_le_mul (hstep.2 w hw) hih' (norm_nonneg _) (by positivity)
            _ = (400 * (10 : ℝ) ^ (n + 1)) ^ (L + (a.length - (r.length + L))) := (pow_add _ _ _).symm
            _ = (400 * (10 : ℝ) ^ (n + 1)) ^ (a.length - r.length) := by congr 1; omega
        · simp only [if_neg hcond]
          exact ⟨differentiableOn_const _, fun _ _ => by rw [norm_zero]; positivity⟩

private lemma z4expC_disk_props {n : ℕ} (hd : 2 ≤ n + 1) {L b B : ℕ} (hLB : L ≤ B) (T0 : PTree n)
    (stopped st : Pos n → Bool) (hok : PiecesOK L (actT b T0 stopped st) (isRegOf L b T0 stopped))
    (ov : Option (Pos n × ℝ)) (hov : ∀ a pa, ov = some (a, pa) → 0 ≤ pa ∧ pa ≤ 4 / 5)
    (hdepth : ∀ r, (r = [] ∨ ∃ r0 s0 : Pos n, isRegOf L b T0 stopped r0 = true ∧
      s0.length = L ∧ r = r0 ++ s0) →
      isRegOf L b T0 stopped r = false → ∀ s, (actT b T0 stopped st).sub r = some s → s.mx ≤ B)
    (σu : Bool) (σ : Pos n → Bool) (z : Pos n) :
    ∀ (f : ℕ) (r : Pos n),
      (r = [] ∨ ∃ r0 s0 : Pos n, isRegOf L b T0 stopped r0 = true ∧ s0.length = L ∧ r = r0 ++ s0) →
      DifferentiableOn ℂ (fun w => SCShort.z4expC L b T0 stopped st ov σu σ w f r z)
        (Metric.ball (0 : ℂ) (2 * diskRad (n + 1) L)) ∧
      ∀ w ∈ Metric.ball (0 : ℂ) (2 * diskRad (n + 1) L),
        ‖SCShort.z4expC L b T0 stopped st ov σu σ w f r z‖ ≤
          projCCplx (n + 1) L B * (400 * (10 : ℝ) ^ (n + 1)) ^ (z.length - r.length) := by
  have hbase1 : (1 : ℝ) ≤ 400 * (10 : ℝ) ^ (n + 1) := by
    have : (1 : ℝ) ≤ (10 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num); linarith
  intro f
  induction f with
  | zero =>
    intro r _
    exact ⟨differentiableOn_const _, fun _ _ => by
      rw [SCShort.z4expC, norm_zero]; exact mul_nonneg (projCCplx_nonneg _ _ _) (by positivity)⟩
  | succ f ih =>
    intro r hroot
    simp only [SCShort.z4expC]
    by_cases hpre : r <+: z
    · simp only [if_pos hpre]
      by_cases hreg : isRegOf L b T0 stopped r = true
      · simp only [if_pos hreg]
        by_cases hlt : z.length < r.length + L
        · simp only [if_pos hlt]
          have hC := z4bC_disk_props hd hLB T0 stopped st hok ov hov σu σ hreg (z.drop r.length)
          exact ⟨hC.1, fun w hw => (hC.2 w hw).trans
            (le_mul_of_one_le_right (projCCplx_nonneg _ _ _) (one_le_pow₀ hbase1))⟩
        · simp only [if_neg hlt]
          by_cases hov_hit : ov.map Prod.fst = some (z.take (r.length + L))
          · simp only [if_pos hov_hit]
            exact ⟨differentiableOn_const _, fun _ _ => by
              rw [norm_zero]; exact mul_nonneg (projCCplx_nonneg _ _ _) (by positivity)⟩
          · simp only [if_neg hov_hit]
            have htake_len : (z.take (r.length + L)).length = r.length + L := by
              rw [List.length_take]; omega
            have hrr' : r <+: z.take (r.length + L) := List.prefix_take_iff.mpr ⟨hpre, by omega⟩
            obtain ⟨s0, hs0⟩ := hrr'
            have hs0L : s0.length = L := by
              have := congrArg List.length hs0
              rw [List.length_append, htake_len] at this; omega
            have hstep := z4bA_disk_props hd T0 stopped st hok ov hov σu σ hreg
              ((z.take (r.length + L)).drop r.length)
            have hih := ih (z.take (r.length + L)) (Or.inr ⟨r, s0, hreg, hs0L, hs0.symm⟩)
            refine ⟨hstep.1.mul hih.1, fun w hw => ?_⟩
            rw [norm_mul]
            have hih' := hih.2 w hw
            rw [htake_len] at hih'
            calc _ ≤ (400 * (10 : ℝ) ^ (n + 1)) ^ L *
                  (projCCplx (n + 1) L B * (400 * (10 : ℝ) ^ (n + 1)) ^ (z.length - (r.length + L))) :=
                  mul_le_mul (hstep.2 w hw) hih' (norm_nonneg _) (by positivity)
              _ = projCCplx (n + 1) L B *
                  ((400 * (10 : ℝ) ^ (n + 1)) ^ L *
                    (400 * (10 : ℝ) ^ (n + 1)) ^ (z.length - (r.length + L))) := by ring
              _ = projCCplx (n + 1) L B * (400 * (10 : ℝ) ^ (n + 1)) ^ (z.length - r.length) := by
                  rw [← pow_add]; congr 2; omega
      · simp only [if_neg hreg]
        have hnr : isRegOf L b T0 stopped r = false := by simpa using hreg
        refine ⟨differentiableOn_const _, fun _ _ => ?_⟩
        rw [Complex.norm_real, Real.norm_eq_abs]
        unfold lC
        split_ifs
        · rw [abs_zero]; exact mul_nonneg (projCCplx_nonneg _ _ _) (by positivity)
        · split
          · rename_i s hs
            exact ((abs_lastC_real_le hd (L := L) s (hdepth r hroot hnr s hs) _ _).trans
              (projC_le_projCCplx (n + 1) L B)).trans
              (le_mul_of_one_le_right (projCCplx_nonneg _ _ _) (one_le_pow₀ hbase1))
          · rw [abs_zero]; exact mul_nonneg (projCCplx_nonneg _ _ _) (by positivity)
    · simp only [if_neg hpre]
      exact ⟨differentiableOn_const _, fun _ _ => by
        rw [norm_zero]; exact mul_nonneg (projCCplx_nonneg _ _ _) (by positivity)⟩

lemma z4K_disk_props {n : ℕ} (hd : 2 ≤ n + 1) {L b Bbuf : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b)
    (ω : ℝ) (g : Option ℕ) {T0 : PTree n} (hbal : Balanced 4 T0) (J : ℕ → Fin (n + 1))
    (W θ : Pos n → ℝ) (st : Pos n → Bool) (σu : Bool) (σ : Pos n → Bool) (z : Pos n) :
    let stopped := SCShort.stoppedFn L b T0 W θ
    DifferentiableOn ℂ (fun w => SCShort.z4K L b Bbuf ω g T0 J stopped st σu σ w z)
      (Metric.ball (0 : ℂ) (2 * diskRad (n + 1) L)) ∧
    ∀ w ∈ Metric.ball (0 : ℂ) (2 * diskRad (n + 1) L),
      ‖SCShort.z4K L b Bbuf ω g T0 J stopped st σu σ w z‖ ≤
        projCCplx (n + 1) L (4 * (L + b + 1)) * (400 * (10 : ℝ) ^ (n + 1)) ^ z.length := by
  dsimp only
  set stopped := SCShort.stoppedFn L b T0 W θ
  have hok := stoppedFn_piecesOK hL hb T0 W θ st
  have hdepth : ∀ r, (r = [] ∨ ∃ r0 s0 : Pos n, isRegOf L b T0 stopped r0 = true ∧
      s0.length = L ∧ r = r0 ++ s0) →
      isRegOf L b T0 stopped r = false → ∀ s, (actT b T0 stopped st).sub r = some s →
        s.mx ≤ 4 * (L + b + 1) :=
    fun r hroot hnr s hs => stoppedFn_nonreg_mx hL hb hbal W θ st hroot hnr hs
  have hz4C : ∀ (ov : Option (Pos n × ℝ)),
      (∀ a pa, ov = some (a, pa) → 0 ≤ pa ∧ pa ≤ 4 / 5) →
      DifferentiableOn ℂ (fun w => SCShort.z4C L b T0 stopped st ov σu σ w z)
        (Metric.ball (0 : ℂ) (2 * diskRad (n + 1) L)) ∧
      ∀ w ∈ Metric.ball (0 : ℂ) (2 * diskRad (n + 1) L),
        ‖SCShort.z4C L b T0 stopped st ov σu σ w z‖ ≤
          projCCplx (n + 1) L (4 * (L + b + 1)) * (400 * (10 : ℝ) ^ (n + 1)) ^ z.length := by
    intro ov hov
    unfold SCShort.z4C
    by_cases hmem : z ∈ SC.Proj.nodes (actT b T0 stopped st)
    · simp only [if_pos hmem]
      simpa using z4expC_disk_props hd (by omega : L ≤ 4 * (L + b + 1)) T0 stopped st hok ov hov
        hdepth σu σ z (z.length + 1) [] (Or.inl rfl)
    · simp only [if_neg hmem]
      exact ⟨differentiableOn_const _, fun _ _ => by
        rw [norm_zero]; exact mul_nonneg (projCCplx_nonneg _ _ _) (by positivity)⟩
  unfold SCShort.z4K
  cases g with
  | none => exact hz4C none (fun _ _ h => by cases h)
  | some g0 =>
    cases hk4 : SC.Phi.K4.k4case2 L b Bbuf ω g0 T0 J (fun p => stopped p = true) with
    | a =>
      simp only [hk4]
      exact ⟨differentiableOn_const _, fun _ _ => by
        rw [norm_zero]; exact mul_nonneg (projCCplx_nonneg _ _ _) (by positivity)⟩
    | b => simp only [hk4]; exact hz4C none (fun _ _ h => by cases h)
    | d => simp only [hk4]; exact hz4C none (fun _ _ h => by cases h)
    | c =>
      simp only [hk4]
      exact hz4C (some (k4a L Bbuf ω g0 J, pN n)) (fun _ _ h => by
        cases h; exact pN_le_four_fifths hd)

lemma z4U_disk_props {n : ℕ} (hd : 2 ≤ n + 1) {L b Bbuf : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b)
    {ω : ℝ} (hω : 0 ≤ ω) (g : ℕ) (T0 : PTree n) (J : ℕ → Fin (n + 1))
    (W θ : Pos n → ℝ) (st : Pos n → Bool) (σu : Bool) (σ : Pos n → Bool) :
    let stopped := SCShort.stoppedFn L b T0 W θ
    DifferentiableOn ℂ (fun w => SCShort.z4U L b Bbuf ω g T0 J stopped st σu σ w)
      (Metric.ball (0 : ℂ) (2 * diskRad (n + 1) L)) ∧
    ∀ w ∈ Metric.ball (0 : ℂ) (2 * diskRad (n + 1) L),
      ‖SCShort.z4U L b Bbuf ω g T0 J stopped st σu σ w‖ ≤
        4 + (400 * (10 : ℝ) ^ (n + 1)) ^ g := by
  dsimp only
  set stopped := SCShort.stoppedFn L b T0 W θ
  have hok := stoppedFn_piecesOK hL hb T0 W θ st
  have hδ_le1 : diskDelta (n + 1) L ≤ 1 := diskDelta_le_one hd L
  have hzf_bd : ∀ (ov : Option (Pos n × ℝ)),
      (∀ a pa, ov = some (a, pa) → 0 ≤ pa ∧ pa ≤ 1) →
      DifferentiableOn ℂ (fun w => SCShort.z4f L b T0 stopped st ov σ w [])
        (Metric.ball (0 : ℂ) (2 * diskRad (n + 1) L)) ∧
      ∀ w ∈ Metric.ball (0 : ℂ) (2 * diskRad (n + 1) L),
        ‖SCShort.z4f L b T0 stopped st ov σ w []‖ ≤ 2 := fun ov hov => by
    have hp := z4fAux_disk_props hd L b T0 stopped st ov hov σ (T0.mx + 1) []
    have h01 := z4f0_mem01 hd L b T0 stopped st ov hov σ (T0.mx + 1) []
    refine ⟨hp.1, fun w hw => ?_⟩
    unfold SCShort.z4f
    have htri : SCShort.z4fAux L b T0 stopped st ov σ w (T0.mx + 1) [] =
        (z4f0 L b T0 stopped st ov σ (T0.mx + 1) [] : ℂ) +
        (SCShort.z4fAux L b T0 stopped st ov σ w (T0.mx + 1) [] -
          (z4f0 L b T0 stopped st ov σ (T0.mx + 1) [] : ℂ)) := by ring
    rw [htri]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h01.1]
    linarith [h01.2, hp.2 w hw, hδ_le1]
  have hbase1 : (1 : ℝ) ≤ 400 * (10 : ℝ) ^ (n + 1) := by
    have : (1 : ℝ) ≤ (10 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num); linarith
  have hvu : ‖((1 - bv σu : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; unfold bv; split_ifs <;> norm_num
  unfold SCShort.z4U
  cases hk4 : SC.Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => stopped p = true) with
  | a =>
    simp only
    have hf := hzf_bd none (fun _ _ h => by cases h)
    refine ⟨(hf.1.mul (differentiableOn_const _)).sub (differentiableOn_const _), fun w hw => ?_⟩
    have hsp : ‖(sp σ [] : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sp_mem01 σ []).1]
      exact (sp_mem01 σ []).2
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have h1 := (mul_le_of_le_one_right (norm_nonneg _) hvu).trans (hf.2 w hw)
    linarith [pow_nonneg (zero_le_one.trans hbase1) g]
  | b => simp only; exact ⟨differentiableOn_const _, fun _ _ => by rw [norm_zero]; positivity⟩
  | d => simp only; exact ⟨differentiableOn_const _, fun _ _ => by rw [norm_zero]; positivity⟩
  | c =>
    simp only
    have hf1 := hzf_bd none (fun _ _ h => by cases h)
    have hf2 := hzf_bd (some (k4a L Bbuf ω g J, pN n)) (fun _ _ h => by
      cases h; exact ⟨(pN_le_four_fifths hd).1, (pN_le_four_fifths hd).2.trans (by norm_num)⟩)
    have hQ := z4expQ_disk_props hd T0 stopped st hok (some (k4a L Bbuf ω g J, pN n))
      (fun _ _ h => by cases h; exact pN_le_four_fifths hd) σu σ (k4a L Bbuf ω g J)
      ((k4a L Bbuf ω g J).length + 1) []
    refine ⟨((hf1.1.sub hf2.1).mul (differentiableOn_const _)).add
      (hQ.1.mul (differentiableOn_const _)), fun w hw => ?_⟩
    have hy : ‖(yT (pN n) σu σ (k4a L Bbuf ω g J) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have hp := pN_le_four_fifths hd
      have hsp := sp_mem01 σ (k4a L Bbuf ω g J)
      unfold yT
      cases parS σu σ (k4a L Bbuf ω g J) <;>
        simp only [bv, Bool.false_eq_true, ↓reduceIte, sub_zero, sub_self, mul_one, mul_zero] <;>
        (rw [abs_le]; constructor <;> linarith [hp.1, hp.2, hsp.1, hsp.2])
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h1 : ‖SCShort.z4f L b T0 stopped st none σ w [] -
        SCShort.z4f L b T0 stopped st (some (k4a L Bbuf ω g J, pN n)) σ w []‖ *
        ‖((1 - bv σu : ℝ) : ℂ)‖ ≤ 4 :=
      (mul_le_of_le_one_right (norm_nonneg _) hvu).trans
        ((norm_sub_le _ _).trans (by linarith [hf1.2 w hw, hf2.2 w hw]))
    have h2 : ‖SCShort.z4Q L b T0 stopped st (some (k4a L Bbuf ω g J, pN n)) σu σ w
        (k4a L Bbuf ω g J)‖ * ‖(yT (pN n) σu σ (k4a L Bbuf ω g J) : ℂ)‖ ≤
        (400 * (10 : ℝ) ^ (n + 1)) ^ g := by
      refine (mul_le_of_le_one_right (norm_nonneg _) hy).trans ?_
      have hq := hQ.2 w hw
      simp only [List.length_nil, Nat.sub_zero] at hq
      exact hq.trans (pow_le_pow_right₀ hbase1 (k4a_length_le hL hω J))
    linarith

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => plan hd Q ε h

/-- `D8.output` preserves holomorphy in `w` whenever `w ↦ R pm w` is holomorphic for every `pm`. -/
private lemma output_differentiableOn {U : Set ℂ} (η : Ω L₀ p x) (r : RowD) (D : D8.SlotD x.V d)
    (pins : D8.Mask d) (z : Pos (d - 1)) (pm : D8.Dart x → Bool)
    (R : (D8.Dart x → Bool) → ℂ → ℂ) (hR : ∀ s, DifferentiableOn ℂ (R s) U) :
    DifferentiableOn ℂ (fun w => D8.output L₀ p x η r D pins z pm (fun s => R s w)) U := by
  let K := D6.Grid L₀ p x
  let y := D8.zVD D z
  let T := (pins.filter fun γ => γ ≠ [] ∧ γ.dropLast = z).image (D8.zVD D)
  let Qz := SC.Cover.incTags x.P.GS y
  let W := D8.WqT K y T
  let f := D8.fqT y
  let u := D8.cube L₀ p x η
  have hfield_lin : ∀ (c : ℂ → ℂ) (q : D8.Dart x), DifferentiableOn ℂ c U →
      DifferentiableOn ℂ (fun w => @SCCube.k8Field (D8.Dart x) _ D8.ordVV Qz (fun _ => c w) W f q u) U := by
    intro c q hc
    unfold SCCube.k8Field
    by_cases hq : q ∈ Qz
    · simp only [if_pos hq]; exact hc.mul (differentiableOn_const _)
    · simp only [if_neg hq]; exact differentiableOn_const _
  have hBmat_lin : ∀ (c : ℂ → ℂ) (q e : D8.Dart x), DifferentiableOn ℂ c U →
      DifferentiableOn ℂ (fun w => SCCube.Bmat (fun _ : Unit =>
        @SCCube.k8Field (D8.Dart x) _ D8.ordVV Qz (fun _ => c w) W f) () q e u) U := by
    intro c q e hc
    let g0 : ℝ → ℂ := fun t =>
      @SCCube.k8Field (D8.Dart x) _ D8.ordVV Qz (fun _ => (1 : ℂ)) W f q (Function.update u e t)
    have hfac : ∀ w, SCCube.Bmat (fun _ : Unit =>
        @SCCube.k8Field (D8.Dart x) _ D8.ordVV Qz (fun _ => c w) W f) () q e u =
        -(c w * deriv g0 (u e)) := by
      intro w
      unfold SCCube.Bmat SCCube.pderiv
      have hfn : (fun t : ℝ => @SCCube.k8Field (D8.Dart x) _ D8.ordVV Qz (fun _ => c w) W f q
          (Function.update u e t)) = fun t => c w * g0 t := by
        funext t; dsimp only [g0]; unfold SCCube.k8Field; split_ifs <;> simp [mul_assoc]
      rw [hfn, deriv_const_mul_field]
    simp_rw [hfac]
    exact (hc.mul (differentiableOn_const _)).neg
  unfold D8.output
  cases r.ch with
  | fore => exact differentiableOn_const _
  | stop => exact differentiableOn_const _
  | phys =>
    unfold SCCube.k8Rt
    exact (hR pm).mul (differentiableOn_const _)
  | aux =>
    exact (differentiableOn_const _).mul (hBmat_lin _ _ _ (hR pm))
  | mat =>
    dsimp only
    generalize r.matIO.getD (0, 0) = io
    rcases io with ⟨a, b⟩
    dsimp only
    refine (differentiableOn_const _).mul ?_
    by_cases h1 : D4.undart x b ∈ SC.Cover.incTags x.P.GS (D8.zVD D z)
    · simp only [if_pos h1]; exact hBmat_lin _ _ _ (hR pm)
    · simp only [if_neg h1]
      by_cases h2 : ∃ γ ∈ pins, D8.occEdgeD D γ = D4.undart x b ∧
          D8.arm x D γ = r.legs[1]?
      · simp only [if_pos h2]
        exact (differentiableOn_const _).mul (hfield_lin _ _ ((hR _).sub (hR _)))
      · simp only [if_neg h2]; exact differentiableOn_const _

/-- Explicit disk bound `D` for `D8.change L₀ p x η a B` on `Metric.ball 0 (2 * diskRad d L)`. -/
def changeDiskBound (hd : 2 ≤ d) (ε : ℝ) (x : Instc d) (a : D8.Request x) : ℝ :=
  let K := D0.layout hd ε
  match a.inc.1.ch with
  | .fore => 4
  | .stop => 8 + 2 * (400 * (10 : ℝ) ^ d) ^ (D5.stopGap a.recd.base a.inc.1.pos)
  | _ =>
    4 * (if a.inc.1.ch = .mat then 136 * max bumpDerivMax 144 else 51) * 16 ^ (2 * (d + 1)) *
      projCCplx d K.Lblk K.Blast * (400 * (10 : ℝ) ^ d) ^ (D4.mainLeg a.inc.1).length

lemma changeDiskBound_nonneg (hd : 2 ≤ d) (ε : ℝ) (x : Instc d) (a : D8.Request x) :
    0 ≤ changeDiskBound hd ε x a := by
  unfold changeDiskBound
  cases hch : a.inc.1.ch with
  | fore => norm_num
  | stop => positivity
  | phys =>
    simp only [reduceCtorEq, ↓reduceIte]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by positivity))
      (projCCplx_nonneg _ _ _)) (by positivity)
  | aux =>
    simp only [reduceCtorEq, ↓reduceIte]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by positivity))
      (projCCplx_nonneg _ _ _)) (by positivity)
  | mat =>
    simp only [↓reduceIte]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (by positivity))
      (projCCplx_nonneg _ _ _)) (by positivity)

include hd in
private lemma d_eq_succ' : d - 1 + 1 = d := by omega

/-- Holomorphy and explicit uniform bound for `D8.change L₀ p x η a B` on
`Metric.ball 0 (2 * diskRad d L)` for EVERY `B : D8.Mask d` and ALL 5 channels. -/
theorem change_disk_props (η : Ω L₀ p x) (a : D8.Request x) (hw : x.P.live a.path)
    (B : D8.Mask d) :
    let L := (D0.layout hd ε).Lblk
    DifferentiableOn ℂ (D8.change L₀ p x η a B) (Metric.ball (0 : ℂ) (2 * diskRad d L)) ∧
    ∀ v ∈ Metric.ball (0 : ℂ) (2 * diskRad d L),
      ‖D8.change L₀ p x η a B v‖ ≤ changeDiskBound hd ε x a := by
  dsimp only
  let K := D0.layout hd ε
  have hd' : 2 ≤ (d - 1) + 1 := by omega
  have hL : 1 ≤ K.Lblk := le_trans (by decide) (Lblk_ge_eight hd ε)
  have hb : 2 ≤ K.bblk := bblk_ge_two hd ε
  have hω : 0 ≤ K.omegaK4 := omegaK4_nonneg hd ε h
  have hrad_eq : diskRad (d - 1 + 1) K.Lblk = diskRad d K.Lblk := by rw [d_eq_succ' hd]
  have hδ_le1 : diskDelta d K.Lblk ≤ 1 := diskDelta_le_one hd K.Lblk
  let D := D8.tree x a
  let sp := D8.stopped L₀ x a B
  unfold D8.change
  cases hch : a.inc.1.ch with
  | fore =>
    let pins0 := D8.terminals x (D6.Grid L₀ p x) D (some (sp, 0))
    have hat_pt : ∀ v, D8.atDepth L₀ p x a.path η a.recd a.inc.1 a.idx a.inc.1.rho (some (sp, v)) -
        D8.atDepth L₀ p x a.path η a.recd a.inc.1 a.idx a.inc.1.rho none =
        if (D6.actual x a.path L₀ (D6.observed x L₀ p η.1).status).stat a.idx then 0
        else -(D8.vacancy L₀ p x a.path η a.inc.1.pos *
          SCShort.z4DO_f K.Lblk K.bblk (D8.T0D D) sp
            (D8.marks x D (pins0 ∪ D8.terminals x (D6.Grid L₀ p x) D none) (D8.status L₀ p x a.path η a.idx))
            (D8.sigTD D (D6.observed x L₀ p η.1).redraw) v) := by
      intro v
      unfold D8.atDepth
      simp only [hch]
      by_cases hst : (D6.actual x a.path L₀ (D6.observed x L₀ p η.1).status).stat a.idx = true
      · simp only [if_pos hst, sub_self]
      · simp only [if_neg hst]
        calc D8.vacancy L₀ p x a.path η a.inc.1.pos *
              ((D6.atDepth x a.path L₀ (D6.observed x L₀ p η.1) a.idx a.inc.1.rho : ℂ) -
                SCShort.z4DO_f (D6.Grid L₀ p x).Lblk (D6.Grid L₀ p x).bblk
                  (D8.T0D (D8.slot x a.path a.idx a.inc.1.rho)) sp
                  (D8.marks x (D8.slot x a.path a.idx a.inc.1.rho)
                    (D8.terminals x (D6.Grid L₀ p x) (D8.slot x a.path a.idx a.inc.1.rho) (some (sp, v)) ∪
                      D8.terminals x (D6.Grid L₀ p x) (D8.slot x a.path a.idx a.inc.1.rho) none)
                    (D8.status L₀ p x a.path η a.idx))
                  (D8.sigTD (D8.slot x a.path a.idx a.inc.1.rho) (D6.observed x L₀ p η.1).redraw) v) -
            D8.vacancy L₀ p x a.path η a.inc.1.pos *
              (D6.atDepth x a.path L₀ (D6.observed x L₀ p η.1) a.idx a.inc.1.rho : ℂ)
            = -(D8.vacancy L₀ p x a.path η a.inc.1.pos *
                SCShort.z4DO_f (D6.Grid L₀ p x).Lblk (D6.Grid L₀ p x).bblk
                  (D8.T0D (D8.slot x a.path a.idx a.inc.1.rho)) sp
                  (D8.marks x (D8.slot x a.path a.idx a.inc.1.rho)
                    (D8.terminals x (D6.Grid L₀ p x) (D8.slot x a.path a.idx a.inc.1.rho) (some (sp, v)) ∪
                      D8.terminals x (D6.Grid L₀ p x) (D8.slot x a.path a.idx a.inc.1.rho) none)
                    (D8.status L₀ p x a.path η a.idx))
                  (D8.sigTD (D8.slot x a.path a.idx a.inc.1.rho) (D6.observed x L₀ p η.1).redraw) v) := by ring
          _ = _ := rfl
    simp_rw [show ∀ v, D8.atDepth L₀ p x a.path η a.recd a.inc.1 a.idx a.inc.1.rho (some (D8.stopped L₀ x a B, v)) -
        D8.atDepth L₀ p x a.path η a.recd a.inc.1 a.idx a.inc.1.rho none = _ from hat_pt]
    unfold changeDiskBound; simp only [hch]
    by_cases hst : (D6.actual x a.path L₀ (D6.observed x L₀ p η.1).status).stat a.idx = true
    · simp only [if_pos hst]
      exact ⟨differentiableOn_const _, fun _ _ => by norm_num⟩
    · simp only [if_neg hst]
      have hp := z4fAux_disk_props hd' K.Lblk K.bblk (D8.T0D D) sp
        (D8.marks x D (pins0 ∪ D8.terminals x (D6.Grid L₀ p x) D none) (D8.status L₀ p x a.path η a.idx))
        none (fun _ _ h => by cases h) (D8.sigTD D (D6.observed x L₀ p η.1).redraw)
        ((D8.T0D D).mx + 1) []
      rw [hrad_eq] at hp
      have h01 := z4f0_mem01 hd' K.Lblk K.bblk (D8.T0D D) sp
        (D8.marks x D (pins0 ∪ D8.terminals x (D6.Grid L₀ p x) D none) (D8.status L₀ p x a.path η a.idx))
        none (fun _ _ h => by cases h) (D8.sigTD D (D6.observed x L₀ p η.1).redraw)
        ((D8.T0D D).mx + 1) []
      have htf := tf_mem01 hd' (promAt (D8.T0D D)
        (D8.marks x D (pins0 ∪ D8.terminals x (D6.Grid L₀ p x) D none) (D8.status L₀ p x a.path η a.idx)))
        (D8.sigTD D (D6.observed x L₀ p η.1).redraw)
        none (fun _ _ h => by cases h) []
      refine ⟨((differentiableOn_const _).mul (hp.1.sub (differentiableOn_const _))).neg, fun v hv => ?_⟩
      rw [norm_neg, norm_mul]
      have hvac : ‖D8.vacancy L₀ p x a.path η a.inc.1.pos‖ ≤ 1 := by
        unfold D8.vacancy spinV; rw [Complex.norm_real, Real.norm_eq_abs]; split_ifs <;> norm_num
      refine (mul_le_of_le_one_left (norm_nonneg _) hvac).trans ?_
      unfold SCShort.z4DO_f
      refine (norm_sub_le _ _).trans ?_
      have hz4f_bd : ‖SCShort.z4f K.Lblk K.bblk (D8.T0D D) sp
          (D8.marks x D (pins0 ∪ D8.terminals x (D6.Grid L₀ p x) D none) (D8.status L₀ p x a.path η a.idx))
          none (D8.sigTD D (D6.observed x L₀ p η.1).redraw) v []‖ ≤ 2 := by
        let st1 := D8.marks x D (pins0 ∪ D8.terminals x (D6.Grid L₀ p x) D none) (D8.status L₀ p x a.path η a.idx)
        let sig1 := D8.sigTD D (D6.observed x L₀ p η.1).redraw
        unfold SCShort.z4f
        have htri : SCShort.z4fAux K.Lblk K.bblk (D8.T0D D) sp st1 none sig1 v ((D8.T0D D).mx + 1) [] =
            (z4f0 K.Lblk K.bblk (D8.T0D D) sp st1 none sig1 ((D8.T0D D).mx + 1) [] : ℂ) +
            (SCShort.z4fAux K.Lblk K.bblk (D8.T0D D) sp st1 none sig1 v ((D8.T0D D).mx + 1) [] -
              (z4f0 K.Lblk K.bblk (D8.T0D D) sp st1 none sig1 ((D8.T0D D).mx + 1) [] : ℂ)) := by ring
        change ‖SCShort.z4fAux K.Lblk K.bblk (D8.T0D D) sp st1 none sig1 v ((D8.T0D D).mx + 1) []‖ ≤ 2
        rw [htri]
        refine (norm_add_le _ _).trans ?_
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h01.1]
        have hdp := hp.2 v hv
        have hd_eq : diskDelta (d - 1 + 1) K.Lblk = diskDelta d K.Lblk := by rw [d_eq_succ' hd]
        rw [hd_eq] at hdp
        linarith [h01.2, hδ_le1]
      have htf_bd : ‖(tf (promAt (D8.T0D D)
          (D8.marks x D (pins0 ∪ D8.terminals x (D6.Grid L₀ p x) D none) (D8.status L₀ p x a.path η a.idx)))
          (D8.sigTD D (D6.observed x L₀ p η.1).redraw) none [] : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg htf.1]; exact htf.2
      linarith
  | stop =>
    let pins0 := D8.terminals x (D6.Grid L₀ p x) D (some (sp, 0))
    have hU := z4U_disk_props hd' hL hb (Bbuf := K.Bbuf) hω (D5.stopGap a.recd.base a.inc.1.pos)
      (D8.T0D D) D.J (fun z => if z ∈ B then 1 else 0) (fun _ => 1)
      (D8.marks x D (pins0 ∪ D8.terminals x (D6.Grid L₀ p x) D none) (D8.status L₀ p x a.path η a.idx))
      (decide (D.u ∈ (D6.observed x L₀ p η.1).spin))
      (D8.sigTD D (D6.observed x L₀ p η.1).spin)
    rw [hrad_eq] at hU
    have hU0 := abs_z4UOrig_le hd' hL hb (Bbuf := K.Bbuf) hω (D5.stopGap a.recd.base a.inc.1.pos)
      (D8.T0D D) D.J
      (D8.marks x D (D8.terminals x (D6.Grid L₀ p x) D none ∪ D8.terminals x (D6.Grid L₀ p x) D none)
        (D8.status L₀ p x a.path η a.idx))
      (decide (D.u ∈ (D6.observed x L₀ p η.1).spin))
      (D8.sigTD D (D6.observed x L₀ p η.1).spin)
    unfold D8.atDepth D8.link changeDiskBound
    simp only [hch]
    refine ⟨hU.1.sub (differentiableOn_const _), fun v hv => ?_⟩
    refine (norm_sub_le _ _).trans ?_
    have hU' := hU.2 v hv
    have hr1 : (4 : ℝ) + (400 * (10 : ℝ) ^ (d - 1 + 1)) ^ (D5.stopGap a.recd.base a.inc.1.pos) =
        4 + (400 * (10 : ℝ) ^ d) ^ (D5.stopGap a.recd.base a.inc.1.pos) := by rw [d_eq_succ' hd]
    have hr2 : (2 : ℝ) + (25 * (5 : ℝ) ^ (d - 1 + 1)) ^ (D5.stopGap a.recd.base a.inc.1.pos) ≤
        4 + (400 * (10 : ℝ) ^ d) ^ (D5.stopGap a.recd.base a.inc.1.pos) := by
      rw [d_eq_succ' hd]
      have hle : (25 * (5 : ℝ) ^ d) ^ (D5.stopGap a.recd.base a.inc.1.pos) ≤
          (400 * (10 : ℝ) ^ d) ^ (D5.stopGap a.recd.base a.inc.1.pos) :=
        pow_le_pow_left₀ (by positivity)
          (mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) d) (by positivity) (by norm_num)) _
      linarith
    have hU1 : ‖SCShort.z4U (D6.Grid L₀ p x).Lblk (D6.Grid L₀ p x).bblk (D6.Grid L₀ p x).Bbuf
        (D6.Grid L₀ p x).omegaK4 (D5.stopGap a.recd.base a.inc.1.pos)
        (D8.T0D (D8.slot x a.path a.idx a.inc.1.rho)) (D8.slot x a.path a.idx a.inc.1.rho).J
        (D8.stopped L₀ x a B)
        (D8.marks x (D8.slot x a.path a.idx a.inc.1.rho)
          (D8.terminals x (D6.Grid L₀ p x) (D8.slot x a.path a.idx a.inc.1.rho) (some (D8.stopped L₀ x a B, v)) ∪
            D8.terminals x (D6.Grid L₀ p x) (D8.slot x a.path a.idx a.inc.1.rho) none)
          (D8.status L₀ p x a.path η a.idx))
        (decide ((D8.slot x a.path a.idx a.inc.1.rho).u ∈ (D6.observed x L₀ p η.1).spin))
        (D8.sigTD (D8.slot x a.path a.idx a.inc.1.rho) (D6.observed x L₀ p η.1).spin) v‖ ≤
        4 + (400 * (10 : ℝ) ^ d) ^ (D5.stopGap a.recd.base a.inc.1.pos) :=
      (hU.2 v hv).trans (le_of_eq hr1)
    have hU2 : ‖SCShort.z4UOrig (D6.Grid L₀ p x).Lblk (D6.Grid L₀ p x).bblk (D6.Grid L₀ p x).Bbuf
        (D6.Grid L₀ p x).omegaK4 (D5.stopGap a.recd.base a.inc.1.pos)
        (D8.T0D (D8.slot x a.path a.idx a.inc.1.rho)) (D8.slot x a.path a.idx a.inc.1.rho).J
        (D8.marks x (D8.slot x a.path a.idx a.inc.1.rho)
          (D8.terminals x (D6.Grid L₀ p x) (D8.slot x a.path a.idx a.inc.1.rho) none ∪
            D8.terminals x (D6.Grid L₀ p x) (D8.slot x a.path a.idx a.inc.1.rho) none)
          (D8.status L₀ p x a.path η a.idx))
        (decide ((D8.slot x a.path a.idx a.inc.1.rho).u ∈ (D6.observed x L₀ p η.1).spin))
        (D8.sigTD (D8.slot x a.path a.idx a.inc.1.rho) (D6.observed x L₀ p η.1).spin)‖ ≤
        4 + (400 * (10 : ℝ) ^ d) ^ (D5.stopGap a.recd.base a.inc.1.pos) :=
      hU0.trans hr2
    linarith [hU1, hU2]
  | phys | aux | mat =>
    have hbal : Balanced 4 (D8.T0D D) := slot_balanced hd x a.path hw a.idx a.inc.1.rho
    have hkinj : KidsInj D.c := slot_kidsInj hd x a.path hw a.idx a.inc.1.rho
    have hbase1 : (1 : ℝ) ≤ 400 * (10 : ℝ) ^ d := by
      have : (1 : ℝ) ≤ (10 : ℝ) ^ d := one_le_pow₀ (by norm_num); linarith
    let pins0 := D8.terminals x (D6.Grid L₀ p x) D (some (sp, 0))
    let Tshort := SC.Proj.shortAt K.bblk (D8.T0D D) sp
    have hat_some : ∀ v, D8.atDepth L₀ p x a.path η a.recd a.inc.1 a.idx a.inc.1.rho (some (sp, v)) =
        ∑ z ∈ SC.Proj.nodes Tshort,
          if D8.arm x D z = some (D4.mainLeg a.inc.1) then
            D8.endpoint x a.path a.inc.1 fun g =>
              D8.output L₀ p x η a.inc.1 D pins0 z (D8.status L₀ p x a.path η a.idx)
                (D8.heat x (D6.Grid L₀ p x) D (some (sp, v)) pins0 (D6.observed x L₀ p η.1).spin g z)
          else 0 := fun _ => by unfold D8.atDepth; simp only [hch]; rfl
    have hheat_props : ∀ (z : Pos (d - 1)), D8.arm x D z = some (D4.mainLeg a.inc.1) →
        ∀ (g : Option ℕ) (pm : D8.Dart x → Bool),
        DifferentiableOn ℂ (fun v => D8.heat x (D6.Grid L₀ p x) D (some (sp, v)) pins0
            (D6.observed x L₀ p η.1).spin g z pm) (Metric.ball (0 : ℂ) (2 * diskRad d K.Lblk)) ∧
        ∀ v ∈ Metric.ball (0 : ℂ) (2 * diskRad d K.Lblk),
          ‖D8.heat x (D6.Grid L₀ p x) D (some (sp, v)) pins0
            (D6.observed x L₀ p η.1).spin g z pm‖ ≤
            projCCplx d K.Lblk K.Blast * (400 * (10 : ℝ) ^ d) ^ (D4.mainLeg a.inc.1).length := by
      intro z hz g pm
      have hK := z4K_disk_props hd' hL hb (Bbuf := K.Bbuf) K.omegaK4 g hbal D.J
        (fun u => if u ∈ B then 1 else 0) (fun _ => 1)
        (D8.marks x D (pins0 ∪ D8.terminals x (D6.Grid L₀ p x) D none)
          (fun e => if e.2 = D8.zVD D z then false else pm e))
        (decide (D.u ∈ (D6.observed x L₀ p η.1).spin))
        (D8.sigTD D (D6.observed x L₀ p η.1).spin) z
      rw [hrad_eq] at hK
      unfold D8.heat
      refine ⟨hK.1.mul (differentiableOn_const _), fun v hv => ?_⟩
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have htr := abs_trD_le hd' (decide (D.u ∈ (D6.observed x L₀ p η.1).spin))
        (D8.sigTD D (D6.observed x L₀ p η.1).spin) z
      have hlen : z.length ≤ (D4.mainLeg a.inc.1).length := by
        have := arm_length_eq x D hz; omega
      have hrhs : projCCplx (d - 1 + 1) K.Lblk (4 * (K.Lblk + K.bblk + 1)) *
          (400 * (10 : ℝ) ^ (d - 1 + 1)) ^ z.length =
          projCCplx d K.Lblk K.Blast * (400 * (10 : ℝ) ^ d) ^ z.length := by
        congr 1
        · rw [d_eq_succ' hd, ← Blast_eq hd ε]
        · exact congrArg (fun k => (400 * (10 : ℝ) ^ k) ^ z.length) (d_eq_succ' hd)
      exact (mul_le_of_le_one_right (norm_nonneg _) htr).trans
        (((hK.2 v hv).trans (le_of_eq hrhs)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase1 hlen) (projCCplx_nonneg _ _ _)))
    have hdiff_some : DifferentiableOn ℂ
        (fun v => D8.atDepth L₀ p x a.path η a.recd a.inc.1 a.idx a.inc.1.rho (some (sp, v)))
        (Metric.ball (0 : ℂ) (2 * diskRad d K.Lblk)) := by
      simp_rw [hat_some]
      refine DifferentiableOn.fun_sum fun z _ => ?_
      by_cases hz : D8.arm x D z = some (D4.mainLeg a.inc.1)
      · simp only [if_pos hz]
        unfold D8.endpoint
        cases a.inc.1.alt with
        | none =>
          exact output_differentiableOn hd Q ε h p x η a.inc.1 D pins0 z _ _
            (fun pm => (hheat_props z hz none pm).1)
        | some hp =>
          dsimp only
          by_cases hs : D8.successor x a.path a.inc.1 = true
          · simp only [if_pos hs]
            by_cases hpos : hp.2 = true
            · simp only [if_pos hpos]
              exact (output_differentiableOn hd Q ε h p x η a.inc.1 D pins0 z _ _
                (fun pm => (hheat_props z hz (some hp.1) pm).1)).sub
                (output_differentiableOn hd Q ε h p x η a.inc.1 D pins0 z _ _
                  (fun pm => (hheat_props z hz none pm).1))
            · simp only [if_neg hpos]
              exact ((output_differentiableOn hd Q ε h p x η a.inc.1 D pins0 z _ _
                (fun pm => (hheat_props z hz (some hp.1) pm).1)).sub
                (output_differentiableOn hd Q ε h p x η a.inc.1 D pins0 z _ _
                  (fun pm => (hheat_props z hz none pm).1))).neg
          · simp only [if_neg hs]; exact differentiableOn_const _
      · simp only [if_neg hz]; exact differentiableOn_const _
    set Mhalf : ℝ := 2 * (if a.inc.1.ch = .mat then 136 * max bumpDerivMax 144 else 51) *
      16 ^ (2 * (d + 1)) * projCCplx d K.Lblk K.Blast *
      (400 * (10 : ℝ) ^ d) ^ (D4.mainLeg a.inc.1).length
    have hMhalf_nn : 0 ≤ Mhalf := by
      have hcoeff : 0 ≤ (if a.inc.1.ch = .mat then 136 * max bumpDerivMax 144 else 51 : ℝ) := by
        split_ifs <;> positivity
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hcoeff) (by positivity))
        (projCCplx_nonneg _ _ _)) (by positivity)
    have hbd_none : ‖D8.atDepth L₀ p x a.path η a.recd a.inc.1 a.idx a.inc.1.rho none‖ ≤ Mhalf := by
      have h1 := short_atDepth_none_norm_le hd Q ε h p x a.path hw η a.recd a.inc.1
        (by simp [hch]) a.idx a.inc.1.rho
      have hle_p := projC_le_projCCplx d K.Lblk K.Blast
      have hle_pow : (25 * (5 : ℝ) ^ d) ^ (D4.mainLeg a.inc.1).length ≤
          (400 * (10 : ℝ) ^ d) ^ (D4.mainLeg a.inc.1).length :=
        pow_le_pow_left₀ (by positivity)
          (mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) d)
            (by positivity) (by norm_num)) _
      have hcoeff : 0 ≤ (if a.inc.1.ch = .mat then 136 * max bumpDerivMax 144 else 51 : ℝ) := by
        split_ifs <;> positivity
      refine h1.trans ?_
      change _ ≤ 2 * (if a.inc.1.ch = .mat then 136 * max bumpDerivMax 144 else 51) *
        16 ^ (2 * (d + 1)) * projCCplx d K.Lblk K.Blast *
        (400 * (10 : ℝ) ^ d) ^ (D4.mainLeg a.inc.1).length
      exact mul_le_mul (mul_le_mul_of_nonneg_left hle_p (by positivity)) hle_pow
        (by positivity) (mul_nonneg (by positivity) (projCCplx_nonneg _ _ _))
    have hbd_some : ∀ v ∈ Metric.ball (0 : ℂ) (2 * diskRad d K.Lblk),
        ‖D8.atDepth L₀ p x a.path η a.recd a.inc.1 a.idx a.inc.1.rho (some (sp, v))‖ ≤ Mhalf := by
      intro v hv
      rw [hat_some v]
      by_cases hex : ∃ z ∈ SC.Proj.nodes Tshort, D8.arm x D z = some (D4.mainLeg a.inc.1)
      · obtain ⟨z₀, hz₀_mem, hz₀_arm⟩ := hex
        have hsum : (∑ z ∈ SC.Proj.nodes Tshort,
            if D8.arm x D z = some (D4.mainLeg a.inc.1) then
              D8.endpoint x a.path a.inc.1 fun g =>
                D8.output L₀ p x η a.inc.1 D pins0 z (D8.status L₀ p x a.path η a.idx)
                  (D8.heat x (D6.Grid L₀ p x) D (some (sp, v)) pins0 (D6.observed x L₀ p η.1).spin g z)
            else 0) =
            D8.endpoint x a.path a.inc.1 fun g =>
              D8.output L₀ p x η a.inc.1 D pins0 z₀ (D8.status L₀ p x a.path η a.idx)
                (D8.heat x (D6.Grid L₀ p x) D (some (sp, v)) pins0 (D6.observed x L₀ p η.1).spin g z₀) := by
          rw [Finset.sum_eq_single z₀]
          · rw [if_pos hz₀_arm]
          · intro z _ hne
            rw [if_neg fun h' => hne (arm_injective hd x hkinj h' hz₀_arm)]
          · intro hnot; exact absurd hz₀_mem hnot
        rw [hsum]
        set Mh := projCCplx d K.Lblk K.Blast * (400 * (10 : ℝ) ^ d) ^ (D4.mainLeg a.inc.1).length
        have hMh : 0 ≤ Mh := mul_nonneg (projCCplx_nonneg _ _ _) (by positivity)
        have hend : ∀ (F : Option ℕ → ℂ) {C : ℝ}, 0 ≤ C → (∀ g, ‖F g‖ ≤ C) →
            ‖D8.endpoint x a.path a.inc.1 F‖ ≤ 2 * C := by
          intro F C hC hF
          unfold D8.endpoint
          cases a.inc.1.alt with
          | none => dsimp only; linarith [hF none]
          | some hp =>
            rcases hp with ⟨h', pos⟩; dsimp only
            have hd1 : ‖F (some h') - F none‖ ≤ 2 * C :=
              (norm_sub_le _ _).trans (by linarith [hF (some h'), hF none])
            split_ifs
            · exact hd1
            · rw [norm_neg]; exact hd1
            · rw [norm_zero]; linarith
        by_cases hmat : a.inc.1.ch = .mat
        · refine (hend _ (by positivity) fun g =>
            output_norm_le hd Q ε h p x η a.inc.1 D pins0 z₀ _ _ hMh
              (fun pm => (hheat_props z₀ hz₀_arm g pm).2 v hv)).trans (le_of_eq ?_)
          dsimp only [Mhalf, Mh]; simp only [hmat, ↓reduceIte]; ring
        · have hpa : a.inc.1.ch = .phys ∨ a.inc.1.ch = .aux := by
            simp_all
          refine (hend _ (by positivity) fun g =>
            output_norm_le_phys_aux hd Q ε h p x η a.inc.1 hpa D pins0 z₀ _ _ hMh
              (fun pm => (hheat_props z₀ hz₀_arm g pm).2 v hv)).trans (le_of_eq ?_)
          dsimp only [Mhalf, Mh]; simp only [if_neg hmat]; ring
      · push Not at hex
        rw [sum_eq_zero fun z hz => if_neg (hex z hz), norm_zero]
        exact hMhalf_nn
    refine ⟨hdiff_some.sub (differentiableOn_const _), fun v hv => ?_⟩
    refine (norm_sub_le _ _).trans ?_
    have h2 : 2 * Mhalf = changeDiskBound hd ε x a := by
      unfold changeDiskBound Mhalf
      simp only [hch]
      ring
    linarith [hbd_some v hv, hbd_none]

/-- Explicit Cauchy Taylor-coefficient bound for `D8.change L₀ p x η a B`, valid for all
5 channels, all `b : ℕ`, and all `B : D8.Mask d`. -/
theorem taylorCoef_change_norm_le (η : Ω L₀ p x) (a : D8.Request x) (hw : x.P.live a.path)
    (B : D8.Mask d) (b : ℕ) :
    ‖taylorCoef b (D8.change L₀ p x η a B)‖ ≤
      changeDiskBound hd ε x a * (1 / diskRad d (D0.layout hd ε).Lblk) ^ b := by
  have hprops := change_disk_props hd Q ε h p x η a hw B
  have hrad := diskRad_pos hd (D0.layout hd ε).Lblk
  refine norm_taylorCoef_le_of_ball hrad (changeDiskBound_nonneg hd ε x a) hprops.1
    (fun w hw => hprops.2 w ?_) b
  rw [Metric.mem_closedBall, dist_zero_right] at hw
  rw [Metric.mem_ball, dist_zero_right]
  linarith

end ChangeDisk

end CritFPTAS.CA1V2J.P25.altAgy.RowsZ4Change
end
