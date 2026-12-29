import CritFPTAS.CA1V2_P16K2_P3dartS_cx_Switch

/-!
# A reciprocal pair of matrix rows

Realize a pair of nonzero local entries at a *single* cube point.
All other coordinates have zero derivatives. This tests the actual
K8 field in unitOutput, before summation over D4 placements.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K2Skeptic.DartCX.Reciprocal
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words Predict P16 P16K P16K2 P16K2S
open Classical altAgy altAgy.W2 MeasureTheory SCCube
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

local notation "fP" => (N2.thBump.normed volume)
local notation "fM" => (D8.minusBump.normed volume)

theorem center {t : ℝ} (B : ContDiffBump t) : B.normed volume t ≠ 0 := by
  change t ∈ Function.support (B.normed volume)
  rw [B.support_normed_eq]
  exact Metric.mem_ball_self B.rOut_pos

theorem center_flat {t : ℝ} (B : ContDiffBump t) : deriv (B.normed volume) t = 0 := by
  have hloc : B.normed volume =ᶠ[𝓝 t] fun _ => (1:ℝ) / (∫ x, B x) := by
    filter_upwards [Metric.ball_mem_nhds t B.rIn_pos] with x hx
    simp only [ContDiffBump.normed,B.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)]
  rw [hloc.deriv_eq,deriv_const]

lemma plus_zero {t : ℝ} (ht : t ≤ 1/2) : fP t = 0 := by
  by_contra hn
  change t ∈ Function.support fP at hn
  rw [N2.thBump.support_normed_eq, Real.ball_eq_Ioo] at hn
  simp only [N2.thBump,Set.mem_Ioo] at hn
  linarith [hn.1]

lemma minus_zero {t : ℝ} (ht : 3/16 ≤ t) : fM t = 0 := by
  by_contra hn
  change t ∈ Function.support fM at hn
  rw [D8.minusBump.support_normed_eq, Real.ball_eq_Ioo] at hn
  simp only [D8.minusBump,Set.mem_Ioo] at hn
  linarith [hn.2]

lemma step_zero {t : ℝ} (ht : t < 1/4) : deriv N2.hStep t = 0 := by
  have hloc : N2.hStep =ᶠ[𝓝 t] fun _ => (0:ℝ) := by
    filter_upwards [gt_mem_nhds ht] with s hs
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  rw [hloc.deriv_eq,deriv_const]

lemma step_one {t : ℝ} (ht : 1/2 < t) : deriv N2.hStep t = 0 := by
  have hloc : N2.hStep =ᶠ[𝓝 t] fun _ => (1:ℝ) := by
    filter_upwards [lt_mem_nhds ht] with s hs
    exact Real.smoothTransition.one_of_one_le (by linarith)
  rw [hloc.deriv_eq,deriv_const]

lemma flat {r : ℝ} (hr : r = 1/8 ∨ r = 3/4) :
    deriv N2.hStep r = 0 ∧ deriv fP r = 0 ∧ deriv fM r = 0 := by
  rcases hr with rfl|rfl
  · refine ⟨step_zero (by norm_num),?_,center_flat D8.minusBump⟩
    have hloc : fP =ᶠ[𝓝 (1/8:ℝ)] fun _ => (0:ℝ) := by
      filter_upwards [gt_mem_nhds (show (1/8:ℝ) < 1/2 by norm_num)] with s hs
      exact plus_zero (Set.mem_Iio.mp hs).le
    rw [hloc.deriv_eq,deriv_const]
  · refine ⟨step_one (by norm_num),center_flat N2.thBump,?_⟩
    have hloc : fM =ᶠ[𝓝 (3/4:ℝ)] fun _ => (0:ℝ) := by
      filter_upwards [lt_mem_nhds (show (3/16:ℝ) < 3/4 by norm_num)] with s hs
      exact minus_zero (Set.mem_Ioi.mp hs).le
    rw [hloc.deriv_eq,deriv_const]

structure Slopes (t s : ℝ) : Prop where
  ht : t ∈ Set.Ioo (1/8:ℝ) (3/16)
  hs : s ∈ Set.Ioo (1/4:ℝ) (1/2)
  minus : deriv fM t ≠ 0
  step : deriv N2.hStep s ≠ 0

lemma smooth : ContDiff ℝ 2 N2.hStep := N2.K0_ok.2.2.2.2.2.2.1 2

theorem slopes : ∃ t s, Slopes t s := by
  have hf : ContDiff ℝ 2 fM := D8.minusBump.contDiff_normed
  obtain ⟨t,ht,ht'⟩ := exists_deriv_eq_slope fM (show (1/8:ℝ) < 3/16 by norm_num)
    hf.continuous.continuousOn (hf.differentiable (by norm_num)).differentiableOn
  obtain ⟨s,hs,hs'⟩ := exists_deriv_eq_slope N2.hStep (show (1/4:ℝ) < 1/2 by norm_num)
    smooth.continuous.continuousOn (smooth.differentiable (by norm_num)).differentiableOn
  refine ⟨t,s,ht,hs,?_,?_⟩
  · rw [ht',minus_zero le_rfl,zero_sub]
    exact div_ne_zero (neg_ne_zero.mpr (center D8.minusBump)) (by norm_num)
  · rw [hs',N2.hStep,N2.hStep,Real.smoothTransition.one_of_one_le (by norm_num),
      Real.smoothTransition.zero_of_nonpos (by norm_num)]
    norm_num

variable {V : Type} [DecidableEq V] {K : PhiConst2}

lemma mass (hK : K.hProm = N2.hStep) (y : V) (T : Finset V) (q : V × V) :
    1/4 ≤ ∫ r in (0:ℝ)..1, D8.WqT K y T q r := by
  unfold D8.WqT
  split
  · rw [hK]
    have hc : Continuous (fun r => 1 - N2.hStep r) := continuous_const.sub smooth.continuous
    have hzero : (∫ r in (0:ℝ)..(1/4), (1 - N2.hStep r)) = 1/4 := by
      calc
        _ = ∫ _ in (0:ℝ)..(1/4), (1:ℝ) := by
          refine intervalIntegral.integral_congr fun r hr => ?_
          rw [Set.uIcc_of_le (by norm_num)] at hr
          rw [N2.hStep,Real.smoothTransition.zero_of_nonpos (by linarith [hr.2]),sub_zero]
        _ = _ := by simp
    refine hzero.symm.le.trans (intervalIntegral.integral_mono_interval
      le_rfl (by norm_num) (by norm_num) ?_ (hc.intervalIntegrable _ _))
    exact Filter.Eventually.of_forall fun t => sub_nonneg.mpr (Real.smoothTransition.le_one _)
  · norm_num

lemma outgoing (y z : V) (T : Finset V) (hne : z ≠ y) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) (1/2)) :
    Gq (D8.WqT K y T) (D8.fqT y) (y,z) r = r := by
  calc
    _ = ∫ _ in (0:ℝ)..r, (1:ℝ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hr.1] at ht
      simp [D8.WqT,D8.fqT,Lq,hne,plus_zero (ht.2.trans hr.2)]
    _ = _ := by simp


/-- All undifferentiated coordinates are at the centres of their bumps.
The two stars only have the displayed darts in common. -/
def point (X Y : V) (t s : ℝ) (r : V × V) :=
  if r = (X,Y) then t else if r = (Y,X) then s
  else if r.1 = X ∨ r.1 = Y then 3/4 else 1/8

variable {t s : ℝ}

lemma point_mem (X Y : V) (h : Slopes t s) (r : V × V) : point X Y t s r ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨⟨_,_⟩,⟨_,_⟩,_,_⟩ := h
  unfold point
  split_ifs <;> constructor <;> linarith

lemma off (X Y : V) (t s : ℝ) {r : V × V} (hq : r ≠ (X,Y)) (he : r ≠ (Y,X)) :
    point X Y t s r = 1/8 ∨ point X Y t s r = 3/4 := by
  rw [point,if_neg hq,if_neg he]
  split <;> simp

def floorB := min 1 (min (1/4 * fP (3/4)) (1/4 * fM (1/8)))

lemma floorB_pos : 0 < floorB := by
  have hP := lt_of_le_of_ne (N2.thBump.nonneg_normed (μ := volume) (3/4))
    (center N2.thBump).symm
  have hM := lt_of_le_of_ne (D8.minusBump.nonneg_normed (μ := volume) (1/8))
    (center D8.minusBump).symm
  unfold floorB
  positivity

section Incident
variable {d : ℕ} (x : Instc d) (X Y : x.V) (t s : ℝ)
local notation "q₁" => ((X,Y) : D8.Dart x)
local notation "q₂" => ((Y,X) : D8.Dart x)
local notation "U₀" => (point X Y t s)
local notation "Q₁" => (SC.Cover.incTags x.P.GS X)
local notation "Q₂" => (SC.Cover.incTags x.P.GS Y)

lemma other (hK : K.hProm = N2.hStep) {y : x.V} (hy : y = X ∨ y = Y)
    (T : Finset x.V) (r : D8.Dart x) (hr : r ∈ SC.Cover.incTags x.P.GS y)
    (hq : r ≠ q₁) (he : r ≠ q₂) :
    floorB ≤ Lq (D8.WqT K y T) (D8.fqT y) r (U₀ r) ∧ D8.WqT K y T r (U₀ r) = 1 := by
  have hf := mass hK y T r
  have ha := (mem_filter.mp hr).2
  by_cases hry : r.1 = y
  · have hxy : r.1 = X ∨ r.1 = Y := hry.symm ▸ hy
    have hr' : r.2 ≠ y := fun h => ha.1.ne (hry.trans h.symm)
    rw [Lq,D8.fqT,if_pos hry,point,if_neg hq,if_neg he,if_pos hxy]
    refine ⟨(min_le_of_right_le (min_le_left _ _)).trans ?_,by simp [D8.WqT,hr']⟩
    exact mul_le_mul_of_nonneg_right hf (N2.thBump.nonneg_normed _)
  · have hr' := ha.2.resolve_left hry
    have hxy : ¬ (r.1 = X ∨ r.1 = Y) := by
      rcases hy with rfl|rfl
      · exact fun h => he (Prod.ext (h.resolve_left hry) hr')
      · exact fun h => hq (Prod.ext (h.resolve_right hry) hr')
    rw [Lq,D8.fqT,if_neg hry,point,if_neg hq,if_neg he,if_neg hxy]
    refine ⟨(min_le_of_right_le (min_le_right _ _)).trans ?_,?_⟩
    · exact mul_le_mul_of_nonneg_right hf (D8.minusBump.nonneg_normed _)
    · unfold D8.WqT
      split
      · rw [hK,N2.hStep,Real.smoothTransition.zero_of_nonpos (by norm_num),sub_zero]
      · rfl

def base (d : ℕ) := floorB ^ (2 * (d+1))

lemma base_pos (d : ℕ) : 0 < base d := pow_pos floorB_pos _

lemma lower_prod (hK : K.hProm = N2.hStep) {y : x.V} (hy : y = X ∨ y = Y)
    (T : Finset x.V) (S : Finset (D8.Dart x))
    (hs : S ⊆ SC.Cover.incTags x.P.GS y) (hq : q₁ ∉ S) (he : q₂ ∉ S) :
    base d ≤ ∏ r ∈ S, Lq (D8.WqT K y T) (D8.fqT y) r (U₀ r) := by
  refine (pow_le_pow_of_le_one floorB_pos.le (show floorB ≤ 1 from min_le_left _ _)
    ((card_le_card hs).trans (altAgy.incTags_card_le x y))).trans ?_
  rw [← prod_const]
  exact prod_le_prod₀ (fun _ _ => floorB_pos.le) fun r hr =>
    (other x X Y t s hK hy T r (hs hr) (ne_of_mem_of_not_mem hr hq) (ne_of_mem_of_not_mem hr he)).1

lemma rest_prod (hK : K.hProm = N2.hStep) {y : x.V} (hy : y = X ∨ y = Y)
    (T : Finset x.V) (S : Finset (D8.Dart x))
    (hs : S ⊆ SC.Cover.incTags x.P.GS y) (hq : q₁ ∉ S) (he : q₂ ∉ S) :
    ∏ r ∈ S, D8.WqT K y T r (U₀ r) = 1 :=
  prod_eq_one fun r hr =>
    (other x X Y t s hK hy T r (hs hr) (ne_of_mem_of_not_mem hr hq) (ne_of_mem_of_not_mem hr he)).2

def entry (K : PhiConst2) (y : x.V) (T : Finset x.V) (c : ℂ)
    (q e : D8.Dart x) (u : D8.Dart x → ℝ) : ℂ :=
  Bmat (fun _ : Unit => @k8Field (D8.Dart x) _ D8.ordVV (SC.Cover.incTags x.P.GS y)
    (fun _ => c) (D8.WqT K y T) (D8.fqT y)) () q e u

def gainX (d : ℕ) (t s : ℝ) := (base d * t) * |deriv N2.hStep s|
def gainY (d : ℕ) (t s : ℝ) := (base d * s) * (1/4 * |deriv fM t|)

theorem gains_pos (d : ℕ) (h : Slopes t s) : 0 < gainX d t s ∧ 0 < gainY d t s := by
  have ht : 0 < t := lt_trans (by norm_num) h.ht.1
  have hs : 0 < s := lt_trans (by norm_num) h.hs.1
  exact ⟨mul_pos (mul_pos (base_pos d) ht) (abs_pos.mpr h.step),
    mul_pos (mul_pos (base_pos d) hs) (mul_pos (by norm_num) (abs_pos.mpr h.minus))⟩


lemma mem_pair (ha : x.P.GS.Adj X Y) :
    q₁ ∈ Q₁ ∧ q₂ ∈ Q₁ ∧ q₁ ∈ Q₂ ∧ q₂ ∈ Q₂ := by
  simp [SC.Cover.incTags,ha,ha.symm]

lemma pointX : U₀ q₁ = t := by simp [point]
lemma pointY (hxy : X ≠ Y) : U₀ q₂ = s := by simp [point,hxy.symm]

lemma upper_bound (hK : K.hProm = N2.hStep) (ha : x.P.GS.Adj X Y)
    (ho : D4.dart q₁ < D4.dart q₂) (h : Slopes t s) (T : Finset x.V)
    (hpin : Y ∈ T) (c : ℂ) :
    ‖c‖ * gainX d t s ≤ ‖entry x K X T c q₁ q₂ U₀‖ := by
  let _ : LinearOrder (D8.Dart x) := D8.ordVV
  have hlt : q₁ < q₂ := ho
  obtain ⟨hq,he,_⟩ := mem_pair x X Y ha
  let W := D8.WqT K X T
  have hd : HasDerivAt (W q₂) (-deriv N2.hStep s) (U₀ q₂) := by
    rw [pointY x X Y t s ha.ne]
    have hw : W q₂ = fun t => 1 - N2.hStep t := by
      funext t
      simp [W,D8.WqT,hpin,hK]
    rw [hw]
    exact (differentiableAt_of_deriv_ne_zero h.step).hasDerivAt.const_sub _
  have hl := lower_prod x X Y t s hK (Or.inl rfl) T ((Q₁).filter (· < q₁))
    (filter_subset _ _) (by simp) (by simp [hlt.not_gt])
  have hr := rest_prod x X Y t s hK (Or.inl rfl) T (((Q₁).filter (q₁ < ·)).erase q₂)
    ((erase_subset _ _).trans (filter_subset _ _)) (by simp) (by simp)
  have ht : t ∈ Set.Icc (0:ℝ) (1/2) := ⟨by linarith [h.ht.1],by linarith [h.ht.2]⟩
  rw [entry,Bmat,upper_entry Q₁ _ _ _ _ _ _ hq he hlt hd.differentiableAt,hd.deriv,
    pointX x X Y t s,outgoing X Y T ha.ne.symm ht,hr,mul_one,
    norm_neg,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,
    Real.norm_eq_abs,abs_neg,abs_mul,abs_of_nonneg ht.1,gainX,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hl.trans (le_abs_self _)) ht.1)
      (norm_nonneg _)) (abs_nonneg _)

lemma lower_bound (hK : K.hProm = N2.hStep) (ha : x.P.GS.Adj X Y)
    (ho : D4.dart q₁ < D4.dart q₂) (h : Slopes t s) (T : Finset x.V) (c : ℂ) :
    ‖c‖ * gainY d t s ≤ ‖entry x K Y T c q₂ q₁ U₀‖ := by
  let _ : LinearOrder (D8.Dart x) := D8.ordVV
  have hlt : q₁ < q₂ := ho
  obtain ⟨_,_,hq,he⟩ := mem_pair x X Y ha
  let W := D8.WqT K Y T
  let A := ∫ r in (0:ℝ)..1, W q₁ r
  have hA : 1/4 ≤ A := mass hK Y T q₁
  have hd : HasDerivAt (Lq W (D8.fqT Y) q₁) (A * deriv fM t) (U₀ q₁) := by
    rw [pointX x X Y t s]
    have hf : D8.fqT Y q₁ = fM := by simp [D8.fqT,ha.ne]
    change HasDerivAt (fun r => A * D8.fqT Y q₁ r) _ _
    rw [hf]
    exact (differentiableAt_of_deriv_ne_zero h.minus).hasDerivAt.const_mul A
  have hl := lower_prod x X Y t s hK (Or.inr rfl) T (((Q₂).filter (· < q₂)).erase q₁)
    ((erase_subset _ _).trans (filter_subset _ _)) (by simp) (by simp)
  have hr := rest_prod x X Y t s hK (Or.inr rfl) T ((Q₂).filter (q₂ < ·))
    (filter_subset _ _) (by simp [hlt.not_gt]) (by simp)
  have hs : s ∈ Set.Icc (0:ℝ) (1/2) := ⟨by linarith [h.hs.1],h.hs.2.le⟩
  rw [entry,Bmat,lower_entry Q₂ _ _ _ _ _ _ he hq hlt hd.differentiableAt,hd.deriv,
    pointY x X Y t s ha.ne,outgoing Y X T ha.ne hs,hr,mul_one,
    norm_neg,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,
    Real.norm_eq_abs,abs_mul,abs_of_nonneg hs.1,abs_mul,gainY,← mul_assoc]
  have hb := (base_pos d).le
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hl.trans (le_abs_self _)) hs.1) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (hA.trans (le_abs_self _)) (abs_nonneg _)) (by positivity)
    (mul_nonneg (norm_nonneg _) (mul_nonneg (abs_nonneg _) hs.1))

lemma reversed_zero (K : PhiConst2) (ha : x.P.GS.Adj X Y)
    (ho : D4.dart q₁ < D4.dart q₂) (T : Finset x.V) (c : ℂ) (u : D8.Dart x → ℝ) :
    entry x K Y T c q₁ q₂ u = 0 := by
  let _ : LinearOrder (D8.Dart x) := D8.ordVV
  have hlt : q₁ < q₂ := ho
  obtain ⟨_,_,hq,he⟩ := mem_pair x X Y ha
  have hw : D8.WqT K Y T q₂ = fun _ => 1 := by
    funext r
    simp [D8.WqT,ha.ne]
  have hd : HasDerivAt (D8.WqT K Y T q₂) 0 (u q₂) := by rw [hw]; exact hasDerivAt_const _ _
  rw [entry,Bmat,upper_entry Q₂ _ _ _ _ _ _ hq he hlt hd.differentiableAt,hd.deriv]
  simp


/-- Signed sum of the two assignments at reciprocal darts.
The reversed assignment is identically zero. -/
theorem reciprocal (hK : K.hProm = N2.hStep) (ha : x.P.GS.Adj X Y)
    (ho : D4.dart q₁ < D4.dart q₂) (h : Slopes t s) (A B : Finset x.V)
    (hpin : Y ∈ A) (c b : ℂ) :
    (‖c‖ * gainX d t s) * (‖b‖ * gainY d t s) ≤
      ‖entry x K X A c q₁ q₂ U₀ * entry x K Y B b q₂ q₁ U₀ +
        entry x K X A c q₂ q₁ U₀ * entry x K Y B b q₁ q₂ U₀‖ := by
  rw [reversed_zero x X Y K ha ho, mul_zero,add_zero,norm_mul]
  exact mul_le_mul (upper_bound x X Y t s hK ha ho h A hpin c)
    (lower_bound x X Y t s hK ha ho h B b)
    (mul_nonneg (norm_nonneg _) (gains_pos t s d h).2.le) (norm_nonneg _)

variable (L : Plan d) (p : Par) (η : D6.Sample L p x)

/-- Replace only the cube. Both spin coordinates, the status table,
the trial outcomes, phases and thresholds retain their values. -/
def sample : D6.Sample L p x :=
  (η.1,η.2.1,η.2.2.1,η.2.2.2.1,U₀,η.2.2.2.2.2)

local notation "η₀" => (sample x X Y t s L p η)
local notation "E₀" => (P7.Matrix.env L p x η₀ (P7.Matrix.initial L p x))

theorem cube_eq (h : Slopes t s) : D8.cube L p x E₀ = U₀ := by
  funext q
  change max 0 (min 1 (U₀ q)) = U₀ q
  have hr := point_mem X Y h q
  rw [min_eq_right hr.2,max_eq_right hr.1]

theorem flat_off (hK : (D6.Grid L p x).hProm = N2.hStep) (h : Slopes t s) {r : D8.Dart x}
    (h₁ : r ≠ q₁) (h₂ : r ≠ q₂) : ¬ varies L p x η₀ r := by
  obtain ⟨hm,hp,hf⟩ := flat (off X Y t s h₁ h₂)
  unfold varies
  simp only [switches,cube_eq x X Y t s L p η h,hK,hm,hp,hf,ne_eq,not_true_eq_false,or_self]
  exact not_false

def children (D : D8.SlotD x.V d) (pins : D8.Mask d) (z : SC.Proj.Pos (d-1)) :=
  (pins.filter fun γ => γ ≠ [] ∧ γ.dropLast = z).image (D8.zVD D)

lemma local_output (h : Slopes t s) (r : RowD) (D : D8.SlotD x.V d)
    (pins : D8.Mask d) (z : SC.Proj.Pos (d-1)) (pm : D8.Dart x → Bool)
    (R : (D8.Dart x → Bool) → ℂ) {q e : D8.Dart x}
    (hc : r.ch = .mat) (hio : r.matIO = some (D4.dart q,D4.dart e))
    (he : e ∈ SC.Cover.incTags x.P.GS (D8.zVD D z)) :
    ‖unitOutput L p x η₀ r D pins z pm R‖ =
      2 * ‖entry x (D6.Grid L p x) (D8.zVD D z) (children x D pins z) (R pm) q e U₀‖ := by
  simp only [unitOutput,hc,hio,Option.getD_some,P7K.S1.D1.undart_dart,if_pos he,
    norm_mul,phase_norm_eq,cube_eq x X Y t s L p η h]
  rfl

theorem actual_X (hK : (D6.Grid L p x).hProm = N2.hStep)
    (ha : x.P.GS.Adj X Y) (ho : D4.dart q₁ < D4.dart q₂) (h : Slopes t s)
    (r : RowD) (D : D8.SlotD x.V d) (pins : D8.Mask d) (z : SC.Proj.Pos (d-1))
    (pm : D8.Dart x → Bool) (R : (D8.Dart x → Bool) → ℂ)
    (hc : r.ch = .mat) (hio : r.matIO = some (D4.dart q₁,D4.dart q₂))
    (hy : D8.zVD D z = X) (hp : Y ∈ children x D pins z) :
    2 * (‖R pm‖ * gainX d t s) ≤ ‖unitOutput L p x η₀ r D pins z pm R‖ := by
  rw [local_output x X Y t s L p η h r D pins z pm R hc hio
    (by rw [hy]; exact (mem_pair x X Y ha).2.1),hy]
  exact mul_le_mul_of_nonneg_left (upper_bound x X Y t s hK ha ho h _ hp _) (by norm_num)

theorem actual_Y (hK : (D6.Grid L p x).hProm = N2.hStep)
    (ha : x.P.GS.Adj X Y) (ho : D4.dart q₁ < D4.dart q₂) (h : Slopes t s)
    (r : RowD) (D : D8.SlotD x.V d) (pins : D8.Mask d) (z : SC.Proj.Pos (d-1))
    (pm : D8.Dart x → Bool) (R : (D8.Dart x → Bool) → ℂ)
    (hc : r.ch = .mat) (hio : r.matIO = some (D4.dart q₂,D4.dart q₁))
    (hy : D8.zVD D z = Y) :
    2 * (‖R pm‖ * gainY d t s) ≤ ‖unitOutput L p x η₀ r D pins z pm R‖ := by
  rw [local_output x X Y t s L p η h r D pins z pm R hc hio
    (by rw [hy]; exact (mem_pair x X Y ha).2.2.1),hy]
  exact mul_le_mul_of_nonneg_left (lower_bound x X Y t s hK ha ho h _ _) (by norm_num)

end Incident

section Selected
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t) (X Y : x.V)
    (η : D6.Sample (plan hd Q ε h) p x)
    (a : D7.Cover (plan hd Q ε h) p x) (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)
local notation "L₀" => (plan hd Q ε h)
local notation "η₀" => (sample x X Y t s L₀ p η)
local notation "Z₀" => (optionalS hd Q ε h p x w η₀ a u z v θ)

/-- An exact support test for the signed sum. For this sample every nonzero
coefficient with any matrix output has precisely the two designated darts. -/
theorem only_pair (hs : Slopes t s) (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (C : Connected.Piece (Site' x)) (hc : Connected.coeff Z₀ C.val ≠ 0)
    {b : D8.Dart x} (hb : Sum.inr b ∈ C.val) (r : D8.Dart x) :
    Sum.inr r ∈ C.val ↔ r = (X,Y) ∨ r = (Y,X) := by
  obtain ⟨q,e,hne,hq,he,_,hv⟩ :=
    support_pair hd Q ε h p x w η₀ a u z v θ hx hw C hc hb
  have hall (l : D8.Dart x) (hl : Sum.inr l ∈ C.val) : l = (X,Y) ∨ l = (Y,X) := by
    by_contra! hnot
    exact flat_off x X Y t s L₀ p η rfl hs hnot.1 hnot.2 (hv l hl).1
  refine ⟨hall r,?_⟩
  have hq' := hall _ hq
  have he' := hall _ he
  rintro (rfl|rfl) <;> rcases hq' with rfl|rfl <;> rcases he' with rfl|rfl <;> first | contradiction | assumption

end Selected
end CritFPTAS.CA1V2J.P16.P16K2Skeptic.DartCX.Reciprocal
end
