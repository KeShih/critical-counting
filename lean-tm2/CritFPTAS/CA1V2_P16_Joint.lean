import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D13
import CritFPTAS.CA1V2_P16_Score
import CritFPTAS.CA1V2_P4
import CritFPTAS.CA1V2_P5
import CritFPTAS.CA1V2_P6
import CritFPTAS.CA1V2_P16_Law
import CritFPTAS.CA1V2_P16_Replay
import CritFPTAS.CA1V2_P16_Slots
import CritFPTAS.ahm2bN_rd11_combine
import CritFPTAS.CA1V2_P8
import CritFPTAS.AHHolder
import CritFPTAS.SCB25Final

/-!
# CA-1 v2, P16. Conditional priority squares

Fix raw letters at permanent departures. At all other departures fix the
chosen slot and sample order and priority together (combination.md:102–114).

`kbd_of_rows` is a reduction. It remains to construct a stop source and a
common predictor satisfying `Score.Rows` and `PlacementBounds`. The latter
includes `Factorization` for the actual D8 occurrence sums and `PointBounds`
for the W9 witnesses, copy envelopes, tie charges and predictable loads.
`factorization_of_grouped` reduces the signed identity to grouping stripped
coefficients for just the reference word and checking the owner lists.
`zero_cost_bound` and `kbd_long` prove special cases directly.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16
open Finset MeasureTheory AH AH.N.RD8S SCB25 ReadoutAsm CA2
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ}

section Square

variable (hd : 2 ≤ d) (P : DirectedProblem V d) (Q : Quadrature d m)
    (Dp : V → ℝ) (rb bexp n : ℕ) (T : ℝ)

local notation "E" => SC.KID.extFull P Dp rb bexp n T

def pathWt (w : Word d t) := liveMass (P.toTree hd) w * (E t w)^2

lemma pathWt_eq {w w' : Word d t} (hs : Same P w w') :
    pathWt hd P Dp rb bexp n T w = pathWt hd P Dp rb bexp n T w' := by
  classical
  have hmass (w : Word d t) :
      liveMass (P.toTree hd) w = if P.live w then mass d t else 0 := by
    unfold liveMass
    split
    · rename_i h
      rw [if_pos (show P.live w from h)]
    · rename_i h
      rw [if_neg (show ¬ P.live w from h)]
  unfold pathWt
  rw [hmass,hmass]
  by_cases hw : P.live w
  · rw [if_pos hw,if_pos (live_of_same P hs hw),exterior_eq P hs hw]
  · rw [if_neg hw,if_neg (fun hw' => hw (live_of_same P (same_symm P hs) hw')),zero_mul,zero_mul]

/-- Reversibility under exactly the masked, damped, live path measure. -/
lemma stationary (F : Word d t → ℝ) :
    (∑ w, pathWt hd P Dp rb bexp n T w * ∑ w', move P w w' * F w') =
    ∑ w, pathWt hd P Dp rb bexp n T w * F w := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun w _ => ?_
  calc
    _ = ∑ w', move P w w' * (pathWt hd P Dp rb bexp n T w * F w) := by
      refine sum_congr rfl fun w' _ => ?_
      rw [move_symm P w w']
      by_cases h : move P w' w = 0
      · simp [h]
      rw [pathWt_eq hd P Dp rb bexp n T (same_of_move P w' h), mul_left_comm]
    _ = _ := by rw [← sum_mul, move_sum P w hd, one_mul]

abbrev Val (d m t : ℕ) := Word d t → (Fin t → Fin m) → ℂ

def readPair (F : Val d m t) (e : Draw d m t) := F (fun j => (e j).1) (fun j => (e j).2)

def rms {ι : Type} [Fintype ι] (π : ι → ℝ) (f : ι → ℂ) : ℝ :=
  Real.sqrt (∑ e, π e * ‖f e‖ ^ 2)

lemma rms_sq {ι : Type} [Fintype ι] {π : ι → ℝ} (hπ : ∀ e, 0 ≤ π e) (f : ι → ℂ) :
    rms π f ^ 2 = ∑ e, π e * ‖f e‖ ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun i _ => mul_nonneg (hπ i) (sq_nonneg _))

/-- First take posterior Jensen. The resampled square then has the exact
product law needed for two copies, without any extra factor for the mask. -/
lemma posterior_to_joint (A F : Val d m t)
    (ha : ∀ w, P.live w → ∀ ρ, A w ρ = (E t w : ℂ) * F w ρ) :
    ∑ w, liveMass (P.toTree hd) w * ‖∑ ρ, (postW Q w ρ : ℂ) * A w ρ‖ ^ 2 ≤
      ∑ w, pathWt hd P Dp rb bexp n T w * rms (prob P Q w) (readPair F) ^ 2 := by
  refine (AH.cond_jensen (Δ := fun _ : Word d t => Fin t → Fin m)
    (liveMass (P.toTree hd)) (liveMass_nonneg (P.toTree hd))
    (postW Q) (postW_nonneg Q) (postW_sum Q hd) A).trans ?_
  have he (w : Word d t) : rms (prob P Q w) (readPair F) ^ 2 =
      ∑ w', move P w w' * ∑ ρ, postW Q w' ρ * ‖F w' ρ‖ ^ 2 := by
    rw [rms_sq (prob_nonneg P Q w)]
    exact disintegrate P Q w (fun w' ρ => ‖F w' ρ‖ ^ 2)
  simp_rw [he]
  rw [stationary hd P Dp rb bexp n T (fun w' => ∑ ρ, postW Q w' ρ * ‖F w' ρ‖ ^ 2)]
  refine le_of_eq (sum_congr rfl fun w _ => ?_)
  unfold pathWt
  by_cases hw : P.live w
  · simp_rw [ha w hw,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    rw [mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine sum_congr rfl fun ρ _ => ?_
    exact mul_left_comm _ _ _
  · have h0 : liveMass (P.toTree hd) w = 0 :=
      if_neg (show ¬ (P.toTree hd).live w from hw)
    simp [h0]

end Square

section Projection
open scoped ComplexConjugate
variable {ι : Type} [Fintype ι] {π : ι → ℝ}

/-- The same functional is used on every decoration and every hidden sample.
The test vector is chosen only after integration. -/
def project (π : ι → ℝ) (f g : ι → ℂ) : ℂ :=
  ∑ i, ((π i : ℂ) * conj (f i) / (rms π f : ℂ)) * g i

lemma project_eq (π : ι → ℝ) (f g : ι → ℂ) :
    project π f g = (∑ i, (π i : ℂ) * (conj (f i) * g i)) / (rms π f : ℂ) := by
  rw [project,Finset.sum_div]
  exact sum_congr rfl fun i _ => by rw [div_mul_eq_mul_div,mul_assoc]

lemma project_self (hπ : ∀ i, 0 ≤ π i) (f : ι → ℂ) :
    project π f f = (rms π f : ℂ) := by
  rw [project_eq]
  have he : (∑ i, (π i : ℂ) * (conj (f i) * f i)) = (rms π f : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow,rms_sq hπ]
    simp only [Complex.conj_mul',Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow]
  rw [he,sq,mul_self_div_self]

lemma norm_project_le (hπ : ∀ i, 0 ≤ π i) (f g : ι → ℂ) :
    ‖project π f g‖ ≤ rms π g := by
  have hf : 0 ≤ rms π f := Real.sqrt_nonneg _
  rw [project_eq,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hf]
  rcases hf.eq_or_lt with he|hp
  · rw [← he,div_zero]
    exact Real.sqrt_nonneg _
  rw [div_le_iff₀ hp, mul_comm (rms π g)]
  refine (norm_sum_le _ _).trans ?_
  have cs := Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => Real.sqrt (π i) * ‖f i‖)
    (fun i => Real.sqrt (π i) * ‖g i‖)
  simp only [mul_pow,Real.sq_sqrt (hπ _)] at cs
  refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) cs
  rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (hπ i),mul_mul_mul_comm, Real.mul_self_sqrt (hπ i)]

lemma project_sum {A : Type} [Fintype A] (π : ι → ℝ) (f : ι → ℂ)
    (a : A → ℝ) (g : A → ι → ℂ) :
    project π f (fun i => ∑ j, (a j : ℂ) * g j i) =
    ∑ j, (a j : ℂ) * project π f (g j) := by
  unfold project
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable {H : Type} [MeasurableSpace H] {μ : Measure H} [IsFiniteMeasure μ]

lemma project_bm (π : ι → ℝ) (f : ι → ℂ) {g : H → ι → ℂ}
    (hg : ∀ i, P8.BM (fun η => g η i)) : P8.BM (fun η => project π f (g η)) :=
  P8.BM.sum _ fun i _ => (P8.BM.const _).mul (hg i)

lemma project_integral {A : Type} [Fintype A] (hπ : ∀ i, 0 ≤ π i)
    (a : A → ℝ) (G : H → A → ι → ℂ) (hg : ∀ j i, P8.BM (fun η => G η j i))
    (f : ι → ℂ) (hf : ∀ i, π i ≠ 0 →
      f i = ∫ η, ∑ j, (a j : ℂ) * G η j i ∂μ) :
    (∫ η, ∑ j, (a j : ℂ) * project π f (G η j) ∂μ) = (rms π f : ℂ) := by
  have hi (i : ι) : Integrable (fun η => ∑ j, (a j : ℂ) * G η j i) μ :=
    (P8.BM.sum univ fun j _ => (P8.BM.const (a j : ℂ)).mul (hg j i)).integrable
  simp_rw [← project_sum]
  rw [← project_self hπ f]
  unfold project
  rw [integral_finsetSum _ (fun i _ => (hi i).const_mul _)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_const_mul]
  by_cases h : π i = 0
  · simp [h]
  · rw [← hf i h]

lemma bm_norm_sq {f : H → ℂ} (h : P8.BM f) : Integrable (fun η => ‖f η‖ ^ 2) μ := by
  obtain ⟨hm,M,_,hM⟩ := h
  refine Integrable.of_bound (hm.norm.pow_const 2).aestronglyMeasurable (M ^ 2)
    (Filter.Eventually.of_forall fun η => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hM η) 2

end Projection


section Compression
open SCCube

/-- Two-copy list budget in SCB25Defs.lean:864. The list-to-name injection
and the required component system will remain unchanged on positive lists. -/
def budget (M : DecModel d m t) (L : M.Lst) : ℝ := M.wL L * ‖M.cL L‖ ^ 2
def total (M : DecModel d m t) := ∑ L, budget M L
def active (M : DecModel d m t) := univ.filter fun L => 0 < budget M L

def Dominated (M : DecModel d m t) (lin χ E : ℝ) : Prop :=
  ∀ L, budget M L ≤ Real.exp (2 * lin + 2 * χ * E) *
    Xf M.reqSys.tieData (compCcp M.reqSys) M.reqSys.N.isP (M.listToP L) *
    Xt M.reqSys.tieData (compCcp M.reqSys) M.reqSys.N.isP (M.listToP L)

/-- Priority factors depend on a raw letter and a priority draw together.
M4 is imposed at that law, before specialization to a rank. -/
structure Joint (d m t : ℕ) where
  model : DecModel d m t
  factor : model.Lst → Fin t → Pair d m → ℂ

def Joint.sum (M : Joint d m t) (e : Draw d m t) :=
  ∑ L, M.model.cL L * SCCube.chi (M.model.T L) (M.factor L) e

def Joint.Valid (M : Joint d m t) (π : Fin t → Pair d m → ℝ) (lin χ E : ℝ) : Prop :=
  M4CountIface M.model.T M.model.wL ∧
  (∀ L, ∀ j ∈ M.model.T L, ∑ e, (π j e : ℂ) * M.factor L j e = 0) ∧
  (∀ L j e, ‖M.factor L j e‖ ≤ 1) ∧ Dominated M.model lin χ E

lemma Joint.bound (M : Joint d m t) (hd : 2 ≤ d) (P : DirectedProblem V d)
    (Q : Quadrature d m) (w : Word d t) (f : Draw d m t → ℂ) {lin χ E : ℝ}
    (hm : M.Valid (law P Q w) lin χ E) :
    ‖project (prob P Q w) f M.sum‖ ^ 2 ≤ 2 * total M.model := by
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _)
    (norm_project_le (prob_nonneg P Q w) f M.sum) 2) ?_
  rw [rms_sq (prob_nonneg P Q w)]
  exact SCCube.m4_two (law P Q w) (law_nonneg P Q w) (law_sum P Q w hd)
    M.model.T M.factor hm.2.1 hm.2.2.1 M.model.cL M.model.wL hm.1.1 hm.1.2

variable (M : DecModel d m t)

lemma active_pos (L : ↥(active M)) : 0 < budget M L.val :=
  (mem_filter.mp L.property).2

lemma active_sum (hw : ∀ L, 0 < M.wL L) :
    ∑ L : ↥(active M), budget M L.val = total M := by
  change ∑ L ∈ (active M).attach, budget M L.val = ∑ L, budget M L
  rw [sum_attach]
  refine sum_subset (subset_univ _) fun L hL hn => ?_
  refine le_antisymm (le_of_not_gt fun h => hn (mem_filter.mpr ⟨hL,h⟩)) ?_
  exact mul_nonneg (hw L).le (sq_nonneg _)

lemma total_pos (hw : ∀ L, 0 < M.wL L) (L : ↥(active M)) : 0 < total M := by
  rw [← active_sum M hw]
  exact (active_pos M L).trans_le (single_le_sum (fun i _ => (active_pos M i).le) (mem_univ L))

/-- Allocate a scalar to the positive lists in proportion to their budgets.
Their new inverse weights sum to two. A zero budget gives the empty sum. -/
def compress (b : ℂ) : DecModel d m t where
  Lst := ↥(active M)
  T := fun _ => ∅
  f := fun _ _ _ => 0
  cL := fun L => ((budget M L.val / total M : ℝ) : ℂ) * b
  wL := fun L => total M / (2 * budget M L.val)
  Name := M.Name
  Row := M.Row
  Wrd := M.Wrd
  SetId := M.SetId
  Comp := M.Comp
  reqSys := M.reqSys
  listToP := fun L => M.listToP L.val
  listToP_inj := fun _ _ h => Subtype.ext (M.listToP_inj h)

lemma compress_sum (hw : ∀ L, 0 < M.wL L) {b : ℂ} (hb : ‖b‖ ^ 2 ≤ 2 * total M)
    (ρ : Fin t → Fin m) : (compress M b).Zdec ρ = b := by
  change ∑ L : ↥(active M), ((budget M L.val / total M : ℝ) : ℂ) * b *
      (∏ _j ∈ (∅ : Finset (Fin t)), (0 : ℂ)) = b
  simp only [prod_empty,mul_one,← sum_mul,← Complex.ofReal_sum,← Finset.sum_div,active_sum M hw]
  by_cases h : total M = 0
  · have h0 : b = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg b])
    rw [h0,mul_zero]
  rw [div_self h, Complex.ofReal_one, one_mul]

lemma compress_count (hw : ∀ L, 0 < M.wL L) (b : ℂ) :
    M4CountIface (compress M b).T (compress M b).wL := by
  have hw' (L : ↥(active M)) : 0 < total M / (2 * budget M L.val) :=
    div_pos (total_pos M hw L) (mul_pos (by norm_num) (active_pos M L))
  refine ⟨hw', fun S => ?_⟩
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun L _ _ =>
    inv_nonneg.mpr (hw' L).le)).trans ?_
  change (∑ L : ↥(active M), (total M / (2 * budget M L.val))⁻¹) ≤ 2
  simp only [inv_div,← sum_div,← mul_sum,active_sum M hw]
  by_cases h : total M = 0
  · simp [h]
  rw [mul_div_cancel_right₀ _ h]

lemma compress_p4 (Q : Quadrature d m) (w : Word d t) (hw : ∀ L, 0 < M.wL L)
    {b : ℂ} (hb : ‖b‖ ^ 2 ≤ 2 * total M) {lin χ E : ℝ} (hm : Dominated M lin χ E) :
    (compress M b).P4Hyps Q w lin χ E := by
  refine ⟨compress_count M hw b, fun L j hj => (notMem_empty j hj).elim,
    fun _ _ _ => by simp [compress], ?_⟩
  intro L
  change ↥(active M) at L
  refine le_trans ?_ (hm L.val)
  change total M / (2 * budget M L.val) *
    ‖((budget M L.val / total M : ℝ) : ℂ) * b‖ ^ 2 ≤ _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  have hL := active_pos M L
  have hT := total_pos M hw L
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (sq_nonneg _))
    (by positivity)) (le_of_eq ?_)
  field_simp

end Compression


section Trials
open SC.Phi

/-- Independently refresh the Z12 coordinate, leaving the continuous part and
all the tuned status coordinates fixed (SCPhi2Hid.lean:170). -/
def refresh (K : PhiConst2) (X : Hid2.HidIdx V d) (η : Hid2.Hid K X)
    (ω : Hid2.Z12Om K X) : Hid2.Hid K X :=
  (η.1,η.2.1,η.2.2.1,ω,η.2.2.2.2)

def trialsAvg (K : PhiConst2) (X : Hid2.HidIdx V d) (F : Hid2.Hid K X → ℂ)
    (η : Hid2.Hid K X) : ℂ :=
  ∑ ω, (Hid2.z12Law K X ω : ℂ) * F (refresh K X η ω)

omit [Fintype V] [DecidableEq V] in
lemma trials_bm (K : PhiConst2) (X : Hid2.HidIdx V d) {F : Hid2.Hid K X → ℂ}
    (hf : P8.BM F) : P8.BM (trialsAvg K X F) := by
  refine P8.BM.sum univ fun ω _ => (P8.BM.const _).mul (hf.comp ?_)
  unfold refresh
  fun_prop

/-- The discrete decomposition of d6phi2N_phi2_z12_integrated.lean:85
applies to any bounded measurable signed sum. Zero spin and zero trial
weights require no integrability on the corresponding conditional measures. -/
lemma trials_integral (hd : 2 ≤ d) (K : PhiConst2) (hK : K.Ok) (P : DirectedProblem V d)
    (X : Hid2.HidIdx V d) (hℓ : ∀ a, 1 ≤ Hid2.ℓA X a) {F : Hid2.Hid K X → ℂ}
    (hf : P8.BM F) :
    ∫ η, trialsAvg K X F η ∂Hid2.muPhi2 K P X = ∫ η, F η ∂Hid2.muPhi2 K P X := by
  have := muPhi2_isProb K hK P hd X hℓ
  obtain ⟨hω,h1,_⟩ := SC.Z12.z12_law hK.2.2.2.2.1 hK.2.2.2.2.2.1 (Hid2.JA X) (Hid2.ℓA X) hℓ
  have hw : ∀ ω, 0 ≤ Hid2.z12Law K X ω := hω
  have hsum : ∑ ω, Hid2.z12Law K X ω = 1 := h1
  rw [N2.integral_decomp (trials_bm K X hf).integrable,N2.integral_decomp hf.integrable]
  refine sum_congr rfl fun σ _ => sum_congr rfl fun σ' _ => sum_congr rfl fun s _ => ?_
  simp only [N2.cw_eq σ _ (hw _),Complex.ofReal_mul,mul_assoc,← mul_sum]
  by_cases hs : ENNReal.ofReal (Hid2.spinLaw P σ) = 0
  · simp [hs]
  have hi (ω : Hid2.Z12Om K X) : Integrable (fun c =>
      (Hid2.z12Law K X ω : ℂ) * F (N2.mkH K X σ σ' s ω c)) (N2.nuD K P X σ σ' s) := by
    by_cases h : Hid2.z12Law K X ω = 0
    · simp [h]
    have hn : ENNReal.ofReal (N2.wt K P X σ ω) ≠ 0 := by
      unfold N2.wt
      rw [mul_comm, ENNReal.ofReal_mul (hw ω)]
      exact mul_ne_zero (by simpa using lt_of_le_of_ne (hw ω) (Ne.symm h)) hs
    exact (N2.integrable_comp_of hf.integrable σ σ' s ω hn).const_mul _
  have he (ω : Hid2.Z12Om K X) :
      (∫ c, trialsAvg K X F (N2.mkH K X σ σ' s ω c) ∂N2.nuD K P X σ σ' s) =
      ∑ r, (Hid2.z12Law K X r : ℂ) * ∫ c, F (N2.mkH K X σ σ' s r c) ∂N2.nuD K P X σ σ' s := by
    change (∫ c, ∑ r, (Hid2.z12Law K X r : ℂ) * F (N2.mkH K X σ σ' s r c)
      ∂N2.nuD K P X σ σ' s) = _
    rw [integral_finsetSum _ (fun r _ => hi r)]
    exact sum_congr rfl fun r _ => integral_const_mul _ _
  simp_rw [he]
  rw [← sum_mul,← Complex.ofReal_sum,hsum,Complex.ofReal_one,one_mul]

end Trials

section Hidden
open SC.Phi D7
variable (L : Plan d) (p : Par) (x : Instc d)
local notation "K₀" => D6.Grid L p x
local notation "X₀" => Hid3.HidIdx3.toV2 (D6.hidden x L p)

abbrev Private := Fourier L p x × Signs L p x × Phases L p x × Collisions L p x
def privateLaw : Measure (Private L p x) :=
  (fourierLaw L p x).prod ((signLaw L p x).prod ((phaseLaw L p x).prod (collisionLaw L p x)))

instance private_prob : IsProbabilityMeasure (privateLaw L p x) := by
  have := N2.unitLaw_prob
  have := uniform_prob (by decide : 0 < 2)
  have := uniform_prob (show 0 < order L p x from Nat.succ_pos _)
  have hw := RD4L.w_law (occurrences L p x)
  have := discrete_prob _ hw.1 hw.2.1
  unfold privateLaw fourierLaw signLaw phaseLaw collisionLaw
  infer_instance

lemma cover_prob (hk : (K₀).Ok) : IsProbabilityMeasure (coverLaw L p x) := by
  have := coverPoint_prob _ hk
  unfold coverLaw
  infer_instance

def coverWt (a : Cover L p x) : ℝ := (coverLaw L p x).real {a}

lemma cover_sum (hk : (K₀).Ok) : ∑ a, coverWt L p x a = 1 := by
  have := cover_prob L p x hk
  unfold coverWt
  rw [sum_measureReal_singleton,coe_univ,probReal_univ]

def privAvg (F : Ω L p x → ℂ) (a : Cover L p x) (η : D6.Sample L p x) : ℂ :=
  ∫ b, F (η,a,b) ∂privateLaw L p x

lemma priv_bm {F : Ω L p x → ℂ} (hf : P8.BM F) (a : Cover L p x) :
    P8.BM (privAvg L p x F a) := by
  have hm : Measurable (fun e : D6.Sample L p x × Private L p x => F (e.1,a,e.2)) :=
    hf.1.comp (by fun_prop)
  obtain ⟨M,hM,hfM⟩ := hf.2
  refine ⟨(hm.stronglyMeasurable.integral_prod_right' (ν := privateLaw L p x)).measurable,
    M,hM,fun η => ?_⟩
  exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun b => hfM (η,a,b))
    |>.trans (by simp)

def direct (F : Ω L p x → ℂ) (η : D6.Sample L p x) (a : Cover L p x) : ℂ :=
  trialsAvg K₀ X₀ (privAvg L p x F a) η

lemma direct_bm {F : Ω L p x → ℂ} (hf : P8.BM F) (a : Cover L p x) :
    P8.BM (fun η => direct L p x F η a) :=
  trials_bm _ _ (priv_bm L p x hf a)

/-- Keep the cover sample outside the private average. All these laws are
the ones installed in D7, under the tuned-grid hypothesis. -/
lemma direct_integral (hd : 2 ≤ d) (hk : (K₀).Ok) {F : Ω L p x → ℂ} (hf : P8.BM F) :
    (∫ η, F η ∂μ L p x) = ∫ η, ∑ a, (coverWt L p x a : ℂ) *
      direct L p x F η a ∂sampleLaw L p x := by
  have := sampleLaw_prob L p x hd hk
  have := cover_prob L p x hk
  have := extraLaw_prob L p x hk
  have hi (η : D6.Sample L p x) :
      (∫ y, F (η,y) ∂extraLaw L p x) =
        ∑ a, (coverWt L p x a : ℂ) * privAvg L p x F a η := by
    change (∫ y, F (η,y) ∂(coverLaw L p x).prod (privateLaw L p x)) = _
    rw [integral_prod (fun y => F (η,y)) (hf.comp (measurable_const.prodMk measurable_id)).integrable,
      integral_fintype Integrable.of_finite]
    exact sum_congr rfl fun _ _ => Complex.real_smul
  rw [D7.μ_eq L p x hd hk, integral_prod F hf.integrable]
  simp_rw [hi]
  rw [integral_finsetSum _ (fun a _ => (priv_bm L p x hf a).integrable.const_mul _),
    integral_finsetSum _ (fun a _ => (direct_bm L p x hf a).integrable.const_mul _)]
  refine sum_congr rfl fun a _ => ?_
  rw [integral_const_mul,integral_const_mul]
  exact congrArg (_ * ·)
    (trials_integral hd K₀ hk (D7.PS x) X₀ (fun _ => le_max_left 1 _) (priv_bm L p x hf a)).symm

end Hidden


section Installed
open SC.Phi SCProb
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "K₀" => (D6.Grid L₀ p x)
local notation "X₀" => (D6.hidden x L₀ p)
local notation "H₀" => (D6.Sample L₀ p x)
local notation "A₀" => (D7.Cover L₀ p x)
local notation "E₀" => SC.KID.extFull x.P x.Dr p.rb p.bexp x.n x.T x.t
local notation "μ₀" => (D7.sampleLaw L₀ p x)
local notation "a₀" => (coverWt L₀ p x)

lemma grid_ok : (K₀).Ok := (P6.grid hd Q ε h p x).2.1

lemma shadow_bm (w : Word d x.t) (ρ : Fin x.t → Fin m) (u : U3) (z v : ℂ) :
    P8.BM (fun η => shadow Q L₀ p x w ρ η u z v) := by
  suffices hs : P8.Sep 0 (fun η v => shadow Q L₀ p x w ρ η u z v) from hs.eval v
  unfold shadow
  refine P8.Sep.listSum _ fun c => P8.Sep.listProd _ fun I => ?_
  exact (P8.Sep.const _).mul (P8.zero_sep hd Q ε h p x w ρ I)

def avg (u : U3) (z v : ℂ) : Val d m x.t :=
  fun w ρ => ∫ η, shadow Q L₀ p x w ρ η u z v ∂μ L₀ p x

def jointValue (η : H₀) (a : A₀) (u : U3) (z v : ℂ) (e : Draw d m x.t) : ℂ :=
  direct L₀ p x (fun y => shadow Q L₀ p x (fun j => (e j).1) (fun j => (e j).2) y u z v) η a

def projected (w : Word d x.t) (η : H₀) (a : A₀) (u : U3) (z v : ℂ) : ℂ :=
  project (prob x.P Q w) (readPair (avg hd Q ε h p x u z v)) (jointValue hd Q ε h p x η a u z v)

lemma joint_bm (a : A₀) (u : U3) (z v : ℂ) (e : Draw d m x.t) :
    P8.BM (fun η => jointValue hd Q ε h p x η a u z v e) :=
  direct_bm L₀ p x (shadow_bm hd Q ε h p x _ _ u z v) a

lemma projected_bm (w : Word d x.t) (a : A₀) (u : U3) (z v : ℂ) :
    P8.BM (fun η => projected hd Q ε h p x w η a u z v) :=
  project_bm _ _ (g := fun η => jointValue hd Q ε h p x η a u z v)
    (joint_bm hd Q ε h p x a u z v)

lemma projected_integral (w : Word d x.t) (u : U3) (z v : ℂ) :
    (∫ η, ∑ a, (a₀ a : ℂ) * projected hd Q ε h p x w η a u z v ∂μ₀) =
      (rms (prob x.P Q w) (readPair (avg hd Q ε h p x u z v)) : ℂ) := by
  have := D7.sampleLaw_prob L₀ p x hd (grid_ok hd Q ε h p x)
  refine project_integral (prob_nonneg x.P Q w) a₀
    (fun η a => jointValue hd Q ε h p x η a u z v)
    (fun a => joint_bm hd Q ε h p x a u z v) _ fun e _ => ?_
  exact direct_integral L₀ p x hd (grid_ok hd Q ε h p x)
    (shadow_bm hd Q ε h p x (fun j => (e j).1) (fun j => (e j).2) u z v)

/-- A comparison function independent of the fixed posterior draw. -/
def comparison (w : Word d x.t) (_ρ : Fin x.t → Fin m) (u : U3) (z v : ℂ) : ℂ :=
  (E₀ w : ℂ) * (rms (prob x.P Q w) (readPair (avg hd Q ε h p x u z v)) : ℂ)

theorem kbd_of_comparison (hx : OK (L₀).K ε p x)
    (hc : KBDBody hd x.P Q (comparison hd Q ε h p x)
      (L₀).K.ρu (L₀).K.ν (L₀).K.rv (L₀).K.CB x.n x.T) :
    KBDBody hd x.P Q (make hd Q ε h p x).kit.model.base.phiAt
      (L₀).K.ρu (L₀).K.ν (L₀).K.rv (L₀).K.CB x.n x.T := by
  intro u hu z hz v hv
  refine le_trans (posterior_to_joint hd x.P Q x.Dr p.rb p.bexp x.n x.T
    (fun w ρ => (make hd Q ε h p x).kit.model.base.phiAt w ρ u z v)
    (avg hd Q ε h p x u z v) ?_) ?_
  · exact fun w hw ρ =>
      (analytic_proof hd Q ε h p x hx w hw ρ u z v ((P8.dom_tube hd Q ε h).2 hv)).2
  refine le_trans (le_of_eq (sum_congr rfl fun w _ => ?_)) (hc u hu z hz v hv)
  unfold comparison pathWt
  rw [← sum_mul,← Complex.ofReal_sum,postW_sum Q hd,Complex.ofReal_one,one_mul,
    norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    mul_pow,sq_abs,sq_abs,mul_assoc]

end Installed


section Carrier
open SC.Phi SCProb
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "K₀" => (D6.Grid L₀ p x)
local notation "X₀" => (D6.hidden x L₀ p)
local notation "H₀" => (D6.Sample L₀ p x)
local notation "A₀" => (D7.Cover L₀ p x)
local notation "μ₀" => (D7.sampleLaw L₀ p x)
local notation "a₀" => (coverWt L₀ p x)
local notation "U₀" => (D0.u7 hd ε h)
local notation "C₀" => (D0.obstacle hd ε)
local notation "E₀" => (scoreB26 K₀ x.P X₀)

/-- Parameters of the hidden score and the predictable linear term, with the
same B26 constants as the existential used by D0. -/
structure Data where
  eu : Word d x.t → Finset x.V × Finset x.V → SCB26.PhiEnv K₀ (X₀).toV2 → A₀ → ℝ
  lp : H₀ → A₀ → U3 → ℂ → ℂ → List (Letter d) → Fin d → ℂ
  nonneg : ∀ w s τ a, 0 ≤ eu w s τ a
  moment : ∀ w, (x.P.bareRun w).isSome → ∀ τ a,
    ∑ s, SCB26.jointLaw2 K₀ (D7.PS x) (X₀).toV2 τ s * Real.exp ((U₀).choose * eu w s τ a) ≤
      Real.exp ((U₀).choose_spec.choose *
        (Probe2A5.zWord x.P (D0.path hd ε) w + Probe2A5.biasBare x.P w))
  meas : ∀ w a, Measurable (fun η : H₀ => eu w (SCB26.spinPair K₀ (X₀).toV2 η)
    (SCB26.phiEnv K₀ (X₀).toV2 η) a)
  exp_int : ∀ u z v (r : ℝ), Integrable (fun η => ∑ a, a₀ a *
    bareE x.P Q x.n x.T x.t (fun w _ =>
      Real.exp (2 * pathSum (ReL rawSlot (fun _ => True) (lp η a u z v)) (wordToList w) +
        2 * r * E₀ eu C₀ w η a))) μ₀


/-- Install the root U7 moment at the exact D0 rate. The predictor
may read the word prefix but has no access to the next raw letter. -/
def scoreData (src : Score.Source hd Q ε h p x) (hr : Score.Rows hd Q ε h p x src)
    (pred : Score.View hd Q ε h p x → A₀ → U3 → ℂ → ℂ → List (Letter d) → Fin d → ℂ) :
    Data hd Q ε h p x where
  eu := Score.eu hd Q ε h p x src
  lp := fun η => pred (Score.view hd Q ε h p x η)
  nonneg := Score.eu_nonneg hd Q ε h p x src
  moment := Score.moment hd Q ε h p x src hr
  meas := fun w a => (measurable_of_finite (Score.value hd Q ε h p x src w a)).comp
    (Score.view_meas hd Q ε h p x)
  exp_int := fun u z v r =>
    Score.view_integrable hd Q ε h p x (fun q => ∑ a, a₀ a *
      bareE x.P Q x.n x.T x.t (fun w _ => Real.exp
        (2 * pathSum (ReL rawSlot (fun _ => True) (pred q a u z v)) (wordToList w) +
        2 * r * (Score.value hd Q ε h p x src w a q +
          C₀ * (1 + SCB26.rObs x.P x.t w)))))

variable (D : Data hd Q ε h p x)

lemma obstacle_ge : 1 ≤ D0.obstacle hd ε := by unfold D0.obstacle; exact le_add_of_nonneg_left (by positivity)

def carrier : PhiB25Data x.P Q x.Dr p.rb p.bexp x.n x.t x.T where
  Hid0 := H₀
  μ0 := μ₀
  probH0 := D7.sampleLaw_prob L₀ p x hd (grid_ok hd Q ε h p x)
  A20 := A₀
  a20Law := a₀
  a20_nonneg := fun _ => measureReal_nonneg
  a20_sum := cover_sum L₀ p x (grid_ok hd Q ε h p x)
  Phi := comparison hd Q ε h p x
  Zdirect := fun w _ => projected hd Q ε h p x w
  phi_eq := by
    intro w ρ u z v
    unfold comparison SC.KID.extFull
    rw [projected_integral]
  Zdirect_int := by
    have := D7.sampleLaw_prob L₀ p x hd (grid_ok hd Q ε h p x)
    intro w _ u z v
    have hb (a : A₀) := projected_bm hd Q ε h p x w a u z v
    exact ⟨integrable_finsetSum _ fun a _ => (hb a).integrable.const_mul _,
      integrable_finsetSum _ fun a _ => (bm_norm_sq (hb a)).const_mul _⟩
  score := E₀ D.eu C₀
  score_ge_one := scoreB26_ge_one _ _ _ _ D.nonneg (obstacle_ge hd ε)
  lpred := D.lp
  b29_int := D.exp_int

end Carrier


section Estimates
open SC.Phi SCProb

/-- The source data of SCB25KDefs.lean:353, extended by a joint factor
at each marked departure. -/
structure Point (d m t : ℕ) where
  pd : KBDPt d m t
  gn : UnivGen d
  f : (D : pd.Dec) → (pd.MD D).Lst → Fin t → Pair d m → ℂ

def Point.joint (pt : Point d m t) (D : pt.pd.Dec) : Joint d m t :=
  ⟨pt.pd.MD D,pt.f D⟩

def Point.charge (pt : Point d m t) (τ : KBDTol) (D : pt.pd.Dec) (L : (pt.pd.MD D).Lst) :=
  Real.sqrt ((pt.pd.MD D).wL L) * ∑ s, ‖pt.pd.Wsel D L s‖ *
    Real.exp (τ.χ * ((pt.pd.copy D L s).nReq : ℝ) + τ.η * ((pt.pd.copy D L s).enlSum : ℝ))

def linear (lp : List (Letter d) → Fin d → ℂ) (w : Word d t) :=
  pathSum (ReL rawSlot (fun _ => True) lp) (wordToList w)

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "τ₀" => (D0.tolerance hd ε h)
local notation "g₀" => D0.layout hd ε
local notation "B₀" => D0.base0 hd ε h
local notation "C₀" => D0.obstacle hd ε
local notation "src₀" => (D0.source hd ε h τ₀)
local notation "act₀" => (D0.activity hd ε h)

/-- Source inequalities for W9, the marked lists and the two copies
at the chosen reference activity. -/
structure PointBounds (P : DirectedProblem V d) (K : PhiConst2) (w : Word d t)
    (lp : List (Letter d) → Fin d → ℂ) (E : ℝ) (pt : Point d m t) : Prop where
  w9 : ∀ D, 0 ≤ pt.pd.wtD D ∧ pt.pd.wtD D ≤
    B₀ ^ (1 + pt.pd.kD D) * (act₀).choose ^ pt.pd.kD D
  span : ∀ D, pt.pd.rD D ≤ D0.padding hd ε * (1 + pt.pd.kD D)
  code : ∀ D, pt.pd.wcode D ∈ SC.Words.witnessLists (g₀).g (permBare P w) (pt.pd.rD D)
  inj : ∀ D D', pt.pd.kD D = pt.pd.kD D' → pt.pd.rD D = pt.pd.rD D' →
    pt.pd.wcode D = pt.pd.wcode D' → D = D'
  marked : ∀ D, ConcreteB.M4Env (pt.pd.MD D) src₀
  coeff : ∀ D L, (pt.pd.MD D).cL L = ∑ s, pt.pd.Wsel D L s *
    (pt.pd.copy D L s).M.Zopt (τ₀).α (pt.pd.copy D L s).Del
  copies : ∀ D L s,
    ConcreteB.copyHypsSrc (pt.pd.copy D L s) (g₀).g (g₀).Caux (cPiB25 d) C₀
      (τ₀).η (τ₀).α (τ₀).ξL E src₀ (act₀).choose ∧
    (pt.pd.copy D L s).PredXLink K pt.gn t (permBare P w) ∧
    (pt.pd.copy D L s).linSum.re ≤ linear lp w
  absorb : ∀ D L,
    pt.charge τ₀ D L ≤ Xf (pt.pd.MD D).reqSys.tieData (compCcp (pt.pd.MD D).reqSys)
      (pt.pd.MD D).reqSys.N.isP ((pt.pd.MD D).listToP L) ∧
    pt.charge τ₀ D L ≤ Xt (pt.pd.MD D).reqSys.tieData (compCcp (pt.pd.MD D).reqSys)
      (pt.pd.MD D).reqSys.N.isP ((pt.pd.MD D).listToP L)
  tie : ∀ D, (pt.pd.ties D).Ok (τ₀).q (D0.tieCount hd ε) (D0.small hd ε)
    (D0.small hd ε / 2) ((τ₀).χ' / 2) E (ConcreteCA1.L.CextT d) ((permBare P w).card : ℝ)
  loads : ConcreteB.b28OkSrc pt.pd.b28 w lp src₀ (act₀).choose E

/-- Sufficient pointwise estimates before contracting the joint factors.
The decomposition is needed only on the support of the conditional law.
Here the left hand side is the private average of the whole signed sum. -/
structure Estimates (P : DirectedProblem V d) (K : PhiConst2) (w : Word d t)
    (F : Draw d m t → ℂ) (lp : List (Letter d) → Fin d → ℂ) (E : ℝ)
    (pt : Point d m t) : Prop extends PointBounds hd ε h P K w lp E pt where
  dec : ∀ e, prob P Q w e ≠ 0 →
    F e = ∑ D, (pt.pd.wtD D : ℂ) * (pt.joint D).sum e
  center : ∀ D L, ∀ j ∈ (pt.pd.MD D).T L, ∑ e, (law P Q w j e : ℂ) * pt.f D L j e = 0
  modulus : ∀ D L j e, ‖pt.f D L j e‖ ≤ 1

variable {hd Q ε h}
variable {P : DirectedProblem V d} {K : PhiConst2} {w : Word d t}
    {F : Draw d m t → ℂ} {lp : List (Letter d) → Fin d → ℂ} {E : ℝ}
    {pt : Point d m t} (he : Estimates hd Q ε h P K w F lp E pt)

include he in
lemma Estimates.weight (D : pt.pd.Dec) : 0 ≤ pt.pd.wtD D ∧ pt.pd.wtD D ≤
    B₀ ^ (1 + pt.pd.kD D) * (τ₀).ρ ^ pt.pd.kD D := by
  have ha := (act₀).choose_spec
  exact ⟨(he.w9 D).1,(he.w9 D).2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ha.1.le ha.2.2.1 _) (pow_nonneg (zero_le_one.trans (D0.base0_ge hd ε h)) _))⟩

include he in
lemma Estimates.count (D : pt.pd.Dec) : M4CountIface (pt.pd.MD D).T (pt.pd.MD D).wL :=
  ConcreteB.m4_of_env_proof SCTies.m4_count src₀
    (D0.source_ok hd ε h _ (D0.tolerance_pos hd ε h)) _ (he.marked D)

include he in
lemma Estimates.load : pt.pd.b28.Ok w lp (τ₀).ξ E :=
  ConcreteB.b28_ok_of_src_proof src₀ τ₀ (act₀).choose_spec _ _ _ _ he.loads

include he in
lemma Estimates.valid (hb : (P.bareRun w).isSome) (hg : 1 ≤ K.g) (D : pt.pd.Dec) :
    (pt.joint D).Valid (law P Q w) (linear lp w) (τ₀).χ E := by
  have hp := D0.tolerance_pos hd ε h
  have hb30 := (D0.b30 hd ε h).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2
  have hpX := predXMain_of_target (by omega : 1 ≤ d) P w hb K hg pt.gn
  refine ⟨he.count D,he.center D,he.modulus D,fun L => ?_⟩
  change (pt.pd.MD D).Lst at L
  let _ : Fintype (pt.pd.Sel D L) := pt.pd.fSel D L
  exact p4_percopy K pt.gn (permBare P w) hp.1.le hp.2.2.2.2.2.1.le hb30 hpX
    (pt.pd.MD D) L (pt.pd.Wsel D L) (pt.pd.copy D L) (linear lp w) E (he.coeff D L)
    (fun s => ⟨ConcreteB.copy_hyps_of_src_proof src₀ τ₀ (act₀).choose_spec _ _ _ _ _ _
      (he.copies D L s).1, (he.copies D L s).2⟩) ((he.count D).1 L).le (he.absorb D L).1 (he.absorb D L).2

include he in
lemma Estimates.project_sum (f : Draw d m t → ℂ) :
    project (prob P Q w) f F =
      ∑ D, (pt.pd.wtD D : ℂ) * project (prob P Q w) f (pt.joint D).sum := by
  rw [← P16.project_sum (prob P Q w) f pt.pd.wtD (fun D => (pt.joint D).sum)]
  unfold project
  refine sum_congr rfl fun e _ => ?_
  by_cases hn : prob P Q w e = 0
  · simp [hn]
  rw [he.dec e hn]

include he in
lemma Estimates.ties (hE : 1 ≤ E) (hπ : ((permBare P w).card : ℝ) ≤ cPiB25 d * E)
    (D : pt.pd.Dec) :
    ∃ b, TiesPerTypeIface (pt.pd.MD D).reqSys ((τ₀).χ' / 2) E b ∧ b ≤ (τ₀).χ' / 8 * E := by
  have ht := (D0.ties hd ε h).choose_spec
  exact ht.2 _ ht.1.le le_rfl _ (pt.pd.ties D) E _ hE (Nat.cast_nonneg _) hπ (he.tie D)

end Estimates


section Permanent
variable (P : DirectedProblem V d) (Q : Quadrature d m) (w : Word d t)

/-- A fixed priority at each permanent departure. Its raw letter was
already fixed by orderLaw. No use of posterior centering is needed. -/
def pin (θ : Fin t → Fin m) (e : Draw d m t) : Draw d m t :=
  fun j => if (Fin.rev j).val ∈ permBare P w then ((e j).1, θ j) else e j

def exchange (z : (Fin t → Fin m) × Draw d m t) : (Fin t → Fin m) × Draw d m t :=
  (fun j => if (Fin.rev j).val ∈ permBare P w then (z.2 j).2 else z.1 j, pin P w z.1 z.2)

lemma exchange_twice : Function.Involutive (exchange (m := m) P w) := by
  rintro ⟨θ,e⟩
  apply Prod.ext <;> funext j <;> simp only [exchange,pin] <;> split <;> rfl

lemma exchange_law (θ : Fin t → Fin m) (e : Draw d m t) :
    postW Q w (exchange P w (θ,e)).1 * prob P Q w (exchange P w (θ,e)).2 =
    postW Q w θ * prob P Q w e := by
  unfold postW prob
  rw [← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  simp only [exchange,pin,law,orderLaw]
  by_cases hj : (Fin.rev j).val ∈ permBare P w
  · by_cases he : (e j).1 = w j
    · simp only [hj,he,↓reduceIte,one_mul]
      ring
    · simp only [hj,he,↓reduceIte,zero_mul,mul_zero]
  · simp only [hj,↓reduceIte]

lemma avg_pin_sq (hd : 2 ≤ d) (F : Draw d m t → ℂ) :
    (∑ θ, postW Q w θ * rms (prob P Q w) (F ∘ pin P w θ) ^ 2) =
    rms (prob P Q w) F ^ 2 := by
  calc
    _ = ∑ θ, postW Q w θ * rms (prob P Q w) F ^ 2 := by
      simp_rw [rms_sq (prob_nonneg P Q w),Finset.mul_sum,← mul_assoc]
      rw [← Fintype.sum_prod_type',← Fintype.sum_prod_type']
      refine Fintype.sum_equiv (exchange_twice P w).toPerm _ _ ?_
      rintro ⟨θ,e⟩
      exact congrArg (· * ‖F (pin P w θ e)‖ ^ 2) (exchange_law P Q w θ e).symm
    _ = _ := by rw [← sum_mul,postW_sum Q hd,one_mul]

lemma pin_max (hd : 2 ≤ d) (F : Draw d m t → ℂ) :
    ∃ θ, rms (prob P Q w) F ≤ rms (prob P Q w) (F ∘ pin P w θ) := by
  have ht : (univ : Finset (Fin t → Fin m)).Nonempty := by
    by_contra h
    have he := postW_sum Q hd w
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at he
    exact zero_ne_one he
  obtain ⟨θ,_,hm⟩ := exists_max_image _ (fun θ => rms (prob P Q w) (F ∘ pin P w θ) ^ 2) ht
  refine ⟨θ, le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)⟩
  rw [← avg_pin_sq P Q w hd F]
  refine le_trans (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hm i hi)
    (postW_nonneg Q w i)) ?_
  rw [← sum_mul, postW_sum Q hd, one_mul]

/-- Transfer a scalar dominated by a joint RMS to the sum of the fixed
decorations. The zero norm case gives zero coefficients without division
assumptions. -/
lemma split_scalar {ι A : Type} [Fintype ι] [Fintype A] {π : ι → ℝ}
    (hπ : ∀ i, 0 ≤ π i) (a : A → ℝ) (F : ι → ℂ) (Z : A → ι → ℂ)
    (hF : ∀ i, π i ≠ 0 → F i = ∑ j, (a j : ℂ) * Z j i) (b : ℂ) (hb : ‖b‖ ≤ rms π F) :
    ∃ c : A → ℂ, b = ∑ j, (a j : ℂ) * c j ∧ ∀ j, ‖c j‖ ≤ ‖project π F (Z j)‖ := by
  have he : (∑ j, (a j : ℂ) * project π F (Z j)) = (rms π F : ℂ) := by
    rw [← project_sum,← project_self hπ F]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : π i = 0
    · simp [hi]
    dsimp only
    rw [← hF i hi]
  let r := b / (rms π F : ℂ)
  have hr : ‖r‖ ≤ 1 := by
    unfold r
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ rms π F from Real.sqrt_nonneg _)]
    exact div_le_one_of_le₀ hb (Real.sqrt_nonneg _)
  refine ⟨fun j => r * project π F (Z j), ?_, fun j => ?_⟩
  · simp_rw [mul_left_comm _ r,← mul_sum]
    rw [he]
    by_cases h : rms π F = 0
    · rw [h] at hb
      simp [norm_le_zero_iff.mp hb,h]
    exact (div_mul_cancel₀ b (Complex.ofReal_ne_zero.mpr h)).symm
  · rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hr

end Permanent

section Assembly
open SC.Phi SCProb
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "K₀" => (D6.Grid L₀ p x)
local notation "X₀" => (D6.hidden x L₀ p)
local notation "H₀" => (D6.Sample L₀ p x)
local notation "A₀" => (D7.Cover L₀ p x)
local notation "a₀" => (coverWt L₀ p x)
local notation "τ₀" => (D0.tolerance hd ε h)
local notation "g₀" => (D0.layout hd ε)
local notation "B₀" => (D0.base0 hd ε h)
local notation "C₀" => (D0.obstacle hd ε)
variable (D : Data hd Q ε h p x)
local notation "Φ₀" => (carrier hd Q ε h p x D)
local notation "E₀" => (scoreB26 K₀ x.P X₀ D.eu C₀)

def HasEstimates (u : U3) (z v : ℂ) : Prop :=
  ∀ (w : Word d x.t) (η : H₀) (a : A₀),
    (x.P.bareRun w).isSome → maskBare x.P x.n x.T w ≠ 0 →
    ∀ θ, ∃ pt, Estimates hd Q ε h x.P K₀ w (jointValue hd Q ε h p x η a u z v ∘ pin x.P w θ)
      (D.lp η a u z v) (E₀ w η a) pt

/-- Pass the pointwise estimates at D0's tolerances to SCB25. The M4
comparison changes only the priority functions and coefficients.
In particular the W9 witnesses, tie system and linear term are preserved. -/
lemma point_hyps (u : U3) (z v : ℂ) (hs : HasEstimates hd Q ε h p x D u z v) :
    B25PointHyps x.P Q x.Dr p.rb p.bexp x.n x.t x.T Φ₀ u z v (g₀).g
      (D0.padding hd ε) (cPiB25 d) B₀ (τ₀).ρ (τ₀).χ (τ₀).χ' (τ₀).ξ := by
  have chooseAt (w : Word d x.t) (η : H₀) (a : A₀) :=
    pin_max x.P Q w hd (jointValue hd Q ε h p x η a u z v)
  constructor
  · intro η a w hb hm
    obtain ⟨θ,_⟩ := chooseAt w η a
    obtain ⟨pt,he⟩ := hs w η a hb hm θ
    exact b28_inst pt.pd.b28 w _ he.load
  intro w η a hb hm
  obtain ⟨θ,hθ⟩ := chooseAt w η a
  obtain ⟨pt,he⟩ := hs w η a hb hm θ
  have hE := scoreB26_ge_one K₀ x.P X₀ D.eu D.nonneg (obstacle_ge hd ε) w η a
  have hπ : ((permBare x.P w).card : ℝ) ≤ cPiB25 d * E₀ w η a :=
    (target_pi_count_rObs (by omega : 1 ≤ d) x.P w hb).2.2 _
      (scoreB26_ge _ _ _ _ D.nonneg (obstacle_ge hd ε) w η a)
  have hg : 1 ≤ (K₀).g := (by decide : 1 ≤ 6).trans (le_max_left _ _)
  have hv := he.valid hb hg
  let f := readPair (avg hd Q ε h p x u z v)
  let G := jointValue hd Q ε h p x η a u z v ∘ pin x.P w θ
  obtain ⟨b,hb',hbb⟩ := split_scalar (prob_nonneg x.P Q w) pt.pd.wtD G
    (fun i => (pt.joint i).sum) he.dec (projected hd Q ε h p x w η a u z v)
    ((norm_project_le (prob_nonneg x.P Q w) f _).trans hθ)
  let MD (i : pt.pd.Dec) := compress (pt.pd.MD i) (b i)
  have hc (i : pt.pd.Dec) : ‖b i‖ ^ 2 ≤ 2 * total (pt.pd.MD i) :=
    (pow_le_pow_left₀ (norm_nonneg _) (hbb i) 2).trans ((pt.joint i).bound hd x.P Q w G (hv i))
  choose b60 hb60 using he.ties hE hπ
  refine ⟨E₀ w η a,pt.pd.Dec,inferInstance,MD,pt.pd.wtD,pt.pd.kD,pt.pd.rD,b60,
    zero_le_one.trans hE,le_rfl,hπ,fun i => (he.weight i).1,?_,fun i => (he.tie i).2.1,
    ?_,hb60,he.span,?_⟩
  · intro ρ
    refine hb'.trans (sum_congr rfl fun i _ => ?_)
    exact congrArg (_ * ·) (compress_sum (pt.pd.MD i) (he.count i).1 (hc i) ρ).symm
  · exact fun i => compress_p4 (pt.pd.MD i) Q w (he.count i).1 (hc i) (hv i).2.2.2
  · exact w9_inst (fun {_} => SC.Words.w9_witness)
      (zero_le_one.trans (D0.base0_ge hd ε h)) (D0.tolerance_pos hd ε h).2.2.2.2.1.le
      _ _ _ _ _ _ _ (fun i => (he.weight i).2) he.span he.code he.inj

/-- Reduction of the installed field to the signed placement and score
estimates, with no adjustment to the D0 ball or its consumer constant. -/
theorem kbd_of_estimates (hx : OK (L₀).K ε p x)
    (hs : ∀ u : U3, (∀ i, ‖u i‖ ≤ (L₀).K.ρu) → ∀ z : ℂ, ‖z‖ ≤ Real.exp (L₀).K.ν →
      ∀ v ∈ InterpLog.tube (L₀).K.rv, HasEstimates hd Q ε h p x D u z v) :
    KBDBody hd x.P Q (make hd Q ε h p x).kit.model.base.phiAt
      (L₀).K.ρu (L₀).K.ν (L₀).K.rv (L₀).K.CB x.n x.T := by
  apply kbd_of_comparison hd Q ε h p x hx
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hn,hD,hT,_⟩ := hx
  have hK := (D0.kbdSpec hd ε h).2.2.2.2.2.2.2.2 x.P Q
  refine hK x.Dr (x.P.sdl_sandwich_bounds hD) p.rb p.bexp x.n x.t x.T hT
    (comparison hd Q ε h p x) (L₀).K.ρu (L₀).K.ν (L₀).K.rv (L₀).K.CB le_rfl ⟨Φ₀,rfl,?_,fun u hu z hz v hv =>
      point_hyps hd Q ε h p x D u z v (hs u hu z hz v hv)⟩
  -- Revision 6: the B26 interface ties the hidden law and the walk to one problem; it is read
  -- at `D7.PS x`, whose walk, `bareE` and `rObs` are those of `x.P` (CA1V2_D7_PSWalk).
  have h26 := (D0.b26 hd ε h).choose_spec.choose_spec.choose_spec.2.2.2.2 (D7.PS x) Q
  have hk := grid_ok hd Q ε h p x
  have hB := h26 x.n x.T x.t hn K₀ hk (X₀).toV2 (fun _ => le_max_left 1 _)
    a₀ (fun _ => measureReal_nonneg) (cover_sum L₀ p x hk).le D.eu
    (fun w _ => D.nonneg w)
    (fun w hw τ a => by
      rw [D7.bareRun_PS] at hw
      rw [D7.zWord_PS, D7.biasBare_PS]
      exact D.moment w hw τ a) D.meas
  unfold SCB26.B26IntIface at hB ⊢
  simp only [D7.bareE_PS, D7.rObs_PS] at hB
  exact hB

end Assembly


section Factors
open SC.Phi SC.Words

variable (P : DirectedProblem V d) (Q : Quadrature d m) (w : Word d t)

lemma pin_raw (θ : Fin t → Fin m) (e : Draw d m t) (j : Fin t) :
    (pin P w θ e j).1 = (e j).1 := by
  unfold pin
  split <;> rfl

lemma pin_pair (θ : Fin t → Fin m) {e : Draw d m t} (he : prob P Q w e ≠ 0)
    (j : Fin t) (hj : (Fin.rev j).val ∈ permBare P w) :
    pin P w θ e j = (w j,θ j) := by
  rw [pin,if_pos hj,(supported P Q w he).2 j hj]

lemma priority_abs (hd : 2 ≤ d) (v : D2.Row d) (e : Pair d m) :
    |D2.priority Q v e| ≤ 1 := by
  have hq := Q.node_mem e.2
  have ha : |Q.node e.2 - p0 d| ≤ 1 := by
    have hp := p0_pos d
    have hp' := p0_lt_one (by omega : 1 ≤ d)
    rw [abs_le]
    constructor <;> linarith
  unfold D2.priority
  rw [abs_mul,abs_pow,Finset.abs_prod]
  refine mul_le_one₀ (pow_le_one₀ (abs_nonneg _) ha)
    (prod_nonneg fun _ _ => abs_nonneg _) (prod_le_one₀ (fun _ _ => abs_nonneg _) ?_)
  intro j _
  rw [abs_le]
  unfold markOf
  split <;> constructor <;> linarith

lemma mean_abs (hd : 2 ≤ d) (v : D2.Row d) (J : Fin d) :
    |D2.priorityMean Q v J| ≤ 1 := by
  unfold D2.priorityMean
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (sum_le_sum fun e _ => ?_)
    (piS_sum (by omega : 1 ≤ d) Q (fun _ : Fin 1 => J) 0).le
  rw [abs_mul,abs_of_nonneg (piS_nonneg _ _ _ _)]
  exact mul_le_of_le_one_right (piS_nonneg _ _ _ _) (priority_abs Q hd v e)

/-- Divide the centered factor by two before M4. The product identity
below restores the full power of two in the coefficient. -/
def atom (v : D2.Row d) (e : Pair d m) : ℂ := (D9.residual Q v e : ℂ) / 2

lemma atom_modulus (hd : 2 ≤ d) (v : D2.Row d) (e : Pair d m) : ‖atom Q v e‖ ≤ 1 := by
  rw [atom,norm_div,Complex.norm_real,Real.norm_eq_abs]
  norm_num
  unfold D9.residual
  have h1 := abs_sub (D2.priority Q v e) (D2.priorityMean Q v (slotL e.1))
  linarith [priority_abs Q hd v e, mean_abs Q hd v (slotL e.1)]

lemma atom_center (v : D2.Row d) (j : Fin t) (hj : (Fin.rev j).val ∉ permBare P w) :
    ∑ e, (law P Q w j e : ℂ) * atom Q v e = 0 := by
  rw [law_free P Q w j hj]
  simp only [atom,← mul_div_assoc,← sum_div,← Complex.ofReal_mul,← Complex.ofReal_sum,
    D9.residual_mean, Complex.ofReal_zero,zero_div]

/-- D2 marks are chronological, M4 uses raw indices. -/
def marks (s : Source d t) : Finset (Fin t) :=
  (s.centered.filter fun k => k.val ∉ permBare P w).image Fin.rev

def atoms (s : Source d t) (j : Fin t) := atom Q (D2.row s (Fin.rev j))

lemma marks_center (s : Source d t) (j : Fin t) (hj : j ∈ marks P w s) :
    ∑ e, (law P Q w j e : ℂ) * atoms Q s j e = 0 := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
  apply atom_center
  rw [Fin.rev_rev]
  exact (mem_filter.mp hk).2

lemma priority_split (s : Source d t) (θ : Fin t → Fin m) {e : Draw d m t}
    (he : prob P Q w e ≠ 0) :
    (∏ k ∈ s.centered, (D9.residual Q (D2.row s k) (pin P w θ e (Fin.rev k)) : ℂ)) =
      (2 : ℂ) ^ (marks P w s).card * SCCube.chi (marks P w s) (atoms Q s) e *
        ∏ k ∈ s.centered.filter (fun k => k.val ∈ permBare P w),
          (D9.residual Q (D2.row s k) (letterAt w k,θ (Fin.rev k)) : ℂ) := by
  let free := fun k : Fin t => k.val ∉ permBare P w
  have hinj : Function.Injective (@Fin.rev t) :=
    Function.LeftInverse.injective (fun k => Fin.rev_rev k)
  rw [← prod_filter_mul_prod_filter_not s.centered free]
  congr 1
  · unfold SCCube.chi marks
    rw [card_image_of_injective _ hinj, prod_image hinj.injOn,← prod_const,← prod_mul_distrib]
    refine prod_congr rfl fun k hk => ?_
    have hf : k.val ∉ permBare P w := (mem_filter.mp hk).2
    simp only [pin,Fin.rev_rev,hf,↓reduceIte,atoms,atom]
    ring
  · simp only [free,not_not]
    refine prod_congr rfl fun k hk => ?_
    rw [pin_pair P Q w θ he _ (by rw [Fin.rev_rev]; exact (mem_filter.mp hk).2)]
    rfl

end Factors

section Fibres
open SC.Phi D7

/-- The private average is linear on a finite family. Its Z12
refresh does not depend on which occurrence was selected. -/
lemma direct_sum (L : Plan d) (p : Par) (x : Instc d) {ι : Type} [Fintype ι]
    (F : ι → Ω L p x → ℂ) (hf : ∀ i, P8.BM (F i)) (η : D6.Sample L p x) (a : Cover L p x) :
    direct L p x (fun y => ∑ i, F i y) η a = ∑ i, direct L p x (F i) η a := by
  have hpriv (τ : D6.Sample L p x) :
      privAvg L p x (fun y => ∑ i, F i y) a τ = ∑ i, privAvg L p x (F i) a τ := by
    unfold privAvg
    exact integral_finsetSum _ fun i _ => ((hf i).comp
      (show Measurable (fun b : Private L p x => (τ,a,b)) by fun_prop)).integrable
  unfold direct trialsAvg
  simp_rw [hpriv,Finset.mul_sum]
  exact sum_comm

lemma sum_idx {α : Type} (l : List α) (f : α → ℂ) :
    (l.map f).sum = ∑ i, f (l.get i) := by
  rw [← List.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map l f).symm

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "H₀" => (D6.Sample L₀ p x)
local notation "A₀" => (Cover L₀ p x)

def occ (e : Draw d m x.t) := D8.placements L₀ p x (fun j => (e j).1)

def term (u : U3) (z v : ℂ) (e : Draw d m x.t) (c : List (Part d x.t)) (y : Ω L₀ p x) :=
  (c.map fun I => full Q L₀ p x (fun j => (e j).1) (fun j => (e j).2) y I u z v).prod

lemma term_bm (u : U3) (z v : ℂ) (e : Draw d m x.t) (c : List (Part d x.t)) :
    P8.BM (term hd Q ε h p x u z v e c) := by
  let w := fun j => (e j).1
  let ρ := fun j => (e j).2
  suffices hs : P8.Sep 0 (fun η v' => (c.map fun I => full Q L₀ p x w ρ η I u z v').prod)
    from hs.eval v
  refine P8.Sep.listProd _ fun I => ?_
  exact (P8.Sep.const _).mul (P8.zero_sep hd Q ε h p x w ρ I)

local notation "C₀" => (occ hd Q ε h p x)

def signed (η : H₀) (a : A₀) (u : U3) (z v : ℂ) (e : Draw d m x.t)
    (i : Fin (C₀ e).length) : ℂ :=
  direct L₀ p x (term hd Q ε h p x u z v e ((C₀ e).get i)) η a

/-- Multiplicities in D8 are retained even if different replays
emit the same projected records. -/
lemma jointValue_eq_sum (η : H₀) (a : A₀) (u : U3) (z v : ℂ) (e : Draw d m x.t) :
    jointValue hd Q ε h p x η a u z v e = ∑ i, signed hd Q ε h p x η a u z v e i := by
  unfold jointValue shadow
  simp_rw [sum_idx]
  exact direct_sum L₀ p x (fun i => term hd Q ε h p x u z v e ((C₀ e).get i))
    (fun _ => term_bm hd Q ε h p x u z v e _) η a

open Classical in
/-- A sufficient signed identity on individual fibres. The label contains
both the W9 decoration and the M4 list. No absolute value is taken before
the finite regrouping. -/
theorem dec_of_fibres (η : H₀) (a : A₀) (u : U3) (z v : ℂ) (e : Draw d m x.t)
    (θ : Fin x.t → Fin m) (w : Word d x.t) (pt : Point d m x.t)
    (label : Fin (C₀ (pin x.P w θ e)).length → Σ D, (pt.pd.MD D).Lst)
    (hf : ∀ D L, (∑ i, if label i = ⟨D,L⟩ then
        signed hd Q ε h p x η a u z v (pin x.P w θ e) i else 0) =
        (pt.pd.wtD D : ℂ) * ((pt.pd.MD D).cL L *
          SCCube.chi ((pt.pd.MD D).T L) (pt.f D L) e)) :
    jointValue hd Q ε h p x η a u z v (pin x.P w θ e) =
      ∑ D, (pt.pd.wtD D : ℂ) * (pt.joint D).sum e := by
  rw [jointValue_eq_sum]
  let f := signed hd Q ε h p x η a u z v (pin x.P w θ e)
  calc
    _ = ∑ b : Σ D, (pt.pd.MD D).Lst, ∑ i, if label i = b then f i else 0 := by
      rw [sum_comm]
      simp [f]
    _ = _ := by
      rw [Fintype.sum_sigma]
      refine sum_congr rfl fun D _ => ?_
      unfold Joint.sum
      rw [Finset.mul_sum]
      exact sum_congr rfl fun L _ => hf D L

end Fibres

section Construction
open SC.Phi SC.Words
variable (P : DirectedProblem V d) (Q : Quadrature d m) (w : Word d t)

/-- All factors which are constant after conditioning, with the
normalization of the remaining marks restored. -/
def fixedPart (s : Source d t) (θ : Fin t → Fin m) : ℂ :=
  (2 : ℂ) ^ (marks P w s).card *
    (∏ k ∈ s.centered.filter (fun k => k.val ∈ permBare P w),
      (D9.residual Q (D2.row s k) (letterAt w k,θ (Fin.rev k)) : ℂ)) *
    ∏ k ∈ univ \ s.centered, (D9.meanFactor Q (D2.row s k) : ℂ)

def priorityProd (s : Source d t) (e : Draw d m t) : ℂ :=
  ((∏ k, rawFactor Q s (D3.draw (drawWord e) (drawNodes e)) k : ℝ) : ℂ)

lemma normalize (s : Source d t) (θ : Fin t → Fin m) {e : Draw d m t}
    (he : prob P Q w e ≠ 0) :
    priorityProd Q s (pin P w θ e) =
      fixedPart P Q w s θ * SCCube.chi (marks P w s) (atoms Q s) e := by
  have hdraw (k : Fin t) :
      D3.draw (drawWord (pin P w θ e)) (drawNodes (pin P w θ e)) k =
        pin P w θ e (Fin.rev k) := rfl
  unfold priorityProd fixedPart
  rw [all_factors,D9.priorityFactor,Complex.ofReal_mul,Complex.ofReal_prod,Complex.ofReal_prod]
  simp_rw [hdraw]
  rw [priority_split P Q w s θ he]
  ring

end Construction

section SourceEstimates
open SC.Phi SC.Words
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "H₀" => (D6.Sample L₀ p x)
local notation "K₀" => (D6.Grid L₀ p x)
local notation "X₀" => (D6.hidden x L₀ p)
local notation "A₀" => (D7.Cover L₀ p x)
local notation "C₀" => (occ hd Q ε h p x)

open Classical in
/-- An occurrence may have a vanishing priority factor. The required
factorization is by multiplication and never divides by it. -/
def Factorization (η : H₀) (a : A₀) (u : U3) (z v : ℂ) (w : Word d x.t)
    (θ : Fin x.t → Fin m) (pt : Point d m x.t) : Prop :=
  ∃ (s : ∀ D, (pt.pd.MD D).Lst → Source d x.t) (c : ∀ D, (pt.pd.MD D).Lst → ℂ),
    (∀ D L, (pt.pd.MD D).T L = marks x.P w (s D L) ∧
      pt.f D L = atoms Q (s D L) ∧
      (pt.pd.MD D).cL L = c D L * fixedPart x.P Q w (s D L) θ) ∧
    ∀ e, prob x.P Q w e ≠ 0 →
      ∃ label : Fin (C₀ (pin x.P w θ e)).length → Σ D, (pt.pd.MD D).Lst,
        ∀ D L, (∑ i, if label i = ⟨D,L⟩ then
          signed hd Q ε h p x η a u z v (pin x.P w θ e) i else 0) =
          (pt.pd.wtD D : ℂ) * (c D L * priorityProd Q (s D L) (pin x.P w θ e))

lemma direct_const (F : Ω L₀ p x → ℂ) (c : ℂ) (η : H₀) (a : A₀) :
    direct L₀ p x (fun y => c * F y) η a = c * direct L₀ p x F η a := by
  unfold direct trialsAvg privAvg
  rw [mul_sum]
  refine sum_congr rfl fun ω _ => ?_
  rw [integral_const_mul,mul_left_comm]

/-- The private average of a signed placement after removing the entire
priority product. It has no quadrature-node argument. -/
def core (η : H₀) (a : A₀) (u : U3) (z v : ℂ) (b : Word d x.t)
    (i : Fin (D8.placements L₀ p x b).length) : ℂ :=
  direct L₀ p x (fun y => (((D8.placements L₀ p x b).get i).map fun I =>
    ReplayScale.stripped L₀ p x b y I u z v).prod) η a

theorem signed_core (η : H₀) (a : A₀) (u : U3) (z v : ℂ) (e : Draw d m x.t)
    (i : Fin (C₀ e).length) (s : Source d x.t)
    (ha : ReplayScale.Accounts L₀ p ((C₀ e).get i) s) :
    signed hd Q ε h p x η a u z v e i =
      core hd Q ε h p x η a u z v (drawWord e) i * priorityProd Q s e := by
  have he (y : Ω L₀ p x) : term hd Q ε h p x u z v e ((C₀ e).get i) y =
      priorityProd Q s e * (((C₀ e).get i).map fun I =>
        ReplayScale.stripped L₀ p x (drawWord e) y I u z v).prod := by
    have hr := ReplayScale.list_factor Q L₀ p x (drawWord e) y (drawNodes e)
      ((C₀ e).get i) u z v
    rw [ReplayScale.weights_eq Q L₀ p ha] at hr
    exact hr
  unfold signed
  rw [funext he,direct_const,mul_comm]
  rfl

open Classical in
def Grouped (η : H₀) (a : A₀) (u : U3) (z v : ℂ) (b : Word d x.t)
    (pt : Point d m x.t) (s : ∀ D, (pt.pd.MD D).Lst → Source d x.t)
    (c : ∀ D, (pt.pd.MD D).Lst → ℂ) : Prop :=
  ∃ label : Fin (D8.placements L₀ p x b).length → Σ D, (pt.pd.MD D).Lst,
    ∀ D L, (∀ i, label i = ⟨D,L⟩ →
      ReplayScale.Accounts L₀ p ((D8.placements L₀ p x b).get i) (s D L)) ∧
      (∑ i, if label i = ⟨D,L⟩ then core hd Q ε h p x η a u z v b i else 0) =
        (pt.pd.wtD D : ℂ) * c D L

lemma grouped_slots (η : H₀) (a : A₀) (u : U3) (z v : ℂ) {w b : Word d x.t}
    (hs : ∀ i, slotL (w i) = slotL (b i)) (pt : Point d m x.t)
    (s : ∀ D, (pt.pd.MD D).Lst → Source d x.t) (c : ∀ D, (pt.pd.MD D).Lst → ℂ) :
    Grouped hd Q ε h p x η a u z v w pt s c =
      Grouped hd Q ε h p x η a u z v b pt s c := by
  unfold Grouped core
  simp_rw [Slots.stripped L₀ p x hs]
  rw [Slots.placements L₀ p x hs]

/-- It suffices to group the coefficients without any node coordinates.
The only priority check in `Grouped` is the equality of the lists of
initial labels at each chronological time. -/
theorem factorization_of_grouped (η : H₀) (a : A₀) (u : U3) (z v : ℂ) (w : Word d x.t)
    (θ : Fin x.t → Fin m) (pt : Point d m x.t)
    (s : ∀ D, (pt.pd.MD D).Lst → Source d x.t) (c : ∀ D, (pt.pd.MD D).Lst → ℂ)
    (hsc : ∀ D L, (pt.pd.MD D).T L = marks x.P w (s D L) ∧
      pt.f D L = atoms Q (s D L) ∧
      (pt.pd.MD D).cL L = c D L * fixedPart x.P Q w (s D L) θ)
    (hg : Grouped hd Q ε h p x η a u z v w pt s c) :
    Factorization hd Q ε h p x η a u z v w θ pt := by
  classical
  refine ⟨s,c,hsc,?_⟩
  intro e he
  let b := drawWord (pin x.P w θ e)
  have hb : b = drawWord e := by
    funext j
    simp only [b,drawWord,pin]
    split <;> rfl
  have hs : Same x.P w b := hb.symm ▸ (show Same x.P w (drawWord e) from supported x.P Q w he)
  rw [grouped_slots hd Q ε h p x η a u z v hs.1] at hg
  obtain ⟨label,hl⟩ := hg
  refine ⟨label,fun D L => ?_⟩
  rw [← mul_assoc,← (hl D L).2,sum_mul]
  apply sum_congr rfl
  intro i _
  by_cases hi : label i = ⟨D,L⟩
  · rw [if_pos hi,if_pos hi]
    exact signed_core hd Q ε h p x η a u z v (pin x.P w θ e) i _ ((hl D L).1 i hi)
  · rw [if_neg hi,if_neg hi,zero_mul]

theorem estimates_of_fibres (η : H₀) (a : A₀) (u : U3) (z v : ℂ) (w : Word d x.t)
    (θ : Fin x.t → Fin m) (pt : Point d m x.t) (lp : List (Letter d) → Fin d → ℂ) (E : ℝ)
    (hb : PointBounds hd ε h x.P K₀ w lp E pt)
    (hf : Factorization hd Q ε h p x η a u z v w θ pt) :
    Estimates hd Q ε h x.P K₀ w (jointValue hd Q ε h p x η a u z v ∘ pin x.P w θ)
      lp E pt := by
  obtain ⟨s,c,hsc,hh⟩ := hf
  refine ⟨hb,?_,?_,?_⟩
  · intro e he
    obtain ⟨label,hs⟩ := hh e he
    refine dec_of_fibres hd Q ε h p x η a u z v e θ w pt label fun D L => ?_
    obtain ⟨hT,hf,hc⟩ := hsc D L
    rw [hs D L,normalize x.P Q w _ θ he,hT,hf,hc,mul_assoc (c D L)]
  · intro D L j hj
    rw [(hsc D L).1] at hj
    rw [(hsc D L).2.1]
    exact marks_center x.P Q w (s D L) j hj
  · intro D L j e
    rw [(hsc D L).2.1]
    exact atom_modulus Q hd _ e

/-- Conditions to check on a stop source and a single common predictor.
The score and the issued D8 terms use the same sample and cover. -/
def PlacementBounds (src : Score.Source hd Q ε h p x)
    (pred : Score.View hd Q ε h p x → A₀ → U3 → ℂ → ℂ → List (Letter d) → Fin d → ℂ) :
    Prop :=
  ∀ u : U3, (∀ i, ‖u i‖ ≤ (L₀).K.ρu) → ∀ z : ℂ, ‖z‖ ≤ Real.exp (L₀).K.ν →
    ∀ v ∈ InterpLog.tube (L₀).K.rv, ∀ (w : Word d x.t) (η : H₀) (a : A₀),
    (x.P.bareRun w).isSome → maskBare x.P x.n x.T w ≠ 0 →
    ∀ θ, ∃ pt, PointBounds hd ε h x.P K₀ w (pred (Score.view hd Q ε h p x η) a u z v)
      (scoreB26 K₀ x.P X₀ (Score.eu hd Q ε h p x src) (D0.obstacle hd ε) w η a) pt ∧
      Factorization hd Q ε h p x η a u z v w θ pt

/-- Reduction with the literal installed target. Construction of the
stop source and the placement bounds is still required. -/
theorem kbd_of_rows (src : Score.Source hd Q ε h p x)
    (pred : Score.View hd Q ε h p x → A₀ → U3 → ℂ → ℂ → List (Letter d) → Fin d → ℂ)
    (hr : Score.Rows hd Q ε h p x src)
    (hplace : PlacementBounds hd Q ε h p x src pred) (hx : OK (L₀).K ε p x) :
    KBDBody hd x.P Q (make hd Q ε h p x).kit.model.base.phiAt
      (L₀).K.ρu (L₀).K.ν (L₀).K.rv (L₀).K.CB x.n x.T := by
  apply kbd_of_estimates hd Q ε h p x (scoreData hd Q ε h p x src hr pred) hx
  intro u hu z hz v hv w η a hb hm θ
  obtain ⟨pt,hb',hf⟩ := hplace u hu z hz v hv w η a hb hm θ
  exact ⟨pt,estimates_of_fibres hd Q ε h p x η a u z v w θ pt _ _ hb' hf⟩

end SourceEstimates


section Boundary
open SC.Phi

/-- Evaluate the cost specialization by counting empty occurrences. -/
lemma count_empty {α : Type} (l : List (List α)) (f : α → ℂ)
    (hz : ∀ c ∈ l, ∀ i ∈ c, f i = 0) :
    (l.map fun c => (c.map f).prod).sum = (l.countP List.isEmpty : ℂ) := by
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [List.map_cons,List.sum_cons,ih (fun s hs => hz s (List.mem_cons_of_mem _ hs))]
    cases c with
    | nil => simp [add_comm]
    | cons i c =>
      have hi := hz (i :: c) (by simp) i (by simp)
      simp [hi]

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "D₀" => (make hd Q ε h p x)
local notation "E₀" => SC.KID.extFull x.P x.Dr p.rb p.bexp x.n x.T x.t

theorem shadow_zero_cost (hx : OK (L₀).K ε p x)
    (w : Word d x.t) (hb : (x.P.bareRun w).isSome) (ρ : Fin x.t → Fin m)
    (η : Ω L₀ p x) (u : U3) (v : ℂ) :
    shadow Q L₀ p x w ρ η u 0 v = 1 := by
  have h_missing := missing_proof hd Q ε h p x hx
  have hp := paid_proof hd Q ε h p x hx h_missing (origin_proof hd Q ε h p x hx)
    (walls_proof hd Q ε h p x hx)
  obtain ⟨hc,hm⟩ := h_missing w hb
  change (D8.placements L₀ p x w).countP List.isEmpty = 1 at hc
  unfold shadow
  rw [count_empty _ (fun I => full Q L₀ p x w ρ η I u 0 v) ?_,hc,Nat.cast_one]
  intro c hmem I hi
  have hz := (hp I (hm c hmem I hi)).1.ne'
  simp only [full,zero_pow hz,mul_zero,zero_mul]

def SquareBound (u : U3) (z v : ℂ) : Prop :=
  ∑ w : Word d x.t, liveMass (x.P.toTree hd) w *
    ‖∑ ρ, (postW Q w ρ : ℂ) * (D₀).kit.model.base.phiAt w ρ u z v‖ ^ 2 ≤
    ((L₀).K.CB * (2 * (x.n : ℝ) + 2) ^ (L₀).K.CB * Real.exp ((L₀).K.CB * x.T)) ^ 2

lemma small_comparison (hx : OK (L₀).K ε p x) (u : U3) (z : ℂ)
    {v : ℂ} (hv : v ∈ InterpLog.tube (L₀).K.rv)
    (hu : ∀ w, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
      ∀ ρ, ‖avg hd Q ε h p x u z v w ρ‖ ≤ 3/2) :
    SquareBound hd Q ε h p x u z v := by
  have hφ (w : Word d x.t) (hw : x.P.live w) (ρ : Fin x.t → Fin m) :
      (D₀).kit.model.base.phiAt w ρ u z v = (E₀ w : ℂ) * avg hd Q ε h p x u z v w ρ :=
    (analytic_proof hd Q ε h p x hx w hw ρ u z v ((P8.dom_tube hd Q ε h).2 hv)).2
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hD,hT,_⟩ := hx
  have hφ' (w : Word d x.t) (hw : x.P.live w) (ρ : Fin x.t → Fin m) :
      ‖(D₀).kit.model.base.phiAt w ρ u z v‖ ≤ 2 := by
    rw [hφ w hw]
    by_cases hm : maskBare x.P x.n x.T w = 0
    · simp only [SC.KID.extFull,maskV_eq_maskBare_of_live _ _ _ _ hw,hm,zero_mul,
        Complex.ofReal_zero,norm_zero]
      norm_num
    obtain ⟨h0,h1⟩ := dampU_nonneg_le_one x.P x.Dr (x.P.sdl_sandwich_bounds hD)
      p.rb p.bexp w hw
    obtain ⟨hm0,hm1⟩ := AH.N.rd11_maskV_mem x.P x.n x.T x.t w
    have hc := cstar_nonneg hd
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,SC.KID.extFull,
      abs_of_nonneg (mul_nonneg (mul_nonneg hm0 hc) h0)]
    have hb := (mul_le_of_le_one_right (mul_nonneg hm0 hc) h1).trans
      ((mul_le_of_le_one_left hc hm1).trans (cstar_le_four_thirds hd))
    exact (mul_le_mul hb (hu w hw hm ρ) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hs : 1 ≤ (L₀).K.CB := (D0.kbdSpec hd ε h).1
  unfold SquareBound
  refine le_trans ?_ (kbd_rhs_mono x.n hT le_rfl hs)
  calc
    _ ≤ ∑ w : Word d x.t, liveMass (x.P.toTree hd) w * (2 : ℝ) ^ 2 := by
      refine sum_le_sum fun w _ => ?_
      by_cases hw : x.P.live w
      · refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
          (liveMass_nonneg _ _)
        refine (norm_sum_le _ _).trans ?_
        calc
          _ ≤ ∑ ρ, postW Q w ρ * 2 := by
            refine sum_le_sum fun ρ _ => ?_
            rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (postW_nonneg Q w ρ)]
            exact mul_le_mul_of_nonneg_left (hφ' w hw ρ) (postW_nonneg Q w ρ)
          _ = _ := by rw [← sum_mul,postW_sum Q hd,one_mul]
      · have hz : liveMass (x.P.toTree hd) w = 0 :=
          if_neg (show ¬ (x.P.toTree hd).live w from hw)
        rw [hz,zero_mul,zero_mul]
    _ ≤ (2 : ℝ) ^ 2 := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left (sq_nonneg _) (AH.N.rd11_sum_liveMass_le hd x.P x.t)
    _ ≤ _ := by
      rw [Real.rpow_one,one_mul,one_mul]
      refine pow_le_pow_left₀ (by norm_num) ?_ 2
      exact le_trans (by linarith [Nat.cast_nonneg (α := ℝ) x.n] :
        (2 : ℝ) ≤ 2 * x.n + 2) (le_mul_of_one_le_right (by positivity)
          (Real.one_le_exp_iff.mpr hT))

lemma unit_comparison (hx : OK (L₀).K ε p x) (u : U3) (z : ℂ)
    {v : ℂ} (hv : v ∈ InterpLog.tube (L₀).K.rv)
    (hu : ∀ w, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
      ∀ ρ, ‖avg hd Q ε h p x u z v w ρ‖ ≤ 1) :
    SquareBound hd Q ε h p x u z v :=
  small_comparison hd Q ε h p x hx u z hv fun w hw hm ρ => (hu w hw hm ρ).trans (by norm_num)

theorem zero_cost_bound (hx : OK (L₀).K ε p x)
    (u : U3) {v : ℂ} (hv : v ∈ InterpLog.tube (L₀).K.rv) :
    SquareBound hd Q ε h p x u 0 v := by
  apply unit_comparison hd Q ε h p x hx u 0 hv
  intro w hw _ ρ
  unfold avg
  simp_rw [shadow_zero_cost hd Q ε h p x hx w
    (x.P.sdl_bareLive_of_live w hw)]
  rw [integral_const,probReal_univ,one_smul,norm_one]

/-- There is no contribution at any cost or interpolation point
once the live mask vanishes. -/
theorem kbd_zero_mask (hx : OK (L₀).K ε p x)
    (hm : ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w = 0) :
    KBDBody hd x.P Q (D₀).kit.model.base.phiAt
      (L₀).K.ρu (L₀).K.ν (L₀).K.rv (L₀).K.CB x.n x.T := by
  intro u _ z _ v hv
  exact unit_comparison hd Q ε h p x hx u z hv fun w hw hn => (hn (hm w hw)).elim

theorem kbd_long (hx : OK (L₀).K ε p x) (ht : x.P.S.card ≤ x.t) :
    KBDBody hd x.P Q (D₀).kit.model.base.phiAt
      (L₀).K.ρu (L₀).K.ν (L₀).K.rv (L₀).K.CB x.n x.T := by
  apply kbd_zero_mask hd Q ε h p x hx
  intro w hw
  obtain ⟨st,hst⟩ := Option.isSome_iff_exists.1 hw
  have hi := x.P.run_inv w st hst
  have h1 := Finset.card_pos.2 ⟨_,hi.cur_mem⟩
  have h2 := hi.card
  omega

end Boundary

end CritFPTAS.CA1V2J.P16
end
