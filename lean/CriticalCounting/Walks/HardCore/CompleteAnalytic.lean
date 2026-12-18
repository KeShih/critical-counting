import CriticalCounting.Walks.HardCore.CompleteTrue
import CriticalCounting.HardCore.Nonlinear.ComplexAngle

/-!
# Walks/HardCore/CompleteAnalytic: the true intermediates are bounded analytic readouts

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.3,
"Why a small trial succeeds":

> These intermediate values are uniformly bounded analytic functions of `y` on a fixed
> neighborhood of the true box. Indeed `C ≥ 1` on the real line and the derivatives are uniformly
> bounded near the box by the exponential series. The same series bounds the intermediate values
> since `j!/(j+k)! ≤ 1/k!`.

and, for the references of `F(y)` itself, that `F` is analytic and bounded near the box.

## The fixed neighbourhood

`U0 d = {z : ∀ i, |Im z_i| < 1/(4d)} ∩ {z : ∀ i, ‖z_i‖ < 3}` — open, independent of every trial
parameter, and it contains `[0, A₀]^d` (`isOpen_U0`, `ofRealVec_mem_U0`).  On it (the strip
lemmas of `HardCore/Nonlinear/ComplexAngle.lean`): `cosh z_i ≠ 0`, `‖sech z_i‖ ≤ 5/4`, the complex
extension `angFc` of `F` is analytic with `‖angFc‖ ≤ 8 + π`.

## Results

* `bC, xC, zC, topC, uC`: the complex versions of `bT, xT, zT, topT, uT` (`CompleteTrue.lean`),
  with `sech` and `F` replaced by `csech` and `angFc`.
* `uC_ofReal`: on real points `uC (ofRealVec y) = uT y` (**agreement**).
* `differentiableOn_uC`: every `u_{i,j}` is complex differentiable on `U0 d` (**analyticity**).
* `norm_uC_le`: `‖u_{i,j}(z)‖ ≤ MuC d = 2 (5/4)^d e^{12}` on `U0 d` for `j ≤ J`, **uniformly in
  `m`** (hence in `τ`) and in `b₀ ∈ [0, 2]`.
* `differentiableOn_angFc_U0`, `norm_angFc_U0_le` (`≤ 12`), `angFc_ofRealVec`: the same for `F`.

## Deviations

* The neighbourhood is a product of thin strips intersected with a polydisc of radius 3 (any
  fixed open neighbourhood on which these functions are bounded would do).
* The bounds are explicit (`MuC d`, `12`) rather than `O_Δ(1)`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.HardCore

open Finset Real CriticalCounting CriticalCounting.Nonlinear

/-! ### The neighbourhood -/

/-- The fixed complex neighbourhood of `[0, A₀]^d`. -/
def U0 (d : ℕ) : Set (Fin d → ℂ) :=
  stripPi d (etaD d) ∩ Set.univ.pi fun _ => Metric.ball (0 : ℂ) 3

lemma isOpen_U0 (d : ℕ) : IsOpen (U0 d) :=
  (isOpen_stripPi d (etaD d)).inter (isOpen_set_pi Set.finite_univ fun _ _ => Metric.isOpen_ball)

lemma ofRealVec_mem_U0 {d : ℕ} (hd : 2 ≤ d) {y : Fin d → ℝ} (hy : y ∈ realBox d) :
    ofRealVec y ∈ U0 d := by
  refine ⟨ofReal_mem_stripPi (etaD_pos hd) y, fun i _ => ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  show ‖((y i : ℝ) : ℂ)‖ < 3
  rw [Complex.norm_real, Real.norm_eq_abs]
  linarith [abs_le_two_of_mem_realBox hd hy i]

lemma abs_im_le_of_mem_U0 {d : ℕ} (hd : 2 ≤ d) {z : Fin d → ℂ} (hz : z ∈ U0 d) (i : Fin d) :
    |(z i).im| ≤ 1 / 8 :=
  (le_of_lt (hz.1 i (Set.mem_univ i))).trans (etaD_le hd)

lemma norm_lt_three_of_mem_U0 {d : ℕ} {z : Fin d → ℂ} (hz : z ∈ U0 d) (i : Fin d) :
    ‖z i‖ < 3 := by
  have := hz.2 i (Set.mem_univ i)
  rwa [Metric.mem_ball, dist_zero_right] at this

/-- `‖sech ζ‖ ≤ 5/4` for `|Im ζ| ≤ 1/8`. -/
lemma norm_csech_le {ζ : ℂ} (h : |ζ.im| ≤ 1 / 8) : ‖csech ζ‖ ≤ 5 / 4 := by
  have h1 := norm_csech_mul_cosh_sub_one_le ζ (h.trans (by norm_num))
  have hc := one_le_cosh ζ.re
  have h2 : ‖csech ζ * (Real.cosh ζ.re : ℂ)‖ ≤ 5 / 4 := by
    have := norm_le_norm_add_norm_sub' (csech ζ * (Real.cosh ζ.re : ℂ)) 1
    rw [norm_one] at this
    linarith
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (cosh_pos _)] at h2
  nlinarith [norm_nonneg (csech ζ)]

lemma differentiableAt_csech {ζ : ℂ} (h : |ζ.im| ≤ 1 / 2) : DifferentiableAt ℂ csech ζ :=
  (differentiableAt_id.ccosh).inv (cosh_ne_zero_of_abs_im_le ζ h)

lemma differentiableAt_finset_prod' {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {s : Finset ι} {g : ι → E → ℂ} {z : E} (h : ∀ j ∈ s, DifferentiableAt ℂ (g j) z) :
    DifferentiableAt ℂ (fun w => ∏ j ∈ s, g j w) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (h a (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

/-! ### The complex intermediates -/

section Complex

variable {d : ℕ}

/-- `b_k(z) = b₀ ∏_{j < k} sech z_j`. -/
def bC (b₀ : ℝ) (z : Fin d → ℂ) (k : ℕ) : ℂ :=
  (b₀ : ℂ) * ∏ j : Fin d, if (j : ℕ) < k then csech (z j) else 1

/-- `x = (z, F(z))`. -/
def xC (z : Fin d → ℂ) (i : Fin (d + 1)) : ℂ :=
  if h : (i : ℕ) < d then z ⟨i, h⟩ else angFc (lamC d) z

def zC (b₀ : ℝ) (z : Fin d → ℂ) (i : Fin (d + 1)) (k : ℕ) : ℂ :=
  if (i : ℕ) < d then (if Even k then bC b₀ z ((i : ℕ) + 1) else 0) else (if Even k then 0 else 1)

def topC (i : Fin (d + 1)) : ℂ := if i = Fin.last d then 1 else 0

/-- The complex true intermediate `u_{i,j}(z)`. -/
def uC (m : ℕ) (b₀ : ℝ) (z : Fin d → ℂ) (i : Fin (d + 1)) (j : ℕ) : ℂ :=
  if j = 0 then bC b₀ z i else hornerU (2 * m + 1) (xC z i) (zC b₀ z i) (topC i) j

/-! #### Agreement on real points -/

lemma hornerU_ofReal (J : ℕ) (x : ℝ) (z : ℕ → ℝ) (top : ℝ) (j : ℕ) :
    ((hornerU J x z top j : ℝ) : ℂ) = hornerU J (x : ℂ) (fun k => (z k : ℂ)) (top : ℂ) j := by
  unfold hornerU
  push_cast
  rfl

lemma bC_ofReal (b₀ : ℝ) (y : Fin d → ℝ) (k : ℕ) :
    bC b₀ (ofRealVec y) k = (bT b₀ y k : ℂ) := by
  unfold bC bT ofRealVec
  push_cast
  congr 1
  refine prod_congr rfl fun j _ => ?_
  split_ifs
  · rw [csech_ofReal]
  · rfl

lemma xC_ofReal (y : Fin d → ℝ) (i : Fin (d + 1)) : xC (ofRealVec y) i = (xT y i : ℂ) := by
  unfold xC xT
  split_ifs
  · rfl
  · exact angFc_ofReal _ y

lemma zC_ofReal (b₀ : ℝ) (y : Fin d → ℝ) (i : Fin (d + 1)) (k : ℕ) :
    zC b₀ (ofRealVec y) i k = (zT b₀ y i k : ℂ) := by
  unfold zC zT
  split_ifs <;> simp [bC_ofReal]

lemma topC_ofReal (i : Fin (d + 1)) : topC i = ((topT i : ℝ) : ℂ) := by
  unfold topC topT; split_ifs <;> simp

/-- **Agreement**: on real points the complex intermediates are the real ones. -/
theorem uC_ofReal (m : ℕ) (b₀ : ℝ) (y : Fin d → ℝ) (i : Fin (d + 1)) (j : ℕ) :
    uC m b₀ (ofRealVec y) i j = (uT m b₀ y i j : ℂ) := by
  unfold uC uT
  split_ifs
  · exact bC_ofReal b₀ y _
  · rw [hornerU_ofReal, xC_ofReal, topC_ofReal]
    congr 1
    funext k
    exact zC_ofReal b₀ y i k

lemma angFc_ofRealVec (y : Fin d → ℝ) :
    angFc (lamC d) (ofRealVec y) = (angF (lamC d) y : ℂ) := angFc_ofReal _ y

/-! #### Analyticity on `U0` -/

lemma differentiableAt_bC (hd : 2 ≤ d) (b₀ : ℝ) {z : Fin d → ℂ} (hz : z ∈ U0 d) (k : ℕ) :
    DifferentiableAt ℂ (fun z => bC b₀ z k) z := by
  unfold bC
  refine (differentiableAt_finset_prod' fun j _ => ?_).const_mul _
  split_ifs
  · exact ((differentiableAt_apply j z).ccosh).inv
      (cosh_ne_zero_of_abs_im_le _ ((abs_im_le_of_mem_U0 hd hz j).trans (by norm_num)))
  · exact differentiableAt_const _

lemma differentiableAt_xC (hd : 2 ≤ d) {z : Fin d → ℂ} (hz : z ∈ U0 d) (i : Fin (d + 1)) :
    DifferentiableAt ℂ (fun z => xC z i) z := by
  unfold xC
  split_ifs
  · exact differentiableAt_apply _ z
  · exact ((differentiableOn_angFc hd) z hz.1).differentiableAt
      ((isOpen_stripPi d (etaD d)).mem_nhds hz.1)

lemma differentiableAt_zC (hd : 2 ≤ d) (b₀ : ℝ) {z : Fin d → ℂ} (hz : z ∈ U0 d)
    (i : Fin (d + 1)) (k : ℕ) : DifferentiableAt ℂ (fun z => zC b₀ z i k) z := by
  unfold zC
  split_ifs
  · exact differentiableAt_bC hd b₀ hz _
  all_goals exact differentiableAt_const _

lemma differentiableAt_hornerU {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (J : ℕ) {x : E → ℂ} {z : ℕ → E → ℂ} {top : ℂ} {p : E} (hx : DifferentiableAt ℂ x p)
    (hz : ∀ k, DifferentiableAt ℂ (z k) p) (j : ℕ) :
    DifferentiableAt ℂ (fun q => hornerU J (x q) (fun k => z k q) top j) p := by
  unfold hornerU
  refine DifferentiableAt.add (DifferentiableAt.fun_sum fun k _ => ?_) ?_
  · exact ((hx.pow k).mul_const _).mul (hz _)
  · exact (hx.pow _).mul_const _ |>.mul_const _

/-- **Analyticity**: every true intermediate is complex differentiable on `U0 d`. -/
theorem differentiableOn_uC (hd : 2 ≤ d) (m : ℕ) (b₀ : ℝ) (i : Fin (d + 1)) (j : ℕ) :
    DifferentiableOn ℂ (fun z => uC m b₀ z i j) (U0 d) := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  unfold uC
  split_ifs
  · exact differentiableAt_bC hd b₀ hz _
  · exact differentiableAt_hornerU _ (differentiableAt_xC hd hz i)
      (fun k => differentiableAt_zC hd b₀ hz i k) j

theorem differentiableOn_angFc_U0 (hd : 2 ≤ d) :
    DifferentiableOn ℂ (angFc (lamC d) (k := d)) (U0 d) :=
  (differentiableOn_angFc hd).mono Set.inter_subset_left

/-! #### Bounds on `U0` -/

lemma norm_angFc_U0_le (hd : 2 ≤ d) {z : Fin d → ℂ} (hz : z ∈ U0 d) : ‖angFc (lamC d) z‖ ≤ 12 :=
  (norm_angFc_le hd hz.1).trans (by linarith [Real.pi_le_four])

lemma norm_bC_le (hd : 2 ≤ d) {b₀ : ℝ} (hb0 : 0 ≤ b₀) (hb2 : b₀ ≤ 2) {z : Fin d → ℂ}
    (hz : z ∈ U0 d) (k : ℕ) : ‖bC b₀ z k‖ ≤ 2 * (5 / 4) ^ d := by
  unfold bC
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb0, norm_prod]
  have hp : ∏ j : Fin d, ‖(if (j : ℕ) < k then csech (z j) else 1)‖ ≤ (5 / 4 : ℝ) ^ d := by
    calc ∏ j : Fin d, ‖(if (j : ℕ) < k then csech (z j) else 1)‖
        ≤ ∏ _j : Fin d, (5 / 4 : ℝ) :=
          prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => by
            split_ifs
            · exact norm_csech_le (abs_im_le_of_mem_U0 hd hz j)
            · norm_num
      _ = (5 / 4 : ℝ) ^ d := by rw [prod_const, card_univ, Fintype.card_fin]
  have := prod_nonneg fun j (_ : j ∈ (univ : Finset (Fin d))) =>
    norm_nonneg (if (j : ℕ) < k then csech (z j) else 1)
  gcongr

lemma norm_xC_le (hd : 2 ≤ d) {z : Fin d → ℂ} (hz : z ∈ U0 d) (i : Fin (d + 1)) :
    ‖xC z i‖ ≤ 12 := by
  unfold xC
  split_ifs
  · linarith [norm_lt_three_of_mem_U0 hz ⟨i, by assumption⟩]
  · exact norm_angFc_U0_le hd hz

/-- The uniform bound `MuC d = 2 (5/4)^d e^{12}` on the complex intermediates. -/
def MuC (d : ℕ) : ℝ := 2 * (5 / 4 : ℝ) ^ d * exp 12

lemma one_le_MuC (d : ℕ) : 1 ≤ MuC d := by
  unfold MuC
  have h1 : (1 : ℝ) ≤ (5 / 4 : ℝ) ^ d := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ) ≤ exp 12 := one_le_exp (by norm_num)
  nlinarith

/-- **Uniform bound**: `‖u_{i,j}(z)‖ ≤ MuC d` on `U0 d` for every `j ≤ J`, uniformly in `m`. -/
theorem norm_uC_le (hd : 2 ≤ d) {b₀ : ℝ} (hb0 : 0 ≤ b₀) (hb2 : b₀ ≤ 2) (m : ℕ) {z : Fin d → ℂ}
    (hz : z ∈ U0 d) (i : Fin (d + 1)) {j : ℕ} (hj : j ≤ 2 * m + 1) :
    ‖uC m b₀ z i j‖ ≤ MuC d := by
  have hZ1 : (1 : ℝ) ≤ 2 * (5 / 4 : ℝ) ^ d := by
    have : (1 : ℝ) ≤ (5 / 4 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    linarith
  have he : (1 : ℝ) ≤ exp 12 := one_le_exp (by norm_num)
  unfold uC MuC
  split_ifs
  · have := norm_bC_le hd hb0 hb2 hz (i : ℕ)
    nlinarith
  · have hzb : ∀ k, ‖zC b₀ z i k‖ ≤ 2 * (5 / 4 : ℝ) ^ d := by
      intro k
      unfold zC
      split_ifs
      · exact norm_bC_le hd hb0 hb2 hz _
      all_goals simp; linarith
    have htop : ‖topC i‖ ≤ 2 * (5 / 4 : ℝ) ^ d := by
      unfold topC; split_ifs <;> simp <;> linarith
    refine (norm_hornerU_le (2 * m + 1) (xC z i) (zC b₀ z i) (topC i) hzb htop hj).trans ?_
    gcongr
    exact norm_xC_le hd hz i

end Complex

end CriticalCounting.Walks.HardCore
