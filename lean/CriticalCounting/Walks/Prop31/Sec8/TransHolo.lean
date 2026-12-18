import CriticalCounting.Walks.Prop31.Sec8.TransFC
import CriticalCounting.Walks.Prop31.Sec8.Scalar
import CriticalCounting.Walks.Prop31.FC.Taylor

/-!
# Sec8/TransHolo: Hadamard factorization of a transverse row function (B3 S8.10, analytic part)

Lane L8, sub-task "transverse". Paper (§8, tex 630–636):

> For any fixed analytic row function `T(y,y')` constant when both tuples are constant, we will use
> (eq:transverse). Indeed integrate its derivative in the second argument. The centered child
> difference is controlled by `e` in Lemma 7.1. The derivative along `𝟏` vanishes at neutrality
> and hence factors through the row offsets.

Blueprint B3 S8.10 (proof): `T(y,y') − T(y,y) = Σ_i C_i(y,y')(y'_i − y_i)` with
`C_i = ∫₀¹ ∂_{2,i}T(y, y + t(y' − y)) dt`; `Σ_i C_i` vanishes at `(y_*𝟏, y_*𝟏)` and factors through
the offsets `X = (y − y_*𝟏, y' − y_*𝟏)`.

## Setting
A pair `(y, y')` of `d`-tuples is a point of `ℂ^{d+d}` (`pr2 y y' = Fin.append y y'`), the box is
`[0,2]^{d+d}` (`lo2`, `hi2`). `TransHyp κC κR r M`: `κC` is analytic on an open set containing the
polyrectangle of width `r`, bounded by `M` there, and agrees at real points of the box with the
real row function `κR`, which vanishes on the diagonal (`κR y y = 0`) and on pairs of constant
tuples (`κR (c𝟏) (c'𝟏) = 0`). Both forms of (eq:transverse) are of this type:
`κR = T(y,y') − T(y,y)` and `κR = T(y',y') − T(y,y)` for `T` constant on pairs of constant tuples.

## Construction (all identities are only used at real points of the box)
* `Gc κC i t ζ = Dκ(seg_t ζ)[e_{d+i}]`, `seg_t ζ = (ζ₁, ζ₁ + t(ζ₂ − ζ₁))`, `Cc κC i = ∫₀¹ Gc dt`;
  `kappa_taylor`: `κ(y,y') = Σ_i C_i(y,y') (y'_i − y_i)` (Taylor, L7 `taylor1`, base `(y,y)`).
* `PhiT κC = Dκ(·)[(0,𝟏)]`, `PhiT_qst`: `PhiT(y_*𝟏, y_*𝟏) = 0` (from `κR(c𝟏,c'𝟏) = 0` along the real
  line, which needs `0 < y_* < 2`); `sumC_eq`: `Σ_i C_i = ∫₀¹ PhiT(seg_t ·) dt`;
  `PhiT_taylor`: `PhiT(seg_t ζ) = Σ_l H_l(t, ζ) (seg_t ζ − y_*𝟏)_l`, `H_l = ∫₀¹ DPhi(…)[e_l] ds`.
* Families (`IsCoeffFamily`, L7) with bounds `2M/r` (`Gc_family`) and `d·16M/r²` (`Hf_family`)
  from L7's Cauchy estimates `norm_D1_le`, `norm_D2_le`, on the polyrectangle of width `r/2`.

## Lifted conclusions (with `LiftFC`, inputs `β`-close, `β ≤ r/8`)
* `lift_kappa_eq`: `κ(ỹ,ỹ') = Σ_i C̃_i (ỹ'_i − ỹ_i)` (operator identity, any sign);
* `lift_Cc_le`: `‖C̃_i‖ ≤ K₀(r/2)·2M/r`;
* `lift_sumC_le`: `‖(Σ_i C̃_i) v‖ ≤ 2 K₀(r/2)·16dM/r² · Σ_k E_k(v)`, where
  `E_k(v) = ‖(y_k − y_*)v‖ + ‖(y'_k − y_*)v‖ + ‖(ỹ_k − y_k)v‖ + ‖(ỹ'_k − y'_k)v‖`;
* `kappa_pt_le`: `|κ(y,y')| ≤ (2M/r) Σ_i |y'_i − y_i|` at real points.

Deviation: the analytic hypotheses are stated on `κC` directly (`TransHyp`); for `T = π b` they are
derived in `TransOff.lean` from the holomorphic extension of the chord slopes (S8.3(g)).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Set Real
open CriticalCounting CriticalCounting.AngularLoss CriticalCounting.AngularLoss.Chord

namespace CriticalCounting.Walks.Prop31.Sec8

open Transport FC

variable {d : ℕ}

/-! ### Pairs of tuples as points of `ℂ^{d+d}` -/

/-- Lower box bound `0`. -/
def lo2 (d : ℕ) : Fin (d + d) → ℝ := fun _ => 0
/-- Upper box bound `2`. -/
def hi2 (d : ℕ) : Fin (d + d) → ℝ := fun _ => 2

lemma lo_le_hi2 : ∀ l, lo2 d l ≤ hi2 d l := fun _ => by simp [lo2, hi2]

/-- The real pair `(y, y')` as a point of `ℂ^{d+d}`. -/
def pr2 (y y' : Fin d → ℝ) : Fin (d + d) → ℂ := fun l => ((Fin.append y y' l : ℝ) : ℂ)

@[simp] lemma pr2_left (y y' : Fin d → ℝ) (i : Fin d) :
    pr2 y y' (Fin.castAdd d i) = (y i : ℂ) := by simp only [pr2, Fin.append_left]

@[simp] lemma pr2_right (y y' : Fin d → ℝ) (i : Fin d) :
    pr2 y y' (Fin.natAdd d i) = (y' i : ℂ) := by simp only [pr2, Fin.append_right]

lemma castAdd_ne_natAdd (i j : Fin d) : Fin.castAdd d i ≠ Fin.natAdd d j := by
  intro h
  have h1 := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at h1
  omega

lemma pr2_mem {y y' : Fin d → ℝ} (hy : Box y) (hy' : Box y') {ρ : ℝ} (hρ : 0 ≤ ρ) :
    pr2 y y' ∈ polyRect (lo2 d) (hi2 d) ρ := by
  refine real_mem_polyRect hρ fun l => ?_
  induction l using Fin.addCases with
  | left i => simp only [Fin.append_left, lo2, hi2]; exact hy i
  | right i => simp only [Fin.append_right, lo2, hi2]; exact hy' i

/-- Index map duplicating the first block. -/
def dupIdx (d : ℕ) : Fin (d + d) → Fin (d + d) :=
  Fin.append (fun i => Fin.castAdd d i) (fun i => Fin.castAdd d i)

/-- `(ζ₁, ζ₂) ↦ (ζ₁, ζ₁)`. -/
def dup1 (ζ : Fin (d + d) → ℂ) : Fin (d + d) → ℂ := fun l => ζ (dupIdx d l)

lemma dup1_pr2 (y y' : Fin d → ℝ) : dup1 (pr2 y y') = pr2 y y := by
  funext l
  induction l using Fin.addCases with
  | left i => simp only [dup1, dupIdx, Fin.append_left, pr2_left]
  | right i => simp only [dup1, dupIdx, Fin.append_right, pr2_left, pr2_right]

lemma differentiable_dup1 : Differentiable ℂ (dup1 (d := d)) := by
  unfold dup1; fun_prop

lemma dup1_mem {ρ : ℝ} {ζ : Fin (d + d) → ℂ} (hζ : ζ ∈ polyRect (lo2 d) (hi2 d) ρ) :
    dup1 ζ ∈ polyRect (lo2 d) (hi2 d) ρ := fun l => by
  simpa [dup1, lo2, hi2] using hζ (dupIdx d l)

/-- The Taylor segment `seg_t ζ = (ζ₁, ζ₁ + t(ζ₂ − ζ₁))`. -/
def segT (ζ : Fin (d + d) → ℂ) (t : ℝ) : Fin (d + d) → ℂ := segPt (dup1 ζ) ζ t

lemma segT_mem {ρ : ℝ} {ζ : Fin (d + d) → ℂ} (hζ : ζ ∈ polyRect (lo2 d) (hi2 d) ρ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : segT ζ t ∈ polyRect (lo2 d) (hi2 d) ρ :=
  polyRect_convex_comb (dup1_mem hζ) hζ ht

lemma differentiable_segT (t : ℝ) : Differentiable ℂ (fun ζ : Fin (d + d) → ℂ => segT ζ t) := by
  have := differentiable_dup1 (d := d)
  unfold segT segPt; fun_prop

lemma segT_pr2 (y y' : Fin d → ℝ) (t : ℝ) :
    segT (pr2 y y') t = pr2 y (fun k => y k + t * (y' k - y k)) := by
  funext l
  induction l using Fin.addCases with
  | left i =>
    simp only [segT, segPt, dup1_pr2, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, pr2_left,
      sub_self, smul_zero, add_zero]
  | right i =>
    simp only [segT, segPt, dup1_pr2, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, pr2_right,
      Complex.real_smul]
    push_cast; ring

/-- Second-block unit vectors `e_{d+i}`. -/
def e2 (i : Fin d) : Fin (d + d) → ℂ := Pi.single (Fin.natAdd d i) 1

/-- `(0, 𝟏) = Σ_i e_{d+i}`. -/
def v2 (d : ℕ) : Fin (d + d) → ℂ := ∑ i, e2 i

lemma l1n_single {N : ℕ} (l : Fin N) : l1n (Pi.single l (1 : ℂ)) = 1 := by
  unfold l1n
  rw [Finset.sum_eq_single l (fun m _ hm => by simp [hm]) (by simp)]
  simp

lemma l1n_v2_le : l1n (v2 d) ≤ d := by
  unfold v2 l1n
  calc ∑ l, ‖(∑ i, e2 i) l‖ ≤ ∑ l, ∑ i, ‖e2 i l‖ := by
        refine sum_le_sum fun l _ => ?_
        rw [Finset.sum_apply]; exact norm_sum_le _ _
    _ = ∑ i, l1n (e2 (d := d) i) := by rw [Finset.sum_comm]; rfl
    _ = d := by simp [e2, l1n_single]

lemma sub_dup1_pr2 (y y' : Fin d → ℝ) :
    pr2 y y' - dup1 (pr2 y y') = ∑ i, ((y' i - y i : ℝ) : ℂ) • e2 i := by
  rw [dup1_pr2]
  funext l
  rw [Finset.sum_apply]
  induction l using Fin.addCases with
  | left j =>
    simp only [Pi.sub_apply, pr2_left, sub_self, Pi.smul_apply, e2, smul_eq_mul]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Pi.single_apply, if_neg (castAdd_ne_natAdd j i), mul_zero]
  | right j =>
    simp only [Pi.sub_apply, pr2_right, Pi.smul_apply, e2, smul_eq_mul]
    rw [Finset.sum_eq_single j (fun i _ hij => by
      rw [Pi.single_apply, if_neg (fun h => hij ((Fin.natAdd_inj d).mp h).symm), mul_zero])
      (by simp)]
    simp

/-- The neutral point `(y_*𝟏, y_*𝟏)`. -/
def qst (d : ℕ) : Fin (d + d) → ℂ := pr2 (fun _ => yStar d) (fun _ => yStar d)

lemma yStar_lt_two (hd : 2 ≤ d) : yStar d < 2 := by
  by_contra h
  rw [not_lt] at h
  have h1 : sinh 2 ≤ sinh (yStar d) := Real.sinh_le_sinh.mpr h
  have h2 : (2 : ℝ) ≤ sinh 2 := Real.self_le_sinh_iff.mpr (by norm_num)
  have h3 := sinh_sq_yStar hd
  have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h4 : 1 / ((d : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; exact hd1
  nlinarith

lemma yStar_box (hd : 2 ≤ d) : yStar d ∈ Icc (0 : ℝ) 2 :=
  ⟨(yStar_pos hd).le, (yStar_lt_two hd).le⟩

lemma qst_mem (hd : 2 ≤ d) {ρ : ℝ} (hρ : 0 ≤ ρ) : qst d ∈ polyRect (lo2 d) (hi2 d) ρ :=
  pr2_mem (fun _ => yStar_box hd) (fun _ => yStar_box hd) hρ

/-! ### Transverse row functions -/

/-- Hypotheses on a transverse row function: `κC` analytic and bounded on a tube about the box,
equal to the real formula `κR` at real points, `κR` vanishing on the diagonal and on pairs of
constant tuples. -/
structure TransHyp (κC : (Fin (d + d) → ℂ) → ℂ) (κR : (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (r M : ℝ) : Prop where
  r_pos : 0 < r
  holo : ∃ U, IsOpen U ∧ polyRect (lo2 d) (hi2 d) r ⊆ U ∧ AnalyticOnNhd ℂ κC U
  bound : ∀ ζ ∈ polyRect (lo2 d) (hi2 d) r, ‖κC ζ‖ ≤ M
  real : ∀ y y', Box y → Box y' → κC (pr2 y y') = (κR y y' : ℂ)
  diag : ∀ y, Box y → κR y y = 0
  const : ∀ c c' : ℝ, c ∈ Icc (0 : ℝ) 2 → c' ∈ Icc (0 : ℝ) 2 →
    κR (fun _ => c) (fun _ => c') = 0

/-- Row coefficient family `G_i(t, ζ) = Dκ(seg_t ζ)[e_{d+i}]`. -/
def Gc (κC : (Fin (d + d) → ℂ) → ℂ) (i : Fin d) (t : ℝ) (ζ : Fin (d + d) → ℂ) : ℂ :=
  fderiv ℂ κC (segT ζ t) (e2 i)

/-- `C_i = ∫₀¹ G_i dt`. -/
def Cc (κC : (Fin (d + d) → ℂ) → ℂ) (i : Fin d) (ζ : Fin (d + d) → ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, Gc κC i t ζ

/-- `Φ = Dκ(·)[(0, 𝟏)]`. -/
def PhiT (κC : (Fin (d + d) → ℂ) → ℂ) (η : Fin (d + d) → ℂ) : ℂ := fderiv ℂ κC η (v2 d)

/-- `H_l(t, s, ζ) = DΦ(segPt(q_*, seg_t ζ, s))[e_l]`. -/
def Hf (κC : (Fin (d + d) → ℂ) → ℂ) (l : Fin (d + d)) (t s : ℝ) (ζ : Fin (d + d) → ℂ) : ℂ :=
  fderiv ℂ (PhiT κC) (segPt (qst d) (segT ζ t) s) (Pi.single l 1)

/-- `H_l(t, ζ) = ∫₀¹ H_l(t, s, ζ) ds`. -/
def Hc (κC : (Fin (d + d) → ℂ) → ℂ) (l : Fin (d + d)) (t : ℝ) (ζ : Fin (d + d) → ℂ) : ℂ :=
  ∫ s in (0 : ℝ)..1, Hf κC l t s ζ

/-- The offsets of `seg_t(y, y')` from `y_*`, as affine combinations `α y_k + β y'_k − y_*`. -/
def offT (d : ℕ) (t : ℝ) (y y' : Fin d → ℝ) : Fin (d + d) → ℝ :=
  Fin.append (fun k => 1 * y k + 0 * y' k + -yStar d)
    (fun k => (1 - t) * y k + t * y' k + -yStar d)

lemma segT_sub_qst (y y' : Fin d → ℝ) (t : ℝ) :
    segT (pr2 y y') t - qst d = fun l => (offT d t y y' l : ℂ) := by
  rw [segT_pr2]
  funext l
  induction l using Fin.addCases with
  | left i =>
    simp only [qst, offT, Pi.sub_apply, pr2_left, Fin.append_left]
    push_cast; ring
  | right i =>
    simp only [qst, offT, Pi.sub_apply, pr2_right, Fin.append_right]
    push_cast; ring

/-- Expansion of a directional derivative in the coordinate directions. -/
lemma fderiv_expand (L : (Fin (d + d) → ℂ) →L[ℂ] ℂ) (c : Fin (d + d) → ℂ) :
    L c = ∑ l, c l * L (Pi.single l 1) := by
  have hv : c = ∑ l, c l • Pi.single l (1 : ℂ) := by
    conv_lhs => rw [← Finset.univ_sum_single c]
    refine Finset.sum_congr rfl fun l _ => ?_
    ext j; by_cases h : j = l <;> simp [h]
  conv_lhs => rw [hv]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]

section Analytic

variable {κC : (Fin (d + d) → ℂ) → ℂ} {r M : ℝ} {U : Set (Fin (d + d) → ℂ)}
  (hr : 0 < r) (hU : IsOpen U) (hRU : polyRect (lo2 d) (hi2 d) r ⊆ U)
  (hκ : AnalyticOnNhd ℂ κC U) (hM : ∀ ζ ∈ polyRect (lo2 d) (hi2 d) r, ‖κC ζ‖ ≤ M)
include hr hU hRU hκ hM

lemma Gc_bound (i : Fin d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {ζ : Fin (d + d) → ℂ}
    (hζ : ζ ∈ polyRect (lo2 d) (hi2 d) (r / 2)) : ‖Gc κC i t ζ‖ ≤ 2 * M / r := by
  have h := norm_D1_le hU hκ.differentiableOn (by positivity : 0 < r / 2)
    (by linarith : r / 2 + r / 2 ≤ r) hRU hM (segT_mem hζ ht) (e2 i)
  rw [e2, l1n_single, one_mul] at h
  unfold Gc e2
  rw [show 2 * M / r = M / (r / 2) by field_simp]
  exact h

lemma Gc_cont (i : Fin d) {ζ : Fin (d + d) → ℂ} (hζ : ζ ∈ polyRect (lo2 d) (hi2 d) (r / 2)) :
    ContinuousOn (fun t => Gc κC i t ζ) (Icc 0 1) := by
  have hc : ContinuousOn (fun t => fderiv ℂ κC (segT ζ t)) (Icc 0 1) :=
    hκ.fderiv.continuousOn.comp (continuous_segPt _ _).continuousOn fun t ht =>
      hRU (polyRect_mono (by linarith) (segT_mem hζ ht))
  exact hc.clm_apply continuousOn_const

/-- The row coefficient families are `IsCoeffFamily` on the width `r/2`, bound `2M/r`. -/
lemma Gc_family (i : Fin d) : IsCoeffFamily (lo2 d) (hi2 d) (r / 2) (Gc κC i) (2 * M / r) := by
  refine ⟨fun t ht => ⟨{ζ | segT ζ t ∈ U}, hU.preimage (differentiable_segT t).continuous,
    fun ζ hζ => hRU (polyRect_mono (by linarith) (segT_mem hζ ht)), ?_⟩,
    fun t ht ζ hζ => Gc_bound hr hU hRU hκ hM i ht
      (polyBdry_subset_polyRect (by linarith) lo_le_hi2 hζ),
    fun ζ hζ => Gc_cont hr hU hRU hκ hM i hζ⟩
  exact ((analyticOnNhd_D1 hκ (e2 i)).differentiableOn).comp
    (differentiable_segT t).differentiableOn fun ζ hζ => hζ

lemma Hf_bound (hd : 2 ≤ d) (l : Fin (d + d)) {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) {ζ : Fin (d + d) → ℂ} (hζ : ζ ∈ polyRect (lo2 d) (hi2 d) (r / 2)) :
    ‖Hf κC l t s ζ‖ ≤ d * (16 * M / r ^ 2) := by
  have hy : segPt (qst d) (segT ζ t) s ∈ polyRect (lo2 d) (hi2 d) (r / 2) :=
    polyRect_convex_comb (qst_mem hd (by linarith)) (segT_mem hζ ht) hs
  have h := norm_D2_le hU hκ hr hRU hM hy (Pi.single l 1) (v2 d)
  rw [l1n_single, one_mul] at h
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ (qst_mem hd hr.le))
  refine h.trans (mul_le_mul_of_nonneg_right l1n_v2_le (by positivity))

lemma Hf_cont (hd : 2 ≤ d) (l : Fin (d + d)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {ζ : Fin (d + d) → ℂ} (hζ : ζ ∈ polyRect (lo2 d) (hi2 d) (r / 2)) :
    ContinuousOn (fun s => Hf κC l t s ζ) (Icc 0 1) := by
  have hc : ContinuousOn (fun s => fderiv ℂ (PhiT κC) (segPt (qst d) (segT ζ t) s)) (Icc 0 1) :=
    (analyticOnNhd_D1 hκ (v2 d)).fderiv.continuousOn.comp (continuous_segPt _ _).continuousOn
      fun s hs => hRU (polyRect_mono (by linarith)
        (polyRect_convex_comb (qst_mem hd (by linarith)) (segT_mem hζ ht) hs))
  exact hc.clm_apply continuousOn_const

/-- For fixed `t`, the families `s ↦ H_l(t, s, ·)` are `IsCoeffFamily`, bound `d·16M/r²`. -/
lemma Hf_family (hd : 2 ≤ d) (l : Fin (d + d)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsCoeffFamily (lo2 d) (hi2 d) (r / 2) (fun s ζ => Hf κC l t s ζ) (d * (16 * M / r ^ 2)) := by
  have hmap : ∀ s ∈ Icc (0 : ℝ) 1, ∀ ζ ∈ polyRect (lo2 d) (hi2 d) (r / 2),
      segPt (qst d) (segT ζ t) s ∈ U := fun s hs ζ hζ =>
    hRU (polyRect_mono (by linarith)
      (polyRect_convex_comb (qst_mem hd (by linarith)) (segT_mem hζ ht) hs))
  have hdiff : ∀ s : ℝ, Differentiable ℂ (fun ζ => segPt (qst d) (segT ζ t) s) := by
    intro s
    have := differentiable_segT (d := d) t
    unfold segPt; fun_prop
  refine ⟨fun s hs => ⟨{ζ | segPt (qst d) (segT ζ t) s ∈ U}, hU.preimage (hdiff s).continuous,
    fun ζ hζ => hmap s hs ζ hζ, ?_⟩,
    fun s hs ζ hζ => Hf_bound hr hU hRU hκ hM hd l ht hs
      (polyBdry_subset_polyRect (by linarith) lo_le_hi2 hζ),
    fun ζ hζ => Hf_cont hr hU hRU hκ hM hd l ht hζ⟩
  exact ((analyticOnNhd_D1 (analyticOnNhd_D1 hκ (v2 d)) (Pi.single l 1)).differentiableOn).comp
    (hdiff s).differentiableOn fun ζ hζ => hζ

/-- **Taylor in the second argument** at real points: `κ(y,y') = Σ_i C_i(y,y') (y'_i − y_i)`. -/
lemma kappa_taylor {κR : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    (hreal : ∀ y y', Box y → Box y' → κC (pr2 y y') = (κR y y' : ℂ))
    (hdiag : ∀ y, Box y → κR y y = 0) {y y' : Fin d → ℝ} (hy : Box y) (hy' : Box y') :
    κC (pr2 y y') = ∑ i, Cc κC i (pr2 y y') * ((y' i - y i : ℝ) : ℂ) := by
  have hz := pr2_mem hy hy' (by linarith : (0 : ℝ) ≤ r / 2)
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, segPt (dup1 (pr2 y y')) (pr2 y y') t ∈ U := fun t ht =>
    hRU (polyRect_mono (by linarith) (segT_mem hz ht))
  have h1 := taylor1 hκ hseg
  have e0 : κC (dup1 (pr2 y y')) = 0 := by
    rw [dup1_pr2, hreal y y hy hy, hdiag y hy, Complex.ofReal_zero]
  rw [e0, zero_add, sub_dup1_pr2] at h1
  rw [h1]
  simp only [map_sum, map_smul, smul_eq_mul]
  rw [intervalIntegral.integral_finsetSum fun i _ => by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_const.mul (Gc_cont hr hU hRU hκ hM i hz)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_const_mul, mul_comm]
  rfl

/-- `Σ_i C_i = ∫₀¹ Φ(seg_t ·) dt` on the polyrectangle of width `r/2`. -/
lemma sumC_eq {ζ : Fin (d + d) → ℂ} (hζ : ζ ∈ polyRect (lo2 d) (hi2 d) (r / 2)) :
    ∑ i, Cc κC i ζ = ∫ t in (0 : ℝ)..1, PhiT κC (segT ζ t) := by
  unfold Cc
  rw [← intervalIntegral.integral_finsetSum fun i _ => by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    exact Gc_cont hr hU hRU hκ hM i hζ]
  congr 1
  funext t
  simp only [Gc, PhiT, v2, map_sum]

/-- `Φ(y_*𝟏, y_*𝟏) = 0`: the derivative along `(0,𝟏)` vanishes at neutrality. -/
lemma PhiT_qst (hd : 2 ≤ d) {κR : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    (hreal : ∀ y y', Box y → Box y' → κC (pr2 y y') = (κR y y' : ℂ))
    (hconst : ∀ c c' : ℝ, c ∈ Icc (0 : ℝ) 2 → c' ∈ Icc (0 : ℝ) 2 →
      κR (fun _ => c) (fun _ => c') = 0) :
    PhiT κC (qst d) = 0 := by
  set q := qst d
  have hq : q ∈ U := hRU (qst_mem hd hr.le)
  have hfa : HasFDerivAt κC (fderiv ℂ κC q) q := (hκ q hq).differentiableAt.hasFDerivAt
  have hpath := hasDerivAt_segPt q (q + v2 d) 0
  have hseg0 : segPt q (q + v2 d) 0 = q := by simp [segPt]
  have hfa' : HasFDerivAt κC (fderiv ℂ κC q) (segPt q (q + v2 d) 0) := by rw [hseg0]; exact hfa
  have h1 : HasDerivAt (κC ∘ segPt q (q + v2 d))
      ((fderiv ℂ κC q).restrictScalars ℝ (v2 d)) 0 := by
    have := (hfa'.restrictScalars ℝ).comp_hasDerivAt (0 : ℝ) hpath
    rwa [add_sub_cancel_left] at this
  have hys := yStar_pos hd
  have hy2 := yStar_lt_two hd
  have hev : (κC ∘ segPt q (q + v2 d)) =ᶠ[nhds 0] fun _ => (0 : ℂ) := by
    have hI : Ioo (-yStar d) (2 - yStar d) ∈ nhds (0 : ℝ) := Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [hI] with s hs
    have e : segPt q (q + v2 d) s = pr2 (fun _ => yStar d) (fun _ => yStar d + s) := by
      funext l
      induction l using Fin.addCases with
      | left i =>
        simp only [segPt, q, qst, Pi.add_apply, Pi.smul_apply, pr2_left,
          add_sub_cancel_left, v2, Finset.sum_apply, e2]
        rw [Finset.sum_eq_zero fun j _ => by rw [Pi.single_apply, if_neg (castAdd_ne_natAdd i j)]]
        simp
      | right i =>
        simp only [segPt, q, qst, Pi.add_apply, Pi.smul_apply, pr2_right,
          add_sub_cancel_left, v2, Finset.sum_apply, e2]
        rw [Finset.sum_eq_single i (fun j _ hij => by
          rw [Pi.single_apply, if_neg (fun h => hij ((Fin.natAdd_inj d).mp h).symm)]) (by simp)]
        simp [Complex.real_smul]
    rw [Function.comp_apply, e, hreal _ _ (fun _ => yStar_box hd) (fun _ => ⟨by linarith [hs.1], by linarith [hs.2]⟩),
      hconst _ _ (yStar_box hd) ⟨by linarith [hs.1], by linarith [hs.2]⟩, Complex.ofReal_zero]
  have h2 : HasDerivAt (κC ∘ segPt q (q + v2 d)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq hev
  exact h1.unique h2

/-- **Hadamard factorization of `Φ`** at real points of the segment:
`Φ(seg_t(y,y')) = Σ_l H_l(t, (y,y')) (seg_t(y,y') − y_*𝟏)_l`. -/
lemma PhiT_taylor (hd : 2 ≤ d) {κR : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    (hreal : ∀ y y', Box y → Box y' → κC (pr2 y y') = (κR y y' : ℂ))
    (hconst : ∀ c c' : ℝ, c ∈ Icc (0 : ℝ) 2 → c' ∈ Icc (0 : ℝ) 2 →
      κR (fun _ => c) (fun _ => c') = 0)
    {y y' : Fin d → ℝ} (hy : Box y) (hy' : Box y') {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    PhiT κC (segT (pr2 y y') t) = ∑ l, Hc κC l t (pr2 y y') * (offT d t y y' l : ℂ) := by
  have hz := pr2_mem hy hy' (by linarith : (0 : ℝ) ≤ r / 2)
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, segPt (qst d) (segT (pr2 y y') t) s ∈ U := fun s hs =>
    hRU (polyRect_mono (by linarith)
      (polyRect_convex_comb (qst_mem hd (by linarith)) (segT_mem hz ht) hs))
  have h1 := taylor1 (analyticOnNhd_D1 hκ (v2 d)) hseg
  change PhiT κC (segT (pr2 y y') t) = PhiT κC (qst d) + ∫ s in (0 : ℝ)..1,
    fderiv ℂ (PhiT κC) (segPt (qst d) (segT (pr2 y y') t) s) (segT (pr2 y y') t - qst d) at h1
  rw [PhiT_qst hr hU hRU hκ hM hd hreal hconst, zero_add, segT_sub_qst] at h1
  rw [h1]
  have hexp : (∫ s in (0 : ℝ)..1, fderiv ℂ (PhiT κC) (segPt (qst d) (segT (pr2 y y') t) s)
      (fun l => (offT d t y y' l : ℂ))) =
      ∫ s in (0 : ℝ)..1, ∑ l, (offT d t y y' l : ℂ) * Hf κC l t s (pr2 y y') := by
    congr 1; funext s; exact fderiv_expand _ _
  rw [hexp]
  rw [intervalIntegral.integral_finsetSum fun l _ => by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_const.mul (Hf_cont hr hU hRU hκ hM hd l ht hz)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [intervalIntegral.integral_const_mul, mul_comm]
  rfl

end Analytic

end CriticalCounting.Walks.Prop31.Sec8
