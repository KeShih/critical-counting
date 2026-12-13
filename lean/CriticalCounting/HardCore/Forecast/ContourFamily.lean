import CriticalCounting.HardCore.Forecast.BranchMixed
import CriticalCounting.HardCore.Nonlinear.Iterated
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.MetricSpace.Thickening

/-!
# A uniform stable family from a fixed rectangular contour

A member is one real coordinate of a product Cauchy integral in which a
suffix of the real arguments has been frozen. Moving one more coordinate
changes its resolvent by the normalized real increment times the *new*
resolvent times a bounded multiplier at the *old* coordinate. The multiplier
has modulus at most one on the original contour. Hence the same bound is
valid for all descendants at every depth, without differentiating a real
projection or moving the contour.

The rectangle index N is independent of the graph, the time, the order
and the readout. Its half width is 1/(8 N); N need not equal the number of
physical slots d.

Integration notes (review). Scope: a graph-free analytic construction. For N ≥ 2, M ≥ 0 and each real projection b, `stable` shows that family N d M b is a Triangular.StableFamily for the normalized coordinates z_i = coord N i = 8N·y_i on Cube d, with bound magnitude N d M = ‖(2πi)^{-d}‖·M(8N)^d·perim^d. Its members are y ↦ part b(value N H (cut n a y)), where value is the iterated rectangle Cauchy integral, H is continuous on (∂R_N)^d with |H| ≤ M there, and the coordinates i ≥ n are frozen at an anchor. The family ignores the level index, so the bound holds at every depth. Descent telescopes over coordinates, and the descendant amplitude H(ζ)(ζ_i − x_i)^{-1}/(8N) has modulus ≤ |H| on a contour at distance 1/(8N) from [0,2]. common_family: for 2 ≤ d, open U ⊇ [0,2]^d and any B, one N ≥ 2 depending only on (d,U) is chosen by compactness and is not explicit. With it the family with constant common B = max(B, 8+π) is stable for both b and contains, at every level R, Re/Im of the current angle and of every Gf ∈ AnalyticReadout d U B. This closes the 'StableFamily assumed, not constructed' item of TriangularReadout and ReadoutBudget, including Re/Im, by a different instance than the Cauchy-bound class anticipated there. It applies to U = Uread d (open); ForecastEstimate itself does not require U to be open. Not supplied: any graph quantity. In particular the per-grade bound W of PositiveStack.Frozen for the virtual field is not supplied, and since it is measured in these coordinates the raw field costs carry a factor (8N)². Also not written: the glue to BranchMixed.Mixed (lift values into Cube d via field_mem, then apply PositiveStack.mixed_of_frozen with ℱ = family N d (common B) b, z = coord N, M = magnitude N d (common B)). This is a scalar substitute for the paper's operator Neumann-series Cauchy step, not that argument. There is no cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-contour-family/v2 (sha256 fd594cd0...); rechecked here.
-/

noncomputable section

namespace CriticalCounting.ForecastLayers.Dyadic.Branch.Contour

open Nonlinear
open scoped Interval

variable {d N : ℕ} {M : ℝ}

abbrev Cube (d : ℕ) := {y : Fin d → ℝ // ∀ i, y i ∈ Set.Icc (0 : ℝ) 2}

def size (N : ℕ) : ℝ := 8 * N

def coord (N : ℕ) (i : Fin d) (x : Cube d) : ℝ := size N * x.val i

/-- The first n coordinates of y, followed by the frozen suffix of a. -/
def cut (n : ℕ) (a y : Cube d) : Cube d :=
  ⟨fun i => if i.val < n then y.val i else a.val i, by
    intro i
    change (if i.val < n then y.val i else a.val i) ∈ Set.Icc (0 : ℝ) 2
    split
    · exact y.property i
    · exact a.property i⟩

abbrev Boundary (N d : ℕ) := bdryPi (corner0 N) (corner1 N) d

def kernel (x : Cube d) (ζ : Fin d → ℂ) : ℂ := ∏ i, (ζ i - (x.val i : ℂ))⁻¹

def integrand (H : (Fin d → ℂ) → ℂ) (x : Cube d) (ζ : Fin d → ℂ) : ℂ :=
  H ζ * kernel x ζ

def value (N : ℕ) (H : (Fin d → ℂ) → ℂ) (x : Cube d) : ℂ :=
  ((2 * Real.pi * Complex.I) ^ d)⁻¹ *
    iterRect (corner0 N) (corner1 N) d (integrand H x)

def magnitude (N d : ℕ) (M : ℝ) : ℝ :=
  ‖((2 * Real.pi * Complex.I) ^ d)⁻¹‖ *
    ((M * size N ^ d) * rectPerim (corner0 N) (corner1 N) ^ d)

/-- No cost depends on the depth parameter. -/
def family (N d : ℕ) (M : ℝ) (b : Bool) (_r : ℕ) (f : Cube d → ℝ) : Prop :=
  ∃ (H : (Fin d → ℂ) → ℂ) (n : ℕ) (a : Cube d),
    ContinuousOn H (Boundary N d) ∧ (∀ ζ ∈ Boundary N d, ‖H ζ‖ ≤ M) ∧
    ∀ y, f y = part b (value N H (cut n a y))

theorem size_pos (hN : 2 ≤ N) : 0 < size N := by
  have h : 0 < N := by omega
  unfold size
  positivity

theorem separated (hN : 2 ≤ N) {ζ : Fin d → ℂ} (hζ : ζ ∈ Boundary N d) (x : Cube d)
    (i : Fin d) : ζ i - (x.val i : ℂ) ≠ 0 := by
  have he := etaD_pos hN
  have h := hζ i (Set.mem_univ _)
  have hx := x.property i
  intro heq
  rw [sub_eq_zero] at heq
  rw [heq] at h
  rcases h with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;>
    simp only [corner0, corner1, Complex.ofReal_re, Complex.ofReal_im] at h <;>
    linarith [hx.1, hx.2]

theorem continuous_kernel (hN : 2 ≤ N) (x : Cube d) :
    ContinuousOn (kernel x) (Boundary N d) := by
  unfold kernel
  apply continuousOn_finsetProd
  intro i _
  exact ((continuous_apply i).continuousOn.fun_sub continuousOn_const).inv₀
    fun _ hζ => separated hN hζ x i

theorem value_bound (hN : 2 ≤ N) (H : (Fin d → ℂ) → ℂ)
    (hH : ∀ ζ ∈ Boundary N d, ‖H ζ‖ ≤ M) (x : Cube d) :
    ‖value N H x‖ ≤ magnitude N d M := by
  unfold value magnitude
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply norm_iterRect_le
  intro ζ hζ
  have hM := (norm_nonneg _).trans (hH ζ hζ)
  unfold integrand kernel
  rw [norm_mul, norm_prod]
  refine mul_le_mul (hH ζ hζ) ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _) hM
  calc
    _ ≤ ∏ _i : Fin d, size N := Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      (fun i _ => norm_inv_sub_le hN (hζ i (Set.mem_univ _)) (x.property i))
    _ = _ := by simp

/-- The new contour amplitude uses only the old (anchor) coordinate. -/
def shift (N : ℕ) (H : (Fin d → ℂ) → ℂ) (a : Cube d) (i : Fin d) (ζ : Fin d → ℂ) : ℂ :=
  H ζ * ((ζ i - (a.val i : ℂ))⁻¹ / (size N : ℂ))

theorem shift_bound (hN : 2 ≤ N) (H : (Fin d → ℂ) → ℂ) (a : Cube d) (i : Fin d)
    {ζ : Fin d → ℂ} (hζ : ζ ∈ Boundary N d) :
    ‖shift N H a i ζ‖ ≤ ‖H ζ‖ := by
  unfold shift
  rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (size_pos hN)]
  exact mul_le_of_le_one_right (norm_nonneg _) ((div_le_one (size_pos hN)).mpr
    (norm_inv_sub_le hN (hζ i (Set.mem_univ _)) (a.property i)))

theorem continuous_shift (hN : 2 ≤ N) {H : (Fin d → ℂ) → ℂ}
    (hH : ContinuousOn H (Boundary N d)) (a : Cube d) (i : Fin d) :
    ContinuousOn (shift N H a i) (Boundary N d) := by
  unfold shift
  exact hH.mul (((continuous_apply i).continuousOn.fun_sub continuousOn_const).inv₀
    (fun _ hζ => separated hN hζ a i) |>.div_const _)

theorem integrand_step (hN : 2 ≤ N) (H : (Fin d → ℂ) → ℂ) (a y : Cube d)
    (i : Fin d) (he : ∀ j ≠ i, y.val j = a.val j)
    {ζ : Fin d → ℂ} (hζ : ζ ∈ Boundary N d) :
    integrand H y ζ - integrand H a ζ =
      ((coord N i y - coord N i a : ℝ) : ℂ) * integrand (shift N H a i) y ζ := by
  have hy := separated hN hζ y i
  have ha := separated hN hζ a i
  have hp : (size N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (size_pos hN).ne'
  have heq : (∏ j ∈ Finset.univ.erase i, (ζ j - (y.val j : ℂ))⁻¹) =
      ∏ j ∈ Finset.univ.erase i, (ζ j - (a.val j : ℂ))⁻¹ :=
    Finset.prod_congr rfl fun j hj => by rw [he j (Finset.mem_erase.mp hj).1]
  unfold integrand kernel shift coord
  rw [← Finset.mul_prod_erase _ (fun j => (ζ j - (y.val j : ℂ))⁻¹) (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => (ζ j - (a.val j : ℂ))⁻¹) (Finset.mem_univ i), heq]
  push_cast
  field_simp
  ring

theorem value_step (hN : 2 ≤ N) {H : (Fin d → ℂ) → ℂ}
    (hH : ContinuousOn H (Boundary N d)) (a y : Cube d) (i : Fin d)
    (he : ∀ j ≠ i, y.val j = a.val j) :
    value N H y - value N H a =
      ((coord N i y - coord N i a : ℝ) : ℂ) * value N (shift N H a i) y := by
  have hc (u : Cube d) : ContinuousOn (integrand H u) (Boundary N d) :=
    hH.mul (continuous_kernel hN u)
  have heq : iterRect (corner0 N) (corner1 N) d
      (fun ζ => integrand H y ζ - integrand H a ζ) =
      iterRect (corner0 N) (corner1 N) d (fun ζ =>
        ((coord N i y - coord N i a : ℝ) : ℂ) * integrand (shift N H a i) y ζ) :=
    iterRect_congr fun _ hζ => integrand_step hN H a y i he hζ
  unfold value
  rw [← mul_sub, ← iterRect_sub (hc y) (hc a), heq, iterRect_const_mul, mul_left_comm]

/-- Inactive coordinates have a zero descendant. -/
def nextH (N : ℕ) (H : (Fin d → ℂ) → ℂ) (n : ℕ) (a : Cube d) (i : Fin d) :
    (Fin d → ℂ) → ℂ := if i.val < n then shift N H a i else fun _ => 0

theorem real_step (b : Bool) (z w : ℂ) (r : ℝ) (h : z = r * w) :
    part b z = r * part b w := by
  subst z
  cases b <;> simp [part]

theorem part_sub (b : Bool) (z w : ℂ) : part b (z - w) = part b z - part b w := by
  cases b <;> rfl

theorem cut_finish (n : ℕ) (a x y : Cube d) :
    cut (min n d) (cut n a x) y = cut n a y := by
  apply Subtype.ext
  funext j
  by_cases hj : j.val < n <;> simp [cut, hj]

theorem cut_step (hN : 2 ≤ N) {H : (Fin d → ℂ) → ℂ}
    (hH : ContinuousOn H (Boundary N d)) (b : Bool) (n : ℕ) (a x y : Cube d) (i : Fin d) :
    let z := cut n a x
    part b (value N H (cut (min n (i.val+1)) z y)) -
        part b (value N H (cut (min n i.val) z y)) =
      (coord N i y - coord N i x) *
        part b (value N (nextH N H n x i) (cut (min n (i.val+1)) z y)) := by
  intro z
  by_cases hi : i.val < n
  · rw [← part_sub, nextH, if_pos hi]
    apply real_step
    let v := cut (min n i.val) z y
    let w := cut (min n (i.val+1)) z y
    have hne : ∀ j ≠ i, w.val j = v.val j := by
      intro j hji
      have hval : j.val ≠ i.val := fun h => hji (Fin.ext h)
      have hl : (j.val < min n (i.val+1)) ↔ (j.val < min n i.val) := by omega
      simp only [v, w, cut, hl]
    have ha : v.val i = x.val i := by simp [v, z, cut, hi]
    have hy : w.val i = y.val i := by simp [w, cut, hi]
    have hs : shift N H v i = shift N H x i := by funext ζ; simp only [shift, ha]
    have h := value_step hN hH v w i hne
    rw [hs] at h
    simp only [coord, ha, hy] at h
    exact h
  · have ht : n ≤ i.val := le_of_not_gt hi
    rw [min_eq_left (ht.trans (Nat.le_succ _)), min_eq_left ht, nextH, if_neg hi, sub_self]
    have hz : ∀ w : Cube d, value N (fun _ => 0) w = 0 := by
      intro w
      have he : integrand (fun _ => 0) w = (fun _ => 0) := by
        funext ζ
        simp [integrand]
      rw [value, he, iterRect_zero_fun, mul_zero]
    rw [hz, part_zero, mul_zero]

theorem stable (hN : 2 ≤ N) (hM : 0 ≤ M) (b : Bool) :
    Triangular.StableFamily Finset.univ (coord N) (family N d M b) (magnitude N d M) := by
  constructor
  · rintro _ f ⟨H,n,a,_,hH,hf⟩ y
    rw [hf]
    exact (abs_part b _).trans (value_bound hN H hH _)
  · rintro r f ⟨H,n,a,hc,hH,hf⟩ x
    let z := cut n a x
    refine ⟨fun i y => part b (value N (nextH N H n x i) (cut (min n (i.val+1)) z y)),
      ?_, ?_⟩
    · intro i _
      refine ⟨nextH N H n x i, min n (i.val+1), z, ?_, ?_, fun _ => rfl⟩
      · unfold nextH
        split
        · exact continuous_shift hN hc x i
        · exact continuousOn_const
      · intro ζ hζ
        unfold nextH
        split
        · exact (shift_bound hN H x i hζ).trans (hH ζ hζ)
        · simpa using hM
    · intro y
      let F := fun j : ℕ => part b (value N H (cut (min n j) z y))
      have ht : (∑ i : Fin d, (F (i.val+1) - F i.val)) = F d - F 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun j => F (j+1) - F j), Finset.sum_range_sub]
      have hf₀ : F 0 = f x := by
        have he : cut (min n 0) z y = z := by
          apply Subtype.ext
          funext j
          simp [cut]
        unfold F
        rw [he, hf]
      have hf₁ : F d = f y := by
        unfold F z
        rw [cut_finish, hf]
      rw [hf₀, hf₁] at ht
      rw [← sub_eq_iff_eq_add', ← ht]
      exact Finset.sum_congr rfl fun i _ => cut_step hN hc b n a x y i

/-- A common contour in the given open product domain. -/
def Inside (N : ℕ) (d : ℕ) (U : Set (Fin d → ℂ)) : Prop :=
  ∃ T : Set ℂ, IsOpen T ∧
    [[(corner0 N).re, (corner1 N).re]] ×ℂ [[(corner0 N).im, (corner1 N).im]] ⊆ T ∧
    (Set.univ.pi fun _ : Fin d => T) ⊆ U

theorem analytic_member (hN : 2 ≤ N) {U : Set (Fin d → ℂ)} (hi : Inside N d U)
    {F : (Fin d → ℂ) → ℂ} (hF : DifferentiableOn ℂ F U) (hb : ∀ ζ ∈ U, ‖F ζ‖ ≤ M)
    (b : Bool) (R : ℕ) :
    family N d M b R (fun x => part b (F (fun i => (x.val i : ℂ)))) := by
  obtain ⟨T,ho,hr,ht⟩ := hi
  have hbdy : Boundary N d ⊆ U := fun _ hζ =>
    ht (fun i _ => hr (rectBdry_subset (hζ i (Set.mem_univ i))))
  let a : Cube d := ⟨fun _ => 0, fun _ => ⟨le_rfl, by norm_num⟩⟩
  refine ⟨F,d,a,hF.continuousOn.mono hbdy, fun ζ hζ => hb ζ (hbdy hζ), ?_⟩
  intro y
  have hf : cut d a y = y := by
    apply Subtype.ext
    funext i
    exact if_pos i.isLt
  rw [hf]
  have hη := etaD_pos hN
  have hc := iterRect_cauchy ho hr (hF.mono ht) (y := fun i => (y.val i : ℂ))
    (fun i => by
      have hy := y.property i
      simp only [corner0, corner1, Complex.ofReal_re, Complex.ofReal_im]
      refine ⟨by linarith [hy.1], by linarith [hy.2], by linarith, by linarith⟩)
  unfold value integrand kernel
  rw [hc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (by simp [Real.pi_ne_zero])), one_mul]

/-- A compactness argument selects one rectangle for an open neighborhood
of the entire real cube, not for a single activation vertex. -/
theorem exists_inside {U : Set (Fin d → ℂ)} (ho : IsOpen U)
    (hu : ∀ y : Fin d → ℝ, (∀ i, y i ∈ Set.Icc (0 : ℝ) 2) → (fun i => (y i : ℂ)) ∈ U) :
    ∃ N, 2 ≤ N ∧ Inside N d U := by
  let J : Set ℂ := Complex.ofReal '' Set.Icc (0 : ℝ) 2
  let Q : Set (Fin d → ℂ) := Set.univ.pi fun _ => J
  have hc : IsCompact Q := isCompact_univ_pi fun _ =>
    isCompact_Icc.image Complex.continuous_ofReal
  have hq : Q ⊆ U := by
    intro ζ hζ
    have he : ∀ i, ∃ y ∈ Set.Icc (0 : ℝ) 2, (y : ℂ) = ζ i := fun i => hζ i (Set.mem_univ _)
    choose y hy hval using he
    exact (funext hval : (fun i => (y i : ℂ)) = ζ) ▸ hu y hy
  obtain ⟨δ,hδ,hδU⟩ := hc.exists_thickening_subset_open ho hq
  obtain ⟨N,hN⟩ := exists_nat_gt (max 2 (1 / δ))
  have h2 : (2 : ℝ) < N := (le_max_left _ _).trans_lt hN
  have hn : 2 ≤ N := by exact_mod_cast h2.le
  have he : etaD N < δ := by
    have h : 1 < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp ((le_max_right _ _).trans_lt hN)
    unfold etaD
    rw [div_lt_iff₀ (by linarith : 0 < (4 : ℝ) * N)]
    nlinarith
  refine ⟨N,hn,Metric.thickening δ J, Metric.isOpen_thickening, ?_, ?_⟩
  · intro z hz
    have hp := etaD_pos hn
    rw [Complex.mem_reProdIm] at hz
    simp only [corner0, corner1] at hz
    rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith), Set.mem_Icc,
      Set.mem_Icc] at hz
    let y := max 0 (min 2 z.re)
    have hy : y ∈ Set.Icc (0 : ℝ) 2 :=
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    refine Metric.mem_thickening_iff.mpr ⟨(y : ℂ), ⟨y,hy,rfl⟩, ?_⟩
    rw [dist_eq_norm]
    apply lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _)
    rw [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
    have hy' : |z.re - y| ≤ etaD N / 2 := by
      rw [abs_le]
      unfold y
      cases le_total z.re 2 with
      | inl hr =>
        rw [min_eq_right hr]
        cases le_total (0 : ℝ) z.re with
        | inl hl => rw [max_eq_right hl]; constructor <;> linarith
        | inr hl => rw [max_eq_left hl]; constructor <;> linarith [hz.1.1]
      | inr hr =>
        rw [min_eq_left hr, max_eq_right (by norm_num : (0 : ℝ) ≤ 2)]
        constructor <;> linarith [hz.1.2]
    have hi : |z.im| ≤ etaD N / 2 := abs_le.mpr hz.2
    linarith
  · intro ζ hζ
    have he : ∀ i, ∃ x ∈ J, dist (ζ i) x < δ :=
      fun i => Metric.mem_thickening_iff.mp (hζ i (Set.mem_univ _))
    choose w hw hd using he
    exact hδU (Metric.mem_thickening_iff.mpr ⟨w, fun i _ => hw i, (dist_pi_lt_iff hδ).mpr hd⟩)

def common (B : ℝ) : ℝ := max B (8 + Real.pi)

/-- Uniform in the readout, real projection and depth. The family constant
includes the rectangular perimeter, not a circular contour constant. -/
theorem common_family (hd : 2 ≤ d) {U : Set (Fin d → ℂ)} (ho : IsOpen U)
    (hu : ∀ y : Fin d → ℝ, (∀ i, y i ∈ Set.Icc (0 : ℝ) 2) → (fun i => (y i : ℂ)) ∈ U)
    (B : ℝ) :
    ∃ N, 2 ≤ N ∧ ∀ b,
      Triangular.StableFamily Finset.univ (coord N) (family N d (common B) b)
        (magnitude N d (common B)) ∧
      (∀ R, family N d (common B) b R
        (fun x => part b (angF (lamC d) x.val : ℂ))) ∧
      (∀ Gf ∈ AnalyticReadout d U B, ∀ R, family N d (common B) b R
        (fun x => part b (Gf (fun i => (x.val i : ℂ))))) := by
  obtain ⟨N,hN,hI⟩ := exists_inside (ho.inter (isOpen_stripPi d (etaD d)))
    (fun y hy => ⟨hu y hy, ofReal_mem_stripPi (etaD_pos hd) y⟩)
  have hm : 0 ≤ common B := (show (0 : ℝ) ≤ 8 + Real.pi by positivity).trans (le_max_right _ _)
  refine ⟨N,hN,fun b => ⟨stable hN hm b, ?_, ?_⟩⟩
  · intro R
    have h := analytic_member hN hI ((differentiableOn_angFc hd).mono Set.inter_subset_right)
      (M := common B) (fun _ hζ => (norm_angFc_le hd hζ.2).trans (le_max_right _ _)) b R
    simp only [angFc_ofReal] at h
    exact h
  · intro Gf hGf R
    exact analytic_member hN hI (hGf.1.mono Set.inter_subset_left)
      (fun ζ hζ => (hGf.2 ζ hζ.1).trans (le_max_left _ _)) b R

end CriticalCounting.ForecastLayers.Dyadic.Branch.Contour
