import CritFPTAS.SCSparseEmitDefs

/-!
# SPARSE-EMIT node [S16-S17-LOCAL] `s16_s17_local` (PROVED)

Proves `S16S17LocalStmt` (`SCSparseEmitDefs.lean`, `proof/sparse.md:243–268`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCSparseEmit
namespace N

open Finset SCSparse

section Helpers

private theorem complex_norm_le_abs_re_add_abs_im (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := by
  have hz : (z.re : ℂ) + (z.im : ℂ) * Complex.I = z := Complex.re_add_im z
  calc ‖z‖ = ‖(z.re : ℂ) + (z.im : ℂ) * Complex.I‖ := by rw [hz]
    _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |z.re| + |z.im| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]

private theorem complex_norm_of_im_zero_re_pos {z : ℂ} (him : z.im = 0) (hre : 0 < z.re) :
    ‖z‖ = z.re := by
  have hz : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [him])
  calc ‖z‖ = ‖(z.re : ℂ)‖ := congrArg norm hz
    _ = z.re := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hre]

private theorem sum_weight_exp_pos {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
    (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (g : Ω → ℝ) :
    0 < ∑ ω, w ω * Real.exp (g ω) := by
  have hj := convexOn_exp.map_sum_le (fun ω _ => hw0 ω) hw1 (fun _ _ => Set.mem_univ _) (p := g)
  simp only [smul_eq_mul] at hj
  exact lt_of_lt_of_le (Real.exp_pos _) hj

private theorem exp_add_le_half_sum_sq (a b : ℝ) :
    Real.exp (a + b) ≤ (Real.exp (2 * a) + Real.exp (2 * b)) / 2 := by
  rw [Real.exp_add]
  have h1 : Real.exp (2 * a) = Real.exp a ^ 2 := by rw [← Real.exp_nat_mul]; push_cast; rfl
  have h2 : Real.exp (2 * b) = Real.exp b ^ 2 := by rw [← Real.exp_nat_mul]; push_cast; rfl
  rw [h1, h2]
  nlinarith [sq_nonneg (Real.exp a - Real.exp b)]

private theorem logSeg_pert_sub_eq {V : Type*} [DecidableEq V] {t R b : ℕ} {β : Type*}
    (Y' : Finset V) (F : (V → ℂ) → ℂ) (u : V → ℝ) (own : V → ℕ) (N : V → V → ℝ)
    (hN : ∀ i j, N i j = N j i)
    (Y0 : V → Bool → (Fin R → β) → ℝ) (Rvec : Fin b → V → Bool → (Fin R → β) → ℝ)
    (v : Fin b → ℂ) (p : (Fin t → Bool) × (Fin (t + R) → β)) :
    SCSparse.logSeg F Y' (SCSparse.cl u) (evalPert own Y0 Rvec v p) -
      SCSparse.logSeg F Y' (SCSparse.cl u) (SCSparse.cl (evalEmit own Y0 p)) =
    (∑ a : Fin b, v a *
      ∑ i ∈ Y', SCSparse.gradLog F i (SCSparse.cl u) *
        (emitDiff own u Y0 Rvec (some a) p i : ℂ)) +
    (∑ a : Fin b, v a *
      ((∑ i ∈ Y', ∑ j ∈ Y',
        emitDiff own u Y0 Rvec none p i * N i j * emitDiff own u Y0 Rvec (some a) p j : ℝ) : ℂ)) +
    (1 / 2 : ℂ) * (∑ a : Fin b, ∑ b' : Fin b, (v a * v b') *
      ((∑ i ∈ Y', ∑ j ∈ Y',
        emitDiff own u Y0 Rvec (some a) p i * N i j *
          emitDiff own u Y0 Rvec (some b') p j : ℝ) : ℂ)) +
    (SCSparse.remQ F Y' (SCSparse.cl u) N (evalPert own Y0 Rvec v p) -
      SCSparse.remQ F Y' (SCSparse.cl u) N (SCSparse.cl (evalEmit own Y0 p))) := by
  let y : V → ℂ := evalPert own Y0 Rvec v p
  let x : V → ℝ := evalEmit own Y0 p
  let μ : V → ℂ := fun i => SCSparse.gradLog F i (SCSparse.cl u)
  let d0 : V → ℝ := fun i => emitDiff own u Y0 Rvec none p i
  let da : Fin b → V → ℝ := fun a i => emitDiff own u Y0 Rvec (some a) p i
  let Δ : V → ℂ := fun i => ∑ a : Fin b, v a * (da a i : ℂ)
  have hx_sub : ∀ i, SCSparse.cl x i - SCSparse.cl u i = (d0 i : ℂ) := fun i => by
    simp only [SCSparse.cl, d0, emitDiff, x]; push_cast; ring
  have hy_sub : ∀ i, y i - SCSparse.cl u i = (d0 i : ℂ) + Δ i := fun i => by
    simp only [y, evalPert, SCSparse.cl, d0, Δ, da, emitDiff]; push_cast; ring
  have hlin :
      (∑ i ∈ Y', μ i * (y i - SCSparse.cl u i)) -
        (∑ i ∈ Y', μ i * (SCSparse.cl x i - SCSparse.cl u i)) =
      ∑ a : Fin b, v a * ∑ i ∈ Y', μ i * (da a i : ℂ) := by
    rw [← Finset.sum_sub_distrib]
    have hstep : ∑ i ∈ Y', (μ i * (y i - SCSparse.cl u i) -
        μ i * (SCSparse.cl x i - SCSparse.cl u i)) =
        ∑ i ∈ Y', ∑ a : Fin b, v a * (μ i * (da a i : ℂ)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hy_sub i, hx_sub i]
      have : μ i * ((d0 i : ℂ) + Δ i) - μ i * (d0 i : ℂ) = μ i * Δ i := by ring
      rw [this, show Δ i = ∑ a : Fin b, v a * (da a i : ℂ) from rfl, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [hstep, Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
  have hQ1 :
      ∑ i ∈ Y', ∑ j ∈ Y', (N i j : ℂ) * (d0 i : ℂ) * Δ j =
      ∑ a : Fin b, v a *
        ((∑ i ∈ Y', ∑ j ∈ Y', d0 i * N i j * da a j : ℝ) : ℂ) := by
    have h1 : ∑ i ∈ Y', ∑ j ∈ Y', (N i j : ℂ) * (d0 i : ℂ) * Δ j =
        ∑ i ∈ Y', ∑ j ∈ Y', ∑ a : Fin b, v a * ((d0 i : ℂ) * (N i j : ℂ) * (da a j : ℂ)) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [Δ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [h1]
    have h2 : ∑ i ∈ Y', ∑ j ∈ Y', ∑ a : Fin b, v a * ((d0 i : ℂ) * (N i j : ℂ) * (da a j : ℂ)) =
        ∑ a : Fin b, ∑ i ∈ Y', ∑ j ∈ Y', v a * ((d0 i : ℂ) * (N i j : ℂ) * (da a j : ℂ)) := by
      trans ∑ i ∈ Y', ∑ a : Fin b, ∑ j ∈ Y', v a * ((d0 i : ℂ) * (N i j : ℂ) * (da a j : ℂ))
      · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      · exact Finset.sum_comm
    rw [h2]
    refine Finset.sum_congr rfl fun a _ => ?_
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  have hQ2 :
      ∑ i ∈ Y', ∑ j ∈ Y', (N i j : ℂ) * Δ i * (d0 j : ℂ) =
      ∑ i ∈ Y', ∑ j ∈ Y', (N i j : ℂ) * (d0 i : ℂ) * Δ j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hN j i]; ring
  have hQ3 :
      ∑ i ∈ Y', ∑ j ∈ Y', (N i j : ℂ) * Δ i * Δ j =
      ∑ a : Fin b, ∑ b' : Fin b, (v a * v b') *
        ((∑ i ∈ Y', ∑ j ∈ Y', da a i * N i j * da b' j : ℝ) : ℂ) := by
    have h1 : ∑ i ∈ Y', ∑ j ∈ Y', (N i j : ℂ) * Δ i * Δ j =
        ∑ i ∈ Y', ∑ j ∈ Y', ∑ a : Fin b, ∑ b' : Fin b,
          (v a * v b') * ((da a i : ℂ) * (N i j : ℂ) * (da b' j : ℂ)) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [show Δ i = ∑ a : Fin b, v a * (da a i : ℂ) from rfl,
        show Δ j = ∑ b' : Fin b, v b' * (da b' j : ℂ) from rfl,
        mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b' _ => by ring
    rw [h1]
    have h2 :
        ∑ i ∈ Y', ∑ j ∈ Y', ∑ a : Fin b, ∑ b' : Fin b,
          (v a * v b') * ((da a i : ℂ) * (N i j : ℂ) * (da b' j : ℂ)) =
        ∑ a : Fin b, ∑ b' : Fin b, ∑ i ∈ Y', ∑ j ∈ Y',
          (v a * v b') * ((da a i : ℂ) * (N i j : ℂ) * (da b' j : ℂ)) := by
      trans ∑ i ∈ Y', ∑ a : Fin b, ∑ j ∈ Y', ∑ b' : Fin b,
          (v a * v b') * ((da a i : ℂ) * (N i j : ℂ) * (da b' j : ℂ))
      · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      trans ∑ a : Fin b, ∑ i ∈ Y', ∑ j ∈ Y', ∑ b' : Fin b,
          (v a * v b') * ((da a i : ℂ) * (N i j : ℂ) * (da b' j : ℂ))
      · exact Finset.sum_comm
      refine Finset.sum_congr rfl fun a _ => ?_
      trans ∑ i ∈ Y', ∑ b' : Fin b, ∑ j ∈ Y',
          (v a * v b') * ((da a i : ℂ) * (N i j : ℂ) * (da b' j : ℂ))
      · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      · exact Finset.sum_comm
    rw [h2]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b' _ => ?_
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  have hquad :
      (∑ i ∈ Y', ∑ j ∈ Y', (N i j : ℂ) * (y i - SCSparse.cl u i) * (y j - SCSparse.cl u j)) -
        (∑ i ∈ Y', ∑ j ∈ Y',
          (N i j : ℂ) * (SCSparse.cl x i - SCSparse.cl u i) *
            (SCSparse.cl x j - SCSparse.cl u j)) =
      2 * (∑ a : Fin b, v a *
            ((∑ i ∈ Y', ∑ j ∈ Y', d0 i * N i j * da a j : ℝ) : ℂ)) +
        ∑ a : Fin b, ∑ b' : Fin b, (v a * v b') *
          ((∑ i ∈ Y', ∑ j ∈ Y', da a i * N i j * da b' j : ℝ) : ℂ) := by
    rw [← Finset.sum_sub_distrib]
    have hsplit :
        ∑ i ∈ Y',
          ((∑ j ∈ Y', (N i j : ℂ) * (y i - SCSparse.cl u i) * (y j - SCSparse.cl u j)) -
            ∑ j ∈ Y', (N i j : ℂ) * (SCSparse.cl x i - SCSparse.cl u i) *
              (SCSparse.cl x j - SCSparse.cl u j)) =
        (∑ i ∈ Y', ∑ j ∈ Y', (N i j : ℂ) * (d0 i : ℂ) * Δ j) +
        (∑ i ∈ Y', ∑ j ∈ Y', (N i j : ℂ) * Δ i * (d0 j : ℂ)) +
        (∑ i ∈ Y', ∑ j ∈ Y', (N i j : ℂ) * Δ i * Δ j) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hy_sub i, hy_sub j, hx_sub i, hx_sub j]; ring
    rw [hsplit, hQ2, hQ1, hQ3]; ring
  have hrem_id :
      SCSparse.logSeg F Y' (SCSparse.cl u) y -
        SCSparse.logSeg F Y' (SCSparse.cl u) (SCSparse.cl x) =
      ((∑ i ∈ Y', μ i * (y i - SCSparse.cl u i)) -
        (∑ i ∈ Y', μ i * (SCSparse.cl x i - SCSparse.cl u i))) +
      (1 / 2 : ℂ) *
        ((∑ i ∈ Y', ∑ j ∈ Y', (N i j : ℂ) * (y i - SCSparse.cl u i) * (y j - SCSparse.cl u j)) -
          (∑ i ∈ Y', ∑ j ∈ Y',
            (N i j : ℂ) * (SCSparse.cl x i - SCSparse.cl u i) *
              (SCSparse.cl x j - SCSparse.cl u j))) +
      (SCSparse.remQ F Y' (SCSparse.cl u) N y -
        SCSparse.remQ F Y' (SCSparse.cl u) N (SCSparse.cl x)) := by
    unfold SCSparse.remQ; dsimp only [μ]; ring
  change SCSparse.logSeg F Y' (SCSparse.cl u) y -
      SCSparse.logSeg F Y' (SCSparse.cl u) (SCSparse.cl x) = _
  rw [hrem_id, hlin, hquad]
  ring

end Helpers

section Degree

variable {d : ℕ} (hd : 2 ≤ d)
include hd

/-- Pointwise `(S16)` and `(S17)` at one observation with constants before inputs (`proof/sparse.md:243–268`). -/
theorem s16_s17_local_proof (hMom : EmitLinQuadMomStmt d) (hRem : LogSegRemDiffStmt)
    (hExp : AbsSumExpMomStmt) : S16S17LocalStmt d := by
  obtain ⟨hExp1, hExp2, hExp3, hExp4⟩ := hExp
  intro b R m_cap τ C5 C6 C15 M hτ hC5 hC6 hC15 hM
  -- Constants depending only on `d, b, R, m_cap, τ, C5, C6, C15, M`
  let K1L : ℝ := emitK1Lin d R m_cap M
  let K0Q : ℝ := emitK0Quad R M C6 C15
  let K1Q : ℝ := emitK1Quad d R m_cap M C6
  let K1M : ℝ := max K1L K1Q
  let K : ℕ := 3 * b + b * b
  let Ddet : ℝ := C5 * (1 + τ) * ((b : ℝ) * M)
  let Cterm : ℝ → ℝ := fun r => Real.log 2 + r * K0Q + r ^ 2 * K1M
  let c_v : ℝ := min 1 (τ / ((b : ℝ) * M + 1))
  let C_T : ℝ → ℝ := fun h => Cterm ((K : ℝ) * h) + h * Ddet
  let C_f : ℝ → ℝ := fun h => |h| * (C5 + 2 * K0Q) + 4 * h ^ 2 * K1M
  let C0 : ℝ := C15 + (1 / 2) * K0Q + C5
  let C_tilt : ℝ → ℝ := fun h => (C_f 2 + 2 * C0 + C_T (2 * h)) / 2
  let C_17 : ℝ := C_tilt 1
  -- Nonnegativity and positivity of constants
  have hK1L0 : 0 ≤ K1L := by dsimp only [K1L, emitK1Lin]; positivity
  have hK0Q0 : 0 ≤ K0Q := by dsimp only [K0Q, emitK0Quad]; positivity
  have hK1Q0 : 0 ≤ K1Q := by dsimp only [K1Q, emitK1Quad]; positivity
  have hK1M0 : 0 ≤ K1M := le_trans hK1L0 (le_max_left _ _)
  have hC15_le_K0Q : C15 ≤ K0Q := by
    dsimp only [K0Q, emitK0Quad]
    have : 0 ≤ 16 * ((R : ℝ) + 1) * (max 1 M) ^ 2 * C6 := by positivity
    linarith
  have hDdet0 : 0 ≤ Ddet := by dsimp only [Ddet]; positivity
  have hlog2_0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hCterm0 : ∀ r : ℝ, 0 ≤ r → 0 ≤ Cterm r := fun r hr => by
    dsimp only [Cterm]; positivity
  have hCT0 : ∀ h : ℝ, 0 ≤ h → 0 ≤ C_T h := fun h hh => by
    dsimp only [C_T]
    have h1 := hCterm0 ((K : ℝ) * h) (mul_nonneg (Nat.cast_nonneg K) hh)
    have h2 := mul_nonneg hh hDdet0
    linarith
  have hCf0 : ∀ h : ℝ, 0 ≤ C_f h := fun h => by
    dsimp only [C_f]; positivity
  have hC0_0 : 0 ≤ C0 := by dsimp only [C0]; positivity
  have hCtilt0 : ∀ h : ℝ, 0 ≤ h → 0 ≤ C_tilt h := fun h hh => by
    dsimp only [C_tilt]
    have h1 := hCf0 2
    have h2 := hCT0 (2 * h) (by linarith)
    linarith
  have hcv_pos : 0 < c_v := by
    dsimp only [c_v]
    refine lt_min zero_lt_one (div_pos hτ ?_)
    have : 0 ≤ (b : ℝ) * M := by positivity
    linarith
  have hcv_le_one : c_v ≤ 1 := min_le_left _ _
  have hcv_le_div : c_v ≤ τ / ((b : ℝ) * M + 1) := min_le_right _ _
  have hC17_0 : 0 ≤ C_17 := hCtilt0 1 zero_le_one
  refine ⟨c_v, C_T, C_f, C_tilt, C_17, hcv_pos, hC17_0, ?_⟩
  -- Introduce observation-level inputs
  intro t V β _ _ _ ν hν Y' F u own N Kmat kS Aω hAω hMA hRPos hNonZero hS5
    hown_lt hown_cap hN_symm hNK hK0 hkS hμ2 hkS2 hlag hu Y0 hY0 hY0_mean Rvec hRvec hS15
  have hAω0 : 0 ≤ Aω := by linarith
  let Ω := (Fin t → Bool) × (Fin (t + R) → β)
  let w0 : Ω → ℝ := prodWeight d t R ν
  have hw0 : ∀ p, 0 ≤ w0 p := prodWeight_nonneg hd t R hν
  have hw1 : ∑ p, w0 p = 1 := sum_prodWeight hd t R hν
  let μ : V → ℂ := fun i => SCSparse.gradLog F i (SCSparse.cl u)
  let Lre : Option (Fin b) → Ω → ℝ :=
    fun α p => ∑ i ∈ Y', (μ i).re * emitDiff own u Y0 Rvec α p i
  let Lim : Option (Fin b) → Ω → ℝ :=
    fun α p => ∑ i ∈ Y', (μ i).im * emitDiff own u Y0 Rvec α p i
  let Q : Option (Fin b) → Option (Fin b) → Ω → ℝ :=
    fun α β' p => ∑ i ∈ Y', ∑ j ∈ Y',
      emitDiff own u Y0 Rvec α p i * N i j * emitDiff own u Y0 Rvec β' p j
  -- Apply `hMom` once for all `(α, β')`
  have hMomAll := hMom t R b m_cap M C6 C15 Aω hM hC6 hC15 hAω V β ν hν Y' own
    hown_lt hown_cap μ N Kmat kS hN_symm hNK hK0 hkS hμ2 hkS2 hlag u hu Y0 hY0 hY0_mean
    Rvec hRvec hS15
  -- Pointwise bounds on `evalEmit own Y0` and `evalEmit own (Rvec a)` on `Y'`
  have hY0_pt : ∀ p : Ω, ∀ i ∈ Y', 0 ≤ evalEmit own Y0 p i ∧ evalEmit own Y0 p i ≤ 1 := by
    intro p i hi
    have hlt := hown_lt i hi
    simp only [evalEmit, dif_pos hlt]
    exact hY0 i hi _ _
  have hR_pt : ∀ (a : Fin b) (p : Ω), ∀ i ∈ Y', |evalEmit own (Rvec a) p i| ≤ M := by
    intro a p i hi
    have hlt := hown_lt i hi
    simp only [evalEmit, dif_pos hlt]
    exact hRvec a i hi _ _
  -- Perturbation tube membership & distance bound
  have hpert_dist : ∀ (η : ℝ) (v : Fin b → ℂ), 0 ≤ η → (∀ a, ‖v a‖ ≤ η) →
      ∀ (p : Ω), ∀ i ∈ Y',
        ‖evalPert own Y0 Rvec v p i - SCSparse.cl (evalEmit own Y0 p) i‖ ≤
          (b : ℝ) * M * η := by
    intro η v hη0 hv p i hi
    have hsub : evalPert own Y0 Rvec v p i - SCSparse.cl (evalEmit own Y0 p) i =
        ∑ a : Fin b, v a * (evalEmit own (Rvec a) p i : ℂ) := by
      simp only [evalPert, SCSparse.cl]; ring
    rw [hsub]
    calc ‖∑ a : Fin b, v a * (evalEmit own (Rvec a) p i : ℂ)‖
        ≤ ∑ a : Fin b, ‖v a * (evalEmit own (Rvec a) p i : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ _a : Fin b, η * M := Finset.sum_le_sum fun a _ => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul (hv a) (hR_pt a p i hi) (abs_nonneg _) hη0
      _ = (b : ℝ) * M * η := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hδ_le_τ : ∀ η : ℝ, 0 ≤ η → η ≤ c_v → (b : ℝ) * M * η ≤ τ := by
    intro η hη0 hηcv
    have hden_pos : (0 : ℝ) < (b : ℝ) * M + 1 := by
      have : 0 ≤ (b : ℝ) * M := by positivity
      linarith
    have h1 : η ≤ τ / ((b : ℝ) * M + 1) := hηcv.trans hcv_le_div
    have h2 : ((b : ℝ) * M + 1) * η ≤ τ := by
      rwa [le_div_iff₀ hden_pos, mul_comm] at h1
    nlinarith
  have hpert_dom : ∀ (η : ℝ) (v : Fin b → ℂ), 0 ≤ η → η ≤ c_v → (∀ a, ‖v a‖ ≤ η) →
      ∀ p : Ω, SCSparse.InDom τ Y' (evalPert own Y0 Rvec v p) := by
    intro η v hη0 hηcv hv p i hi
    exact ⟨evalEmit own Y0 p i, (hY0_pt p i hi).1, (hY0_pt p i hi).2,
      (hpert_dist η v hη0 hv p i hi).trans (hδ_le_τ η hη0 hηcv)⟩
  -- Define `Tstar`
  let Srand : Ω → ℝ := fun p =>
    (∑ a : Fin b, |Lre (some a) p|) + (∑ a : Fin b, |Lim (some a) p|) +
    (∑ a : Fin b, |Q none (some a) p|) +
    (∑ a : Fin b, ∑ b' : Fin b, |Q (some a) (some b') p|)
  let Tstar : Ω → ℝ := fun p => Srand p + Ddet * Aω
  have hTstar0 : ∀ p, 0 ≤ Tstar p := fun p => by
    dsimp only [Tstar, Srand]
    have h1 : 0 ≤ ∑ a : Fin b, |Lre (some a) p| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h2 : 0 ≤ ∑ a : Fin b, |Lim (some a) p| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h3 : 0 ≤ ∑ a : Fin b, |Q none (some a) p| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h4 : 0 ≤ ∑ a : Fin b, ∑ b' : Fin b, |Q (some a) (some b') p| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h5 : 0 ≤ Ddet * Aω := mul_nonneg hDdet0 hAω0
    linarith
  -- Step 1: Pointwise perturbation difference bound `‖logSeg(Y(v)) - logSeg(cl Y0)‖ ≤ η * Tstar`
  have hDiff : ∀ (η : ℝ) (v : Fin b → ℂ), 0 ≤ η → η ≤ c_v → (∀ a, ‖v a‖ ≤ η) → ∀ p,
      ‖SCSparse.logSeg F Y' (SCSparse.cl u) (evalPert own Y0 Rvec v p) -
        SCSparse.logSeg F Y' (SCSparse.cl u) (SCSparse.cl (evalEmit own Y0 p))‖ ≤
        η * Tstar p := by
    intro η v hη0 hηcv hv p
    rw [logSeg_pert_sub_eq Y' F u own N hN_symm Y0 Rvec v p]
    have hη1 : η ≤ 1 := hηcv.trans hcv_le_one
    have hT1 :
        ‖∑ a : Fin b, v a *
            ∑ i ∈ Y', μ i * (emitDiff own u Y0 Rvec (some a) p i : ℂ)‖ ≤
        η * ((∑ a : Fin b, |Lre (some a) p|) + ∑ a : Fin b, |Lim (some a) p|) := by
      have hre_eq : ∀ a : Fin b,
          (∑ i ∈ Y', μ i * (emitDiff own u Y0 Rvec (some a) p i : ℂ)).re = Lre (some a) p :=
        fun a => by
          rw [Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [Complex.mul_re]
      have him_eq : ∀ a : Fin b,
          (∑ i ∈ Y', μ i * (emitDiff own u Y0 Rvec (some a) p i : ℂ)).im = Lim (some a) p :=
        fun a => by
          rw [Complex.im_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [Complex.mul_im]
      calc ‖∑ a : Fin b, v a *
              ∑ i ∈ Y', μ i * (emitDiff own u Y0 Rvec (some a) p i : ℂ)‖
          ≤ ∑ a : Fin b, ‖v a *
              ∑ i ∈ Y', μ i * (emitDiff own u Y0 Rvec (some a) p i : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ a : Fin b, η * (|Lre (some a) p| + |Lim (some a) p|) :=
            Finset.sum_le_sum fun a _ => by
              rw [norm_mul]
              have hzn := complex_norm_le_abs_re_add_abs_im
                (∑ i ∈ Y', μ i * (emitDiff own u Y0 Rvec (some a) p i : ℂ))
              rw [hre_eq a, him_eq a] at hzn
              exact mul_le_mul (hv a) hzn (norm_nonneg _) hη0
        _ = η * ((∑ a : Fin b, |Lre (some a) p|) + ∑ a : Fin b, |Lim (some a) p|) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have hT2 :
        ‖∑ a : Fin b, v a * ((Q none (some a) p : ℝ) : ℂ)‖ ≤
        η * ∑ a : Fin b, |Q none (some a) p| := by
      calc ‖∑ a : Fin b, v a * ((Q none (some a) p : ℝ) : ℂ)‖
          ≤ ∑ a : Fin b, ‖v a * ((Q none (some a) p : ℝ) : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ a : Fin b, η * |Q none (some a) p| := Finset.sum_le_sum fun a _ => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hv a) (abs_nonneg _)
        _ = η * ∑ a : Fin b, |Q none (some a) p| := (Finset.mul_sum _ _ _).symm
    have hT3 :
        ‖(1 / 2 : ℂ) * ∑ a : Fin b, ∑ b' : Fin b,
            (v a * v b') * ((Q (some a) (some b') p : ℝ) : ℂ)‖ ≤
        η * ∑ a : Fin b, ∑ b' : Fin b, |Q (some a) (some b') p| := by
      have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      have hsum0 : 0 ≤ ∑ a : Fin b, ∑ b' : Fin b, |Q (some a) (some b') p| :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hηsq : (1 / 2 : ℝ) * (η * η) ≤ η := by nlinarith
      calc ‖(1 / 2 : ℂ) * ∑ a : Fin b, ∑ b' : Fin b,
              (v a * v b') * ((Q (some a) (some b') p : ℝ) : ℂ)‖
          = (1 / 2 : ℝ) * ‖∑ a : Fin b, ∑ b' : Fin b,
              (v a * v b') * ((Q (some a) (some b') p : ℝ) : ℂ)‖ := by rw [norm_mul, hhalf]
        _ ≤ (1 / 2 : ℝ) * ∑ a : Fin b, ∑ b' : Fin b,
              ‖(v a * v b') * ((Q (some a) (some b') p : ℝ) : ℂ)‖ :=
            mul_le_mul_of_nonneg_left
              ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _))
              (by norm_num)
        _ ≤ (1 / 2 : ℝ) * ∑ a : Fin b, ∑ b' : Fin b,
              (η * η) * |Q (some a) (some b') p| :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b' _ => by
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul (hv a) (hv b') (norm_nonneg _) hη0) (abs_nonneg _)) (by norm_num)
        _ = ((1 / 2 : ℝ) * (η * η)) * ∑ a : Fin b, ∑ b' : Fin b, |Q (some a) (some b') p| := by
            simp_rw [← Finset.mul_sum]; ring
        _ ≤ η * ∑ a : Fin b, ∑ b' : Fin b, |Q (some a) (some b') p| :=
            mul_le_mul_of_nonneg_right hηsq hsum0
    have hT4 :
        ‖SCSparse.remQ F Y' (SCSparse.cl u) N (evalPert own Y0 Rvec v p) -
          SCSparse.remQ F Y' (SCSparse.cl u) N (SCSparse.cl (evalEmit own Y0 p))‖ ≤
        η * (Ddet * Aω) := by
      have hrem_bd := hRem V Y' F u N τ C5 Aω hτ hC5 hAω0 hMA hN_symm hu hNonZero hS5
        (evalEmit own Y0 p) (hY0_pt p) (evalPert own Y0 Rvec v p) ((b : ℝ) * M * η)
        (by positivity) (hδ_le_τ η hη0 hηcv) (hpert_dist η v hη0 hv p)
      exact hrem_bd.trans (le_of_eq (by dsimp only [Ddet]; ring))
    have hn1 := norm_add_le
      ((∑ a : Fin b, v a * ∑ i ∈ Y', μ i * (emitDiff own u Y0 Rvec (some a) p i : ℂ)) +
        (∑ a : Fin b, v a * ((Q none (some a) p : ℝ) : ℂ)) +
        (1 / 2 : ℂ) * (∑ a : Fin b, ∑ b' : Fin b,
          (v a * v b') * ((Q (some a) (some b') p : ℝ) : ℂ)))
      (SCSparse.remQ F Y' (SCSparse.cl u) N (evalPert own Y0 Rvec v p) -
        SCSparse.remQ F Y' (SCSparse.cl u) N (SCSparse.cl (evalEmit own Y0 p)))
    have hn2 := norm_add_le
      ((∑ a : Fin b, v a * ∑ i ∈ Y', μ i * (emitDiff own u Y0 Rvec (some a) p i : ℂ)) +
        (∑ a : Fin b, v a * ((Q none (some a) p : ℝ) : ℂ)))
      ((1 / 2 : ℂ) * (∑ a : Fin b, ∑ b' : Fin b,
        (v a * v b') * ((Q (some a) (some b') p : ℝ) : ℂ)))
    have hn3 := norm_add_le
      (∑ a : Fin b, v a * ∑ i ∈ Y', μ i * (emitDiff own u Y0 Rvec (some a) p i : ℂ))
      (∑ a : Fin b, v a * ((Q none (some a) p : ℝ) : ℂ))
    dsimp only [Tstar, Srand]
    linarith
  -- Step 2: Exponential moment of `Tstar`
  have hTstar_exp : ∀ h : ℝ, 0 ≤ h →
      ∑ p, w0 p * Real.exp (h * Tstar p) ≤ Real.exp (C_T h * Aω) := by
    intro h hh
    by_cases hb : b = 0
    · subst hb
      have hTzero : ∀ p, Tstar p = 0 := fun p => by
        simp [Tstar, Srand, Ddet]
      have h1 : ∑ p, w0 p * Real.exp (h * Tstar p) = 1 := by
        simp only [hTzero, mul_zero, Real.exp_zero, mul_one, hw1]
      rw [h1, ← Real.exp_zero]
      exact Real.exp_le_exp.2 (mul_nonneg (hCT0 h hh) hAω0)
    · have hb1 : 1 ≤ b := Nat.one_le_iff_ne_zero.2 hb
      have hK1 : 1 ≤ K := by dsimp only [K]; nlinarith
      let Ind := Fin b ⊕ Fin b ⊕ Fin b ⊕ (Fin b × Fin b)
      have hcard : Fintype.card Ind = K := by
        simp only [Ind, K, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
        omega
      let e : Fin K ≃ Ind := (Fintype.equivFinOfCardEq hcard).symm
      let Xind : Ind → Ω → ℝ := fun idx p =>
        match idx with
        | Sum.inl a => |Lre (some a) p|
        | Sum.inr (Sum.inl a) => |Lim (some a) p|
        | Sum.inr (Sum.inr (Sum.inl a)) => |Q none (some a) p|
        | Sum.inr (Sum.inr (Sum.inr ab)) => |Q (some ab.1) (some ab.2) p|
      have hX_sum : ∀ p, ∑ j : Fin K, Xind (e j) p = Srand p := fun p => by
        rw [Equiv.sum_comp e (fun idx => Xind idx p)]
        simp only [Ind, Fintype.sum_sum_type, Fintype.sum_prod_type, Xind, Srand]
        ring
      have hX_mom : ∀ j : Fin K, ∀ r : ℝ, 0 ≤ r →
          ∑ p, w0 p * Real.exp (r * Xind (e j) p) ≤ Real.exp (Cterm r * Aω) := by
        intro j r hr
        have hlin_abs : ∀ (X : Ω → ℝ),
            |prodChainExp d t R ν X| ≤ C15 * Aω →
            (∀ s : ℝ, prodChainExp d t R ν
                (fun p => Real.exp (s * (X p - prodChainExp d t R ν X))) ≤
              Real.exp (s ^ 2 * K1L * Aω)) →
            ∑ p, w0 p * Real.exp (r * |X p|) ≤ Real.exp (Cterm r * Aω) := by
          intro X hm hsg
          rw [prodChainExp_eq_sum_prodWeight] at hm
          have hsg' : ∀ s : ℝ, ∑ p, w0 p * Real.exp (s * (X p - ∑ p', w0 p' * X p')) ≤
              Real.exp (s ^ 2 * K1L * Aω) := fun s => by
            have := hsg s
            rwa [prodChainExp_eq_sum_prodWeight, prodChainExp_eq_sum_prodWeight] at this
          have h1 := hExp1 Ω w0 X Aω C15 K1L r hw0 hw1 hAω hC15 hK1L0 hr hm hsg'
          refine h1.trans (Real.exp_le_exp.2 ?_)
          dsimp only [Cterm]
          have hle1 : r * C15 ≤ r * K0Q := mul_le_mul_of_nonneg_left hC15_le_K0Q hr
          have hle2 : r ^ 2 * K1L ≤ r ^ 2 * K1M :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg r)
          exact mul_le_mul_of_nonneg_right (by linarith) hAω0
        have hquad_abs : ∀ (X : Ω → ℝ),
            |prodChainExp d t R ν X| ≤ K0Q * Aω →
            (∀ s : ℝ, prodChainExp d t R ν
                (fun p => Real.exp (s * (X p - prodChainExp d t R ν X))) ≤
              Real.exp (s ^ 2 * K1Q * Aω)) →
            ∑ p, w0 p * Real.exp (r * |X p|) ≤ Real.exp (Cterm r * Aω) := by
          intro X hm hsg
          rw [prodChainExp_eq_sum_prodWeight] at hm
          have hsg' : ∀ s : ℝ, ∑ p, w0 p * Real.exp (s * (X p - ∑ p', w0 p' * X p')) ≤
              Real.exp (s ^ 2 * K1Q * Aω) := fun s => by
            have := hsg s
            rwa [prodChainExp_eq_sum_prodWeight, prodChainExp_eq_sum_prodWeight] at this
          have h1 := hExp1 Ω w0 X Aω K0Q K1Q r hw0 hw1 hAω hK0Q0 hK1Q0 hr hm hsg'
          refine h1.trans (Real.exp_le_exp.2 ?_)
          dsimp only [Cterm]
          have hle2 : r ^ 2 * K1Q ≤ r ^ 2 * K1M :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg r)
          exact mul_le_mul_of_nonneg_right (by linarith) hAω0
        cases hidx : e j with
        | inl a =>
          dsimp only [Xind]
          exact hlin_abs (Lre (some a)) (hMomAll (some a) none).1.1 (hMomAll (some a) none).1.2
        | inr y1 =>
          cases y1 with
          | inl a =>
            dsimp only [Xind]
            exact hlin_abs (Lim (some a)) (hMomAll (some a) none).2.1.1 (hMomAll (some a) none).2.1.2
          | inr y2 =>
            cases y2 with
            | inl a =>
              dsimp only [Xind]
              exact hquad_abs (Q none (some a)) (hMomAll none (some a)).2.2.1
                (hMomAll none (some a)).2.2.2
            | inr ab =>
              dsimp only [Xind]
              exact hquad_abs (Q (some ab.1) (some ab.2)) (hMomAll (some ab.1) (some ab.2)).2.2.1
                (hMomAll (some ab.1) (some ab.2)).2.2.2
      have hSrand_exp := hExp2 Ω K hK1 w0 (fun j p => Xind (e j) p) Aω Cterm h hw0 hw1 hh hX_mom
      have hfac : ∑ p, w0 p * Real.exp (h * Tstar p) =
          Real.exp (h * Ddet * Aω) * ∑ p, w0 p * Real.exp (h * ∑ j : Fin K, Xind (e j) p) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [hX_sum p, mul_left_comm (Real.exp (h * Ddet * Aω)) (w0 p), ← Real.exp_add]
        congr 2; dsimp only [Tstar]; ring
      rw [hfac]
      calc Real.exp (h * Ddet * Aω) * ∑ p, w0 p * Real.exp (h * ∑ j : Fin K, Xind (e j) p)
          ≤ Real.exp (h * Ddet * Aω) * Real.exp (Cterm ((K : ℝ) * h) * Aω) :=
            mul_le_mul_of_nonneg_left hSrand_exp (Real.exp_pos _).le
        _ = Real.exp (C_T h * Aω) := by rw [← Real.exp_add]; congr 1; dsimp only [C_T]; ring
  have hTmom : ∀ h : ℝ, 0 ≤ h →
      Real.log (prodChainExp d t R ν (fun p => Real.exp (h * Tstar p))) ≤ C_T h * Aω := by
    intro h hh
    rw [prodChainExp_eq_sum_prodWeight,
      Real.log_le_iff_le_exp (sum_weight_exp_pos hw0 hw1 _)]
    exact hTstar_exp h hh
  -- Step 3: Real part `f p = (logSeg(cl Y0)).re`, positivity identification, and moments of `f`
  let f : Ω → ℝ := fun p =>
    (SCSparse.logSeg F Y' (SCSparse.cl u) (SCSparse.cl (evalEmit own Y0 p))).re
  have hY0_dom : ∀ p : Ω, SCSparse.InDom τ Y' (SCSparse.cl (evalEmit own Y0 p)) := by
    intro p i hi
    refine ⟨evalEmit own Y0 p i, (hY0_pt p i hi).1, (hY0_pt p i hi).2, ?_⟩
    simp [SCSparse.cl, hτ.le]
  have hY0_sub1 : ∀ p : Ω, ∀ i ∈ Y',
      ‖SCSparse.cl (evalEmit own Y0 p) i - SCSparse.cl u i‖ ≤ 1 := by
    intro p i hi
    have e : SCSparse.cl (evalEmit own Y0 p) i - SCSparse.cl u i =
        ((evalEmit own Y0 p i - u i : ℝ) : ℂ) := by simp [SCSparse.cl]
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have h1 := hY0_pt p i hi
    have h2 := hu i hi
    constructor <;> linarith
  have hF_re_eq_exp : ∀ p : Ω,
      (F (SCSparse.cl (evalEmit own Y0 p))).re = Real.exp (f p) := by
    intro p
    have hexp : Complex.exp (SCSparse.logSeg F Y' (SCSparse.cl u)
        (SCSparse.cl (evalEmit own Y0 p))) = F (SCSparse.cl (evalEmit own Y0 p)) :=
      (hS5 _ (hY0_dom p)).1
    have hrp := hRPos (evalEmit own Y0 p) (hY0_pt p)
    have hnorm := complex_norm_of_im_zero_re_pos hrp.1 hrp.2
    rw [← hnorm, ← hexp, Complex.norm_exp]
  have hf_decomp : ∀ p : Ω,
      f p = Lre none p + (1 / 2) * Q none none p +
        (SCSparse.remQ F Y' (SCSparse.cl u) N (SCSparse.cl (evalEmit own Y0 p))).re := by
    intro p
    have hrem_def :
        SCSparse.logSeg F Y' (SCSparse.cl u) (SCSparse.cl (evalEmit own Y0 p)) =
        (∑ i ∈ Y', μ i * ((emitDiff own u Y0 Rvec none p i : ℝ) : ℂ)) +
        (1 / 2 : ℂ) * ((∑ i ∈ Y', ∑ j ∈ Y',
          emitDiff own u Y0 Rvec none p i * N i j *
            emitDiff own u Y0 Rvec none p j : ℝ) : ℂ) +
        SCSparse.remQ F Y' (SCSparse.cl u) N (SCSparse.cl (evalEmit own Y0 p)) := by
      unfold SCSparse.remQ
      have hlin_c : ∑ i ∈ Y', μ i * (SCSparse.cl (evalEmit own Y0 p) i - SCSparse.cl u i) =
          ∑ i ∈ Y', μ i * ((emitDiff own u Y0 Rvec none p i : ℝ) : ℂ) :=
        Finset.sum_congr rfl fun i _ => by simp [SCSparse.cl, emitDiff]
      have hquad_c :
          ∑ i ∈ Y', ∑ j ∈ Y',
            (N i j : ℂ) * (SCSparse.cl (evalEmit own Y0 p) i - SCSparse.cl u i) *
              (SCSparse.cl (evalEmit own Y0 p) j - SCSparse.cl u j) =
          ((∑ i ∈ Y', ∑ j ∈ Y',
            emitDiff own u Y0 Rvec none p i * N i j *
              emitDiff own u Y0 Rvec none p j : ℝ) : ℂ) := by
        push_cast
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [SCSparse.cl, emitDiff]; push_cast; ring
      dsimp only [μ]
      rw [hlin_c, hquad_c]; ring
    dsimp only [f]
    rw [hrem_def, Complex.add_re, Complex.add_re]
    have hre1 : (∑ i ∈ Y', μ i * ((emitDiff own u Y0 Rvec none p i : ℝ) : ℂ)).re = Lre none p := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Complex.mul_re]
    have hre2 : ((1 / 2 : ℂ) * ((Q none none p : ℝ) : ℂ)).re = (1 / 2 : ℝ) * Q none none p := by
      have : (1 / 2 : ℂ) * ((Q none none p : ℝ) : ℂ) = (((1 / 2 : ℝ) * Q none none p : ℝ) : ℂ) := by
        push_cast; ring
      rw [this, Complex.ofReal_re]
    rw [hre1]
    change Lre none p + ((1 / 2 : ℂ) * ((Q none none p : ℝ) : ℂ)).re + _ = _
    rw [hre2]
  have hrem_re_abs : ∀ p : Ω,
      |(SCSparse.remQ F Y' (SCSparse.cl u) N (SCSparse.cl (evalEmit own Y0 p))).re| ≤
        C5 * Aω := by
    intro p
    have h1 := ((hS5 _ (hY0_dom p)).2 1 zero_le_one (hY0_sub1 p)).1
    rw [one_pow, mul_one] at h1
    exact (Complex.abs_re_le_norm _).trans h1
  -- Exponential moment of `h * f` for all `h : ℝ`
  have hf_exp : ∀ h : ℝ, ∑ p, w0 p * Real.exp (h * f p) ≤ Real.exp (C_f h * Aω) := by
    intro h
    have hpt : ∀ p : Ω, Real.exp (h * f p) ≤
        Real.exp (|h| * C5 * Aω) *
          ((Real.exp (2 * h * Lre none p) + Real.exp (h * Q none none p)) / 2) := by
      intro p
      have hrem_h : h * (SCSparse.remQ F Y' (SCSparse.cl u) N
          (SCSparse.cl (evalEmit own Y0 p))).re ≤ |h| * C5 * Aω := by
        calc h * (SCSparse.remQ F Y' (SCSparse.cl u) N
              (SCSparse.cl (evalEmit own Y0 p))).re
            ≤ |h * (SCSparse.remQ F Y' (SCSparse.cl u) N
                (SCSparse.cl (evalEmit own Y0 p))).re| := le_abs_self _
          _ = |h| * |(SCSparse.remQ F Y' (SCSparse.cl u) N
                (SCSparse.cl (evalEmit own Y0 p))).re| := abs_mul _ _
          _ ≤ |h| * (C5 * Aω) := mul_le_mul_of_nonneg_left (hrem_re_abs p) (abs_nonneg h)
          _ = |h| * C5 * Aω := by ring
      have he1 : Real.exp (h * f p) ≤
          Real.exp (|h| * C5 * Aω) * Real.exp (h * Lre none p + (h / 2) * Q none none p) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        rw [hf_decomp p]; linarith
      have he2 := exp_add_le_half_sum_sq (h * Lre none p) ((h / 2) * Q none none p)
      have h2a : 2 * (h * Lre none p) = 2 * h * Lre none p := by ring
      have h2b : 2 * ((h / 2) * Q none none p) = h * Q none none p := by ring
      rw [h2a, h2b] at he2
      exact he1.trans (mul_le_mul_of_nonneg_left he2 (Real.exp_pos _).le)
    -- Bound `E[exp(2 * h * Lre none)]` and `E[exp(h * Q none none)]`
    have hL_exp : ∑ p, w0 p * Real.exp (2 * h * Lre none p) ≤
        Real.exp ((2 * |h| * K0Q + 4 * h ^ 2 * K1M) * Aω) := by
      set mL := prodChainExp d t R ν (Lre none)
      have hmL := (hMomAll none none).1.1
      have hsgL := (hMomAll none none).1.2 (2 * h)
      rw [prodChainExp_eq_sum_prodWeight] at hsgL
      have hfac : ∑ p, w0 p * Real.exp (2 * h * Lre none p) =
          Real.exp (2 * h * mL) * ∑ p, w0 p * Real.exp (2 * h * (Lre none p - mL)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [mul_left_comm (Real.exp (2 * h * mL)) (w0 p), ← Real.exp_add]
        congr 2; ring
      rw [hfac]
      have h1 : Real.exp (2 * h * mL) ≤ Real.exp (2 * |h| * K0Q * Aω) := by
        refine Real.exp_le_exp.2 ?_
        calc 2 * h * mL ≤ |2 * h * mL| := le_abs_self _
          _ = 2 * |h| * |mL| := by rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ 2 * |h| * (C15 * Aω) :=
              mul_le_mul_of_nonneg_left hmL (by positivity)
          _ ≤ 2 * |h| * (K0Q * Aω) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC15_le_K0Q hAω0)
                (by positivity)
          _ = 2 * |h| * K0Q * Aω := by ring
      have h2 : ∑ p, w0 p * Real.exp (2 * h * (Lre none p - mL)) ≤
          Real.exp (4 * h ^ 2 * K1M * Aω) := by
        refine hsgL.trans (Real.exp_le_exp.2 ?_)
        have hsq : (2 * h) ^ 2 * K1L = 4 * h ^ 2 * K1L := by ring
        change (2 * h) ^ 2 * K1L * Aω ≤ 4 * h ^ 2 * K1M * Aω
        rw [hsq]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) hAω0
      calc Real.exp (2 * h * mL) * ∑ p, w0 p * Real.exp (2 * h * (Lre none p - mL))
          ≤ Real.exp (2 * |h| * K0Q * Aω) * Real.exp (4 * h ^ 2 * K1M * Aω) :=
            mul_le_mul h1 h2 (Finset.sum_nonneg fun p _ => mul_nonneg (hw0 p) (Real.exp_pos _).le)
              (Real.exp_pos _).le
        _ = Real.exp ((2 * |h| * K0Q + 4 * h ^ 2 * K1M) * Aω) := by
            rw [← Real.exp_add]; congr 1; ring
    have hQ_exp : ∑ p, w0 p * Real.exp (h * Q none none p) ≤
        Real.exp ((2 * |h| * K0Q + 4 * h ^ 2 * K1M) * Aω) := by
      set mQ := prodChainExp d t R ν (Q none none)
      have hmQ := (hMomAll none none).2.2.1
      have hsgQ := (hMomAll none none).2.2.2 h
      rw [prodChainExp_eq_sum_prodWeight] at hsgQ
      have hfac : ∑ p, w0 p * Real.exp (h * Q none none p) =
          Real.exp (h * mQ) * ∑ p, w0 p * Real.exp (h * (Q none none p - mQ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [mul_left_comm (Real.exp (h * mQ)) (w0 p), ← Real.exp_add]
        congr 2; ring
      rw [hfac]
      have h1 : Real.exp (h * mQ) ≤ Real.exp (2 * |h| * K0Q * Aω) := by
        refine Real.exp_le_exp.2 ?_
        have hba : h * mQ ≤ |h| * K0Q * Aω := by
          calc h * mQ ≤ |h * mQ| := le_abs_self _
            _ = |h| * |mQ| := abs_mul _ _
            _ ≤ |h| * (K0Q * Aω) := mul_le_mul_of_nonneg_left hmQ (abs_nonneg h)
            _ = |h| * K0Q * Aω := by ring
        have hnn : 0 ≤ |h| * K0Q * Aω := by positivity
        linarith
      have h2 : ∑ p, w0 p * Real.exp (h * (Q none none p - mQ)) ≤
          Real.exp (4 * h ^ 2 * K1M * Aω) := by
        refine hsgQ.trans (Real.exp_le_exp.2 ?_)
        change h ^ 2 * K1Q * Aω ≤ 4 * h ^ 2 * K1M * Aω
        have hle1 : h ^ 2 * K1Q ≤ h ^ 2 * K1M :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg h)
        have hnn : 0 ≤ h ^ 2 * K1M := by positivity
        exact mul_le_mul_of_nonneg_right (by linarith) hAω0
      calc Real.exp (h * mQ) * ∑ p, w0 p * Real.exp (h * (Q none none p - mQ))
          ≤ Real.exp (2 * |h| * K0Q * Aω) * Real.exp (4 * h ^ 2 * K1M * Aω) :=
            mul_le_mul h1 h2 (Finset.sum_nonneg fun p _ => mul_nonneg (hw0 p) (Real.exp_pos _).le)
              (Real.exp_pos _).le
        _ = Real.exp ((2 * |h| * K0Q + 4 * h ^ 2 * K1M) * Aω) := by
            rw [← Real.exp_add]; congr 1; ring
    calc ∑ p, w0 p * Real.exp (h * f p)
        ≤ ∑ p, w0 p * (Real.exp (|h| * C5 * Aω) *
            ((Real.exp (2 * h * Lre none p) + Real.exp (h * Q none none p)) / 2)) :=
          Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hpt p) (hw0 p)
      _ = Real.exp (|h| * C5 * Aω) *
            (((∑ p, w0 p * Real.exp (2 * h * Lre none p)) +
              ∑ p, w0 p * Real.exp (h * Q none none p)) / 2) := by
          rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ Real.exp (|h| * C5 * Aω) *
            ((Real.exp ((2 * |h| * K0Q + 4 * h ^ 2 * K1M) * Aω) +
              Real.exp ((2 * |h| * K0Q + 4 * h ^ 2 * K1M) * Aω)) / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = Real.exp (C_f h * Aω) := by
          rw [show (Real.exp ((2 * |h| * K0Q + 4 * h ^ 2 * K1M) * Aω) +
                Real.exp ((2 * |h| * K0Q + 4 * h ^ 2 * K1M) * Aω)) / 2 =
              Real.exp ((2 * |h| * K0Q + 4 * h ^ 2 * K1M) * Aω) by ring,
            ← Real.exp_add]
          congr 1; dsimp only [C_f]; ring
  have hfmom : ∀ h : ℝ,
      Real.log (prodChainExp d t R ν (fun p => Real.exp (h * f p))) ≤ C_f h * Aω := by
    intro h
    rw [prodChainExp_eq_sum_prodWeight,
      Real.log_le_iff_le_exp (sum_weight_exp_pos hw0 hw1 _)]
    exact hf_exp h
  -- Lower bound on `E[f]` for tilt Cauchy–Schwarz
  have hf_mean_lb : -C0 * Aω ≤ ∑ p, w0 p * f p := by
    have hsplit : ∑ p, w0 p * f p =
        (∑ p, w0 p * Lre none p) + (1 / 2) * (∑ p, w0 p * Q none none p) +
        ∑ p, w0 p * (SCSparse.remQ F Y' (SCSparse.cl u) N
          (SCSparse.cl (evalEmit own Y0 p))).re := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hf_decomp p]; ring
    rw [hsplit]
    have h1 : -(C15 * Aω) ≤ ∑ p, w0 p * Lre none p := by
      have hm := (hMomAll none none).1.1
      rw [prodChainExp_eq_sum_prodWeight] at hm
      exact (abs_le.1 hm).1
    have h2 : -(K0Q * Aω) ≤ ∑ p, w0 p * Q none none p := by
      have hm := (hMomAll none none).2.2.1
      rw [prodChainExp_eq_sum_prodWeight] at hm
      exact (abs_le.1 hm).1
    have h3 : -(C5 * Aω) ≤ ∑ p, w0 p * (SCSparse.remQ F Y' (SCSparse.cl u) N
        (SCSparse.cl (evalEmit own Y0 p))).re := by
      calc -(C5 * Aω) = (∑ p, w0 p) * (-(C5 * Aω)) := by rw [hw1, one_mul]
        _ = ∑ p, w0 p * (-(C5 * Aω)) := Finset.sum_mul _ _ _
        _ ≤ ∑ p, w0 p * (SCSparse.remQ F Y' (SCSparse.cl u) N
              (SCSparse.cl (evalEmit own Y0 p))).re :=
            Finset.sum_le_sum fun p _ =>
              mul_le_mul_of_nonneg_left (abs_le.1 (hrem_re_abs p)).1 (hw0 p)
    dsimp only [C0]
    linarith
  -- Step 4: Tilted exponential moment via `hExp.3`
  have htilt_raw : ∀ h : ℝ, 0 ≤ h →
      0 < ∑ p, w0 p * Real.exp (f p) ∧
      (∑ p, w0 p * (Real.exp (f p) * Real.exp (h * Tstar p))) /
        (∑ p, w0 p * Real.exp (f p)) ≤ Real.exp (C_tilt h * Aω) := by
    intro h hh
    have h2f := hf_exp 2
    have h2T := hTstar_exp (2 * h) (by linarith)
    exact hExp3 Ω w0 f Tstar Aω C0 (C_f 2) (C_T (2 * h)) h
      hw0 hw1 hAω0 hC0_0 (hCf0 2) (hCT0 (2 * h) (by linarith)) hh hTstar0
      hf_mean_lb h2f h2T
  have htilt : ∀ h : ℝ, 0 ≤ h →
      Real.log (prodChainExp d t R ν (fun p =>
          (F (SCSparse.cl (evalEmit own Y0 p))).re * Real.exp (h * Tstar p)) /
        prodChainExp d t R ν (fun p => (F (SCSparse.cl (evalEmit own Y0 p))).re)) ≤
        C_tilt h * Aω := by
    intro h hh
    obtain ⟨hden_pos, hrat_le⟩ := htilt_raw h hh
    have hnum_eq : prodChainExp d t R ν (fun p =>
          (F (SCSparse.cl (evalEmit own Y0 p))).re * Real.exp (h * Tstar p)) =
        ∑ p, w0 p * (Real.exp (f p) * Real.exp (h * Tstar p)) := by
      rw [prodChainExp_eq_sum_prodWeight]
      exact Finset.sum_congr rfl fun p _ => by rw [hF_re_eq_exp p]
    have hden_eq : prodChainExp d t R ν (fun p => (F (SCSparse.cl (evalEmit own Y0 p))).re) =
        ∑ p, w0 p * Real.exp (f p) := by
      rw [prodChainExp_eq_sum_prodWeight]
      exact Finset.sum_congr rfl fun p _ => by rw [hF_re_eq_exp p]
    rw [hnum_eq, hden_eq]
    have hnum_pos : 0 < ∑ p, w0 p * (Real.exp (f p) * Real.exp (h * Tstar p)) := by
      refine lt_of_lt_of_le hden_pos (Finset.sum_le_sum fun p _ => ?_)
      refine mul_le_mul_of_nonneg_left ?_ (hw0 p)
      have h1 : (1 : ℝ) ≤ Real.exp (h * Tstar p) := Real.one_le_exp (mul_nonneg hh (hTstar0 p))
      nlinarith [Real.exp_pos (f p)]
    rw [Real.log_le_iff_le_exp (div_pos hnum_pos hden_pos)]
    exact hrat_le
  -- Step 5: Assemble `(S16)` and `(S17)` (via `hExp.4`)
  refine ⟨⟨Tstar, hTstar0, hDiff, hTmom, hfmom, htilt⟩, ?_⟩
  intro η v hη0 hηcv hv
  obtain ⟨hZ0_pos, hZ1_le⟩ := htilt_raw 1 zero_le_one
  set Z0 : ℝ := ∑ p, w0 p * Real.exp (f p)
  let wt : Ω → ℝ := fun p => w0 p * Real.exp (f p) / Z0
  have hwt0 : ∀ p, 0 ≤ wt p := fun p =>
    div_nonneg (mul_nonneg (hw0 p) (Real.exp_pos _).le) hZ0_pos.le
  have hwt1 : ∑ p, wt p = 1 := by
    dsimp only [wt]
    rw [← Finset.sum_div, div_self hZ0_pos.ne']
  have hwt_T : ∑ p, wt p * Real.exp (Tstar p) ≤ Real.exp (C_17 * Aω) := by
    have h1 : ∑ p, wt p * Real.exp (Tstar p) =
        (∑ p, w0 p * (Real.exp (f p) * Real.exp (1 * Tstar p))) / Z0 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [wt]; rw [one_mul]; ring
    rw [h1]
    exact hZ1_le
  have hsp := hExp4 Ω wt Tstar η (C_17 * Aω) hwt0 hwt1 hTstar0 hη0 (hηcv.trans hcv_le_one)
    (mul_nonneg hC17_0 hAω0) hwt_T
  have hnorm_le : ∀ p : Ω,
      ‖F (evalPert own Y0 Rvec v p)‖ ≤ Real.exp (f p) * Real.exp (η * Tstar p) := by
    intro p
    have hexp := (hS5 _ (hpert_dom η v hη0 hηcv hv p)).1
    rw [← hexp, Complex.norm_exp, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hre_diff :
        (SCSparse.logSeg F Y' (SCSparse.cl u) (evalPert own Y0 Rvec v p)).re - f p ≤
          η * Tstar p := by
      have hsub_re :
          (SCSparse.logSeg F Y' (SCSparse.cl u) (evalPert own Y0 Rvec v p)).re - f p =
          (SCSparse.logSeg F Y' (SCSparse.cl u) (evalPert own Y0 Rvec v p) -
            SCSparse.logSeg F Y' (SCSparse.cl u) (SCSparse.cl (evalEmit own Y0 p))).re := by
        dsimp only [f]; rw [Complex.sub_re]
      rw [hsub_re]
      exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (hDiff η v hη0 hηcv hv p))
    linarith
  have hmul : ∑ p, w0 p * (Real.exp (f p) * Real.exp (η * Tstar p)) ≤
      Real.exp (C_17 * η * Aω) * Z0 := by
    have h1 : (∑ p, w0 p * (Real.exp (f p) * Real.exp (η * Tstar p))) / Z0 =
        ∑ p, wt p * Real.exp (η * Tstar p) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [wt]; ring
    rw [← div_le_iff₀ hZ0_pos, h1]
    exact hsp.trans (le_of_eq (by congr 1; ring))
  have hden_eq : prodChainExp d t R ν (fun p => (F (SCSparse.cl (evalEmit own Y0 p))).re) = Z0 := by
    rw [prodChainExp_eq_sum_prodWeight]
    exact Finset.sum_congr rfl fun p _ => by rw [hF_re_eq_exp p]
  rw [prodChainExp_eq_sum_prodWeight, hden_eq]
  exact (Finset.sum_le_sum fun p _ =>
    mul_le_mul_of_nonneg_left (hnorm_le p) (hw0 p)).trans hmul

end Degree

end N
end SCSparseEmit
end CritFPTAS
