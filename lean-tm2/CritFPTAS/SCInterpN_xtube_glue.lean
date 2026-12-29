import CritFPTAS.SCInterpBasic
import CritFPTAS.AHULocal
import CritFPTAS.SCForestCharge

/-!
# SC-INTERP node `[XTUBE-GLUE]` (`xtube_glue`): x-tube half of (I2)

Proves `CritFPTAS.SCInterp.N.xtube_glue_proof : XTubeStmt d Qd` (`SCInterpNodes.lean:174`,
`proof/interpolation.md:175`).
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCInterp
namespace N

open Finset AH

/-! ## §1. Finite-sum Hölder and elementary real inequalities -/

/-- Weighted multi-factor Hölder inequality on finite sums. -/
private lemma weighted_holder_finset {ι κ : Type*} (I : Finset ι) (S : Finset κ)
    (μ : ι → ℝ) (hμ : ∀ i ∈ I, 0 ≤ μ i)
    (f : κ → ι → ℝ) (hf : ∀ k ∈ S, ∀ i ∈ I, 0 ≤ f k i)
    (θ : κ → ℝ) (hθ : ∀ k ∈ S, 0 < θ k) (hθsum : ∑ k ∈ S, θ k = 1) :
    ∑ i ∈ I, μ i * ∏ k ∈ S, f k i ^ θ k ≤
      ∏ k ∈ S, (∑ i ∈ I, μ i * f k i) ^ θ k := by
  set A : κ → ℝ := fun k => ∑ i ∈ I, μ i * f k i
  have hA_nonneg : ∀ k ∈ S, 0 ≤ A k := fun k hk =>
    Finset.sum_nonneg fun i hi => mul_nonneg (hμ i hi) (hf k hk i hi)
  by_cases hzero : ∃ k₀ ∈ S, A k₀ = 0
  · obtain ⟨k₀, hk₀, hAk₀⟩ := hzero
    have hRHS : ∏ k ∈ S, A k ^ θ k = 0 := by
      refine Finset.prod_eq_zero hk₀ ?_
      rw [hAk₀, Real.zero_rpow (hθ k₀ hk₀).ne']
    rw [hRHS]
    have hLHS : ∑ i ∈ I, μ i * ∏ k ∈ S, f k i ^ θ k = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi0 : μ i * f k₀ i = 0 := by
        have hsum0 : ∑ j ∈ I, μ j * f k₀ j = 0 := hAk₀
        exact (Finset.sum_eq_zero_iff_of_nonneg
          (fun j hj => mul_nonneg (hμ j hj) (hf k₀ hk₀ j hj))).1 hsum0 i hi
      rcases mul_eq_zero.1 hi0 with hμi | hfi
      · rw [hμi, zero_mul]
      · have hp0 : ∏ k ∈ S, f k i ^ θ k = 0 := by
          refine Finset.prod_eq_zero hk₀ ?_
          rw [hfi, Real.zero_rpow (hθ k₀ hk₀).ne']
        rw [hp0, mul_zero]
    rw [hLHS]
  · push Not at hzero
    have hA_pos : ∀ k ∈ S, 0 < A k := fun k hk => lt_of_le_of_ne (hA_nonneg k hk) (Ne.symm (hzero k hk))
    set P : ℝ := ∏ k ∈ S, A k ^ θ k
    have hP_pos : 0 < P := Finset.prod_pos fun k hk => Real.rpow_pos_of_pos (hA_pos k hk) (θ k)
    rw [← div_le_one hP_pos]
    calc (∑ i ∈ I, μ i * ∏ k ∈ S, f k i ^ θ k) / P
        = ∑ i ∈ I, μ i * ∏ k ∈ S, (f k i / A k) ^ θ k := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [mul_div_assoc]
          congr 1
          have hdiv : ∀ k ∈ S, (f k i / A k) ^ θ k = f k i ^ θ k / A k ^ θ k := fun k hk =>
            Real.div_rpow (hf k hk i hi) (hA_pos k hk).le (θ k)
          rw [Finset.prod_congr rfl hdiv, Finset.prod_div_distrib]
      _ ≤ ∑ i ∈ I, μ i * ∑ k ∈ S, θ k * (f k i / A k) := by
          refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hμ i hi)
          exact Real.geom_mean_le_arith_mean_weighted S θ (fun k => f k i / A k)
            (fun k hk => (hθ k hk).le) hθsum
            (fun k hk => div_nonneg (hf k hk i hi) (hA_pos k hk).le)
      _ = ∑ k ∈ S, θ k * ((∑ i ∈ I, μ i * f k i) / A k) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.sum_div, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          ring
      _ = ∑ k ∈ S, θ k := by
          refine Finset.sum_congr rfl fun k hk => ?_
          change θ k * (A k / A k) = θ k
          rw [div_self (hA_pos k hk).ne', mul_one]
      _ = 1 := hθsum

/-- Concave-power sum bound: `∑_{u ∈ S} g(u)^α ≤ |S| · (∑_{u ∈ S} g(u))^α` for `0 < α < 1`, `S ≠ ∅`. -/
private lemma sum_rpow_le_card_mul {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (g : ι → ℝ) (hg : ∀ u ∈ S, 0 ≤ g u) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∑ u ∈ S, g u ^ α ≤ (S.card : ℝ) * (∑ u ∈ S, g u) ^ α := by
  have h1α : 0 < 1 - α := by linarith
  have hhold := weighted_holder_finset S (univ : Finset Bool)
    (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
    (fun b u => if b then g u else 1)
    (fun b _ u hu => by cases b <;> simp [hg u hu])
    (fun b => if b then α else 1 - α)
    (fun b _ => by cases b <;> simp [hα0, h1α])
    (by simp)
  simp at hhold
  have hcard1 : (1 : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast hS.card_pos
  have hpow : (S.card : ℝ) ^ (1 - α) ≤ (S.card : ℝ) := by
    calc (S.card : ℝ) ^ (1 - α) ≤ (S.card : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hcard1 (by linarith)
      _ = (S.card : ℝ) := Real.rpow_one _
  calc ∑ u ∈ S, g u ^ α
      ≤ (∑ u ∈ S, g u) ^ α * (S.card : ℝ) ^ (1 - α) := hhold
    _ ≤ (∑ u ∈ S, g u) ^ α * (S.card : ℝ) :=
        mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (Finset.sum_nonneg hg) α)
    _ = (S.card : ℝ) * (∑ u ∈ S, g u) ^ α := mul_comm _ _

/-- Elementary power-of-sum bound `(a + b)^h ≤ 2^h (a^h + b^h)` for `a, b ≥ 0`, `h > 0`. -/
private lemma add_rpow_le_two_rpow_mul_add {a b h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 < h) :
    (a + b) ^ h ≤ (2 : ℝ) ^ h * (a ^ h + b ^ h) := by
  have hm0 : 0 ≤ max a b := le_trans ha (le_max_left a b)
  have h1 : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have h2 : (max a b) ^ h ≤ a ^ h + b ^ h := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]; linarith [Real.rpow_nonneg ha h]
    · rw [max_eq_left hba]; linarith [Real.rpow_nonneg hb h]
  calc (a + b) ^ h ≤ (2 * max a b) ^ h := Real.rpow_le_rpow (add_nonneg ha hb) h1 hh.le
    _ = (2 : ℝ) ^ h * (max a b) ^ h := Real.mul_rpow (by norm_num) hm0
    _ ≤ (2 : ℝ) ^ h * (a ^ h + b ^ h) := mul_le_mul_of_nonneg_left h2 (by positivity)

/-! ## §2. Damping multiplicativity and `dampCharge` comparison -/

section damping

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

private lemma dampStep_add (Dp : V → ℝ) (rb b₁ b₂ t : ℕ) (w : Word d t) (ℓ : Letter d) :
    P.dampStep Dp rb (b₁ + b₂) t w ℓ = P.dampStep Dp rb b₁ t w ℓ * P.dampStep Dp rb b₂ t w ℓ := by
  unfold DirectedProblem.dampStep
  cases P.run w with
  | none => simp
  | some st =>
    simp only [pow_add]
    split_ifs <;> ring

private lemma dampU_add (Dp : V → ℝ) (rb b₁ b₂ : ℕ) : ∀ {t : ℕ} (w : Word d t),
    P.dampU Dp rb (b₁ + b₂) t w = P.dampU Dp rb b₁ t w * P.dampU Dp rb b₂ t w
  | 0, _ => by simp [DirectedProblem.dampU, Dw]
  | t + 1, w => by
    have ih := dampU_add Dp rb b₁ b₂ (Fin.tail w)
    simp only [DirectedProblem.dampU, Dw] at ih ⊢
    rw [ih, dampStep_add]
    ring

private lemma Hlab_damp_add (Dp : V → ℝ) (rb b₁ b₂ : ℕ) {t : ℕ} (w : Word d t)
    (lab : Fin t → Fin d → ℂ) :
    Hlab P Dp rb (b₁ + b₂) w lab =
      ((P.dampU Dp rb b₂ t w : ℝ) : ℂ) * Hlab P Dp rb b₁ w lab := by
  unfold Hlab
  split_ifs
  · rw [dampU_add]
    push_cast
    ring
  · simp

private lemma bareLiveP_of_live {t : ℕ} {w : Word d t} (hw : P.live w) : P.bareLiveP t w := by
  obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hw
  obtain ⟨bs, hbs, -⟩ := P.live_bare w st hst
  simp [DirectedProblem.bareLiveP, hbs]

private lemma dampCharge_nonneg (Dp : V → ℝ) (hDp : ∀ v, 0 ≤ Dp v) (rb t : ℕ) (w : Word d t) :
    0 ≤ P.dampCharge Dp rb t w :=
  sdl_cumSum_nonneg _ _ (P.sdl_charge_nonneg Dp hDp rb) t w

open Classical in
private lemma cumSum_bareClose_le_dampCharge_aux (Dp : V → ℝ) (hDp : ∀ v, 0 ≤ Dp v)
    {r' rb : ℕ} (hr : r' ≤ rb + 1) :
    ∀ {t : ℕ} (w : Word d t), P.live w →
      cumSum P.bareLiveP (P.bareCloseInd r') t w ≤ P.dampCharge Dp rb t w
  | 0, _, _ => le_rfl
  | t + 1, w, hw => by
    have hw' : P.live (Fin.tail w) := by
      have hext : ext (Fin.tail w) (w 0) = w := Fin.cons_self_tail w
      exact P.live_of_ext (Fin.tail w) (w 0) (by rw [hext]; exact hw)
    have hbl' : P.bareLiveP t (Fin.tail w) := bareLiveP_of_live P hw'
    have ih := cumSum_bareClose_le_dampCharge_aux Dp hDp hr (Fin.tail w) hw'
    show cumSum P.bareLiveP (P.bareCloseInd r') t (Fin.tail w) +
          (if P.bareLiveP t (Fin.tail w) then P.bareCloseInd r' t (Fin.tail w) else 0) ≤
        cumSum P.liveP (fun s u => P.chargeD Dp s u + P.bareCloseInd (rb + 1) s u) t (Fin.tail w) +
          (if P.liveP t (Fin.tail w) then
            P.chargeD Dp t (Fin.tail w) + P.bareCloseInd (rb + 1) t (Fin.tail w) else 0)
    rw [if_pos hbl', if_pos (show P.liveP t (Fin.tail w) from hw')]
    have hch : 0 ≤ P.chargeD Dp t (Fin.tail w) := by
      unfold DirectedProblem.chargeD
      cases P.run (Fin.tail w) with
      | none => exact le_rfl
      | some st => exact hDp st.cur
    have hbc : P.bareCloseInd r' t (Fin.tail w) ≤ P.bareCloseInd (rb + 1) t (Fin.tail w) := by
      unfold DirectedProblem.bareCloseInd
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (AH.bareClose_mono P hr h1) h2
      · exact zero_le_one
      · exact le_rfl
    change cumSum P.bareLiveP (P.bareCloseInd r') t (Fin.tail w) + P.bareCloseInd r' t (Fin.tail w) ≤
      P.dampCharge Dp rb t (Fin.tail w) +
        (P.chargeD Dp t (Fin.tail w) + P.bareCloseInd (rb + 1) t (Fin.tail w))
    linarith

private lemma cumSum_bareClose_le_dampCharge (Dp : V → ℝ) (hDp : ∀ v, 0 ≤ Dp v)
    {r' rb : ℕ} (hr : r' ≤ rb + 1) {t : ℕ} {w : Word d t} (hw : P.live w) :
    cumSum P.bareLiveP (P.bareCloseInd r') t w + P.bareCloseInd r' t w ≤
      1 + P.dampCharge Dp rb t w := by
  have h1 : P.bareCloseInd r' t w ≤ 1 := by
    unfold DirectedProblem.bareCloseInd; split_ifs <;> norm_num
  linarith [cumSum_bareClose_le_dampCharge_aux P Dp hDp hr w hw]

end damping

/-! ## §3. Quadrature margin and slot/root label matching -/

section labels

variable {d : ℕ}

private lemma p0_mem_Ioo (hd : 2 ≤ d) : 0 < p0 d ∧ p0 d < 1 := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold p0
  constructor
  · positivity
  · rw [div_lt_one (by linarith)]; linarith

private lemma exists_quadrature_margin (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ p0 d ∧ p0 d ≤ 1 - δ ∧
      ∀ l : Fin m, δ ≤ Qd.node l ∧ Qd.node l ≤ 1 - δ := by
  have hne : (univ : Finset (Fin m)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h0 := Qd.exact 0 (Nat.zero_le _)
    simp [h] at h0
  set mNode : ℝ := (univ : Finset (Fin m)).inf' hne (fun l => min (Qd.node l) (1 - Qd.node l))
  have hmNode_pos : 0 < mNode := by
    rw [Finset.lt_inf'_iff]
    intro l _
    have hl := Qd.node_mem l
    exact lt_min hl.1 (by linarith)
  obtain ⟨hp0, hp1⟩ := p0_mem_Ioo hd
  set δ : ℝ := min (min (p0 d) (1 - p0 d)) mNode
  refine ⟨δ, lt_min (lt_min hp0 (by linarith)) hmNode_pos, ?_, ?_, fun l => ?_⟩
  · exact le_trans (min_le_left _ _) (min_le_left _ _)
  · have : δ ≤ 1 - p0 d := le_trans (min_le_left _ _) (min_le_right _ _)
    linarith
  · have hle : δ ≤ min (Qd.node l) (1 - Qd.node l) :=
      le_trans (min_le_right _ _) (Finset.inf'_le _ (mem_univ l))
    exact ⟨le_trans hle (min_le_left _ _), by linarith [le_trans hle (min_le_right _ _)]⟩

private lemma dirDs_abs_le_one (hd : 2 ≤ d) {m t : ℕ} (Qd : Quadrature d m)
    (ρ : Fin t → Fin m) (k : Fin t) : |dirDs Qd ρ k| ≤ 1 := by
  unfold dirDs
  have h1 := Qd.node_mem (ρ (Fin.rev k))
  have h2 := p0_mem_Ioo hd
  rw [abs_le]
  constructor <;> linarith

private lemma dirEs_abs_le_one {m t : ℕ} (Qd : Quadrature d m) (w : Word d t)
    (ρ : Fin t → Fin m) (k : Fin t) (s : Fin d) : |dirEs Qd w ρ k s| ≤ 1 := by
  unfold dirEs markOf
  have h1 := Qd.node_mem (ρ (Fin.rev k))
  rw [abs_le]
  split_ifs <;> constructor <;> linarith

/-- Real slot labels `p₀ + x D_k + y E_{k,s}`. -/
private def slotLabR {m t : ℕ} (Qd : Quadrature d m) (w : Word d t) (ρ : Fin t → Fin m)
    (x y : ℝ) (k : Fin t) (s : Fin d) : ℝ :=
  p0 d + x * dirDs Qd ρ k + y * dirEs Qd w ρ k s

private lemma slotLabR_cast {m t : ℕ} (Qd : Quadrature d m) (w : Word d t) (ρ : Fin t → Fin m)
    (x y : ℝ) (k : Fin t) (s : Fin d) :
    ((slotLabR Qd w ρ x y k s : ℝ) : ℂ) = slotLab Qd w ρ (x : ℂ) (y : ℂ) k s := by
  unfold slotLabR slotLab
  push_cast
  rfl

private lemma slotLabR_mem_Icc (hd : 2 ≤ d) {m t : ℕ} (Qd : Quadrature d m) (w : Word d t)
    (ρ : Fin t → Fin m) {δ x₀ b₁ b₂ : ℝ}
    (hδp0 : δ ≤ p0 d) (hδp1 : p0 d ≤ 1 - δ)
    (hδn : ∀ l : Fin m, δ ≤ Qd.node l ∧ Qd.node l ≤ 1 - δ)
    (hx₀0 : 0 ≤ x₀) (hx₀1 : x₀ ≤ 1) (hb : |b₁| + |b₂| ≤ δ) (k : Fin t) (s : Fin d) :
    0 ≤ slotLabR Qd w ρ (x₀ + b₁) b₂ k s ∧ slotLabR Qd w ρ (x₀ + b₁) b₂ k s ≤ 1 := by
  have heq : slotLabR Qd w ρ (x₀ + b₁) b₂ k s =
      ((1 - x₀) * p0 d + x₀ * Qd.node (ρ (Fin.rev k))) +
        b₁ * dirDs Qd ρ k + b₂ * dirEs Qd w ρ k s := by
    unfold slotLabR dirDs; ring
  rw [heq]
  have hn := hδn (ρ (Fin.rev k))
  have hconv0 : δ ≤ (1 - x₀) * p0 d + x₀ * Qd.node (ρ (Fin.rev k)) := by nlinarith
  have hconv1 : (1 - x₀) * p0 d + x₀ * Qd.node (ρ (Fin.rev k)) ≤ 1 - δ := by nlinarith
  have hd1 : |b₁ * dirDs Qd ρ k| ≤ |b₁| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (dirDs_abs_le_one hd Qd ρ k)
  have hd2 : |b₂ * dirEs Qd w ρ k s| ≤ |b₂| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (dirEs_abs_le_one Qd w ρ k s)
  have h1 := abs_le.1 hd1
  have h2 := abs_le.1 hd2
  constructor <;> linarith

private lemma norm_slotLab_le_four (hd : 2 ≤ d) {m t : ℕ} (Qd : Quadrature d m) (w : Word d t)
    (ρ : Fin t → Fin m) {x₀ : ℝ} (hx₀0 : 0 ≤ x₀) (hx₀1 : x₀ ≤ 1)
    {v₁ v₂ : ℂ} (hv₁ : ‖v₁‖ ≤ 1) (hv₂ : ‖v₂‖ ≤ 1) (k : Fin t) (s : Fin d) :
    ‖slotLab Qd w ρ ((x₀ : ℂ) + v₁) v₂ k s‖ ≤ 4 := by
  have heq : slotLab Qd w ρ ((x₀ : ℂ) + v₁) v₂ k s =
      (((1 - x₀) * p0 d + x₀ * Qd.node (ρ (Fin.rev k)) : ℝ) : ℂ) +
        v₁ * (dirDs Qd ρ k : ℂ) + v₂ * (dirEs Qd w ρ k s : ℂ) := by
    unfold slotLab dirDs; push_cast; ring
  rw [heq]
  have hp := p0_mem_Ioo hd
  have hn := Qd.node_mem (ρ (Fin.rev k))
  have hc0 : 0 ≤ (1 - x₀) * p0 d + x₀ * Qd.node (ρ (Fin.rev k)) := by nlinarith
  have hc1 : (1 - x₀) * p0 d + x₀ * Qd.node (ρ (Fin.rev k)) ≤ 1 := by nlinarith
  have hA : ‖(((1 - x₀) * p0 d + x₀ * Qd.node (ρ (Fin.rev k)) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc0]; exact hc1
  have hB : ‖v₁ * (dirDs Qd ρ k : ℂ)‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_one₀ hv₁ (abs_nonneg _) (dirDs_abs_le_one hd Qd ρ k)
  have hC : ‖v₂ * (dirEs Qd w ρ k s : ℂ)‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_one₀ hv₂ (abs_nonneg _) (dirEs_abs_le_one Qd w ρ k s)
  calc ‖(((1 - x₀) * p0 d + x₀ * Qd.node (ρ (Fin.rev k)) : ℝ) : ℂ) +
          v₁ * (dirDs Qd ρ k : ℂ) + v₂ * (dirEs Qd w ρ k s : ℂ)‖
      ≤ ‖(((1 - x₀) * p0 d + x₀ * Qd.node (ρ (Fin.rev k)) : ℝ) : ℂ) +
          v₁ * (dirDs Qd ρ k : ℂ)‖ + ‖v₂ * (dirEs Qd w ρ k s : ℂ)‖ := norm_add_le _ _
    _ ≤ ‖(((1 - x₀) * p0 d + x₀ * Qd.node (ρ (Fin.rev k)) : ℝ) : ℂ)‖ +
          ‖v₁ * (dirDs Qd ρ k : ℂ)‖ + ‖v₂ * (dirEs Qd w ρ k s : ℂ)‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ 1 + 1 + 1 := by linarith
    _ ≤ 4 := by norm_num

private lemma ordRoot_unique_slot {V : Type*} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) {m t : ℕ} (Qd : Quadrature d m) (w : Word d t)
    (ρ : Fin t → Fin m) {i : V} (hi : i ∈ ordRoots P w)
    {k : Fin t} {s : Fin d} (hs : s ∈ sideSlots (letterAt w k)) (hslot : slotAt P w k s = some i) :
    dirD P Qd w ρ i = dirDs Qd ρ k ∧ dirE P Qd w ρ i = dirEs Qd w ρ k s := by
  have hcnt : ∑ k' : Fin t, (slotsTo P w k' i).card = 1 := (mem_filter.1 hi).2.1
  have hmem : s ∈ slotsTo P w k i := mem_filter.2 ⟨hs, hslot⟩
  have hge1 : 1 ≤ (slotsTo P w k i).card := Finset.card_pos.2 ⟨s, hmem⟩
  have hle1 : (slotsTo P w k i).card ≤ 1 := by
    rw [← hcnt]
    exact Finset.single_le_sum (f := fun k' => (slotsTo P w k' i).card)
      (fun _ _ => Nat.zero_le _) (mem_univ k)
  have hcard1 : (slotsTo P w k i).card = 1 := le_antisymm hle1 hge1
  have hrest : ∀ k' : Fin t, k' ≠ k → slotsTo P w k' i = ∅ := by
    intro k' hk'
    have hsum_pair : (slotsTo P w k i).card + (slotsTo P w k' i).card ≤ 1 := by
      rw [← hcnt]
      have hsub : ({k, k'} : Finset (Fin t)) ⊆ univ := subset_univ _
      have := Finset.sum_le_sum_of_subset (f := fun j => (slotsTo P w j i).card) hsub
      rwa [Finset.sum_pair hk'.symm] at this
    have hc0 : (slotsTo P w k' i).card = 0 := by omega
    exact Finset.card_eq_zero.1 hc0
  have hsing : slotsTo P w k i = {s} := by
    obtain ⟨s', hs'⟩ := Finset.card_eq_one.1 hcard1
    have hss : s = s' := mem_singleton.1 (hs' ▸ hmem)
    rw [hs', hss]
  constructor
  · unfold dirD
    rw [Finset.sum_eq_single k]
    · simp [hcard1]
    · intro k' _ hk'; simp [hrest k' hk']
    · intro hk; exact absurd (mem_univ k) hk
  · unfold dirE
    rw [Finset.sum_eq_single k]
    · simp [hsing]
    · intro k' _ hk'; simp [hrest k' hk']
    · intro hk; exact absurd (mem_univ k) hk

private lemma slotLab_eq_rootLabC {V : Type*} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) {m t : ℕ} (Qd : Quadrature d m) (w : Word d t)
    (ρ : Fin t → Fin m) {Y : Finset V} (hY : Y ⊆ ordRoots P w) (x y : ℂ)
    (k : Fin t) (s : Fin d) (hs : s ∈ sideSlots (letterAt w k)) (i : V) (hi : i ∈ Y)
    (hslot : slotAt P w k s = some i) :
    slotLab Qd w ρ x y k s = rootLabC P Qd w ρ x y i := by
  obtain ⟨hD, hE⟩ := ordRoot_unique_slot P Qd w ρ (hY hi) hs hslot
  unfold slotLab rootLabC
  rw [hD, hE]

private lemma slotLabR_eq_rootLabR {V : Type*} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) {m t : ℕ} (Qd : Quadrature d m) (w : Word d t)
    (ρ : Fin t → Fin m) {Y : Finset V} (hY : Y ⊆ ordRoots P w) (x y : ℝ)
    (k : Fin t) (s : Fin d) (hs : s ∈ sideSlots (letterAt w k)) (i : V) (hi : i ∈ Y)
    (hslot : slotAt P w k s = some i) :
    slotLabR Qd w ρ x y k s = rootLabR P Qd w ρ x y i := by
  obtain ⟨hD, hE⟩ := ordRoot_unique_slot P Qd w ρ (hY hi) hs hslot
  unfold slotLabR rootLabR
  rw [hD, hE]

private lemma rootLabR_mem_Icc (hd : 2 ≤ d) {V : Type*} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) {m t : ℕ} (Qd : Quadrature d m) (w : Word d t)
    (ρ : Fin t → Fin m) {δ x₀ b₁ b₂ : ℝ}
    (hδp0 : δ ≤ p0 d) (hδp1 : p0 d ≤ 1 - δ)
    (hδn : ∀ l : Fin m, δ ≤ Qd.node l ∧ Qd.node l ≤ 1 - δ)
    (hx₀0 : 0 ≤ x₀) (hx₀1 : x₀ ≤ 1) (hb : |b₁| + |b₂| ≤ δ)
    {i : V} (hi : i ∈ ordRoots P w) :
    0 ≤ rootLabR P Qd w ρ (x₀ + b₁) b₂ i ∧ rootLabR P Qd w ρ (x₀ + b₁) b₂ i ≤ 1 := by
  have hcnt : ∑ k : Fin t, (slotsTo P w k i).card = 1 := (mem_filter.1 hi).2.1
  have hne : ∃ k ∈ (univ : Finset (Fin t)), (slotsTo P w k i).card ≠ 0 := by
    by_contra h
    push Not at h
    have : ∑ k : Fin t, (slotsTo P w k i).card = 0 := Finset.sum_eq_zero h
    omega
  obtain ⟨k, _, hk⟩ := hne
  obtain ⟨s, hs⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hk)
  obtain ⟨hs_side, hs_slot⟩ := mem_filter.1 hs
  rw [← slotLabR_eq_rootLabR P Qd w ρ Subset.rfl (x₀ + b₁) b₂ k s hs_side i hi hs_slot]
  exact slotLabR_mem_Icc hd Qd w ρ hδp0 hδp1 hδn hx₀0 hx₀1 hb k s

end labels

/-! ## §4. Positivity of `Kext`, `labF`, `hcZsq` and `avgSgnT` at zero signs -/

section nonneg

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

private lemma Kext_nonneg (hd : 2 ≤ d) (P : DirectedProblem V d) (Dp : V → ℝ)
    (hDp : ∀ v, 0 ≤ Dp v ∧ Dp v ≤ 1) (rb bexp : ℕ) {t : ℕ} (w : Word d t) :
    0 ≤ Kext P Dp rb bexp w := by
  unfold Kext
  have hU : 0 ≤ P.dampU Dp rb bexp t w :=
    (AH.dampU_antitone P (fun v => ⟨(hDp v).1, (hDp v).2.trans (by norm_num)⟩)
      le_rfl le_rfl t w).1
  have hq : 0 ≤ (qd d)⁻¹ ^ t := pow_nonneg (inv_nonneg.2 (qd_pos hd).le) t
  have hZ1 : 0 ≤ Z P.G (lamc d) (SCClkRows.extV P (SCGreen.barePath P w)) :=
    (Z_pos (lamc_pos hd).le _).le
  have hZ2 : 0 ≤ Z P.G (lamc d) P.S := (Z_pos (lamc_pos hd).le _).le
  exact mul_nonneg (mul_nonneg hU hq) (div_nonneg hZ1 hZ2)

private lemma labF_nonneg (hd : 2 ≤ d) (P : DirectedProblem V d) (l : List V) (u : V → ℝ)
    (hu : ∀ i ∈ SCForest.exX P l, 0 ≤ u i ∧ u i ≤ 1) : 0 ≤ SCScores.labF P l u := by
  unfold SCScores.labF SCClock.hcE
  have hlam : 0 ≤ lamc d := (lamc_pos hd).le
  have hZ : 0 < SCClock.Zw P.GS (fun _ => lamc d) (SCClkRows.extV P l) :=
    SCClock.Zw_pos (fun _ => hlam) _
  refine div_nonneg (Finset.sum_nonneg fun J _ => mul_nonneg
    (Finset.prod_nonneg fun _ _ => hlam) (Finset.prod_nonneg fun i hi => ?_)) hZ.le
  obtain ⟨hu0, hu1⟩ := hu i hi
  have hq0 : 0 < qd d := qd_pos hd
  have hq1 : qd d < 1 := qd_lt_one hd
  have hinv : 1 < (qd d)⁻¹ := (one_lt_inv₀ hq0).2 hq1
  unfold Xsp spinO spinV
  by_cases hJ : i ∈ J
  · simp only [hJ, if_true, sub_self, zero_div, zero_sub]; linarith
  · simp only [hJ, if_false, sub_zero, one_div]; nlinarith

private lemma hcZsq_nonneg (P : DirectedProblem V d) (l : List V) (u : V → ℝ) :
    0 ≤ SCScores.hcZsq P l u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma avgSgnT_const {t : ℕ} (a : ℝ) :
    avgSgnT (d := d) (t := t) (fun _ => a) = a := by
  unfold avgSgnT
  rw [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, ← pow_mul, mul_comm d t]
  push_cast
  rw [← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, one_mul]

open Classical in
private lemma augLiveAt_eq_prod_sum (P : DirectedProblem V d) {m : ℕ} (Qd : Quadrature d m)
    (t : ℕ) (f : Word d t → (Fin t → Fin m) → ℝ) :
    augLiveAt P Qd t f =
      ∑ x : Word d t × (Fin t → Fin m),
        (if P.live x.1 then mass d t * postW Qd x.1 x.2 else 0) * f x.1 x.2 := by
  unfold augLiveAt
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : P.live w
  · simp only [if_pos hw, Finset.mul_sum, mul_assoc]
  · simp only [if_neg hw, zero_mul, Finset.sum_const_zero]

private lemma augLiveAt_le_of_augCharge (P : DirectedProblem V d) {m : ℕ} (Qd : Quadrature d m)
    {t n : ℕ} {c C : ℝ} {Z : Word d t → (Fin t → Fin m) → ℝ}
    (hZ : AugCharge Qd t n c C Z) :
    augLiveAt P Qd t (fun w ρ => Real.exp (c * Z w ρ)) ≤ (2 * (n : ℝ) + 2) ^ C := by
  calc augLiveAt P Qd t (fun w ρ => Real.exp (c * Z w ρ))
      ≤ ∑ w : Word d t, mass d t * ∑ ρ, postW Qd w ρ * Real.exp (c * Z w ρ) := by
        unfold augLiveAt
        refine Finset.sum_le_sum fun w _ => ?_
        split_ifs
        · exact le_rfl
        · have hm : 0 ≤ mass d t := by unfold mass; positivity
          exact mul_nonneg hm (Finset.sum_nonneg fun ρ _ =>
            mul_nonneg (postW_nonneg Qd w ρ) (Real.exp_pos _).le)
    _ ≤ (2 * (n : ℝ) + 2) ^ C := hZ.2

end nonneg

/-! ## §5. Near-observed ordinary roots and pathwise / Hölder glue -/

section glue

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

open Classical in
private lemma ordRoots_sdiff_ordFar_subset_nearChordRoots (P : DirectedProblem V d)
    {t : ℕ} (w : Word d t) (par : V → Option V) (L : ℕ) :
    ordRoots P w \ ordFar P w par L ⊆
      SCSparse.nearChordRoots (SCForest.exH P (SCGreen.barePath P w))
        (SCForest.exX P (SCGreen.barePath P w)) par 1 := by
  intro i hi
  rw [mem_sdiff] at hi
  obtain ⟨hi_ord, hi_nfar⟩ := hi
  unfold ordFar at hi_nfar
  rw [mem_filter] at hi_nfar
  push Not at hi_nfar
  obtain ⟨z, hz, hiz⟩ := hi_nfar hi_ord
  unfold SCArms.crowdSet at hz
  rw [mem_filter] at hz
  obtain ⟨_, e, he, _, hze⟩ := hz
  unfold SCSparse.nearChordRoots
  rw [mem_filter]
  refine ⟨ordRoots_subset P w hi_ord, e, he, z, hze, ?_⟩
  by_cases h : i = z
  · subst h
    exact ⟨SimpleGraph.Walk.nil, by simp⟩
  · exact ⟨SimpleGraph.Walk.cons (hiz h) SimpleGraph.Walk.nil, by simp⟩

/-- Pathwise step of `[XTUBE-GLUE]`: combines `[EXC]` (a)/(b), `[SEG]`, `[EXC-COUNT]` and extra
damping `Δ = bexp - b_base` on a single live `(w, ρ)`. -/
private lemma xtube_pathwise_bound (hd : 2 ≤ d) {m t : ℕ} (P : DirectedProblem V d)
    (Qd : Quadrature d m) (Dp : V → ℝ) (hDp : ∀ v, 0 ≤ Dp v ∧ Dp v ≤ 1)
    {rb b_base bexp Δ : ℕ} (hbexp_eq : bexp = b_base + Δ)
    {CE Cseg c₁ c₆ h₆ h₄ ε w₀ w_b w_Z δQ aT M_exc K_R : ℝ}
    (hCE0 : 0 ≤ CE) (hCseg0 : 0 ≤ Cseg) (hh₆_pos : 0 < h₆) (hh₄_pos : 0 < h₄)
    (hε_pos : 0 < ε) (hε_le_eig : ε ≤ 1 / 8)
    (hw₀_eq : w₀ = 2 * (1 - 4 * ε) / h₆) (hwb_eq : w_b = 2 * ε / h₄)
    (hw₀_pos : 0 < w₀) (hw₀_lt1 : w₀ < 1)
    (h2Cseg_Z : 2 * Cseg * ε ≤ w_Z * c₁) (h2Cseg_zsq : 2 * Cseg * ε ≤ w₀ * c₆)
    (hδQ_pos : 0 < δQ) (hδp0 : δQ ≤ p0 d) (hδp1 : p0 d ≤ 1 - δQ)
    (hδn : ∀ l : Fin m, δQ ≤ Qd.node l ∧ Qd.node l ≤ 1 - δQ)
    (htest_sum : ∀ b : Fin 4, |(testPt aT b).1| + |(testPt aT b).2| ≤ δQ)
    (hKR_eq : K_R = (3 * CE + 2 * Real.log 2 + Cseg / 4) * M_exc)
    (hΔ_real : K_R ≤ (Δ : ℝ))
    {w : Word d t} {ρ : Fin t → Fin m} (hw : P.live w)
    {Y : Finset V} (hY_sub : Y ⊆ ordRoots P w)
    (hexc_le : 1 + (nExc P w : ℝ) + ((ordRoots P w \ Y).card : ℝ) ≤
      M_exc * (1 + P.dampCharge Dp rb t w))
    {x₀ : ℝ} (hx₀0 : 0 ≤ x₀) (hx₀1 : x₀ ≤ 1)
    {x y v₁ : ℂ}
    {Zw : ℝ} (hZ0 : 0 ≤ Zw)
    (hExc_a : ‖Hlab P Dp rb b_base w (slotLab Qd w ρ x y)‖ ≤
      Real.exp (CE * (1 + (nExc P w : ℝ) + ((ordRoots P w \ Y).card : ℝ))) *
        Kext P Dp rb b_base w *
        ∑ U ∈ (SCForest.exX P (SCGreen.barePath P w) \ Y).powerset,
          ‖labFC P (SCGreen.barePath P w) (pinGlue Y (rootLabC P Qd w ρ ((x₀ : ℂ) + v₁) y) U)‖)
    (hExc_b0 : ∀ U ⊆ SCForest.exX P (SCGreen.barePath P w) \ Y,
      Kext P Dp rb b_base w * SCScores.labF P (SCGreen.barePath P w)
          (pinGlue Y (rootLabR P Qd w ρ x₀ 0) U) ≤
        Real.exp (CE * (1 + (nExc P w : ℝ) + ((ordRoots P w \ Y).card : ℝ))) *
          ‖Hlab P Dp rb b_base w (slotLab Qd w ρ (x₀ : ℂ) 0)‖)
    (hExc_bb : ∀ (b : Fin 4), ∀ U ⊆ SCForest.exX P (SCGreen.barePath P w) \ Y,
      Kext P Dp rb b_base w * SCScores.labF P (SCGreen.barePath P w)
          (pinGlue Y (rootLabR P Qd w ρ (x₀ + (testPt aT b).1) (testPt aT b).2) U) ≤
        Real.exp (CE * (1 + (nExc P w : ℝ) + ((ordRoots P w \ Y).card : ℝ))) *
          ‖Hlab P Dp rb b_base w (slotLab Qd w ρ ((x₀ + (testPt aT b).1 : ℝ) : ℂ)
            (((testPt aT b).2 : ℝ) : ℂ))‖)
    (hSeg_U : ∀ U ⊆ SCForest.exX P (SCGreen.barePath P w) \ Y,
      ‖labFC P (SCGreen.barePath P w) (pinGlue Y (rootLabC P Qd w ρ ((x₀ : ℂ) + v₁) y) U)‖ ≤
        Real.exp (Cseg * ε * (Zw + ((SCForest.exX P (SCGreen.barePath P w) \ Y).card : ℝ) +
            SCScores.hcZsq P (SCGreen.barePath P w) (pinGlue Y (rootLabR P Qd w ρ x₀ 0) U))) *
          SCScores.labF P (SCGreen.barePath P w) (pinGlue Y (rootLabR P Qd w ρ x₀ 0) U) ^
            (1 - 4 * ε) *
          ∏ b : Fin 4, (SCScores.labF P (SCGreen.barePath P w)
              (pinGlue Y (rootLabR P Qd w ρ x₀ 0) U) +
            SCScores.labF P (SCGreen.barePath P w)
              (pinGlue Y (rootLabR P Qd w ρ (x₀ + (testPt aT b).1) (testPt aT b).2) U)) ^ ε) :
    ‖Hlab P Dp rb bexp w (slotLab Qd w ρ x y)‖ ^ 2 ≤
      Real.exp K_R *
        ((∑ U ∈ (SCForest.exX P (SCGreen.barePath P w) \ Y).powerset,
            (Kext P Dp rb b_base w * SCScores.labF P (SCGreen.barePath P w)
              (pinGlue Y (rootLabR P Qd w ρ x₀ 0) U)) ^ h₆ *
            Real.exp (c₆ * SCScores.hcZsq P (SCGreen.barePath P w)
              (pinGlue Y (rootLabR P Qd w ρ x₀ 0) U))) ^ w₀ *
          Real.exp (c₁ * Zw) ^ w_Z *
          ∏ b : Fin 4, ((‖Hlab P Dp rb b_base w (slotLab Qd w ρ (x₀ : ℂ) 0)‖ +
            ‖Hlab P Dp rb b_base w (slotLab Qd w ρ ((x₀ + (testPt aT b).1 : ℝ) : ℂ)
              (((testPt aT b).2 : ℝ) : ℂ))‖) ^ h₄) ^ w_b) := by
  set l := SCGreen.barePath P w
  set X := SCForest.exX P l
  set S := (X \ Y).powerset
  set K := Kext P Dp rb b_base w
  set R := P.dampCharge Dp rb t w
  set E_exc : ℝ := Real.exp (CE * (1 + (nExc P w : ℝ) + ((ordRoots P w \ Y).card : ℝ)))
  set A₀ : ℝ := ‖Hlab P Dp rb b_base w (slotLab Qd w ρ (x₀ : ℂ) 0)‖
  let Ab : Fin 4 → ℝ := fun b =>
    ‖Hlab P Dp rb b_base w (slotLab Qd w ρ ((x₀ + (testPt aT b).1 : ℝ) : ℂ)
      (((testPt aT b).2 : ℝ) : ℂ))‖
  let Fc : Finset V → ℝ := fun U =>
    ‖labFC P l (pinGlue Y (rootLabC P Qd w ρ ((x₀ : ℂ) + v₁) y) U)‖
  let F₀ : Finset V → ℝ := fun U =>
    SCScores.labF P l (pinGlue Y (rootLabR P Qd w ρ x₀ 0) U)
  let Fb : Fin 4 → Finset V → ℝ := fun b U =>
    SCScores.labF P l (pinGlue Y (rootLabR P Qd w ρ (x₀ + (testPt aT b).1) (testPt aT b).2) U)
  let zsq : Finset V → ℝ := fun U =>
    SCScores.hcZsq P l (pinGlue Y (rootLabR P Qd w ρ x₀ 0) U)
  set G₆ : ℝ := ∑ U ∈ S, (K * F₀ U) ^ h₆ * Real.exp (c₆ * zsq U)
  have hK0 : 0 ≤ K := Kext_nonneg hd P Dp hDp rb b_base w
  have hR0 : 0 ≤ R := dampCharge_nonneg P Dp (fun v => (hDp v).1) rb t w
  have h1m4ε_pos : 0 < 1 - 4 * ε := by linarith only [hε_le_eig]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hE_exc_pos : 0 < E_exc := Real.exp_pos _
  -- Bound `(X \ Y).card` and `S.card`
  have hXY_card : ((X \ Y).card : ℝ) ≤ M_exc * (1 + R) := by
    have hsub_u : X \ Y ⊆ (X \ ordRoots P w) ∪ (ordRoots P w \ Y) := by
      intro i hi
      rw [mem_sdiff] at hi
      rw [mem_union, mem_sdiff, mem_sdiff]
      by_cases hio : i ∈ ordRoots P w
      · exact Or.inr ⟨hio, hi.2⟩
      · exact Or.inl ⟨hi.1, hio⟩
    have hc1 : (X \ Y).card ≤ (X \ ordRoots P w).card + (ordRoots P w \ Y).card :=
      (Finset.card_le_card hsub_u).trans (Finset.card_union_le _ _)
    have hc2 : (X \ ordRoots P w).card ≤ nExc P w := Nat.le_add_left _ _
    have hc3 : ((X \ Y).card : ℝ) ≤ (nExc P w : ℝ) + ((ordRoots P w \ Y).card : ℝ) := by
      exact_mod_cast hc1.trans (Nat.add_le_add_right hc2 _)
    linarith only [hc3, hexc_le]
  have hS_card_exp : (S.card : ℝ) ≤ Real.exp (Real.log 2 * (M_exc * (1 + R))) := by
    have hSc : (S.card : ℝ) = Real.exp (Real.log 2 * ((X \ Y).card : ℝ)) := by
      simp only [S, Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat]
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [hSc]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hXY_card hlog2_pos.le)
  -- Extra damping factor
  have hdamp_le : P.dampU Dp rb Δ t w ^ 2 ≤ Real.exp (-((Δ : ℝ) * R)) := by
    have hb := P.dampU_bounds Dp hDp rb Δ w hw
    have hU0 : 0 ≤ P.dampU Dp rb Δ t w :=
      (AH.dampU_antitone P (fun v => ⟨(hDp v).1, (hDp v).2.trans (by norm_num)⟩)
        le_rfl le_rfl t w).1
    calc P.dampU Dp rb Δ t w ^ 2
        ≤ Real.exp (-(Δ : ℝ) * R / 2) ^ 2 := pow_le_pow_left₀ hU0 hb.2 2
      _ = Real.exp (-((Δ : ℝ) * R)) := by rw [sq, ← Real.exp_add]; congr 1; ring
  have hH_split : ‖Hlab P Dp rb bexp w (slotLab Qd w ρ x y)‖ ^ 2 =
      P.dampU Dp rb Δ t w ^ 2 * ‖Hlab P Dp rb b_base w (slotLab Qd w ρ x y)‖ ^ 2 := by
    rw [hbexp_eq, Hlab_damp_add, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  -- Cauchy-Schwarz on `H_exc` (a)
  have hExca_sq : ‖Hlab P Dp rb b_base w (slotLab Qd w ρ x y)‖ ^ 2 ≤
      E_exc ^ 2 * (S.card : ℝ) * ∑ U ∈ S, (K * Fc U) ^ 2 := by
    have hcs : (∑ U ∈ S, K * Fc U) ^ 2 ≤ (S.card : ℝ) * ∑ U ∈ S, (K * Fc U) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have h1 : ‖Hlab P Dp rb b_base w (slotLab Qd w ρ x y)‖ ≤ E_exc * ∑ U ∈ S, K * Fc U := by
      simpa only [← Finset.mul_sum, mul_assoc] using hExc_a
    calc ‖Hlab P Dp rb b_base w (slotLab Qd w ρ x y)‖ ^ 2
        ≤ (E_exc * ∑ U ∈ S, K * Fc U) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = E_exc ^ 2 * (∑ U ∈ S, K * Fc U) ^ 2 := mul_pow _ _ 2
      _ ≤ E_exc ^ 2 * ((S.card : ℝ) * ∑ U ∈ S, (K * Fc U) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = E_exc ^ 2 * (S.card : ℝ) * ∑ U ∈ S, (K * Fc U) ^ 2 := by ring
  -- Nonnegativity of `F₀`, `Fb`
  have hF₀_nn : ∀ U ∈ S, 0 ≤ F₀ U := fun U _ =>
    labF_nonneg hd P l _ (pinGlue_mem_cube X Y _ U fun i hi => by
      simpa only [add_zero] using rootLabR_mem_Icc hd P Qd w ρ hδp0 hδp1 hδn hx₀0 hx₀1
        (b₁ := 0) (b₂ := 0) (by simp [hδQ_pos.le]) (hY_sub hi))
  have hFb_nn : ∀ (b : Fin 4), ∀ U ∈ S, 0 ≤ Fb b U := fun b U _ =>
    labF_nonneg hd P l _ (pinGlue_mem_cube X Y _ U fun i hi =>
      rootLabR_mem_Icc hd P Qd w ρ hδp0 hδp1 hδn hx₀0 hx₀1 (htest_sum b) (hY_sub hi))
  -- Termwise bound on `(K * Fc U)^2`
  have hU_term : ∀ U ∈ S, (K * Fc U) ^ 2 ≤
      Real.exp (2 * Cseg * ε * Zw) * Real.exp (2 * Cseg * ε * ((X \ Y).card : ℝ)) *
        E_exc ^ (8 * ε) * (∏ b : Fin 4, (A₀ + Ab b) ^ (2 * ε)) *
        ((K * F₀ U) ^ h₆ * Real.exp (c₆ * zsq U)) ^ w₀ := by
    intro U hU
    have hU_sub : U ⊆ X \ Y := Finset.mem_powerset.1 hU
    have hseg := hSeg_U U hU_sub
    have hF₀U : 0 ≤ F₀ U := hF₀_nn U hU
    have hKF₀U : 0 ≤ K * F₀ U := mul_nonneg hK0 hF₀U
    have hK_split : K = K ^ (1 - 4 * ε) * ∏ _b : Fin 4, K ^ ε := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rcases eq_or_lt_of_le hK0 with hK0' | hKpos
      · rw [← hK0', Real.zero_rpow h1m4ε_pos.ne', zero_mul]
      · rw [← Real.rpow_natCast, ← Real.rpow_mul hKpos.le, ← Real.rpow_add hKpos]
        push_cast
        rw [show (1 : ℝ) - 4 * ε + ε * 4 = 1 by ring, Real.rpow_one]
    have hKFc : K * Fc U ≤
        Real.exp (Cseg * ε * (Zw + ((X \ Y).card : ℝ) + zsq U)) *
          (K * F₀ U) ^ (1 - 4 * ε) *
          ∏ b : Fin 4, (K * F₀ U + K * Fb b U) ^ ε := by
      calc K * Fc U
          ≤ K * (Real.exp (Cseg * ε * (Zw + ((X \ Y).card : ℝ) + zsq U)) *
              F₀ U ^ (1 - 4 * ε) * ∏ b : Fin 4, (F₀ U + Fb b U) ^ ε) :=
            mul_le_mul_of_nonneg_left hseg hK0
        _ = Real.exp (Cseg * ε * (Zw + ((X \ Y).card : ℝ) + zsq U)) *
              (K ^ (1 - 4 * ε) * F₀ U ^ (1 - 4 * ε)) *
              ((∏ _b : Fin 4, K ^ ε) * ∏ b : Fin 4, (F₀ U + Fb b U) ^ ε) := by
            conv_lhs => rw [hK_split]
            ring
        _ = Real.exp (Cseg * ε * (Zw + ((X \ Y).card : ℝ) + zsq U)) *
              (K * F₀ U) ^ (1 - 4 * ε) *
              ∏ b : Fin 4, (K * F₀ U + K * Fb b U) ^ ε := by
            rw [← Real.mul_rpow hK0 hF₀U, ← Finset.prod_mul_distrib]
            congr 1
            refine Finset.prod_congr rfl fun b _ => ?_
            rw [← Real.mul_rpow hK0 (add_nonneg hF₀U (hFb_nn b U hU)), mul_add]
    have hprod_le : ∏ b : Fin 4, (K * F₀ U + K * Fb b U) ^ (2 * ε) ≤
        E_exc ^ (8 * ε) * ∏ b : Fin 4, (A₀ + Ab b) ^ (2 * ε) := by
      have hE8 : E_exc ^ (8 * ε) = ∏ _b : Fin 4, E_exc ^ (2 * ε) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.rpow_natCast, ← Real.rpow_mul hE_exc_pos.le]
        congr 1; norm_num; ring
      rw [hE8, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun b _ => Real.rpow_nonneg
        (add_nonneg hKF₀U (mul_nonneg hK0 (hFb_nn b U hU))) _) (fun b _ => ?_)
      rw [← Real.mul_rpow hE_exc_pos.le (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      refine Real.rpow_le_rpow (add_nonneg hKF₀U (mul_nonneg hK0 (hFb_nn b U hU))) ?_ (by positivity)
      have h1 := hExc_b0 U hU_sub
      have h2 := hExc_bb b U hU_sub
      linarith only [h1, h2]
    have hcore_le : (K * F₀ U) ^ (2 * (1 - 4 * ε)) * Real.exp (2 * Cseg * ε * zsq U) ≤
        ((K * F₀ U) ^ h₆ * Real.exp (c₆ * zsq U)) ^ w₀ := by
      rw [Real.mul_rpow (Real.rpow_nonneg hKF₀U h₆) (Real.exp_pos _).le,
        ← Real.rpow_mul hKF₀U, ← Real.exp_mul]
      have hexp1 : h₆ * w₀ = 2 * (1 - 4 * ε) := by
        rw [hw₀_eq]; field_simp
      rw [hexp1]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg hKF₀U _)
      have hz0 : 0 ≤ zsq U := hcZsq_nonneg P l _
      calc 2 * Cseg * ε * zsq U ≤ (w₀ * c₆) * zsq U :=
            mul_le_mul_of_nonneg_right h2Cseg_zsq hz0
        _ = c₆ * zsq U * w₀ := by ring
    have hsq := pow_le_pow_left₀ (mul_nonneg hK0 (norm_nonneg _)) hKFc 2
    have hsq_rhs : (Real.exp (Cseg * ε * (Zw + ((X \ Y).card : ℝ) + zsq U)) *
          (K * F₀ U) ^ (1 - 4 * ε) * ∏ b : Fin 4, (K * F₀ U + K * Fb b U) ^ ε) ^ 2 =
        Real.exp (2 * Cseg * ε * Zw) * Real.exp (2 * Cseg * ε * ((X \ Y).card : ℝ)) *
          (∏ b : Fin 4, (K * F₀ U + K * Fb b U) ^ (2 * ε)) *
          ((K * F₀ U) ^ (2 * (1 - 4 * ε)) * Real.exp (2 * Cseg * ε * zsq U)) := by
      rw [mul_pow, mul_pow, ← Finset.prod_pow]
      have he1 : Real.exp (Cseg * ε * (Zw + ((X \ Y).card : ℝ) + zsq U)) ^ 2 =
          Real.exp (2 * Cseg * ε * Zw) * Real.exp (2 * Cseg * ε * ((X \ Y).card : ℝ)) *
            Real.exp (2 * Cseg * ε * zsq U) := by
        rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have he2 : ((K * F₀ U) ^ (1 - 4 * ε)) ^ 2 = (K * F₀ U) ^ (2 * (1 - 4 * ε)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hKF₀U]; congr 1; push_cast; ring
      have he3 : ∏ b : Fin 4, ((K * F₀ U + K * Fb b U) ^ ε) ^ 2 =
          ∏ b : Fin 4, (K * F₀ U + K * Fb b U) ^ (2 * ε) := by
        refine Finset.prod_congr rfl fun b _ => ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul (add_nonneg hKF₀U (mul_nonneg hK0 (hFb_nn b U hU)))]
        congr 1; push_cast; ring
      rw [he1, he2, he3]; ring
    rw [hsq_rhs] at hsq
    refine hsq.trans ?_
    have hnn1 : 0 ≤ Real.exp (2 * Cseg * ε * Zw) * Real.exp (2 * Cseg * ε * ((X \ Y).card : ℝ)) :=
      by positivity
    have hnn2 : 0 ≤ (K * F₀ U) ^ (2 * (1 - 4 * ε)) * Real.exp (2 * Cseg * ε * zsq U) :=
      mul_nonneg (Real.rpow_nonneg hKF₀U _) (Real.exp_pos _).le
    have hnn3 : 0 ≤ E_exc ^ (8 * ε) * ∏ b : Fin 4, (A₀ + Ab b) ^ (2 * ε) :=
      mul_nonneg (Real.rpow_nonneg hE_exc_pos.le _)
        (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) _)
    calc Real.exp (2 * Cseg * ε * Zw) * Real.exp (2 * Cseg * ε * ((X \ Y).card : ℝ)) *
            (∏ b : Fin 4, (K * F₀ U + K * Fb b U) ^ (2 * ε)) *
            ((K * F₀ U) ^ (2 * (1 - 4 * ε)) * Real.exp (2 * Cseg * ε * zsq U))
        ≤ Real.exp (2 * Cseg * ε * Zw) * Real.exp (2 * Cseg * ε * ((X \ Y).card : ℝ)) *
            (E_exc ^ (8 * ε) * ∏ b : Fin 4, (A₀ + Ab b) ^ (2 * ε)) *
            ((K * F₀ U) ^ h₆ * Real.exp (c₆ * zsq U)) ^ w₀ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hprod_le hnn1) hcore_le hnn2 (mul_nonneg hnn1 hnn3)
      _ = Real.exp (2 * Cseg * ε * Zw) * Real.exp (2 * Cseg * ε * ((X \ Y).card : ℝ)) *
            E_exc ^ (8 * ε) * (∏ b : Fin 4, (A₀ + Ab b) ^ (2 * ε)) *
            ((K * F₀ U) ^ h₆ * Real.exp (c₆ * zsq U)) ^ w₀ := by ring
  -- Sum over `U ∈ S` using `sum_rpow_le_card_mul`
  have hS_ne : S.Nonempty := ⟨∅, Finset.mem_powerset.2 (Finset.empty_subset _)⟩
  have hsum_U : ∑ U ∈ S, (K * Fc U) ^ 2 ≤
      Real.exp (2 * Cseg * ε * Zw) * Real.exp (2 * Cseg * ε * ((X \ Y).card : ℝ)) *
        E_exc ^ (8 * ε) * (S.card : ℝ) *
        (∏ b : Fin 4, (A₀ + Ab b) ^ (2 * ε)) * G₆ ^ w₀ := by
    calc ∑ U ∈ S, (K * Fc U) ^ 2
        ≤ ∑ U ∈ S, (Real.exp (2 * Cseg * ε * Zw) *
            Real.exp (2 * Cseg * ε * ((X \ Y).card : ℝ)) * E_exc ^ (8 * ε) *
            (∏ b : Fin 4, (A₀ + Ab b) ^ (2 * ε)) *
            ((K * F₀ U) ^ h₆ * Real.exp (c₆ * zsq U)) ^ w₀) :=
          Finset.sum_le_sum fun U hU => hU_term U hU
      _ = Real.exp (2 * Cseg * ε * Zw) * Real.exp (2 * Cseg * ε * ((X \ Y).card : ℝ)) *
            E_exc ^ (8 * ε) * (∏ b : Fin 4, (A₀ + Ab b) ^ (2 * ε)) *
            ∑ U ∈ S, ((K * F₀ U) ^ h₆ * Real.exp (c₆ * zsq U)) ^ w₀ := by
          rw [← Finset.mul_sum]
      _ ≤ Real.exp (2 * Cseg * ε * Zw) * Real.exp (2 * Cseg * ε * ((X \ Y).card : ℝ)) *
            E_exc ^ (8 * ε) * (∏ b : Fin 4, (A₀ + Ab b) ^ (2 * ε)) *
            ((S.card : ℝ) * G₆ ^ w₀) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg
            (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
              (Real.rpow_nonneg hE_exc_pos.le _))
            (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) _))
          exact sum_rpow_le_card_mul S hS_ne
            (fun U => (K * F₀ U) ^ h₆ * Real.exp (c₆ * zsq U))
            (fun U hU => mul_nonneg (Real.rpow_nonneg (mul_nonneg hK0 (hF₀_nn U hU)) h₆) (Real.exp_pos _).le)
            hw₀_pos hw₀_lt1
      _ = Real.exp (2 * Cseg * ε * Zw) * Real.exp (2 * Cseg * ε * ((X \ Y).card : ℝ)) *
            E_exc ^ (8 * ε) * (S.card : ℝ) *
            (∏ b : Fin 4, (A₀ + Ab b) ^ (2 * ε)) * G₆ ^ w₀ := by ring
  -- Absorb all `R`-factors into `Real.exp K_R`
  have hE_exc_le : E_exc ≤ Real.exp (CE * (M_exc * (1 + R))) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hexc_le hCE0)
  have hR_absorb :
      Real.exp (-((Δ : ℝ) * R)) * E_exc ^ 2 * (S.card : ℝ) *
        Real.exp (2 * Cseg * ε * ((X \ Y).card : ℝ)) * E_exc ^ (8 * ε) * (S.card : ℝ) ≤
        Real.exp K_R := by
    have hE2 : E_exc ^ 2 ≤ Real.exp (2 * CE * (M_exc * (1 + R))) := by
      calc E_exc ^ 2 ≤ Real.exp (CE * (M_exc * (1 + R))) ^ 2 :=
            pow_le_pow_left₀ hE_exc_pos.le hE_exc_le 2
        _ = Real.exp (2 * CE * (M_exc * (1 + R))) := by rw [sq, ← Real.exp_add]; congr 1; ring
    have hE8 : E_exc ^ (8 * ε) ≤ Real.exp (CE * (M_exc * (1 + R))) := by
      have h1 : E_exc ^ (8 * ε) =
          Real.exp (8 * ε * (CE * (1 + (nExc P w : ℝ) + ((ordRoots P w \ Y).card : ℝ)))) := by
        unfold E_exc; rw [← Real.exp_mul]; congr 1; ring
      rw [h1]
      refine Real.exp_le_exp.2 ?_
      have h8ε : 8 * ε ≤ 1 := by linarith only [hε_le_eig]
      have hnn : 0 ≤ CE * (1 + (nExc P w : ℝ) + ((ordRoots P w \ Y).card : ℝ)) := by positivity
      calc 8 * ε * (CE * (1 + (nExc P w : ℝ) + ((ordRoots P w \ Y).card : ℝ)))
          ≤ 1 * (CE * (1 + (nExc P w : ℝ) + ((ordRoots P w \ Y).card : ℝ))) :=
            mul_le_mul_of_nonneg_right h8ε hnn
        _ ≤ CE * (M_exc * (1 + R)) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_left hexc_le hCE0
    have hCseg_XY : Real.exp (2 * Cseg * ε * ((X \ Y).card : ℝ)) ≤
        Real.exp (Cseg / 4 * (M_exc * (1 + R))) := by
      refine Real.exp_le_exp.2 ?_
      have h2Ce : 2 * Cseg * ε ≤ Cseg / 4 := by nlinarith only [hCseg0, hε_le_eig]
      exact mul_le_mul h2Ce hXY_card (Nat.cast_nonneg _) (by positivity)
    calc Real.exp (-((Δ : ℝ) * R)) * E_exc ^ 2 * (S.card : ℝ) *
            Real.exp (2 * Cseg * ε * ((X \ Y).card : ℝ)) * E_exc ^ (8 * ε) * (S.card : ℝ)
        ≤ Real.exp (-((Δ : ℝ) * R)) * Real.exp (2 * CE * (M_exc * (1 + R))) *
            Real.exp (Real.log 2 * (M_exc * (1 + R))) *
            Real.exp (Cseg / 4 * (M_exc * (1 + R))) *
            Real.exp (CE * (M_exc * (1 + R))) *
            Real.exp (Real.log 2 * (M_exc * (1 + R))) := by gcongr
      _ = Real.exp (K_R + (K_R - (Δ : ℝ)) * R) := by
          simp only [← Real.exp_add]; congr 1; rw [hKR_eq]; ring
      _ ≤ Real.exp K_R := Real.exp_le_exp.2 (by nlinarith only [hΔ_real, hR0])
  -- Prepare `Z` and `A₀ + Ab` powers for outer Hölder
  have hZ_pow : Real.exp (2 * Cseg * ε * Zw) ≤ Real.exp (c₁ * Zw) ^ w_Z := by
    rw [← Real.exp_mul]
    refine Real.exp_le_exp.2 ?_
    calc 2 * Cseg * ε * Zw ≤ (w_Z * c₁) * Zw := mul_le_mul_of_nonneg_right h2Cseg_Z hZ0
      _ = c₁ * Zw * w_Z := by ring
  have hAb_pow : ∏ b : Fin 4, (A₀ + Ab b) ^ (2 * ε) =
      ∏ b : Fin 4, ((A₀ + Ab b) ^ h₄) ^ w_b := by
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [← Real.rpow_mul (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    congr 1; rw [hwb_eq]; field_simp
  have hG₆_nn : 0 ≤ G₆ := Finset.sum_nonneg fun U hU =>
    mul_nonneg (Real.rpow_nonneg (mul_nonneg hK0 (hF₀_nn U hU)) h₆) (Real.exp_pos _).le
  have hprod_nn : 0 ≤ ∏ b : Fin 4, (A₀ + Ab b) ^ (2 * ε) :=
    Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) _
  rw [hH_split]
  calc P.dampU Dp rb Δ t w ^ 2 * ‖Hlab P Dp rb b_base w (slotLab Qd w ρ x y)‖ ^ 2
      ≤ Real.exp (-((Δ : ℝ) * R)) * (E_exc ^ 2 * (S.card : ℝ) * ∑ U ∈ S, (K * Fc U) ^ 2) :=
        mul_le_mul hdamp_le hExca_sq (sq_nonneg _) (Real.exp_pos _).le
    _ ≤ Real.exp (-((Δ : ℝ) * R)) * (E_exc ^ 2 * (S.card : ℝ) *
          (Real.exp (2 * Cseg * ε * Zw) * Real.exp (2 * Cseg * ε * ((X \ Y).card : ℝ)) *
            E_exc ^ (8 * ε) * (S.card : ℝ) *
            (∏ b : Fin 4, (A₀ + Ab b) ^ (2 * ε)) * G₆ ^ w₀)) := by gcongr
    _ = (Real.exp (-((Δ : ℝ) * R)) * E_exc ^ 2 * (S.card : ℝ) *
            Real.exp (2 * Cseg * ε * ((X \ Y).card : ℝ)) * E_exc ^ (8 * ε) * (S.card : ℝ)) *
          (G₆ ^ w₀ * Real.exp (2 * Cseg * ε * Zw) *
            ∏ b : Fin 4, (A₀ + Ab b) ^ (2 * ε)) := by ring
    _ ≤ Real.exp K_R * (G₆ ^ w₀ * Real.exp (c₁ * Zw) ^ w_Z *
            ∏ b : Fin 4, ((A₀ + Ab b) ^ h₄) ^ w_b) := by
        rw [← hAb_pow]
        have hfac : G₆ ^ w₀ * Real.exp (2 * Cseg * ε * Zw) *
              ∏ b : Fin 4, (A₀ + Ab b) ^ (2 * ε) ≤
            G₆ ^ w₀ * Real.exp (c₁ * Zw) ^ w_Z *
              ∏ b : Fin 4, (A₀ + Ab b) ^ (2 * ε) := by gcongr
        exact mul_le_mul hR_absorb hfac
          (mul_nonneg (mul_nonneg (Real.rpow_nonneg hG₆_nn _) (Real.exp_pos _).le) hprod_nn)
          (Real.exp_pos _).le

/-- Outer 6-factor Hölder assembly for `[XTUBE-GLUE]`. -/
private lemma xtube_outer_holder {ι : Type*} [Fintype ι] (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (lhs G₆ fZ A₀ : ι → ℝ) (Ab : Fin 4 → ι → ℝ)
    (hG₆_nn : ∀ i, 0 ≤ G₆ i) (hfZ_nn : ∀ i, 0 ≤ fZ i)
    (hA₀_nn : ∀ i, 0 ≤ A₀ i) (hAb_nn : ∀ b i, 0 ≤ Ab b i)
    {K_R w₀ w_Z w_b h₄ C₆ C₁ C₄ : ℝ} {n : ℕ}
    (hKR_nn : 0 ≤ K_R) (hw₀_pos : 0 < w₀) (hwZ_pos : 0 < w_Z) (hwb_pos : 0 < w_b)
    (hh₄_pos : 0 < h₄) (hw_sum : w₀ + w_Z + 4 * w_b = 1)
    (hpw : ∀ i, μ i * lhs i ≤ μ i * (Real.exp K_R *
      (G₆ i ^ w₀ * fZ i ^ w_Z * ∏ b : Fin 4, ((A₀ i + Ab b i) ^ h₄) ^ w_b)))
    (hE_G₆ : ∑ i, μ i * G₆ i ≤ (2 * (n : ℝ) + 2) ^ C₆)
    (hE_Z : ∑ i, μ i * fZ i ≤ (2 * (n : ℝ) + 2) ^ C₁)
    (hE_A₀ : ∑ i, μ i * A₀ i ^ h₄ ≤ (2 * (n : ℝ) + 2) ^ C₄)
    (hE_Ab : ∀ b : Fin 4, ∑ i, μ i * Ab b i ^ h₄ ≤ (2 * (n : ℝ) + 2) ^ C₄) :
    ∑ i, μ i * lhs i ≤
      ((2 * (n : ℝ) + 2) ^ ((K_R / Real.log 2 + w₀ * C₆ + w_Z * C₁ +
        4 * w_b * (h₄ + 1 + C₄)) / 2)) ^ 2 := by
  set B : ℝ := 2 * (n : ℝ) + 2
  have hB_ge2 : (2 : ℝ) ≤ B := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; unfold B; linarith
  have hB_pos : (0 : ℝ) < B := by linarith only [hB_ge2]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let f_fac : (Bool ⊕ Fin 4) → ι → ℝ := fun k i =>
    match k with
    | Sum.inl true => G₆ i
    | Sum.inl false => fZ i
    | Sum.inr b => (A₀ i + Ab b i) ^ h₄
  let θ_fac : (Bool ⊕ Fin 4) → ℝ := fun k =>
    match k with
    | Sum.inl true => w₀
    | Sum.inl false => w_Z
    | Sum.inr _ => w_b
  have hf_nn : ∀ k ∈ (univ : Finset (Bool ⊕ Fin 4)), ∀ i ∈ (univ : Finset ι), 0 ≤ f_fac k i := by
    intro k _ i _
    cases k with
    | inl b => cases b <;> simp [f_fac, hG₆_nn i, hfZ_nn i]
    | inr b => exact Real.rpow_nonneg (add_nonneg (hA₀_nn i) (hAb_nn b i)) h₄
  have hθ_pos : ∀ k ∈ (univ : Finset (Bool ⊕ Fin 4)), 0 < θ_fac k := by
    intro k _
    cases k with
    | inl b => cases b <;> assumption
    | inr _ => exact hwb_pos
  have hθ_sum : ∑ k : Bool ⊕ Fin 4, θ_fac k = 1 := by
    simp only [Fintype.sum_sum_type, Fintype.sum_bool, θ_fac, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    linarith only [hw_sum]
  have hHolder := weighted_holder_finset (univ : Finset ι) (univ : Finset (Bool ⊕ Fin 4))
    μ (fun i _ => hμ i) f_fac hf_nn θ_fac hθ_pos hθ_sum
  have hE_sum : ∀ b : Fin 4, ∑ i, μ i * (A₀ i + Ab b i) ^ h₄ ≤ (2 : ℝ) ^ (h₄ + 1) * B ^ C₄ := by
    intro b
    calc ∑ i, μ i * (A₀ i + Ab b i) ^ h₄
        ≤ ∑ i, μ i * ((2 : ℝ) ^ h₄ * (A₀ i ^ h₄ + Ab b i ^ h₄)) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            (add_rpow_le_two_rpow_mul_add (hA₀_nn i) (hAb_nn b i) hh₄_pos) (hμ i)
      _ = (2 : ℝ) ^ h₄ * ((∑ i, μ i * A₀ i ^ h₄) + (∑ i, μ i * Ab b i ^ h₄)) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ ≤ (2 : ℝ) ^ h₄ * (B ^ C₄ + B ^ C₄) := by gcongr; exact hE_Ab b
      _ = (2 : ℝ) ^ (h₄ + 1) * B ^ C₄ := by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]; ring
  have hStep1 : ∑ i, μ i * lhs i ≤
      Real.exp K_R * ∑ i, μ i * ∏ k : Bool ⊕ Fin 4, f_fac k i ^ θ_fac k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hprod_eq : ∏ k : Bool ⊕ Fin 4, f_fac k i ^ θ_fac k =
        G₆ i ^ w₀ * fZ i ^ w_Z * ∏ b : Fin 4, ((A₀ i + Ab b i) ^ h₄) ^ w_b := by
      simp [Fintype.prod_sum_type, f_fac, θ_fac]
    rw [hprod_eq, ← mul_assoc, mul_comm (Real.exp K_R), mul_assoc]
    exact hpw i
  have hStep2 : ∏ k : Bool ⊕ Fin 4, (∑ i, μ i * f_fac k i) ^ θ_fac k ≤
      B ^ (w₀ * C₆) * B ^ (w_Z * C₁) * (B ^ (w_b * (h₄ + 1 + C₄))) ^ 4 := by
    simp only [Fintype.prod_sum_type, Fintype.prod_bool, f_fac, θ_fac]
    have hp1 : (∑ i, μ i * G₆ i) ^ w₀ ≤ B ^ (w₀ * C₆) := by
      calc (∑ i, μ i * G₆ i) ^ w₀
          ≤ (B ^ C₆) ^ w₀ :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => mul_nonneg (hμ i) (hG₆_nn i))
              hE_G₆ hw₀_pos.le
        _ = B ^ (w₀ * C₆) := by rw [← Real.rpow_mul hB_pos.le, mul_comm]
    have hp2 : (∑ i, μ i * fZ i) ^ w_Z ≤ B ^ (w_Z * C₁) := by
      calc (∑ i, μ i * fZ i) ^ w_Z
          ≤ (B ^ C₁) ^ w_Z :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => mul_nonneg (hμ i) (hfZ_nn i))
              hE_Z hwZ_pos.le
        _ = B ^ (w_Z * C₁) := by rw [← Real.rpow_mul hB_pos.le, mul_comm]
    have hp3 : ∏ b : Fin 4, (∑ i, μ i * (A₀ i + Ab b i) ^ h₄) ^ w_b ≤
        (B ^ (w_b * (h₄ + 1 + C₄))) ^ 4 := by
      calc ∏ b : Fin 4, (∑ i, μ i * (A₀ i + Ab b i) ^ h₄) ^ w_b
          ≤ ∏ _b : Fin 4, B ^ (w_b * (h₄ + 1 + C₄)) := by
            refine Finset.prod_le_prod₀ (fun b _ => Real.rpow_nonneg
              (Finset.sum_nonneg fun i _ => mul_nonneg (hμ i)
                (Real.rpow_nonneg (add_nonneg (hA₀_nn i) (hAb_nn b i)) _)) _) (fun b _ => ?_)
            calc (∑ i, μ i * (A₀ i + Ab b i) ^ h₄) ^ w_b
                ≤ ((2 : ℝ) ^ (h₄ + 1) * B ^ C₄) ^ w_b :=
                  Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => mul_nonneg (hμ i)
                    (Real.rpow_nonneg (add_nonneg (hA₀_nn i) (hAb_nn b i)) _))
                    (hE_sum b) hwb_pos.le
              _ ≤ (B ^ (h₄ + 1) * B ^ C₄) ^ w_b := by
                  refine Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right
                    (Real.rpow_le_rpow (by norm_num) hB_ge2 (by linarith only [hh₄_pos]))
                    (by positivity)) hwb_pos.le
              _ = (B ^ (h₄ + 1 + C₄)) ^ w_b := by rw [← Real.rpow_add hB_pos]
              _ = B ^ (w_b * (h₄ + 1 + C₄)) := by rw [← Real.rpow_mul hB_pos.le, mul_comm]
        _ = (B ^ (w_b * (h₄ + 1 + C₄))) ^ 4 := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hnn2 : 0 ≤ (∑ i, μ i * fZ i) ^ w_Z :=
      Real.rpow_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hμ i) (hfZ_nn i)) _
    have hnn3 : 0 ≤ ∏ b : Fin 4, (∑ i, μ i * (A₀ i + Ab b i) ^ h₄) ^ w_b :=
      Finset.prod_nonneg fun b _ => Real.rpow_nonneg
        (Finset.sum_nonneg fun i _ => mul_nonneg (hμ i)
          (Real.rpow_nonneg (add_nonneg (hA₀_nn i) (hAb_nn b i)) _)) _
    exact mul_le_mul (mul_le_mul hp1 hp2 hnn2 (by positivity)) hp3 hnn3 (by positivity)
  have hExp_KR : Real.exp K_R ≤ B ^ (K_R / Real.log 2) := by
    have h1 : Real.exp K_R = (2 : ℝ) ^ (K_R / Real.log 2) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1; field_simp
    rw [h1]
    exact Real.rpow_le_rpow (by norm_num) hB_ge2 (div_nonneg hKR_nn hlog2_pos.le)
  calc ∑ i, μ i * lhs i
      ≤ Real.exp K_R * ∑ i, μ i * ∏ k : Bool ⊕ Fin 4, f_fac k i ^ θ_fac k := hStep1
    _ ≤ Real.exp K_R * ∏ k : Bool ⊕ Fin 4, (∑ i, μ i * f_fac k i) ^ θ_fac k :=
        mul_le_mul_of_nonneg_left hHolder (Real.exp_pos _).le
    _ ≤ B ^ (K_R / Real.log 2) *
          (B ^ (w₀ * C₆) * B ^ (w_Z * C₁) * (B ^ (w_b * (h₄ + 1 + C₄))) ^ 4) := by
        refine mul_le_mul hExp_KR hStep2
          (Finset.prod_nonneg fun k hk => Real.rpow_nonneg
            (Finset.sum_nonneg fun i hi => mul_nonneg (hμ i) (hf_nn k hk i hi)) _)
          (by positivity)
    _ = B ^ (K_R / Real.log 2 + w₀ * C₆ + w_Z * C₁ + 4 * w_b * (h₄ + 1 + C₄)) := by
        rw [← Real.rpow_natCast (B ^ _), ← Real.rpow_mul hB_pos.le]
        simp only [← Real.rpow_add hB_pos]
        congr 1; push_cast; ring
    _ = (B ^ ((K_R / Real.log 2 + w₀ * C₆ + w_Z * C₁ + 4 * w_b * (h₄ + 1 + C₄)) / 2)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hB_pos.le]
        congr 1; push_cast; ring

end glue

/-! ## §6. Main theorem -/

variable {d : ℕ} (hd : 2 ≤ d)
include hd

/-- **[XTUBE-GLUE]** (`SCInterpNodes.lean:174`, `proof/interpolation.md:175`). -/
theorem xtube_glue_proof {m : ℕ} (Qd : Quadrature d m) (H_seg : SegStmt d Qd) (H_i6r : I6RStmt d Qd)
    (H_i4 : I4Stmt d Qd) (H_exc : ExcStmt d) (H_cnt : ExcCountStmt d) (H_short : SCSparse.ShortStmt d) :
    XTubeStmt d Qd := by
  classical
  -- Unpack constants from all six inputs
  obtain ⟨CE, hCE0, hExc⟩ := H_exc
  obtain ⟨r₀_cnt, C_cnt, hC_cnt0, hCnt⟩ := H_cnt
  obtain ⟨r'_short, C_short, hC_short0, hShort⟩ := H_short 1
  obtain ⟨h₆, c₆, c₀₆, hh₆_gt2, hc₆_pos, hc₀₆_pos, hI6r⟩ := H_i6r
  obtain ⟨h₄, c₀₄, τ₀, hh₄_gt2, _, hc₀₄_pos, hτ₀_pos, rb₄, hI4⟩ := H_i4
  obtain ⟨L, a₀, ha₀_pos, hSeg_aT⟩ := H_seg
  obtain ⟨δQ, hδQ_pos, hδp0, hδp1, hδn⟩ := exists_quadrature_margin hd Qd
  -- Choose real test distance `aT`
  set aT : ℝ := min a₀ (min c₀₄ δQ)
  have haT_pos : 0 < aT := lt_min ha₀_pos (lt_min hc₀₄_pos hδQ_pos)
  have haT_le_a₀ : aT ≤ a₀ := min_le_left _ _
  have haT_le_c₀₄ : aT ≤ c₀₄ := le_trans (min_le_right _ _) (min_le_left _ _)
  have haT_le_δQ : aT ≤ δQ := le_trans (min_le_right _ _) (min_le_right _ _)
  obtain ⟨c₁, C₁, Cseg, v₀, hc₁_pos, hCseg0, hv₀_pos, hSeg⟩ := hSeg_aT aT haT_pos haT_le_a₀
  -- Choose Hölder parameter `ε > 0` and weights `w₀, w_b, w_Z`
  have hh₆_pos : 0 < h₆ := by linarith only [hh₆_gt2]
  have hh₄_pos : 0 < h₄ := by linarith only [hh₄_gt2]
  set γ : ℝ := 1 - 2 / h₆
  have hγ_pos : 0 < γ := by
    have : 2 / h₆ < 1 := (div_lt_one hh₆_pos).2 hh₆_gt2
    linarith only [this]
  set ε : ℝ := min (1 / 8) (min (γ * h₄ / 16)
    (min (γ * c₁ / (4 * (Cseg + 1))) (c₆ / (2 * h₆ * (Cseg + 1)))))
  have hε_pos : 0 < ε :=
    lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hε_le_eig : ε ≤ 1 / 8 := min_le_left _ _
  have hε_le_gam : ε ≤ γ * h₄ / 16 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε_le_Z : ε ≤ γ * c₁ / (4 * (Cseg + 1)) :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε_le_zsq : ε ≤ c₆ / (2 * h₆ * (Cseg + 1)) :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  set w₀ : ℝ := 2 * (1 - 4 * ε) / h₆
  set w_b : ℝ := 2 * ε / h₄
  set w_Z : ℝ := 1 - w₀ - 4 * w_b
  have hw₀_ge : 1 / h₆ ≤ w₀ := div_le_div_of_nonneg_right (by linarith only [hε_le_eig]) hh₆_pos.le
  have hw₀_pos : 0 < w₀ := lt_of_lt_of_le (by positivity) hw₀_ge
  have hw₀_lt1 : w₀ < 1 := by
    rw [show w₀ = 2 * (1 - 4 * ε) / h₆ from rfl, div_lt_one hh₆_pos]
    linarith only [hh₆_gt2, hε_pos]
  have hwb_pos : 0 < w_b := by positivity
  have hwZ_ge : γ / 2 ≤ w_Z := by
    have h4wb : 4 * w_b ≤ γ / 2 := by
      have : 8 * ε ≤ γ * h₄ / 2 := by linarith only [hε_le_gam]
      calc 4 * w_b = (8 * ε) / h₄ := by unfold w_b; ring
        _ ≤ (γ * h₄ / 2) / h₄ := div_le_div_of_nonneg_right this hh₄_pos.le
        _ = γ / 2 := by field_simp
    have hw₀_le : w₀ ≤ 2 / h₆ := div_le_div_of_nonneg_right (by linarith only [hε_pos]) hh₆_pos.le
    unfold w_Z γ at *
    linarith only [h4wb, hw₀_le]
  have hwZ_pos : 0 < w_Z := by linarith only [hγ_pos, hwZ_ge]
  have h2Cseg_Z : 2 * Cseg * ε ≤ w_Z * c₁ := by
    have h1 : 2 * (Cseg + 1) * ε ≤ γ / 2 * c₁ := by
      calc 2 * (Cseg + 1) * ε
          ≤ 2 * (Cseg + 1) * (γ * c₁ / (4 * (Cseg + 1))) :=
            mul_le_mul_of_nonneg_left hε_le_Z (by positivity)
        _ = γ / 2 * c₁ := by field_simp; ring
    have h2 : 2 * Cseg * ε ≤ 2 * (Cseg + 1) * ε := by nlinarith only [hε_pos]
    have h3 : γ / 2 * c₁ ≤ w_Z * c₁ := mul_le_mul_of_nonneg_right hwZ_ge hc₁_pos.le
    linarith only [h1, h2, h3]
  have h2Cseg_zsq : 2 * Cseg * ε ≤ w₀ * c₆ := by
    have h1 : 2 * (Cseg + 1) * ε ≤ 1 / h₆ * c₆ := by
      calc 2 * (Cseg + 1) * ε
          ≤ 2 * (Cseg + 1) * (c₆ / (2 * h₆ * (Cseg + 1))) :=
            mul_le_mul_of_nonneg_left hε_le_zsq (by positivity)
        _ = 1 / h₆ * c₆ := by field_simp
    have h2 : 2 * Cseg * ε ≤ 2 * (Cseg + 1) * ε := by nlinarith only [hε_pos]
    have h3 : 1 / h₆ * c₆ ≤ w₀ * c₆ := mul_le_mul_of_nonneg_right hw₀_ge hc₆_pos.le
    linarith only [h1, h2, h3]
  -- Choose tube radius `c` and damping thresholds
  set c : ℝ := min 1 (v₀ ε)
  have hc_pos : 0 < c := lt_min one_pos (hv₀_pos ε hε_pos)
  obtain ⟨rb₆, hI6r_rb⟩ := hI6r C_short hC_short0
  set rb₀ : ℕ := max (max r₀_cnt r'_short) (max rb₆ rb₄)
  set M_exc : ℝ := 1 + C_cnt + C_short
  set K_R : ℝ := (3 * CE + 2 * Real.log 2 + Cseg / 4) * M_exc
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hKR_nonneg : 0 ≤ K_R := by positivity
  set Δb : ℕ := Nat.ceil K_R
  have hKR_le_Δb : K_R ≤ (Δb : ℝ) := Nat.le_ceil K_R
  refine ⟨c, hc_pos, rb₀, fun rb hrb => ?_⟩
  have hrb_cnt : r₀_cnt ≤ rb := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hrb
  have hrb_short : r'_short ≤ rb := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hrb
  have hrb₆ : rb₆ ≤ rb := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hrb
  have hrb₄ : rb₄ ≤ rb := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hrb
  obtain ⟨bexp₆, hI6r_b⟩ := hI6r_rb rb hrb₆
  obtain ⟨bexp₄, hI4_b⟩ := hI4 rb hrb₄
  set b_base : ℕ := max bexp₆ bexp₄
  obtain ⟨C₆, hI6r_main⟩ := hI6r_b b_base (le_max_left _ _)
  obtain ⟨C₄, hI4_main⟩ := hI4_b b_base (le_max_right _ _)
  refine ⟨b_base + Δb, fun bexp hbexp => ?_⟩
  refine ⟨(K_R / Real.log 2 + w₀ * C₆ + w_Z * C₁ + 4 * w_b * (h₄ + 1 + C₄)) / 2,
    fun V _ _ P Dp n hn hD t x y hx hy => ?_⟩
  -- Unpack tube point `x = x₀ + v₁`, `y`
  obtain ⟨x₀, hx₀0, hx₀1, hv₁_le⟩ := hx
  set v₁ : ℂ := x - (x₀ : ℂ)
  have hx_eq : x = (x₀ : ℂ) + v₁ := by simp [v₁]
  have hv₁_le_1 : ‖v₁‖ ≤ 1 := hv₁_le.trans (min_le_left _ _)
  have hv₁_le_v₀ : ‖v₁‖ ≤ v₀ ε := hv₁_le.trans (min_le_right _ _)
  have hv₂_le_1 : ‖y‖ ≤ 1 := hy.trans (min_le_left _ _)
  have hv₂_le_v₀ : ‖y‖ ≤ v₀ ε := hy.trans (min_le_right _ _)
  have hDp : ∀ v, 0 ≤ Dp v ∧ Dp v ≤ 1 := P.sdl_sandwich_bounds hD
  have hDp0 : ∀ v, 0 ≤ Dp v := fun v => (hDp v).1
  set Δ : ℕ := bexp - b_base
  have hbexp_eq : bexp = b_base + Δ := by omega
  have hΔ_real : K_R ≤ (Δ : ℝ) := hKR_le_Δb.trans (by exact_mod_cast (by omega : Δb ≤ Δ))
  -- BFS forest depending only on `barePath P w` and admissible selection `Ysel`
  let parOf : List V → (V → Option V) := fun l =>
    Classical.choose (SCForest.exists_bfsForest (SCForest.exH P l) (SCForest.exX P l))
  have hparOf : ∀ l : List V,
      SCForest.IsBFSForest (SCForest.exH P l) (SCForest.exX P l) (parOf l) := fun l =>
    Classical.choose_spec (SCForest.exists_bfsForest (SCForest.exH P l) (SCForest.exX P l))
  let Ysel : Word d t → Finset V := fun w => ordFar P w (parOf (SCGreen.barePath P w)) L
  have hYsel_short : ∀ w : Word d t, P.live w →
      ((ordRoots P w \ Ysel w).card : ℝ) ≤ C_short * (1 + P.dampCharge Dp rb t w) := by
    intro w hw
    have hsub := ordRoots_sdiff_ordFar_subset_nearChordRoots P w (parOf (SCGreen.barePath P w)) L
    have hcard : ((ordRoots P w \ Ysel w).card : ℝ) ≤
        ((SCSparse.nearChordRoots (SCForest.exH P (SCGreen.barePath P w))
          (SCForest.exX P (SCGreen.barePath P w)) (parOf (SCGreen.barePath P w)) 1).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hsh := hShort V P t w (bareLiveP_of_live P hw) (parOf (SCGreen.barePath P w))
      (hparOf (SCGreen.barePath P w))
    have hcs := cumSum_bareClose_le_dampCharge P Dp hDp0 (by omega : r'_short ≤ rb + 1) hw
    exact hcard.trans (hsh.trans (mul_le_mul_of_nonneg_left hcs hC_short0))
  have hYselOK : YselOK P Dp rb C_short Ysel := by
    refine ⟨fun w w' hch => ?_, fun w hw => ⟨ordFar_subset P w _ L, hYsel_short w hw⟩⟩
    show ordFar P w (parOf (SCGreen.barePath P w)) L =
      ordFar P w' (parOf (SCGreen.barePath P w')) L
    unfold ordFar
    rw [ordRoots_congr P hch, barePath_congr P hch]
  -- Test shift bounds
  have htest_sum : ∀ b : Fin 4, |(testPt aT b).1| + |(testPt aT b).2| ≤ δQ := by
    intro b
    fin_cases b <;> simp [testPt, abs_of_pos haT_pos, haT_le_δQ]
  have htest_rect : ∀ b : Fin 4,
      -c₀₄ ≤ x₀ + (testPt aT b).1 ∧ x₀ + (testPt aT b).1 ≤ 1 + c₀₄ ∧
        |(testPt aT b).2| ≤ c₀₄ := by
    intro b
    fin_cases b <;> simp [testPt, abs_of_pos haT_pos] <;>
      refine ⟨by linarith only [hx₀0, hx₀1, hc₀₄_pos, haT_le_c₀₄, haT_pos],
              by linarith only [hx₀0, hx₀1, hc₀₄_pos, haT_le_c₀₄, haT_pos],
              by linarith only [hc₀₄_pos, haT_le_c₀₄]⟩
  -- Augmented charge `Z` from `H_seg`
  obtain ⟨Z, hZ_chg, hSeg_main⟩ := hSeg V P n hn t
  -- Definitions on `Word d t × (Fin t → Fin m)`
  let μ : Word d t × (Fin t → Fin m) → ℝ := fun wr =>
    if P.live wr.1 then mass d t * postW Qd wr.1 wr.2 else 0
  let lhs : Word d t × (Fin t → Fin m) → ℝ := fun wr =>
    ‖Hlab P Dp rb bexp wr.1 (slotLab Qd wr.1 wr.2 x y)‖ ^ 2
  let G₆ : Word d t × (Fin t → Fin m) → ℝ := fun wr =>
    ∑ U ∈ (SCForest.exX P (SCGreen.barePath P wr.1) \ Ysel wr.1).powerset,
      (Kext P Dp rb b_base wr.1 * SCScores.labF P (SCGreen.barePath P wr.1)
        (pinGlue (Ysel wr.1) (rootLabR P Qd wr.1 wr.2 x₀ 0) U)) ^ h₆ *
      Real.exp (c₆ * SCScores.hcZsq P (SCGreen.barePath P wr.1)
        (pinGlue (Ysel wr.1) (rootLabR P Qd wr.1 wr.2 x₀ 0) U))
  let fZ : Word d t × (Fin t → Fin m) → ℝ := fun wr => Real.exp (c₁ * Z wr.1 wr.2)
  let A₀ : Word d t × (Fin t → Fin m) → ℝ := fun wr =>
    ‖Hlab P Dp rb b_base wr.1 (slotLab Qd wr.1 wr.2 (x₀ : ℂ) 0)‖
  let Ab : Fin 4 → Word d t × (Fin t → Fin m) → ℝ := fun b wr =>
    ‖Hlab P Dp rb b_base wr.1 (slotLab Qd wr.1 wr.2 ((x₀ + (testPt aT b).1 : ℝ) : ℂ)
      (((testPt aT b).2 : ℝ) : ℂ))‖
  have hμ_eq : ∀ f : Word d t → (Fin t → Fin m) → ℝ,
      ∑ wr : Word d t × (Fin t → Fin m), μ wr * f wr.1 wr.2 = augLiveAt P Qd t f := by
    intro f
    rw [augLiveAt_eq_prod_sum]
  -- Rewrite LHS as `∑ wr, μ wr * lhs wr`
  have hEval_eq : augLiveSum P Qd (fun t w ρ => ‖evalC2 x y (Hpoly P Qd Dp rb bexp t w ρ)‖ ^ 2) t =
      ∑ wr : Word d t × (Fin t → Fin m), μ wr * lhs wr := by
    rw [augLiveSum_eq, ← hμ_eq]
    refine Finset.sum_congr rfl fun wr _ => ?_
    dsimp only [lhs]
    rw [evalC2_Hpoly]
  rw [hEval_eq]
  -- Helper for `H_i4` at `τ = 0`
  have hI4_at : ∀ (xr yr : ℝ), -c₀₄ ≤ xr → xr ≤ 1 + c₀₄ → |yr| ≤ c₀₄ →
      ∑ wr : Word d t × (Fin t → Fin m), μ wr *
          ‖Hlab P Dp rb b_base wr.1 (slotLab Qd wr.1 wr.2 (xr : ℂ) (yr : ℂ))‖ ^ h₄ ≤
        (2 * (n : ℝ) + 2) ^ C₄ := by
    intro xr yr hxr0 hxr1 hyr
    rw [hμ_eq (fun w ρ => ‖Hlab P Dp rb b_base w (slotLab Qd w ρ (xr : ℂ) (yr : ℂ))‖ ^ h₄)]
    have h4 := hI4_main V P Dp n hn hD t xr yr 0 hxr0 hxr1 hyr le_rfl hτ₀_pos.le
    have hsimp : (fun (w : Word d t) (ρ : Fin t → Fin m) => avgSgnT (d := d) (fun εs =>
        ‖Hlab P Dp rb b_base w (fun k s => slotLab Qd w ρ (xr : ℂ) (yr : ℂ) k s +
          ((0 * SCProb.sgn (εs k s) : ℝ) : ℂ))‖ ^ h₄)) =
        (fun (w : Word d t) (ρ : Fin t → Fin m) =>
          ‖Hlab P Dp rb b_base w (slotLab Qd w ρ (xr : ℂ) (yr : ℂ))‖ ^ h₄) := by
      funext w ρ
      simp only [zero_mul, Complex.ofReal_zero, add_zero]
      exact avgSgnT_const _
    rwa [hsimp] at h4
  -- Apply `xtube_outer_holder`
  refine xtube_outer_holder μ ?_ lhs G₆ fZ A₀ Ab ?_ ?_ ?_ ?_
    hKR_nonneg hw₀_pos hwZ_pos hwb_pos hh₄_pos (by unfold w_Z; ring) ?_ ?_ ?_ ?_ ?_
  · intro wr
    dsimp only [μ]
    split_ifs
    · have hm : 0 ≤ mass d t := by unfold mass; positivity
      exact mul_nonneg hm (postW_nonneg Qd wr.1 wr.2)
    · exact le_rfl
  · intro wr
    exact Finset.sum_nonneg fun U _ => mul_nonneg
      (Real.rpow_nonneg (mul_nonneg (Kext_nonneg hd P Dp hDp rb b_base wr.1)
        (labF_nonneg hd P _ _ (pinGlue_mem_cube _ _ _ U fun i hi => by
          simpa only [add_zero] using rootLabR_mem_Icc hd P Qd wr.1 wr.2 hδp0 hδp1 hδn hx₀0 hx₀1
            (b₁ := 0) (b₂ := 0) (by simp [hδQ_pos.le]) (ordFar_subset P wr.1 _ L hi)))) h₆)
      (Real.exp_pos _).le
  · intro wr; exact (Real.exp_pos _).le
  · intro wr; exact norm_nonneg _
  · intro b wr; exact norm_nonneg _
  · intro wr
    by_cases hw : P.live wr.1
    · have hμ0 : 0 ≤ μ wr := by
        dsimp only [μ]; rw [if_pos hw]
        have hm : 0 ≤ mass d t := by unfold mass; positivity
        exact mul_nonneg hm (postW_nonneg Qd wr.1 wr.2)
      refine mul_le_mul_of_nonneg_left ?_ hμ0
      have hY_sub : Ysel wr.1 ⊆ ordRoots P wr.1 := ordFar_subset P wr.1 _ L
      have hexc_le : 1 + (nExc P wr.1 : ℝ) + ((ordRoots P wr.1 \ Ysel wr.1).card : ℝ) ≤
          M_exc * (1 + P.dampCharge Dp rb t wr.1) := by
        have hc := (hCnt V P Dp hDp0 rb hrb_cnt t wr.1 hw).1
        have hs := hYsel_short wr.1 hw
        have hR0 := dampCharge_nonneg P Dp hDp0 rb t wr.1
        unfold M_exc
        linarith only [hc, hs, hR0]
      have hZ0 : 0 ≤ Z wr.1 wr.2 := by linarith only [hZ_chg.1 wr.1 wr.2]
      have hExca := (hExc V P Dp rb b_base hDp t wr.1 hw (Ysel wr.1) hY_sub).1
        (slotLab Qd wr.1 wr.2 x y) (rootLabC P Qd wr.1 wr.2 ((x₀ : ℂ) + v₁) y)
        (fun k s => by
          rw [hx_eq]; exact norm_slotLab_le_four hd Qd wr.1 wr.2 hx₀0 hx₀1 hv₁_le_1 hv₂_le_1 k s)
        (fun k s hs i hi hslot => by
          rw [hx_eq]
          exact slotLab_eq_rootLabC P Qd wr.1 wr.2 hY_sub ((x₀ : ℂ) + v₁) y k s hs i hi hslot)
      have hExcb0 : ∀ U ⊆ SCForest.exX P (SCGreen.barePath P wr.1) \ Ysel wr.1,
          Kext P Dp rb b_base wr.1 * SCScores.labF P (SCGreen.barePath P wr.1)
              (pinGlue (Ysel wr.1) (rootLabR P Qd wr.1 wr.2 x₀ 0) U) ≤
            Real.exp (CE * (1 + (nExc P wr.1 : ℝ) + ((ordRoots P wr.1 \ Ysel wr.1).card : ℝ))) *
              ‖Hlab P Dp rb b_base wr.1 (slotLab Qd wr.1 wr.2 (x₀ : ℂ) 0)‖ := by
        intro U hU
        have hb := (hExc V P Dp rb b_base hDp t wr.1 hw (Ysel wr.1) hY_sub).2
          (slotLabR Qd wr.1 wr.2 x₀ 0) (rootLabR P Qd wr.1 wr.2 x₀ 0)
          (fun k s => by
            simpa only [add_zero] using slotLabR_mem_Icc hd Qd wr.1 wr.2 hδp0 hδp1 hδn hx₀0 hx₀1
              (b₁ := 0) (b₂ := 0) (by simp [hδQ_pos.le]) k s)
          (fun i hi => by
            simpa only [add_zero] using rootLabR_mem_Icc hd P Qd wr.1 wr.2 hδp0 hδp1 hδn hx₀0 hx₀1
              (b₁ := 0) (b₂ := 0) (by simp [hδQ_pos.le]) (hY_sub hi))
          (fun k s hs i hi hslot =>
            slotLabR_eq_rootLabR P Qd wr.1 wr.2 hY_sub x₀ 0 k s hs i hi hslot) U hU
        have hcast : (fun k s => ((slotLabR Qd wr.1 wr.2 x₀ 0 k s : ℝ) : ℂ)) =
            slotLab Qd wr.1 wr.2 (x₀ : ℂ) 0 := by
          funext k s; simpa using slotLabR_cast Qd wr.1 wr.2 x₀ 0 k s
        rwa [hcast] at hb
      have hExcbb : ∀ (b : Fin 4), ∀ U ⊆ SCForest.exX P (SCGreen.barePath P wr.1) \ Ysel wr.1,
          Kext P Dp rb b_base wr.1 * SCScores.labF P (SCGreen.barePath P wr.1)
              (pinGlue (Ysel wr.1) (rootLabR P Qd wr.1 wr.2 (x₀ + (testPt aT b).1) (testPt aT b).2) U) ≤
            Real.exp (CE * (1 + (nExc P wr.1 : ℝ) + ((ordRoots P wr.1 \ Ysel wr.1).card : ℝ))) *
              ‖Hlab P Dp rb b_base wr.1 (slotLab Qd wr.1 wr.2 ((x₀ + (testPt aT b).1 : ℝ) : ℂ)
                (((testPt aT b).2 : ℝ) : ℂ))‖ := by
        intro b U hU
        have hb := (hExc V P Dp rb b_base hDp t wr.1 hw (Ysel wr.1) hY_sub).2
          (slotLabR Qd wr.1 wr.2 (x₀ + (testPt aT b).1) (testPt aT b).2)
          (rootLabR P Qd wr.1 wr.2 (x₀ + (testPt aT b).1) (testPt aT b).2)
          (fun k s => slotLabR_mem_Icc hd Qd wr.1 wr.2 hδp0 hδp1 hδn hx₀0 hx₀1 (htest_sum b) k s)
          (fun i hi =>
            rootLabR_mem_Icc hd P Qd wr.1 wr.2 hδp0 hδp1 hδn hx₀0 hx₀1 (htest_sum b) (hY_sub hi))
          (fun k s hs i hi hslot => slotLabR_eq_rootLabR P Qd wr.1 wr.2 hY_sub
            (x₀ + (testPt aT b).1) (testPt aT b).2 k s hs i hi hslot) U hU
        have hcast : (fun k s =>
            ((slotLabR Qd wr.1 wr.2 (x₀ + (testPt aT b).1) (testPt aT b).2 k s : ℝ) : ℂ)) =
            slotLab Qd wr.1 wr.2 ((x₀ + (testPt aT b).1 : ℝ) : ℂ)
              (((testPt aT b).2 : ℝ) : ℂ) := by
          funext k s; exact slotLabR_cast Qd wr.1 wr.2 _ _ k s
        rwa [hcast] at hb
      have hSeg_wr : ∀ U ⊆ SCForest.exX P (SCGreen.barePath P wr.1) \ Ysel wr.1,
          ‖labFC P (SCGreen.barePath P wr.1)
              (pinGlue (Ysel wr.1) (rootLabC P Qd wr.1 wr.2 ((x₀ : ℂ) + v₁) y) U)‖ ≤
            Real.exp (Cseg * ε * (Z wr.1 wr.2 +
                ((SCForest.exX P (SCGreen.barePath P wr.1) \ Ysel wr.1).card : ℝ) +
                SCScores.hcZsq P (SCGreen.barePath P wr.1)
                  (pinGlue (Ysel wr.1) (rootLabR P Qd wr.1 wr.2 x₀ 0) U))) *
              SCScores.labF P (SCGreen.barePath P wr.1)
                  (pinGlue (Ysel wr.1) (rootLabR P Qd wr.1 wr.2 x₀ 0) U) ^ (1 - 4 * ε) *
              ∏ b : Fin 4, (SCScores.labF P (SCGreen.barePath P wr.1)
                  (pinGlue (Ysel wr.1) (rootLabR P Qd wr.1 wr.2 x₀ 0) U) +
                SCScores.labF P (SCGreen.barePath P wr.1)
                  (pinGlue (Ysel wr.1) (rootLabR P Qd wr.1 wr.2
                    (x₀ + (testPt aT b).1) (testPt aT b).2) U)) ^ ε :=
        fun U hU => hSeg_main wr.1 (bareLiveP_of_live P hw) wr.2
          (parOf (SCGreen.barePath P wr.1)) (hparOf (SCGreen.barePath P wr.1))
          (Ysel wr.1) hY_sub (farFromD_ordFar P wr.1 (parOf (SCGreen.barePath P wr.1)) L)
          x₀ hx₀0 hx₀1 U hU ε hε_pos hε_le_eig v₁ y hv₁_le_v₀ hv₂_le_v₀
      exact xtube_pathwise_bound hd P Qd Dp hDp hbexp_eq hCE0 hCseg0 hh₆_pos hh₄_pos
        hε_pos hε_le_eig rfl rfl hw₀_pos hw₀_lt1 h2Cseg_Z h2Cseg_zsq
        hδQ_pos hδp0 hδp1 hδn htest_sum rfl hΔ_real hw hY_sub hexc_le hx₀0 hx₀1
        hZ0 hExca hExcb0 hExcbb hSeg_wr
    · simp [μ, hw]
  · rw [hμ_eq (fun w ρ =>
      ∑ U ∈ (SCForest.exX P (SCGreen.barePath P w) \ Ysel w).powerset,
        (Kext P Dp rb b_base w * SCScores.labF P (SCGreen.barePath P w)
          (pinGlue (Ysel w) (rootLabR P Qd w ρ x₀ 0) U)) ^ h₆ *
        Real.exp (c₆ * SCScores.hcZsq P (SCGreen.barePath P w)
          (pinGlue (Ysel w) (rootLabR P Qd w ρ x₀ 0) U)))]
    exact hI6r_main V P Dp n hn hD t Ysel hYselOK x₀ 0
      (by linarith only [hx₀0, hc₀₆_pos]) (by linarith only [hx₀1, hc₀₆_pos])
      (by simpa using hc₀₆_pos.le)
  · rw [hμ_eq (fun w ρ => Real.exp (c₁ * Z w ρ))]
    exact augLiveAt_le_of_augCharge P Qd hZ_chg
  · simpa [A₀] using hI4_at x₀ 0 (by linarith only [hx₀0, hc₀₄_pos])
      (by linarith only [hx₀1, hc₀₄_pos]) (by simpa using hc₀₄_pos.le)
  · intro b
    obtain ⟨h1, h2, h3⟩ := htest_rect b
    exact hI4_at (x₀ + (testPt aT b).1) (testPt aT b).2 h1 h2 h3

end N
end SCInterp
end CritFPTAS
