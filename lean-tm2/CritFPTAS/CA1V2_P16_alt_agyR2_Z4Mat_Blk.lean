import CritFPTAS.CA1V2_P16_alt_agyR2_Z4Mat_Diff

/-!
# CA-1 v2, P16 (`altAgyR2`). Polydisc mixed differences for `blkA`, `blkW`, `blkC`, `z4bA`, `z4bC`

Builds the block-level first leaf-flip difference and mixed second difference bounds needed for
short-channel `.mat` `.z4` rows (`Z4Mat.lean`):

1. **`QuadBound`**: 4-tuple algebraic bound `(a₁, a₀, b₁, b₀ : ℂ)` tracking uniform norms `≤ B`,
   shortening differences `‖a₁ - b₁‖, ‖a₀ - b₀‖ ≤ E`, leaf-flip differences `‖a₁ - a₀‖, ‖b₁ - b₀‖ ≤ D`,
   and mixed second difference `‖(a₁ - a₀) - (b₁ - b₀)‖ ≤ M`, closed under `const`, `add`, `sub`,
   `neg`, `smul`, `mul`, `prod`, and `inv`.
2. **`blkA_mixed_diff_ball`**: factors out `|blkA_neut|` via `k2F = k2F_neut * k2Phi'` and applies
   `QuadBound` to `k2Phi'` and its `h`-fold product, giving mixed second differences of `blkA`
   with explicit constants.
3. **`nablaQ_z4bA_le_of_rate` and `nablaQ_z4bC_le_of_rate`**: lifts `z4f_flip_diff_le_of_rate`
   and `nablaQ_z4f_sub_tf_le_of_rate` through `blkA`, `blkW`, and `poisC` to concrete single-block
   first-flip and mixed second-difference bounds for `z4bA`/`bA` and `z4bC`/`bC` on ALL of `dom L₀`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgyR2

open Finset AH ReadoutAsm CA2 SC.Proj SC.Phi.K4 SCShort Probe2Layout Probe2Layout.PTree P16

set_option maxHeartbeats 1600000
set_option maxRecDepth 2048

/-! ## 1. `QuadBound` algebra for 4-point mixed second differences -/

section QuadAlg

/-- Simultaneous uniform, first-difference, and mixed second-difference bounds on a 4-tuple
`(a₁, a₀, b₁, b₀ : ℂ)`. -/
structure QuadBound (B E D M : ℝ) (a₁ a₀ b₁ b₀ : ℂ) : Prop where
  hB0 : 0 ≤ B
  hE0 : 0 ≤ E
  hD0 : 0 ≤ D
  hM0 : 0 ≤ M
  ha₁ : ‖a₁‖ ≤ B
  ha₀ : ‖a₀‖ ≤ B
  hb₁ : ‖b₁‖ ≤ B
  hb₀ : ‖b₀‖ ≤ B
  hE₁ : ‖a₁ - b₁‖ ≤ E
  hE₀ : ‖a₀ - b₀‖ ≤ E
  hD_a : ‖a₁ - a₀‖ ≤ D
  hD_b : ‖b₁ - b₀‖ ≤ D
  hM : ‖(a₁ - a₀) - (b₁ - b₀)‖ ≤ M

lemma QuadBound.weaken {B E D M B' E' D' M' : ℝ} {a₁ a₀ b₁ b₀ : ℂ}
    (h : QuadBound B E D M a₁ a₀ b₁ b₀)
    (hB : B ≤ B') (hE : E ≤ E') (hD : D ≤ D') (hM : M ≤ M') :
    QuadBound B' E' D' M' a₁ a₀ b₁ b₀ :=
  ⟨h.hB0.trans hB, h.hE0.trans hE, h.hD0.trans hD, h.hM0.trans hM,
   h.ha₁.trans hB, h.ha₀.trans hB, h.hb₁.trans hB, h.hb₀.trans hB,
   h.hE₁.trans hE, h.hE₀.trans hE, h.hD_a.trans hD, h.hD_b.trans hD, h.hM.trans hM⟩

lemma QuadBound.const (c : ℂ) : QuadBound ‖c‖ 0 0 0 c c c c :=
  ⟨norm_nonneg c, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl,
   by simp, by simp, by simp, by simp, by simp⟩

lemma QuadBound.neg {B E D M : ℝ} {a₁ a₀ b₁ b₀ : ℂ}
    (h : QuadBound B E D M a₁ a₀ b₁ b₀) :
    QuadBound B E D M (-a₁) (-a₀) (-b₁) (-b₀) where
  hB0 := h.hB0; hE0 := h.hE0; hD0 := h.hD0; hM0 := h.hM0
  ha₁ := by simpa using h.ha₁
  ha₀ := by simpa using h.ha₀
  hb₁ := by simpa using h.hb₁
  hb₀ := by simpa using h.hb₀
  hE₁ := by rw [show -a₁ - -b₁ = -(a₁ - b₁) by ring, norm_neg]; exact h.hE₁
  hE₀ := by rw [show -a₀ - -b₀ = -(a₀ - b₀) by ring, norm_neg]; exact h.hE₀
  hD_a := by rw [show -a₁ - -a₀ = -(a₁ - a₀) by ring, norm_neg]; exact h.hD_a
  hD_b := by rw [show -b₁ - -b₀ = -(b₁ - b₀) by ring, norm_neg]; exact h.hD_b
  hM := by rw [show (-a₁ - -a₀) - (-b₁ - -b₀) = -((a₁ - a₀) - (b₁ - b₀)) by ring, norm_neg]; exact h.hM

lemma QuadBound.add {B₁ E₁ D₁ M₁ B₂ E₂ D₂ M₂ : ℝ} {a₁ a₀ b₁ b₀ c₁ c₀ d₁ d₀ : ℂ}
    (h₁ : QuadBound B₁ E₁ D₁ M₁ a₁ a₀ b₁ b₀) (h₂ : QuadBound B₂ E₂ D₂ M₂ c₁ c₀ d₁ d₀) :
    QuadBound (B₁ + B₂) (E₁ + E₂) (D₁ + D₂) (M₁ + M₂) (a₁ + c₁) (a₀ + c₀) (b₁ + d₁) (b₀ + d₀) where
  hB0 := add_nonneg h₁.hB0 h₂.hB0
  hE0 := add_nonneg h₁.hE0 h₂.hE0
  hD0 := add_nonneg h₁.hD0 h₂.hD0
  hM0 := add_nonneg h₁.hM0 h₂.hM0
  ha₁ := (norm_add_le _ _).trans (add_le_add h₁.ha₁ h₂.ha₁)
  ha₀ := (norm_add_le _ _).trans (add_le_add h₁.ha₀ h₂.ha₀)
  hb₁ := (norm_add_le _ _).trans (add_le_add h₁.hb₁ h₂.hb₁)
  hb₀ := (norm_add_le _ _).trans (add_le_add h₁.hb₀ h₂.hb₀)
  hE₁ := by rw [show (a₁ + c₁) - (b₁ + d₁) = (a₁ - b₁) + (c₁ - d₁) by ring]
            exact (norm_add_le _ _).trans (add_le_add h₁.hE₁ h₂.hE₁)
  hE₀ := by rw [show (a₀ + c₀) - (b₀ + d₀) = (a₀ - b₀) + (c₀ - d₀) by ring]
            exact (norm_add_le _ _).trans (add_le_add h₁.hE₀ h₂.hE₀)
  hD_a := by rw [show (a₁ + c₁) - (a₀ + c₀) = (a₁ - a₀) + (c₁ - c₀) by ring]
             exact (norm_add_le _ _).trans (add_le_add h₁.hD_a h₂.hD_a)
  hD_b := by rw [show (b₁ + d₁) - (b₀ + d₀) = (b₁ - b₀) + (d₁ - d₀) by ring]
             exact (norm_add_le _ _).trans (add_le_add h₁.hD_b h₂.hD_b)
  hM := by rw [show ((a₁ + c₁) - (a₀ + c₀)) - ((b₁ + d₁) - (b₀ + d₀)) =
              ((a₁ - a₀) - (b₁ - b₀)) + ((c₁ - c₀) - (d₁ - d₀)) by ring]
           exact (norm_add_le _ _).trans (add_le_add h₁.hM h₂.hM)

lemma QuadBound.sub {B₁ E₁ D₁ M₁ B₂ E₂ D₂ M₂ : ℝ} {a₁ a₀ b₁ b₀ c₁ c₀ d₁ d₀ : ℂ}
    (h₁ : QuadBound B₁ E₁ D₁ M₁ a₁ a₀ b₁ b₀) (h₂ : QuadBound B₂ E₂ D₂ M₂ c₁ c₀ d₁ d₀) :
    QuadBound (B₁ + B₂) (E₁ + E₂) (D₁ + D₂) (M₁ + M₂) (a₁ - c₁) (a₀ - c₀) (b₁ - d₁) (b₀ - d₀) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

lemma QuadBound.smul {B E D M : ℝ} {a₁ a₀ b₁ b₀ : ℂ} (s : ℂ)
    (h : QuadBound B E D M a₁ a₀ b₁ b₀) :
    QuadBound (‖s‖ * B) (‖s‖ * E) (‖s‖ * D) (‖s‖ * M) (s * a₁) (s * a₀) (s * b₁) (s * b₀) where
  hB0 := mul_nonneg (norm_nonneg s) h.hB0
  hE0 := mul_nonneg (norm_nonneg s) h.hE0
  hD0 := mul_nonneg (norm_nonneg s) h.hD0
  hM0 := mul_nonneg (norm_nonneg s) h.hM0
  ha₁ := by rw [norm_mul]; exact mul_le_mul_of_nonneg_left h.ha₁ (norm_nonneg s)
  ha₀ := by rw [norm_mul]; exact mul_le_mul_of_nonneg_left h.ha₀ (norm_nonneg s)
  hb₁ := by rw [norm_mul]; exact mul_le_mul_of_nonneg_left h.hb₁ (norm_nonneg s)
  hb₀ := by rw [norm_mul]; exact mul_le_mul_of_nonneg_left h.hb₀ (norm_nonneg s)
  hE₁ := by rw [← mul_sub, norm_mul]; exact mul_le_mul_of_nonneg_left h.hE₁ (norm_nonneg s)
  hE₀ := by rw [← mul_sub, norm_mul]; exact mul_le_mul_of_nonneg_left h.hE₀ (norm_nonneg s)
  hD_a := by rw [← mul_sub, norm_mul]; exact mul_le_mul_of_nonneg_left h.hD_a (norm_nonneg s)
  hD_b := by rw [← mul_sub, norm_mul]; exact mul_le_mul_of_nonneg_left h.hD_b (norm_nonneg s)
  hM := by rw [show (s * a₁ - s * a₀) - (s * b₁ - s * b₀) = s * ((a₁ - a₀) - (b₁ - b₀)) by ring,
               norm_mul]; exact mul_le_mul_of_nonneg_left h.hM (norm_nonneg s)

lemma QuadBound.mul {B₁ E₁ D₁ M₁ B₂ E₂ D₂ M₂ : ℝ} {a₁ a₀ b₁ b₀ c₁ c₀ d₁ d₀ : ℂ}
    (h₁ : QuadBound B₁ E₁ D₁ M₁ a₁ a₀ b₁ b₀) (h₂ : QuadBound B₂ E₂ D₂ M₂ c₁ c₀ d₁ d₀) :
    QuadBound (B₁ * B₂) (B₁ * E₂ + B₂ * E₁) (B₁ * D₂ + B₂ * D₁)
      (B₂ * M₁ + B₁ * M₂ + D₁ * E₂ + E₁ * D₂)
      (a₁ * c₁) (a₀ * c₀) (b₁ * d₁) (b₀ * d₀) where
  hB0 := mul_nonneg h₁.hB0 h₂.hB0
  hE0 := add_nonneg (mul_nonneg h₁.hB0 h₂.hE0) (mul_nonneg h₂.hB0 h₁.hE0)
  hD0 := add_nonneg (mul_nonneg h₁.hB0 h₂.hD0) (mul_nonneg h₂.hB0 h₁.hD0)
  hM0 := add_nonneg (add_nonneg (add_nonneg (mul_nonneg h₂.hB0 h₁.hM0) (mul_nonneg h₁.hB0 h₂.hM0))
    (mul_nonneg h₁.hD0 h₂.hE0)) (mul_nonneg h₁.hE0 h₂.hD0)
  ha₁ := by rw [norm_mul]; exact mul_le_mul h₁.ha₁ h₂.ha₁ (norm_nonneg _) h₁.hB0
  ha₀ := by rw [norm_mul]; exact mul_le_mul h₁.ha₀ h₂.ha₀ (norm_nonneg _) h₁.hB0
  hb₁ := by rw [norm_mul]; exact mul_le_mul h₁.hb₁ h₂.hb₁ (norm_nonneg _) h₁.hB0
  hb₀ := by rw [norm_mul]; exact mul_le_mul h₁.hb₀ h₂.hb₀ (norm_nonneg _) h₁.hB0
  hE₁ := by
    rw [show a₁ * c₁ - b₁ * d₁ = a₁ * (c₁ - d₁) + (a₁ - b₁) * d₁ by ring]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]; exact mul_le_mul h₁.ha₁ h₂.hE₁ (norm_nonneg _) h₁.hB0
    · rw [norm_mul, mul_comm B₂ E₁]; exact mul_le_mul h₁.hE₁ h₂.hb₁ (norm_nonneg _) h₁.hE0
  hE₀ := by
    rw [show a₀ * c₀ - b₀ * d₀ = a₀ * (c₀ - d₀) + (a₀ - b₀) * d₀ by ring]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]; exact mul_le_mul h₁.ha₀ h₂.hE₀ (norm_nonneg _) h₁.hB0
    · rw [norm_mul, mul_comm B₂ E₁]; exact mul_le_mul h₁.hE₀ h₂.hb₀ (norm_nonneg _) h₁.hE0
  hD_a := by
    rw [show a₁ * c₁ - a₀ * c₀ = a₁ * (c₁ - c₀) + (a₁ - a₀) * c₀ by ring]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]; exact mul_le_mul h₁.ha₁ h₂.hD_a (norm_nonneg _) h₁.hB0
    · rw [norm_mul, mul_comm B₂ D₁]; exact mul_le_mul h₁.hD_a h₂.ha₀ (norm_nonneg _) h₁.hD0
  hD_b := by
    rw [show b₁ * d₁ - b₀ * d₀ = b₁ * (d₁ - d₀) + (b₁ - b₀) * d₀ by ring]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]; exact mul_le_mul h₁.hb₁ h₂.hD_b (norm_nonneg _) h₁.hB0
    · rw [norm_mul, mul_comm B₂ D₁]; exact mul_le_mul h₁.hD_b h₂.hb₀ (norm_nonneg _) h₁.hD0
  hM := by
    have hid : (a₁ * c₁ - a₀ * c₀) - (b₁ * d₁ - b₀ * d₀) =
        ((a₁ - a₀) - (b₁ - b₀)) * c₁ + a₀ * ((c₁ - c₀) - (d₁ - d₀)) +
        (b₁ - b₀) * (c₁ - d₁) + (a₀ - b₀) * (d₁ - d₀) := by ring
    rw [hid]
    refine (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
    · rw [norm_mul, mul_comm B₂ M₁]; exact mul_le_mul h₁.hM h₂.ha₁ (norm_nonneg _) h₁.hM0
    · rw [norm_mul]; exact mul_le_mul h₁.ha₀ h₂.hM (norm_nonneg _) h₁.hB0
    · rw [norm_mul]; exact mul_le_mul h₁.hD_b h₂.hE₁ (norm_nonneg _) h₁.hD0
    · rw [norm_mul]; exact mul_le_mul h₁.hE₀ h₂.hD_b (norm_nonneg _) h₁.hE0

lemma QuadBound.inv {B E D M c : ℝ} {a₁ a₀ b₁ b₀ : ℂ}
    (h : QuadBound B E D M a₁ a₀ b₁ b₀) (hc : 0 < c)
    (hl1 : c ≤ ‖a₁‖) (hl0 : c ≤ ‖a₀‖) (hr1 : c ≤ ‖b₁‖) (hr0 : c ≤ ‖b₀‖) :
    QuadBound (1 / c) (E / c ^ 2) (D / c ^ 2) (M / c ^ 2 + 2 * B * D * E / c ^ 4)
      a₁⁻¹ a₀⁻¹ b₁⁻¹ b₀⁻¹ := by
  have ha1_ne : a₁ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hc hl1)
  have ha0_ne : a₀ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hc hl0)
  have hb1_ne : b₁ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hc hr1)
  have hb0_ne : b₀ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hc hr0)
  have hinv_le : ∀ {z : ℂ}, c ≤ ‖z‖ → ‖z⁻¹‖ ≤ 1 / c := fun hz => by
    rw [norm_inv, one_div]; exact inv_anti₀ hc hz
  have hsub_inv : ∀ (u v : ℂ) (K : ℝ), c ≤ ‖u‖ → c ≤ ‖v‖ → ‖u - v‖ ≤ K → 0 ≤ K →
      ‖u⁻¹ - v⁻¹‖ ≤ K / c ^ 2 := fun u v K hu hv hK hK0 => by
    have hu_ne : u ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hc hu)
    have hv_ne : v ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hc hv)
    have hid : u⁻¹ - v⁻¹ = -(u - v) / (u * v) := by field_simp [hu_ne, hv_ne]; ring
    rw [hid, norm_div, norm_neg, norm_mul]
    exact div_le_div₀ hK0 hK (sq_pos_of_pos hc) (by rw [sq]; exact mul_le_mul hu hv hc.le (norm_nonneg _))
  refine ⟨by positivity, div_nonneg h.hE0 (sq_nonneg c), div_nonneg h.hD0 (sq_nonneg c),
    add_nonneg (div_nonneg h.hM0 (sq_nonneg c))
      (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h.hB0) h.hD0) h.hE0) (by positivity)),
    hinv_le hl1, hinv_le hl0, hinv_le hr1, hinv_le hr0,
    hsub_inv a₁ b₁ E hl1 hr1 h.hE₁ h.hE0, hsub_inv a₀ b₀ E hl0 hr0 h.hE₀ h.hE0,
    hsub_inv a₁ a₀ D hl1 hl0 h.hD_a h.hD0, hsub_inv b₁ b₀ D hr1 hr0 h.hD_b h.hD0, ?_⟩
  have hid : (a₁⁻¹ - a₀⁻¹) - (b₁⁻¹ - b₀⁻¹) =
      -((a₁ - a₀) - (b₁ - b₀)) / (a₁ * a₀) +
      (b₁ - b₀) * ((a₁ - b₁) * a₀ + b₁ * (a₀ - b₀)) / (a₁ * a₀ * b₁ * b₀) := by
    field_simp [ha1_ne, ha0_ne, hb1_ne, hb0_ne]; ring
  rw [hid]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_div, norm_neg, norm_mul]
    exact div_le_div₀ h.hM0 h.hM (sq_pos_of_pos hc)
      (by rw [sq]; exact mul_le_mul hl1 hl0 hc.le (norm_nonneg _))
  · rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul]
    have hnum : ‖b₁ - b₀‖ * ‖(a₁ - b₁) * a₀ + b₁ * (a₀ - b₀)‖ ≤ 2 * B * D * E := by
      have hmid : ‖(a₁ - b₁) * a₀ + b₁ * (a₀ - b₀)‖ ≤ 2 * B * E := by
        have h1 : ‖(a₁ - b₁) * a₀‖ ≤ E * B := by
          rw [norm_mul]; exact mul_le_mul h.hE₁ h.ha₀ (norm_nonneg _) h.hE0
        have h2 : ‖b₁ * (a₀ - b₀)‖ ≤ B * E := by
          rw [norm_mul]; exact mul_le_mul h.hb₁ h.hE₀ (norm_nonneg _) h.hB0
        calc _ ≤ E * B + B * E := (norm_add_le _ _).trans (add_le_add h1 h2)
          _ = 2 * B * E := by ring
      calc _ ≤ D * (2 * B * E) := mul_le_mul h.hD_b hmid (norm_nonneg _) h.hD0
        _ = 2 * B * D * E := by ring
    have hden : c ^ 4 ≤ ‖a₁‖ * ‖a₀‖ * ‖b₁‖ * ‖b₀‖ := by
      have h1 : c ^ 2 ≤ ‖a₁‖ * ‖a₀‖ := by rw [sq]; exact mul_le_mul hl1 hl0 hc.le (norm_nonneg _)
      have h2 : c ^ 2 ≤ ‖b₁‖ * ‖b₀‖ := by rw [sq]; exact mul_le_mul hr1 hr0 hc.le (norm_nonneg _)
      calc c ^ 4 = c ^ 2 * c ^ 2 := by ring
        _ ≤ (‖a₁‖ * ‖a₀‖) * (‖b₁‖ * ‖b₀‖) := mul_le_mul h1 h2 (sq_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = ‖a₁‖ * ‖a₀‖ * ‖b₁‖ * ‖b₀‖ := by ring
    exact div_le_div₀ (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h.hB0) h.hD0) h.hE0)
      hnum (pow_pos hc 4) hden

lemma QuadBound.prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {B E D M : ℝ} (hB1 : 1 ≤ B) (hE0 : 0 ≤ E) (hD0 : 0 ≤ D) (hM0 : 0 ≤ M)
    {f₁ f₀ g₁ g₀ : ι → ℂ}
    (hf : ∀ i ∈ s, QuadBound B E D M (f₁ i) (f₀ i) (g₁ i) (g₀ i)) :
    QuadBound (B ^ s.card) ((s.card : ℝ) * B ^ s.card * E)
      ((s.card : ℝ) * B ^ s.card * D)
      ((s.card : ℝ) * B ^ s.card * M + ((s.card : ℝ) ^ 2) * B ^ s.card * D * E)
      (∏ i ∈ s, f₁ i) (∏ i ∈ s, f₀ i) (∏ i ∈ s, g₁ i) (∏ i ∈ s, g₀ i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, pow_zero, Nat.cast_zero, zero_mul, Finset.prod_empty, zero_pow (by norm_num : 2 ≠ 0), add_zero]
    simpa only [norm_one] using QuadBound.const (1 : ℂ)
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hmul := hfa.mul hih
    simp only [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    have hB0 : 0 ≤ B := zero_le_one.trans hB1
    have hBk0 : 0 ≤ B ^ s.card := pow_nonneg hB0 _
    have hs0 : (0 : ℝ) ≤ (s.card : ℝ) := Nat.cast_nonneg _
    refine hmul.weaken ?_ ?_ ?_ ?_
    · rw [pow_succ']
    · rw [pow_succ']
      have h1 : B ^ s.card * E ≤ B * B ^ s.card * E :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hBk0 hB1) hE0
      linarith
    · rw [pow_succ']
      have h1 : B ^ s.card * D ≤ B * B ^ s.card * D :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hBk0 hB1) hD0
      linarith
    · rw [pow_succ' B s.card]
      have hDE0 : 0 ≤ D * E := mul_nonneg hD0 hE0
      have hBk_le : B ^ s.card ≤ B * B ^ s.card := le_mul_of_one_le_left hBk0 hB1
      have h1 : B ^ s.card * M ≤ B * B ^ s.card * M := mul_le_mul_of_nonneg_right hBk_le hM0
      have h2 : (2 * (s.card : ℝ)) * B ^ s.card * (D * E) ≤
          (2 * (s.card : ℝ) + 1) * (B * B ^ s.card) * (D * E) := by
        have ha' : (2 * (s.card : ℝ)) * B ^ s.card ≤ (2 * (s.card : ℝ) + 1) * (B * B ^ s.card) := by
          nlinarith only [hs0, hB1, hBk0, hBk_le]
        exact mul_le_mul_of_nonneg_right ha' hDE0
      have hL : B ^ s.card * M + B * ((s.card : ℝ) * B ^ s.card * M + (s.card : ℝ) ^ 2 * B ^ s.card * D * E) +
          D * ((s.card : ℝ) * B ^ s.card * E) + E * ((s.card : ℝ) * B ^ s.card * D) =
          B ^ s.card * M + (s.card : ℝ) * (B * B ^ s.card) * M +
          (s.card : ℝ) ^ 2 * (B * B ^ s.card) * (D * E) + (2 * (s.card : ℝ)) * B ^ s.card * (D * E) := by ring
      have hR : ((s.card : ℝ) + 1) * (B * B ^ s.card) * M + ((s.card : ℝ) + 1) ^ 2 * (B * B ^ s.card) * D * E =
          B * B ^ s.card * M + (s.card : ℝ) * (B * B ^ s.card) * M +
          (s.card : ℝ) ^ 2 * (B * B ^ s.card) * (D * E) + (2 * (s.card : ℝ) + 1) * (B * B ^ s.card) * (D * E) := by ring
      rw [hL, hR]; linarith

end QuadAlg

/-! ## 2. Polydisc mixed second difference for `blkA` -/

section BlkAMixed

variable {n : ℕ}

private lemma fullV_bK_real' (hd : 2 ≤ n + 1) :
    ∀ (h : ℕ) (τ : Pos n → Bool),
      ∃ b : ℝ, fullV (𝕜 := ℂ) h (fun δ => bK (τ δ)) = (b : ℂ) ∧
        fullV (𝕜 := ℝ) h (fun δ => bK (τ δ)) = b ∧ 0 ≤ b ∧ b ≤ 1
  | 0, τ => by
      cases hτ : τ [] with
      | false => exact ⟨0, by simp [fullV, bK, hτ], by simp [fullV, bK, hτ], le_rfl, zero_le_one⟩
      | true => exact ⟨1, by simp [fullV, bK, hτ], by simp [fullV, bK, hτ], zero_le_one, le_rfl⟩
  | h + 1, τ => by
      choose b hbC hbR hb0 hb1 using fun i : Fin (n + 1) => fullV_bK_real' hd h (fun δ => τ (i :: δ))
      have hlam_pos : 0 < lamc (n + 1) := by
        unfold lamc
        have hd2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
        have : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) - 1 := by linarith
        positivity
      have hprod_nn : 0 ≤ ∏ i : Fin (n + 1), (1 - b i) :=
        Finset.prod_nonneg fun i _ => by linarith [hb1 i]
      let B : ℝ := (lamc (n + 1) * ∏ i, (1 - b i)) / (1 + lamc (n + 1) * ∏ i, (1 - b i))
      refine ⟨B, ?_, ?_, div_nonneg (mul_nonneg hlam_pos.le hprod_nn) (by linarith [mul_nonneg hlam_pos.le hprod_nn]),
        (div_le_one (by linarith [mul_nonneg hlam_pos.le hprod_nn])).mpr (by linarith)⟩
      · simp only [fullV, psiK, hbC, B]; push_cast; rfl
      · simp only [fullV, psiK, hbR, B, RCLike.ofReal_real_eq_id, id_eq]

private lemma fullV_pN_eq' (hd : 2 ≤ n + 1) :
    ∀ h : ℕ, fullV (n := n) (𝕜 := ℝ) h (fun _ => pN n) = pN n
  | 0 => rfl
  | h + 1 => by
      simp only [fullV, fullV_pN_eq' hd h]
      unfold psiK pN lamc
      simp only [RCLike.ofReal_real_eq_id, id_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hd2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
      have hd0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by linarith
      have hd1 : ((n + 1 : ℕ) : ℝ) - 1 ≠ 0 := by linarith
      have hsub : 1 - 1 / ((n + 1 : ℕ) : ℝ) = (((n + 1 : ℕ) : ℝ) - 1) / ((n + 1 : ℕ) : ℝ) := by
        field_simp [hd0]
      have hnum : ((n + 1 : ℕ) : ℝ) ^ (n + 1) / (((n + 1 : ℕ) : ℝ) - 1) ^ (n + 1 + 1) *
          ((((n + 1 : ℕ) : ℝ) - 1) / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) =
          1 / (((n + 1 : ℕ) : ℝ) - 1) := by
        rw [div_pow, pow_succ (((n + 1 : ℕ) : ℝ) - 1) (n + 1)]
        field_simp [hd0, hd1]
      rw [hsub, hnum]
      field_simp [hd0, hd1]; ring

private def k2Phi' (h : ℕ) (t : Pos n → ℂ) (τ : Pos n → Bool) (j : Fin (n + 1)) (s : Pos n) : ℂ :=
  let p : ℂ := ((pN n : ℝ) : ℂ)
  let q : ℂ := ((1 - pN n : ℝ) : ℂ)
  let a := fullV (𝕜 := ℂ) (h + 1) t
  let c : Fin (n + 1) → ℂ := fun k => fullV (𝕜 := ℂ) h (fun δ => t (k :: δ))
  let P2 : ℂ := ∏ k : Fin (n + 1),
    ((1 - fullV (𝕜 := ℝ) h (fun δ => bK (Function.update τ s true (k :: δ))) : ℝ) : ℂ) / q
  let R1 : ℂ := ∏ k ∈ univ.filter (· < j), (q / (1 - c k))
  let R2 : ℂ := ∏ k : Fin (n + 1), (q / (1 - c k))
  (a / p) * ((1 - a) / q) * (q / (1 - c j)) * R1 * ((q + p * P2) / ((1 - a) + a * P2 * R2))

private lemma k2F_eq_neut_mul_k2Phi' (hd : 2 ≤ n + 1) {r : ℝ} (_hr0 : 0 ≤ r) (hr : r ≤ 1 / 100)
    (h : ℕ) (t : Pos n → ℂ) (τ : Pos n → Bool) (j : Fin (n + 1)) (s : Pos n)
    (hc : ∀ k : Fin (n + 1), InBall n r (fullV (𝕜 := ℂ) h (fun δ => t (k :: δ)))) :
    k2F (𝕜 := ℂ) h t τ j s =
      ((k2F (𝕜 := ℝ) h (fun _ => pN n) τ j s : ℝ) : ℂ) * k2Phi' h t τ j s := by
  have hd2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by linarith
  have hd1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) - 1 := by linarith
  have hp_pos : (0 : ℝ) < pN n := by unfold pN; positivity
  have hq_eq : 1 - pN n = (((n + 1 : ℕ) : ℝ) - 1) / ((n + 1 : ℕ) : ℝ) := by
    unfold pN; field_simp [hd0.ne']
  have hq_pos : (0 : ℝ) < 1 - pN n := by rw [hq_eq]; exact div_pos hd1 hd0
  have hp_ne : ((pN n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp_pos.ne'
  have hq_ne : ((1 - pN n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hq_pos.ne'
  set a := fullV (𝕜 := ℂ) (h + 1) t
  set c : Fin (n + 1) → ℂ := fun k => fullV (𝕜 := ℂ) h (fun δ => t (k :: δ))
  have hc_ne : ∀ k, (1 : ℂ) - c k ≠ 0 := fun k => by
    have hck := hc k
    unfold InBall at hck
    have h1 : ‖(1 : ℂ) - c k‖ ≥ (1 - pN n) - r / ((n + 1 : ℕ) : ℝ) := by
      have hsplit : (1 : ℂ) - c k = ((1 - pN n : ℝ) : ℂ) - (c k - ((pN n : ℝ) : ℂ)) := by push_cast; ring
      rw [hsplit]
      have htri := norm_sub_norm_le ((1 - pN n : ℝ) : ℂ) (c k - ((pN n : ℝ) : ℂ))
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq_pos] at htri
      linarith
    have hpos : 0 < (1 - pN n) - r / ((n + 1 : ℕ) : ℝ) := by
      rw [hq_eq, ← sub_div]; exact div_pos (by linarith) hd0
    exact norm_pos_iff.mp (lt_of_lt_of_le hpos h1)
  choose b1 h1C h1R h10 h11 using fun k => fullV_bK_real' hd h (fun δ => τ (k :: δ))
  choose b2 h2C h2R h20 h21 using fun k =>
    fullV_bK_real' hd h (fun δ => Function.update τ s true (k :: δ))
  have hq_ne' : (1 : ℂ) - ((pN n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hq_pos.ne'
  have hhK1 : ∀ k, hK (𝕜 := ℂ) h t τ k =
      ((1 - b1 k : ℝ) : ℂ) / ((1 - pN n : ℝ) : ℂ) * (((1 - pN n : ℝ) : ℂ) / (1 - c k)) := fun k => by
    unfold hK
    change (1 - fullV (𝕜 := ℂ) h (fun δ => bK (τ (k :: δ)))) / (1 - c k) = _
    rw [h1C k]; push_cast; field_simp [hq_ne', hc_ne k]
  have hhK2 : ∀ k, hK (𝕜 := ℂ) h t (Function.update τ s true) k =
      ((1 - b2 k : ℝ) : ℂ) / ((1 - pN n : ℝ) : ℂ) * (((1 - pN n : ℝ) : ℂ) / (1 - c k)) := fun k => by
    unfold hK
    change (1 - fullV (𝕜 := ℂ) h (fun δ => bK (Function.update τ s true (k :: δ)))) / (1 - c k) = _
    rw [h2C k]; push_cast; field_simp [hq_ne', hc_ne k]
  have hD0_pos : (0 : ℝ) < (1 - pN n) +
      pN n * ∏ k : Fin (n + 1), (1 - b2 k) / (1 - pN n) := by
    have hprod_nn : 0 ≤ ∏ k : Fin (n + 1), (1 - b2 k) / (1 - pN n) :=
      Finset.prod_nonneg fun k _ => div_nonneg (by linarith [h21 k]) hq_pos.le
    linarith [mul_nonneg hp_pos.le hprod_nn]
  have hD0_ne : (((1 - pN n : ℝ) : ℂ) + ((pN n : ℝ) : ℂ) *
      ∏ k : Fin (n + 1), ((1 - b2 k : ℝ) : ℂ) / ((1 - pN n : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast hD0_pos.ne'
  have hD_eq : (1 - a) + a * ∏ k, hK (𝕜 := ℂ) h t (Function.update τ s true) k =
      (1 - a) + a * (∏ k : Fin (n + 1), ((1 - b2 k : ℝ) : ℂ) / ((1 - pN n : ℝ) : ℂ)) *
        ∏ k : Fin (n + 1), (((1 - pN n : ℝ) : ℂ) / (1 - c k)) := by
    simp_rw [hhK2, Finset.prod_mul_distrib, mul_assoc]
  have hneut : ((k2F (𝕜 := ℝ) h (fun _ => pN n) τ j s : ℝ) : ℂ) =
      -(((pN n : ℝ) : ℂ) * ((1 - pN n : ℝ) : ℂ) / ((1 - pN n : ℝ) : ℂ)) *
        (∏ k ∈ univ.filter (· < j), ((1 - b1 k : ℝ) : ℂ) / ((1 - pN n : ℝ) : ℂ)) /
        (((1 - pN n : ℝ) : ℂ) + ((pN n : ℝ) : ℂ) *
          ∏ k : Fin (n + 1), ((1 - b2 k : ℝ) : ℂ) / ((1 - pN n : ℝ) : ℂ)) := by
    unfold k2F hK
    simp only [fullV_pN_eq' hd, h1R, h2R]; push_cast; rfl
  rw [hneut]
  unfold k2F k2Phi'
  change -(a * (1 - a) / (1 - c j)) * (∏ k ∈ univ.filter (· < j), hK (𝕜 := ℂ) h t τ k) /
      ((1 - a) + a * ∏ k, hK (𝕜 := ℂ) h t (Function.update τ s true) k) = _
  rw [hD_eq]
  simp_rw [hhK1, Finset.prod_mul_distrib]
  simp only [h2R]
  set P1 : ℂ := ∏ k ∈ univ.filter (· < j), ((1 - b1 k : ℝ) : ℂ) / ((1 - pN n : ℝ) : ℂ)
  set P2 : ℂ := ∏ k : Fin (n + 1), ((1 - b2 k : ℝ) : ℂ) / ((1 - pN n : ℝ) : ℂ)
  set R1 : ℂ := ∏ k ∈ univ.filter (· < j), (((1 - pN n : ℝ) : ℂ) / (1 - c k))
  set R2 : ℂ := ∏ k : Fin (n + 1), (((1 - pN n : ℝ) : ℂ) / (1 - c k))
  set q : ℂ := ((1 - pN n : ℝ) : ℂ)
  set p : ℂ := ((pN n : ℝ) : ℂ)
  set D : ℂ := (1 - a) + a * P2 * R2
  set D0 : ℂ := q + p * P2
  change -(a * (1 - a) / (1 - c j)) * (P1 * R1) / D =
    (-(p * q / q) * P1 / D0) * ((a / p) * ((1 - a) / q) * (q / (1 - c j)) * R1 * (D0 / D))
  by_cases hD : D = 0
  · rw [hD]; simp
  · field_simp [hp_ne, hq_ne, hc_ne j, hD0_ne, hD]

/-- Polydisc `QuadBound` for `k2Phi'`: uniform norm `≤ 32`, first-differences `≤ 20000 * d * (E, D)`,
and mixed second difference `≤ 40000 * d * M + 20000000 * d^2 * D * E`. -/
private lemma k2Phi'_quad (hd : 2 ≤ n + 1) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 100)
    (h : ℕ) (τ : Pos n → Bool) (j : Fin (n + 1)) (s : Pos n)
    (t₁ t₀ u₁ u₀ : Pos n → ℂ)
    {E D M : ℝ} (hE0 : 0 ≤ E) (hD0 : 0 ≤ D) (hM0 : 0 ≤ M)
    (ha_ball : InBall n r (fullV (𝕜 := ℂ) (h + 1) t₁) ∧ InBall n r (fullV (𝕜 := ℂ) (h + 1) t₀) ∧
      InBall n r (fullV (𝕜 := ℂ) (h + 1) u₁) ∧ InBall n r (fullV (𝕜 := ℂ) (h + 1) u₀))
    (hc_ball : ∀ k : Fin (n + 1),
      InBall n r (fullV (𝕜 := ℂ) h (fun δ => t₁ (k :: δ))) ∧
      InBall n r (fullV (𝕜 := ℂ) h (fun δ => t₀ (k :: δ))) ∧
      InBall n r (fullV (𝕜 := ℂ) h (fun δ => u₁ (k :: δ))) ∧
      InBall n r (fullV (𝕜 := ℂ) h (fun δ => u₀ (k :: δ))))
    (ha_q : QuadBound 1 E D M (fullV (𝕜 := ℂ) (h + 1) t₁) (fullV (𝕜 := ℂ) (h + 1) t₀)
      (fullV (𝕜 := ℂ) (h + 1) u₁) (fullV (𝕜 := ℂ) (h + 1) u₀))
    (hc_q : ∀ k : Fin (n + 1), QuadBound 1 E D M
      (fullV (𝕜 := ℂ) h (fun δ => t₁ (k :: δ))) (fullV (𝕜 := ℂ) h (fun δ => t₀ (k :: δ)))
      (fullV (𝕜 := ℂ) h (fun δ => u₁ (k :: δ))) (fullV (𝕜 := ℂ) h (fun δ => u₀ (k :: δ)))) :
    QuadBound 32
      (20000 * ((n + 1 : ℕ) : ℝ) * E)
      (20000 * ((n + 1 : ℕ) : ℝ) * D)
      (40000 * ((n + 1 : ℕ) : ℝ) * M + 20000000 * ((n + 1 : ℕ) : ℝ) ^ 2 * D * E)
      (k2Phi' h t₁ τ j s) (k2Phi' h t₀ τ j s) (k2Phi' h u₁ τ j s) (k2Phi' h u₀ τ j s) := by
  set dR : ℝ := ((n + 1 : ℕ) : ℝ)
  have hd2 : (2 : ℝ) ≤ dR := by dsimp only [dR]; exact_mod_cast hd
  have hd0 : (0 : ℝ) < dR := by linarith
  have hd1 : (0 : ℝ) < dR - 1 := by linarith
  have hp_pos : (0 : ℝ) < pN n := by unfold pN; positivity
  have hq_eq : 1 - pN n = (dR - 1) / dR := by unfold pN dR; field_simp [hd0.ne']
  have hq_pos : (0 : ℝ) < 1 - pN n := by rw [hq_eq]; exact div_pos hd1 hd0
  have hq_ge : (1 / 2 : ℝ) ≤ 1 - pN n := by rw [hq_eq, le_div_iff₀ hd0]; linarith
  have hq_inv_le : (1 - pN n)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hq_pos (by norm_num)]; linarith
  set p : ℂ := ((pN n : ℝ) : ℂ)
  set q : ℂ := ((1 - pN n : ℝ) : ℂ)
  have hp_inv : ‖p⁻¹‖ = dR := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp_pos]; unfold pN dR; simp
  have hq_inv : ‖q⁻¹‖ ≤ 2 := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq_pos]; exact hq_inv_le
  have hDE0 : 0 ≤ D * E := mul_nonneg hD0 hE0
  have he4_le2 : Real.exp (4 * r) ≤ 2 := by
    have hbd := Real.exp_bound (x := 4 * r) (n := 1) (by rw [abs_of_nonneg (by linarith)]; linarith) (by norm_num)
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      pow_one, Nat.factorial_one, abs_of_nonneg (by linarith : 0 ≤ 4 * r)] at hbd
    have := (le_abs_self _).trans hbd; norm_num at this; linarith
  -- Uniform norm bounds on `InBall n r`:
  have h_ap_norm : ∀ z : ℂ, InBall n r z → ‖z / p‖ ≤ 2 ∧ ‖z / p - 1‖ ≤ r := fun z hz => by
    unfold InBall at hz
    have hp_ne : p ≠ 0 := by dsimp only [p]; exact_mod_cast hp_pos.ne'
    have hdiff : ‖z / p - 1‖ ≤ r := by
      rw [show z / p - 1 = (z - p) / p by field_simp [hp_ne], norm_div, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hp_pos]
      unfold pN; rw [one_div, div_inv_eq_mul]
      calc ‖z - p‖ * dR ≤ (r / dR) * dR := mul_le_mul_of_nonneg_right hz hd0.le
        _ = r := div_mul_cancel₀ r hd0.ne'
    have h1 : ‖z / p‖ ≤ 1 + r := by
      have := norm_add_le (1 : ℂ) (z / p - 1); rw [add_sub_cancel, norm_one] at this; linarith
    exact ⟨by linarith, hdiff⟩
  have h_aq_norm : ∀ z : ℂ, InBall n r z →
      ‖(1 - z) / q‖ ≤ 2 ∧ ‖(1 - z) / q - 1‖ ≤ r / (dR - 1) ∧ 1 - r / (dR - 1) ≤ ‖(1 - z) / q‖ := fun z hz => by
    unfold InBall at hz
    have hq_ne : q ≠ 0 := by dsimp only [q]; exact_mod_cast hq_pos.ne'
    have hdiff : ‖(1 - z) / q - 1‖ ≤ r / (dR - 1) := by
      rw [show (1 - z) / q - 1 = (p - z) / q by
        have : (1 : ℂ) - q = p := by dsimp only [p, q]; push_cast; ring
        field_simp [hq_ne]; rw [← this]; ring, norm_div, norm_sub_rev,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq_pos, hq_eq, div_div_eq_mul_div]
      calc ‖z - p‖ * dR / (dR - 1) ≤ (r / dR) * dR / (dR - 1) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hz hd0.le) hd1.le
        _ = r / (dR - 1) := by field_simp [hd0.ne']
    have h1 : ‖(1 - z) / q‖ ≤ 1 + r / (dR - 1) := by
      have := norm_add_le (1 : ℂ) ((1 - z) / q - 1); rw [add_sub_cancel, norm_one] at this; linarith
    have hlo : 1 - r / (dR - 1) ≤ ‖(1 - z) / q‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-((1 - z) / q - 1))
      rw [sub_neg_eq_add, add_sub_cancel, norm_neg, norm_one] at this; linarith
    have hle_r : r / (dR - 1) ≤ r := div_le_self hr0 (by linarith)
    exact ⟨by linarith, hdiff, hlo⟩
  set B_ck : ℝ := Real.exp (2 * r / (dR - 1))
  have hBck1 : 1 ≤ B_ck := Real.one_le_exp (div_nonneg (by linarith) hd1.le)
  have hBck_pow : B_ck ^ (n + 1) ≤ Real.exp (4 * r) := by
    unfold B_ck; rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    change dR * (2 * r / (dR - 1)) ≤ 4 * r
    rw [mul_div_assoc', div_le_iff₀ hd1]; nlinarith only [hd2, hr0]
  have hBck_le2 : B_ck ≤ 2 := by
    have h1 : 2 * r / (dR - 1) ≤ 4 * r := by
      have := div_le_self (show 0 ≤ 2 * r by linarith) (by linarith : (1 : ℝ) ≤ dR - 1); linarith
    exact (Real.exp_le_exp.mpr h1).trans he4_le2
  have h_inv_q : ∀ z : ℂ, InBall n r z →
      ‖q / (1 - z)‖ ≤ B_ck ∧ ‖q / (1 - z) - 1‖ ≤ 2 * r / (dR - 1) := fun z hz => by
    obtain ⟨_, hdiff, hlo⟩ := h_aq_norm z hz
    have hge_half : (1 / 2 : ℝ) ≤ 1 - r / (dR - 1) := by
      have : r / (dR - 1) ≤ r := div_le_self hr0 (by linarith); linarith
    have hpos : 0 < 1 - r / (dR - 1) := by linarith
    have hne : ((1 - z) / q) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hpos hlo)
    have heq : q / (1 - z) = ((1 - z) / q)⁻¹ := by rw [inv_div]
    have hnorm : ‖q / (1 - z)‖ ≤ (1 - r / (dR - 1))⁻¹ := by
      rw [heq, norm_inv]; exact inv_anti₀ hpos hlo
    have hinv_exp : (1 - r / (dR - 1))⁻¹ ≤ B_ck := by
      have hx : 0 ≤ r / (dR - 1) := div_nonneg hr0 hd1.le
      have hx2 : r / (dR - 1) ≤ 1 / 2 := by linarith
      rw [inv_le_iff_one_le_mul₀ hpos, mul_comm]
      have h1 : 1 + 2 * r / (dR - 1) ≤ B_ck := by linarith [Real.add_one_le_exp (2 * r / (dR - 1))]
      have h2 : 1 ≤ (1 - r / (dR - 1)) * (1 + 2 * r / (dR - 1)) := by
        have : 2 * r / (dR - 1) = 2 * (r / (dR - 1)) := by ring
        rw [this]; nlinarith only [hx, hx2]
      exact h2.trans (mul_le_mul_of_nonneg_left h1 hpos.le)
    have hsub : ‖q / (1 - z) - 1‖ ≤ 2 * r / (dR - 1) := by
      have hinv_sub : ∀ w : ℂ, w ≠ 0 → w⁻¹ - 1 = -(w - 1) / w := fun w hw => by field_simp [hw]; ring
      rw [heq, hinv_sub _ hne, norm_div, norm_neg]
      calc ‖(1 - z) / q - 1‖ / ‖(1 - z) / q‖
          ≤ (r / (dR - 1)) / (1 / 2) := div_le_div₀ (div_nonneg hr0 hd1.le) hdiff (by norm_num) (hge_half.trans hlo)
        _ = 2 * r / (dR - 1) := by ring
    exact ⟨hnorm.trans hinv_exp, hsub⟩
  -- Factor 1: `a / p`
  have hQ_ap : QuadBound 2 (dR * E) (dR * D) (dR * M)
      (fullV (𝕜 := ℂ) (h + 1) t₁ / p) (fullV (𝕜 := ℂ) (h + 1) t₀ / p)
      (fullV (𝕜 := ℂ) (h + 1) u₁ / p) (fullV (𝕜 := ℂ) (h + 1) u₀ / p) := by
    have h1 := ha_q.smul p⁻¹
    rw [hp_inv] at h1
    refine ⟨by norm_num, h1.hE0, h1.hD0, h1.hM0,
      (h_ap_norm _ ha_ball.1).1, (h_ap_norm _ ha_ball.2.1).1,
      (h_ap_norm _ ha_ball.2.2.1).1, (h_ap_norm _ ha_ball.2.2.2).1, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [div_eq_inv_mul] using h1.hE₁
    · simpa only [div_eq_inv_mul] using h1.hE₀
    · simpa only [div_eq_inv_mul] using h1.hD_a
    · simpa only [div_eq_inv_mul] using h1.hD_b
    · simpa only [div_eq_inv_mul] using h1.hM
  -- Factor 2: `(1 - a) / q`
  have hQ_aq : QuadBound 2 (2 * E) (2 * D) (2 * M)
      ((1 - fullV (𝕜 := ℂ) (h + 1) t₁) / q) ((1 - fullV (𝕜 := ℂ) (h + 1) t₀) / q)
      ((1 - fullV (𝕜 := ℂ) (h + 1) u₁) / q) ((1 - fullV (𝕜 := ℂ) (h + 1) u₀) / q) := by
    have h1 := (((QuadBound.const (1 : ℂ)).sub ha_q).smul q⁻¹).weaken le_rfl
      (by simp only [zero_add]; exact mul_le_mul_of_nonneg_right hq_inv hE0)
      (by simp only [zero_add]; exact mul_le_mul_of_nonneg_right hq_inv hD0)
      (by simp only [zero_add]; exact mul_le_mul_of_nonneg_right hq_inv hM0)
    refine ⟨by norm_num, by positivity, by positivity, by positivity,
      (h_aq_norm _ ha_ball.1).1, (h_aq_norm _ ha_ball.2.1).1,
      (h_aq_norm _ ha_ball.2.2.1).1, (h_aq_norm _ ha_ball.2.2.2).1, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [div_eq_inv_mul] using h1.hE₁
    · simpa only [div_eq_inv_mul] using h1.hE₀
    · simpa only [div_eq_inv_mul] using h1.hD_a
    · simpa only [div_eq_inv_mul] using h1.hD_b
    · simpa only [div_eq_inv_mul] using h1.hM
  -- Factor 3 (per child `k`): `q / (1 - c k)`
  have hQ_ck : ∀ k : Fin (n + 1), QuadBound B_ck (8 * E) (8 * D) (8 * M + 256 * D * E)
      (q / (1 - fullV (𝕜 := ℂ) h (fun δ => t₁ (k :: δ))))
      (q / (1 - fullV (𝕜 := ℂ) h (fun δ => t₀ (k :: δ))))
      (q / (1 - fullV (𝕜 := ℂ) h (fun δ => u₁ (k :: δ))))
      (q / (1 - fullV (𝕜 := ℂ) h (fun δ => u₀ (k :: δ)))) := fun k => by
    have h1 := (((QuadBound.const (1 : ℂ)).sub (hc_q k)).smul q⁻¹).weaken le_rfl
      (by simp only [zero_add]; exact mul_le_mul_of_nonneg_right hq_inv hE0)
      (by simp only [zero_add]; exact mul_le_mul_of_nonneg_right hq_inv hD0)
      (by simp only [zero_add]; exact mul_le_mul_of_nonneg_right hq_inv hM0)
    have hlo_half : ∀ z : ℂ, InBall n r z → (1 / 2 : ℝ) ≤ ‖q⁻¹ * (1 - z)‖ := fun z hz => by
      rw [← div_eq_inv_mul]
      have hge := (h_aq_norm z hz).2.2
      have : r / (dR - 1) ≤ r := div_le_self hr0 (by linarith); linarith
    have hhi2 : ∀ z : ℂ, InBall n r z → ‖q⁻¹ * (1 - z)‖ ≤ 2 := fun z hz => by
      rw [← div_eq_inv_mul]; exact (h_aq_norm z hz).1
    have hB2 : QuadBound 2 (2 * E) (2 * D) (2 * M)
        (q⁻¹ * (1 - fullV (𝕜 := ℂ) h (fun δ => t₁ (k :: δ))))
        (q⁻¹ * (1 - fullV (𝕜 := ℂ) h (fun δ => t₀ (k :: δ))))
        (q⁻¹ * (1 - fullV (𝕜 := ℂ) h (fun δ => u₁ (k :: δ))))
        (q⁻¹ * (1 - fullV (𝕜 := ℂ) h (fun δ => u₀ (k :: δ)))) :=
      ⟨by norm_num, h1.hE0, h1.hD0, h1.hM0,
       hhi2 _ (hc_ball k).1, hhi2 _ (hc_ball k).2.1, hhi2 _ (hc_ball k).2.2.1, hhi2 _ (hc_ball k).2.2.2,
       h1.hE₁, h1.hE₀, h1.hD_a, h1.hD_b, h1.hM⟩
    have hinv := hB2.inv (c := 1 / 2) (by norm_num)
      (hlo_half _ (hc_ball k).1) (hlo_half _ (hc_ball k).2.1)
      (hlo_half _ (hc_ball k).2.2.1) (hlo_half _ (hc_ball k).2.2.2)
    have hnorm_eq : ∀ z : ℂ, (q⁻¹ * (1 - z))⁻¹ = q / (1 - z) := fun z => by
      rw [← div_eq_inv_mul, inv_div]
    refine ⟨(Real.exp_pos _).le, by positivity, by positivity, by positivity,
      (h_inv_q _ (hc_ball k).1).1, (h_inv_q _ (hc_ball k).2.1).1,
      (h_inv_q _ (hc_ball k).2.2.1).1, (h_inv_q _ (hc_ball k).2.2.2).1, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [hnorm_eq, show 2 * E / (1 / 2 : ℝ) ^ 2 = 8 * E by ring] using hinv.hE₁
    · simpa only [hnorm_eq, show 2 * E / (1 / 2 : ℝ) ^ 2 = 8 * E by ring] using hinv.hE₀
    · simpa only [hnorm_eq, show 2 * D / (1 / 2 : ℝ) ^ 2 = 8 * D by ring] using hinv.hD_a
    · simpa only [hnorm_eq, show 2 * D / (1 / 2 : ℝ) ^ 2 = 8 * D by ring] using hinv.hD_b
    · simpa only [hnorm_eq, show 2 * M / (1 / 2 : ℝ) ^ 2 + 2 * 2 * (2 * D) * (2 * E) / (1 / 2 : ℝ) ^ 4 =
        8 * M + 256 * D * E by ring] using hinv.hM
  -- Products `R1` and `R2`
  have hQ_prod : ∀ (S : Finset (Fin (n + 1))),
      QuadBound 2 (16 * dR * E) (16 * dR * D) (16 * dR * M + 640 * dR ^ 2 * D * E)
        (∏ k ∈ S, q / (1 - fullV (𝕜 := ℂ) h (fun δ => t₁ (k :: δ))))
        (∏ k ∈ S, q / (1 - fullV (𝕜 := ℂ) h (fun δ => t₀ (k :: δ))))
        (∏ k ∈ S, q / (1 - fullV (𝕜 := ℂ) h (fun δ => u₁ (k :: δ))))
        (∏ k ∈ S, q / (1 - fullV (𝕜 := ℂ) h (fun δ => u₀ (k :: δ)))) := fun S => by
    have hP := QuadBound.prod S hBck1 (by positivity) (by positivity) (by positivity) (fun k _ => hQ_ck k)
    have hcard_le : S.card ≤ n + 1 := (Finset.card_le_univ S).trans (by simp)
    have hcardR : (S.card : ℝ) ≤ dR := by dsimp only [dR]; exact_mod_cast hcard_le
    have hpow2 : B_ck ^ S.card ≤ 2 := ((pow_le_pow_right₀ hBck1 hcard_le).trans hBck_pow).trans he4_le2
    have hcard_pow : (S.card : ℝ) * B_ck ^ S.card ≤ 2 * dR := by
      have : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
      nlinarith only [hcardR, hpow2, this]
    refine hP.weaken hpow2 (by nlinarith only [hcard_pow, hE0]) (by nlinarith only [hcard_pow, hD0]) ?_
    have h1 : (S.card : ℝ) * B_ck ^ S.card * (8 * M + 256 * D * E) +
        (S.card : ℝ) ^ 2 * B_ck ^ S.card * (8 * D) * (8 * E) =
        (8 * (S.card : ℝ) * B_ck ^ S.card) * M +
        (256 * (S.card : ℝ) * B_ck ^ S.card + 64 * (S.card : ℝ) ^ 2 * B_ck ^ S.card) * (D * E) := by ring
    rw [h1]
    have ha : 8 * (S.card : ℝ) * B_ck ^ S.card ≤ 16 * dR := by nlinarith only [hcardR, hpow2]
    have hb : 256 * (S.card : ℝ) * B_ck ^ S.card + 64 * (S.card : ℝ) ^ 2 * B_ck ^ S.card ≤ 640 * dR ^ 2 := by
      have hcs : (S.card : ℝ) ^ 2 ≤ dR ^ 2 := by nlinarith only [hcardR, hd2]
      have hcd : (S.card : ℝ) ≤ dR ^ 2 := by nlinarith only [hcardR, hd2]
      nlinarith only [hcs, hcd, hpow2, hd2]
    nlinarith only [ha, hb, hM0, hDE0]
  have hQ_R1 := hQ_prod (univ.filter (· < j))
  have hQ_R2 := hQ_prod univ
  -- Factor 5: `D0 / D = (D / D0)⁻¹` where `D / D0 = θ₁ * ((1 - a) / q) + θ₂ * ((a / p) * R2)`
  choose b2 _ h2R _ h21 using fun k => fullV_bK_real' hd h (fun δ => Function.update τ s true (k :: δ))
  set P2R : ℝ := ∏ k : Fin (n + 1), (1 - b2 k) / (1 - pN n)
  have hP2_nn : 0 ≤ P2R := Finset.prod_nonneg fun k _ => div_nonneg (by linarith [h21 k]) hq_pos.le
  set D0R : ℝ := (1 - pN n) + pN n * P2R
  have hD0_pos : 0 < D0R := by linarith [mul_nonneg hp_pos.le hP2_nn]
  set θ₁ : ℝ := (1 - pN n) / D0R
  set θ₂ : ℝ := (pN n * P2R) / D0R
  have hθ1_nn : 0 ≤ θ₁ := div_nonneg hq_pos.le hD0_pos.le
  have hθ2_nn : 0 ≤ θ₂ := div_nonneg (mul_nonneg hp_pos.le hP2_nn) hD0_pos.le
  have hθ12 : θ₁ + θ₂ = 1 := by unfold θ₁ θ₂ D0R; field_simp [hD0_pos.ne']
  have hQ_aR2 := hQ_ap.mul hQ_R2
  have hQ_DD0 : QuadBound 4 (34 * dR * E) (34 * dR * D) (36 * dR * M + 1400 * dR ^ 2 * D * E)
      ((θ₁ : ℂ) * ((1 - fullV (𝕜 := ℂ) (h + 1) t₁) / q) +
        (θ₂ : ℂ) * (fullV (𝕜 := ℂ) (h + 1) t₁ / p * ∏ k, q / (1 - fullV (𝕜 := ℂ) h (fun δ => t₁ (k :: δ)))))
      ((θ₁ : ℂ) * ((1 - fullV (𝕜 := ℂ) (h + 1) t₀) / q) +
        (θ₂ : ℂ) * (fullV (𝕜 := ℂ) (h + 1) t₀ / p * ∏ k, q / (1 - fullV (𝕜 := ℂ) h (fun δ => t₀ (k :: δ)))))
      ((θ₁ : ℂ) * ((1 - fullV (𝕜 := ℂ) (h + 1) u₁) / q) +
        (θ₂ : ℂ) * (fullV (𝕜 := ℂ) (h + 1) u₁ / p * ∏ k, q / (1 - fullV (𝕜 := ℂ) h (fun δ => u₁ (k :: δ)))))
      ((θ₁ : ℂ) * ((1 - fullV (𝕜 := ℂ) (h + 1) u₀) / q) +
        (θ₂ : ℂ) * (fullV (𝕜 := ℂ) (h + 1) u₀ / p * ∏ k, q / (1 - fullV (𝕜 := ℂ) h (fun δ => u₀ (k :: δ))))) := by
    have h1 := (hQ_aq.smul (θ₁ : ℂ)).add (hQ_aR2.smul (θ₂ : ℂ))
    have hnorm1 : ‖(θ₁ : ℂ)‖ = θ₁ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hθ1_nn]
    have hnorm2 : ‖(θ₂ : ℂ)‖ = θ₂ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hθ2_nn]
    rw [hnorm1, hnorm2] at h1
    refine h1.weaken (by nlinarith only [hθ1_nn, hθ2_nn, hθ12])
      (by have h1' : 2 * E ≤ 34 * dR * E := by nlinarith only [hd2, hE0]
          have h2' : 2 * (16 * dR * E) + 2 * (dR * E) = 34 * dR * E := by ring
          calc θ₁ * (2 * E) + θ₂ * (2 * (16 * dR * E) + 2 * (dR * E))
              ≤ θ₁ * (34 * dR * E) + θ₂ * (34 * dR * E) :=
                add_le_add (mul_le_mul_of_nonneg_left h1' hθ1_nn) (by rw [h2'])
            _ = 34 * dR * E := by rw [← add_mul, hθ12, one_mul])
      (by have h1' : 2 * D ≤ 34 * dR * D := by nlinarith only [hd2, hD0]
          have h2' : 2 * (16 * dR * D) + 2 * (dR * D) = 34 * dR * D := by ring
          calc θ₁ * (2 * D) + θ₂ * (2 * (16 * dR * D) + 2 * (dR * D))
              ≤ θ₁ * (34 * dR * D) + θ₂ * (34 * dR * D) :=
                add_le_add (mul_le_mul_of_nonneg_left h1' hθ1_nn) (by rw [h2'])
            _ = 34 * dR * D := by rw [← add_mul, hθ12, one_mul]) ?_
    have ha : 2 * (dR * M) + 2 * (16 * dR * M + 640 * dR ^ 2 * D * E) +
        dR * D * (16 * dR * E) + dR * E * (16 * dR * D) ≤ 36 * dR * M + 1400 * dR ^ 2 * D * E := by
      have hrew : 2 * (dR * M) + 2 * (16 * dR * M + 640 * dR ^ 2 * D * E) +
          dR * D * (16 * dR * E) + dR * E * (16 * dR * D) =
          34 * (dR * M) + 1312 * (dR ^ 2 * (D * E)) := by ring
      have hrew2 : 36 * dR * M + 1400 * dR ^ 2 * D * E =
          36 * (dR * M) + 1400 * (dR ^ 2 * (D * E)) := by ring
      rw [hrew, hrew2]
      have hdm : 0 ≤ dR * M := mul_nonneg hd0.le hM0
      have hdde : 0 ≤ dR ^ 2 * (D * E) := mul_nonneg (sq_nonneg dR) hDE0
      linarith
    have h2m : 2 * M ≤ 36 * dR * M + 1400 * dR ^ 2 * D * E := by
      have : 0 ≤ dR ^ 2 * (D * E) := mul_nonneg (sq_nonneg dR) hDE0
      nlinarith only [hd2, hM0, this]
    calc θ₁ * (2 * M) + θ₂ * (2 * (dR * M) + 2 * (16 * dR * M + 640 * dR ^ 2 * D * E) +
            dR * D * (16 * dR * E) + dR * E * (16 * dR * D))
        ≤ θ₁ * (36 * dR * M + 1400 * dR ^ 2 * D * E) + θ₂ * (36 * dR * M + 1400 * dR ^ 2 * D * E) :=
          add_le_add (mul_le_mul_of_nonneg_left h2m hθ1_nn) (mul_le_mul_of_nonneg_left ha hθ2_nn)
      _ = 36 * dR * M + 1400 * dR ^ 2 * D * E := by rw [← add_mul, hθ12, one_mul]
  have hDD0_lo : ∀ (z : ℂ) (cs : Fin (n + 1) → ℂ), InBall n r z → (∀ k, InBall n r (cs k)) →
      (1 / 2 : ℝ) ≤ ‖(θ₁ : ℂ) * ((1 - z) / q) + (θ₂ : ℂ) * (z / p * ∏ k, q / (1 - cs k))‖ := by
    intro z cs hz hcs
    have hR2_diff : ‖(∏ k : Fin (n + 1), q / (1 - cs k)) - 1‖ ≤ 5 * r := by
      have hsum : ∑ k : Fin (n + 1), ‖q / (1 - cs k) - 1‖ ≤ 4 * r := by
        calc ∑ k : Fin (n + 1), ‖q / (1 - cs k) - 1‖
            ≤ ∑ _k : Fin (n + 1), (2 * r / (dR - 1)) := Finset.sum_le_sum fun k _ => (h_inv_q (cs k) (hcs k)).2
          _ = dR * (2 * r / (dR - 1)) := by simp [dR]
          _ ≤ 4 * r := by rw [mul_div_assoc', div_le_iff₀ hd1]; nlinarith only [hd2, hr0]
      have hprod_id : ∏ k : Fin (n + 1), q / (1 - cs k) = ∏ k : Fin (n + 1), (1 + (q / (1 - cs k) - 1)) :=
        Finset.prod_congr rfl fun _ _ => by ring
      rw [hprod_id]
      have hp : ∀ (S : Finset (Fin (n + 1))) (g : Fin (n + 1) → ℂ),
          ‖(∏ k ∈ S, (1 + g k)) - 1‖ ≤ Real.exp (∑ k ∈ S, ‖g k‖) - 1 := by
        intro S g; induction S using Finset.induction_on with
        | empty => simp
        | @insert a S ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, Real.exp_add]
          rw [show (1 + g a) * (∏ k ∈ S, (1 + g k)) - 1 =
            ((∏ k ∈ S, (1 + g k)) - 1) + g a * ((∏ k ∈ S, (1 + g k)) - 1) + g a by ring]
          have h1a : 1 + ‖g a‖ ≤ Real.exp ‖g a‖ := by linarith [Real.add_one_le_exp ‖g a‖]
          have h2 : ‖((∏ k ∈ S, (1 + g k)) - 1) + g a * ((∏ k ∈ S, (1 + g k)) - 1) + g a‖ ≤
              (Real.exp (∑ k ∈ S, ‖g k‖) - 1) + ‖g a‖ * (Real.exp (∑ k ∈ S, ‖g k‖) - 1) + ‖g a‖ := by
            have hmul_le : ‖g a * ((∏ k ∈ S, (1 + g k)) - 1)‖ ≤ ‖g a‖ * (Real.exp (∑ k ∈ S, ‖g k‖) - 1) := by
              rw [norm_mul]; exact mul_le_mul_of_nonneg_left ih (norm_nonneg (g a))
            calc ‖((∏ k ∈ S, (1 + g k)) - 1) + g a * ((∏ k ∈ S, (1 + g k)) - 1) + g a‖
                ≤ ‖((∏ k ∈ S, (1 + g k)) - 1) + g a * ((∏ k ∈ S, (1 + g k)) - 1)‖ + ‖g a‖ := norm_add_le _ _
              _ ≤ (‖(∏ k ∈ S, (1 + g k)) - 1‖ + ‖g a * ((∏ k ∈ S, (1 + g k)) - 1)‖) + ‖g a‖ :=
                  add_le_add (norm_add_le _ _) le_rfl
              _ ≤ _ := add_le_add (add_le_add ih hmul_le) le_rfl
          have he : 0 ≤ Real.exp (∑ k ∈ S, ‖g k‖) - 1 :=
            sub_nonneg.mpr (Real.one_le_exp (sum_nonneg fun _ _ => norm_nonneg _))
          nlinarith only [h1a, h2, he, norm_nonneg (g a)]
      have he4 : Real.exp (4 * r) - 1 ≤ 5 * r := by
        have hbd := Real.exp_bound (x := 4 * r) (n := 2) (by rw [abs_of_nonneg (by linarith)]; linarith) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
          Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
          div_one, abs_of_nonneg (by linarith : 0 ≤ 4 * r)] at hbd
        have := (le_abs_self _).trans hbd; norm_num at this; nlinarith only [this, hr0, hr]
      exact (hp _ _).trans ((sub_le_sub_right (Real.exp_le_exp.mpr hsum) 1).trans he4)
    have haR2_diff : ‖z / p * (∏ k, q / (1 - cs k)) - 1‖ ≤ 7 * r := by
      rw [show z / p * (∏ k, q / (1 - cs k)) - 1 =
        (z / p - 1) * (∏ k, q / (1 - cs k)) + ((∏ k, q / (1 - cs k)) - 1) by ring]
      have hR2_le : ‖∏ k : Fin (n + 1), q / (1 - cs k)‖ ≤ 2 := by
        calc ‖∏ k : Fin (n + 1), q / (1 - cs k)‖
            ≤ ∏ k : Fin (n + 1), B_ck := (Finset.norm_prod_le _ _).trans
              (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => (h_inv_q (cs k) (hcs k)).1)
          _ = B_ck ^ (n + 1) := by simp
          _ ≤ 2 := hBck_pow.trans he4_le2
      have h1 : ‖(z / p - 1) * (∏ k, q / (1 - cs k))‖ ≤ r * 2 := by
        rw [norm_mul]; exact mul_le_mul (h_ap_norm z hz).2 hR2_le (norm_nonneg _) hr0
      exact (norm_add_le _ _).trans (add_le_add h1 hR2_diff) |>.trans (by linarith)
    have haq_diff : ‖(1 - z) / q - 1‖ ≤ 7 * r :=
      (h_aq_norm z hz).2.1.trans ((div_le_self hr0 (by linarith)).trans (by linarith))
    have htot_diff : ‖(θ₁ : ℂ) * ((1 - z) / q) + (θ₂ : ℂ) * (z / p * ∏ k, q / (1 - cs k)) - 1‖ ≤ 7 * r := by
      have h12C : (θ₁ : ℂ) + (θ₂ : ℂ) = 1 := by exact_mod_cast hθ12
      have hrew : (θ₁ : ℂ) * ((1 - z) / q) + (θ₂ : ℂ) * (z / p * ∏ k, q / (1 - cs k)) - 1 =
          (θ₁ : ℂ) * ((1 - z) / q - 1) + (θ₂ : ℂ) * (z / p * ∏ k, q / (1 - cs k) - 1) := by
        calc (θ₁ : ℂ) * ((1 - z) / q) + (θ₂ : ℂ) * (z / p * ∏ k, q / (1 - cs k)) - 1
            = (θ₁ : ℂ) * ((1 - z) / q) + (θ₂ : ℂ) * (z / p * ∏ k, q / (1 - cs k)) - ((θ₁ : ℂ) + (θ₂ : ℂ)) := by
              rw [h12C]
          _ = (θ₁ : ℂ) * ((1 - z) / q - 1) + (θ₂ : ℂ) * (z / p * ∏ k, q / (1 - cs k) - 1) := by ring
      rw [hrew]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hθ1_nn, abs_of_nonneg hθ2_nn]
      calc _ ≤ θ₁ * (7 * r) + θ₂ * (7 * r) :=
            add_le_add (mul_le_mul_of_nonneg_left haq_diff hθ1_nn) (mul_le_mul_of_nonneg_left haR2_diff hθ2_nn)
        _ = 7 * r := by rw [← add_mul, hθ12, one_mul]
    have hlo1 : 1 - 7 * r ≤ ‖(θ₁ : ℂ) * ((1 - z) / q) + (θ₂ : ℂ) * (z / p * ∏ k, q / (1 - cs k))‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-((θ₁ : ℂ) * ((1 - z) / q) + (θ₂ : ℂ) * (z / p * ∏ k, q / (1 - cs k)) - 1))
      rw [sub_neg_eq_add, add_sub_cancel, norm_neg, norm_one] at this; linarith
    linarith
  have hQ_D0D_raw := hQ_DD0.inv (c := 1 / 2) (by norm_num)
    (hDD0_lo _ _ ha_ball.1 (fun k => (hc_ball k).1))
    (hDD0_lo _ _ ha_ball.2.1 (fun k => (hc_ball k).2.1))
    (hDD0_lo _ _ ha_ball.2.2.1 (fun k => (hc_ball k).2.2.1))
    (hDD0_lo _ _ ha_ball.2.2.2 (fun k => (hc_ball k).2.2.2))
  have hDD0_eq : ∀ (z : ℂ) (cs : Fin (n + 1) → ℂ),
      ((θ₁ : ℂ) * ((1 - z) / q) + (θ₂ : ℂ) * (z / p * ∏ k, q / (1 - cs k)))⁻¹ =
      (q + p * ∏ k : Fin (n + 1),
          ((1 - fullV (𝕜 := ℝ) h (fun δ => bK (Function.update τ s true (k :: δ))) : ℝ) : ℂ) / q) /
        ((1 - z) + z * (∏ k : Fin (n + 1),
          ((1 - fullV (𝕜 := ℝ) h (fun δ => bK (Function.update τ s true (k :: δ))) : ℝ) : ℂ) / q) *
          ∏ k, q / (1 - cs k)) := fun z cs => by
    have hP2_eq : (P2R : ℂ) = ∏ k : Fin (n + 1),
        ((1 - fullV (𝕜 := ℝ) h (fun δ => bK (Function.update τ s true (k :: δ))) : ℝ) : ℂ) / q := by
      unfold P2R; dsimp only [q]; push_cast; simp only [h2R]
    rw [← hP2_eq]
    have hD0_eq : (D0R : ℂ) = q + p * (P2R : ℂ) := by unfold D0R; dsimp only [p, q]; push_cast; ring
    have hD0_ne : (D0R : ℂ) ≠ 0 := by exact_mod_cast hD0_pos.ne'
    have hp_ne : p ≠ 0 := by dsimp only [p]; exact_mod_cast hp_pos.ne'
    have hq_ne : q ≠ 0 := by dsimp only [q]; exact_mod_cast hq_pos.ne'
    have hθ_eq : (θ₁ : ℂ) * ((1 - z) / q) + (θ₂ : ℂ) * (z / p * ∏ k, q / (1 - cs k)) =
        ((1 - z) + z * (P2R : ℂ) * ∏ k, q / (1 - cs k)) / (D0R : ℂ) := by
      have ht1 : (θ₁ : ℂ) = q / (D0R : ℂ) := by unfold θ₁; dsimp only [q]; push_cast; rfl
      have ht2 : (θ₂ : ℂ) = p * (P2R : ℂ) / (D0R : ℂ) := by unfold θ₂; dsimp only [p]; push_cast; rfl
      rw [ht1, ht2]; field_simp [hD0_ne, hp_ne, hq_ne]
    rw [hθ_eq, inv_div, ← hD0_eq]
  -- Combine all 5 factors: `hQ_ap * hQ_aq * (hQ_ck j) * hQ_R1 * hQ_D0D`
  have hQ_cj := (hQ_ck j).weaken hBck_le2 le_rfl le_rfl le_rfl
  have hQ_12 := hQ_ap.mul hQ_aq
  have hQ_123 := hQ_12.mul hQ_cj
  have hQ_1234 := hQ_123.mul hQ_R1
  have hQ_all := hQ_1234.mul hQ_D0D_raw
  have hphi_eq : ∀ t : Pos n → ℂ,
      (fullV (𝕜 := ℂ) (h + 1) t / p) * ((1 - fullV (𝕜 := ℂ) (h + 1) t) / q) *
      (q / (1 - fullV (𝕜 := ℂ) h (fun δ => t (j :: δ)))) *
      (∏ k ∈ univ.filter (· < j), q / (1 - fullV (𝕜 := ℂ) h (fun δ => t (k :: δ)))) *
      ((θ₁ : ℂ) * ((1 - fullV (𝕜 := ℂ) (h + 1) t) / q) +
        (θ₂ : ℂ) * (fullV (𝕜 := ℂ) (h + 1) t / p *
          ∏ k, q / (1 - fullV (𝕜 := ℂ) h (fun δ => t (k :: δ)))))⁻¹ = k2Phi' h t τ j s := fun t => by
    rw [hDD0_eq]; rfl
  rw [hphi_eq t₁, hphi_eq t₀, hphi_eq u₁, hphi_eq u₀] at hQ_all
  refine hQ_all.weaken (by norm_num) ?_ ?_ ?_
  · ring_nf; nlinarith only [hd2, hE0]
  · ring_nf; nlinarith only [hd2, hD0]
  · have hde2 : 0 ≤ dR ^ 2 * (D * E) := mul_nonneg (sq_nonneg dR) hDE0
    have hde1 : 0 ≤ dR * (D * E) := mul_nonneg hd0.le hDE0
    have hd_le : dR ≤ dR ^ 2 := by nlinarith only [hd2]
    have h1_le : 1 ≤ dR ^ 2 := by nlinarith only [hd2]
    ring_nf
    nlinarith only [hd2, hM0, hDE0, hde2, hde1, hd_le, h1_le]

/-- **Polydisc `QuadBound` for `blkA`**:
if all internal levels of `t₁, t₀, u₁, u₀` lie in `InBall n r` (`r ≤ 1 / 100`) and satisfy uniform
`QuadBound 1 E D M`, then `blkA h ... τ s` satisfies `QuadBound` with `|blkA_neut h τ s|` factored out! -/
theorem blkA_mixed_diff_ball (hd : 2 ≤ n + 1) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 100) :
    ∀ (h : ℕ) (t₁ t₀ u₁ u₀ : Pos n → ℂ) (τ : Pos n → Bool) (s : Pos n), s.length = h →
      ∀ {E D M : ℝ}, 0 ≤ E → 0 ≤ D → 0 ≤ M →
      (∀ (k : ℕ) (p : Pos n), p.length + k = h →
        InBall n r (fullV (𝕜 := ℂ) k (fun δ => t₁ (p ++ δ))) ∧
        InBall n r (fullV (𝕜 := ℂ) k (fun δ => t₀ (p ++ δ))) ∧
        InBall n r (fullV (𝕜 := ℂ) k (fun δ => u₁ (p ++ δ))) ∧
        InBall n r (fullV (𝕜 := ℂ) k (fun δ => u₀ (p ++ δ))) ∧
        QuadBound 1 E D M
          (fullV (𝕜 := ℂ) k (fun δ => t₁ (p ++ δ))) (fullV (𝕜 := ℂ) k (fun δ => t₀ (p ++ δ)))
          (fullV (𝕜 := ℂ) k (fun δ => u₁ (p ++ δ))) (fullV (𝕜 := ℂ) k (fun δ => u₀ (p ++ δ)))) →
      let dR : ℝ := ((n + 1 : ℕ) : ℝ)
      let N : ℝ := |blkA (𝕜 := ℝ) h (fun _ => pN n) τ s|
      QuadBound (N * 32 ^ h)
        (N * (h : ℝ) * 32 ^ h * (20000 * dR * E))
        (N * (h : ℝ) * 32 ^ h * (20000 * dR * D))
        (N * ((h : ℝ) * 32 ^ h * (40000 * dR * M + 20000000 * dR ^ 2 * D * E) +
          (h : ℝ) ^ 2 * 32 ^ h * (20000 * dR * D) * (20000 * dR * E)))
        (blkA (𝕜 := ℂ) h t₁ τ s) (blkA (𝕜 := ℂ) h t₀ τ s)
        (blkA (𝕜 := ℂ) h u₁ τ s) (blkA (𝕜 := ℂ) h u₀ τ s) := by
  intro h
  induction h with
  | zero =>
    intro t₁ t₀ u₁ u₀ τ s hs E D M hE0 hD0 hM0 _
    cases s with
    | nil =>
      dsimp only
      simp only [blkA, ↓reduceIte, abs_one, pow_zero, mul_one, Nat.cast_zero, zero_mul, mul_zero,
        zero_pow (by norm_num : 2 ≠ 0), add_zero]
      simpa only [norm_one] using QuadBound.const (1 : ℂ)
    | cons _ _ => simp at hs
  | succ h ih =>
    intro t₁ t₀ u₁ u₀ τ s hs E D M hE0 hD0 hM0 hall
    cases s with
    | nil => simp at hs
    | cons j s' =>
      dsimp only
      have hs' : s'.length = h := by simpa using hs
      have htop := hall (h + 1) [] (by simp)
      simp only [List.nil_append] at htop
      have hch : ∀ k : Fin (n + 1),
          InBall n r (fullV (𝕜 := ℂ) h (fun δ => t₁ (k :: δ))) ∧
          InBall n r (fullV (𝕜 := ℂ) h (fun δ => t₀ (k :: δ))) ∧
          InBall n r (fullV (𝕜 := ℂ) h (fun δ => u₁ (k :: δ))) ∧
          InBall n r (fullV (𝕜 := ℂ) h (fun δ => u₀ (k :: δ))) ∧
          QuadBound 1 E D M
            (fullV (𝕜 := ℂ) h (fun δ => t₁ (k :: δ))) (fullV (𝕜 := ℂ) h (fun δ => t₀ (k :: δ)))
            (fullV (𝕜 := ℂ) h (fun δ => u₁ (k :: δ))) (fullV (𝕜 := ℂ) h (fun δ => u₀ (k :: δ))) :=
        fun k => by simpa [List.singleton_append] using hall h [k] (by simp; omega)
      have hphi := k2Phi'_quad hd hr0 hr h τ j (j :: s') t₁ t₀ u₁ u₀ hE0 hD0 hM0
        ⟨htop.1, htop.2.1, htop.2.2.1, htop.2.2.2.1⟩
        (fun k => ⟨(hch k).1, (hch k).2.1, (hch k).2.2.1, (hch k).2.2.2.1⟩)
        htop.2.2.2.2 (fun k => (hch k).2.2.2.2)
      have hk2_1 := k2F_eq_neut_mul_k2Phi' hd hr0 hr h t₁ τ j (j :: s') (fun k => (hch k).1)
      have hk2_0 := k2F_eq_neut_mul_k2Phi' hd hr0 hr h t₀ τ j (j :: s') (fun k => (hch k).2.1)
      have hk2_u1 := k2F_eq_neut_mul_k2Phi' hd hr0 hr h u₁ τ j (j :: s') (fun k => (hch k).2.2.1)
      have hk2_u0 := k2F_eq_neut_mul_k2Phi' hd hr0 hr h u₀ τ j (j :: s') (fun k => (hch k).2.2.2.1)
      have hsub := ih (fun δ => t₁ (j :: δ)) (fun δ => t₀ (j :: δ))
        (fun δ => u₁ (j :: δ)) (fun δ => u₀ (j :: δ)) (fun δ => τ (j :: δ)) s' hs' hE0 hD0 hM0
        (fun k p hkp => by simpa [List.cons_append] using hall k (j :: p) (by simp; omega))
      dsimp only at hsub
      set c₀ : ℝ := |k2F (𝕜 := ℝ) h (fun _ => pN n) τ j (j :: s')|
      set N' : ℝ := |blkA (𝕜 := ℝ) h (fun _ => pN n) (fun δ => τ (j :: δ)) s'|
      have hc₀_nn : 0 ≤ c₀ := abs_nonneg _
      have hN'_nn : 0 ≤ N' := abs_nonneg _
      have hN_eq : |blkA (𝕜 := ℝ) (h + 1) (fun _ => pN n) τ (j :: s')| = c₀ * N' := by
        simp only [blkA, abs_mul, c₀, N']
      have hk2_q := hphi.smul ((k2F (𝕜 := ℝ) h (fun _ => pN n) τ j (j :: s') : ℝ) : ℂ)
      rw [← hk2_1, ← hk2_0, ← hk2_u1, ← hk2_u0, Complex.norm_real, Real.norm_eq_abs] at hk2_q
      have hmul := hk2_q.mul hsub
      simp only [blkA, abs_mul]
      set dR : ℝ := ((n + 1 : ℕ) : ℝ)
      have hd0 : 0 ≤ dR := Nat.cast_nonneg _
      set A : ℝ := 20000 * dR * E
      set B : ℝ := 20000 * dR * D
      set C : ℝ := 40000 * dR * M + 20000000 * dR ^ 2 * D * E
      have hA0 : 0 ≤ A := by unfold A; positivity
      have hB0 : 0 ≤ B := by unfold B; positivity
      have hC0 : 0 ≤ C := by unfold C; positivity
      have hh0 : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
      have h32 : (0 : ℝ) ≤ (32 : ℝ) ^ h := by positivity
      refine hmul.weaken ?_ ?_ ?_ ?_
      · rw [pow_succ' (32 : ℝ) h]; exact le_of_eq (by dsimp only [c₀, N']; ring)
      · rw [pow_succ' (32 : ℝ) h, Nat.cast_add, Nat.cast_one]
        change (c₀ * 32) * (N' * (h : ℝ) * 32 ^ h * A) + (N' * 32 ^ h) * (c₀ * A) ≤
          c₀ * N' * ((h : ℝ) + 1) * (32 * 32 ^ h) * A
        have h1 : (c₀ * 32) * (N' * (h : ℝ) * 32 ^ h * A) + (N' * 32 ^ h) * (c₀ * A) =
            (32 * (h : ℝ) + 1) * (c₀ * N' * 32 ^ h * A) := by ring
        have h2 : c₀ * N' * ((h : ℝ) + 1) * (32 * 32 ^ h) * A =
            (32 * (h : ℝ) + 32) * (c₀ * N' * 32 ^ h * A) := by ring
        rw [h1, h2]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      · rw [pow_succ' (32 : ℝ) h, Nat.cast_add, Nat.cast_one]
        change (c₀ * 32) * (N' * (h : ℝ) * 32 ^ h * B) + (N' * 32 ^ h) * (c₀ * B) ≤
          c₀ * N' * ((h : ℝ) + 1) * (32 * 32 ^ h) * B
        have h1 : (c₀ * 32) * (N' * (h : ℝ) * 32 ^ h * B) + (N' * 32 ^ h) * (c₀ * B) =
            (32 * (h : ℝ) + 1) * (c₀ * N' * 32 ^ h * B) := by ring
        have h2 : c₀ * N' * ((h : ℝ) + 1) * (32 * 32 ^ h) * B =
            (32 * (h : ℝ) + 32) * (c₀ * N' * 32 ^ h * B) := by ring
        rw [h1, h2]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      · rw [pow_succ' (32 : ℝ) h, Nat.cast_add, Nat.cast_one]
        change (N' * 32 ^ h) * (c₀ * C) +
            (c₀ * 32) * (N' * ((h : ℝ) * 32 ^ h * C + (h : ℝ) ^ 2 * 32 ^ h * B * A)) +
            (c₀ * B) * (N' * (h : ℝ) * 32 ^ h * A) + (c₀ * A) * (N' * (h : ℝ) * 32 ^ h * B) ≤
          c₀ * N' * (((h : ℝ) + 1) * (32 * 32 ^ h) * C + ((h : ℝ) + 1) ^ 2 * (32 * 32 ^ h) * B * A)
        have hL : (N' * 32 ^ h) * (c₀ * C) +
            (c₀ * 32) * (N' * ((h : ℝ) * 32 ^ h * C + (h : ℝ) ^ 2 * 32 ^ h * B * A)) +
            (c₀ * B) * (N' * (h : ℝ) * 32 ^ h * A) + (c₀ * A) * (N' * (h : ℝ) * 32 ^ h * B) =
            c₀ * N' * 32 ^ h * ((32 * (h : ℝ) + 1) * C + (32 * (h : ℝ) ^ 2 + 2 * (h : ℝ)) * (B * A)) := by ring
        have hR : c₀ * N' * (((h : ℝ) + 1) * (32 * 32 ^ h) * C + ((h : ℝ) + 1) ^ 2 * (32 * 32 ^ h) * B * A) =
            c₀ * N' * 32 ^ h * ((32 * (h : ℝ) + 32) * C + (32 * (h : ℝ) ^ 2 + 64 * (h : ℝ) + 32) * (B * A)) := by ring
        rw [hL, hR]
        have hBA0 : 0 ≤ B * A := mul_nonneg hB0 hA0
        have hcN : 0 ≤ c₀ * N' * 32 ^ h := by positivity
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hcN
        · nlinarith only [hC0]
        · nlinarith only [hh0, hBA0]

end BlkAMixed

/-! ## 3. Single-block `nablaQ` bounds for `z4bA`/`bA` and `z4bC`/`bC` on `dom L₀` -/

section BlockNablaQ

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)
local notation "s₀" => (D0.small hd ε)
local notation "Lblk" => (D0.len d (D0.small hd ε))
local notation "bblk" => (ConcreteCA1.L.bblkT d (D0.small hd ε))
local notation "Blast" => (4 * (Lblk + bblk + 2))
local notation "dec" => (D8.decay L₀)

/-- Explicit `(d, ε)` constant for single-block first leaf-flip of `z4bA` / `bA`. -/
def CflipA : ℝ :=
  640 * (Lblk : ℝ) * (d : ℝ) ^ (Lblk + Blast) * s₀

/-- Explicit `(d, ε)` constant for single-block mixed second difference of `z4bA - bA`. -/
def CmixA : ℝ :=
  (32 : ℝ) ^ Lblk * ((Lblk : ℝ) + (Lblk : ℝ) ^ 2) *
    (40000 * (d : ℝ) * CmixF hd ε +
      420000000 * (d : ℝ) ^ 2 * ((10 * s₀ / (d : ℝ)) * (d : ℝ) ^ Blast) * (9 * s₀ / (d : ℝ))) *
    (d : ℝ) ^ (2 * Lblk)

/-- Explicit `(d, ε)` constant for single-block first leaf-flip of `z4bC` / `bC`. -/
def CflipBC : ℝ :=
  2 * poisMax hd ε *
    ((10 * s₀ / (d : ℝ)) * (d : ℝ) ^ Blast +
      (d : ℝ) ^ Lblk * (2 * CflipA hd ε + (10 * s₀ / (d : ℝ)) * (d : ℝ) ^ (Lblk + Blast)))

/-- Explicit `(d, ε)` constant for single-block mixed second difference of `z4bC - bC`. -/
def CmixBC : ℝ :=
  2 * poisMax hd ε *
    (CmixF hd ε +
      (d : ℝ) ^ Lblk * (2 * CmixA hd ε + CmixF hd ε * (d : ℝ) ^ Lblk +
        2 * CflipA hd ε * (9 * s₀ / (d : ℝ)) * (d : ℝ) ^ Lblk +
        2 * (1728 * s₀) * ((10 * s₀ / (d : ℝ)) * (d : ℝ) ^ (Lblk + Blast)))) *
    (d : ℝ) ^ Lblk

include h in
lemma CflipA_nonneg : 0 ≤ CflipA hd ε := by
  unfold CflipA; have := D0.small_pos hd h; positivity

include h in
lemma CmixA_nonneg : 0 ≤ CmixA hd ε := by
  unfold CmixA; have := D0.small_pos hd h; have := CmixF_nonneg hd ε h; positivity

include h in
lemma CflipBC_nonneg : 0 ≤ CflipBC hd ε := by
  unfold CflipBC
  have := poisMax_nonneg hd ε; have := D0.small_pos hd h; have := CflipA_nonneg hd ε h; positivity

include h in
lemma CmixBC_nonneg : 0 ≤ CmixBC hd ε := by
  unfold CmixBC
  have := poisMax_nonneg hd ε; have := D0.small_pos hd h
  have := CmixF_nonneg hd ε h; have := CmixA_nonneg hd ε h; have := CflipA_nonneg hd ε h
  positivity

/-- Helper: `unionLenFrom v [γ, y] ≤ (γ.length - v.length) + (y.length - v.length)` whenever
`v <+: γ` and `v <+: y`. -/
lemma unionLenFrom_le_sub_add_sub {n : ℕ} {v γ y : Pos n} :
    unionLenFrom v [γ, y] ≤ (γ.length - v.length) + (y.length - v.length) := by
  unfold unionLenFrom unionLen
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Finset.union_empty]
  exact (Finset.card_union_le _ _).trans (by rw [routeE_card, routeE_card, List.length_drop, List.length_drop])

/-- Helper: `unionLenFrom v [v ++ p, y] ≤ (y.length - v.length) + p.length` for `v <+: y`. -/
lemma unionLenFrom_step_le_add {n : ℕ} {v p y : Pos n} :
    unionLenFrom v [v ++ p, y] ≤ (y.length - v.length) + p.length := by
  rw [unionLenFrom_pair_drop]
  unfold unionLen
  simp only [List.foldr_cons, List.foldr_nil, Finset.union_empty]
  calc (routeE p ∪ routeE (y.drop v.length)).card
      ≤ (routeE p).card + (routeE (y.drop v.length)).card := Finset.card_union_le _ _
    _ = p.length + (y.length - v.length) := by rw [routeE_card, routeE_card, List.length_drop]
    _ = (y.length - v.length) + p.length := add_comm _ _

/-- **Single-block `nablaQ` bounds for `z4bA` and `bA`** on ALL of `dom L₀`:
1. If `¬ (v <+: γ)`, then `z4bA st₁ v s = z4bA st₀ v s` and `bA st₁ v s = bA st₀ v s`.
2. If `v <+: γ`, first leaf-flip of BOTH `z4bA` and `bA` is bounded by
   `CflipA * dpow ((1 - lam/2) * (Lblk + (γ.length - v.length)))`.
3. If `v <+: γ` and `∀ y ∈ S, ¬ y <+: γ`, the mixed second difference `(z4bA st₁ - z4bA st₀) - (bA st₁ - bA st₀)`
   is bounded by `CmixA * ∑_{y ∈ S, v <+: y} dpow ((1 - lam) * (Lblk + unionLenFrom v [γ, y]))`. -/
theorem nablaQ_z4bA_le_of_rate {lam : ℝ} (hlam0 : 0 < lam) (hlam_le : lam ≤ dec)
    (h150 : 150 * s₀ ≤ lam * Real.log d)
    (T0 : PTree (d - 1)) (hbal : Balanced 4 T0)
    (W θ : Pos (d - 1) → ℝ) (st : Pos (d - 1) → Bool)
    (ov : Option (Pos (d - 1) × ℝ)) (σu : Bool) (σ : Pos (d - 1) → Bool)
    (hs : ∀ v, isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) v = true →
      P8.energy dec (stopSet Lblk bblk T0 W θ) v ≤ 2)
    (hov : OvOK Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) ov)
    {w : ℂ} (hw : w ∈ dom L₀)
    {γ : Pos (d - 1)} (hγ : γ ∈ leaves (shortAt bblk T0 (stoppedFn Lblk bblk T0 W θ)))
    (v s : Pos (d - 1)) (hv : isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) v = true)
    (hact : P8.Active ov v) (hsLen : s.length = Lblk) :
    let f := stoppedFn Lblk bblk T0 W θ
    let S := stopSet Lblk bblk T0 W θ
    let st₁ := Function.update st γ true
    let st₀ := Function.update st γ false
    (¬ (v <+: γ) →
      z4bA Lblk bblk T0 f st₁ ov σu σ w v s = z4bA Lblk bblk T0 f st₀ ov σu σ w v s ∧
      bA Lblk (promAt T0 st₁) ov σu σ v s = bA Lblk (promAt T0 st₀) ov σu σ v s) ∧
    (v <+: γ →
      ‖z4bA Lblk bblk T0 f st₁ ov σu σ w v s - z4bA Lblk bblk T0 f st₀ ov σu σ w v s‖ ≤
        CflipA hd ε * dpow (d - 1) ((1 - lam / 2) * ((Lblk + (γ.length - v.length) : ℕ) : ℝ)) ∧
      ‖(bA Lblk (promAt T0 st₁) ov σu σ v s : ℂ) - (bA Lblk (promAt T0 st₀) ov σu σ v s : ℂ)‖ ≤
        CflipA hd ε * dpow (d - 1) ((1 - lam / 2) * ((Lblk + (γ.length - v.length) : ℕ) : ℝ)) ∧
      ((∀ y ∈ S, ¬ y <+: γ) →
        ‖(z4bA Lblk bblk T0 f st₁ ov σu σ w v s - z4bA Lblk bblk T0 f st₀ ov σu σ w v s) -
          ((bA Lblk (promAt T0 st₁) ov σu σ v s : ℂ) - (bA Lblk (promAt T0 st₀) ov σu σ v s : ℂ))‖ ≤
        CmixA hd ε * ∑ y ∈ S.filter (v <+: ·),
          dpow (d - 1) ((1 - lam) * ((Lblk + unionLenFrom v [γ, y] : ℕ) : ℝ)))) := by
  classical
  dsimp only
  set f := stoppedFn Lblk bblk T0 W θ
  set S := stopSet Lblk bblk T0 W θ
  set st₁ := Function.update st γ true
  set st₀ := Function.update st γ false
  have hd' : 2 ≤ d - 1 + 1 := by omega
  have hcast : d - 1 + 1 = d := by omega
  have hcastR : ((d - 1 + 1 : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast hcast
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hL1 : 1 ≤ Lblk := le_trans (by decide : 1 ≤ 8) (le_max_left 8 _)
  have hb2 : 2 ≤ bblk := (ConcreteCA1.L.blocks_pos d s₀).2
  have hs0 : 0 < s₀ := D0.small_pos hd h
  have h5s : 5 * s₀ ≤ 1 / 100 := five_small_le hd ε
  have hlam1 : lam ≤ 1 := hlam_le.trans (by
    have hb := beta_le_tiny_log hd ε h
    have hlog := ConcreteCA1.L.log_pos_of_two_le hd
    unfold D8.decay; change D0.beta hd ε / (4 * Real.log d) ≤ 1
    rw [div_le_one (by positivity)]; linarith)
  have hball1 := z4f_ball_and_linear_le_of_rate hd Q ε h hlam0 hlam_le h150 T0 W θ st₁ σ ov hs hov hw v hv hact
  have hball0 := z4f_ball_and_linear_le_of_rate hd Q ε h hlam0 hlam_le h150 T0 W θ st₀ σ ov hs hov hw v hv hact
  have hflip := z4f_flip_diff_le_of_rate hd Q ε h hlam0 hlam_le h150 T0 hbal W θ st σ ov hs hov hw hγ v hv hact
  have h4le5 : ∀ z : ℂ, InBall (d - 1) (4 * s₀) z → InBall (d - 1) (5 * s₀) z := fun z hz => by
    unfold InBall at hz ⊢; exact hz.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have hball_norm_le1 : ∀ z : ℂ, InBall (d - 1) (5 * s₀) z → ‖z‖ ≤ 1 := fun z hz => by
    unfold InBall at hz; rw [hcastR] at hz
    have hp : ‖((pN (d - 1) : ℝ) : ℂ)‖ = 1 / (d : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by unfold pN; positivity)]; unfold pN; rw [hcastR]
    have htri := norm_add_le ((pN (d - 1) : ℝ) : ℂ) (z - ((pN (d - 1) : ℝ) : ℂ))
    rw [add_sub_cancel, hp] at htri
    have h1 : (1 + 5 * s₀) / (d : ℝ) ≤ 1 := by rw [div_le_one hd0]; linarith
    linarith [show 1 / (d : ℝ) + 5 * s₀ / (d : ℝ) = (1 + 5 * s₀) / (d : ℝ) by ring]
  have hreal_bA : ∀ st' : Pos (d - 1) → Bool,
      (blkA (𝕜 := ℝ) Lblk (fun δ => tf (promAt T0 st') σ ov (v ++ δ)) (fun δ => σ (v ++ δ)) s : ℂ) =
      blkA (𝕜 := ℂ) Lblk (fun δ => (tf (promAt T0 st') σ ov (v ++ δ) : ℂ)) (fun δ => σ (v ++ δ)) s :=
    fun st' => ((SC.Proj.k1_ofReal (n := d - 1) Lblk _).2.1 _ _).symm
  have hblkA_congr : ∀ {𝕜 : Type} [RCLike 𝕜] (h' : ℕ) (t₁ t₂ : Pos (d - 1) → 𝕜) (τ : Pos (d - 1) → Bool)
      (s' : Pos (d - 1)), s'.length = h' → (∀ δ : Pos (d - 1), δ.length = h' → t₁ δ = t₂ δ) →
      blkA (𝕜 := 𝕜) h' t₁ τ s' = blkA (𝕜 := 𝕜) h' t₂ τ s' := by
    intro 𝕜 _ h'; induction h' with
    | zero => intro _ _ _ s' hs' _; cases s' <;> simp [blkA] at hs' ⊢
    | succ h' ih =>
      intro t₁ t₂ τ s' hs' heq
      cases s' with
      | nil => simp at hs'
      | cons j s'' =>
        simp only [blkA]
        congr 1
        · unfold k2F hK
          have hfv1 : fullV (𝕜 := 𝕜) (h' + 1) t₁ = fullV (𝕜 := 𝕜) (h' + 1) t₂ :=
            fullV_congr_len (h' + 1) t₁ t₂ heq
          have hfv_k : ∀ k : Fin (d - 1 + 1),
              fullV (𝕜 := 𝕜) h' (fun δ => t₁ (k :: δ)) = fullV (𝕜 := 𝕜) h' (fun δ => t₂ (k :: δ)) :=
            fun k => fullV_congr_len h' _ _ fun δ hδ => heq (k :: δ) (by simp [hδ])
          simp only [hfv1, hfv_k]
        · exact ih _ _ _ s'' (by simpa using hs') fun δ hδ => heq (j :: δ) (by simp [hδ])
  constructor
  · intro hnp
    unfold z4bA bA
    by_cases hpar : parS σu σ v = true
    · simp [hpar]
    · simp only [hpar, Bool.false_eq_true, ↓reduceIte]
      have hloc : ∀ δ : Pos (d - 1), δ.length = Lblk →
          tf (promAt T0 st₁) σ ov (v ++ δ) = tf (promAt T0 st₀) σ ov (v ++ δ) ∧
          z4f Lblk bblk T0 f st₁ ov σ w (v ++ δ) = z4f Lblk bblk T0 f st₀ ov σ w (v ++ δ) := fun δ hδ =>
        tf_and_z4f_eq_of_not_prefix hL1 hb2 T0 W θ st σ ov w γ v δ hv hδ.le
          (fun hpre => hnp ((List.prefix_append v δ).trans hpre))
      exact ⟨hblkA_congr (𝕜 := ℂ) Lblk _ _ _ s hsLen fun δ hδ => (hloc δ hδ).2,
        hblkA_congr (𝕜 := ℝ) Lblk _ _ _ s hsLen fun δ hδ => (hloc δ hδ).1⟩
  · intro hvγ
    unfold z4bA bA
    by_cases hpar : parS σu σ v = true
    · simp only [hpar, ↓reduceIte, Complex.ofReal_zero, sub_self, norm_zero]
      exact ⟨mul_nonneg (CflipA_nonneg hd ε h) (SC.Proj.dpow_nonneg _ _),
        mul_nonneg (CflipA_nonneg hd ε h) (SC.Proj.dpow_nonneg _ _),
        fun _ => mul_nonneg (CmixA_nonneg hd ε h) (sum_nonneg fun _ _ => SC.Proj.dpow_nonneg _ _)⟩
    · simp only [hpar, Bool.false_eq_true, ↓reduceIte, hreal_bA]
      set t₁ : Pos (d - 1) → ℂ := fun δ => z4f Lblk bblk T0 f st₁ ov σ w (v ++ δ)
      set t₀ : Pos (d - 1) → ℂ := fun δ => z4f Lblk bblk T0 f st₀ ov σ w (v ++ δ)
      set u₁ : Pos (d - 1) → ℂ := fun δ => (tf (promAt T0 st₁) σ ov (v ++ δ) : ℂ)
      set u₀ : Pos (d - 1) → ℂ := fun δ => (tf (promAt T0 st₀) σ ov (v ++ δ) : ℂ)
      set τ : Pos (d - 1) → Bool := fun δ => σ (v ++ δ)
      have hneut := blkA_neutral_le_dpow hd ε h τ s hsLen
      have hrate := blkA_rate_le_of_rate hd ε h (lam := lam) (by linarith only [h150, hs0]) Lblk
      have hblk_le : Real.exp (12 * (5 * s₀) * (Lblk : ℝ)) *
          |blkA (𝕜 := ℝ) Lblk (fun _ => pN (d - 1)) τ s| ≤
          dpow (d - 1) ((1 - lam / 2) * (Lblk : ℝ)) :=
        (mul_le_mul_of_nonneg_left hneut (Real.exp_pos _).le).trans hrate
      have hneut_lam : |blkA (𝕜 := ℝ) Lblk (fun _ => pN (d - 1)) τ s| ≤
          dpow (d - 1) ((1 - lam) * (Lblk : ℝ)) := by
        have h1 : |blkA (𝕜 := ℝ) Lblk (fun _ => pN (d - 1)) τ s| ≤
            Real.exp (12 * (5 * s₀) * (Lblk : ℝ)) * |blkA (𝕜 := ℝ) Lblk (fun _ => pN (d - 1)) τ s| :=
          le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (by positivity))
        exact (h1.trans hblk_le).trans (dpow_mono_le hd' (by nlinarith only [hlam0, Nat.cast_nonneg (α := ℝ) Lblk]))
      -- Uniform first-flip difference across all internal levels `(k, p)` of block `v`:
      set Dblk : ℝ := ((10 * s₀ / (d : ℝ)) * (d : ℝ) ^ Blast) * (d : ℝ) ^ Lblk *
        dpow (d - 1) ((1 - lam / 2) * ((γ.length - v.length : ℕ) : ℝ))
      have hDblk_nn : 0 ≤ Dblk := by unfold Dblk; exact mul_nonneg (by positivity) (SC.Proj.dpow_nonneg _ _)
      have hflip_blk : ∀ (k : ℕ) (p : Pos (d - 1)), p.length + k = Lblk →
          ‖fullV (𝕜 := ℂ) k (fun δ => t₁ (p ++ δ)) - fullV (𝕜 := ℂ) k (fun δ => t₀ (p ++ δ))‖ ≤ Dblk ∧
          ‖fullV (𝕜 := ℂ) k (fun δ => u₁ (p ++ δ)) - fullV (𝕜 := ℂ) k (fun δ => u₀ (p ++ δ))‖ ≤ Dblk := by
        intro k p hkp
        by_cases hvp : v ++ p <+: γ
        · have hf := (hflip.2 k p hkp).2 hvp
          have ha : ∀ δ : Pos (d - 1), v ++ p ++ δ = v ++ (p ++ δ) := fun _ => List.append_assoc _ _ _
          simp_rw [ha] at hf
          have hshift : dpow (d - 1) ((1 - lam / 2) * ((γ.length - (v ++ p).length : ℕ) : ℝ)) ≤
              (d : ℝ) ^ Lblk * dpow (d - 1) ((1 - lam / 2) * ((γ.length - v.length : ℕ) : ℝ)) := by
            have hle : γ.length - v.length ≤ (γ.length - (v ++ p).length) + Lblk := by
              rw [List.length_append]; omega
            unfold dpow; rw [hcastR, ← Real.rpow_natCast (d : ℝ) Lblk, ← Real.rpow_add hd0]
            apply Real.rpow_le_rpow_of_exponent_le (by linarith)
            have hleR : ((γ.length - v.length : ℕ) : ℝ) ≤ ((γ.length - (v ++ p).length : ℕ) : ℝ) + (Lblk : ℝ) := by
              exact_mod_cast hle
            nlinarith only [hleR, hlam0, hlam1]
          have hC0 : 0 ≤ (10 * s₀ / (d : ℝ)) * (d : ℝ) ^ Blast := by positivity
          exact ⟨hf.2.trans (by
              calc _ ≤ ((10 * s₀ / (d : ℝ)) * (d : ℝ) ^ Blast) *
                    ((d : ℝ) ^ Lblk * dpow (d - 1) ((1 - lam / 2) * ((γ.length - v.length : ℕ) : ℝ))) :=
                    mul_le_mul_of_nonneg_left hshift hC0
                _ = Dblk := by unfold Dblk; ring),
            hf.1.trans (by
              calc _ ≤ ((10 * s₀ / (d : ℝ)) * (d : ℝ) ^ Blast) *
                    ((d : ℝ) ^ Lblk * dpow (d - 1) ((1 - lam / 2) * ((γ.length - v.length : ℕ) : ℝ))) :=
                    mul_le_mul_of_nonneg_left hshift hC0
                _ = Dblk := by unfold Dblk; ring)⟩
        · have hf := (hflip.2 k p hkp).1 hvp
          have ha : ∀ δ : Pos (d - 1), v ++ p ++ δ = v ++ (p ++ δ) := fun _ => List.append_assoc _ _ _
          simp_rw [ha] at hf
          rw [hf.1, hf.2, sub_self, sub_self, norm_zero]
          exact ⟨hDblk_nn, hDblk_nn⟩
      -- Helper: ball membership on every level `(k, p)` of `v`
      have hballs_lvl : ∀ (k : ℕ) (p : Pos (d - 1)), p.length + k = Lblk →
          InBall (d - 1) (5 * s₀) (fullV (𝕜 := ℂ) k (fun δ => t₁ (p ++ δ))) ∧
          InBall (d - 1) (5 * s₀) (fullV (𝕜 := ℂ) k (fun δ => t₀ (p ++ δ))) ∧
          InBall (d - 1) (5 * s₀) (fullV (𝕜 := ℂ) k (fun δ => u₁ (p ++ δ))) ∧
          InBall (d - 1) (5 * s₀) (fullV (𝕜 := ℂ) k (fun δ => u₀ (p ++ δ))) := fun k p hkp => by
        have ha : ∀ δ : Pos (d - 1), v ++ p ++ δ = v ++ (p ++ δ) := fun _ => List.append_assoc _ _ _
        have h1 := hball1.2.2 k p hkp
        have h0 := hball0.2.2 k p hkp
        simp_rw [ha] at h1 h0
        exact ⟨h1.1, h0.1, h4le5 _ h1.2.1, h4le5 _ h0.2.1⟩
      -- First leaf-flip bounds via `blkA_ball_bounds`:
      have hflip_A : ∀ (a₁ a₀ : Pos (d - 1) → ℂ),
          (∀ k p, p.length + k = Lblk → InBall (d - 1) (5 * s₀) (fullV (𝕜 := ℂ) k (fun δ => a₁ (p ++ δ))) ∧
            InBall (d - 1) (5 * s₀) (fullV (𝕜 := ℂ) k (fun δ => a₀ (p ++ δ))) ∧
            ‖fullV (𝕜 := ℂ) k (fun δ => a₁ (p ++ δ)) - fullV (𝕜 := ℂ) k (fun δ => a₀ (p ++ δ))‖ ≤ Dblk) →
          ‖blkA (𝕜 := ℂ) Lblk a₁ τ s - blkA (𝕜 := ℂ) Lblk a₀ τ s‖ ≤
            CflipA hd ε * dpow (d - 1) ((1 - lam / 2) * ((Lblk + (γ.length - v.length) : ℕ) : ℝ)) := by
        intro a₁ a₀ ha_in
        have hbd := (blkA_ball_bounds hd' (by positivity) h5s Lblk a₁ a₀ τ s hsLen (fun k hk => by
          have hk1 : (s.take k).length + (Lblk - k) = Lblk := by rw [List.length_take, hsLen, min_eq_left hk.le]; omega
          refine ⟨(ha_in _ _ hk1).1, (ha_in _ _ hk1).2.1, fun i => ?_⟩
          have hk2 : (s.take k ++ [i]).length + (Lblk - 1 - k) = Lblk := by
            rw [List.length_append, List.length_take, List.length_singleton, hsLen, min_eq_left hk.le]; omega
          have hsi := ha_in (Lblk - 1 - k) (s.take k ++ [i]) hk2
          simp only [List.append_assoc, List.singleton_append] at hsi
          exact ⟨hsi.1, hsi.2.1⟩)).2
        have hsum_le : ∑ k ∈ range Lblk,
            ((d : ℝ) * ‖fullV (𝕜 := ℂ) (Lblk - k) (fun δ => a₁ (s.take k ++ δ)) -
                fullV (𝕜 := ℂ) (Lblk - k) (fun δ => a₀ (s.take k ++ δ))‖ +
              ∑ i : Fin (d - 1 + 1),
                ‖fullV (𝕜 := ℂ) (Lblk - 1 - k) (fun δ => a₁ (s.take k ++ i :: δ)) -
                  fullV (𝕜 := ℂ) (Lblk - 1 - k) (fun δ => a₀ (s.take k ++ i :: δ))‖) ≤
            (Lblk : ℝ) * (2 * (d : ℝ) * Dblk) := by
          have hterm : ∀ k ∈ range Lblk,
              ((d : ℝ) * ‖fullV (𝕜 := ℂ) (Lblk - k) (fun δ => a₁ (s.take k ++ δ)) -
                  fullV (𝕜 := ℂ) (Lblk - k) (fun δ => a₀ (s.take k ++ δ))‖ +
                ∑ i : Fin (d - 1 + 1),
                  ‖fullV (𝕜 := ℂ) (Lblk - 1 - k) (fun δ => a₁ (s.take k ++ i :: δ)) -
                    fullV (𝕜 := ℂ) (Lblk - 1 - k) (fun δ => a₀ (s.take k ++ i :: δ))‖) ≤
              2 * (d : ℝ) * Dblk := fun k hk => by
            have hk' := Finset.mem_range.mp hk
            have hk1 : (s.take k).length + (Lblk - k) = Lblk := by rw [List.length_take, hsLen, min_eq_left hk'.le]; omega
            have h1 := (ha_in _ _ hk1).2.2
            have h2 : ∑ i : Fin (d - 1 + 1),
                ‖fullV (𝕜 := ℂ) (Lblk - 1 - k) (fun δ => a₁ (s.take k ++ i :: δ)) -
                  fullV (𝕜 := ℂ) (Lblk - 1 - k) (fun δ => a₀ (s.take k ++ i :: δ))‖ ≤ (d : ℝ) * Dblk := by
              calc _ ≤ ∑ _i : Fin (d - 1 + 1), Dblk := Finset.sum_le_sum fun i _ => by
                    have hk2 : (s.take k ++ [i]).length + (Lblk - 1 - k) = Lblk := by
                      rw [List.length_append, List.length_take, List.length_singleton, hsLen, min_eq_left hk'.le]; omega
                    simpa [List.append_assoc, List.singleton_append] using (ha_in (Lblk - 1 - k) (s.take k ++ [i]) hk2).2.2
                _ = (d : ℝ) * Dblk := by simp [hcastR]
            nlinarith only [h1, h2, hd0]
          calc _ ≤ ∑ _k ∈ range Lblk, (2 * (d : ℝ) * Dblk) := Finset.sum_le_sum hterm
            _ = (Lblk : ℝ) * (2 * (d : ℝ) * Dblk) := by simp
        rw [hcastR] at hbd
        have hdp_add : dpow (d - 1) ((1 - lam / 2) * (Lblk : ℝ)) *
            dpow (d - 1) ((1 - lam / 2) * ((γ.length - v.length : ℕ) : ℝ)) =
            dpow (d - 1) ((1 - lam / 2) * ((Lblk + (γ.length - v.length) : ℕ) : ℝ)) := by
          rw [← dpow_add_eq]; congr 1; push_cast; ring
        calc _ ≤ 32 * (Real.exp (12 * (5 * s₀) * (Lblk : ℝ)) *
              |blkA (𝕜 := ℝ) Lblk (fun _ => pN (d - 1)) τ s|) *
              ((Lblk : ℝ) * (2 * (d : ℝ) * Dblk)) := by
              have hrew : 32 * Real.exp (12 * (5 * s₀) * (Lblk : ℝ)) *
                  |blkA (𝕜 := ℝ) Lblk (fun _ => pN (d - 1)) τ s| =
                  32 * (Real.exp (12 * (5 * s₀) * (Lblk : ℝ)) *
                  |blkA (𝕜 := ℝ) Lblk (fun _ => pN (d - 1)) τ s|) := by ring
              rw [hrew] at hbd
              exact hbd.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
          _ ≤ 32 * dpow (d - 1) ((1 - lam / 2) * (Lblk : ℝ)) * ((Lblk : ℝ) * (2 * (d : ℝ) * Dblk)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hblk_le (by norm_num)) (by positivity)
          _ = CflipA hd ε * (dpow (d - 1) ((1 - lam / 2) * (Lblk : ℝ)) *
                dpow (d - 1) ((1 - lam / 2) * ((γ.length - v.length : ℕ) : ℝ))) := by
              unfold CflipA Dblk
              rw [pow_add]; field_simp [hd0.ne']; ring
          _ = CflipA hd ε * dpow (d - 1) ((1 - lam / 2) * ((Lblk + (γ.length - v.length) : ℕ) : ℝ)) := by
              rw [hdp_add]
      refine ⟨hflip_A t₁ t₀ fun k p hkp => ⟨(hballs_lvl k p hkp).1, (hballs_lvl k p hkp).2.1, (hflip_blk k p hkp).1⟩,
        hflip_A u₁ u₀ fun k p hkp => ⟨(hballs_lvl k p hkp).2.2.1, (hballs_lvl k p hkp).2.2.2, (hflip_blk k p hkp).2⟩, ?_⟩
      -- Mixed second difference via `blkA_mixed_diff_ball`:
      intro hno_γ
      have hmix_f := nablaQ_z4f_sub_tf_le_of_rate hd Q ε h hlam0 hlam_le h150
        T0 hbal W θ st σ ov hs hov hw hγ hno_γ v hv hact hvγ
      set Eblk : ℝ := (9 * s₀ / (d : ℝ)) * (d : ℝ) ^ Lblk *
        ∑ y ∈ S.filter (v <+: ·), dpow (d - 1) ((1 - lam) * ((y.length - v.length : ℕ) : ℝ))
      set Mblk : ℝ := CmixF hd ε * (d : ℝ) ^ Lblk *
        ∑ y ∈ S.filter (v <+: ·), dpow (d - 1) ((1 - lam) * (unionLenFrom v [γ, y] : ℝ))
      have hEblk_nn : 0 ≤ Eblk := mul_nonneg (by positivity) (sum_nonneg fun _ _ => SC.Proj.dpow_nonneg _ _)
      have hMblk_nn : 0 ≤ Mblk := mul_nonneg (mul_nonneg (CmixF_nonneg hd ε h) (by positivity))
        (sum_nonneg fun _ _ => SC.Proj.dpow_nonneg _ _)
      have hquad_lvl : ∀ (k : ℕ) (p : Pos (d - 1)), p.length + k = Lblk →
          QuadBound 1 Eblk Dblk Mblk
            (fullV (𝕜 := ℂ) k (fun δ => t₁ (p ++ δ))) (fullV (𝕜 := ℂ) k (fun δ => t₀ (p ++ δ)))
            (fullV (𝕜 := ℂ) k (fun δ => u₁ (p ++ δ))) (fullV (𝕜 := ℂ) k (fun δ => u₀ (p ++ δ))) := by
        intro k p hkp
        have hb := hballs_lvl k p hkp
        have hfl := hflip_blk k p hkp
        have hEv_bound : P8.energy lam S (v ++ p) ≤ (d : ℝ) ^ Lblk *
            ∑ y ∈ S.filter (v <+: ·), dpow (d - 1) ((1 - lam) * ((y.length - v.length : ℕ) : ℝ)) := by
          rw [Finset.mul_sum]
          unfold P8.energy
          have hsub : S.filter (v ++ p <+: ·) ⊆ S.filter (v <+: ·) := fun y hy => by
            obtain ⟨hyS, hyp⟩ := Finset.mem_filter.mp hy
            exact Finset.mem_filter.mpr ⟨hyS, (List.prefix_append v p).trans hyp⟩
          refine (Finset.sum_le_sum fun y hy => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => mul_nonneg (by positivity) (SC.Proj.dpow_nonneg _ _))
          have hle : y.length - v.length ≤ (y.length - (v ++ p).length) + Lblk := by rw [List.length_append]; omega
          have hdp : ((d - 1 + 1 : ℕ) : ℝ) ^ (-(1 - lam) * ((y.length - (v ++ p).length : ℕ) : ℝ)) =
              dpow (d - 1) ((1 - lam) * ((y.length - (v ++ p).length : ℕ) : ℝ)) := by unfold dpow; congr 1; ring
          rw [hdp]; unfold dpow; rw [hcastR, ← Real.rpow_natCast (d : ℝ) Lblk, ← Real.rpow_add hd0]
          apply Real.rpow_le_rpow_of_exponent_le (by linarith)
          have hleR : ((y.length - v.length : ℕ) : ℝ) ≤ ((y.length - (v ++ p).length : ℕ) : ℝ) + (Lblk : ℝ) := by exact_mod_cast hle
          nlinarith only [hleR, hlam0, hlam1]
        have ha : ∀ δ : Pos (d - 1), v ++ p ++ δ = v ++ (p ++ δ) := fun _ => List.append_assoc _ _ _
        have hE1 : ‖fullV (𝕜 := ℂ) k (fun δ => t₁ (p ++ δ)) - fullV (𝕜 := ℂ) k (fun δ => u₁ (p ++ δ))‖ ≤ Eblk := by
          have h1 := (hball1.2.2 k p hkp).2.2; simp_rw [ha] at h1
          exact h1.trans (by calc _ ≤ (9 * s₀ / (d : ℝ)) * _ := mul_le_mul_of_nonneg_left hEv_bound (by positivity)
            _ = Eblk := by unfold Eblk; ring)
        have hE0 : ‖fullV (𝕜 := ℂ) k (fun δ => t₀ (p ++ δ)) - fullV (𝕜 := ℂ) k (fun δ => u₀ (p ++ δ))‖ ≤ Eblk := by
          have h0 := (hball0.2.2 k p hkp).2.2; simp_rw [ha] at h0
          exact h0.trans (by calc _ ≤ (9 * s₀ / (d : ℝ)) * _ := mul_le_mul_of_nonneg_left hEv_bound (by positivity)
            _ = Eblk := by unfold Eblk; ring)
        have hM : ‖(fullV (𝕜 := ℂ) k (fun δ => t₁ (p ++ δ)) - fullV (𝕜 := ℂ) k (fun δ => t₀ (p ++ δ))) -
            (fullV (𝕜 := ℂ) k (fun δ => u₁ (p ++ δ)) - fullV (𝕜 := ℂ) k (fun δ => u₀ (p ++ δ)))‖ ≤ Mblk := by
          by_cases hvp : v ++ p <+: γ
          · have hm := hmix_f.2 k p hkp hvp; simp_rw [ha] at hm
            refine hm.trans ?_
            have hsub : S.filter (v ++ p <+: ·) ⊆ S.filter (v <+: ·) := fun y hy => by
              obtain ⟨hyS, hyp⟩ := Finset.mem_filter.mp hy
              exact Finset.mem_filter.mpr ⟨hyS, (List.prefix_append v p).trans hyp⟩
            have hsum : ∑ y ∈ S.filter (v ++ p <+: ·),
                dpow (d - 1) ((1 - lam) * (unionLenFrom (v ++ p) [γ, y] : ℝ)) ≤
                (d : ℝ) ^ Lblk * ∑ y ∈ S.filter (v <+: ·),
                  dpow (d - 1) ((1 - lam) * (unionLenFrom v [γ, y] : ℝ)) := by
              rw [Finset.mul_sum]
              refine (Finset.sum_le_sum fun y hy => ?_).trans
                (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => mul_nonneg (by positivity) (SC.Proj.dpow_nonneg _ _))
              have hyp : v ++ p <+: y := (Finset.mem_filter.mp hy).2
              have hvy : v <+: y := (List.prefix_append v p).trans hyp
              have hlen1 := length_add_unionLenFrom_eq hvp hyp
              have hlen2 := length_add_unionLenFrom_eq hvγ hvy
              have hle : unionLenFrom v [γ, y] ≤ unionLenFrom (v ++ p) [γ, y] + Lblk := by
                rw [List.length_append] at hlen1; omega
              unfold dpow; rw [hcastR, ← Real.rpow_natCast (d : ℝ) Lblk, ← Real.rpow_add hd0]
              apply Real.rpow_le_rpow_of_exponent_le (by linarith)
              have hleR : (unionLenFrom v [γ, y] : ℝ) ≤ (unionLenFrom (v ++ p) [γ, y] : ℝ) + (Lblk : ℝ) := by exact_mod_cast hle
              nlinarith only [hleR, hlam0, hlam1]
            calc _ ≤ CmixF hd ε * ((d : ℝ) ^ Lblk * _) := mul_le_mul_of_nonneg_left hsum (CmixF_nonneg hd ε h)
              _ = Mblk := by unfold Mblk; ring
          · have hf := (hflip.2 k p hkp).1 hvp; simp_rw [ha] at hf
            rw [hf.1, hf.2, sub_self, sub_self, sub_self, norm_zero]; exact hMblk_nn
        exact ⟨zero_le_one, hEblk_nn, hDblk_nn, hMblk_nn,
          hball_norm_le1 _ hb.1, hball_norm_le1 _ hb.2.1, hball_norm_le1 _ hb.2.2.1, hball_norm_le1 _ hb.2.2.2,
          hE1, hE0, hfl.1, hfl.2, hM⟩
      have hQ := blkA_mixed_diff_ball hd' (by positivity) h5s Lblk t₁ t₀ u₁ u₀ τ s hsLen hEblk_nn hDblk_nn hMblk_nn
        (fun k p hkp => ⟨(hballs_lvl k p hkp).1, (hballs_lvl k p hkp).2.1,
          (hballs_lvl k p hkp).2.2.1, (hballs_lvl k p hkp).2.2.2, hquad_lvl k p hkp⟩)
      dsimp only at hQ
      have hDE_le : Dblk * Eblk ≤ ((10 * s₀ / (d : ℝ)) * (d : ℝ) ^ Blast) * (9 * s₀ / (d : ℝ)) * (d : ℝ) ^ (2 * Lblk) *
          ∑ y ∈ S.filter (v <+: ·), dpow (d - 1) ((1 - lam) * (unionLenFrom v [γ, y] : ℝ)) := by
        unfold Dblk Eblk
        have hmul_sum : ((10 * s₀ / (d : ℝ)) * (d : ℝ) ^ Blast * (d : ℝ) ^ Lblk *
            dpow (d - 1) ((1 - lam / 2) * ((γ.length - v.length : ℕ) : ℝ))) *
            ((9 * s₀ / (d : ℝ)) * (d : ℝ) ^ Lblk *
              ∑ y ∈ S.filter (v <+: ·), dpow (d - 1) ((1 - lam) * ((y.length - v.length : ℕ) : ℝ))) =
          ((10 * s₀ / (d : ℝ)) * (d : ℝ) ^ Blast) * (9 * s₀ / (d : ℝ)) * (d : ℝ) ^ (2 * Lblk) *
            ∑ y ∈ S.filter (v <+: ·),
              dpow (d - 1) ((1 - lam / 2) * ((γ.length - v.length : ℕ) : ℝ)) *
                dpow (d - 1) ((1 - lam) * ((y.length - v.length : ℕ) : ℝ)) := by
          rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [show (2 * Lblk : ℕ) = Lblk + Lblk by omega, pow_add]; ring
        rw [hmul_sum]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (by positivity)
        have h1 : dpow (d - 1) ((1 - lam / 2) * ((γ.length - v.length : ℕ) : ℝ)) ≤
            dpow (d - 1) ((1 - lam) * ((γ.length - v.length : ℕ) : ℝ)) :=
          dpow_mono_le hd' (by nlinarith only [hlam0, Nat.cast_nonneg (α := ℝ) (γ.length - v.length)])
        calc _ ≤ dpow (d - 1) ((1 - lam) * ((γ.length - v.length : ℕ) : ℝ)) *
              dpow (d - 1) ((1 - lam) * ((y.length - v.length : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right h1 (SC.Proj.dpow_nonneg _ _)
          _ = dpow (d - 1) ((1 - lam) * (((γ.length - v.length) + (y.length - v.length) : ℕ) : ℝ)) := by
              rw [← dpow_add_eq]; congr 1; push_cast; ring
          _ ≤ dpow (d - 1) ((1 - lam) * (unionLenFrom v [γ, y] : ℝ)) :=
              dpow_mono_le hd' (mul_le_mul_of_nonneg_left (by exact_mod_cast unionLenFrom_le_sub_add_sub) (by linarith))
      set SumU : ℝ := ∑ y ∈ S.filter (v <+: ·), dpow (d - 1) ((1 - lam) * (unionLenFrom v [γ, y] : ℝ))
      have hSumU_nn : 0 ≤ SumU := sum_nonneg fun _ _ => SC.Proj.dpow_nonneg _ _
      have hM_le : Mblk ≤ CmixF hd ε * (d : ℝ) ^ (2 * Lblk) * SumU := by
        unfold Mblk
        have hpow : (d : ℝ) ^ Lblk ≤ (d : ℝ) ^ (2 * Lblk) :=
          pow_le_pow_right₀ (by linarith) (by omega)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (CmixF_nonneg hd ε h)) hSumU_nn
      have hQ_M := hQ.hM
      rw [hcastR] at hQ_M
      have hdp_mul : dpow (d - 1) ((1 - lam) * (Lblk : ℝ)) * SumU =
          ∑ y ∈ S.filter (v <+: ·), dpow (d - 1) ((1 - lam) * ((Lblk + unionLenFrom v [γ, y] : ℕ) : ℝ)) := by
        unfold SumU; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← dpow_add_eq]; congr 1; push_cast; ring
      refine hQ_M.trans ?_
      have hinner : (Lblk : ℝ) * 32 ^ Lblk * (40000 * (d : ℝ) * Mblk + 20000000 * (d : ℝ) ^ 2 * Dblk * Eblk) +
          (Lblk : ℝ) ^ 2 * 32 ^ Lblk * (20000 * (d : ℝ) * Dblk) * (20000 * (d : ℝ) * Eblk) ≤
          CmixA hd ε * SumU := by
        have h1 : (Lblk : ℝ) * 32 ^ Lblk * (40000 * (d : ℝ) * Mblk + 20000000 * (d : ℝ) ^ 2 * Dblk * Eblk) +
            (Lblk : ℝ) ^ 2 * 32 ^ Lblk * (20000 * (d : ℝ) * Dblk) * (20000 * (d : ℝ) * Eblk) =
            32 ^ Lblk * (Lblk : ℝ) * (40000 * (d : ℝ) * Mblk) +
            32 ^ Lblk * (20000000 * (Lblk : ℝ) + 400000000 * (Lblk : ℝ) ^ 2) * (d : ℝ) ^ 2 * (Dblk * Eblk) := by ring
        rw [h1]
        have ha : 32 ^ Lblk * (Lblk : ℝ) * (40000 * (d : ℝ) * Mblk) ≤
            32 ^ Lblk * ((Lblk : ℝ) + (Lblk : ℝ) ^ 2) * (40000 * (d : ℝ) * CmixF hd ε) * (d : ℝ) ^ (2 * Lblk) * SumU := by
          have hLle : (Lblk : ℝ) ≤ (Lblk : ℝ) + (Lblk : ℝ) ^ 2 := by nlinarith
          calc _ ≤ 32 ^ Lblk * ((Lblk : ℝ) + (Lblk : ℝ) ^ 2) * (40000 * (d : ℝ) * Mblk) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLle (by positivity)) (by positivity)
            _ ≤ 32 ^ Lblk * ((Lblk : ℝ) + (Lblk : ℝ) ^ 2) * (40000 * (d : ℝ) * (CmixF hd ε * (d : ℝ) ^ (2 * Lblk) * SumU)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM_le (by positivity)) (by positivity)
            _ = _ := by ring
        have hb : 32 ^ Lblk * (20000000 * (Lblk : ℝ) + 400000000 * (Lblk : ℝ) ^ 2) * (d : ℝ) ^ 2 * (Dblk * Eblk) ≤
            32 ^ Lblk * ((Lblk : ℝ) + (Lblk : ℝ) ^ 2) *
              (420000000 * (d : ℝ) ^ 2 * ((10 * s₀ / (d : ℝ)) * (d : ℝ) ^ Blast) * (9 * s₀ / (d : ℝ))) *
              (d : ℝ) ^ (2 * Lblk) * SumU := by
          have hL42 : 20000000 * (Lblk : ℝ) + 400000000 * (Lblk : ℝ) ^ 2 ≤
              420000000 * ((Lblk : ℝ) + (Lblk : ℝ) ^ 2) := by
            have : (0 : ℝ) ≤ (Lblk : ℝ) := Nat.cast_nonneg _
            nlinarith
          calc _ ≤ 32 ^ Lblk * (420000000 * ((Lblk : ℝ) + (Lblk : ℝ) ^ 2)) * (d : ℝ) ^ 2 * (Dblk * Eblk) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hL42 (by positivity)) (by positivity)) (mul_nonneg hDblk_nn hEblk_nn)
            _ ≤ 32 ^ Lblk * (420000000 * ((Lblk : ℝ) + (Lblk : ℝ) ^ 2)) * (d : ℝ) ^ 2 *
                (((10 * s₀ / (d : ℝ)) * (d : ℝ) ^ Blast) * (9 * s₀ / (d : ℝ)) * (d : ℝ) ^ (2 * Lblk) * SumU) :=
                mul_le_mul_of_nonneg_left hDE_le (by positivity)
            _ = _ := by ring
        calc _ ≤ _ := add_le_add ha hb
          _ = CmixA hd ε * SumU := by unfold CmixA; ring
      have hinner_nn : 0 ≤ (Lblk : ℝ) * 32 ^ Lblk * (40000 * (d : ℝ) * Mblk + 20000000 * (d : ℝ) ^ 2 * Dblk * Eblk) +
          (Lblk : ℝ) ^ 2 * 32 ^ Lblk * (20000 * (d : ℝ) * Dblk) * (20000 * (d : ℝ) * Eblk) :=
        add_nonneg
          (mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by positivity) hMblk_nn)
            (mul_nonneg (mul_nonneg (by positivity) hDblk_nn) hEblk_nn)))
          (mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (by positivity) hDblk_nn))
            (mul_nonneg (by positivity) hEblk_nn))
      calc _ ≤ dpow (d - 1) ((1 - lam) * (Lblk : ℝ)) * (CmixA hd ε * SumU) :=
            mul_le_mul hneut_lam hinner hinner_nn (SC.Proj.dpow_nonneg _ _)
        _ = CmixA hd ε * (dpow (d - 1) ((1 - lam) * (Lblk : ℝ)) * SumU) := by ring
        _ = _ := by rw [hdp_mul]

/-- **Single-block `nablaQ` bounds for `z4bC` and `bC`** on ALL of `dom L₀`:
1. If `¬ (v <+: γ)`, then `z4bC st₁ v z' = z4bC st₀ v z'` and `bC st₁ v z' = bC st₀ v z'`.
2. If `v <+: γ`, first leaf-flip of BOTH `z4bC` and `bC` is bounded by
   `CflipBC * dpow ((1 - lam/2) * (γ.length - v.length))`.
3. If `v <+: γ` and `∀ y ∈ S, ¬ y <+: γ`, the mixed second difference `(z4bC st₁ - z4bC st₀) - (bC st₁ - bC st₀)`
   is bounded by `CmixBC * ∑_{y ∈ S, v <+: y} dpow ((1 - lam) * unionLenFrom v [γ, y])`. -/
theorem nablaQ_z4bC_le_of_rate {lam : ℝ} (hlam0 : 0 < lam) (hlam_le : lam ≤ dec)
    (h150 : 150 * s₀ ≤ lam * Real.log d)
    (T0 : PTree (d - 1)) (hbal : Balanced 4 T0)
    (W θ : Pos (d - 1) → ℝ) (st : Pos (d - 1) → Bool)
    (ov : Option (Pos (d - 1) × ℝ)) (σu : Bool) (σ : Pos (d - 1) → Bool)
    (hs : ∀ v, isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) v = true →
      P8.energy dec (stopSet Lblk bblk T0 W θ) v ≤ 2)
    (hov : OvOK Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) ov)
    {w : ℂ} (hw : w ∈ dom L₀)
    {γ : Pos (d - 1)} (hγ : γ ∈ leaves (shortAt bblk T0 (stoppedFn Lblk bblk T0 W θ)))
    (v z' : Pos (d - 1)) (hv : isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) v = true)
    (hact : P8.Active ov v) :
    let f := stoppedFn Lblk bblk T0 W θ
    let S := stopSet Lblk bblk T0 W θ
    let st₁ := Function.update st γ true
    let st₀ := Function.update st γ false
    (¬ (v <+: γ) →
      z4bC Lblk bblk T0 f st₁ ov σu σ w v z' = z4bC Lblk bblk T0 f st₀ ov σu σ w v z' ∧
      bC Lblk (promAt T0 st₁) ov σu σ v z' = bC Lblk (promAt T0 st₀) ov σu σ v z') ∧
    (v <+: γ →
      ‖z4bC Lblk bblk T0 f st₁ ov σu σ w v z' - z4bC Lblk bblk T0 f st₀ ov σu σ w v z'‖ ≤
        CflipBC hd ε * dpow (d - 1) ((1 - lam / 2) * ((γ.length - v.length : ℕ) : ℝ)) ∧
      ‖(bC Lblk (promAt T0 st₁) ov σu σ v z' : ℂ) - (bC Lblk (promAt T0 st₀) ov σu σ v z' : ℂ)‖ ≤
        CflipBC hd ε * dpow (d - 1) ((1 - lam / 2) * ((γ.length - v.length : ℕ) : ℝ)) ∧
      ((∀ y ∈ S, ¬ y <+: γ) →
        ‖(z4bC Lblk bblk T0 f st₁ ov σu σ w v z' - z4bC Lblk bblk T0 f st₀ ov σu σ w v z') -
          ((bC Lblk (promAt T0 st₁) ov σu σ v z' : ℂ) - (bC Lblk (promAt T0 st₀) ov σu σ v z' : ℂ))‖ ≤
        CmixBC hd ε * ∑ y ∈ S.filter (v <+: ·),
          dpow (d - 1) ((1 - lam) * (unionLenFrom v [γ, y] : ℝ)))) := by
  classical
  dsimp only
  set f := stoppedFn Lblk bblk T0 W θ
  set S := stopSet Lblk bblk T0 W θ
  set st₁ := Function.update st γ true
  set st₀ := Function.update st γ false
  have hd' : 2 ≤ d - 1 + 1 := by omega
  have hcast : d - 1 + 1 = d := by omega
  have hcastR : ((d - 1 + 1 : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast hcast
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hL1 : 1 ≤ Lblk := le_trans (by decide : 1 ≤ 8) (le_max_left 8 _)
  have hb2 : 2 ≤ bblk := (ConcreteCA1.L.blocks_pos d s₀).2
  have hs0 : 0 < s₀ := D0.small_pos hd h
  have hlam1 : lam ≤ 1 := hlam_le.trans (by
    have hb := beta_le_tiny_log hd ε h
    have hlog := ConcreteCA1.L.log_pos_of_two_le hd
    unfold D8.decay; change D0.beta hd ε / (4 * Real.log d) ≤ 1
    rw [div_le_one (by positivity)]; linarith)
  set t₁ : Pos (d - 1) → ℂ := fun δ => z4f Lblk bblk T0 f st₁ ov σ w (v ++ δ)
  set t₀ : Pos (d - 1) → ℂ := fun δ => z4f Lblk bblk T0 f st₀ ov σ w (v ++ δ)
  set u₁ : Pos (d - 1) → ℂ := fun δ => (tf (promAt T0 st₁) σ ov (v ++ δ) : ℂ)
  set u₀ : Pos (d - 1) → ℂ := fun δ => (tf (promAt T0 st₀) σ ov (v ++ δ) : ℂ)
  set τ : Pos (d - 1) → Bool := fun δ => σ (v ++ δ)
  have hreal_bC : ∀ st' : Pos (d - 1) → Bool,
      (blkC (𝕜 := ℝ) Lblk (fun δ => tf (promAt T0 st') σ ov (v ++ δ)) (fun δ => σ (v ++ δ)) z' : ℂ) =
      blkC (𝕜 := ℂ) Lblk (fun δ => (tf (promAt T0 st') σ ov (v ++ δ) : ℂ)) (fun δ => σ (v ++ δ)) z' :=
    fun st' => ((SC.Proj.k1_ofReal (n := d - 1) Lblk _).2.2 (fun δ => σ (v ++ δ)) z').symm
  have hreal_bA : ∀ (st' : Pos (d - 1) → Bool) (s : Pos (d - 1)),
      (blkA (𝕜 := ℝ) Lblk (fun δ => tf (promAt T0 st') σ ov (v ++ δ)) (fun δ => σ (v ++ δ)) s : ℂ) =
      blkA (𝕜 := ℂ) Lblk (fun δ => (tf (promAt T0 st') σ ov (v ++ δ) : ℂ)) (fun δ => σ (v ++ δ)) s :=
    fun st' s => ((SC.Proj.k1_ofReal (n := d - 1) Lblk _).2.1 (fun δ => σ (v ++ δ)) s).symm
  constructor
  · intro hnp
    unfold z4bC bC
    by_cases hpar : parS σu σ v = true
    · simp [hpar]
    · simp only [hpar, Bool.false_eq_true, ↓reduceIte]
      have hloc : ∀ δ : Pos (d - 1), δ.length = Lblk →
          tf (promAt T0 st₁) σ ov (v ++ δ) = tf (promAt T0 st₀) σ ov (v ++ δ) ∧
          t₁ δ = t₀ δ := fun δ hδ =>
        tf_and_z4f_eq_of_not_prefix hL1 hb2 T0 W θ st σ ov w γ v δ hv hδ.le
          (fun hpre => hnp ((List.prefix_append v δ).trans hpre))
      have hbA_eq : ∀ s ∈ leaves (PTree.full Lblk : PTree (d - 1)),
          blkA (𝕜 := ℂ) Lblk t₁ τ s = blkA (𝕜 := ℂ) Lblk t₀ τ s ∧
          blkA (𝕜 := ℝ) Lblk (fun δ => tf (promAt T0 st₁) σ ov (v ++ δ)) τ s =
            blkA (𝕜 := ℝ) Lblk (fun δ => tf (promAt T0 st₀) σ ov (v ++ δ)) τ s := fun s hsm => by
        have hsl := (SC.Proj.mem_leaves_full Lblk s).mp hsm
        have hA := (nablaQ_z4bA_le_of_rate hd Q ε h hlam0 hlam_le h150 T0 hbal W θ st ov σu σ
          hs hov hw hγ v s hv hact hsl).1 hnp
        simpa [z4bA, bA, hpar, t₁, t₀, τ] using hA
      have hW_eq_C : (fun I : SCAn.Poisson.hcΩ (tG (d - 1)) (blkFree Lblk τ) => blkW (𝕜 := ℂ) Lblk t₁ τ I.1) =
          (fun I => blkW (𝕜 := ℂ) Lblk t₀ τ I.1) := by
        funext I; unfold blkW
        rw [fullV_congr_len Lblk t₁ t₀ fun δ hδ => (hloc δ hδ).2]
        congr 1; refine Finset.sum_congr rfl fun s hsm => ?_
        rw [(hbA_eq s hsm).1, (hloc s ((SC.Proj.mem_leaves_full Lblk s).mp hsm)).2]
      have hW_eq_R : (fun I : SCAn.Poisson.hcΩ (tG (d - 1)) (blkFree Lblk τ) =>
            blkW (𝕜 := ℝ) Lblk (fun δ => tf (promAt T0 st₁) σ ov (v ++ δ)) τ I.1) =
          (fun I => blkW (𝕜 := ℝ) Lblk (fun δ => tf (promAt T0 st₀) σ ov (v ++ δ)) τ I.1) := by
        funext I; unfold blkW
        rw [fullV_congr_len Lblk _ _ fun δ hδ => (hloc δ hδ).1]
        congr 1; refine Finset.sum_congr rfl fun s hsm => ?_
        dsimp only
        rw [(hbA_eq s hsm).2, (hloc s ((SC.Proj.mem_leaves_full Lblk s).mp hsm)).1]
      unfold blkC; exact ⟨congrArg (fun W => poisC W _ _) hW_eq_C, congrArg (fun W => poisC W _ _) hW_eq_R⟩
  · intro hvγ
    unfold z4bC bC
    by_cases hpar : parS σu σ v = true
    · simp only [hpar, ↓reduceIte, Complex.ofReal_zero, sub_self, norm_zero]
      exact ⟨mul_nonneg (CflipBC_nonneg hd ε h) (SC.Proj.dpow_nonneg _ _),
        mul_nonneg (CflipBC_nonneg hd ε h) (SC.Proj.dpow_nonneg _ _),
        fun _ => mul_nonneg (CmixBC_nonneg hd ε h) (sum_nonneg fun _ _ => SC.Proj.dpow_nonneg _ _)⟩
    · simp only [hpar, Bool.false_eq_true, ↓reduceIte, hreal_bC]
      have hFree_sub : blkFree Lblk τ ⊆ nodes (PTree.full Lblk : PTree (d - 1)) := Finset.filter_subset _ _
      have hcard_leaves : (leaves (PTree.full Lblk : PTree (d - 1))).card = d ^ Lblk := by
        rw [card_leaves_full, hcast]
      have hball1 := z4f_ball_and_linear_le_of_rate hd Q ε h hlam0 hlam_le h150 T0 W θ st₁ σ ov hs hov hw v hv hact
      have hball0 := z4f_ball_and_linear_le_of_rate hd Q ε h hlam0 hlam_le h150 T0 W θ st₀ σ ov hs hov hw v hv hact
      have hflip := z4f_flip_diff_le_of_rate hd Q ε h hlam0 hlam_le h150 T0 hbal W θ st σ ov hs hov hw hγ v hv hact
      have h4le5 : ∀ z : ℂ, InBall (d - 1) (4 * s₀) z → InBall (d - 1) (5 * s₀) z := fun z hz => by
        unfold InBall at hz ⊢; exact hz.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
      have hball_norm_le1 : ∀ z : ℂ, InBall (d - 1) (5 * s₀) z → ‖z‖ ≤ 1 := fun z hz => by
        unfold InBall at hz; rw [hcastR] at hz
        have hp : ‖((pN (d - 1) : ℝ) : ℂ)‖ = 1 / (d : ℝ) := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by unfold pN; positivity)]; unfold pN; rw [hcastR]
        have htri := norm_add_le ((pN (d - 1) : ℝ) : ℂ) (z - ((pN (d - 1) : ℝ) : ℂ))
        rw [add_sub_cancel, hp] at htri
        have h1 : (1 + 5 * s₀) / (d : ℝ) ≤ 1 := by rw [div_le_one hd0]; linarith [five_small_le hd ε]
        linarith [show 1 / (d : ℝ) + 5 * s₀ / (d : ℝ) = (1 + 5 * s₀) / (d : ℝ) by ring]
      have h1b_le : ∀ b : Bool, ‖1 - bK (𝕜 := ℂ) b‖ ≤ 1 := fun b => by cases b <;> simp [bK]
      have hbK_le : ∀ b : Bool, ‖bK (𝕜 := ℂ) b‖ ≤ 1 := fun b => by cases b <;> simp [bK]
      -- Auxiliary single-block norms `‖blkA‖ ≤ 1`, `‖t s‖ ≤ 1`, `‖t₁ s - t₀ s‖ ≤ ...`
      have hA_le1 : ∀ s ∈ leaves (PTree.full Lblk : PTree (d - 1)),
          ‖blkA (𝕜 := ℂ) Lblk t₁ τ s‖ ≤ 1 ∧ ‖blkA (𝕜 := ℂ) Lblk t₀ τ s‖ ≤ 1 ∧
          ‖blkA (𝕜 := ℂ) Lblk u₁ τ s‖ ≤ 1 ∧ ‖blkA (𝕜 := ℂ) Lblk u₀ τ s‖ ≤ 1 := fun s hsm => by
        have hsl := (SC.Proj.mem_leaves_full Lblk s).mp hsm
        have h1 := z4bA_norm_and_diff_le_of_rate hd Q ε h hlam0 hlam_le h150 T0 W θ st₁ ov σu σ hs hov hw v s hv hact hsl
        have h0 := z4bA_norm_and_diff_le_of_rate hd Q ε h hlam0 hlam_le h150 T0 W θ st₀ ov σu σ hs hov hw v s hv hact hsl
        dsimp only at h1 h0
        simp only [z4bA, bA, hpar, Bool.false_eq_true, ↓reduceIte, hreal_bA] at h1 h0
        have hdp1 : dpow (d - 1) ((1 - lam / 2) * (Lblk : ℝ)) ≤ 1 :=
          (dpow_mono_le hd' (mul_nonneg (by linarith) (Nat.cast_nonneg _))).trans_eq (by unfold dpow; simp)
        exact ⟨h1.1.trans hdp1, h0.1.trans hdp1, h1.2.1.trans hdp1, h0.2.1.trans hdp1⟩
      have hflip_s : ∀ s ∈ leaves (PTree.full Lblk : PTree (d - 1)),
          ‖t₁ s - t₀ s‖ ≤ (10 * s₀ / (d : ℝ)) * (d : ℝ) ^ (Lblk + Blast) *
            dpow (d - 1) ((1 - lam / 2) * ((γ.length - v.length : ℕ) : ℝ)) ∧
          ‖u₁ s - u₀ s‖ ≤ (10 * s₀ / (d : ℝ)) * (d : ℝ) ^ (Lblk + Blast) *
            dpow (d - 1) ((1 - lam / 2) * ((γ.length - v.length : ℕ) : ℝ)) := fun s hsm => by
        have hsl := (SC.Proj.mem_leaves_full Lblk s).mp hsm
        by_cases hvs : v ++ s <+: γ
        · have hf := (hflip.2 0 s (by omega)).2 hvs
          simp only [fullV, List.append_nil] at hf
          have hle : γ.length - v.length ≤ (γ.length - (v ++ s).length) + Lblk := by rw [List.length_append, hsl]; omega
          have hsh : dpow (d - 1) ((1 - lam / 2) * ((γ.length - (v ++ s).length : ℕ) : ℝ)) ≤
              (d : ℝ) ^ Lblk * dpow (d - 1) ((1 - lam / 2) * ((γ.length - v.length : ℕ) : ℝ)) := by
            unfold dpow; rw [hcastR, ← Real.rpow_natCast (d : ℝ) Lblk, ← Real.rpow_add hd0]
            apply Real.rpow_le_rpow_of_exponent_le (by linarith)
            have hleR : ((γ.length - v.length : ℕ) : ℝ) ≤ ((γ.length - (v ++ s).length : ℕ) : ℝ) + (Lblk : ℝ) := by exact_mod_cast hle
            nlinarith only [hleR, hlam0, hlam1]
          have hpow : (d : ℝ) ^ Blast * (d : ℝ) ^ Lblk = (d : ℝ) ^ (Lblk + Blast) := by rw [pow_add]; ring
          exact ⟨hf.2.trans (by
              calc _ ≤ ((10 * s₀ / (d : ℝ)) * (d : ℝ) ^ Blast) * ((d : ℝ) ^ Lblk * _) :=
                    mul_le_mul_of_nonneg_left hsh (by positivity)
                _ = _ := by rw [← hpow]; ring),
            hf.1.trans (by
              calc _ ≤ ((10 * s₀ / (d : ℝ)) * (d : ℝ) ^ Blast) * ((d : ℝ) ^ Lblk * _) :=
                    mul_le_mul_of_nonneg_left hsh (by positivity)
                _ = _ := by rw [← hpow]; ring)⟩
        · have hf := (hflip.2 0 s (by omega)).1 hvs
          simp only [fullV, List.append_nil] at hf
          dsimp only [t₁, t₀, u₁, u₀]
          rw [hf.1, hf.2, sub_self, sub_self, norm_zero]
          exact ⟨mul_nonneg (by positivity) (SC.Proj.dpow_nonneg _ _),
            mul_nonneg (by positivity) (SC.Proj.dpow_nonneg _ _)⟩
      have hflip_fv :
          ‖fullV (𝕜 := ℂ) Lblk t₁ - fullV (𝕜 := ℂ) Lblk t₀‖ ≤
            (10 * s₀ / (d : ℝ)) * (d : ℝ) ^ Blast * dpow (d - 1) ((1 - lam / 2) * ((γ.length - v.length : ℕ) : ℝ)) ∧
          ‖fullV (𝕜 := ℂ) Lblk u₁ - fullV (𝕜 := ℂ) Lblk u₀‖ ≤
            (10 * s₀ / (d : ℝ)) * (d : ℝ) ^ Blast * dpow (d - 1) ((1 - lam / 2) * ((γ.length - v.length : ℕ) : ℝ)) := by
        have hf := (hflip.2 Lblk [] (by simp)).2 (by simpa using hvγ)
        simp only [List.append_nil] at hf
        exact ⟨hf.2, hf.1⟩
      -- First leaf-flip bound for `blkC` (both `t` and `u`)
      have hflip_C : ∀ (a₁ a₀ : Pos (d - 1) → ℂ),
          ‖fullV (𝕜 := ℂ) Lblk a₁ - fullV (𝕜 := ℂ) Lblk a₀‖ ≤
            (10 * s₀ / (d : ℝ)) * (d : ℝ) ^ Blast * dpow (d - 1) ((1 - lam / 2) * ((γ.length - v.length : ℕ) : ℝ)) →
          (∀ s ∈ leaves (PTree.full Lblk : PTree (d - 1)),
            ‖a₀ s‖ ≤ 1 ∧ ‖blkA (𝕜 := ℂ) Lblk a₁ τ s‖ ≤ 1 ∧
            ‖a₁ s - a₀ s‖ ≤ (10 * s₀ / (d : ℝ)) * (d : ℝ) ^ (Lblk + Blast) *
              dpow (d - 1) ((1 - lam / 2) * ((γ.length - v.length : ℕ) : ℝ)) ∧
            ‖blkA (𝕜 := ℂ) Lblk a₁ τ s - blkA (𝕜 := ℂ) Lblk a₀ τ s‖ ≤
              CflipA hd ε * dpow (d - 1) ((1 - lam / 2) * ((γ.length - v.length : ℕ) : ℝ))) →
          ‖blkC (𝕜 := ℂ) Lblk a₁ τ z' - blkC (𝕜 := ℂ) Lblk a₀ τ z'‖ ≤
            CflipBC hd ε * dpow (d - 1) ((1 - lam / 2) * ((γ.length - v.length : ℕ) : ℝ)) := by
        intro a₁ a₀ hfv ha_s
        unfold blkC; rw [poisC_sub]
        refine (norm_poisC_le hd ε hFree_sub _ _ _).trans ?_
        set Dg : ℝ := dpow (d - 1) ((1 - lam / 2) * ((γ.length - v.length : ℕ) : ℝ))
        have hDg0 : 0 ≤ Dg := SC.Proj.dpow_nonneg _ _
        have hW : ∀ I : SCAn.Poisson.hcΩ (tG (d - 1)) (blkFree Lblk τ),
            ‖blkW (𝕜 := ℂ) Lblk a₁ τ I.1 - blkW (𝕜 := ℂ) Lblk a₀ τ I.1‖ ≤
            ((10 * s₀ / (d : ℝ)) * (d : ℝ) ^ Blast +
              (d : ℝ) ^ Lblk * (2 * CflipA hd ε + (10 * s₀ / (d : ℝ)) * (d : ℝ) ^ (Lblk + Blast))) * Dg := by
          intro I; unfold blkW
          have hsub_id : (fullV (𝕜 := ℂ) Lblk a₁ - bK (blkSpin Lblk τ I.1 []) -
                ∑ s ∈ leaves (PTree.full Lblk : PTree (d - 1)),
                  blkA (𝕜 := ℂ) Lblk a₁ τ s * (a₁ s * (1 - bK (parS false (blkSpin Lblk τ I.1) s)) - bK (τ s))) -
              (fullV (𝕜 := ℂ) Lblk a₀ - bK (blkSpin Lblk τ I.1 []) -
                ∑ s ∈ leaves (PTree.full Lblk : PTree (d - 1)),
                  blkA (𝕜 := ℂ) Lblk a₀ τ s * (a₀ s * (1 - bK (parS false (blkSpin Lblk τ I.1) s)) - bK (τ s))) =
              (fullV (𝕜 := ℂ) Lblk a₁ - fullV (𝕜 := ℂ) Lblk a₀) -
              ∑ s ∈ leaves (PTree.full Lblk : PTree (d - 1)),
                ((blkA (𝕜 := ℂ) Lblk a₁ τ s - blkA (𝕜 := ℂ) Lblk a₀ τ s) *
                    (a₀ s * (1 - bK (parS false (blkSpin Lblk τ I.1) s)) - bK (τ s)) +
                  blkA (𝕜 := ℂ) Lblk a₁ τ s *
                    ((a₁ s - a₀ s) * (1 - bK (parS false (blkSpin Lblk τ I.1) s)))) := by
            have hsum_eq :
                (∑ s ∈ leaves (PTree.full Lblk : PTree (d - 1)),
                  blkA (𝕜 := ℂ) Lblk a₁ τ s * (a₁ s * (1 - bK (parS false (blkSpin Lblk τ I.1) s)) - bK (τ s))) -
                (∑ s ∈ leaves (PTree.full Lblk : PTree (d - 1)),
                  blkA (𝕜 := ℂ) Lblk a₀ τ s * (a₀ s * (1 - bK (parS false (blkSpin Lblk τ I.1) s)) - bK (τ s))) =
                ∑ s ∈ leaves (PTree.full Lblk : PTree (d - 1)),
                  ((blkA (𝕜 := ℂ) Lblk a₁ τ s - blkA (𝕜 := ℂ) Lblk a₀ τ s) *
                      (a₀ s * (1 - bK (parS false (blkSpin Lblk τ I.1) s)) - bK (τ s)) +
                    blkA (𝕜 := ℂ) Lblk a₁ τ s *
                      ((a₁ s - a₀ s) * (1 - bK (parS false (blkSpin Lblk τ I.1) s)))) := by
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun s _ => by ring
            rw [← hsum_eq]; ring
          rw [hsub_id]
          refine (norm_sub_le _ _).trans ?_
          have hsum_le : ‖∑ s ∈ leaves (PTree.full Lblk : PTree (d - 1)),
                ((blkA (𝕜 := ℂ) Lblk a₁ τ s - blkA (𝕜 := ℂ) Lblk a₀ τ s) *
                    (a₀ s * (1 - bK (parS false (blkSpin Lblk τ I.1) s)) - bK (τ s)) +
                  blkA (𝕜 := ℂ) Lblk a₁ τ s *
                    ((a₁ s - a₀ s) * (1 - bK (parS false (blkSpin Lblk τ I.1) s))))‖ ≤
              (d : ℝ) ^ Lblk * (2 * CflipA hd ε + (10 * s₀ / (d : ℝ)) * (d : ℝ) ^ (Lblk + Blast)) * Dg := by
            refine (norm_sum_le _ _).trans ?_
            calc _ ≤ ∑ _s ∈ leaves (PTree.full Lblk : PTree (d - 1)),
                  ((2 * CflipA hd ε + (10 * s₀ / (d : ℝ)) * (d : ℝ) ^ (Lblk + Blast)) * Dg) := by
                  refine Finset.sum_le_sum fun s hsm => ?_
                  obtain ⟨ha0_le, hA1_le, hda, hdA⟩ := ha_s s hsm
                  have hf2 : ‖a₀ s * (1 - bK (parS false (blkSpin Lblk τ I.1) s)) - bK (τ s)‖ ≤ 2 := by
                    refine (norm_sub_le _ _).trans ?_
                    rw [norm_mul]
                    have := mul_le_mul ha0_le (h1b_le (parS false (blkSpin Lblk τ I.1) s)) (norm_nonneg _) zero_le_one
                    linarith [hbK_le (τ s)]
                  have h1 : ‖(blkA (𝕜 := ℂ) Lblk a₁ τ s - blkA (𝕜 := ℂ) Lblk a₀ τ s) *
                      (a₀ s * (1 - bK (parS false (blkSpin Lblk τ I.1) s)) - bK (τ s))‖ ≤
                      2 * CflipA hd ε * Dg := by
                    rw [norm_mul]
                    calc _ ≤ (CflipA hd ε * Dg) * 2 := mul_le_mul hdA hf2 (norm_nonneg _) (mul_nonneg (CflipA_nonneg hd ε h) hDg0)
                      _ = 2 * CflipA hd ε * Dg := by ring
                  have h2 : ‖blkA (𝕜 := ℂ) Lblk a₁ τ s *
                      ((a₁ s - a₀ s) * (1 - bK (parS false (blkSpin Lblk τ I.1) s)))‖ ≤
                      (10 * s₀ / (d : ℝ)) * (d : ℝ) ^ (Lblk + Blast) * Dg := by
                    rw [norm_mul, norm_mul]
                    calc _ ≤ 1 * (((10 * s₀ / (d : ℝ)) * (d : ℝ) ^ (Lblk + Blast) * Dg) * 1) :=
                          mul_le_mul hA1_le (mul_le_mul hda (h1b_le _) (norm_nonneg _) (mul_nonneg (by positivity) hDg0))
                            (by positivity) zero_le_one
                      _ = _ := by ring
                  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans (by ring_nf; exact le_rfl))
              _ = _ := by rw [Finset.sum_const, hcard_leaves, nsmul_eq_mul]; push_cast; ring
          calc _ ≤ _ := add_le_add hfv hsum_le
            _ = _ := by ring
        calc _ ≤ 2 * poisMax hd ε * (((10 * s₀ / (d : ℝ)) * (d : ℝ) ^ Blast +
                (d : ℝ) ^ Lblk * (2 * CflipA hd ε + (10 * s₀ / (d : ℝ)) * (d : ℝ) ^ (Lblk + Blast))) * Dg) :=
              mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (by
                have := CflipA_nonneg hd ε h; positivity)).mpr hW) (by linarith [poisMax_nonneg hd ε])
          _ = CflipBC hd ε * Dg := by unfold CflipBC; ring
      have hdA_flip : ∀ s ∈ leaves (PTree.full Lblk : PTree (d - 1)),
          ‖blkA (𝕜 := ℂ) Lblk t₁ τ s - blkA (𝕜 := ℂ) Lblk t₀ τ s‖ ≤
            CflipA hd ε * dpow (d - 1) ((1 - lam / 2) * ((γ.length - v.length : ℕ) : ℝ)) ∧
          ‖blkA (𝕜 := ℂ) Lblk u₁ τ s - blkA (𝕜 := ℂ) Lblk u₀ τ s‖ ≤
            CflipA hd ε * dpow (d - 1) ((1 - lam / 2) * ((γ.length - v.length : ℕ) : ℝ)) := fun s hsm => by
        have hsl := (SC.Proj.mem_leaves_full Lblk s).mp hsm
        have hA := (nablaQ_z4bA_le_of_rate hd Q ε h hlam0 hlam_le h150 T0 hbal W θ st ov σu σ
          hs hov hw hγ v s hv hact hsl).2 hvγ
        simp only [z4bA, bA, hpar, Bool.false_eq_true, ↓reduceIte, hreal_bA] at hA
        have hdp_le : dpow (d - 1) ((1 - lam / 2) * ((Lblk + (γ.length - v.length) : ℕ) : ℝ)) ≤
            dpow (d - 1) ((1 - lam / 2) * ((γ.length - v.length : ℕ) : ℝ)) :=
          dpow_mono_le hd' (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_add_left _ Lblk) (by linarith))
        exact ⟨hA.1.trans (mul_le_mul_of_nonneg_left hdp_le (CflipA_nonneg hd ε h)),
          hA.2.1.trans (mul_le_mul_of_nonneg_left hdp_le (CflipA_nonneg hd ε h))⟩
      have hnorm_s : ∀ s ∈ leaves (PTree.full Lblk : PTree (d - 1)),
          ‖t₀ s‖ ≤ 1 ∧ ‖u₀ s‖ ≤ 1 := fun s hsm => by
        have hsl := (SC.Proj.mem_leaves_full Lblk s).mp hsm
        have h0 := hball0.2.2 0 s (by omega)
        simp only [fullV, List.append_nil] at h0
        exact ⟨hball_norm_le1 _ h0.1, hball_norm_le1 _ (h4le5 _ h0.2.1)⟩
      refine ⟨hflip_C t₁ t₀ hflip_fv.1 fun s hsm => ⟨(hnorm_s s hsm).1, (hA_le1 s hsm).1,
          (hflip_s s hsm).1, (hdA_flip s hsm).1⟩,
        hflip_C u₁ u₀ hflip_fv.2 fun s hsm => ⟨(hnorm_s s hsm).2, (hA_le1 s hsm).2.2.1,
          (hflip_s s hsm).2, (hdA_flip s hsm).2⟩, ?_⟩
      -- Mixed second difference of `blkC` via `poisC_sub` + `QuadBound.mul` on each leaf `s`:
      intro hno_γ
      have hmix_f := nablaQ_z4f_sub_tf_le_of_rate hd Q ε h hlam0 hlam_le h150
        T0 hbal W θ st σ ov hs hov hw hγ hno_γ v hv hact hvγ
      set SumU : ℝ := ∑ y ∈ S.filter (v <+: ·), dpow (d - 1) ((1 - lam) * (unionLenFrom v [γ, y] : ℝ))
      have hSumU_nn : 0 ≤ SumU := sum_nonneg fun _ _ => SC.Proj.dpow_nonneg _ _
      unfold blkC
      rw [poisC_sub, poisC_sub, poisC_sub]
      refine (norm_poisC_le hd ε hFree_sub _ _ _).trans ?_
      have hW_mix : ∀ I : SCAn.Poisson.hcΩ (tG (d - 1)) (blkFree Lblk τ),
          ‖(blkW (𝕜 := ℂ) Lblk t₁ τ I.1 - blkW (𝕜 := ℂ) Lblk t₀ τ I.1) -
            (blkW (𝕜 := ℂ) Lblk u₁ τ I.1 - blkW (𝕜 := ℂ) Lblk u₀ τ I.1)‖ ≤
          (CmixF hd ε + (d : ℝ) ^ Lblk * (2 * CmixA hd ε + CmixF hd ε * (d : ℝ) ^ Lblk +
            2 * CflipA hd ε * (9 * s₀ / (d : ℝ)) * (d : ℝ) ^ Lblk +
            2 * (1728 * s₀) * ((10 * s₀ / (d : ℝ)) * (d : ℝ) ^ (Lblk + Blast)))) *
          (d : ℝ) ^ Lblk * SumU := by
        intro I; unfold blkW
        rw [show ((fullV (𝕜 := ℂ) Lblk t₁ - bK (blkSpin Lblk τ I.1 []) -
                ∑ s ∈ leaves (PTree.full Lblk : PTree (d - 1)),
                  blkA (𝕜 := ℂ) Lblk t₁ τ s * (t₁ s * (1 - bK (parS false (blkSpin Lblk τ I.1) s)) - bK (τ s))) -
              (fullV (𝕜 := ℂ) Lblk t₀ - bK (blkSpin Lblk τ I.1 []) -
                ∑ s ∈ leaves (PTree.full Lblk : PTree (d - 1)),
                  blkA (𝕜 := ℂ) Lblk t₀ τ s * (t₀ s * (1 - bK (parS false (blkSpin Lblk τ I.1) s)) - bK (τ s)))) -
            ((fullV (𝕜 := ℂ) Lblk u₁ - bK (blkSpin Lblk τ I.1 []) -
                ∑ s ∈ leaves (PTree.full Lblk : PTree (d - 1)),
                  blkA (𝕜 := ℂ) Lblk u₁ τ s * (u₁ s * (1 - bK (parS false (blkSpin Lblk τ I.1) s)) - bK (τ s))) -
              (fullV (𝕜 := ℂ) Lblk u₀ - bK (blkSpin Lblk τ I.1 []) -
                ∑ s ∈ leaves (PTree.full Lblk : PTree (d - 1)),
                  blkA (𝕜 := ℂ) Lblk u₀ τ s * (u₀ s * (1 - bK (parS false (blkSpin Lblk τ I.1) s)) - bK (τ s)))) =
            ((fullV (𝕜 := ℂ) Lblk t₁ - fullV (𝕜 := ℂ) Lblk t₀) -
              (fullV (𝕜 := ℂ) Lblk u₁ - fullV (𝕜 := ℂ) Lblk u₀)) -
            ∑ s ∈ leaves (PTree.full Lblk : PTree (d - 1)),
              ((blkA (𝕜 := ℂ) Lblk t₁ τ s * (t₁ s * (1 - bK (parS false (blkSpin Lblk τ I.1) s)) - bK (τ s)) -
                blkA (𝕜 := ℂ) Lblk t₀ τ s * (t₀ s * (1 - bK (parS false (blkSpin Lblk τ I.1) s)) - bK (τ s))) -
               (blkA (𝕜 := ℂ) Lblk u₁ τ s * (u₁ s * (1 - bK (parS false (blkSpin Lblk τ I.1) s)) - bK (τ s)) -
                blkA (𝕜 := ℂ) Lblk u₀ τ s * (u₀ s * (1 - bK (parS false (blkSpin Lblk τ I.1) s)) - bK (τ s)))) by
          simp only [Finset.sum_sub_distrib]; ring]
        refine (norm_sub_le _ _).trans ?_
        have hfv_m : ‖(fullV (𝕜 := ℂ) Lblk t₁ - fullV (𝕜 := ℂ) Lblk t₀) -
            (fullV (𝕜 := ℂ) Lblk u₁ - fullV (𝕜 := ℂ) Lblk u₀)‖ ≤ CmixF hd ε * SumU := by
          have hm := hmix_f.2 Lblk [] (by simp) (by simpa using hvγ)
          simpa only [List.append_nil, t₁, t₀, u₁, u₀, SumU] using hm
        have hdp_L_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ Lblk := one_le_pow₀ (by linarith)
        have hfv_m' : ‖(fullV (𝕜 := ℂ) Lblk t₁ - fullV (𝕜 := ℂ) Lblk t₀) -
            (fullV (𝕜 := ℂ) Lblk u₁ - fullV (𝕜 := ℂ) Lblk u₀)‖ ≤ CmixF hd ε * (d : ℝ) ^ Lblk * SumU :=
          hfv_m.trans (by
            have := mul_le_mul_of_nonneg_left hdp_L_ge1 (CmixF_nonneg hd ε h)
            calc CmixF hd ε * SumU = CmixF hd ε * 1 * SumU := by ring
              _ ≤ CmixF hd ε * (d : ℝ) ^ Lblk * SumU := mul_le_mul_of_nonneg_right this hSumU_nn)
        have hterm_s : ∀ s ∈ leaves (PTree.full Lblk : PTree (d - 1)),
            ‖(blkA (𝕜 := ℂ) Lblk t₁ τ s * (t₁ s * (1 - bK (parS false (blkSpin Lblk τ I.1) s)) - bK (τ s)) -
              blkA (𝕜 := ℂ) Lblk t₀ τ s * (t₀ s * (1 - bK (parS false (blkSpin Lblk τ I.1) s)) - bK (τ s))) -
             (blkA (𝕜 := ℂ) Lblk u₁ τ s * (u₁ s * (1 - bK (parS false (blkSpin Lblk τ I.1) s)) - bK (τ s)) -
              blkA (𝕜 := ℂ) Lblk u₀ τ s * (u₀ s * (1 - bK (parS false (blkSpin Lblk τ I.1) s)) - bK (τ s)))‖ ≤
            (2 * CmixA hd ε + CmixF hd ε * (d : ℝ) ^ Lblk +
              2 * CflipA hd ε * (9 * s₀ / (d : ℝ)) * (d : ℝ) ^ Lblk +
              2 * (1728 * s₀) * ((10 * s₀ / (d : ℝ)) * (d : ℝ) ^ (Lblk + Blast))) *
            (d : ℝ) ^ Lblk * SumU := fun s hsm => by
          have hsl := (SC.Proj.mem_leaves_full Lblk s).mp hsm
          -- Build `QuadBound` for `blkA` and for `g(a) = a s * (1 - bK) - bK`, then apply `QuadBound.mul`!
          have hA_diff1 := (z4bA_norm_and_diff_le_of_rate hd Q ε h hlam0 hlam_le h150 T0 W θ st₁ ov σu σ hs hov hw v s hv hact hsl).2.2
          have hA_diff0 := (z4bA_norm_and_diff_le_of_rate hd Q ε h hlam0 hlam_le h150 T0 W θ st₀ ov σu σ hs hov hw v s hv hact hsl).2.2
          simp only [z4bA, bA, hpar, Bool.false_eq_true, ↓reduceIte, hreal_bA] at hA_diff1 hA_diff0
          have hA_mix := ((nablaQ_z4bA_le_of_rate hd Q ε h hlam0 hlam_le h150 T0 hbal W θ st ov σu σ hs hov hw hγ v s hv hact hsl).2 hvγ).2.2 hno_γ
          simp only [z4bA, bA, hpar, Bool.false_eq_true, ↓reduceIte, hreal_bA] at hA_mix
          set SumY : ℝ := ∑ y ∈ S.filter (v <+: ·), dpow (d - 1) ((1 - lam) * ((y.length - v.length : ℕ) : ℝ))
          have hSumY_nn : 0 ≤ SumY := sum_nonneg fun _ _ => SC.Proj.dpow_nonneg _ _
          have hSumS_le : ∑ y ∈ S.filter (v <+: ·), dpow (d - 1) ((1 - lam) * (unionLenFrom v [v ++ s, y] : ℝ)) ≤
              (d : ℝ) ^ Lblk * SumY := by
            -- Actually `unionLenFrom v [v ++ s, y] ≥ y.length - v.length` ALWAYS (so `dpow` is `≤ SumY`, even without `d^Lblk`!)
            refine (Finset.sum_le_sum fun y _ => dpow_mono_le hd' (mul_le_mul_of_nonneg_left ?_ (by linarith))).trans
              (le_mul_of_one_le_left hSumY_nn hdp_L_ge1)
            rw [unionLenFrom_pair_drop]; unfold unionLen
            simp only [List.foldr_cons, List.foldr_nil, Finset.union_empty]
            have : (routeE (y.drop v.length)).card ≤ (routeE s ∪ routeE (y.drop v.length)).card :=
              Finset.card_le_card Finset.subset_union_right
            rw [routeE_card, List.length_drop] at this; exact_mod_cast this
          have hA_mix' : ‖(blkA (𝕜 := ℂ) Lblk t₁ τ s - blkA (𝕜 := ℂ) Lblk t₀ τ s) -
              (blkA (𝕜 := ℂ) Lblk u₁ τ s - blkA (𝕜 := ℂ) Lblk u₀ τ s)‖ ≤ CmixA hd ε * SumU := by
            refine hA_mix.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ =>
              dpow_mono_le hd' (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_add_left _ Lblk) (by linarith))) (CmixA_nonneg hd ε h))
          set Dg : ℝ := dpow (d - 1) ((1 - lam / 2) * ((γ.length - v.length : ℕ) : ℝ))
          have hDg_SumY : Dg * SumY ≤ SumU := by
            unfold Dg SumY SumU; rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun y _ => ?_
            have h1 : dpow (d - 1) ((1 - lam / 2) * ((γ.length - v.length : ℕ) : ℝ)) ≤
                dpow (d - 1) ((1 - lam) * ((γ.length - v.length : ℕ) : ℝ)) :=
              dpow_mono_le hd' (by nlinarith only [hlam0, Nat.cast_nonneg (α := ℝ) (γ.length - v.length)])
            calc _ ≤ dpow (d - 1) ((1 - lam) * ((γ.length - v.length : ℕ) : ℝ)) *
                  dpow (d - 1) ((1 - lam) * ((y.length - v.length : ℕ) : ℝ)) :=
                  mul_le_mul_of_nonneg_right h1 (SC.Proj.dpow_nonneg _ _)
              _ = dpow (d - 1) ((1 - lam) * (((γ.length - v.length) + (y.length - v.length) : ℕ) : ℝ)) := by
                  rw [← dpow_add_eq]; congr 1; push_cast; ring
              _ ≤ dpow (d - 1) ((1 - lam) * (unionLenFrom v [γ, y] : ℝ)) :=
                  dpow_mono_le hd' (mul_le_mul_of_nonneg_left (by exact_mod_cast unionLenFrom_le_sub_add_sub) (by linarith))
          have hQA : QuadBound 1 (1728 * s₀ * (d : ℝ) ^ Lblk * SumY) (CflipA hd ε * Dg) (CmixA hd ε * SumU)
              (blkA (𝕜 := ℂ) Lblk t₁ τ s) (blkA (𝕜 := ℂ) Lblk t₀ τ s)
              (blkA (𝕜 := ℂ) Lblk u₁ τ s) (blkA (𝕜 := ℂ) Lblk u₀ τ s) :=
            ⟨zero_le_one, by positivity, mul_nonneg (CflipA_nonneg hd ε h) (SC.Proj.dpow_nonneg _ _),
             mul_nonneg (CmixA_nonneg hd ε h) hSumU_nn,
             (hA_le1 s hsm).1, (hA_le1 s hsm).2.1, (hA_le1 s hsm).2.2.1, (hA_le1 s hsm).2.2.2,
             hA_diff1.trans (by
               calc _ ≤ 1728 * s₀ * ((d : ℝ) ^ Lblk * SumY) := mul_le_mul_of_nonneg_left hSumS_le (by positivity)
                 _ = _ := by ring),
             hA_diff0.trans (by
               calc _ ≤ 1728 * s₀ * ((d : ℝ) ^ Lblk * SumY) := mul_le_mul_of_nonneg_left hSumS_le (by positivity)
                 _ = _ := by ring),
             (hdA_flip s hsm).1, (hdA_flip s hsm).2, hA_mix'⟩
          -- `QuadBound` for `t s` / `u s`:
          have hEv_s : P8.energy lam S (v ++ s) ≤ (d : ℝ) ^ Lblk * SumY := by
            unfold SumY; rw [Finset.mul_sum]; unfold P8.energy
            have hsub : S.filter (v ++ s <+: ·) ⊆ S.filter (v <+: ·) := fun y hy => by
              obtain ⟨hyS, hyp⟩ := Finset.mem_filter.mp hy
              exact Finset.mem_filter.mpr ⟨hyS, (List.prefix_append v s).trans hyp⟩
            refine (Finset.sum_le_sum fun y _ => ?_).trans
              (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => mul_nonneg (by positivity) (SC.Proj.dpow_nonneg _ _))
            have hle : y.length - v.length ≤ (y.length - (v ++ s).length) + Lblk := by rw [List.length_append, hsl]; omega
            have hdp : ((d - 1 + 1 : ℕ) : ℝ) ^ (-(1 - lam) * ((y.length - (v ++ s).length : ℕ) : ℝ)) =
                dpow (d - 1) ((1 - lam) * ((y.length - (v ++ s).length : ℕ) : ℝ)) := by unfold dpow; congr 1; ring
            rw [hdp]; unfold dpow; rw [hcastR, ← Real.rpow_natCast (d : ℝ) Lblk, ← Real.rpow_add hd0]
            apply Real.rpow_le_rpow_of_exponent_le (by linarith)
            have hleR : ((y.length - v.length : ℕ) : ℝ) ≤ ((y.length - (v ++ s).length : ℕ) : ℝ) + (Lblk : ℝ) := by exact_mod_cast hle
            nlinarith only [hleR, hlam0, hlam1]
          have ht_E1 : ‖t₁ s - u₁ s‖ ≤ (9 * s₀ / (d : ℝ)) * (d : ℝ) ^ Lblk * SumY := by
            have h1 := (hball1.2.2 0 s (by omega)).2.2; simp only [fullV, List.append_nil] at h1
            exact h1.trans (by calc _ ≤ (9 * s₀ / (d : ℝ)) * ((d : ℝ) ^ Lblk * SumY) := mul_le_mul_of_nonneg_left hEv_s (by positivity)
              _ = _ := by ring)
          have ht_E0 : ‖t₀ s - u₀ s‖ ≤ (9 * s₀ / (d : ℝ)) * (d : ℝ) ^ Lblk * SumY := by
            have h0 := (hball0.2.2 0 s (by omega)).2.2; simp only [fullV, List.append_nil] at h0
            exact h0.trans (by calc _ ≤ (9 * s₀ / (d : ℝ)) * ((d : ℝ) ^ Lblk * SumY) := mul_le_mul_of_nonneg_left hEv_s (by positivity)
              _ = _ := by ring)
          have ht_M : ‖(t₁ s - t₀ s) - (u₁ s - u₀ s)‖ ≤ CmixF hd ε * (d : ℝ) ^ Lblk * SumU := by
            by_cases hvs : v ++ s <+: γ
            · have hm := hmix_f.2 0 s (by omega) hvs; simp only [fullV, List.append_nil] at hm
              refine hm.trans ?_
              have hsub : S.filter (v ++ s <+: ·) ⊆ S.filter (v <+: ·) := fun y hy => by
                obtain ⟨hyS, hyp⟩ := Finset.mem_filter.mp hy
                exact Finset.mem_filter.mpr ⟨hyS, (List.prefix_append v s).trans hyp⟩
              have hsum : ∑ y ∈ S.filter (v ++ s <+: ·), dpow (d - 1) ((1 - lam) * (unionLenFrom (v ++ s) [γ, y] : ℝ)) ≤
                  (d : ℝ) ^ Lblk * SumU := by
                unfold SumU; rw [Finset.mul_sum]
                refine (Finset.sum_le_sum fun y hy => ?_).trans
                  (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => mul_nonneg (by positivity) (SC.Proj.dpow_nonneg _ _))
                have hsy := (Finset.mem_filter.mp hy).2
                have hvy := (List.prefix_append v s).trans hsy
                have hlen1 := length_add_unionLenFrom_eq hvs hsy
                have hlen2 := length_add_unionLenFrom_eq hvγ hvy
                have hle : unionLenFrom v [γ, y] ≤ unionLenFrom (v ++ s) [γ, y] + Lblk := by
                  rw [List.length_append, hsl] at hlen1; omega
                unfold dpow; rw [hcastR, ← Real.rpow_natCast (d : ℝ) Lblk, ← Real.rpow_add hd0]
                apply Real.rpow_le_rpow_of_exponent_le (by linarith)
                have hleR : (unionLenFrom v [γ, y] : ℝ) ≤ (unionLenFrom (v ++ s) [γ, y] : ℝ) + (Lblk : ℝ) := by exact_mod_cast hle
                nlinarith only [hleR, hlam0, hlam1]
              calc _ ≤ CmixF hd ε * ((d : ℝ) ^ Lblk * SumU) := mul_le_mul_of_nonneg_left hsum (CmixF_nonneg hd ε h)
                _ = _ := by ring
            · have hf := (hflip.2 0 s (by omega)).1 hvs; simp only [fullV, List.append_nil] at hf
              dsimp only [t₁, t₀, u₁, u₀]
              rw [hf.1, hf.2, sub_self, sub_self, sub_self, norm_zero]
              exact mul_nonneg (mul_nonneg (CmixF_nonneg hd ε h) (by positivity)) hSumU_nn
          have hb1s := hball1.2.2 0 s (by omega); simp only [fullV, List.append_nil] at hb1s
          have hb0s := hball0.2.2 0 s (by omega); simp only [fullV, List.append_nil] at hb0s
          have hQt : QuadBound 1 ((9 * s₀ / (d : ℝ)) * (d : ℝ) ^ Lblk * SumY)
              ((10 * s₀ / (d : ℝ)) * (d : ℝ) ^ (Lblk + Blast) * Dg)
              (CmixF hd ε * (d : ℝ) ^ Lblk * SumU) (t₁ s) (t₀ s) (u₁ s) (u₀ s) :=
            ⟨zero_le_one, by positivity, mul_nonneg (by positivity) (SC.Proj.dpow_nonneg _ _),
             mul_nonneg (mul_nonneg (CmixF_nonneg hd ε h) (by positivity)) hSumU_nn,
             hball_norm_le1 _ hb1s.1, hball_norm_le1 _ hb0s.1,
             hball_norm_le1 _ (h4le5 _ hb1s.2.1), hball_norm_le1 _ (h4le5 _ hb0s.2.1),
             ht_E1, ht_E0, (hflip_s s hsm).1, (hflip_s s hsm).2, ht_M⟩
          set c1 : ℂ := 1 - bK (parS false (blkSpin Lblk τ I.1) s)
          set c2 : ℂ := bK (τ s)
          have hc1 : ‖c1‖ ≤ 1 := h1b_le (parS false (blkSpin Lblk τ I.1) s)
          have hc2 : ‖c2‖ ≤ 1 := hbK_le (τ s)
          have hQg : QuadBound 2 ((9 * s₀ / (d : ℝ)) * (d : ℝ) ^ Lblk * SumY)
              ((10 * s₀ / (d : ℝ)) * (d : ℝ) ^ (Lblk + Blast) * Dg)
              (CmixF hd ε * (d : ℝ) ^ Lblk * SumU)
              (t₁ s * c1 - c2) (t₀ s * c1 - c2) (u₁ s * c1 - c2) (u₀ s * c1 - c2) := by
            have h1 : QuadBound 2 ((9 * s₀ / (d : ℝ)) * (d : ℝ) ^ Lblk * SumY)
                ((10 * s₀ / (d : ℝ)) * (d : ℝ) ^ (Lblk + Blast) * Dg)
                (CmixF hd ε * (d : ℝ) ^ Lblk * SumU)
                (c1 * t₁ s - c2) (c1 * t₀ s - c2) (c1 * u₁ s - c2) (c1 * u₀ s - c2) :=
              ((hQt.smul c1).sub (QuadBound.const c2)).weaken
                (by linarith)
                (by rw [add_zero]; exact mul_le_of_le_one_left (by positivity) hc1)
                (by rw [add_zero]; exact mul_le_of_le_one_left (mul_nonneg (by positivity) (SC.Proj.dpow_nonneg _ _)) hc1)
                (by rw [add_zero]; exact mul_le_of_le_one_left (mul_nonneg (mul_nonneg (CmixF_nonneg hd ε h) (by positivity)) hSumU_nn) hc1)
            simpa only [mul_comm c1] using h1
          have hQprod := (hQA.mul hQg).hM
          refine hQprod.trans ?_
          have h1 : 2 * (CmixA hd ε * SumU) ≤ 2 * CmixA hd ε * (d : ℝ) ^ Lblk * SumU := by
            calc _ = 2 * CmixA hd ε * 1 * SumU := by ring
              _ ≤ 2 * CmixA hd ε * (d : ℝ) ^ Lblk * SumU :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdp_L_ge1 (by linarith [CmixA_nonneg hd ε h])) hSumU_nn
          have h2 : 1 * (CmixF hd ε * (d : ℝ) ^ Lblk * SumU) ≤ CmixF hd ε * (d : ℝ) ^ Lblk * (d : ℝ) ^ Lblk * SumU := by
            calc _ = CmixF hd ε * (d : ℝ) ^ Lblk * 1 * SumU := by ring
              _ ≤ CmixF hd ε * (d : ℝ) ^ Lblk * (d : ℝ) ^ Lblk * SumU :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdp_L_ge1 (mul_nonneg (CmixF_nonneg hd ε h) (by positivity))) hSumU_nn
          have h3 : (CflipA hd ε * Dg) * ((9 * s₀ / (d : ℝ)) * (d : ℝ) ^ Lblk * SumY) ≤
              2 * CflipA hd ε * (9 * s₀ / (d : ℝ)) * (d : ℝ) ^ Lblk * (d : ℝ) ^ Lblk * SumU := by
            calc _ = CflipA hd ε * (9 * s₀ / (d : ℝ)) * (d : ℝ) ^ Lblk * (Dg * SumY) := by ring
              _ ≤ CflipA hd ε * (9 * s₀ / (d : ℝ)) * (d : ℝ) ^ Lblk * SumU :=
                  mul_le_mul_of_nonneg_left hDg_SumY (mul_nonneg (mul_nonneg (CflipA_nonneg hd ε h) (by positivity)) (by positivity))
              _ ≤ 2 * CflipA hd ε * (9 * s₀ / (d : ℝ)) * (d : ℝ) ^ Lblk * (d : ℝ) ^ Lblk * SumU := by
                  have hnn : 0 ≤ CflipA hd ε * (9 * s₀ / (d : ℝ)) * (d : ℝ) ^ Lblk * SumU :=
                    mul_nonneg (mul_nonneg (mul_nonneg (CflipA_nonneg hd ε h) (by positivity)) (by positivity)) hSumU_nn
                  have h2d : (1 : ℝ) ≤ 2 * (d : ℝ) ^ Lblk := by linarith
                  calc _ = 1 * (CflipA hd ε * (9 * s₀ / (d : ℝ)) * (d : ℝ) ^ Lblk * SumU) := by ring
                    _ ≤ (2 * (d : ℝ) ^ Lblk) * (CflipA hd ε * (9 * s₀ / (d : ℝ)) * (d : ℝ) ^ Lblk * SumU) :=
                        mul_le_mul_of_nonneg_right h2d hnn
                    _ = _ := by ring
          have h4 : (1728 * s₀ * (d : ℝ) ^ Lblk * SumY) * ((10 * s₀ / (d : ℝ)) * (d : ℝ) ^ (Lblk + Blast) * Dg) ≤
              2 * (1728 * s₀) * ((10 * s₀ / (d : ℝ)) * (d : ℝ) ^ (Lblk + Blast)) * (d : ℝ) ^ Lblk * SumU := by
            calc _ = (1728 * s₀) * ((10 * s₀ / (d : ℝ)) * (d : ℝ) ^ (Lblk + Blast)) * (d : ℝ) ^ Lblk * (Dg * SumY) := by ring
              _ ≤ (1728 * s₀) * ((10 * s₀ / (d : ℝ)) * (d : ℝ) ^ (Lblk + Blast)) * (d : ℝ) ^ Lblk * SumU :=
                  mul_le_mul_of_nonneg_left hDg_SumY (by positivity)
              _ ≤ _ := by linarith [show 0 ≤ (1728 * s₀) * ((10 * s₀ / (d : ℝ)) * (d : ℝ) ^ (Lblk + Blast)) * (d : ℝ) ^ Lblk * SumU by positivity]
          linarith
        have hsum_m : ‖∑ s ∈ leaves (PTree.full Lblk : PTree (d - 1)),
            ((blkA (𝕜 := ℂ) Lblk t₁ τ s * (t₁ s * (1 - bK (parS false (blkSpin Lblk τ I.1) s)) - bK (τ s)) -
              blkA (𝕜 := ℂ) Lblk t₀ τ s * (t₀ s * (1 - bK (parS false (blkSpin Lblk τ I.1) s)) - bK (τ s))) -
             (blkA (𝕜 := ℂ) Lblk u₁ τ s * (u₁ s * (1 - bK (parS false (blkSpin Lblk τ I.1) s)) - bK (τ s)) -
              blkA (𝕜 := ℂ) Lblk u₀ τ s * (u₀ s * (1 - bK (parS false (blkSpin Lblk τ I.1) s)) - bK (τ s))))‖ ≤
            (d : ℝ) ^ Lblk * (2 * CmixA hd ε + CmixF hd ε * (d : ℝ) ^ Lblk +
              2 * CflipA hd ε * (9 * s₀ / (d : ℝ)) * (d : ℝ) ^ Lblk +
              2 * (1728 * s₀) * ((10 * s₀ / (d : ℝ)) * (d : ℝ) ^ (Lblk + Blast))) *
            (d : ℝ) ^ Lblk * SumU := by
          refine (norm_sum_le _ _).trans ?_
          calc _ ≤ ∑ _s ∈ leaves (PTree.full Lblk : PTree (d - 1)),
                ((2 * CmixA hd ε + CmixF hd ε * (d : ℝ) ^ Lblk +
                  2 * CflipA hd ε * (9 * s₀ / (d : ℝ)) * (d : ℝ) ^ Lblk +
                  2 * (1728 * s₀) * ((10 * s₀ / (d : ℝ)) * (d : ℝ) ^ (Lblk + Blast))) *
                (d : ℝ) ^ Lblk * SumU) := Finset.sum_le_sum hterm_s
            _ = _ := by rw [Finset.sum_const, hcard_leaves, nsmul_eq_mul]; push_cast; ring
        calc _ ≤ _ := add_le_add hfv_m' hsum_m
          _ = _ := by ring
      calc _ ≤ 2 * poisMax hd ε * ((CmixF hd ε + (d : ℝ) ^ Lblk * (2 * CmixA hd ε + CmixF hd ε * (d : ℝ) ^ Lblk +
                2 * CflipA hd ε * (9 * s₀ / (d : ℝ)) * (d : ℝ) ^ Lblk +
                2 * (1728 * s₀) * ((10 * s₀ / (d : ℝ)) * (d : ℝ) ^ (Lblk + Blast)))) *
              (d : ℝ) ^ Lblk * SumU) :=
            mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (by
              have := CmixF_nonneg hd ε h; have := CmixA_nonneg hd ε h; have := CflipA_nonneg hd ε h; positivity)).mpr hW_mix)
              (by linarith [poisMax_nonneg hd ε])
        _ = CmixBC hd ε * SumU := by unfold CmixBC; ring

end BlockNablaQ

end CritFPTAS.CA1V2J.P16.altAgyR2
end
