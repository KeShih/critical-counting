import CritFPTAS.SCPositiveBasic

/-!
# SC-POSITIVE node `[F5]` from `[EXT-SUP]` and DART-ENERGY (sorry-free)

Design report: `formalization/reports/SCPOSITIVE-design.md` §5. Proves
`f5_proof : PosExtSupStmt d → PosF5Stmt d`. Source (positive.md (F5)): "Then
`u+cu³ ≤ C b_head+(Nu^q)^{1/q}` by forgetting the exclusions of the first step. Consequently
`𝓔(f)+Σmf²+Σf⁴ ≤ CM` … This proves (F5) for the maximum. Adding `b` costs `CΣb² ≤ CM`."

Proof: `SCGen.dart_energy` (DART-ENERGY, root, M-7) at the source `C₄ b` and the dart values
`extDart` (bounded and a supersolution by `[EXT-SUP]`) gives the bound for `g = max_a u_a`; then
`f = b + g`: `𝓔(b+g) ≤ 2𝓔(b) + 2𝓔(g)`, `𝓔(b) ≤ 2Σb²`, `(b+g)⁴ ≤ 8b⁴ + 8g⁴`, `b⁴ ≤ b²` (`b ≤ 1`),
and `Σb², Σbg ≤ M = Σ b(b+g)`.

Reused: `SCGen.dart_energy`, `SCGen.energyP0_eq`, `SCGen.sum_nbr_swap`, `SCGen.degDefect`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCPositive

open Finset

section aux

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- `𝓔(f) ≤ 2 Σ f²` (copy of the TRANSPORT-A consumer-check lemma `energy_le_two`). -/
lemma energyP0_le_two_f5 (hdeg : ∀ v, G.degree v ≤ d + 1) (f : V → ℝ) :
    SCGen.energyP0 G d f ≤ 2 * ∑ x, f x ^ 2 := by
  rw [SCGen.energyP0_eq]
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have e1 : ∀ x, ∑ y ∈ G.neighborFinset x, f x ^ 2 / ((d : ℝ) + 1) =
      (G.degree x : ℝ) * (f x ^ 2 / ((d : ℝ) + 1)) := by
    intro x; rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
  have e2 : ∑ x, ∑ y ∈ G.neighborFinset x, f y ^ 2 / ((d : ℝ) + 1) =
      ∑ y, (G.degree y : ℝ) * (f y ^ 2 / ((d : ℝ) + 1)) := by
    rw [SCGen.sum_nbr_swap G (fun _ y => f y ^ 2 / ((d : ℝ) + 1))]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
  have e3 : ∀ x, (G.degree x : ℝ) * (f x ^ 2 / ((d : ℝ) + 1)) ≤ f x ^ 2 := by
    intro x
    have hx : (G.degree x : ℝ) ≤ d + 1 := by exact_mod_cast hdeg x
    rw [mul_div_assoc', div_le_iff₀ hd1]
    nlinarith [sq_nonneg (f x)]
  have hpt : ∀ x y : V, (f x - f y) ^ 2 / (2 * ((d : ℝ) + 1)) ≤
      f x ^ 2 / ((d : ℝ) + 1) + f y ^ 2 / ((d : ℝ) + 1) := by
    intro x y
    have h : (f x - f y) ^ 2 ≤ 2 * (f x ^ 2 + f y ^ 2) := by nlinarith [sq_nonneg (f x + f y)]
    calc (f x - f y) ^ 2 / (2 * ((d : ℝ) + 1)) ≤ 2 * (f x ^ 2 + f y ^ 2) / (2 * ((d : ℝ) + 1)) :=
          div_le_div_of_nonneg_right h (by positivity)
      _ = f x ^ 2 / ((d : ℝ) + 1) + f y ^ 2 / ((d : ℝ) + 1) := by field_simp
  calc ∑ x, ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2 / (2 * ((d : ℝ) + 1))
      ≤ ∑ x, ∑ y ∈ G.neighborFinset x, (f x ^ 2 / ((d : ℝ) + 1) + f y ^ 2 / ((d : ℝ) + 1)) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpt x y
    _ = ∑ x, ∑ y ∈ G.neighborFinset x, f x ^ 2 / ((d : ℝ) + 1) +
          ∑ x, ∑ y ∈ G.neighborFinset x, f y ^ 2 / ((d : ℝ) + 1) := by
        simp only [Finset.sum_add_distrib]
    _ = ∑ x, (G.degree x : ℝ) * (f x ^ 2 / ((d : ℝ) + 1)) +
          ∑ y, (G.degree y : ℝ) * (f y ^ 2 / ((d : ℝ) + 1)) := by
        rw [Finset.sum_congr rfl fun x _ => e1 x, e2]
    _ ≤ ∑ x, f x ^ 2 + ∑ x, f x ^ 2 :=
        add_le_add (Finset.sum_le_sum fun x _ => e3 x) (Finset.sum_le_sum fun x _ => e3 x)
    _ = 2 * ∑ x, f x ^ 2 := by ring

/-- `𝓔(f+g) ≤ 2𝓔(f) + 2𝓔(g)`. -/
lemma energyP0_add_le (f g : V → ℝ) :
    SCGen.energyP0 G d (fun x => f x + g x) ≤ 2 * SCGen.energyP0 G d f + 2 * SCGen.energyP0 G d g := by
  rw [SCGen.energyP0_eq, SCGen.energyP0_eq, SCGen.energyP0_eq, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  have hpos : (0 : ℝ) < 2 * ((d : ℝ) + 1) := by positivity
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_le_div_iff_of_pos_right hpos]
  nlinarith [sq_nonneg ((f x - f y) - (g x - g y))]

end aux

/-- **[F5] from [EXT-SUP]** (positive.md (F5), quoted in the module docstring). -/
theorem f5_proof {d : ℕ} (hd : 2 ≤ d) (h_ES : PosExtSupStmt d) : PosF5Stmt d := by
  intro q c C₄ hq1 hq2 hc hC₄
  obtain ⟨U₀, hU₀, HE⟩ := h_ES q c C₄ hq1 hq2 hc hC₄
  obtain ⟨CD, hCD, HD⟩ := SCGen.dart_energy.{0} d hd hq1 hq2 hc hU₀
  refine ⟨14 + 8 * CD * C₄, by positivity, fun V _ _ G _ hdeg b hb => ?_⟩
  obtain ⟨hbd, hsup⟩ := HE V G hdeg b hb
  have hb0 : ∀ x, 0 ≤ b x := fun x => (hb x).1
  have hDE := HD G hdeg (extDart G d q c C₄ b) (fun v => C₄ * b v)
    (fun v => mul_nonneg hC₄ (hb0 v)) hbd hsup
  set g := SCGen.inMax G (extDart G d q c C₄ b) with hg
  have hg0 : ∀ v, 0 ≤ g v := fun v => inMax_extDart_nonneg G d q c C₄ b v
  have hf : ∀ v, fPos G d q c C₄ b v = b v + g v := fun v => rfl
  have hfun : fPos G d q c C₄ b = fun v => b v + g v := rfl
  have hM : mPos G d q c C₄ b = ∑ v, b v ^ 2 + ∑ v, b v * g v := by
    unfold mPos; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by rw [hf]; ring
  have hm : ∀ v, 0 ≤ SCGen.degDefect G d v ∧ SCGen.degDefect G d v ≤ 1 := by
    intro v
    refine ⟨degDefect_nonneg G d hdeg v, ?_⟩
    unfold SCGen.degDefect
    have : (0 : ℝ) ≤ (G.degree v : ℝ) / ((d : ℝ) + 1) := by positivity
    linarith
  have hEg := energyP0_nonneg G d g
  have hmg : 0 ≤ ∑ v, SCGen.degDefect G d v * g v ^ 2 :=
    Finset.sum_nonneg fun v _ => mul_nonneg (hm v).1 (sq_nonneg _)
  have hg4 : 0 ≤ ∑ v, g v ^ 4 := Finset.sum_nonneg fun v _ => by positivity
  have hbg : 0 ≤ ∑ v, b v * g v := Finset.sum_nonneg fun v _ => mul_nonneg (hb0 v) (hg0 v)
  have hb2 : 0 ≤ ∑ v, b v ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
  -- the three pieces of the left side
  have h1 : SCGen.energyP0 G d (fPos G d q c C₄ b) ≤ 4 * ∑ v, b v ^ 2 + 2 * SCGen.energyP0 G d g := by
    rw [hfun]
    have := energyP0_add_le G d b g
    have := energyP0_le_two_f5 G d hdeg b
    linarith
  have h2 : ∑ v, SCGen.degDefect G d v * fPos G d q c C₄ b v ^ 2 ≤
      2 * ∑ v, b v ^ 2 + 2 * ∑ v, SCGen.degDefect G d v * g v ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [hf]
    have hm1 := hm v
    have : SCGen.degDefect G d v * b v ^ 2 ≤ b v ^ 2 := by nlinarith [sq_nonneg (b v)]
    nlinarith [sq_nonneg (b v - g v), mul_nonneg hm1.1 (sq_nonneg (b v - g v))]
  have h3 : ∑ v, fPos G d q c C₄ b v ^ 4 ≤ 8 * ∑ v, b v ^ 2 + 8 * ∑ v, g v ^ 4 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [hf]
    have hb1 := hb v
    have hb4 : b v ^ 4 ≤ b v ^ 2 := by
      have : b v ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (b v)]
    have hconv : (b v + g v) ^ 4 ≤ 8 * b v ^ 4 + 8 * g v ^ 4 := by
      nlinarith [sq_nonneg (b v - g v), sq_nonneg (b v + g v), sq_nonneg (b v ^ 2 - g v ^ 2),
        mul_nonneg (hb0 v) (hg0 v), sq_nonneg (b v * g v)]
    linarith
  have hsum : ∑ v, C₄ * b v * g v = C₄ * ∑ v, b v * g v := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
  have hDE' : SCGen.energyP0 G d g + ∑ v, SCGen.degDefect G d v * g v ^ 2 + ∑ v, g v ^ 4 ≤
      CD * (C₄ * ∑ v, b v * g v) := by
    rw [← hsum]; exact hDE
  rw [hM]
  calc SCGen.energyP0 G d (fPos G d q c C₄ b) + ∑ v, SCGen.degDefect G d v * fPos G d q c C₄ b v ^ 2 +
        ∑ v, fPos G d q c C₄ b v ^ 4
      ≤ 14 * ∑ v, b v ^ 2 + 8 * (SCGen.energyP0 G d g + ∑ v, SCGen.degDefect G d v * g v ^ 2 +
          ∑ v, g v ^ 4) := by linarith
    _ ≤ 14 * ∑ v, b v ^ 2 + 8 * (CD * (C₄ * ∑ v, b v * g v)) := by linarith
    _ ≤ (14 + 8 * CD * C₄) * (∑ v, b v ^ 2 + ∑ v, b v * g v) := by
        nlinarith [mul_nonneg (mul_nonneg hCD.le hC₄) hb2, mul_nonneg (mul_nonneg hCD.le hC₄) hbg]

end CritFPTAS.SCPositive
