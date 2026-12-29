import CritFPTAS.SCInterpBasic
import CritFPTAS.SCGenAPI
import CritFPTAS.ScaleTaylor
import CritFPTAS.ScaleDampLemmas
import CritFPTAS.AHULocal

/-!
# SC-INTERP node `i4_soft` ([I4]): real moment on the soft rectangle

Frozen statement: `CritFPTAS/SCInterpNodes.lean:77`; source: `proof/interpolation.md:31–91`,
`paper/parts/priority.tex` §2 (`lem:realcriterion`, `cor:real`).
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCInterp
namespace N

open Finset AH

variable {d : ℕ}

/-! ## §1. Quadrature moments, soft rectangle, and the (I3) criterion at `b = 3` -/

section QuadRect

private lemma quad_pos_m {m : ℕ} (Qd : Quadrature d m) : 0 < m := by
  by_contra h
  have hm : m = 0 := by omega
  subst hm
  have h0 := Qd.exact 0 (Nat.zero_le _)
  simp at h0

private lemma quad_moments {m : ℕ} (Qd : Quadrature d m) :
    (∑ l : Fin m, Qd.mass l = 1) ∧
    (∑ l : Fin m, Qd.mass l * Qd.node l = 1 / 2) ∧
    (∑ l : Fin m, Qd.mass l * Qd.node l ^ 2 = 1 / 3) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using Qd.exact 0 (Nat.zero_le _)
  · have h1 := Qd.exact 1 (by omega)
    norm_num at h1
    exact h1
  · have h2 := Qd.exact 2 (le_max_left 2 (d - 1))
    norm_num at h2
    exact h2

private lemma quad_var {m : ℕ} (Qd : Quadrature d m) :
    (∑ l : Fin m, Qd.mass l * (Qd.node l - 1 / 2) = 0) ∧
    (∑ l : Fin m, Qd.mass l * (Qd.node l - 1 / 2) ^ 2 = 1 / 12) ∧
    (∑ l : Fin m, Qd.mass l * (Qd.node l * (1 - Qd.node l)) = 1 / 6) := by
  obtain ⟨h0, h1, h2⟩ := quad_moments Qd
  refine ⟨?_, ?_, ?_⟩
  · have : ∑ l : Fin m, Qd.mass l * (Qd.node l - 1 / 2) =
        (∑ l : Fin m, Qd.mass l * Qd.node l) - (1 / 2) * ∑ l : Fin m, Qd.mass l := by
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun l _ => by ring
    rw [this, h1, h0]; ring
  · have : ∑ l : Fin m, Qd.mass l * (Qd.node l - 1 / 2) ^ 2 =
        (∑ l : Fin m, Qd.mass l * Qd.node l ^ 2) - (∑ l : Fin m, Qd.mass l * Qd.node l) +
          (1 / 4) * ∑ l : Fin m, Qd.mass l := by
      rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun l _ => by ring
    rw [this, h2, h1, h0]; ring
  · have : ∑ l : Fin m, Qd.mass l * (Qd.node l * (1 - Qd.node l)) =
        (∑ l : Fin m, Qd.mass l * Qd.node l) - ∑ l : Fin m, Qd.mass l * Qd.node l ^ 2 := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun l _ => by ring
    rw [this, h1, h2]; ring

private lemma quad_margin {m : ℕ} (Qd : Quadrature d m) :
    ∃ δQ : ℝ, 0 < δQ ∧ ∀ l : Fin m, δQ ≤ Qd.node l ∧ Qd.node l ≤ 1 - δQ := by
  have hm : 0 < m := quad_pos_m Qd
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, mem_univ _⟩
  let δQ := Finset.univ.inf' hne (fun l => min (Qd.node l) (1 - Qd.node l))
  refine ⟨δQ, ?_, fun l => ?_⟩
  · rw [Finset.lt_inf'_iff]
    intro l _
    exact lt_min (Qd.node_mem l).1 (by linarith [(Qd.node_mem l).2])
  · have hle : δQ ≤ min (Qd.node l) (1 - Qd.node l) := Finset.inf'_le _ (mem_univ l)
    exact ⟨le_trans hle (min_le_left _ _), by linarith [le_trans hle (min_le_right _ _)]⟩

/-- `Q(m) = ((d-1)/2)(1 + (d-3)m + 2m²)` (`priority.tex` §2.2). -/
private def i4Q (d : ℕ) (m : ℝ) : ℝ :=
  ((d : ℝ) - 1) / 2 * (1 + ((d : ℝ) - 3) * m + 2 * m ^ 2)

/-- Mean incoming label `m(x) = p₀ + x(1/2 - p₀)`. -/
private def i4m (d : ℕ) (x : ℝ) : ℝ := p0 d + x * (1 / 2 - p0 d)

/-- `B(x, y, τ) = (d-1)(x²/12 + y²/6 + τ²)`. -/
private def i4B (d : ℕ) (x y τ : ℝ) : ℝ :=
  ((d : ℝ) - 1) * (x ^ 2 / 12 + y ^ 2 / 6 + τ ^ 2)

/-- `V₀(x, y, τ) = (d-1)((d-1)x²/12 + y²/6 + τ²)`. -/
private def i4V0 (d : ℕ) (x y τ : ℝ) : ℝ :=
  ((d : ℝ) - 1) * (((d : ℝ) - 1) * x ^ 2 / 12 + y ^ 2 / 6 + τ ^ 2)

/-- Segment criterion at `b = 3`, `y = τ = 0`, `x ∈ [0, 1]`: `Q(m(x)) + B - 3 V₀ ≥ (d-1)/3`. -/
private lemma i4_criterion_seg (hd : 2 ≤ d) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ((d : ℝ) - 1) / 3 ≤ i4Q d (i4m d x) + i4B d x 0 0 - 3 * i4V0 d x 0 0 := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  set m := i4m d x with hmdef
  have heq : i4Q d m + i4B d x 0 0 - 3 * i4V0 d x 0 0 =
      ((d : ℝ) - 1) / 12 * (6 + 6 * ((d : ℝ) - 3) * m + 12 * m ^ 2 - (3 * (d : ℝ) - 4) * x ^ 2) := by
    unfold i4Q i4B i4V0; ring
  rw [heq]
  suffices h : 4 ≤ 6 + 6 * ((d : ℝ) - 3) * m + 12 * m ^ 2 - (3 * (d : ℝ) - 4) * x ^ 2 by nlinarith
  rcases eq_or_lt_of_le hd with rfl | hd3
  · have hm2 : m = 1 / 3 + x / 6 := by
      rw [hmdef, i4m, p0]; norm_num; ring
    rw [hm2]; norm_num
    nlinarith [sq_nonneg (x - 1)]
  · have hd3' : (3 : ℝ) ≤ d := by exact_mod_cast (by omega : 3 ≤ d)
    have hp0 : 0 < p0 d := by unfold p0; positivity
    have hmx : x / 2 ≤ m := by
      rw [hmdef, i4m]
      have : (1 - x) * p0 d ≥ 0 := mul_nonneg (by linarith) hp0.le
      linarith
    have h1 : 3 * ((d : ℝ) - 3) * x ≤ 6 * ((d : ℝ) - 3) * m := by
      have : 0 ≤ (d : ℝ) - 3 := by linarith
      nlinarith
    have h2 : 3 * x ^ 2 ≤ 12 * m ^ 2 := by nlinarith
    have h3 : 0 ≤ (3 * (d : ℝ) - 7) * x * (1 - x) :=
      mul_nonneg (mul_nonneg (by linarith) hx0) (by linarith)
    linarith

/-- Parameters `(δ₀, c₀, τ₀)` for the soft rectangle: all labels stay in `[δ₀, 1 - δ₀]` and
the `(I3)` criterion at `b = 3` holds with margin `≥ 1 / 6`. -/
private lemma i4_rect_params (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) :
    ∃ δ₀ c₀ τ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 4 ∧ 0 < c₀ ∧ c₀ ≤ 1 / 4 ∧ 0 < τ₀ ∧ τ₀ ≤ 1 / 4 ∧
      ∀ x y τ : ℝ, -c₀ ≤ x → x ≤ 1 + c₀ → |y| ≤ c₀ → 0 ≤ τ → τ ≤ τ₀ →
        (δ₀ ≤ i4m d x ∧ i4m d x ≤ 1 - δ₀) ∧
        (∀ (l : Fin m) (M ε : Bool),
          δ₀ ≤ p0 d + x * (Qd.node l - p0 d) + y * ((if M then (1 : ℝ) else 0) - Qd.node l) +
            τ * SCProb.sgn ε ∧
          p0 d + x * (Qd.node l - p0 d) + y * ((if M then (1 : ℝ) else 0) - Qd.node l) +
            τ * SCProb.sgn ε ≤ 1 - δ₀) ∧
        1 / 6 ≤ i4Q d (i4m d x) + i4B d x y τ - 3 * i4V0 d x y τ := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨δQ, hδQ, hQmem⟩ := quad_margin Qd
  have hp0_pos : 0 < p0 d := by unfold p0; positivity
  have hp0_le : p0 d ≤ 1 / 3 := by
    unfold p0
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  set δ1 := min (p0 d) δQ with hδ1def
  have hδ1_pos : 0 < δ1 := lt_min hp0_pos hδQ
  have hδ1_le : δ1 ≤ 1 / 3 := (min_le_left _ _).trans hp0_le
  set δ₀ := δ1 / 2 with hδ0def
  have hδ0_pos : 0 < δ₀ := by linarith
  have hδ0_le : δ₀ ≤ 1 / 4 := by linarith
  set c₀ := min (δ₀ / 4) (1 / (60 * ((d : ℝ) + 1) ^ 2)) with hc0def
  set τ₀ := min (δ₀ / 4) (1 / (10 * ((d : ℝ) + 1))) with hτ0def
  have hc0_pos : 0 < c₀ := lt_min (by positivity) (by positivity)
  have hτ0_pos : 0 < τ₀ := lt_min (by positivity) (by positivity)
  have hc0_le1 : c₀ ≤ δ₀ / 4 := min_le_left _ _
  have hc0_le2 : c₀ ≤ 1 / (60 * ((d : ℝ) + 1) ^ 2) := min_le_right _ _
  have hτ0_le1 : τ₀ ≤ δ₀ / 4 := min_le_left _ _
  have hτ0_le2 : τ₀ ≤ 1 / (10 * ((d : ℝ) + 1)) := min_le_right _ _
  have hc0_14 : c₀ ≤ 1 / 4 := by linarith
  have hτ0_14 : τ₀ ≤ 1 / 4 := by linarith
  refine ⟨δ₀, c₀, τ₀, hδ0_pos, hδ0_le, hc0_pos, hc0_14, hτ0_pos, hτ0_14,
    fun x y τ hx1 hx2 hy hτ1 hτ2 => ?_⟩
  set x0 := max 0 (min 1 x) with hx0def
  have hx0_0 : 0 ≤ x0 := le_max_left _ _
  have hx0_1 : x0 ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hxx0 : |x - x0| ≤ c₀ := by
    rw [abs_le]
    rcases le_total x 0 with h | h
    · have : x0 = 0 := by
        rw [hx0def, min_eq_right (by linarith), max_eq_left h]
      rw [this]; constructor <;> linarith
    · rcases le_total x 1 with h' | h'
      · have : x0 = x := by rw [hx0def, min_eq_right h', max_eq_right h]
        rw [this]; constructor <;> linarith
      · have : x0 = 1 := by rw [hx0def, min_eq_left h', max_eq_right zero_le_one]
        rw [this]; constructor <;> linarith
  have hmdiff : |i4m d x - i4m d x0| ≤ c₀ := by
    have he : i4m d x - i4m d x0 = (x - x0) * (1 / 2 - p0 d) := by unfold i4m; ring
    rw [he, abs_mul, abs_of_nonneg (a := 1 / 2 - p0 d) (by linarith only [hp0_le])]
    have h1 : 1 / 2 - p0 d ≤ 1 := by linarith only [hp0_pos]
    calc |x - x0| * (1 / 2 - p0 d) ≤ c₀ * 1 :=
          mul_le_mul hxx0 h1 (by linarith only [hp0_le]) hc0_pos.le
      _ = c₀ := mul_one _
  have hm0_lo : δ1 ≤ i4m d x0 := by
    unfold i4m
    have h1 : δ1 ≤ p0 d := min_le_left _ _
    have h2 : p0 d ≤ 1 / 2 := by linarith only [hp0_le]
    have h3 : 0 ≤ x0 * (1 / 2 - p0 d) := mul_nonneg hx0_0 (by linarith only [h2])
    linarith only [h1, h3]
  have hm0_hi : i4m d x0 ≤ 1 - δ1 := by
    unfold i4m
    have h1 : x0 * (1 / 2 - p0 d) ≤ 1 * (1 / 2 - p0 d) :=
      mul_le_mul_of_nonneg_right hx0_1 (by linarith only [hp0_le])
    linarith only [h1, hδ1_le]
  refine ⟨?_, ?_, ?_⟩
  · have e := abs_le.1 hmdiff
    constructor <;> linarith only [hm0_lo, hm0_hi, e.1, e.2, hc0_le1, hδ0def]
  · intro l M ε
    obtain ⟨hl1, hl2⟩ := hQmem l
    have hbase_lo : δ1 ≤ p0 d + x0 * (Qd.node l - p0 d) := by
      have he : p0 d + x0 * (Qd.node l - p0 d) = (1 - x0) * p0 d + x0 * Qd.node l := by ring
      rw [he]
      have h1 : (1 - x0) * δ1 ≤ (1 - x0) * p0 d :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith only [hx0_1])
      have h2 : x0 * δ1 ≤ x0 * Qd.node l :=
        mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hl1) hx0_0
      linarith only [h1, h2]
    have hbase_hi : p0 d + x0 * (Qd.node l - p0 d) ≤ 1 - δ1 := by
      have he : p0 d + x0 * (Qd.node l - p0 d) = (1 - x0) * p0 d + x0 * Qd.node l := by ring
      rw [he]
      have h1 : (1 - x0) * p0 d ≤ (1 - x0) * (1 - δ1) :=
        mul_le_mul_of_nonneg_left (by linarith only [hp0_le, hδ1_le]) (by linarith only [hx0_1])
      have h2 : x0 * Qd.node l ≤ x0 * (1 - δ1) :=
        mul_le_mul_of_nonneg_left (hl2.trans (by linarith only [min_le_right (p0 d) δQ, hδ1def])) hx0_0
      linarith only [h1, h2]
    have hdiff1 : |(x - x0) * (Qd.node l - p0 d)| ≤ c₀ := by
      rw [abs_mul]
      have h1 : |Qd.node l - p0 d| ≤ 1 :=
        abs_le.2 ⟨by linarith only [(Qd.node_mem l).1, hp0_le],
          by linarith only [(Qd.node_mem l).2, hp0_pos]⟩
      calc |x - x0| * |Qd.node l - p0 d| ≤ c₀ * 1 :=
            mul_le_mul hxx0 h1 (abs_nonneg _) hc0_pos.le
        _ = c₀ := mul_one _
    have hdiff2 : |y * ((if M then (1 : ℝ) else 0) - Qd.node l)| ≤ c₀ := by
      rw [abs_mul]
      have hM : |(if M then (1 : ℝ) else 0) - Qd.node l| ≤ 1 := by
        cases M <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;>
          rw [abs_le] <;> constructor <;> linarith only [(Qd.node_mem l).1, (Qd.node_mem l).2]
      calc |y| * |(if M then (1 : ℝ) else 0) - Qd.node l| ≤ c₀ * 1 :=
            mul_le_mul hy hM (abs_nonneg _) hc0_pos.le
        _ = c₀ := mul_one _
    have hdiff3 : |τ * SCProb.sgn ε| ≤ τ₀ := by
      rw [abs_mul, abs_of_nonneg hτ1]
      have : |SCProb.sgn ε| = 1 := by unfold SCProb.sgn; cases ε <;> norm_num
      rw [this, mul_one]; exact hτ2
    have e1 := abs_le.1 hdiff1
    have e2 := abs_le.1 hdiff2
    have e3 := abs_le.1 hdiff3
    have hrewrite : p0 d + x * (Qd.node l - p0 d) + y * ((if M then (1 : ℝ) else 0) - Qd.node l) +
        τ * SCProb.sgn ε =
        (p0 d + x0 * (Qd.node l - p0 d)) + (x - x0) * (Qd.node l - p0 d) +
          y * ((if M then (1 : ℝ) else 0) - Qd.node l) + τ * SCProb.sgn ε := by ring
    rw [hrewrite]
    constructor <;> linarith only [hbase_lo, hbase_hi, e1.1, e1.2, e2.1, e2.2, e3.1, e3.2,
      hc0_le1, hτ0_le1, hδ0def]
  · have hseg := i4_criterion_seg hd hx0_0 hx0_1
    have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by linarith only [hd2]
    have heq_xy : i4Q d (i4m d x) + i4B d x y τ - 3 * i4V0 d x y τ =
        (i4Q d (i4m d x0) + i4B d x0 0 0 - 3 * i4V0 d x0 0 0) +
        ((i4Q d (i4m d x) - i4Q d (i4m d x0)) +
          ((d : ℝ) - 1) * (1 - 3 * ((d : ℝ) - 1)) / 12 * (x ^ 2 - x0 ^ 2)) -
        2 * ((d : ℝ) - 1) * (y ^ 2 / 6 + τ ^ 2) := by
      unfold i4Q i4B i4V0; ring
    rw [heq_xy]
    have hm_sum : |i4m d x + i4m d x0| ≤ 2 := by
      have e := abs_le.1 hmdiff
      rw [abs_le]
      constructor <;> linarith only [hm0_lo, hm0_hi, e.1, e.2, hc0_le1, hδ0def, hδ1_pos]
    have hQ_diff : |i4Q d (i4m d x) - i4Q d (i4m d x0)| ≤
        ((d : ℝ) - 1) * ((d : ℝ) + 1) * c₀ := by
      have hfact : i4Q d (i4m d x) - i4Q d (i4m d x0) =
          ((d : ℝ) - 1) / 2 * (i4m d x - i4m d x0) *
            (((d : ℝ) - 3) + 2 * (i4m d x + i4m d x0)) := by unfold i4Q; ring
      rw [hfact, abs_mul, abs_mul, abs_of_nonneg (by linarith only [hd1] : (0 : ℝ) ≤ ((d : ℝ) - 1) / 2)]
      have hfac2 : |((d : ℝ) - 3) + 2 * (i4m d x + i4m d x0)| ≤ 2 * ((d : ℝ) + 1) := by
        have e := abs_le.1 hm_sum
        rw [abs_le]; constructor <;> linarith only [hd2, e.1, e.2]
      calc ((d : ℝ) - 1) / 2 * |i4m d x - i4m d x0| *
              |((d : ℝ) - 3) + 2 * (i4m d x + i4m d x0)|
          ≤ ((d : ℝ) - 1) / 2 * c₀ * (2 * ((d : ℝ) + 1)) := by gcongr
        _ = ((d : ℝ) - 1) * ((d : ℝ) + 1) * c₀ := by ring
    have hxsq_diff : |x ^ 2 - x0 ^ 2| ≤ 3 * c₀ := by
      have he : x ^ 2 - x0 ^ 2 = (x - x0) * (x + x0) := by ring
      rw [he, abs_mul]
      have hxs : |x + x0| ≤ 3 := by
        rw [abs_le]; constructor <;> linarith only [hx1, hx2, hx0_0, hx0_1, hc0_14]
      calc |x - x0| * |x + x0| ≤ c₀ * 3 := mul_le_mul hxx0 hxs (abs_nonneg _) hc0_pos.le
        _ = 3 * c₀ := by ring
    have hB_diff : |((d : ℝ) - 1) * (1 - 3 * ((d : ℝ) - 1)) / 12 * (x ^ 2 - x0 ^ 2)| ≤
        ((d : ℝ) - 1) * ((d : ℝ) + 1) * c₀ := by
      rw [abs_mul, abs_div, abs_mul, abs_of_nonneg (by linarith only [hd1] : (0 : ℝ) ≤ (d : ℝ) - 1),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 12)]
      have h1 : |1 - 3 * ((d : ℝ) - 1)| ≤ 3 * ((d : ℝ) + 1) := by
        rw [abs_le]; constructor <;> linarith only [hd2]
      calc ((d : ℝ) - 1) * |1 - 3 * ((d : ℝ) - 1)| / 12 * |x ^ 2 - x0 ^ 2|
          ≤ ((d : ℝ) - 1) * (3 * ((d : ℝ) + 1)) / 12 * (3 * c₀) := by gcongr
        _ = 3 / 4 * (((d : ℝ) - 1) * ((d : ℝ) + 1) * c₀) := by ring
        _ ≤ ((d : ℝ) - 1) * ((d : ℝ) + 1) * c₀ := by
            have hnn : 0 ≤ ((d : ℝ) - 1) * ((d : ℝ) + 1) * c₀ := by positivity
            linarith only [hnn]
    have hc0_bd : ((d : ℝ) + 1) * c₀ ≤ 1 / 60 := by
      have h1 := mul_le_mul_of_nonneg_left hc0_le2 (by positivity : (0 : ℝ) ≤ (d : ℝ) + 1)
      have hsimp : ((d : ℝ) + 1) * (1 / (60 * ((d : ℝ) + 1) ^ 2)) = 1 / (60 * ((d : ℝ) + 1)) := by
        field_simp
      rw [hsimp] at h1
      have h60 : 1 / (60 * ((d : ℝ) + 1)) ≤ 1 / 60 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hd2]
      exact h1.trans h60
    have hy_bd : y ^ 2 / 6 ≤ 1 / 60 := by
      have h1 : y ^ 2 ≤ c₀ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
      have h2 : c₀ ^ 2 ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ hc0_pos.le hc0_14 2
      linarith only [h1, h2]
    have hτ_bd : τ ^ 2 ≤ 1 / 60 := by
      have h1 : τ ^ 2 ≤ τ₀ ^ 2 := pow_le_pow_left₀ hτ1 hτ2 2
      have h2 : τ₀ ≤ 1 / 30 := by
        refine hτ0_le2.trans ?_
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hd2]
      have h3 : τ₀ ^ 2 ≤ (1 / 30) ^ 2 := pow_le_pow_left₀ hτ0_pos.le h2 2
      linarith only [h1, h3]
    have eQ := (abs_le.1 hQ_diff).1
    have eB := (abs_le.1 hB_diff).1
    have hQB_bd : ((d : ℝ) - 1) * ((d : ℝ) + 1) * c₀ ≤ ((d : ℝ) - 1) / 60 := by
      calc ((d : ℝ) - 1) * ((d : ℝ) + 1) * c₀
          = ((d : ℝ) - 1) * (((d : ℝ) + 1) * c₀) := by ring
        _ ≤ ((d : ℝ) - 1) * (1 / 60) := mul_le_mul_of_nonneg_left hc0_bd (by linarith only [hd1])
        _ = ((d : ℝ) - 1) / 60 := by ring
    have hyt_bd : 2 * ((d : ℝ) - 1) * (y ^ 2 / 6 + τ ^ 2) ≤ ((d : ℝ) - 1) / 15 := by
      have hsum : y ^ 2 / 6 + τ ^ 2 ≤ 1 / 30 := by linarith only [hy_bd, hτ_bd]
      have hmul := mul_le_mul_of_nonneg_left hsum (by linarith only [hd1] : (0 : ℝ) ≤ 2 * ((d : ℝ) - 1))
      linarith only [hmul]
    linarith only [hseg, eQ, eB, hQB_bd, hyt_bd, hd1]

end QuadRect

/-! ## §2. One-step generative law and noise moments -/

section GenStep

/-- Count of permutations `π` sending `i` to `c` and mapping `{j < i}` onto `{s | M s = true}`. -/
private lemma card_perm_chosen_marks {c : Fin d} {M : Fin d → Bool} (hMc : M c = false) :
    let b := (Finset.univ.filter (fun s : Fin d => M s = true)).card
    ∀ hb : b < d,
      (Finset.univ.filter (fun π : Equiv.Perm (Fin d) =>
        π ⟨b, hb⟩ = c ∧ ∀ s : Fin d, decide (π.symm s < ⟨b, hb⟩) = M s)).card =
      b.factorial * (d - 1 - b).factorial := by
  intro b hb
  let i : Fin d := ⟨b, hb⟩
  let A := {j : Fin d // j < i}
  let B := {j : Fin d // i < j}
  let SA := {s : Fin d // M s = true}
  let SB := {s : Fin d // s ≠ c ∧ M s = false}
  let Pset := {π : Equiv.Perm (Fin d) // π i = c ∧ ∀ s : Fin d, decide (π.symm s < i) = M s}
  have hcardA : Fintype.card A = b := by
    rw [Fintype.card_subtype]
    have : (Finset.univ.filter (fun j : Fin d => j < i)).card = (i : ℕ) := by
      have e : Finset.univ.filter (fun j : Fin d => j < i) =
          (Finset.range (i : ℕ)).attach.image (fun x => ⟨x.1, lt_trans (Finset.mem_range.1 x.2) i.2⟩) := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists,
          mem_range]
        constructor
        · intro hj; exact ⟨j.1, hj, by ext; rfl⟩
        · rintro ⟨k, hk, rfl⟩; exact hk
      rw [e, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (by simpa using congrArg Fin.val h)),
        Finset.card_attach, Finset.card_range]
    exact this
  have hcardB : Fintype.card B = d - 1 - b := by
    rw [Fintype.card_subtype]
    have hpart : (Finset.univ.filter (fun j : Fin d => j < i)).card +
        (Finset.univ.filter (fun j : Fin d => i < j)).card + 1 = d := by
      have hu : (Finset.univ : Finset (Fin d)) =
          insert i (Finset.univ.filter (fun j : Fin d => j < i) ∪
            Finset.univ.filter (fun j : Fin d => i < j)) := by
        ext j
        simp only [mem_univ, mem_insert, mem_union, mem_filter, true_and, true_iff]
        rcases lt_trichotomy j i with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      have hdisj : Disjoint (Finset.univ.filter (fun j : Fin d => j < i))
          (Finset.univ.filter (fun j : Fin d => i < j)) := by
        rw [Finset.disjoint_filter]
        intro j _ h1 h2; exact absurd (lt_trans h1 h2) (lt_irrefl _)
      have hni : i ∉ Finset.univ.filter (fun j : Fin d => j < i) ∪
          Finset.univ.filter (fun j : Fin d => i < j) := by
        simp
      have hc := congrArg Finset.card hu
      rw [Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_notMem hni,
        Finset.card_union_of_disjoint hdisj] at hc
      omega
    have hlt : (Finset.univ.filter (fun j : Fin d => j < i)).card = b := by
      rw [← Fintype.card_subtype]; exact hcardA
    omega
  have hcardSA : Fintype.card SA = b := by
    rw [Fintype.card_subtype]
  have hcardSB : Fintype.card SB = d - 1 - b := by
    rw [Fintype.card_subtype]
    have hpart : (Finset.univ.filter (fun s : Fin d => M s = true)).card +
        (Finset.univ.filter (fun s : Fin d => s ≠ c ∧ M s = false)).card + 1 = d := by
      have hu : (Finset.univ : Finset (Fin d)) =
          insert c (Finset.univ.filter (fun s : Fin d => M s = true) ∪
            Finset.univ.filter (fun s : Fin d => s ≠ c ∧ M s = false)) := by
        ext s
        simp only [mem_univ, mem_insert, mem_union, mem_filter, true_and, true_iff]
        by_cases hsc : s = c
        · exact Or.inl hsc
        · cases hMs : M s
          · exact Or.inr (Or.inr ⟨hsc, rfl⟩)
          · exact Or.inr (Or.inl rfl)
      have hdisj : Disjoint (Finset.univ.filter (fun s : Fin d => M s = true))
          (Finset.univ.filter (fun s : Fin d => s ≠ c ∧ M s = false)) := by
        rw [Finset.disjoint_filter]; intro s _ h1 h2; rw [h1] at h2; cases h2.2
      have hnc : c ∉ Finset.univ.filter (fun s : Fin d => M s = true) ∪
          Finset.univ.filter (fun s : Fin d => s ≠ c ∧ M s = false) := by
        simp [hMc]
      have hc := congrArg Finset.card hu
      rw [Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_notMem hnc,
        Finset.card_union_of_disjoint hdisj] at hc
      omega
    omega
  -- Equivalence `Pset ≃ (A ≃ SA) × (B ≃ SB)`
  let e : Pset ≃ (A ≃ SA) × (B ≃ SB) :=
    { toFun := fun ⟨π, hπc, hπM⟩ =>
        ( { toFun := fun ⟨j, hj⟩ => ⟨π j, by
              have := hπM (π j); rw [π.symm_apply_apply, decide_eq_true hj] at this; exact this.symm⟩
            invFun := fun ⟨s, hs⟩ => ⟨π.symm s, by
              have := hπM s; rw [hs, decide_eq_true_eq] at this; exact this⟩
            left_inv := fun ⟨j, _⟩ => Subtype.ext (π.symm_apply_apply j)
            right_inv := fun ⟨s, _⟩ => Subtype.ext (π.apply_symm_apply s) },
          { toFun := fun ⟨j, hj⟩ => ⟨π j, by
              have hne : π j ≠ c := fun h => (ne_of_gt hj) (π.injective (h.trans hπc.symm))
              have hfalse : M (π j) = false := by
                have := hπM (π j)
                rw [π.symm_apply_apply] at this
                rw [← this, decide_eq_false_iff_not]
                exact not_lt.2 (le_of_lt hj)
              exact ⟨hne, hfalse⟩⟩
            invFun := fun ⟨s, hne, hfalse⟩ => ⟨π.symm s, by
              have h1 : ¬ (π.symm s < i) := by
                have := hπM s; rw [hfalse, decide_eq_false_iff_not] at this; exact this
              have h2 : π.symm s ≠ i := fun h => hne (by
                have := congrArg π h; rwa [π.apply_symm_apply, hπc] at this)
              exact lt_of_le_of_ne (not_lt.1 h1) (Ne.symm h2)⟩
            left_inv := fun ⟨j, hj⟩ => by
              apply Subtype.ext; exact π.symm_apply_apply j
            right_inv := fun ⟨s, hne, hfalse⟩ => by
              apply Subtype.ext; exact π.apply_symm_apply s } )
      invFun := fun ⟨eA, eB⟩ =>
        let toF : Fin d → Fin d := fun j =>
          if h1 : j < i then (eA ⟨j, h1⟩).1
          else if h2 : i < j then (eB ⟨j, h2⟩).1
          else c
        let invF : Fin d → Fin d := fun s =>
          if h1 : M s = true then (eA.symm ⟨s, h1⟩).1
          else if h2 : s = c then i
          else (eB.symm ⟨s, h2, by cases hM : M s <;> simp_all⟩).1
        have hli : Function.LeftInverse invF toF := fun j => by
          dsimp only [toF, invF]
          by_cases h1 : j < i
          · rw [dif_pos h1, dif_pos (eA ⟨j, h1⟩).2]
            exact congrArg Subtype.val (eA.symm_apply_apply ⟨j, h1⟩)
          · rw [dif_neg h1]
            by_cases h2 : i < j
            · rw [dif_pos h2]
              have h2f : M (eB ⟨j, h2⟩).1 = false := (eB ⟨j, h2⟩).2.2
              have h2ne : (eB ⟨j, h2⟩).1 ≠ c := (eB ⟨j, h2⟩).2.1
              rw [dif_neg (by simp [h2f]), dif_neg h2ne]
              exact congrArg Subtype.val (eB.symm_apply_apply ⟨j, h2⟩)
            · rw [dif_neg h2]
              have hjeq : j = i := le_antisymm (not_lt.1 h2) (not_lt.1 h1)
              rw [dif_neg (by simp [hMc]), dif_pos rfl, hjeq]
        have hri : Function.RightInverse invF toF := fun s => by
          dsimp only [toF, invF]
          by_cases h1 : M s = true
          · rw [dif_pos h1, dif_pos (eA.symm ⟨s, h1⟩).2]
            exact congrArg Subtype.val (eA.apply_symm_apply ⟨s, h1⟩)
          · rw [dif_neg h1]
            by_cases h2 : s = c
            · rw [dif_pos h2, dif_neg (lt_irrefl i), dif_neg (lt_irrefl i), h2]
            · rw [dif_neg h2]
              have hgt : i < (eB.symm ⟨s, h2, by cases hM : M s <;> simp_all⟩).1 :=
                (eB.symm ⟨s, h2, by cases hM : M s <;> simp_all⟩).2
              rw [dif_neg (not_lt.2 (le_of_lt hgt)), dif_pos hgt]
              exact congrArg Subtype.val (eB.apply_symm_apply _)
        let π : Equiv.Perm (Fin d) := ⟨toF, invF, hli, hri⟩
        ⟨π, by simp [π, toF], fun s => by
          change decide (invF s < i) = M s
          by_cases h1 : M s = true
          · have hinv : invF s = (eA.symm ⟨s, h1⟩).1 := by dsimp [invF]; rw [dif_pos h1]
            rw [hinv, h1, decide_eq_true (eA.symm ⟨s, h1⟩).2]
          · have hMf : M s = false := by cases hM : M s <;> simp_all
            rw [hMf, decide_eq_false_iff_not]
            by_cases h2 : s = c
            · have hinv : invF s = i := by dsimp [invF]; rw [dif_neg h1, dif_pos h2]
              rw [hinv]; exact lt_irrefl i
            · have hinv : invF s = (eB.symm ⟨s, h2, hMf⟩).1 := by
                dsimp [invF]; rw [dif_neg h1, dif_neg h2]
              rw [hinv]; exact not_lt.2 (le_of_lt (eB.symm ⟨s, h2, hMf⟩).2)⟩
      left_inv := fun ⟨π, hπc, hπM⟩ => by
        apply Subtype.ext
        apply Equiv.ext
        intro j
        change (if h1 : j < i then π j else if h2 : i < j then π j else c) = π j
        split_ifs with h1 h2
        · rfl
        · rfl
        · have : j = i := le_antisymm (not_lt.1 h2) (not_lt.1 h1)
          rw [this, hπc]
      right_inv := fun ⟨eA, eB⟩ => by
        apply Prod.ext
        · ext ⟨j, hj⟩; simp [hj]
        · ext ⟨j, hj⟩; simp [not_lt.2 (le_of_lt hj), hj] }
  rw [← Fintype.card_subtype]
  rw [Fintype.card_congr e, Fintype.card_prod]
  have h1 : Fintype.card (A ≃ SA) = b.factorial := by
    have eA : A ≃ Fin b := Fintype.equivFinOfCardEq hcardA
    have eSA : SA ≃ Fin b := Fintype.equivFinOfCardEq hcardSA
    rw [Fintype.card_congr (Equiv.equivCongr eA eSA), Fintype.card_perm, Fintype.card_fin]
  have h2 : Fintype.card (B ≃ SB) = (d - 1 - b).factorial := by
    have eB : B ≃ Fin (d - 1 - b) := Fintype.equivFinOfCardEq hcardB
    have eSB : SB ≃ Fin (d - 1 - b) := Fintype.equivFinOfCardEq hcardSB
    rw [Fintype.card_congr (Equiv.equivCongr eB eSB), Fintype.card_perm, Fintype.card_fin]
  rw [h1, h2]

/-- One-step generative law: grouping `(ℓ, l)` by `(chosen slot, priority node, marks)`. -/
private lemma oneStepGen_sum {m : ℕ} (Qd : Quadrature d m)
    (F : Fin d → Fin m → (Fin d → Bool) → ℝ) :
    ∑ ℓ : Letter d, ∑ l : Fin m, mass d 1 * Qd.post (ℓ.2 : ℕ) l *
        F (ℓ.1 ℓ.2) l (fun s => decide (ℓ.1.symm s < ℓ.2)) =
      ∑ c : Fin d, (d : ℝ)⁻¹ * ∑ l : Fin m, Qd.mass l *
        ∑ M : Fin d → Bool, (if M c then 0 else 1) *
          (∏ s ∈ univ.erase c, if M s then Qd.node l else 1 - Qd.node l) * F c l M := by
  -- Swap `ℓ` and `l`, rewrite `mass * post = genLaw`, fiberwise over `(c, M)`
  rw [Finset.sum_comm]
  have hrhs : ∑ c : Fin d, (d : ℝ)⁻¹ * ∑ l : Fin m, Qd.mass l *
        ∑ M : Fin d → Bool, (if M c then 0 else 1) *
          (∏ s ∈ univ.erase c, if M s then Qd.node l else 1 - Qd.node l) * F c l M =
      ∑ l : Fin m, ∑ c : Fin d, ∑ M : Fin d → Bool,
        (d : ℝ)⁻¹ * Qd.mass l * (if M c then 0 else 1) *
          (∏ s ∈ univ.erase c, if M s then Qd.node l else 1 - Qd.node l) * F c l M := by
    rw [Finset.sum_comm]
    refine sum_congr rfl fun c _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun M _ => by ring
  rw [hrhs]
  refine sum_congr rfl fun l _ => ?_
  -- Group `ℓ : Letter d` by `g ℓ = (ℓ.1 ℓ.2, fun s => decide (ℓ.1.symm s < ℓ.2))`
  let g : Letter d → Fin d × (Fin d → Bool) := fun ℓ =>
    (ℓ.1 ℓ.2, fun s => decide (ℓ.1.symm s < ℓ.2))
  rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := (univ : Finset (Fin d × (Fin d → Bool))))
    (fun _ _ => mem_univ _), Fintype.sum_prod_type]
  refine sum_congr rfl fun c _ => sum_congr rfl fun M _ => ?_
  by_cases hMc : M c = true
  · -- Impossible: `ℓ.1.symm (ℓ.1 ℓ.2) = ℓ.2` is not `< ℓ.2`
    simp only [hMc, if_true, mul_zero, zero_mul]
    refine Finset.sum_eq_zero fun ℓ hℓ => ?_
    exfalso
    have hEq := (mem_filter.1 hℓ).2
    have h1 : ℓ.1 ℓ.2 = c := congrArg Prod.fst hEq
    have h2 : decide (ℓ.1.symm c < ℓ.2) = M c := congrFun (congrArg Prod.snd hEq) c
    rw [hMc] at h2
    rw [← h1, ℓ.1.symm_apply_apply] at h2
    simp at h2
  · have hMcf : M c = false := by cases h : M c <;> simp_all
    simp only [hMcf, Bool.false_eq_true, if_false, mul_one]
    let S := univ.filter (fun s : Fin d => M s = true)
    let b := S.card
    have hSub : S ⊆ univ.erase c := by
      intro s hs; rw [mem_erase]; refine ⟨fun h => ?_, mem_univ s⟩
      rw [h] at hs; simp [S, hMcf] at hs
    have hb : b < d := by
      have h1 := Finset.card_le_card hSub
      rw [Finset.card_erase_of_mem (mem_univ c), Finset.card_univ, Fintype.card_fin] at h1
      have hc0 : 0 < d := Fin.pos c
      omega
    -- On the fiber, `(ℓ.2 : ℕ) = b` and `mass * post` is constant
    let emb : Equiv.Perm (Fin d) ↪ Letter d :=
      ⟨fun π => (π, ⟨b, hb⟩), fun _ _ h => congrArg Prod.fst h⟩
    have hfib_eq : univ.filter (fun ℓ : Letter d => g ℓ = (c, M)) =
        (univ.filter (fun π : Equiv.Perm (Fin d) =>
          π ⟨b, hb⟩ = c ∧ ∀ s, decide (π.symm s < ⟨b, hb⟩) = M s)).map emb := by
      ext ⟨π, i⟩
      simp only [mem_filter, mem_univ, true_and, mem_map]
      constructor
      · intro h
        have hc : π i = c := congrArg Prod.fst h
        have hM : ∀ s, decide (π.symm s < i) = M s := fun s => congrFun (congrArg Prod.snd h) s
        have hi : i = ⟨b, hb⟩ := by
          apply Fin.ext
          have hcard : (univ.filter (fun s : Fin d => π.symm s < i)).card = (i : ℕ) := by
            have e : univ.filter (fun s : Fin d => π.symm s < i) =
                (univ.filter (fun j : Fin d => j < i)).image π := by
              ext s; simp only [mem_filter, mem_univ, true_and, mem_image]
              exact ⟨fun h => ⟨π.symm s, h, π.apply_symm_apply s⟩,
                fun ⟨j, hj, hjs⟩ => by rw [← hjs, π.symm_apply_apply]; exact hj⟩
            rw [e, Finset.card_image_of_injective _ π.injective]
            have e2 : univ.filter (fun j : Fin d => j < i) =
                (Finset.range (i : ℕ)).attach.image
                  (fun x => ⟨x.1, lt_trans (Finset.mem_range.1 x.2) i.2⟩) := by
              ext j
              simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists,
                mem_range]
              exact ⟨fun hj => ⟨j.1, hj, by ext; rfl⟩, fun ⟨k, hk, h⟩ => by cases h; exact hk⟩
            rw [e2, Finset.card_image_of_injective _
              (fun x y h => Subtype.ext (by simpa using congrArg Fin.val h)),
              Finset.card_attach, Finset.card_range]
          have hS : S = univ.filter (fun s : Fin d => π.symm s < i) := by
            ext s; simp only [S, mem_filter, mem_univ, true_and, ← hM s, decide_eq_true_eq]
          change (i : ℕ) = S.card
          rw [hS, hcard]
        subst hi
        exact ⟨π, ⟨hc, hM⟩, rfl⟩
      · rintro ⟨π', ⟨hc, hM⟩, heq⟩
        have hπ : π' = π := congrArg Prod.fst heq
        have hi : (⟨b, hb⟩ : Fin d) = i := congrArg Prod.snd heq
        subst hπ; subst hi
        exact Prod.ext hc (funext hM)
    rw [hfib_eq, Finset.sum_map]
    have hterm : ∀ π ∈ univ.filter (fun π : Equiv.Perm (Fin d) =>
        π ⟨b, hb⟩ = c ∧ ∀ s, decide (π.symm s < ⟨b, hb⟩) = M s),
        mass d 1 * Qd.post ((emb π).2 : ℕ) l *
          F ((emb π).1 (emb π).2) l (fun s => decide ((emb π).1.symm s < (emb π).2)) =
        Qd.mass l * ((d : ℝ)⁻¹ * (Qd.node l ^ b * (1 - Qd.node l) ^ (d - 1 - b)) *
          ((b.factorial : ℝ) * ((d - 1 - b).factorial : ℝ))⁻¹) * F c l M := by
      intro π hπ
      obtain ⟨hπc, hπM⟩ := (mem_filter.1 hπ).2
      change mass d 1 * Qd.post (⟨b, hb⟩ : Fin d).val l *
          F (π ⟨b, hb⟩) l (fun s => decide (π.symm s < ⟨b, hb⟩)) = _
      have hgen := AH.genLaw_eq_post Qd (π, ⟨b, hb⟩) l
      rw [← hgen]
      unfold AH.genLaw
      rw [hπc, funext hπM]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      card_perm_chosen_marks hMcf hb]
    have hprod : ∏ s ∈ univ.erase c, (if M s then Qd.node l else 1 - Qd.node l) =
        Qd.node l ^ b * (1 - Qd.node l) ^ (d - 1 - b) := by
      rw [← Finset.prod_filter_mul_prod_filter_not (univ.erase c) (fun s => M s = true)]
      have h1 : (univ.erase c).filter (fun s => M s = true) = S := by
        ext s; simp only [S, mem_filter, mem_erase, mem_univ, and_true, true_and]
        exact ⟨fun h => h.2, fun h => ⟨fun hsc => Bool.false_ne_true (by rwa [← hMcf, ← hsc]), h⟩⟩
      have h2 : ((univ.erase c).filter (fun s => ¬ M s = true)).card = d - 1 - b := by
        have htot := Finset.card_filter_add_card_filter_not (s := univ.erase c) (p := fun s => M s = true)
        rw [h1, Finset.card_erase_of_mem (mem_univ c), Finset.card_univ, Fintype.card_fin] at htot
        omega
      have hp1 : ∏ s ∈ (univ.erase c).filter (fun s => M s = true),
          (if M s then Qd.node l else 1 - Qd.node l) = Qd.node l ^ b := by
        rw [Finset.prod_congr rfl (fun s hs => if_pos (mem_filter.1 hs).2), Finset.prod_const, h1]
      have hp2 : ∏ s ∈ (univ.erase c).filter (fun s => ¬ M s = true),
          (if M s then Qd.node l else 1 - Qd.node l) = (1 - Qd.node l) ^ (d - 1 - b) := by
        rw [Finset.prod_congr rfl (fun s hs => if_neg (mem_filter.1 hs).2), Finset.prod_const, h2]
      rw [hp1, hp2]
    rw [hprod]
    have hf1 : (b.factorial : ℝ) ≠ 0 := by positivity
    have hf2 : ((d - 1 - b).factorial : ℝ) ≠ 0 := by positivity
    change (((b.factorial * (d - 1 - b).factorial : ℕ) : ℝ)) * _ = _
    push_cast
    field_simp

/-- Conditional probability weight of one departure's `(l, M, ε)` given the chosen slot `c`. -/
private def stepNoiseW {m : ℕ} (Qd : Quadrature d m) (c : Fin d) (l : Fin m)
    (M _ε : Fin d → Bool) : ℝ :=
  Qd.mass l * (if M c then 0 else 1) *
    (∏ s ∈ univ.erase c, if M s then Qd.node l else 1 - Qd.node l) * ((2 : ℝ)⁻¹) ^ d

private lemma stepNoiseW_nonneg {m : ℕ} (Qd : Quadrature d m) (c : Fin d) (l : Fin m)
    (M ε : Fin d → Bool) : 0 ≤ stepNoiseW Qd c l M ε := by
  unfold stepNoiseW
  have hm := (Qd.mass_pos l).le
  have h1 : 0 ≤ (if M c then (0 : ℝ) else 1) := by split_ifs <;> norm_num
  have h2 : 0 ≤ ∏ s ∈ univ.erase c, if M s then Qd.node l else 1 - Qd.node l :=
    prod_nonneg fun s _ => by
      split_ifs
      · exact (Qd.node_mem l).1.le
      · linarith [(Qd.node_mem l).2]
  positivity

/-- The Bernoulli product over `M : Fin d → Bool` with `M c = false` factors as a product over
`univ.erase c`. -/
private lemma sum_bern_marks (c : Fin d) (r : ℝ) (g : Fin d → Bool → ℝ) :
    ∑ M : Fin d → Bool, (if M c then (0 : ℝ) else 1) *
        (∏ s ∈ univ.erase c, (if M s then r else 1 - r) * g s (M s)) =
      ∏ s ∈ univ.erase c, (r * g s true + (1 - r) * g s false) := by
  let f : Fin d → Bool → ℝ := fun s b =>
    if s = c then (if b then 0 else 1) else (if b then r else 1 - r) * g s b
  have hlhs : ∀ M : Fin d → Bool, (if M c then (0 : ℝ) else 1) *
      (∏ s ∈ univ.erase c, (if M s then r else 1 - r) * g s (M s)) = ∏ s : Fin d, f s (M s) := by
    intro M
    rw [← Finset.mul_prod_erase univ (fun s => f s (M s)) (mem_univ c)]
    congr 1
    · simp [f]
    · refine prod_congr rfl fun s hs => ?_
      simp [f, (mem_erase.1 hs).1]
  simp_rw [hlhs]
  rw [← Fintype.prod_sum f, ← Finset.mul_prod_erase univ _ (mem_univ c)]
  have hc : ∑ b : Bool, f c b = 1 := by simp [f]
  rw [hc, one_mul]
  refine prod_congr rfl fun s hs => ?_
  simp [f, (mem_erase.1 hs).1]

private lemma sum_sgn_bool (g : Fin d → Bool → ℝ) :
    ∑ ε : Fin d → Bool, ((2 : ℝ)⁻¹) ^ d * ∏ s : Fin d, g s (ε s) =
      ∏ s : Fin d, ((g s true + g s false) / 2) := by
  have heq : ∀ ε : Fin d → Bool, ((2 : ℝ)⁻¹) ^ d * ∏ s : Fin d, g s (ε s) =
      ∏ s : Fin d, ((2 : ℝ)⁻¹ * g s (ε s)) := fun ε => by
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  simp_rw [heq]
  rw [← Fintype.prod_sum (fun s b => (2 : ℝ)⁻¹ * g s b)]
  refine prod_congr rfl fun s _ => ?_
  simp; ring

private lemma stepNoiseW_sum_one {m : ℕ} (Qd : Quadrature d m) (c : Fin d) :
    ∑ l : Fin m, ∑ M : Fin d → Bool, ∑ ε : Fin d → Bool, stepNoiseW Qd c l M ε = 1 := by
  have hε : ∀ l M, ∑ ε : Fin d → Bool, stepNoiseW Qd c l M ε =
      Qd.mass l * (if M c then 0 else 1) *
        (∏ s ∈ univ.erase c, if M s then Qd.node l else 1 - Qd.node l) := by
    intro l M
    unfold stepNoiseW
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    have : ((2 ^ d : ℕ) : ℝ) * ((2 : ℝ)⁻¹) ^ d = 1 := by
      push_cast; rw [← mul_pow]; norm_num
    rw [this, mul_one]
  simp_rw [hε]
  have hM : ∀ l : Fin m, ∑ M : Fin d → Bool, Qd.mass l * (if M c then 0 else 1) *
      (∏ s ∈ univ.erase c, if M s then Qd.node l else 1 - Qd.node l) = Qd.mass l := by
    intro l
    have e : ∀ M : Fin d → Bool, Qd.mass l * (if M c then (0 : ℝ) else 1) *
        (∏ s ∈ univ.erase c, if M s then Qd.node l else 1 - Qd.node l) =
        Qd.mass l * ((if M c then (0 : ℝ) else 1) *
          ∏ s ∈ univ.erase c, (if M s then Qd.node l else 1 - Qd.node l) * 1) := by
      intro M
      rw [mul_assoc]
      congr 1; congr 1
      exact (prod_congr rfl fun s _ => (mul_one _).symm)
    simp_rw [e, ← Finset.mul_sum]
    rw [sum_bern_marks c (Qd.node l) (fun _ _ => 1)]
    simp
  simp_rw [hM]
  exact (quad_moments Qd).1

/-- Centered deviation `ξ_s` on one departure (zero on the chosen slot `c`). -/
private def stepXi {m : ℕ} (Qd : Quadrature d m) (x y τ : ℝ) (c : Fin d) (l : Fin m)
    (M ε : Fin d → Bool) (s : Fin d) : ℝ :=
  if s = c then 0
  else x * (Qd.node l - 1 / 2) + y * ((if M s then (1 : ℝ) else 0) - Qd.node l) +
    τ * SCProb.sgn (ε s)

/-- Helper: Bernoulli expectation of a single-coordinate function `h(M s)` for `s ≠ c`. -/
private lemma sum_bern_single {c s : Fin d} (hs : s ≠ c) (r : ℝ) (h : Bool → ℝ) :
    ∑ M : Fin d → Bool, (if M c then (0 : ℝ) else 1) *
        (∏ u ∈ univ.erase c, if M u then r else 1 - r) * h (M s) =
      r * h true + (1 - r) * h false := by
  let g : Fin d → Bool → ℝ := fun u b => if u = s then h b else 1
  have e : ∀ M : Fin d → Bool, (if M c then (0 : ℝ) else 1) *
      (∏ u ∈ univ.erase c, if M u then r else 1 - r) * h (M s) =
      (if M c then (0 : ℝ) else 1) *
        (∏ u ∈ univ.erase c, (if M u then r else 1 - r) * g u (M u)) := by
    intro M
    rw [prod_mul_distrib, mul_assoc]
    congr 1
    have hgp : ∏ u ∈ univ.erase c, g u (M u) = h (M s) := by
      rw [prod_eq_single s]
      · simp [g]
      · intro u _ hus; simp [g, hus]
      · intro hns; exact absurd (mem_erase.2 ⟨hs, mem_univ s⟩) hns
    rw [hgp]
  simp_rw [e, sum_bern_marks]
  rw [prod_eq_single s]
  · simp [g]
  · intro u _ hus; simp [g, hus]
  · intro hns; exact absurd (mem_erase.2 ⟨hs, mem_univ s⟩) hns

/-- Helper: Bernoulli expectation of a two-coordinate product `h₁(M s) * h₂(M t)` for distinct
`s, t ≠ c`. -/
private lemma sum_bern_pair {c s t : Fin d} (hs : s ≠ c) (ht : t ≠ c) (hst : s ≠ t) (r : ℝ)
    (h₁ h₂ : Bool → ℝ) :
    ∑ M : Fin d → Bool, (if M c then (0 : ℝ) else 1) *
        (∏ u ∈ univ.erase c, if M u then r else 1 - r) * (h₁ (M s) * h₂ (M t)) =
      (r * h₁ true + (1 - r) * h₁ false) * (r * h₂ true + (1 - r) * h₂ false) := by
  let g : Fin d → Bool → ℝ := fun u b => if u = s then h₁ b else if u = t then h₂ b else 1
  have e : ∀ M : Fin d → Bool, (if M c then (0 : ℝ) else 1) *
      (∏ u ∈ univ.erase c, if M u then r else 1 - r) * (h₁ (M s) * h₂ (M t)) =
      (if M c then (0 : ℝ) else 1) *
        (∏ u ∈ univ.erase c, (if M u then r else 1 - r) * g u (M u)) := by
    intro M
    rw [prod_mul_distrib, mul_assoc]
    congr 1
    have hsp : ∏ u ∈ univ.erase c, g u (M u) = h₁ (M s) * h₂ (M t) := by
      rw [← Finset.mul_prod_erase (univ.erase c) (fun u => g u (M u)) (mem_erase.2 ⟨hs, mem_univ s⟩)]
      have h1 : g s (M s) = h₁ (M s) := by simp [g]
      rw [h1]
      congr 1
      rw [prod_eq_single t]
      · simp [g, hst.symm]
      · intro u hu hut
        have hus : u ≠ s := (mem_erase.1 hu).1
        simp [g, hus, hut]
      · intro hnt
        exact absurd (mem_erase.2 ⟨hst.symm, mem_erase.2 ⟨ht, mem_univ t⟩⟩) hnt
    rw [hsp]
  simp_rw [e, sum_bern_marks]
  rw [← Finset.mul_prod_erase (univ.erase c) _ (mem_erase.2 ⟨hs, mem_univ s⟩)]
  have h1 : r * g s true + (1 - r) * g s false = r * h₁ true + (1 - r) * h₁ false := by simp [g]
  rw [h1]
  congr 1
  rw [prod_eq_single t]
  · simp [g, hst.symm]
  · intro u hu hut
    have hus : u ≠ s := (mem_erase.1 hu).1
    simp [g, hus, hut]
  · intro hnt
    exact absurd (mem_erase.2 ⟨hst.symm, mem_erase.2 ⟨ht, mem_univ t⟩⟩) hnt

private lemma sum_sgn_single (s : Fin d) (h : Bool → ℝ) :
    ∑ ε : Fin d → Bool, ((2 : ℝ)⁻¹) ^ d * h (ε s) = (h true + h false) / 2 := by
  let g : Fin d → Bool → ℝ := fun u b => if u = s then h b else 1
  have e : ∀ ε : Fin d → Bool, ((2 : ℝ)⁻¹) ^ d * h (ε s) = ((2 : ℝ)⁻¹) ^ d * ∏ u : Fin d, g u (ε u) := by
    intro ε; congr 1
    rw [prod_eq_single s]
    · simp [g]
    · intro u _ hus; simp [g, hus]
    · intro hns; exact absurd (mem_univ s) hns
  simp_rw [e, sum_sgn_bool]
  rw [prod_eq_single s]
  · simp [g]
  · intro u _ hus; simp [g, hus]
  · intro hns; exact absurd (mem_univ s) hns

private lemma sum_sgn_pair {s t : Fin d} (hst : s ≠ t) (h₁ h₂ : Bool → ℝ) :
    ∑ ε : Fin d → Bool, ((2 : ℝ)⁻¹) ^ d * (h₁ (ε s) * h₂ (ε t)) =
      ((h₁ true + h₁ false) / 2) * ((h₂ true + h₂ false) / 2) := by
  let g : Fin d → Bool → ℝ := fun u b => if u = s then h₁ b else if u = t then h₂ b else 1
  have e : ∀ ε : Fin d → Bool, ((2 : ℝ)⁻¹) ^ d * (h₁ (ε s) * h₂ (ε t)) =
      ((2 : ℝ)⁻¹) ^ d * ∏ u : Fin d, g u (ε u) := by
    intro ε; congr 1
    rw [← Finset.mul_prod_erase univ (fun u => g u (ε u)) (mem_univ s)]
    have h1 : g s (ε s) = h₁ (ε s) := by simp [g]
    rw [h1]; congr 1
    rw [prod_eq_single t]
    · simp [g, hst.symm]
    · intro u hu hut; simp [g, (mem_erase.1 hu).1, hut]
    · intro hnt; exact absurd (mem_erase.2 ⟨hst.symm, mem_univ t⟩) hnt
  simp_rw [e, sum_sgn_bool]
  rw [← Finset.mul_prod_erase univ _ (mem_univ s)]
  have h1 : (g s true + g s false) / 2 = (h₁ true + h₁ false) / 2 := by simp [g]
  rw [h1]; congr 1
  rw [prod_eq_single t]
  · simp [g, hst.symm]
  · intro u hu hut; simp [g, (mem_erase.1 hu).1, hut]
  · intro hnt; exact absurd (mem_erase.2 ⟨hst.symm, mem_univ t⟩) hnt

/-- Mean zero of each deviation `ξ_s` under `stepNoiseW`. -/
private lemma stepNoise_xi_mean {m : ℕ} (Qd : Quadrature d m) (x y τ : ℝ) (c s : Fin d) :
    ∑ l : Fin m, ∑ M : Fin d → Bool, ∑ ε : Fin d → Bool,
      stepNoiseW Qd c l M ε * stepXi Qd x y τ c l M ε s = 0 := by
  by_cases hsc : s = c
  · subst hsc; simp [stepXi]
  · have hstep : ∀ l M, ∑ ε : Fin d → Bool, stepNoiseW Qd c l M ε * stepXi Qd x y τ c l M ε s =
        Qd.mass l * (if M c then 0 else 1) *
          (∏ u ∈ univ.erase c, if M u then Qd.node l else 1 - Qd.node l) *
          (x * (Qd.node l - 1 / 2) + y * ((if M s then (1 : ℝ) else 0) - Qd.node l)) := by
      intro l M
      set W := Qd.mass l * (if M c then (0 : ℝ) else 1) *
        (∏ u ∈ univ.erase c, if M u then Qd.node l else 1 - Qd.node l)
      set A := x * (Qd.node l - 1 / 2) + y * ((if M s then (1 : ℝ) else 0) - Qd.node l)
      have e : ∀ ε : Fin d → Bool, stepNoiseW Qd c l M ε * stepXi Qd x y τ c l M ε s =
          W * (((2 : ℝ)⁻¹) ^ d * A) + W * τ * (((2 : ℝ)⁻¹) ^ d * SCProb.sgn (ε s)) := fun ε => by
        unfold stepNoiseW stepXi; rw [if_neg hsc]; ring
      simp_rw [e, Finset.sum_add_distrib]
      rw [← Finset.mul_sum (a := W), ← Finset.mul_sum (a := W * τ)]
      have h1 : ∑ _ε : Fin d → Bool, ((2 : ℝ)⁻¹) ^ d * A = A := by
        rw [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
        have : ((2 ^ d : ℕ) : ℝ) * ((2 : ℝ)⁻¹) ^ d = 1 := by
          push_cast; rw [← mul_pow]; norm_num
        rw [this, one_mul]
      have h2 := sum_sgn_single s (fun b => SCProb.sgn b)
      have h2' : (SCProb.sgn true + SCProb.sgn false) / 2 = 0 := by unfold SCProb.sgn; norm_num
      rw [h1, h2, h2', mul_zero, add_zero]
    simp_rw [hstep]
    have hM : ∀ l : Fin m, ∑ M : Fin d → Bool, Qd.mass l * (if M c then 0 else 1) *
        (∏ u ∈ univ.erase c, if M u then Qd.node l else 1 - Qd.node l) *
        (x * (Qd.node l - 1 / 2) + y * ((if M s then (1 : ℝ) else 0) - Qd.node l)) =
        x * (Qd.mass l * (Qd.node l - 1 / 2)) := by
      intro l
      have e : ∀ M : Fin d → Bool, Qd.mass l * (if M c then (0 : ℝ) else 1) *
          (∏ u ∈ univ.erase c, if M u then Qd.node l else 1 - Qd.node l) *
          (x * (Qd.node l - 1 / 2) + y * ((if M s then (1 : ℝ) else 0) - Qd.node l)) =
          Qd.mass l * ((if M c then (0 : ℝ) else 1) *
            (∏ u ∈ univ.erase c, if M u then Qd.node l else 1 - Qd.node l) *
            (x * (Qd.node l - 1 / 2) + y * ((if M s then (1 : ℝ) else 0) - Qd.node l))) :=
        fun M => by ring
      simp_rw [e, ← Finset.mul_sum]
      rw [sum_bern_single hsc (Qd.node l)
        (fun b => x * (Qd.node l - 1 / 2) + y * ((if b then (1 : ℝ) else 0) - Qd.node l))]
      simp only [ite_true, ite_false, Bool.false_eq_true]; ring
    simp_rw [hM, ← Finset.mul_sum, (quad_var Qd).1, mul_zero]

/-- Second moment `E[ξ_s ξ_t]` under `stepNoiseW`. -/
private lemma stepNoise_xi_mul {m : ℕ} (Qd : Quadrature d m) (x y τ : ℝ) (c s t : Fin d)
    (hs : s ≠ c) (ht : t ≠ c) :
    ∑ l : Fin m, ∑ M : Fin d → Bool, ∑ ε : Fin d → Bool,
      stepNoiseW Qd c l M ε * (stepXi Qd x y τ c l M ε s * stepXi Qd x y τ c l M ε t) =
      x ^ 2 / 12 + if s = t then y ^ 2 / 6 + τ ^ 2 else 0 := by
  have hε : ∀ l M, ∑ ε : Fin d → Bool, stepNoiseW Qd c l M ε *
      (stepXi Qd x y τ c l M ε s * stepXi Qd x y τ c l M ε t) =
      Qd.mass l * (if M c then 0 else 1) *
        (∏ u ∈ univ.erase c, if M u then Qd.node l else 1 - Qd.node l) *
        ((x * (Qd.node l - 1 / 2) + y * ((if M s then (1 : ℝ) else 0) - Qd.node l)) *
          (x * (Qd.node l - 1 / 2) + y * ((if M t then (1 : ℝ) else 0) - Qd.node l)) +
          if s = t then τ ^ 2 else 0) := by
    intro l M
    set W := Qd.mass l * (if M c then (0 : ℝ) else 1) *
      (∏ u ∈ univ.erase c, if M u then Qd.node l else 1 - Qd.node l)
    set As := x * (Qd.node l - 1 / 2) + y * ((if M s then (1 : ℝ) else 0) - Qd.node l)
    set At := x * (Qd.node l - 1 / 2) + y * ((if M t then (1 : ℝ) else 0) - Qd.node l)
    have e : ∀ ε : Fin d → Bool, stepNoiseW Qd c l M ε *
        (stepXi Qd x y τ c l M ε s * stepXi Qd x y τ c l M ε t) =
        W * (((2 : ℝ)⁻¹) ^ d * (As * At)) +
        W * (As * τ) * (((2 : ℝ)⁻¹) ^ d * SCProb.sgn (ε t)) +
        W * (At * τ) * (((2 : ℝ)⁻¹) ^ d * SCProb.sgn (ε s)) +
        W * τ ^ 2 * (((2 : ℝ)⁻¹) ^ d * (SCProb.sgn (ε s) * SCProb.sgn (ε t))) := fun ε => by
      unfold stepNoiseW stepXi; rw [if_neg hs, if_neg ht]; ring
    simp_rw [e, Finset.sum_add_distrib]
    rw [← Finset.mul_sum (a := W), ← Finset.mul_sum (a := W * (As * τ)),
      ← Finset.mul_sum (a := W * (At * τ)), ← Finset.mul_sum (a := W * τ ^ 2)]
    have hconst : ∑ _ε : Fin d → Bool, ((2 : ℝ)⁻¹) ^ d * (As * At) = As * At := by
      rw [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
      have : ((2 ^ d : ℕ) : ℝ) * ((2 : ℝ)⁻¹) ^ d = 1 := by
        push_cast; rw [← mul_pow]; norm_num
      rw [this, one_mul]
    have hs0 : ∑ ε : Fin d → Bool, ((2 : ℝ)⁻¹) ^ d * SCProb.sgn (ε s) = 0 := by
      rw [sum_sgn_single]; unfold SCProb.sgn; norm_num
    have ht0 : ∑ ε : Fin d → Bool, ((2 : ℝ)⁻¹) ^ d * SCProb.sgn (ε t) = 0 := by
      rw [sum_sgn_single]; unfold SCProb.sgn; norm_num
    have hst : ∑ ε : Fin d → Bool, ((2 : ℝ)⁻¹) ^ d * (SCProb.sgn (ε s) * SCProb.sgn (ε t)) =
        if s = t then 1 else 0 := by
      by_cases h : s = t
      · subst h; rw [if_pos rfl]
        have hsq : ∀ b : Bool, SCProb.sgn b * SCProb.sgn b = 1 := by
          intro b; cases b <;> unfold SCProb.sgn <;> norm_num
        simp_rw [hsq]
        rw [sum_sgn_single s (fun _ => 1)]; norm_num
      · rw [if_neg h, sum_sgn_pair h]; unfold SCProb.sgn; norm_num
    rw [hconst, hs0, ht0, hst]
    split_ifs <;> ring
  simp_rw [hε]
  by_cases hst : s = t
  · subst hst
    rw [if_pos rfl]
    have hM : ∀ l : Fin m, ∑ M : Fin d → Bool, Qd.mass l * (if M c then 0 else 1) *
        (∏ u ∈ univ.erase c, if M u then Qd.node l else 1 - Qd.node l) *
        ((x * (Qd.node l - 1 / 2) + y * ((if M s then (1 : ℝ) else 0) - Qd.node l)) *
          (x * (Qd.node l - 1 / 2) + y * ((if M s then (1 : ℝ) else 0) - Qd.node l)) +
          τ ^ 2) =
        x ^ 2 * (Qd.mass l * (Qd.node l - 1 / 2) ^ 2) +
          y ^ 2 * (Qd.mass l * (Qd.node l * (1 - Qd.node l))) + τ ^ 2 * Qd.mass l := by
      intro l
      have e : ∀ M : Fin d → Bool, Qd.mass l * (if M c then (0 : ℝ) else 1) *
          (∏ u ∈ univ.erase c, if M u then Qd.node l else 1 - Qd.node l) *
          ((x * (Qd.node l - 1 / 2) + y * ((if M s then (1 : ℝ) else 0) - Qd.node l)) *
            (x * (Qd.node l - 1 / 2) + y * ((if M s then (1 : ℝ) else 0) - Qd.node l)) +
            τ ^ 2) =
          Qd.mass l * ((if M c then (0 : ℝ) else 1) *
            (∏ u ∈ univ.erase c, if M u then Qd.node l else 1 - Qd.node l) *
            ((x * (Qd.node l - 1 / 2) + y * ((if M s then (1 : ℝ) else 0) - Qd.node l)) ^ 2 + τ ^ 2)) := by
        intro M; ring
      rw [Finset.sum_congr rfl fun M _ => e M, ← Finset.mul_sum]
      rw [sum_bern_single hs (Qd.node l)
        (fun b => (x * (Qd.node l - 1 / 2) + y * ((if b then (1 : ℝ) else 0) - Qd.node l)) ^ 2 + τ ^ 2)]
      simp only [ite_true, Bool.false_eq_true, ite_false]; ring
    rw [Finset.sum_congr rfl fun l _ => hM l]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, (quad_var Qd).2.1, (quad_var Qd).2.2, (quad_moments Qd).1]
    simp only [ite_true]; ring
  · rw [if_neg hst]
    have hM : ∀ l : Fin m, ∑ M : Fin d → Bool, Qd.mass l * (if M c then 0 else 1) *
        (∏ u ∈ univ.erase c, if M u then Qd.node l else 1 - Qd.node l) *
        ((x * (Qd.node l - 1 / 2) + y * ((if M s then (1 : ℝ) else 0) - Qd.node l)) *
          (x * (Qd.node l - 1 / 2) + y * ((if M t then (1 : ℝ) else 0) - Qd.node l)) + 0) =
        x ^ 2 * (Qd.mass l * (Qd.node l - 1 / 2) ^ 2) := by
      intro l
      have e : ∀ M : Fin d → Bool, Qd.mass l * (if M c then (0 : ℝ) else 1) *
          (∏ u ∈ univ.erase c, if M u then Qd.node l else 1 - Qd.node l) *
          ((x * (Qd.node l - 1 / 2) + y * ((if M s then (1 : ℝ) else 0) - Qd.node l)) *
            (x * (Qd.node l - 1 / 2) + y * ((if M t then (1 : ℝ) else 0) - Qd.node l)) + 0) =
          Qd.mass l * ((if M c then (0 : ℝ) else 1) *
            (∏ u ∈ univ.erase c, if M u then Qd.node l else 1 - Qd.node l) *
            ((x * (Qd.node l - 1 / 2) + y * ((if M s then (1 : ℝ) else 0) - Qd.node l)) *
              (x * (Qd.node l - 1 / 2) + y * ((if M t then (1 : ℝ) else 0) - Qd.node l)))) := by
        intro M; ring
      rw [Finset.sum_congr rfl fun M _ => e M, ← Finset.mul_sum]
      rw [sum_bern_pair hs ht hst (Qd.node l)
        (fun b => x * (Qd.node l - 1 / 2) + y * ((if b then (1 : ℝ) else 0) - Qd.node l))
        (fun b => x * (Qd.node l - 1 / 2) + y * ((if b then (1 : ℝ) else 0) - Qd.node l))]
      simp only [ite_true, Bool.false_eq_true, ite_false]; ring
    rw [Finset.sum_congr rfl fun l _ => hM l]
    rw [← Finset.mul_sum, (quad_var Qd).2.1, if_neg hst]; ring

/-- `E[∑_s ξ_s²] = B(x, y, τ)` and `E[(∑_s ξ_s)²] = V₀(x, y, τ)`. -/
private lemma stepNoise_xi_BV0 (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) (x y τ : ℝ) (c : Fin d) :
    (∑ l : Fin m, ∑ M : Fin d → Bool, ∑ ε : Fin d → Bool,
      stepNoiseW Qd c l M ε * ∑ s : Fin d, stepXi Qd x y τ c l M ε s ^ 2 = i4B d x y τ) ∧
    (∑ l : Fin m, ∑ M : Fin d → Bool, ∑ ε : Fin d → Bool,
      stepNoiseW Qd c l M ε * (∑ s : Fin d, stepXi Qd x y τ c l M ε s) ^ 2 = i4V0 d x y τ) := by
  have hd1 : ((univ.erase c).card : ℝ) = (d : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (mem_univ c), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  refine ⟨?_, ?_⟩
  · have e1 : ∀ l M ε, stepNoiseW Qd c l M ε * ∑ s : Fin d, stepXi Qd x y τ c l M ε s ^ 2 =
        ∑ s ∈ univ.erase c, stepNoiseW Qd c l M ε *
          (stepXi Qd x y τ c l M ε s * stepXi Qd x y τ c l M ε s) := by
      intro l M ε
      rw [Finset.mul_sum, ← Finset.add_sum_erase univ _ (mem_univ c)]
      have h0 : stepNoiseW Qd c l M ε * stepXi Qd x y τ c l M ε c ^ 2 = 0 := by simp [stepXi]
      rw [h0, zero_add]
      exact sum_congr rfl fun s _ => by rw [sq]
    simp_rw [e1]
    calc ∑ l : Fin m, ∑ M : Fin d → Bool, ∑ ε : Fin d → Bool, ∑ s ∈ univ.erase c,
            stepNoiseW Qd c l M ε * (stepXi Qd x y τ c l M ε s * stepXi Qd x y τ c l M ε s)
        = ∑ s ∈ univ.erase c, ∑ l : Fin m, ∑ M : Fin d → Bool, ∑ ε : Fin d → Bool,
            stepNoiseW Qd c l M ε * (stepXi Qd x y τ c l M ε s * stepXi Qd x y τ c l M ε s) := by
          have hsw1 : ∀ f : Fin m → (Fin d → Bool) → (Fin d → Bool) → Fin d → ℝ,
              ∑ l, ∑ M, ∑ ε, ∑ s ∈ univ.erase c, f l M ε s =
              ∑ s ∈ univ.erase c, ∑ l, ∑ M, ∑ ε, f l M ε s := by
            intro f
            trans ∑ l, ∑ M, ∑ s ∈ univ.erase c, ∑ ε, f l M ε s
            · exact sum_congr rfl fun l _ => sum_congr rfl fun M _ => Finset.sum_comm
            trans ∑ l, ∑ s ∈ univ.erase c, ∑ M, ∑ ε, f l M ε s
            · exact sum_congr rfl fun l _ => Finset.sum_comm
            exact Finset.sum_comm
          exact hsw1 _
      _ = ∑ s ∈ univ.erase c, (x ^ 2 / 12 + (y ^ 2 / 6 + τ ^ 2)) := by
          refine sum_congr rfl fun s hs => ?_
          rw [stepNoise_xi_mul Qd x y τ c s s (mem_erase.1 hs).1 (mem_erase.1 hs).1, if_pos rfl]
      _ = i4B d x y τ := by
          rw [Finset.sum_const, nsmul_eq_mul, hd1]; unfold i4B; ring
  · have e2 : ∀ l M ε, stepNoiseW Qd c l M ε * (∑ s : Fin d, stepXi Qd x y τ c l M ε s) ^ 2 =
        ∑ s ∈ univ.erase c, ∑ t ∈ univ.erase c, stepNoiseW Qd c l M ε *
          (stepXi Qd x y τ c l M ε s * stepXi Qd x y τ c l M ε t) := by
      intro l M ε
      have hsum : ∑ s : Fin d, stepXi Qd x y τ c l M ε s =
          ∑ s ∈ univ.erase c, stepXi Qd x y τ c l M ε s := by
        rw [← Finset.add_sum_erase univ _ (mem_univ c)]; simp [stepXi]
      rw [hsum, sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine sum_congr rfl fun s _ => Finset.mul_sum _ _ _
    simp_rw [e2]
    have hsw : ∑ l : Fin m, ∑ M : Fin d → Bool, ∑ ε : Fin d → Bool,
        ∑ s ∈ univ.erase c, ∑ t ∈ univ.erase c,
          stepNoiseW Qd c l M ε * (stepXi Qd x y τ c l M ε s * stepXi Qd x y τ c l M ε t) =
        ∑ s ∈ univ.erase c, ∑ t ∈ univ.erase c,
          ∑ l : Fin m, ∑ M : Fin d → Bool, ∑ ε : Fin d → Bool,
            stepNoiseW Qd c l M ε * (stepXi Qd x y τ c l M ε s * stepXi Qd x y τ c l M ε t) := by
      have h1 : ∀ f : Fin m → (Fin d → Bool) → (Fin d → Bool) → Fin d → Fin d → ℝ,
          ∑ l, ∑ M, ∑ ε, ∑ s ∈ univ.erase c, ∑ t ∈ univ.erase c, f l M ε s t =
          ∑ s ∈ univ.erase c, ∑ t ∈ univ.erase c, ∑ l, ∑ M, ∑ ε, f l M ε s t := by
        intro f
        trans ∑ l, ∑ M, ∑ s ∈ univ.erase c, ∑ t ∈ univ.erase c, ∑ ε, f l M ε s t
        · refine sum_congr rfl fun l _ => sum_congr rfl fun M _ => ?_
          rw [Finset.sum_comm]; refine sum_congr rfl fun s _ => Finset.sum_comm
        trans ∑ l, ∑ s ∈ univ.erase c, ∑ t ∈ univ.erase c, ∑ M, ∑ ε, f l M ε s t
        · refine sum_congr rfl fun l _ => ?_
          rw [Finset.sum_comm]; refine sum_congr rfl fun s _ => Finset.sum_comm
        rw [Finset.sum_comm]; refine sum_congr rfl fun s _ => Finset.sum_comm
      exact h1 _
    rw [hsw]
    have hval : ∑ s ∈ univ.erase c, ∑ t ∈ univ.erase c,
        ∑ l : Fin m, ∑ M : Fin d → Bool, ∑ ε : Fin d → Bool,
          stepNoiseW Qd c l M ε * (stepXi Qd x y τ c l M ε s * stepXi Qd x y τ c l M ε t) =
        ∑ s ∈ univ.erase c, ∑ t ∈ univ.erase c,
          (x ^ 2 / 12 + if s = t then y ^ 2 / 6 + τ ^ 2 else 0) :=
      sum_congr rfl fun s hs => sum_congr rfl fun t ht =>
        stepNoise_xi_mul Qd x y τ c s t (mem_erase.1 hs).1 (mem_erase.1 ht).1
    rw [hval]
    have hcalc : ∑ s ∈ univ.erase c, ∑ t ∈ univ.erase c,
        (x ^ 2 / 12 + if s = t then y ^ 2 / 6 + τ ^ 2 else 0) =
        ((univ.erase c).card : ℝ) * ((univ.erase c).card : ℝ) * (x ^ 2 / 12) +
          ((univ.erase c).card : ℝ) * (y ^ 2 / 6 + τ ^ 2) := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      have hdiag : ∀ s ∈ univ.erase c,
          ∑ t ∈ univ.erase c, (if s = t then y ^ 2 / 6 + τ ^ 2 else 0) = y ^ 2 / 6 + τ ^ 2 := by
        intro s hs; rw [Finset.sum_ite_eq]; simp [hs]
      rw [Finset.sum_congr rfl hdiag, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hcalc, hd1]; unfold i4V0; ring

end GenStep

/-! ## §3. Two-site covariance perturbation and angle Lipschitz bound -/

section CovPerturb

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact algebraic two-site perturbation identity: changing the activity of `y ∈ T` from `t₁` to
`t₂` moves `hcOcc x` (`x ∈ T`, `x ≠ y`) by at most `|t₁ - t₂| · b x · |ncov(min t₁ t₂, x, y)|`. -/
private lemma hcOcc_update_sub_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V → ℝ) (hb : ∀ v, 0 ≤ b v) (T : Finset V) {x y : V}
    (hx : x ∈ T) (hy : y ∈ T) (hxy : x ≠ y) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    |SCClock.hcOcc G (Function.update b y t₁) T x -
      SCClock.hcOcc G (Function.update b y t₂) T x| ≤
    |t₁ - t₂| * b x *
      |SCClkRows.ncov G (Function.update b y (min t₁ t₂)) T x y| := by
  let bt : ℝ → V → ℝ := fun t => Function.update b y t
  have hbt_nn : ∀ t, 0 ≤ t → ∀ v, 0 ≤ bt t v := fun t ht v => by
    by_cases hv : v = y
    · subst hv; simpa [bt] using ht
    · simpa [bt, hv] using hb v
  let Z0 := SCClock.Zw G b (T.erase y)
  let Z1 := SCClock.Zw G b (delN G T y)
  let Zx0 := SCClock.Zw G b ((delN G T x).erase y)
  let Zx1 := if G.Adj x y then (0 : ℝ) else SCClock.Zw G b (delN G (delN G T x) y)
  have hZ0_pos : 0 < Z0 := SCClock.Zw_pos (G := G) hb _
  have hZ1_pos : 0 < Z1 := SCClock.Zw_pos (G := G) hb _
  have hZw_eq : ∀ t, SCClock.Zw G (bt t) T = Z0 + t * Z1 := by
    intro t
    rw [SCClock.Zw_delete (bt t) hy]
    have h1 : SCClock.Zw G (bt t) (T.erase y) = Z0 :=
      SCClock.Zw_congr fun v hv => Function.update_of_ne (mem_erase.1 hv).1 t b
    have h2 : SCClock.Zw G (bt t) (delN G T y) = Z1 :=
      SCClock.Zw_congr fun v hv => by
        have hv' : v ≠ y := by unfold delN at hv; exact (mem_erase.1 (mem_filter.1 hv).1).1
        exact Function.update_of_ne hv' t b
    have hself : bt t y = t := Function.update_self y t b
    rw [h1, h2, hself]
  have hZwx_eq : ∀ t, SCClock.Zw G (bt t) (delN G T x) = Zx0 + t * Zx1 := by
    intro t
    by_cases hadj : G.Adj x y
    · have hy_not : y ∉ delN G T x := by
        unfold delN; rw [mem_filter]; intro h; exact h.2 hadj
      have her : (delN G T x).erase y = delN G T x := Finset.erase_eq_of_notMem hy_not
      simp only [Zx0, Zx1, hadj, if_true, mul_zero, add_zero, her]
      exact SCClock.Zw_congr fun v hv => Function.update_of_ne (fun h : v = y => hy_not (h ▸ hv)) t b
    · have hy_mem : y ∈ delN G T x := by
        unfold delN; rw [mem_filter, mem_erase]; exact ⟨⟨hxy.symm, hy⟩, hadj⟩
      rw [SCClock.Zw_delete (bt t) hy_mem]
      have h1 : SCClock.Zw G (bt t) ((delN G T x).erase y) = Zx0 :=
        SCClock.Zw_congr fun v hv => Function.update_of_ne (mem_erase.1 hv).1 t b
      have h2 : SCClock.Zw G (bt t) (delN G (delN G T x) y) = SCClock.Zw G b (delN G (delN G T x) y) :=
        SCClock.Zw_congr fun v hv => by
          have hv' : v ≠ y := by unfold delN at hv; exact (mem_erase.1 (mem_filter.1 hv).1).1
          exact Function.update_of_ne hv' t b
      have hself : bt t y = t := Function.update_self y t b
      simp only [Zx1, hadj, if_false, h1, h2, hself]
  have hZwy_eq : ∀ t, SCClock.Zw G (bt t) (delN G T y) = Z1 := fun t =>
    SCClock.Zw_congr fun v hv => by
      have hv' : v ≠ y := by unfold delN at hv; exact (mem_erase.1 (mem_filter.1 hv).1).1
      exact Function.update_of_ne hv' t b
  have hZwxy_eq : ∀ t, (if G.Adj x y then (0 : ℝ) else SCClock.Zw G (bt t) (delN G (delN G T x) y)) = Zx1 := by
    intro t
    by_cases hadj : G.Adj x y
    · simp [Zx1, hadj]
    · simp only [Zx1, hadj, if_false]
      exact SCClock.Zw_congr fun v hv => by
        have hv' : v ≠ y := by unfold delN at hv; exact (mem_erase.1 (mem_filter.1 hv).1).1
        exact Function.update_of_ne hv' t b
  have hocc_eq : ∀ t, 0 ≤ t → SCClock.hcOcc G (bt t) T x = b x * (Zx0 + t * Zx1) / (Z0 + t * Z1) := by
    intro t ht
    have hbx : bt t x = b x := Function.update_of_ne hxy t b
    rw [SCClock.hcOcc_eq (hbt_nn t ht) hx, hZwx_eq t, hZw_eq t, hbx]
  set tm := min t₁ t₂ with htmdef
  have htm : 0 ≤ tm := le_min ht₁ ht₂
  have hncov_eq : SCClkRows.ncov G (bt tm) T x y = (Zx1 * Z0 - Zx0 * Z1) / (Z0 + tm * Z1) ^ 2 := by
    unfold SCClkRows.ncov
    rw [if_pos ⟨hx, hy, hxy⟩, hZwxy_eq tm, hZw_eq tm, hZwx_eq tm, hZwy_eq tm]
    congr 1; ring
  have hD1 : 0 < Z0 + t₁ * Z1 := by positivity
  have hD2 : 0 < Z0 + t₂ * Z1 := by positivity
  have hDm : 0 < Z0 + tm * Z1 := by positivity
  have hdiff : SCClock.hcOcc G (bt t₁) T x - SCClock.hcOcc G (bt t₂) T x =
      (t₁ - t₂) * b x * ((Zx1 * Z0 - Zx0 * Z1) / ((Z0 + t₁ * Z1) * (Z0 + t₂ * Z1))) := by
    rw [hocc_eq t₁ ht₁, hocc_eq t₂ ht₂]
    field_simp; ring
  rw [hdiff, hncov_eq, abs_mul, abs_mul, abs_of_nonneg (hb x), abs_div, abs_div,
    abs_of_pos (mul_pos hD1 hD2), abs_of_pos (sq_pos_of_pos hDm)]
  have hden : (Z0 + tm * Z1) ^ 2 ≤ (Z0 + t₁ * Z1) * (Z0 + t₂ * Z1) := by
    have h1 : Z0 + tm * Z1 ≤ Z0 + t₁ * Z1 := by nlinarith [min_le_left t₁ t₂]
    have h2 : Z0 + tm * Z1 ≤ Z0 + t₂ * Z1 := by nlinarith [min_le_right t₁ t₂]
    nlinarith
  have hfrac : |Zx1 * Z0 - Zx0 * Z1| / ((Z0 + t₁ * Z1) * (Z0 + t₂ * Z1)) ≤
      |Zx1 * Z0 - Zx0 * Z1| / (Z0 + tm * Z1) ^ 2 :=
    div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hDm) hden
  exact mul_le_mul_of_nonneg_left hfrac (mul_nonneg (abs_nonneg _) (hb x))

/-- Deleting `y` from `T` is equivalent to setting `b y = 0` in `vacf` (and `hcOcc`). -/
private lemma vacf_erase_eq_update_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V → ℝ) (T : Finset V) {x y : V} (hy : y ∈ T) (hxy : x ≠ y) :
    SCGen.vacf G b (T.erase y) x = SCGen.vacf G (Function.update b y 0) T x := by
  unfold SCGen.vacf
  rw [SCGen.Zf_eq_Zw, SCGen.Zf_eq_Zw, SCGen.Zf_eq_Zw, SCGen.Zf_eq_Zw]
  have hden : SCClock.Zw G (Function.update b y 0) T = SCClock.Zw G b (T.erase y) := by
    rw [SCClock.Zw_delete (Function.update b y 0) hy, Function.update_self, zero_mul, add_zero]
    exact SCClock.Zw_congr fun v hv => Function.update_of_ne (mem_erase.1 hv).1 0 b
  have hnum : SCClock.Zw G (Function.update b y 0) (T.erase x) =
      SCClock.Zw G b ((T.erase y).erase x) := by
    have hy' : y ∈ T.erase x := mem_erase.2 ⟨hxy.symm, hy⟩
    rw [SCClock.Zw_delete (Function.update b y 0) hy', Function.update_self, zero_mul, add_zero]
    rw [Finset.erase_right_comm]
    exact SCClock.Zw_congr fun v hv => Function.update_of_ne (mem_erase.1 (mem_erase.1 hv).2).1 0 b
  rw [hden, hnum]

/-- `vacf = 1 - hcOcc` when `x ∈ T` and `b ≥ 0`. -/
private lemma vacf_eq_one_sub_hcOcc (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V → ℝ) (hb : ∀ v, 0 ≤ b v) {T : Finset V} {x : V} (hx : x ∈ T) :
    SCGen.vacf G b T x = 1 - SCClock.hcOcc G b T x := by
  unfold SCGen.vacf
  rw [SCGen.Zf_eq_Zw, SCGen.Zf_eq_Zw, SCClock.hcOcc_eq hb hx]
  have hZ : SCClock.Zw G b T ≠ 0 := (SCClock.Zw_pos (G := G) hb T).ne'
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hZ, SCClock.Zw_delete b hx]

/-- `|N(x, y)| ≤ Bsup` (local copy of `SCClkSib.le_Bsup` without importing `SCClkSibBasic`). -/
private lemma le_Bsup_local (G : SimpleGraph V) [DecidableRel G.Adj] {T X : Finset V} {v : V}
    {b : V → ℝ} (hb : SCClkSib.SibAdm d T X b) {i i' : V} (hi : i ∈ T) (hi' : i' ∈ T)
    (hne : i ≠ i') (hvi : G.Adj v i) (hvi' : G.Adj v i') :
    |SCClkRows.ncov G b T i i'| ≤ SCClkSib.Bsup G d T X v := by
  have hbdd : BddAbove (SCClkSib.sibVals G d T X v) := by
    refine ⟨1, ?_⟩
    rintro s ⟨b', hb', a, ha, a', ha', hne', _, _, rfl⟩
    unfold SCClkRows.ncov
    rw [if_pos ⟨ha, ha', hne'⟩]
    have hnn : ∀ u, 0 ≤ b' u := fun u => (hb'.1 u).1
    have hZ1 : 1 ≤ SCClock.Zw G b' T := SCClock.one_le_Zw (G := G) hnn T
    have hZpos : 0 < SCClock.Zw G b' T := by linarith
    have hmono : ∀ S₁ S₂ : Finset V, S₁ ⊆ S₂ → SCClock.Zw G b' S₁ ≤ SCClock.Zw G b' S₂ := by
      intro S₁ S₂ hS
      unfold SCClock.Zw
      refine sum_le_sum_of_subset_of_nonneg (fun J hJ => ?_) (fun J _ _ => prod_nonneg fun u _ => hnn u)
      rw [SCClock.mem_indepSets] at hJ ⊢
      exact ⟨hJ.1.trans hS, hJ.2⟩
    have hsub : ∀ S u, delN G S u ⊆ S := fun S u x hx => by
      unfold delN at hx; exact (mem_erase.1 (mem_filter.1 hx).1).2
    have hZa0 : 0 ≤ SCClock.Zw G b' (delN G T a) := (SCClock.Zw_pos (G := G) hnn _).le
    have hZa : SCClock.Zw G b' (delN G T a) ≤ SCClock.Zw G b' T := hmono _ _ (hsub T a)
    have hZa'0 : 0 ≤ SCClock.Zw G b' (delN G T a') := (SCClock.Zw_pos (G := G) hnn _).le
    have hZa' : SCClock.Zw G b' (delN G T a') ≤ SCClock.Zw G b' T := hmono _ _ (hsub T a')
    have hZaa0 : 0 ≤ (if G.Adj a a' then (0 : ℝ) else SCClock.Zw G b' (delN G (delN G T a) a')) := by
      split_ifs
      · exact le_rfl
      · exact (SCClock.Zw_pos (G := G) hnn _).le
    have hZaa : (if G.Adj a a' then (0 : ℝ) else SCClock.Zw G b' (delN G (delN G T a) a')) ≤
        SCClock.Zw G b' T := by
      split_ifs
      · exact hZpos.le
      · exact hmono _ _ ((hsub _ _).trans (hsub _ _))
    rw [abs_div, abs_of_pos (sq_pos_of_pos hZpos), div_le_one (sq_pos_of_pos hZpos), abs_le]
    constructor <;> nlinarith
  exact le_csSup hbdd ⟨b, hb, i, hi, i', hi', hne, hvi, hvi', rfl⟩

private lemma Bsup_nonneg_local (G : SimpleGraph V) [DecidableRel G.Adj] (T X : Finset V) (v : V) :
    0 ≤ SCClkSib.Bsup G d T X v :=
  Real.sSup_nonneg fun s hs => by rcases hs with ⟨_, _, _, _, _, _, _, _, _, rfl⟩; exact abs_nonneg _

/-- Upper bound `vacf ≤ z_max < 1` for a vertex at critical activity with at most `d` neighbors. -/
private lemma vacf_le_zmax (hd : 2 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V → ℝ) (hb0 : ∀ u, 0 ≤ b u) (hb1 : ∀ u, b u ≤ lamc d)
    {T : Finset V} {v : V} (hv : v ∈ T) (hbv : b v = lamc d)
    (hdeg : ((T.erase v).filter (G.Adj v)).card ≤ d) :
    SCGen.vacf G b T v ≤ 1 / (1 + lamc d * (1 / (1 + lamc d)) ^ d) := by
  have hl := lamc_pos hd
  let l := ((T.erase v).filter (G.Adj v)).toList
  have hl_nd : l.Nodup := Finset.nodup_toList _
  have hl_sub : (T.erase v) \ l.toFinset = delN G T v := by
    ext u
    simp only [l, mem_sdiff, List.mem_toFinset, Finset.mem_toList, mem_filter, mem_erase, delN]
    tauto
  have hZ : ∀ R ⊆ T, SCGen.Zf G b R ≠ 0 := fun R _ =>
    (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hb0 R)).ne'
  have hrec := SCGen.op_rec (G := G) b hv l hl_sub hZ
  have hlen : (SCGen.kids (T.erase v) l).length ≤ d := by
    rw [SCGen.length_kids]; simpa [l] using hdeg
  have hprod_ge : (1 / (1 + lamc d)) ^ d ≤
      ((SCGen.kids (T.erase v) l).map (fun p => SCGen.vacf G b p.1 p.2)).prod := by
    have hbase : 1 / (1 + lamc d) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have hbase0 : 0 ≤ 1 / (1 + lamc d) := by positivity
    have h1 : (1 / (1 + lamc d)) ^ (SCGen.kids (T.erase v) l).length ≤
        ((SCGen.kids (T.erase v) l).map (fun p => SCGen.vacf G b p.1 p.2)).prod := by
      clear hlen hrec
      induction SCGen.kids (T.erase v) l with
      | nil => simp
      | cons p ps ih =>
        simp only [List.length_cons, pow_succ, List.map_cons, List.prod_cons]
        have hp := (SCGen.vacf_bounds (G := G) hb0 hb1 p.1 p.2).1
        rw [mul_comm ((1 / (1 + lamc d)) ^ ps.length)]
        exact mul_le_mul hp ih (pow_nonneg hbase0 _) (le_trans hbase0 hp)
    exact (pow_le_pow_of_le_one hbase0 hbase hlen).trans h1
  have hvac_pos : 0 < SCGen.vacf G b T v :=
    lt_of_lt_of_le (by positivity) (SCGen.vacf_bounds (G := G) hb0 hb1 T v).1
  have hinv_ge : 1 + lamc d * (1 / (1 + lamc d)) ^ d ≤ 1 / SCGen.vacf G b T v := by
    rw [hrec, hbv]; nlinarith
  rw [le_div_iff₀ hvac_pos] at hinv_ge
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- `am_ang` is Lipschitz on any compact subinterval `[z_min, z_max] ⊂ (0, 1)`. -/
private lemma am_ang_lip_on {zmin zmax : ℝ} (hz0 : 0 < zmin) (hz1 : zmax < 1)
    {z₁ z₂ : ℝ} (h1 : zmin ≤ z₁ ∧ z₁ ≤ zmax) (h2 : zmin ≤ z₂ ∧ z₂ ≤ zmax) :
    |am_ang z₁ - am_ang z₂| ≤ (1 / (2 * zmin * Real.sqrt (1 - zmax))) * |z₁ - z₂| := by
  have hderiv : ∀ z ∈ Set.Icc zmin zmax,
      HasDerivAt am_ang (-(1 / (2 * z * Real.sqrt (1 - z)))) z := by
    intro z ⟨hzl, hzu⟩
    have hzpos : 0 < z := lt_of_lt_of_le hz0 hzl
    have h1z : 0 < 1 - z := by linarith
    have hinv_sub : 0 < 1 / z - 1 := by
      rw [sub_pos, lt_div_iff₀ hzpos]; linarith
    have hd1 : HasDerivAt (fun t => 1 / t - 1) (-(1 / z ^ 2)) z := by
      have h := (hasDerivAt_inv hzpos.ne').sub_const 1
      simpa [one_div] using h
    have hd2 : HasDerivAt (fun t => Real.sqrt (1 / t - 1))
        (-(1 / z ^ 2) / (2 * Real.sqrt (1 / z - 1))) z :=
      hd1.sqrt hinv_sub.ne'
    have hd3 := hd2.arsinh
    refine hd3.congr_deriv ?_
    have hsq : 1 + Real.sqrt (1 / z - 1) ^ 2 = 1 / z := by
      rw [Real.sq_sqrt hinv_sub.le]; ring
    rw [smul_eq_mul, hsq]
    have hs1 : Real.sqrt (1 / z) = 1 / Real.sqrt z := by
      rw [one_div, Real.sqrt_inv, one_div]
    have hs2 : Real.sqrt (1 / z - 1) = Real.sqrt (1 - z) / Real.sqrt z := by
      have : 1 / z - 1 = (1 - z) / z := by field_simp
      rw [this, Real.sqrt_div h1z.le]
    rw [hs1, hs2]
    have hsz : Real.sqrt z ≠ 0 := (Real.sqrt_pos.2 hzpos).ne'
    have hs1z : Real.sqrt (1 - z) ≠ 0 := (Real.sqrt_pos.2 h1z).ne'
    have hsz2 : Real.sqrt z ^ 2 = z := Real.sq_sqrt hzpos.le
    field_simp
    nlinarith [hsz2]
  have hbound : ∀ z ∈ Set.Icc zmin zmax,
      |-(1 / (2 * z * Real.sqrt (1 - z)))| ≤ 1 / (2 * zmin * Real.sqrt (1 - zmax)) := by
    intro z ⟨hzl, hzu⟩
    have hzpos : 0 < z := lt_of_lt_of_le hz0 hzl
    have h1zm : 0 < 1 - zmax := by linarith
    have h1z : 0 < 1 - z := by linarith
    rw [abs_neg, abs_of_pos (by positivity)]
    apply one_div_le_one_div_of_le (by positivity)
    have hsq : Real.sqrt (1 - zmax) ≤ Real.sqrt (1 - z) := Real.sqrt_le_sqrt (by linarith)
    nlinarith [Real.sqrt_nonneg (1 - zmax), Real.sqrt_nonneg (1 - z)]
  rcases lt_trichotomy z₁ z₂ with hlt | rfl | hgt
  · have hcont : ContinuousOn am_ang (Set.Icc z₁ z₂) := fun z hz =>
      (hderiv z ⟨h1.1.trans hz.1, hz.2.trans h2.2⟩).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope am_ang
      (fun z => -(1 / (2 * z * Real.sqrt (1 - z)))) hlt hcont
      (fun z hz => hderiv z ⟨h1.1.trans hz.1.le, hz.2.le.trans h2.2⟩)
    have hdiff : am_ang z₂ - am_ang z₁ = -(1 / (2 * c * Real.sqrt (1 - c))) * (z₂ - z₁) := by
      rw [hslope]; field_simp
    rw [abs_sub_comm, hdiff, abs_mul, abs_sub_comm z₁ z₂]
    exact mul_le_mul_of_nonneg_right (hbound c ⟨h1.1.trans hc.1.le, hc.2.le.trans h2.2⟩) (abs_nonneg _)
  · simp
  · have hcont : ContinuousOn am_ang (Set.Icc z₂ z₁) := fun z hz =>
      (hderiv z ⟨h2.1.trans hz.1, hz.2.trans h1.2⟩).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope am_ang
      (fun z => -(1 / (2 * z * Real.sqrt (1 - z)))) hgt hcont
      (fun z hz => hderiv z ⟨h2.1.trans hz.1.le, hz.2.le.trans h1.2⟩)
    have hdiff : am_ang z₁ - am_ang z₂ = -(1 / (2 * c * Real.sqrt (1 - c))) * (z₁ - z₂) := by
      rw [hslope]; field_simp
    rw [hdiff, abs_mul]
    exact mul_le_mul_of_nonneg_right (hbound c ⟨h2.1.trans hc.1.le, hc.2.le.trans h1.2⟩) (abs_nonneg _)

end CovPerturb

/-! ## §4. Auxiliary process `L_j`, bare-path invariants, and angle smallness -/

section ProcessL

/-- Vacancy-side scalar `ℓ_a(0) = 1 + a / (d - 1)`. -/
private def lFac0 (d : ℕ) (a : ℝ) : ℝ := 1 + a / ((d : ℝ) - 1)

/-- Activity multiplier `ℓ_a(1) / ℓ_a(0) = (1 - a) / (1 + a / (d - 1))`. -/
private def lMult (d : ℕ) (a : ℝ) : ℝ := (1 - a) / lFac0 d a

private lemma lFac0_bounds (hd : 2 ≤ d) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    1 ≤ lFac0 d a ∧ lFac0 d a ≤ (qd d)⁻¹ := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  unfold lFac0 qd
  constructor
  · have : 0 ≤ a / ((d : ℝ) - 1) := div_nonneg ha0 hd1.le
    linarith
  · have hq : (((d : ℝ) - 1) / d)⁻¹ = 1 + 1 / ((d : ℝ) - 1) := by
      have hd0 : (d : ℝ) ≠ 0 := by linarith
      field_simp; ring
    rw [hq]
    have : a / ((d : ℝ) - 1) ≤ 1 / ((d : ℝ) - 1) := div_le_div_of_nonneg_right ha1 hd1.le
    linarith

private lemma lMult_bounds (hd : 2 ≤ d) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    0 ≤ lMult d a ∧ lMult d a ≤ 1 := by
  have h1 := (lFac0_bounds hd ha0 ha1).1
  unfold lMult
  constructor
  · exact div_nonneg (by linarith) (by linarith)
  · rw [div_le_one (by linarith)]; linarith

/-- Factorizing `ℓ_a(σ_u) = 1 + a X_u` into `lFac0` and the activity multiplier `lMult`. -/
private lemma ell_eq_lFac0_mul (hd : 2 ≤ d) {V : Type*} [DecidableEq V] (a : ℝ) (ha0 : 0 ≤ a)
    (I : Finset V) (u : V) :
    1 + a * Xsp (d := d) I (some u) = lFac0 d a * (if u ∈ I then lMult d a else 1) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hfac_pos : 0 < lFac0 d a := by
    unfold lFac0; have : 0 ≤ a / ((d : ℝ) - 1) := div_nonneg ha0 hd1.le; linarith
  have hq : (qd d)⁻¹ - 1 = 1 / ((d : ℝ) - 1) := by
    unfold qd; rw [inv_div]; field_simp [hd1.ne']; ring
  simp only [Xsp, spinO, spinV, lMult]
  by_cases hu : u ∈ I
  · rw [if_pos hu, if_pos hu]
    simp only [sub_self, zero_div, zero_sub, mul_neg, mul_one]
    field_simp [hfac_pos.ne']; ring
  · rw [if_neg hu, if_neg hu]
    simp only [sub_zero, one_div, mul_one]
    rw [hq]; unfold lFac0; ring

private lemma ell_none_eq_lFac0 (hd : 2 ≤ d) {V : Type*} [DecidableEq V] (a : ℝ) (I : Finset V) :
    1 + a * Xsp (d := d) I none = lFac0 d a := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  unfold Xsp spinO lFac0 qd
  field_simp; ring

/-- Real side-slot label `p₀ + x D + y E + τ ε`. -/
private def i4SideLab {m t : ℕ} (Qd : Quadrature d m) (x y τ : ℝ) (w : Word d t)
    (ρ : Fin t → Fin m) (ε : Fin t → Fin d → Bool) (k : Fin t) (s : Fin d) : ℝ :=
  p0 d + x * dirDs Qd ρ k + y * dirEs Qd w ρ k s + τ * SCProb.sgn (ε k s)

/-- Step label for `L_j`: deterministic `m(x)` on the chosen slot, `i4SideLab` on side slots. -/
private def i4StepLab {m t : ℕ} (Qd : Quadrature d m) (x y τ : ℝ) (w : Word d t)
    (ρ : Fin t → Fin m) (ε : Fin t → Fin d → Bool) (k : Fin t) (s : Fin d) : ℝ :=
  if s = (letterAt w k).1 (letterAt w k).2 then i4m d x else i4SideLab Qd x y τ w ρ ε k s

private lemma i4StepLab_castSucc {m t : ℕ} (Qd : Quadrature d m) (x y τ : ℝ) (w : Word d t)
    (ℓ : Letter d) (ρ : Fin t → Fin m) (l : Fin m) (ε : Fin t → Fin d → Bool)
    (εnew : Fin d → Bool) (k : Fin t) (s : Fin d) :
    i4StepLab Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) k.castSucc s =
      i4StepLab Qd x y τ w ρ ε k s := by
  have hrev : Fin.rev k.castSucc = (Fin.rev k).succ := by
    ext; simp [Fin.rev]; omega
  have hlet : letterAt (ext w ℓ) k.castSucc = letterAt w k := by
    unfold letterAt ext; rw [hrev, Fin.cons_succ]
  have hρ : (Fin.cons l ρ : Fin (t + 1) → Fin m) (Fin.rev k.castSucc) = ρ (Fin.rev k) := by
    rw [hrev]; exact Fin.cons_succ (α := fun _ => Fin m) l ρ (Fin.rev k)
  have hε : (Fin.snoc ε εnew : Fin (t + 1) → Fin d → Bool) k.castSucc s = ε k s := by
    rw [Fin.snoc_castSucc (α := fun _ => Fin d → Bool)]
  unfold i4StepLab i4SideLab dirDs dirEs
  rw [hlet, hρ, hε]

private lemma i4StepLab_last {m t : ℕ} (Qd : Quadrature d m) (x y τ : ℝ) (w : Word d t)
    (ℓ : Letter d) (ρ : Fin t → Fin m) (l : Fin m) (ε : Fin t → Fin d → Bool)
    (εnew : Fin d → Bool) (s : Fin d) :
    i4StepLab Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) (Fin.last t) s =
      i4m d x + stepXi Qd x y τ (ℓ.1 ℓ.2) l (fun u => decide (ℓ.1.symm u < ℓ.2)) εnew s := by
  have hrev : Fin.rev (Fin.last t) = 0 := by ext; simp [Fin.rev]
  have hlet : letterAt (ext w ℓ) (Fin.last t) = ℓ := by
    unfold letterAt ext; rw [hrev, Fin.cons_zero]
  have hρ : (Fin.cons l ρ : Fin (t + 1) → Fin m) (Fin.rev (Fin.last t)) = l := by
    rw [hrev]; exact Fin.cons_zero (α := fun _ => Fin m) l ρ
  have hε : (Fin.snoc ε εnew : Fin (t + 1) → Fin d → Bool) (Fin.last t) s = εnew s := by
    rw [Fin.snoc_last (α := fun _ => Fin d → Bool)]
  unfold i4StepLab i4SideLab dirDs dirEs stepXi i4m markOf
  rw [hlet, hρ, hε]
  by_cases hsc : s = ℓ.1 ℓ.2
  · simp [hsc]
  · rw [if_neg hsc, if_neg hsc]
    by_cases hlt : ℓ.1.symm s < ℓ.2
    · simp [hlt]; ring
    · simp [hlt]; ring

section BareInv

variable {V : Type*} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)

/-- The set of departed pivots `P_t = {v_0, ..., v_{t-1}}`. -/
private def pivSet {t : ℕ} (w : Word d t) : Finset V := Finset.univ.image (pivAt P w)

/-- Remaining vertices outside the departed pivots: `T_t = P.S \ P_t`. -/
private def remV {t : ℕ} (w : Word d t) : Finset V := P.S \ pivSet P w

/-- Full bare-walk invariant on a bare-live word `w : Word d t` with `bareRun w = some bs`. -/
private structure BareInv {t : ℕ} (w : Word d t) (bs : BareState V) : Prop where
  visited_eq : bs.visited = insert bs.cur (pivSet P w)
  cur_not_piv : bs.cur ∉ pivSet P w
  visited_sub : bs.visited ⊆ P.S
  barePath_toFinset : (SCGreen.barePath P w).toFinset = bs.visited
  pred_none : bs.pred = none → t = 0 ∧ bs.cur = P.root
  pred_some : ∀ x, bs.pred = some x → x ∈ pivSet P w ∧ P.G.Adj bs.cur x ∧
    ∃ (ht : 0 < t), x = pivAt P w ⟨t - 1, Nat.sub_lt ht zero_lt_one⟩ ∧
      slotAt P w ⟨t - 1, Nat.sub_lt ht zero_lt_one⟩
        ((letterAt w ⟨t - 1, Nat.sub_lt ht zero_lt_one⟩).1
          (letterAt w ⟨t - 1, Nat.sub_lt ht zero_lt_one⟩).2) = some bs.cur
  piv_inj : Function.Injective (pivAt P w)
  slot_next : ∀ (k : Fin t) (hk : k.1 + 1 < t),
    slotAt P w k ((letterAt w k).1 (letterAt w k).2) = some (pivAt P w ⟨k.1 + 1, hk⟩)
  bareAt_some : ∀ k : Fin t, ∃ bsk, bareAt P w k = some bsk ∧
    bsk.cur = pivAt P w k ∧
    bsk.visited ⊆ bs.visited ∧
    (∀ i : Fin t, i ≤ k → pivAt P w i ∈ bsk.visited) ∧
    (∀ i : Fin t, k < i → pivAt P w i ∉ bsk.visited) ∧
    bs.cur ∉ bsk.visited

private lemma pivSet_ext {t : ℕ} (w : Word d t) (ℓ : Letter d) (bs : BareState V)
    (hbs : P.bareRun w = some bs) :
    pivSet P (ext w ℓ) = insert bs.cur (pivSet P w) := by
  ext v
  simp only [pivSet, mem_image, mem_univ, true_and, mem_insert]
  constructor
  · rintro ⟨k, rfl⟩
    refine Fin.lastCases ?_ (fun k' => ?_) k
    · left; unfold pivAt; rw [AH.bareAt_last]; simp [ext, hbs]
    · right; exact ⟨k', by rw [AH.pivAt_castSucc]; simp [ext]⟩
  · rintro (rfl | ⟨k', rfl⟩)
    · exact ⟨Fin.last t, by unfold pivAt; rw [AH.bareAt_last]; simp [ext, hbs]⟩
    · exact ⟨k'.castSucc, by rw [AH.pivAt_castSucc]; simp [ext]⟩

private lemma bareRun_inv : ∀ {t : ℕ} (w : Word d t) (bs : BareState V),
    P.bareRun w = some bs → BareInv P w bs
  | 0, w, bs, hbs => by
    simp only [DirectedProblem.bareRun, Option.some.injEq] at hbs
    subst hbs
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [pivSet]
    · simp [pivSet]
    · simp [P.root_mem]
    · simp [SCGreen.barePath]
    · intro _; exact ⟨rfl, rfl⟩
    · intro x hx; cases hx
    · intro k₁; exact k₁.elim0
    · intro k; exact k.elim0
    · intro k; exact k.elim0
  | t + 1, w, bs, hbs => by
    have hw : w = ext (Fin.tail w) (w 0) := (Fin.cons_self_tail w).symm
    have hbs' := hbs
    rw [hw, P.bareRun_ext] at hbs'
    obtain ⟨bs0, hbs0, hstep⟩ := Option.bind_eq_some_iff.1 hbs'
    have I := bareRun_inv (Fin.tail w) bs0 hbs0
    unfold DirectedProblem.bareStep at hstep
    cases hsl : P.slots bs0.cur bs0.pred ((w 0).1 (w 0).2) with
    | none => rw [hsl] at hstep; simp at hstep
    | some u =>
      rw [hsl] at hstep; dsimp only at hstep
      split_ifs at hstep with hu
      · obtain ⟨huS, hunv⟩ := hu
        have hbeq : bs = ⟨insert u bs0.visited, u, some bs0.cur⟩ := (Option.some.inj hstep).symm
        subst hbeq
        have hpiv : pivSet P w = bs0.visited := by
          rw [hw, pivSet_ext P (Fin.tail w) (w 0) bs0 hbs0, I.visited_eq]
        have hlast_piv : pivAt P w (Fin.last t) = bs0.cur := by
          unfold pivAt; rw [AH.bareAt_last, hbs0]
        have hlast_slot : slotAt P w (Fin.last t) ((letterAt w (Fin.last t)).1 (letterAt w (Fin.last t)).2) = some u := by
          unfold slotAt; rw [AH.bareAt_last, AH.letterAt_last, hbs0]; exact hsl
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [hpiv]
        · rw [hpiv]; exact hunv
        · intro x hx
          rcases mem_insert.1 hx with rfl | hx'
          · exact huS
          · exact I.visited_sub hx'
        · simp only [SCGreen.barePath, hbs, List.toFinset_cons, I.barePath_toFinset]
        · intro h; cases h
        · intro x hx
          have hxe : x = bs0.cur := (Option.some.inj hx).symm
          subst hxe
          refine ⟨?_, (P.slot_adj _ _ _ _ hsl).1.symm, Nat.succ_pos t, ?_, ?_⟩
          · rw [hpiv, I.visited_eq]; exact mem_insert_self _ _
          · simpa [Fin.last] using hlast_piv.symm
          · simpa [Fin.last] using hlast_slot
        · intro k₁ k₂
          refine Fin.lastCases ?_ (fun k₁' => ?_) k₁ <;> refine Fin.lastCases ?_ (fun k₂' => ?_) k₂
          · intro _; rfl
          · intro h
            rw [hlast_piv, AH.pivAt_castSucc] at h
            exact absurd (h ▸ mem_image.2 ⟨k₂', mem_univ _, rfl⟩) I.cur_not_piv
          · intro h
            rw [AH.pivAt_castSucc, hlast_piv] at h
            exact absurd (h.symm ▸ mem_image.2 ⟨k₁', mem_univ _, rfl⟩) I.cur_not_piv
          · intro h
            rw [AH.pivAt_castSucc, AH.pivAt_castSucc] at h
            exact congrArg Fin.castSucc (I.piv_inj h)
        · intro k
          refine Fin.lastCases ?_ (fun k' => ?_) k
          · intro hk; simp at hk
          · intro hk
            have hk' : k'.1 + 1 < t + 1 := hk
            rw [AH.slotAt_castSucc, AH.letterAt_castSucc]
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hk') with hlt | heq
            · have h2 := I.slot_next k' hlt
              have hp2 : pivAt P w ⟨k'.castSucc.1 + 1, hk⟩ = pivAt P (Fin.tail w) ⟨k'.1 + 1, hlt⟩ := by
                have e : (⟨k'.castSucc.1 + 1, hk⟩ : Fin (t + 1)) = (⟨k'.1 + 1, hlt⟩ : Fin t).castSucc := by
                  ext; rfl
                rw [e, AH.pivAt_castSucc]
              rw [hp2]; exact h2
            · have hpred_some : bs0.pred ≠ none := by
                intro hnone
                have := (I.pred_none hnone).1
                omega
              cases hp0 : bs0.pred with
              | none => exact absurd hp0 hpred_some
              | some x =>
                obtain ⟨_, _, ht0, _, hslot_last⟩ := I.pred_some x hp0
                have hfin : (⟨k'.castSucc.1 + 1, hk⟩ : Fin (t + 1)) = Fin.last t := by
                  ext; simp [Fin.last]; omega
                have hkeq : k' = ⟨t - 1, Nat.sub_lt ht0 zero_lt_one⟩ := by ext; simp; omega
                rw [hfin, hlast_piv, hkeq]
                exact hslot_last
        · intro k
          refine Fin.lastCases ?_ (fun k' => ?_) k
          · refine ⟨bs0, by rw [AH.bareAt_last, hbs0], hlast_piv.symm,
              subset_insert u bs0.visited, ?_, ?_, hunv⟩
            · intro i _
              rw [← hpiv]; exact mem_image.2 ⟨i, mem_univ _, rfl⟩
            · intro i hi; exact absurd hi (not_lt.2 (Fin.le_last i))
          · obtain ⟨bsk, hbsk, hcur, hsub, hle, hgt, hnc⟩ := I.bareAt_some k'
            refine ⟨bsk, by rw [AH.bareAt_castSucc, hbsk], by rw [AH.pivAt_castSucc, hcur],
              hsub.trans (subset_insert u bs0.visited), ?_, ?_, fun hu' => hunv (hsub hu')⟩
            · intro i hi
              refine Fin.lastCases ?_ (fun i' => ?_) i hi
              · intro h; exact absurd h (not_le.2 (Fin.castSucc_lt_last k'))
              · intro h; rw [AH.pivAt_castSucc]; exact hle i' (Fin.castSucc_le_castSucc_iff.1 h)
            · intro i hi
              refine Fin.lastCases ?_ (fun i' => ?_) i hi
              · intro _; rw [hlast_piv]; exact hnc
              · intro h; rw [AH.pivAt_castSucc]; exact hgt i' (Fin.castSucc_lt_castSucc_iff.1 h)

private lemma extV_eq_erase_remV {t : ℕ} (w : Word d t) (bs : BareState V)
    (hbs : P.bareRun w = some bs) :
    SCClkRows.extV P (SCGreen.barePath P w) = (remV P w).erase bs.cur := by
  have I := bareRun_inv P w bs hbs
  unfold SCClkRows.extV remV
  rw [I.barePath_toFinset, I.visited_eq]
  ext x
  simp only [mem_sdiff, mem_insert, mem_erase]
  tauto

private lemma remV_ext {t : ℕ} (w : Word d t) (ℓ : Letter d) (bs : BareState V)
    (hbs : P.bareRun w = some bs) :
    remV P (ext w ℓ) = (remV P w).erase bs.cur := by
  unfold remV
  rw [pivSet_ext P w ℓ bs hbs]
  ext x; simp only [mem_sdiff, mem_insert, mem_erase]; tauto

private lemma indepSets_GS_eq_G {T : Finset V} (hT : T ⊆ P.S) :
    indepSets P.GS T = indepSets P.G T := by
  ext J
  rw [SCClock.mem_indepSets, SCClock.mem_indepSets]
  simp only [IsIndep, DirectedProblem.GS]
  constructor
  · rintro ⟨hJT, hI⟩
    exact ⟨hJT, fun x hx y hy hadj => hI x hx y hy ⟨hadj, hT (hJT hx), hT (hJT hy)⟩⟩
  · rintro ⟨hJT, hI⟩
    exact ⟨hJT, fun x hx y hy hadj => hI x hx y hy hadj.1⟩

private lemma Z_GS_eq_G (lam : ℝ) : Z P.GS lam P.S = Z P.G lam P.S := by
  unfold Z; rw [indepSets_GS_eq_G P subset_rfl]

/-- Scalar product `C_t` of `L_t`. -/
private def i4C {m t : ℕ} (Qd : Quadrature d m) (x y τ : ℝ) (w : Word d t)
    (ρ : Fin t → Fin m) (ε : Fin t → Fin d → Bool) : ℝ :=
  ∏ k : Fin t, ∏ s : Fin d,
    if ∃ u ∈ remV P w, slotAt P w k s = some u then
      lFac0 d (i4StepLab Qd x y τ w ρ ε k s)
    else 1

/-- Effective activity vector `b_t` of `L_t`. -/
private def i4Act {m t : ℕ} (Qd : Quadrature d m) (x y τ : ℝ) (w : Word d t)
    (ρ : Fin t → Fin m) (ε : Fin t → Fin d → Bool) (u : V) : ℝ :=
  lamc d * ∏ k : Fin t, ∏ s : Fin d,
    if slotAt P w k s = some u then lMult d (i4StepLab Qd x y τ w ρ ε k s) else 1

/-- The auxiliary process `L_t` (`priority.tex` eq. `eq:realL`). -/
private def i4L {m : ℕ} (Qd : Quadrature d m) (x y τ : ℝ) {t : ℕ} (w : Word d t)
    (ρ : Fin t → Fin m) (ε : Fin t → Fin d → Bool) : ℝ :=
  if (P.bareRun w).isSome then
    (qd d)⁻¹ ^ t * i4C P Qd x y τ w ρ ε *
      (SCClock.Zw P.GS (i4Act P Qd x y τ w ρ ε) (remV P w) / Z P.GS (lamc d) P.S)
  else 0

/-- Activity vector with the current pivot restored to `λ_c`. -/
private def i4RestAct {m t : ℕ} (Qd : Quadrature d m) (x y τ : ℝ) (w : Word d t)
    (ρ : Fin t → Fin m) (ε : Fin t → Fin d → Bool) : V → ℝ :=
  match P.bareRun w with
  | some bs => Function.update (i4Act P Qd x y τ w ρ ε) bs.cur (lamc d)
  | none => fun _ => lamc d

/-- Centered angle error `a` of the current pivot in the restored measure. -/
private def i4Ang {m t : ℕ} (Qd : Quadrature d m) (x y τ : ℝ) (w : Word d t)
    (ρ : Fin t → Fin m) (ε : Fin t → Fin d → Bool) : ℝ :=
  match P.bareRun w with
  | some bs =>
      am_ang (SCGen.vacf P.GS (i4RestAct P Qd x y τ w ρ ε) (remV P w) bs.cur) - am_y0 d
  | none => 0

private lemma i4Act_bounds (hd : 2 ≤ d) {m t : ℕ} (Qd : Quadrature d m) (x y τ : ℝ)
    (w : Word d t) (ρ : Fin t → Fin m) (ε : Fin t → Fin d → Bool)
    (hlab : ∀ k s, 0 ≤ i4StepLab Qd x y τ w ρ ε k s ∧ i4StepLab Qd x y τ w ρ ε k s ≤ 1) (u : V) :
    0 ≤ i4Act P Qd x y τ w ρ ε u ∧ i4Act P Qd x y τ w ρ ε u ≤ lamc d := by
  have hl := (lamc_pos hd).le
  have hp0 : 0 ≤ ∏ k : Fin t, ∏ s : Fin d,
      if slotAt P w k s = some u then lMult d (i4StepLab Qd x y τ w ρ ε k s) else 1 :=
    prod_nonneg fun k _ => prod_nonneg fun s _ => by
      split_ifs
      · exact (lMult_bounds hd (hlab k s).1 (hlab k s).2).1
      · exact zero_le_one
  have hp1 : (∏ k : Fin t, ∏ s : Fin d,
      if slotAt P w k s = some u then lMult d (i4StepLab Qd x y τ w ρ ε k s) else 1) ≤ 1 :=
    prod_le_one₀ (fun k _ => prod_nonneg fun s _ => by
      split_ifs
      · exact (lMult_bounds hd (hlab k s).1 (hlab k s).2).1
      · exact zero_le_one)
      (fun k _ => prod_le_one₀ (fun s _ => by
        split_ifs
        · exact (lMult_bounds hd (hlab k s).1 (hlab k s).2).1
        · exact zero_le_one)
        (fun s _ => by
          split_ifs
          · exact (lMult_bounds hd (hlab k s).1 (hlab k s).2).2
          · exact le_rfl))
  unfold i4Act
  exact ⟨mul_nonneg hl hp0, mul_le_of_le_one_right hl hp1⟩

private lemma i4RestAct_bounds (hd : 2 ≤ d) {m t : ℕ} (Qd : Quadrature d m) (x y τ : ℝ)
    (w : Word d t) (ρ : Fin t → Fin m) (ε : Fin t → Fin d → Bool)
    (hlab : ∀ k s, 0 ≤ i4StepLab Qd x y τ w ρ ε k s ∧ i4StepLab Qd x y τ w ρ ε k s ≤ 1) (u : V) :
    0 ≤ i4RestAct P Qd x y τ w ρ ε u ∧ i4RestAct P Qd x y τ w ρ ε u ≤ lamc d := by
  unfold i4RestAct
  cases P.bareRun w with
  | none => exact ⟨(lamc_pos hd).le, le_rfl⟩
  | some bs =>
    dsimp only
    by_cases hu : u = bs.cur
    · subst hu; rw [Function.update_self]; exact ⟨(lamc_pos hd).le, le_rfl⟩
    · rw [Function.update_of_ne hu]; exact i4Act_bounds P hd Qd x y τ w ρ ε hlab u

private lemma i4Ang_abs_le (hd : 2 ≤ d) {m t : ℕ} (Qd : Quadrature d m) (x y τ : ℝ)
    (w : Word d t) (ρ : Fin t → Fin m) (ε : Fin t → Fin d → Bool)
    (hlab : ∀ k s, 0 ≤ i4StepLab Qd x y τ w ρ ε k s ∧ i4StepLab Qd x y τ w ρ ε k s ≤ 1) :
    |i4Ang P Qd x y τ w ρ ε| ≤ am_A0 d := by
  unfold i4Ang
  cases hbs : P.bareRun w with
  | none => simp [(cs_A0_pos hd).le]
  | some bs =>
    have hb := i4RestAct_bounds P hd Qd x y τ w ρ ε hlab
    have hvb := SCGen.vacf_bounds (G := P.GS) (fun u => (hb u).1) (fun u => (hb u).2) (remV P w) bs.cur
    have ha0 := am_ang_nonneg (SCGen.vacf P.GS (i4RestAct P Qd x y τ w ρ ε) (remV P w) bs.cur)
    have ha1 := am_ang_le hd hvb.1
    have hy0 := am_y0_nonneg d
    have hy1 := am_y0_le_A0 hd
    rw [abs_le]; constructor <;> linarith

private lemma i4Act_sibAdm (hd : 2 ≤ d) {m t : ℕ} (Qd : Quadrature d m) (x y τ : ℝ)
    (w : Word d t) (ρ : Fin t → Fin m) (ε : Fin t → Fin d → Bool)
    (hlab : ∀ k s, 0 ≤ i4StepLab Qd x y τ w ρ ε k s ∧ i4StepLab Qd x y τ w ρ ε k s ≤ 1)
    {bs : BareState V} (hbs : P.bareRun w = some bs) :
    SCClkSib.SibAdm d (SCClkRows.extV P (SCGreen.barePath P w))
      (SCForest.exX P (SCGreen.barePath P w)) (i4Act P Qd x y τ w ρ ε) := by
  have I := bareRun_inv P w bs hbs
  refine ⟨i4Act_bounds P hd Qd x y τ w ρ ε hlab, fun u hu huX => ?_⟩
  unfold i4Act
  suffices h1 : ∏ k : Fin t, ∏ s : Fin d,
      (if slotAt P w k s = some u then lMult d (i4StepLab Qd x y τ w ρ ε k s) else 1) = 1 by
    rw [h1, mul_one]
  refine prod_eq_one fun k _ => prod_eq_one fun s _ => ?_
  rw [if_neg]
  intro hslot
  obtain ⟨bsk, hbsk, hcur, hsub, _, _, _⟩ := I.bareAt_some k
  unfold slotAt at hslot
  rw [hbsk] at hslot
  have hadj : P.G.Adj bsk.cur u := (P.slot_adj _ _ _ _ hslot).1
  have huS : u ∈ P.S := (mem_sdiff.1 hu).1
  have hun : u ∉ (SCGreen.barePath P w).toFinset := (mem_sdiff.1 hu).2
  have hpiv_mem : bsk.cur ∈ (SCGreen.barePath P w).toFinset := by
    rw [I.barePath_toFinset, I.visited_eq, hcur]
    exact mem_insert_of_mem (mem_image.2 ⟨k, mem_univ _, rfl⟩)
  have hpiv_S : bsk.cur ∈ P.S := I.visited_sub (I.barePath_toFinset ▸ hpiv_mem)
  apply huX
  unfold SCForest.exX SCForest.extRoots
  rw [mem_filter]
  exact ⟨mem_univ u, hun, bsk.cur, hpiv_mem, hadj, hpiv_S, huS⟩

/-- Explicit sum representation of `L_t` as a Gibbs expectation (`priority.tex` eq. `eq:realL`). -/
private lemma i4L_eq_sum (hd : 2 ≤ d) {m t : ℕ} (Qd : Quadrature d m) (x y τ : ℝ)
    (w : Word d t) (ρ : Fin t → Fin m) (ε : Fin t → Fin d → Bool)
    (hlab : ∀ k s, 0 ≤ i4StepLab Qd x y τ w ρ ε k s) (hw : (P.bareRun w).isSome = true) :
    i4L P Qd x y τ w ρ ε =
      (qd d)⁻¹ ^ t / Z P.GS (lamc d) P.S *
        ∑ J ∈ indepSets P.GS (remV P w), lamc d ^ J.card *
          ∏ k : Fin t, ∏ s : Fin d,
            if ∃ u ∈ remV P w, slotAt P w k s = some u then
              1 + i4StepLab Qd x y τ w ρ ε k s * Xsp (d := d) J (slotAt P w k s)
            else 1 := by
  unfold i4L
  rw [if_pos hw]
  have hprod : ∀ J ∈ indepSets P.GS (remV P w),
      i4C P Qd x y τ w ρ ε * ∏ v ∈ J, i4Act P Qd x y τ w ρ ε v =
      lamc d ^ J.card *
        ∏ k : Fin t, ∏ s : Fin d,
          if ∃ u ∈ remV P w, slotAt P w k s = some u then
            1 + i4StepLab Qd x y τ w ρ ε k s * Xsp (d := d) J (slotAt P w k s)
          else 1 := by
    intro J hJ
    have hJsub : J ⊆ remV P w := (SCClock.mem_indepSets.1 hJ).1
    unfold i4Act i4C
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    -- Swap `∏ v ∈ J` inside `∏ k, ∏ s`
    have hswap : ∏ v ∈ J, ∏ k : Fin t, ∏ s : Fin d,
        (if slotAt P w k s = some v then lMult d (i4StepLab Qd x y τ w ρ ε k s) else 1) =
        ∏ k : Fin t, ∏ s : Fin d, ∏ v ∈ J,
          if slotAt P w k s = some v then lMult d (i4StepLab Qd x y τ w ρ ε k s) else 1 := by
      rw [Finset.prod_comm]
      exact prod_congr rfl fun k _ => Finset.prod_comm
    rw [hswap, ← mul_assoc, mul_comm _ (lamc d ^ J.card), mul_assoc]
    congr 1
    rw [← Finset.prod_mul_distrib]
    refine prod_congr rfl fun k _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine prod_congr rfl fun s _ => ?_
    cases hslot : slotAt P w k s with
    | none => simp
    | some u =>
      have hex_iff : (∃ u' ∈ remV P w, some u = some u') ↔ u ∈ remV P w := by
        constructor
        · rintro ⟨u', hu', heq⟩; exact (Option.some.inj heq) ▸ hu'
        · intro hu; exact ⟨u, hu, rfl⟩
      simp only [hex_iff]
      by_cases hu : u ∈ remV P w
      · rw [if_pos hu, if_pos hu, ell_eq_lFac0_mul hd _ (hlab k s) J u]
        congr 1
        by_cases huJ : u ∈ J
        · rw [if_pos huJ, prod_eq_single u]
          · simp
          · intro v _ hvu; simp [hvu.symm]
          · intro h; exact absurd huJ h
        · rw [if_neg huJ]
          refine prod_eq_one fun v hv => ?_
          have hvu : u ≠ v := fun h => huJ (h ▸ hv)
          simp [hvu]
      · rw [if_neg hu, if_neg hu, one_mul]
        refine prod_eq_one fun v hv => ?_
        have hvu : u ≠ v := fun h => hu (h ▸ hJsub hv)
        simp [hvu]
  unfold SCClock.Zw
  have hre : (qd d)⁻¹ ^ t * i4C P Qd x y τ w ρ ε *
      ((∑ J ∈ indepSets P.GS (remV P w), ∏ v ∈ J, i4Act P Qd x y τ w ρ ε v) / Z P.GS (lamc d) P.S) =
      (qd d)⁻¹ ^ t / Z P.GS (lamc d) P.S *
        ∑ J ∈ indepSets P.GS (remV P w),
          i4C P Qd x y τ w ρ ε * ∏ v ∈ J, i4Act P Qd x y τ w ρ ε v := by
    rw [← Finset.mul_sum]; ring
  rw [hre]
  congr 1
  exact sum_congr rfl hprod

private lemma i4L_zero (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) (x y τ : ℝ)
    (w : Word d 0) (ρ : Fin 0 → Fin m) (ε : Fin 0 → Fin d → Bool) :
    i4L P Qd x y τ w ρ ε = 1 := by
  have hZ : Z P.GS (lamc d) P.S ≠ 0 := (Z_pos (G := P.GS) (lamc_pos hd).le P.S).ne'
  unfold i4L i4C i4Act remV pivSet
  simp only [DirectedProblem.bareRun, Option.isSome_some, if_true, pow_zero, one_mul,
    Finset.univ_eq_empty, Finset.image_empty, Finset.sdiff_empty, Finset.prod_empty, mul_one]
  rw [SCClock.Zw_const, div_self hZ]

private lemma i4L_pos (hd : 2 ≤ d) {m t : ℕ} (Qd : Quadrature d m) (x y τ : ℝ)
    (w : Word d t) (ρ : Fin t → Fin m) (ε : Fin t → Fin d → Bool)
    (hlab : ∀ k s, 0 ≤ i4StepLab Qd x y τ w ρ ε k s ∧ i4StepLab Qd x y τ w ρ ε k s ≤ 1)
    (hw : (P.bareRun w).isSome = true) :
    0 < i4L P Qd x y τ w ρ ε := by
  have hq := qd_pos hd
  have hC : 0 < i4C P Qd x y τ w ρ ε := prod_pos fun k _ => prod_pos fun s _ => by
    split_ifs
    · exact lt_of_lt_of_le zero_lt_one (lFac0_bounds hd (hlab k s).1 (hlab k s).2).1
    · exact zero_lt_one
  have hZw := SCClock.Zw_pos (G := P.GS) (fun u => (i4Act_bounds P hd Qd x y τ w ρ ε hlab u).1) (remV P w)
  have hZ := Z_pos (G := P.GS) (lamc_pos hd).le P.S
  unfold i4L; rw [if_pos hw]; positivity

/-- Exact multiplicative step ratio `L_{j+1} = L_j · (...)` for any bare-live extension. -/
private lemma i4L_step_eq (hd : 2 ≤ d) {m t : ℕ} (Qd : Quadrature d m) (x y τ : ℝ)
    (w : Word d t) (ℓ : Letter d) (ρ : Fin t → Fin m) (l : Fin m)
    (ε : Fin t → Fin d → Bool) (εnew : Fin d → Bool)
    (hlab : ∀ k s, 0 ≤ i4StepLab Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) k s ∧
      i4StepLab Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) k s ≤ 1)
    {bs bs' : BareState V} (hbs : P.bareRun w = some bs)
    (hbs' : P.bareRun (ext w ℓ) = some bs') :
    let T' := (remV P w).erase bs.cur
    let b := i4Act P Qd x y τ w ρ ε
    let b' := i4Act P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew)
    let Crem := ∏ k : Fin t, ∏ s : Fin d,
      if slotAt P w k s = some bs.cur then lFac0 d (i4StepLab Qd x y τ w ρ ε k s) else 1
    let u := fun s => i4m d x + stepXi Qd x y τ (ℓ.1 ℓ.2) l (fun r => decide (ℓ.1.symm r < ℓ.2)) εnew s
    let Enew := univ.filter (fun s : Fin d => ∃ v ∈ T', P.slots bs.cur bs.pred s = some v)
    i4L P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) =
      i4L P Qd x y τ w ρ ε *
        ((qd d)⁻¹ / Crem * SCGen.vacf P.GS b (remV P w) bs.cur *
          (∏ s ∈ Enew, lFac0 d (u s)) * (SCClock.Zw P.GS b' T' / SCClock.Zw P.GS b T')) := by
  intro T' b b' Crem u Enew
  have I := bareRun_inv P w bs hbs
  have hcur_rem : bs.cur ∈ remV P w := mem_sdiff.2 ⟨I.visited_sub (I.visited_eq ▸ mem_insert_self _ _), I.cur_not_piv⟩
  have hlab0 : ∀ k s, 0 ≤ i4StepLab Qd x y τ w ρ ε k s ∧ i4StepLab Qd x y τ w ρ ε k s ≤ 1 := fun k s => by
    have := hlab k.castSucc s
    rwa [i4StepLab_castSucc] at this
  have hCrem_pos : 0 < Crem := prod_pos fun k _ => prod_pos fun s _ => by
    split_ifs
    · exact lt_of_lt_of_le zero_lt_one (lFac0_bounds hd (hlab0 k s).1 (hlab0 k s).2).1
    · exact zero_lt_one
  have hrem_ext : remV P (ext w ℓ) = T' := remV_ext P w ℓ bs hbs
  -- Factor `i4C` at `t + 1`
  have hC_eq : i4C P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) * Crem =
      i4C P Qd x y τ w ρ ε * ∏ s ∈ Enew, lFac0 d (u s) := by
    unfold i4C
    rw [Fin.prod_univ_castSucc, hrem_ext]
    have hlast_f : ∏ s : Fin d,
        (if ∃ v ∈ T', slotAt P (ext w ℓ) (Fin.last t) s = some v then
          lFac0 d (i4StepLab Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) (Fin.last t) s)
        else 1) = ∏ s ∈ Enew, lFac0 d (u s) := by
      rw [← Finset.prod_filter]
      refine prod_congr ?_ fun s _ => by rw [i4StepLab_last]
      ext s
      simp only [Enew, mem_filter, mem_univ, true_and]
      unfold slotAt; rw [AH.bareAt_last]; simp [ext, hbs]
    rw [hlast_f, mul_right_comm]
    congr 1
    dsimp only [Crem]
    rw [← Finset.prod_mul_distrib]
    refine prod_congr rfl fun k _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine prod_congr rfl fun s _ => ?_
    rw [i4StepLab_castSucc, AH.slotAt_castSucc]
    simp only [ext, Fin.tail_cons]
    cases hslot : slotAt P w k s with
    | none => simp
    | some v =>
      have hexT' : (∃ v' ∈ T', some v = some v') ↔ v ∈ T' := by
        constructor
        · rintro ⟨v', hv', heq⟩; exact (Option.some.inj heq) ▸ hv'
        · intro hv; exact ⟨v, hv, rfl⟩
      have hexR : (∃ v' ∈ remV P w, some v = some v') ↔ v ∈ remV P w := by
        constructor
        · rintro ⟨v', hv', heq⟩; exact (Option.some.inj heq) ▸ hv'
        · intro hv; exact ⟨v, hv, rfl⟩
      simp only [hexT', hexR]
      by_cases hv : v = bs.cur
      · subst hv
        have h1 : bs.cur ∉ T' := notMem_erase bs.cur (remV P w)
        simp [h1, hcur_rem]
      · have hiff : v ∈ T' ↔ v ∈ remV P w := by simp [T', hv]
        have hne_opt : some v ≠ some bs.cur := by simp [hv]
        rw [if_neg hne_opt, mul_one]
        simp only [hiff]
  have hZw_pos : 0 < SCClock.Zw P.GS b (remV P w) :=
    SCClock.Zw_pos (G := P.GS) (fun v => (i4Act_bounds P hd Qd x y τ w ρ ε hlab0 v).1) _
  have hZwT'_pos : 0 < SCClock.Zw P.GS b T' :=
    SCClock.Zw_pos (G := P.GS) (fun v => (i4Act_bounds P hd Qd x y τ w ρ ε hlab0 v).1) _
  have hZ_pos : 0 < Z P.GS (lamc d) P.S := Z_pos (G := P.GS) (lamc_pos hd).le P.S
  unfold i4L
  rw [if_pos (by simp [hbs']), if_pos (by simp [hbs]), hrem_ext]
  change (qd d)⁻¹ ^ (t + 1) * i4C P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) *
      (SCClock.Zw P.GS b' T' / Z P.GS (lamc d) P.S) =
    ((qd d)⁻¹ ^ t * i4C P Qd x y τ w ρ ε * (SCClock.Zw P.GS b (remV P w) / Z P.GS (lamc d) P.S)) *
      ((qd d)⁻¹ / Crem * SCGen.vacf P.GS b (remV P w) bs.cur *
        (∏ s ∈ Enew, lFac0 d (u s)) * (SCClock.Zw P.GS b' T' / SCClock.Zw P.GS b T'))
  have hvac_eq : SCGen.vacf P.GS b (remV P w) bs.cur = SCClock.Zw P.GS b T' / SCClock.Zw P.GS b (remV P w) := by
    unfold SCGen.vacf; rw [SCGen.Zf_eq_Zw, SCGen.Zf_eq_Zw]
  rw [hvac_eq, pow_succ]
  have hC_div : i4C P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) =
      i4C P Qd x y τ w ρ ε * (∏ s ∈ Enew, lFac0 d (u s)) / Crem := by
    rw [eq_div_iff hCrem_pos.ne']; exact hC_eq
  rw [hC_div]
  field_simp [hCrem_pos.ne', hZw_pos.ne', hZwT'_pos.ne', hZ_pos.ne']

/-- Global upper bound `L_{j+1} / L_j ≤ q^{-(d+1)}` on EVERY bare-live step (ordinary or exceptional). -/
private lemma i4L_step_le_global (hd : 2 ≤ d) {m t : ℕ} (Qd : Quadrature d m) (x y τ : ℝ)
    (w : Word d t) (ℓ : Letter d) (ρ : Fin t → Fin m) (l : Fin m)
    (ε : Fin t → Fin d → Bool) (εnew : Fin d → Bool)
    (hlab : ∀ k s, 0 ≤ i4StepLab Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) k s ∧
      i4StepLab Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) k s ≤ 1)
    {bs : BareState V} (hbs : P.bareRun w = some bs) :
    i4L P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) ≤
      (qd d)⁻¹ ^ (d + 1) * i4L P Qd x y τ w ρ ε := by
  have hlab0 : ∀ k s, 0 ≤ i4StepLab Qd x y τ w ρ ε k s ∧ i4StepLab Qd x y τ w ρ ε k s ≤ 1 := fun k s => by
    have := hlab k.castSucc s
    rwa [i4StepLab_castSucc] at this
  have hLpos := i4L_pos P hd Qd x y τ w ρ ε hlab0 (by simp [hbs])
  have hq := qd_pos hd
  cases hbs' : P.bareRun (ext w ℓ) with
  | none =>
    unfold i4L; rw [if_neg (by simp [hbs'])]
    exact mul_nonneg (pow_nonneg (inv_nonneg.2 hq.le) _) hLpos.le
  | some bs' =>
    rw [i4L_step_eq P hd Qd x y τ w ℓ ρ l ε εnew hlab hbs hbs']
    set T' := (remV P w).erase bs.cur
    set b := i4Act P Qd x y τ w ρ ε
    set b' := i4Act P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew)
    set Crem := ∏ k : Fin t, ∏ s : Fin d,
      if slotAt P w k s = some bs.cur then lFac0 d (i4StepLab Qd x y τ w ρ ε k s) else 1
    set u := fun s => i4m d x + stepXi Qd x y τ (ℓ.1 ℓ.2) l (fun r => decide (ℓ.1.symm r < ℓ.2)) εnew s
    set Enew := univ.filter (fun s : Fin d => ∃ v ∈ T', P.slots bs.cur bs.pred s = some v)
    have hu_bd : ∀ s : Fin d, 0 ≤ u s ∧ u s ≤ 1 := fun s => by
      have := hlab (Fin.last t) s; rwa [i4StepLab_last] at this
    have hone_prod : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ),
        (∀ i ∈ s, 1 ≤ f i) → 1 ≤ ∏ i ∈ s, f i := by
      intro ι _ s f hf
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s' ha ih =>
        rw [Finset.prod_insert ha]
        exact one_le_mul_of_one_le_of_one_le (hf a (mem_insert_self a s'))
          (ih fun i hi => hf i (mem_insert_of_mem hi))
    have hCrem_ge : 1 ≤ Crem := by
      dsimp only [Crem]
      apply hone_prod
      intro k _
      apply hone_prod
      intro s _
      split_ifs
      · exact (lFac0_bounds hd (hlab0 k s).1 (hlab0 k s).2).1
      · exact le_rfl
    have hvac_le : SCGen.vacf P.GS b (remV P w) bs.cur ≤ 1 :=
      (SCGen.vacf_bounds (G := P.GS) (fun v => (i4Act_bounds P hd Qd x y τ w ρ ε hlab0 v).1)
        (fun v => (i4Act_bounds P hd Qd x y τ w ρ ε hlab0 v).2) _ _).2
    have hvac_nn : 0 ≤ SCGen.vacf P.GS b (remV P w) bs.cur :=
      le_trans (by have := lamc_pos hd; positivity)
        (SCGen.vacf_bounds (G := P.GS) (fun v => (i4Act_bounds P hd Qd x y τ w ρ ε hlab0 v).1)
          (fun v => (i4Act_bounds P hd Qd x y τ w ρ ε hlab0 v).2) _ _).1
    have hZw_le : SCClock.Zw P.GS b' T' ≤ SCClock.Zw P.GS b T' := by
      unfold SCClock.Zw
      refine Finset.sum_le_sum fun J _ => Finset.prod_le_prod₀
        (fun v _ => (i4Act_bounds P hd Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) hlab v).1)
        fun v _ => ?_
      -- `b' v = b v * (extra lMult ≤ 1) ≤ b v`
      have hbfact : b' v = b v * ∏ s : Fin d,
          if P.slots bs.cur bs.pred s = some v then lMult d (u s) else 1 := by
        unfold b' b i4Act
        rw [Fin.prod_univ_castSucc, ← mul_assoc]
        congr 1
        · congr 1
          refine prod_congr rfl fun k _ => prod_congr rfl fun s _ => ?_
          rw [AH.slotAt_castSucc, i4StepLab_castSucc]; simp [ext]
        · refine prod_congr rfl fun s _ => ?_
          unfold slotAt; rw [AH.bareAt_last, i4StepLab_last]; simp [ext, hbs, u]
      rw [hbfact]
      refine mul_le_of_le_one_right (i4Act_bounds P hd Qd x y τ w ρ ε hlab0 v).1 ?_
      exact prod_le_one₀ (fun s _ => by
        split_ifs
        · exact (lMult_bounds hd (hu_bd s).1 (hu_bd s).2).1
        · exact zero_le_one)
        (fun s _ => by
          split_ifs
          · exact (lMult_bounds hd (hu_bd s).1 (hu_bd s).2).2
          · exact le_rfl)
    have hZw_pos : 0 < SCClock.Zw P.GS b T' :=
      SCClock.Zw_pos (G := P.GS) (fun v => (i4Act_bounds P hd Qd x y τ w ρ ε hlab0 v).1) _
    have hZw_div : SCClock.Zw P.GS b' T' / SCClock.Zw P.GS b T' ≤ 1 :=
      (div_le_one hZw_pos).2 hZw_le
    have hZw_div_nn : 0 ≤ SCClock.Zw P.GS b' T' / SCClock.Zw P.GS b T' :=
      div_nonneg (SCClock.Zw_pos (G := P.GS)
        (fun v => (i4Act_bounds P hd Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) hlab v).1) _).le hZw_pos.le
    have hq1 : 1 ≤ (qd d)⁻¹ := one_le_inv₀ hq |>.2 (qd_lt_one hd).le
    have hprod_le : ∏ s ∈ Enew, lFac0 d (u s) ≤ (qd d)⁻¹ ^ d := by
      calc ∏ s ∈ Enew, lFac0 d (u s)
          ≤ ∏ _s ∈ Enew, (qd d)⁻¹ := prod_le_prod₀
              (fun s _ => le_trans zero_le_one (lFac0_bounds hd (hu_bd s).1 (hu_bd s).2).1)
              (fun s _ => (lFac0_bounds hd (hu_bd s).1 (hu_bd s).2).2)
        _ = (qd d)⁻¹ ^ Enew.card := by simp
        _ ≤ (qd d)⁻¹ ^ d := pow_le_pow_right₀ hq1
              (by calc Enew.card ≤ (univ : Finset (Fin d)).card := card_le_card (subset_univ _)
                    _ = d := by simp)
    have hprod_nn : 0 ≤ ∏ s ∈ Enew, lFac0 d (u s) :=
      prod_nonneg fun s _ => le_trans zero_le_one (lFac0_bounds hd (hu_bd s).1 (hu_bd s).2).1
    have hdiv_le : (qd d)⁻¹ / Crem ≤ (qd d)⁻¹ := div_le_self (inv_nonneg.2 hq.le) hCrem_ge
    have hfac : (qd d)⁻¹ / Crem * SCGen.vacf P.GS b (remV P w) bs.cur *
        (∏ s ∈ Enew, lFac0 d (u s)) * (SCClock.Zw P.GS b' T' / SCClock.Zw P.GS b T') ≤
        (qd d)⁻¹ ^ (d + 1) := by
      have h1 : (qd d)⁻¹ / Crem * SCGen.vacf P.GS b (remV P w) bs.cur ≤ (qd d)⁻¹ := by
        calc _ ≤ (qd d)⁻¹ * 1 := mul_le_mul hdiv_le hvac_le hvac_nn (inv_nonneg.2 hq.le)
          _ = (qd d)⁻¹ := mul_one _
      have h2 : (qd d)⁻¹ / Crem * SCGen.vacf P.GS b (remV P w) bs.cur *
          (∏ s ∈ Enew, lFac0 d (u s)) ≤ (qd d)⁻¹ * (qd d)⁻¹ ^ d :=
        mul_le_mul h1 hprod_le hprod_nn (inv_nonneg.2 hq.le)
      rw [pow_succ']
      calc _ ≤ ((qd d)⁻¹ * (qd d)⁻¹ ^ d) * 1 :=
            mul_le_mul h2 hZw_div hZw_div_nn (by positivity)
        _ = (qd d)⁻¹ * (qd d)⁻¹ ^ d := mul_one _
    rw [mul_comm (i4L P Qd x y τ w ρ ε)]
    exact mul_le_mul_of_nonneg_right hfac hLpos.le

/-- Ordinary-row geometry: when `1 ≤ t` and `¬ P.bareClose r w` with `r ≥ 3`, all `d` slots of
`bs.cur` land in `T' = (remV P w).erase bs.cur`, have critical activity `λ_c`, enumerate all
neighbors of `bs.cur` in `T'`, and the only earlier slot addressing `bs.cur` is the incoming
selected edge `(t - 1, c_{t-1})`. -/
private lemma i4_ordinary_geom {m t : ℕ} (Qd : Quadrature d m) (x y τ : ℝ)
    (w : Word d t) (ρ : Fin t → Fin m) (ε : Fin t → Fin d → Bool)
    {bs : BareState V} (hbs : P.bareRun w = some bs)
    (ht : 1 ≤ t) {r : ℕ} (hr : 3 ≤ r) (hfar : ¬ P.bareClose r w) :
    let T' := (remV P w).erase bs.cur
    ∃ childV : Fin d → V,
      (∀ s : Fin d, P.slots bs.cur bs.pred s = some (childV s)) ∧
      Function.Injective childV ∧
      (∀ s : Fin d, childV s ∈ T' ∧ P.GS.Adj bs.cur (childV s)) ∧
      (∀ u ∈ T', P.GS.Adj bs.cur u → ∃ s : Fin d, childV s = u) ∧
      (∀ s : Fin d, i4Act P Qd x y τ w ρ ε (childV s) = lamc d) ∧
      (∏ k : Fin t, ∏ s : Fin d,
        if slotAt P w k s = some bs.cur then lFac0 d (i4StepLab Qd x y τ w ρ ε k s) else 1) =
        lFac0 d (i4m d x) ∧
      i4Act P Qd x y τ w ρ ε bs.cur = lamc d * lMult d (i4m d x) := by
  intro T'
  have I := bareRun_inv P w bs hbs
  have hall : AllLive P.bareLiveP r t w := not_not.1 hfar
  have hall2 : AllLive P.bareLiveP 2 t w :=
    DirectedProblem.allLive_mono P.bareLiveP 2 (r - 2) t w (by rwa [show 2 + (r - 2) = r by omega])
  have hall1 : AllLive P.bareLiveP 1 t w :=
    DirectedProblem.allLive_mono P.bareLiveP 1 1 t w hall2
  -- Every slot `s : Fin d` yields a bare-live step to a vertex in `T'`
  have hslot_some : ∀ s : Fin d, ∃ v ∈ T', P.slots bs.cur bs.pred s = some v := by
    intro s
    have hlive : P.bareLiveP (t + 1) (ext w (1, s)) := (hall1 (1, s)).1
    unfold DirectedProblem.bareLiveP at hlive
    rw [P.bareRun_ext, hbs, Option.bind_some] at hlive
    unfold DirectedProblem.bareStep at hlive
    simp only [Equiv.Perm.coe_one, id_eq] at hlive
    cases hs : P.slots bs.cur bs.pred s with
    | none => rw [hs] at hlive; simp at hlive
    | some v =>
      rw [hs] at hlive; dsimp only at hlive
      split_ifs at hlive with hv
      · refine ⟨v, ?_, rfl⟩
        rw [mem_erase, remV, mem_sdiff]
        have hnv : v ≠ bs.cur ∧ v ∉ pivSet P w := by
          rw [I.visited_eq, mem_insert] at hv; push Not at hv; exact hv.2
        exact ⟨hnv.1, hv.1, hnv.2⟩
      · simp at hlive
  choose childV hchild_mem hchild_slot using hslot_some
  have hchild_inj : Function.Injective childV := fun s₁ s₂ heq =>
    P.slot_inj _ _ _ _ _ (hchild_slot s₁) (heq ▸ hchild_slot s₂)
  have hcurS : bs.cur ∈ P.S := I.visited_sub (I.visited_eq ▸ mem_insert_self _ _)
  have hchild_adj : ∀ s : Fin d, P.GS.Adj bs.cur (childV s) := fun s =>
    ⟨(P.slot_adj _ _ _ _ (hchild_slot s)).1, hcurS, (mem_sdiff.1 (mem_erase.1 (hchild_mem s)).2).1⟩
  have hpred_ne_none : bs.pred ≠ none := fun h => by have := (I.pred_none h).1; omega
  rcases Option.ne_none_iff_exists'.1 hpred_ne_none with ⟨pprev, hpred⟩
  obtain ⟨hpp_piv, hpp_adj, ht0, hpp_eq, hpp_slot⟩ := I.pred_some pprev hpred
  have hcover : ∀ u ∈ T', P.GS.Adj bs.cur u → ∃ s : Fin d, childV s = u := by
    intro u hu hadj
    have huS : u ∈ P.S := (mem_sdiff.1 (mem_erase.1 hu).2).1
    have hne_prev : bs.pred ≠ some u := by
      rw [hpred]; intro h
      have : pprev = u := Option.some.inj h
      exact (mem_sdiff.1 (mem_erase.1 hu).2).2 (this ▸ hpp_piv)
    obtain ⟨s, hs⟩ := P.slot_cover bs.cur bs.pred u huS hadj.1 hne_prev
      (fun h => absurd h hpred_ne_none) (fun x hx => by rw [hpred] at hx; cases hx; exact hpp_adj)
    exact ⟨s, Option.some.inj ((hchild_slot s).symm.trans hs)⟩
  -- No child has an earlier neighbor in `pivSet P w` (else 2-step bare failure!)
  have hchild_no_piv : ∀ s : Fin d, ∀ k : Fin t, ∀ s' : Fin d,
      slotAt P w k s' ≠ some (childV s) := by
    intro s k s' hslot
    obtain ⟨bsk, hbsk, hcur_k, hsub_k, _, _, _⟩ := I.bareAt_some k
    unfold slotAt at hslot; rw [hbsk] at hslot
    have hadj_k : P.G.Adj bsk.cur (childV s) := (P.slot_adj _ _ _ _ hslot).1
    have hk_piv : bsk.cur ∈ pivSet P w := hcur_k ▸ mem_image.2 ⟨k, mem_univ _, rfl⟩
    have hk_S : bsk.cur ∈ P.S := I.visited_sub (I.visited_eq ▸ mem_insert_of_mem hk_piv)
    have hk_ne_cur : bsk.cur ≠ bs.cur := fun h => I.cur_not_piv (h ▸ hk_piv)
    -- 1st step to `childV s` is bare-live, 2nd step to `bsk.cur` fails!
    have hstep1 : P.bareRun (ext w (1, s)) = some ⟨insert (childV s) bs.visited, childV s, some bs.cur⟩ := by
      rw [P.bareRun_ext, hbs, Option.bind_some]
      unfold DirectedProblem.bareStep
      simp only [Equiv.Perm.coe_one, id_eq, hchild_slot s]
      have hvS : childV s ∈ P.S := (mem_sdiff.1 (mem_erase.1 (hchild_mem s)).2).1
      have hvnv : childV s ∉ bs.visited := by
        rw [I.visited_eq, mem_insert]; push Not
        exact ⟨(mem_erase.1 (hchild_mem s)).1, (mem_sdiff.1 (mem_erase.1 (hchild_mem s)).2).2⟩
      rw [if_pos ⟨hvS, hvnv⟩]
    obtain ⟨j, hj⟩ := P.slot_cover (childV s) (some bs.cur) bsk.cur hk_S hadj_k.symm
      (fun h => hk_ne_cur (Option.some.inj h).symm) (fun h => by cases h)
      (fun z hz => by cases hz; exact (hchild_adj s).1.symm)
    have hlive2 : P.bareLiveP (t + 2) (ext (ext w (1, s)) (1, j)) := ((hall2 (1, s)).2 (1, j)).1
    unfold DirectedProblem.bareLiveP at hlive2
    rw [P.bareRun_ext, hstep1, Option.bind_some] at hlive2
    unfold DirectedProblem.bareStep at hlive2
    simp only [Equiv.Perm.coe_one, id_eq, hj] at hlive2
    have hk_vis : bsk.cur ∈ insert (childV s) bs.visited :=
      mem_insert_of_mem (I.visited_eq ▸ mem_insert_of_mem hk_piv)
    simp [hk_vis] at hlive2
  -- Only `(k_last, c_last)` addresses `bs.cur` (any other earlier neighbor in `pivSet` gives 1-step failure!)
  let klast : Fin t := ⟨t - 1, Nat.sub_lt ht0 zero_lt_one⟩
  let clast : Fin d := (letterAt w klast).1 (letterAt w klast).2
  have hcur_unique : ∀ k : Fin t, ∀ s : Fin d,
      slotAt P w k s = some bs.cur ↔ k = klast ∧ s = clast := by
    intro k s
    constructor
    · intro hslot
      obtain ⟨bsk, hbsk, hcur_k, _, _, _, _⟩ := I.bareAt_some k
      unfold slotAt at hslot; rw [hbsk] at hslot
      have hadj_k : P.G.Adj bsk.cur bs.cur := (P.slot_adj _ _ _ _ hslot).1
      have hk_piv : bsk.cur ∈ pivSet P w := hcur_k ▸ mem_image.2 ⟨k, mem_univ _, rfl⟩
      have hk_S : bsk.cur ∈ P.S := I.visited_sub (I.visited_eq ▸ mem_insert_of_mem hk_piv)
      have hkeq : k = klast := by
        by_contra hkne
        have hne_pp : bsk.cur ≠ pprev := by
          rw [hcur_k, hpp_eq]; exact fun h => hkne (I.piv_inj h)
        obtain ⟨j, hj⟩ := P.slot_cover bs.cur bs.pred bsk.cur hk_S hadj_k.symm
          (by rw [hpred]; exact fun h => hne_pp (Option.some.inj h).symm)
          (fun h => absurd h hpred_ne_none)
          (fun z hz => by rw [hpred] at hz; cases hz; exact hpp_adj)
        have hlive1 : P.bareLiveP (t + 1) (ext w (1, j)) := (hall1 (1, j)).1
        unfold DirectedProblem.bareLiveP at hlive1
        rw [P.bareRun_ext, hbs, Option.bind_some] at hlive1
        unfold DirectedProblem.bareStep at hlive1
        simp only [Equiv.Perm.coe_one, id_eq, hj] at hlive1
        have hk_vis : bsk.cur ∈ bs.visited := I.visited_eq ▸ mem_insert_of_mem hk_piv
        simp [hk_vis] at hlive1
      subst hkeq
      have hslot_clast : P.slots bsk.cur bsk.pred clast = some bs.cur := by
        have := hpp_slot; unfold slotAt at this; rwa [hbsk] at this
      exact ⟨rfl, P.slot_inj _ _ _ _ _ hslot hslot_clast⟩
    · rintro ⟨rfl, rfl⟩; exact hpp_slot
  refine ⟨childV, hchild_slot, hchild_inj, fun s => ⟨hchild_mem s, hchild_adj s⟩, hcover, ?_, ?_, ?_⟩
  · intro s
    unfold i4Act
    suffices h1 : ∏ k : Fin t, ∏ s' : Fin d,
        (if slotAt P w k s' = some (childV s) then lMult d (i4StepLab Qd x y τ w ρ ε k s') else 1) = 1 by
      rw [h1, mul_one]
    exact prod_eq_one fun k _ => prod_eq_one fun s' _ => if_neg (hchild_no_piv s k s')
  · rw [prod_eq_single klast]
    · rw [prod_eq_single clast]
      · rw [if_pos ((hcur_unique klast clast).2 ⟨rfl, rfl⟩)]
        unfold i4StepLab; rw [if_pos rfl]
      · intro s _ hs; rw [if_neg (fun h => hs ((hcur_unique klast s).1 h).2)]
      · intro h; exact absurd (mem_univ clast) h
    · intro k _ hk
      exact prod_eq_one fun s _ => if_neg (fun h => hk ((hcur_unique k s).1 h).1)
    · intro h; exact absurd (mem_univ klast) h
  · unfold i4Act; congr 1
    rw [prod_eq_single klast]
    · rw [prod_eq_single clast]
      · rw [if_pos ((hcur_unique klast clast).2 ⟨rfl, rfl⟩)]
        unfold i4StepLab; rw [if_pos rfl]
      · intro s _ hs; rw [if_neg (fun h => hs ((hcur_unique klast s).1 h).2)]
      · intro h; exact absurd (mem_univ clast) h
    · intro k _ hk
      exact prod_eq_one fun s _ => if_neg (fun h => hk ((hcur_unique k s).1 h).1)
    · intro h; exact absurd (mem_univ klast) h

/-- **Unified angle smallness** via `SCGen.op_isVacTree` + `SCAng.critSSMGen_near`:
if `P.bareRun w = some bs` (`1 ≤ t`), `¬ P.bareClose (R + 3) w`, and `b₀` is critical except
possibly at neighbors of `bs.visited \ {bs.cur}`, then the ordered-deletion tree from
`(remV P w, bs.cur)` is full critical through depth `R`, so `|am_ang (vacf b₀ (remV w) bs.cur) - y₀| ≤ C/√(R+1)`. -/
private lemma bare_op_near (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
        {t : ℕ} (w : Word d t) (bs : BareState V), P.bareRun w = some bs → 1 ≤ t →
        ∀ (R : ℕ), ¬ P.bareClose (R + 3) w →
        ∀ (b₀ : V → ℝ), (∀ u, 0 ≤ b₀ u ∧ b₀ u ≤ lamc d) →
          b₀ bs.cur = lamc d →
          (∀ u ∈ remV P w, u ≠ bs.cur → b₀ u ≠ lamc d →
            ∃ p ∈ bs.visited, p ≠ bs.cur ∧ P.GS.Adj p u) →
          |am_ang (SCGen.vacf P.GS b₀ (remV P w) bs.cur) - am_y0 d| ≤ C / Real.sqrt (R + 1) := by
  obtain ⟨C, hC, hnear⟩ := SCAng.critSSMGen_near hd
  refine ⟨C, hC, fun {V} _ _ P {t} w bs hbs ht R hfar b₀ hb₀ hbcur hcrit => ?_⟩
  have I := bareRun_inv P w bs hbs
  have hcur_rem : bs.cur ∈ remV P w :=
    mem_sdiff.2 ⟨I.visited_sub (I.visited_eq ▸ mem_insert_self _ _), I.cur_not_piv⟩
  let ord : Finset V → V → List V := fun T v => ((T.erase v).filter (P.GS.Adj v)).toList
  have hord : SCGen.IsSlotOrder P.GS ord := SCGen.isSlotOrder_canon
  have hpred_ne : bs.pred ≠ none := fun h => by have := (I.pred_none h).1; omega
  have hroot_len : (ord (remV P w) bs.cur).length ≤ d := by
    cases hp : bs.pred with
    | none => exact absurd hp hpred_ne
    | some pprev =>
      obtain ⟨hpp_piv, hpp_adj, _, _, _⟩ := I.pred_some pprev hp
      have hpp_S : pprev ∈ P.S := I.visited_sub (I.visited_eq ▸ mem_insert_of_mem hpp_piv)
      have hcur_S : bs.cur ∈ P.S := I.visited_sub (I.visited_eq ▸ mem_insert_self _ _)
      have hpp_adjGS : P.GS.Adj bs.cur pprev := ⟨hpp_adj, hcur_S, hpp_S⟩
      have hsub : ((remV P w).erase bs.cur).filter (P.GS.Adj bs.cur) ⊆
          (P.GS.neighborFinset bs.cur).erase pprev := by
        intro u hu
        rw [mem_filter, mem_erase] at hu
        rw [mem_erase, SimpleGraph.mem_neighborFinset]
        refine ⟨fun h => ?_, hu.2⟩
        exact (mem_sdiff.1 hu.1.2).2 (h ▸ hpp_piv)
      have hc := card_le_card hsub
      rw [card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).2 hpp_adjGS),
        SimpleGraph.card_neighborFinset_eq_degree] at hc
      have hdeg := P.GS_degree_le bs.cur
      change (((remV P w).erase bs.cur).filter (P.GS.Adj bs.cur)).toList.length ≤ d
      rw [Finset.length_toList]; omega
  have hvt : SCAng.IsVacTree d R (SCGen.opAct b₀ ord (remV P w) bs.cur)
      (SCGen.opZ P.GS b₀ ord (remV P w) bs.cur) :=
    SCGen.op_isVacTree hd P.GS_degree_le b₀ (fun u => (hb₀ u).1) (fun u => (hb₀ u).2)
      hord (remV P w) hcur_rem hroot_len R
  -- Induction on `γ` of length `≤ R`: track the bare-live extension `w_γ` and deleted-sibling set
  have hwalk : ∀ (k : ℕ) (γ : List (Fin d)), γ.length = k → k ≤ R →
      ∃ (q : Finset V × V) (wγ : Word d (t + k)) (bsγ : BareState V),
        SCGen.opState ord (remV P w, bs.cur) γ = some q ∧
        P.bareRun wγ = some bsγ ∧
        bsγ.cur = q.2 ∧
        AllLive P.bareLiveP (R + 3 - k) (t + k) wγ ∧
        bs.visited ⊆ bsγ.visited ∧
        q.1 ⊆ P.S ∧
        (∀ z ∈ P.S, z ∉ q.1 → z ∈ bsγ.visited ∨ ∃ p ∈ bsγ.visited, p ≠ q.2 ∧ P.GS.Adj p z) ∧
        (∀ z ∈ q.1, z ∈ bsγ.visited → z = q.2) ∧
        (k < R → b₀ q.2 = lamc d) := by
    intro k
    induction k with
    | zero =>
      intro γ hlen _
      cases γ with
      | nil =>
        refine ⟨(remV P w, bs.cur), w, bs, rfl, hbs, rfl, not_not.1 hfar, subset_rfl,
          sdiff_subset, ?_, ?_, fun _ => hbcur⟩
        · intro z hz hzn
          left
          rw [remV, mem_sdiff] at hzn
          push Not at hzn
          exact I.visited_eq ▸ mem_insert_of_mem (hzn hz)
        · intro z hz hzv
          rw [I.visited_eq, mem_insert] at hzv
          exact hzv.resolve_right (mem_sdiff.1 hz).2
      | cons _ _ => simp at hlen
    | succ k ih =>
      intro γ hlen hkR
      obtain ⟨γ0, c, rfl⟩ : ∃ γ0 c, γ = γ0 ++ [c] :=
        ⟨γ.dropLast, γ.getLast (by intro h; rw [h] at hlen; simp at hlen),
          (List.dropLast_append_getLast _).symm⟩
      have hlen0 : γ0.length = k := by simp at hlen; omega
      obtain ⟨q, wγ, bsγ, hst, hbsγ, hcur, hall, hvis_sub, hqS, hdel, hq_vis, _⟩ :=
        ih γ0 hlen0 (by omega)
      have Iγ := bareRun_inv P wγ bsγ hbsγ
      -- Every slot of `bsγ` is bare-live for `R + 3 - k ≥ 3` steps, so `bsγ.cur = q.2` has `d` distinct neighbors in `q.1.erase q.2`!
      have hall3 : AllLive P.bareLiveP 3 (t + k) wγ :=
        DirectedProblem.allLive_mono P.bareLiveP 3 (R + 3 - k - 3) (t + k) wγ
          (by rwa [show 3 + (R + 3 - k - 3) = R + 3 - k by omega])
      have hall2 : AllLive P.bareLiveP 2 (t + k) wγ :=
        DirectedProblem.allLive_mono P.bareLiveP 2 1 (t + k) wγ hall3
      have hall1 : AllLive P.bareLiveP 1 (t + k) wγ :=
        DirectedProblem.allLive_mono P.bareLiveP 1 1 (t + k) wγ hall2
      have hslot_in_q : ∀ s : Fin d, ∃ v ∈ (q.1.erase q.2).filter (P.GS.Adj q.2),
          P.slots bsγ.cur bsγ.pred s = some v ∧ v ∉ bsγ.visited := by
        intro s
        have hlive1 : P.bareLiveP (t + k + 1) (ext wγ (1, s)) := (hall1 (1, s)).1
        unfold DirectedProblem.bareLiveP at hlive1
        rw [P.bareRun_ext, hbsγ, Option.bind_some] at hlive1
        unfold DirectedProblem.bareStep at hlive1
        simp only [Equiv.Perm.coe_one, id_eq] at hlive1
        cases hs : P.slots bsγ.cur bsγ.pred s with
        | none => rw [hs] at hlive1; simp at hlive1
        | some v =>
          rw [hs] at hlive1; dsimp only at hlive1
          split_ifs at hlive1 with hv
          · obtain ⟨hvS, hvnv⟩ := hv
            have hvne : v ≠ q.2 := fun h => hvnv (h ▸ hcur ▸ Iγ.visited_eq ▸ mem_insert_self _ _)
            have hadj : P.GS.Adj q.2 v := by
              rw [← hcur]; exact ⟨(P.slot_adj _ _ _ _ hs).1, Iγ.visited_sub (Iγ.visited_eq ▸ mem_insert_self _ _), hvS⟩
            -- `v` must lie in `q.1`: if `v ∉ q.1`, then `v` was adjacent to some earlier `p ∈ bsγ.visited \ {q.2}`, giving a 2-step failure!
            have hvq : v ∈ q.1 := by
              by_contra hvnq
              rcases hdel v hvS hvnq with hvv | ⟨p, hpv, hpne, hpadj⟩
              · exact hvnv hvv
              · have hstep1 : P.bareRun (ext wγ (1, s)) = some ⟨insert v bsγ.visited, v, some bsγ.cur⟩ := by
                  rw [P.bareRun_ext, hbsγ, Option.bind_some]
                  unfold DirectedProblem.bareStep
                  simp only [Equiv.Perm.coe_one, id_eq, hs]
                  rw [if_pos ⟨hvS, hvnv⟩]
                obtain ⟨j, hj⟩ := P.slot_cover v (some bsγ.cur) p (Iγ.visited_sub hpv) hpadj.1.symm
                  (fun h => hpne (hcur ▸ (Option.some.inj h).symm)) (fun h => by cases h)
                  (fun z hz => by cases hz; exact hcur ▸ hadj.1.symm)
                have hlive2 : P.bareLiveP (t + k + 2) (ext (ext wγ (1, s)) (1, j)) := ((hall2 (1, s)).2 (1, j)).1
                unfold DirectedProblem.bareLiveP at hlive2
                rw [P.bareRun_ext, hstep1, Option.bind_some] at hlive2
                unfold DirectedProblem.bareStep at hlive2
                simp only [Equiv.Perm.coe_one, id_eq, hj] at hlive2
                simp [mem_insert_of_mem hpv] at hlive2
            exact ⟨v, mem_filter.2 ⟨mem_erase.2 ⟨hvne, hvq⟩, hadj⟩, rfl, hvnv⟩
          · simp at hlive1
      -- Hence `(ord q.1 q.2).length ≥ d`, so `(kids (q.1.erase q.2) (ord q.1 q.2))[c.1]? = some q'`!
      have hlen_ge : d ≤ (ord q.1 q.2).length := by
        choose f hf_mem hf_slot _ using hslot_in_q
        have hf_inj : Function.Injective f := fun s₁ s₂ heq =>
          P.slot_inj _ _ _ _ _ (hf_slot s₁) (heq ▸ hf_slot s₂)
        have hc : d ≤ ((q.1.erase q.2).filter (P.GS.Adj q.2)).card := by
          calc d = (Finset.univ.image f).card := by
                rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
            _ ≤ ((q.1.erase q.2).filter (P.GS.Adj q.2)).card :=
                card_le_card fun x hx => by rcases mem_image.1 hx with ⟨s, _, rfl⟩; exact hf_mem s
        simpa [ord, Finset.length_toList] using hc
      have hkids_len : c.1 < (SCGen.kids (q.1.erase q.2) (ord q.1 q.2)).length := by
        rw [SCGen.length_kids]; exact lt_of_lt_of_le c.2 hlen_ge
      obtain ⟨q', hq'⟩ : ∃ q', (SCGen.kids (q.1.erase q.2) (ord q.1 q.2))[c.1]? = some q' :=
        ⟨_, List.getElem?_eq_getElem hkids_len⟩
      have hmem_kids : q' ∈ SCGen.kids (q.1.erase q.2) (ord q.1 q.2) := List.mem_of_getElem? hq'
      obtain ⟨hq'_sub, hq'_mem_ord⟩ := SCGen.mem_kids hmem_kids
      have hq'_props : q'.2 ∈ q.1 ∧ q'.2 ≠ q.2 ∧ P.GS.Adj q.2 q'.2 := ((hord q.1 q.2).2 q'.2).1 hq'_mem_ord
      have hq'_not_vis : q'.2 ∉ bsγ.visited := fun h => hq'_props.2.1 (hq_vis q'.2 hq'_props.1 h)
      -- Find the slot `s_c` of `bsγ` pointing to `q'.2`!
      have hpredγ_ne : bsγ.pred ≠ none := fun h => by have := (Iγ.pred_none h).1; omega
      have hq'_ne_pred : bsγ.pred ≠ some q'.2 := by
        cases hp : bsγ.pred with
        | none => exact absurd hp hpredγ_ne
        | some px =>
          obtain ⟨hpx_piv, _, _, _, _⟩ := Iγ.pred_some px hp
          intro h; exact hq'_not_vis (Iγ.visited_eq ▸ mem_insert_of_mem ((Option.some.inj h) ▸ hpx_piv))
      obtain ⟨sc, hsc⟩ := P.slot_cover bsγ.cur bsγ.pred q'.2 (hqS hq'_props.1) (hcur ▸ hq'_props.2.2.1)
        hq'_ne_pred (fun h => absurd h hpredγ_ne) (fun z hz => (Iγ.pred_some z hz).2.1)
      let wγ' : Word d (t + (k + 1)) := ext wγ (1, sc)
      let bsγ' : BareState V := ⟨insert q'.2 bsγ.visited, q'.2, some bsγ.cur⟩
      have hbsγ' : P.bareRun wγ' = some bsγ' := by
        show P.bareRun (ext wγ (1, sc)) = some bsγ'
        rw [P.bareRun_ext, hbsγ, Option.bind_some]
        unfold DirectedProblem.bareStep
        simp only [Equiv.Perm.coe_one, id_eq, hsc]
        rw [if_pos ⟨hqS hq'_props.1, hq'_not_vis⟩]
      have hall' : AllLive P.bareLiveP (R + 3 - (k + 1)) (t + (k + 1)) wγ' := by
        have e : R + 3 - k = (R + 3 - (k + 1)) + 1 := by omega
        rw [e] at hall
        exact (hall (1, sc)).2
      -- Any `z ∈ q.1 \ q'.1` is either `q.2` or an earlier sibling in `ord q.1 q.2` (hence adjacent to `q.2 ∈ bsγ'.visited \ {q'.2}`)!
      have hdel_kids : ∀ (R0 : Finset V) (l0 : List V) (p : Finset V × V),
          p ∈ SCGen.kids R0 l0 → ∀ z ∈ R0, z ∉ p.1 → z ∈ l0 := by
        intro R0 l0
        induction l0 generalizing R0 with
        | nil => intro p hp; simp [SCGen.kids] at hp
        | cons a ls ih =>
          intro p hp z hz hzn
          simp only [SCGen.kids, List.mem_cons] at hp
          rcases hp with rfl | hp'
          · exact absurd hz hzn
          · by_cases hza : z = a
            · subst hza; exact List.mem_cons_self
            · exact List.mem_cons_of_mem a (ih (R0.erase a) p hp' z (mem_erase.2 ⟨hza, hz⟩) hzn)
      refine ⟨q', wγ', bsγ', ?_, hbsγ', rfl, hall',
        hvis_sub.trans (subset_insert _ _),
        hq'_sub.trans ((erase_subset _ _).trans hqS), ?_, ?_, ?_⟩
      · rw [SCGen.opState_append, hst, Option.bind_some, hq']
      · intro z hzS hznq'
        by_cases hzq : z ∈ q.1
        · by_cases hz2 : z = q.2
          · left; exact mem_insert_of_mem (hz2 ▸ hcur ▸ Iγ.visited_eq ▸ mem_insert_self _ _)
          · right
            have hzord : z ∈ ord q.1 q.2 := hdel_kids (q.1.erase q.2) (ord q.1 q.2) q' hmem_kids z
              (mem_erase.2 ⟨hz2, hzq⟩) hznq'
            have hzadj : P.GS.Adj q.2 z := (((hord q.1 q.2).2 z).1 hzord).2.2
            exact ⟨q.2, mem_insert_of_mem (hcur ▸ Iγ.visited_eq ▸ mem_insert_self _ _),
              hq'_props.2.1.symm, hzadj⟩
        · rcases hdel z hzS hzq with hzv | ⟨p, hpv, _, hpadj⟩
          · left; exact mem_insert_of_mem hzv
          · right; exact ⟨p, mem_insert_of_mem hpv, fun h => hq'_not_vis (h ▸ hpv), hpadj⟩
      · intro z hzq' hzv'
        rcases mem_insert.1 hzv' with rfl | hzv
        · rfl
        · exfalso
          have hzq := erase_subset q.2 q.1 (hq'_sub hzq')
          have hzeq : z = q.2 := hq_vis z hzq hzv
          exact (mem_erase.1 (hq'_sub hzq')).1 hzeq
      · intro hlt
        -- `b₀ q'.2 = lamc d`: otherwise `q'.2` has a neighbor `p ∈ bs.visited \ {bs.cur}`, giving a 1-step failure from `wγ'`!
        by_contra hne_lam
        have hq'_rem : q'.2 ∈ remV P w :=
          (SCGen.opState_inv hord (γ0 ++ [c]) (remV P w, bs.cur) q' hcur_rem
            (by rw [SCGen.opState_append, hst, Option.bind_some, hq'])).2
            ((SCGen.opState_inv hord (γ0 ++ [c]) (remV P w, bs.cur) q' hcur_rem
              (by rw [SCGen.opState_append, hst, Option.bind_some, hq'])).1)
        have hq'_ne_cur : q'.2 ≠ bs.cur := fun h => hq'_not_vis (hvis_sub (h ▸ I.visited_eq ▸ mem_insert_self _ _))
        obtain ⟨p, hp_vis, hp_ne, hp_adj⟩ := hcrit q'.2 hq'_rem hq'_ne_cur hne_lam
        -- `p ∈ bs.visited ⊆ bsγ.visited`, and `p ≠ q.2`? Wait: if `p = q.2 = bsγ.cur`, then `bs.cur ∈ bsγ.visited` and `p ∈ bs.visited \ {bs.cur}` so `p ∈ pivSet P w`, hence `p ∉ remV P w`, whereas `q.2 ∈ remV P w`!
        have hp_not_rem : p ∉ remV P w := by
          rw [remV, mem_sdiff]; intro h
          rw [I.visited_eq, mem_insert] at hp_vis
          exact h.2 (hp_vis.resolve_left hp_ne)
        have hq2_rem : q.2 ∈ remV P w :=
          (SCGen.opState_inv hord γ0 (remV P w, bs.cur) q hcur_rem hst).2
            ((SCGen.opState_inv hord γ0 (remV P w, bs.cur) q hcur_rem hst).1)
        have hp_ne_q2 : p ≠ q.2 := fun h => hp_not_rem (h ▸ hq2_rem)
        obtain ⟨j, hj⟩ := P.slot_cover q'.2 (some bsγ.cur) p (I.visited_sub hp_vis) hp_adj.1.symm
          (fun h => hp_ne_q2 (hcur ▸ (Option.some.inj h).symm)) (fun h => by cases h)
          (fun z hz => by cases hz; exact (hcur ▸ hq'_props.2.2.1).symm)
        have hall'1 : AllLive P.bareLiveP 1 (t + (k + 1)) wγ' :=
          DirectedProblem.allLive_mono P.bareLiveP 1 (R + 3 - (k + 1) - 1) (t + (k + 1)) wγ'
            (by rwa [show 1 + (R + 3 - (k + 1) - 1) = R + 3 - (k + 1) by omega])
        have hlive1 : P.bareLiveP (t + (k + 1) + 1) (ext wγ' (1, j)) := (hall'1 (1, j)).1
        unfold DirectedProblem.bareLiveP at hlive1
        rw [P.bareRun_ext, hbsγ', Option.bind_some] at hlive1
        unfold DirectedProblem.bareStep at hlive1
        dsimp only [bsγ'] at hlive1
        simp only [Equiv.Perm.coe_one, id_eq, hj] at hlive1
        have hp_vis' : p ∈ insert q'.2 bsγ.visited := mem_insert_of_mem (hvis_sub hp_vis)
        simp [hp_vis'] at hlive1
  have hact_eq : ∀ γ : List (Fin d), γ.length < R →
      SCGen.opAct b₀ ord (remV P w) bs.cur γ = lamc d := by
    intro γ hγ
    obtain ⟨q, _, _, hst, _, _, _, _, _, _, _, hb⟩ := hwalk γ.length γ rfl hγ.le
    unfold SCGen.opAct; rw [hst]; exact hb hγ
  have hres := hnear R _ _ (hvt.toAng hd) hact_eq
  simpa [SCGen.opZ, SCGen.opState] using hres

/-- Multi-site covariance perturbation on children of `bs.cur`: changing activities on a subset `S`
of children in `T'` (keeping activities in `[0, λ_c]`) moves `hcOcc` of any other child `x ∉ S` by
at most `|S| · λ_c² · sibB P t w`. -/
private lemma hcOcc_children_perturb (hd : 2 ≤ d) {t : ℕ} (w : Word d t) {bs : BareState V}
    (hbs : P.bareRun w = some bs)
    {b₁ b₂ : V → ℝ}
    (hb₁ : SCClkSib.SibAdm d (SCClkRows.extV P (SCGreen.barePath P w))
      (SCForest.exX P (SCGreen.barePath P w)) b₁)
    (hb₂ : SCClkSib.SibAdm d (SCClkRows.extV P (SCGreen.barePath P w))
      (SCForest.exX P (SCGreen.barePath P w)) b₂)
    (S : Finset V) (hS_sub : S ⊆ SCClkRows.extV P (SCGreen.barePath P w))
    (hS_adj : ∀ y ∈ S, P.GS.Adj bs.cur y)
    (hagree : ∀ v, v ∉ S → b₁ v = b₂ v)
    {x : V} (hx_ext : x ∈ SCClkRows.extV P (SCGreen.barePath P w))
    (hx_adj : P.GS.Adj bs.cur x) (hx_notS : x ∉ S) :
    |SCClock.hcOcc P.GS b₁ (SCClkRows.extV P (SCGreen.barePath P w)) x -
      SCClock.hcOcc P.GS b₂ (SCClkRows.extV P (SCGreen.barePath P w)) x| ≤
    (S.card : ℝ) * lamc d ^ 2 * SCClkSib.sibB P t w := by
  let T := SCClkRows.extV P (SCGreen.barePath P w)
  let X := SCForest.exX P (SCGreen.barePath P w)
  have hB_eq : SCClkSib.sibB P t w = SCClkSib.Bsup P.GS d T X bs.cur := by
    unfold SCClkSib.sibB; rw [hbs]
  rw [hB_eq]
  have hB_nn : 0 ≤ SCClkSib.Bsup P.GS d T X bs.cur := Bsup_nonneg_local P.GS T X bs.cur
  have hlam : 0 ≤ lamc d := (lamc_pos hd).le
  induction S using Finset.induction_on generalizing b₁ with
  | empty =>
    have heq : b₁ = b₂ := funext fun v => hagree v (notMem_empty v)
    rw [heq, sub_self, abs_zero, card_empty, Nat.cast_zero, zero_mul, zero_mul]
  | insert y S' hyS' ih =>
    have hyT : y ∈ T := hS_sub (mem_insert_self y S')
    have hyAdj : P.GS.Adj bs.cur y := hS_adj y (mem_insert_self y S')
    have hxy : x ≠ y := fun h => hx_notS (h ▸ mem_insert_self y S')
    have hx_notS' : x ∉ S' := fun h => hx_notS (mem_insert_of_mem h)
    let bmid : V → ℝ := Function.update b₁ y (b₂ y)
    have hmid_adm : SCClkSib.SibAdm d T X bmid := by
      refine ⟨fun v => ?_, fun v hv hvX => ?_⟩
      · dsimp only [bmid]
        by_cases hvy : v = y
        · subst hvy; rw [Function.update_self]; exact hb₂.1 v
        · rw [Function.update_of_ne hvy]; exact hb₁.1 v
      · dsimp only [bmid]
        by_cases hvy : v = y
        · subst hvy; rw [Function.update_self]; exact hb₂.2 v hv hvX
        · rw [Function.update_of_ne hvy]; exact hb₁.2 v hv hvX
    have hstep : |SCClock.hcOcc P.GS b₁ T x - SCClock.hcOcc P.GS bmid T x| ≤
        lamc d ^ 2 * SCClkSib.Bsup P.GS d T X bs.cur := by
      have heq1 : b₁ = Function.update b₁ y (b₁ y) := (Function.update_eq_self y b₁).symm
      have hpert := hcOcc_update_sub_le P.GS b₁ (fun v => (hb₁.1 v).1) T hx_ext hyT hxy
        (hb₁.1 y).1 (hb₂.1 y).1
      rw [Function.update_eq_self] at hpert
      have hmin_adm : SCClkSib.SibAdm d T X (Function.update b₁ y (min (b₁ y) (b₂ y))) := by
        refine ⟨fun v => ?_, fun v hv hvX => ?_⟩
        · by_cases hvy : v = y
          · subst hvy; rw [Function.update_self]
            exact ⟨le_min (hb₁.1 v).1 (hb₂.1 v).1, (min_le_left _ _).trans (hb₁.1 v).2⟩
          · rw [Function.update_of_ne hvy]; exact hb₁.1 v
        · by_cases hvy : v = y
          · subst hvy; rw [Function.update_self, hb₁.2 v hv hvX, hb₂.2 v hv hvX, min_self]
          · rw [Function.update_of_ne hvy]; exact hb₁.2 v hv hvX
      have hncov := le_Bsup_local P.GS hmin_adm hx_ext hyT hxy hx_adj hyAdj
      have hdiff : |b₁ y - b₂ y| ≤ lamc d :=
        abs_le.2 ⟨by linarith [(hb₁.1 y).1, (hb₂.1 y).2], by linarith [(hb₁.1 y).2, (hb₂.1 y).1]⟩
      have hbx : b₁ x ≤ lamc d := (hb₁.1 x).2
      have hbx0 : 0 ≤ b₁ x := (hb₁.1 x).1
      calc |SCClock.hcOcc P.GS b₁ T x - SCClock.hcOcc P.GS bmid T x|
          ≤ |b₁ y - b₂ y| * b₁ x * |SCClkRows.ncov P.GS (Function.update b₁ y (min (b₁ y) (b₂ y))) T x y| :=
            hpert
        _ ≤ lamc d * lamc d * SCClkSib.Bsup P.GS d T X bs.cur := by
            have h1 : |b₁ y - b₂ y| * b₁ x ≤ lamc d * lamc d :=
              mul_le_mul hdiff hbx hbx0 hlam
            exact mul_le_mul h1 hncov (abs_nonneg _) (mul_nonneg hlam hlam)
        _ = lamc d ^ 2 * SCClkSib.Bsup P.GS d T X bs.cur := by ring
    have hrest := ih hmid_adm (fun v hv => hS_sub (mem_insert_of_mem hv))
      (fun v hv => hS_adj v (mem_insert_of_mem hv))
      (fun v hv => by
        dsimp only [bmid]
        by_cases hvy : v = y
        · subst hvy; exact Function.update_self v (b₂ v) b₁
        · rw [Function.update_of_ne hvy]; exact hagree v (by simp [hvy, hv]))
      hx_notS'
    rw [Finset.card_insert_of_notMem hyS', Nat.cast_add, Nat.cast_one]
    have htri := abs_sub_le (SCClock.hcOcc P.GS b₁ T x) (SCClock.hcOcc P.GS bmid T x)
      (SCClock.hcOcc P.GS b₂ T x)
    linarith

/-- Deleting a list of distinct children `L ⊆ T' \ {x}` moves `vacf x` by at most
`L.length · λ_c² · sibB P t w`. -/
private lemma vacf_sdiff_children_perturb (hd : 2 ≤ d) {t : ℕ} (w : Word d t) {bs : BareState V}
    (hbs : P.bareRun w = some bs)
    {b : V → ℝ}
    (hb : SCClkSib.SibAdm d (SCClkRows.extV P (SCGreen.barePath P w))
      (SCForest.exX P (SCGreen.barePath P w)) b)
    (S : Finset V) (hS_sub : S ⊆ SCClkRows.extV P (SCGreen.barePath P w))
    (hS_adj : ∀ y ∈ S, P.GS.Adj bs.cur y)
    {x : V} (hx_ext : x ∈ SCClkRows.extV P (SCGreen.barePath P w))
    (hx_adj : P.GS.Adj bs.cur x) (hx_notS : x ∉ S) :
    |SCGen.vacf P.GS b (SCClkRows.extV P (SCGreen.barePath P w) \ S) x -
      SCGen.vacf P.GS b (SCClkRows.extV P (SCGreen.barePath P w)) x| ≤
    (S.card : ℝ) * lamc d ^ 2 * SCClkSib.sibB P t w := by
  let T := SCClkRows.extV P (SCGreen.barePath P w)
  let X := SCForest.exX P (SCGreen.barePath P w)
  let b0 : V → ℝ := fun v => if v ∈ S then 0 else b v
  -- `vacf b (T \ S) x = vacf b0 T x` by induction on `S`
  have hsdiff_eq : ∀ (U : Finset V), U ⊆ T → x ∉ U →
      SCGen.vacf P.GS b (T \ U) x = SCGen.vacf P.GS (fun v => if v ∈ U then 0 else b v) T x := by
    intro U
    induction U using Finset.induction_on with
    | empty => intro _ _; simp
    | insert y U' hyU' ih =>
      intro hsub hxn
      have hyT : y ∈ T := hsub (mem_insert_self y U')
      have hxy : x ≠ y := fun h => hxn (h ▸ mem_insert_self y U')
      have hU'_sub : U' ⊆ T := fun v hv => hsub (mem_insert_of_mem hv)
      have hxU' : x ∉ U' := fun h => hxn (mem_insert_of_mem h)
      have heq1 : T \ insert y U' = (T \ U').erase y := by
        ext v; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
      rw [heq1, vacf_erase_eq_update_zero P.GS b (T \ U') (mem_sdiff.2 ⟨hyT, hyU'⟩) hxy]
      -- Now use `ih` on `Function.update b y 0`? Simpler: prove directly on `Zw`!
      unfold SCGen.vacf
      rw [SCGen.Zf_eq_Zw, SCGen.Zf_eq_Zw, SCGen.Zf_eq_Zw, SCGen.Zf_eq_Zw]
      have hZw_sdiff : ∀ (R : Finset V) (W : Finset V),
          SCClock.Zw P.GS (fun v => if v ∈ W then 0 else b v) R = SCClock.Zw P.GS b (R \ W) := by
        intro R W
        unfold SCClock.Zw
        rw [← Finset.sum_filter_add_sum_filter_not (indepSets P.GS R) (fun J => Disjoint J W)]
        have hzero : ∑ J ∈ (indepSets P.GS R).filter (fun J => ¬ Disjoint J W),
            ∏ v ∈ J, (if v ∈ W then 0 else b v) = 0 := by
          refine sum_eq_zero fun J hJ => ?_
          have hnd := (mem_filter.1 hJ).2
          rw [Finset.not_disjoint_iff] at hnd
          obtain ⟨v, hvJ, hvW⟩ := hnd
          exact Finset.prod_eq_zero hvJ (if_pos hvW)
        rw [hzero, add_zero]
        have hfilt : (indepSets P.GS R).filter (fun J => Disjoint J W) = indepSets P.GS (R \ W) := by
          ext J; simp only [mem_filter, SCClock.mem_indepSets, Finset.disjoint_left, subset_iff, mem_sdiff]
          exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨fun v hv => ⟨h1 hv, h3 hv⟩, h2⟩,
            fun ⟨h1, h2⟩ => ⟨⟨fun v hv => (h1 hv).1, h2⟩, fun v hv => (h1 hv).2⟩⟩
        rw [hfilt]
        refine sum_congr rfl fun J hJ => prod_congr rfl fun v hv => ?_
        have : v ∉ W := (mem_sdiff.1 ((SCClock.mem_indepSets.1 hJ).1 hv)).2
        dsimp only; rw [if_neg this]
      have hden1 := hZw_sdiff T (insert y U')
      have hnum1 := hZw_sdiff (T.erase x) (insert y U')
      have hden2 : SCClock.Zw P.GS (Function.update b y 0) (T \ U') =
          SCClock.Zw P.GS b ((T \ U').erase y) := by
        rw [SCClock.Zw_delete (Function.update b y 0) (mem_sdiff.2 ⟨hyT, hyU'⟩),
          Function.update_self, zero_mul, add_zero]
        exact SCClock.Zw_congr fun v hv => Function.update_of_ne (mem_erase.1 hv).1 0 b
      have hnum2 : SCClock.Zw P.GS (Function.update b y 0) ((T \ U').erase x) =
          SCClock.Zw P.GS b (((T \ U').erase x).erase y) := by
        rw [SCClock.Zw_delete (Function.update b y 0) (mem_erase.2 ⟨hxy.symm, mem_sdiff.2 ⟨hyT, hyU'⟩⟩),
          Function.update_self, zero_mul, add_zero]
        exact SCClock.Zw_congr fun v hv => Function.update_of_ne (mem_erase.1 hv).1 0 b
      have hset1 : (T \ U').erase y = T \ insert y U' := heq1.symm
      have hset2 : ((T \ U').erase x).erase y = T.erase x \ insert y U' := by
        ext v; simp only [mem_erase, mem_sdiff, mem_insert]; tauto
      rw [hden1, hnum1, hden2, hnum2, hset1, hset2]
  rw [hsdiff_eq S hS_sub hx_notS]
  have hb0_adm : SCClkSib.SibAdm d T X b0 := by
    have I := bareRun_inv P w bs hbs
    refine ⟨fun v => ?_, fun v hv hvX => ?_⟩
    · by_cases hvS : v ∈ S
      · simp [b0, hvS, (lamc_pos hd).le]
      · simp only [b0, hvS, if_false]; exact hb.1 v
    · have hv_notS : v ∉ S := fun hvS => hvX (by
        dsimp only [X]; unfold SCForest.exX SCForest.extRoots
        rw [mem_filter]
        refine ⟨mem_univ v, (mem_sdiff.1 hv).2, bs.cur, ?_, hS_adj v hvS⟩
        rw [I.barePath_toFinset, I.visited_eq]; exact mem_insert_self _ _)
      simp only [b0, hv_notS, if_false]; exact hb.2 v hv hvX
  rw [vacf_eq_one_sub_hcOcc P.GS b0 (fun v => (hb0_adm.1 v).1) hx_ext,
    vacf_eq_one_sub_hcOcc P.GS b (fun v => (hb.1 v).1) hx_ext]
  have hsub_eq : (1 - SCClock.hcOcc P.GS b0 T x) - (1 - SCClock.hcOcc P.GS b T x) =
      -(SCClock.hcOcc P.GS b0 T x - SCClock.hcOcc P.GS b T x) := by ring
  rw [hsub_eq, abs_neg]
  exact hcOcc_children_perturb P hd w hbs hb0_adm hb S hS_sub hS_adj
    (fun v hv => by simp [b0, hv]) hx_ext hx_adj hx_notS

end BareInv

end ProcessL

/-! ## §5. Local Taylor expansions and one-step compensator bound -/

section LocalTaylor

/-- Elementary 1D 2nd-order Taylor remainder between any `a, b ∈ [-δ, δ]`. -/
private lemma taylor2_between {f f' f'' : ℝ → ℝ} {δ M : ℝ} (_hM : 0 ≤ M)
    (hf : ∀ x, |x| ≤ δ → HasDerivAt f (f' x) x)
    (hf' : ∀ x, |x| ≤ δ → HasDerivAt f' (f'' x) x)
    (hbd : ∀ x, |x| ≤ δ → |f'' x| ≤ M) {a b : ℝ} (ha : |a| ≤ δ) (hb : |b| ≤ δ) :
    |f b - f a - f' a * (b - a)| ≤ M / 2 * (b - a) ^ 2 := by
  have hpos : ∀ {g g' g'' : ℝ → ℝ} {u : ℝ}, 0 ≤ u →
      (∀ t, 0 ≤ t → t ≤ u → HasDerivAt g (g' t) t) →
      (∀ t, 0 ≤ t → t ≤ u → HasDerivAt g' (g'' t) t) →
      (∀ t, 0 ≤ t → t ≤ u → |g'' t| ≤ M) →
      |g u - g 0 - g' 0 * u| ≤ M / 2 * u ^ 2 := by
    intro g g' g'' u hu0 hg hg' hgb
    rcases hu0.eq_or_lt with rfl | hu
    · simp
    have hgd : ∀ t, 0 ≤ t → t ≤ u → |g' t - g' 0| ≤ M * t := by
      intro t ht0 htu
      rcases ht0.eq_or_lt with rfl | ht
      · simp
      have hcont : ContinuousOn g' (Set.Icc 0 t) := fun s hs =>
        (hg' s hs.1 (hs.2.trans htu)).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope g' g'' ht hcont
        (fun s hs => hg' s hs.1.le (hs.2.le.trans htu))
      have heq : g' t - g' 0 = g'' c * t := by rw [sub_zero] at hsl; rw [hsl]; field_simp [ht.ne']
      rw [heq, abs_mul, abs_of_pos ht]
      exact mul_le_mul_of_nonneg_right (hgb c hc.1.le (hc.2.le.trans htu)) ht.le
    let h₁ : ℝ → ℝ := fun t => g t - g 0 - g' 0 * t - M / 2 * t ^ 2
    let h₁' : ℝ → ℝ := fun t => g' t - g' 0 - M * t
    have hh₁ : ∀ t, 0 ≤ t → t ≤ u → HasDerivAt h₁ (h₁' t) t := fun t ht0 htu => by
      have d1 := ((hg t ht0 htu).sub_const (g 0)).sub ((hasDerivAt_id t).const_mul (g' 0))
      have d2 := (hasDerivAt_pow 2 t).const_mul (M / 2)
      refine (d1.sub d2).congr_deriv ?_; dsimp only [h₁']; ring
    have hc1 : ContinuousOn h₁ (Set.Icc 0 u) := fun s hs =>
      (hh₁ s hs.1 hs.2).continuousAt.continuousWithinAt
    obtain ⟨c₁, hc₁, hs₁⟩ := exists_hasDerivAt_eq_slope h₁ h₁' hu hc1
      (fun s hs => hh₁ s hs.1.le hs.2.le)
    have h1_le : h₁ u ≤ 0 := by
      have h0 : h₁ 0 = 0 := by dsimp only [h₁]; ring
      have hdle : h₁' c₁ ≤ 0 := by
        dsimp only [h₁']; linarith [(abs_le.1 (hgd c₁ hc₁.1.le hc₁.2.le)).2]
      rw [h0, sub_zero, sub_zero] at hs₁
      have heq : h₁ u = h₁' c₁ * u := by rw [hs₁]; field_simp [hu.ne']
      rw [heq]; exact mul_nonpos_of_nonpos_of_nonneg hdle hu.le
    let h₂ : ℝ → ℝ := fun t => g t - g 0 - g' 0 * t + M / 2 * t ^ 2
    let h₂' : ℝ → ℝ := fun t => g' t - g' 0 + M * t
    have hh₂ : ∀ t, 0 ≤ t → t ≤ u → HasDerivAt h₂ (h₂' t) t := fun t ht0 htu => by
      have d1 := ((hg t ht0 htu).sub_const (g 0)).sub ((hasDerivAt_id t).const_mul (g' 0))
      have d2 := (hasDerivAt_pow 2 t).const_mul (M / 2)
      refine (d1.add d2).congr_deriv ?_; dsimp only [h₂']; ring
    have hc2 : ContinuousOn h₂ (Set.Icc 0 u) := fun s hs =>
      (hh₂ s hs.1 hs.2).continuousAt.continuousWithinAt
    obtain ⟨c₂, hc₂, hs₂⟩ := exists_hasDerivAt_eq_slope h₂ h₂' hu hc2
      (fun s hs => hh₂ s hs.1.le hs.2.le)
    have h2_ge : 0 ≤ h₂ u := by
      have h0 : h₂ 0 = 0 := by dsimp only [h₂]; ring
      have hdge : 0 ≤ h₂' c₂ := by
        dsimp only [h₂']; linarith [(abs_le.1 (hgd c₂ hc₂.1.le hc₂.2.le)).1]
      rw [h0, sub_zero, sub_zero] at hs₂
      have heq : h₂ u = h₂' c₂ * u := by rw [hs₂]; field_simp [hu.ne']
      rw [heq]; exact mul_nonneg hdge hu.le
    dsimp only [h₁, h₂] at h1_le h2_ge
    rw [abs_le]; constructor <;> linarith
  have ha' := abs_le.1 ha
  have hb' := abs_le.1 hb
  rcases le_total a b with hab | hba
  · have h := hpos (g := fun t => f (a + t)) (g' := fun t => f' (a + t)) (g'' := fun t => f'' (a + t))
      (u := b - a) (by linarith)
      (fun t ht0 htu => by
        have htδ : |a + t| ≤ δ := abs_le.2 ⟨by linarith, by linarith⟩
        have h1 : HasDerivAt (fun s => a + s) 1 t := (hasDerivAt_id t).const_add a
        exact ((hf (a + t) htδ).comp t h1).congr_deriv (by ring))
      (fun t ht0 htu => by
        have htδ : |a + t| ≤ δ := abs_le.2 ⟨by linarith, by linarith⟩
        have h1 : HasDerivAt (fun s => a + s) 1 t := (hasDerivAt_id t).const_add a
        exact ((hf' (a + t) htδ).comp t h1).congr_deriv (by ring))
      (fun t ht0 htu => hbd (a + t) (abs_le.2 ⟨by linarith, by linarith⟩))
    simpa [add_zero, add_sub_cancel] using h
  · have h := hpos (g := fun t => f (a - t)) (g' := fun t => -f' (a - t)) (g'' := fun t => f'' (a - t))
      (u := a - b) (by linarith)
      (fun t ht0 htu => by
        have htδ : |a - t| ≤ δ := abs_le.2 ⟨by linarith, by linarith⟩
        have h1 : HasDerivAt (fun s => a - s) (-1) t := by
          simpa using (hasDerivAt_id' t).const_sub a
        exact ((hf (a - t) htδ).comp t h1).congr_deriv (by ring))
      (fun t ht0 htu => by
        have htδ : |a - t| ≤ δ := abs_le.2 ⟨by linarith, by linarith⟩
        have h1 : HasDerivAt (fun s => a - s) (-1) t := by
          simpa using (hasDerivAt_id' t).const_sub a
        exact (((hf' (a - t) htδ).comp t h1).neg).congr_deriv (by ring))
      (fun t ht0 htu => hbd (a - t) (abs_le.2 ⟨by linarith, by linarith⟩))
    have e1 : f (a - (a - b)) - f (a - 0) - -f' (a - 0) * (a - b) = f b - f a - f' a * (b - a) := by
      rw [sub_sub_cancel, sub_zero]; ring
    have e2 : (a - b) ^ 2 = (b - a) ^ 2 := by ring
    rwa [e1, e2] at h

/-- Elementary 1D 3rd-order Taylor remainder on `[-δ, δ]` via MVT. -/
private lemma taylor3_bound {f f' f'' f''' : ℝ → ℝ} {δ M : ℝ} (_hδ : 0 ≤ δ) (_hM : 0 ≤ M)
    (hf : ∀ x, |x| ≤ δ → HasDerivAt f (f' x) x)
    (hf' : ∀ x, |x| ≤ δ → HasDerivAt f' (f'' x) x)
    (hf'' : ∀ x, |x| ≤ δ → HasDerivAt f'' (f''' x) x)
    (hbd : ∀ x, |x| ≤ δ → |f''' x| ≤ M) {x : ℝ} (hx : |x| ≤ δ) :
    |f x - f 0 - f' 0 * x - f'' 0 / 2 * x ^ 2| ≤ M / 6 * |x| ^ 3 := by
  have hpos : ∀ {g g' g'' g''' : ℝ → ℝ} {u : ℝ}, 0 ≤ u → u ≤ δ →
      (∀ t, 0 ≤ t → t ≤ δ → HasDerivAt g (g' t) t) →
      (∀ t, 0 ≤ t → t ≤ δ → HasDerivAt g' (g'' t) t) →
      (∀ t, 0 ≤ t → t ≤ δ → HasDerivAt g'' (g''' t) t) →
      (∀ t, 0 ≤ t → t ≤ δ → |g''' t| ≤ M) →
      |g u - g 0 - g' 0 * u - g'' 0 / 2 * u ^ 2| ≤ M / 6 * u ^ 3 := by
    intro g g' g'' g''' u hu0 huδ hg hg' hg'' hgb
    rcases hu0.eq_or_lt with rfl | hu
    · simp
    have hg2 : ∀ t, 0 ≤ t → t ≤ δ → |g'' t - g'' 0| ≤ M * t := by
      intro t ht0 htδ
      rcases ht0.eq_or_lt with rfl | ht
      · simp
      have hcont : ContinuousOn g'' (Set.Icc 0 t) := fun s hs =>
        (hg'' s hs.1 (hs.2.trans htδ)).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope g'' g''' ht hcont
        (fun s hs => hg'' s hs.1.le (hs.2.le.trans htδ))
      have heq : g'' t - g'' 0 = g''' c * t := by rw [sub_zero] at hsl; rw [hsl]; field_simp [ht.ne']
      rw [heq, abs_mul, abs_of_pos ht]
      exact mul_le_mul_of_nonneg_right (hgb c hc.1.le (hc.2.le.trans htδ)) ht.le
    have hg1 : ∀ t, 0 ≤ t → t ≤ δ → |g' t - g' 0 - g'' 0 * t| ≤ M / 2 * t ^ 2 := by
      intro t ht0 htδ
      rcases ht0.eq_or_lt with rfl | ht
      · simp
      let p₁ : ℝ → ℝ := fun s => g' s - g' 0 - g'' 0 * s - M / 2 * s ^ 2
      let p₁' : ℝ → ℝ := fun s => g'' s - g'' 0 - M * s
      have hp₁ : ∀ s, 0 ≤ s → s ≤ δ → HasDerivAt p₁ (p₁' s) s := fun s hs0 hsδ => by
        have d1 := ((hg' s hs0 hsδ).sub_const (g' 0)).sub ((hasDerivAt_id s).const_mul (g'' 0))
        have d2 := (hasDerivAt_pow 2 s).const_mul (M / 2)
        refine (d1.sub d2).congr_deriv ?_; dsimp only [p₁']; ring
      have hc1 : ContinuousOn p₁ (Set.Icc 0 t) := fun s hs =>
        (hp₁ s hs.1 (hs.2.trans htδ)).continuousAt.continuousWithinAt
      obtain ⟨c₁, hc₁, hs₁⟩ := exists_hasDerivAt_eq_slope p₁ p₁' ht hc1
        (fun s hs => hp₁ s hs.1.le (hs.2.le.trans htδ))
      have h1le : p₁ t ≤ 0 := by
        have h0 : p₁ 0 = 0 := by dsimp only [p₁]; ring
        have hdle : p₁' c₁ ≤ 0 := by
          dsimp only [p₁']; linarith [(abs_le.1 (hg2 c₁ hc₁.1.le (hc₁.2.le.trans htδ))).2]
        rw [h0, sub_zero, sub_zero] at hs₁
        have heq : p₁ t = p₁' c₁ * t := by rw [hs₁]; field_simp [ht.ne']
        rw [heq]; exact mul_nonpos_of_nonpos_of_nonneg hdle ht.le
      let p₂ : ℝ → ℝ := fun s => g' s - g' 0 - g'' 0 * s + M / 2 * s ^ 2
      let p₂' : ℝ → ℝ := fun s => g'' s - g'' 0 + M * s
      have hp₂ : ∀ s, 0 ≤ s → s ≤ δ → HasDerivAt p₂ (p₂' s) s := fun s hs0 hsδ => by
        have d1 := ((hg' s hs0 hsδ).sub_const (g' 0)).sub ((hasDerivAt_id s).const_mul (g'' 0))
        have d2 := (hasDerivAt_pow 2 s).const_mul (M / 2)
        refine (d1.add d2).congr_deriv ?_; dsimp only [p₂']; ring
      have hc2 : ContinuousOn p₂ (Set.Icc 0 t) := fun s hs =>
        (hp₂ s hs.1 (hs.2.trans htδ)).continuousAt.continuousWithinAt
      obtain ⟨c₂, hc₂, hs₂⟩ := exists_hasDerivAt_eq_slope p₂ p₂' ht hc2
        (fun s hs => hp₂ s hs.1.le (hs.2.le.trans htδ))
      have h2ge : 0 ≤ p₂ t := by
        have h0 : p₂ 0 = 0 := by dsimp only [p₂]; ring
        have hdge : 0 ≤ p₂' c₂ := by
          dsimp only [p₂']; linarith [(abs_le.1 (hg2 c₂ hc₂.1.le (hc₂.2.le.trans htδ))).1]
        rw [h0, sub_zero, sub_zero] at hs₂
        have heq : p₂ t = p₂' c₂ * t := by rw [hs₂]; field_simp [ht.ne']
        rw [heq]; exact mul_nonneg hdge ht.le
      dsimp only [p₁, p₂] at h1le h2ge
      rw [abs_le]; constructor <;> linarith
    let q₁ : ℝ → ℝ := fun s => g s - g 0 - g' 0 * s - g'' 0 / 2 * s ^ 2 - M / 6 * s ^ 3
    let q₁' : ℝ → ℝ := fun s => g' s - g' 0 - g'' 0 * s - M / 2 * s ^ 2
    have hq₁ : ∀ s, 0 ≤ s → s ≤ δ → HasDerivAt q₁ (q₁' s) s := fun s hs0 hsδ => by
      have d1 := (((hg s hs0 hsδ).sub_const (g 0)).sub ((hasDerivAt_id s).const_mul (g' 0))).sub
        ((hasDerivAt_pow 2 s).const_mul (g'' 0 / 2))
      have d2 := (hasDerivAt_pow 3 s).const_mul (M / 6)
      refine (d1.sub d2).congr_deriv ?_; dsimp only [q₁']; ring
    have hc1 : ContinuousOn q₁ (Set.Icc 0 u) := fun s hs =>
      (hq₁ s hs.1 (hs.2.trans huδ)).continuousAt.continuousWithinAt
    obtain ⟨c₁, hc₁, hs₁⟩ := exists_hasDerivAt_eq_slope q₁ q₁' hu hc1
      (fun s hs => hq₁ s hs.1.le (hs.2.le.trans huδ))
    have h1le : q₁ u ≤ 0 := by
      have h0 : q₁ 0 = 0 := by dsimp only [q₁]; ring
      have hdle : q₁' c₁ ≤ 0 := by
        dsimp only [q₁']; linarith [(abs_le.1 (hg1 c₁ hc₁.1.le (hc₁.2.le.trans huδ))).2]
      rw [h0, sub_zero, sub_zero] at hs₁
      have heq : q₁ u = q₁' c₁ * u := by rw [hs₁]; field_simp [hu.ne']
      rw [heq]; exact mul_nonpos_of_nonpos_of_nonneg hdle hu.le
    let q₂ : ℝ → ℝ := fun s => g s - g 0 - g' 0 * s - g'' 0 / 2 * s ^ 2 + M / 6 * s ^ 3
    let q₂' : ℝ → ℝ := fun s => g' s - g' 0 - g'' 0 * s + M / 2 * s ^ 2
    have hq₂ : ∀ s, 0 ≤ s → s ≤ δ → HasDerivAt q₂ (q₂' s) s := fun s hs0 hsδ => by
      have d1 := (((hg s hs0 hsδ).sub_const (g 0)).sub ((hasDerivAt_id s).const_mul (g' 0))).sub
        ((hasDerivAt_pow 2 s).const_mul (g'' 0 / 2))
      have d2 := (hasDerivAt_pow 3 s).const_mul (M / 6)
      refine (d1.add d2).congr_deriv ?_; dsimp only [q₂']; ring
    have hc2 : ContinuousOn q₂ (Set.Icc 0 u) := fun s hs =>
      (hq₂ s hs.1 (hs.2.trans huδ)).continuousAt.continuousWithinAt
    obtain ⟨c₂, hc₂, hs₂⟩ := exists_hasDerivAt_eq_slope q₂ q₂' hu hc2
      (fun s hs => hq₂ s hs.1.le (hs.2.le.trans huδ))
    have h2ge : 0 ≤ q₂ u := by
      have h0 : q₂ 0 = 0 := by dsimp only [q₂]; ring
      have hdge : 0 ≤ q₂' c₂ := by
        dsimp only [q₂']; linarith [(abs_le.1 (hg1 c₂ hc₂.1.le (hc₂.2.le.trans huδ))).1]
      rw [h0, sub_zero, sub_zero] at hs₂
      have heq : q₂ u = q₂' c₂ * u := by rw [hs₂]; field_simp [hu.ne']
      rw [heq]; exact mul_nonneg hdge hu.le
    dsimp only [q₁, q₂] at h1le h2ge
    rw [abs_le]; constructor <;> linarith
  rcases le_total 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0]
    exact hpos hx0 (by rwa [abs_of_nonneg hx0] at hx)
      (fun t ht0 htδ => hf t (by rwa [abs_of_nonneg ht0]))
      (fun t ht0 htδ => hf' t (by rwa [abs_of_nonneg ht0]))
      (fun t ht0 htδ => hf'' t (by rwa [abs_of_nonneg ht0]))
      (fun t ht0 htδ => hbd t (by rwa [abs_of_nonneg ht0]))
  · rw [abs_of_nonpos hx0]
    have h := hpos (g := fun t => f (-t)) (g' := fun t => -f' (-t))
      (g'' := fun t => f'' (-t)) (g''' := fun t => -f''' (-t))
      (u := -x) (by linarith) (by rwa [abs_of_nonpos hx0] at hx)
      (fun t ht0 htδ => by
        have h1 : HasDerivAt (fun s => -s) (-1) t := (hasDerivAt_id t).neg
        exact ((hf (-t) (by rw [abs_neg, abs_of_nonneg ht0]; exact htδ)).comp t h1).congr_deriv (by ring))
      (fun t ht0 htδ => by
        have h1 : HasDerivAt (fun s => -s) (-1) t := (hasDerivAt_id t).neg
        exact (((hf' (-t) (by rw [abs_neg, abs_of_nonneg ht0]; exact htδ)).comp t h1).neg).congr_deriv (by ring))
      (fun t ht0 htδ => by
        have h1 : HasDerivAt (fun s => -s) (-1) t := (hasDerivAt_id t).neg
        exact ((hf'' (-t) (by rw [abs_neg, abs_of_nonneg ht0]; exact htδ)).comp t h1).congr_deriv (by ring))
      (fun t ht0 htδ => by rw [abs_neg]; exact hbd (-t) (by rw [abs_neg, abs_of_nonneg ht0]; exact htδ))
    simpa [neg_neg, neg_sq] using h

/-- Equal-input reduction via 2nd-order Taylor: `|∑ f(Y_i) - d f(M)| ≤ (d M₂ / 2) V`. -/
private lemma sum_sub_mean_taylor2 (hd : 2 ≤ d) {f f' f'' : ℝ → ℝ} {δ M₂ : ℝ} (hM : 0 ≤ M₂)
    (hf : ∀ x, |x| ≤ δ → HasDerivAt f (f' x) x)
    (hf' : ∀ x, |x| ≤ δ → HasDerivAt f' (f'' x) x)
    (hbd : ∀ x, |x| ≤ δ → |f'' x| ≤ M₂)
    (Y : Fin d → ℝ) (hY : ∀ i, |Y i| ≤ δ) :
    let mY := (d : ℝ)⁻¹ * ∑ i : Fin d, Y i
    let VY := (d : ℝ)⁻¹ * ∑ i : Fin d, (Y i - mY) ^ 2
    |∑ i : Fin d, f (Y i) - (d : ℝ) * f mY| ≤ (d : ℝ) * M₂ / 2 * VY := by
  intro mY VY
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hmY : |mY| ≤ δ := by
    dsimp only [mY]
    rw [abs_mul, abs_of_pos (inv_pos.2 hd0)]
    calc (d : ℝ)⁻¹ * |∑ i : Fin d, Y i|
        ≤ (d : ℝ)⁻¹ * ∑ i : Fin d, |Y i| := mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (inv_pos.2 hd0).le
      _ ≤ (d : ℝ)⁻¹ * ∑ _i : Fin d, δ := mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hY i) (inv_pos.2 hd0).le
      _ = δ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hd0.ne']
  have hsum_zero : ∑ i : Fin d, (Y i - mY) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [mY]; field_simp [hd0.ne']; ring
  have hrew : ∑ i : Fin d, f (Y i) - (d : ℝ) * f mY =
      ∑ i : Fin d, (f (Y i) - f mY - f' mY * (Y i - mY)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_zero, mul_zero,
      sub_zero, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hrew]
  calc |∑ i : Fin d, (f (Y i) - f mY - f' mY * (Y i - mY))|
      ≤ ∑ i : Fin d, |f (Y i) - f mY - f' mY * (Y i - mY)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin d, (M₂ / 2 * (Y i - mY) ^ 2) := sum_le_sum fun i _ =>
        taylor2_between hM hf hf' hbd hmY (hY i)
    _ = (d : ℝ) * M₂ / 2 * VY := by rw [← Finset.mul_sum]; dsimp only [VY]; field_simp [hd0.ne']

/-- Telescoping bound `|∏ a_i - ∏ b_i| ≤ ∑ |a_i - b_i|` for values in `[0, 1]`. -/
private lemma abs_prod_sub_prod_le {ι : Type} [DecidableEq ι] (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) (hb : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ 1) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s' hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx]
    have hax := ha x (mem_insert_self x s')
    have hbx := hb x (mem_insert_self x s')
    have hpa : 0 ≤ ∏ i ∈ s', a i ∧ ∏ i ∈ s', a i ≤ 1 :=
      ⟨prod_nonneg fun i hi => (ha i (mem_insert_of_mem hi)).1,
        prod_le_one₀ (fun i hi => (ha i (mem_insert_of_mem hi)).1)
          (fun i hi => (ha i (mem_insert_of_mem hi)).2)⟩
    have hpb : 0 ≤ ∏ i ∈ s', b i ∧ ∏ i ∈ s', b i ≤ 1 :=
      ⟨prod_nonneg fun i hi => (hb i (mem_insert_of_mem hi)).1,
        prod_le_one₀ (fun i hi => (hb i (mem_insert_of_mem hi)).1)
          (fun i hi => (hb i (mem_insert_of_mem hi)).2)⟩
    have hsplit : a x * ∏ i ∈ s', a i - b x * ∏ i ∈ s', b i =
        (a x - b x) * ∏ i ∈ s', a i + b x * (∏ i ∈ s', a i - ∏ i ∈ s', b i) := by ring
    rw [hsplit]
    calc |(a x - b x) * ∏ i ∈ s', a i + b x * (∏ i ∈ s', a i - ∏ i ∈ s', b i)|
        ≤ |(a x - b x) * ∏ i ∈ s', a i| + |b x * (∏ i ∈ s', a i - ∏ i ∈ s', b i)| := abs_add_le _ _
      _ = |a x - b x| * |∏ i ∈ s', a i| + |b x| * |∏ i ∈ s', a i - ∏ i ∈ s', b i| := by
          rw [abs_mul, abs_mul]
      _ ≤ |a x - b x| * 1 + 1 * |∏ i ∈ s', a i - ∏ i ∈ s', b i| := by
          gcongr
          · rw [abs_of_nonneg hpa.1]; exact hpa.2
          · rw [abs_of_nonneg hbx.1]; exact hbx.2
      _ ≤ |a x - b x| + ∑ i ∈ s', |a i - b i| := by
          rw [mul_one, one_mul]
          linarith [ih (fun i hi => ha i (mem_insert_of_mem hi))
            (fun i hi => hb i (mem_insert_of_mem hi))]

private lemma abs_tanh_le_one (x : ℝ) : |Real.tanh x| ≤ 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos x), div_le_one (Real.cosh_pos x)]
  have h := Real.cosh_sq x
  have h1 : Real.sinh x ^ 2 ≤ Real.cosh x ^ 2 := by nlinarith
  have h2 : |Real.sinh x| ≤ |Real.cosh x| := sq_le_sq.1 h1
  rwa [abs_of_pos (Real.cosh_pos x)] at h2

private lemma sechSq_bounds (x : ℝ) : 0 < 1 / Real.cosh x ^ 2 ∧ 1 / Real.cosh x ^ 2 ≤ 1 := by
  have hc := Real.one_le_cosh x
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]; nlinarith

private lemma hasDerivAt_sechSq (x : ℝ) :
    HasDerivAt (fun t => 1 / Real.cosh t ^ 2) (-2 * Real.tanh x * (1 / Real.cosh x ^ 2)) x := by
  have h1 : HasDerivAt (fun t => Real.cosh t ^ 2) (2 * Real.cosh x * Real.sinh x) x := by
    have := (Real.hasDerivAt_cosh x).pow 2
    refine this.congr_deriv ?_; ring
  have h2 : HasDerivAt (fun t => (Real.cosh t ^ 2)⁻¹)
      (-(2 * Real.cosh x * Real.sinh x) / (Real.cosh x ^ 2) ^ 2) x :=
    h1.inv (by positivity : Real.cosh x ^ 2 ≠ 0)
  have heq : (fun t => (Real.cosh t ^ 2)⁻¹) = (fun t => 1 / Real.cosh t ^ 2) := by
    funext t; rw [one_div]
  rw [heq] at h2
  refine h2.congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh]
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  field_simp [hc]

private lemma tanh_am_y0 (hd : 2 ≤ d) : Real.tanh (am_y0 d) = 1 / Real.sqrt (d : ℝ) := by
  have hnn : 0 ≤ Real.tanh (am_y0 d) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.2 (am_y0_nonneg d)) (Real.cosh_pos _).le
  have hsq : Real.tanh (am_y0 d) ^ 2 = (1 / Real.sqrt (d : ℝ)) ^ 2 := by
    rw [cs_tanh_y0_sq hd, div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  have hrhs : 0 ≤ 1 / Real.sqrt (d : ℝ) := by positivity
  nlinarith [sq_nonneg (Real.tanh (am_y0 d) - 1 / Real.sqrt (d : ℝ))]

/-- **§5.1: Global expansion of `am_F` around the critical fixed point `am_y0 d`.** -/
private lemma am_F_expand (hd : 2 ≤ d) (Y : Fin d → ℝ) :
    let mY := (d : ℝ)⁻¹ * ∑ i : Fin d, Y i
    let VY := (d : ℝ)⁻¹ * ∑ i : Fin d, (Y i - mY) ^ 2
    |am_F (fun i => am_y0 d + Y i) - am_y0 d + mY| ≤
      (d : ℝ) / 2 * VY + (d : ℝ) * (2 + 3 * (d : ℝ) + 3 * (d : ℝ) ^ 2) / 6 * |mY| ^ 3 := by
  intro mY VY
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hlam := lamc_pos hd
  -- Step 1: `t ↦ arsinh(√λ_c e^{-t})` is `1`-Lipschitz
  have hars_lip : ∀ a b : ℝ,
      |Real.arsinh (Real.sqrt (lamc d) * Real.exp (-a)) -
        Real.arsinh (Real.sqrt (lamc d) * Real.exp (-b))| ≤ |a - b| := by
    intro a b
    let φ : ℝ → ℝ := fun t => Real.arsinh (Real.sqrt (lamc d) * Real.exp (-t))
    let φ' : ℝ → ℝ := fun t => -(Real.sqrt (lamc d) * Real.exp (-t) /
        Real.sqrt (1 + (Real.sqrt (lamc d) * Real.exp (-t)) ^ 2))
    have hφ : ∀ t, HasDerivAt φ (φ' t) t := fun t => by
      have h0 : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).neg
      have h1 : HasDerivAt (fun s => Real.sqrt (lamc d) * Real.exp (-s))
          (-(Real.sqrt (lamc d) * Real.exp (-t))) t :=
        ((h0.exp).const_mul (Real.sqrt (lamc d))).congr_deriv (by ring)
      refine h1.arsinh.congr_deriv ?_; dsimp only [φ']; ring
    have hbd : ∀ t, |φ' t| ≤ 1 := fun t => by
      dsimp only [φ']
      set S := Real.sqrt (lamc d) * Real.exp (-t)
      have hS0 : 0 ≤ S := by positivity
      have hden : 0 < Real.sqrt (1 + S ^ 2) := Real.sqrt_pos.2 (by positivity)
      rw [abs_neg, abs_div, abs_of_nonneg hS0, abs_of_pos hden, div_le_one hden]
      calc S = Real.sqrt (S ^ 2) := (Real.sqrt_sq hS0).symm
        _ ≤ Real.sqrt (1 + S ^ 2) := Real.sqrt_le_sqrt (by linarith)
    rcases lt_trichotomy a b with hab | rfl | hba
    · have hcont : ContinuousOn φ (Set.Icc a b) := fun s _ => (hφ s).continuousAt.continuousWithinAt
      obtain ⟨c, _, hsl⟩ := exists_hasDerivAt_eq_slope φ φ' hab hcont (fun s _ => hφ s)
      have hsub : φ b - φ a = φ' c * (b - a) := by rw [hsl]; field_simp [(sub_pos.2 hab).ne']
      rw [abs_sub_comm, abs_sub_comm a b, hsub, abs_mul]
      calc |φ' c| * |b - a| ≤ 1 * |b - a| := mul_le_mul_of_nonneg_right (hbd c) (abs_nonneg _)
        _ = |b - a| := one_mul _
    · simp
    · have hcont : ContinuousOn φ (Set.Icc b a) := fun s _ => (hφ s).continuousAt.continuousWithinAt
      obtain ⟨c, _, hsl⟩ := exists_hasDerivAt_eq_slope φ φ' hba hcont (fun s _ => hφ s)
      have hsub : φ a - φ b = φ' c * (a - b) := by rw [hsl]; field_simp [(sub_pos.2 hba).ne']
      rw [hsub, abs_mul]
      calc |φ' c| * |a - b| ≤ 1 * |a - b| := mul_le_mul_of_nonneg_right (hbd c) (abs_nonneg _)
        _ = |a - b| := one_mul _
  -- Rewrite `am_F` via `exp (- ∑ log cosh)`
  have hamF_exp : ∀ z : Fin d → ℝ,
      am_F z = Real.arsinh (Real.sqrt (lamc d) * Real.exp (-∑ i : Fin d, Real.log (Real.cosh (z i)))) := by
    intro z
    have hprod : (∏ i : Fin d, Real.cosh (z i))⁻¹ =
        Real.exp (-∑ i : Fin d, Real.log (Real.cosh (z i))) := by
      rw [Real.exp_neg, Real.exp_sum]
      congr 1
      exact prod_congr rfl fun i _ => (Real.exp_log (Real.cosh_pos _)).symm
    unfold am_F; rw [hprod]
  have hstep1 : |am_F (fun i => am_y0 d + Y i) - am_F (fun _ : Fin d => am_y0 d + mY)| ≤ (d : ℝ) / 2 * VY := by
    rw [hamF_exp, hamF_exp]
    have hconst : ∑ _i : Fin d, Real.log (Real.cosh (am_y0 d + mY)) =
        (d : ℝ) * Real.log (Real.cosh (am_y0 d + mY)) := by
      rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hconst]
    refine (hars_lip _ _).trans ?_
    let δ := ∑ i : Fin d, |Y i|
    have hYδ : ∀ i : Fin d, |Y i| ≤ δ := fun i =>
      single_le_sum (f := fun j => |Y j|) (fun j _ => abs_nonneg _) (mem_univ i)
    have hlogc : ∀ x, |x| ≤ δ → HasDerivAt (fun t => Real.log (Real.cosh (am_y0 d + t)))
        (Real.tanh (am_y0 d + x)) x := fun x _ => by
      have h1 : HasDerivAt (fun t => am_y0 d + t) 1 x := (hasDerivAt_id x).const_add (am_y0 d)
      have h2 := ((Real.hasDerivAt_cosh _).comp x h1).log (Real.cosh_pos _).ne'
      refine h2.congr_deriv ?_; dsimp only [Function.comp_apply]; rw [Real.tanh_eq_sinh_div_cosh]; ring
    have htanhd : ∀ x, |x| ≤ δ → HasDerivAt (fun t => Real.tanh (am_y0 d + t))
        (1 / Real.cosh (am_y0 d + x) ^ 2) x := fun x _ => by
      have h1 : HasDerivAt (fun t => am_y0 d + t) 1 x := (hasDerivAt_id x).const_add (am_y0 d)
      exact ((am_hasDerivAt_tanh _).comp x h1).congr_deriv (by ring)
    have hbd2 : ∀ x, |x| ≤ δ → |1 / Real.cosh (am_y0 d + x) ^ 2| ≤ 1 := fun x _ => by
      rw [abs_of_pos (sechSq_bounds _).1]; exact (sechSq_bounds _).2
    simpa [mul_one] using sum_sub_mean_taylor2 hd zero_le_one hlogc htanhd hbd2 Y hYδ
  -- Step 2: 1D 3rd-order Taylor for `g(u) = am_F (fun _ => y₀ + u)`
  let g : ℝ → ℝ := fun u => Real.arsinh (Real.sqrt (lamc d) * Real.exp (-(d : ℝ) * Real.log (Real.cosh (am_y0 d + u))))
  have hg_eq : ∀ u, g u = am_F (fun _ : Fin d => am_y0 d + u) := fun u => by
    rw [hamF_exp]; dsimp only [g]; congr 3
    rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hcosh_arsinh : ∀ s : ℝ, Real.cosh (Real.arsinh s) = Real.sqrt (1 + s ^ 2) := fun s => by
    have h1 : Real.cosh (Real.arsinh s) ^ 2 = 1 + s ^ 2 := by
      rw [Real.cosh_sq', Real.sinh_arsinh]
    rw [← h1, Real.sqrt_sq (Real.cosh_pos _).le]
  let g' : ℝ → ℝ := fun u => -(d : ℝ) * Real.tanh (am_y0 d + u) * Real.tanh (g u)
  let g'' : ℝ → ℝ := fun u => -(d : ℝ) *
      ((1 / Real.cosh (am_y0 d + u) ^ 2) * Real.tanh (g u) +
        Real.tanh (am_y0 d + u) * (1 / Real.cosh (g u) ^ 2) * g' u)
  let g''' : ℝ → ℝ := fun u => -(d : ℝ) *
      ((-2 * Real.tanh (am_y0 d + u) * (1 / Real.cosh (am_y0 d + u) ^ 2)) * Real.tanh (g u) +
        (1 / Real.cosh (am_y0 d + u) ^ 2) * ((1 / Real.cosh (g u) ^ 2) * g' u) +
        ((1 / Real.cosh (am_y0 d + u) ^ 2) * (1 / Real.cosh (g u) ^ 2) +
          Real.tanh (am_y0 d + u) * (-2 * Real.tanh (g u) * (1 / Real.cosh (g u) ^ 2) * g' u)) * g' u +
        Real.tanh (am_y0 d + u) * (1 / Real.cosh (g u) ^ 2) * g'' u)
  have hdg : ∀ u, HasDerivAt g (g' u) u := fun u => by
    have h1 : HasDerivAt (fun t => am_y0 d + t) 1 u := (hasDerivAt_id u).const_add (am_y0 d)
    have h2 : HasDerivAt (fun t => Real.log (Real.cosh (am_y0 d + t))) (Real.tanh (am_y0 d + u)) u := by
      refine (((Real.hasDerivAt_cosh _).comp u h1).log (Real.cosh_pos _).ne').congr_deriv ?_
      dsimp only [Function.comp_apply]; rw [Real.tanh_eq_sinh_div_cosh]; ring
    have h3 : HasDerivAt (fun t => -(d : ℝ) * Real.log (Real.cosh (am_y0 d + t)))
        (-(d : ℝ) * Real.tanh (am_y0 d + u)) u := h2.const_mul (-(d : ℝ))
    have h4 := (h3.exp.const_mul (Real.sqrt (lamc d))).arsinh
    refine h4.congr_deriv ?_
    dsimp only [g', g]
    set S := Real.sqrt (lamc d) * Real.exp (-(d : ℝ) * Real.log (Real.cosh (am_y0 d + u)))
    have htanh : Real.tanh (Real.arsinh S) = S / Real.sqrt (1 + S ^ 2) := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_arsinh, hcosh_arsinh]
    rw [htanh]; ring
  have hdg' : ∀ u, HasDerivAt g' (g'' u) u := fun u => by
    have h1 : HasDerivAt (fun t => am_y0 d + t) 1 u := (hasDerivAt_id u).const_add (am_y0 d)
    have hT1 : HasDerivAt (fun t => Real.tanh (am_y0 d + t)) (1 / Real.cosh (am_y0 d + u) ^ 2) u :=
      ((am_hasDerivAt_tanh _).comp u h1).congr_deriv (by ring)
    have hT2 : HasDerivAt (fun t => Real.tanh (g t)) ((1 / Real.cosh (g u) ^ 2) * g' u) u :=
      (am_hasDerivAt_tanh (g u)).comp u (hdg u)
    have hmul := (hT1.mul hT2).const_mul (-(d : ℝ))
    have heq : (fun y => -(d : ℝ) * ((fun t => Real.tanh (am_y0 d + t)) * (fun t => Real.tanh (g t))) y) = g' := by
      funext t; dsimp only [g', Pi.mul_apply]; ring
    rw [heq] at hmul
    refine hmul.congr_deriv ?_; dsimp only [g'']; ring
  have hdg'' : ∀ u, HasDerivAt g'' (g''' u) u := fun u => by
    have h1 : HasDerivAt (fun t => am_y0 d + t) 1 u := (hasDerivAt_id u).const_add (am_y0 d)
    have hT1 : HasDerivAt (fun t => Real.tanh (am_y0 d + t)) (1 / Real.cosh (am_y0 d + u) ^ 2) u :=
      ((am_hasDerivAt_tanh _).comp u h1).congr_deriv (by ring)
    have hS1 : HasDerivAt (fun t => 1 / Real.cosh (am_y0 d + t) ^ 2)
        (-2 * Real.tanh (am_y0 d + u) * (1 / Real.cosh (am_y0 d + u) ^ 2)) u :=
      ((hasDerivAt_sechSq _).comp u h1).congr_deriv (by ring)
    have hT2 : HasDerivAt (fun t => Real.tanh (g t)) ((1 / Real.cosh (g u) ^ 2) * g' u) u :=
      (am_hasDerivAt_tanh (g u)).comp u (hdg u)
    have hS2 : HasDerivAt (fun t => 1 / Real.cosh (g t) ^ 2)
        (-2 * Real.tanh (g u) * (1 / Real.cosh (g u) ^ 2) * g' u) u :=
      (hasDerivAt_sechSq (g u)).comp u (hdg u)
    have hA := hS1.mul hT2
    have hB := (hT1.mul hS2).mul (hdg' u)
    have htot := (hA.add hB).const_mul (-(d : ℝ))
    refine htot.congr_deriv ?_; dsimp only [g''', Pi.mul_apply]; ring
  have hg'''_bd : ∀ u, |g''' u| ≤ (d : ℝ) * (2 + 3 * (d : ℝ) + 3 * (d : ℝ) ^ 2) := fun u => by
    have hT1 := abs_tanh_le_one (am_y0 d + u)
    have hT2 := abs_tanh_le_one (g u)
    have hS1 : |1 / Real.cosh (am_y0 d + u) ^ 2| ≤ 1 := by
      rw [abs_of_pos (sechSq_bounds _).1]; exact (sechSq_bounds _).2
    have hS2 : |1 / Real.cosh (g u) ^ 2| ≤ 1 := by
      rw [abs_of_pos (sechSq_bounds _).1]; exact (sechSq_bounds _).2
    have hgp : |g' u| ≤ (d : ℝ) := by
      dsimp only [g']
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos hd0]
      calc (d : ℝ) * |Real.tanh (am_y0 d + u)| * |Real.tanh (g u)|
          ≤ (d : ℝ) * 1 * 1 := by gcongr
        _ = (d : ℝ) := by ring
    have hgpp : |g'' u| ≤ (d : ℝ) * (1 + (d : ℝ)) := by
      dsimp only [g'']
      rw [abs_mul, abs_neg, abs_of_pos hd0]
      have h1 : |(1 / Real.cosh (am_y0 d + u) ^ 2) * Real.tanh (g u)| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_mul hS1 hT2 (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul 1))
      have h2 : |Real.tanh (am_y0 d + u) * (1 / Real.cosh (g u) ^ 2) * g' u| ≤ (d : ℝ) := by
        rw [abs_mul, abs_mul]; calc _ ≤ 1 * 1 * (d : ℝ) := by gcongr
          _ = (d : ℝ) := by ring
      have hsum := (abs_add_le _ _).trans (add_le_add h1 h2)
      exact mul_le_mul_of_nonneg_left hsum hd0.le
    dsimp only [g''']
    rw [abs_mul, abs_neg, abs_of_pos hd0]
    refine mul_le_mul_of_nonneg_left ?_ hd0.le
    have p1 : |(-2 * Real.tanh (am_y0 d + u) * (1 / Real.cosh (am_y0 d + u) ^ 2)) * Real.tanh (g u)| ≤ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc 2 * |Real.tanh (am_y0 d + u)| * |1 / Real.cosh (am_y0 d + u) ^ 2| * |Real.tanh (g u)|
          ≤ 2 * 1 * 1 * 1 := by gcongr
        _ = 2 := by ring
    have p2 : |(1 / Real.cosh (am_y0 d + u) ^ 2) * ((1 / Real.cosh (g u) ^ 2) * g' u)| ≤ (d : ℝ) := by
      rw [abs_mul, abs_mul]; calc _ ≤ 1 * (1 * (d : ℝ)) := by gcongr
        _ = (d : ℝ) := by ring
    have p3 : |((1 / Real.cosh (am_y0 d + u) ^ 2) * (1 / Real.cosh (g u) ^ 2) +
        Real.tanh (am_y0 d + u) * (-2 * Real.tanh (g u) * (1 / Real.cosh (g u) ^ 2) * g' u)) * g' u| ≤
        (1 + 2 * (d : ℝ)) * (d : ℝ) := by
      rw [abs_mul]
      have q1 : |(1 / Real.cosh (am_y0 d + u) ^ 2) * (1 / Real.cosh (g u) ^ 2)| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_mul hS1 hS2 (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul 1))
      have q2 : |Real.tanh (am_y0 d + u) * (-2 * Real.tanh (g u) * (1 / Real.cosh (g u) ^ 2) * g' u)| ≤ 2 * (d : ℝ) := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        calc _ ≤ 1 * (2 * 1 * 1 * (d : ℝ)) := by gcongr
          _ = 2 * (d : ℝ) := by ring
      have qsum := (abs_add_le _ _).trans (add_le_add q1 q2)
      exact mul_le_mul qsum hgp (abs_nonneg _) (by positivity)
    have p4 : |Real.tanh (am_y0 d + u) * (1 / Real.cosh (g u) ^ 2) * g'' u| ≤ (d : ℝ) * (1 + (d : ℝ)) := by
      rw [abs_mul, abs_mul]
      calc _ ≤ 1 * 1 * ((d : ℝ) * (1 + (d : ℝ))) := by gcongr
        _ = (d : ℝ) * (1 + (d : ℝ)) := by ring
    have t1 := abs_add_le
      ((-2 * Real.tanh (am_y0 d + u) * (1 / Real.cosh (am_y0 d + u) ^ 2)) * Real.tanh (g u) +
        (1 / Real.cosh (am_y0 d + u) ^ 2) * ((1 / Real.cosh (g u) ^ 2) * g' u) +
        ((1 / Real.cosh (am_y0 d + u) ^ 2) * (1 / Real.cosh (g u) ^ 2) +
          Real.tanh (am_y0 d + u) * (-2 * Real.tanh (g u) * (1 / Real.cosh (g u) ^ 2) * g' u)) * g' u)
      (Real.tanh (am_y0 d + u) * (1 / Real.cosh (g u) ^ 2) * g'' u)
    have t2 := abs_add_le
      ((-2 * Real.tanh (am_y0 d + u) * (1 / Real.cosh (am_y0 d + u) ^ 2)) * Real.tanh (g u) +
        (1 / Real.cosh (am_y0 d + u) ^ 2) * ((1 / Real.cosh (g u) ^ 2) * g' u))
      (((1 / Real.cosh (am_y0 d + u) ^ 2) * (1 / Real.cosh (g u) ^ 2) +
          Real.tanh (am_y0 d + u) * (-2 * Real.tanh (g u) * (1 / Real.cosh (g u) ^ 2) * g' u)) * g' u)
    have t3 := abs_add_le
      ((-2 * Real.tanh (am_y0 d + u) * (1 / Real.cosh (am_y0 d + u) ^ 2)) * Real.tanh (g u))
      ((1 / Real.cosh (am_y0 d + u) ^ 2) * ((1 / Real.cosh (g u) ^ 2) * g' u))
    nlinarith
  have hg0 : g 0 = am_y0 d := by rw [hg_eq]; simp [am_F_const hd]
  have hgp0 : g' 0 = -1 := by
    dsimp only [g']; rw [add_zero, hg0]
    have hsq : Real.tanh (am_y0 d) * Real.tanh (am_y0 d) = 1 / (d : ℝ) := by
      rw [← sq]; exact cs_tanh_y0_sq hd
    rw [mul_assoc, hsq]; field_simp [hd0.ne']
  have hgpp0 : g'' 0 = 0 := by
    dsimp only [g'']; rw [add_zero, hg0, hgp0]; ring
  have hstep2 := taylor3_bound (f := g) (f' := g') (f'' := g'') (f''' := g''')
    (δ := |mY|) (M := (d : ℝ) * (2 + 3 * (d : ℝ) + 3 * (d : ℝ) ^ 2))
    (abs_nonneg _) (by positivity) (fun u _ => hdg u) (fun u _ => hdg' u)
    (fun u _ => hdg'' u) (fun u _ => hg'''_bd u) (x := mY) le_rfl
  rw [hg0, hgp0, hgpp0, hg_eq] at hstep2
  have heq2 : am_F (fun _ : Fin d => am_y0 d + mY) - am_y0 d - -1 * mY - 0 / 2 * mY ^ 2 =
      am_F (fun _ : Fin d => am_y0 d + mY) - am_y0 d + mY := by ring
  rw [heq2] at hstep2
  have htri : |am_F (fun i => am_y0 d + Y i) - am_y0 d + mY| ≤
      |am_F (fun i => am_y0 d + Y i) - am_F (fun _ : Fin d => am_y0 d + mY)| +
        |am_F (fun _ : Fin d => am_y0 d + mY) - am_y0 d + mY| := by
    have e : am_F (fun i => am_y0 d + Y i) - am_y0 d + mY =
        (am_F (fun i => am_y0 d + Y i) - am_F (fun _ : Fin d => am_y0 d + mY)) +
          (am_F (fun _ : Fin d => am_y0 d + mY) - am_y0 d + mY) := by ring
    rw [e]; exact abs_add_le _ _
  linarith

/-- Centered occupancy shift `f_s(y) = tanh(y₀ + y)² - 1/d`. -/
private def i4fs (d : ℕ) (y : ℝ) : ℝ := Real.tanh (am_y0 d + y) ^ 2 - 1 / (d : ℝ)

/-- Normalized shift `g_f(y) = f_s(y) / q`. -/
private def i4gf (d : ℕ) (y : ℝ) : ℝ := i4fs d y / qd d

/-- First-order slope `c₁ = 2 / √d` (so `c₁² = 4 / d`). -/
private def i4c1 (d : ℕ) : ℝ := 2 / Real.sqrt (d : ℝ)

/-- Linear coefficient `L(m) = (1 - (d + 1) m) c₁` of `log R_mean`. -/
private def i4Lcoef (d : ℕ) (mval : ℝ) : ℝ := (1 - ((d : ℝ) + 1) * mval) * i4c1 d

/-- Idealized mean factor `R_mean(m, Y)` (`priority.tex` eq. (27)). -/
private def i4Rmean (d : ℕ) (mval : ℝ) (Y : Fin d → ℝ) : ℝ :=
  (∏ i : Fin d, (1 - mval * i4gf d (Y i))) /
    (1 + ((1 - mval) / (d : ℝ)) * ((∏ i : Fin d, (1 - i4gf d (Y i))) - 1))

/-- Noise sensitivity `α(y) = g_f(y) / (1 - m g_f(y))`. -/
private def i4Alpha (d : ℕ) (mval y : ℝ) : ℝ := i4gf d y / (1 - mval * i4gf d y)

/-- Global derivative and Taylor bounds for `i4gf d y`. -/
private lemma i4gf_bounds (hd : 2 ≤ d) :
    let gf' : ℝ → ℝ := fun y => 2 * Real.tanh (am_y0 d + y) * (1 / Real.cosh (am_y0 d + y) ^ 2) / qd d
    let gf'' : ℝ → ℝ := fun y =>
      2 * (1 / Real.cosh (am_y0 d + y) ^ 2) * (1 - 3 * Real.tanh (am_y0 d + y) ^ 2) / qd d
    (∀ y, HasDerivAt (i4gf d) (gf' y) y) ∧
    (∀ y, HasDerivAt gf' (gf'' y) y) ∧
    (∀ y, |gf' y| ≤ 2 / qd d) ∧
    (∀ y, |gf'' y| ≤ 8 / qd d) ∧
    (∀ y, |i4gf d y| ≤ 2 / qd d * |y|) ∧
    (∀ y, |i4gf d y - i4c1 d * y| ≤ 4 / qd d * y ^ 2) ∧
    (∀ y, |i4gf d y - i4c1 d * y - ((d : ℝ) - 3) / (d : ℝ) * y ^ 2| ≤ 40 / (6 * qd d) * |y| ^ 3) := by
  intro gf' gf''
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hq := qd_pos hd
  have hsech_eq : ∀ x : ℝ, 1 / Real.cosh x ^ 2 = 1 - Real.tanh x ^ 2 := fun x => by
    rw [Real.tanh_eq_sinh_div_cosh, div_pow]
    have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
    have hsq := Real.cosh_sq x
    field_simp [hc]; linarith
  have hdgf : ∀ y, HasDerivAt (i4gf d) (gf' y) y := fun y => by
    have h1 : HasDerivAt (fun t => am_y0 d + t) 1 y := (hasDerivAt_id y).const_add (am_y0 d)
    have hT : HasDerivAt (fun t => Real.tanh (am_y0 d + t)) (1 / Real.cosh (am_y0 d + y) ^ 2) y :=
      ((am_hasDerivAt_tanh _).comp y h1).congr_deriv (by ring)
    have h2 := ((hT.pow 2).sub_const (1 / (d : ℝ))).div_const (qd d)
    refine h2.congr_deriv ?_; dsimp only [gf']; ring
  have hdgf' : ∀ y, HasDerivAt gf' (gf'' y) y := fun y => by
    have h1 : HasDerivAt (fun t => am_y0 d + t) 1 y := (hasDerivAt_id y).const_add (am_y0 d)
    have hT : HasDerivAt (fun t => Real.tanh (am_y0 d + t)) (1 / Real.cosh (am_y0 d + y) ^ 2) y :=
      ((am_hasDerivAt_tanh _).comp y h1).congr_deriv (by ring)
    have hS : HasDerivAt (fun t => 1 / Real.cosh (am_y0 d + t) ^ 2)
        (-2 * Real.tanh (am_y0 d + y) * (1 / Real.cosh (am_y0 d + y) ^ 2)) y :=
      ((hasDerivAt_sechSq _).comp y h1).congr_deriv (by ring)
    have h2 := (((hT.const_mul 2).mul hS).div_const (qd d))
    refine h2.congr_deriv ?_
    dsimp only [gf'']; rw [hsech_eq (am_y0 d + y)]; ring
  let gf''' : ℝ → ℝ := fun y =>
    -4 * Real.tanh (am_y0 d + y) * (1 / Real.cosh (am_y0 d + y) ^ 2) *
      (4 - 6 * Real.tanh (am_y0 d + y) ^ 2) / qd d
  have hdgf'' : ∀ y, HasDerivAt gf'' (gf''' y) y := fun y => by
    have h1 : HasDerivAt (fun t => am_y0 d + t) 1 y := (hasDerivAt_id y).const_add (am_y0 d)
    have hT : HasDerivAt (fun t => Real.tanh (am_y0 d + t)) (1 / Real.cosh (am_y0 d + y) ^ 2) y :=
      ((am_hasDerivAt_tanh _).comp y h1).congr_deriv (by ring)
    have hS : HasDerivAt (fun t => 1 / Real.cosh (am_y0 d + t) ^ 2)
        (-2 * Real.tanh (am_y0 d + y) * (1 / Real.cosh (am_y0 d + y) ^ 2)) y :=
      ((hasDerivAt_sechSq _).comp y h1).congr_deriv (by ring)
    have h3 : HasDerivAt (fun t => 1 - 3 * Real.tanh (am_y0 d + t) ^ 2)
        (-6 * Real.tanh (am_y0 d + y) * (1 / Real.cosh (am_y0 d + y) ^ 2)) y := by
      refine ((hasDerivAt_const y (1 : ℝ)).sub ((hT.pow 2).const_mul 3)).congr_deriv ?_; ring
    have h2 := (((hS.const_mul 2).mul h3).div_const (qd d))
    refine h2.congr_deriv ?_
    dsimp only [gf''']; rw [hsech_eq (am_y0 d + y)]; ring
  have hbd1 : ∀ y, |gf' y| ≤ 2 / qd d := fun y => by
    dsimp only [gf']
    rw [abs_div, abs_of_pos hq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hT := abs_tanh_le_one (am_y0 d + y)
    have hS : |1 / Real.cosh (am_y0 d + y) ^ 2| ≤ 1 := by
      rw [abs_of_pos (sechSq_bounds _).1]; exact (sechSq_bounds _).2
    refine div_le_div_of_nonneg_right ?_ hq.le
    calc 2 * |Real.tanh (am_y0 d + y)| * |1 / Real.cosh (am_y0 d + y) ^ 2| ≤ 2 * 1 * 1 := by gcongr
      _ = 2 := by ring
  have hbd2 : ∀ y, |gf'' y| ≤ 8 / qd d := fun y => by
    dsimp only [gf'']
    rw [abs_div, abs_of_pos hq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hT := abs_tanh_le_one (am_y0 d + y)
    have hT2 : Real.tanh (am_y0 d + y) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (Real.tanh (am_y0 d + y))]
    have hS : |1 / Real.cosh (am_y0 d + y) ^ 2| ≤ 1 := by
      rw [abs_of_pos (sechSq_bounds _).1]; exact (sechSq_bounds _).2
    have h3 : |1 - 3 * Real.tanh (am_y0 d + y) ^ 2| ≤ 4 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (Real.tanh (am_y0 d + y))]
    refine div_le_div_of_nonneg_right ?_ hq.le
    calc 2 * |1 / Real.cosh (am_y0 d + y) ^ 2| * |1 - 3 * Real.tanh (am_y0 d + y) ^ 2|
        ≤ 2 * 1 * 4 := by gcongr
      _ = 8 := by ring
  have hbd3 : ∀ y, |gf''' y| ≤ 40 / qd d := fun y => by
    dsimp only [gf''']
    rw [abs_div, abs_of_pos hq, abs_mul, abs_mul, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hT := abs_tanh_le_one (am_y0 d + y)
    have hT2 : Real.tanh (am_y0 d + y) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (Real.tanh (am_y0 d + y))]
    have hS : |1 / Real.cosh (am_y0 d + y) ^ 2| ≤ 1 := by
      rw [abs_of_pos (sechSq_bounds _).1]; exact (sechSq_bounds _).2
    have h4 : |4 - 6 * Real.tanh (am_y0 d + y) ^ 2| ≤ 10 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (Real.tanh (am_y0 d + y))]
    refine div_le_div_of_nonneg_right ?_ hq.le
    calc 4 * |Real.tanh (am_y0 d + y)| * |1 / Real.cosh (am_y0 d + y) ^ 2| *
            |4 - 6 * Real.tanh (am_y0 d + y) ^ 2|
        ≤ 4 * 1 * 1 * 10 := by gcongr
      _ = 40 := by ring
  have hgf0 : i4gf d 0 = 0 := by
    unfold i4gf i4fs; rw [add_zero, cs_tanh_y0_sq hd, sub_self, zero_div]
  have hq_eq : 1 / Real.cosh (am_y0 d) ^ 2 = qd d := by
    rw [hsech_eq, cs_tanh_y0_sq hd]; unfold qd; field_simp [hd0.ne']
  have hgf'0 : gf' 0 = i4c1 d := by
    dsimp only [gf']; rw [add_zero, tanh_am_y0 hd, hq_eq]; unfold i4c1; field_simp [hq.ne']
  have hgf''0 : gf'' 0 = 2 * ((d : ℝ) - 3) / (d : ℝ) := by
    dsimp only [gf'']; rw [add_zero, hq_eq, cs_tanh_y0_sq hd]; field_simp [hq.ne', hd0.ne']
  refine ⟨hdgf, hdgf', hbd1, hbd2, ?_, ?_, ?_⟩
  · intro y
    rcases lt_trichotomy 0 y with hy | rfl | hy
    · have hc : ContinuousOn (i4gf d) (Set.Icc 0 y) := fun s _ => (hdgf s).continuousAt.continuousWithinAt
      obtain ⟨c, _, hsl⟩ := exists_hasDerivAt_eq_slope (i4gf d) gf' hy hc (fun s _ => hdgf s)
      rw [hgf0, sub_zero, sub_zero] at hsl
      have heq : i4gf d y = gf' c * y := by rw [hsl]; field_simp [hy.ne']
      rw [heq, abs_mul]; exact mul_le_mul_of_nonneg_right (hbd1 c) (abs_nonneg _)
    · simp [hgf0]
    · have hc : ContinuousOn (i4gf d) (Set.Icc y 0) := fun s _ => (hdgf s).continuousAt.continuousWithinAt
      obtain ⟨c, _, hsl⟩ := exists_hasDerivAt_eq_slope (i4gf d) gf' hy hc (fun s _ => hdgf s)
      rw [hgf0, zero_sub, zero_sub] at hsl
      have heq : i4gf d y = gf' c * y := by
        have hny : -y ≠ 0 := by linarith
        have : -i4gf d y = gf' c * (-y) := by rw [hsl, div_mul_cancel₀ _ hny]
        linarith
      rw [heq, abs_mul]; exact mul_le_mul_of_nonneg_right (hbd1 c) (abs_nonneg _)
  · intro y
    have h := taylor2_between (f := i4gf d) (f' := gf') (f'' := gf'') (δ := |y|) (M := 8 / qd d)
      (by positivity) (fun t _ => hdgf t) (fun t _ => hdgf' t) (fun t _ => hbd2 t)
      (by rw [abs_zero]; exact abs_nonneg y) le_rfl
    rw [hgf0, hgf'0, sub_zero, sub_zero] at h
    calc |i4gf d y - i4c1 d * y| ≤ 8 / qd d / 2 * y ^ 2 := h
      _ = 4 / qd d * y ^ 2 := by ring
  · intro y
    have h := taylor3_bound (f := i4gf d) (f' := gf') (f'' := gf'') (f''' := gf''')
      (δ := |y|) (M := 40 / qd d) (abs_nonneg _) (by positivity)
      (fun t _ => hdgf t) (fun t _ => hdgf' t) (fun t _ => hdgf'' t) (fun t _ => hbd3 t) le_rfl
    rw [hgf0, hgf'0, hgf''0, sub_zero] at h
    have e1 : i4gf d y - i4c1 d * y - 2 * ((d : ℝ) - 3) / (d : ℝ) / 2 * y ^ 2 =
        i4gf d y - i4c1 d * y - ((d : ℝ) - 3) / (d : ℝ) * y ^ 2 := by ring
    have e2 : 40 / qd d / 6 * |y| ^ 3 = 40 / (6 * qd d) * |y| ^ 3 := by ring
    rwa [e1, e2] at h

/-- Elementary binomial cubic remainder: `|(1 - z)^k - 1 + k z - k(k-1)/2 z²| ≤ k³ |z|³`
for `|z| ≤ 1 / (2 k)` (`k ≥ 1`). -/
private lemma one_sub_pow_taylor2 : ∀ (k : ℕ) (z : ℝ), (k : ℝ) * |z| ≤ 1 / 2 →
    |(1 - z) ^ k - 1 + (k : ℝ) * z - (k : ℝ) * ((k : ℝ) - 1) / 2 * z ^ 2| ≤
      (k : ℝ) ^ 3 * |z| ^ 3
  | 0, z, _ => by simp
  | k + 1, z, hz => by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
    have hz_k : (k : ℝ) * |z| ≤ 1 / 2 := by
      have : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      nlinarith [abs_nonneg z]
    have ih := one_sub_pow_taylor2 k z hz_k
    have hident : (1 - z) ^ (k + 1) - 1 + ((k + 1 : ℕ) : ℝ) * z -
        ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / 2 * z ^ 2 =
        (1 - z) * ((1 - z) ^ k - 1 + (k : ℝ) * z - (k : ℝ) * ((k : ℝ) - 1) / 2 * z ^ 2) -
        (k : ℝ) * ((k : ℝ) - 1) / 2 * z ^ 3 := by push_cast; ring
    rw [hident]
    have h1z : |1 - z| ≤ 1 + 1 / (2 * ((k : ℝ) + 1)) := by
      have hzk' : |z| ≤ 1 / (2 * ((k : ℝ) + 1)) := by
        rw [le_div_iff₀ (by positivity)]
        push_cast at hz; linarith
      have := abs_sub (1 : ℝ) z
      rw [abs_one] at this; linarith
    have hkk : |(k : ℝ) * ((k : ℝ) - 1) / 2| ≤ (k : ℝ) ^ 2 / 2 := by
      rcases k with _ | k'
      · simp
      · have he : ((k' + 1 : ℕ) : ℝ) * (((k' + 1 : ℕ) : ℝ) - 1) / 2 =
            ((k' : ℝ) + 1) * (k' : ℝ) / 2 := by push_cast; ring
        rw [he, abs_of_nonneg (by positivity)]
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k']
    have hb1 : |(1 - z) * ((1 - z) ^ k - 1 + (k : ℝ) * z - (k : ℝ) * ((k : ℝ) - 1) / 2 * z ^ 2)| ≤
        (1 + 1 / (2 * ((k : ℝ) + 1))) * ((k : ℝ) ^ 3 * |z| ^ 3) := by
      rw [abs_mul]; exact mul_le_mul h1z ih (abs_nonneg _) (by positivity)
    have hb2 : |(k : ℝ) * ((k : ℝ) - 1) / 2 * z ^ 3| ≤ (k : ℝ) ^ 2 / 2 * |z| ^ 3 := by
      rw [abs_mul, abs_pow]; exact mul_le_mul_of_nonneg_right hkk (by positivity)
    have htri := (abs_sub _ _).trans (add_le_add hb1 hb2)
    have hcoef : (1 + 1 / (2 * ((k : ℝ) + 1))) * (k : ℝ) ^ 3 + (k : ℝ) ^ 2 / 2 ≤
        ((k + 1 : ℕ) : ℝ) ^ 3 := by
      push_cast
      have hpos : (0 : ℝ) < 2 * ((k : ℝ) + 1) := by positivity
      rw [← sub_nonneg]
      have e : ((k : ℝ) + 1) ^ 3 - ((1 + 1 / (2 * ((k : ℝ) + 1))) * (k : ℝ) ^ 3 + (k : ℝ) ^ 2 / 2) =
          (4 * (k : ℝ) ^ 3 + 11 * (k : ℝ) ^ 2 + 8 * (k : ℝ) + 2) / (2 * ((k : ℝ) + 1)) := by
        field_simp [hpos.ne']; ring
      rw [e]; positivity
    calc _ ≤ ((1 + 1 / (2 * ((k : ℝ) + 1))) * (k : ℝ) ^ 3 + (k : ℝ) ^ 2 / 2) * |z| ^ 3 := by linarith
      _ ≤ ((k + 1 : ℕ) : ℝ) ^ 3 * |z| ^ 3 := mul_le_mul_of_nonneg_right hcoef (by positivity)

/-- **§5.2a: Diagonal expansion of `log (i4Rmean d m (fun _ => mY))` around `0`.** -/
private lemma i4Rmean_log_diag_expand (hd : 2 ≤ d) {mval mY : ℝ} (hm0 : 0 ≤ mval) (hm1 : mval ≤ 1)
    (hmY : |mY| ≤ qd d / (8 * (d : ℝ))) :
    |((d : ℝ) * Real.log (1 - mval * i4gf d mY) -
        Real.log (1 + ((1 - mval) / (d : ℝ)) * ((1 - i4gf d mY) ^ d - 1))) -
      (i4Lcoef d mval * mY - (i4c1 d ^ 2 / 2) * i4Q d mval * mY ^ 2)| ≤
      400 * (d : ℝ) ^ 3 / qd d ^ 3 * |mY| ^ 3 := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hq := qd_pos hd
  have hq1 := qd_lt_one hd
  obtain ⟨_, _, _, _, hgf_lin, _, hgf_cub⟩ := i4gf_bounds hd
  set z := i4gf d mY
  set Φm : ℝ := (d : ℝ) * Real.log (1 - mval * z) -
      Real.log (1 + ((1 - mval) / (d : ℝ)) * ((1 - z) ^ d - 1))
  have hz_bd : |z| ≤ 1 / (4 * (d : ℝ)) := by
    calc |z| ≤ 2 / qd d * |mY| := hgf_lin mY
      _ ≤ 2 / qd d * (qd d / (8 * (d : ℝ))) := mul_le_mul_of_nonneg_left hmY (by positivity)
      _ = 1 / (4 * (d : ℝ)) := by field_simp [hq.ne', hd0.ne']; ring
  have hdz : (d : ℝ) * |z| ≤ 1 / 4 := by
    rw [le_div_iff₀ (by positivity)] at hz_bd; linarith
  have hz_18 : |z| ≤ 1 / 8 := by nlinarith
  have hm_z : |-mval * z| ≤ 1 / 2 := by
    rw [abs_mul, abs_neg, abs_of_nonneg hm0]; nlinarith [abs_nonneg z]
  have hlog1 := tf_log2 hm_z
  have hlog1' : |(d : ℝ) * Real.log (1 - mval * z) -
      (-(d : ℝ) * mval * z - (d : ℝ) * mval ^ 2 / 2 * z ^ 2)| ≤ 2 * (d : ℝ) * |z| ^ 3 := by
    have e1 : 1 + -mval * z = 1 - mval * z := by ring
    rw [e1] at hlog1
    have hmul := mul_le_mul_of_nonneg_left hlog1 hd0.le
    have e2 : (d : ℝ) * |Real.log (1 - mval * z) - -mval * z + (-mval * z) ^ 2 / 2| =
        |(d : ℝ) * Real.log (1 - mval * z) - (-(d : ℝ) * mval * z - (d : ℝ) * mval ^ 2 / 2 * z ^ 2)| := by
      calc (d : ℝ) * |Real.log (1 - mval * z) - -mval * z + (-mval * z) ^ 2 / 2|
          = |(d : ℝ)| * |Real.log (1 - mval * z) - -mval * z + (-mval * z) ^ 2 / 2| := by rw [abs_of_pos hd0]
        _ = |(d : ℝ) * (Real.log (1 - mval * z) - -mval * z + (-mval * z) ^ 2 / 2)| := (abs_mul _ _).symm
        _ = _ := by congr 1; ring
    rw [e2] at hmul
    refine hmul.trans ?_
    have hmz : |-mval * z| ≤ |z| := by rw [abs_mul, abs_neg, abs_of_nonneg hm0]; nlinarith [abs_nonneg z]
    have hmz3 : |-mval * z| ^ 3 ≤ |z| ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hmz 3
    nlinarith only [hmz3, hd0]
  set w := ((1 - mval) / (d : ℝ)) * ((1 - z) ^ d - 1)
  have hpow := one_sub_pow_taylor2 d z (by linarith)
  set rw_err := w - (-(1 - mval) * z + (1 - mval) * ((d : ℝ) - 1) / 2 * z ^ 2)
  have hrw_bd : |rw_err| ≤ (d : ℝ) ^ 2 * |z| ^ 3 := by
    have e : rw_err = ((1 - mval) / (d : ℝ)) *
        ((1 - z) ^ d - 1 + (d : ℝ) * z - (d : ℝ) * ((d : ℝ) - 1) / 2 * z ^ 2) := by
      dsimp only [rw_err, w]; field_simp [hd0.ne']; ring
    rw [e, abs_mul, abs_div, abs_of_nonneg (by linarith : 0 ≤ 1 - mval), abs_of_pos hd0]
    calc (1 - mval) / (d : ℝ) * |(1 - z) ^ d - 1 + (d : ℝ) * z - (d : ℝ) * ((d : ℝ) - 1) / 2 * z ^ 2|
        ≤ 1 / (d : ℝ) * ((d : ℝ) ^ 3 * |z| ^ 3) :=
          mul_le_mul (div_le_div_of_nonneg_right (by linarith) hd0.le) hpow (abs_nonneg _) (by positivity)
      _ = (d : ℝ) ^ 2 * |z| ^ 3 := by field_simp [hd0.ne']
  have hw_bd : |w| ≤ 2 * |z| := by
    have ew : w = -(1 - mval) * z + (1 - mval) * ((d : ℝ) - 1) / 2 * z ^ 2 + rw_err := by
      dsimp only [rw_err]; ring
    rw [ew]
    have t1 : |-(1 - mval) * z| ≤ |z| := by
      rw [abs_mul, abs_neg, abs_of_nonneg (by linarith : 0 ≤ 1 - mval)]; nlinarith [abs_nonneg z]
    have t2 : |(1 - mval) * ((d : ℝ) - 1) / 2 * z ^ 2| ≤ 1 / 8 * |z| := by
      rw [abs_mul, abs_div, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - mval),
        abs_of_nonneg (by linarith : 0 ≤ (d : ℝ) - 1), abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_pow, sq]
      have h1 : ((d : ℝ) - 1) * |z| ≤ 1 / 4 := by nlinarith only [hdz, abs_nonneg z]
      have h2 : (1 - mval) * (((d : ℝ) - 1) * |z|) ≤ 1 / 4 := by nlinarith only [hm0, hm1, h1, hd2, abs_nonneg z]
      nlinarith only [h2, abs_nonneg z]
    have t3 : |rw_err| ≤ 1 / 16 * |z| := by
      have hsq : ((d : ℝ) * |z|) ^ 2 ≤ 1 / 16 := by nlinarith only [hdz, mul_nonneg hd0.le (abs_nonneg z)]
      have e : (d : ℝ) ^ 2 * |z| ^ 3 = ((d : ℝ) * |z|) ^ 2 * |z| := by ring
      rw [e] at hrw_bd; nlinarith only [hrw_bd, hsq, abs_nonneg z]
    have htr := (abs_add_le (-(1 - mval) * z + (1 - mval) * ((d : ℝ) - 1) / 2 * z ^ 2) rw_err).trans
      (add_le_add (abs_add_le (-(1 - mval) * z) ((1 - mval) * ((d : ℝ) - 1) / 2 * z ^ 2)) le_rfl)
    linarith only [htr, t1, t2, t3, abs_nonneg z]
  have hw_12 : |w| ≤ 1 / 2 := by linarith only [hw_bd, hz_18]
  have hlog2 := tf_log2 hw_12
  have hw2_err : |(w - w ^ 2 / 2) - (-(1 - mval) * z + (1 - mval) * ((d : ℝ) - 2 + mval) / 2 * z ^ 2)| ≤
      4 * (d : ℝ) ^ 2 * |z| ^ 3 := by
    set w0 := -(1 - mval) * z
    set w1 := (1 - mval) * ((d : ℝ) - 1) / 2 * z ^ 2 + rw_err
    have hw_eq : w = w0 + w1 := by dsimp only [w0, w1, rw_err]; ring
    have hw1_bd : |w1| ≤ (d : ℝ) * z ^ 2 := by
      dsimp only [w1]
      have a1 : |(1 - mval) * ((d : ℝ) - 1) / 2 * z ^ 2| ≤ (d : ℝ) / 2 * z ^ 2 := by
        rw [abs_mul, abs_div, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - mval),
          abs_of_nonneg (by linarith : 0 ≤ (d : ℝ) - 1), abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_nonneg (sq_nonneg z)]
        have hcoef : (1 - mval) * ((d : ℝ) - 1) / 2 ≤ (d : ℝ) / 2 := by nlinarith only [hm0, hm1, hd2]
        exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg z)
      have a2 : |rw_err| ≤ (d : ℝ) / 4 * z ^ 2 := by
        have e : (d : ℝ) ^ 2 * |z| ^ 3 = ((d : ℝ) * |z|) * ((d : ℝ) * z ^ 2) := by rw [← sq_abs z]; ring
        calc |rw_err| ≤ ((d : ℝ) * |z|) * ((d : ℝ) * z ^ 2) := by rwa [← e]
          _ ≤ (1 / 4) * ((d : ℝ) * z ^ 2) := mul_le_mul_of_nonneg_right hdz (by positivity)
          _ = (d : ℝ) / 4 * z ^ 2 := by ring
      have hsum : (d : ℝ) / 2 * z ^ 2 + (d : ℝ) / 4 * z ^ 2 = (3 / 4) * ((d : ℝ) * z ^ 2) := by ring
      have hnn : 0 ≤ (d : ℝ) * z ^ 2 := by positivity
      exact (abs_add_le _ _).trans (by linarith only [a1, a2, hsum, hnn])
    have e : (w - w ^ 2 / 2) - (-(1 - mval) * z + (1 - mval) * ((d : ℝ) - 2 + mval) / 2 * z ^ 2) =
        rw_err - w0 * w1 - w1 ^ 2 / 2 := by
      rw [hw_eq]; dsimp only [w0, w1, rw_err]; ring
    rw [e]
    have b1 : |w0 * w1| ≤ (d : ℝ) * |z| ^ 3 := by
      rw [abs_mul]
      have hw0 : |w0| ≤ |z| := by
        dsimp only [w0]; rw [abs_mul, abs_neg, abs_of_nonneg (by linarith : 0 ≤ 1 - mval)]
        nlinarith only [hm0, hm1, abs_nonneg z]
      calc |w0| * |w1| ≤ |z| * ((d : ℝ) * z ^ 2) := mul_le_mul hw0 hw1_bd (abs_nonneg _) (abs_nonneg _)
        _ = (d : ℝ) * |z| ^ 3 := by rw [← sq_abs z]; ring
    have b2 : |w1 ^ 2 / 2| ≤ (d : ℝ) ^ 2 * |z| ^ 3 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
      have h1 : |w1| ^ 2 ≤ ((d : ℝ) * z ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hw1_bd 2
      have h2 : ((d : ℝ) * z ^ 2) ^ 2 = (d : ℝ) ^ 2 * |z| ^ 3 * |z| := by rw [← sq_abs z]; ring
      rw [h2] at h1
      have h3 : (d : ℝ) ^ 2 * |z| ^ 3 * |z| ≤ (d : ℝ) ^ 2 * |z| ^ 3 * (1 / 8) :=
        mul_le_mul_of_nonneg_left hz_18 (by positivity)
      linarith only [h1, h3, show (0 : ℝ) ≤ (d : ℝ) ^ 2 * |z| ^ 3 by positivity]
    have htr := (abs_sub (rw_err - w0 * w1) (w1 ^ 2 / 2)).trans (add_le_add (abs_sub rw_err (w0 * w1)) le_rfl)
    have hdd : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith only [hd2]
    nlinarith only [htr, hrw_bd, b1, b2, hdd, pow_nonneg (abs_nonneg z) 3]
  set A1 : ℝ := 1 - ((d : ℝ) + 1) * mval
  set A2 : ℝ := (-((d : ℝ) - 1) * mval ^ 2 + ((d : ℝ) - 3) * mval - ((d : ℝ) - 2)) / 2
  have hΦz : |Φm - (A1 * z + A2 * z ^ 2)| ≤ 10 * (d : ℝ) ^ 2 * |z| ^ 3 := by
    have e : Φm - (A1 * z + A2 * z ^ 2) =
        ((d : ℝ) * Real.log (1 - mval * z) - (-(d : ℝ) * mval * z - (d : ℝ) * mval ^ 2 / 2 * z ^ 2)) -
        (Real.log (1 + w) - w + w ^ 2 / 2) -
        ((w - w ^ 2 / 2) - (-(1 - mval) * z + (1 - mval) * ((d : ℝ) - 2 + mval) / 2 * z ^ 2)) := by
      dsimp only [Φm, w, A1, A2]; ring
    rw [e]
    have hw3 : 2 * |w| ^ 3 ≤ 16 * |z| ^ 3 := by
      have h3 := pow_le_pow_left₀ (abs_nonneg _) hw_bd 3
      have e3 : (2 * |z|) ^ 3 = 8 * |z| ^ 3 := by ring
      linarith only [h3, e3]
    have htr := (abs_sub
      (((d : ℝ) * Real.log (1 - mval * z) - (-(d : ℝ) * mval * z - (d : ℝ) * mval ^ 2 / 2 * z ^ 2)) -
        (Real.log (1 + w) - w + w ^ 2 / 2))
      ((w - w ^ 2 / 2) - (-(1 - mval) * z + (1 - mval) * ((d : ℝ) - 2 + mval) / 2 * z ^ 2))).trans
      (add_le_add (abs_sub
        ((d : ℝ) * Real.log (1 - mval * z) - (-(d : ℝ) * mval * z - (d : ℝ) * mval ^ 2 / 2 * z ^ 2))
        (Real.log (1 + w) - w + w ^ 2 / 2)) le_rfl)
    have hdd : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith only [hd2]
    have hd4 : (4 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith only [hd2]
    nlinarith only [htr, hlog1', hlog2, hw2_err, hw3, hdd, hd4, pow_nonneg (abs_nonneg z) 3]
  set rz := z - i4c1 d * mY - ((d : ℝ) - 3) / (d : ℝ) * mY ^ 2
  have hrz_bd : |rz| ≤ 40 / (6 * qd d) * |mY| ^ 3 := hgf_cub mY
  have hc1_sq : i4c1 d ^ 2 = 4 / (d : ℝ) := by
    unfold i4c1; rw [div_pow, Real.sq_sqrt hd0.le]; norm_num
  have hquad_id : A1 * (i4c1 d * mY + ((d : ℝ) - 3) / (d : ℝ) * mY ^ 2) + A2 * (i4c1 d * mY) ^ 2 =
      i4Lcoef d mval * mY - (i4c1 d ^ 2 / 2) * i4Q d mval * mY ^ 2 := by
    have hmul : A2 * (i4c1 d * mY) ^ 2 = A2 * (4 / (d : ℝ)) * mY ^ 2 := by
      rw [mul_pow, hc1_sq]; ring
    rw [hmul, hc1_sq]
    dsimp only [A1, A2, i4Lcoef, i4Q]
    field_simp [hd0.ne']; ring
  have hA1_bd : |A1| ≤ (d : ℝ) + 2 := by
    dsimp only [A1]; rw [abs_le]; constructor <;> nlinarith only [hm0, hm1, hd2]
  have hA2_bd : |A2| ≤ 2 * (d : ℝ) := by
    dsimp only [A2]; rw [abs_le]
    have hm2 : mval ^ 2 ≤ 1 := by nlinarith only [hm0, hm1]
    have hdm2 : ((d : ℝ) - 1) * mval ^ 2 ≤ (d : ℝ) - 1 :=
      mul_le_of_le_one_right (by linarith only [hd2]) hm2
    have hdm20 : 0 ≤ ((d : ℝ) - 1) * mval ^ 2 :=
      mul_nonneg (by linarith only [hd2]) (sq_nonneg mval)
    have hdm1 : -1 ≤ ((d : ℝ) - 3) * mval ∧ ((d : ℝ) - 3) * mval ≤ (d : ℝ) :=
      ⟨by nlinarith only [hm0, hm1, hd2], by nlinarith only [hm0, hm1, hd2]⟩
    constructor <;> linarith only [hdm2, hdm20, hdm1.1, hdm1.2, hd2]
  have hc1_le : i4c1 d ≤ 2 := by
    unfold i4c1
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    rw [div_le_iff₀ (by positivity)]; linarith
  have hc1_nn : 0 ≤ i4c1 d := by unfold i4c1; positivity
  have hmY_le1 : |mY| ≤ 1 / 16 := hmY.trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hq1, hd2])
  have hz_lin : |z| ≤ 2 / qd d * |mY| := hgf_lin mY
  have hqle12 : 1 / qd d ≤ 1 / qd d ^ 2 := by rw [div_le_div_iff₀ hq (by positivity)]; nlinarith only [hq, hq1]
  have hsub_err : |(A1 * z + A2 * z ^ 2) -
      (i4Lcoef d mval * mY - (i4c1 d ^ 2 / 2) * i4Q d mval * mY ^ 2)| ≤
      120 * (d : ℝ) ^ 2 / qd d ^ 2 * |mY| ^ 3 := by
    rw [← hquad_id]
    set z0 := i4c1 d * mY
    set z1 := ((d : ℝ) - 3) / (d : ℝ) * mY ^ 2 + rz
    have hz_eq : z = z0 + z1 := by dsimp only [z0, z1, rz]; ring
    have he : A1 * z + A2 * z ^ 2 - (A1 * (z0 + ((d : ℝ) - 3) / (d : ℝ) * mY ^ 2) + A2 * z0 ^ 2) =
        A1 * rz + A2 * (2 * z0 * z1 + z1 ^ 2) := by rw [hz_eq]; dsimp only [z1]; ring
    rw [he]
    have hz0_bd : |z0| ≤ 2 * |mY| := by
      dsimp only [z0]; rw [abs_mul, abs_of_nonneg hc1_nn]; exact mul_le_mul_of_nonneg_right hc1_le (abs_nonneg _)
    have hz1_bd : |z1| ≤ 3 / qd d * mY ^ 2 := by
      dsimp only [z1]
      have a1 : |((d : ℝ) - 3) / (d : ℝ) * mY ^ 2| ≤ 1 * mY ^ 2 := by
        rw [abs_mul, abs_div, abs_of_pos hd0, abs_of_nonneg (sq_nonneg mY)]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [div_le_one hd0, abs_le]; constructor <;> linarith only [hd2]
      have a2 : |rz| ≤ 1 / qd d * mY ^ 2 := by
        have e : 40 / (6 * qd d) * |mY| ^ 3 = (40 / 6 * |mY|) * (1 / qd d * mY ^ 2) := by rw [← sq_abs mY]; ring
        have hm1' : 40 / 6 * |mY| ≤ 1 := by linarith only [hmY_le1]
        calc |rz| ≤ (40 / 6 * |mY|) * (1 / qd d * mY ^ 2) := by rwa [← e]
          _ ≤ 1 * (1 / qd d * mY ^ 2) := mul_le_mul_of_nonneg_right hm1' (by positivity)
          _ = 1 / qd d * mY ^ 2 := one_mul _
      have hqle1 : 1 ≤ 1 / qd d := by rw [le_div_iff₀ hq]; linarith only [hq1]
      have htr := (abs_add_le _ _).trans (add_le_add a1 a2)
      have e3 : 3 / qd d * mY ^ 2 = 3 * (1 / qd d * mY ^ 2) := by ring
      nlinarith only [htr, hqle1, sq_nonneg mY, e3]
    have p1 : |A1 * rz| ≤ 20 * (d : ℝ) / qd d * |mY| ^ 3 := by
      rw [abs_mul]
      calc |A1| * |rz| ≤ ((d : ℝ) + 2) * (40 / (6 * qd d) * |mY| ^ 3) :=
            mul_le_mul hA1_bd hrz_bd (abs_nonneg _) (by positivity)
        _ ≤ (2 * (d : ℝ)) * (10 / qd d * |mY| ^ 3) := by
            have h1 : (d : ℝ) + 2 ≤ 2 * (d : ℝ) := by linarith only [hd2]
            have h2 : 40 / (6 * qd d) ≤ 10 / qd d := by
              rw [div_le_div_iff₀ (by positivity) hq]; linarith only [hq]
            exact mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity) (by positivity)
        _ = 20 * (d : ℝ) / qd d * |mY| ^ 3 := by ring
    have p2 : |A2 * (2 * z0 * z1 + z1 ^ 2)| ≤ 40 * (d : ℝ) / qd d ^ 2 * |mY| ^ 3 := by
      rw [abs_mul]
      have q1 : |2 * z0 * z1| ≤ 12 / qd d * |mY| ^ 3 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        calc 2 * |z0| * |z1| ≤ 2 * (2 * |mY|) * (3 / qd d * mY ^ 2) := by gcongr
          _ = 12 / qd d * |mY| ^ 3 := by rw [← sq_abs mY]; ring
      have q2 : |z1 ^ 2| ≤ 1 / qd d ^ 2 * |mY| ^ 3 := by
        rw [abs_pow]
        have h1 := pow_le_pow_left₀ (abs_nonneg _) hz1_bd 2
        have h2 : (3 / qd d * mY ^ 2) ^ 2 = (9 * |mY|) * (1 / qd d ^ 2 * |mY| ^ 3) := by rw [← sq_abs mY]; ring
        rw [h2] at h1
        have hm1' : 9 * |mY| ≤ 1 := by linarith only [hmY_le1]
        calc |z1| ^ 2 ≤ (9 * |mY|) * (1 / qd d ^ 2 * |mY| ^ 3) := h1
          _ ≤ 1 * (1 / qd d ^ 2 * |mY| ^ 3) := mul_le_mul_of_nonneg_right hm1' (by positivity)
          _ = 1 / qd d ^ 2 * |mY| ^ 3 := one_mul _
      have qsum : |2 * z0 * z1 + z1 ^ 2| ≤ 13 / qd d ^ 2 * |mY| ^ 3 := by
        have htr := (abs_add_le _ _).trans (add_le_add q1 q2)
        have hq12 : 12 / qd d * |mY| ^ 3 ≤ 12 / qd d ^ 2 * |mY| ^ 3 := by
          have e1 : 12 / qd d * |mY| ^ 3 = 12 * |mY| ^ 3 * (1 / qd d) := by ring
          have e2 : 12 / qd d ^ 2 * |mY| ^ 3 = 12 * |mY| ^ 3 * (1 / qd d ^ 2) := by ring
          rw [e1, e2]; exact mul_le_mul_of_nonneg_left hqle12 (by positivity)
        have e13 : 12 / qd d ^ 2 * |mY| ^ 3 + 1 / qd d ^ 2 * |mY| ^ 3 = 13 / qd d ^ 2 * |mY| ^ 3 := by ring
        linarith only [htr, hq12, e13]
      calc |A2| * |2 * z0 * z1 + z1 ^ 2| ≤ (2 * (d : ℝ)) * (13 / qd d ^ 2 * |mY| ^ 3) :=
            mul_le_mul hA2_bd qsum (abs_nonneg _) (by positivity)
        _ = 26 * (d : ℝ) / qd d ^ 2 * |mY| ^ 3 := by ring
        _ ≤ 40 * (d : ℝ) / qd d ^ 2 * |mY| ^ 3 := by
            have hnn : 0 ≤ (d : ℝ) / qd d ^ 2 * |mY| ^ 3 := by positivity
            have e1 : 26 * (d : ℝ) / qd d ^ 2 * |mY| ^ 3 = 26 * ((d : ℝ) / qd d ^ 2 * |mY| ^ 3) := by ring
            have e2 : 40 * (d : ℝ) / qd d ^ 2 * |mY| ^ 3 = 40 * ((d : ℝ) / qd d ^ 2 * |mY| ^ 3) := by ring
            linarith only [hnn, e1, e2]
    have hp1' : 20 * (d : ℝ) / qd d * |mY| ^ 3 ≤ 20 * (d : ℝ) / qd d ^ 2 * |mY| ^ 3 := by
      have e1 : 20 * (d : ℝ) / qd d * |mY| ^ 3 = 20 * (d : ℝ) * |mY| ^ 3 * (1 / qd d) := by ring
      have e2 : 20 * (d : ℝ) / qd d ^ 2 * |mY| ^ 3 = 20 * (d : ℝ) * |mY| ^ 3 * (1 / qd d ^ 2) := by ring
      rw [e1, e2]; exact mul_le_mul_of_nonneg_left hqle12 (by positivity)
    have htr := (abs_add_le (A1 * rz) (A2 * (2 * z0 * z1 + z1 ^ 2))).trans (add_le_add p1 p2)
    have e60 : 20 * (d : ℝ) / qd d ^ 2 * |mY| ^ 3 + 40 * (d : ℝ) / qd d ^ 2 * |mY| ^ 3 =
        60 * (d : ℝ) / qd d ^ 2 * |mY| ^ 3 := by ring
    have h60 : 60 * (d : ℝ) / qd d ^ 2 * |mY| ^ 3 ≤ 120 * (d : ℝ) ^ 2 / qd d ^ 2 * |mY| ^ 3 := by
      have e1 : 60 * (d : ℝ) / qd d ^ 2 * |mY| ^ 3 = (60 * (d : ℝ)) * (|mY| ^ 3 / qd d ^ 2) := by ring
      have e2 : 120 * (d : ℝ) ^ 2 / qd d ^ 2 * |mY| ^ 3 = (120 * (d : ℝ) ^ 2) * (|mY| ^ 3 / qd d ^ 2) := by ring
      rw [e1, e2]; exact mul_le_mul_of_nonneg_right (by nlinarith only [hd2]) (by positivity)
    linarith only [htr, hp1', e60, h60]
  have hΦz_m : 10 * (d : ℝ) ^ 2 * |z| ^ 3 ≤ 80 * (d : ℝ) ^ 2 / qd d ^ 3 * |mY| ^ 3 := by
    have h3 := pow_le_pow_left₀ (abs_nonneg _) hz_lin 3
    have e : (2 / qd d * |mY|) ^ 3 = 8 / qd d ^ 3 * |mY| ^ 3 := by ring
    rw [e] at h3
    calc 10 * (d : ℝ) ^ 2 * |z| ^ 3 ≤ 10 * (d : ℝ) ^ 2 * (8 / qd d ^ 3 * |mY| ^ 3) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 80 * (d : ℝ) ^ 2 / qd d ^ 3 * |mY| ^ 3 := by ring
  have hqle23 : 1 / qd d ^ 2 ≤ 1 / qd d ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hq, hq1, sq_nonneg (qd d)]
  have h120 : 120 * (d : ℝ) ^ 2 / qd d ^ 2 * |mY| ^ 3 ≤ 120 * (d : ℝ) ^ 2 / qd d ^ 3 * |mY| ^ 3 := by
    have e1 : 120 * (d : ℝ) ^ 2 / qd d ^ 2 * |mY| ^ 3 = 120 * (d : ℝ) ^ 2 * |mY| ^ 3 * (1 / qd d ^ 2) := by ring
    have e2 : 120 * (d : ℝ) ^ 2 / qd d ^ 3 * |mY| ^ 3 = 120 * (d : ℝ) ^ 2 * |mY| ^ 3 * (1 / qd d ^ 3) := by ring
    rw [e1, e2]; exact mul_le_mul_of_nonneg_left hqle23 (by positivity)
  have e200 : 80 * (d : ℝ) ^ 2 / qd d ^ 3 * |mY| ^ 3 + 120 * (d : ℝ) ^ 2 / qd d ^ 3 * |mY| ^ 3 =
      200 * (d : ℝ) ^ 2 / qd d ^ 3 * |mY| ^ 3 := by ring
  have h200 : 200 * (d : ℝ) ^ 2 / qd d ^ 3 * |mY| ^ 3 ≤ 400 * (d : ℝ) ^ 3 / qd d ^ 3 * |mY| ^ 3 := by
    have e1 : 200 * (d : ℝ) ^ 2 / qd d ^ 3 * |mY| ^ 3 = (200 * (d : ℝ) ^ 2) * (|mY| ^ 3 / qd d ^ 3) := by ring
    have e2 : 400 * (d : ℝ) ^ 3 / qd d ^ 3 * |mY| ^ 3 = (400 * (d : ℝ) ^ 3) * (|mY| ^ 3 / qd d ^ 3) := by ring
    rw [e1, e2]; exact mul_le_mul_of_nonneg_right (by nlinarith only [hd2]) (by positivity)
  have t2 := abs_sub_le Φm (A1 * z + A2 * z ^ 2)
    (i4Lcoef d mval * mY - (i4c1 d ^ 2 / 2) * i4Q d mval * mY ^ 2)
  linarith only [t2, hΦz, hΦz_m, hsub_err, h120, e200, h200]

/-- **§5.2: Log-expansion of `i4Rmean d m Y` around `0`.** -/
private lemma i4Rmean_log_expand (hd : 2 ≤ d) :
    ∃ C_mean : ℝ, 0 ≤ C_mean ∧
      ∀ (mval : ℝ), 0 ≤ mval → mval ≤ 1 → ∀ (Y : Fin d → ℝ),
        (∀ i, |Y i| ≤ qd d / (8 * (d : ℝ))) →
        let mY := (d : ℝ)⁻¹ * ∑ i : Fin d, Y i
        let VY := (d : ℝ)⁻¹ * ∑ i : Fin d, (Y i - mY) ^ 2
        0 < i4Rmean d mval Y ∧
        |Real.log (i4Rmean d mval Y) - (i4Lcoef d mval * mY - (i4c1 d ^ 2 / 2) * i4Q d mval * mY ^ 2)| ≤
          C_mean * (VY + |mY| ^ 3) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hq := qd_pos hd
  have hq1 := qd_lt_one hd
  obtain ⟨hdgf, hdgf', hbd1, hbd2, hgf_lin, _, _⟩ := i4gf_bounds hd
  set δ := qd d / (8 * (d : ℝ)) with hδdef
  have hδ0 : 0 < δ := by positivity
  have hgf_small : ∀ y, |y| ≤ δ → |i4gf d y| ≤ 1 / (4 * (d : ℝ)) := fun y hy => by
    calc |i4gf d y| ≤ 2 / qd d * |y| := hgf_lin y
      _ ≤ 2 / qd d * (qd d / (8 * (d : ℝ))) := mul_le_mul_of_nonneg_left hy (by positivity)
      _ = 1 / (4 * (d : ℝ)) := by field_simp [hq.ne', hd0.ne']; ring
  have h1mg_pos : ∀ (a : ℝ), 0 ≤ a → a ≤ 1 → ∀ y, |y| ≤ δ → 3 / 4 ≤ 1 - a * i4gf d y := fun a ha0 ha1 y hy => by
    have h1 : |i4gf d y| ≤ 1 / 4 := (hgf_small y hy).trans (by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
    have h2 : |a * i4gf d y| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_nonneg ha0]; nlinarith [abs_nonneg (i4gf d y)]
    linarith [(abs_le.1 h2).2]
  have h1mg1_pos : ∀ y, |y| ≤ δ → 0 < 1 - i4gf d y := fun y hy => by
    have h := h1mg_pos 1 zero_le_one le_rfl y hy
    rw [one_mul] at h; linarith
  set Mlog : ℝ := 32 / qd d ^ 2 with hMlogdef
  have hMlog0 : 0 ≤ Mlog := by positivity
  have hlog_eq_in : ∀ (a : ℝ), 0 ≤ a → a ≤ 1 → ∀ (Y : Fin d → ℝ), (∀ i, |Y i| ≤ δ) →
      let mY := (d : ℝ)⁻¹ * ∑ i : Fin d, Y i
      let VY := (d : ℝ)⁻¹ * ∑ i : Fin d, (Y i - mY) ^ 2
      |∑ i : Fin d, Real.log (1 - a * i4gf d (Y i)) - (d : ℝ) * Real.log (1 - a * i4gf d mY)| ≤
        (d : ℝ) * Mlog / 2 * VY := by
    intro a ha0 ha1 Y hY
    let gf' : ℝ → ℝ := fun y => 2 * Real.tanh (am_y0 d + y) * (1 / Real.cosh (am_y0 d + y) ^ 2) / qd d
    let gf'' : ℝ → ℝ := fun y =>
      2 * (1 / Real.cosh (am_y0 d + y) ^ 2) * (1 - 3 * Real.tanh (am_y0 d + y) ^ 2) / qd d
    let h : ℝ → ℝ := fun y => Real.log (1 - a * i4gf d y)
    let h' : ℝ → ℝ := fun y => -(a * gf' y) / (1 - a * i4gf d y)
    let h'' : ℝ → ℝ := fun y =>
      (-(a * gf'' y) * (1 - a * i4gf d y) - (a * gf' y) ^ 2) / (1 - a * i4gf d y) ^ 2
    have hdh : ∀ y, |y| ≤ δ → HasDerivAt h (h' y) y := fun y hy => by
      have hp : 0 < 1 - a * i4gf d y := lt_of_lt_of_le (by norm_num) (h1mg_pos a ha0 ha1 y hy)
      have h1 : HasDerivAt (fun t => 1 - a * i4gf d t) (-(a * gf' y)) y := by
        simpa [gf'] using ((hdgf y).const_mul a).const_sub 1
      exact h1.log hp.ne'
    have hdh' : ∀ y, |y| ≤ δ → HasDerivAt h' (h'' y) y := fun y hy => by
      have hp : 0 < 1 - a * i4gf d y := lt_of_lt_of_le (by norm_num) (h1mg_pos a ha0 ha1 y hy)
      have hnum : HasDerivAt (fun t => -(a * gf' t)) (-(a * gf'' y)) y :=
        ((hdgf' y).const_mul a).neg
      have hden : HasDerivAt (fun t => 1 - a * i4gf d t) (-(a * gf' y)) y := by
        simpa [gf'] using ((hdgf y).const_mul a).const_sub 1
      refine (hnum.div hden hp.ne').congr_deriv ?_; dsimp only [h'']; ring
    have hbdh'' : ∀ y, |y| ≤ δ → |h'' y| ≤ Mlog := fun y hy => by
      have hp := h1mg_pos a ha0 ha1 y hy
      have h1_le : 1 - a * i4gf d y ≤ 5 / 4 := by
        have h1 : |i4gf d y| ≤ 1 / 4 := (hgf_small y hy).trans (by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
        have h2 : |a * i4gf d y| ≤ 1 / 4 := by
          rw [abs_mul, abs_of_nonneg ha0]; nlinarith [abs_nonneg (i4gf d y)]
        linarith [(abs_le.1 h2).1]
      dsimp only [h'']
      rw [abs_div, abs_of_pos (by positivity : 0 < (1 - a * i4gf d y) ^ 2)]
      have hn1 : |-(a * gf'' y) * (1 - a * i4gf d y)| ≤ (8 / qd d) * (5 / 4) := by
        rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg ha0,
          abs_of_pos (by linarith : 0 < 1 - a * i4gf d y)]
        have : a * |gf'' y| ≤ 1 * (8 / qd d) := mul_le_mul ha1 (hbd2 y) (abs_nonneg _) zero_le_one
        rw [one_mul] at this
        exact mul_le_mul this h1_le (by linarith) (by positivity)
      have hn2 : |(a * gf' y) ^ 2| ≤ (2 / qd d) ^ 2 := by
        rw [abs_pow, abs_mul, abs_of_nonneg ha0]
        have : a * |gf' y| ≤ 1 * (2 / qd d) := mul_le_mul ha1 (hbd1 y) (abs_nonneg _) zero_le_one
        rw [one_mul] at this
        exact pow_le_pow_left₀ (by positivity) this 2
      have hnum_le : |-(a * gf'' y) * (1 - a * i4gf d y) - (a * gf' y) ^ 2| ≤ 14 / qd d ^ 2 := by
        have hqle : 1 / qd d ≤ 1 / qd d ^ 2 := by
          rw [div_le_div_iff₀ hq (by positivity)]; nlinarith
        have := (abs_sub _ _).trans (add_le_add hn1 hn2)
        have e1 : 8 / qd d * (5 / 4) = 10 * (1 / qd d) := by ring
        have e2 : (2 / qd d) ^ 2 = 4 / qd d ^ 2 := by ring
        have e3 : 10 * (1 / qd d ^ 2) + 4 / qd d ^ 2 = 14 / qd d ^ 2 := by ring
        nlinarith
      have hden_ge : 9 / 16 ≤ (1 - a * i4gf d y) ^ 2 := by nlinarith
      calc |-(a * gf'' y) * (1 - a * i4gf d y) - (a * gf' y) ^ 2| / (1 - a * i4gf d y) ^ 2
          ≤ (14 / qd d ^ 2) / (9 / 16) := div_le_div₀ (by positivity) hnum_le (by norm_num) hden_ge
        _ = (14 * 16 / 9) / qd d ^ 2 := by ring
        _ ≤ 32 / qd d ^ 2 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    exact sum_sub_mean_taylor2 hd hMlog0 hdh hdh' hbdh'' Y hY
  have hpsi_lip : ∀ (mval : ℝ), 0 ≤ mval → mval ≤ 1 → ∀ u v : ℝ,
      |Real.log (1 + ((1 - mval) / (d : ℝ)) * (Real.exp u - 1)) -
        Real.log (1 + ((1 - mval) / (d : ℝ)) * (Real.exp v - 1))| ≤ |u - v| := by
    intro mval hm0 hm1 u v
    let c := (1 - mval) / (d : ℝ)
    have hc0 : 0 ≤ c := div_nonneg (by linarith) hd0.le
    have hc1 : c < 1 := by dsimp only [c]; rw [div_lt_one hd0]; linarith
    let ψ : ℝ → ℝ := fun t => Real.log (1 + c * (Real.exp t - 1))
    let ψ' : ℝ → ℝ := fun t => c * Real.exp t / (1 + c * (Real.exp t - 1))
    have hpos : ∀ t, 0 < 1 + c * (Real.exp t - 1) := fun t => by
      have : 1 + c * (Real.exp t - 1) = (1 - c) + c * Real.exp t := by ring
      rw [this]; have := Real.exp_pos t; nlinarith
    have hdψ : ∀ t, HasDerivAt ψ (ψ' t) t := fun t => by
      have h1 : HasDerivAt (fun s => 1 + c * (Real.exp s - 1)) (c * Real.exp t) t := by
        simpa using ((Real.hasDerivAt_exp t).sub_const 1).const_mul c |>.const_add 1
      exact h1.log (hpos t).ne'
    have hbdψ : ∀ t, |ψ' t| ≤ 1 := fun t => by
      dsimp only [ψ']
      have hn : 0 ≤ c * Real.exp t := mul_nonneg hc0 (Real.exp_pos t).le
      rw [abs_of_nonneg (div_nonneg hn (hpos t).le), div_le_one (hpos t)]
      linarith
    rcases lt_trichotomy u v with huv | rfl | hvu
    · have hcont : ContinuousOn ψ (Set.Icc u v) := fun s _ => (hdψ s).continuousAt.continuousWithinAt
      obtain ⟨ξ, _, hsl⟩ := exists_hasDerivAt_eq_slope ψ ψ' huv hcont (fun s _ => hdψ s)
      have heq : ψ v - ψ u = ψ' ξ * (v - u) := by rw [hsl]; field_simp [(sub_pos.2 huv).ne']
      rw [abs_sub_comm, abs_sub_comm u v, heq, abs_mul]
      calc |ψ' ξ| * |v - u| ≤ 1 * |v - u| := mul_le_mul_of_nonneg_right (hbdψ ξ) (abs_nonneg _)
        _ = |v - u| := one_mul _
    · simp
    · have hcont : ContinuousOn ψ (Set.Icc v u) := fun s _ => (hdψ s).continuousAt.continuousWithinAt
      obtain ⟨ξ, _, hsl⟩ := exists_hasDerivAt_eq_slope ψ ψ' hvu hcont (fun s _ => hdψ s)
      have heq : ψ u - ψ v = ψ' ξ * (u - v) := by rw [hsl]; field_simp [(sub_pos.2 hvu).ne']
      rw [heq, abs_mul]
      calc |ψ' ξ| * |u - v| ≤ 1 * |u - v| := mul_le_mul_of_nonneg_right (hbdψ ξ) (abs_nonneg _)
        _ = |u - v| := one_mul _
  set C_mean : ℝ := (d : ℝ) * Mlog + 400 * (d : ℝ) ^ 3 / qd d ^ 3 with hCmdef
  refine ⟨C_mean, by positivity, fun mval hm0 hm1 Y hY => ?_⟩
  intro mY VY
  have hmY : |mY| ≤ δ := by
    dsimp only [mY]
    rw [abs_mul, abs_of_pos (inv_pos.2 hd0)]
    calc (d : ℝ)⁻¹ * |∑ i : Fin d, Y i|
        ≤ (d : ℝ)⁻¹ * ∑ i : Fin d, |Y i| := mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (inv_pos.2 hd0).le
      _ ≤ (d : ℝ)⁻¹ * ∑ _i : Fin d, δ := mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hY i) (inv_pos.2 hd0).le
      _ = δ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hd0.ne']
  have hnum_pos : 0 < ∏ i : Fin d, (1 - mval * i4gf d (Y i)) :=
    prod_pos fun i _ => lt_of_lt_of_le (by norm_num) (h1mg_pos mval hm0 hm1 (Y i) (hY i))
  have hP1_pos : 0 < ∏ i : Fin d, (1 - i4gf d (Y i)) :=
    prod_pos fun i _ => h1mg1_pos (Y i) (hY i)
  have hden_pos : 0 < 1 + ((1 - mval) / (d : ℝ)) * ((∏ i : Fin d, (1 - i4gf d (Y i))) - 1) := by
    have : 1 + ((1 - mval) / (d : ℝ)) * ((∏ i : Fin d, (1 - i4gf d (Y i))) - 1) =
        (1 - (1 - mval) / (d : ℝ)) + ((1 - mval) / (d : ℝ)) * ∏ i : Fin d, (1 - i4gf d (Y i)) := by ring
    rw [this]
    have h1 : (1 - mval) / (d : ℝ) < 1 := by rw [div_lt_one hd0]; linarith
    have h2 : 0 ≤ (1 - mval) / (d : ℝ) := div_nonneg (by linarith) hd0.le
    nlinarith
  refine ⟨div_pos hnum_pos hden_pos, ?_⟩
  have hP1_eq : ∏ i : Fin d, (1 - i4gf d (Y i)) = Real.exp (∑ i : Fin d, Real.log (1 - i4gf d (Y i))) := by
    rw [Real.exp_sum]
    exact prod_congr rfl fun i _ => (Real.exp_log (h1mg1_pos (Y i) (hY i))).symm
  have hP1m_eq : (1 - i4gf d mY) ^ d = Real.exp ((d : ℝ) * Real.log (1 - i4gf d mY)) := by
    rw [Real.exp_nat_mul, Real.exp_log (h1mg1_pos mY hmY)]
  have hlogR_Y : Real.log (i4Rmean d mval Y) =
      (∑ i : Fin d, Real.log (1 - mval * i4gf d (Y i))) -
        Real.log (1 + ((1 - mval) / (d : ℝ)) * (Real.exp (∑ i : Fin d, Real.log (1 - i4gf d (Y i))) - 1)) := by
    unfold i4Rmean
    rw [Real.log_div hnum_pos.ne' hden_pos.ne',
      Real.log_prod (fun i _ => (lt_of_lt_of_le (by norm_num) (h1mg_pos mval hm0 hm1 (Y i) (hY i))).ne'),
      hP1_eq]
  set Φm : ℝ := (d : ℝ) * Real.log (1 - mval * i4gf d mY) -
      Real.log (1 + ((1 - mval) / (d : ℝ)) * ((1 - i4gf d mY) ^ d - 1))
  have hredV : |Real.log (i4Rmean d mval Y) - Φm| ≤ (d : ℝ) * Mlog * VY := by
    rw [hlogR_Y]; dsimp only [Φm]; rw [hP1m_eq]
    have e : (∑ i : Fin d, Real.log (1 - mval * i4gf d (Y i))) -
        Real.log (1 + ((1 - mval) / (d : ℝ)) * (Real.exp (∑ i : Fin d, Real.log (1 - i4gf d (Y i))) - 1)) -
        ((d : ℝ) * Real.log (1 - mval * i4gf d mY) -
        Real.log (1 + ((1 - mval) / (d : ℝ)) * (Real.exp ((d : ℝ) * Real.log (1 - i4gf d mY)) - 1))) =
        ((∑ i : Fin d, Real.log (1 - mval * i4gf d (Y i))) - (d : ℝ) * Real.log (1 - mval * i4gf d mY)) -
        (Real.log (1 + ((1 - mval) / (d : ℝ)) * (Real.exp (∑ i : Fin d, Real.log (1 - i4gf d (Y i))) - 1)) -
        Real.log (1 + ((1 - mval) / (d : ℝ)) * (Real.exp ((d : ℝ) * Real.log (1 - i4gf d mY)) - 1))) := by ring
    rw [e]
    have h1 := hlog_eq_in mval hm0 hm1 Y hY
    have h2 : |Real.log (1 + ((1 - mval) / (d : ℝ)) * (Real.exp (∑ i : Fin d, Real.log (1 - i4gf d (Y i))) - 1)) -
        Real.log (1 + ((1 - mval) / (d : ℝ)) * (Real.exp ((d : ℝ) * Real.log (1 - i4gf d mY)) - 1))| ≤
        (d : ℝ) * Mlog / 2 * VY :=
      (hpsi_lip mval hm0 hm1 _ _).trans (by
        simpa only [one_mul] using hlog_eq_in 1 zero_le_one le_rfl Y hY)
    have htr := (abs_sub _ _).trans (add_le_add h1 h2)
    linarith only [htr]
  have hdiag := i4Rmean_log_diag_expand hd hm0 hm1 hmY
  have hV_nn : 0 ≤ VY := mul_nonneg (inv_pos.2 hd0).le (sum_nonneg fun _ _ => sq_nonneg _)
  have h1 : (d : ℝ) * Mlog * VY ≤ C_mean * VY :=
    mul_le_mul_of_nonneg_right (by dsimp only [C_mean]; linarith [show (0 : ℝ) ≤ 400 * (d : ℝ) ^ 3 / qd d ^ 3 by positivity]) hV_nn
  have h2 : 400 * (d : ℝ) ^ 3 / qd d ^ 3 * |mY| ^ 3 ≤ C_mean * |mY| ^ 3 :=
    mul_le_mul_of_nonneg_right (by dsimp only [C_mean]; linarith [show (0 : ℝ) ≤ (d : ℝ) * Mlog by positivity]) (by positivity)
  have t1 := abs_sub_le (Real.log (i4Rmean d mval Y)) Φm
    (i4Lcoef d mval * mY - (i4c1 d ^ 2 / 2) * i4Q d mval * mY ^ 2)
  linarith only [t1, hredV, hdiag, h1, h2]

/-- Expansion of `i4Alpha d mval y = i4gf d y / (1 - mval * i4gf d y)`. -/
private lemma i4Alpha_expand (hd : 2 ≤ d) {mval y : ℝ} (hm0 : 0 ≤ mval) (hm1 : mval ≤ 1)
    (hy : |y| ≤ qd d / (8 * (d : ℝ))) :
    |i4Alpha d mval y| ≤ 4 / qd d * |y| ∧
    |i4Alpha d mval y - i4c1 d * y| ≤ 10 / qd d ^ 2 * y ^ 2 := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hq := qd_pos hd
  have hq1 := qd_lt_one hd
  obtain ⟨_, _, _, _, hgf_lin, hgf_quad, _⟩ := i4gf_bounds hd
  have hgf_small : |i4gf d y| ≤ 1 / 4 := by
    calc |i4gf d y| ≤ 2 / qd d * |y| := hgf_lin y
      _ ≤ 2 / qd d * (qd d / (8 * (d : ℝ))) := mul_le_mul_of_nonneg_left hy (by positivity)
      _ = 1 / (4 * (d : ℝ)) := by field_simp [hq.ne', hd0.ne']; ring
      _ ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hden : 3 / 4 ≤ 1 - mval * i4gf d y := by
    have : |mval * i4gf d y| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_nonneg hm0]; nlinarith [abs_nonneg (i4gf d y)]
    linarith [(abs_le.1 this).2]
  constructor
  · unfold i4Alpha
    rw [abs_div, abs_of_pos (by linarith : 0 < 1 - mval * i4gf d y)]
    calc |i4gf d y| / (1 - mval * i4gf d y) ≤ (2 / qd d * |y|) / (3 / 4) :=
          div_le_div₀ (by positivity) (hgf_lin y) (by norm_num) hden
      _ = 8 / 3 / qd d * |y| := by ring
      _ ≤ 4 / qd d * |y| := by
          have : (0 : ℝ) ≤ |y| / qd d := by positivity
          have e1 : 8 / 3 / qd d * |y| = 8 / 3 * (|y| / qd d) := by ring
          have e2 : 4 / qd d * |y| = 4 * (|y| / qd d) := by ring
          rw [e1, e2]; linarith
  · have hne : 1 - mval * i4gf d y ≠ 0 := by linarith
    have e : i4Alpha d mval y - i4c1 d * y =
        (i4gf d y - i4c1 d * y) + mval * i4gf d y ^ 2 / (1 - mval * i4gf d y) := by
      unfold i4Alpha
      have h1 : i4gf d y / (1 - mval * i4gf d y) - i4gf d y =
          mval * i4gf d y ^ 2 / (1 - mval * i4gf d y) := by
        rw [div_sub' hne]; ring
      linarith only [h1]
    rw [e]
    have h2 : |mval * i4gf d y ^ 2 / (1 - mval * i4gf d y)| ≤ 6 / qd d ^ 2 * y ^ 2 := by
      rw [abs_div, abs_of_pos (by linarith : 0 < 1 - mval * i4gf d y), abs_mul,
        abs_of_nonneg hm0, abs_pow]
      have hsq : |i4gf d y| ^ 2 ≤ (2 / qd d * |y|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hgf_lin y) 2
      have hnum : mval * |i4gf d y| ^ 2 ≤ 4 / qd d ^ 2 * y ^ 2 := by
        have h1 : mval * |i4gf d y| ^ 2 ≤ 1 * (2 / qd d * |y|) ^ 2 :=
          mul_le_mul hm1 hsq (by positivity) zero_le_one
        have e2 : 1 * (2 / qd d * |y|) ^ 2 = 4 / qd d ^ 2 * y ^ 2 := by rw [mul_pow, sq_abs]; ring
        linarith
      calc mval * |i4gf d y| ^ 2 / (1 - mval * i4gf d y) ≤ (4 / qd d ^ 2 * y ^ 2) / (3 / 4) :=
            div_le_div₀ (by positivity) hnum (by norm_num) hden
        _ = 16 / 3 / qd d ^ 2 * y ^ 2 := by ring
        _ ≤ 6 / qd d ^ 2 * y ^ 2 := by
            have : (0 : ℝ) ≤ y ^ 2 / qd d ^ 2 := by positivity
            have e1 : 16 / 3 / qd d ^ 2 * y ^ 2 = 16 / 3 * (y ^ 2 / qd d ^ 2) := by ring
            have e2 : 6 / qd d ^ 2 * y ^ 2 = 6 * (y ^ 2 / qd d ^ 2) := by ring
            rw [e1, e2]; linarith
    have hqle : 4 / qd d * y ^ 2 ≤ 4 / qd d ^ 2 * y ^ 2 := by
      have : 1 / qd d ≤ 1 / qd d ^ 2 := by rw [div_le_div_iff₀ hq (by positivity)]; nlinarith
      have e1 : 4 / qd d * y ^ 2 = 4 * y ^ 2 * (1 / qd d) := by ring
      have e2 : 4 / qd d ^ 2 * y ^ 2 = 4 * y ^ 2 * (1 / qd d ^ 2) := by ring
      rw [e1, e2]; exact mul_le_mul_of_nonneg_left this (by positivity)
    have hq1' := hgf_quad y
    have hsum : 4 / qd d ^ 2 * y ^ 2 + 6 / qd d ^ 2 * y ^ 2 = 10 / qd d ^ 2 * y ^ 2 := by ring
    exact (abs_add_le _ _).trans (by linarith only [hq1', hqle, h2, hsum])

/-- **§5.3a: Degree-3 product expansion via `tf_log2` + `tf_exp3`.** -/
private lemma prod_cube_expand (u : Fin d → ℝ) (hu : ∑ i : Fin d, |u i| ≤ 1 / 8) :
    |(∏ i : Fin d, (1 + u i) ^ 3) -
      (1 + 3 * ∑ i : Fin d, u i + 9 / 2 * (∑ i : Fin d, u i) ^ 2 - 3 / 2 * ∑ i : Fin d, u i ^ 2)| ≤
      95 * (∑ i : Fin d, |u i|) ^ 3 := by
  set A := ∑ i : Fin d, |u i|
  have hA0 : 0 ≤ A := sum_nonneg fun _ _ => abs_nonneg _
  have hui : ∀ i : Fin d, |u i| ≤ 1 / 8 := fun i =>
    (single_le_sum (f := fun j => |u j|) (fun j _ => abs_nonneg _) (mem_univ i)).trans hu
  have hpos : ∀ i : Fin d, 0 < 1 + u i := fun i => by linarith [(abs_le.1 (hui i)).1]
  have hprod_exp : ∏ i : Fin d, (1 + u i) ^ 3 = Real.exp (3 * ∑ i : Fin d, Real.log (1 + u i)) := by
    rw [Finset.mul_sum, Real.exp_sum]
    refine prod_congr rfl fun i _ => ?_
    rw [show (3 : ℝ) * Real.log (1 + u i) = ((3 : ℕ) : ℝ) * Real.log (1 + u i) by norm_num,
      Real.exp_nat_mul, Real.exp_log (hpos i)]
  set S := ∑ i : Fin d, u i
  set Q := ∑ i : Fin d, u i ^ 2
  set R1 := 3 * ∑ i : Fin d, (Real.log (1 + u i) - u i + u i ^ 2 / 2)
  set U := 3 * ∑ i : Fin d, Real.log (1 + u i)
  have hU_eq : U = 3 * S - 3 / 2 * Q + R1 := by
    dsimp only [U, S, Q, R1]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div]
    ring
  have hS_bd : |S| ≤ A := abs_sum_le_sum_abs _ _
  have hQ_bd : Q ≤ A ^ 2 := by
    have h1 : ∀ i : Fin d, u i ^ 2 ≤ |u i| * A := fun i => by
      rw [← sq_abs, sq]
      exact mul_le_mul_of_nonneg_left
        (single_le_sum (f := fun j => |u j|) (fun j _ => abs_nonneg _) (mem_univ i)) (abs_nonneg _)
    calc Q = ∑ i : Fin d, u i ^ 2 := rfl
      _ ≤ ∑ i : Fin d, |u i| * A := sum_le_sum fun i _ => h1 i
      _ = A ^ 2 := by rw [← Finset.sum_mul, sq]
  have hQ0 : 0 ≤ Q := sum_nonneg fun _ _ => sq_nonneg _
  have hR1_bd : |R1| ≤ 6 * A ^ 3 := by
    dsimp only [R1]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hterm : ∀ i : Fin d, |Real.log (1 + u i) - u i + u i ^ 2 / 2| ≤ 2 * |u i| ^ 3 := fun i =>
      tf_log2 (by linarith [hui i])
    have hsum3 : ∑ i : Fin d, |u i| ^ 3 ≤ A ^ 3 := by
      have h1 : ∀ i : Fin d, |u i| ^ 3 ≤ |u i| * A ^ 2 := fun i => by
        have hiA : |u i| ≤ A := single_le_sum (f := fun j => |u j|) (fun j _ => abs_nonneg _) (mem_univ i)
        have hsq : |u i| ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hiA 2
        calc |u i| ^ 3 = |u i| * |u i| ^ 2 := by ring
          _ ≤ |u i| * A ^ 2 := mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
      calc ∑ i : Fin d, |u i| ^ 3 ≤ ∑ i : Fin d, |u i| * A ^ 2 := sum_le_sum fun i _ => h1 i
        _ = A ^ 3 := by rw [← Finset.sum_mul]; ring
    calc 3 * |∑ i : Fin d, (Real.log (1 + u i) - u i + u i ^ 2 / 2)|
        ≤ 3 * ∑ i : Fin d, |Real.log (1 + u i) - u i + u i ^ 2 / 2| :=
          mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num)
      _ ≤ 3 * ∑ i : Fin d, 2 * |u i| ^ 3 :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hterm i) (by norm_num)
      _ = 6 * ∑ i : Fin d, |u i| ^ 3 := by rw [← Finset.mul_sum]; ring
      _ ≤ 6 * A ^ 3 := by linarith
  have hU_bd : |U| ≤ 4 * A := by
    rw [hU_eq]
    have t1 : |3 * S| ≤ 3 * A := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith
    have t2 : |3 / 2 * Q| ≤ 3 / 16 * A := by
      rw [abs_of_nonneg (by positivity)]; nlinarith
    have t3 : |R1| ≤ 6 / 64 * A := by nlinarith [sq_nonneg A]
    have htr := (abs_add_le (3 * S - 3 / 2 * Q) R1).trans (add_le_add (abs_sub (3 * S) (3 / 2 * Q)) le_rfl)
    linarith
  have hU1 : |U| ≤ 1 := by linarith
  have hexp := tf_exp3 hU1
  rw [hprod_exp]
  have e : Real.exp U - (1 + 3 * S + 9 / 2 * S ^ 2 - 3 / 2 * Q) =
      (Real.exp U - 1 - U - U ^ 2 / 2) + R1 +
        (-(9 / 2) * S * Q + 3 * S * R1 + 9 / 8 * Q ^ 2 - 3 / 2 * Q * R1 + R1 ^ 2 / 2) := by
    rw [hU_eq]; ring
  rw [e]
  have b0 : |Real.exp U - 1 - U - U ^ 2 / 2| ≤ 64 * A ^ 3 := by
    have h3 : |U| ^ 3 ≤ (4 * A) ^ 3 := pow_le_pow_left₀ (abs_nonneg U) hU_bd 3
    have e3 : (4 * A) ^ 3 = 64 * A ^ 3 := by ring
    linarith only [hexp, h3, e3]
  have b1 : |-(9 / 2) * S * Q| ≤ 9 / 2 * A ^ 3 := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 2), abs_of_nonneg hQ0]
    calc 9 / 2 * |S| * Q ≤ 9 / 2 * A * A ^ 2 := by gcongr
      _ = 9 / 2 * A ^ 3 := by ring
  have b2 : |3 * S * R1| ≤ 18 / 8 * A ^ 3 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have : 3 * |S| * |R1| ≤ 3 * A * (6 * A ^ 3) := by gcongr
    have : A ^ 4 ≤ 1 / 8 * A ^ 3 := by
      have : A ^ 4 = A * A ^ 3 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hu (by positivity)
    linarith
  have b3 : |9 / 8 * Q ^ 2| ≤ 9 / 64 * A ^ 3 := by
    rw [abs_of_nonneg (by positivity)]
    have hq2 : Q ^ 2 ≤ (A ^ 2) ^ 2 := pow_le_pow_left₀ hQ0 hQ_bd 2
    have ha4 : (A ^ 2) ^ 2 ≤ 1 / 8 * A ^ 3 := by
      have : (A ^ 2) ^ 2 = A * A ^ 3 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hu (by positivity)
    linarith
  have b4 : |3 / 2 * Q * R1| ≤ 9 / 64 * A ^ 3 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), abs_of_nonneg hQ0]
    have h1 : 3 / 2 * Q * |R1| ≤ 3 / 2 * A ^ 2 * (6 * A ^ 3) := by gcongr
    have h2 : A ^ 2 * A ^ 3 ≤ (1 / 64) * A ^ 3 := by
      have : A ^ 2 ≤ 1 / 64 := by nlinarith
      exact mul_le_mul_of_nonneg_right this (by positivity)
    linarith
  have b5 : |R1 ^ 2 / 2| ≤ 18 / 64 * A ^ 3 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
    have h1 : |R1| ^ 2 ≤ (6 * A ^ 3) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hR1_bd 2
    have h2 : (6 * A ^ 3) ^ 2 = 36 * A ^ 3 * A ^ 3 := by ring
    have h3 : A ^ 3 ≤ 1 / 64 := by
      have hsq : A ^ 2 ≤ 1 / 64 := by nlinarith
      have : A ^ 3 = A * A ^ 2 := by ring
      nlinarith
    rw [h2] at h1
    nlinarith [pow_nonneg hA0 3]
  have htr1 := abs_add_le ((Real.exp U - 1 - U - U ^ 2 / 2) + R1)
    (-(9 / 2) * S * Q + 3 * S * R1 + 9 / 8 * Q ^ 2 - 3 / 2 * Q * R1 + R1 ^ 2 / 2)
  have htr2 := abs_add_le (Real.exp U - 1 - U - U ^ 2 / 2) R1
  have htr3 := abs_add_le (-(9 / 2) * S * Q + 3 * S * R1 + 9 / 8 * Q ^ 2 - 3 / 2 * Q * R1) (R1 ^ 2 / 2)
  have htr4 := abs_sub (-(9 / 2) * S * Q + 3 * S * R1 + 9 / 8 * Q ^ 2) (3 / 2 * Q * R1)
  have htr5 := abs_add_le (-(9 / 2) * S * Q + 3 * S * R1) (9 / 8 * Q ^ 2)
  have htr6 := abs_add_le (-(9 / 2) * S * Q) (3 * S * R1)
  have hA3 : 0 ≤ A ^ 3 := pow_nonneg hA0 3
  linarith only [htr1, htr2, htr3, htr4, htr5, htr6, b0, hR1_bd, b1, b2, b3, b4, b5, hA3]

/-- **§5.3b: One-step noise cubic expectation bound** (using `stepNoise_xi_mean`, `stepNoise_xi_BV0`,
`prod_cube_expand`, and `1 + u ≤ exp u`). -/
private lemma stepNoise_cube_bound (hd : 2 ≤ d) :
    ∃ C_Vn C_Mn : ℝ, 0 ≤ C_Vn ∧ 0 ≤ C_Mn ∧
      ∀ {m : ℕ} (Qd : Quadrature d m) (x y τ mval : ℝ) (c : Fin d) (Y : Fin d → ℝ),
        -1 / 4 ≤ x → x ≤ 5 / 4 → |y| ≤ 1 / 4 → 0 ≤ τ → τ ≤ 1 / 4 →
        0 ≤ mval → mval ≤ 1 →
        (∀ s, |Y s| ≤ qd d / (128 * (d : ℝ))) →
        let mY := (d : ℝ)⁻¹ * ∑ s : Fin d, Y s
        let VY := (d : ℝ)⁻¹ * ∑ s : Fin d, (Y s - mY) ^ 2
        ∑ l : Fin m, ∑ M : Fin d → Bool, ∑ ε : Fin d → Bool,
          stepNoiseW Qd c l M ε *
            ∏ s : Fin d, (1 - stepXi Qd x y τ c l M ε s * i4Alpha d mval (Y s)) ^ 3 ≤
          Real.exp ((3 * i4c1 d ^ 2 / 2) * (3 * i4V0 d x y τ - i4B d x y τ) * mY ^ 2 +
            (i4c1 d ^ 2 / 8) * mY ^ 2 + C_Vn * VY + C_Mn * |mY| ^ 3) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hq := qd_pos hd
  have hq1 := qd_lt_one hd
  have hc1_nn : 0 ≤ i4c1 d := by unfold i4c1; positivity
  have hc1_le : i4c1 d ≤ 2 := by
    unfold i4c1
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    rw [div_le_iff₀ (by positivity)]; linarith
  -- Explicit `C_Vn`, `C_Mn` depending only on `d`
  set K_cross : ℝ := 36 * (d : ℝ) + 12
  set C_Vn : ℝ := 2 * K_cross ^ 2 * (d : ℝ) ^ 2 * i4c1 d ^ 2 +
      K_cross * (20 * (d : ℝ) * i4c1 d / qd d ^ 2) +
      48 * i4c1 d ^ 2 * (d : ℝ) ^ 2 + 96 * (20 * (d : ℝ) / qd d ^ 2) ^ 2 +
      3040 * (4 / qd d) ^ 3 * (d : ℝ) ^ 3
  set C_Mn : ℝ := K_cross * (20 * (d : ℝ) * i4c1 d / qd d ^ 2) +
      96 * (20 * (d : ℝ) / qd d ^ 2) ^ 2 +
      3040 * (4 / qd d) ^ 3 * (d : ℝ) ^ 3
  refine ⟨C_Vn, C_Mn, by positivity, by positivity,
    fun {m} Qd x y τ mval c Y hx1 hx2 hy hτ1 hτ2 hm0 hm1 hY => ?_⟩
  intro mY VY
  have hY8 : ∀ s, |Y s| ≤ qd d / (8 * (d : ℝ)) := fun s => (hY s).trans (by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith)
  have hmY_bd : |mY| ≤ qd d / (128 * (d : ℝ)) := by
    dsimp only [mY]
    rw [abs_mul, abs_of_pos (inv_pos.2 hd0)]
    calc (d : ℝ)⁻¹ * |∑ s : Fin d, Y s|
        ≤ (d : ℝ)⁻¹ * ∑ s : Fin d, |Y s| := mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (inv_pos.2 hd0).le
      _ ≤ (d : ℝ)⁻¹ * ∑ _s : Fin d, qd d / (128 * (d : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => hY s) (inv_pos.2 hd0).le
      _ = qd d / (128 * (d : ℝ)) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hd0.ne']
  have hmY_le1 : |mY| ≤ 1 := hmY_bd.trans (by rw [div_le_one (by positivity)]; linarith)
  have hdev_le1 : ∀ s, |Y s - mY| ≤ 1 := fun s => by
    have h1 : |Y s| ≤ 1 / 2 := (hY s).trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
    have h2 : |mY| ≤ 1 / 2 := hmY_bd.trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
    linarith [abs_sub (Y s) mY]
  have hVY0 : 0 ≤ VY := mul_nonneg (inv_pos.2 hd0).le (sum_nonneg fun _ _ => sq_nonneg _)
  have hVY1 : VY ≤ 1 := by
    dsimp only [VY]
    calc (d : ℝ)⁻¹ * ∑ s : Fin d, (Y s - mY) ^ 2
        ≤ (d : ℝ)⁻¹ * ∑ _s : Fin d, (1 : ℝ) := mul_le_mul_of_nonneg_left
            (sum_le_sum fun s _ => by rw [← sq_abs]; nlinarith [hdev_le1 s, abs_nonneg (Y s - mY)]) (inv_pos.2 hd0).le
      _ = 1 := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hd0.ne']
  set α : Fin d → ℝ := fun s => i4Alpha d mval (Y s)
  have hα_lin : ∀ s, |α s| ≤ 4 / qd d * |Y s| := fun s => (i4Alpha_expand hd hm0 hm1 (hY8 s)).1
  have hα_quad : ∀ s, |α s - i4c1 d * Y s| ≤ 10 / qd d ^ 2 * Y s ^ 2 := fun s =>
    (i4Alpha_expand hd hm0 hm1 (hY8 s)).2
  have hxi_bd : ∀ l M ε s, |stepXi Qd x y τ c l M ε s| ≤ 2 := fun l M ε s => by
    unfold stepXi
    by_cases hsc : s = c
    · rw [if_pos hsc]; norm_num
    · rw [if_neg hsc]
      have h1 : |x * (Qd.node l - 1 / 2)| ≤ 5 / 8 := by
        rw [abs_mul]
        have hx : |x| ≤ 5 / 4 := abs_le.2 ⟨by linarith, hx2⟩
        have hqnode : |Qd.node l - 1 / 2| ≤ 1 / 2 :=
          abs_le.2 ⟨by linarith [(Qd.node_mem l).1], by linarith [(Qd.node_mem l).2]⟩
        calc |x| * |Qd.node l - 1 / 2| ≤ 5 / 4 * (1 / 2) := mul_le_mul hx hqnode (abs_nonneg _) (by norm_num)
          _ = 5 / 8 := by ring
      have h2 : |y * ((if M s then (1 : ℝ) else 0) - Qd.node l)| ≤ 1 / 4 := by
        rw [abs_mul]
        have hMn : |(if M s then (1 : ℝ) else 0) - Qd.node l| ≤ 1 := by
          cases M s <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;>
            rw [abs_le] <;> constructor <;> linarith [(Qd.node_mem l).1, (Qd.node_mem l).2]
        calc |y| * |(if M s then (1 : ℝ) else 0) - Qd.node l| ≤ 1 / 4 * 1 :=
              mul_le_mul hy hMn (abs_nonneg _) (by norm_num)
          _ = 1 / 4 := mul_one _
      have h3 : |τ * SCProb.sgn (ε s)| ≤ 1 / 4 := by
        rw [abs_mul, abs_of_nonneg hτ1]
        have hsgn : |SCProb.sgn (ε s)| = 1 := by unfold SCProb.sgn; cases ε s <;> norm_num
        rw [hsgn, mul_one]; exact hτ2
      have t1 := abs_add_le (x * (Qd.node l - 1 / 2) + y * ((if M s then (1 : ℝ) else 0) - Qd.node l))
        (τ * SCProb.sgn (ε s))
      have t2 := abs_add_le (x * (Qd.node l - 1 / 2)) (y * ((if M s then (1 : ℝ) else 0) - Qd.node l))
      linarith only [h1, h2, h3, t1, t2]
  -- Bound on `E₁ = ∑ |Y s - mY|` and `∑ |α s|` and `∑ |δ s|`
  set E1 : ℝ := ∑ s : Fin d, |Y s - mY|
  have hE1_0 : 0 ≤ E1 := sum_nonneg fun _ _ => abs_nonneg _
  have hE1_le : E1 ≤ (d : ℝ) := by
    calc E1 ≤ ∑ _s : Fin d, (1 : ℝ) := sum_le_sum fun s _ => hdev_le1 s
      _ = (d : ℝ) := by simp
  have hE1_sq : E1 ^ 2 ≤ (d : ℝ) ^ 2 * VY := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin d)) (fun _ => (1 : ℝ)) (fun s => |Y s - mY|)
    simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      sq_abs] at hcs
    dsimp only [VY]
    calc E1 ^ 2 ≤ (d : ℝ) * ∑ s : Fin d, (Y s - mY) ^ 2 := hcs
      _ = (d : ℝ) ^ 2 * ((d : ℝ)⁻¹ * ∑ s : Fin d, (Y s - mY) ^ 2) := by field_simp [hd0.ne']
  set A : ℝ := i4c1 d * mY
  set δs : Fin d → ℝ := fun s => α s - A
  have hsum_δ : ∑ s : Fin d, |δs s| ≤ i4c1 d * E1 + (20 * (d : ℝ) / qd d ^ 2) * (VY + mY ^ 2) := by
    have hpt : ∀ s : Fin d, |δs s| ≤ i4c1 d * |Y s - mY| + 20 / qd d ^ 2 * ((Y s - mY) ^ 2 + mY ^ 2) := fun s => by
      have e : δs s = i4c1 d * (Y s - mY) + (α s - i4c1 d * Y s) := by dsimp only [δs, A]; ring
      rw [e]
      have hsq : Y s ^ 2 ≤ 2 * ((Y s - mY) ^ 2 + mY ^ 2) := by nlinarith only [sq_nonneg (Y s - 2 * mY)]
      have h1 : |i4c1 d * (Y s - mY)| = i4c1 d * |Y s - mY| := by rw [abs_mul, abs_of_nonneg hc1_nn]
      have h2 : |α s - i4c1 d * Y s| ≤ 20 / qd d ^ 2 * ((Y s - mY) ^ 2 + mY ^ 2) :=
        calc |α s - i4c1 d * Y s| ≤ 10 / qd d ^ 2 * Y s ^ 2 := hα_quad s
          _ ≤ 10 / qd d ^ 2 * (2 * ((Y s - mY) ^ 2 + mY ^ 2)) :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = 20 / qd d ^ 2 * ((Y s - mY) ^ 2 + mY ^ 2) := by ring
      exact (abs_add_le _ _).trans (by linarith only [h1, h2])
    calc ∑ s : Fin d, |δs s|
        ≤ ∑ s : Fin d, (i4c1 d * |Y s - mY| + 20 / qd d ^ 2 * ((Y s - mY) ^ 2 + mY ^ 2)) :=
          sum_le_sum fun s _ => hpt s
      _ = i4c1 d * E1 + 20 / qd d ^ 2 * ((∑ s : Fin d, (Y s - mY) ^ 2) + (d : ℝ) * mY ^ 2) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, card_univ,
            Fintype.card_fin, nsmul_eq_mul]; ring
      _ = i4c1 d * E1 + (20 * (d : ℝ) / qd d ^ 2) * (VY + mY ^ 2) := by
          dsimp only [VY]; field_simp [hd0.ne']
  -- Bound on `760 * (∑ |α s|)^3`
  have hsum_α3 : 760 * (∑ s : Fin d, |α s|) ^ 3 ≤
      3040 * (4 / qd d) ^ 3 * (d : ℝ) ^ 3 * (VY + |mY| ^ 3) := by
    have hsum_α : ∑ s : Fin d, |α s| ≤ 4 / qd d * (E1 + (d : ℝ) * |mY|) := by
      have hpt : ∀ s : Fin d, |α s| ≤ 4 / qd d * (|Y s - mY| + |mY|) := fun s =>
        (hα_lin s).trans (mul_le_mul_of_nonneg_left
          (by have := abs_add_le (Y s - mY) mY; simpa using this) (by positivity))
      calc ∑ s : Fin d, |α s| ≤ ∑ s : Fin d, 4 / qd d * (|Y s - mY| + |mY|) :=
            sum_le_sum fun s _ => hpt s
        _ = 4 / qd d * (E1 + (d : ℝ) * |mY|) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, card_univ,
              Fintype.card_fin, nsmul_eq_mul]
    have hcube : (E1 + (d : ℝ) * |mY|) ^ 3 ≤ 4 * (E1 ^ 3 + ((d : ℝ) * |mY|) ^ 3) := by
      have : 0 ≤ 3 * (E1 + (d : ℝ) * |mY|) * (E1 - (d : ℝ) * |mY|) ^ 2 := by positivity
      linarith only [this]
    have hE1_3 : E1 ^ 3 ≤ (d : ℝ) ^ 3 * VY := by
      calc E1 ^ 3 = E1 * E1 ^ 2 := by ring
        _ ≤ (d : ℝ) * ((d : ℝ) ^ 2 * VY) := mul_le_mul hE1_le hE1_sq (by positivity) hd0.le
        _ = (d : ℝ) ^ 3 * VY := by ring
    have h1 := pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) hsum_α 3
    rw [mul_pow] at h1
    have h2 : (4 / qd d) ^ 3 * (E1 + (d : ℝ) * |mY|) ^ 3 ≤
        4 * (4 / qd d) ^ 3 * (d : ℝ) ^ 3 * (VY + |mY| ^ 3) := by
      have hd3m : 4 * (E1 ^ 3 + ((d : ℝ) * |mY|) ^ 3) ≤ 4 * (d : ℝ) ^ 3 * (VY + |mY| ^ 3) := by
        rw [mul_pow]; linarith only [hE1_3]
      calc (4 / qd d) ^ 3 * (E1 + (d : ℝ) * |mY|) ^ 3
          ≤ (4 / qd d) ^ 3 * (4 * (E1 ^ 3 + ((d : ℝ) * |mY|) ^ 3)) :=
            mul_le_mul_of_nonneg_left hcube (by positivity)
        _ ≤ (4 / qd d) ^ 3 * (4 * (d : ℝ) ^ 3 * (VY + |mY| ^ 3)) :=
            mul_le_mul_of_nonneg_left hd3m (by positivity)
        _ = 4 * (4 / qd d) ^ 3 * (d : ℝ) ^ 3 * (VY + |mY| ^ 3) := by ring
    linarith only [h1, h2]
  -- Bound on `K_cross * |A| * (∑ |δ s|) + 24 * (∑ |δ s|)^2`
  have herr_quad : K_cross * |A| * (∑ s : Fin d, |δs s|) + 24 * (∑ s : Fin d, |δs s|) ^ 2 ≤
      (i4c1 d ^ 2 / 8) * mY ^ 2 +
        (2 * K_cross ^ 2 * (d : ℝ) ^ 2 * i4c1 d ^ 2 + K_cross * (20 * (d : ℝ) * i4c1 d / qd d ^ 2) +
          48 * i4c1 d ^ 2 * (d : ℝ) ^ 2 + 96 * (20 * (d : ℝ) / qd d ^ 2) ^ 2) * VY +
        (K_cross * (20 * (d : ℝ) * i4c1 d / qd d ^ 2) + 96 * (20 * (d : ℝ) / qd d ^ 2) ^ 2) * |mY| ^ 3 := by
    have hKpos : 0 < K_cross := by dsimp only [K_cross]; linarith only [hd2]
    have hA_abs : |A| = i4c1 d * |mY| := by dsimp only [A]; rw [abs_mul, abs_of_nonneg hc1_nn]
    have h1 : K_cross * |A| * (∑ s : Fin d, |δs s|) ≤
        K_cross * i4c1 d ^ 2 * (|mY| * E1) +
        K_cross * (20 * (d : ℝ) * i4c1 d / qd d ^ 2) * (VY + |mY| ^ 3) := by
      rw [hA_abs]
      have hmul := mul_le_mul_of_nonneg_left hsum_δ (by positivity : 0 ≤ K_cross * (i4c1 d * |mY|))
      have hmv : |mY| * (VY + mY ^ 2) ≤ VY + |mY| ^ 3 := by
        have h1' : |mY| * VY ≤ 1 * VY := mul_le_mul_of_nonneg_right hmY_le1 hVY0
        have h2' : |mY| * mY ^ 2 = |mY| ^ 3 := by rw [← sq_abs]; ring
        linarith only [h1', h2']
      have h2' : K_cross * (i4c1 d * |mY|) * ((20 * (d : ℝ) / qd d ^ 2) * (VY + mY ^ 2)) ≤
          K_cross * (20 * (d : ℝ) * i4c1 d / qd d ^ 2) * (VY + |mY| ^ 3) := by
        have e1 : K_cross * (i4c1 d * |mY|) * ((20 * (d : ℝ) / qd d ^ 2) * (VY + mY ^ 2)) =
            K_cross * (20 * (d : ℝ) * i4c1 d / qd d ^ 2) * (|mY| * (VY + mY ^ 2)) := by ring
        rw [e1]; exact mul_le_mul_of_nonneg_left hmv (by positivity)
      have e2 : K_cross * (i4c1 d * |mY|) * (i4c1 d * E1) = K_cross * i4c1 d ^ 2 * (|mY| * E1) := by ring
      have edist : K_cross * (i4c1 d * |mY|) * (i4c1 d * E1 + (20 * (d : ℝ) / qd d ^ 2) * (VY + mY ^ 2)) =
          K_cross * (i4c1 d * |mY|) * (i4c1 d * E1) +
          K_cross * (i4c1 d * |mY|) * ((20 * (d : ℝ) / qd d ^ 2) * (VY + mY ^ 2)) := by ring
      linarith only [hmul, h2', e2, edist]
    -- AM-GM on `K_cross * i4c1 d² * (|mY| * E1)`
    have hamgm : K_cross * i4c1 d ^ 2 * (|mY| * E1) ≤
        (i4c1 d ^ 2 / 8) * mY ^ 2 + 2 * K_cross ^ 2 * (d : ℝ) ^ 2 * i4c1 d ^ 2 * VY := by
      have h0 : K_cross * (|mY| * E1) ≤ mY ^ 2 / 8 + 2 * K_cross ^ 2 * E1 ^ 2 := by
        have hs1 : 0 ≤ (|mY| - 4 * K_cross * E1) ^ 2 := sq_nonneg _
        have hs2 : |mY| ^ 2 = mY ^ 2 := sq_abs mY
        nlinarith only [hs1, hs2]
      have h1' : K_cross * (|mY| * E1) ≤ mY ^ 2 / 8 + 2 * K_cross ^ 2 * (d : ℝ) ^ 2 * VY := by
        have hsq' : 2 * K_cross ^ 2 * E1 ^ 2 ≤ 2 * K_cross ^ 2 * ((d : ℝ) ^ 2 * VY) :=
          mul_le_mul_of_nonneg_left hE1_sq (by positivity)
        linarith only [h0, hsq']
      have h2' := mul_le_mul_of_nonneg_left h1' (sq_nonneg (i4c1 d))
      linarith only [h2']
    have h2 : 24 * (∑ s : Fin d, |δs s|) ^ 2 ≤
        48 * i4c1 d ^ 2 * (d : ℝ) ^ 2 * VY + 96 * (20 * (d : ℝ) / qd d ^ 2) ^ 2 * (VY + |mY| ^ 3) := by
      have hsq1 := pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) hsum_δ 2
      set X1 := i4c1 d * E1
      set X2 := (20 * (d : ℝ) / qd d ^ 2) * (VY + mY ^ 2)
      have hab : (X1 + X2) ^ 2 ≤ 2 * X1 ^ 2 + 2 * X2 ^ 2 := by
        nlinarith only [sq_nonneg (X1 - X2)]
      have hvm : (VY + mY ^ 2) ^ 2 ≤ 2 * (VY + |mY| ^ 3) := by
        have h1' : (VY + mY ^ 2) ^ 2 ≤ 2 * VY ^ 2 + 2 * (mY ^ 2) ^ 2 := by
          nlinarith only [sq_nonneg (VY - mY ^ 2)]
        have h2' : VY ^ 2 ≤ VY := by nlinarith only [hVY0, hVY1]
        have h3' : (mY ^ 2) ^ 2 ≤ |mY| ^ 3 := by
          have e4 : (mY ^ 2) ^ 2 = |mY| * |mY| ^ 3 := by rw [← sq_abs mY]; ring
          rw [e4]
          exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg mY) 3) hmY_le1
        linarith only [h1', h2', h3']
      have hpart1 : X1 ^ 2 ≤ i4c1 d ^ 2 * (d : ℝ) ^ 2 * VY := by
        dsimp only [X1]; rw [mul_pow]
        calc i4c1 d ^ 2 * E1 ^ 2 ≤ i4c1 d ^ 2 * ((d : ℝ) ^ 2 * VY) :=
              mul_le_mul_of_nonneg_left hE1_sq (sq_nonneg _)
          _ = i4c1 d ^ 2 * (d : ℝ) ^ 2 * VY := by ring
      have hpart2 : X2 ^ 2 ≤ 2 * (20 * (d : ℝ) / qd d ^ 2) ^ 2 * (VY + |mY| ^ 3) := by
        dsimp only [X2]; rw [mul_pow]
        have := mul_le_mul_of_nonneg_left hvm (sq_nonneg (20 * (d : ℝ) / qd d ^ 2))
        linarith only [this]
      linarith only [hsq1, hab, hpart1, hpart2]
    linarith only [h1, hamgm, h2]
  -- Pointwise bound for every `(l, M, ε)`
  have hpt_all : ∀ l M ε,
      ∏ s : Fin d, (1 - stepXi Qd x y τ c l M ε s * α s) ^ 3 ≤
        1 - 3 * ∑ s : Fin d, stepXi Qd x y τ c l M ε s * α s +
        A ^ 2 * (9 / 2 * (∑ s : Fin d, stepXi Qd x y τ c l M ε s) ^ 2 -
          3 / 2 * ∑ s : Fin d, stepXi Qd x y τ c l M ε s ^ 2) +
        (K_cross * |A| * (∑ s : Fin d, |δs s|) + 24 * (∑ s : Fin d, |δs s|) ^ 2 +
          760 * (∑ s : Fin d, |α s|) ^ 3) := by
    intro l M ε
    let u : Fin d → ℝ := fun s => -(stepXi Qd x y τ c l M ε s * α s)
    have hu_sum : ∑ s : Fin d, |u s| ≤ 1 / 8 := by
      calc ∑ s : Fin d, |u s|
          ≤ ∑ s : Fin d, (2 * (4 / qd d * (qd d / (128 * (d : ℝ))))) :=
            sum_le_sum fun s _ => by
              dsimp only [u]; rw [abs_neg, abs_mul]
              exact mul_le_mul (hxi_bd l M ε s)
                ((hα_lin s).trans (mul_le_mul_of_nonneg_left (hY s) (by positivity))) (abs_nonneg _) (by norm_num)
        _ = 1 / 16 := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hq.ne', hd0.ne']; ring
        _ ≤ 1 / 8 := by norm_num
    have hexp := (abs_le.1 (prod_cube_expand u hu_sum)).2
    have hprod_eq : ∏ s : Fin d, (1 - stepXi Qd x y τ c l M ε s * α s) ^ 3 =
        ∏ s : Fin d, (1 + u s) ^ 3 := prod_congr rfl fun s _ => by dsimp only [u]; ring
    rw [hprod_eq]
    have hSu : ∑ s : Fin d, u s = -(∑ s : Fin d, stepXi Qd x y τ c l M ε s * α s) := by
      dsimp only [u]; rw [Finset.sum_neg_distrib]
    have hQu : ∑ s : Fin d, u s ^ 2 = ∑ s : Fin d, (stepXi Qd x y τ c l M ε s * α s) ^ 2 :=
      sum_congr rfl fun s _ => by dsimp only [u]; ring
    have hAu : ∑ s : Fin d, |u s| ≤ 2 * ∑ s : Fin d, |α s| := by
      rw [Finset.mul_sum]
      exact sum_le_sum fun s _ => by
        dsimp only [u]; rw [abs_neg, abs_mul]
        exact mul_le_mul_of_nonneg_right (hxi_bd l M ε s) (abs_nonneg _)
    have hrem95 : 95 * (∑ s : Fin d, |u s|) ^ 3 ≤ 760 * (∑ s : Fin d, |α s|) ^ 3 := by
      have := pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) hAu 3; linarith
    -- Quadratic diff `(9/2)(∑ ξ α)² - (3/2) ∑ (ξ α)²` vs `A² * ((9/2)(∑ ξ)² - (3/2) ∑ ξ²)`
    set Sξ := ∑ s : Fin d, stepXi Qd x y τ c l M ε s
    set Sξδ := ∑ s : Fin d, stepXi Qd x y τ c l M ε s * δs s
    have hSξ_bd : |Sξ| ≤ 2 * (d : ℝ) := by
      calc |Sξ| ≤ ∑ s : Fin d, |stepXi Qd x y τ c l M ε s| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _s : Fin d, (2 : ℝ) := sum_le_sum fun s _ => hxi_bd l M ε s
        _ = 2 * (d : ℝ) := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hSξδ_bd : |Sξδ| ≤ 2 * ∑ s : Fin d, |δs s| := by
      calc |Sξδ| ≤ ∑ s : Fin d, |stepXi Qd x y τ c l M ε s * δs s| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ s : Fin d, 2 * |δs s| := sum_le_sum fun s _ => by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hxi_bd l M ε s) (abs_nonneg _)
        _ = 2 * ∑ s : Fin d, |δs s| := by rw [← Finset.mul_sum]
    have hSα_eq : ∑ s : Fin d, stepXi Qd x y τ c l M ε s * α s = A * Sξ + Sξδ := by
      dsimp only [Sξ, Sξδ, δs]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact sum_congr rfl fun s _ => by ring
    have hQdiff : |(∑ s : Fin d, stepXi Qd x y τ c l M ε s * α s) ^ 2 - A ^ 2 * Sξ ^ 2| ≤
        8 * (d : ℝ) * |A| * (∑ s : Fin d, |δs s|) + 4 * (∑ s : Fin d, |δs s|) ^ 2 := by
      rw [hSα_eq]
      have e : (A * Sξ + Sξδ) ^ 2 - A ^ 2 * Sξ ^ 2 = 2 * A * Sξ * Sξδ + Sξδ ^ 2 := by ring
      rw [e]
      have b1 : |2 * A * Sξ * Sξδ| ≤ 8 * (d : ℝ) * |A| * (∑ s : Fin d, |δs s|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        calc 2 * |A| * |Sξ| * |Sξδ| ≤ 2 * |A| * (2 * (d : ℝ)) * (2 * ∑ s : Fin d, |δs s|) := by gcongr
          _ = 8 * (d : ℝ) * |A| * (∑ s : Fin d, |δs s|) := by ring
      have b2 : |Sξδ ^ 2| ≤ 4 * (∑ s : Fin d, |δs s|) ^ 2 := by
        rw [abs_pow]; have := pow_le_pow_left₀ (abs_nonneg _) hSξδ_bd 2; linarith
      exact (abs_add_le _ _).trans (add_le_add b1 b2)
    have hDdiff : |(∑ s : Fin d, (stepXi Qd x y τ c l M ε s * α s) ^ 2) -
        A ^ 2 * ∑ s : Fin d, stepXi Qd x y τ c l M ε s ^ 2| ≤
        8 * |A| * (∑ s : Fin d, |δs s|) + 4 * (∑ s : Fin d, |δs s|) ^ 2 := by
      have e : (∑ s : Fin d, (stepXi Qd x y τ c l M ε s * α s) ^ 2) -
          A ^ 2 * ∑ s : Fin d, stepXi Qd x y τ c l M ε s ^ 2 =
          ∑ s : Fin d, stepXi Qd x y τ c l M ε s ^ 2 * (2 * A * δs s + δs s ^ 2) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact sum_congr rfl fun s _ => by dsimp only [δs]; ring
      rw [e]
      have hsum_sq : ∑ s : Fin d, |δs s| ^ 2 ≤ (∑ s : Fin d, |δs s|) ^ 2 := by
        have h1 : ∀ s : Fin d, |δs s| ^ 2 ≤ |δs s| * ∑ r : Fin d, |δs r| := fun s => by
          rw [sq]; exact mul_le_mul_of_nonneg_left
            (single_le_sum (f := fun r => |δs r|) (fun r _ => abs_nonneg _) (mem_univ s)) (abs_nonneg _)
        calc ∑ s : Fin d, |δs s| ^ 2 ≤ ∑ s : Fin d, |δs s| * ∑ r : Fin d, |δs r| := sum_le_sum fun s _ => h1 s
          _ = (∑ s : Fin d, |δs s|) ^ 2 := by rw [← Finset.sum_mul, sq]
      calc |∑ s : Fin d, stepXi Qd x y τ c l M ε s ^ 2 * (2 * A * δs s + δs s ^ 2)|
          ≤ ∑ s : Fin d, |stepXi Qd x y τ c l M ε s ^ 2 * (2 * A * δs s + δs s ^ 2)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ s : Fin d, 4 * (2 * |A| * |δs s| + |δs s| ^ 2) := sum_le_sum fun s _ => by
            rw [abs_mul, abs_pow]
            have h1 : |stepXi Qd x y τ c l M ε s| ^ 2 ≤ 4 := by
              have := pow_le_pow_left₀ (abs_nonneg _) (hxi_bd l M ε s) 2; linarith
            have h2 : |2 * A * δs s + δs s ^ 2| ≤ 2 * |A| * |δs s| + |δs s| ^ 2 := by
              refine (abs_add_le _ _).trans (add_le_add ?_ (by rw [abs_pow]))
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            exact mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
        _ = 8 * |A| * (∑ s : Fin d, |δs s|) + 4 * ∑ s : Fin d, |δs s| ^ 2 := by
            simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
        _ ≤ 8 * |A| * (∑ s : Fin d, |δs s|) + 4 * (∑ s : Fin d, |δs s|) ^ 2 := by linarith
    rw [hSu, hQu, neg_sq] at hexp
    have eQ := (abs_le.1 hQdiff).2
    have eD := (abs_le.1 hDdiff).1
    dsimp only [K_cross]
    linarith
  -- Take expectation with weights `stepNoiseW Qd c l M ε`
  have hsum_le : ∑ l : Fin m, ∑ M : Fin d → Bool, ∑ ε : Fin d → Bool,
      stepNoiseW Qd c l M ε * ∏ s : Fin d, (1 - stepXi Qd x y τ c l M ε s * α s) ^ 3 ≤
      ∑ l : Fin m, ∑ M : Fin d → Bool, ∑ ε : Fin d → Bool,
        stepNoiseW Qd c l M ε *
          (1 - 3 * ∑ s : Fin d, stepXi Qd x y τ c l M ε s * α s +
          A ^ 2 * (9 / 2 * (∑ s : Fin d, stepXi Qd x y τ c l M ε s) ^ 2 -
            3 / 2 * ∑ s : Fin d, stepXi Qd x y τ c l M ε s ^ 2) +
          (K_cross * |A| * (∑ s : Fin d, |δs s|) + 24 * (∑ s : Fin d, |δs s|) ^ 2 +
            760 * (∑ s : Fin d, |α s|) ^ 3)) :=
    sum_le_sum fun l _ => sum_le_sum fun M _ => sum_le_sum fun ε _ =>
      mul_le_mul_of_nonneg_left (hpt_all l M ε) (stepNoiseW_nonneg Qd c l M ε)
  -- Evaluate the linear and quadratic expectations
  set C_err := K_cross * |A| * (∑ s : Fin d, |δs s|) + 24 * (∑ s : Fin d, |δs s|) ^ 2 +
      760 * (∑ s : Fin d, |α s|) ^ 3
  have hlin0 : ∑ l : Fin m, ∑ M : Fin d → Bool, ∑ ε : Fin d → Bool,
      stepNoiseW Qd c l M ε * (∑ s : Fin d, stepXi Qd x y τ c l M ε s * α s) = 0 := by
    have e : ∀ l M ε, stepNoiseW Qd c l M ε * (∑ s : Fin d, stepXi Qd x y τ c l M ε s * α s) =
        ∑ s : Fin d, α s * (stepNoiseW Qd c l M ε * stepXi Qd x y τ c l M ε s) := fun l M ε => by
      rw [Finset.mul_sum]; exact sum_congr rfl fun s _ => by ring
    simp_rw [e]
    have hsw : ∀ f : Fin m → (Fin d → Bool) → (Fin d → Bool) → Fin d → ℝ,
        ∑ l, ∑ M, ∑ ε, ∑ s : Fin d, f l M ε s = ∑ s : Fin d, ∑ l, ∑ M, ∑ ε, f l M ε s := by
      intro f
      trans ∑ l, ∑ M, ∑ s : Fin d, ∑ ε, f l M ε s
      · exact sum_congr rfl fun l _ => sum_congr rfl fun M _ => Finset.sum_comm
      trans ∑ l, ∑ s : Fin d, ∑ M, ∑ ε, f l M ε s
      · exact sum_congr rfl fun l _ => Finset.sum_comm
      exact Finset.sum_comm
    rw [hsw]
    refine sum_eq_zero fun s _ => ?_
    simp_rw [← Finset.mul_sum]
    rw [stepNoise_xi_mean Qd x y τ c s, mul_zero]
  have hBV0 := stepNoise_xi_BV0 hd Qd x y τ c
  have heval : ∑ l : Fin m, ∑ M : Fin d → Bool, ∑ ε : Fin d → Bool,
      stepNoiseW Qd c l M ε *
        (1 - 3 * ∑ s : Fin d, stepXi Qd x y τ c l M ε s * α s +
        A ^ 2 * (9 / 2 * (∑ s : Fin d, stepXi Qd x y τ c l M ε s) ^ 2 -
          3 / 2 * ∑ s : Fin d, stepXi Qd x y τ c l M ε s ^ 2) + C_err) =
      1 + A ^ 2 * (9 / 2 * i4V0 d x y τ - 3 / 2 * i4B d x y τ) + C_err := by
    have h1 := stepNoiseW_sum_one Qd c
    have esplit : ∀ l M ε, stepNoiseW Qd c l M ε *
        (1 - 3 * ∑ s : Fin d, stepXi Qd x y τ c l M ε s * α s +
        A ^ 2 * (9 / 2 * (∑ s : Fin d, stepXi Qd x y τ c l M ε s) ^ 2 -
          3 / 2 * ∑ s : Fin d, stepXi Qd x y τ c l M ε s ^ 2) + C_err) =
        (1 + C_err) * stepNoiseW Qd c l M ε -
        3 * (stepNoiseW Qd c l M ε * ∑ s : Fin d, stepXi Qd x y τ c l M ε s * α s) +
        (9 / 2 * A ^ 2) * (stepNoiseW Qd c l M ε * (∑ s : Fin d, stepXi Qd x y τ c l M ε s) ^ 2) -
        (3 / 2 * A ^ 2) * (stepNoiseW Qd c l M ε * ∑ s : Fin d, stepXi Qd x y τ c l M ε s ^ 2) := fun l M ε => by
      ring
    simp_rw [esplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h1, hlin0, hBV0.1, hBV0.2]; ring
  rw [heval] at hsum_le
  have hA2 : A ^ 2 * (9 / 2 * i4V0 d x y τ - 3 / 2 * i4B d x y τ) =
      (3 * i4c1 d ^ 2 / 2) * (3 * i4V0 d x y τ - i4B d x y τ) * mY ^ 2 := by
    dsimp only [A]; ring
  have hC_err_le : C_err ≤ (i4c1 d ^ 2 / 8) * mY ^ 2 + C_Vn * VY + C_Mn * |mY| ^ 3 := by
    dsimp only [C_err, C_Vn, C_Mn]; linarith only [herr_quad, hsum_α3]
  calc _ ≤ 1 + ((3 * i4c1 d ^ 2 / 2) * (3 * i4V0 d x y τ - i4B d x y τ) * mY ^ 2 +
            (i4c1 d ^ 2 / 8) * mY ^ 2 + C_Vn * VY + C_Mn * |mY| ^ 3) := by
          linarith only [hsum_le, hA2, hC_err_le]
    _ ≤ Real.exp ((3 * i4c1 d ^ 2 / 2) * (3 * i4V0 d x y τ - i4B d x y τ) * mY ^ 2 +
            (i4c1 d ^ 2 / 8) * mY ^ 2 + C_Vn * VY + C_Mn * |mY| ^ 3) := by
        linarith only [Real.add_one_le_exp ((3 * i4c1 d ^ 2 / 2) * (3 * i4V0 d x y τ - i4B d x y τ) * mY ^ 2 +
            (i4c1 d ^ 2 / 8) * mY ^ 2 + C_Vn * VY + C_Mn * |mY| ^ 3)]

end LocalTaylor

/-! ## §6. Ordinary-step angle perturbation and exact step-ratio comparison -/

section OrdinaryStep

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Converting a vacancy probability `z ∈ (0, 1]` to its centered angle `y = am_ang z - am_y0 d`. -/
private lemma vacf_from_ang (hd : 2 ≤ d) {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) :
    let y := am_ang z - am_y0 d
    z = 1 / Real.cosh (am_y0 d + y) ^ 2 ∧
    1 - z = 1 / (d : ℝ) + i4fs d y ∧
    z = qd d * (1 - i4gf d y) := by
  intro y
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hq := qd_pos hd
  have hy_eq : am_y0 d + y = am_ang z := by dsimp only [y]; ring
  have hcosh_sq : Real.cosh (am_ang z) ^ 2 = 1 / z := by
    unfold am_ang
    rw [Real.cosh_sq', Real.sinh_arsinh]
    have hnn : 0 ≤ 1 / z - 1 := by rw [sub_nonneg, le_div_iff₀ hz0]; linarith
    rw [Real.sq_sqrt hnn]; ring
  have hz_cosh : z = 1 / Real.cosh (am_y0 d + y) ^ 2 := by
    rw [hy_eq, hcosh_sq, one_div_one_div]
  have hsech : 1 / Real.cosh (am_y0 d + y) ^ 2 = 1 - Real.tanh (am_y0 d + y) ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_pow]
    have hc : Real.cosh (am_y0 d + y) ≠ 0 := (Real.cosh_pos _).ne'
    have hcs := Real.cosh_sq_sub_sinh_sq (am_y0 d + y)
    field_simp [hc]; linarith
  have h1mz : 1 - z = 1 / (d : ℝ) + i4fs d y := by
    rw [hz_cosh, hsech]; unfold i4fs; ring
  have hz_gf : z = qd d * (1 - i4gf d y) := by
    unfold i4gf qd
    have h1q : 1 - 1 / (d : ℝ) = ((d : ℝ) - 1) / (d : ℝ) := by field_simp [hd0.ne']
    have hsub : z = (1 - 1 / (d : ℝ)) - i4fs d y := by linarith
    rw [hsub, h1q]
    have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hd0.ne', hd1]
  exact ⟨hz_cosh, h1mz, hz_gf⟩

/-- `am_ang (1 / (1 + λ_c ∏ z_s)) = am_F (fun s => am_y0 d + Y s)` when `z_s = 1 / cosh(y₀ + Y s)²`. -/
private lemma am_ang_ideal_eq_am_F (hd : 2 ≤ d) (Y : Fin d → ℝ) :
    am_ang (1 / (1 + lamc d * ∏ s : Fin d, (1 / Real.cosh (am_y0 d + Y s) ^ 2))) =
      am_F (fun s => am_y0 d + Y s) := by
  have hlam := lamc_pos hd
  have hprod_pos : 0 < ∏ s : Fin d, Real.cosh (am_y0 d + Y s) :=
    prod_pos fun s _ => Real.cosh_pos _
  have hprod_eq : ∏ s : Fin d, (1 / Real.cosh (am_y0 d + Y s) ^ 2) =
      ((∏ s : Fin d, Real.cosh (am_y0 d + Y s))⁻¹) ^ 2 := by
    rw [inv_pow, ← Finset.prod_pow, ← Finset.prod_inv_distrib]
    exact prod_congr rfl fun s _ => one_div _
  unfold am_ang am_F
  rw [one_div_one_div, add_sub_cancel_left, hprod_eq, Real.sqrt_mul hlam.le,
    Real.sqrt_sq (inv_nonneg.2 hprod_pos.le)]

/-- Sequential child deletion perturbation for `SCGen.kids`: deleting children in order from `T \ S`
changes the product of vacancy probabilities by at most `l.length * (S.card + l.length) * λ_c² B*`. -/
private lemma kids_map_prod_sub_le (hd : 2 ≤ d) (P : DirectedProblem V d)
    {t : ℕ} (w : Word d t) {bs : BareState V} (hbs : P.bareRun w = some bs)
    {b : V → ℝ}
    (hb : SCClkSib.SibAdm d (SCClkRows.extV P (SCGreen.barePath P w))
      (SCForest.exX P (SCGreen.barePath P w)) b) :
    ∀ (l : List V) (S : Finset V), l.Nodup →
      S ⊆ SCClkRows.extV P (SCGreen.barePath P w) →
      (∀ y ∈ S, P.GS.Adj bs.cur y) →
      (∀ u ∈ l, u ∈ SCClkRows.extV P (SCGreen.barePath P w) ∧ P.GS.Adj bs.cur u ∧ u ∉ S) →
      |((SCGen.kids (SCClkRows.extV P (SCGreen.barePath P w) \ S) l).map
          (fun p => SCGen.vacf P.GS b p.1 p.2)).prod -
        (l.map (fun u => SCGen.vacf P.GS b (SCClkRows.extV P (SCGreen.barePath P w)) u)).prod| ≤
      (l.length : ℝ) * ((S.card : ℝ) + (l.length : ℝ)) * lamc d ^ 2 * SCClkSib.sibB P t w := by
  let T := SCClkRows.extV P (SCGreen.barePath P w)
  have hB_nn : 0 ≤ SCClkSib.sibB P t w := by
    unfold SCClkSib.sibB; rw [hbs]; exact Bsup_nonneg_local P.GS _ _ _
  have hvac_bd : ∀ R u, 0 ≤ SCGen.vacf P.GS b R u ∧ SCGen.vacf P.GS b R u ≤ 1 := fun R u => by
    have h := SCGen.vacf_bounds (G := P.GS) (fun v => (hb.1 v).1) (fun v => (hb.1 v).2) R u
    exact ⟨le_trans (by have := lamc_pos hd; positivity) h.1, h.2⟩
  intro l
  induction l with
  | nil =>
    intro S _ _ _ _
    simp [SCGen.kids]
  | cons u ls ih =>
    intro S hnd hSsub hSadj hl
    have hu_not_ls : u ∉ ls := (List.nodup_cons.1 hnd).1
    have hls_nd : ls.Nodup := (List.nodup_cons.1 hnd).2
    obtain ⟨huT, huAdj, huNotS⟩ := hl u List.mem_cons_self
    simp only [SCGen.kids, List.map_cons, List.prod_cons, List.length_cons]
    have herase : (T \ S).erase u = T \ insert u S := by
      ext v; simp only [mem_erase, mem_sdiff, mem_insert]; tauto
    rw [herase]
    have hS'_sub : insert u S ⊆ T := insert_subset huT hSsub
    have hS'_adj : ∀ y ∈ insert u S, P.GS.Adj bs.cur y := fun y hy => by
      rcases mem_insert.1 hy with rfl | hy'
      · exact huAdj
      · exact hSadj y hy'
    have hls_ok : ∀ z ∈ ls, z ∈ T ∧ P.GS.Adj bs.cur z ∧ z ∉ insert u S := fun z hz => by
      obtain ⟨h1, h2, h3⟩ := hl z (List.mem_cons_of_mem u hz)
      exact ⟨h1, h2, fun h => by
        rcases mem_insert.1 h with rfl | h'
        · exact hu_not_ls hz
        · exact h3 h'⟩
    have hih := ih (insert u S) hls_nd hS'_sub hS'_adj hls_ok
    rw [Finset.card_insert_of_notMem huNotS] at hih
    have hpert := vacf_sdiff_children_perturb P hd w hbs hb S hSsub hSadj huT huAdj huNotS
    set a := SCGen.vacf P.GS b (T \ S) u
    set a0 := SCGen.vacf P.GS b T u
    set P1 := ((SCGen.kids (T \ insert u S) ls).map (fun p => SCGen.vacf P.GS b p.1 p.2)).prod
    set P2 := (ls.map (fun z => SCGen.vacf P.GS b T z)).prod
    have hP1_bd : 0 ≤ P1 ∧ P1 ≤ 1 := by
      dsimp only [P1]
      clear hih hpert
      induction SCGen.kids (T \ insert u S) ls with
      | nil => simp
      | cons p ps ihp =>
        simp only [List.map_cons, List.prod_cons]
        have hp := hvac_bd p.1 p.2
        exact ⟨mul_nonneg hp.1 ihp.1, by nlinarith only [hp.1, hp.2, ihp.1, ihp.2]⟩
    have ha0_bd : 0 ≤ a0 ∧ a0 ≤ 1 := hvac_bd T u
    have hdiff : |a * P1 - a0 * P2| ≤ |a - a0| + |P1 - P2| := by
      have e : a * P1 - a0 * P2 = (a - a0) * P1 + a0 * (P1 - P2) := by ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg hP1_bd.1]
        exact mul_le_of_le_one_right (abs_nonneg _) hP1_bd.2
      · rw [abs_mul, abs_of_nonneg ha0_bd.1]
        exact mul_le_of_le_one_left (abs_nonneg _) ha0_bd.2
    have hcoeff : ((S.card : ℝ) + (ls.length : ℝ) * (((S.card : ℝ) + 1) + (ls.length : ℝ))) ≤
        ((ls.length : ℝ) + 1) * ((S.card : ℝ) + ((ls.length : ℝ) + 1)) := by
      have h1 : (0 : ℝ) ≤ (ls.length : ℝ) := Nat.cast_nonneg _
      have h2 : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
      nlinarith only [h1, h2]
    push_cast at hih ⊢
    have hmul := mul_le_mul_of_nonneg_right hcoeff (mul_nonneg (sq_nonneg (lamc d)) hB_nn)
    linarith only [hdiff, hpert, hih, hmul]

/-- Sequential activity update along a list of slots `l : List (Fin d)`. -/
private def updList (b : V → ℝ) (childV : Fin d → V) (u : Fin d → ℝ) : List (Fin d) → (V → ℝ)
  | [] => b
  | s :: ls => Function.update (updList b childV u ls) (childV s) (lamc d * lMult d (u s))

private lemma updList_apply_not_mem (b : V → ℝ) (childV : Fin d → V) (u : Fin d → ℝ) :
    ∀ (l : List (Fin d)) (v : V), (∀ s ∈ l, childV s ≠ v) → updList b childV u l v = b v
  | [], _, _ => rfl
  | s :: ls, v, hv => by
    unfold updList
    rw [Function.update_of_ne (hv s List.mem_cons_self).symm]
    exact updList_apply_not_mem b childV u ls v fun r hr => hv r (List.mem_cons_of_mem s hr)

private lemma updList_apply_mem (b : V → ℝ) {childV : Fin d → V} (hinj : Function.Injective childV)
    (u : Fin d → ℝ) : ∀ (l : List (Fin d)), l.Nodup → ∀ s ∈ l,
    updList b childV u l (childV s) = lamc d * lMult d (u s)
  | [], _, _, hs => by cases hs
  | r :: ls, hnd, s, hs => by
    unfold updList
    rcases List.mem_cons.1 hs with rfl | hs'
    · rw [Function.update_self]
    · have hrs : childV s ≠ childV r := fun h => (List.nodup_cons.1 hnd).1 (hinj h ▸ hs')
      rw [Function.update_of_ne hrs]
      exact updList_apply_mem b hinj u ls (List.nodup_cons.1 hnd).2 s hs'

private lemma updList_sibAdm (hd : 2 ≤ d) (P : DirectedProblem V d)
    {t : ℕ} (w : Word d t) {bs : BareState V} (hbs : P.bareRun w = some bs)
    {b : V → ℝ}
    (hb : SCClkSib.SibAdm d (SCClkRows.extV P (SCGreen.barePath P w))
      (SCForest.exX P (SCGreen.barePath P w)) b)
    {childV : Fin d → V}
    (hch : ∀ s : Fin d, childV s ∈ SCClkRows.extV P (SCGreen.barePath P w) ∧ P.GS.Adj bs.cur (childV s))
    {u : Fin d → ℝ} (hu : ∀ s : Fin d, 0 ≤ u s ∧ u s ≤ 1) :
    ∀ l : List (Fin d),
      SCClkSib.SibAdm d (SCClkRows.extV P (SCGreen.barePath P w))
        (SCForest.exX P (SCGreen.barePath P w)) (updList b childV u l)
  | [] => hb
  | s :: ls => by
    have ih := updList_sibAdm hd P w hbs hb hch hu ls
    have I := bareRun_inv P w bs hbs
    refine ⟨fun v => ?_, fun v hv hvX => ?_⟩
    · unfold updList
      by_cases hvs : v = childV s
      · subst hvs; rw [Function.update_self]
        obtain ⟨hm0, hm1⟩ := lMult_bounds hd (hu s).1 (hu s).2
        exact ⟨mul_nonneg (lamc_pos hd).le hm0, mul_le_of_le_one_right (lamc_pos hd).le hm1⟩
      · rw [Function.update_of_ne hvs]; exact ih.1 v
    · unfold updList
      have hvs : v ≠ childV s := by
        intro heq; subst heq; apply hvX
        unfold SCForest.exX SCForest.extRoots
        rw [mem_filter]
        refine ⟨mem_univ _, (mem_sdiff.1 (hch s).1).2, bs.cur, ?_, (hch s).2⟩
        rw [I.barePath_toFinset, I.visited_eq]; exact mem_insert_self _ _
      rw [Function.update_of_ne hvs]; exact ih.2 v hv hvX

/-- One-vertex activity tilt identity: multiplying `b v` by `lMult d a` multiplies `Zw` by
`(1 - a * (occ - 1/d) / q) / lFac0 d a`. -/
private lemma zw_tilt_step (hd : 2 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V → ℝ) (hb : ∀ v, 0 ≤ b v) {T : Finset V} {v : V} (hv : v ∈ T)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    lFac0 d a * (SCClock.Zw G (Function.update b v (b v * lMult d a)) T / SCClock.Zw G b T) =
      1 - a * (SCClock.hcOcc G b T v - 1 / (d : ℝ)) / qd d := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hq := qd_pos hd
  have hZpos : 0 < SCClock.Zw G b T := SCClock.Zw_pos (G := G) hb T
  have hfac_pos : 0 < lFac0 d a := lt_of_lt_of_le zero_lt_one (lFac0_bounds hd ha0 ha1).1
  have hdel1 := SCClock.Zw_delete (G := G) b hv
  have hdel2 := SCClock.Zw_delete (G := G) (Function.update b v (b v * lMult d a)) hv
  rw [Function.update_self] at hdel2
  have hc1 : SCClock.Zw G (Function.update b v (b v * lMult d a)) (T.erase v) =
      SCClock.Zw G b (T.erase v) :=
    SCClock.Zw_congr fun x hx => Function.update_of_ne (mem_erase.1 hx).1 _ _
  have hc2 : SCClock.Zw G (Function.update b v (b v * lMult d a)) (delN G T v) =
      SCClock.Zw G b (delN G T v) :=
    SCClock.Zw_congr fun x hx => by
      have hxne : x ≠ v := (mem_erase.1 (mem_filter.1 hx).1).1
      exact Function.update_of_ne hxne _ _
  rw [hc1, hc2] at hdel2
  have hocc := SCClock.hcOcc_eq (G := G) hb hv
  have hvac : SCClock.Zw G b (T.erase v) / SCClock.Zw G b T = 1 - SCClock.hcOcc G b T v := by
    rw [hocc, eq_sub_iff_add_eq, ← add_div, hdel1.symm, div_self hZpos.ne']
  have hrat : SCClock.Zw G (Function.update b v (b v * lMult d a)) T / SCClock.Zw G b T =
      (1 - SCClock.hcOcc G b T v) + lMult d a * SCClock.hcOcc G b T v := by
    rw [hdel2, add_div, hvac, hocc]; ring
  rw [hrat]
  have hlm : lFac0 d a * lMult d a = 1 - a := by
    unfold lMult; exact mul_div_cancel₀ _ hfac_pos.ne'
  calc lFac0 d a * ((1 - SCClock.hcOcc G b T v) + lMult d a * SCClock.hcOcc G b T v)
      = lFac0 d a * (1 - SCClock.hcOcc G b T v) + (lFac0 d a * lMult d a) * SCClock.hcOcc G b T v := by ring
    _ = (1 + a / ((d : ℝ) - 1)) * (1 - SCClock.hcOcc G b T v) + (1 - a) * SCClock.hcOcc G b T v := by
        rw [hlm]; rfl
    _ = 1 - a * (SCClock.hcOcc G b T v - 1 / (d : ℝ)) / qd d := by
        unfold qd; field_simp [hd0.ne', hd1.ne']; ring

/-- Telescoping numerator bound on an ordinary row along a duplicate-free list of child slots. -/
private lemma updList_zw_ratio_le (hd : 2 ≤ d) (P : DirectedProblem V d)
    {t : ℕ} (w : Word d t) {bs : BareState V} (hbs : P.bareRun w = some bs)
    {b : V → ℝ}
    (hb : SCClkSib.SibAdm d (SCClkRows.extV P (SCGreen.barePath P w))
      (SCForest.exX P (SCGreen.barePath P w)) b)
    {childV : Fin d → V} (hinj : Function.Injective childV)
    (hch : ∀ s : Fin d, childV s ∈ SCClkRows.extV P (SCGreen.barePath P w) ∧ P.GS.Adj bs.cur (childV s))
    (hb_ch : ∀ s : Fin d, b (childV s) = lamc d)
    {u : Fin d → ℝ} (hu : ∀ s : Fin d, 0 ≤ u s ∧ u s ≤ 1)
    (hY : ∀ s : Fin d, |am_ang (SCGen.vacf P.GS b (SCClkRows.extV P (SCGreen.barePath P w)) (childV s)) -
      am_y0 d| ≤ qd d / (8 * (d : ℝ))) :
    ∀ l : List (Fin d), l.Nodup →
      (l.map (fun s => lFac0 d (u s))).prod *
        (SCClock.Zw P.GS (updList b childV u l) (SCClkRows.extV P (SCGreen.barePath P w)) /
          SCClock.Zw P.GS b (SCClkRows.extV P (SCGreen.barePath P w))) ≤
      (l.map (fun s => 1 - u s * i4gf d
          (am_ang (SCGen.vacf P.GS b (SCClkRows.extV P (SCGreen.barePath P w)) (childV s)) - am_y0 d))).prod *
        Real.exp ((l.length : ℝ) * (4 / 3 * ((d : ℝ) * lamc d ^ 2 / qd d) * SCClkSib.sibB P t w)) := by
  let T := SCClkRows.extV P (SCGreen.barePath P w)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hq := qd_pos hd
  have hB_nn : 0 ≤ SCClkSib.sibB P t w := by
    unfold SCClkSib.sibB; rw [hbs]; exact Bsup_nonneg_local P.GS _ _ _
  obtain ⟨_, _, _, _, hgf_lin, _, _⟩ := i4gf_bounds hd
  have hideal_ge : ∀ s : Fin d,
      3 / 4 ≤ 1 - u s * i4gf d (am_ang (SCGen.vacf P.GS b T (childV s)) - am_y0 d) := by
    intro s
    have h1 : |i4gf d (am_ang (SCGen.vacf P.GS b T (childV s)) - am_y0 d)| ≤ 1 / 4 := by
      calc _ ≤ 2 / qd d * (qd d / (8 * (d : ℝ))) :=
            (hgf_lin _).trans (mul_le_mul_of_nonneg_left (hY s) (by positivity))
        _ = 1 / (4 * (d : ℝ)) := by field_simp [hq.ne', hd0.ne']; ring
        _ ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h2 : |u s * i4gf d (am_ang (SCGen.vacf P.GS b T (childV s)) - am_y0 d)| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_nonneg (hu s).1]
      exact (mul_le_mul (hu s).2 h1 (abs_nonneg _) zero_le_one).trans (by norm_num)
    linarith [(abs_le.1 h2).2]
  intro l
  induction l with
  | nil => intro _; simp [updList, div_self (SCClock.Zw_pos (G := P.GS) (fun v => (hb.1 v).1) _).ne']
  | cons s ls ih =>
    intro hnd
    have hs_not : s ∉ ls := (List.nodup_cons.1 hnd).1
    have hls_nd : ls.Nodup := (List.nodup_cons.1 hnd).2
    have hih := ih hls_nd
    set bprev := updList b childV u ls
    have hbprev_adm := updList_sibAdm hd P w hbs hb hch hu ls
    have hbprev_s : bprev (childV s) = lamc d := by
      dsimp only [bprev]
      rw [updList_apply_not_mem b childV u ls (childV s) (fun r hr h => hs_not (hinj h ▸ hr)), hb_ch s]
    have hZprev_pos : 0 < SCClock.Zw P.GS bprev T :=
      SCClock.Zw_pos (G := P.GS) (fun v => (hbprev_adm.1 v).1) T
    have hZb_pos : 0 < SCClock.Zw P.GS b T :=
      SCClock.Zw_pos (G := P.GS) (fun v => (hb.1 v).1) T
    have hstep_eq : lFac0 d (u s) * (SCClock.Zw P.GS (updList b childV u (s :: ls)) T /
        SCClock.Zw P.GS bprev T) =
        1 - u s * (SCClock.hcOcc P.GS bprev T (childV s) - 1 / (d : ℝ)) / qd d := by
      have heq : updList b childV u (s :: ls) =
          Function.update bprev (childV s) (bprev (childV s) * lMult d (u s)) := by
        unfold updList; rw [hbprev_s]
      rw [heq]
      exact zw_tilt_step hd P.GS bprev (fun v => (hbprev_adm.1 v).1) (hch s).1 (hu s).1 (hu s).2
    -- Compare `hcOcc bprev T (childV s)` with `hcOcc b T (childV s)`
    let S : Finset V := ls.toFinset.image childV
    have hS_sub : S ⊆ T := fun v hv => by
      rcases mem_image.1 hv with ⟨r, _, rfl⟩; exact (hch r).1
    have hS_adj : ∀ y ∈ S, P.GS.Adj bs.cur y := fun y hy => by
      rcases mem_image.1 hy with ⟨r, _, rfl⟩; exact (hch r).2
    have hS_not : childV s ∉ S := fun h => by
      rcases mem_image.1 h with ⟨r, hr, heq⟩
      exact hs_not (hinj heq ▸ List.mem_toFinset.1 hr)
    have hagree : ∀ v, v ∉ S → bprev v = b v := fun v hv =>
      updList_apply_not_mem b childV u ls v fun r hr heq =>
        hv (mem_image.2 ⟨r, List.mem_toFinset.2 hr, heq⟩)
    have hpert := hcOcc_children_perturb P hd w hbs hbprev_adm hb S hS_sub hS_adj hagree
      (hch s).1 (hch s).2 hS_not
    have hScard : (S.card : ℝ) ≤ (d : ℝ) := by
      have : S.card ≤ d := by
        calc S.card ≤ ls.toFinset.card := card_image_le
          _ ≤ (univ : Finset (Fin d)).card := card_le_card (subset_univ _)
          _ = d := by simp
      exact_mod_cast this
    -- Rewrite `hcOcc b T (childV s)` using `vacf_from_ang`
    have hvac_bd := SCGen.vacf_bounds (G := P.GS) (fun v => (hb.1 v).1) (fun v => (hb.1 v).2) T (childV s)
    have hvac_pos : 0 < SCGen.vacf P.GS b T (childV s) :=
      lt_of_lt_of_le (by have := lamc_pos hd; positivity) hvac_bd.1
    have h1mz := (vacf_from_ang hd hvac_pos hvac_bd.2).2.1
    have hvac_eq := vacf_eq_one_sub_hcOcc P.GS b (fun v => (hb.1 v).1) (hch s).1
    have hocc_gf : (SCClock.hcOcc P.GS b T (childV s) - 1 / (d : ℝ)) / qd d =
        i4gf d (am_ang (SCGen.vacf P.GS b T (childV s)) - am_y0 d) := by
      unfold i4gf; congr 1; linarith only [h1mz, hvac_eq]
    set ideal := 1 - u s * i4gf d (am_ang (SCGen.vacf P.GS b T (childV s)) - am_y0 d)
    have hideal_pos : 3 / 4 ≤ ideal := hideal_ge s
    have hstep_le : 1 - u s * (SCClock.hcOcc P.GS bprev T (childV s) - 1 / (d : ℝ)) / qd d ≤
        ideal * Real.exp (4 / 3 * ((d : ℝ) * lamc d ^ 2 / qd d) * SCClkSib.sibB P t w) := by
      have hdiff : (1 - u s * (SCClock.hcOcc P.GS bprev T (childV s) - 1 / (d : ℝ)) / qd d) - ideal =
          -(u s * (SCClock.hcOcc P.GS bprev T (childV s) - SCClock.hcOcc P.GS b T (childV s)) / qd d) := by
        dsimp only [ideal]; rw [← hocc_gf]; ring
      have herr : (1 - u s * (SCClock.hcOcc P.GS bprev T (childV s) - 1 / (d : ℝ)) / qd d) ≤
          ideal + ((d : ℝ) * lamc d ^ 2 / qd d) * SCClkSib.sibB P t w := by
        have hab : |u s * (SCClock.hcOcc P.GS bprev T (childV s) - SCClock.hcOcc P.GS b T (childV s)) / qd d| ≤
            ((d : ℝ) * lamc d ^ 2 / qd d) * SCClkSib.sibB P t w := by
          rw [abs_div, abs_of_pos hq, abs_mul, abs_of_nonneg (hu s).1]
          have h1 : u s * |SCClock.hcOcc P.GS bprev T (childV s) - SCClock.hcOcc P.GS b T (childV s)| ≤
              1 * ((d : ℝ) * lamc d ^ 2 * SCClkSib.sibB P t w) :=
            mul_le_mul (hu s).2 (hpert.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hScard (sq_nonneg _)) hB_nn)) (abs_nonneg _) zero_le_one
          rw [one_mul] at h1
          calc _ ≤ ((d : ℝ) * lamc d ^ 2 * SCClkSib.sibB P t w) / qd d :=
                div_le_div_of_nonneg_right h1 hq.le
            _ = ((d : ℝ) * lamc d ^ 2 / qd d) * SCClkSib.sibB P t w := by ring
        have hlo := (abs_le.1 hab).1
        linarith only [hdiff, hlo]
      have hrat_le : ((d : ℝ) * lamc d ^ 2 / qd d) * SCClkSib.sibB P t w ≤
          ideal * (4 / 3 * ((d : ℝ) * lamc d ^ 2 / qd d) * SCClkSib.sibB P t w) := by
        have hnn : 0 ≤ ((d : ℝ) * lamc d ^ 2 / qd d) * SCClkSib.sibB P t w := by positivity
        nlinarith only [hideal_pos, hnn]
      have hexp := Real.add_one_le_exp (4 / 3 * ((d : ℝ) * lamc d ^ 2 / qd d) * SCClkSib.sibB P t w)
      have hmul := mul_le_mul_of_nonneg_left hexp (by linarith : 0 ≤ ideal)
      linarith only [herr, hrat_le, hmul]
    -- Combine step `s` with `hih`
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hsplit : (lFac0 d (u s) * (ls.map (fun r => lFac0 d (u r))).prod) *
        (SCClock.Zw P.GS (updList b childV u (s :: ls)) T / SCClock.Zw P.GS b T) =
        (lFac0 d (u s) * (SCClock.Zw P.GS (updList b childV u (s :: ls)) T / SCClock.Zw P.GS bprev T)) *
        ((ls.map (fun r => lFac0 d (u r))).prod * (SCClock.Zw P.GS bprev T / SCClock.Zw P.GS b T)) := by
      field_simp [hZprev_pos.ne', hZb_pos.ne']
    rw [hsplit, hstep_eq]
    have hlhs2_nn : 0 ≤ (ls.map (fun r => lFac0 d (u r))).prod *
        (SCClock.Zw P.GS bprev T / SCClock.Zw P.GS b T) := by
      refine mul_nonneg (List.prod_nonneg fun x hx => ?_) (div_nonneg hZprev_pos.le hZb_pos.le)
      rcases List.mem_map.1 hx with ⟨r, _, rfl⟩
      exact le_trans zero_le_one (lFac0_bounds hd (hu r).1 (hu r).2).1
    have hprod_le := mul_le_mul hstep_le hih hlhs2_nn (by positivity)
    calc _ ≤ (ideal * Real.exp (4 / 3 * ((d : ℝ) * lamc d ^ 2 / qd d) * SCClkSib.sibB P t w)) *
          ((ls.map (fun r => 1 - u r * i4gf d
              (am_ang (SCGen.vacf P.GS b T (childV r)) - am_y0 d))).prod *
            Real.exp ((ls.length : ℝ) * (4 / 3 * ((d : ℝ) * lamc d ^ 2 / qd d) * SCClkSib.sibB P t w))) := hprod_le
      _ = ideal * (ls.map (fun r => 1 - u r * i4gf d
              (am_ang (SCGen.vacf P.GS b T (childV r)) - am_y0 d))).prod *
            (Real.exp (4 / 3 * ((d : ℝ) * lamc d ^ 2 / qd d) * SCClkSib.sibB P t w) *
              Real.exp ((ls.length : ℝ) * (4 / 3 * ((d : ℝ) * lamc d ^ 2 / qd d) * SCClkSib.sibB P t w))) := by ring
      _ = ideal * (ls.map (fun r => 1 - u r * i4gf d
              (am_ang (SCGen.vacf P.GS b T (childV r)) - am_y0 d))).prod *
            Real.exp (((ls.length : ℝ) + 1) * (4 / 3 * ((d : ℝ) * lamc d ^ 2 / qd d) * SCClkSib.sibB P t w)) := by
          rw [← Real.exp_add]; congr 2; ring

private lemma list_prod_bounds {α : Type*} (f : α → ℝ) {lo : ℝ} (hlo : 0 ≤ lo) :
    ∀ l : List α, (∀ x ∈ l, lo ≤ f x ∧ f x ≤ 1) →
      lo ^ l.length ≤ (l.map f).prod ∧ (l.map f).prod ≤ 1
  | [], _ => by simp
  | x :: xs, h => by
    have hx := h x List.mem_cons_self
    have ih := list_prod_bounds f hlo xs fun y hy => h y (List.mem_cons_of_mem x hy)
    simp only [List.length_cons, pow_succ', List.map_cons, List.prod_cons]
    have hpow0 : 0 ≤ lo ^ xs.length := pow_nonneg hlo _
    exact ⟨mul_le_mul hx.1 ih.1 hpow0 (le_trans hlo hx.1),
      by nlinarith only [hx.1, hx.2, ih.1, ih.2, hlo, hpow0]⟩

private lemma i4L_nonneg (P : DirectedProblem V d) (hd : 2 ≤ d)
    {m t : ℕ} (Qd : Quadrature d m) (x y τ : ℝ)
    (w : Word d t) (ρ : Fin t → Fin m) (ε : Fin t → Fin d → Bool)
    (hlab : ∀ k s, 0 ≤ i4StepLab Qd x y τ w ρ ε k s ∧ i4StepLab Qd x y τ w ρ ε k s ≤ 1) :
    0 ≤ i4L P Qd x y τ w ρ ε := by
  by_cases h : (P.bareRun w).isSome = true
  · exact (i4L_pos P hd Qd x y τ w ρ ε hlab h).le
  · unfold i4L; rw [if_neg h]

private lemma i4_ordinary_Y_small (hd : 2 ≤ d) {C_near : ℝ}
    (hnear : ∀ {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
      {t : ℕ} (w : Word d t) (bs : BareState V),
      P.bareRun w = some bs → 1 ≤ t → ∀ R : ℕ, ¬ P.bareClose (R + 3) w →
      ∀ b₀ : V → ℝ, (∀ u, 0 ≤ b₀ u ∧ b₀ u ≤ lamc d) → b₀ bs.cur = lamc d →
      (∀ u ∈ remV P w, u ≠ bs.cur → b₀ u ≠ lamc d → ∃ p ∈ bs.visited, p ≠ bs.cur ∧ P.GS.Adj p u) →
      |am_ang (SCGen.vacf P.GS b₀ (remV P w) bs.cur) - am_y0 d| ≤ C_near / Real.sqrt ((R : ℝ) + 1))
    {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    {m t : ℕ} (Qd : Quadrature d m) (x y τ : ℝ)
    (w : Word d t) (ρ : Fin t → Fin m) (ε : Fin t → Fin d → Bool)
    {bs : BareState V} (hbs : P.bareRun w = some bs)
    {R : ℕ} (hR1 : 1 ≤ R) (hfar : ¬ P.bareClose (R + 3) w)
    (hlab0 : ∀ k s, 0 ≤ i4StepLab Qd x y τ w ρ ε k s ∧ i4StepLab Qd x y τ w ρ ε k s ≤ 1)
    {childV : Fin d → V}
    (hch_slot : ∀ s : Fin d, P.slots bs.cur bs.pred s = some (childV s))
    (hch_mem_adj : ∀ s : Fin d, childV s ∈ (remV P w).erase bs.cur ∧ P.GS.Adj bs.cur (childV s))
    (hb_ch : ∀ s : Fin d, i4Act P Qd x y τ w ρ ε (childV s) = lamc d) :
    ∀ s : Fin d,
      |am_ang (SCGen.vacf P.GS (i4Act P Qd x y τ w ρ ε) ((remV P w).erase bs.cur) (childV s)) - am_y0 d| ≤
        C_near / Real.sqrt (R : ℝ) := by
  have I := bareRun_inv P w bs hbs
  set T' := (remV P w).erase bs.cur
  set b := i4Act P Qd x y τ w ρ ε
  intro s
  let ws : Word d (t + 1) := ext w (1, s)
  let bss : BareState V := ⟨insert (childV s) bs.visited, childV s, some bs.cur⟩
  have hvS : childV s ∈ P.S := (mem_sdiff.1 (mem_erase.1 (hch_mem_adj s).1).2).1
  have hvnv : childV s ∉ bs.visited := by
    rw [I.visited_eq, mem_insert]; push Not
    exact ⟨(mem_erase.1 (hch_mem_adj s).1).1, (mem_sdiff.1 (mem_erase.1 (hch_mem_adj s).1).2).2⟩
  have hbss : P.bareRun ws = some bss := by
    show P.bareRun (ext w (1, s)) = some bss
    rw [P.bareRun_ext, hbs, Option.bind_some]
    unfold DirectedProblem.bareStep
    simp only [Equiv.Perm.coe_one, id_eq, hch_slot s]
    rw [if_pos ⟨hvS, hvnv⟩]
  have hrem_ws : remV P ws = T' := remV_ext P w (1, s) bs hbs
  have hfar_ws : ¬ P.bareClose ((R - 1) + 3) ws := by
    have hall : AllLive P.bareLiveP (R + 3) t w := not_not.1 hfar
    have e : R + 3 = ((R - 1) + 3) + 1 := by omega
    rw [e] at hall
    exact not_not.2 (hall (1, s)).2
  have hnear_s := hnear P ws bss hbss (by omega) (R - 1) hfar_ws b
    (i4Act_bounds P hd Qd x y τ w ρ ε hlab0) (hb_ch s)
    (fun u hu _ hbne => by
      rw [hrem_ws] at hu
      have hex : ∃ k : Fin t, ∃ s' : Fin d, slotAt P w k s' = some u := by
        by_contra hno; push Not at hno; apply hbne
        unfold b i4Act
        have h1 : ∏ k : Fin t, ∏ s' : Fin d,
            (if slotAt P w k s' = some u then lMult d (i4StepLab Qd x y τ w ρ ε k s') else 1) = 1 :=
          prod_eq_one fun k _ => prod_eq_one fun s' _ => if_neg (hno k s')
        rw [h1, mul_one]
      obtain ⟨k, s', hks⟩ := hex
      obtain ⟨bsk, hbsk, hcurk, _, _, _, _⟩ := I.bareAt_some k
      unfold slotAt at hks; rw [hbsk] at hks
      have hp_piv : bsk.cur ∈ pivSet P w := hcurk ▸ mem_image.2 ⟨k, mem_univ _, rfl⟩
      have hp_vis : bsk.cur ∈ bss.visited := mem_insert_of_mem (I.visited_eq ▸ mem_insert_of_mem hp_piv)
      have hp_ne : bsk.cur ≠ childV s := fun h =>
        (mem_sdiff.1 (mem_erase.1 (hch_mem_adj s).1).2).2 (h ▸ hp_piv)
      exact ⟨bsk.cur, hp_vis, hp_ne, ⟨(P.slot_adj _ _ _ _ hks).1,
        I.visited_sub (I.visited_eq ▸ mem_insert_of_mem hp_piv), (mem_sdiff.1 (mem_erase.1 hu).2).1⟩⟩)
  rw [hrem_ws] at hnear_s
  have hcast : ((R - 1 : ℕ) : ℝ) + 1 = (R : ℝ) := by
    rw [Nat.cast_sub hR1, Nat.cast_one]; ring
  rwa [hcast] at hnear_s

private lemma i4_ordinary_a_small (hd : 2 ≤ d) {C_near : ℝ} (hC_near : 0 ≤ C_near)
    (hnear : ∀ {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
      {t : ℕ} (w : Word d t) (bs : BareState V),
      P.bareRun w = some bs → 1 ≤ t → ∀ R : ℕ, ¬ P.bareClose (R + 3) w →
      ∀ b₀ : V → ℝ, (∀ u, 0 ≤ b₀ u ∧ b₀ u ≤ lamc d) → b₀ bs.cur = lamc d →
      (∀ u ∈ remV P w, u ≠ bs.cur → b₀ u ≠ lamc d → ∃ p ∈ bs.visited, p ≠ bs.cur ∧ P.GS.Adj p u) →
      |am_ang (SCGen.vacf P.GS b₀ (remV P w) bs.cur) - am_y0 d| ≤ C_near / Real.sqrt ((R : ℝ) + 1))
    {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    {m t : ℕ} (Qd : Quadrature d m) (x y τ : ℝ)
    (w : Word d t) (ρ : Fin t → Fin m) (ε : Fin t → Fin d → Bool)
    {bs : BareState V} (hbs : P.bareRun w = some bs) (ht : 1 ≤ t)
    {R : ℕ} (hR1 : 1 ≤ R) (hfar : ¬ P.bareClose (R + 3) w)
    (hlab0 : ∀ k s, 0 ≤ i4StepLab Qd x y τ w ρ ε k s ∧ i4StepLab Qd x y τ w ρ ε k s ≤ 1) :
    |i4Ang P Qd x y τ w ρ ε| ≤ C_near / Real.sqrt (R : ℝ) := by
  have I := bareRun_inv P w bs hbs
  set b := i4Act P Qd x y τ w ρ ε
  set brest := i4RestAct P Qd x y τ w ρ ε
  have ha := hnear P w bs hbs ht R hfar brest (i4RestAct_bounds P hd Qd x y τ w ρ ε hlab0)
    (by unfold brest i4RestAct; rw [hbs]; dsimp only; exact Function.update_self _ _ _)
    (fun u hu hune hbne => by
      have hbu : b u ≠ lamc d := by
        unfold brest i4RestAct at hbne; rw [hbs] at hbne; dsimp only at hbne
        rw [Function.update_of_ne hune] at hbne; exact hbne
      have hex : ∃ k : Fin t, ∃ s : Fin d, slotAt P w k s = some u := by
        by_contra hno; push Not at hno; apply hbu
        unfold b i4Act
        have h1 : ∏ k : Fin t, ∏ s : Fin d,
            (if slotAt P w k s = some u then lMult d (i4StepLab Qd x y τ w ρ ε k s) else 1) = 1 :=
          prod_eq_one fun k _ => prod_eq_one fun s _ => if_neg (hno k s)
        rw [h1, mul_one]
      obtain ⟨k, s, hks⟩ := hex
      obtain ⟨bsk, hbsk, hcurk, _, _, _, _⟩ := I.bareAt_some k
      unfold slotAt at hks; rw [hbsk] at hks
      have hp_piv : bsk.cur ∈ pivSet P w := hcurk ▸ mem_image.2 ⟨k, mem_univ _, rfl⟩
      have hp_vis : bsk.cur ∈ bs.visited := I.visited_eq ▸ mem_insert_of_mem hp_piv
      have hp_ne : bsk.cur ≠ bs.cur := fun h => I.cur_not_piv (h ▸ hp_piv)
      exact ⟨bsk.cur, hp_vis, hp_ne, ⟨(P.slot_adj _ _ _ _ hks).1, I.visited_sub hp_vis,
        (mem_sdiff.1 hu).1⟩⟩)
  unfold i4Ang; rw [hbs]; dsimp only
  have hsq_le : Real.sqrt (R : ℝ) ≤ Real.sqrt ((R : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  exact ha.trans (div_le_div_of_nonneg_left hC_near (Real.sqrt_pos.2 (by positivity)) hsq_le)

private lemma i4_ordinary_a_drift (hd : 2 ≤ d)
    (P : DirectedProblem V d) {m t : ℕ} (Qd : Quadrature d m) (x y τ : ℝ)
    (w : Word d t) (ρ : Fin t → Fin m) (ε : Fin t → Fin d → Bool)
    {bs : BareState V} (hbs : P.bareRun w = some bs)
    (hlab0 : ∀ k s, 0 ≤ i4StepLab Qd x y τ w ρ ε k s ∧ i4StepLab Qd x y τ w ρ ε k s ≤ 1)
    {childV : Fin d → V} (hch_inj : Function.Injective childV)
    (hch_mem_adj : ∀ s : Fin d, childV s ∈ (remV P w).erase bs.cur ∧ P.GS.Adj bs.cur (childV s))
    (hch_cover : ∀ u ∈ (remV P w).erase bs.cur, P.GS.Adj bs.cur u → ∃ s : Fin d, childV s = u) :
    let T' := (remV P w).erase bs.cur
    let Y : Fin d → ℝ := fun s => am_ang (SCGen.vacf P.GS (i4Act P Qd x y τ w ρ ε) T' (childV s)) - am_y0 d
    let mY := (d : ℝ)⁻¹ * ∑ s : Fin d, Y s
    let VY := (d : ℝ)⁻¹ * ∑ s : Fin d, (Y s - mY) ^ 2
    let zmin : ℝ := 1 / (1 + lamc d)
    let zmax : ℝ := 1 / (1 + lamc d * (1 / (1 + lamc d)) ^ d)
    let Lip : ℝ := 1 / (2 * zmin * Real.sqrt (1 - zmax))
    |i4Ang P Qd x y τ w ρ ε + mY| ≤
      Lip * (lamc d * (d : ℝ) ^ 2 * lamc d ^ 2) * SCClkSib.sibB P t w + (d : ℝ) / 2 * VY +
        (d : ℝ) * (2 + 3 * (d : ℝ) + 3 * (d : ℝ) ^ 2) / 6 * |mY| ^ 3 := by
  intro T' Y mY VY zmin zmax Lip
  have hlam := lamc_pos hd
  have hzmin_pos : 0 < zmin := by dsimp only [zmin]; positivity
  have hzmax_lt1 : zmax < 1 := by
    dsimp only [zmax]; rw [div_lt_one (by positivity)]
    have : 0 < lamc d * (1 / (1 + lamc d)) ^ d := by positivity
    linarith
  have hLip_nn : 0 ≤ Lip := by dsimp only [Lip]; positivity
  have I := bareRun_inv P w bs hbs
  have hT'_eq : SCClkRows.extV P (SCGreen.barePath P w) = T' := extV_eq_erase_remV P w bs hbs
  set b := i4Act P Qd x y τ w ρ ε
  set brest := i4RestAct P Qd x y τ w ρ ε
  have hb_adm : SCClkSib.SibAdm d T' (SCForest.exX P (SCGreen.barePath P w)) b := by
    rw [← hT'_eq]; exact i4Act_sibAdm P hd Qd x y τ w ρ ε hlab0 hbs
  let lch : List V := (List.finRange d).map childV
  have hlch_nd : lch.Nodup := (List.nodup_finRange d).map hch_inj
  have hlch_del : T' \ lch.toFinset = delN P.GS (remV P w) bs.cur := by
    ext u
    simp only [mem_sdiff, List.mem_toFinset, lch, List.mem_map, List.mem_finRange, true_and,
      delN, mem_filter, mem_erase, T']
    constructor
    · rintro ⟨hu, hno⟩
      refine ⟨hu, fun hadj => ?_⟩
      obtain ⟨s, rfl⟩ := hch_cover u (mem_erase.2 hu) hadj
      exact hno ⟨s, rfl⟩
    · rintro ⟨hu, hnadj⟩
      refine ⟨hu, ?_⟩
      rintro ⟨s, rfl⟩
      exact hnadj (hch_mem_adj s).2
  have hcur_rem : bs.cur ∈ remV P w :=
    mem_sdiff.2 ⟨I.visited_sub (I.visited_eq ▸ mem_insert_self _ _), I.cur_not_piv⟩
  have hZ_ne : ∀ R ⊆ remV P w, SCGen.Zf P.GS brest R ≠ 0 := fun R _ =>
    (lt_of_lt_of_le one_pos (SCGen.one_le_Zf (fun v => (i4RestAct_bounds P hd Qd x y τ w ρ ε hlab0 v).1) R)).ne'
  have hrec := SCGen.op_rec (G := P.GS) brest hcur_rem lch hlch_del hZ_ne
  have hbrest_cur : brest bs.cur = lamc d := by
    unfold brest i4RestAct; rw [hbs]; dsimp only; exact Function.update_self _ _ _
  rw [hbrest_cur] at hrec
  have hvac_congr : ∀ R ⊆ T', ∀ v, SCGen.vacf P.GS brest R v = SCGen.vacf P.GS b R v := by
    intro R hR v
    unfold SCGen.vacf
    rw [SCGen.Zf_eq_Zw, SCGen.Zf_eq_Zw, SCGen.Zf_eq_Zw, SCGen.Zf_eq_Zw]
    have h1 : SCClock.Zw P.GS brest R = SCClock.Zw P.GS b R :=
      SCClock.Zw_congr fun u hu => by
        have hne : u ≠ bs.cur := (mem_erase.1 (hR hu)).1
        unfold brest i4RestAct; rw [hbs]; dsimp only; exact Function.update_of_ne hne _ _
    have h2 : SCClock.Zw P.GS brest (R.erase v) = SCClock.Zw P.GS b (R.erase v) :=
      SCClock.Zw_congr fun u hu => by
        have hne : u ≠ bs.cur := (mem_erase.1 (hR (erase_subset v R hu))).1
        unfold brest i4RestAct; rw [hbs]; dsimp only; exact Function.update_of_ne hne _ _
    rw [h1, h2]
  have hkids_eq : ((SCGen.kids T' lch).map (fun p => SCGen.vacf P.GS brest p.1 p.2)).prod =
      ((SCGen.kids T' lch).map (fun p => SCGen.vacf P.GS b p.1 p.2)).prod := by
    congr 1; refine List.map_congr_left fun p hp => hvac_congr p.1 (SCGen.mem_kids hp).1 p.2
  rw [hkids_eq] at hrec
  set P_seq := ((SCGen.kids T' lch).map (fun p => SCGen.vacf P.GS b p.1 p.2)).prod
  set P_id := ∏ s : Fin d, SCGen.vacf P.GS b T' (childV s)
  have hPid_list : (lch.map (fun u => SCGen.vacf P.GS b T' u)).prod = P_id := by
    dsimp only [lch, P_id]; rw [List.map_map, ← Fin.prod_univ_def]; rfl
  have hPdiff : |P_seq - P_id| ≤ (d : ℝ) ^ 2 * lamc d ^ 2 * SCClkSib.sibB P t w := by
    have h0 := kids_map_prod_sub_le hd P w hbs (by rwa [hT'_eq]) lch ∅ hlch_nd (empty_subset _)
      (fun y hy => (notMem_empty y hy).elim)
      (fun u hu => by
        rcases List.mem_map.1 hu with ⟨s, _, rfl⟩
        rw [hT'_eq]; exact ⟨(hch_mem_adj s).1, (hch_mem_adj s).2, notMem_empty _⟩)
    simp only [hT'_eq, sdiff_empty, hPid_list, lch, List.length_map, List.length_finRange,
      card_empty, Nat.cast_zero, zero_add] at h0
    have e : (d : ℝ) * (d : ℝ) * lamc d ^ 2 * SCClkSib.sibB P t w =
        (d : ℝ) ^ 2 * lamc d ^ 2 * SCClkSib.sibB P t w := by ring
    linarith only [h0, e]
  set v_true := SCGen.vacf P.GS brest (remV P w) bs.cur
  set v_ideal := 1 / (1 + lamc d * P_id)
  have hv_true_eq : v_true = 1 / (1 + lamc d * P_seq) := by
    rw [← one_div_one_div v_true, hrec]
  have hPseq_bd : (1 / (1 + lamc d)) ^ d ≤ P_seq ∧ P_seq ≤ 1 := by
    have h := list_prod_bounds (fun p : Finset V × V => SCGen.vacf P.GS b p.1 p.2)
      (by positivity : (0 : ℝ) ≤ 1 / (1 + lamc d)) (SCGen.kids T' lch)
      (fun p _ => SCGen.vacf_bounds (G := P.GS) (fun v => (hb_adm.1 v).1) (fun v => (hb_adm.1 v).2) p.1 p.2)
    have hlen : (SCGen.kids T' lch).length = d := by rw [SCGen.length_kids]; simp [lch]
    rwa [hlen] at h
  have hPid_bd : (1 / (1 + lamc d)) ^ d ≤ P_id ∧ P_id ≤ 1 := by
    have hbd1 : ∀ s : Fin d, 1 / (1 + lamc d) ≤ SCGen.vacf P.GS b T' (childV s) ∧
        SCGen.vacf P.GS b T' (childV s) ≤ 1 := fun s =>
      SCGen.vacf_bounds (G := P.GS) (fun v => (hb_adm.1 v).1) (fun v => (hb_adm.1 v).2) T' (childV s)
    constructor
    · calc (1 / (1 + lamc d)) ^ d = ∏ _s : Fin d, (1 / (1 + lamc d)) := by simp
        _ ≤ ∏ s : Fin d, SCGen.vacf P.GS b T' (childV s) :=
            prod_le_prod₀ (fun _ _ => by positivity) (fun s _ => (hbd1 s).1)
    · exact prod_le_one₀ (fun s _ => le_trans (by positivity) (hbd1 s).1) (fun s _ => (hbd1 s).2)
  have hPseq_nn : 0 ≤ P_seq := le_trans (by positivity) hPseq_bd.1
  have hPid_nn : 0 ≤ P_id := le_trans (by positivity) hPid_bd.1
  have hv_true_mem : zmin ≤ v_true ∧ v_true ≤ zmax := by
    rw [hv_true_eq]; dsimp only [zmin, zmax]
    constructor
    · apply one_div_le_one_div_of_le (by nlinarith only [hPseq_nn, hlam]); nlinarith only [hPseq_bd.2, hlam]
    · apply one_div_le_one_div_of_le (by positivity); nlinarith only [hPseq_bd.1, hlam]
  have hv_ideal_mem : zmin ≤ v_ideal ∧ v_ideal ≤ zmax := by
    dsimp only [v_ideal, zmin, zmax]
    constructor
    · apply one_div_le_one_div_of_le (by nlinarith only [hPid_nn, hlam]); nlinarith only [hPid_bd.2, hlam]
    · apply one_div_le_one_div_of_le (by positivity); nlinarith only [hPid_bd.1, hlam]
  have hv_diff : |v_true - v_ideal| ≤ lamc d * |P_seq - P_id| := by
    rw [hv_true_eq]; dsimp only [v_ideal]
    have hd1p : 1 ≤ 1 + lamc d * P_seq := by nlinarith only [hPseq_nn, hlam]
    have hd2p : 1 ≤ 1 + lamc d * P_id := by nlinarith only [hPid_nn, hlam]
    have e : 1 / (1 + lamc d * P_seq) - 1 / (1 + lamc d * P_id) =
        -(lamc d * (P_seq - P_id)) / ((1 + lamc d * P_seq) * (1 + lamc d * P_id)) := by
      field_simp [(by linarith : 1 + lamc d * P_seq ≠ 0), (by linarith : 1 + lamc d * P_id ≠ 0)]; ring
    rw [e, abs_div, abs_neg, abs_mul, abs_of_pos hlam,
      abs_of_pos (by nlinarith only [hd1p, hd2p] : 0 < (1 + lamc d * P_seq) * (1 + lamc d * P_id))]
    exact div_le_self (by positivity) (by nlinarith only [hd1p, hd2p])
  have hang_diff : |am_ang v_true - am_ang v_ideal| ≤
      Lip * (lamc d * (d : ℝ) ^ 2 * lamc d ^ 2) * SCClkSib.sibB P t w := by
    have h1 := am_ang_lip_on hzmin_pos hzmax_lt1 hv_true_mem hv_ideal_mem
    calc |am_ang v_true - am_ang v_ideal| ≤ Lip * |v_true - v_ideal| := h1
      _ ≤ Lip * (lamc d * |P_seq - P_id|) := mul_le_mul_of_nonneg_left hv_diff hLip_nn
      _ ≤ Lip * (lamc d * ((d : ℝ) ^ 2 * lamc d ^ 2 * SCClkSib.sibB P t w)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPdiff hlam.le) hLip_nn
      _ = _ := by ring
  have hideal_amF : am_ang v_ideal = am_F (fun s => am_y0 d + Y s) := by
    dsimp only [v_ideal, P_id]
    have hprod : ∏ s : Fin d, SCGen.vacf P.GS b T' (childV s) =
        ∏ s : Fin d, (1 / Real.cosh (am_y0 d + Y s) ^ 2) :=
      prod_congr rfl fun s _ => by
        have hb1 := SCGen.vacf_bounds (G := P.GS) (fun v => (hb_adm.1 v).1) (fun v => (hb_adm.1 v).2) T' (childV s)
        exact (vacf_from_ang hd (lt_of_lt_of_le hzmin_pos hb1.1) hb1.2).1
    rw [hprod]; exact am_ang_ideal_eq_am_F hd Y
  have ha_eq : i4Ang P Qd x y τ w ρ ε = am_ang v_true - am_y0 d := by unfold i4Ang; rw [hbs]
  rw [ha_eq]
  have hF := am_F_expand hd Y
  have htr : |(am_ang v_true - am_y0 d) + mY| ≤
      |am_ang v_true - am_ang v_ideal| + |(am_F (fun s => am_y0 d + Y s) - am_y0 d) + mY| := by
    rw [← hideal_amF]
    have e : (am_ang v_true - am_y0 d) + mY =
        (am_ang v_true - am_ang v_ideal) + ((am_ang v_ideal - am_y0 d) + mY) := by ring
    rw [e]; exact abs_add_le _ _
  linarith only [htr, hang_diff, hF]

private lemma i4_ordinary_step_a'_perturb (hd : 2 ≤ d)
    (P : DirectedProblem V d) {m t : ℕ} (Qd : Quadrature d m) (x y τ : ℝ)
    (w : Word d t) (ρ : Fin t → Fin m) (ε : Fin t → Fin d → Bool)
    {bs : BareState V} (hbs : P.bareRun w = some bs)
    (hlab0 : ∀ k s, 0 ≤ i4StepLab Qd x y τ w ρ ε k s ∧ i4StepLab Qd x y τ w ρ ε k s ≤ 1)
    {childV : Fin d → V}
    (hch_slot : ∀ s : Fin d, P.slots bs.cur bs.pred s = some (childV s))
    (hch_inj : Function.Injective childV)
    (hch_mem_adj : ∀ s : Fin d, childV s ∈ (remV P w).erase bs.cur ∧ P.GS.Adj bs.cur (childV s))
    (hb_ch : ∀ s : Fin d, i4Act P Qd x y τ w ρ ε (childV s) = lamc d)
    (ℓ : Letter d) (l : Fin m) (εnew : Fin d → Bool)
    (hu : ∀ s : Fin d, 0 ≤ i4m d x + stepXi Qd x y τ (ℓ.1 ℓ.2) l
        (fun r => decide (ℓ.1.symm r < ℓ.2)) εnew s ∧
      i4m d x + stepXi Qd x y τ (ℓ.1 ℓ.2) l
        (fun r => decide (ℓ.1.symm r < ℓ.2)) εnew s ≤ 1) :
    let T' := (remV P w).erase bs.cur
    let zmin : ℝ := 1 / (1 + lamc d)
    let zmax : ℝ := 1 / (1 + lamc d * (1 / (1 + lamc d)) ^ d)
    let Lip : ℝ := 1 / (2 * zmin * Real.sqrt (1 - zmax))
    |i4Ang P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) -
      (am_ang (SCGen.vacf P.GS (i4Act P Qd x y τ w ρ ε) T' (childV (ℓ.1 ℓ.2))) - am_y0 d)| ≤
      Lip * ((d : ℝ) * lamc d ^ 2) * SCClkSib.sibB P t w := by
  intro T' zmin zmax Lip
  have hlam := lamc_pos hd
  have hzmin_pos : 0 < zmin := by dsimp only [zmin]; positivity
  have hzmax_lt1 : zmax < 1 := by
    dsimp only [zmax]; rw [div_lt_one (by positivity)]
    have : 0 < lamc d * (1 / (1 + lamc d)) ^ d := by positivity
    linarith
  have hLip_nn : 0 ≤ Lip := by dsimp only [Lip]; positivity
  have I := bareRun_inv P w bs hbs
  have hT'_eq : SCClkRows.extV P (SCGreen.barePath P w) = T' := extV_eq_erase_remV P w bs hbs
  set b := i4Act P Qd x y τ w ρ ε
  have hb_adm : SCClkSib.SibAdm d T' (SCForest.exX P (SCGreen.barePath P w)) b := by
    rw [← hT'_eq]; exact i4Act_sibAdm P hd Qd x y τ w ρ ε hlab0 hbs
  set c := ℓ.1 ℓ.2
  set u : Fin d → ℝ := fun s => i4m d x + stepXi Qd x y τ c l (fun r => decide (ℓ.1.symm r < ℓ.2)) εnew s
  set bs' : BareState V := ⟨insert (childV c) bs.visited, childV c, some bs.cur⟩
  have hvS : childV c ∈ P.S := (mem_sdiff.1 (mem_erase.1 (hch_mem_adj c).1).2).1
  have hvnv : childV c ∉ bs.visited := by
    rw [I.visited_eq, mem_insert]; push Not
    exact ⟨(mem_erase.1 (hch_mem_adj c).1).1, (mem_sdiff.1 (mem_erase.1 (hch_mem_adj c).1).2).2⟩
  have hbs' : P.bareRun (ext w ℓ) = some bs' := by
    rw [P.bareRun_ext, hbs, Option.bind_some]
    unfold DirectedProblem.bareStep
    simp only [c, hch_slot c]
    rw [if_pos ⟨hvS, hvnv⟩]
  set b' := i4Act P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew)
  have hb'_eq : ∀ v, b' v = updList b childV u (List.finRange d) v := by
    intro v
    have hbfact : b' v = b v * ∏ s : Fin d, if childV s = v then lMult d (u s) else 1 := by
      unfold b' b i4Act
      rw [Fin.prod_univ_castSucc, ← mul_assoc]
      congr 1
      · congr 1
        refine prod_congr rfl fun k _ => prod_congr rfl fun s _ => ?_
        rw [AH.slotAt_castSucc, i4StepLab_castSucc]; simp [ext]
      · refine prod_congr rfl fun s _ => ?_
        unfold slotAt; rw [AH.bareAt_last, i4StepLab_last]; simp [ext, hbs, hch_slot s, u, c]
    rw [hbfact]
    by_cases hv : ∃ s : Fin d, childV s = v
    · obtain ⟨s, rfl⟩ := hv
      rw [updList_apply_mem b hch_inj u (List.finRange d) (List.nodup_finRange d) s (List.mem_finRange s),
        hb_ch s]
      congr 1
      rw [prod_eq_single s]
      · simp
      · intro r _ hrs; rw [if_neg (fun h => hrs (hch_inj h))]
      · intro h; exact absurd (mem_univ s) h
    · push Not at hv
      rw [updList_apply_not_mem b childV u (List.finRange d) v (fun r _ => hv r)]
      have h1 : ∏ s : Fin d, (if childV s = v then lMult d (u s) else 1) = 1 :=
        prod_eq_one fun s _ => if_neg (hv s)
      rw [h1, mul_one]
  have hrem' : remV P (ext w ℓ) = T' := remV_ext P w ℓ bs hbs
  set brest' := Function.update b' (childV c) (lamc d)
  have ha'_eq : i4Ang P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) =
      am_ang (SCGen.vacf P.GS brest' T' (childV c)) - am_y0 d := by
    unfold i4Ang i4RestAct; rw [hbs', hrem']
  rw [ha'_eq, sub_sub_sub_cancel_right]
  have hbrest'_adm : SCClkSib.SibAdm d T' (SCForest.exX P (SCGreen.barePath P w)) brest' := by
    have hb'_adm : SCClkSib.SibAdm d T' (SCForest.exX P (SCGreen.barePath P w)) b' := by
      have := updList_sibAdm hd P w hbs (by rwa [hT'_eq])
        (fun s => by rw [hT'_eq]; exact hch_mem_adj s) hu (List.finRange d)
      rw [hT'_eq] at this
      have hfeq : b' = updList b childV u (List.finRange d) := funext hb'_eq
      rwa [hfeq]
    refine ⟨fun v => ?_, fun v hv hvX => ?_⟩
    · dsimp only [brest']
      by_cases hvc : v = childV c
      · subst hvc; rw [Function.update_self]; exact ⟨hlam.le, le_rfl⟩
      · rw [Function.update_of_ne hvc]; exact hb'_adm.1 v
    · dsimp only [brest']
      by_cases hvc : v = childV c
      · subst hvc; rw [Function.update_self]
      · rw [Function.update_of_ne hvc]; exact hb'_adm.2 v hv hvX
  have hdeg_c : ((T'.erase (childV c)).filter (P.GS.Adj (childV c))).card ≤ d := by
    have hsub : (T'.erase (childV c)).filter (P.GS.Adj (childV c)) ⊆
        (P.GS.neighborFinset (childV c)).erase bs.cur := by
      intro v hv
      rw [mem_filter, mem_erase] at hv
      rw [mem_erase, SimpleGraph.mem_neighborFinset]
      exact ⟨(mem_erase.1 hv.1.2).1, hv.2⟩
    have hc := card_le_card hsub
    rw [card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).2 (hch_mem_adj c).2.symm),
      SimpleGraph.card_neighborFinset_eq_degree] at hc
    have hdeg := P.GS_degree_le (childV c)
    omega
  have hv1_mem : zmin ≤ SCGen.vacf P.GS brest' T' (childV c) ∧
      SCGen.vacf P.GS brest' T' (childV c) ≤ zmax :=
    ⟨(SCGen.vacf_bounds (G := P.GS) (fun v => (hbrest'_adm.1 v).1) (fun v => (hbrest'_adm.1 v).2) T' (childV c)).1,
      vacf_le_zmax hd P.GS brest' (fun v => (hbrest'_adm.1 v).1) (fun v => (hbrest'_adm.1 v).2)
        (hch_mem_adj c).1 (Function.update_self _ _ _) hdeg_c⟩
  have hv2_mem : zmin ≤ SCGen.vacf P.GS b T' (childV c) ∧
      SCGen.vacf P.GS b T' (childV c) ≤ zmax :=
    ⟨(SCGen.vacf_bounds (G := P.GS) (fun v => (hb_adm.1 v).1) (fun v => (hb_adm.1 v).2) T' (childV c)).1,
      vacf_le_zmax hd P.GS b (fun v => (hb_adm.1 v).1) (fun v => (hb_adm.1 v).2)
        (hch_mem_adj c).1 (hb_ch c) hdeg_c⟩
  have hlip := am_ang_lip_on hzmin_pos hzmax_lt1 hv1_mem hv2_mem
  let S : Finset V := (univ.erase c).image childV
  have hS_sub : S ⊆ T' := fun v hv => by rcases mem_image.1 hv with ⟨r, _, rfl⟩; exact (hch_mem_adj r).1
  have hS_adj : ∀ v ∈ S, P.GS.Adj bs.cur v := fun v hv => by rcases mem_image.1 hv with ⟨r, _, rfl⟩; exact (hch_mem_adj r).2
  have hS_not : childV c ∉ S := fun h => by
    rcases mem_image.1 h with ⟨r, hr, heq⟩; exact (mem_erase.1 hr).1 (hch_inj heq)
  have hagree : ∀ v, v ∉ S → brest' v = b v := fun v hv => by
    dsimp only [brest']
    by_cases hvc : v = childV c
    · subst hvc; rw [Function.update_self, hb_ch c]
    · rw [Function.update_of_ne hvc, hb'_eq v]
      refine updList_apply_not_mem b childV u (List.finRange d) v fun r _ heq => ?_
      have hrc : r ≠ c := fun h => hvc (heq ▸ h ▸ rfl)
      exact hv (mem_image.2 ⟨r, mem_erase.2 ⟨hrc, mem_univ r⟩, heq⟩)
  have hocc_pert := hcOcc_children_perturb P hd w hbs
    (by rwa [hT'_eq]) (by rwa [hT'_eq]) S (by rwa [hT'_eq]) hS_adj hagree
    (by rw [hT'_eq]; exact (hch_mem_adj c).1) (hch_mem_adj c).2 hS_not
  rw [hT'_eq] at hocc_pert
  have hvac_pert : |SCGen.vacf P.GS brest' T' (childV c) - SCGen.vacf P.GS b T' (childV c)| ≤
      (d : ℝ) * lamc d ^ 2 * SCClkSib.sibB P t w := by
    rw [vacf_eq_one_sub_hcOcc P.GS brest' (fun v => (hbrest'_adm.1 v).1) (hch_mem_adj c).1,
      vacf_eq_one_sub_hcOcc P.GS b (fun v => (hb_adm.1 v).1) (hch_mem_adj c).1]
    have e : (1 - SCClock.hcOcc P.GS brest' T' (childV c)) - (1 - SCClock.hcOcc P.GS b T' (childV c)) =
        -(SCClock.hcOcc P.GS brest' T' (childV c) - SCClock.hcOcc P.GS b T' (childV c)) := by ring
    rw [e, abs_neg]
    have hScard : (S.card : ℝ) ≤ (d : ℝ) := by
      have : S.card ≤ d := by
        calc S.card ≤ (univ.erase c).card := card_image_le
          _ ≤ (univ : Finset (Fin d)).card := card_le_card (erase_subset _ _)
          _ = d := by simp
      exact_mod_cast this
    have hBnn : 0 ≤ SCClkSib.sibB P t w := by unfold SCClkSib.sibB; rw [hbs]; exact Bsup_nonneg_local P.GS _ _ _
    exact hocc_pert.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hScard (sq_nonneg _)) hBnn)
  calc |am_ang (SCGen.vacf P.GS brest' T' (childV c)) - am_ang (SCGen.vacf P.GS b T' (childV c))|
      ≤ Lip * |SCGen.vacf P.GS brest' T' (childV c) - SCGen.vacf P.GS b T' (childV c)| := hlip
    _ ≤ Lip * ((d : ℝ) * lamc d ^ 2 * SCClkSib.sibB P t w) := mul_le_mul_of_nonneg_left hvac_pert hLip_nn
    _ = _ := by ring

private lemma i4_ordinary_step_L_ratio (hd : 2 ≤ d)
    (P : DirectedProblem V d) {m t : ℕ} (Qd : Quadrature d m) (x y τ : ℝ)
    (w : Word d t) (ρ : Fin t → Fin m) (ε : Fin t → Fin d → Bool)
    {bs : BareState V} (hbs : P.bareRun w = some bs)
    (hlab0 : ∀ k s, 0 ≤ i4StepLab Qd x y τ w ρ ε k s ∧ i4StepLab Qd x y τ w ρ ε k s ≤ 1)
    (hm0 : 0 ≤ i4m d x) (hm1 : i4m d x ≤ 1)
    {childV : Fin d → V}
    (hch_slot : ∀ s : Fin d, P.slots bs.cur bs.pred s = some (childV s))
    (hch_inj : Function.Injective childV)
    (hch_mem_adj : ∀ s : Fin d, childV s ∈ (remV P w).erase bs.cur ∧ P.GS.Adj bs.cur (childV s))
    (hch_cover : ∀ u ∈ (remV P w).erase bs.cur, P.GS.Adj bs.cur u → ∃ s : Fin d, childV s = u)
    (hb_ch : ∀ s : Fin d, i4Act P Qd x y τ w ρ ε (childV s) = lamc d)
    (hCrem_eq : (∏ k : Fin t, ∏ s : Fin d,
        if slotAt P w k s = some bs.cur then lFac0 d (i4StepLab Qd x y τ w ρ ε k s) else 1) =
        lFac0 d (i4m d x))
    (hb_cur_eq : i4Act P Qd x y τ w ρ ε bs.cur = lamc d * lMult d (i4m d x))
    (hY_small : ∀ s : Fin d,
      |am_ang (SCGen.vacf P.GS (i4Act P Qd x y τ w ρ ε) ((remV P w).erase bs.cur) (childV s)) - am_y0 d| ≤
        qd d / (8 * (d : ℝ)))
    (ℓ : Letter d) (l : Fin m) (εnew : Fin d → Bool)
    (hu : ∀ s : Fin d, 0 ≤ i4m d x + stepXi Qd x y τ (ℓ.1 ℓ.2) l
        (fun r => decide (ℓ.1.symm r < ℓ.2)) εnew s ∧
      i4m d x + stepXi Qd x y τ (ℓ.1 ℓ.2) l
        (fun r => decide (ℓ.1.symm r < ℓ.2)) εnew s ≤ 1) :
    let T' := (remV P w).erase bs.cur
    let Y : Fin d → ℝ := fun s => am_ang (SCGen.vacf P.GS (i4Act P Qd x y τ w ρ ε) T' (childV s)) - am_y0 d
    let C_rat : ℝ := lamc d * (d : ℝ) ^ 2 * lamc d ^ 2 +
        (d : ℝ) * (4 / 3 * ((d : ℝ) * lamc d ^ 2 / qd d))
    i4L P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) ≤
      i4L P Qd x y τ w ρ ε * i4Rmean d (i4m d x) Y *
        (∏ s : Fin d, (1 - stepXi Qd x y τ (ℓ.1 ℓ.2) l
          (fun r => decide (ℓ.1.symm r < ℓ.2)) εnew s * i4Alpha d (i4m d x) (Y s))) *
        Real.exp (C_rat * SCClkSib.sibB P t w) := by
  intro T' Y C_rat
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hlam := lamc_pos hd
  have hq := qd_pos hd
  have hzmin_pos : (0 : ℝ) < 1 / (1 + lamc d) := by positivity
  have I := bareRun_inv P w bs hbs
  have hT'_eq : SCClkRows.extV P (SCGreen.barePath P w) = T' := extV_eq_erase_remV P w bs hbs
  set b := i4Act P Qd x y τ w ρ ε
  have hb_adm : SCClkSib.SibAdm d T' (SCForest.exX P (SCGreen.barePath P w)) b := by
    rw [← hT'_eq]; exact i4Act_sibAdm P hd Qd x y τ w ρ ε hlab0 hbs
  set c := ℓ.1 ℓ.2
  set u : Fin d → ℝ := fun s => i4m d x + stepXi Qd x y τ c l (fun r => decide (ℓ.1.symm r < ℓ.2)) εnew s
  set bs' : BareState V := ⟨insert (childV c) bs.visited, childV c, some bs.cur⟩
  have hvS : childV c ∈ P.S := (mem_sdiff.1 (mem_erase.1 (hch_mem_adj c).1).2).1
  have hvnv : childV c ∉ bs.visited := by
    rw [I.visited_eq, mem_insert]; push Not
    exact ⟨(mem_erase.1 (hch_mem_adj c).1).1, (mem_sdiff.1 (mem_erase.1 (hch_mem_adj c).1).2).2⟩
  have hbs' : P.bareRun (ext w ℓ) = some bs' := by
    rw [P.bareRun_ext, hbs, Option.bind_some]
    unfold DirectedProblem.bareStep
    simp only [c, hch_slot c]
    rw [if_pos ⟨hvS, hvnv⟩]
  have hlab_ext : ∀ k s, 0 ≤ i4StepLab Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) k s ∧
      i4StepLab Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) k s ≤ 1 := by
    intro k s; refine Fin.lastCases ?_ (fun k' => ?_) k
    · rw [i4StepLab_last]; exact hu s
    · rw [i4StepLab_castSucc]; exact hlab0 k' s
  set b' := i4Act P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew)
  have hb'_eq : ∀ v, b' v = updList b childV u (List.finRange d) v := by
    intro v
    have hbfact : b' v = b v * ∏ s : Fin d, if childV s = v then lMult d (u s) else 1 := by
      unfold b' b i4Act
      rw [Fin.prod_univ_castSucc, ← mul_assoc]
      congr 1
      · congr 1
        refine prod_congr rfl fun k _ => prod_congr rfl fun s _ => ?_
        rw [AH.slotAt_castSucc, i4StepLab_castSucc]; simp [ext]
      · refine prod_congr rfl fun s _ => ?_
        unfold slotAt; rw [AH.bareAt_last, i4StepLab_last]; simp [ext, hbs, hch_slot s, u, c]
    rw [hbfact]
    by_cases hv : ∃ s : Fin d, childV s = v
    · obtain ⟨s, rfl⟩ := hv
      rw [updList_apply_mem b hch_inj u (List.finRange d) (List.nodup_finRange d) s (List.mem_finRange s),
        hb_ch s]
      congr 1
      rw [prod_eq_single s]
      · simp
      · intro r _ hrs; rw [if_neg (fun h => hrs (hch_inj h))]
      · intro h; exact absurd (mem_univ s) h
    · push Not at hv
      rw [updList_apply_not_mem b childV u (List.finRange d) v (fun r _ => hv r)]
      have h1 : ∏ s : Fin d, (if childV s = v then lMult d (u s) else 1) = 1 :=
        prod_eq_one fun s _ => if_neg (hv s)
      rw [h1, mul_one]
  rw [i4L_step_eq P hd Qd x y τ w ℓ ρ l ε εnew hlab_ext hbs hbs']
  have hLpos := i4L_pos P hd Qd x y τ w ρ ε hlab0 (by simp [hbs])
  have hEnew_univ : univ.filter (fun s : Fin d => ∃ v ∈ T', P.slots bs.cur bs.pred s = some v) = univ := by
    ext s; simp only [mem_filter, mem_univ, true_and, iff_true]
    exact ⟨childV s, (hch_mem_adj s).1, hch_slot s⟩
  rw [hEnew_univ, hCrem_eq]
  let lch : List V := (List.finRange d).map childV
  have hlch_nd : lch.Nodup := (List.nodup_finRange d).map hch_inj
  have hlch_del : T' \ lch.toFinset = delN P.GS (remV P w) bs.cur := by
    ext v
    simp only [mem_sdiff, List.mem_toFinset, lch, List.mem_map, List.mem_finRange, true_and,
      delN, mem_filter, mem_erase, T']
    constructor
    · rintro ⟨hv, hno⟩
      refine ⟨hv, fun hadj => ?_⟩
      obtain ⟨s, rfl⟩ := hch_cover v (mem_erase.2 hv) hadj
      exact hno ⟨s, rfl⟩
    · rintro ⟨hv, hnadj⟩
      refine ⟨hv, ?_⟩
      rintro ⟨s, rfl⟩
      exact hnadj (hch_mem_adj s).2
  have hcur_rem : bs.cur ∈ remV P w :=
    mem_sdiff.2 ⟨I.visited_sub (I.visited_eq ▸ mem_insert_self _ _), I.cur_not_piv⟩
  have hZb_ne : ∀ R ⊆ remV P w, SCGen.Zf P.GS b R ≠ 0 := fun R _ =>
    (lt_of_lt_of_le one_pos (SCGen.one_le_Zf (fun v => (i4Act_bounds P hd Qd x y τ w ρ ε hlab0 v).1) R)).ne'
  have hrec_b := SCGen.op_rec (G := P.GS) b hcur_rem lch hlch_del hZb_ne
  rw [hb_cur_eq] at hrec_b
  set P_seq := ((SCGen.kids T' lch).map (fun p => SCGen.vacf P.GS b p.1 p.2)).prod
  set P_id := ∏ s : Fin d, SCGen.vacf P.GS b T' (childV s)
  have hPid_list : (lch.map (fun v => SCGen.vacf P.GS b T' v)).prod = P_id := by
    dsimp only [lch, P_id]; rw [List.map_map, ← Fin.prod_univ_def]; rfl
  have hPdiff : |P_seq - P_id| ≤ (d : ℝ) ^ 2 * lamc d ^ 2 * SCClkSib.sibB P t w := by
    have h0 := kids_map_prod_sub_le hd P w hbs (by rwa [hT'_eq]) lch ∅ hlch_nd (empty_subset _)
      (fun v hv => (notMem_empty v hv).elim)
      (fun v hv => by
        rcases List.mem_map.1 hv with ⟨s, _, rfl⟩
        rw [hT'_eq]; exact ⟨(hch_mem_adj s).1, (hch_mem_adj s).2, notMem_empty _⟩)
    simp only [hT'_eq, sdiff_empty, hPid_list, lch, List.length_map, List.length_finRange,
      card_empty, Nat.cast_zero, zero_add] at h0
    have e : (d : ℝ) * (d : ℝ) * lamc d ^ 2 * SCClkSib.sibB P t w =
        (d : ℝ) ^ 2 * lamc d ^ 2 * SCClkSib.sibB P t w := by ring
    linarith only [h0, e]
  have hvac_b_eq : SCGen.vacf P.GS b (remV P w) bs.cur =
      1 / (1 + lamc d * lMult d (i4m d x) * P_seq) := by
    rw [← one_div_one_div (SCGen.vacf P.GS b (remV P w) bs.cur), hrec_b]
  have hPseq_nn : 0 ≤ P_seq := List.prod_nonneg fun z hz => by
    rcases List.mem_map.1 hz with ⟨p, _, rfl⟩
    exact le_trans hzmin_pos.le (SCGen.vacf_bounds (G := P.GS)
      (fun v => (hb_adm.1 v).1) (fun v => (hb_adm.1 v).2) p.1 p.2).1
  have hPid_nn : 0 ≤ P_id := prod_nonneg fun s _ => le_trans hzmin_pos.le
    (SCGen.vacf_bounds (G := P.GS) (fun v => (hb_adm.1 v).1) (fun v => (hb_adm.1 v).2) T' (childV s)).1
  have hlm_bd := lMult_bounds hd hm0 hm1
  have hden_seq_ge1 : 1 ≤ 1 + lamc d * lMult d (i4m d x) * P_seq := by
    have : 0 ≤ lamc d * lMult d (i4m d x) * P_seq := mul_nonneg (mul_nonneg hlam.le hlm_bd.1) hPseq_nn
    linarith
  have hden_id_ge1 : 1 ≤ 1 + lamc d * lMult d (i4m d x) * P_id := by
    have : 0 ≤ lamc d * lMult d (i4m d x) * P_id := mul_nonneg (mul_nonneg hlam.le hlm_bd.1) hPid_nn
    linarith
  have hvac_le : SCGen.vacf P.GS b (remV P w) bs.cur ≤
      (1 / (1 + lamc d * lMult d (i4m d x) * P_id)) *
        Real.exp (lamc d * (d : ℝ) ^ 2 * lamc d ^ 2 * SCClkSib.sibB P t w) := by
    rw [hvac_b_eq]
    have hnum_le : 1 + lamc d * lMult d (i4m d x) * P_id ≤
        (1 + lamc d * lMult d (i4m d x) * P_seq) *
          (1 + lamc d * (d : ℝ) ^ 2 * lamc d ^ 2 * SCClkSib.sibB P t w) := by
      have hdiff_le : lamc d * lMult d (i4m d x) * (P_id - P_seq) ≤
          lamc d * (d : ℝ) ^ 2 * lamc d ^ 2 * SCClkSib.sibB P t w := by
        have h1 : P_id - P_seq ≤ |P_seq - P_id| := by rw [abs_sub_comm]; exact le_abs_self _
        have h2 : lamc d * lMult d (i4m d x) * (P_id - P_seq) ≤ lamc d * 1 * |P_seq - P_id| := by
          by_cases hp : 0 ≤ P_id - P_seq
          · exact mul_le_mul (mul_le_mul_of_nonneg_left hlm_bd.2 hlam.le) h1 hp (by linarith)
          · have : lamc d * lMult d (i4m d x) * (P_id - P_seq) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hlam.le hlm_bd.1) (le_of_not_ge hp)
            exact this.trans (by positivity)
        have h3 := mul_le_mul_of_nonneg_left hPdiff hlam.le
        linarith only [h2, h3]
      have hnn : 0 ≤ lamc d * (d : ℝ) ^ 2 * lamc d ^ 2 * SCClkSib.sibB P t w := by
        have : 0 ≤ SCClkSib.sibB P t w := by unfold SCClkSib.sibB; rw [hbs]; exact Bsup_nonneg_local P.GS _ _ _
        positivity
      nlinarith only [hdiff_le, hden_seq_ge1, hnn]
    have hexp : 1 + lamc d * (d : ℝ) ^ 2 * lamc d ^ 2 * SCClkSib.sibB P t w ≤
        Real.exp (lamc d * (d : ℝ) ^ 2 * lamc d ^ 2 * SCClkSib.sibB P t w) := by
      linarith only [Real.add_one_le_exp (lamc d * (d : ℝ) ^ 2 * lamc d ^ 2 * SCClkSib.sibB P t w)]
    have h2 := hnum_le.trans (mul_le_mul_of_nonneg_left hexp (by linarith))
    rw [one_div_mul_eq_div, div_le_div_iff₀ (by linarith) (by linarith)]
    linarith only [h2]
  have hPid_gf : P_id = qd d ^ d * ∏ s : Fin d, (1 - i4gf d (Y s)) := by
    dsimp only [P_id]
    have hqd : qd d ^ d = ∏ _s : Fin d, qd d := by simp
    rw [hqd, ← Finset.prod_mul_distrib]
    refine prod_congr rfl fun s _ => ?_
    have hb1 := SCGen.vacf_bounds (G := P.GS) (fun v => (hb_adm.1 v).1) (fun v => (hb_adm.1 v).2) T' (childV s)
    exact (vacf_from_ang hd (lt_of_lt_of_le hzmin_pos hb1.1) hb1.2).2.2
  have hden_eq : (qd d)⁻¹ / lFac0 d (i4m d x) * (1 / (1 + lamc d * lMult d (i4m d x) * P_id)) =
      1 / (1 + ((1 - i4m d x) / (d : ℝ)) * ((∏ s : Fin d, (1 - i4gf d (Y s))) - 1)) := by
    rw [hPid_gf]
    have hfac_pos : 0 < lFac0 d (i4m d x) := lt_of_lt_of_le zero_lt_one (lFac0_bounds hd hm0 hm1).1
    have hlm : lFac0 d (i4m d x) * lMult d (i4m d x) = 1 - i4m d x := by
      unfold lMult; exact mul_div_cancel₀ _ hfac_pos.ne'
    have hlq : lamc d * qd d ^ d = 1 / ((d : ℝ) - 1) := lamc_mul_qd_pow hd
    have hprod_eq : qd d * lFac0 d (i4m d x) *
        (1 + lamc d * lMult d (i4m d x) * (qd d ^ d * ∏ s : Fin d, (1 - i4gf d (Y s)))) =
        1 + ((1 - i4m d x) / (d : ℝ)) * ((∏ s : Fin d, (1 - i4gf d (Y s))) - 1) := by
      have h1 : qd d * lFac0 d (i4m d x) = 1 - (1 - i4m d x) / (d : ℝ) := by
        unfold qd lFac0; field_simp [hd0.ne', hd1.ne']; ring
      have h2 : qd d * lFac0 d (i4m d x) * (lamc d * lMult d (i4m d x) * qd d ^ d) =
          (1 - i4m d x) / (d : ℝ) := by
        calc qd d * lFac0 d (i4m d x) * (lamc d * lMult d (i4m d x) * qd d ^ d)
            = qd d * (lFac0 d (i4m d x) * lMult d (i4m d x)) * (lamc d * qd d ^ d) := by ring
          _ = qd d * (1 - i4m d x) * (1 / ((d : ℝ) - 1)) := by rw [hlm, hlq]
          _ = (1 - i4m d x) / (d : ℝ) := by unfold qd; field_simp [hd0.ne', hd1.ne']
      calc qd d * lFac0 d (i4m d x) *
              (1 + lamc d * lMult d (i4m d x) * (qd d ^ d * ∏ s : Fin d, (1 - i4gf d (Y s))))
          = qd d * lFac0 d (i4m d x) +
              (qd d * lFac0 d (i4m d x) * (lamc d * lMult d (i4m d x) * qd d ^ d)) *
                ∏ s : Fin d, (1 - i4gf d (Y s)) := by ring
        _ = (1 - (1 - i4m d x) / (d : ℝ)) +
              ((1 - i4m d x) / (d : ℝ)) * ∏ s : Fin d, (1 - i4gf d (Y s)) := by rw [h2, h1]
        _ = 1 + ((1 - i4m d x) / (d : ℝ)) * ((∏ s : Fin d, (1 - i4gf d (Y s))) - 1) := by ring
    have hd1ne : 1 + lamc d * lMult d (i4m d x) * (qd d ^ d * ∏ s : Fin d, (1 - i4gf d (Y s))) ≠ 0 := by
      rw [← hPid_gf]; linarith
    rw [← hprod_eq]
    field_simp [hq.ne', hfac_pos.ne', hd1ne]
  have hnum_le := updList_zw_ratio_le hd P w hbs (by rwa [hT'_eq]) hch_inj
    (fun s => by rw [hT'_eq]; exact hch_mem_adj s) hb_ch hu
    (fun s => by rw [hT'_eq]; exact hY_small s) (List.finRange d) (List.nodup_finRange d)
  rw [hT'_eq] at hnum_le
  have hZw_eq : SCClock.Zw P.GS (updList b childV u (List.finRange d)) T' = SCClock.Zw P.GS b' T' :=
    SCClock.Zw_congr fun v _ => (hb'_eq v).symm
  rw [hZw_eq] at hnum_le
  have hprod_lfac : ((List.finRange d).map (fun s => lFac0 d (u s))).prod = ∏ s : Fin d, lFac0 d (u s) := by
    rw [← Fin.prod_univ_def]
  have hprod_ideal : ((List.finRange d).map (fun s => 1 - u s * i4gf d (Y s))).prod =
      (∏ s : Fin d, (1 - i4m d x * i4gf d (Y s))) *
        ∏ s : Fin d, (1 - stepXi Qd x y τ c l (fun r => decide (ℓ.1.symm r < ℓ.2)) εnew s *
          i4Alpha d (i4m d x) (Y s)) := by
    rw [← Fin.prod_univ_def, ← Finset.prod_mul_distrib]
    refine prod_congr rfl fun s _ => ?_
    have hgf_s : |i4gf d (Y s)| ≤ 1 / 4 := by
      obtain ⟨_, _, _, _, hgf_lin, _, _⟩ := i4gf_bounds hd
      calc |i4gf d (Y s)| ≤ 2 / qd d * (qd d / (8 * (d : ℝ))) :=
            (hgf_lin _).trans (mul_le_mul_of_nonneg_left (hY_small s) (by positivity))
        _ = 1 / (4 * (d : ℝ)) := by field_simp [hq.ne', hd0.ne']; ring
        _ ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hden_ne : 1 - i4m d x * i4gf d (Y s) ≠ 0 := by
      have : |i4m d x * i4gf d (Y s)| ≤ 1 / 4 := by
        rw [abs_mul, abs_of_nonneg hm0]; nlinarith [abs_nonneg (i4gf d (Y s))]
      linarith [(abs_le.1 this).2]
    dsimp only [u]; unfold i4Alpha
    field_simp [hden_ne]; ring
  rw [hprod_lfac, hprod_ideal, List.length_finRange] at hnum_le
  have hfac_pos : 0 < lFac0 d (i4m d x) := lt_of_lt_of_le zero_lt_one (lFac0_bounds hd hm0 hm1).1
  have hpart1 : (qd d)⁻¹ / lFac0 d (i4m d x) * SCGen.vacf P.GS b (remV P w) bs.cur ≤
      (1 / (1 + ((1 - i4m d x) / (d : ℝ)) * ((∏ s : Fin d, (1 - i4gf d (Y s))) - 1))) *
        Real.exp (lamc d * (d : ℝ) ^ 2 * lamc d ^ 2 * SCClkSib.sibB P t w) := by
    have hm := mul_le_mul_of_nonneg_left hvac_le (by positivity : 0 ≤ (qd d)⁻¹ / lFac0 d (i4m d x))
    rw [← mul_assoc, hden_eq] at hm
    exact hm
  have hnum_nn : 0 ≤ (∏ s : Fin d, lFac0 d (u s)) * (SCClock.Zw P.GS b' T' / SCClock.Zw P.GS b T') :=
    mul_nonneg (prod_nonneg fun s _ => le_trans zero_le_one (lFac0_bounds hd (hu s).1 (hu s).2).1)
      (div_nonneg (SCClock.Zw_pos (G := P.GS) (fun v => (i4Act_bounds P hd Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) hlab_ext v).1) _).le
        (SCClock.Zw_pos (G := P.GS) (fun v => (hb_adm.1 v).1) _).le)
  have hpart1_nn : 0 ≤ (1 / (1 + ((1 - i4m d x) / (d : ℝ)) * ((∏ s : Fin d, (1 - i4gf d (Y s))) - 1))) *
      Real.exp (lamc d * (d : ℝ) ^ 2 * lamc d ^ 2 * SCClkSib.sibB P t w) := by
    rw [← hden_eq]; positivity
  have hcomb := mul_le_mul hpart1 hnum_le hnum_nn hpart1_nn
  have hcomb2 : (qd d)⁻¹ / lFac0 d (i4m d x) * SCGen.vacf P.GS b (remV P w) bs.cur *
      (∏ s : Fin d, lFac0 d (u s)) * (SCClock.Zw P.GS b' T' / SCClock.Zw P.GS b T') ≤
      i4Rmean d (i4m d x) Y *
        (∏ s : Fin d, (1 - stepXi Qd x y τ c l (fun r => decide (ℓ.1.symm r < ℓ.2)) εnew s *
          i4Alpha d (i4m d x) (Y s))) *
        Real.exp (C_rat * SCClkSib.sibB P t w) := by
    calc _ = ((qd d)⁻¹ / lFac0 d (i4m d x) * SCGen.vacf P.GS b (remV P w) bs.cur) *
            ((∏ s : Fin d, lFac0 d (u s)) * (SCClock.Zw P.GS b' T' / SCClock.Zw P.GS b T')) := by ring
      _ ≤ _ := hcomb
      _ = i4Rmean d (i4m d x) Y *
            (∏ s : Fin d, (1 - stepXi Qd x y τ c l (fun r => decide (ℓ.1.symm r < ℓ.2)) εnew s *
              i4Alpha d (i4m d x) (Y s))) *
            Real.exp (C_rat * SCClkSib.sibB P t w) := by
          unfold i4Rmean
          have hexp_mul : Real.exp (lamc d * (d : ℝ) ^ 2 * lamc d ^ 2 * SCClkSib.sibB P t w) *
              Real.exp ((d : ℝ) * (4 / 3 * ((d : ℝ) * lamc d ^ 2 / qd d) * SCClkSib.sibB P t w)) =
              Real.exp (C_rat * SCClkSib.sibB P t w) := by
            rw [← Real.exp_add]; congr 1; dsimp only [C_rat]; ring
          calc _ = (1 / (1 + (1 - i4m d x) / (d : ℝ) * ((∏ i : Fin d, (1 - i4gf d (Y i))) - 1)) *
                ((∏ s : Fin d, (1 - i4m d x * i4gf d (Y s))) *
                  ∏ s : Fin d, (1 - stepXi Qd x y τ c l (fun r => decide (ℓ.1.symm r < ℓ.2)) εnew s *
                    i4Alpha d (i4m d x) (Y s)))) *
                (Real.exp (lamc d * (d : ℝ) ^ 2 * lamc d ^ 2 * SCClkSib.sibB P t w) *
                  Real.exp ((d : ℝ) * (4 / 3 * ((d : ℝ) * lamc d ^ 2 / qd d) * SCClkSib.sibB P t w))) := by ring
            _ = _ := by rw [hexp_mul]; ring
  have hmul := mul_le_mul_of_nonneg_left hcomb2 hLpos.le
  simpa only [mul_assoc] using hmul

/-- All ordinary-step bounds combined on one row `w` (`1 ≤ t`, `¬ P.bareClose (R + 3) w`, `R ≥ 1`):
angle smallness for `a` and `Y_s`, perturbation of `a + mY` and `a' - Y_c`, and the step ratio
bound `L_{t+1} / L_t ≤ R_mean(m, Y) · ∏(1 - ξ_s α(Y_s)) · exp(C_rat B*)`. -/
private lemma i4_ordinary_step_all (hd : 2 ≤ d) :
    ∃ C_near C_aB C_a' C_rat : ℝ,
      0 ≤ C_near ∧ 0 ≤ C_aB ∧ 0 ≤ C_a' ∧ 0 ≤ C_rat ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
        {m t : ℕ} (Qd : Quadrature d m) (x y τ : ℝ)
        (w : Word d t) (ρ : Fin t → Fin m) (ε : Fin t → Fin d → Bool)
        {bs : BareState V}, P.bareRun w = some bs → 1 ≤ t →
        ∀ (R : ℕ), 1 ≤ R → ¬ P.bareClose (R + 3) w →
        (∀ k s, 0 ≤ i4StepLab Qd x y τ w ρ ε k s ∧ i4StepLab Qd x y τ w ρ ε k s ≤ 1) →
        0 ≤ i4m d x → i4m d x ≤ 1 →
        C_near / Real.sqrt (R : ℝ) ≤ qd d / (8 * (d : ℝ)) →
        ∃ (_childV : Fin d → V) (Y : Fin d → ℝ),
          let mY := (d : ℝ)⁻¹ * ∑ s : Fin d, Y s
          let VY := (d : ℝ)⁻¹ * ∑ s : Fin d, (Y s - mY) ^ 2
          |i4Ang P Qd x y τ w ρ ε| ≤ C_near / Real.sqrt (R : ℝ) ∧
          (∀ s : Fin d, |Y s| ≤ C_near / Real.sqrt (R : ℝ)) ∧
          |i4Ang P Qd x y τ w ρ ε + mY| ≤
            C_aB * SCClkSib.sibB P t w + (d : ℝ) / 2 * VY +
              (d : ℝ) * (2 + 3 * (d : ℝ) + 3 * (d : ℝ) ^ 2) / 6 * |mY| ^ 3 ∧
          ∀ (ℓ : Letter d) (l : Fin m) (εnew : Fin d → Bool),
            (∀ s : Fin d, 0 ≤ i4m d x + stepXi Qd x y τ (ℓ.1 ℓ.2) l
                (fun r => decide (ℓ.1.symm r < ℓ.2)) εnew s ∧
              i4m d x + stepXi Qd x y τ (ℓ.1 ℓ.2) l
                (fun r => decide (ℓ.1.symm r < ℓ.2)) εnew s ≤ 1) →
            |i4Ang P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) - Y (ℓ.1 ℓ.2)| ≤
              C_a' * SCClkSib.sibB P t w ∧
            i4L P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) ≤
              i4L P Qd x y τ w ρ ε *
                i4Rmean d (i4m d x) Y *
                (∏ s : Fin d, (1 - stepXi Qd x y τ (ℓ.1 ℓ.2) l
                  (fun r => decide (ℓ.1.symm r < ℓ.2)) εnew s * i4Alpha d (i4m d x) (Y s))) *
                Real.exp (C_rat * SCClkSib.sibB P t w) := by
  have hlam := lamc_pos hd
  have hq := qd_pos hd
  obtain ⟨C_near, hC_near, hnear⟩ := bare_op_near hd
  set zmin : ℝ := 1 / (1 + lamc d)
  set zmax : ℝ := 1 / (1 + lamc d * (1 / (1 + lamc d)) ^ d)
  set Lip : ℝ := 1 / (2 * zmin * Real.sqrt (1 - zmax))
  set C_aB : ℝ := Lip * (lamc d * (d : ℝ) ^ 2 * lamc d ^ 2)
  set C_a' : ℝ := Lip * ((d : ℝ) * lamc d ^ 2)
  set C_rat : ℝ := lamc d * (d : ℝ) ^ 2 * lamc d ^ 2 +
      (d : ℝ) * (4 / 3 * ((d : ℝ) * lamc d ^ 2 / qd d))
  refine ⟨C_near, C_aB, C_a', C_rat, hC_near, by positivity, by positivity, by positivity, ?_⟩
  intro V _ _ P m t Qd x y τ w ρ ε bs hbs ht R hR1 hfar hlab0 hm0 hm1 hRsmall
  obtain ⟨childV, hch_slot, hch_inj, hch_mem_adj, hch_cover, hb_ch, hCrem_eq, hb_cur_eq⟩ :=
    i4_ordinary_geom P Qd x y τ w ρ ε hbs ht (by omega : 3 ≤ R + 3) hfar
  set Y : Fin d → ℝ := fun s =>
    am_ang (SCGen.vacf P.GS (i4Act P Qd x y τ w ρ ε) ((remV P w).erase bs.cur) (childV s)) - am_y0 d
  have hY_sm := i4_ordinary_Y_small hd hnear P Qd x y τ w ρ ε hbs hR1 hfar hlab0 hch_slot hch_mem_adj hb_ch
  refine ⟨childV, Y,
    i4_ordinary_a_small hd hC_near hnear P Qd x y τ w ρ ε hbs ht hR1 hfar hlab0,
    hY_sm,
    i4_ordinary_a_drift hd P Qd x y τ w ρ ε hbs hlab0 hch_inj hch_mem_adj hch_cover,
    fun ℓ l εnew hu =>
      ⟨i4_ordinary_step_a'_perturb hd P Qd x y τ w ρ ε hbs hlab0 hch_slot hch_inj hch_mem_adj hb_ch ℓ l εnew hu,
       i4_ordinary_step_L_ratio hd P Qd x y τ w ρ ε hbs hlab0 hm0 hm1 hch_slot hch_inj hch_mem_adj
         hch_cover hb_ch hCrem_eq hb_cur_eq (fun s => (hY_sm s).trans hRsmall) ℓ l εnew hu⟩⟩

end OrdinaryStep

/-! ## §7. Compensator `T(a)` and the one-step conditional expectation bound -/

section Compensator

/-- Scalar compensator `T(a) = exp(-3 L(m) a / 2 - K a²)`. -/
private def i4T (d : ℕ) (mval K a : ℝ) : ℝ :=
  Real.exp (-(3 / 2) * i4Lcoef d mval * a - K * a ^ 2)

private lemma i4Lcoef_abs_le (hd : 2 ≤ d) {mval : ℝ} (hm0 : 0 ≤ mval) (hm1 : mval ≤ 1) :
    |i4Lcoef d mval| ≤ 2 * ((d : ℝ) + 1) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hc1_nn : 0 ≤ i4c1 d := by unfold i4c1; positivity
  have hc1_le : i4c1 d ≤ 2 := by
    unfold i4c1
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    rw [div_le_iff₀ (by positivity)]; linarith
  unfold i4Lcoef
  rw [abs_mul, abs_of_nonneg hc1_nn]
  have h1 : |1 - ((d : ℝ) + 1) * mval| ≤ (d : ℝ) + 1 := by
    rw [abs_le]; constructor <;> nlinarith
  calc |1 - ((d : ℝ) + 1) * mval| * i4c1 d ≤ ((d : ℝ) + 1) * 2 :=
        mul_le_mul h1 hc1_le hc1_nn (by positivity)
    _ = 2 * ((d : ℝ) + 1) := by ring

private lemma i4T_bounds (hd : 2 ≤ d) {mval K a : ℝ} (hm0 : 0 ≤ mval) (hm1 : mval ≤ 1)
    (hK : 0 ≤ K) (ha : |a| ≤ am_A0 d) :
    Real.exp (-(3 * ((d : ℝ) + 1) * am_A0 d + K * am_A0 d ^ 2)) ≤ i4T d mval K a ∧
    i4T d mval K a ≤ Real.exp (3 * ((d : ℝ) + 1) * am_A0 d + K * am_A0 d ^ 2) := by
  have hL := i4Lcoef_abs_le hd hm0 hm1
  have hA0 : 0 ≤ am_A0 d := (cs_A0_pos hd).le
  have h1 : |-(3 / 2) * i4Lcoef d mval * a| ≤ 3 * ((d : ℝ) + 1) * am_A0 d := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    calc 3 / 2 * |i4Lcoef d mval| * |a| ≤ 3 / 2 * (2 * ((d : ℝ) + 1)) * am_A0 d := by gcongr
      _ = 3 * ((d : ℝ) + 1) * am_A0 d := by ring
  have h2 : K * a ^ 2 ≤ K * am_A0 d ^ 2 := by
    have ha2 : a ^ 2 ≤ am_A0 d ^ 2 := by rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
    exact mul_le_mul_of_nonneg_left ha2 hK
  have h20 : 0 ≤ K * a ^ 2 := mul_nonneg hK (sq_nonneg a)
  have e1 := abs_le.1 h1
  unfold i4T
  exact ⟨Real.exp_le_exp.2 (by linarith), Real.exp_le_exp.2 (by linarith)⟩

/-- Uniform child average of `T(Y_c)`: variance minimality absorbs `K` with a `K`-free constant `C_φ`. -/
private lemma i4T_avg_bound (hd : 2 ≤ d) {mval K : ℝ} (hm0 : 0 ≤ mval) (hm1 : mval ≤ 1)
    (hK : 0 ≤ K) (Y : Fin d → ℝ)
    (hKY : ∀ c : Fin d, K * |Y c| ≤ 1)
    (hY : ∀ c : Fin d, (3 * ((d : ℝ) + 1) + 2) * (2 * |Y c|) + 4 * |Y c| ≤ 1) :
    let mY := (d : ℝ)⁻¹ * ∑ c : Fin d, Y c
    let VY := (d : ℝ)⁻¹ * ∑ c : Fin d, (Y c - mY) ^ 2
    (d : ℝ)⁻¹ * ∑ c : Fin d, i4T d mval K (Y c) ≤
      Real.exp (-(3 / 2) * i4Lcoef d mval * mY - K * mY ^ 2 -
        (K - (3 * ((d : ℝ) + 1) + 2) ^ 2) * VY) := by
  intro mY VY
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hL := i4Lcoef_abs_le hd hm0 hm1
  set φ : Fin d → ℝ := fun c => -(3 / 2) * i4Lcoef d mval * Y c - K * Y c ^ 2
  set μφ : ℝ := (d : ℝ)⁻¹ * ∑ c : Fin d, φ c
  have hsum_sq : (d : ℝ)⁻¹ * ∑ c : Fin d, Y c ^ 2 = mY ^ 2 + VY := by
    dsimp only [VY]
    have e : ∑ c : Fin d, (Y c - mY) ^ 2 = (∑ c : Fin d, Y c ^ 2) - 2 * mY * (∑ c : Fin d, Y c) +
        (d : ℝ) * mY ^ 2 := by
      have : ∀ c : Fin d, (Y c - mY) ^ 2 = Y c ^ 2 - 2 * mY * Y c + mY ^ 2 := fun c => by ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [e]
    have hsm : ∑ c : Fin d, Y c = (d : ℝ) * mY := by dsimp only [mY]; field_simp [hd0.ne']
    rw [hsm]; field_simp [hd0.ne']; ring
  have hμφ_eq : μφ = -(3 / 2) * i4Lcoef d mval * mY - K * (mY ^ 2 + VY) := by
    dsimp only [μφ, φ]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have e1 : (d : ℝ)⁻¹ * (-(3 / 2) * i4Lcoef d mval * ∑ c : Fin d, Y c - K * ∑ c : Fin d, Y c ^ 2) =
        -(3 / 2) * i4Lcoef d mval * ((d : ℝ)⁻¹ * ∑ c : Fin d, Y c) - K * ((d : ℝ)⁻¹ * ∑ c : Fin d, Y c ^ 2) := by ring
    rw [e1, hsum_sq]
  set φm : ℝ := -(3 / 2) * i4Lcoef d mval * mY - K * mY ^ 2
  have hKmY : K * |mY| ≤ 1 := by
    dsimp only [mY]
    rw [abs_mul, abs_of_pos (inv_pos.2 hd0)]
    calc K * ((d : ℝ)⁻¹ * |∑ c : Fin d, Y c|)
        ≤ K * ((d : ℝ)⁻¹ * ∑ c : Fin d, |Y c|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (inv_pos.2 hd0).le) hK
      _ = (d : ℝ)⁻¹ * ∑ c : Fin d, K * |Y c| := by rw [← Finset.mul_sum]; ring
      _ ≤ (d : ℝ)⁻¹ * ∑ _c : Fin d, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun c _ => hKY c) (inv_pos.2 hd0).le
      _ = 1 := by simp [inv_mul_cancel₀ hd0.ne']
  have hlip_c : ∀ c : Fin d, |φ c - φm| ≤ (3 * ((d : ℝ) + 1) + 2) * |Y c - mY| := by
    intro c
    have e : φ c - φm = (-(3 / 2) * i4Lcoef d mval - K * (Y c + mY)) * (Y c - mY) := by
      dsimp only [φ, φm]; ring
    rw [e, abs_mul]
    have h1 : |-(3 / 2) * i4Lcoef d mval| ≤ 3 * ((d : ℝ) + 1) := by
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]; linarith
    have h2 : |K * (Y c + mY)| ≤ 2 := by
      rw [abs_mul, abs_of_nonneg hK]
      have := mul_le_mul_of_nonneg_left (abs_add_le (Y c) mY) hK
      linarith only [this, hKY c, hKmY]
    have h3 : |-(3 / 2) * i4Lcoef d mval - K * (Y c + mY)| ≤ 3 * ((d : ℝ) + 1) + 2 :=
      (abs_sub _ _).trans (add_le_add h1 h2)
    exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
  have hmaxY : ∃ M : ℝ, (∀ c : Fin d, |Y c| ≤ M) ∧ K * M ≤ 1 ∧
      (3 * ((d : ℝ) + 1) + 2) * (2 * M) + 4 * M ≤ 1 := by
    have hne : (univ : Finset (Fin d)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
    obtain ⟨c0, _, hc0⟩ := Finset.exists_max_image univ (fun c : Fin d => |Y c|) hne
    exact ⟨|Y c0|, fun c => hc0 c (mem_univ c), hKY c0, hY c0⟩
  obtain ⟨M, hM_ge, hKM, hM1⟩ := hmaxY
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM_ge ⟨0, by omega⟩)
  have hmY_M : |mY| ≤ M := by
    dsimp only [mY]
    rw [abs_mul, abs_of_pos (inv_pos.2 hd0)]
    calc (d : ℝ)⁻¹ * |∑ c : Fin d, Y c| ≤ (d : ℝ)⁻¹ * ∑ c : Fin d, |Y c| :=
          mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (inv_pos.2 hd0).le
      _ ≤ (d : ℝ)⁻¹ * ∑ _c : Fin d, M := mul_le_mul_of_nonneg_left (sum_le_sum fun c _ => hM_ge c) (inv_pos.2 hd0).le
      _ = M := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hd0.ne']
  have hKVY : K * VY ≤ 4 * M := by
    have hVY_le : VY ≤ 4 * M ^ 2 := by
      dsimp only [VY]
      calc (d : ℝ)⁻¹ * ∑ c : Fin d, (Y c - mY) ^ 2
          ≤ (d : ℝ)⁻¹ * ∑ _c : Fin d, (2 * M) ^ 2 := mul_le_mul_of_nonneg_left (sum_le_sum fun c _ => by
              rw [← sq_abs]
              have h1 : |Y c - mY| ≤ 2 * M := (abs_sub _ _).trans (by linarith [hM_ge c, hmY_M])
              exact pow_le_pow_left₀ (abs_nonneg _) h1 2) (inv_pos.2 hd0).le
        _ = 4 * M ^ 2 := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hd0.ne']; ring
    calc K * VY ≤ K * (4 * M ^ 2) := mul_le_mul_of_nonneg_left hVY_le hK
      _ = 4 * (K * M) * M := by ring
      _ ≤ 4 * 1 * M := by nlinarith only [hKM, hM0]
      _ = 4 * M := by ring
  have hΔ_le1 : ∀ c : Fin d, |φ c - μφ| ≤ 1 := fun c => by
    have e : φ c - μφ = (φ c - φm) + K * VY := by rw [hμφ_eq]; dsimp only [φm]; ring
    rw [e]
    have h1 : |φ c - φm| ≤ (3 * ((d : ℝ) + 1) + 2) * (2 * M) :=
      (hlip_c c).trans (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith [hM_ge c, hmY_M])) (by positivity))
    have h2 : |K * VY| = K * VY := abs_of_nonneg (mul_nonneg hK (mul_nonneg (inv_pos.2 hd0).le (sum_nonneg fun _ _ => sq_nonneg _)))
    exact (abs_add_le _ _).trans (by linarith only [h1, h2, hKVY, hM1])
  have hexp_avg : (d : ℝ)⁻¹ * ∑ c : Fin d, Real.exp (φ c - μφ) ≤
      1 + (d : ℝ)⁻¹ * ∑ c : Fin d, (φ c - μφ) ^ 2 := by
    have hpt : ∀ c : Fin d, Real.exp (φ c - μφ) ≤ 1 + (φ c - μφ) + (φ c - μφ) ^ 2 := fun c => by
      have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (hΔ_le1 c))).2
      linarith only [this]
    have hsum0 : ∑ c : Fin d, (φ c - μφ) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [μφ]; field_simp [hd0.ne']; ring
    calc (d : ℝ)⁻¹ * ∑ c : Fin d, Real.exp (φ c - μφ)
        ≤ (d : ℝ)⁻¹ * ∑ c : Fin d, (1 + (φ c - μφ) + (φ c - μφ) ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun c _ => hpt c) (inv_pos.2 hd0).le
      _ = (d : ℝ)⁻¹ * ((d : ℝ) + (∑ c : Fin d, (φ c - μφ)) + ∑ c : Fin d, (φ c - μφ) ^ 2) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      _ = 1 + (d : ℝ)⁻¹ * ∑ c : Fin d, (φ c - μφ) ^ 2 := by
          rw [hsum0, add_zero, mul_add, inv_mul_cancel₀ hd0.ne']
  have hvar_min : (d : ℝ)⁻¹ * ∑ c : Fin d, (φ c - μφ) ^ 2 ≤ (3 * ((d : ℝ) + 1) + 2) ^ 2 * VY := by
    have hmin : ∑ c : Fin d, (φ c - μφ) ^ 2 ≤ ∑ c : Fin d, (φ c - φm) ^ 2 := by
      have e : ∑ c : Fin d, (φ c - φm) ^ 2 = (∑ c : Fin d, (φ c - μφ) ^ 2) +
          2 * (μφ - φm) * (∑ c : Fin d, (φ c - μφ)) + (d : ℝ) * (μφ - φm) ^ 2 := by
        have : ∀ c : Fin d, (φ c - φm) ^ 2 = (φ c - μφ) ^ 2 + 2 * (μφ - φm) * (φ c - μφ) + (μφ - φm) ^ 2 :=
          fun c => by ring
        simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      have hsum0 : ∑ c : Fin d, (φ c - μφ) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp only [μφ]; field_simp [hd0.ne']; ring
      rw [e, hsum0, mul_zero, add_zero]
      linarith [mul_nonneg hd0.le (sq_nonneg (μφ - φm))]
    calc (d : ℝ)⁻¹ * ∑ c : Fin d, (φ c - μφ) ^ 2
        ≤ (d : ℝ)⁻¹ * ∑ c : Fin d, (φ c - φm) ^ 2 := mul_le_mul_of_nonneg_left hmin (inv_pos.2 hd0).le
      _ ≤ (d : ℝ)⁻¹ * ∑ c : Fin d, ((3 * ((d : ℝ) + 1) + 2) * |Y c - mY|) ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun c _ => by
            rw [← sq_abs (φ c - φm)]; exact pow_le_pow_left₀ (abs_nonneg _) (hlip_c c) 2) (inv_pos.2 hd0).le
      _ = (3 * ((d : ℝ) + 1) + 2) ^ 2 * VY := by
          dsimp only [VY]
          simp_rw [mul_pow, sq_abs, ← Finset.mul_sum]; ring
  have hfactor : (d : ℝ)⁻¹ * ∑ c : Fin d, i4T d mval K (Y c) =
      Real.exp μφ * ((d : ℝ)⁻¹ * ∑ c : Fin d, Real.exp (φ c - μφ)) := by
    calc (d : ℝ)⁻¹ * ∑ c : Fin d, i4T d mval K (Y c)
        = (d : ℝ)⁻¹ * ∑ c : Fin d, (Real.exp μφ * Real.exp (φ c - μφ)) := by
            congr 1; refine sum_congr rfl fun c _ => ?_
            unfold i4T; rw [← Real.exp_add]; congr 1; dsimp only [φ]; ring
      _ = Real.exp μφ * ((d : ℝ)⁻¹ * ∑ c : Fin d, Real.exp (φ c - μφ)) := by
            rw [← Finset.mul_sum]; ring
  rw [hfactor]
  calc Real.exp μφ * ((d : ℝ)⁻¹ * ∑ c : Fin d, Real.exp (φ c - μφ))
      ≤ Real.exp μφ * (1 + (3 * ((d : ℝ) + 1) + 2) ^ 2 * VY) :=
        mul_le_mul_of_nonneg_left (hexp_avg.trans (by linarith only [hvar_min])) (Real.exp_pos _).le
    _ ≤ Real.exp μφ * Real.exp ((3 * ((d : ℝ) + 1) + 2) ^ 2 * VY) :=
        mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp ((3 * ((d : ℝ) + 1) + 2) ^ 2 * VY)]) (Real.exp_pos _).le
    _ = Real.exp (-(3 / 2) * i4Lcoef d mval * mY - K * mY ^ 2 -
          (K - (3 * ((d : ℝ) + 1) + 2) ^ 2) * VY) := by
        rw [← Real.exp_add, hμφ_eq]; congr 1; ring

/-- Exceptional-row crude one-step bound for `i4L^3 * i4T`. -/
private lemma i4_one_step_exc (hd : 2 ≤ d) {K : ℝ} (hK : 0 ≤ K)
    {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    {m t : ℕ} (Qd : Quadrature d m) (x y τ : ℝ)
    (hm0 : 0 ≤ i4m d x) (hm1 : i4m d x ≤ 1)
    (w : Word d t) (ρ : Fin t → Fin m) (ε : Fin t → Fin d → Bool)
    {bs : BareState V} (hbs : P.bareRun w = some bs)
    (hlab_w : ∀ k s, 0 ≤ i4StepLab Qd x y τ w ρ ε k s ∧ i4StepLab Qd x y τ w ρ ε k s ≤ 1)
    (hu_all : ∀ (c : Fin d) (l : Fin m) (M εnew : Fin d → Bool) (s : Fin d),
      0 ≤ i4m d x + stepXi Qd x y τ c l M εnew s ∧ i4m d x + stepXi Qd x y τ c l M εnew s ≤ 1) :
    let C_exc : ℝ := 3 * ((d : ℝ) + 1) * Real.log ((qd d)⁻¹) +
        2 * (3 * ((d : ℝ) + 1) * am_A0 d + K * am_A0 d ^ 2)
    ∑ ℓ : Letter d, ∑ l : Fin m, ∑ εnew : Fin d → Bool,
      mass d 1 * Qd.post (ℓ.2 : ℕ) l * ((2 : ℝ)⁻¹) ^ d *
        (i4L P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) ^ 3 *
          i4T d (i4m d x) K (i4Ang P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew))) ≤
      (i4L P Qd x y τ w ρ ε ^ 3 * i4T d (i4m d x) K (i4Ang P Qd x y τ w ρ ε)) *
        Real.exp C_exc := by
  intro C_exc
  have hq := qd_pos hd
  have hpt : ∀ (ℓ : Letter d) (l : Fin m) (εnew : Fin d → Bool),
      i4L P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) ^ 3 *
        i4T d (i4m d x) K (i4Ang P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew)) ≤
      (i4L P Qd x y τ w ρ ε ^ 3 * i4T d (i4m d x) K (i4Ang P Qd x y τ w ρ ε)) *
        Real.exp C_exc := by
    intro ℓ l εnew
    have hlab_ext : ∀ k s, 0 ≤ i4StepLab Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) k s ∧
        i4StepLab Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) k s ≤ 1 := by
      intro k s; refine Fin.lastCases ?_ (fun k' => ?_) k
      · rw [i4StepLab_last]; exact hu_all _ _ _ _ _
      · rw [i4StepLab_castSucc]; exact hlab_w k' s
    have hL_le := i4L_step_le_global P hd Qd x y τ w ℓ ρ l ε εnew hlab_ext hbs
    have hL_nn := i4L_nonneg P hd Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) hlab_ext
    have hL3 : i4L P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) ^ 3 ≤
        ((qd d)⁻¹ ^ (d + 1)) ^ 3 * i4L P Qd x y τ w ρ ε ^ 3 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hL_nn hL_le 3
    have hT1 := (i4T_bounds hd hm0 hm1 hK
      (i4Ang_abs_le P hd Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) hlab_ext)).2
    have hT0 := (i4T_bounds hd hm0 hm1 hK (i4Ang_abs_le P hd Qd x y τ w ρ ε hlab_w)).1
    have hT_rat : i4T d (i4m d x) K (i4Ang P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew)) ≤
        i4T d (i4m d x) K (i4Ang P Qd x y τ w ρ ε) *
          Real.exp (2 * (3 * ((d : ℝ) + 1) * am_A0 d + K * am_A0 d ^ 2)) := by
      set B := 3 * ((d : ℝ) + 1) * am_A0 d + K * am_A0 d ^ 2
      calc _ ≤ Real.exp B := hT1
        _ = Real.exp (-B) * Real.exp (2 * B) := by rw [← Real.exp_add]; ring_nf
        _ ≤ i4T d (i4m d x) K (i4Ang P Qd x y τ w ρ ε) * Real.exp (2 * B) :=
            mul_le_mul_of_nonneg_right hT0 (Real.exp_pos _).le
    have hq3_eq : ((qd d)⁻¹ ^ (d + 1)) ^ 3 = Real.exp (3 * ((d : ℝ) + 1) * Real.log ((qd d)⁻¹)) := by
      rw [← pow_mul, ← Real.exp_log (pow_pos (inv_pos.2 hq) _), Real.log_pow]
      congr 1; push_cast; ring
    rw [hq3_eq] at hL3
    have hL_nn0 := i4L_nonneg P hd Qd x y τ w ρ ε hlab_w
    have hmul := mul_le_mul hL3 hT_rat (by unfold i4T; exact (Real.exp_pos _).le)
      (mul_nonneg (Real.exp_pos _).le (pow_nonneg hL_nn0 3))
    calc _ ≤ _ := hmul
      _ = (i4L P Qd x y τ w ρ ε ^ 3 * i4T d (i4m d x) K (i4Ang P Qd x y τ w ρ ε)) *
            Real.exp C_exc := by
          dsimp only [C_exc]; rw [Real.exp_add]; ring
  have hWsum : ∑ ℓ : Letter d, ∑ l : Fin m, ∑ _εnew : Fin d → Bool,
      mass d 1 * Qd.post (ℓ.2 : ℕ) l * ((2 : ℝ)⁻¹) ^ d = 1 := by
    have h1 : ∀ (ℓ : Letter d) (l : Fin m),
        ∑ _εnew : Fin d → Bool, mass d 1 * Qd.post (ℓ.2 : ℕ) l * ((2 : ℝ)⁻¹) ^ d =
        mass d 1 * Qd.post (ℓ.2 : ℕ) l := fun ℓ l => by
      rw [Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
      have h2p : ((2 ^ d : ℕ) : ℝ) * ((2 : ℝ)⁻¹) ^ d = 1 := by push_cast; rw [← mul_pow]; norm_num
      calc ((2 ^ d : ℕ) : ℝ) * (mass d 1 * Qd.post (ℓ.2 : ℕ) l * ((2 : ℝ)⁻¹) ^ d)
          = (mass d 1 * Qd.post (ℓ.2 : ℕ) l) * (((2 ^ d : ℕ) : ℝ) * ((2 : ℝ)⁻¹) ^ d) := by ring
        _ = mass d 1 * Qd.post (ℓ.2 : ℕ) l := by rw [h2p, mul_one]
    simp_rw [h1, ← Finset.mul_sum]
    have h2 : ∀ ℓ : Letter d, ∑ l : Fin m, Qd.post (ℓ.2 : ℕ) l = 1 := fun ℓ =>
      Qd.post_sum (by omega) (by have := ℓ.2.isLt; omega)
    simp_rw [h2]
    rw [Finset.sum_const, card_univ, nsmul_eq_mul, mul_one]
    have hcard : Fintype.card (Letter d) = d.factorial * d := by
      unfold Letter; rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]
    rw [hcard]; unfold mass; rw [pow_one]; push_cast
    have hne : (d.factorial : ℝ) * (d : ℝ) ≠ 0 := by positivity
    field_simp [hne]
  calc ∑ ℓ : Letter d, ∑ l : Fin m, ∑ εnew : Fin d → Bool,
        mass d 1 * Qd.post (ℓ.2 : ℕ) l * ((2 : ℝ)⁻¹) ^ d *
          (i4L P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) ^ 3 *
            i4T d (i4m d x) K (i4Ang P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew)))
      ≤ ∑ ℓ : Letter d, ∑ l : Fin m, ∑ _εnew : Fin d → Bool,
          mass d 1 * Qd.post (ℓ.2 : ℕ) l * ((2 : ℝ)⁻¹) ^ d *
            ((i4L P Qd x y τ w ρ ε ^ 3 * i4T d (i4m d x) K (i4Ang P Qd x y τ w ρ ε)) *
              Real.exp C_exc) :=
        sum_le_sum fun ℓ _ => sum_le_sum fun l _ => sum_le_sum fun εnew _ =>
          mul_le_mul_of_nonneg_left (hpt ℓ l εnew)
            (mul_nonneg (mul_nonneg (by unfold mass; positivity) (Qd.post_nonneg _ _)) (by positivity))
    _ = (∑ ℓ : Letter d, ∑ l : Fin m, ∑ _εnew : Fin d → Bool,
          mass d 1 * Qd.post (ℓ.2 : ℕ) l * ((2 : ℝ)⁻¹) ^ d) *
          ((i4L P Qd x y τ w ρ ε ^ 3 * i4T d (i4m d x) K (i4Ang P Qd x y τ w ρ ε)) *
            Real.exp C_exc) := by
        rw [Finset.sum_mul]; refine sum_congr rfl fun ℓ _ => ?_
        rw [Finset.sum_mul]; refine sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul]
    _ = (i4L P Qd x y τ w ρ ε ^ 3 * i4T d (i4m d x) K (i4Ang P Qd x y τ w ρ ε)) *
          Real.exp C_exc := by rw [hWsum, one_mul]

/-- Ordinary-row supermartingale step bound for `i4L^3 * i4T`. -/
private lemma i4_one_step_ord (hd : 2 ≤ d)
    {C_mean C_Vn C_Mn C_aB C_a' C_rat K δ_small : ℝ}
    (hC_mean : 0 ≤ C_mean) (_hC_Vn : 0 ≤ C_Vn) (hC_Mn : 0 ≤ C_Mn)
    (_hC_aB : 0 ≤ C_aB) (_hC_a' : 0 ≤ C_a') (_hC_rat : 0 ≤ C_rat) (hK_pos : 0 < K)
    (hK_def : K = 3 * C_mean + C_Vn + (3 * ((d : ℝ) + 1) + 2) ^ 2 +
        (3 * ((d : ℝ) + 1) + 2) * ((d : ℝ) / 2) + 1)
    (_hδ1 : δ_small ≤ qd d / (128 * (d : ℝ)))
    (hδ2 : δ_small ≤ 1 / K)
    (hδ3 : δ_small ≤ 1 / (2 * (3 * ((d : ℝ) + 1) + 2) + 4))
    (hδ4 : δ_small ≤ (i4c1 d ^ 2 / 8) / (3 * C_mean + C_Mn +
        (3 * ((d : ℝ) + 1) + 2) * ((d : ℝ) * (2 + 3 * (d : ℝ) + 3 * (d : ℝ) ^ 2) / 6) + 1))
    {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    {m t : ℕ} (Qd : Quadrature d m) (x y τ : ℝ)
    (_hx1 : -1 / 4 ≤ x) (_hx2 : x ≤ 5 / 4) (_hy : |y| ≤ 1 / 4) (_hτ1 : 0 ≤ τ) (_hτ2 : τ ≤ 1 / 4)
    (hm0 : 0 ≤ i4m d x) (hm1 : i4m d x ≤ 1)
    (hcrit : 1 / 6 ≤ i4Q d (i4m d x) + i4B d x y τ - 3 * i4V0 d x y τ)
    (w : Word d t) (ρ : Fin t → Fin m) (ε : Fin t → Fin d → Bool)
    {bs : BareState V} (hbs : P.bareRun w = some bs)
    (hlab_w : ∀ k s, 0 ≤ i4StepLab Qd x y τ w ρ ε k s ∧ i4StepLab Qd x y τ w ρ ε k s ≤ 1)
    (hu_all : ∀ (c : Fin d) (l : Fin m) (M εnew : Fin d → Bool) (s : Fin d),
      0 ≤ i4m d x + stepXi Qd x y τ c l M εnew s ∧ i4m d x + stepXi Qd x y τ c l M εnew s ≤ 1)
    (Y : Fin d → ℝ)
    (ha_δ : |i4Ang P Qd x y τ w ρ ε| ≤ δ_small)
    (hY_δ : ∀ s : Fin d, |Y s| ≤ δ_small)
    (ha_pert : |i4Ang P Qd x y τ w ρ ε + (d : ℝ)⁻¹ * ∑ s : Fin d, Y s| ≤
      C_aB * SCClkSib.sibB P t w + (d : ℝ) / 2 * ((d : ℝ)⁻¹ * ∑ s : Fin d, (Y s - (d : ℝ)⁻¹ * ∑ r : Fin d, Y r) ^ 2) +
        (d : ℝ) * (2 + 3 * (d : ℝ) + 3 * (d : ℝ) ^ 2) / 6 * |(d : ℝ)⁻¹ * ∑ s : Fin d, Y s| ^ 3)
    (hRm_pos : 0 < i4Rmean d (i4m d x) Y)
    (hRm_log : |Real.log (i4Rmean d (i4m d x) Y) -
        (i4Lcoef d (i4m d x) * ((d : ℝ)⁻¹ * ∑ s : Fin d, Y s) -
          (i4c1 d ^ 2 / 2) * i4Q d (i4m d x) * ((d : ℝ)⁻¹ * ∑ s : Fin d, Y s) ^ 2)| ≤
      C_mean * (((d : ℝ)⁻¹ * ∑ s : Fin d, (Y s - (d : ℝ)⁻¹ * ∑ r : Fin d, Y r) ^ 2) +
        |(d : ℝ)⁻¹ * ∑ s : Fin d, Y s| ^ 3))
    (hNoise_Y : ∀ c : Fin d,
      ∑ l : Fin m, ∑ M : Fin d → Bool, ∑ εnew : Fin d → Bool,
        stepNoiseW Qd c l M εnew *
          ∏ s : Fin d, (1 - stepXi Qd x y τ c l M εnew s * i4Alpha d (i4m d x) (Y s)) ^ 3 ≤
      Real.exp ((3 * i4c1 d ^ 2 / 2) * (3 * i4V0 d x y τ - i4B d x y τ) * ((d : ℝ)⁻¹ * ∑ s : Fin d, Y s) ^ 2 +
        (i4c1 d ^ 2 / 8) * ((d : ℝ)⁻¹ * ∑ s : Fin d, Y s) ^ 2 +
        C_Vn * ((d : ℝ)⁻¹ * ∑ s : Fin d, (Y s - (d : ℝ)⁻¹ * ∑ r : Fin d, Y r) ^ 2) +
        C_Mn * |(d : ℝ)⁻¹ * ∑ s : Fin d, Y s| ^ 3))
    (hstep_all : ∀ (ℓ : Letter d) (l : Fin m) (εnew : Fin d → Bool),
      |i4Ang P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) - Y (ℓ.1 ℓ.2)| ≤
        C_a' * SCClkSib.sibB P t w ∧
      i4L P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) ≤
        i4L P Qd x y τ w ρ ε * i4Rmean d (i4m d x) Y *
          (∏ s : Fin d, (1 - stepXi Qd x y τ (ℓ.1 ℓ.2) l
            (fun r => decide (ℓ.1.symm r < ℓ.2)) εnew s * i4Alpha d (i4m d x) (Y s))) *
          Real.exp (C_rat * SCClkSib.sibB P t w)) :
    let L0 : ℝ := 3 * ((d : ℝ) + 1) + 2
    let C_TK : ℝ := (3 * ((d : ℝ) + 1) + K * am_A0 d + 1) * C_a'
    let C_B : ℝ := 3 * C_rat + C_TK + L0 * C_aB
    ∑ ℓ : Letter d, ∑ l : Fin m, ∑ εnew : Fin d → Bool,
      mass d 1 * Qd.post (ℓ.2 : ℕ) l * ((2 : ℝ)⁻¹) ^ d *
        (i4L P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) ^ 3 *
          i4T d (i4m d x) K (i4Ang P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew))) ≤
      (i4L P Qd x y τ w ρ ε ^ 3 * i4T d (i4m d x) K (i4Ang P Qd x y τ w ρ ε)) *
        Real.exp (C_B * SCClkSib.sibB P t w) := by
  intro L0 C_TK C_B
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hA0 : 0 ≤ am_A0 d := (cs_A0_pos hd).le
  have hL0_pos : 0 < L0 := by dsimp only [L0]; linarith
  have hLpos := i4L_pos P hd Qd x y τ w ρ ε hlab_w (by simp [hbs])
  set C_F : ℝ := (d : ℝ) * (2 + 3 * (d : ℝ) + 3 * (d : ℝ) ^ 2) / 6
  set C_cub : ℝ := 3 * C_mean + C_Mn + L0 * C_F
  have hCF_nn : 0 ≤ C_F := by dsimp only [C_F]; positivity
  have hCcub_nn : 0 ≤ C_cub := by dsimp only [C_cub]; positivity
  set mY := (d : ℝ)⁻¹ * ∑ s : Fin d, Y s
  set VY := (d : ℝ)⁻¹ * ∑ s : Fin d, (Y s - mY) ^ 2
  have hmY_δ : |mY| ≤ δ_small := by
    dsimp only [mY]; rw [abs_mul, abs_of_pos (inv_pos.2 hd0)]
    calc (d : ℝ)⁻¹ * |∑ s : Fin d, Y s| ≤ (d : ℝ)⁻¹ * ∑ s : Fin d, |Y s| :=
          mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (inv_pos.2 hd0).le
      _ ≤ (d : ℝ)⁻¹ * ∑ _s : Fin d, δ_small := mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => hY_δ s) (inv_pos.2 hd0).le
      _ = δ_small := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hd0.ne']
  have hVY_nn : 0 ≤ VY := mul_nonneg (inv_pos.2 hd0).le (sum_nonneg fun _ _ => sq_nonneg _)
  have hKY : ∀ c : Fin d, K * |Y c| ≤ 1 := fun c => (le_div_iff₀' hK_pos).1 ((hY_δ c).trans hδ2)
  have hRm3 : i4Rmean d (i4m d x) Y ^ 3 ≤
      Real.exp (3 * i4Lcoef d (i4m d x) * mY - (3 * i4c1 d ^ 2 / 2) * i4Q d (i4m d x) * mY ^ 2 +
        3 * C_mean * (VY + |mY| ^ 3)) := by
    have h1 : i4Rmean d (i4m d x) Y ^ 3 = Real.exp (3 * Real.log (i4Rmean d (i4m d x) Y)) := by
      rw [show (3 : ℝ) * Real.log (i4Rmean d (i4m d x) Y) = ((3 : ℕ) : ℝ) * Real.log (i4Rmean d (i4m d x) Y) by norm_num,
        Real.exp_nat_mul, Real.exp_log hRm_pos]
    rw [h1]; exact Real.exp_le_exp.2 (by have := (abs_le.1 hRm_log).2; linarith only [this])
  have hT_pert : ∀ (ℓ : Letter d) (l : Fin m) (εnew : Fin d → Bool),
      i4T d (i4m d x) K (i4Ang P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew)) ≤
        i4T d (i4m d x) K (Y (ℓ.1 ℓ.2)) * Real.exp (C_TK * SCClkSib.sibB P t w) := by
    intro ℓ l εnew
    have hlab_ext : ∀ k s, 0 ≤ i4StepLab Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) k s ∧
        i4StepLab Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) k s ≤ 1 := by
      intro k s; refine Fin.lastCases ?_ (fun k' => ?_) k
      · rw [i4StepLab_last]; exact hu_all _ _ _ _ _
      · rw [i4StepLab_castSucc]; exact hlab_w k' s
    have ha'_abs := i4Ang_abs_le P hd Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) hlab_ext
    have ha'_diff := (hstep_all ℓ l εnew).1
    set a' := i4Ang P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew)
    set yc := Y (ℓ.1 ℓ.2)
    unfold i4T; rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have ediff : (-(3 / 2) * i4Lcoef d (i4m d x) * a' - K * a' ^ 2) -
        (-(3 / 2) * i4Lcoef d (i4m d x) * yc - K * yc ^ 2) =
        (-(3 / 2) * i4Lcoef d (i4m d x) - K * (a' + yc)) * (a' - yc) := by ring
    have hL := i4Lcoef_abs_le hd hm0 hm1
    have hfac : |-(3 / 2) * i4Lcoef d (i4m d x) - K * (a' + yc)| ≤
        3 * ((d : ℝ) + 1) + K * am_A0 d + 1 := by
      have h1 : |-(3 / 2) * i4Lcoef d (i4m d x)| ≤ 3 * ((d : ℝ) + 1) := by
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]; linarith only [hL]
      have h2 : |K * (a' + yc)| ≤ K * am_A0 d + 1 := by
        rw [abs_mul, abs_of_nonneg hK_pos.le]
        have htri := mul_le_mul_of_nonneg_left (abs_add_le a' yc) hK_pos.le
        have hka' := mul_le_mul_of_nonneg_left ha'_abs hK_pos.le
        have hkyc := hKY (ℓ.1 ℓ.2)
        linarith only [htri, hka', hkyc]
      exact (abs_sub _ _).trans (by linarith only [h1, h2])
    have hab : |(-(3 / 2) * i4Lcoef d (i4m d x) * a' - K * a' ^ 2) -
        (-(3 / 2) * i4Lcoef d (i4m d x) * yc - K * yc ^ 2)| ≤ C_TK * SCClkSib.sibB P t w := by
      rw [ediff, abs_mul]
      calc _ ≤ (3 * ((d : ℝ) + 1) + K * am_A0 d + 1) * (C_a' * SCClkSib.sibB P t w) :=
            mul_le_mul hfac ha'_diff (abs_nonneg _) (by positivity)
        _ = C_TK * SCClkSib.sibB P t w := by dsimp only [C_TK]; ring
    linarith only [(abs_le.1 hab).2]
  have hpt_step : ∀ (ℓ : Letter d) (l : Fin m) (εnew : Fin d → Bool),
      i4L P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) ^ 3 *
        i4T d (i4m d x) K (i4Ang P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew)) ≤
      i4L P Qd x y τ w ρ ε ^ 3 * i4Rmean d (i4m d x) Y ^ 3 *
        Real.exp ((3 * C_rat + C_TK) * SCClkSib.sibB P t w) *
        (i4T d (i4m d x) K (Y (ℓ.1 ℓ.2)) *
          ∏ s : Fin d, (1 - stepXi Qd x y τ (ℓ.1 ℓ.2) l
            (fun r => decide (ℓ.1.symm r < ℓ.2)) εnew s * i4Alpha d (i4m d x) (Y s)) ^ 3) := by
    intro ℓ l εnew
    have hlab_ext : ∀ k s, 0 ≤ i4StepLab Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) k s ∧
        i4StepLab Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) k s ≤ 1 := by
      intro k s; refine Fin.lastCases ?_ (fun k' => ?_) k
      · rw [i4StepLab_last]; exact hu_all _ _ _ _ _
      · rw [i4StepLab_castSucc]; exact hlab_w k' s
    have hL_nn := i4L_nonneg P hd Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) hlab_ext
    have hrat := (hstep_all ℓ l εnew).2
    have hL3 := pow_le_pow_left₀ hL_nn hrat 3
    rw [mul_pow, mul_pow, mul_pow, ← Finset.prod_pow, ← Real.exp_nat_mul] at hL3
    have hT := hT_pert ℓ l εnew
    have hmul := mul_le_mul hL3 hT (by unfold i4T; exact (Real.exp_pos _).le) (le_trans (pow_nonneg hL_nn 3) hL3)
    calc _ ≤ _ := hmul
      _ = _ := by
          have he : Real.exp (((3 : ℕ) : ℝ) * (C_rat * SCClkSib.sibB P t w)) *
              Real.exp (C_TK * SCClkSib.sibB P t w) =
              Real.exp ((3 * C_rat + C_TK) * SCClkSib.sibB P t w) := by
            rw [← Real.exp_add]; push_cast; ring_nf
          calc _ = i4L P Qd x y τ w ρ ε ^ 3 * i4Rmean d (i4m d x) Y ^ 3 *
                  (Real.exp (((3 : ℕ) : ℝ) * (C_rat * SCClkSib.sibB P t w)) *
                    Real.exp (C_TK * SCClkSib.sibB P t w)) *
                  (i4T d (i4m d x) K (Y (ℓ.1 ℓ.2)) *
                    ∏ s : Fin d, (1 - stepXi Qd x y τ (ℓ.1 ℓ.2) l
                      (fun r => decide (ℓ.1.symm r < ℓ.2)) εnew s * i4Alpha d (i4m d x) (Y s)) ^ 3) := by ring
            _ = _ := by rw [he]
  set Pre := i4L P Qd x y τ w ρ ε ^ 3 * i4Rmean d (i4m d x) Y ^ 3 *
      Real.exp ((3 * C_rat + C_TK) * SCClkSib.sibB P t w)
  have hPre_nn : 0 ≤ Pre := by positivity
  have hsum1 : ∑ ℓ : Letter d, ∑ l : Fin m, ∑ εnew : Fin d → Bool,
      mass d 1 * Qd.post (ℓ.2 : ℕ) l * ((2 : ℝ)⁻¹) ^ d *
        (i4L P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) ^ 3 *
          i4T d (i4m d x) K (i4Ang P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew))) ≤
      Pre * ∑ c : Fin d, (d : ℝ)⁻¹ * (i4T d (i4m d x) K (Y c) *
        ∑ l : Fin m, ∑ M : Fin d → Bool, ∑ εnew : Fin d → Bool,
          stepNoiseW Qd c l M εnew *
            ∏ s : Fin d, (1 - stepXi Qd x y τ c l M εnew s * i4Alpha d (i4m d x) (Y s)) ^ 3) := by
    have hw_nn : ∀ (ℓ : Letter d) (l : Fin m),
        0 ≤ mass d 1 * Qd.post (ℓ.2 : ℕ) l * ((2 : ℝ)⁻¹) ^ d := fun ℓ l =>
      mul_nonneg (mul_nonneg (by unfold mass; positivity) (Qd.post_nonneg _ _)) (by positivity)
    have h1 := sum_le_sum fun ℓ (_ : ℓ ∈ univ) => sum_le_sum fun l (_ : l ∈ univ) =>
      sum_le_sum fun εnew (_ : εnew ∈ univ) => mul_le_mul_of_nonneg_left (hpt_step ℓ l εnew) (hw_nn ℓ l)
    refine h1.trans (le_of_eq ?_)
    let F : Fin d → Fin m → (Fin d → Bool) → ℝ := fun c l M =>
      i4T d (i4m d x) K (Y c) * ∑ εnew : Fin d → Bool, ((2 : ℝ)⁻¹) ^ d *
        ∏ s : Fin d, (1 - stepXi Qd x y τ c l M εnew s * i4Alpha d (i4m d x) (Y s)) ^ 3
    have hlhs : ∑ ℓ : Letter d, ∑ l : Fin m, ∑ εnew : Fin d → Bool,
        mass d 1 * Qd.post (ℓ.2 : ℕ) l * ((2 : ℝ)⁻¹) ^ d *
          (Pre * (i4T d (i4m d x) K (Y (ℓ.1 ℓ.2)) *
            ∏ s : Fin d, (1 - stepXi Qd x y τ (ℓ.1 ℓ.2) l
              (fun r => decide (ℓ.1.symm r < ℓ.2)) εnew s * i4Alpha d (i4m d x) (Y s)) ^ 3)) =
        Pre * ∑ ℓ : Letter d, ∑ l : Fin m, mass d 1 * Qd.post (ℓ.2 : ℕ) l *
          F (ℓ.1 ℓ.2) l (fun r => decide (ℓ.1.symm r < ℓ.2)) := by
      rw [Finset.mul_sum]; refine sum_congr rfl fun ℓ _ => ?_
      rw [Finset.mul_sum]; refine sum_congr rfl fun l _ => ?_
      dsimp only [F]; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine sum_congr rfl fun εnew _ => by ring
    rw [hlhs, oneStepGen_sum Qd F]
    congr 1; refine sum_congr rfl fun c _ => ?_; congr 1
    rw [Finset.mul_sum]; refine sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine sum_congr rfl fun M _ => ?_
    dsimp only [F, stepNoiseW]; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine sum_congr rfl fun εnew _ => by ring
  set NoiseExp := Real.exp ((3 * i4c1 d ^ 2 / 2) * (3 * i4V0 d x y τ - i4B d x y τ) * mY ^ 2 +
      (i4c1 d ^ 2 / 8) * mY ^ 2 + C_Vn * VY + C_Mn * |mY| ^ 3)
  have hsum2 : ∑ c : Fin d, (d : ℝ)⁻¹ * (i4T d (i4m d x) K (Y c) *
      ∑ l : Fin m, ∑ M : Fin d → Bool, ∑ εnew : Fin d → Bool,
        stepNoiseW Qd c l M εnew *
          ∏ s : Fin d, (1 - stepXi Qd x y τ c l M εnew s * i4Alpha d (i4m d x) (Y s)) ^ 3) ≤
      NoiseExp * ((d : ℝ)⁻¹ * ∑ c : Fin d, i4T d (i4m d x) K (Y c)) := by
    rw [mul_left_comm, Finset.mul_sum, Finset.mul_sum]
    refine sum_le_sum fun c _ => ?_
    have hT_nn : ∀ c : Fin d, 0 ≤ i4T d (i4m d x) K (Y c) := fun c => by unfold i4T; exact (Real.exp_pos _).le
    have h1 := mul_le_mul_of_nonneg_left (hNoise_Y c) (hT_nn c)
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.2 hd0).le
    linarith only [h2, (show (d : ℝ)⁻¹ * (NoiseExp * i4T d (i4m d x) K (Y c)) =
      (d : ℝ)⁻¹ * (i4T d (i4m d x) K (Y c) * NoiseExp) by ring)]
  have hY_cond : ∀ c : Fin d, (3 * ((d : ℝ) + 1) + 2) * (2 * |Y c|) + 4 * |Y c| ≤ 1 := fun c => by
    have h2 := (le_div_iff₀ (by positivity : 0 < 2 * L0 + 4)).1 ((hY_δ c).trans hδ3)
    dsimp only [L0] at h2; linarith only [h2]
  have hTavg := i4T_avg_bound hd hm0 hm1 hK_pos.le Y hKY hY_cond
  set a := i4Ang P Qd x y τ w ρ ε
  have hKa : K * |a| ≤ 1 := (le_div_iff₀' hK_pos).1 (ha_δ.trans hδ2)
  have hKmY : K * |mY| ≤ 1 := (le_div_iff₀' hK_pos).1 (hmY_δ.trans hδ2)
  have hexp_main : (3 * i4Lcoef d (i4m d x) * mY - (3 * i4c1 d ^ 2 / 2) * i4Q d (i4m d x) * mY ^ 2 +
        3 * C_mean * (VY + |mY| ^ 3)) +
      ((3 * i4c1 d ^ 2 / 2) * (3 * i4V0 d x y τ - i4B d x y τ) * mY ^ 2 +
        (i4c1 d ^ 2 / 8) * mY ^ 2 + C_Vn * VY + C_Mn * |mY| ^ 3) +
      (-(3 / 2) * i4Lcoef d (i4m d x) * mY - K * mY ^ 2 - (K - L0 ^ 2) * VY) +
      (3 * C_rat + C_TK) * SCClkSib.sibB P t w ≤
      (-(3 / 2) * i4Lcoef d (i4m d x) * a - K * a ^ 2) + C_B * SCClkSib.sibB P t w := by
    have hL := i4Lcoef_abs_le hd hm0 hm1
    have hcancel : (3 / 2 * i4Lcoef d (i4m d x) + K * (a - mY)) * (a + mY) ≤ L0 * |a + mY| := by
      have h1 : |3 / 2 * i4Lcoef d (i4m d x)| ≤ 3 * ((d : ℝ) + 1) := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]; linarith only [hL]
      have h2 : |K * (a - mY)| ≤ 2 := by
        rw [abs_mul, abs_of_nonneg hK_pos.le]
        have := mul_le_mul_of_nonneg_left (abs_sub a mY) hK_pos.le
        linarith only [this, hKa, hKmY]
      have h3 : |3 / 2 * i4Lcoef d (i4m d x) + K * (a - mY)| ≤ L0 :=
        (abs_add_le _ _).trans (by dsimp only [L0]; linarith only [h1, h2])
      exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _))
    have hL0_pert : L0 * |a + mY| ≤
        L0 * C_aB * SCClkSib.sibB P t w + L0 * ((d : ℝ) / 2) * VY + L0 * C_F * |mY| ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_left ha_pert hL0_pos.le
      dsimp only [C_F, mY, VY, a] at h1 ⊢; linarith only [h1]
    have hquad : -(3 * i4c1 d ^ 2 / 2) * i4Q d (i4m d x) * mY ^ 2 +
        (3 * i4c1 d ^ 2 / 2) * (3 * i4V0 d x y τ - i4B d x y τ) * mY ^ 2 +
        (i4c1 d ^ 2 / 8) * mY ^ 2 ≤ -(i4c1 d ^ 2 / 8) * mY ^ 2 := by
      have hc1_nn : 0 ≤ i4c1 d ^ 2 * mY ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
      have h1 := mul_le_mul_of_nonneg_right hcrit hc1_nn
      have hq_id : (-(3 * i4c1 d ^ 2 / 2) * i4Q d (i4m d x) * mY ^ 2 +
          (3 * i4c1 d ^ 2 / 2) * (3 * i4V0 d x y τ - i4B d x y τ) * mY ^ 2 +
          (i4c1 d ^ 2 / 8) * mY ^ 2) - (-(i4c1 d ^ 2 / 8) * mY ^ 2) =
          -(3 / 2) * ((i4Q d (i4m d x) + i4B d x y τ - 3 * i4V0 d x y τ) * (i4c1 d ^ 2 * mY ^ 2) -
            (1 / 6) * (i4c1 d ^ 2 * mY ^ 2)) := by ring
      linarith only [h1, hq_id]
    have hcub : C_cub * |mY| ^ 3 ≤ (i4c1 d ^ 2 / 8) * mY ^ 2 := by
      have h1 : (C_cub + 1) * |mY| ≤ i4c1 d ^ 2 / 8 := (le_div_iff₀' (by positivity)).1 (hmY_δ.trans hδ4)
      have h2 : C_cub * |mY| ≤ i4c1 d ^ 2 / 8 := by linarith only [h1, abs_nonneg mY]
      have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg mY)
      have e3 : |mY| ^ 3 = |mY| * mY ^ 2 := by rw [pow_succ', sq_abs]
      rw [e3]; linarith only [h3]
    have hVY_term : (3 * C_mean + C_Vn + L0 ^ 2 + L0 * ((d : ℝ) / 2) - K) * VY ≤ 0 := by
      have eK : 3 * C_mean + C_Vn + L0 ^ 2 + L0 * ((d : ℝ) / 2) - K = -1 := by
        rw [hK_def]; dsimp only [L0]; ring
      rw [eK]; linarith only [hVY_nn]
    have hident : ((3 * i4Lcoef d (i4m d x) * mY - (3 * i4c1 d ^ 2 / 2) * i4Q d (i4m d x) * mY ^ 2 +
          3 * C_mean * (VY + |mY| ^ 3)) +
        ((3 * i4c1 d ^ 2 / 2) * (3 * i4V0 d x y τ - i4B d x y τ) * mY ^ 2 +
          (i4c1 d ^ 2 / 8) * mY ^ 2 + C_Vn * VY + C_Mn * |mY| ^ 3) +
        (-(3 / 2) * i4Lcoef d (i4m d x) * mY - K * mY ^ 2 - (K - L0 ^ 2) * VY) +
        (3 * C_rat + C_TK) * SCClkSib.sibB P t w) -
        ((-(3 / 2) * i4Lcoef d (i4m d x) * a - K * a ^ 2) + C_B * SCClkSib.sibB P t w) =
        ((3 / 2 * i4Lcoef d (i4m d x) + K * (a - mY)) * (a + mY) -
          (L0 * C_aB * SCClkSib.sibB P t w + L0 * ((d : ℝ) / 2) * VY + L0 * C_F * |mY| ^ 3)) +
        (-(3 * i4c1 d ^ 2 / 2) * i4Q d (i4m d x) * mY ^ 2 +
          (3 * i4c1 d ^ 2 / 2) * (3 * i4V0 d x y τ - i4B d x y τ) * mY ^ 2 +
          (i4c1 d ^ 2 / 8) * mY ^ 2) +
        C_cub * |mY| ^ 3 +
        (3 * C_mean + C_Vn + L0 ^ 2 + L0 * ((d : ℝ) / 2) - K) * VY := by
      dsimp only [C_B, C_cub]; ring
    linarith only [hident, hcancel, hL0_pert, hquad, hcub, hVY_term]
  calc ∑ ℓ : Letter d, ∑ l : Fin m, ∑ εnew : Fin d → Bool,
        mass d 1 * Qd.post (ℓ.2 : ℕ) l * ((2 : ℝ)⁻¹) ^ d *
          (i4L P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) ^ 3 *
            i4T d (i4m d x) K (i4Ang P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew)))
      ≤ Pre * (NoiseExp * ((d : ℝ)⁻¹ * ∑ c : Fin d, i4T d (i4m d x) K (Y c))) :=
        hsum1.trans (mul_le_mul_of_nonneg_left hsum2 hPre_nn)
    _ ≤ (i4L P Qd x y τ w ρ ε ^ 3 *
          Real.exp (3 * i4Lcoef d (i4m d x) * mY - (3 * i4c1 d ^ 2 / 2) * i4Q d (i4m d x) * mY ^ 2 +
            3 * C_mean * (VY + |mY| ^ 3)) *
          Real.exp ((3 * C_rat + C_TK) * SCClkSib.sibB P t w)) *
        (NoiseExp * Real.exp (-(3 / 2) * i4Lcoef d (i4m d x) * mY - K * mY ^ 2 - (K - L0 ^ 2) * VY)) := by
          refine mul_le_mul ?_ ?_ (mul_nonneg (by dsimp only [NoiseExp]; exact (Real.exp_pos _).le)
            (mul_nonneg (inv_pos.2 hd0).le (sum_nonneg fun _ _ => by unfold i4T; exact (Real.exp_pos _).le)))
            (by positivity)
          · dsimp only [Pre]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hRm3 (pow_nonneg hLpos.le 3)) (Real.exp_pos _).le
          · exact mul_le_mul_of_nonneg_left hTavg (Real.exp_pos _).le
    _ = i4L P Qd x y τ w ρ ε ^ 3 *
          Real.exp ((3 * i4Lcoef d (i4m d x) * mY - (3 * i4c1 d ^ 2 / 2) * i4Q d (i4m d x) * mY ^ 2 +
              3 * C_mean * (VY + |mY| ^ 3)) +
            ((3 * i4c1 d ^ 2 / 2) * (3 * i4V0 d x y τ - i4B d x y τ) * mY ^ 2 +
              (i4c1 d ^ 2 / 8) * mY ^ 2 + C_Vn * VY + C_Mn * |mY| ^ 3) +
            (-(3 / 2) * i4Lcoef d (i4m d x) * mY - K * mY ^ 2 - (K - L0 ^ 2) * VY) +
            (3 * C_rat + C_TK) * SCClkSib.sibB P t w) := by
          have hexp4 : Real.exp (3 * i4Lcoef d (i4m d x) * mY - (3 * i4c1 d ^ 2 / 2) * i4Q d (i4m d x) * mY ^ 2 +
                3 * C_mean * (VY + |mY| ^ 3)) *
              Real.exp ((3 * C_rat + C_TK) * SCClkSib.sibB P t w) *
              (NoiseExp * Real.exp (-(3 / 2) * i4Lcoef d (i4m d x) * mY - K * mY ^ 2 - (K - L0 ^ 2) * VY)) =
              Real.exp ((3 * i4Lcoef d (i4m d x) * mY - (3 * i4c1 d ^ 2 / 2) * i4Q d (i4m d x) * mY ^ 2 +
                  3 * C_mean * (VY + |mY| ^ 3)) +
                ((3 * i4c1 d ^ 2 / 2) * (3 * i4V0 d x y τ - i4B d x y τ) * mY ^ 2 +
                  (i4c1 d ^ 2 / 8) * mY ^ 2 + C_Vn * VY + C_Mn * |mY| ^ 3) +
                (-(3 / 2) * i4Lcoef d (i4m d x) * mY - K * mY ^ 2 - (K - L0 ^ 2) * VY) +
                (3 * C_rat + C_TK) * SCClkSib.sibB P t w) := by
            dsimp only [NoiseExp]
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
          calc _ = i4L P Qd x y τ w ρ ε ^ 3 *
                (Real.exp (3 * i4Lcoef d (i4m d x) * mY - (3 * i4c1 d ^ 2 / 2) * i4Q d (i4m d x) * mY ^ 2 +
                    3 * C_mean * (VY + |mY| ^ 3)) *
                  Real.exp ((3 * C_rat + C_TK) * SCClkSib.sibB P t w) *
                  (NoiseExp * Real.exp (-(3 / 2) * i4Lcoef d (i4m d x) * mY - K * mY ^ 2 - (K - L0 ^ 2) * VY))) := by ring
            _ = _ := by rw [hexp4]
    _ ≤ i4L P Qd x y τ w ρ ε ^ 3 *
          Real.exp ((-(3 / 2) * i4Lcoef d (i4m d x) * a - K * a ^ 2) + C_B * SCClkSib.sibB P t w) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp_main) (pow_nonneg hLpos.le 3)
    _ = (i4L P Qd x y τ w ρ ε ^ 3 * i4T d (i4m d x) K a) * Real.exp (C_B * SCClkSib.sibB P t w) := by
        unfold i4T; rw [Real.exp_add]; ring

/-- **One-step compensated supermartingale inequality** (`priority.tex` eq. `eq:realstep`). -/
private lemma i4_one_step_bound (hd : 2 ≤ d) :
    ∃ (K : ℝ) (r_step : ℕ) (C_step : ℝ), 0 ≤ K ∧ 0 ≤ C_step ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
        {m t : ℕ} (Qd : Quadrature d m) (x y τ : ℝ),
        -1 / 4 ≤ x → x ≤ 5 / 4 → |y| ≤ 1 / 4 → 0 ≤ τ → τ ≤ 1 / 4 →
        0 ≤ i4m d x → i4m d x ≤ 1 →
        (∀ (l : Fin m) (M ε : Bool),
          0 ≤ p0 d + x * (Qd.node l - p0 d) + y * ((if M then (1 : ℝ) else 0) - Qd.node l) +
            τ * SCProb.sgn ε ∧
          p0 d + x * (Qd.node l - p0 d) + y * ((if M then (1 : ℝ) else 0) - Qd.node l) +
            τ * SCProb.sgn ε ≤ 1) →
        1 / 6 ≤ i4Q d (i4m d x) + i4B d x y τ - 3 * i4V0 d x y τ →
        ∀ (w : Word d t) (ρ : Fin t → Fin m) (ε : Fin t → Fin d → Bool),
          ∑ ℓ : Letter d, ∑ l : Fin m, ∑ εnew : Fin d → Bool,
            mass d 1 * Qd.post (ℓ.2 : ℕ) l * ((2 : ℝ)⁻¹) ^ d *
              (i4L P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) ^ 3 *
                i4T d (i4m d x) K (i4Ang P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew))) ≤
            (i4L P Qd x y τ w ρ ε ^ 3 * i4T d (i4m d x) K (i4Ang P Qd x y τ w ρ ε)) *
              Real.exp (C_step * (SCClkSib.sibB P t w + P.bareCloseInd r_step t w +
                if t = 0 then 1 else 0)) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hq := qd_pos hd
  have hq1 := qd_lt_one hd
  have hc1_sq : i4c1 d ^ 2 = 4 / (d : ℝ) := by
    unfold i4c1; rw [div_pow, Real.sq_sqrt hd0.le]; norm_num
  have hA0 : 0 ≤ am_A0 d := (cs_A0_pos hd).le
  obtain ⟨C_mean, hC_mean, hRmean⟩ := i4Rmean_log_expand hd
  obtain ⟨C_Vn, C_Mn, hC_Vn, hC_Mn, hNoise⟩ := stepNoise_cube_bound hd
  obtain ⟨C_near, C_aB, C_a', C_rat, hC_near, hC_aB, hC_a', hC_rat, hOrd⟩ := i4_ordinary_step_all hd
  set L0 : ℝ := 3 * ((d : ℝ) + 1) + 2
  set C_F : ℝ := (d : ℝ) * (2 + 3 * (d : ℝ) + 3 * (d : ℝ) ^ 2) / 6
  set K : ℝ := 3 * C_mean + C_Vn + L0 ^ 2 + L0 * ((d : ℝ) / 2) + 1
  set C_cub : ℝ := 3 * C_mean + C_Mn + L0 * C_F
  have hL0_pos : 0 < L0 := by dsimp only [L0]; linarith
  have hCF_nn : 0 ≤ C_F := by dsimp only [C_F]; positivity
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  have hCcub_nn : 0 ≤ C_cub := by dsimp only [C_cub]; positivity
  set δ_small : ℝ := min (qd d / (128 * (d : ℝ)))
      (min (1 / K) (min (1 / (2 * L0 + 4)) ((i4c1 d ^ 2 / 8) / (C_cub + 1))))
  have hδ_pos : 0 < δ_small := by
    dsimp only [δ_small]
    refine lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) ?_))
    rw [hc1_sq]; positivity
  set R0 : ℕ := max 1 (Nat.ceil ((C_near / δ_small) ^ 2) + 1)
  have hR0_1 : 1 ≤ R0 := le_max_left _ _
  have hR0_small : C_near / Real.sqrt (R0 : ℝ) ≤ δ_small := by
    have hR0_ge : (C_near / δ_small) ^ 2 ≤ (R0 : ℝ) := by
      have h1 : (Nat.ceil ((C_near / δ_small) ^ 2) : ℝ) ≤ (R0 : ℝ) := by
        exact_mod_cast le_trans (Nat.le_succ _) (le_max_right 1 _)
      exact (Nat.le_ceil _).trans h1
    have hsq : C_near / δ_small ≤ Real.sqrt (R0 : ℝ) := by
      calc C_near / δ_small = Real.sqrt ((C_near / δ_small) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (R0 : ℝ) := Real.sqrt_le_sqrt hR0_ge
    rw [div_le_iff₀ (Real.sqrt_pos.2 (by positivity))]
    exact (div_le_iff₀ hδ_pos).1 hsq |>.trans (by linarith [mul_comm (Real.sqrt (R0 : ℝ)) δ_small])
  set C_TK : ℝ := (3 * ((d : ℝ) + 1) + K * am_A0 d + 1) * C_a'
  set C_B : ℝ := 3 * C_rat + C_TK + L0 * C_aB
  set C_exc : ℝ := 3 * ((d : ℝ) + 1) * Real.log ((qd d)⁻¹) +
      2 * (3 * ((d : ℝ) + 1) * am_A0 d + K * am_A0 d ^ 2)
  set C_step : ℝ := max C_B C_exc
  have hlogq_nn : 0 ≤ Real.log ((qd d)⁻¹) := Real.log_nonneg ((one_le_inv₀ hq).2 hq1.le)
  have hC_step_nn : 0 ≤ C_step := le_trans (by positivity : 0 ≤ C_B) (le_max_left _ _)
  refine ⟨K, R0 + 3, C_step, hK_pos.le, hC_step_nn, ?_⟩
  intro V _ _ P m t Qd x y τ hx1 hx2 hy hτ1 hτ2 hm0 hm1 hside hcrit w ρ ε
  have hlab_w : ∀ k s, 0 ≤ i4StepLab Qd x y τ w ρ ε k s ∧ i4StepLab Qd x y τ w ρ ε k s ≤ 1 := by
    intro k s; unfold i4StepLab
    split_ifs
    · exact ⟨hm0, hm1⟩
    · unfold i4SideLab dirDs dirEs markOf
      have h := hside (ρ (Fin.rev k)) (decide ((letterAt w k).1.symm s < (letterAt w k).2)) (ε k s)
      by_cases hlt : (letterAt w k).1.symm s < (letterAt w k).2 <;> simpa [hlt] using h
  have hu_all : ∀ (c : Fin d) (l : Fin m) (M εnew : Fin d → Bool) (s : Fin d),
      0 ≤ i4m d x + stepXi Qd x y τ c l M εnew s ∧ i4m d x + stepXi Qd x y τ c l M εnew s ≤ 1 := by
    intro c l M εnew s; unfold stepXi
    by_cases hsc : s = c
    · rw [if_pos hsc, add_zero]; exact ⟨hm0, hm1⟩
    · rw [if_neg hsc]
      have e : i4m d x + (x * (Qd.node l - 1 / 2) + y * ((if M s then (1 : ℝ) else 0) - Qd.node l) +
          τ * SCProb.sgn (εnew s)) =
          p0 d + x * (Qd.node l - p0 d) + y * ((if M s then (1 : ℝ) else 0) - Qd.node l) +
            τ * SCProb.sgn (εnew s) := by unfold i4m; ring
      rw [e]; exact hside l (M s) (εnew s)
  cases hbs : P.bareRun w with
  | none =>
    have hL0 : i4L P Qd x y τ w ρ ε = 0 := by unfold i4L; simp [hbs]
    have hL1 : ∀ ℓ l εnew, i4L P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) = 0 := fun ℓ l εnew => by
      unfold i4L; rw [P.bareRun_ext, hbs]; simp
    simp [hL0, hL1]
  | some bs =>
    have hLpos := i4L_pos P hd Qd x y τ w ρ ε hlab_w (by simp [hbs])
    have hB_nn : 0 ≤ SCClkSib.sibB P t w := by unfold SCClkSib.sibB; rw [hbs]; exact Bsup_nonneg_local P.GS _ _ _
    have hJ_nn : 0 ≤ P.bareCloseInd (R0 + 3) t w := by unfold DirectedProblem.bareCloseInd; split_ifs <;> norm_num
    have h0_nn : (0 : ℝ) ≤ if t = 0 then 1 else 0 := by split_ifs <;> norm_num
    have hLT_nn : 0 ≤ i4L P Qd x y τ w ρ ε ^ 3 * i4T d (i4m d x) K (i4Ang P Qd x y τ w ρ ε) :=
      mul_nonneg (pow_nonneg hLpos.le 3) (by unfold i4T; exact (Real.exp_pos _).le)
    by_cases hord : 1 ≤ t ∧ ¬ P.bareClose (R0 + 3) w
    · obtain ⟨ht1, hfar⟩ := hord
      have hR0_8 : C_near / Real.sqrt (R0 : ℝ) ≤ qd d / (8 * (d : ℝ)) :=
        hR0_small.trans ((min_le_left _ _).trans (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith))
      obtain ⟨childV, Y, ha_sm, hY_sm, ha_pert, hstep_all⟩ :=
        hOrd P Qd x y τ w ρ ε hbs ht1 R0 hR0_1 hfar hlab_w hm0 hm1 hR0_8
      have hY_128 : ∀ s : Fin d, |Y s| ≤ qd d / (128 * (d : ℝ)) := fun s =>
        ((hY_sm s).trans hR0_small).trans (min_le_left _ _)
      have hY_8 : ∀ s : Fin d, |Y s| ≤ qd d / (8 * (d : ℝ)) := fun s =>
        (hY_128 s).trans (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith)
      obtain ⟨hRm_pos, hRm_log⟩ := hRmean (i4m d x) hm0 hm1 Y hY_8
      have hord_bd := i4_one_step_ord hd hC_mean hC_Vn hC_Mn hC_aB hC_a' hC_rat hK_pos rfl
        (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
        P Qd x y τ hx1 hx2 hy hτ1 hτ2 hm0 hm1 hcrit w ρ ε hbs hlab_w hu_all Y
        (ha_sm.trans hR0_small) (fun s => (hY_sm s).trans hR0_small) ha_pert hRm_pos hRm_log
        (fun c => hNoise Qd x y τ (i4m d x) c Y hx1 hx2 hy hτ1 hτ2 hm0 hm1 hY_128)
        (fun ℓ l εnew => hstep_all ℓ l εnew (fun s => hu_all _ _ _ _ s))
      refine hord_bd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hLT_nn)
      have hle : C_B ≤ C_step := le_max_left _ _
      nlinarith only [hle, hC_step_nn, hB_nn, hJ_nn, h0_nn]
    · have hflag : 1 ≤ P.bareCloseInd (R0 + 3) t w + if t = 0 then 1 else 0 := by
        by_cases ht0 : t = 0
        · rw [if_pos ht0]; linarith
        · have hbc : P.bareClose (R0 + 3) w := by by_contra hnb; exact hord ⟨by omega, hnb⟩
          unfold DirectedProblem.bareCloseInd; rw [if_pos hbc]; linarith
      have hexc_bd := i4_one_step_exc hd hK_pos.le P Qd x y τ hm0 hm1 w ρ ε hbs hlab_w hu_all
      refine hexc_bd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hLT_nn)
      have hle : C_exc ≤ C_step := le_max_right _ _
      nlinarith only [hle, hC_step_nn, hB_nn, hflag]

end Compensator

/-! ## §8. Iteration of the compensated supermartingale -/

section Iteration

/-- Reindexing a sum over `Word d (t + 1)` as a sum over `Word d t` and `Letter d`. -/
private lemma sum_word_succ {t : ℕ} (f : Word d (t + 1) → ℝ) :
    ∑ w : Word d (t + 1), f w = ∑ w : Word d t, ∑ ℓ : Letter d, f (ext w ℓ) := by
  let e : Word d t × Letter d ≃ Word d (t + 1) :=
    { toFun := fun p => ext p.1 p.2
      invFun := fun w => (Fin.tail w, w 0)
      left_inv := fun ⟨w, ℓ⟩ => by simp [ext]
      right_inv := fun w => Fin.cons_self_tail w }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]; rfl

/-- Reindexing a sum over `Fin (t + 1) → Fin m` as `(Fin t → Fin m) × Fin m`. -/
private lemma sum_prio_succ {m t : ℕ} (f : (Fin (t + 1) → Fin m) → ℝ) :
    ∑ ρ : Fin (t + 1) → Fin m, f ρ = ∑ ρ : Fin t → Fin m, ∑ l : Fin m, f (Fin.cons l ρ) := by
  let e : (Fin t → Fin m) × Fin m ≃ (Fin (t + 1) → Fin m) :=
    { toFun := fun p => Fin.cons p.2 p.1
      invFun := fun ρ => (Fin.tail ρ, ρ 0)
      left_inv := fun ⟨ρ, l⟩ => by simp
      right_inv := fun ρ => Fin.cons_self_tail ρ }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]; rfl

/-- Reindexing a sum over `Fin (t + 1) → Fin d → Bool` as `(Fin t → Fin d → Bool) × (Fin d → Bool)`. -/
private lemma sum_sgn_succ {t : ℕ} (f : (Fin (t + 1) → Fin d → Bool) → ℝ) :
    ∑ ε : Fin (t + 1) → Fin d → Bool, f ε =
      ∑ ε : Fin t → Fin d → Bool, ∑ εnew : Fin d → Bool, f (Fin.snoc ε εnew) := by
  let e : (Fin t → Fin d → Bool) × (Fin d → Bool) ≃ (Fin (t + 1) → Fin d → Bool) :=
    { toFun := fun p => Fin.snoc p.1 p.2
      invFun := fun ε => (Fin.init ε, ε (Fin.last t))
      left_inv := fun ⟨ε, εnew⟩ => by simp [Fin.init_snoc, Fin.snoc_last]
      right_inv := fun ε => Fin.snoc_init_self ε }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]; rfl

private lemma mass_succ (t : ℕ) : mass d (t + 1) = mass d t * mass d 1 := by
  unfold mass; rw [pow_succ, pow_one]

private lemma postW_ext {m t : ℕ} (Qd : Quadrature d m) (w : Word d t) (ℓ : Letter d)
    (ρ : Fin t → Fin m) (l : Fin m) :
    postW Qd (ext w ℓ) (Fin.cons l ρ) = postW Qd w ρ * Qd.post (ℓ.2 : ℕ) l := by
  unfold postW ext
  rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_zero]
  simp only [Fin.cons_succ]
  ring

/-- **Iterated cubic moment bound for `L_t`** (`priority.tex` §2.2, "Iteration"). -/
private lemma i4_iter_bound (hd : 2 ≤ d) :
    ∃ (r_step : ℕ) (C_step C_iter : ℝ), 0 ≤ C_step ∧ 0 < C_iter ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
        {m : ℕ} (Qd : Quadrature d m) (x y τ : ℝ),
        -1 / 4 ≤ x → x ≤ 5 / 4 → |y| ≤ 1 / 4 → 0 ≤ τ → τ ≤ 1 / 4 →
        0 ≤ i4m d x → i4m d x ≤ 1 →
        (∀ (l : Fin m) (M ε : Bool),
          0 ≤ p0 d + x * (Qd.node l - p0 d) + y * ((if M then (1 : ℝ) else 0) - Qd.node l) +
            τ * SCProb.sgn ε ∧
          p0 d + x * (Qd.node l - p0 d) + y * ((if M then (1 : ℝ) else 0) - Qd.node l) +
            τ * SCProb.sgn ε ≤ 1) →
        1 / 6 ≤ i4Q d (i4m d x) + i4B d x y τ - 3 * i4V0 d x y τ →
        ∀ t : ℕ,
          ∑ w : Word d t, mass d t * ∑ ρ : Fin t → Fin m, postW Qd w ρ *
            avgSgnT (d := d) (fun ε =>
              i4L P Qd x y τ w ρ ε ^ 3 *
                Real.exp (-C_step * (cumSum P.bareLiveP (SCClkSib.sibB P) t w +
                  cumSum P.bareLiveP (P.bareCloseInd r_step) t w))) ≤ C_iter := by
  obtain ⟨K, r_step, C_step, hK, hC_step, hone⟩ := i4_one_step_bound hd
  set B_T : ℝ := 3 * ((d : ℝ) + 1) * am_A0 d + K * am_A0 d ^ 2
  set C_iter : ℝ := Real.exp (2 * B_T + C_step)
  refine ⟨r_step, C_step, C_iter, hC_step, Real.exp_pos _, ?_⟩
  intro V _ _ P m Qd x y τ hx1 hx2 hy hτ1 hτ2 hm0 hm1 hside hcrit
  let Φ : ∀ t, Word d t → (Fin t → Fin m) → (Fin t → Fin d → Bool) → ℝ := fun t w ρ ε =>
    i4L P Qd x y τ w ρ ε ^ 3 * i4T d (i4m d x) K (i4Ang P Qd x y τ w ρ ε) *
      Real.exp (-C_step * (cumSum P.bareLiveP (SCClkSib.sibB P) t w +
        cumSum P.bareLiveP (P.bareCloseInd r_step) t w + if 0 < t then 1 else 0))
  have hΦ_le : ∀ t : ℕ,
      ∑ w : Word d t, mass d t * ∑ ρ : Fin t → Fin m, postW Qd w ρ *
        avgSgnT (d := d) (fun ε => Φ t w ρ ε) ≤ Real.exp B_T := by
    intro t
    induction t with
    | zero =>
      have hw0 : ∀ (w : Word d 0) (ρ : Fin 0 → Fin m) (ε : Fin 0 → Fin d → Bool),
          Φ 0 w ρ ε ≤ Real.exp B_T := fun w ρ ε => by
        dsimp only [Φ]
        rw [i4L_zero P hd Qd x y τ w ρ ε, one_pow, one_mul]
        have hS0 : cumSum P.bareLiveP (SCClkSib.sibB P) 0 w = 0 := rfl
        have hJ0 : cumSum P.bareLiveP (P.bareCloseInd r_step) 0 w = 0 := rfl
        simp only [hS0, hJ0, lt_self_iff_false, ite_false, add_zero, mul_zero, Real.exp_zero, mul_one]
        exact (i4T_bounds hd hm0 hm1 hK (i4Ang_abs_le P hd Qd x y τ w ρ ε (fun k => k.elim0))).2
      calc ∑ w : Word d 0, mass d 0 * ∑ ρ : Fin 0 → Fin m, postW Qd w ρ *
              avgSgnT (d := d) (fun ε => Φ 0 w ρ ε)
          ≤ ∑ w : Word d 0, mass d 0 * ∑ ρ : Fin 0 → Fin m, postW Qd w ρ *
              avgSgnT (d := d) (fun _ => Real.exp B_T) :=
            sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
              (sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left
                (sum_le_sum fun ε _ => mul_le_mul_of_nonneg_left (hw0 w ρ ε) (by positivity))
                (postW_nonneg Qd w ρ)) (by unfold mass; positivity)
        _ = Real.exp B_T := by
            have havg : avgSgnT (d := d) (t := 0) (fun _ => Real.exp B_T) = Real.exp B_T := by
              unfold avgSgnT; simp
            simp_rw [havg, ← Finset.sum_mul, postW_sum Qd hd, one_mul]
            simp [mass]
    | succ t ih =>
      refine le_trans ?_ ih
      rw [sum_word_succ]
      have hreidx : ∑ w : Word d t, ∑ ℓ : Letter d,
          mass d (t + 1) * ∑ ρ' : Fin (t + 1) → Fin m, postW Qd (ext w ℓ) ρ' *
            avgSgnT (d := d) (fun ε' => Φ (t + 1) (ext w ℓ) ρ' ε') =
          ∑ w : Word d t, mass d t * ∑ ρ : Fin t → Fin m, postW Qd w ρ *
            ∑ ε : Fin t → Fin d → Bool, ((2 : ℝ)⁻¹) ^ (t * d) *
              ∑ ℓ : Letter d, ∑ l : Fin m, ∑ εnew : Fin d → Bool,
                mass d 1 * Qd.post (ℓ.2 : ℕ) l * ((2 : ℝ)⁻¹) ^ d *
                  Φ (t + 1) (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) := by
        refine sum_congr rfl fun w _ => ?_
        have hstep : ∀ ℓ : Letter d,
            mass d (t + 1) * ∑ ρ' : Fin (t + 1) → Fin m, postW Qd (ext w ℓ) ρ' *
              avgSgnT (d := d) (fun ε' => Φ (t + 1) (ext w ℓ) ρ' ε') =
            ∑ ρ : Fin t → Fin m, ∑ ε : Fin t → Fin d → Bool, ∑ l : Fin m, ∑ εnew : Fin d → Bool,
              (mass d t * postW Qd w ρ * ((2 : ℝ)⁻¹) ^ (t * d)) *
                (mass d 1 * Qd.post (ℓ.2 : ℕ) l * ((2 : ℝ)⁻¹) ^ d *
                  Φ (t + 1) (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew)) := fun ℓ => by
          rw [mass_succ, sum_prio_succ]
          unfold avgSgnT
          simp_rw [sum_sgn_succ, postW_ext, Nat.succ_mul, pow_add]
          rw [Finset.mul_sum]
          refine sum_congr rfl fun ρ _ => ?_
          rw [Finset.mul_sum]
          trans ∑ l : Fin m, ∑ ε : Fin t → Fin d → Bool, ∑ εnew : Fin d → Bool,
              (mass d t * postW Qd w ρ * ((2 : ℝ)⁻¹) ^ (t * d)) *
                (mass d 1 * Qd.post (ℓ.2 : ℕ) l * ((2 : ℝ)⁻¹) ^ d *
                  Φ (t + 1) (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew))
          · refine sum_congr rfl fun l _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine sum_congr rfl fun ε _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine sum_congr rfl fun εnew _ => by ring
          · exact Finset.sum_comm
        simp_rw [hstep]
        trans ∑ ρ : Fin t → Fin m, ∑ ε : Fin t → Fin d → Bool, ∑ ℓ : Letter d, ∑ l : Fin m, ∑ εnew : Fin d → Bool,
            (mass d t * postW Qd w ρ * ((2 : ℝ)⁻¹) ^ (t * d)) *
              (mass d 1 * Qd.post (ℓ.2 : ℕ) l * ((2 : ℝ)⁻¹) ^ d *
                Φ (t + 1) (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew))
        · rw [Finset.sum_comm]
          refine sum_congr rfl fun ρ _ => Finset.sum_comm
        · rw [Finset.mul_sum]
          refine sum_congr rfl fun ρ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine sum_congr rfl fun ε _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine sum_congr rfl fun ℓ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine sum_congr rfl fun εnew _ => by ring
      rw [hreidx]
      unfold avgSgnT
      refine sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
        (sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left
          (sum_le_sum fun ε _ => mul_le_mul_of_nonneg_left ?_ (by positivity))
          (postW_nonneg Qd w ρ)) (by unfold mass; positivity)
      by_cases hlive : P.bareLiveP t w
      · have hΦ_ext : ∀ ℓ l εnew, Φ (t + 1) (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) =
            (i4L P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) ^ 3 *
              i4T d (i4m d x) K (i4Ang P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew))) *
              Real.exp (-C_step * (SCClkSib.sibB P t w + P.bareCloseInd r_step t w + if t = 0 then 1 else 0)) *
              Real.exp (-C_step * (cumSum P.bareLiveP (SCClkSib.sibB P) t w +
                cumSum P.bareLiveP (P.bareCloseInd r_step) t w + if 0 < t then 1 else 0)) := fun ℓ l εnew => by
          dsimp only [Φ]
          rw [cumSum_ext P.bareLiveP (SCClkSib.sibB P) w ℓ,
            cumSum_ext P.bareLiveP (P.bareCloseInd r_step) w ℓ, if_pos hlive, if_pos hlive]
          have h01 : (if 0 < t + 1 then (1 : ℝ) else 0) =
              (if 0 < t then (1 : ℝ) else 0) + (if t = 0 then (1 : ℝ) else 0) := by
            rcases t with _ | t' <;> simp
          have hexp : Real.exp (-C_step * (cumSum P.bareLiveP (SCClkSib.sibB P) t w + SCClkSib.sibB P t w +
              (cumSum P.bareLiveP (P.bareCloseInd r_step) t w + P.bareCloseInd r_step t w) +
              ((if 0 < t then (1 : ℝ) else 0) + (if t = 0 then (1 : ℝ) else 0)))) =
              Real.exp (-C_step * (SCClkSib.sibB P t w + P.bareCloseInd r_step t w + if t = 0 then 1 else 0)) *
              Real.exp (-C_step * (cumSum P.bareLiveP (SCClkSib.sibB P) t w +
                cumSum P.bareLiveP (P.bareCloseInd r_step) t w + if 0 < t then 1 else 0)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [h01, hexp]; ring
        simp_rw [hΦ_ext]
        set E1 := Real.exp (-C_step * (SCClkSib.sibB P t w + P.bareCloseInd r_step t w + if t = 0 then 1 else 0))
        set E0 := Real.exp (-C_step * (cumSum P.bareLiveP (SCClkSib.sibB P) t w +
            cumSum P.bareLiveP (P.bareCloseInd r_step) t w + if 0 < t then 1 else 0))
        have hpull : ∑ ℓ : Letter d, ∑ l : Fin m, ∑ εnew : Fin d → Bool,
            mass d 1 * Qd.post (ℓ.2 : ℕ) l * ((2 : ℝ)⁻¹) ^ d *
              ((i4L P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) ^ 3 *
                i4T d (i4m d x) K (i4Ang P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew))) * E1 * E0) =
            (∑ ℓ : Letter d, ∑ l : Fin m, ∑ εnew : Fin d → Bool,
              mass d 1 * Qd.post (ℓ.2 : ℕ) l * ((2 : ℝ)⁻¹) ^ d *
                (i4L P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) ^ 3 *
                  i4T d (i4m d x) K (i4Ang P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew)))) * (E1 * E0) := by
          rw [Finset.sum_mul]
          refine sum_congr rfl fun ℓ _ => ?_
          rw [Finset.sum_mul]
          refine sum_congr rfl fun l _ => ?_
          rw [Finset.sum_mul]
          refine sum_congr rfl fun εnew _ => by ring
        rw [hpull]
        have hstep := hone P Qd x y τ hx1 hx2 hy hτ1 hτ2 hm0 hm1 hside hcrit w ρ ε
        have hE_nn : 0 ≤ E1 * E0 := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
        have hmul := mul_le_mul_of_nonneg_right hstep hE_nn
        refine hmul.trans (le_of_eq ?_)
        dsimp only [Φ, E1, E0]
        have hcancel : Real.exp (C_step * (SCClkSib.sibB P t w + P.bareCloseInd r_step t w + if t = 0 then 1 else 0)) *
            Real.exp (-C_step * (SCClkSib.sibB P t w + P.bareCloseInd r_step t w + if t = 0 then 1 else 0)) = 1 := by
          rw [← Real.exp_add]; simp
        calc _ = (i4L P Qd x y τ w ρ ε ^ 3 * i4T d (i4m d x) K (i4Ang P Qd x y τ w ρ ε)) *
              (Real.exp (C_step * (SCClkSib.sibB P t w + P.bareCloseInd r_step t w + if t = 0 then 1 else 0)) *
                Real.exp (-C_step * (SCClkSib.sibB P t w + P.bareCloseInd r_step t w + if t = 0 then 1 else 0))) *
              Real.exp (-C_step * (cumSum P.bareLiveP (SCClkSib.sibB P) t w +
                cumSum P.bareLiveP (P.bareCloseInd r_step) t w + if 0 < t then 1 else 0)) := by ring
          _ = _ := by rw [hcancel, mul_one]
      · have hnone : P.bareRun w = none := by
          unfold DirectedProblem.bareLiveP at hlive
          cases h : P.bareRun w with
          | none => rfl
          | some bs => exfalso; exact hlive (by simp [h])
        have hL0 : i4L P Qd x y τ w ρ ε = 0 := by unfold i4L; simp [hnone]
        have hL1 : ∀ ℓ l εnew, i4L P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) = 0 := fun ℓ l εnew => by
          unfold i4L; rw [P.bareRun_ext, hnone]; simp
        simp [Φ, hL0, hL1]
  intro t
  have hlab_all : ∀ (w : Word d t) (ρ : Fin t → Fin m) (ε : Fin t → Fin d → Bool) k s,
      0 ≤ i4StepLab Qd x y τ w ρ ε k s ∧ i4StepLab Qd x y τ w ρ ε k s ≤ 1 := by
    intro w ρ ε k s; unfold i4StepLab
    split_ifs
    · exact ⟨hm0, hm1⟩
    · unfold i4SideLab dirDs dirEs markOf
      have h := hside (ρ (Fin.rev k)) (decide ((letterAt w k).1.symm s < (letterAt w k).2)) (ε k s)
      by_cases hlt : (letterAt w k).1.symm s < (letterAt w k).2 <;> simpa [hlt] using h
  have hpt_drop : ∀ (w : Word d t) (ρ : Fin t → Fin m) (ε : Fin t → Fin d → Bool),
      i4L P Qd x y τ w ρ ε ^ 3 *
        Real.exp (-C_step * (cumSum P.bareLiveP (SCClkSib.sibB P) t w +
          cumSum P.bareLiveP (P.bareCloseInd r_step) t w)) ≤
      Real.exp (B_T + C_step) * Φ t w ρ ε := by
    intro w ρ ε
    have hL_nn := i4L_nonneg P hd Qd x y τ w ρ ε (hlab_all w ρ ε)
    have hTlo := (i4T_bounds hd hm0 hm1 hK (i4Ang_abs_le P hd Qd x y τ w ρ ε (hlab_all w ρ ε))).1
    have h01 : (if 0 < t then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    have hexp_ge : Real.exp (-C_step) ≤ Real.exp (-C_step * (if 0 < t then (1 : ℝ) else 0)) :=
      Real.exp_le_exp.2 (by nlinarith only [hC_step, h01])
    have h1 : 1 ≤ Real.exp (B_T + C_step) * i4T d (i4m d x) K (i4Ang P Qd x y τ w ρ ε) *
        Real.exp (-C_step * (if 0 < t then (1 : ℝ) else 0)) := by
      calc (1 : ℝ) = Real.exp (B_T + C_step) * Real.exp (-B_T) * Real.exp (-C_step) := by
            rw [← Real.exp_add, ← Real.exp_add]; ring_nf; exact Real.exp_zero.symm
        _ ≤ Real.exp (B_T + C_step) * i4T d (i4m d x) K (i4Ang P Qd x y τ w ρ ε) *
              Real.exp (-C_step * (if 0 < t then (1 : ℝ) else 0)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hTlo (Real.exp_pos _).le) hexp_ge
              (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (by unfold i4T; exact (Real.exp_pos _).le))
    have hmul := mul_le_mul_of_nonneg_left h1
      (mul_nonneg (pow_nonneg hL_nn 3)
        (Real.exp_pos (-C_step * (cumSum P.bareLiveP (SCClkSib.sibB P) t w +
          cumSum P.bareLiveP (P.bareCloseInd r_step) t w))).le)
    rw [mul_one] at hmul
    refine hmul.trans (le_of_eq ?_)
    dsimp only [Φ]
    have hsp : Real.exp (-C_step * (cumSum P.bareLiveP (SCClkSib.sibB P) t w +
        cumSum P.bareLiveP (P.bareCloseInd r_step) t w + if 0 < t then 1 else 0)) =
        Real.exp (-C_step * (cumSum P.bareLiveP (SCClkSib.sibB P) t w +
          cumSum P.bareLiveP (P.bareCloseInd r_step) t w)) *
        Real.exp (-C_step * (if 0 < t then 1 else 0)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsp]; ring
  calc ∑ w : Word d t, mass d t * ∑ ρ : Fin t → Fin m, postW Qd w ρ *
        avgSgnT (d := d) (fun ε => i4L P Qd x y τ w ρ ε ^ 3 *
          Real.exp (-C_step * (cumSum P.bareLiveP (SCClkSib.sibB P) t w +
            cumSum P.bareLiveP (P.bareCloseInd r_step) t w)))
      ≤ ∑ w : Word d t, mass d t * ∑ ρ : Fin t → Fin m, postW Qd w ρ *
          avgSgnT (d := d) (fun ε => Real.exp (B_T + C_step) * Φ t w ρ ε) :=
        sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
          (sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left
            (sum_le_sum fun ε _ => mul_le_mul_of_nonneg_left (hpt_drop w ρ ε) (by positivity))
            (postW_nonneg Qd w ρ)) (by unfold mass; positivity)
    _ = Real.exp (B_T + C_step) * ∑ w : Word d t, mass d t * ∑ ρ : Fin t → Fin m, postW Qd w ρ *
          avgSgnT (d := d) (fun ε => Φ t w ρ ε) := by
        unfold avgSgnT
        rw [Finset.mul_sum]; refine sum_congr rfl fun w _ => ?_
        calc mass d t * ∑ ρ : Fin t → Fin m, postW Qd w ρ * ∑ ε : Fin t → Fin d → Bool,
              ((2 : ℝ)⁻¹) ^ (t * d) * (Real.exp (B_T + C_step) * Φ t w ρ ε)
            = mass d t * ∑ ρ : Fin t → Fin m, Real.exp (B_T + C_step) *
                (postW Qd w ρ * ∑ ε : Fin t → Fin d → Bool, ((2 : ℝ)⁻¹) ^ (t * d) * Φ t w ρ ε) := by
              congr 1; refine sum_congr rfl fun ρ _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              refine sum_congr rfl fun ε _ => by ring
          _ = Real.exp (B_T + C_step) * (mass d t * ∑ ρ : Fin t → Fin m, postW Qd w ρ *
                ∑ ε : Fin t → Fin d → Bool, ((2 : ℝ)⁻¹) ^ (t * d) * Φ t w ρ ε) := by
              rw [← Finset.mul_sum]; ring
    _ ≤ Real.exp (B_T + C_step) * Real.exp B_T := mul_le_mul_of_nonneg_left (hΦ_le t) (Real.exp_pos _).le
    _ = C_iter := by dsimp only [C_iter]; rw [← Real.exp_add]; congr 1; ring

end Iteration

/-! ## §9. Accounting (`Hlab ≤ e^{C R} U L_t`), Hölder with (C3), and `i4_soft_proof` -/

section HlabAndMain

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
private lemma cumSum_eq_sum_stepHist_i4 (live : LiveP d) (a : Fn d) :
    ∀ {t : ℕ} (w : Word d t),
      cumSum live a t w = ∑ k : Fin t,
        if live (stepHist t w (Fin.rev k)).1 (stepHist t w (Fin.rev k)).2 then
          a (stepHist t w (Fin.rev k)).1 (stepHist t w (Fin.rev k)).2
        else 0
  | 0, _ => by simp [cumSum]
  | t + 1, w => by
    rw [cumSum, Fin.sum_univ_castSucc, cumSum_eq_sum_stepHist_i4 live a (Fin.tail w)]
    congr 1
    · refine sum_congr rfl fun k _ => by rw [Fin.rev_castSucc, stepHist_succ]
    · rw [Fin.rev_last, stepHist_zero]

private lemma live_stepHist_i4 (P : DirectedProblem V d) :
    ∀ {t : ℕ} {w : Word d t}, P.live w → ∀ k : Fin t, P.live (stepHist t w (Fin.rev k)).2
  | 0, _, _, k => k.elim0
  | t + 1, w, hw, k => by
    have htail : P.live (Fin.tail w) := P.sdl_live_tail w hw
    refine Fin.lastCases ?_ (fun k' => ?_) k
    · rw [Fin.rev_last, stepHist_zero]; exact htail
    · rw [Fin.rev_castSucc, stepHist_succ]; exact live_stepHist_i4 P htail k'

private lemma bareAt_pred_eq (P : DirectedProblem V d) :
    ∀ {t : ℕ} (w : Word d t) {bs : BareState V}, P.bareRun w = some bs →
      ∀ (k : Fin t) (hk : 0 < k.1) {bsk : BareState V}, bareAt P w k = some bsk →
        bsk.pred = some (pivAt P w ⟨k.1 - 1, by omega⟩)
  | 0, _, _, _, k, _, _, _ => k.elim0
  | t + 1, w, bs, hbs, k, hk, bsk, hbsk => by
    have hw : w = ext (Fin.tail w) (w 0) := (Fin.cons_self_tail w).symm
    have hbs' := hbs
    rw [hw, P.bareRun_ext] at hbs'
    obtain ⟨bs0, hbs0, _⟩ := Option.bind_eq_some_iff.1 hbs'
    refine Fin.lastCases ?_ (fun k' => ?_) k hk hbsk
    · intro hk' hbsk'
      rw [AH.bareAt_last, hbs0] at hbsk'
      have heq : bs0 = bsk := Option.some.inj hbsk'
      subst heq
      have I0 := bareRun_inv P (Fin.tail w) bs0 hbs0
      have hne : bs0.pred ≠ none := fun h => by
        have := (I0.pred_none h).1
        simp [Fin.last] at hk'; omega
      rcases Option.ne_none_iff_exists'.1 hne with ⟨x, hx⟩
      obtain ⟨_, _, ht0, hxeq, _⟩ := I0.pred_some x hx
      rw [hx, hxeq]
      congr 1
      have hfin : (⟨(Fin.last t).1 - 1, by omega⟩ : Fin (t + 1)) =
          (⟨t - 1, Nat.sub_lt ht0 zero_lt_one⟩ : Fin t).castSucc := by ext; simp [Fin.last]
      rw [hfin, AH.pivAt_castSucc]
    · intro hk' hbsk'
      rw [AH.bareAt_castSucc] at hbsk'
      have hres := bareAt_pred_eq P (Fin.tail w) hbs0 k' hk' hbsk'
      rw [hres]
      congr 1
      have hfin : (⟨k'.castSucc.1 - 1, by omega⟩ : Fin (t + 1)) =
          (⟨k'.1 - 1, by omega⟩ : Fin t).castSucc := by ext; rfl
      rw [hfin, AH.pivAt_castSucc]

/-- Pointwise comparison `‖Hlab‖ ≤ δ₀⁻¹ · exp(2 d log(q⁻¹) R_t) · U_t · L_t` on every live word. -/
private lemma i4_Hlab_le_i4L (hd : 2 ≤ d) (P : DirectedProblem V d) (Dp : V → ℝ)
    (hDp0 : ∀ v, 0 ≤ Dp v) (hDp2 : ∀ v, Dp v ≤ 2) (rb bexp : ℕ)
    {m t : ℕ} (Qd : Quadrature d m) (x y τ δ₀ : ℝ) (hδ₀ : 0 < δ₀)
    (hm_lo : δ₀ ≤ i4m d x) (hm_hi : i4m d x ≤ 1 - δ₀)
    (w : Word d t) (ρ : Fin t → Fin m) (ε : Fin t → Fin d → Bool)
    (hside_lo : ∀ k s, δ₀ ≤ i4SideLab Qd x y τ w ρ ε k s)
    (hside_hi : ∀ k s, i4SideLab Qd x y τ w ρ ε k s ≤ 1 - δ₀)
    (hlive : P.live w) :
    ‖Hlab P Dp rb bexp w (fun k s => slotLab Qd w ρ (x : ℂ) (y : ℂ) k s +
        ((τ * SCProb.sgn (ε k s) : ℝ) : ℂ))‖ ≤
      δ₀⁻¹ * Real.exp (2 * (d : ℝ) * Real.log ((qd d)⁻¹) * P.dampCharge Dp rb t w) *
        P.dampU Dp rb bexp t w * i4L P Qd x y τ w ρ ε := by
  classical
  have hq := qd_pos hd
  have hq1 := qd_lt_one hd
  have hinvq_ge1 : 1 ≤ (qd d)⁻¹ := (one_le_inv₀ hq).2 hq1.le
  have hbl : P.bareLiveP t w := P.sdl_bareLive_of_live w hlive
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hbl
  have I := bareRun_inv P w bs hbs
  have hlab_real : ∀ k s, slotLab Qd w ρ (x : ℂ) (y : ℂ) k s + ((τ * SCProb.sgn (ε k s) : ℝ) : ℂ) =
      ((i4SideLab Qd x y τ w ρ ε k s : ℝ) : ℂ) := fun k s => by
    unfold slotLab i4SideLab; push_cast; ring
  have hlab_step_nn : ∀ k s, 0 ≤ i4StepLab Qd x y τ w ρ ε k s := fun k s => by
    unfold i4StepLab; split_ifs <;> linarith [hside_lo k s]
  have hfac_nn : ∀ (I0 : Finset V) (a : ℝ) (o : Option V), 0 ≤ a → a ≤ 1 - δ₀ →
      0 ≤ 1 + a * Xsp (d := d) I0 o := by
    intro I0 a o ha0 ha1
    cases o with
    | none => rw [ell_none_eq_lFac0 hd a I0]; exact le_trans zero_le_one (lFac0_bounds hd ha0 (by linarith)).1
    | some u =>
      rw [ell_eq_lFac0_mul hd a ha0 I0 u]
      have h1 := le_trans zero_le_one (lFac0_bounds hd ha0 (by linarith)).1
      split_ifs
      · exact mul_nonneg h1 (lMult_bounds hd ha0 (by linarith)).1
      · exact mul_nonneg h1 zero_le_one
  have hH_real : Hlab P Dp rb bexp w (fun k s => slotLab Qd w ρ (x : ℂ) (y : ℂ) k s +
        ((τ * SCProb.sgn (ε k s) : ℝ) : ℂ)) =
      ((P.dampU Dp rb bexp t w * (qd d)⁻¹ ^ t *
        ∑ J ∈ indepSets P.G P.S,
          (gibbsW P J * ∏ k : Fin t, (1 - spinV J (pivAt P w k))) *
            ∏ k : Fin t, ∏ s ∈ sideSlots (letterAt w k),
              (1 + i4SideLab Qd x y τ w ρ ε k s * Xsp (d := d) J (slotAt P w k s)) : ℝ) : ℂ) := by
    have hbl' : (P.bareRun w).isSome = true := hbl
    unfold Hlab; rw [if_pos hbl']
    simp_rw [hlab_real]; push_cast; rfl
  have hU_nn : 0 ≤ P.dampU Dp rb bexp t w :=
    (AH.dampU_antitone P (fun v => ⟨hDp0 v, hDp2 v⟩) le_rfl le_rfl t w).1
  have hterm_nn : ∀ J ∈ indepSets P.G P.S,
      0 ≤ (gibbsW P J * ∏ k : Fin t, (1 - spinV J (pivAt P w k))) *
        ∏ k : Fin t, ∏ s ∈ sideSlots (letterAt w k),
          (1 + i4SideLab Qd x y τ w ρ ε k s * Xsp (d := d) J (slotAt P w k s)) := by
    intro J _
    refine mul_nonneg (mul_nonneg ?_ (prod_nonneg fun k _ => ?_))
      (prod_nonneg fun k _ => prod_nonneg fun s _ =>
        hfac_nn J _ _ (by linarith [hside_lo k s]) (hside_hi k s))
    · unfold gibbsW; exact div_nonneg (pow_nonneg (lamc_pos hd).le _) (Z_pos (G := P.G) (lamc_pos hd).le P.S).le
    · unfold spinV; split_ifs <;> norm_num
  rw [hH_real, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hU_nn (pow_nonneg (inv_nonneg.2 hq.le) t))
    (sum_nonneg hterm_nn))]
  have hsum_rem : ∑ J ∈ indepSets P.G P.S,
        (gibbsW P J * ∏ k : Fin t, (1 - spinV J (pivAt P w k))) *
          ∏ k : Fin t, ∏ s ∈ sideSlots (letterAt w k),
            (1 + i4SideLab Qd x y τ w ρ ε k s * Xsp (d := d) J (slotAt P w k s)) =
      (Z P.GS (lamc d) P.S)⁻¹ * ∑ J ∈ indepSets P.GS (remV P w), lamc d ^ J.card *
        ∏ k : Fin t, ∏ s ∈ sideSlots (letterAt w k),
          (1 + i4SideLab Qd x y τ w ρ ε k s * Xsp (d := d) J (slotAt P w k s)) := by
    rw [Finset.mul_sum]
    have hfilt : indepSets P.GS (remV P w) = (indepSets P.G P.S).filter (fun J => ∀ k : Fin t, pivAt P w k ∉ J) := by
      unfold remV; rw [indepSets_GS_eq_G P sdiff_subset]
      ext J; simp only [mem_filter, SCClock.mem_indepSets, pivSet, subset_iff, mem_sdiff, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨fun x hx => (h1 hx).1, h2⟩, fun k hk => (h1 hk).2 ⟨k, rfl⟩⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨fun x hx => ⟨h1 hx, by rintro ⟨k, rfl⟩; exact h3 k hx⟩, h2⟩
    rw [hfilt, Finset.sum_filter]
    refine sum_congr rfl fun J _ => ?_
    by_cases hJ : ∀ k : Fin t, pivAt P w k ∉ J
    · rw [if_pos hJ]
      have h1 : ∏ k : Fin t, (1 - spinV J (pivAt P w k)) = 1 :=
        prod_eq_one fun k _ => by unfold spinV; simp [hJ k]
      rw [h1, mul_one]; unfold gibbsW; rw [Z_GS_eq_G]; ring
    · rw [if_neg hJ]
      push Not at hJ
      obtain ⟨k, hk⟩ := hJ
      have h0 : ∏ k' : Fin t, (1 - spinV J (pivAt P w k')) = 0 :=
        Finset.prod_eq_zero (mem_univ k) (by unfold spinV; simp [hk])
      rw [h0, mul_zero, zero_mul]
  rw [hsum_rem, i4L_eq_sum P hd Qd x y τ w ρ ε hlab_step_nn hbl]
  let Bad : Finset (Fin t × Fin d) := univ.filter (fun p =>
    p.2 ∈ sideSlots (letterAt w p.1) ∧ ¬ ∃ u ∈ remV P w, slotAt P w p.1 p.2 = some u)
  have hprod_le : ∀ J ∈ indepSets P.GS (remV P w),
      ∏ k : Fin t, ∏ s ∈ sideSlots (letterAt w k),
          (1 + i4SideLab Qd x y τ w ρ ε k s * Xsp (d := d) J (slotAt P w k s)) ≤
        δ₀⁻¹ * (qd d)⁻¹ ^ Bad.card *
          ∏ k : Fin t, ∏ s : Fin d,
            if ∃ u ∈ remV P w, slotAt P w k s = some u then
              1 + i4StepLab Qd x y τ w ρ ε k s * Xsp (d := d) J (slotAt P w k s)
            else 1 := by
    intro J hJ
    have hJsub : J ⊆ remV P w := (SCClock.mem_indepSets.1 hJ).1
    have hrhs_split : ∏ k : Fin t, ∏ s : Fin d,
          (if ∃ u ∈ remV P w, slotAt P w k s = some u then
            1 + i4StepLab Qd x y τ w ρ ε k s * Xsp (d := d) J (slotAt P w k s)
          else 1) =
        (∏ k : Fin t,
          if ∃ u ∈ remV P w, slotAt P w k ((letterAt w k).1 (letterAt w k).2) = some u then
            1 + i4m d x * Xsp (d := d) J (slotAt P w k ((letterAt w k).1 (letterAt w k).2))
          else 1) *
        (∏ k : Fin t, ∏ s ∈ sideSlots (letterAt w k),
          if ∃ u ∈ remV P w, slotAt P w k s = some u then
            1 + i4SideLab Qd x y τ w ρ ε k s * Xsp (d := d) J (slotAt P w k s)
          else 1) := by
      rw [← Finset.prod_mul_distrib]
      refine prod_congr rfl fun k _ => ?_
      set ck := (letterAt w k).1 (letterAt w k).2
      have hside_eq : sideSlots (letterAt w k) = univ.erase ck := by ext s; simp [sideSlots, ck]
      rw [hside_eq, ← Finset.mul_prod_erase univ _ (mem_univ ck)]
      congr 1
      · unfold i4StepLab; simp [ck]
      · refine prod_congr rfl fun s hs => ?_
        unfold i4StepLab; rw [if_neg (mem_erase.1 hs).1]
    rw [hrhs_split]
    have hchosen_ge : δ₀ ≤ ∏ k : Fin t,
        if ∃ u ∈ remV P w, slotAt P w k ((letterAt w k).1 (letterAt w k).2) = some u then
          1 + i4m d x * Xsp (d := d) J (slotAt P w k ((letterAt w k).1 (letterAt w k).2))
        else 1 := by
      rcases t with _ | t'
      · simp; linarith
      · rw [Fin.prod_univ_castSucc]
        have hprev : ∏ k : Fin t',
            (if ∃ u ∈ remV P w, slotAt P w k.castSucc ((letterAt w k.castSucc).1 (letterAt w k.castSucc).2) = some u then
              1 + i4m d x * Xsp (d := d) J (slotAt P w k.castSucc ((letterAt w k.castSucc).1 (letterAt w k.castSucc).2))
            else 1) = 1 := by
          refine prod_eq_one fun k _ => ?_
          rw [if_neg]
          rintro ⟨u, hu_rem, hslot⟩
          have hnext := I.slot_next k.castSucc (by simp)
          rw [hslot] at hnext
          have heq : u = pivAt P w ⟨k.1 + 1, by omega⟩ := Option.some.inj hnext
          exact (mem_sdiff.1 hu_rem).2 (heq ▸ mem_image.2 ⟨⟨k.1 + 1, by omega⟩, mem_univ _, rfl⟩)
        rw [hprev, one_mul]
        split_ifs with hlast
        · obtain ⟨u, _, hslot⟩ := hlast
          rw [hslot, ell_eq_lFac0_mul hd (i4m d x) (by linarith) J u]
          by_cases huJ : u ∈ J
          · rw [if_pos huJ]
            have hfac_pos : 0 < lFac0 d (i4m d x) := lt_of_lt_of_le zero_lt_one (lFac0_bounds hd (by linarith) (by linarith)).1
            have hlm : lFac0 d (i4m d x) * lMult d (i4m d x) = 1 - i4m d x := by
              unfold lMult; exact mul_div_cancel₀ _ hfac_pos.ne'
            rw [hlm]; linarith
          · rw [if_neg huJ, mul_one]
            exact le_trans (by linarith) (lFac0_bounds hd (by linarith) (by linarith)).1
        · linarith
    have hside_le : ∏ k : Fin t, ∏ s ∈ sideSlots (letterAt w k),
          (1 + i4SideLab Qd x y τ w ρ ε k s * Xsp (d := d) J (slotAt P w k s)) ≤
        (qd d)⁻¹ ^ Bad.card *
          ∏ k : Fin t, ∏ s ∈ sideSlots (letterAt w k),
            if ∃ u ∈ remV P w, slotAt P w k s = some u then
              1 + i4SideLab Qd x y τ w ρ ε k s * Xsp (d := d) J (slotAt P w k s)
            else 1 := by
      have hbad_pow : (qd d)⁻¹ ^ Bad.card =
          ∏ k : Fin t, ∏ s ∈ sideSlots (letterAt w k),
            if ∃ u ∈ remV P w, slotAt P w k s = some u then 1 else (qd d)⁻¹ := by
        rw [← Finset.prod_const]
        have hBad_eq : Bad = ((univ : Finset (Fin t)).sigma (fun k =>
            (sideSlots (letterAt w k)).filter (fun s => ¬ ∃ u ∈ remV P w, slotAt P w k s = some u))).map
            ⟨fun p => (p.1, p.2), fun a b h => by cases a; cases b; cases h; rfl⟩ := by
          ext ⟨k, s⟩
          simp only [Bad, mem_filter, mem_univ, true_and, mem_map, mem_sigma]
          constructor
          · intro h; exact ⟨⟨k, s⟩, h, rfl⟩
          · rintro ⟨⟨k', s'⟩, h, heq⟩; cases heq; exact h
        rw [hBad_eq, Finset.prod_map, Finset.prod_sigma]
        refine prod_congr rfl fun k _ => ?_
        rw [Finset.prod_filter]
        exact prod_congr rfl fun s _ => by split_ifs <;> rfl
      rw [hbad_pow, ← Finset.prod_mul_distrib]
      refine prod_le_prod₀ (fun k _ => prod_nonneg fun s _ => hfac_nn J _ _ (by linarith [hside_lo k s]) (hside_hi k s))
        fun k _ => ?_
      rw [← Finset.prod_mul_distrib]
      refine prod_le_prod₀ (fun s _ => hfac_nn J _ _ (by linarith [hside_lo k s]) (hside_hi k s)) fun s _ => ?_
      by_cases hex : ∃ u ∈ remV P w, slotAt P w k s = some u
      · rw [if_pos hex, if_pos hex, one_mul]
      · rw [if_neg hex, if_neg hex, mul_one]
        cases hslot : slotAt P w k s with
        | none =>
          rw [ell_none_eq_lFac0 hd]
          exact (lFac0_bounds hd (by linarith [hside_lo k s]) (by linarith [hside_hi k s])).2
        | some u =>
          have hu_not_rem : u ∉ remV P w := fun hu => hex ⟨u, hu, hslot⟩
          have hu_not_J : u ∉ J := fun hu => hu_not_rem (hJsub hu)
          rw [ell_eq_lFac0_mul hd _ (by linarith [hside_lo k s]) J u, if_neg hu_not_J, mul_one]
          exact (lFac0_bounds hd (by linarith [hside_lo k s]) (by linarith [hside_hi k s])).2
    have hside_rhs_nn : 0 ≤ ∏ k : Fin t, ∏ s ∈ sideSlots (letterAt w k),
        if ∃ u ∈ remV P w, slotAt P w k s = some u then
          1 + i4SideLab Qd x y τ w ρ ε k s * Xsp (d := d) J (slotAt P w k s)
        else 1 :=
      prod_nonneg fun k _ => prod_nonneg fun s _ => by
        split_ifs
        · exact hfac_nn J _ _ (by linarith [hside_lo k s]) (hside_hi k s)
        · exact zero_le_one
    have h1 : 1 ≤ δ₀⁻¹ * ∏ k : Fin t,
        if ∃ u ∈ remV P w, slotAt P w k ((letterAt w k).1 (letterAt w k).2) = some u then
          1 + i4m d x * Xsp (d := d) J (slotAt P w k ((letterAt w k).1 (letterAt w k).2))
        else 1 := by
      have := mul_le_mul_of_nonneg_left hchosen_ge (inv_pos.2 hδ₀).le
      rwa [inv_mul_cancel₀ hδ₀.ne'] at this
    calc ∏ k : Fin t, ∏ s ∈ sideSlots (letterAt w k),
            (1 + i4SideLab Qd x y τ w ρ ε k s * Xsp (d := d) J (slotAt P w k s))
        ≤ (qd d)⁻¹ ^ Bad.card *
            ∏ k : Fin t, ∏ s ∈ sideSlots (letterAt w k),
              if ∃ u ∈ remV P w, slotAt P w k s = some u then
                1 + i4SideLab Qd x y τ w ρ ε k s * Xsp (d := d) J (slotAt P w k s)
              else 1 := hside_le
      _ = 1 * ((qd d)⁻¹ ^ Bad.card * _) := (one_mul _).symm
      _ ≤ (δ₀⁻¹ * _) * ((qd d)⁻¹ ^ Bad.card * _) :=
          mul_le_mul_of_nonneg_right h1 (mul_nonneg (pow_nonneg (inv_nonneg.2 hq.le) _) hside_rhs_nn)
      _ = _ := by ring
  have hBad_card : (Bad.card : ℝ) ≤ 2 * (d : ℝ) * P.dampCharge Dp rb t w := by
    let FlagK : Finset (Fin t) := univ.filter (fun k : Fin t =>
      P.bareClose (rb + 1) (stepHist t w (Fin.rev k)).2)
    let Bad1 : Finset (Fin t × Fin d) := Bad.filter (fun p => p.1 ∈ FlagK)
    let Bad2 : Finset (Fin t × Fin d) := Bad.filter (fun p => p.1 ∉ FlagK)
    have hBad_split : Bad.card = Bad1.card + Bad2.card :=
      (Finset.card_filter_add_card_filter_not (s := Bad) (p := fun p => p.1 ∈ FlagK)).symm
    have hBad1_le : Bad1.card ≤ d * FlagK.card := by
      have hsub : Bad1 ⊆ FlagK ×ˢ (univ : Finset (Fin d)) := fun p hp => by
        rw [mem_product]; exact ⟨(mem_filter.1 hp).2, mem_univ _⟩
      calc Bad1.card ≤ (FlagK ×ˢ (univ : Finset (Fin d))).card := card_le_card hsub
        _ = FlagK.card * d := by rw [card_product, card_univ, Fintype.card_fin]
        _ = d * FlagK.card := Nat.mul_comm _ _
    have hBad2_le : Bad2.card ≤ d * FlagK.card := by
      have hmap : ∀ p ∈ Bad2, ∃ q : Fin t × Fin d, q ∈ FlagK ×ˢ (univ : Finset (Fin d)) ∧
          slotAt P w p.1 p.2 = some (pivAt P w q.1) ∧ slotAt P w q.1 q.2 = some (pivAt P w p.1) := by
        intro ⟨k, s⟩ hp
        have hBadp := (mem_filter.1 hp).1
        have hkNotF : k ∉ FlagK := (mem_filter.1 hp).2
        have hside_s : s ∈ sideSlots (letterAt w k) := (mem_filter.1 hBadp).2.1
        have hnotrem : ¬ ∃ u ∈ remV P w, slotAt P w k s = some u := (mem_filter.1 hBadp).2.2
        obtain ⟨bsk, hbsk, hcurk, _, hle_k, _, _⟩ := I.bareAt_some k
        have hnot1 : ¬ P.bareClose 1 (stepHist t w (Fin.rev k)).2 := fun h1 =>
          hkNotF (mem_filter.2 ⟨mem_univ k, AH.bareClose_mono P (Nat.succ_le_succ (Nat.zero_le rb)) h1⟩)
        have hall1 : AllLive P.bareLiveP 1 (stepHist t w (Fin.rev k)).1 (stepHist t w (Fin.rev k)).2 :=
          not_not.1 hnot1
        have hlive1 : P.bareLiveP _ (ext (stepHist t w (Fin.rev k)).2 (1, s)) := (hall1 (1, s)).1
        unfold DirectedProblem.bareLiveP at hlive1
        have hbsk' : P.bareRun (stepHist t w (Fin.rev k)).2 = some bsk := hbsk
        rw [P.bareRun_ext, hbsk', Option.bind_some] at hlive1
        unfold DirectedProblem.bareStep at hlive1
        simp only [Equiv.Perm.coe_one, id_eq] at hlive1
        cases hs : P.slots bsk.cur bsk.pred s with
        | none => rw [hs] at hlive1; simp at hlive1
        | some u =>
          rw [hs] at hlive1; dsimp only at hlive1
          split_ifs at hlive1 with hu
          · obtain ⟨huS, hunv⟩ := hu
            have hslot_u : slotAt P w k s = some u := by unfold slotAt; rw [hbsk]; exact hs
            have hu_piv : u ∈ pivSet P w := by
              by_contra hnp; exact hnotrem ⟨u, mem_sdiff.2 ⟨huS, hnp⟩, hslot_u⟩
            rcases mem_image.1 hu_piv with ⟨k', _, hk'eq⟩
            have hlt : k < k' := by
              by_contra hle; exact hunv (hk'eq ▸ hle_k k' (not_lt.1 hle))
            have hlt2 : k.1 + 1 < k'.1 := by
              have hne1 : k'.1 ≠ k.1 + 1 := by
                intro heq
                have hnext := I.slot_next k (by omega)
                have hpk' : pivAt P w k' = pivAt P w ⟨k.1 + 1, by omega⟩ := by
                  congr 1; exact Fin.ext heq
                rw [← hpk', hk'eq] at hnext
                have hsc : s = (letterAt w k).1 (letterAt w k).2 := by
                  unfold slotAt at hslot_u hnext; rw [hbsk] at hslot_u hnext
                  exact P.slot_inj _ _ _ _ _ hslot_u hnext
                exact (mem_filter.1 hside_s).2 hsc
              omega
            obtain ⟨bsk', hbsk', hcurk', _, hle_k', _, _⟩ := I.bareAt_some k'
            have hpredk' := bareAt_pred_eq P w hbs k' (by omega) hbsk'
            have hadj_uk : P.G.Adj bsk'.cur (pivAt P w k) := by
              rw [hcurk', hk'eq, ← hcurk]; exact (P.slot_adj _ _ _ _ hs).1.symm
            have hpk_S : pivAt P w k ∈ P.S :=
              I.visited_sub (I.visited_eq ▸ mem_insert_of_mem (mem_image.2 ⟨k, mem_univ _, rfl⟩))
            have hne_pred : bsk'.pred ≠ some (pivAt P w k) := by
              rw [hpredk']; intro h
              have hfin : (⟨k'.1 - 1, by omega⟩ : Fin t) = k := I.piv_inj (Option.some.inj h)
              have : k'.1 - 1 = k.1 := congrArg Fin.val hfin
              omega
            have hpred_adj : ∀ z, bsk'.pred = some z → P.G.Adj bsk'.cur z := fun z hz => by
              have I' := bareRun_inv P (stepHist t w (Fin.rev k')).2 bsk' hbsk'
              exact (I'.pred_some z hz).2.1
            obtain ⟨j, hj⟩ := P.slot_cover bsk'.cur bsk'.pred (pivAt P w k) hpk_S hadj_uk hne_pred
              (by rw [hpredk']; simp) hpred_adj
            have hk'F : k' ∈ FlagK := by
              rw [mem_filter]; refine ⟨mem_univ k', AH.bareClose_mono P (Nat.succ_le_succ (Nat.zero_le rb)) ?_⟩
              intro hall'
              have hlv := (hall' (1, j)).1
              unfold DirectedProblem.bareLiveP at hlv
              have hbsk'' : P.bareRun (stepHist t w (Fin.rev k')).2 = some bsk' := hbsk'
              rw [P.bareRun_ext, hbsk'', Option.bind_some] at hlv
              unfold DirectedProblem.bareStep at hlv
              simp only [Equiv.Perm.coe_one, id_eq, hj] at hlv
              have hpk_vis : pivAt P w k ∈ bsk'.visited := hle_k' k hlt.le
              simp [hpk_vis] at hlv
            refine ⟨(k', j), mem_product.2 ⟨hk'F, mem_univ j⟩, ?_, ?_⟩
            · rw [hslot_u, hk'eq]
            · unfold slotAt; rw [hbsk']; exact hj
          · simp at hlive1
      let f : Fin t × Fin d → Fin t × Fin d := fun p =>
        if hp : p ∈ Bad2 then (hmap p hp).choose else (p.1, p.2)
      have hf_maps : Set.MapsTo f (Bad2 : Set _) ((FlagK ×ˢ (univ : Finset (Fin d)) : Finset _) : Set _) := fun p hp => by
        dsimp only [f]; rw [dif_pos (mem_coe.1 hp)]; exact mem_coe.2 (hmap p (mem_coe.1 hp)).choose_spec.1
      have hf_inj : Set.InjOn f (Bad2 : Set _) := by
        intro p₁ hp₁ p₂ hp₂ heq
        dsimp only [f] at heq
        rw [dif_pos (mem_coe.1 hp₁), dif_pos (mem_coe.1 hp₂)] at heq
        have h1 := (hmap p₁ (mem_coe.1 hp₁)).choose_spec.2
        have h2 := (hmap p₂ (mem_coe.1 hp₂)).choose_spec.2
        rw [heq] at h1
        have hpiv_eq : pivAt P w p₁.1 = pivAt P w p₂.1 := Option.some.inj (h1.2.symm.trans h2.2)
        have hk_eq : p₁.1 = p₂.1 := I.piv_inj hpiv_eq
        have hs_eq : p₁.2 = p₂.2 := by
          obtain ⟨bs1, hbs1, _, _, _, _, _⟩ := I.bareAt_some p₁.1
          set q := (hmap p₂ (mem_coe.1 hp₂)).choose
          have h1s : slotAt P w p₁.1 p₁.2 = some (pivAt P w q.1) := h1.1
          have h2s : slotAt P w p₂.1 p₂.2 = some (pivAt P w q.1) := h2.1
          rw [← hk_eq] at h2s
          unfold slotAt at h1s h2s; rw [hbs1] at h1s h2s
          exact P.slot_inj _ _ _ _ _ h1s h2s
        exact Prod.ext hk_eq hs_eq
      calc Bad2.card ≤ (FlagK ×ˢ (univ : Finset (Fin d))).card :=
            Finset.card_le_card_of_injOn f hf_maps hf_inj
        _ = FlagK.card * d := by rw [card_product, card_univ, Fintype.card_fin]
        _ = d * FlagK.card := Nat.mul_comm _ _
    have hFlag_le_R : (FlagK.card : ℝ) ≤ P.dampCharge Dp rb t w := by
      unfold DirectedProblem.dampCharge
      rw [cumSum_eq_sum_stepHist_i4]
      have hcard : (FlagK.card : ℝ) = ∑ k : Fin t,
          if P.bareClose (rb + 1) (stepHist t w (Fin.rev k)).2 then (1 : ℝ) else 0 := by
        rw [Finset.sum_boole]
      rw [hcard]
      refine sum_le_sum fun k _ => ?_
      have hlv : P.liveP (stepHist t w (Fin.rev k)).1 (stepHist t w (Fin.rev k)).2 :=
        live_stepHist_i4 P hlive k
      rw [if_pos hlv]
      have hcd_nn : 0 ≤ P.chargeD Dp (stepHist t w (Fin.rev k)).1 (stepHist t w (Fin.rev k)).2 := by
        unfold DirectedProblem.chargeD
        cases P.run (stepHist t w (Fin.rev k)).2 with
        | none => exact le_rfl
        | some st => exact hDp0 st.cur
      unfold DirectedProblem.bareCloseInd
      linarith
    have hBad_nat : Bad.card ≤ 2 * d * FlagK.card := by
      calc Bad.card = Bad1.card + Bad2.card := hBad_split
        _ ≤ d * FlagK.card + d * FlagK.card := Nat.add_le_add hBad1_le hBad2_le
        _ = 2 * d * FlagK.card := by ring
    have hBad_real : (Bad.card : ℝ) ≤ 2 * (d : ℝ) * (FlagK.card : ℝ) := by exact_mod_cast hBad_nat
    exact hBad_real.trans (mul_le_mul_of_nonneg_left hFlag_le_R (by positivity))
  have hpow_le : (qd d)⁻¹ ^ Bad.card ≤ Real.exp (2 * (d : ℝ) * Real.log ((qd d)⁻¹) * P.dampCharge Dp rb t w) := by
    rw [← Real.exp_log (pow_pos (inv_pos.2 hq) _), Real.log_pow]
    refine Real.exp_le_exp.2 ?_
    have hlog_nn : 0 ≤ Real.log ((qd d)⁻¹) := Real.log_nonneg hinvq_ge1
    calc (Bad.card : ℝ) * Real.log ((qd d)⁻¹)
        ≤ (2 * (d : ℝ) * P.dampCharge Dp rb t w) * Real.log ((qd d)⁻¹) :=
          mul_le_mul_of_nonneg_right hBad_card hlog_nn
      _ = 2 * (d : ℝ) * Real.log ((qd d)⁻¹) * P.dampCharge Dp rb t w := by ring
  have hsum_le : ∑ J ∈ indepSets P.GS (remV P w), lamc d ^ J.card *
        ∏ k : Fin t, ∏ s ∈ sideSlots (letterAt w k),
          (1 + i4SideLab Qd x y τ w ρ ε k s * Xsp (d := d) J (slotAt P w k s)) ≤
      δ₀⁻¹ * Real.exp (2 * (d : ℝ) * Real.log ((qd d)⁻¹) * P.dampCharge Dp rb t w) *
        ∑ J ∈ indepSets P.GS (remV P w), lamc d ^ J.card *
          ∏ k : Fin t, ∏ s : Fin d,
            if ∃ u ∈ remV P w, slotAt P w k s = some u then
              1 + i4StepLab Qd x y τ w ρ ε k s * Xsp (d := d) J (slotAt P w k s)
            else 1 := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun J hJ => ?_
    have h1 := hprod_le J hJ
    have hprod_rhs_nn : 0 ≤ ∏ k : Fin t, ∏ s : Fin d,
        if ∃ u ∈ remV P w, slotAt P w k s = some u then
          1 + i4StepLab Qd x y τ w ρ ε k s * Xsp (d := d) J (slotAt P w k s)
        else 1 :=
      prod_nonneg fun k _ => prod_nonneg fun s _ => by
        split_ifs
        · unfold i4StepLab; split_ifs
          · exact hfac_nn J _ _ (by linarith) hm_hi
          · exact hfac_nn J _ _ (by linarith [hside_lo k s]) (hside_hi k s)
        · exact zero_le_one
    have h2 : δ₀⁻¹ * (qd d)⁻¹ ^ Bad.card *
          (∏ k : Fin t, ∏ s : Fin d, if ∃ u ∈ remV P w, slotAt P w k s = some u then
            1 + i4StepLab Qd x y τ w ρ ε k s * Xsp (d := d) J (slotAt P w k s) else 1) ≤
        δ₀⁻¹ * Real.exp (2 * (d : ℝ) * Real.log ((qd d)⁻¹) * P.dampCharge Dp rb t w) *
          (∏ k : Fin t, ∏ s : Fin d, if ∃ u ∈ remV P w, slotAt P w k s = some u then
            1 + i4StepLab Qd x y τ w ρ ε k s * Xsp (d := d) J (slotAt P w k s) else 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (inv_pos.2 hδ₀).le) hprod_rhs_nn
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (pow_nonneg (lamc_pos hd).le J.card)
    linarith only [h3, (show lamc d ^ J.card *
      (δ₀⁻¹ * Real.exp (2 * (d : ℝ) * Real.log ((qd d)⁻¹) * P.dampCharge Dp rb t w) *
        ∏ k : Fin t, ∏ s : Fin d, if ∃ u ∈ remV P w, slotAt P w k s = some u then
          1 + i4StepLab Qd x y τ w ρ ε k s * Xsp (d := d) J (slotAt P w k s) else 1) =
      δ₀⁻¹ * Real.exp (2 * (d : ℝ) * Real.log ((qd d)⁻¹) * P.dampCharge Dp rb t w) *
        (lamc d ^ J.card * ∏ k : Fin t, ∏ s : Fin d, if ∃ u ∈ remV P w, slotAt P w k s = some u then
          1 + i4StepLab Qd x y τ w ρ ε k s * Xsp (d := d) J (slotAt P w k s) else 1) by ring)]
  have hZpos : 0 < Z P.GS (lamc d) P.S := Z_pos (G := P.GS) (lamc_pos hd).le P.S
  have hmul := mul_le_mul_of_nonneg_left hsum_le
    (mul_nonneg (mul_nonneg hU_nn (pow_nonneg (inv_nonneg.2 hq.le) t)) (inv_pos.2 hZpos).le)
  calc _ = P.dampU Dp rb bexp t w * (qd d)⁻¹ ^ t * (Z P.GS (lamc d) P.S)⁻¹ *
          ∑ J ∈ indepSets P.GS (remV P w), lamc d ^ J.card *
            ∏ k : Fin t, ∏ s ∈ sideSlots (letterAt w k),
              (1 + i4SideLab Qd x y τ w ρ ε k s * Xsp (d := d) J (slotAt P w k s)) := by ring
    _ ≤ _ := hmul
    _ = _ := by field_simp [hZpos.ne']

/-- On a live word with `r ≤ rb + 1` and `P.DampSandwich Dp n`, both `sibR P r` and
`cumSum P.bareLiveP (P.bareCloseInd r)` are at most `P.dampCharge Dp rb`. -/
private lemma i4_charges_le_dampCharge (P : DirectedProblem V d) {Dp : V → ℝ} {n : ℕ}
    (hD : P.DampSandwich Dp n) {r rb : ℕ} (hr : r ≤ rb + 1) {t : ℕ} (w : Word d t)
    (hlive : P.live w) :
    SCClkSib.sibR P r t w ≤ P.dampCharge Dp rb t w ∧
    cumSum P.bareLiveP (P.bareCloseInd r) t w ≤ P.dampCharge Dp rb t w := by
  have hDp0 : ∀ v, 0 ≤ Dp v := fun v => (P.sdl_sandwich_bounds hD v).1
  unfold SCClkSib.sibR DirectedProblem.dampCharge
  rw [cumSum_eq_sum_stepHist_i4, cumSum_eq_sum_stepHist_i4, cumSum_eq_sum_stepHist_i4]
  constructor
  · refine sum_le_sum fun k _ => ?_
    have hlv := live_stepHist_i4 P hlive k
    have hlvP : P.liveP (stepHist t w (Fin.rev k)).1 (stepHist t w (Fin.rev k)).2 := hlv
    have hbl := P.sdl_bareLive_of_live _ hlv
    rw [if_pos hbl, if_pos hlvP]
    have hcyc : P.bareCycleCharge (stepHist t w (Fin.rev k)).1 (stepHist t w (Fin.rev k)).2 ≤
        P.chargeD Dp (stepHist t w (Fin.rev k)).1 (stepHist t w (Fin.rev k)).2 := by
      obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 (show (P.run _).isSome = true from hlv)
      obtain ⟨bs, hbs, hcur, -⟩ := P.live_bare _ st hst
      unfold DirectedProblem.bareCycleCharge DirectedProblem.chargeD
      rw [hbs, hst]; simp only [hcur]; exact (hD st.cur).1
    have hcl : P.bareCloseInd r (stepHist t w (Fin.rev k)).1 (stepHist t w (Fin.rev k)).2 ≤
        P.bareCloseInd (rb + 1) (stepHist t w (Fin.rev k)).1 (stepHist t w (Fin.rev k)).2 := by
      unfold DirectedProblem.bareCloseInd
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (AH.bareClose_mono P hr h1) h2
      · exact zero_le_one
      · exact le_rfl
    linarith
  · refine sum_le_sum fun k _ => ?_
    have hlv := live_stepHist_i4 P hlive k
    have hlvP : P.liveP (stepHist t w (Fin.rev k)).1 (stepHist t w (Fin.rev k)).2 := hlv
    have hbl := P.sdl_bareLive_of_live _ hlv
    rw [if_pos hbl, if_pos hlvP]
    have hcd : 0 ≤ P.chargeD Dp (stepHist t w (Fin.rev k)).1 (stepHist t w (Fin.rev k)).2 := by
      unfold DirectedProblem.chargeD
      cases P.run _ with
      | none => exact le_rfl
      | some st => exact hDp0 st.cur
    have hcl : P.bareCloseInd r (stepHist t w (Fin.rev k)).1 (stepHist t w (Fin.rev k)).2 ≤
        P.bareCloseInd (rb + 1) (stepHist t w (Fin.rev k)).1 (stepHist t w (Fin.rev k)).2 := by
      unfold DirectedProblem.bareCloseInd
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (AH.bareClose_mono P hr h1) h2
      · exact zero_le_one
      · exact le_rfl
    linarith

/-- **[I4]** (`SCInterpNodes.lean:77`, verbatim frozen type; `proof/interpolation.md:31–91`). -/
theorem i4_soft_proof (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) (H_C3 : SCClkSib.C3Stmt d) :
    I4Stmt d Qd := by
  classical
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hq := qd_pos hd
  have hq1 := qd_lt_one hd
  have hlogq_nn : 0 ≤ Real.log ((qd d)⁻¹) := Real.log_nonneg ((one_le_inv₀ hq).2 hq1.le)
  obtain ⟨δ₀, c₀, τ₀, hδ₀, hδ₀14, hc₀, hc₀14, hτ₀, hτ₀14, hrect⟩ := i4_rect_params hd Qd
  obtain ⟨r_step, C_step, C_iter, hC_step, hC_iter, hIter⟩ := i4_iter_bound hd
  set A_C3 : ℝ := 5 * C_step + 1
  have hA_pos : 0 < A_C3 := by dsimp only [A_C3]; linarith
  obtain ⟨r_C3, C_C3, hC_C3, hC3⟩ := H_C3 A_C3 hA_pos
  set C_H : ℝ := 2 * (d : ℝ) * Real.log ((qd d)⁻¹)
  have hC_H : 0 ≤ C_H := by dsimp only [C_H]; positivity
  set rb₀ : ℕ := max r_step r_C3
  set bexp₀ : ℕ := Nat.ceil (C_step + 2 * C_H + C_C3 + 1)
  set M_const : ℝ := δ₀ ^ (-(5 / 2 : ℝ)) * C_iter ^ (5 / 6 : ℝ) * (max 1 C_C3) ^ (1 / 6 : ℝ)
  have hM_nn : 0 ≤ M_const := by dsimp only [M_const]; positivity
  set C_exp : ℝ := max 0 (Real.log (max 1 M_const) / Real.log 2)
  refine ⟨5 / 2, c₀, τ₀, by norm_num, by norm_num, hc₀, hτ₀, rb₀, fun rb hrb => ⟨bexp₀, fun bexp hbexp => ⟨C_exp, ?_⟩⟩⟩
  intro V _ _ P Dp n _hn hD t x y τ hx1 hx2 hy hτ1 hτ2
  obtain ⟨⟨hm_lo, hm_hi⟩, hside_rect, hcrit⟩ := hrect x y τ hx1 hx2 hy hτ1 hτ2
  have hDp_bd : ∀ v, 0 ≤ Dp v ∧ Dp v ≤ 1 := P.sdl_sandwich_bounds hD
  have hIter_t := hIter P Qd x y τ (by linarith) (by linarith) (by linarith) hτ1 (by linarith)
    (by linarith) (by linarith) (fun l M ε => ⟨by linarith [(hside_rect l M ε).1], by linarith [(hside_rect l M ε).2]⟩)
    hcrit t
  have hC3_t := hC3 V P t
  have hM_le : M_const ≤ (2 * (n : ℝ) + 2) ^ C_exp := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h2_le : (2 : ℝ) ≤ 2 * (n : ℝ) + 2 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
    have hC0 : 0 ≤ C_exp := le_max_left _ _
    have hlogM : Real.log (max 1 M_const) ≤ C_exp * Real.log 2 := by
      have h1 : Real.log (max 1 M_const) / Real.log 2 ≤ C_exp := le_max_right _ _
      exact (div_le_iff₀ hlog2).1 h1
    calc M_const ≤ max 1 M_const := le_max_right _ _
      _ = Real.exp (Real.log (max 1 M_const)) := (Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).symm
      _ ≤ Real.exp (C_exp * Real.log 2) := Real.exp_le_exp.2 hlogM
      _ = (2 : ℝ) ^ C_exp := by rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
      _ ≤ (2 * (n : ℝ) + 2) ^ C_exp := Real.rpow_le_rpow (by norm_num) h2_le hC0
  refine le_trans ?_ hM_le
  let Ω := Word d t × (Fin t → Fin m) × (Fin t → Fin d → Bool)
  let W : Ω → ℝ := fun ω =>
    if P.live ω.1 then mass d t * postW Qd ω.1 ω.2.1 * ((2 : ℝ)⁻¹) ^ (t * d) else 0
  have hW_nn : ∀ ω : Ω, 0 ≤ W ω := fun ω => by
    dsimp only [W]; split_ifs
    · exact mul_nonneg (mul_nonneg (by unfold mass; positivity) (postW_nonneg Qd ω.1 ω.2.1)) (by positivity)
    · exact le_rfl
  let SB : Word d t → ℝ := cumSum P.bareLiveP (SCClkSib.sibB P) t
  let SJ : Word d t → ℝ := cumSum P.bareLiveP (P.bareCloseInd r_step) t
  have hSB_nn : ∀ w, 0 ≤ SB w := fun w => sdl_cumSum_nonneg _ _ (fun s u => by
    unfold SCClkSib.sibB; cases P.bareRun u with | none => exact le_rfl | some bs => exact Bsup_nonneg_local P.GS _ _ _) t w
  let F1 : Ω → ℝ := fun ω =>
    i4L P Qd x y τ ω.1 ω.2.1 ω.2.2 ^ (5 / 2 : ℝ) * Real.exp (-(5 / 6) * C_step * (SB ω.1 + SJ ω.1))
  let F2 : Ω → ℝ := fun ω =>
    Real.exp ((5 / 6) * C_step * (SB ω.1 + SJ ω.1) +
      (5 / 2) * (C_H - (bexp : ℝ) / 2) * P.dampCharge Dp rb t ω.1)
  have hL_nn : ∀ ω : Ω, 0 ≤ i4L P Qd x y τ ω.1 ω.2.1 ω.2.2 := fun ω =>
    i4L_nonneg P hd Qd x y τ ω.1 ω.2.1 ω.2.2 (fun k s => by
      unfold i4StepLab; split_ifs
      · exact ⟨by linarith, by linarith⟩
      · unfold i4SideLab dirDs dirEs markOf
        have hs := hside_rect (ω.2.1 (Fin.rev k)) (decide ((letterAt ω.1 k).1.symm s < (letterAt ω.1 k).2)) (ω.2.2 k s)
        by_cases hlt : (letterAt ω.1 k).1.symm s < (letterAt ω.1 k).2 <;>
          simp only [hlt, ite_true, ite_false, Bool.false_eq_true, decide_true, decide_false] at hs ⊢ <;>
          exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  have hpt_H : ∀ ω : Ω, P.live ω.1 →
      ‖Hlab P Dp rb bexp ω.1 (fun k s => slotLab Qd ω.1 ω.2.1 (x : ℂ) (y : ℂ) k s +
          ((τ * SCProb.sgn (ω.2.2 k s) : ℝ) : ℂ))‖ ^ (5 / 2 : ℝ) ≤
        δ₀ ^ (-(5 / 2 : ℝ)) * (F1 ω * F2 ω) := by
    intro ω hlv
    have hside_k : ∀ k s, δ₀ ≤ i4SideLab Qd x y τ ω.1 ω.2.1 ω.2.2 k s ∧
        i4SideLab Qd x y τ ω.1 ω.2.1 ω.2.2 k s ≤ 1 - δ₀ := fun k s => by
      unfold i4SideLab dirDs dirEs markOf
      have hs := hside_rect (ω.2.1 (Fin.rev k)) (decide ((letterAt ω.1 k).1.symm s < (letterAt ω.1 k).2)) (ω.2.2 k s)
      by_cases hlt : (letterAt ω.1 k).1.symm s < (letterAt ω.1 k).2 <;> simpa [hlt] using hs
    have hH := i4_Hlab_le_i4L hd P Dp (fun v => (hDp_bd v).1) (fun v => (hDp_bd v).2.trans (by norm_num))
      rb bexp Qd x y τ δ₀ hδ₀ hm_lo hm_hi ω.1 ω.2.1 ω.2.2 (fun k s => (hside_k k s).1)
      (fun k s => (hside_k k s).2) hlv
    have hU := (P.dampU_bounds Dp hDp_bd rb bexp ω.1 hlv).2
    have hH2 : ‖Hlab P Dp rb bexp ω.1 (fun k s => slotLab Qd ω.1 ω.2.1 (x : ℂ) (y : ℂ) k s +
          ((τ * SCProb.sgn (ω.2.2 k s) : ℝ) : ℂ))‖ ≤
        δ₀⁻¹ * Real.exp ((C_H - (bexp : ℝ) / 2) * P.dampCharge Dp rb t ω.1) *
          i4L P Qd x y τ ω.1 ω.2.1 ω.2.2 := by
      calc _ ≤ δ₀⁻¹ * Real.exp (C_H * P.dampCharge Dp rb t ω.1) *
            Real.exp (-(bexp : ℝ) * P.dampCharge Dp rb t ω.1 / 2) * i4L P Qd x y τ ω.1 ω.2.1 ω.2.2 :=
          hH.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hU (mul_nonneg (inv_pos.2 hδ₀).le (Real.exp_pos _).le)) (hL_nn ω))
        _ = _ := by
          rw [mul_assoc (δ₀⁻¹), ← Real.exp_add]; congr 2; ring
    have hrp := Real.rpow_le_rpow (norm_nonneg _) hH2 (by norm_num : (0 : ℝ) ≤ 5 / 2)
    rw [Real.mul_rpow (mul_nonneg (inv_pos.2 hδ₀).le (Real.exp_pos _).le) (hL_nn ω),
      Real.mul_rpow (inv_pos.2 hδ₀).le (Real.exp_pos _).le,
      Real.inv_rpow hδ₀.le, ← Real.rpow_neg hδ₀.le, ← Real.exp_mul] at hrp
    refine hrp.trans (le_of_eq ?_)
    dsimp only [F1, F2]
    have hexp : Real.exp (-(5 / 6) * C_step * (SB ω.1 + SJ ω.1)) *
        Real.exp ((5 / 6) * C_step * (SB ω.1 + SJ ω.1) +
          (5 / 2) * (C_H - (bexp : ℝ) / 2) * P.dampCharge Dp rb t ω.1) =
        Real.exp ((C_H - (bexp : ℝ) / 2) * P.dampCharge Dp rb t ω.1 * (5 / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc δ₀ ^ (-(5 / 2 : ℝ)) * Real.exp ((C_H - (bexp : ℝ) / 2) * P.dampCharge Dp rb t ω.1 * (5 / 2)) *
          i4L P Qd x y τ ω.1 ω.2.1 ω.2.2 ^ (5 / 2 : ℝ)
        = δ₀ ^ (-(5 / 2 : ℝ)) * (i4L P Qd x y τ ω.1 ω.2.1 ω.2.2 ^ (5 / 2 : ℝ) *
            Real.exp ((C_H - (bexp : ℝ) / 2) * P.dampCharge Dp rb t ω.1 * (5 / 2))) := by ring
      _ = δ₀ ^ (-(5 / 2 : ℝ)) * (i4L P Qd x y τ ω.1 ω.2.1 ω.2.2 ^ (5 / 2 : ℝ) *
            (Real.exp (-(5 / 6) * C_step * (SB ω.1 + SJ ω.1)) *
              Real.exp ((5 / 6) * C_step * (SB ω.1 + SJ ω.1) +
                (5 / 2) * (C_H - (bexp : ℝ) / 2) * P.dampCharge Dp rb t ω.1))) := by rw [hexp]
      _ = _ := by ring
  have hlhs_eq : augLiveAt P Qd t (fun w ρ => avgSgnT (d := d) (fun ε =>
        ‖Hlab P Dp rb bexp w (fun k s => slotLab Qd w ρ (x : ℂ) (y : ℂ) k s +
          ((τ * SCProb.sgn (ε k s) : ℝ) : ℂ))‖ ^ (5 / 2 : ℝ))) =
      ∑ ω : Ω, W ω * ‖Hlab P Dp rb bexp ω.1 (fun k s => slotLab Qd ω.1 ω.2.1 (x : ℂ) (y : ℂ) k s +
          ((τ * SCProb.sgn (ω.2.2 k s) : ℝ) : ℂ))‖ ^ (5 / 2 : ℝ) := by
    unfold augLiveAt avgSgnT
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun w _ => ?_
    rw [Fintype.sum_prod_type]
    by_cases hlv : P.live w
    · rw [if_pos hlv, Finset.mul_sum]
      refine sum_congr rfl fun ρ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine sum_congr rfl fun ε _ => by dsimp only [W]; rw [if_pos hlv]; ring
    · rw [if_neg hlv]
      symm; refine sum_eq_zero fun ρ _ => sum_eq_zero fun ε _ => by dsimp only [W]; rw [if_neg hlv, zero_mul]
  rw [hlhs_eq]
  have hsum_H : ∑ ω : Ω, W ω * ‖Hlab P Dp rb bexp ω.1 (fun k s => slotLab Qd ω.1 ω.2.1 (x : ℂ) (y : ℂ) k s +
        ((τ * SCProb.sgn (ω.2.2 k s) : ℝ) : ℂ))‖ ^ (5 / 2 : ℝ) ≤
      δ₀ ^ (-(5 / 2 : ℝ)) * ∑ ω : Ω, (W ω ^ (5 / 6 : ℝ) * F1 ω) * (W ω ^ (1 / 6 : ℝ) * F2 ω) := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun ω _ => ?_
    by_cases hlv : P.live ω.1
    · have hWmul : W ω ^ (5 / 6 : ℝ) * W ω ^ (1 / 6 : ℝ) = W ω := by
        rw [← Real.rpow_add' (hW_nn ω) (by norm_num)]; norm_num
      calc W ω * _ ≤ W ω * (δ₀ ^ (-(5 / 2 : ℝ)) * (F1 ω * F2 ω)) :=
            mul_le_mul_of_nonneg_left (hpt_H ω hlv) (hW_nn ω)
        _ = δ₀ ^ (-(5 / 2 : ℝ)) * ((W ω ^ (5 / 6 : ℝ) * W ω ^ (1 / 6 : ℝ)) * (F1 ω * F2 ω)) := by
            rw [hWmul]; ring
        _ = δ₀ ^ (-(5 / 2 : ℝ)) * ((W ω ^ (5 / 6 : ℝ) * F1 ω) * (W ω ^ (1 / 6 : ℝ) * F2 ω)) := by ring
    · dsimp only [W]; rw [if_neg hlv]; simp
  have hHolder_tr : Real.HolderTriple (6 / 5 : ℝ) 6 1 := ⟨by norm_num, by norm_num, by norm_num⟩
  have hHol := Real.Lr_rpow_le_Lp_mul_Lq_of_nonneg (univ : Finset Ω) hHolder_tr
    (f := fun ω => W ω ^ (5 / 6 : ℝ) * F1 ω) (g := fun ω => W ω ^ (1 / 6 : ℝ) * F2 ω)
    (fun ω _ => mul_nonneg (Real.rpow_nonneg (hW_nn ω) _) (mul_nonneg (Real.rpow_nonneg (hL_nn ω) _) (Real.exp_pos _).le))
    (fun ω _ => mul_nonneg (Real.rpow_nonneg (hW_nn ω) _) (Real.exp_pos _).le)
  simp only [Real.rpow_one] at hHol
  have e56 : (1 : ℝ) / (6 / 5 : ℝ) = 5 / 6 := by norm_num
  rw [e56] at hHol
  have hFac1 : ∑ ω : Ω, (W ω ^ (5 / 6 : ℝ) * F1 ω) ^ (6 / 5 : ℝ) ≤ C_iter := by
    have hterm : ∀ ω : Ω, (W ω ^ (5 / 6 : ℝ) * F1 ω) ^ (6 / 5 : ℝ) =
        W ω * (i4L P Qd x y τ ω.1 ω.2.1 ω.2.2 ^ 3 * Real.exp (-C_step * (SB ω.1 + SJ ω.1))) := fun ω => by
      dsimp only [F1]
      rw [Real.mul_rpow (Real.rpow_nonneg (hW_nn ω) _) (mul_nonneg (Real.rpow_nonneg (hL_nn ω) _) (Real.exp_pos _).le),
        ← Real.rpow_mul (hW_nn ω), Real.mul_rpow (Real.rpow_nonneg (hL_nn ω) _) (Real.exp_pos _).le,
        ← Real.rpow_mul (hL_nn ω), ← Real.exp_mul]
      have e1 : (5 / 6 : ℝ) * (6 / 5 : ℝ) = 1 := by norm_num
      have e2 : (5 / 2 : ℝ) * (6 / 5 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
      rw [e1, e2, Real.rpow_one, Real.rpow_natCast]
      congr 2; ring
    simp_rw [hterm]
    rw [Fintype.sum_prod_type]
    refine le_trans ?_ hIter_t
    refine sum_le_sum fun w _ => ?_
    rw [Fintype.sum_prod_type]
    by_cases hlv : P.live w
    · refine le_of_eq ?_
      unfold avgSgnT
      rw [Finset.mul_sum]
      refine sum_congr rfl fun ρ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine sum_congr rfl fun ε _ => by dsimp only [W]; rw [if_pos hlv]; ring
    · have hz : ∑ ρ : Fin t → Fin m, ∑ ε : Fin t → Fin d → Bool,
          W (w, ρ, ε) * (i4L P Qd x y τ w ρ ε ^ 3 * Real.exp (-C_step * (SB w + SJ w))) = 0 :=
        sum_eq_zero fun ρ _ => sum_eq_zero fun ε _ => by dsimp only [W]; rw [if_neg hlv, zero_mul]
      rw [hz]
      exact mul_nonneg (by unfold mass; positivity) (sum_nonneg fun ρ _ =>
        mul_nonneg (postW_nonneg Qd w ρ) (sum_nonneg fun ε _ =>
          mul_nonneg (by positivity) (mul_nonneg (pow_nonneg (hL_nn (w, ρ, ε)) 3) (Real.exp_pos _).le)))
  have hFac2 : ∑ ω : Ω, (W ω ^ (1 / 6 : ℝ) * F2 ω) ^ (6 : ℝ) ≤ max 1 C_C3 := by
    have hterm : ∀ ω : Ω, (W ω ^ (1 / 6 : ℝ) * F2 ω) ^ (6 : ℝ) ≤
        mass d t * postW Qd ω.1 ω.2.1 * ((2 : ℝ)⁻¹) ^ (t * d) *
          Real.exp (A_C3 * SB ω.1 - C_C3 * SCClkSib.sibR P r_C3 t ω.1) := fun ω => by
      by_cases hlv : P.live ω.1
      · have hWpos : 0 ≤ W ω := hW_nn ω
        rw [Real.mul_rpow (Real.rpow_nonneg hWpos _) (Real.exp_pos _).le, ← Real.rpow_mul hWpos]
        have e1 : (1 / 6 : ℝ) * 6 = 1 := by norm_num
        rw [e1, Real.rpow_one]
        dsimp only [W, F2]; rw [if_pos hlv, ← Real.exp_mul]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
          (mul_nonneg (mul_nonneg (by unfold mass; positivity) (postW_nonneg Qd ω.1 ω.2.1)) (by positivity))
        have hr1 : r_step ≤ rb + 1 := by have : r_step ≤ rb₀ := le_max_left _ _; omega
        have hr2 : r_C3 ≤ rb + 1 := by have : r_C3 ≤ rb₀ := le_max_right _ _; omega
        have hch1 := (i4_charges_le_dampCharge P hD hr1 ω.1 hlv).2
        have hch2 := (i4_charges_le_dampCharge P hD hr2 ω.1 hlv).1
        have hRnn : 0 ≤ P.dampCharge Dp rb t ω.1 := sdl_cumSum_nonneg _ _ (P.sdl_charge_nonneg Dp (fun v => (hDp_bd v).1) rb) t ω.1
        have hbexp_ge : C_step + 2 * C_H + C_C3 + 1 ≤ (bexp : ℝ) := by
          have h1 : (bexp₀ : ℝ) ≤ (bexp : ℝ) := by exact_mod_cast hbexp
          exact (Nat.le_ceil _).trans h1
        have hcoeff : 5 * C_step + 15 * C_H + C_C3 ≤ 15 * ((bexp : ℝ) / 2) := by
          nlinarith only [hbexp_ge, hC_step, hC_H, hC_C3]
        have hRmul := mul_le_mul_of_nonneg_right hcoeff hRnn
        have hSJle : 5 * C_step * SJ ω.1 ≤ 5 * C_step * P.dampCharge Dp rb t ω.1 :=
          mul_le_mul_of_nonneg_left hch1 (by linarith)
        have hSBle : 5 * C_step * SB ω.1 ≤ A_C3 * SB ω.1 := by
          dsimp only [A_C3]; linarith only [hSB_nn ω.1]
        have hC3le : C_C3 * SCClkSib.sibR P r_C3 t ω.1 ≤ C_C3 * P.dampCharge Dp rb t ω.1 :=
          mul_le_mul_of_nonneg_left hch2 hC_C3
        linarith only [hRmul, hSJle, hSBle, hC3le]
      · dsimp only [W]; rw [if_neg hlv, Real.zero_rpow (by norm_num), zero_mul, Real.zero_rpow (by norm_num)]
        exact mul_nonneg (mul_nonneg (mul_nonneg (by unfold mass; positivity) (postW_nonneg Qd ω.1 ω.2.1))
          (by positivity)) (Real.exp_pos _).le
    calc ∑ ω : Ω, (W ω ^ (1 / 6 : ℝ) * F2 ω) ^ (6 : ℝ)
        ≤ ∑ ω : Ω, mass d t * postW Qd ω.1 ω.2.1 * ((2 : ℝ)⁻¹) ^ (t * d) *
            Real.exp (A_C3 * SB ω.1 - C_C3 * SCClkSib.sibR P r_C3 t ω.1) :=
          sum_le_sum fun ω _ => hterm ω
      _ = ∑ w : Word d t, mass d t * Real.exp (A_C3 * SB w - C_C3 * SCClkSib.sibR P r_C3 t w) := by
          rw [Fintype.sum_prod_type]
          refine sum_congr rfl fun w _ => ?_
          rw [Fintype.sum_prod_type]
          have hε : ∀ ρ : Fin t → Fin m,
              ∑ _ε : Fin t → Fin d → Bool, mass d t * postW Qd w ρ * ((2 : ℝ)⁻¹) ^ (t * d) *
                Real.exp (A_C3 * SB w - C_C3 * SCClkSib.sibR P r_C3 t w) =
              postW Qd w ρ * (mass d t * Real.exp (A_C3 * SB w - C_C3 * SCClkSib.sibR P r_C3 t w)) := fun ρ => by
            rw [Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
            have hpow : (((2 ^ d) ^ t : ℕ) : ℝ) * ((2 : ℝ)⁻¹) ^ (t * d) = 1 := by
              push_cast; rw [← pow_mul, mul_comm d t, ← mul_pow]; norm_num
            calc (((2 ^ d) ^ t : ℕ) : ℝ) * (mass d t * postW Qd w ρ * ((2 : ℝ)⁻¹) ^ (t * d) *
                    Real.exp (A_C3 * SB w - C_C3 * SCClkSib.sibR P r_C3 t w))
                = ((((2 ^ d) ^ t : ℕ) : ℝ) * ((2 : ℝ)⁻¹) ^ (t * d)) *
                    (postW Qd w ρ * (mass d t * Real.exp (A_C3 * SB w - C_C3 * SCClkSib.sibR P r_C3 t w))) := by ring
              _ = postW Qd w ρ * (mass d t * Real.exp (A_C3 * SB w - C_C3 * SCClkSib.sibR P r_C3 t w)) := by
                  rw [hpow, one_mul]
          simp_rw [hε, ← Finset.sum_mul, postW_sum Qd hd, one_mul]
      _ ≤ nomE (SCClkSib.preMax (fun s u =>
            Real.exp (A_C3 * cumSum P.bareLiveP (SCClkSib.sibB P) s u - C_C3 * SCClkSib.sibR P r_C3 s u))) t := by
          unfold nomE
          refine sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (by unfold mass; positivity)
          have hmem : t ∈ Finset.range (t + 1) := Finset.mem_range.2 (Nat.lt_succ_self t)
          have hle := Finset.le_sup' (f := fun k => SCGreen.preVal
            (fun s u => Real.exp (A_C3 * cumSum P.bareLiveP (SCClkSib.sibB P) s u -
              C_C3 * SCClkSib.sibR P r_C3 s u)) w k) hmem
          have hpre : SCGreen.preVal (fun s u => Real.exp (A_C3 * cumSum P.bareLiveP (SCClkSib.sibB P) s u -
              C_C3 * SCClkSib.sibR P r_C3 s u)) w t =
              Real.exp (A_C3 * SB w - C_C3 * SCClkSib.sibR P r_C3 t w) := by
            unfold SCGreen.preVal; rw [dif_pos le_rfl, wpre_self]
          rwa [hpre] at hle
      _ ≤ C_C3 := hC3_t
      _ ≤ max 1 C_C3 := le_max_right _ _
  have hS1_nn : 0 ≤ ∑ ω : Ω, (W ω ^ (5 / 6 : ℝ) * F1 ω) ^ (6 / 5 : ℝ) :=
    sum_nonneg fun ω _ => Real.rpow_nonneg
      (mul_nonneg (Real.rpow_nonneg (hW_nn ω) _) (mul_nonneg (Real.rpow_nonneg (hL_nn ω) _) (Real.exp_pos _).le)) _
  have hS2_nn : 0 ≤ ∑ ω : Ω, (W ω ^ (1 / 6 : ℝ) * F2 ω) ^ (6 : ℝ) :=
    sum_nonneg fun ω _ => Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (hW_nn ω) _) (Real.exp_pos _).le) _
  have h1p : (∑ ω : Ω, (W ω ^ (5 / 6 : ℝ) * F1 ω) ^ (6 / 5 : ℝ)) ^ (5 / 6 : ℝ) ≤ C_iter ^ (5 / 6 : ℝ) :=
    Real.rpow_le_rpow hS1_nn hFac1 (by norm_num)
  have h2p : (∑ ω : Ω, (W ω ^ (1 / 6 : ℝ) * F2 ω) ^ (6 : ℝ)) ^ (1 / 6 : ℝ) ≤ (max 1 C_C3) ^ (1 / 6 : ℝ) :=
    Real.rpow_le_rpow hS2_nn hFac2 (by norm_num)
  have hHol' : ∑ ω : Ω, (W ω ^ (5 / 6 : ℝ) * F1 ω) * (W ω ^ (1 / 6 : ℝ) * F2 ω) ≤
      C_iter ^ (5 / 6 : ℝ) * (max 1 C_C3) ^ (1 / 6 : ℝ) :=
    hHol.trans (mul_le_mul h1p h2p (Real.rpow_nonneg hS2_nn _) (Real.rpow_nonneg hC_iter.le _))
  calc _ ≤ δ₀ ^ (-(5 / 2 : ℝ)) * ∑ ω : Ω, (W ω ^ (5 / 6 : ℝ) * F1 ω) * (W ω ^ (1 / 6 : ℝ) * F2 ω) := hsum_H
    _ ≤ δ₀ ^ (-(5 / 2 : ℝ)) * (C_iter ^ (5 / 6 : ℝ) * (max 1 C_C3) ^ (1 / 6 : ℝ)) :=
        mul_le_mul_of_nonneg_left hHol' (Real.rpow_nonneg hδ₀.le _)
    _ = M_const := by dsimp only [M_const]; ring

end HlabAndMain

end N
end SCInterp
end CritFPTAS
