import CritFPTAS.SCTiesDefs
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# SC-TIES node proof: `word_role_abstract` (`ties.md:43–48`, `A2-VERDICT` §1.4; Claude line cl-design-scties)
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCTies.N

open Finset

/-- Two-variable geometric box sum, `k ≥ 1` (`ties.md:44–48`). -/
private theorem geo_box (Cη X Y : ℝ) (hC : 0 ≤ Cη) (hX0 : 0 ≤ X) (hX : X ≤ 1 / 2) (hY0 : 0 ≤ Y)
    (hY : Y < 1) (K L : ℕ) :
    ∑ p ∈ Ico 1 (K + 1) ×ˢ Ico 0 (L + 1), Cη * X ^ p.1 * Y ^ p.2 ≤ Cη * (2 * X) * (1 - Y)⁻¹ := by
  rw [Finset.sum_product]
  have h1 : ∑ k ∈ Ico 1 (K + 1), ∑ l ∈ Ico 0 (L + 1), Cη * X ^ k * Y ^ l =
      (∑ k ∈ Ico 1 (K + 1), Cη * X ^ k) * (∑ l ∈ Ico 0 (L + 1), Y ^ l) := by
    rw [Finset.sum_mul_sum]
  rw [h1]
  have hA : ∑ k ∈ Ico 1 (K + 1), Cη * X ^ k ≤ Cη * (2 * X) := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hC
    have hg := geom_sum_Ico_le_of_lt_one (m := 1) (n := K + 1) hX0 (by linarith)
    refine hg.trans ?_
    rw [pow_one, div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hX0 (by linarith : (0 : ℝ) ≤ 1 - 2 * X)]
  have hB : ∑ l ∈ Ico 0 (L + 1), Y ^ l ≤ (1 - Y)⁻¹ := by
    have hg := geom_sum_Ico_le_of_lt_one (m := 0) (n := L + 1) hY0 hY
    rwa [pow_zero, one_div] at hg
  exact mul_le_mul hA hB (sum_nonneg fun l _ => pow_nonneg hY0 l)
    (mul_nonneg hC (by linarith))

/-- Fiberwise geometric bound over `(deg, len)` fibers (`ties.md:44–48`). -/
private theorem fiber_sum_le {α : Type} [DecidableEq α] (F : Finset α) (deg len : α → ℕ)
    (f : α → ℝ) (Cη X Y : ℝ) (hC : 0 ≤ Cη) (hX0 : 0 ≤ X) (hX : X ≤ 1 / 2) (hY0 : 0 ≤ Y)
    (hY : Y < 1) (hdeg : ∀ D ∈ F, 1 ≤ deg D)
    (hfib : ∀ k l : ℕ, ∑ D ∈ F.filter (fun D => deg D = k ∧ len D = l), f D ≤
      Cη * X ^ k * Y ^ l) :
    ∑ D ∈ F, f D ≤ Cη * (2 * X) * (1 - Y)⁻¹ := by
  have hmaps : ∀ D ∈ F, (deg D, len D) ∈ Ico 1 (F.sup deg + 1) ×ˢ Ico 0 (F.sup len + 1) := by
    intro D hD
    rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico]
    exact ⟨⟨hdeg D hD, Nat.lt_succ_of_le (Finset.le_sup (f := deg) hD)⟩,
      ⟨Nat.zero_le _, Nat.lt_succ_of_le (Finset.le_sup (f := len) hD)⟩⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine le_trans (Finset.sum_le_sum fun p _ => ?_)
    (geo_box Cη X Y hC hX0 hX hY0 hY (F.sup deg) (F.sup len))
  have hfeq : F.filter (fun D => (deg D, len D) = p) =
      F.filter (fun D => deg D = p.1 ∧ len D = p.2) :=
    Finset.filter_congr fun D _ => Prod.ext_iff
  rw [hfeq]
  exact hfib p.1 p.2

/-- Exponential bookkeeping of the span tilt (`ties.md:44–48`). -/
private theorem exp_span (R : ℝ) (C₀ k l : ℕ) :
    Real.exp (R * ((C₀ : ℝ) * k + l)) = Real.exp (R * C₀) ^ k * Real.exp R ^ l := by
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

/-- `exp (η l) = (exp η)^l` (`ties.md:44–48`). -/
private theorem exp_len (η : ℝ) (l : ℕ) : Real.exp (η * l) = Real.exp η ^ l := by
  rw [← Real.exp_nat_mul]
  congr 1
  ring

/-- The span tilt is at most its degree/length envelope (`ties.md:44–48`). -/
private theorem span_tilt_le {α : Type} (R : ℝ) (hR : 0 ≤ R) (C₀ : ℕ) (span deg len : α → ℕ)
    (D : α) (k l : ℕ) (hs : span D ≤ C₀ * deg D + len D) (hk : deg D = k) (hl : len D = l) :
    Real.exp (R * (span D : ℝ)) ≤ Real.exp (R * ((C₀ : ℝ) * k + l)) := by
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hR)
  rw [hk, hl] at hs
  exact_mod_cast hs

/-- Abstract O/P word-role tilted sum under the A2.3 span-rate budget (`ties.md:43–48`, `A2-VERDICT` §1.4). -/
theorem word_role_abstract_proof : WordRoleAbstractStmt := by
  intro Cη K₀ θ C₀ η R hC hK₀ hθ0 hθ1 hη hR
  have hC0 : 0 ≤ Cη := by linarith
  have hlog : Real.log (1 / θ) = -Real.log θ := by rw [one_div, Real.log_inv]
  refine ⟨fun hrate δ hδ => ?_, fun hrate δ hδ => ?_⟩
  · -- O-role: each role carries the square root of its price
    set Y := Real.exp (η + R) * Real.sqrt θ with hYdef
    have hY0 : 0 ≤ Y := mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
    have hY1 : Y < 1 := by
      have hsq : Real.sqrt θ = Real.exp (Real.log θ / 2) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hθ0]
        congr 1
        ring
      rw [hYdef, hsq, ← Real.exp_add, Real.exp_lt_one_iff]
      rw [hlog] at hrate
      linarith
    set M := Cη * Real.exp (R * C₀) * Real.sqrt K₀ with hMdef
    have hM0 : 0 ≤ M := mul_nonneg (mul_nonneg hC0 (Real.exp_pos _).le) (Real.sqrt_nonneg _)
    set ε₀ := min (1 / 2) (δ * (1 - Y) / (2 * Cη)) with hε₀def
    have hε₀ : 0 < ε₀ :=
      lt_min (by norm_num) (div_pos (mul_pos hδ (sub_pos.2 hY1)) (by linarith))
    refine ⟨(ε₀ / (M + 1)) ^ 2, pow_pos (div_pos hε₀ (by linarith)) 2, ?_⟩
    intro t ht0 htt0 α _ F deg len span cf hdeg hspan hcard hsumb
    set X := Cη * Real.exp (R * C₀) * Real.sqrt (K₀ * t) with hXdef
    have hXeq : X = M * Real.sqrt t := by
      rw [hXdef, hMdef, Real.sqrt_mul hK₀]
      ring
    have hX0 : 0 ≤ X := by rw [hXeq]; exact mul_nonneg hM0 (Real.sqrt_nonneg _)
    have hst : Real.sqrt t ≤ ε₀ / (M + 1) := by
      calc Real.sqrt t ≤ Real.sqrt ((ε₀ / (M + 1)) ^ 2) := Real.sqrt_le_sqrt htt0
        _ = ε₀ / (M + 1) := Real.sqrt_sq (div_nonneg hε₀.le (by linarith))
    have hXε : X ≤ ε₀ := by
      rw [hXeq]
      calc M * Real.sqrt t ≤ M * (ε₀ / (M + 1)) := mul_le_mul_of_nonneg_left hst hM0
        _ ≤ ε₀ := by
          rw [mul_div_assoc', div_le_iff₀ (by linarith)]
          nlinarith
    -- per-fiber bound
    have hfib : ∀ k l : ℕ, ∑ D ∈ F.filter (fun D => deg D = k ∧ len D = l),
        Real.exp (R * (span D : ℝ)) * Real.sqrt (t ^ deg D * |cf D|) ≤ Cη * X ^ k * Y ^ l := by
      intro k l
      set a := Real.sqrt (K₀ * t) with hadef
      set b := Real.sqrt θ with hbdef
      have ha0 : 0 ≤ a := Real.sqrt_nonneg _
      have hb0 : 0 ≤ b := Real.sqrt_nonneg _
      have ha2 : a ^ 2 = K₀ * t := Real.sq_sqrt (mul_nonneg hK₀ ht0)
      have hb2 : b ^ 2 = θ := Real.sq_sqrt hθ0.le
      set G := F.filter (fun D => deg D = k ∧ len D = l) with hG
      have s1 : ∑ D ∈ G, Real.exp (R * (span D : ℝ)) * Real.sqrt (t ^ deg D * |cf D|) ≤
          ∑ D ∈ G, Real.exp (R * ((C₀ : ℝ) * k + l)) * Real.sqrt (t ^ k * |cf D|) := by
        refine Finset.sum_le_sum fun D hD => ?_
        rw [hG, Finset.mem_filter] at hD
        obtain ⟨hDF, hk, hl⟩ := hD
        rw [hk]
        exact mul_le_mul_of_nonneg_right
          (span_tilt_le R hR C₀ span deg len D k l (hspan D hDF) hk hl) (Real.sqrt_nonneg _)
      set P := Cη ^ (1 + k) * Real.exp (η * l) with hPdef
      have hP0 : 0 ≤ P := mul_nonneg (pow_nonneg hC0 _) (Real.exp_pos _).le
      have s2 : ∑ D ∈ G, Real.sqrt (t ^ k * |cf D|) ≤ P * a ^ k * b ^ l := by
        have hcs := Real.sum_sqrt_mul_sqrt_le G (f := fun _ => (1 : ℝ))
          (g := fun D => t ^ k * |cf D|) (fun _ => zero_le_one)
          (fun D => mul_nonneg (pow_nonneg ht0 k) (abs_nonneg _))
        simp only [Real.sqrt_one, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
        refine hcs.trans ?_
        rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Finset.mul_sum]
        have hT0 : 0 ≤ P * a ^ k * b ^ l := mul_nonneg (mul_nonneg hP0 (pow_nonneg ha0 k))
          (pow_nonneg hb0 l)
        rw [← Real.sqrt_sq hT0]
        refine Real.sqrt_le_sqrt ?_
        have hc : (G.card : ℝ) ≤ P := hcard k l
        have hs : ∑ D ∈ G, |cf D| ≤ P * (K₀ ^ k * θ ^ l) := hsumb k l
        have htk : 0 ≤ t ^ k := pow_nonneg ht0 k
        calc (G.card : ℝ) * (t ^ k * ∑ D ∈ G, |cf D|)
            ≤ P * (t ^ k * (P * (K₀ ^ k * θ ^ l))) := by
              refine mul_le_mul hc (mul_le_mul_of_nonneg_left hs htk)
                (mul_nonneg htk (sum_nonneg fun D _ => abs_nonneg _)) hP0
          _ = P ^ 2 * (K₀ * t) ^ k * θ ^ l := by ring
          _ = P ^ 2 * (a ^ 2) ^ k * (b ^ 2) ^ l := by rw [ha2, hb2]
          _ = (P * a ^ k * b ^ l) ^ 2 := by ring
      calc ∑ D ∈ G, Real.exp (R * (span D : ℝ)) * Real.sqrt (t ^ deg D * |cf D|)
          ≤ ∑ D ∈ G, Real.exp (R * ((C₀ : ℝ) * k + l)) * Real.sqrt (t ^ k * |cf D|) := s1
        _ = Real.exp (R * ((C₀ : ℝ) * k + l)) * ∑ D ∈ G, Real.sqrt (t ^ k * |cf D|) := by
            rw [Finset.mul_sum]
        _ ≤ Real.exp (R * ((C₀ : ℝ) * k + l)) * (P * a ^ k * b ^ l) :=
            mul_le_mul_of_nonneg_left s2 (Real.exp_pos _).le
        _ = Cη * X ^ k * Y ^ l := by
            rw [exp_span, hPdef, exp_len η l, hXdef, hYdef, Real.exp_add]
            ring
    have hsum := fiber_sum_le F deg len
      (fun D => Real.exp (R * (span D : ℝ)) * Real.sqrt (t ^ deg D * |cf D|)) Cη X Y hC0 hX0
      (hXε.trans (min_le_left _ _)) hY0 hY1 hdeg hfib
    refine hsum.trans ?_
    have h1 : X ≤ δ * (1 - Y) / (2 * Cη) := hXε.trans (min_le_right _ _)
    have h1' : X * (2 * Cη) ≤ δ * (1 - Y) := (le_div_iff₀ (by linarith)).1 h1
    have h2 : Cη * (2 * X) ≤ δ * (1 - Y) := by linarith
    calc Cη * (2 * X) * (1 - Y)⁻¹ ≤ δ * (1 - Y) * (1 - Y)⁻¹ :=
          mul_le_mul_of_nonneg_right h2 (inv_nonneg.2 (by linarith))
      _ = δ := by rw [mul_assoc, mul_inv_cancel₀ (sub_pos.2 hY1).ne', mul_one]
  · -- P-role: each copy carries the full price
    set Y := Real.exp (η + R) * θ with hYdef
    have hY0 : 0 ≤ Y := mul_nonneg (Real.exp_pos _).le hθ0.le
    have hY1 : Y < 1 := by
      rw [hYdef]
      conv_lhs => rw [← Real.exp_log hθ0]
      rw [← Real.exp_add, Real.exp_lt_one_iff]
      rw [hlog] at hrate
      linarith
    set M := Cη * Real.exp (R * C₀) * K₀ with hMdef
    have hM0 : 0 ≤ M := mul_nonneg (mul_nonneg hC0 (Real.exp_pos _).le) hK₀
    set ε₀ := min (1 / 2) (δ * (1 - Y) / (2 * Cη)) with hε₀def
    have hε₀ : 0 < ε₀ :=
      lt_min (by norm_num) (div_pos (mul_pos hδ (sub_pos.2 hY1)) (by linarith))
    refine ⟨ε₀ / (M + 1), div_pos hε₀ (by linarith), ?_⟩
    intro t ht0 htt0 α _ F deg len span cf hdeg hspan hsumb
    set X := M * t with hXdef
    have hX0 : 0 ≤ X := mul_nonneg hM0 ht0
    have hXε : X ≤ ε₀ := by
      calc M * t ≤ M * (ε₀ / (M + 1)) := mul_le_mul_of_nonneg_left htt0 hM0
        _ ≤ ε₀ := by
          rw [mul_div_assoc', div_le_iff₀ (by linarith)]
          nlinarith
    have hfib : ∀ k l : ℕ, ∑ D ∈ F.filter (fun D => deg D = k ∧ len D = l),
        Real.exp (R * (span D : ℝ)) * (t ^ deg D * |cf D|) ≤ Cη * X ^ k * Y ^ l := by
      intro k l
      set G := F.filter (fun D => deg D = k ∧ len D = l) with hG
      have s1 : ∑ D ∈ G, Real.exp (R * (span D : ℝ)) * (t ^ deg D * |cf D|) ≤
          ∑ D ∈ G, Real.exp (R * ((C₀ : ℝ) * k + l)) * (t ^ k * |cf D|) := by
        refine Finset.sum_le_sum fun D hD => ?_
        rw [hG, Finset.mem_filter] at hD
        obtain ⟨hDF, hk, hl⟩ := hD
        rw [hk]
        exact mul_le_mul_of_nonneg_right
          (span_tilt_le R hR C₀ span deg len D k l (hspan D hDF) hk hl)
          (mul_nonneg (pow_nonneg ht0 k) (abs_nonneg _))
      have hs : ∑ D ∈ G, |cf D| ≤ Cη ^ (1 + k) * Real.exp (η * l) * (K₀ ^ k * θ ^ l) := hsumb k l
      have htk : 0 ≤ t ^ k := pow_nonneg ht0 k
      calc ∑ D ∈ G, Real.exp (R * (span D : ℝ)) * (t ^ deg D * |cf D|)
          ≤ ∑ D ∈ G, Real.exp (R * ((C₀ : ℝ) * k + l)) * (t ^ k * |cf D|) := s1
        _ = Real.exp (R * ((C₀ : ℝ) * k + l)) * t ^ k * ∑ D ∈ G, |cf D| := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun D _ => ?_
            ring
        _ ≤ Real.exp (R * ((C₀ : ℝ) * k + l)) * t ^ k *
              (Cη ^ (1 + k) * Real.exp (η * l) * (K₀ ^ k * θ ^ l)) :=
            mul_le_mul_of_nonneg_left hs (mul_nonneg (Real.exp_pos _).le htk)
        _ = Cη * X ^ k * Y ^ l := by
            rw [exp_span, exp_len η l, hXdef, hMdef, hYdef, Real.exp_add]
            ring
    have hsum := fiber_sum_le F deg len
      (fun D => Real.exp (R * (span D : ℝ)) * (t ^ deg D * |cf D|)) Cη X Y hC0 hX0
      (hXε.trans (min_le_left _ _)) hY0 hY1 hdeg hfib
    refine hsum.trans ?_
    have h1 : X ≤ δ * (1 - Y) / (2 * Cη) := hXε.trans (min_le_right _ _)
    have h1' : X * (2 * Cη) ≤ δ * (1 - Y) := (le_div_iff₀ (by linarith)).1 h1
    have h2 : Cη * (2 * X) ≤ δ * (1 - Y) := by linarith
    calc Cη * (2 * X) * (1 - Y)⁻¹ ≤ δ * (1 - Y) * (1 - Y)⁻¹ :=
          mul_le_mul_of_nonneg_right h2 (inv_nonneg.2 (by linarith))
      _ = δ := by rw [mul_assoc, mul_inv_cancel₀ (sub_pos.2 hY1).ne', mul_one]

end CritFPTAS.SCTies.N
