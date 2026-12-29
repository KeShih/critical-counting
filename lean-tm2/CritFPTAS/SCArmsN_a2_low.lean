import CritFPTAS.SCArmsDefsNodes

/-!
# SC-ARMS node [A2] `a2_low`: proof (`a2_low_proof`, the frozen type `A2Stmt d`)

arms.md (A2): "We also need, for `U=4`, `Σ_{x∈W} d^{−2r(x)}(1+r(x))^{1−U} ≤ CZ`." From the SC-FOREST
low-chord bound (`lowW h ≤ C₂(h+1)Z`, forest v2): each incidence weighs at most its chord's
`d^{−2r_e}(1+r_e)^{−3}` (`r_e ≤ r(x)`), each chord has two incidences, and the chords of depth `r` weigh
at most `lowW (r+1) ≤ (r+2)M`; `Σ_r (r+2)/(r+1)³ ≤ 4`. Deterministic; imports only `SCArmsDefsNodes`.
-/

noncomputable section

namespace CritFPTAS
namespace SCArms

open Finset SCForest

/-- `Σ_{r<N} 1/(r+1)² ≤ 2 − 2/(N+1)`. -/
lemma sum_inv_sq_le (N : ℕ) :
    ∑ r ∈ range N, (((r : ℝ) + 1) ^ 2)⁻¹ ≤ 2 - 2 / ((N : ℝ) + 1) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ]
    have key : (((N : ℝ) + 1) ^ 2)⁻¹ ≤ 2 / ((N : ℝ) + 1) - 2 / ((N : ℝ) + 1 + 1) := by
      rw [div_sub_div _ _ (by positivity) (by positivity), inv_eq_one_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    push_cast
    linarith

/-- **[A2] proved** (the frozen type `A2Stmt d`). -/
theorem a2_low_proof {d : ℕ} (hd : 2 ≤ d) : A2Stmt d := by
  refine ⟨8, by norm_num, fun V _ _ H X par _ M hM => ?_⟩
  classical
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hdi0 : 0 ≤ (d : ℝ)⁻¹ := inv_nonneg.2 hd0.le
  have hdi : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ d by omega))
  have hU : armsU - 1 = 3 := rfl
  -- the weight `φ r = d^{-2r}(1+r)^{-3}`, antitone and nonnegative
  let φ : ℕ → ℝ := fun r => ((d : ℝ)⁻¹) ^ (2 * r) * ((1 + (r : ℝ)) ^ (armsU - 1))⁻¹
  have hφ0 : ∀ r, 0 ≤ φ r := fun r => mul_nonneg (pow_nonneg hdi0 _) (by positivity)
  have hφanti : ∀ r s, r ≤ s → φ s ≤ φ r := by
    intro r s hrs
    refine mul_le_mul (pow_le_pow_of_le_one hdi0 hdi (by omega)) ?_ (by positivity)
      (pow_nonneg hdi0 _)
    refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ _)
    have : (r : ℝ) ≤ s := by exact_mod_cast hrs
    linarith
  -- `M ≥ 0`
  have hM0 : 0 ≤ M := by
    have h1 := hM 1 le_rfl
    have h0 : 0 ≤ lowW H X d par 1 := sum_nonneg fun e _ => pow_nonneg hdi0 _
    norm_num at h1
    linarith
  -- step 1: incidences to chords (factor 2)
  have hedge : ∀ x y : V, edgeDepth H X s(x, y) = min (depth H X x) (depth H X y) := fun _ _ => rfl
  have h12 : a2Sum H X d par ≤ 2 * ∑ e ∈ chords H X par, φ (edgeDepth H X e) := by
    unfold a2Sum
    calc ∑ xy ∈ chordPairs H X par, ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) *
            ((1 + (depth H X xy.1 : ℝ)) ^ (armsU - 1))⁻¹
        ≤ ∑ xy ∈ chordPairs H X par, φ (edgeDepth H X s(xy.1, xy.2)) :=
          sum_le_sum fun xy _ => hφanti _ _ (by rw [hedge]; exact min_le_left _ _)
      _ = ∑ e ∈ chords H X par, ∑ xy ∈ (chordPairs H X par).filter
            (fun xy => s(xy.1, xy.2) = e), φ (edgeDepth H X s(xy.1, xy.2)) :=
          (sum_fiberwise_of_maps_to (fun xy hxy => (mem_filter.1 hxy).2) _).symm
      _ ≤ ∑ e ∈ chords H X par, 2 * φ (edgeDepth H X e) := by
          refine sum_le_sum fun e _ => ?_
          rw [sum_congr rfl (fun xy hxy => by rw [(mem_filter.1 hxy).2]), sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (hφ0 _)
          induction e using Sym2.ind with
          | mk a b =>
            have hsub : (chordPairs H X par).filter (fun xy => s(xy.1, xy.2) = s(a, b)) ⊆
                {(a, b), (b, a)} := by
              intro xy hxy
              have := (mem_filter.1 hxy).2
              rw [Sym2.eq_iff] at this
              rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact mem_insert.2 (Or.inl (Prod.ext h1 h2))
              · exact mem_insert.2 (Or.inr (mem_singleton.2 (Prod.ext h1 h2)))
            have hc := le_trans (card_le_card hsub) (card_insert_le _ _)
            rw [card_singleton] at hc
            exact_mod_cast hc
      _ = 2 * ∑ e ∈ chords H X par, φ (edgeDepth H X e) := by rw [mul_sum]
  -- step 2: group the chords by depth
  have h3 : ∑ e ∈ chords H X par, φ (edgeDepth H X e) ≤ 4 * M := by
    set T := (chords H X par).image (edgeDepth H X) with hT
    rw [← sum_fiberwise_of_maps_to (t := T) (g := edgeDepth H X)
      (fun e he => mem_image_of_mem _ he)]
    have hlev : ∀ r ∈ T, ∑ e ∈ (chords H X par).filter (fun e => edgeDepth H X e = r),
        φ (edgeDepth H X e) ≤ ((r : ℝ) + 2) * M * ((1 + (r : ℝ)) ^ 3)⁻¹ := by
      intro r _
      have hS : ∑ e ∈ (chords H X par).filter (fun e => edgeDepth H X e = r),
          ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X e) ≤ lowW H X d par (r + 1) := by
        unfold lowW
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun e _ _ => pow_nonneg hdi0 _)
        intro e he
        obtain ⟨he1, he2⟩ := mem_filter.1 he
        exact mem_filter.2 ⟨he1, by omega⟩
      have hL := hM (r + 1) (by omega)
      push_cast at hL
      calc ∑ e ∈ (chords H X par).filter (fun e => edgeDepth H X e = r), φ (edgeDepth H X e)
          = (∑ e ∈ (chords H X par).filter (fun e => edgeDepth H X e = r),
              ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X e)) * ((1 + (r : ℝ)) ^ 3)⁻¹ := by
            rw [sum_mul]
            refine sum_congr rfl fun e he => ?_
            rw [(mem_filter.1 he).2]
            simp only [φ, hU]
        _ ≤ ((r : ℝ) + 2) * M * ((1 + (r : ℝ)) ^ 3)⁻¹ := by
            refine mul_le_mul_of_nonneg_right (le_trans hS (by linarith)) (by positivity)
    refine le_trans (sum_le_sum hlev) ?_
    -- `Σ_{r∈T} (r+2)/(1+r)^3 ≤ 4`
    have hg : ∀ r : ℕ, ((r : ℝ) + 2) * ((1 + (r : ℝ)) ^ 3)⁻¹ ≤ 2 * (((r : ℝ) + 1) ^ 2)⁻¹ := by
      intro r
      have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      rw [← div_eq_mul_inv, inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith [sq_nonneg ((r : ℝ) + 1)]
    obtain ⟨N, hN⟩ : ∃ N, T ⊆ range N := ⟨T.sup id + 1, fun r hr => mem_range.2
      (Nat.lt_succ_of_le (le_sup (f := id) hr))⟩
    have hsumT : ∑ r ∈ T, ((r : ℝ) + 2) * ((1 + (r : ℝ)) ^ 3)⁻¹ ≤ 4 := by
      calc ∑ r ∈ T, ((r : ℝ) + 2) * ((1 + (r : ℝ)) ^ 3)⁻¹
          ≤ ∑ r ∈ range N, ((r : ℝ) + 2) * ((1 + (r : ℝ)) ^ 3)⁻¹ :=
            sum_le_sum_of_subset_of_nonneg hN (fun r _ _ => by positivity)
        _ ≤ ∑ r ∈ range N, 2 * (((r : ℝ) + 1) ^ 2)⁻¹ := sum_le_sum fun r _ => hg r
        _ = 2 * ∑ r ∈ range N, (((r : ℝ) + 1) ^ 2)⁻¹ := by rw [mul_sum]
        _ ≤ 2 * 2 := by
            have := sum_inv_sq_le N
            have : 0 ≤ 2 / ((N : ℝ) + 1) := by positivity
            linarith
        _ = 4 := by norm_num
    calc ∑ r ∈ T, ((r : ℝ) + 2) * M * ((1 + (r : ℝ)) ^ 3)⁻¹
        = M * ∑ r ∈ T, ((r : ℝ) + 2) * ((1 + (r : ℝ)) ^ 3)⁻¹ := by
          rw [mul_sum]; exact sum_congr rfl fun r _ => by ring
      _ ≤ M * 4 := mul_le_mul_of_nonneg_left hsumT hM0
      _ = 4 * M := by ring
  linarith

end SCArms
end CritFPTAS
