import CritFPTAS.WalksLowerB

/-!
# Band restriction (proof of `lem:lowerflow`, green.tex "For `A > 4` keep in `g_R^+` …")

Class of a port: `cls q = scaleIdx (h q.1)`; `Bk k = Σ_{v of class k} h(v)²`.
`gband α k` keeps `g` on classes `k'` with `|k' - k| ≤ α`.
-/

namespace CritFPTAS
namespace Walks

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d : ℕ} (σ : SlotLabel G d) (a : V)

/-- Class index of a port. -/
noncomputable def cls (q : V × Fin (d + 1)) : ℕ := scaleIdx (visit G d a q.1)

/-- `B_R = Σ_{v ∈ S_R} h(v)²`. -/
noncomputable def Bk (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (a : V) (k : ℕ) : ℝ :=
  ∑ v ∈ Finset.univ.filter (fun v => scaleIdx (visit G d a v) = k), visit G d a v ^ 2

/-- `g_R^+`: `g` restricted to classes within `α` of `k`. -/
noncomputable def gband (α k : ℕ) (q : V × Fin (d + 1)) : ℝ :=
  if k ≤ cls (G := G) (d := d) a q + α ∧ cls (G := G) (d := d) a q ≤ k + α then gvec σ a q else 0

omit [DecidableRel G.Adj] in
/-- Port sums of a function of the vertex: `Σ_q F(q.1) = (d+1) Σ_v F v`. -/
lemma sum_ports (F : V → ℝ) : ∑ q : V × Fin (d + 1), F q.1 = ((d : ℝ) + 1) * ∑ v, F v := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  simp

variable (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
include hd hdeg

/-- `h ≤ e^{2R} h²` on class `R`, and `h ≤ e^{1-R}`. -/
lemma visit_class_bounds (v : V) :
    visit G d a v ≤ Real.exp (2 * 2 ^ scaleIdx (visit G d a v)) * visit G d a v ^ 2 ∧
    visit G d a v ≤ Real.exp (1 - 2 ^ scaleIdx (visit G d a v)) := by
  by_cases h0 : visit G d a v = 0
  · rw [h0]; exact ⟨by simp, (Real.exp_pos _).le⟩
  · have hpos : 0 < visit G d a v := lt_of_le_of_ne (visit_nonneg G d a v) (Ne.symm h0)
    obtain ⟨h1, h2⟩ := scaleIdx_bounds hpos (visit_le_one hd hdeg a v)
    refine ⟨?_, h2⟩
    have : 1 ≤ Real.exp (2 * 2 ^ scaleIdx (visit G d a v)) * visit G d a v := by
      have := mul_lt_mul_of_pos_left h1 (Real.exp_pos (2 * 2 ^ scaleIdx (visit G d a v)))
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this; exact this.le
    nlinarith

/-- (f1) `Σ_q g̃_R(q) ≤ (d+1) e^{2R} B_R`. -/
lemma sum_gtil_le_Bk (K₀ : ℝ) (D₀ k : ℕ) :
    ∑ q, gtil σ a K₀ D₀ k q ≤ ((d : ℝ) + 1) * Real.exp (2 * 2 ^ k) * Bk G d a k := by
  have hpt : ∀ q : V × Fin (d + 1), gtil σ a K₀ D₀ k q ≤
      (if scaleIdx (visit G d a q.1) = k then
        Real.exp (2 * 2 ^ k) * visit G d a q.1 ^ 2 else 0) := by
    intro q
    split_ifs with hc
    · have := (visit_class_bounds a hd hdeg q.1).1
      rw [hc] at this
      exact (gtil_le_gvec σ a hd hdeg K₀ D₀ k q).trans ((gvec_le_visit σ a q).trans this)
    · rw [gtil_eq_zero_of_class σ a hd hdeg hc]
  refine (Finset.sum_le_sum fun q _ => hpt q).trans (le_of_eq ?_)
  rw [sum_ports (F := fun v => if scaleIdx (visit G d a v) = k then
    Real.exp (2 * 2 ^ k) * visit G d a v ^ 2 else 0), Bk, Finset.sum_filter, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> ring

omit [DecidableEq V] [Fintype V] [DecidableRel G.Adj] hd hdeg in
lemma nat_le_two_pow_pred {k : ℕ} (hk : 1 ≤ k) : (k : ℝ) ≤ 2 ^ (k - 1) := by
  have : k ≤ 2 ^ (k - 1) := by
    induction k with
    | zero => omega
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have := ih hn
        rw [show n + 1 - 1 = (n - 1) + 1 by omega, pow_succ]; omega
  exact_mod_cast this

/-- **Band loss** for one class (green.tex: "replacing `g` by `g_R^+` loses at most …"). -/
lemma band_loss (K₀ : ℝ) (D₀ α k : ℕ) (hα : 1 ≤ α) :
    gtil σ a K₀ D₀ k ⬝ᵥ (Qop σ D₀ k *ᵥ (gvec σ a - gband σ a α k)) ≤
      ((d : ℝ) + 1) * Real.exp (3 - 2 ^ (α + 1)) * Bk G d a k +
      (if α < k then ((d : ℝ) + 1) * Real.exp (1 - k) * ∑ v, visit G d a v ^ 2 else 0) := by
  set gup : V × Fin (d + 1) → ℝ := fun q => if k + α < cls (G := G) (d := d) a q then gvec σ a q else 0
  set glow : V × Fin (d + 1) → ℝ :=
    fun q => if cls (G := G) (d := d) a q + α < k then gvec σ a q else 0
  have hsplit : gvec σ a - gband σ a α k = gup + glow := by
    funext q
    simp only [Pi.sub_apply, Pi.add_apply, gband, gup, glow]
    by_cases h1 : k + α < cls (G := G) (d := d) a q
    · rw [if_neg (by omega), if_pos h1, if_neg (by omega)]; ring
    · by_cases h2 : cls (G := G) (d := d) a q + α < k
      · rw [if_neg (by omega), if_neg h1, if_pos h2]; ring
      · rw [if_pos (by omega), if_neg h1, if_neg h2]; ring
  rw [hsplit, Matrix.mulVec_add, dotProduct_add]
  have hg0 := gvec_nonneg σ a
  have hgt0 := gtil_nonneg σ a hd hdeg K₀ D₀ k
  -- upper part
  have hT1 : gtil σ a K₀ D₀ k ⬝ᵥ (Qop σ D₀ k *ᵥ gup) ≤
      ((d : ℝ) + 1) * Real.exp (3 - 2 ^ (α + 1)) * Bk G d a k := by
    have hY : ∀ q, gup q ≤ Real.exp (1 - 2 ^ (k + α + 1)) := by
      intro q
      simp only [gup]
      split_ifs with h
      · have hb := (visit_class_bounds a hd hdeg q.1).2
        refine (gvec_le_visit σ a q).trans (hb.trans (Real.exp_le_exp.2 ?_))
        have : (2 : ℝ) ^ (k + α + 1) ≤ 2 ^ cls (G := G) (d := d) a q :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        simp only [cls] at this; linarith
      · exact (Real.exp_pos _).le
    refine (pair_le_sum_mul_max (Qop_nonneg σ hd D₀ k) (Qop_row σ hd D₀ k) hgt0
      (Real.exp_pos _).le hY).trans ?_
    have hS := sum_gtil_le_Bk σ a hd hdeg K₀ D₀ k
    have hB0 : 0 ≤ Bk G d a k := Finset.sum_nonneg fun v _ => sq_nonneg _
    calc (∑ q, gtil σ a K₀ D₀ k q) * Real.exp (1 - 2 ^ (k + α + 1))
        ≤ (((d : ℝ) + 1) * Real.exp (2 * 2 ^ k) * Bk G d a k) * Real.exp (1 - 2 ^ (k + α + 1)) :=
          mul_le_mul_of_nonneg_right hS (Real.exp_pos _).le
      _ = ((d : ℝ) + 1) * Real.exp (2 * 2 ^ k + (1 - 2 ^ (k + α + 1))) * Bk G d a k := by
          rw [Real.exp_add]; ring
      _ ≤ ((d : ℝ) + 1) * Real.exp (3 - 2 ^ (α + 1)) * Bk G d a k := by
          gcongr
          have e1 : (2 : ℝ) ^ (k + α + 1) = 2 ^ k * 2 ^ (α + 1) := by rw [← pow_add]; ring_nf
          have e2 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
          have e3 : (2 : ℝ) ≤ 2 ^ (α + 1) := by
            calc (2 : ℝ) = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (α + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          rw [e1]; nlinarith
  -- lower part
  have hT2 : gtil σ a K₀ D₀ k ⬝ᵥ (Qop σ D₀ k *ᵥ glow) ≤
      (if α < k then ((d : ℝ) + 1) * Real.exp (1 - k) * ∑ v, visit G d a v ^ 2 else 0) := by
    have hglow0 : ∀ q, 0 ≤ glow q := fun q => by simp only [glow]; split_ifs <;> simp [hg0 q]
    have h1 := pair_le_max_mul_sum (Qop_nonneg σ hd D₀ k) (Qop_col σ hd D₀ k) hglow0
      (Real.exp_pos (1 - 2 ^ k)).le (gtil_le_exp σ a hd hdeg K₀ D₀ k)
    refine h1.trans ?_
    split_ifs with hk
    · have hsum : ∑ q, glow q ≤ Real.exp (2 ^ (k - α)) * (((d : ℝ) + 1) * ∑ v, visit G d a v ^ 2) := by
        rw [← sum_ports (d := d) (F := fun v => visit G d a v ^ 2), Finset.mul_sum]
        refine Finset.sum_le_sum fun q _ => ?_
        simp only [glow]
        split_ifs with hc
        · have hb := (visit_class_bounds a hd hdeg q.1).1
          refine (gvec_le_visit σ a q).trans (hb.trans ?_)
          gcongr
          have : (2 : ℝ) * 2 ^ cls (G := G) (d := d) a q ≤ 2 ^ (k - α) := by
            rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (by omega)
          simp only [cls] at this; exact this
        · positivity
      calc Real.exp (1 - 2 ^ k) * ∑ q, glow q
          ≤ Real.exp (1 - 2 ^ k) * (Real.exp (2 ^ (k - α)) *
              (((d : ℝ) + 1) * ∑ v, visit G d a v ^ 2)) :=
            mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
        _ = ((d : ℝ) + 1) * Real.exp (1 - 2 ^ k + 2 ^ (k - α)) * ∑ v, visit G d a v ^ 2 := by
            rw [Real.exp_add]; ring
        _ ≤ ((d : ℝ) + 1) * Real.exp (1 - k) * ∑ v, visit G d a v ^ 2 := by
            gcongr
            have e1 : (2 : ℝ) ^ (k - α) ≤ 2 ^ (k - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
            have e2 : (2 : ℝ) ^ k = 2 * 2 ^ (k - 1) := by
              rw [← pow_succ']; congr 1; omega
            have e3 := nat_le_two_pow_pred (show 1 ≤ k by omega)
            linarith
    · have : ∀ q, glow q = 0 := fun q => by simp only [glow]; rw [if_neg (by omega)]
      simp [this]
  linarith

/-- `Σ_R B_R ≤ B`. -/
lemma sum_Bk_le (S : Finset ℕ) : ∑ k ∈ S, Bk G d a k ≤ ∑ v, visit G d a v ^ 2 := by
  simp only [Bk, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun v _ => ?_
  by_cases hc : scaleIdx (visit G d a v) ∈ S
  · rw [Finset.sum_eq_single_of_mem _ hc (fun k _ hk => if_neg (Ne.symm hk)), if_pos rfl]
  · rw [Finset.sum_eq_zero (fun k hk => if_neg (fun (h : scaleIdx (visit G d a v) = k) =>
      hc (h ▸ hk)))]
    exact sq_nonneg _

/-- Bounded overlap of the bands: `Σ_R ‖g_R^+‖² ≤ (2α+1) ‖g‖²`. -/
lemma sum_gband_sq (α : ℕ) (S : Finset ℕ) :
    ∑ k ∈ S, gband σ a α k ⬝ᵥ gband σ a α k ≤ (2 * α + 1) * (gvec σ a ⬝ᵥ gvec σ a) := by
  simp only [dotProduct]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ => ?_
  set c := cls (G := G) (d := d) a q
  have hpt : ∀ k ∈ S, gband σ a α k q * gband σ a α k q ≤
      (if k ∈ Finset.Icc (c - α) (c + α) then gvec σ a q * gvec σ a q else 0) := by
    intro k _
    simp only [gband]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exfalso; apply h2; rw [Finset.mem_Icc]; constructor <;> omega
    · simpa using mul_self_nonneg (gvec σ a q)
    · simp
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [← Finset.sum_filter]
  calc ∑ k ∈ S.filter (fun k => k ∈ Finset.Icc (c - α) (c + α)), gvec σ a q * gvec σ a q
      ≤ ∑ k ∈ Finset.Icc (c - α) (c + α), gvec σ a q * gvec σ a q :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => (Finset.mem_filter.1 hk).2)
          fun _ _ _ => mul_self_nonneg _
    _ = ((c + α + 1 - (c - α) : ℕ) : ℝ) * (gvec σ a q * gvec σ a q) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    _ ≤ (2 * α + 1) * (gvec σ a q * gvec σ a q) := by
        apply mul_le_mul_of_nonneg_right _ (mul_self_nonneg _)
        have : c + α + 1 - (c - α) ≤ 2 * α + 1 := by omega
        exact_mod_cast this

/-- **Jensen and Cauchy–Schwarz for one class** (green.tex: "Apply Cauchy–Schwarz for these forms
and Jensen's inequality"). For `δ ≥ 0` with `Q_R ⪰ -δ` and `ε > 0`:
`2⟨g̃_R, Q_R g_R^+⟩ ≤ ε (E⟨b_{P,R}, Q_R b_{P,R}⟩ + δ (d+1) e^{2R} B_R) + ε⁻¹ (1+δ) ‖g_R^+‖²`. -/
lemma jensen_step (K₀ : ℝ) (D₀ α k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hQ : ∀ y : V × Fin (d + 1) → ℝ, -(δ * (y ⬝ᵥ y)) ≤ y ⬝ᵥ (Qop σ D₀ k *ᵥ y))
    {ε : ℝ} (hε : 0 < ε) :
    2 * (gtil σ a K₀ D₀ k ⬝ᵥ (Qop σ D₀ k *ᵥ gband σ a α k)) ≤
      ε * (∑ l ∈ liveSet G a, disp G d l *
          (bP σ a K₀ D₀ k l ⬝ᵥ (Qop σ D₀ k *ᵥ bP σ a K₀ D₀ k l)) +
        δ * (((d : ℝ) + 1) * Real.exp (2 * 2 ^ k) * Bk G d a k)) +
      ε⁻¹ * ((1 + δ) * (gband σ a α k ⬝ᵥ gband σ a α k)) := by
  set Q := Qop σ D₀ k
  set M := Q + δ • (1 : Matrix (V × Fin (d + 1)) (V × Fin (d + 1)) ℝ)
  have hMv : ∀ y, M *ᵥ y = Q *ᵥ y + δ • y := fun y => by
    simp [M, Matrix.add_mulVec, Matrix.smul_mulVec]
  have hMpsd : ∀ z, 0 ≤ z ⬝ᵥ (M *ᵥ z) := fun z => by
    rw [hMv, dotProduct_add, dotProduct_smul, smul_eq_mul]; linarith [hQ z]
  have hMT : Mᵀ = M := by simp [M, Matrix.transpose_add, Qop_transpose σ D₀ k, Q]
  set gt := gtil σ a K₀ D₀ k
  set gb := gband σ a α k
  have hgt0 := gtil_nonneg σ a hd hdeg K₀ D₀ k
  have hgb0 : ∀ q, 0 ≤ gb q := fun q => by
    simp only [gb, gband]; split_ifs <;> simp [gvec_nonneg σ a q]
  -- ⟨gt, Q gb⟩ ≤ ⟨gt, M gb⟩
  have h1 : gt ⬝ᵥ (Q *ᵥ gb) ≤ gt ⬝ᵥ (M *ᵥ gb) := by
    rw [hMv, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have : 0 ≤ gt ⬝ᵥ gb := Finset.sum_nonneg fun q _ => mul_nonneg (hgt0 q) (hgb0 q)
    nlinarith
  have h2 := two_bilin_le hMT hMpsd gt gb hε
  -- Jensen for gt
  have hgt_eq : gt = ∑ l ∈ liveSet G a, disp G d l • bP σ a K₀ D₀ k l := by
    funext q; simp [gt, gtil, Finset.sum_apply]
  have hJ : gt ⬝ᵥ (M *ᵥ gt) ≤ ∑ l ∈ liveSet G a, disp G d l *
      (bP σ a K₀ D₀ k l ⬝ᵥ (M *ᵥ bP σ a K₀ D₀ k l)) := by
    rw [hgt_eq]
    exact jensen_quad _ M hMpsd _ _ (fun l hl => disp_nonneg a hd hdeg hl)
      (by rw [sum_disp])
  have hJ2 : ∑ l ∈ liveSet G a, disp G d l * (bP σ a K₀ D₀ k l ⬝ᵥ (M *ᵥ bP σ a K₀ D₀ k l)) ≤
      ∑ l ∈ liveSet G a, disp G d l * (bP σ a K₀ D₀ k l ⬝ᵥ (Q *ᵥ bP σ a K₀ D₀ k l)) +
      δ * (((d : ℝ) + 1) * Real.exp (2 * 2 ^ k) * Bk G d a k) := by
    have hsq : ∀ l, bP σ a K₀ D₀ k l ⬝ᵥ bP σ a K₀ D₀ k l = ∑ q, bP σ a K₀ D₀ k l q := by
      intro l; simp only [dotProduct]
      refine Finset.sum_congr rfl fun q _ => ?_
      unfold bP; split_ifs <;> norm_num
    simp only [hMv, dotProduct_add, dotProduct_smul, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, hsq]
    gcongr
    have : ∑ l ∈ liveSet G a, disp G d l * (δ * ∑ q, bP σ a K₀ D₀ k l q) =
        δ * ∑ q, gtil σ a K₀ D₀ k q := by
      rw [Finset.mul_sum]; simp only [gtil, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun l _ => by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (sum_gtil_le_Bk σ a hd hdeg K₀ D₀ k) hδ
  have hgb : gb ⬝ᵥ (M *ᵥ gb) ≤ (1 + δ) * (gb ⬝ᵥ gb) := by
    rw [hMv, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have := Qop_quad_le σ hd D₀ k gb
    linarith
  have hε' : 0 < ε⁻¹ := inv_pos.2 hε
  calc 2 * (gt ⬝ᵥ (Q *ᵥ gb)) ≤ 2 * (gt ⬝ᵥ (M *ᵥ gb)) := by linarith
    _ ≤ ε * (gt ⬝ᵥ (M *ᵥ gt)) + ε⁻¹ * (gb ⬝ᵥ (M *ᵥ gb)) := h2
    _ ≤ _ := by
      gcongr
      exact hJ.trans hJ2

end Walks
end CritFPTAS
