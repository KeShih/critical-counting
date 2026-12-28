import CritFPTAS.SCOverlapAsm
import CritFPTAS.SCCutsPreLemmas

/-!
# SC-OVERLAP node `N.coef_j11`: `(D6)` bounds for `fieldBat` and `fieldFin` (`overlap.md:111–113`)

Frozen sub-node of `[COEF]` (agy repair 2026-12-25). Inputs: `SCBatches.J11Stmt`, `CoefPrefixStmt`.
Reuses `SCOverlap.poly_le_rpow`, `SCOverlap.bfac_mono`, `SCCutsPre.isBal_mono`, `CritFPTAS.lamc_pos`,
`SCPositive.hcMu_nonneg`, `SCPositive.hcMu_sum_one`, `Walks.mem_pfrom`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCOverlap

/-! ## Section 1: Test-list, `bfac`, geometric-sum, and `sRow` helpers -/

section helpers

private lemma tstOK_mono {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d) {lam : V → ℝ}
    {c3₁ c3 C3₁ C3 Cbias₁ Cbias : ℝ} {Kt₁ Kt : ℕ} {t : Tst V d}
    (ht : TstOK G d lam c3₁ C3₁ Cbias₁ Kt₁ t)
    (hc3 : c3 ≤ c3₁) (hC3 : C3₁ ≤ C3) (hCb : Cbias₁ ≤ Cbias) (hCb0 : 0 ≤ Cbias)
    (hKt : Kt₁ ≤ Kt) : TstOK G d lam c3 C3 Cbias Kt t := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsc0 : (0 : ℝ) ≤ (t.sc : ℝ) := Nat.cast_nonneg _
  refine ⟨ht.sc_pos, ht.cut, SCCutsPre.isBal_mono ht.bal hKt, ?_, ?_, ht.crit, ?_⟩
  · intro k hk
    exact (mul_le_mul_of_nonneg_right hc3 hsc0).trans (ht.dep_lo k hk)
  · intro k hk
    exact (ht.dep_hi k hk).trans (mul_le_mul_of_nonneg_right hC3 hsc0)
  · refine ht.bias.trans ?_
    have hexp : -(c3₁ * (t.sc : ℝ)) ≤ -(c3 * (t.sc : ℝ)) :=
      neg_le_neg (mul_le_mul_of_nonneg_right hc3 hsc0)
    have hrpow : (d : ℝ) ^ (-(c3₁ * (t.sc : ℝ))) ≤ (d : ℝ) ^ (-(c3 * (t.sc : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le hd1 hexp
    exact mul_le_mul hCb hrpow (Real.rpow_nonneg (Nat.cast_nonneg d) _) hCb0

private lemma tfail_bounds {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (μ : (V → Bool) → ℝ) (t : Tst V d) (σ : V → Bool) :
    0 ≤ tfail μ t σ ∧ tfail μ t σ ≤ 1 := by
  unfold tfail; split_ifs <;> norm_num

private lemma bfac_ge_one {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (ε : ℝ) (μ : (V → Bool) → ℝ) (L : List (Tst V d)) (σ : V → Bool) :
    1 ≤ bfac ε μ L σ := by
  unfold bfac
  have hnn : 0 ≤ (L.map (fun t => (d : ℝ) ^ (ε * (t.sc : ℝ)) * tfail μ t σ)).sum := by
    refine List.sum_nonneg fun y hy => ?_
    rcases List.mem_map.1 hy with ⟨t, _, rfl⟩
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _) (tfail_bounds μ t σ).1
  linarith

private lemma list_sum_filter_le_eq {V : Type} {d : ℕ} (L : List (Tst V d)) (s₀ : ℕ)
    (f : ℕ → ℝ) :
    ((L.filter (fun t => decide (t.sc ≤ s₀))).map (fun t => f t.sc)).sum =
      ∑ s ∈ range (s₀ + 1), ((L.filter (fun t => decide (t.sc = s))).length : ℝ) * f s := by
  induction L with
  | nil => simp
  | cons t ts ih =>
    have hstep : ∀ s : ℕ,
        (((t :: ts).filter (fun x => decide (x.sc = s))).length : ℝ) * f s =
          (if t.sc = s then f s else 0) +
            ((ts.filter (fun x => decide (x.sc = s))).length : ℝ) * f s := by
      intro s
      simp only [List.filter_cons, decide_eq_true_eq]
      split_ifs <;> simp [add_mul, add_comm]
    simp_rw [hstep, Finset.sum_add_distrib, ← ih]
    simp only [List.filter_cons, decide_eq_true_eq]
    by_cases hle : t.sc ≤ s₀
    · rw [if_pos hle, List.map_cons, List.sum_cons]
      have hmem : t.sc ∈ range (s₀ + 1) := Finset.mem_range.2 (by omega)
      rw [Finset.sum_ite_eq (range (s₀ + 1)) t.sc f, if_pos hmem]
    · rw [if_neg hle]
      have hzero : ∑ s ∈ range (s₀ + 1), (if t.sc = s then f s else 0) = 0 :=
        Finset.sum_eq_zero fun s hs => by
          rw [Finset.mem_range] at hs
          rw [if_neg (by omega)]
      rw [hzero, zero_add]

private lemma list_sum_filter_rpow_le {V : Type} {d : ℕ} (hd : 2 ≤ d)
    {η C_L : ℝ} (hη : 0 ≤ η) (hCL : 0 ≤ C_L) (p_L : ℕ) (L : List (Tst V d))
    (hcnt : ∀ s : ℕ, ((L.filter (fun t => decide (t.sc = s))).length : ℝ) ≤
      C_L * (1 + (s : ℝ)) ^ p_L) (s₀ : ℕ) :
    ((L.filter (fun t => decide (t.sc ≤ s₀))).map (fun t => (d : ℝ) ^ (η * (t.sc : ℝ)))).sum ≤
      C_L * (1 + (s₀ : ℝ)) ^ (p_L + 1) * (d : ℝ) ^ (η * (s₀ : ℝ)) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  rw [list_sum_filter_le_eq L s₀ (fun s => (d : ℝ) ^ (η * (s : ℝ)))]
  calc ∑ s ∈ range (s₀ + 1),
          ((L.filter (fun t => decide (t.sc = s))).length : ℝ) * (d : ℝ) ^ (η * (s : ℝ))
      ≤ ∑ s ∈ range (s₀ + 1),
          (C_L * (1 + (s₀ : ℝ)) ^ p_L) * (d : ℝ) ^ (η * (s₀ : ℝ)) := by
        refine Finset.sum_le_sum fun s hs => ?_
        have hsle : s ≤ s₀ := by rw [Finset.mem_range] at hs; omega
        have hsr : (s : ℝ) ≤ (s₀ : ℝ) := by exact_mod_cast hsle
        have h1 : ((L.filter (fun t => decide (t.sc = s))).length : ℝ) ≤
            C_L * (1 + (s₀ : ℝ)) ^ p_L :=
          (hcnt s).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (by linarith) p_L) hCL)
        have h2 : (d : ℝ) ^ (η * (s : ℝ)) ≤ (d : ℝ) ^ (η * (s₀ : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hd1 (mul_le_mul_of_nonneg_left hsr hη)
        exact mul_le_mul h1 h2 (Real.rpow_nonneg (Nat.cast_nonneg d) _)
          (mul_nonneg hCL (by positivity))
    _ = ((s₀ + 1 : ℕ) : ℝ) * ((C_L * (1 + (s₀ : ℝ)) ^ p_L) * (d : ℝ) ^ (η * (s₀ : ℝ))) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = C_L * (1 + (s₀ : ℝ)) ^ (p_L + 1) * (d : ℝ) ^ (η * (s₀ : ℝ)) := by
        push_cast; rw [pow_succ]; ring

private lemma list_mul_single_le {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (η : ℝ) (μ : (V → Bool) → ℝ) (σ : V → Bool) (t₁ : Tst V d) (L₂ : List (Tst V d)) :
    ((d : ℝ) ^ (η * (t₁.sc : ℝ)) * tfail μ t₁ σ) *
        (L₂.map (fun t₂ => (d : ℝ) ^ (η * (t₂.sc : ℝ)) * tfail μ t₂ σ)).sum ≤
      ((d : ℝ) ^ (η * (t₁.sc : ℝ)) * tfail μ t₁ σ) *
        ((L₂.filter (fun t₂ => decide (t₂.sc ≤ t₁.sc))).map
          (fun t₂ => (d : ℝ) ^ (η * (t₂.sc : ℝ)))).sum +
      (L₂.map (fun t₂ => (d : ℝ) ^ (η * (t₂.sc : ℝ)) * tfail μ t₂ σ *
        (if t₁.sc ≤ t₂.sc then (d : ℝ) ^ (η * (t₁.sc : ℝ)) else 0))).sum := by
  induction L₂ with
  | nil => simp
  | cons t₂ ts₂ ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons, decide_eq_true_eq]
    have h1 := tfail_bounds μ t₁ σ
    have h2 := tfail_bounds μ t₂ σ
    have hd1 : 0 ≤ (d : ℝ) ^ (η * (t₁.sc : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg d) _
    have hd2 : 0 ≤ (d : ℝ) ^ (η * (t₂.sc : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg d) _
    have hpt :
        ((d : ℝ) ^ (η * (t₁.sc : ℝ)) * tfail μ t₁ σ) *
            ((d : ℝ) ^ (η * (t₂.sc : ℝ)) * tfail μ t₂ σ) ≤
          (if t₂.sc ≤ t₁.sc then
              ((d : ℝ) ^ (η * (t₁.sc : ℝ)) * tfail μ t₁ σ) * (d : ℝ) ^ (η * (t₂.sc : ℝ))
            else 0) +
          ((d : ℝ) ^ (η * (t₂.sc : ℝ)) * tfail μ t₂ σ) *
            (if t₁.sc ≤ t₂.sc then (d : ℝ) ^ (η * (t₁.sc : ℝ)) else 0) := by
      by_cases hle : t₂.sc ≤ t₁.sc
      · rw [if_pos hle]
        have hnn : 0 ≤ ((d : ℝ) ^ (η * (t₂.sc : ℝ)) * tfail μ t₂ σ) *
            (if t₁.sc ≤ t₂.sc then (d : ℝ) ^ (η * (t₁.sc : ℝ)) else 0) := by
          refine mul_nonneg (mul_nonneg hd2 h2.1) ?_
          split_ifs <;> [exact hd1; exact le_rfl]
        have hle1 : ((d : ℝ) ^ (η * (t₁.sc : ℝ)) * tfail μ t₁ σ) *
            ((d : ℝ) ^ (η * (t₂.sc : ℝ)) * tfail μ t₂ σ) ≤
            ((d : ℝ) ^ (η * (t₁.sc : ℝ)) * tfail μ t₁ σ) * (d : ℝ) ^ (η * (t₂.sc : ℝ)) := by
          calc _ = ((d : ℝ) ^ (η * (t₁.sc : ℝ)) * tfail μ t₁ σ * (d : ℝ) ^ (η * (t₂.sc : ℝ))) *
                tfail μ t₂ σ := by ring
            _ ≤ ((d : ℝ) ^ (η * (t₁.sc : ℝ)) * tfail μ t₁ σ * (d : ℝ) ^ (η * (t₂.sc : ℝ))) * 1 :=
                mul_le_mul_of_nonneg_left h2.2 (mul_nonneg (mul_nonneg hd1 h1.1) hd2)
            _ = _ := by ring
        linarith
      · have hle' : t₁.sc ≤ t₂.sc := by omega
        rw [if_neg hle, if_pos hle', zero_add]
        calc _ = ((d : ℝ) ^ (η * (t₂.sc : ℝ)) * tfail μ t₂ σ * (d : ℝ) ^ (η * (t₁.sc : ℝ))) *
              tfail μ t₁ σ := by ring
          _ ≤ ((d : ℝ) ^ (η * (t₂.sc : ℝ)) * tfail μ t₂ σ * (d : ℝ) ^ (η * (t₁.sc : ℝ))) * 1 :=
              mul_le_mul_of_nonneg_left h1.2 (mul_nonneg (mul_nonneg hd2 h2.1) hd1)
          _ = _ := by ring
    by_cases hle : t₂.sc ≤ t₁.sc
    · rw [if_pos hle, List.map_cons, List.sum_cons, mul_add, mul_add]
      rw [if_pos hle] at hpt
      linarith
    · rw [if_neg hle, mul_add]
      rw [if_neg hle] at hpt
      linarith

private lemma list_mul_sum_le {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (η : ℝ) (μ : (V → Bool) → ℝ) (σ : V → Bool) (L₁ L₂ : List (Tst V d)) :
    (L₁.map (fun t₁ => (d : ℝ) ^ (η * (t₁.sc : ℝ)) * tfail μ t₁ σ)).sum *
        (L₂.map (fun t₂ => (d : ℝ) ^ (η * (t₂.sc : ℝ)) * tfail μ t₂ σ)).sum ≤
      (L₁.map (fun t₁ => (d : ℝ) ^ (η * (t₁.sc : ℝ)) * tfail μ t₁ σ *
        ((L₂.filter (fun t₂ => decide (t₂.sc ≤ t₁.sc))).map
          (fun t₂ => (d : ℝ) ^ (η * (t₂.sc : ℝ)))).sum)).sum +
      (L₂.map (fun t₂ => (d : ℝ) ^ (η * (t₂.sc : ℝ)) * tfail μ t₂ σ *
        ((L₁.filter (fun t₁ => decide (t₁.sc ≤ t₂.sc))).map
          (fun t₁ => (d : ℝ) ^ (η * (t₁.sc : ℝ)))).sum)).sum := by
  induction L₁ with
  | nil =>
    simp only [List.map_nil, List.sum_nil, zero_mul, List.filter_nil, mul_zero, zero_add]
    have : (L₂.map (fun _ => (0 : ℝ))).sum = 0 := by
      induction L₂ <;> simp [*]
    rw [this]
  | cons t₁ ts₁ ih =>
    simp only [List.map_cons, List.sum_cons, add_mul]
    have hsingle := list_mul_single_le η μ σ t₁ L₂
    have hsplit :
        (L₂.map (fun t₂ => (d : ℝ) ^ (η * (t₂.sc : ℝ)) * tfail μ t₂ σ *
          (((t₁ :: ts₁).filter (fun t₁' => decide (t₁'.sc ≤ t₂.sc))).map
            (fun t₁' => (d : ℝ) ^ (η * (t₁'.sc : ℝ)))).sum)).sum =
        (L₂.map (fun t₂ => (d : ℝ) ^ (η * (t₂.sc : ℝ)) * tfail μ t₂ σ *
          (if t₁.sc ≤ t₂.sc then (d : ℝ) ^ (η * (t₁.sc : ℝ)) else 0))).sum +
        (L₂.map (fun t₂ => (d : ℝ) ^ (η * (t₂.sc : ℝ)) * tfail μ t₂ σ *
          ((ts₁.filter (fun t₁' => decide (t₁'.sc ≤ t₂.sc))).map
            (fun t₁' => (d : ℝ) ^ (η * (t₁'.sc : ℝ)))).sum)).sum := by
      clear ih hsingle
      induction L₂ with
      | nil => simp
      | cons t₂ ts₂ ih2 =>
        simp only [List.map_cons, List.sum_cons]
        rw [ih2]
        simp only [List.filter_cons, decide_eq_true_eq]
        by_cases hle : t₁.sc ≤ t₂.sc
        · rw [if_pos hle, if_pos hle, List.map_cons, List.sum_cons, mul_add]
          ring
        · rw [if_neg hle, if_neg hle, mul_zero]
          ring
    linarith

private lemma list_sum_mul_left {α : Type*} (c : ℝ) (L : List α) (f : α → ℝ) :
    c * (L.map f).sum = (L.map (fun x => c * f x)).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]

private lemma list_sum_map_le {α : Type*} (L : List α) {f g : α → ℝ}
    (h : ∀ x ∈ L, f x ≤ g x) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (List.mem_cons_self ..)) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

private lemma bfac_mul_le {d : ℕ} (hd : 2 ≤ d) {ε C₁ C₂ : ℝ} (hε : 0 < ε)
    (hC1 : 0 ≤ C₁) (hC2 : 0 ≤ C₂) (p₁ p₂ : ℕ) :
    ∃ C_bf : ℝ, 1 ≤ C_bf ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] (μ : (V → Bool) → ℝ)
        (L₁ L₂ : List (Tst V d)) (σ : V → Bool),
        (∀ s : ℕ, ((L₁.filter (fun t => decide (t.sc = s))).length : ℝ) ≤
          C₁ * (1 + (s : ℝ)) ^ p₁) →
        (∀ s : ℕ, ((L₂.filter (fun t => decide (t.sc = s))).length : ℝ) ≤
          C₂ * (1 + (s : ℝ)) ^ p₂) →
        bfac (ε / 3) μ L₁ σ * bfac (ε / 3) μ L₂ σ ≤ C_bf * bfac ε μ (L₁ ++ L₂) σ := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hd0 : (0 : ℝ) < d := by linarith
  obtain ⟨M₁, hM1, hpoly1⟩ := poly_le_rpow hd1 (p₁ + 1) (show 0 < ε / 3 by positivity)
  obtain ⟨M₂, hM2, hpoly2⟩ := poly_le_rpow hd1 (p₂ + 1) (show 0 < ε / 3 by positivity)
  set C_bf : ℝ := 1 + max (C₂ * M₂) (C₁ * M₁) with hCbf_def
  have hCbf1 : 1 ≤ C_bf := by
    have : 0 ≤ max (C₂ * M₂) (C₁ * M₁) := le_max_of_le_left (mul_nonneg hC2 hM2.le)
    linarith
  refine ⟨C_bf, hCbf1, ?_⟩
  intro V _ _ μ L₁ L₂ σ hcnt1 hcnt2
  set S₁ := (L₁.map (fun t => (d : ℝ) ^ (ε / 3 * (t.sc : ℝ)) * tfail μ t σ)).sum
  set S₂ := (L₂.map (fun t => (d : ℝ) ^ (ε / 3 * (t.sc : ℝ)) * tfail μ t σ)).sum
  set T₁ := (L₁.map (fun t => (d : ℝ) ^ (ε * (t.sc : ℝ)) * tfail μ t σ)).sum
  set T₂ := (L₂.map (fun t => (d : ℝ) ^ (ε * (t.sc : ℝ)) * tfail μ t σ)).sum
  have hT_nn : ∀ L : List (Tst V d),
      0 ≤ (L.map (fun t => (d : ℝ) ^ (ε * (t.sc : ℝ)) * tfail μ t σ)).sum := fun L =>
    List.sum_nonneg fun y hy => by
      rcases List.mem_map.1 hy with ⟨t, _, rfl⟩
      exact mul_nonneg (Real.rpow_nonneg hd0.le _) (tfail_bounds μ t σ).1
  have hS_le_T : ∀ L : List (Tst V d),
      (L.map (fun t => (d : ℝ) ^ (ε / 3 * (t.sc : ℝ)) * tfail μ t σ)).sum ≤
        (L.map (fun t => (d : ℝ) ^ (ε * (t.sc : ℝ)) * tfail μ t σ)).sum := by
    intro L
    induction L with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons]
      refine add_le_add (mul_le_mul_of_nonneg_right ?_ (tfail_bounds μ t σ).1) ih
      exact Real.rpow_le_rpow_of_exponent_le hd1.le
        (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  have hcross1 :
      (L₁.map (fun t₁ => (d : ℝ) ^ (ε / 3 * (t₁.sc : ℝ)) * tfail μ t₁ σ *
        ((L₂.filter (fun t₂ => decide (t₂.sc ≤ t₁.sc))).map
          (fun t₂ => (d : ℝ) ^ (ε / 3 * (t₂.sc : ℝ)))).sum)).sum ≤
        C₂ * M₂ * T₁ := by
    have hpt : ∀ t₁ : Tst V d,
        (d : ℝ) ^ (ε / 3 * (t₁.sc : ℝ)) * tfail μ t₁ σ *
          ((L₂.filter (fun t₂ => decide (t₂.sc ≤ t₁.sc))).map
            (fun t₂ => (d : ℝ) ^ (ε / 3 * (t₂.sc : ℝ)))).sum ≤
          C₂ * M₂ * ((d : ℝ) ^ (ε * (t₁.sc : ℝ)) * tfail μ t₁ σ) := by
      intro t₁
      have h1 := list_sum_filter_rpow_le hd (show 0 ≤ ε / 3 by positivity) hC2 p₂ L₂ hcnt2 t₁.sc
      have h2 := hpoly2 t₁.sc
      have h3 : C₂ * (1 + (t₁.sc : ℝ)) ^ (p₂ + 1) * (d : ℝ) ^ (ε / 3 * (t₁.sc : ℝ)) ≤
          C₂ * M₂ * ((d : ℝ) ^ (ε / 3 * (t₁.sc : ℝ)) * (d : ℝ) ^ (ε / 3 * (t₁.sc : ℝ))) := by
        calc C₂ * (1 + (t₁.sc : ℝ)) ^ (p₂ + 1) * (d : ℝ) ^ (ε / 3 * (t₁.sc : ℝ))
            ≤ C₂ * (M₂ * (d : ℝ) ^ (ε / 3 * (t₁.sc : ℝ))) * (d : ℝ) ^ (ε / 3 * (t₁.sc : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC2)
                (Real.rpow_nonneg hd0.le _)
          _ = _ := by ring
      have hexp : (d : ℝ) ^ (ε / 3 * (t₁.sc : ℝ)) *
          ((d : ℝ) ^ (ε / 3 * (t₁.sc : ℝ)) * (d : ℝ) ^ (ε / 3 * (t₁.sc : ℝ))) =
          (d : ℝ) ^ (ε * (t₁.sc : ℝ)) := by
        rw [← Real.rpow_add hd0, ← Real.rpow_add hd0]; congr 1; ring
      have hnn := mul_nonneg (Real.rpow_nonneg hd0.le (ε / 3 * (t₁.sc : ℝ)))
        (tfail_bounds μ t₁ σ).1
      calc _ ≤ ((d : ℝ) ^ (ε / 3 * (t₁.sc : ℝ)) * tfail μ t₁ σ) *
            (C₂ * M₂ * ((d : ℝ) ^ (ε / 3 * (t₁.sc : ℝ)) * (d : ℝ) ^ (ε / 3 * (t₁.sc : ℝ)))) :=
            mul_le_mul_of_nonneg_left (h1.trans h3) hnn
        _ = C₂ * M₂ * ((d : ℝ) ^ (ε / 3 * (t₁.sc : ℝ)) *
            ((d : ℝ) ^ (ε / 3 * (t₁.sc : ℝ)) * (d : ℝ) ^ (ε / 3 * (t₁.sc : ℝ))) *
            tfail μ t₁ σ) := by ring
        _ = C₂ * M₂ * ((d : ℝ) ^ (ε * (t₁.sc : ℝ)) * tfail μ t₁ σ) := by rw [hexp]
    rw [show C₂ * M₂ * T₁ =
        (L₁.map (fun t₁ => C₂ * M₂ * ((d : ℝ) ^ (ε * (t₁.sc : ℝ)) * tfail μ t₁ σ))).sum from
        list_sum_mul_left (C₂ * M₂) L₁ _]
    exact list_sum_map_le L₁ fun t₁ _ => hpt t₁
  have hcross2 :
      (L₂.map (fun t₂ => (d : ℝ) ^ (ε / 3 * (t₂.sc : ℝ)) * tfail μ t₂ σ *
        ((L₁.filter (fun t₁ => decide (t₁.sc ≤ t₂.sc))).map
          (fun t₁ => (d : ℝ) ^ (ε / 3 * (t₁.sc : ℝ)))).sum)).sum ≤
        C₁ * M₁ * T₂ := by
    have hpt : ∀ t₂ : Tst V d,
        (d : ℝ) ^ (ε / 3 * (t₂.sc : ℝ)) * tfail μ t₂ σ *
          ((L₁.filter (fun t₁ => decide (t₁.sc ≤ t₂.sc))).map
            (fun t₁ => (d : ℝ) ^ (ε / 3 * (t₁.sc : ℝ)))).sum ≤
          C₁ * M₁ * ((d : ℝ) ^ (ε * (t₂.sc : ℝ)) * tfail μ t₂ σ) := by
      intro t₂
      have h1 := list_sum_filter_rpow_le hd (show 0 ≤ ε / 3 by positivity) hC1 p₁ L₁ hcnt1 t₂.sc
      have h2 := hpoly1 t₂.sc
      have h3 : C₁ * (1 + (t₂.sc : ℝ)) ^ (p₁ + 1) * (d : ℝ) ^ (ε / 3 * (t₂.sc : ℝ)) ≤
          C₁ * M₁ * ((d : ℝ) ^ (ε / 3 * (t₂.sc : ℝ)) * (d : ℝ) ^ (ε / 3 * (t₂.sc : ℝ))) := by
        calc C₁ * (1 + (t₂.sc : ℝ)) ^ (p₁ + 1) * (d : ℝ) ^ (ε / 3 * (t₂.sc : ℝ))
            ≤ C₁ * (M₁ * (d : ℝ) ^ (ε / 3 * (t₂.sc : ℝ))) * (d : ℝ) ^ (ε / 3 * (t₂.sc : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC1)
                (Real.rpow_nonneg hd0.le _)
          _ = _ := by ring
      have hexp : (d : ℝ) ^ (ε / 3 * (t₂.sc : ℝ)) *
          ((d : ℝ) ^ (ε / 3 * (t₂.sc : ℝ)) * (d : ℝ) ^ (ε / 3 * (t₂.sc : ℝ))) =
          (d : ℝ) ^ (ε * (t₂.sc : ℝ)) := by
        rw [← Real.rpow_add hd0, ← Real.rpow_add hd0]; congr 1; ring
      have hnn := mul_nonneg (Real.rpow_nonneg hd0.le (ε / 3 * (t₂.sc : ℝ)))
        (tfail_bounds μ t₂ σ).1
      calc _ ≤ ((d : ℝ) ^ (ε / 3 * (t₂.sc : ℝ)) * tfail μ t₂ σ) *
            (C₁ * M₁ * ((d : ℝ) ^ (ε / 3 * (t₂.sc : ℝ)) * (d : ℝ) ^ (ε / 3 * (t₂.sc : ℝ)))) :=
            mul_le_mul_of_nonneg_left (h1.trans h3) hnn
        _ = C₁ * M₁ * ((d : ℝ) ^ (ε / 3 * (t₂.sc : ℝ)) *
            ((d : ℝ) ^ (ε / 3 * (t₂.sc : ℝ)) * (d : ℝ) ^ (ε / 3 * (t₂.sc : ℝ))) *
            tfail μ t₂ σ) := by ring
        _ = C₁ * M₁ * ((d : ℝ) ^ (ε * (t₂.sc : ℝ)) * tfail μ t₂ σ) := by rw [hexp]
    rw [show C₁ * M₁ * T₂ =
        (L₂.map (fun t₂ => C₁ * M₁ * ((d : ℝ) ^ (ε * (t₂.sc : ℝ)) * tfail μ t₂ σ))).sum from
        list_sum_mul_left (C₁ * M₁) L₂ _]
    exact list_sum_map_le L₂ fun t₂ _ => hpt t₂
  have hprod := (list_mul_sum_le (ε / 3) μ σ L₁ L₂).trans (add_le_add hcross1 hcross2)
  have hS1 : S₁ ≤ T₁ := hS_le_T L₁
  have hS2 : S₂ ≤ T₂ := hS_le_T L₂
  have hT1 : 0 ≤ T₁ := hT_nn L₁
  have hT2 : 0 ≤ T₂ := hT_nn L₂
  have hbf_app : bfac ε μ (L₁ ++ L₂) σ = 1 + T₁ + T₂ := by
    unfold bfac; simp [T₁, T₂, List.map_append, List.sum_append, add_assoc]
  have hbf1 : bfac (ε / 3) μ L₁ σ = 1 + S₁ := rfl
  have hbf2 : bfac (ε / 3) μ L₂ σ = 1 + S₂ := rfl
  rw [hbf1, hbf2, hbf_app]
  have hle1 : 1 + C₂ * M₂ ≤ C_bf := by
    rw [hCbf_def]; linarith [le_max_left (C₂ * M₂) (C₁ * M₁)]
  have hle2 : 1 + C₁ * M₁ ≤ C_bf := by
    rw [hCbf_def]; linarith [le_max_right (C₂ * M₂) (C₁ * M₁)]
  nlinarith

private lemma geom_Icc_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (l : ℕ) :
    ∑ i ∈ Icc 1 l, q ^ (l - i) ≤ (1 - q)⁻¹ := by
  have h1q : 0 < 1 - q := by linarith
  have hinj : Set.InjOn (fun i : ℕ => l - i) (Icc 1 l : Set ℕ) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
    dsimp only at hab; omega
  have hsub : (Icc 1 l).image (fun i => l - i) ⊆ range l := by
    intro m hm
    rcases Finset.mem_image.1 hm with ⟨i, hi, rfl⟩
    rw [Finset.mem_Icc] at hi
    rw [Finset.mem_range]; omega
  calc ∑ i ∈ Icc 1 l, q ^ (l - i)
      = ∑ m ∈ (Icc 1 l).image (fun i => l - i), q ^ m := (Finset.sum_image hinj).symm
    _ ≤ ∑ m ∈ range l, q ^ m :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => pow_nonneg hq0 m
    _ = (q ^ l - 1) / (q - 1) := geom_sum_eq (ne_of_lt hq1) l
    _ ≤ (1 - q)⁻¹ := by
        have hqn : 0 ≤ q ^ l := pow_nonneg hq0 l
        rw [show (q ^ l - 1) / (q - 1) = (1 - q ^ l) / (1 - q) by
              field_simp [h1q.ne', (show q - 1 ≠ 0 by linarith)]; ring,
            div_eq_mul_inv]
        have : 1 - q ^ l ≤ 1 := by linarith
        simpa using mul_le_mul_of_nonneg_right this (inv_nonneg.2 h1q.le)

private lemma sRow_bounds {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v)
    {a z : V} (hadj : G.Adj a z) :
    0 ≤ SCCutsPre.sRow (SCProb.hcMu G lam) a z ∧ SCCutsPre.sRow (SCProb.hcMu G lam) a z ≤ 1 := by
  set μ := SCProb.hcMu G lam
  have hμ0 : ∀ τ, 0 ≤ μ τ := SCPositive.hcMu_nonneg G hlam
  have hμ1 : ∑ τ, μ τ = 1 := SCPositive.hcMu_sum_one G hlam
  have hocc_nn : ∀ (v : V) (τ : V → Bool), 0 ≤ SCCutsPre.occB v τ := fun v τ => by
    unfold SCCutsPre.occB; split_ifs <;> norm_num
  have hocc_le : ∀ (v : V) (τ : V → Bool), SCCutsPre.occB v τ ≤ 1 := fun v τ => by
    unfold SCCutsPre.occB; split_ifs <;> norm_num
  have hwf : SCProb.hcWeight G lam (fun _ => false) = 1 := by
    have hocc : SCProb.occSet (fun _ : V => false) = ∅ := by ext v; simp [SCProb.occSet]
    have hind : IsIndep G (∅ : Finset V) := fun x hx => absurd hx (Finset.notMem_empty x)
    simp [SCProb.hcWeight, hocc, hind]
  have hw0 : ∀ τ, 0 ≤ SCProb.hcWeight G lam τ := fun τ => by
    unfold SCProb.hcWeight; split_ifs
    · exact Finset.prod_nonneg fun v _ => hlam v
    · exact le_rfl
  have hZpos : 0 < ∑ τ, SCProb.hcWeight G lam τ := by
    have := Finset.single_le_sum (fun τ _ => hw0 τ) (Finset.mem_univ (fun _ : V => false))
    linarith [hwf]
  have hμf : 0 < μ (fun _ => false) := by
    change 0 < SCProb.hcWeight G lam (fun _ => false) / ∑ τ, SCProb.hcWeight G lam τ
    rw [hwf]; exact div_pos one_pos hZpos
  have hsub : 1 - SCCutsPre.Ex μ (SCCutsPre.occB a) =
      ∑ τ, μ τ * (1 - SCCutsPre.occB a τ) := by
    calc 1 - SCCutsPre.Ex μ (SCCutsPre.occB a)
        = (∑ τ, μ τ) - ∑ τ, μ τ * SCCutsPre.occB a τ := by rw [hμ1]; rfl
      _ = ∑ τ, (μ τ - μ τ * SCCutsPre.occB a τ) := by rw [← Finset.sum_sub_distrib]
      _ = ∑ τ, μ τ * (1 - SCCutsPre.occB a τ) := Finset.sum_congr rfl fun τ _ => by ring
  have hden_pos : 0 < 1 - SCCutsPre.Ex μ (SCCutsPre.occB a) := by
    rw [hsub]
    have hle := Finset.single_le_sum (f := fun τ => μ τ * (1 - SCCutsPre.occB a τ))
      (fun τ _ => mul_nonneg (hμ0 τ) (by linarith [hocc_le a τ]))
      (Finset.mem_univ (fun _ => false))
    have h0 : SCCutsPre.occB a (fun _ => false) = 0 := by simp [SCCutsPre.occB]
    rw [h0] at hle; linarith
  have hnum_nn : 0 ≤ SCCutsPre.Ex μ (SCCutsPre.occB z) :=
    Finset.sum_nonneg fun τ _ => mul_nonneg (hμ0 τ) (hocc_nn z τ)
  have hnum_le : SCCutsPre.Ex μ (SCCutsPre.occB z) ≤ 1 - SCCutsPre.Ex μ (SCCutsPre.occB a) := by
    rw [hsub]
    refine Finset.sum_le_sum fun τ _ => ?_
    by_cases hz : τ z = true
    · by_cases ha : τ a = true
      · have hnot : ¬ IsIndep G (SCProb.occSet τ) := fun hind =>
          hind a (by simp [SCProb.occSet, ha]) z (by simp [SCProb.occSet, hz]) hadj
        have hμz : μ τ = 0 := by
          change SCProb.hcWeight G lam τ / ∑ τ', SCProb.hcWeight G lam τ' = 0
          simp [SCProb.hcWeight, hnot]
        simp [hμz]
      · have haf : τ a = false := Bool.eq_false_iff.2 ha
        simp [SCCutsPre.occB, hz, haf]
    · have hzf : τ z = false := Bool.eq_false_iff.2 hz
      have h0 : SCCutsPre.occB z τ = 0 := by simp [SCCutsPre.occB, hzf]
      rw [h0, mul_zero]
      exact mul_nonneg (hμ0 τ) (by linarith [hocc_le a τ])
  unfold SCCutsPre.sRow
  exact ⟨div_nonneg hnum_nn hden_pos.le, (div_le_one hden_pos).2 hnum_le⟩

end helpers

/-! ## Section 2: Batch contiguity, route prefixes, `extSet` cardinality, and `partP` splitting -/

section batches

open SCBatches

private def Contig (a b : ℕ) : List Bat → Prop
  | [] => a = b
  | B :: L => B.start = a ∧ 1 ≤ B.len ∧ Contig (B.start + B.len) b L

private lemma Contig.append {a b c : ℕ} {L₁ L₂ : List Bat}
    (h1 : Contig a b L₁) (h2 : Contig b c L₂) : Contig a c (L₁ ++ L₂) := by
  induction L₁ generalizing a with
  | nil => simp only [Contig] at h1; simpa [h1] using h2
  | cons B L ih => exact ⟨h1.1, h1.2.1, ih h1.2.2⟩

private lemma Contig.head_start {a b : ℕ} {L : List Bat} (h : Contig a b L) (hne : 0 < L.length) :
    L[0].start = a := by
  cases L with
  | nil => simp at hne
  | cons B L' => exact h.1

private lemma Contig.len_pos {a b : ℕ} {L : List Bat} (h : Contig a b L) :
    ∀ i (hi : i < L.length), 1 ≤ L[i].len := by
  induction L generalizing a with
  | nil => intro i hi; simp at hi
  | cons B L' ih =>
    intro i hi
    cases i with
    | zero => exact h.2.1
    | succ i' => exact ih h.2.2 i' (by simpa using hi)

private lemma Contig.step {a b : ℕ} {L : List Bat} (h : Contig a b L) :
    ∀ i (hi : i + 1 < L.length), L[i].start + L[i].len = L[i + 1].start := by
  induction L generalizing a with
  | nil => intro i hi; simp at hi
  | cons B L' ih =>
    intro i hi
    cases i with
    | zero =>
      have hne : 0 < L'.length := by simpa using hi
      simpa using (h.2.2.head_start hne).symm
    | succ i' => exact ih h.2.2 i' (by simpa using hi)

private lemma Contig.last_end {a b : ℕ} {L : List Bat} (h : Contig a b L) (hne : 0 < L.length) :
    L[L.length - 1].start + L[L.length - 1].len = b := by
  induction L generalizing a with
  | nil => simp at hne
  | cons B L' ih =>
    cases L' with
    | nil => simp only [Contig] at h; simpa using h.2.2
    | cons B2 L'' => exact ih h.2.2 (by simp)

private lemma Contig.mono_start {a b : ℕ} {L : List Bat} (h : Contig a b L) :
    ∀ {i j : ℕ} (hi : i < L.length) (hj : j < L.length), i ≤ j → L[i].start ≤ L[j].start := by
  intro i j hi hj hij
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; exact le_rfl
  | succ j' ih =>
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have hj' : j' < L.length := by omega
      have hstep := h.step j' hj
      have := ih hj' (by omega)
      omega

private lemma Contig.add_len_le_start {a b : ℕ} {L : List Bat} (h : Contig a b L)
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) (hlt : i < j) :
    L[i].start + L[i].len ≤ L[j].start := by
  have hi1 : i + 1 < L.length := by omega
  rw [h.step i hi1]
  exact h.mono_start hi1 hj (by omega)

private lemma Contig.end_le {a b : ℕ} {L : List Bat} (h : Contig a b L)
    {i : ℕ} (hi : i < L.length) : L[i].start + L[i].len ≤ b := by
  by_cases hlast : i = L.length - 1
  · subst hlast; exact (h.last_end (by omega)).le
  · have h1 := h.add_len_le_start hi (by omega : L.length - 1 < L.length) (by omega)
    have h2 := h.last_end (by omega)
    omega

private lemma blkStart_zero {K NB : ℕ} (θ : RPar K NB) : blkStart θ 0 = 0 := by
  unfold blkStart; simp

private lemma blkStart_succ {K NB : ℕ} (θ : RPar K NB) (h : Fin K) :
    blkStart θ (h.1 + 1) = blkStart θ h.1 + θ.1 h := by
  unfold blkStart
  have h1 : ∀ h' : Fin K,
      (if h'.1 < h.1 + 1 then θ.1 h' else 0) =
        (if h'.1 < h.1 then θ.1 h' else 0) + (if h' = h then θ.1 h' else 0) := by
    intro h'
    by_cases heq : h' = h
    · subst heq; simp
    · have hne : h'.1 ≠ h.1 := fun hc => heq (Fin.ext hc)
      by_cases hlt : h'.1 < h.1
      · simp [hlt, show h'.1 < h.1 + 1 by omega, heq]
      · simp [hlt, show ¬ h'.1 < h.1 + 1 by omega, heq]
  simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma blockBats_contig {K NB : ℕ} (R : ℕ) (hR : 1 ≤ R) (θ : RPar K NB)
    (h : Fin K) (hℓ : 1 ≤ θ.1 h) :
    Contig (blkStart θ h.1) (blkStart θ h.1 + θ.1 h)
      ((List.range (nbIn R (θ.1 h))).map (fun b =>
        ⟨h.1, blkStart θ h.1 + b * R, min R (θ.1 h - b * R), depAt θ R h b,
          decide (b + 1 = nbIn R (θ.1 h))⟩)) := by
  set ℓ := θ.1 h
  set m := nbIn R ℓ
  have hm_ge : ℓ ≤ m * R := by
    have hdiv : R * m + (ℓ + R - 1) % R = ℓ + R - 1 := Nat.div_add_mod (ℓ + R - 1) R
    have hmod : (ℓ + R - 1) % R < R := Nat.mod_lt _ (by omega)
    have hcomm : R * m = m * R := mul_comm _ _
    omega
  have hstep : ∀ r ≤ m,
      Contig (blkStart θ h.1) (blkStart θ h.1 + min (r * R) ℓ)
        ((List.range r).map (fun b =>
          ⟨h.1, blkStart θ h.1 + b * R, min R (ℓ - b * R), depAt θ R h b,
            decide (b + 1 = m)⟩)) := by
    intro r
    induction r with
    | zero => intro _; simp [Contig]
    | succ r ih =>
      intro hr
      have hrlt : r * R < ℓ := by
        have h2 : (r + 1) * R ≤ ℓ + R - 1 := (Nat.le_div_iff_mul_le (by omega)).1 hr
        have : (r + 1) * R = r * R + R := by ring
        omega
      rw [List.range_succ, List.map_append]
      have hih := ih (by omega)
      rw [min_eq_left (Nat.le_of_lt hrlt)] at hih
      refine hih.append ?_
      simp only [List.map_cons, List.map_nil, Contig, true_and]
      have : (r + 1) * R = r * R + R := by ring
      omega
  have hfin := hstep m le_rfl
  rwa [min_eq_right hm_ge] at hfin

private lemma parSet_len_pos {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) (h : Fin K) :
    1 ≤ θ.1 h := by
  have h1 : θ.1 ∈ Fintype.piFinset (fun _ : Fin K => lenSet c0 R) := (Finset.mem_product.1 hθ).1
  have h2 : θ.1 h ∈ lenSet c0 R := (Fintype.mem_piFinset.1 h1) h
  have h3 := Finset.mem_Icc.1 (Finset.mem_filter.1 h2).1
  have h5 : 0 < ⌈5 * (R : ℝ) / c0⌉₊ := Nat.ceil_pos.2 (by positivity)
  omega

private lemma batches_contig {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) :
    Contig 0 (totLen θ) (batches R θ) := by
  let f : Fin K → List Bat := fun h =>
    (List.range (nbIn R (θ.1 h))).map (fun b =>
      ⟨h.1, blkStart θ h.1 + b * R, min R (θ.1 h - b * R), depAt θ R h b,
        decide (b + 1 = nbIn R (θ.1 h))⟩)
  have hpref : ∀ n (hn : n ≤ K), Contig 0 (blkStart θ n) (((List.finRange K).take n).flatMap f) := by
    intro n
    induction n with
    | zero => intro _; simp [Contig, blkStart_zero]
    | succ n ih =>
      intro hn
      have hn' : n < K := by omega
      have htake : (List.finRange K).take (n + 1) =
          (List.finRange K).take n ++ [⟨n, hn'⟩] := by
        apply List.ext_getElem
        · simp [Nat.min_eq_left (by omega : n + 1 ≤ K), Nat.min_eq_left (by omega : n ≤ K)]
        · intro i h1 h2
          by_cases hin : i < n
          · rw [List.getElem_take, List.getElem_append_left (by simp; omega), List.getElem_take]
          · have hi : i = n := by simp at h1; omega
            rw [List.getElem_take, List.getElem_append_right (by simp; omega)]
            simp [hi, Nat.min_eq_left (by omega : n ≤ K)]
      rw [htake, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        blkStart_succ θ ⟨n, hn'⟩]
      exact (ih (by omega)).append
        (blockBats_contig R hR θ ⟨n, hn'⟩ (parSet_len_pos hc0 hR hθ ⟨n, hn'⟩))
  have hK := hpref K le_rfl
  rwa [List.take_of_length_le (by simp)] at hK

private lemma batAt_eq_getElem {K NB : ℕ} (R : ℕ) (θ : RPar K NB) {k : ℕ} (hk : k < nBat R θ) :
    batAt R θ k = (batches R θ)[k] := by
  unfold batAt; exact List.getD_eq_getElem _ _ hk

private def batEnd {K NB : ℕ} (R : ℕ) (θ : RPar K NB) (m : ℕ) : ℕ :=
  if m < nBat R θ then (batAt R θ m).start else totLen θ

private lemma batEnd_zero {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) : batEnd R θ 0 = 0 := by
  have hc := batches_contig hc0 hR hθ
  unfold batEnd
  split_ifs with h0
  · rw [batAt_eq_getElem R θ h0]; exact hc.head_start h0
  · have hnil : batches R θ = [] := List.eq_nil_of_length_eq_zero (by unfold nBat at h0; omega)
    rw [hnil] at hc; exact hc.symm

private lemma batEnd_lt {K NB : ℕ} (R : ℕ) (θ : RPar K NB) {k : ℕ} (hk : k < nBat R θ) :
    batEnd R θ k = (batAt R θ k).start := by
  simp [batEnd, hk]

private lemma batEnd_succ {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {k : ℕ} (hk : k < nBat R θ) :
    batEnd R θ (k + 1) = (batAt R θ k).start + (batAt R θ k).len := by
  have hc := batches_contig hc0 hR hθ
  unfold batEnd
  split_ifs with h1
  · rw [batAt_eq_getElem R θ h1, batAt_eq_getElem R θ hk]
    exact (hc.step k h1).symm
  · have hlast : k = (batches R θ).length - 1 := by unfold nBat at hk h1; omega
    rw [batAt_eq_getElem R θ hk]
    have := hc.last_end (by unfold nBat at hk; omega)
    simpa [hlast] using this.symm

private lemma batEnd_mono {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {m₁ m₂ : ℕ}
    (h12 : m₁ ≤ m₂) (hm2 : m₂ ≤ nBat R θ) : batEnd R θ m₁ ≤ batEnd R θ m₂ := by
  induction m₂ with
  | zero =>
    have : m₁ = 0 := by omega
    subst this; exact le_rfl
  | succ m₂ ih =>
    rcases h12.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have hle := ih (by omega) (by omega)
      rw [batEnd_succ hc0 hR hθ (by omega), ← batEnd_lt R θ (by omega)]
      omega

private lemma batAt_bounds {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {k : ℕ} (hk : k < nBat R θ) :
    1 ≤ (batAt R θ k).len ∧ (batAt R θ k).len ≤ R ∧
      2 * R ≤ (batAt R θ k).dep ∧ (batAt R θ k).dep ≤ 3 * R := by
  have hmem : batAt R θ k ∈ batches R θ := by
    rw [batAt_eq_getElem R θ hk]; exact List.getElem_mem hk
  have hlen1 : 1 ≤ (batAt R θ k).len := by
    have hc := batches_contig hc0 hR hθ
    rw [batAt_eq_getElem R θ hk]; exact hc.len_pos k hk
  unfold batches at hmem
  rw [List.mem_flatMap] at hmem
  obtain ⟨h, _, hbmem⟩ := hmem
  rw [List.mem_map] at hbmem
  obtain ⟨b, _, hBeq⟩ := hbmem
  rw [← hBeq] at hlen1 ⊢
  have h2 : θ.2 ∈ Fintype.piFinset
      (fun _ : Fin K => Fintype.piFinset (fun _ : Fin (nbMax c0) => depSet R)) :=
    (Finset.mem_product.1 hθ).2
  have hdep : 2 * R ≤ depAt θ R h b ∧ depAt θ R h b ≤ 3 * R := by
    unfold depAt
    split_ifs with hb
    · exact Finset.mem_Icc.1 ((Fintype.mem_piFinset.1 ((Fintype.mem_piFinset.1 h2) h)) ⟨b, hb⟩)
    · omega
  exact ⟨hlen1, Nat.min_le_left _ _, hdep.1, hdep.2⟩

private lemma batOf_eq {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {k' s : ℕ} (hk' : k' < nBat R θ)
    (hs1 : (batAt R θ k').start ≤ s) (hs2 : s < (batAt R θ k').start + (batAt R θ k').len) :
    batOf R θ s = k' := by
  have hc := batches_contig hc0 hR hθ
  let L := batches R θ
  have hk'L : k' < L.length := hk'
  have hget : L[k']'hk'L = batAt R θ k' := (batAt_eq_getElem R θ hk').symm
  have hs1' : (L[k']'hk'L).start ≤ s := by rw [hget]; exact hs1
  have hs2' : s < (L[k']'hk'L).start + (L[k']'hk'L).len := by rw [hget]; exact hs2
  set p : Bat → Bool := fun B => decide (B.start ≤ s)
  have htake : ∀ B ∈ L.take (k' + 1), p B = true := by
    intro B hB
    rw [List.mem_iff_getElem] at hB
    obtain ⟨j, hj, rfl⟩ := hB
    rw [List.length_take] at hj
    have hjL : j < L.length := by omega
    rw [List.getElem_take]
    have hle : L[j].start ≤ L[k'].start := hc.mono_start hjL hk'L (by omega)
    simp only [p, decide_eq_true_eq]; omega
  have hdrop : ∀ B ∈ L.drop (k' + 1), p B = false := by
    intro B hB
    rw [List.mem_iff_getElem] at hB
    obtain ⟨j, hj, rfl⟩ := hB
    rw [List.length_drop] at hj
    have hjL : k' + 1 + j < L.length := by omega
    rw [List.getElem_drop]
    have hlt : L[k'].start + L[k'].len ≤ L[k' + 1 + j].start :=
      hc.add_len_le_start hk'L hjL (by omega)
    simp only [p, decide_eq_false_iff_not]; omega
  have hflt : L.filter p = L.take (k' + 1) := by
    conv_lhs => rw [← List.take_append_drop (k' + 1) L]
    rw [List.filter_append, List.filter_eq_self.2 htake,
      List.filter_eq_nil_iff.2 (fun B hB => by simp [hdrop B hB]), List.append_nil]
  unfold batOf
  change (L.filter p).length - 1 = k'
  rw [hflt, List.length_take, Nat.min_eq_left (by omega : k' + 1 ≤ L.length)]
  omega

end batches

section routes

open SCBatches

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma rtPre_props {a₀ x : V} {M : ℕ} {u : List V} (hu : u ∈ rtPre G a₀ x M) :
    u.head? = some x ∧ u.Nodup ∧ u.IsChain G.Adj ∧ u.length = M + 1 ∧ a₀ ∉ u := by
  rw [rtPre, Finset.mem_filter, Walks.mem_pfrom] at hu
  exact ⟨hu.1.1, hu.1.2.1, hu.1.2.2, hu.2.1, hu.2.2⟩

private lemma vtx_eq_getElem {x : V} {u : List V} {t : ℕ} (ht : t < u.length) :
    vtx x u t = u[t] := by
  unfold vtx; exact List.getD_eq_getElem u x ht

private lemma prd_eq_getElem {a₀ : V} {u : List V} {t : ℕ} (ht0 : 1 ≤ t) (ht : t - 1 < u.length) :
    prd a₀ u t = u[t - 1] := by
  unfold prd; rw [if_neg (by omega)]; exact List.getD_eq_getElem u a₀ ht

private lemma vtx_zero_eq {x : V} {u : List V} (hh : u.head? = some x) :
    vtx x u 0 = x := by
  cases u with
  | nil => simp at hh
  | cons v vs => simp only [List.head?_cons, Option.some.injEq] at hh; simp [vtx, hh]

private lemma getLastD_eq_getElem_of_length {α : Type*} {q : List α} {n : ℕ} (dflt : α)
    (h : q.length = n + 1) : q.getLastD dflt = q[n]'(by omega) := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
  have h1 : q.length - 1 = n := by omega
  rw [h1, List.getElem?_eq_getElem (by omega)]; rfl

private lemma rtPre_adj_prd_vtx {a₀ x : V} (hadj : G.Adj a₀ x) {M : ℕ} {u : List V}
    (hu : u ∈ rtPre G a₀ x M) {t : ℕ} (ht : t ≤ M) :
    G.Adj (prd a₀ u t) (vtx x u t) := by
  obtain ⟨hh, _, hch, hlen, _⟩ := rtPre_props G hu
  cases t with
  | zero => rw [vtx_zero_eq hh]; simpa [prd] using hadj
  | succ t' =>
    rw [prd_eq_getElem (by omega) (by omega), vtx_eq_getElem (by omega)]
    exact List.isChain_iff_getElem.1 hch t' (by omega)

private lemma rtPre_next_mem_kidsF {a₀ x : V} {M : ℕ} {u : List V}
    (hu : u ∈ rtPre G a₀ x M) {t : ℕ} (ht : t < M) :
    vtx x u (t + 1) ∈ kidsF G (prd a₀ u t) (vtx x u t) := by
  obtain ⟨_, hnd, hch, hlen, ha0⟩ := rtPre_props G hu
  unfold kidsF
  rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
  refine ⟨?_, ?_⟩
  · cases t with
    | zero =>
      rw [vtx_eq_getElem (by omega)]
      simp only [prd, ↓reduceIte]
      intro heq; exact ha0 (heq ▸ List.getElem_mem (by omega))
    | succ t' =>
      rw [vtx_eq_getElem (by omega), prd_eq_getElem (by omega) (by omega)]
      intro heq
      have := (List.nodup_iff_injective_getElem.1 hnd) (a₁ := ⟨t' + 2, by omega⟩)
        (a₂ := ⟨t', by omega⟩) heq
      simp at this
  · rw [vtx_eq_getElem (by omega), vtx_eq_getElem (by omega)]
    exact List.isChain_iff_getElem.1 hch t (by omega)

private lemma rtPre_take {a₀ x : V} {M M' : ℕ} {u : List V} (hu : u ∈ rtPre G a₀ x M)
    (hle : M' ≤ M) : u.take (M' + 1) ∈ rtPre G a₀ x M' := by
  obtain ⟨hh, hnd, hch, hlen, ha0⟩ := rtPre_props G hu
  unfold rtPre
  rw [Finset.mem_filter, Walks.mem_pfrom]
  refine ⟨⟨?_, hnd.take, hch.take _⟩, ?_, fun h => ha0 (List.mem_of_mem_take h)⟩
  · rw [List.head?_take, if_neg (by omega)]; exact hh
  · rw [List.length_take]; omega

private lemma mem_extSet_iff {a₀ x : V} {M j : ℕ} {u u' : List V}
    (hu : u ∈ rtPre G a₀ x M) :
    u' ∈ extSet G a₀ x u j ↔ u' ∈ rtPre G a₀ x (M + j) ∧ u'.take (M + 1) = u := by
  have hlen : u.length = M + 1 := (rtPre_props G hu).2.2.2.1
  unfold extSet
  rw [Finset.mem_filter, hlen, show M + 1 - 1 + j = M + j by omega]
  constructor
  · rintro ⟨hu', hpref⟩
    refine ⟨hu', ?_⟩
    obtain ⟨t, rfl⟩ := hpref
    rw [List.take_left' hlen]
  · rintro ⟨hu', htake⟩
    refine ⟨hu', ?_⟩
    rw [← htake]
    exact List.take_prefix (M + 1) u'

private lemma extSet_zero {a₀ x : V} {M : ℕ} {u : List V} (hu : u ∈ rtPre G a₀ x M) :
    extSet G a₀ x u 0 = {u} := by
  ext u'
  rw [mem_extSet_iff G hu, add_zero, Finset.mem_singleton]
  constructor
  · rintro ⟨hu', htake⟩
    have hl : u'.length = M + 1 := (rtPre_props G hu').2.2.2.1
    rw [← htake, List.take_of_length_le (by omega)]
  · rintro rfl
    have hl : u'.length = M + 1 := (rtPre_props G hu).2.2.2.1
    exact ⟨hu, List.take_of_length_le (by omega)⟩

private lemma sum_extSet_split {a₀ x : V} {M : ℕ} {u : List V} (hu : u ∈ rtPre G a₀ x M)
    (j₁ j₂ : ℕ) (f : List V → ℝ) :
    ∑ u' ∈ extSet G a₀ x u (j₁ + j₂), f u' =
      ∑ w ∈ extSet G a₀ x u j₁, ∑ u' ∈ extSet G a₀ x w j₂, f u' := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := extSet G a₀ x u (j₁ + j₂))
    (t := extSet G a₀ x u j₁) (g := fun u' => u'.take (M + j₁ + 1)) ?_]
  · refine Finset.sum_congr rfl fun w hw => ?_
    have hw_rt : w ∈ rtPre G a₀ x (M + j₁) := ((mem_extSet_iff G hu).1 hw).1
    have hw_take : w.take (M + 1) = u := ((mem_extSet_iff G hu).1 hw).2
    congr 1; ext u'
    rw [Finset.mem_filter, mem_extSet_iff G hu, mem_extSet_iff G hw_rt]
    have hadd : M + (j₁ + j₂) = M + j₁ + j₂ := by omega
    rw [hadd]
    constructor
    · rintro ⟨⟨hu', _⟩, hwt⟩; exact ⟨hu', hwt⟩
    · rintro ⟨hu', hwt⟩
      refine ⟨⟨hu', ?_⟩, hwt⟩
      rw [← hw_take, ← hwt, List.take_take, Nat.min_eq_left (by omega)]
  · intro u' hu'
    rw [mem_extSet_iff G hu] at hu' ⊢
    refine ⟨rtPre_take G hu'.1 (by omega), ?_⟩
    rw [List.take_take, Nat.min_eq_left (by omega), hu'.2]

private lemma card_extSet_one_le {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) {a₀ x : V}
    (hadj : G.Adj a₀ x) {M : ℕ} {u : List V} (hu : u ∈ rtPre G a₀ x M) :
    (extSet G a₀ x u 1).card ≤ d := by
  have hlen : u.length = M + 1 := (rtPre_props G hu).2.2.2.1
  have hmaps : ∀ u' ∈ extSet G a₀ x u 1,
      u'.getLastD x ∈ kidsF G (prd a₀ u M) (vtx x u M) := by
    intro u' hu'
    rw [mem_extSet_iff G hu] at hu'
    have hlen' : u'.length = M + 2 := (rtPre_props G hu'.1).2.2.2.1
    have hlast : u'.getLastD x = vtx x u' (M + 1) := by
      rw [getLastD_eq_getElem_of_length x hlen', vtx_eq_getElem (by omega)]
    have hv_eq : vtx x u' M = vtx x u M := by
      rw [vtx_eq_getElem (by omega), vtx_eq_getElem (by omega)]
      have h := congrArg (fun l => l[M]?) hu'.2
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem (by omega),
        List.getElem?_eq_getElem (by omega)] at h
      exact Option.some.inj h
    have hp_eq : prd a₀ u' M = prd a₀ u M := by
      cases M with
      | zero => simp [prd]
      | succ M' =>
        rw [prd_eq_getElem (by omega) (by omega), prd_eq_getElem (by omega) (by omega)]
        have h := congrArg (fun l => l[M']?) hu'.2
        rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem (by omega),
          List.getElem?_eq_getElem (by omega)] at h
        exact Option.some.inj h
    rw [hlast, ← hv_eq, ← hp_eq]
    exact rtPre_next_mem_kidsF G hu'.1 (by omega)
  have hinj : Set.InjOn (fun u' : List V => u'.getLastD x) (extSet G a₀ x u 1 : Set (List V)) := by
    intro u₁ h1 u₂ h2 heq
    rw [Finset.mem_coe, mem_extSet_iff G hu] at h1 h2
    have hl1 : u₁.length = M + 2 := (rtPre_props G h1.1).2.2.2.1
    have hl2 : u₂.length = M + 2 := (rtPre_props G h2.1).2.2.2.1
    apply List.ext_getElem (by omega)
    intro i hi1 hi2
    by_cases hlt : i < M + 1
    · have e1 : u₁[i] = u[i]'(by omega) := by
        have h := congrArg (fun l => l[i]?) h1.2
        rw [List.getElem?_take_of_lt hlt, List.getElem?_eq_getElem hi1,
          List.getElem?_eq_getElem (by omega)] at h
        exact Option.some.inj h
      have e2 : u₂[i] = u[i]'(by omega) := by
        have h := congrArg (fun l => l[i]?) h2.2
        rw [List.getElem?_take_of_lt hlt, List.getElem?_eq_getElem hi2,
          List.getElem?_eq_getElem (by omega)] at h
        exact Option.some.inj h
      rw [e1, e2]
    · have hi : i = M + 1 := by omega
      subst hi
      exact (getLastD_eq_getElem_of_length x hl1).symm.trans
        (heq.trans (getLastD_eq_getElem_of_length x hl2))
  have hcard_le := Finset.card_le_card_of_injOn (fun u' : List V => u'.getLastD x) hmaps hinj
  have hkids_le : (kidsF G (prd a₀ u M) (vtx x u M)).card ≤ d := by
    unfold kidsF
    have hadj' : G.Adj (vtx x u M) (prd a₀ u M) := (rtPre_adj_prd_vtx G hadj hu le_rfl).symm
    rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G _ _).2 hadj'),
      SimpleGraph.card_neighborFinset_eq_degree]
    have := hdeg (vtx x u M); omega
  exact hcard_le.trans hkids_le

private lemma card_extSet_le {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) {a₀ x : V}
    (hadj : G.Adj a₀ x) {M : ℕ} {u : List V} (hu : u ∈ rtPre G a₀ x M) (j : ℕ) :
    (extSet G a₀ x u j).card ≤ d ^ j := by
  induction j with
  | zero => rw [extSet_zero G hu]; simp
  | succ j ih =>
    have hsum : ((extSet G a₀ x u (j + 1)).card : ℝ) ≤ (d : ℝ) ^ (j + 1) := by
      have e := sum_extSet_split G hu j 1 (fun _ => (1 : ℝ))
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at e
      rw [e]
      calc ∑ w ∈ extSet G a₀ x u j, ((extSet G a₀ x w 1).card : ℝ)
          ≤ ∑ _w ∈ extSet G a₀ x u j, (d : ℝ) := Finset.sum_le_sum fun w hw => by
            exact_mod_cast card_extSet_one_le G hdeg hadj ((mem_extSet_iff G hu).1 hw).1
        _ = ((extSet G a₀ x u j).card : ℝ) * (d : ℝ) := by simp
        _ ≤ (d : ℝ) ^ j * (d : ℝ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast ih) (Nat.cast_nonneg d)
        _ = (d : ℝ) ^ (j + 1) := by rw [pow_succ]
    exact_mod_cast hsum

private lemma card_extSet_filter_le {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) {a₀ x : V}
    (hadj : G.Adj a₀ x) {M i l : ℕ} (hil : i ≤ l) {u w : List V}
    (hu : u ∈ rtPre G a₀ x M) (hw : w ∈ extSet G a₀ x u i) :
    ((extSet G a₀ x u l).filter (fun u' => w <+: u')).card ≤ d ^ (l - i) := by
  have hw_rt : w ∈ rtPre G a₀ x (M + i) := ((mem_extSet_iff G hu).1 hw).1
  have hsub : (extSet G a₀ x u l).filter (fun u' => w <+: u') ⊆ extSet G a₀ x w (l - i) := by
    intro u' hu'
    rw [Finset.mem_filter] at hu'
    have hu'_rt : u' ∈ rtPre G a₀ x (M + l) := ((mem_extSet_iff G hu).1 hu'.1).1
    have hlen_w : w.length = M + i + 1 := (rtPre_props G hw_rt).2.2.2.1
    unfold extSet
    rw [Finset.mem_filter, hlen_w, show M + i + 1 - 1 + (l - i) = M + l by omega]
    exact ⟨hu'_rt, hu'.2⟩
  exact (Finset.card_le_card hsub).trans (card_extSet_le G hdeg hadj hw_rt (l - i))

private lemma vtx_eq_of_take_eq {x : V} {u₁ u₂ : List V} {t s : ℕ}
    (h : u₁.take (t + 1) = u₂.take (t + 1)) (h1 : t < u₁.length) (h2 : t < u₂.length)
    (hs : s ≤ t) : vtx x u₁ s = vtx x u₂ s := by
  rw [vtx_eq_getElem (by omega), vtx_eq_getElem (by omega)]
  have := congrArg (fun l => l[s]?) h
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
    List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
  exact Option.some.inj this

private lemma prd_eq_of_take_eq {a₀ : V} {u₁ u₂ : List V} {t s : ℕ}
    (h : u₁.take (t + 1) = u₂.take (t + 1)) (h1 : t < u₁.length) (h2 : t < u₂.length)
    (hs : s ≤ t) : prd a₀ u₁ s = prd a₀ u₂ s := by
  cases s with
  | zero => simp [prd]
  | succ s' =>
    rw [prd_eq_getElem (by omega) (by omega), prd_eq_getElem (by omega) (by omega)]
    have := congrArg (fun l => l[s']?) h
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
      List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
    exact Option.some.inj this

private lemma retInt_eq_of_take_eq {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {a₀ x : V} {u₁ u₂ : List V} {t k : ℕ}
    (h : u₁.take (t + 1) = u₂.take (t + 1)) (h1 : t < u₁.length) (h2 : t < u₂.length)
    (hk : k ≤ nBat R θ) (ht : batEnd R θ k ≤ t) :
    retInt G R θ a₀ x u₁ k = retInt G R θ a₀ x u₂ k := by
  unfold retInt
  refine Finset.biUnion_congr rfl fun k' hk' => ?_
  rw [Finset.mem_range] at hk'
  have hk'n : k' < nBat R θ := by omega
  have he1 : (batAt R θ k').start + (batAt R θ k').len ≤ t := by
    rw [← batEnd_succ hc0 hR hθ hk'n]
    exact (batEnd_mono hc0 hR hθ (by omega) hk).trans ht
  have he0 : (batAt R θ k').start ≤ t := by omega
  rw [prd_eq_of_take_eq h h1 h2 he0, vtx_eq_of_take_eq h h1 h2 he0,
    prd_eq_of_take_eq h h1 h2 he1, vtx_eq_of_take_eq h h1 h2 he1]

private lemma bInt_eq_of_take_eq {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {a₀ x : V} {u₁ u₂ : List V} {t k : ℕ}
    (h : u₁.take (t + 1) = u₂.take (t + 1)) (h1 : t < u₁.length) (h2 : t < u₂.length)
    (hk : k < nBat R θ) (ht : (batAt R θ k).start ≤ t) :
    bInt G R θ a₀ x u₁ k = bInt G R θ a₀ x u₂ k := by
  unfold bInt
  rw [retInt_eq_of_take_eq G hc0 hR hθ h h1 h2 (by omega) (by rwa [batEnd_lt R θ hk]),
    prd_eq_of_take_eq h h1 h2 ht, vtx_eq_of_take_eq h h1 h2 ht]

private lemma partP_split {d K NB : ℕ} (lam : V → ℝ) (R : ℕ) (θ : RPar K NB)
    (a₀ x : V) (u : List V) {t₀ t₁ t₂ : ℕ} (h01 : t₀ ≤ t₁) (h12 : t₁ ≤ t₂) (σ : V → Bool) :
    partP G d lam R θ a₀ x u t₀ t₂ σ =
      partP G d lam R θ a₀ x u t₀ t₁ σ * partP G d lam R θ a₀ x u t₁ t₂ σ := by
  unfold partP
  have hun : Ico t₀ t₂ = Ico t₀ t₁ ∪ Ico t₁ t₂ := by
    ext s; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  have hdisj : Disjoint (Ico t₀ t₁) (Ico t₁ t₂) := by
    rw [Finset.disjoint_left]; intro s h1 h2
    rw [Finset.mem_Ico] at h1 h2; omega
  rw [hun, Finset.prod_union hdisj]

private lemma partP_in_bat_eq_of_take_eq {d : ℕ} {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {lam : V → ℝ} {a₀ x : V}
    {k i : ℕ} (hk : k < nBat R θ) (hi : i ≤ (batAt R θ k).len)
    {u₁ u₂ : List V}
    (h : u₁.take ((batAt R θ k).start + i + 1) = u₂.take ((batAt R θ k).start + i + 1))
    (h1 : (batAt R θ k).start + i < u₁.length) (h2 : (batAt R θ k).start + i < u₂.length)
    (σ : V → Bool) :
    partP G d lam R θ a₀ x u₁ (batAt R θ k).start ((batAt R θ k).start + i) σ =
      partP G d lam R θ a₀ x u₂ (batAt R θ k).start ((batAt R θ k).start + i) σ := by
  unfold partP
  refine Finset.prod_congr rfl fun s hs => ?_
  rw [Finset.mem_Ico] at hs
  have hbof : batOf R θ s = k := batOf_eq hc0 hR hθ hk hs.1 (by omega)
  unfold stepF
  rw [hbof, bInt_eq_of_take_eq G hc0 hR hθ h h1 h2 hk (by omega),
    prd_eq_of_take_eq h h1 h2 (by omega), vtx_eq_of_take_eq h h1 h2 (by omega),
    vtx_eq_of_take_eq h h1 h2 (by omega)]

private def routeSeg (a₀ : V) (u : List V) (t₀ j : ℕ) : List V :=
  if t₀ = 0 then a₀ :: u.take (j + 1) else (u.drop (t₀ - 1)).take (j + 2)

private lemma routeSeg_length {a₀ : V} {u : List V} {M t₀ j : ℕ} (hlen : u.length = M + 1)
    (h : t₀ + j ≤ M) : (routeSeg a₀ u t₀ j).length = j + 2 := by
  unfold routeSeg
  split_ifs with ht0
  · simp [Nat.min_eq_left (by omega : j + 1 ≤ u.length)]
  · simp [Nat.min_eq_left (by omega : j + 2 ≤ u.length - (t₀ - 1))]

private lemma routeSeg_getElem {a₀ x : V} {u : List V} {M t₀ j : ℕ} (hlen : u.length = M + 1)
    (h : t₀ + j ≤ M) {i : ℕ} (hi : i < (routeSeg a₀ u t₀ j).length) :
    (routeSeg a₀ u t₀ j)[i] = if i = 0 then prd a₀ u t₀ else vtx x u (t₀ + i - 1) := by
  have hi' : i < j + 2 := by rwa [routeSeg_length hlen h] at hi
  by_cases ht0 : t₀ = 0
  · subst ht0
    by_cases hi0 : i = 0
    · subst hi0; simp [routeSeg, prd]
    · cases i with
      | zero => contradiction
      | succ i' =>
        simp only [routeSeg, ↓reduceIte, List.getElem_cons_succ, List.getElem_take,
          Nat.succ_ne_zero]
        rw [vtx_eq_getElem (by omega)]; simp
  · by_cases hi0 : i = 0
    · subst hi0
      simp only [routeSeg, if_neg ht0, List.getElem_take, List.getElem_drop, add_zero, ↓reduceIte]
      rw [prd_eq_getElem (by omega) (by omega)]
    · simp only [routeSeg, if_neg ht0, if_neg hi0, List.getElem_take, List.getElem_drop]
      rw [vtx_eq_getElem (by omega)]; congr 1; omega

private lemma routeSeg_mem_fwdPaths {a₀ x : V} (hadj : G.Adj a₀ x) {M : ℕ} {u : List V}
    (hu : u ∈ rtPre G a₀ x M) {t₀ j : ℕ} (h : t₀ + j ≤ M) :
    routeSeg a₀ u t₀ j ∈ SCLarge.fwdPaths G (prd a₀ u t₀) (vtx x u t₀) j := by
  obtain ⟨hh, hnd, hch, hlen, ha0⟩ := rtPre_props G hu
  have hqlen : (routeSeg a₀ u t₀ j).length = j + 2 := routeSeg_length hlen h
  unfold SCLarge.fwdPaths
  rw [Finset.mem_filter, Walks.mem_pfrom]
  refine ⟨⟨?_, ?_, ?_⟩, hqlen, ?_⟩
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega : 0 < (routeSeg a₀ u t₀ j).length)]
    congr 1; simpa using routeSeg_getElem (a₀ := a₀) (x := x) hlen h (i := 0) (by omega)
  · unfold routeSeg
    split_ifs with ht0
    · rw [List.nodup_cons]; exact ⟨fun hm => ha0 (List.mem_of_mem_take hm), hnd.take⟩
    · exact hnd.drop.take
  · rw [List.isChain_iff_getElem]
    intro i hi
    have h1 := routeSeg_getElem (a₀ := a₀) (x := x) hlen h (i := i) (by omega)
    have h2 := routeSeg_getElem (a₀ := a₀) (x := x) hlen h (i := i + 1) hi
    rw [h1, h2]; simp only [Nat.succ_ne_zero, ↓reduceIte]
    by_cases hi0 : i = 0
    · subst hi0; simpa using rtPre_adj_prd_vtx G hadj hu (t := t₀) (by omega)
    · rw [if_neg hi0]
      have hsub : t₀ + (i + 1) - 1 = t₀ + i := by omega
      rw [hsub, vtx_eq_getElem (by omega), vtx_eq_getElem (by omega)]
      have hidx : t₀ + i - 1 + 1 = t₀ + i := by omega
      simpa [hidx] using List.isChain_iff_getElem.1 hch (t₀ + i - 1) (by omega)
  · rw [List.getElem?_eq_getElem (by omega : 1 < (routeSeg a₀ u t₀ j).length)]
    congr 1; simpa using routeSeg_getElem (a₀ := a₀) (x := x) hlen h (i := 1) (by omega)

private lemma routeSeg_getLastD {a₀ x : V} {u : List V} {M t₀ j : ℕ} (hlen : u.length = M + 1)
    (h : t₀ + j ≤ M) (dflt : V) :
    (routeSeg a₀ u t₀ j).getLastD dflt = vtx x u (t₀ + j) := by
  have hqlen := routeSeg_length (a₀ := a₀) hlen h
  rw [getLastD_eq_getElem_of_length dflt hqlen]
  simpa using routeSeg_getElem (x := x) hlen h (i := j + 1) (by omega)

private lemma prd_mem_inc {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {a₀ x : V} (hadj : G.Adj a₀ x)
    {k : ℕ} (hk : k < nBat R θ) {u : List V} (hu : u ∈ rtPre G a₀ x (batAt R θ k).start) :
    prd a₀ u (batAt R θ k).start ∈ insert a₀ (retInt G R θ a₀ x u k) := by
  cases k with
  | zero =>
    have h0 : (batAt R θ 0).start = 0 := by
      rw [← batEnd_lt R θ hk, batEnd_zero hc0 hR hθ]
    rw [h0]; simp [prd]
  | succ k'' =>
    apply Finset.mem_insert_of_mem
    unfold retInt
    rw [Finset.mem_biUnion]
    refine ⟨k'', Finset.mem_range.2 (Nat.lt_succ_self _), ?_⟩
    rw [Finset.mem_sdiff]
    have hk''n : k'' < nBat R θ := by omega
    have hbnd := batAt_bounds hc0 hR hθ hk''n
    have hstep : (batAt R θ k'').start + (batAt R θ k'').len = (batAt R θ (k'' + 1)).start := by
      rw [← batEnd_succ hc0 hR hθ hk''n, batEnd_lt R θ hk]
    obtain ⟨_, _, _, hlen, _⟩ := rtPre_props G hu
    constructor
    · unfold fwdSet
      rw [Finset.mem_biUnion]
      refine ⟨(batAt R θ k'').len - 1, Finset.mem_range.2 (by omega), Finset.mem_image.2 ?_⟩
      refine ⟨routeSeg a₀ u (batAt R θ k'').start ((batAt R θ k'').len - 1),
        routeSeg_mem_fwdPaths G hadj hu (by omega), ?_⟩
      rw [routeSeg_getLastD (x := x) hlen (by omega), vtx_eq_getElem (by omega),
        prd_eq_getElem (by omega) (by omega)]
      congr 1; omega
    · rw [hstep]
      intro hmem
      unfold fwdSet at hmem
      rw [Finset.mem_biUnion] at hmem
      obtain ⟨j, _, hjmem⟩ := hmem
      rw [Finset.mem_image] at hjmem
      obtain ⟨q, hq, hqlast⟩ := hjmem
      unfold SCLarge.fwdPaths at hq
      rw [Finset.mem_filter, Walks.mem_pfrom] at hq
      obtain ⟨⟨hqhead, hqnd, _⟩, hqlen, _⟩ := hq
      have hq0 : q[0]'(by omega) = prd a₀ u (batAt R θ (k'' + 1)).start := by
        have := List.head?_eq_getElem? (l := q)
        rw [hqhead, List.getElem?_eq_getElem (by omega : 0 < q.length)] at this
        exact Option.some.inj this.symm
      have hql : q[j + 1]'(by omega) = prd a₀ u (batAt R θ (k'' + 1)).start := by
        rw [getLastD_eq_getElem_of_length _ hqlen] at hqlast; exact hqlast
      have hinj := (List.nodup_iff_injective_getElem.1 hqnd) (a₁ := ⟨j + 1, by omega⟩)
        (a₂ := ⟨0, by omega⟩) (hql.trans hq0.symm)
      simp at hinj

end routes

/-! ## Section 3: Support of `hbField` and unique forward ancestor in `bInt` -/

section geom

open SCBatches

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma wlab_pword {d : ℕ} (sl : Walks.SlotLabel G d) :
    ∀ (γ : List V) (r : V), γ.head? = some r → γ.IsChain G.Adj →
      wlab G d sl r (pword G d sl γ) = γ.getLastD r
  | [], _, hh, _ => by simp at hh
  | [a], r, hh, _ => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    simp [wlab, pword]
  | a :: b :: rest, r, hh, hch => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    obtain ⟨hab, hrest⟩ := List.isChain_cons_cons.1 hch
    have hstep : slotStep G d sl a (sl.slot a b) = b := by
      unfold slotStep
      have hex : ∃ u, G.Adj a u ∧ sl.slot a u = sl.slot a b := ⟨b, hab, rfl⟩
      rw [dif_pos hex]
      exact sl.inj hex.choose_spec.1 hab hex.choose_spec.2
    have hpw : pword G d sl (a :: b :: rest) = sl.slot a b :: pword G d sl (b :: rest) := by
      simp [pword]
    have hlast : (a :: b :: rest).getLastD a = (b :: rest).getLastD b := by
      rw [List.getLastD_eq_getLast?, List.getLastD_eq_getLast?,
        List.getLast?_eq_some_getLast (List.cons_ne_nil a (b :: rest)),
        List.getLast?_eq_some_getLast (List.cons_ne_nil b rest),
        List.getLast_cons (List.cons_ne_nil b rest)]; rfl
    rw [hpw, wlab, List.foldl_cons, hstep, ← wlab, hlast]
    exact wlab_pword sl (b :: rest) b rfl hrest

private lemma hbField_eq_zero_of_not_mem {d : ℕ} (sl : Walks.SlotLabel G d) (P : HBProv d)
    (lam : V → ℝ) (I : Finset V) (r : V) (a0 : ℝ) (wv : V → ℝ) (σ : V → Bool) {ζ : V}
    (hζ : ζ ∉ I) :
    hbField G d sl P lam I r a0 wv σ ζ = 0 := by
  unfold hbField
  refine Finset.sum_eq_zero fun z hz => ?_
  exfalso
  rw [Finset.mem_filter] at hz
  obtain ⟨hzfree, hzwlab⟩ := hz
  unfold freeS at hzfree
  rw [Finset.mem_image] at hzfree
  obtain ⟨γ, hγf, rfl⟩ := hzfree
  have hγi := (Finset.mem_filter.1 hγf).1
  unfold ipath at hγi
  rw [Finset.mem_filter, Walks.mem_pfrom] at hγi
  obtain ⟨⟨hh, _, hch⟩, hmemI⟩ := hγi
  have hne : γ ≠ [] := by intro h; simp [h] at hh
  rw [wlab_pword G sl γ r hh hch] at hzwlab
  have hlast_mem : γ.getLastD r ∈ γ := by
    rw [List.getLastD_eq_getLast? , List.getLast?_eq_some_getLast hne]
    exact List.getLast_mem hne
  exact hζ (hzwlab ▸ hmemI _ hlast_mem)

private lemma getLastD_append_singleton {α : Type*} (l : List α) (a d : α) :
    (l ++ [a]).getLastD d = a := by
  rw [List.getLastD_eq_getLast?, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil a [])]
  rfl

private lemma list_isChain_append_singleton {α : Type*} {R : α → α → Prop} {l : List α} {b : α}
    (hne : l ≠ []) (hcl : l.IsChain R) (hadj : R (l.getLast hne) b) :
    (l ++ [b]).IsChain R := by
  rw [List.isChain_iff_getElem] at hcl ⊢
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hlt : i + 1 < l.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
    exact hcl i hlt
  · have hi_eq : i = l.length - 1 := by omega
    have hi1_eq : i + 1 = l.length := by omega
    rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
    simp only [hi1_eq, Nat.sub_self, List.getElem_singleton]
    have hlast : l[i]'(by omega) = l.getLast hne := by
      rw [List.getLast_eq_getElem]; congr 1
    rwa [hlast]

/-- Concatenating `routeSeg a₀ w st i` with a descendant forward path `q_w` stays in `fwdPaths`. -/
private lemma concat_fwdPaths_mem {d : ℕ} {O Inc : Finset V} {a₀ x p₀ r : V}
    {st i D R_lim : ℕ} {u w : List V} (hadj : G.Adj a₀ x)
    (hu : u ∈ rtPre G a₀ x st) (hw : w ∈ extSet G a₀ x u i)
    (hp₀ : p₀ = prd a₀ u st) (hr : r = vtx x u st)
    (hp₀_inc : p₀ ∈ Inc) (hchk : chkFwd G d O Inc p₀ r R_lim)
    (hi1 : 1 ≤ i) (hDR : D ≤ R_lim) {j_w : ℕ} (hj_w : i + j_w < D)
    {q_w : List V}
    (hq_w : q_w ∈ SCLarge.fwdPaths G (vtx x w (st + i - 1)) (vtx x w (st + i)) j_w) :
    routeSeg a₀ w st i ++ q_w.drop 2 ∈ SCLarge.fwdPaths G p₀ r (i + j_w) ∧
      (routeSeg a₀ w st i ++ q_w.drop 2).getLastD p₀ = q_w.getLastD (vtx x w (st + i - 1)) := by
  have hw_rt : w ∈ rtPre G a₀ x (st + i) := ((mem_extSet_iff G hu).1 hw).1
  have hw_take : w.take (st + 1) = u := ((mem_extSet_iff G hu).1 hw).2
  have hu_len : u.length = st + 1 := (rtPre_props G hu).2.2.2.1
  have hw_len : w.length = st + i + 1 := (rtPre_props G hw_rt).2.2.2.1
  have htake_eq : w.take (st + 1) = u.take (st + 1) := by
    rw [hw_take, List.take_of_length_le (by omega)]
  have hp₀_w : prd a₀ w st = p₀ := by
    rw [hp₀]; exact prd_eq_of_take_eq htake_eq (by omega) (by omega) le_rfl
  have hr_w : vtx x w st = r := by
    rw [hr]; exact vtx_eq_of_take_eq htake_eq (by omega) (by omega) le_rfl
  set seg := routeSeg a₀ w st i
  have hseg_fwd : seg ∈ SCLarge.fwdPaths G p₀ r i := by
    have h := routeSeg_mem_fwdPaths G hadj hw_rt (t₀ := st) (j := i) le_rfl
    rwa [hp₀_w, hr_w] at h
  have hseg_len : seg.length = i + 2 := routeSeg_length hw_len le_rfl
  unfold SCLarge.fwdPaths at hq_w
  rw [Finset.mem_filter, Walks.mem_pfrom] at hq_w
  obtain ⟨⟨hq_head, hq_nd, hq_ch⟩, hq_len, hq_one⟩ := hq_w
  have hq0 : q_w[0]'(by omega) = vtx x w (st + i - 1) := by
    have := List.head?_eq_getElem? (l := q_w)
    rw [hq_head, List.getElem?_eq_getElem (by omega : 0 < q_w.length)] at this
    exact Option.some.inj this.symm
  have hq1 : q_w[1]'(by omega) = vtx x w (st + i) := by
    rw [List.getElem?_eq_getElem (by omega : 1 < q_w.length)] at hq_one
    exact Option.some.inj hq_one
  have hseg_i : seg[i]'(by omega) = q_w[0]'(by omega) := by
    have hi_seg : i < (routeSeg a₀ w st i).length := by rw [routeSeg_length hw_len le_rfl]; omega
    rw [hq0]; simpa [seg, hi_seg, show i ≠ 0 by omega] using
      routeSeg_getElem (x := x) hw_len le_rfl hi_seg
  have hseg_i1 : seg[i + 1]'(by omega) = q_w[1]'(by omega) := by
    have hi1_seg : i + 1 < (routeSeg a₀ w st i).length := by rw [routeSeg_length hw_len le_rfl]; omega
    rw [hq1]; simpa [seg, hi1_seg, show st + (i + 1) - 1 = st + i by omega] using
      routeSeg_getElem (x := x) hw_len le_rfl hi1_seg
  have hstep : ∀ t ≤ j_w, seg ++ (q_w.drop 2).take t ∈ SCLarge.fwdPaths G p₀ r (i + t) := by
    intro t
    induction t with
    | zero => intro _; simpa using hseg_fwd
    | succ t ih =>
      intro ht
      have hP : seg ++ (q_w.drop 2).take t ∈ SCLarge.fwdPaths G p₀ r (i + t) := ih (by omega)
      set P := seg ++ (q_w.drop 2).take t
      have hP_filt := hP
      unfold SCLarge.fwdPaths at hP_filt
      rw [Finset.mem_filter, Walks.mem_pfrom] at hP_filt
      obtain ⟨⟨hP_head, hP_nd, hP_ch⟩, hP_len, hP_one⟩ := hP_filt
      have hP_ne : P ≠ [] := by intro h; simp [h] at hP_len
      have hy_eq : (q_w.drop 2).take (t + 1) = (q_w.drop 2).take t ++ [q_w[t + 2]'(by omega)] := by
        have hlt : t < (q_w.drop 2).length := by simp [hq_len]; omega
        rw [List.take_succ_eq_append_getElem hlt]
        simp [List.getElem_drop, Nat.add_comm]
      set y := q_w[t + 2]'(by omega)
      have hP_eq : seg ++ (q_w.drop 2).take (t + 1) = P ++ [y] := by
        simp only [P, hy_eq, List.append_assoc]
      have hP_last : P.getLast hP_ne = q_w[t + 1]'(by omega) := by
        rw [List.getLast_eq_getElem]
        have hidx : P.length - 1 = i + t + 1 := by omega
        simp only [hidx]
        cases t with
        | zero =>
          simp only [P, List.take_zero, List.append_nil, add_zero]
          exact hseg_i1
        | succ t' =>
          have hge : seg.length ≤ i + (t' + 1) + 1 := by omega
          simp only [P]
          rw [List.getElem_append_right hge, List.getElem_take, List.getElem_drop]
          congr 1; omega
      have hP_lastD : P.getLastD p₀ = q_w[t + 1]'(by omega) := by
        rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hP_ne]
        exact hP_last
      have hadj_Py : G.Adj (P.getLast hP_ne) y := by
        rw [hP_last]
        exact List.isChain_iff_getElem.1 hq_ch (t + 1) (by omega)
      have hy_not_P : y ∉ P := by
        intro hyP
        rw [List.mem_iff_getElem] at hyP
        obtain ⟨s, hs, hPs⟩ := hyP
        have hs_lt : s < i := by
          by_contra hge
          push Not at hge
          have hPs_q : P[s]'hs = q_w[s - i]'(by omega) := by
            by_cases h1 : s < seg.length
            · simp only [P]; rw [List.getElem_append_left h1]
              by_cases hsi : s = i
              · subst hsi; simpa using hseg_i
              · have hsi1 : s = i + 1 := by omega
                subst hsi1; simpa [show i + 1 - i = 1 by omega] using hseg_i1
            · simp only [P]
              rw [List.getElem_append_right (by omega), List.getElem_take, List.getElem_drop]
              congr 1; omega
          have hqe : q_w[s - i]'(by omega) = q_w[t + 2]'(by omega) := by
            rw [← hPs_q]; exact hPs
          have hinj := (List.nodup_iff_injective_getElem.1 hq_nd)
            (a₁ := ⟨s - i, by omega⟩) (a₂ := ⟨t + 2, by omega⟩) hqe
          simp at hinj; omega
        by_cases hs0 : s = 0
        · subst hs0
          have hP0 : P[0]'hs = p₀ := by
            have := List.head?_eq_getElem? (l := P)
            rw [hP_head, List.getElem?_eq_getElem (by omega : 0 < P.length)] at this
            exact Option.some.inj this.symm
          have hyp0 : y = p₀ := hPs.symm.trans hP0
          have hnotadj := (hchk.2.2 (i + t) (by omega) (by omega) P hP).2.2 p₀ hp₀_inc
          have hld : P.getLastD p₀ = P.getLast hP_ne := by
            rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hP_ne]; rfl
          rw [hld] at hnotadj
          rw [hyp0] at hadj_Py
          exact hnotadj hadj_Py
        · -- `1 ≤ s < i`: build a shorter forward path `P' = P.take (s + 1) ++ [P.getLast hP_ne]`
          set P' := P.take (s + 1) ++ [P.getLast hP_ne]
          have htake_ne : P.take (s + 1) ≠ [] := by
            intro h; have := congrArg List.length h; simp [Nat.min_eq_left (by omega : s + 1 ≤ P.length)] at this
          have htake_last : (P.take (s + 1)).getLast htake_ne = y := by
            rw [List.getLast_eq_getElem]
            have htl : (P.take (s + 1)).length = s + 1 := by simp [Nat.min_eq_left (by omega : s + 1 ≤ P.length)]
            simp only [htl, Nat.add_sub_cancel, List.getElem_take]
            exact hPs
          have hP'_fwd : P' ∈ SCLarge.fwdPaths G p₀ r s := by
            unfold SCLarge.fwdPaths
            rw [Finset.mem_filter, Walks.mem_pfrom]
            refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
            · rw [List.head?_append_of_ne_nil _ htake_ne, List.head?_take, if_neg (by omega)]
              exact hP_head
            · rw [List.nodup_append]
              refine ⟨hP_nd.take, List.nodup_singleton _, fun a ha b hb => ?_⟩
              rw [List.mem_singleton] at hb; subst hb
              rw [List.mem_iff_getElem] at ha
              obtain ⟨idx, hidx, rfl⟩ := ha
              rw [List.length_take] at hidx
              rw [List.getElem_take, List.getLast_eq_getElem]
              intro heq
              have hinj := (List.nodup_iff_injective_getElem.1 hP_nd)
                (a₁ := ⟨idx, by omega⟩) (a₂ := ⟨P.length - 1, by omega⟩) heq
              simp at hinj; omega
            · exact list_isChain_append_singleton htake_ne (hP_ch.take _) (by rw [htake_last]; exact hadj_Py.symm)
            · simp [P', Nat.min_eq_left (by omega : s + 1 ≤ P.length)]
            · rw [List.getElem?_append_left (by simp [Nat.min_eq_left (by omega : s + 1 ≤ P.length)]; omega),
                List.getElem?_take_of_lt (by omega)]
              exact hP_one
          have hP'_last : P'.getLastD p₀ = P.getLastD p₀ := by
            simp only [P', getLastD_append_singleton]
            rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hP_ne]; rfl
          have hEq : P' = P := hchk.2.1 s (by omega) (i + t) (by omega) P' hP'_fwd P hP hP'_last
          have hlen_eq := congrArg List.length hEq
          simp only [P', List.length_append, List.length_take, List.length_singleton, hP_len] at hlen_eq
          omega
      rw [hP_eq]
      unfold SCLarge.fwdPaths
      rw [Finset.mem_filter, Walks.mem_pfrom]
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · rw [List.head?_append_of_ne_nil _ hP_ne]; exact hP_head
      · rw [List.nodup_append]
        exact ⟨hP_nd, List.nodup_singleton _, fun a ha b hb heq =>
          hy_not_P (by rw [List.mem_singleton] at hb; subst hb; rwa [← heq])⟩
      · exact list_isChain_append_singleton hP_ne hP_ch hadj_Py
      · simp [hP_len]; omega
      · rw [List.getElem?_append_left (by omega)]; exact hP_one
  have hfull := hstep j_w le_rfl
  have hdrop_eq : (q_w.drop 2).take j_w = q_w.drop 2 :=
    List.take_of_length_le (by simp [hq_len])
  rw [hdrop_eq] at hfull
  refine ⟨hfull, ?_⟩
  have hfull_len : (seg ++ q_w.drop 2).length = (i + j_w + 1) + 1 := by
    simp [hseg_len, hq_len]; omega
  rw [getLastD_eq_getElem_of_length p₀ hfull_len, getLastD_eq_getElem_of_length _ hq_len]
  cases j_w with
  | zero =>
    have hnil : q_w.drop 2 = [] := List.eq_nil_of_length_eq_zero (by simp [hq_len])
    simp only [hnil, List.append_nil, add_zero]
    exact hseg_i1
  | succ j' =>
    rw [List.getElem_append_right (by omega), List.getElem_drop]
    congr 1; omega

/-- If `γ_in.getLastD r ∈ I_w` for `i ∈ Icc 1 l` and `w ∈ extSet G a₀ x u i`, then `i ≤ γ_in.length - 1`
and `w = u ++ γ_in.tail.take i`. -/
private lemma eq_append_take_of_mem_fwdSet {d : ℕ} {c0 : ℝ} {K R : ℕ}
    (hc0 : 0 < c0) (hR : 1 ≤ R) {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {O : Finset V} {W : V → ℝ} {a₀ x : V} (hadj : G.Adj a₀ x)
    {k : ℕ} (hk : k < nBat R θ) {u : List V}
    (hu : u ∈ rtPre G a₀ x (batAt R θ k).start)
    (hlive : liveAt G d c0 W O R θ a₀ x u k)
    {γ_in : List V} (hγ : γ_in ∈ ipath G (bInt G R θ a₀ x u k) (vtx x u (batAt R θ k).start))
    {i : ℕ} (hi : i ∈ Icc 1 (batAt R θ k).len)
    {w : List V} (hw : w ∈ extSet G a₀ x u i)
    (hζ : γ_in.getLastD (vtx x u (batAt R θ k).start) ∈
      fwdSet G (vtx x w ((batAt R θ k).start + i - 1))
        (vtx x w ((batAt R θ k).start + i)) ((batAt R θ k).dep - i)) :
    i ≤ γ_in.length - 1 ∧ w = u ++ γ_in.tail.take i := by
  set st := (batAt R θ k).start
  set l := (batAt R θ k).len
  set D := (batAt R θ k).dep
  set p₀ := prd a₀ u st
  set r := vtx x u st
  set Inc := insert a₀ (retInt G R θ a₀ x u k)
  have hbnd := batAt_bounds hc0 hR hθ hk
  have hi1 : 1 ≤ i := (Finset.mem_Icc.1 hi).1
  have hil : i ≤ l := (Finset.mem_Icc.1 hi).2
  have hchk : chkFwd G d O Inc p₀ r (3 * R) := (hlive k le_rfl).2.2
  have hp₀_inc : p₀ ∈ Inc := prd_mem_inc G hc0 hR hθ hadj hk hu
  have hadj_p₀r : G.Adj p₀ r := rtPre_adj_prd_vtx G hadj hu le_rfl
  -- Step 1: unpack `hζ` and concatenate with `routeSeg a₀ w st i`
  unfold fwdSet at hζ
  rw [Finset.mem_biUnion] at hζ
  obtain ⟨j_w, hj_w_rng, hζ_img⟩ := hζ
  rw [Finset.mem_range] at hj_w_rng
  rw [Finset.mem_image] at hζ_img
  obtain ⟨q_w, hq_w, hq_w_last⟩ := hζ_img
  obtain ⟨hq_full, hq_full_last⟩ :=
    concat_fwdPaths_mem G hadj hu hw rfl rfl hp₀_inc hchk hi1 hbnd.2.2.2 (by omega) hq_w
  set q_full := routeSeg a₀ w st i ++ q_w.drop 2
  have hq_full_end : q_full.getLastD p₀ = γ_in.getLastD r := hq_full_last.trans hq_w_last
  -- Basic facts about `[p₀, r]` and `fwdSet \ {r}`
  have hp₀r_fwd : [p₀, r] ∈ SCLarge.fwdPaths G p₀ r 0 := by
    unfold SCLarge.fwdPaths
    rw [Finset.mem_filter, Walks.mem_pfrom]
    refine ⟨⟨rfl, ?_, ?_⟩, rfl, rfl⟩
    · simp [hadj_p₀r.ne]
    · simp [hadj_p₀r]
  have hsep : ∀ v ∈ fwdSet G p₀ r D, v ≠ r → v ∉ Inc ∧ ∀ y ∈ Inc, ¬ G.Adj v y := by
    intro v hv hvr
    unfold fwdSet at hv
    rw [Finset.mem_biUnion] at hv
    obtain ⟨j, hj, hvimg⟩ := hv
    rw [Finset.mem_range] at hj
    rw [Finset.mem_image] at hvimg
    obtain ⟨q, hq, hqlast⟩ := hvimg
    have hj1 : 1 ≤ j := by
      by_contra h0
      have hj0 : j = 0 := by omega
      subst hj0
      unfold SCLarge.fwdPaths at hq
      rw [Finset.mem_filter] at hq
      have hql : q.length = 2 := hq.2.1
      have hq1 : q[1]? = some r := hq.2.2
      have hqr : q.getLastD p₀ = r := by
        rw [getLastD_eq_getElem_of_length p₀ hql]
        rw [List.getElem?_eq_getElem (by omega : 1 < q.length)] at hq1
        exact Option.some.inj hq1
      exact hvr (hqlast.symm.trans hqr)
    have h3 := hchk.2.2 j hj1 (by omega) q hq
    rw [hqlast] at h3
    exact ⟨h3.2.1, h3.2.2⟩
  -- Unpack `γ_in`
  unfold ipath at hγ
  rw [Finset.mem_filter, Walks.mem_pfrom] at hγ
  obtain ⟨⟨hγ_head, hγ_nd, hγ_ch⟩, hγ_bInt⟩ := hγ
  have hγ_ne : γ_in ≠ [] := by intro h; simp [h] at hγ_head
  have hγ0 : γ_in[0]'(List.length_pos_iff.2 hγ_ne) = r := by
    have := List.head?_eq_getElem? (l := γ_in)
    rw [hγ_head, List.getElem?_eq_getElem (List.length_pos_iff.2 hγ_ne)] at this
    exact Option.some.inj this.symm
  have hζ_ne_r : γ_in.getLastD r ≠ r := by
    intro heq
    have hEq := hchk.2.1 (i + j_w) (by omega) 0 (by omega) q_full hq_full [p₀, r] hp₀r_fwd
      (by rw [hq_full_end, heq]; simp)
    have hlen_eq := congrArg List.length hEq
    have hql : q_full.length = i + j_w + 2 := (Finset.mem_filter.1 hq_full).2.1
    simp [hql] at hlen_eq; omega
  have hζ_fwd : γ_in.getLastD r ∈ fwdSet G p₀ r D := by
    unfold fwdSet
    exact Finset.mem_biUnion.2 ⟨i + j_w, Finset.mem_range.2 (by omega),
      Finset.mem_image.2 ⟨q_full, hq_full, hq_full_end⟩⟩
  -- Step 2: backwards induction shows `γ_in[t] ∈ fwdSet G p₀ r D ∧ γ_in[t] ≠ r` for all `1 ≤ t < γ_in.length`
  have hγ_fwd : ∀ t (ht1 : 1 ≤ t) (ht : t < γ_in.length),
      γ_in[t]'ht ∈ fwdSet G p₀ r D ∧ γ_in[t]'ht ≠ r := by
    have hback : ∀ d' : ℕ, ∀ t (ht1 : 1 ≤ t) (ht : t < γ_in.length),
        γ_in.length - 1 - t = d' → γ_in[t]'ht ∈ fwdSet G p₀ r D ∧ γ_in[t]'ht ≠ r := by
      intro d'
      induction d' with
      | zero =>
        intro t ht1 ht hdiff
        have hteq : t = γ_in.length - 1 := by omega
        have hlast : γ_in[t]'ht = γ_in.getLastD r := by
          rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hγ_ne, List.getLast_eq_getElem]
          congr 1
        rw [hlast]; exact ⟨hζ_fwd, hζ_ne_r⟩
      | succ d' ih =>
        intro t ht1 ht hdiff
        have ht1' : t + 1 < γ_in.length := by omega
        obtain ⟨hnxt_fwd, hnxt_ner⟩ := ih (t + 1) (by omega) ht1' (by omega)
        have hne_r : γ_in[t]'ht ≠ r := by
          rw [← hγ0]
          intro heq
          have hinj := (List.nodup_iff_injective_getElem.1 hγ_nd)
            (a₁ := ⟨t, ht⟩) (a₂ := ⟨0, List.length_pos_iff.2 hγ_ne⟩) heq
          simp at hinj; omega
        have hadj_t : G.Adj (γ_in[t]'ht) (γ_in[t + 1]'ht1') :=
          List.isChain_iff_getElem.1 hγ_ch t ht1'
        have hmem_bInt : γ_in[t]'ht ∈ bInt G R θ a₀ x u k := hγ_bInt _ (List.getElem_mem ht)
        have hnot_ret : γ_in[t]'ht ∉ retInt G R θ a₀ x u k := fun hret =>
          (hsep _ hnxt_fwd hnxt_ner).2 _ (Finset.mem_insert_of_mem hret) hadj_t.symm
        unfold bInt at hmem_bInt
        rcases Finset.mem_union.1 hmem_bInt with hret | hfwd
        · exact absurd hret hnot_ret
        · exact ⟨hfwd, hne_r⟩
    intro t ht1 ht
    exact hback (γ_in.length - 1 - t) t ht1 ht rfl
  -- Step 3: forwards induction shows `p₀ :: γ_in.take (t + 1) ∈ fwdPaths G p₀ r t` and `t < D`
  have hγ_path : ∀ t (ht : t < γ_in.length),
      p₀ :: γ_in.take (t + 1) ∈ SCLarge.fwdPaths G p₀ r t ∧ t < D := by
    intro t
    induction t with
    | zero =>
      intro ht
      have htake1 : γ_in.take 1 = [r] := by
        cases γ_in with
        | nil => simp at hγ_ne
        | cons a rest =>
          simp only [List.head?_cons, Option.some.injEq] at hγ_head
          simp [hγ_head]
      rw [htake1]
      exact ⟨hp₀r_fwd, by omega⟩
    | succ t ih =>
      intro ht
      obtain ⟨hPt, htD⟩ := ih (by omega)
      set P_t := p₀ :: γ_in.take (t + 1)
      set y := γ_in[t + 1]'ht
      have hPt_filt := hPt
      unfold SCLarge.fwdPaths at hPt_filt
      rw [Finset.mem_filter, Walks.mem_pfrom] at hPt_filt
      obtain ⟨⟨hPt_head, hPt_nd, hPt_ch⟩, hPt_len, hPt_one⟩ := hPt_filt
      have hPt_ne : P_t ≠ [] := by simp [P_t]
      have htake_succ : p₀ :: γ_in.take (t + 2) = P_t ++ [y] := by
        simp only [P_t, y, List.take_succ_eq_append_getElem ht, List.cons_append]
      obtain ⟨hy_fwd, hy_ner⟩ := hγ_fwd (t + 1) (by omega) ht
      have hy_not_p₀ : y ≠ p₀ := fun heq => (hsep y hy_fwd hy_ner).1 (heq ▸ hp₀_inc)
      have hy_not_Pt : y ∉ P_t := by
        simp only [P_t, List.mem_cons, not_or]
        refine ⟨hy_not_p₀, fun hy_take => ?_⟩
        rw [List.mem_iff_getElem] at hy_take
        obtain ⟨idx, hidx, hget⟩ := hy_take
        rw [List.length_take] at hidx
        rw [List.getElem_take] at hget
        have hinj := (List.nodup_iff_injective_getElem.1 hγ_nd)
          (a₁ := ⟨idx, by omega⟩) (a₂ := ⟨t + 1, ht⟩) hget
        simp at hinj; omega
      have hPt_last : P_t.getLast hPt_ne = γ_in[t]'(by omega) := by
        rw [List.getLast_eq_getElem]
        have hl : P_t.length = t + 2 := hPt_len
        have hidx : P_t.length - 1 = t + 1 := by omega
        simp only [hidx, P_t, List.getElem_cons_succ, List.getElem_take]
      have hadj_Pt : G.Adj (P_t.getLast hPt_ne) y := by
        rw [hPt_last]; exact List.isChain_iff_getElem.1 hγ_ch t ht
      have hP_next : P_t ++ [y] ∈ SCLarge.fwdPaths G p₀ r (t + 1) := by
        unfold SCLarge.fwdPaths
        rw [Finset.mem_filter, Walks.mem_pfrom]
        refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
        · rw [List.head?_append_of_ne_nil _ hPt_ne]; exact hPt_head
        · rw [List.nodup_append]
          exact ⟨hPt_nd, List.nodup_singleton _, fun a ha b hb heq =>
            hy_not_Pt (by rw [List.mem_singleton] at hb; subst hb; rwa [← heq])⟩
        · exact list_isChain_append_singleton hPt_ne hPt_ch hadj_Pt
        · simp [hPt_len]
        · rw [List.getElem?_append_left (by omega)]; exact hPt_one
      -- Unpack `y ∈ fwdSet G p₀ r D` to deduce `t + 1 < D` via `chkFwd` injectivity
      unfold fwdSet at hy_fwd
      rw [Finset.mem_biUnion] at hy_fwd
      obtain ⟨h_y, hh_y, hy_img⟩ := hy_fwd
      rw [Finset.mem_range] at hh_y
      rw [Finset.mem_image] at hy_img
      obtain ⟨q_y, hq_y, hq_y_last⟩ := hy_img
      have hP_next_end : (P_t ++ [y]).getLastD p₀ = q_y.getLastD p₀ := by
        rw [getLastD_append_singleton, hq_y_last]
      have hEq := hchk.2.1 (t + 1) (by omega) h_y (by omega) (P_t ++ [y]) hP_next q_y hq_y hP_next_end
      have hlen_eq := congrArg List.length hEq
      have hq_y_len : q_y.length = h_y + 2 := (Finset.mem_filter.1 hq_y).2.1
      simp only [List.length_append, List.length_singleton, hPt_len, hq_y_len] at hlen_eq
      rw [htake_succ]
      exact ⟨hP_next, by omega⟩
  -- Step 4: apply at `t = γ_in.length - 1` and equate `p₀ :: γ_in = q_full`
  have hγ_pos : 0 < γ_in.length := List.length_pos_iff.2 hγ_ne
  obtain ⟨hγ_full, hγ_D⟩ := hγ_path (γ_in.length - 1) (by omega)
  have htake_all : γ_in.take (γ_in.length - 1 + 1) = γ_in :=
    List.take_of_length_le (by omega)
  rw [htake_all] at hγ_full
  have hγ_full_end : (p₀ :: γ_in).getLastD p₀ = q_full.getLastD p₀ := by
    rw [hq_full_end, List.getLastD_eq_getLast?, List.getLastD_eq_getLast?,
      List.getLast?_eq_some_getLast (List.cons_ne_nil p₀ γ_in),
      List.getLast?_eq_some_getLast hγ_ne, List.getLast_cons hγ_ne]; rfl
  have hEq : p₀ :: γ_in = q_full :=
    hchk.2.1 (γ_in.length - 1) (by omega) (i + j_w) (by omega)
      (p₀ :: γ_in) hγ_full q_full hq_full hγ_full_end
  have hq_full_len : q_full.length = i + j_w + 2 := (Finset.mem_filter.1 hq_full).2.1
  have hlen_eq := congrArg List.length hEq
  simp only [List.length_cons, hq_full_len] at hlen_eq
  refine ⟨by omega, ?_⟩
  -- Deduce `w = u ++ γ_in.tail.take i`
  have hw_rt : w ∈ rtPre G a₀ x (st + i) := ((mem_extSet_iff G hu).1 hw).1
  have hw_take : w.take (st + 1) = u := ((mem_extSet_iff G hu).1 hw).2
  have hu_len : u.length = st + 1 := (rtPre_props G hu).2.2.2.1
  have hw_len : w.length = st + i + 1 := (rtPre_props G hw_rt).2.2.2.1
  have hseg_len : (routeSeg a₀ w st i).length = i + 2 := routeSeg_length hw_len le_rfl
  have hdrop : (p₀ :: γ_in).drop 2 = q_full.drop 2 := congrArg (List.drop 2) hEq
  have hlhs_drop : (p₀ :: γ_in).drop 2 = γ_in.tail := by
    cases γ_in with
    | nil => exact absurd rfl hγ_ne
    | cons a rest => rfl
  have hrhs_drop : q_full.drop 2 = (routeSeg a₀ w st i).drop 2 ++ q_w.drop 2 := by
    simp only [q_full, List.drop_append_of_le_length (by omega : 2 ≤ (routeSeg a₀ w st i).length)]
  have htail_take : γ_in.tail.take i = (routeSeg a₀ w st i).drop 2 := by
    rw [← hlhs_drop, hdrop, hrhs_drop, List.take_left' (by simp [hseg_len])]
  have hseg_drop : (routeSeg a₀ w st i).drop 2 = w.drop (st + 1) := by
    apply List.ext_getElem
    · simp [hseg_len, hw_len]
    · intro j hj1 hj2
      rw [List.getElem_drop, List.getElem_drop,
        routeSeg_getElem (x := x) hw_len le_rfl (by simp [hseg_len] at hj1; omega)]
      simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, false_and, ↓reduceIte]
      rw [vtx_eq_getElem (by simp [hseg_len] at hj1; omega)]
      congr 1; omega
  rw [htail_take, hseg_drop, ← hw_take, List.take_append_drop]

end geom

/-! ## Section 4: Per-term bounds (`dRoot_bound`, `dW_bound`, `fieldBat_T2_*`) and `N.coef_j11_proof` -/

section fieldBounds

private lemma abs_mul_add3_le {a x y z : ℝ} (ha : 0 ≤ a) :
    |a * (x + y + z)| ≤ a * |x| + a * |y| + a * |z| := by
  rw [abs_mul, abs_of_nonneg ha]
  have h1 := abs_add_le (x + y) z
  have h2 := abs_add_le x y
  nlinarith

private lemma dRoot_bound {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {c0 : ℝ} {K R : ℕ} {θ : SCBatches.RPar K (SCBatches.nbMax c0)}
    {lam : V → ℝ} {a₀ x : V} (hadj : G.Adj a₀ x) {k : ℕ} {u : List V}
    (hu : u ∈ SCBatches.rtPre G a₀ x (SCBatches.batAt R θ k).start)
    {Cpre τβ ζ_pre β qβ : ℝ} (hCpre : 0 ≤ Cpre) (hζ_τ : ζ_pre ≤ τβ)
    (hβ0 : 0 < β) (hqβ0 : 0 < qβ) (hqβ1 : qβ < 1) (hβ_dτ : β * (d : ℝ) ^ τβ = qβ)
    {σ : V → Bool}
    (hJ11_r : |SCBatches.dRoot G d lam R θ a₀ x u k σ| ≤
      β⁻¹ * β ^ (SCBatches.batAt R θ k).len *
        ∑ u' ∈ SCBatches.extSet G a₀ x u (SCBatches.batAt R θ k).len,
          |SCBatches.cEnd G d lam R θ a₀ x u u' k σ|)
    (hPre_tail : ∀ i ≤ (SCBatches.batAt R θ k).len,
      ∀ u' ∈ SCBatches.extSet G a₀ x u (SCBatches.batAt R θ k).len,
      |SCBatches.partP G d lam R θ a₀ x u' ((SCBatches.batAt R θ k).start + i)
          ((SCBatches.batAt R θ k).start + (SCBatches.batAt R θ k).len) σ| ≤
        Cpre * (d : ℝ) ^ (ζ_pre * (((SCBatches.batAt R θ k).len - i : ℕ) : ℝ))) :
    |SCBatches.dRoot G d lam R θ a₀ x u k σ| ≤
      β⁻¹ * Cpre * |SCBatches.multB G d lam R θ a₀ x u k σ| := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hd0 : (0 : ℝ) < d := by linarith
  set st := (SCBatches.batAt R θ k).start
  set l := (SCBatches.batAt R θ k).len
  have hsum_cEnd :
      ∑ u' ∈ SCBatches.extSet G a₀ x u l, |SCBatches.cEnd G d lam R θ a₀ x u u' k σ| ≤
        |SCBatches.multB G d lam R θ a₀ x u k σ| * Cpre * (d : ℝ) ^ (τβ * (l : ℝ)) := by
    have hterm : ∀ u' ∈ SCBatches.extSet G a₀ x u l,
        |SCBatches.cEnd G d lam R θ a₀ x u u' k σ| ≤
          ((d : ℝ)⁻¹) ^ l * |SCBatches.multB G d lam R θ a₀ x u k σ| *
            (Cpre * (d : ℝ) ^ (τβ * (l : ℝ))) := by
      intro u' hu'
      unfold SCBatches.cEnd
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
      have ht := hPre_tail 0 (Nat.zero_le l) u' hu'
      simp only [add_zero, Nat.sub_zero] at ht
      have ht' : |SCBatches.partP G d lam R θ a₀ x u' st (st + l) σ| ≤
          Cpre * (d : ℝ) ^ (τβ * (l : ℝ)) :=
        ht.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hd1.le
            (mul_le_mul_of_nonneg_right hζ_τ (Nat.cast_nonneg l))) hCpre)
      exact mul_le_mul_of_nonneg_left ht' (mul_nonneg (by positivity) (abs_nonneg _))
    have hcard : ((SCBatches.extSet G a₀ x u l).card : ℝ) ≤ (d : ℝ) ^ l := by
      exact_mod_cast card_extSet_le G hdeg hadj hu l
    calc ∑ u' ∈ SCBatches.extSet G a₀ x u l, |SCBatches.cEnd G d lam R θ a₀ x u u' k σ|
        ≤ ∑ _u' ∈ SCBatches.extSet G a₀ x u l,
            ((d : ℝ)⁻¹) ^ l * |SCBatches.multB G d lam R θ a₀ x u k σ| *
              (Cpre * (d : ℝ) ^ (τβ * (l : ℝ))) := Finset.sum_le_sum hterm
      _ = ((SCBatches.extSet G a₀ x u l).card : ℝ) *
            (((d : ℝ)⁻¹) ^ l * |SCBatches.multB G d lam R θ a₀ x u k σ| *
              (Cpre * (d : ℝ) ^ (τβ * (l : ℝ)))) := by simp
      _ ≤ (d : ℝ) ^ l *
            (((d : ℝ)⁻¹) ^ l * |SCBatches.multB G d lam R θ a₀ x u k σ| *
              (Cpre * (d : ℝ) ^ (τβ * (l : ℝ)))) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ((d : ℝ) ^ l * ((d : ℝ)⁻¹) ^ l) *
            (|SCBatches.multB G d lam R θ a₀ x u k σ| * Cpre * (d : ℝ) ^ (τβ * (l : ℝ))) := by
          ring
      _ = |SCBatches.multB G d lam R θ a₀ x u k σ| * Cpre * (d : ℝ) ^ (τβ * (l : ℝ)) := by
          rw [← mul_pow, mul_inv_cancel₀ hd0.ne', one_pow, one_mul]
  have hqpow : β ^ l * (d : ℝ) ^ (τβ * (l : ℝ)) ≤ 1 := by
    have h1 : β ^ l * (d : ℝ) ^ (τβ * (l : ℝ)) = qβ ^ l := by
      rw [Real.rpow_mul hd0.le, Real.rpow_natCast, ← mul_pow, hβ_dτ]
    rw [h1]; exact pow_le_one₀ hqβ0.le hqβ1.le
  calc |SCBatches.dRoot G d lam R θ a₀ x u k σ|
      ≤ β⁻¹ * β ^ l * ∑ u' ∈ SCBatches.extSet G a₀ x u l,
          |SCBatches.cEnd G d lam R θ a₀ x u u' k σ| := hJ11_r
    _ ≤ β⁻¹ * β ^ l *
          (|SCBatches.multB G d lam R θ a₀ x u k σ| * Cpre * (d : ℝ) ^ (τβ * (l : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_cEnd (by positivity)
    _ = β⁻¹ * Cpre * |SCBatches.multB G d lam R θ a₀ x u k σ| *
          (β ^ l * (d : ℝ) ^ (τβ * (l : ℝ))) := by ring
    _ ≤ β⁻¹ * Cpre * |SCBatches.multB G d lam R θ a₀ x u k σ| * 1 :=
        mul_le_mul_of_nonneg_left hqpow (by positivity)
    _ = β⁻¹ * Cpre * |SCBatches.multB G d lam R θ a₀ x u k σ| := mul_one _

private lemma dW_bound {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR1 : 1 ≤ R)
    {θ : SCBatches.RPar K (SCBatches.nbMax c0)} (hθ : θ ∈ SCBatches.parSet c0 K R)
    {lam : V → ℝ} {a₀ x : V} (hadj : G.Adj a₀ x) {k : ℕ} (hk : k < SCBatches.nBat R θ)
    {u : List V} (hu : u ∈ SCBatches.rtPre G a₀ x (SCBatches.batAt R θ k).start)
    {Cpre τβ ζ_pre β qβ : ℝ} (hCpre : 0 ≤ Cpre) (hζ_τ : ζ_pre ≤ τβ)
    (hβ0 : 0 < β) (hβ_dτ : β * (d : ℝ) ^ τβ = qβ)
    {σ : V → Bool} {i : ℕ} (hi : i ∈ Icc 1 (SCBatches.batAt R θ k).len)
    {w : List V} (hw : w ∈ SCBatches.extSet G a₀ x u i)
    (hJ11_w : |SCBatches.dW G d lam R θ a₀ x u w k σ| ≤
      β⁻¹ * β ^ ((SCBatches.batAt R θ k).len - i) *
        ∑ u' ∈ (SCBatches.extSet G a₀ x u (SCBatches.batAt R θ k).len).filter (fun u' => w <+: u'),
          |SCBatches.cEnd G d lam R θ a₀ x u u' k σ|)
    (hPre_tail : ∀ i' ≤ (SCBatches.batAt R θ k).len,
      ∀ u' ∈ SCBatches.extSet G a₀ x u (SCBatches.batAt R θ k).len,
      |SCBatches.partP G d lam R θ a₀ x u' ((SCBatches.batAt R θ k).start + i')
          ((SCBatches.batAt R θ k).start + (SCBatches.batAt R θ k).len) σ| ≤
        Cpre * (d : ℝ) ^ (ζ_pre * (((SCBatches.batAt R θ k).len - i' : ℕ) : ℝ))) :
    |SCBatches.dW G d lam R θ a₀ x u w k σ| ≤
      β⁻¹ * Cpre * qβ ^ ((SCBatches.batAt R θ k).len - i) * ((d : ℝ)⁻¹) ^ i *
        |SCBatches.multB G d lam R θ a₀ x u k σ *
          SCBatches.partP G d lam R θ a₀ x w (SCBatches.batAt R θ k).start
            ((SCBatches.batAt R θ k).start + i) σ| := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hd0 : (0 : ℝ) < d := by linarith
  have hinv_rpow : ∀ n : ℕ, ((d : ℝ)⁻¹) ^ n = (d : ℝ) ^ (-(n : ℝ)) := fun n => by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hd0.le]
  set st := (SCBatches.batAt R θ k).start
  set l := (SCBatches.batAt R θ k).len
  have hil : i ≤ l := (Finset.mem_Icc.1 hi).2
  have hw_rt : w ∈ SCBatches.rtPre G a₀ x (st + i) := ((mem_extSet_iff G hu).1 hw).1
  have hw_len : w.length = st + i + 1 := (rtPre_props G hw_rt).2.2.2.1
  set S := (SCBatches.extSet G a₀ x u l).filter (fun u' => w <+: u')
  have hterm : ∀ u' ∈ S,
      |SCBatches.cEnd G d lam R θ a₀ x u u' k σ| ≤
        ((d : ℝ)⁻¹) ^ l *
          |SCBatches.multB G d lam R θ a₀ x u k σ *
            SCBatches.partP G d lam R θ a₀ x w st (st + i) σ| *
          (Cpre * (d : ℝ) ^ (τβ * ((l - i : ℕ) : ℝ))) := by
    intro u' hu'
    rw [Finset.mem_filter] at hu'
    obtain ⟨hu'_ext, hpre_wu'⟩ := hu'
    have hu'_rt : u' ∈ SCBatches.rtPre G a₀ x (st + l) := ((mem_extSet_iff G hu).1 hu'_ext).1
    have hu'_len : u'.length = st + l + 1 := (rtPre_props G hu'_rt).2.2.2.1
    have htake_wu' : u'.take (st + i + 1) = w.take (st + i + 1) := by
      obtain ⟨s', rfl⟩ := hpre_wu'
      rw [List.take_left' hw_len, List.take_of_length_le (by omega)]
    have hpart_eq : SCBatches.partP G d lam R θ a₀ x u' st (st + i) σ =
        SCBatches.partP G d lam R θ a₀ x w st (st + i) σ :=
      partP_in_bat_eq_of_take_eq G hc0 hR1 hθ hk hil htake_wu'
        (show st + i < u'.length by omega) (show st + i < w.length by omega) σ
    have hsplit := partP_split (d := d) G lam R θ a₀ x u' (show st ≤ st + i by omega)
      (show st + i ≤ st + l by omega) σ
    have hcEnd_eq : SCBatches.cEnd G d lam R θ a₀ x u u' k σ =
        -(((d : ℝ)⁻¹) ^ l) *
          (SCBatches.multB G d lam R θ a₀ x u k σ *
            SCBatches.partP G d lam R θ a₀ x w st (st + i) σ) *
          SCBatches.partP G d lam R θ a₀ x u' (st + i) (st + l) σ := by
      unfold SCBatches.cEnd
      rw [hsplit, hpart_eq]; ring
    rw [hcEnd_eq, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    have ht := hPre_tail i hil u' hu'_ext
    have ht' : |SCBatches.partP G d lam R θ a₀ x u' (st + i) (st + l) σ| ≤
        Cpre * (d : ℝ) ^ (τβ * ((l - i : ℕ) : ℝ)) :=
      ht.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hd1.le
          (mul_le_mul_of_nonneg_right hζ_τ (Nat.cast_nonneg _))) hCpre)
    exact mul_le_mul_of_nonneg_left ht' (mul_nonneg (by positivity) (abs_nonneg _))
  have hcard : (S.card : ℝ) ≤ (d : ℝ) ^ (l - i) := by
    exact_mod_cast card_extSet_filter_le G hdeg hadj hil hu hw
  have hpow_d : (d : ℝ) ^ (l - i) * ((d : ℝ)⁻¹) ^ l = ((d : ℝ)⁻¹) ^ i := by
    rw [hinv_rpow l, hinv_rpow i, ← Real.rpow_natCast (d : ℝ) (l - i), ← Real.rpow_add hd0]
    congr 1; rw [Nat.cast_sub hil]; ring
  have hqpow : β ^ (l - i) * (d : ℝ) ^ (τβ * ((l - i : ℕ) : ℝ)) = qβ ^ (l - i) := by
    rw [Real.rpow_mul hd0.le, Real.rpow_natCast, ← mul_pow, hβ_dτ]
  calc |SCBatches.dW G d lam R θ a₀ x u w k σ|
      ≤ β⁻¹ * β ^ (l - i) * ∑ u' ∈ S, |SCBatches.cEnd G d lam R θ a₀ x u u' k σ| := hJ11_w
    _ ≤ β⁻¹ * β ^ (l - i) * ∑ _u' ∈ S,
          ((d : ℝ)⁻¹) ^ l *
            |SCBatches.multB G d lam R θ a₀ x u k σ *
              SCBatches.partP G d lam R θ a₀ x w st (st + i) σ| *
            (Cpre * (d : ℝ) ^ (τβ * ((l - i : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
    _ = β⁻¹ * β ^ (l - i) * ((S.card : ℝ) *
          (((d : ℝ)⁻¹) ^ l *
            |SCBatches.multB G d lam R θ a₀ x u k σ *
              SCBatches.partP G d lam R θ a₀ x w st (st + i) σ| *
            (Cpre * (d : ℝ) ^ (τβ * ((l - i : ℕ) : ℝ))))) := by simp
    _ ≤ β⁻¹ * β ^ (l - i) * ((d : ℝ) ^ (l - i) *
          (((d : ℝ)⁻¹) ^ l *
            |SCBatches.multB G d lam R θ a₀ x u k σ *
              SCBatches.partP G d lam R θ a₀ x w st (st + i) σ| *
            (Cpre * (d : ℝ) ^ (τβ * ((l - i : ℕ) : ℝ))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (by positivity))
          (by positivity)
    _ = β⁻¹ * Cpre * (β ^ (l - i) * (d : ℝ) ^ (τβ * ((l - i : ℕ) : ℝ))) *
          ((d : ℝ) ^ (l - i) * ((d : ℝ)⁻¹) ^ l) *
          |SCBatches.multB G d lam R θ a₀ x u k σ *
            SCBatches.partP G d lam R θ a₀ x w st (st + i) σ| := by ring
    _ = β⁻¹ * Cpre * qβ ^ (l - i) * ((d : ℝ)⁻¹) ^ i *
          |SCBatches.multB G d lam R θ a₀ x u k σ *
            SCBatches.partP G d lam R θ a₀ x w st (st + i) σ| := by rw [hqpow, hpow_d]

private lemma fieldBat_T2_rough {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (sl : Walks.SlotLabel G d) (P : SCBatches.HBProv d)
    {c0 : ℝ} {K R : ℕ} {θ : SCBatches.RPar K (SCBatches.nbMax c0)}
    {lam : V → ℝ} {a₀ x : V} {k i_max m : ℕ} {u w_max : List V} {σ : V → Bool} {ζv : V}
    {Cpre Cd4 β qβ ζ ζ_pre : ℝ}
    (hCpre : 0 ≤ Cpre) (hCd4 : 0 ≤ Cd4) (hβ0 : 0 < β) (hqβ0 : 0 < qβ) (hqβ1 : qβ < 1)
    (hζ_le : ζ_pre ≤ ζ)
    (hdW_bd : ∀ i ∈ Icc 1 (SCBatches.batAt R θ k).len, ∀ w ∈ SCBatches.extSet G a₀ x u i,
      |SCBatches.dW G d lam R θ a₀ x u w k σ| ≤
        β⁻¹ * Cpre * qβ ^ ((SCBatches.batAt R θ k).len - i) * ((d : ℝ)⁻¹) ^ i *
          |SCBatches.multB G d lam R θ a₀ x u k σ *
            SCBatches.partP G d lam R θ a₀ x w (SCBatches.batAt R θ k).start
              ((SCBatches.batAt R θ k).start + i) σ|)
    (hanc : ∀ i ∈ Icc 1 (SCBatches.batAt R θ k).len, ∀ w ∈ SCBatches.extSet G a₀ x u i,
      ζv ∈ SCBatches.fwdSet G (SCBatches.vtx x w ((SCBatches.batAt R θ k).start + i - 1))
        (SCBatches.vtx x w ((SCBatches.batAt R θ k).start + i)) ((SCBatches.batAt R θ k).dep - i) →
      i ≤ i_max ∧ i ≤ m ∧ w = w_max.take ((SCBatches.batAt R θ k).start + i + 1))
    (hPre_mult : ∀ i ≤ i_max,
      |SCBatches.multB G d lam R θ a₀ x u k σ *
          SCBatches.partP G d lam R θ a₀ x (w_max.take ((SCBatches.batAt R θ k).start + i + 1))
            (SCBatches.batAt R θ k).start ((SCBatches.batAt R θ k).start + i) σ| ≤
        Cpre * (d : ℝ) ^ (ζ_pre * (((SCBatches.batAt R θ k).start + i : ℕ) : ℝ)))
    (hD4_desc : ∀ i ∈ Icc 1 (SCBatches.batAt R θ k).len, ∀ w ∈ SCBatches.extSet G a₀ x u i,
      ζv ∈ SCBatches.fwdSet G (SCBatches.vtx x w ((SCBatches.batAt R θ k).start + i - 1))
        (SCBatches.vtx x w ((SCBatches.batAt R θ k).start + i)) ((SCBatches.batAt R θ k).dep - i) →
      |SCBatches.hbField G d sl P lam
          (SCBatches.fwdSet G (SCBatches.vtx x w ((SCBatches.batAt R θ k).start + i - 1))
            (SCBatches.vtx x w ((SCBatches.batAt R θ k).start + i))
            ((SCBatches.batAt R θ k).dep - i))
          (SCBatches.vtx x w ((SCBatches.batAt R θ k).start + i)) 1 (fun _ => 0) σ ζv| ≤
        Cd4 * (d : ℝ) ^ (-(1 - ζ) * ((m - i : ℕ) : ℝ))) :
    ((d : ℝ)⁻¹) ^ (SCBatches.batAt R θ k).start *
      |∑ i ∈ Icc 1 (SCBatches.batAt R θ k).len, ∑ w ∈ SCBatches.extSet G a₀ x u i,
        SCBatches.dW G d lam R θ a₀ x u w k σ *
          (-(1 - SCCutsPre.occB (SCBatches.vtx x w ((SCBatches.batAt R θ k).start + i - 1)) σ)) *
          SCBatches.hbField G d sl P lam
            (SCBatches.fwdSet G (SCBatches.vtx x w ((SCBatches.batAt R θ k).start + i - 1))
              (SCBatches.vtx x w ((SCBatches.batAt R θ k).start + i))
              ((SCBatches.batAt R θ k).dep - i))
            (SCBatches.vtx x w ((SCBatches.batAt R θ k).start + i)) 1 (fun _ => 0) σ ζv| ≤
      β⁻¹ * Cpre * (1 - qβ)⁻¹ * Cpre * Cd4 *
        (d : ℝ) ^ (-(1 - ζ) * (((SCBatches.batAt R θ k).start + m : ℕ) : ℝ)) := by
  classical
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hd0 : (0 : ℝ) < d := by linarith
  have hinv_rpow : ∀ n : ℕ, ((d : ℝ)⁻¹) ^ n = (d : ℝ) ^ (-(n : ℝ)) := fun n => by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hd0.le]
  set st := (SCBatches.batAt R θ k).start
  set l := (SCBatches.batAt R θ k).len
  set D := (SCBatches.batAt R θ k).dep
  set n0 := st + m
  set I_w_fn : ℕ → List V → Finset V := fun i w =>
    SCBatches.fwdSet G (SCBatches.vtx x w (st + i - 1)) (SCBatches.vtx x w (st + i)) (D - i)
  have hper_i : ∀ i ∈ Icc 1 l,
      ((d : ℝ)⁻¹) ^ st *
        |∑ w ∈ SCBatches.extSet G a₀ x u i,
          SCBatches.dW G d lam R θ a₀ x u w k σ *
            (-(1 - SCCutsPre.occB (SCBatches.vtx x w (st + i - 1)) σ)) *
            SCBatches.hbField G d sl P lam (I_w_fn i w) (SCBatches.vtx x w (st + i)) 1
              (fun _ => 0) σ ζv| ≤
        qβ ^ (l - i) * (β⁻¹ * Cpre * Cpre * Cd4 * (d : ℝ) ^ (-(1 - ζ) * (n0 : ℝ))) := by
    intro i hi
    set Fi := (SCBatches.extSet G a₀ x u i).filter (fun w => ζv ∈ I_w_fn i w)
    have hsum_eq :
        (∑ w ∈ SCBatches.extSet G a₀ x u i,
          SCBatches.dW G d lam R θ a₀ x u w k σ *
            (-(1 - SCCutsPre.occB (SCBatches.vtx x w (st + i - 1)) σ)) *
            SCBatches.hbField G d sl P lam (I_w_fn i w) (SCBatches.vtx x w (st + i)) 1
              (fun _ => 0) σ ζv) =
        ∑ w ∈ Fi,
          SCBatches.dW G d lam R θ a₀ x u w k σ *
            (-(1 - SCCutsPre.occB (SCBatches.vtx x w (st + i - 1)) σ)) *
            SCBatches.hbField G d sl P lam (I_w_fn i w) (SCBatches.vtx x w (st + i)) 1
              (fun _ => 0) σ ζv := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun w _ => ?_
      split_ifs with hmem
      · rfl
      · rw [hbField_eq_zero_of_not_mem G sl P lam _ _ _ _ _ hmem, mul_zero]
    rw [hsum_eq]
    rcases Fi.eq_empty_or_nonempty with hFi_emp | ⟨w, hwFi⟩
    · rw [hFi_emp, Finset.sum_empty, abs_zero, mul_zero]
      exact mul_nonneg (pow_nonneg hqβ0.le _)
        (mul_nonneg (by positivity) (Real.rpow_nonneg hd0.le _))
    · have hFi_eq : Fi = {w} := by
        ext w'
        rw [Finset.mem_singleton]
        constructor
        · intro hw'
          have h1 := (hanc i hi w (Finset.mem_filter.1 hwFi).1 (Finset.mem_filter.1 hwFi).2).2.2
          have h2 := (hanc i hi w' (Finset.mem_filter.1 hw').1 (Finset.mem_filter.1 hw').2).2.2
          exact h2.trans h1.symm
        · rintro rfl; exact hwFi
      rw [hFi_eq, Finset.sum_singleton]
      have hw_ext := (Finset.mem_filter.1 hwFi).1
      have hζw := (Finset.mem_filter.1 hwFi).2
      obtain ⟨hi_le_max, hi_le_m, hw_eq⟩ := hanc i hi w hw_ext hζw
      have hocc_bd : |-(1 - SCCutsPre.occB (SCBatches.vtx x w (st + i - 1)) σ)| ≤ 1 := by
        unfold SCCutsPre.occB; split_ifs <;> norm_num
      have hdW_i := hdW_bd i hi w hw_ext
      have hpre_i := hPre_mult i hi_le_max
      rw [← hw_eq] at hpre_i
      have hpre_i' : |SCBatches.multB G d lam R θ a₀ x u k σ *
          SCBatches.partP G d lam R θ a₀ x w st (st + i) σ| ≤
          Cpre * (d : ℝ) ^ (ζ * ((st + i : ℕ) : ℝ)) :=
        hpre_i.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hd1.le
            (mul_le_mul_of_nonneg_right hζ_le (Nat.cast_nonneg _))) hCpre)
      have hhb_i := hD4_desc i hi w hw_ext hζw
      have hexp_eq : ((d : ℝ)⁻¹) ^ st * ((d : ℝ)⁻¹) ^ i *
          (d : ℝ) ^ (ζ * ((st + i : ℕ) : ℝ)) *
          (d : ℝ) ^ (-(1 - ζ) * ((m - i : ℕ) : ℝ)) =
          (d : ℝ) ^ (-(1 - ζ) * (n0 : ℝ)) := by
        rw [hinv_rpow st, hinv_rpow i, ← Real.rpow_add hd0, ← Real.rpow_add hd0,
          ← Real.rpow_add hd0]
        congr 1
        have hcast : ((m - i : ℕ) : ℝ) = (m : ℝ) - (i : ℝ) := Nat.cast_sub hi_le_m
        have hcast2 : ((st + i : ℕ) : ℝ) = (st : ℝ) + (i : ℝ) := by push_cast; ring
        have hcast3 : (n0 : ℝ) = (st : ℝ) + (m : ℝ) := by simp only [n0]; push_cast; ring
        rw [hcast, hcast2, hcast3]; ring
      rw [abs_mul, abs_mul]
      calc ((d : ℝ)⁻¹) ^ st *
            (|SCBatches.dW G d lam R θ a₀ x u w k σ| *
              |-(1 - SCCutsPre.occB (SCBatches.vtx x w (st + i - 1)) σ)| *
              |SCBatches.hbField G d sl P lam (I_w_fn i w) (SCBatches.vtx x w (st + i)) 1
                (fun _ => 0) σ ζv|)
          ≤ ((d : ℝ)⁻¹) ^ st *
            ((β⁻¹ * Cpre * qβ ^ (l - i) * ((d : ℝ)⁻¹) ^ i *
                (Cpre * (d : ℝ) ^ (ζ * ((st + i : ℕ) : ℝ)))) * 1 *
              (Cd4 * (d : ℝ) ^ (-(1 - ζ) * ((m - i : ℕ) : ℝ)))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine mul_le_mul ?_ hhb_i (abs_nonneg _) (by positivity)
            refine mul_le_mul ?_ hocc_bd (abs_nonneg _) (by positivity)
            exact hdW_i.trans (mul_le_mul_of_nonneg_left hpre_i' (by positivity))
        _ = qβ ^ (l - i) * (β⁻¹ * Cpre * Cpre * Cd4 *
              (((d : ℝ)⁻¹) ^ st * ((d : ℝ)⁻¹) ^ i *
                (d : ℝ) ^ (ζ * ((st + i : ℕ) : ℝ)) *
                (d : ℝ) ^ (-(1 - ζ) * ((m - i : ℕ) : ℝ)))) := by ring
        _ = qβ ^ (l - i) * (β⁻¹ * Cpre * Cpre * Cd4 * (d : ℝ) ^ (-(1 - ζ) * (n0 : ℝ))) := by
            rw [hexp_eq]
  calc ((d : ℝ)⁻¹) ^ st *
        |∑ i ∈ Icc 1 l, ∑ w ∈ SCBatches.extSet G a₀ x u i,
          SCBatches.dW G d lam R θ a₀ x u w k σ *
            (-(1 - SCCutsPre.occB (SCBatches.vtx x w (st + i - 1)) σ)) *
            SCBatches.hbField G d sl P lam (I_w_fn i w) (SCBatches.vtx x w (st + i)) 1
              (fun _ => 0) σ ζv|
      ≤ ((d : ℝ)⁻¹) ^ st * ∑ i ∈ Icc 1 l,
          |∑ w ∈ SCBatches.extSet G a₀ x u i,
            SCBatches.dW G d lam R θ a₀ x u w k σ *
              (-(1 - SCCutsPre.occB (SCBatches.vtx x w (st + i - 1)) σ)) *
              SCBatches.hbField G d sl P lam (I_w_fn i w) (SCBatches.vtx x w (st + i)) 1
                (fun _ => 0) σ ζv| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ = ∑ i ∈ Icc 1 l, ((d : ℝ)⁻¹) ^ st *
          |∑ w ∈ SCBatches.extSet G a₀ x u i,
            SCBatches.dW G d lam R θ a₀ x u w k σ *
              (-(1 - SCCutsPre.occB (SCBatches.vtx x w (st + i - 1)) σ)) *
              SCBatches.hbField G d sl P lam (I_w_fn i w) (SCBatches.vtx x w (st + i)) 1
                (fun _ => 0) σ ζv| := by rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ Icc 1 l,
          qβ ^ (l - i) * (β⁻¹ * Cpre * Cpre * Cd4 * (d : ℝ) ^ (-(1 - ζ) * (n0 : ℝ))) :=
        Finset.sum_le_sum hper_i
    _ = (∑ i ∈ Icc 1 l, qβ ^ (l - i)) *
          (β⁻¹ * Cpre * Cpre * Cd4 * (d : ℝ) ^ (-(1 - ζ) * (n0 : ℝ))) := by
        rw [← Finset.sum_mul]
    _ ≤ (1 - qβ)⁻¹ * (β⁻¹ * Cpre * Cpre * Cd4 * (d : ℝ) ^ (-(1 - ζ) * (n0 : ℝ))) :=
        mul_le_mul_of_nonneg_right (geom_Icc_le hqβ0.le hqβ1 l)
          (mul_nonneg (by positivity) (Real.rpow_nonneg hd0.le _))
    _ = β⁻¹ * Cpre * (1 - qβ)⁻¹ * Cpre * Cd4 * (d : ℝ) ^ (-(1 - ζ) * (n0 : ℝ)) := by ring

private lemma fieldBat_T2_tested {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (sl : Walks.SlotLabel G d) (P : SCBatches.HBProv d)
    {c0 : ℝ} {K R : ℕ} {θ : SCBatches.RPar K (SCBatches.nbMax c0)}
    {lam : V → ℝ} {a₀ x : V} {k i_max m j : ℕ} {u w_max : List V} {σ : V → Bool} {ζv : V}
    {Cpre Cd4 Cbf β qβ ε : ℝ} {tl_pre tl_d4 : List (Tst V d)}
    (hCpre : 0 ≤ Cpre) (hCd4 : 0 ≤ Cd4) (hβ0 : 0 < β) (hqβ0 : 0 < qβ) (hqβ1 : qβ < 1)
    (hε : 0 < ε) (hCbf : 0 ≤ Cbf)
    (hbf_prod : bfac (ε / 3) (SCProb.hcMu G lam) tl_pre σ *
        bfac (ε / 3) (SCProb.hcMu G lam) tl_d4 σ ≤
      Cbf * bfac ε (SCProb.hcMu G lam) (tl_pre ++ tl_d4) σ)
    (hdW_bd : ∀ i ∈ Icc 1 (SCBatches.batAt R θ k).len, ∀ w ∈ SCBatches.extSet G a₀ x u i,
      |SCBatches.dW G d lam R θ a₀ x u w k σ| ≤
        β⁻¹ * Cpre * qβ ^ ((SCBatches.batAt R θ k).len - i) * ((d : ℝ)⁻¹) ^ i *
          |SCBatches.multB G d lam R θ a₀ x u k σ *
            SCBatches.partP G d lam R θ a₀ x w (SCBatches.batAt R θ k).start
              ((SCBatches.batAt R θ k).start + i) σ|)
    (hanc : ∀ i ∈ Icc 1 (SCBatches.batAt R θ k).len, ∀ w ∈ SCBatches.extSet G a₀ x u i,
      ζv ∈ SCBatches.fwdSet G (SCBatches.vtx x w ((SCBatches.batAt R θ k).start + i - 1))
        (SCBatches.vtx x w ((SCBatches.batAt R θ k).start + i)) ((SCBatches.batAt R θ k).dep - i) →
      i ≤ i_max ∧ i ≤ m ∧ w = w_max.take ((SCBatches.batAt R θ k).start + i + 1))
    (hPre_mult : ∀ i ≤ i_max,
      |SCBatches.multB G d lam R θ a₀ x u k σ *
          SCBatches.partP G d lam R θ a₀ x (w_max.take ((SCBatches.batAt R θ k).start + i + 1))
            (SCBatches.batAt R θ k).start ((SCBatches.batAt R θ k).start + i) σ| ≤
        Cpre * bfac (ε / 3) (SCProb.hcMu G lam) tl_pre σ)
    (hD4_desc : ∀ i ∈ Icc 1 (SCBatches.batAt R θ k).len, ∀ w ∈ SCBatches.extSet G a₀ x u i,
      ζv ∈ SCBatches.fwdSet G (SCBatches.vtx x w ((SCBatches.batAt R θ k).start + i - 1))
        (SCBatches.vtx x w ((SCBatches.batAt R θ k).start + i)) ((SCBatches.batAt R θ k).dep - i) →
      |SCBatches.hbField G d sl P lam
          (SCBatches.fwdSet G (SCBatches.vtx x w ((SCBatches.batAt R θ k).start + i - 1))
            (SCBatches.vtx x w ((SCBatches.batAt R θ k).start + i))
            ((SCBatches.batAt R θ k).dep - i))
          (SCBatches.vtx x w ((SCBatches.batAt R θ k).start + i)) 1 (fun _ => 0) σ ζv| ≤
        Cd4 * (d : ℝ) ^ (-((m - i : ℕ) : ℝ)) * bfac (ε / 3) (SCProb.hcMu G lam) tl_d4 σ) :
    ((d : ℝ)⁻¹) ^ (SCBatches.batAt R θ k).start *
      |∑ i ∈ Icc 1 (SCBatches.batAt R θ k).len, ∑ w ∈ SCBatches.extSet G a₀ x u i,
        SCBatches.dW G d lam R θ a₀ x u w k σ *
          (-(1 - SCCutsPre.occB (SCBatches.vtx x w ((SCBatches.batAt R θ k).start + i - 1)) σ)) *
          SCBatches.hbField G d sl P lam
            (SCBatches.fwdSet G (SCBatches.vtx x w ((SCBatches.batAt R θ k).start + i - 1))
              (SCBatches.vtx x w ((SCBatches.batAt R θ k).start + i))
              ((SCBatches.batAt R θ k).dep - i))
            (SCBatches.vtx x w ((SCBatches.batAt R θ k).start + i)) 1 (fun _ => 0) σ ζv| ≤
      β⁻¹ * Cpre * (1 - qβ)⁻¹ * Cpre * Cd4 * Cbf *
        (d : ℝ) ^ (-(((SCBatches.batAt R θ k).start + m : ℕ) : ℝ) + ε * (j : ℝ)) *
        bfac ε (SCProb.hcMu G lam) (tl_pre ++ tl_d4) σ := by
  classical
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hd0 : (0 : ℝ) < d := by linarith
  have hinv_rpow : ∀ n : ℕ, ((d : ℝ)⁻¹) ^ n = (d : ℝ) ^ (-(n : ℝ)) := fun n => by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hd0.le]
  set μ := SCProb.hcMu G lam
  set st := (SCBatches.batAt R θ k).start
  set l := (SCBatches.batAt R θ k).len
  set D := (SCBatches.batAt R θ k).dep
  set n0 := st + m
  set I_w_fn : ℕ → List V → Finset V := fun i w =>
    SCBatches.fwdSet G (SCBatches.vtx x w (st + i - 1)) (SCBatches.vtx x w (st + i)) (D - i)
  have hbf_pre_nn : 0 ≤ bfac (ε / 3) μ tl_pre σ := le_trans zero_le_one (bfac_ge_one _ _ _ _)
  have hbf_d4_nn : 0 ≤ bfac (ε / 3) μ tl_d4 σ := le_trans zero_le_one (bfac_ge_one _ _ _ _)
  have hbf_all_nn : 0 ≤ bfac ε μ (tl_pre ++ tl_d4) σ := le_trans zero_le_one (bfac_ge_one _ _ _ _)
  have hper_i : ∀ i ∈ Icc 1 l,
      ((d : ℝ)⁻¹) ^ st *
        |∑ w ∈ SCBatches.extSet G a₀ x u i,
          SCBatches.dW G d lam R θ a₀ x u w k σ *
            (-(1 - SCCutsPre.occB (SCBatches.vtx x w (st + i - 1)) σ)) *
            SCBatches.hbField G d sl P lam (I_w_fn i w) (SCBatches.vtx x w (st + i)) 1
              (fun _ => 0) σ ζv| ≤
        qβ ^ (l - i) * (β⁻¹ * Cpre * Cpre * Cd4 * Cbf *
          (d : ℝ) ^ (-(n0 : ℝ) + ε * (j : ℝ)) * bfac ε μ (tl_pre ++ tl_d4) σ) := by
    intro i hi
    set Fi := (SCBatches.extSet G a₀ x u i).filter (fun w => ζv ∈ I_w_fn i w)
    have hsum_eq :
        (∑ w ∈ SCBatches.extSet G a₀ x u i,
          SCBatches.dW G d lam R θ a₀ x u w k σ *
            (-(1 - SCCutsPre.occB (SCBatches.vtx x w (st + i - 1)) σ)) *
            SCBatches.hbField G d sl P lam (I_w_fn i w) (SCBatches.vtx x w (st + i)) 1
              (fun _ => 0) σ ζv) =
        ∑ w ∈ Fi,
          SCBatches.dW G d lam R θ a₀ x u w k σ *
            (-(1 - SCCutsPre.occB (SCBatches.vtx x w (st + i - 1)) σ)) *
            SCBatches.hbField G d sl P lam (I_w_fn i w) (SCBatches.vtx x w (st + i)) 1
              (fun _ => 0) σ ζv := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun w _ => ?_
      split_ifs with hmem
      · rfl
      · rw [hbField_eq_zero_of_not_mem G sl P lam _ _ _ _ _ hmem, mul_zero]
    rw [hsum_eq]
    rcases Fi.eq_empty_or_nonempty with hFi_emp | ⟨w, hwFi⟩
    · rw [hFi_emp, Finset.sum_empty, abs_zero, mul_zero]
      exact mul_nonneg (pow_nonneg hqβ0.le _)
        (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hd0.le _)) hbf_all_nn)
    · have hFi_eq : Fi = {w} := by
        ext w'
        rw [Finset.mem_singleton]
        constructor
        · intro hw'
          have h1 := (hanc i hi w (Finset.mem_filter.1 hwFi).1 (Finset.mem_filter.1 hwFi).2).2.2
          have h2 := (hanc i hi w' (Finset.mem_filter.1 hw').1 (Finset.mem_filter.1 hw').2).2.2
          exact h2.trans h1.symm
        · rintro rfl; exact hwFi
      rw [hFi_eq, Finset.sum_singleton]
      have hw_ext := (Finset.mem_filter.1 hwFi).1
      have hζw := (Finset.mem_filter.1 hwFi).2
      obtain ⟨hi_le_max, hi_le_m, hw_eq⟩ := hanc i hi w hw_ext hζw
      have hocc_bd : |-(1 - SCCutsPre.occB (SCBatches.vtx x w (st + i - 1)) σ)| ≤ 1 := by
        unfold SCCutsPre.occB; split_ifs <;> norm_num
      have hdW_i := hdW_bd i hi w hw_ext
      have hpre_i := hPre_mult i hi_le_max
      rw [← hw_eq] at hpre_i
      have hhb_i := hD4_desc i hi w hw_ext hζw
      have hexp_le : ((d : ℝ)⁻¹) ^ st * ((d : ℝ)⁻¹) ^ i *
          (d : ℝ) ^ (-((m - i : ℕ) : ℝ)) ≤ (d : ℝ) ^ (-(n0 : ℝ) + ε * (j : ℝ)) := by
        rw [hinv_rpow st, hinv_rpow i, ← Real.rpow_add hd0, ← Real.rpow_add hd0]
        refine Real.rpow_le_rpow_of_exponent_le hd1.le ?_
        have hcast : ((m - i : ℕ) : ℝ) = (m : ℝ) - (i : ℝ) := Nat.cast_sub hi_le_m
        have hcast3 : (n0 : ℝ) = (st : ℝ) + (m : ℝ) := by simp only [n0]; push_cast; ring
        have hj0 : (0 : ℝ) ≤ ε * (j : ℝ) := mul_nonneg hε.le (Nat.cast_nonneg j)
        rw [hcast, hcast3]; linarith
      rw [abs_mul, abs_mul]
      calc ((d : ℝ)⁻¹) ^ st *
            (|SCBatches.dW G d lam R θ a₀ x u w k σ| *
              |-(1 - SCCutsPre.occB (SCBatches.vtx x w (st + i - 1)) σ)| *
              |SCBatches.hbField G d sl P lam (I_w_fn i w) (SCBatches.vtx x w (st + i)) 1
                (fun _ => 0) σ ζv|)
          ≤ ((d : ℝ)⁻¹) ^ st *
            ((β⁻¹ * Cpre * qβ ^ (l - i) * ((d : ℝ)⁻¹) ^ i *
                (Cpre * bfac (ε / 3) μ tl_pre σ)) * 1 *
              (Cd4 * (d : ℝ) ^ (-((m - i : ℕ) : ℝ)) * bfac (ε / 3) μ tl_d4 σ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine mul_le_mul ?_ hhb_i (abs_nonneg _) (by positivity)
            refine mul_le_mul ?_ hocc_bd (abs_nonneg _) (by positivity)
            exact hdW_i.trans (mul_le_mul_of_nonneg_left hpre_i (by positivity))
        _ = qβ ^ (l - i) * (β⁻¹ * Cpre * Cpre * Cd4) *
              (((d : ℝ)⁻¹) ^ st * ((d : ℝ)⁻¹) ^ i * (d : ℝ) ^ (-((m - i : ℕ) : ℝ))) *
              (bfac (ε / 3) μ tl_pre σ * bfac (ε / 3) μ tl_d4 σ) := by ring
        _ ≤ qβ ^ (l - i) * (β⁻¹ * Cpre * Cpre * Cd4) *
              (d : ℝ) ^ (-(n0 : ℝ) + ε * (j : ℝ)) *
              (Cbf * bfac ε μ (tl_pre ++ tl_d4) σ) := by
            refine mul_le_mul ?_ hbf_prod (mul_nonneg hbf_pre_nn hbf_d4_nn) ?_
            · exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
            · exact mul_nonneg (by positivity) (Real.rpow_nonneg hd0.le _)
        _ = qβ ^ (l - i) * (β⁻¹ * Cpre * Cpre * Cd4 * Cbf *
              (d : ℝ) ^ (-(n0 : ℝ) + ε * (j : ℝ)) * bfac ε μ (tl_pre ++ tl_d4) σ) := by ring
  calc ((d : ℝ)⁻¹) ^ st *
        |∑ i ∈ Icc 1 l, ∑ w ∈ SCBatches.extSet G a₀ x u i,
          SCBatches.dW G d lam R θ a₀ x u w k σ *
            (-(1 - SCCutsPre.occB (SCBatches.vtx x w (st + i - 1)) σ)) *
            SCBatches.hbField G d sl P lam (I_w_fn i w) (SCBatches.vtx x w (st + i)) 1
              (fun _ => 0) σ ζv|
      ≤ ((d : ℝ)⁻¹) ^ st * ∑ i ∈ Icc 1 l,
          |∑ w ∈ SCBatches.extSet G a₀ x u i,
            SCBatches.dW G d lam R θ a₀ x u w k σ *
              (-(1 - SCCutsPre.occB (SCBatches.vtx x w (st + i - 1)) σ)) *
              SCBatches.hbField G d sl P lam (I_w_fn i w) (SCBatches.vtx x w (st + i)) 1
                (fun _ => 0) σ ζv| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ = ∑ i ∈ Icc 1 l, ((d : ℝ)⁻¹) ^ st *
          |∑ w ∈ SCBatches.extSet G a₀ x u i,
            SCBatches.dW G d lam R θ a₀ x u w k σ *
              (-(1 - SCCutsPre.occB (SCBatches.vtx x w (st + i - 1)) σ)) *
              SCBatches.hbField G d sl P lam (I_w_fn i w) (SCBatches.vtx x w (st + i)) 1
                (fun _ => 0) σ ζv| := by rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ Icc 1 l,
          qβ ^ (l - i) * (β⁻¹ * Cpre * Cpre * Cd4 * Cbf *
            (d : ℝ) ^ (-(n0 : ℝ) + ε * (j : ℝ)) * bfac ε μ (tl_pre ++ tl_d4) σ) :=
        Finset.sum_le_sum hper_i
    _ = (∑ i ∈ Icc 1 l, qβ ^ (l - i)) *
          (β⁻¹ * Cpre * Cpre * Cd4 * Cbf *
            (d : ℝ) ^ (-(n0 : ℝ) + ε * (j : ℝ)) * bfac ε μ (tl_pre ++ tl_d4) σ) := by
        rw [← Finset.sum_mul]
    _ ≤ (1 - qβ)⁻¹ *
          (β⁻¹ * Cpre * Cpre * Cd4 * Cbf *
            (d : ℝ) ^ (-(n0 : ℝ) + ε * (j : ℝ)) * bfac ε μ (tl_pre ++ tl_d4) σ) :=
        mul_le_mul_of_nonneg_right (geom_Icc_le hqβ0.le hqβ1 l)
          (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hd0.le _)) hbf_all_nn)
    _ = β⁻¹ * Cpre * (1 - qβ)⁻¹ * Cpre * Cd4 * Cbf *
          (d : ℝ) ^ (-(n0 : ℝ) + ε * (j : ℝ)) * bfac ε μ (tl_pre ++ tl_d4) σ := by ring

end fieldBounds

/-- **[COEF-J11]** (`N.coef_j11`, `overlap.md:111–113`). -/
theorem N.coef_j11_proof {d : ℕ} (hd : 2 ≤ d) (hJ11 : SCBatches.J11Stmt d)
    (hPre : CoefPrefixStmt d) : CoefJ11Stmt d := by
  classical
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hd0 : (0 : ℝ) < d := by linarith
  have hlc : 0 < lamc d := lamc_pos hd
  set β : ℝ := lamc d / (1 + lamc d) with hβ_def
  have hβ0 : 0 < β := div_pos hlc (by linarith)
  have hβ1 : β < 1 := (div_lt_one (by linarith)).2 (by linarith)
  set qβ : ℝ := (1 + β) / 2 with hqβ_def
  have hqβ0 : 0 < qβ := by linarith
  have hqβ1 : qβ < 1 := by linarith
  have h1qβ : 0 < 1 - qβ := by linarith
  have hβ_lt_qβ : β < qβ := by linarith
  set τβ : ℝ := Real.log (qβ / β) / Real.log d with hτβ_def
  have hτβ0 : 0 < τβ := div_pos (Real.log_pos ((one_lt_div hβ0).2 hβ_lt_qβ)) (Real.log_pos hd1)
  have hβ_dτ : β * (d : ℝ) ^ τβ = qβ := by
    have hdτ : (d : ℝ) ^ τβ = qβ / β := by
      rw [Real.rpow_def_of_pos hd0, hτβ_def, mul_div_cancel₀ _ (Real.log_pos hd1).ne',
        Real.exp_log (div_pos hqβ0 hβ0)]
    rw [hdτ, mul_div_cancel₀ _ hβ0.ne']
  intro lamLo P hlo hD4 Cb hCb
  obtain ⟨c0s₁, hc0s₁, HD4_1⟩ := hD4 Cb hCb
  obtain ⟨c0s₂, hc0s₂, HPre_1⟩ := hPre lamLo Cb hlo hCb
  refine ⟨min c0s₁ c0s₂, lt_min hc0s₁ hc0s₂, fun c0 hc0 hc0le K => ?_⟩
  obtain ⟨R0s₁, HD4_2⟩ := HD4_1 c0 hc0 (hc0le.trans (min_le_left _ _)) K
  obtain ⟨R0s₂, HPre_2⟩ := HPre_1 c0 hc0 (hc0le.trans (min_le_right _ _)) K
  refine ⟨max R0s₁ R0s₂, fun R0 hR0 => ?_⟩
  obtain ⟨Cs₁, c3₁, C3₁, Cbias₁, Kt₁, hCs₁, hc3₁, hCbias₁, hKt₁, HD4_3⟩ :=
    HD4_2 R0 ((le_max_left _ _).trans hR0)
  obtain ⟨Cs₂, c3₂, C3₂, Cbias₂, Kt₂, hCs₂, hc3₂, hCbias₂, hKt₂, HPre_3⟩ :=
    HPre_2 R0 ((le_max_right _ _).trans hR0)
  set Cs : ℝ := max Cs₁ Cs₂
  set c3 : ℝ := min c3₁ c3₂
  set C3 : ℝ := max C3₁ C3₂
  set Cbias : ℝ := max Cbias₁ Cbias₂
  set Kt : ℕ := max Kt₁ Kt₂
  have hCs : 0 ≤ Cs := le_max_of_le_left hCs₁
  have hc3 : 0 < c3 := lt_min hc3₁ hc3₂
  have hCbias : 0 ≤ Cbias := le_max_of_le_left hCbias₁
  have hKt : 1 ≤ Kt := hKt₁.trans (le_max_left _ _)
  refine ⟨Cs, c3, C3, Cbias, Kt, hCs, hc3, hCbias, hKt, fun ζ ε hζ hε => ?_⟩
  set ζ_pre : ℝ := min ζ τβ with hζpre_def
  have hζpre0 : 0 < ζ_pre := lt_min hζ hτβ0
  have hζpre_le_ζ : ζ_pre ≤ ζ := min_le_left _ _
  have hζpre_le_τ : ζ_pre ≤ τβ := min_le_right _ _
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨Cd4, Cp_d4, hCd4, HD4⟩ := HD4_3 ζ (ε / 3) hζ hε3
  obtain ⟨Cpre, Cp_pre, hCpre, HPre⟩ := HPre_3 ζ_pre (ε / 3) hζpre0 hε3
  obtain ⟨Cbf, hCbf1, hbf_mul⟩ := bfac_mul_le hd hε hCpre hCd4 Cp_pre Cp_d4
  set Cp : ℕ := max Cp_pre Cp_d4
  set Kgeom : ℝ := 2 + β⁻¹ * Cpre * (1 - qβ)⁻¹ + β⁻¹ * Cpre
  have hKgeom1 : 1 ≤ Kgeom := by
    have : 0 ≤ β⁻¹ * Cpre * (1 - qβ)⁻¹ + β⁻¹ * Cpre := by
      have h1q : 0 < 1 - qβ := by linarith
      positivity
    linarith
  set C : ℝ := max (Cpre + Cd4) (Kgeom * Cpre * Cd4 * Cbf)
  have hC0 : 0 ≤ C := le_max_of_le_left (add_nonneg hCpre hCd4)
  have hC_cnt : Cpre + Cd4 ≤ C := le_max_left _ _
  have hC_main : Kgeom * Cpre * Cd4 * Cbf ≤ C := le_max_right _ _
  have hC_fin : Cpre * Cd4 * Cbf ≤ C := by
    have h1 : Cpre * Cd4 * Cbf ≤ Kgeom * Cpre * Cd4 * Cbf := by
      have hnn : 0 ≤ Cpre * Cd4 * Cbf := by positivity
      calc Cpre * Cd4 * Cbf = 1 * (Cpre * Cd4 * Cbf) := (one_mul _).symm
        _ ≤ Kgeom * (Cpre * Cd4 * Cbf) := mul_le_mul_of_nonneg_right hKgeom1 hnn
        _ = Kgeom * Cpre * Cd4 * Cbf := by ring
    exact h1.trans hC_main
  have hC_fin_r : Cpre * Cd4 ≤ C := by
    have h1 : Cpre * Cd4 ≤ Cpre * Cd4 * Cbf :=
      le_mul_of_one_le_right (mul_nonneg hCpre hCd4) hCbf1
    exact h1.trans hC_fin
  have hC_bat_r : Kgeom * Cpre * Cd4 ≤ C := by
    have h1 : Kgeom * Cpre * Cd4 ≤ Kgeom * Cpre * Cd4 * Cbf :=
      le_mul_of_one_le_right (by positivity) hCbf1
    exact h1.trans hC_main
  refine ⟨C, Cp, hC0, ?_⟩
  intro V _ _ G _ hdeg sl lam O W a₀ x hRow hR0_le θ hθ
  set R := SCBatches.Rsc G d c0 W x
  have hR1 : 1 ≤ R := by unfold R SCBatches.Rsc; exact Nat.one_le_two_pow
  have hlam0 : ∀ v, 0 ≤ lam v := fun v => by
    rcases hRow.lam_ok v with h | h
    · rw [h]
    · exact hlo.le.trans h.1
  have hD4_inst := HD4 V G hdeg sl lam O W a₀ x hRow hR0_le θ hθ
  have hPre_inst := HPre V G hdeg lam O W a₀ x hRow hR0_le θ hθ
  have htst1 : ∀ t, TstOK G d lam c3₁ C3₁ Cbias₁ Kt₁ t → TstOK G d lam c3 C3 Cbias Kt t :=
    fun t ht => tstOK_mono G (by omega) ht (min_le_left _ _) (le_max_left _ _)
      (le_max_left _ _) hCbias (le_max_left _ _)
  have htst2 : ∀ t, TstOK G d lam c3₂ C3₂ Cbias₂ Kt₂ t → TstOK G d lam c3 C3 Cbias Kt t :=
    fun t ht => tstOK_mono G (by omega) ht (min_le_right _ _) (le_max_right _ _)
      (le_max_right _ _) hCbias (le_max_right _ _)
  have hinv_rpow : ∀ n : ℕ, ((d : ℝ)⁻¹) ^ n = (d : ℝ) ^ (-(n : ℝ)) := fun n => by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hd0.le]
  constructor
  · -- ==========================================================================
    -- Part (1): Live batch (`fieldBat`)
    -- ==========================================================================
    intro k hk u hu hlive γ_in hγ
    set B := SCBatches.batAt R θ k
    set st := B.start
    set l := B.len
    set D := B.dep
    set r := SCBatches.vtx x u st
    set I := SCBatches.bInt G R θ a₀ x u k
    set m := γ_in.length - 1
    set n0 := st + m
    set j := jointCancel u γ_in
    set ζv := γ_in.getLastD r
    have hD4_k := hD4_inst.1 k hk u hu hlive γ_in hγ
    obtain ⟨tl_d4, htl_d4_ok, htl_d4_cnt, hD4_root, hD4_desc⟩ := hD4_k
    have hPre_k := hPre_inst.1 k hk u hu hlive
    -- Choose `(i_max, w_max)` covering all active `(J11)` descendant terms (or `(0, u)` if none)
    set I_w_fn : ℕ → List V → Finset V := fun i w =>
      SCBatches.fwdSet G (SCBatches.vtx x w (st + i - 1)) (SCBatches.vtx x w (st + i)) (D - i)
    set S_anc : Finset ℕ := (Icc 1 l).filter (fun i =>
      ∃ w ∈ SCBatches.extSet G a₀ x u i, ζv ∈ I_w_fn i w)
    have hex_wmax : ∃ (i_max : ℕ) (w_max : List V),
        i_max ≤ l ∧ w_max ∈ SCBatches.extSet G a₀ x u i_max ∧
        (∀ y ∈ w_max, y ∈ u ++ γ_in.tail) ∧
        (∀ i ∈ Icc 1 l, ∀ w ∈ SCBatches.extSet G a₀ x u i, ζv ∈ I_w_fn i w →
          i ≤ i_max ∧ i ≤ m ∧ w = w_max.take (st + i + 1)) := by
      by_cases hne : S_anc.Nonempty
      · set i_max := S_anc.max' hne
        have himax_mem : i_max ∈ S_anc := Finset.max'_mem S_anc hne
        have himax_Icc : i_max ∈ Icc 1 l := (Finset.mem_filter.1 himax_mem).1
        obtain ⟨w_max, hw_max_ext, hζ_max⟩ := (Finset.mem_filter.1 himax_mem).2
        obtain ⟨himax_le_m, hw_max_eq⟩ :=
          eq_append_take_of_mem_fwdSet G hc0 hR1 hθ hRow.dart hk hu hlive hγ himax_Icc
            hw_max_ext hζ_max
        have hu_len : u.length = st + 1 := (rtPre_props G hu).2.2.2.1
        refine ⟨i_max, w_max, (Finset.mem_Icc.1 himax_Icc).2, hw_max_ext, ?_, ?_⟩
        · intro y hy
          rw [hw_max_eq, List.mem_append] at hy
          rcases hy with hyu | hyt
          · exact List.mem_append_left _ hyu
          · exact List.mem_append_right _ (List.mem_of_mem_take hyt)
        · intro i hi w hw hζw
          have hi_mem : i ∈ S_anc := Finset.mem_filter.2 ⟨hi, w, hw, hζw⟩
          have hi_le : i ≤ i_max := Finset.le_max' S_anc i hi_mem
          obtain ⟨hi_le_m, hw_eq⟩ :=
            eq_append_take_of_mem_fwdSet G hc0 hR1 hθ hRow.dart hk hu hlive hγ hi hw hζw
          refine ⟨hi_le, hi_le_m, ?_⟩
          rw [hw_eq, hw_max_eq, List.take_append, hu_len,
            List.take_of_length_le (by omega : u.length ≤ st + i + 1),
            show st + i + 1 - (st + 1) = i by omega, List.take_take, Nat.min_eq_left hi_le]
      · refine ⟨0, u, Nat.zero_le l, by rw [extSet_zero G hu]; exact Finset.mem_singleton_self u,
          fun y hy => List.mem_append_left _ hy, ?_⟩
        intro i hi w hw hζw
        exact absurd ⟨i, Finset.mem_filter.2 ⟨hi, w, hw, hζw⟩⟩ hne
    obtain ⟨i_max, w_max, himax_le, hw_max_ext, hw_max_sub, hanc_props⟩ := hex_wmax
    obtain ⟨tl_pre, htl_pre_ok, htl_pre_cnt, hPre_mult⟩ := hPre_k.1 i_max himax_le w_max hw_max_ext
    have hPre_tail := hPre_k.2
    -- Basic containment `γ_in ⊆ u ++ γ_in.tail`
    have hγ_sub : ∀ y ∈ γ_in, y ∈ u ++ γ_in.tail := by
      have hu_len : u.length = st + 1 := (rtPre_props G hu).2.2.2.1
      have hr_mem_u : r ∈ u := by
        show SCBatches.vtx x u st ∈ u
        rw [vtx_eq_getElem (by omega)]; exact List.getElem_mem (by omega)
      have hγ_head : γ_in.head? = some r :=
        (Walks.mem_pfrom.1 (Finset.mem_filter.1 hγ).1).1
      cases hγeq : γ_in with
      | nil => simp [hγeq] at hγ_head
      | cons a rest =>
        rw [hγeq] at hγ_head
        simp only [List.head?_cons, Option.some.injEq] at hγ_head
        subst hγ_head
        intro y hy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hyr
        · exact List.mem_append_left _ hr_mem_u
        · exact List.mem_append_right _ hyr
    -- Assemble combined test list `tl := tl_pre ++ tl_d4`
    refine ⟨tl_pre ++ tl_d4, ?_, ?_, ?_⟩
    · -- (1a) `TstOK`, scale bound, and proximity to `u ++ γ_in.tail`
      intro t ht
      rw [List.mem_append] at ht
      rcases ht with ht | ht
      · obtain ⟨hok, hsc, y, hyw, hyd⟩ := htl_pre_ok t ht
        refine ⟨htst2 t hok, hsc.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (by positivity)), y, hw_max_sub y hyw, hyd⟩
      · obtain ⟨hok, hsc, y, hyγ, hyd⟩ := htl_d4_ok t ht
        refine ⟨htst1 t hok, hsc.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (by positivity)), y, hγ_sub y hyγ, hyd⟩
    · -- (1b) per-scale count
      intro s
      have hflt : ((tl_pre ++ tl_d4).filter (fun t => decide (t.sc = s))).length =
          (tl_pre.filter (fun t => decide (t.sc = s))).length +
            (tl_d4.filter (fun t => decide (t.sc = s))).length := by
        rw [List.filter_append, List.length_append]
      rw [hflt, Nat.cast_add]
      have h1s : (1 : ℝ) ≤ 1 + (s : ℝ) := by linarith only [Nat.cast_nonneg (α := ℝ) s]
      have h1 : ((tl_pre.filter (fun t => decide (t.sc = s))).length : ℝ) ≤
          Cpre * (1 + (s : ℝ)) ^ Cp :=
        (htl_pre_cnt s).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ h1s (le_max_left _ _)) hCpre)
      have h2 : ((tl_d4.filter (fun t => decide (t.sc = s))).length : ℝ) ≤
          Cd4 * (1 + (s : ℝ)) ^ Cp :=
        (htl_d4_cnt s).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ h1s (le_max_right _ _)) hCd4)
      calc _ ≤ (Cpre + Cd4) * (1 + (s : ℝ)) ^ Cp := by linarith only [h1, h2]
        _ ≤ C * (1 + (s : ℝ)) ^ Cp :=
            mul_le_mul_of_nonneg_right hC_cnt (by positivity)
    · -- (1c) rough and tested bounds on `d^{-st} * fieldBat`
      intro σ hσ
      set μ := SCProb.hcMu G lam
      have hbf_prod : bfac (ε / 3) μ tl_pre σ * bfac (ε / 3) μ tl_d4 σ ≤
          Cbf * bfac ε μ (tl_pre ++ tl_d4) σ :=
        hbf_mul μ tl_pre tl_d4 σ htl_pre_cnt htl_d4_cnt
      have hbf_pre_nn : 0 ≤ bfac (ε / 3) μ tl_pre σ := le_trans zero_le_one (bfac_ge_one _ _ _ _)
      have hbf_d4_nn : 0 ≤ bfac (ε / 3) μ tl_d4 σ := le_trans zero_le_one (bfac_ge_one _ _ _ _)
      have hbf_all_nn : 0 ≤ bfac ε μ (tl_pre ++ tl_d4) σ :=
        le_trans zero_le_one (bfac_ge_one _ _ _ _)
      have hJ11_inst := hJ11 1 le_rfl lamLo Cb c0 K hlo V G hdeg lam O W a₀ x hRow R hR1 θ hθ
        k hk u hu hlive σ hσ
      -- Bound on `|multB|` from `hPre_mult 0`
      have hmult_bds :
          |SCBatches.multB G d lam R θ a₀ x u k σ| ≤ Cpre * (d : ℝ) ^ (ζ * (st : ℝ)) ∧
          |SCBatches.multB G d lam R θ a₀ x u k σ| ≤ Cpre * bfac (ε / 3) μ tl_pre σ := by
        have h0 := hPre_mult 0 (Nat.zero_le i_max) σ hσ
        change |SCBatches.multB G d lam R θ a₀ x u k σ *
            SCBatches.partP G d lam R θ a₀ x (w_max.take (st + 0 + 1)) st (st + 0) σ| ≤
            Cpre * (d : ℝ) ^ (ζ_pre * ((st + 0 : ℕ) : ℝ)) ∧
          |SCBatches.multB G d lam R θ a₀ x u k σ *
            SCBatches.partP G d lam R θ a₀ x (w_max.take (st + 0 + 1)) st (st + 0) σ| ≤
            Cpre * bfac (ε / 3) μ tl_pre σ at h0
        have hp0 : SCBatches.partP G d lam R θ a₀ x (w_max.take (st + 0 + 1)) st (st + 0) σ = 1 := by
          unfold SCBatches.partP; simp
        rw [hp0, mul_one, add_zero] at h0
        refine ⟨h0.1.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hd1.le
            (mul_le_mul_of_nonneg_right hζpre_le_ζ (Nat.cast_nonneg st))) hCpre), h0.2⟩
      -- Bound on `|hbField|` for start observable (Term 1)
      set wv_start : V → ℝ := fun y =>
        if y = SCBatches.prd a₀ u st then
          SCCutsPre.sRow μ (SCBatches.prd a₀ u st) r / 2 else 0
      have hstart_wv :
          (∀ y, wv_start y ≠ 0 → G.Adj r y) ∧
          |(1 / 2 : ℝ)| + ∑ y, |wv_start y| ≤ 1 := by
        have hadj_pr : G.Adj (SCBatches.prd a₀ u st) r := rtPre_adj_prd_vtx G hRow.dart hu le_rfl
        have hsbd := sRow_bounds G hlam0 hadj_pr
        refine ⟨fun y hy => ?_, ?_⟩
        · by_cases hy' : y = SCBatches.prd a₀ u st
          · rw [hy']; exact hadj_pr.symm
          · exact absurd (if_neg hy') hy
        · have hsum : ∑ y, |wv_start y| =
              |SCCutsPre.sRow μ (SCBatches.prd a₀ u st) r / 2| := by
            have h1 : ∀ y : V, |wv_start y| =
                if y = SCBatches.prd a₀ u st then
                  |SCCutsPre.sRow μ (SCBatches.prd a₀ u st) r / 2| else 0 := fun y => by
              simp only [wv_start]; split_ifs <;> simp
            simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [hsum, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
            abs_of_nonneg (div_nonneg hsbd.1 (by norm_num))]
          linarith only [hsbd.2]
      have hD4_T1 := hD4_root (1 / 2) wv_start hstart_wv.1 hstart_wv.2 σ hσ
      change |SCBatches.hbField G d sl P lam I r (1 / 2) wv_start σ ζv| ≤
          Cd4 * (d : ℝ) ^ (-(1 - ζ) * (m : ℝ)) ∧
        |SCBatches.hbField G d sl P lam I r (1 / 2) wv_start σ ζv| ≤
          Cd4 * (d : ℝ) ^ (-(m : ℝ) + ε / 3 * (j : ℝ)) * bfac (ε / 3) μ tl_d4 σ at hD4_T1
      have hD4_T3 := hD4_root 1 (fun _ => 0) (fun _ h => absurd rfl h) (by simp) σ hσ
      change |SCBatches.hbField G d sl P lam I r 1 (fun _ => 0) σ ζv| ≤
          Cd4 * (d : ℝ) ^ (-(1 - ζ) * (m : ℝ)) ∧
        |SCBatches.hbField G d sl P lam I r 1 (fun _ => 0) σ ζv| ≤
          Cd4 * (d : ℝ) ^ (-(m : ℝ) + ε / 3 * (j : ℝ)) * bfac (ε / 3) μ tl_d4 σ at hD4_T3
      -- Bound on `|dRoot|` (Term 3) and `|dW|` (Term 2) via extracted lemmas
      have hPre_tail_σ : ∀ i' ≤ l, ∀ u' ∈ SCBatches.extSet G a₀ x u l,
          |SCBatches.partP G d lam R θ a₀ x u' (st + i') (st + l) σ| ≤
            Cpre * (d : ℝ) ^ (ζ_pre * ((l - i' : ℕ) : ℝ)) :=
        fun i' hi' u' hu' => hPre_tail i' hi' u' hu' σ hσ
      have hdRoot_bd : |SCBatches.dRoot G d lam R θ a₀ x u k σ| ≤
          β⁻¹ * Cpre * |SCBatches.multB G d lam R θ a₀ x u k σ| :=
        dRoot_bound G hd hdeg hRow.dart hu hCpre hζpre_le_τ hβ0 hqβ0 hqβ1 hβ_dτ
          hJ11_inst.2.2 hPre_tail_σ
      have hdW_bd : ∀ i ∈ Icc 1 l, ∀ w ∈ SCBatches.extSet G a₀ x u i,
          |SCBatches.dW G d lam R θ a₀ x u w k σ| ≤
            β⁻¹ * Cpre * qβ ^ (l - i) * ((d : ℝ)⁻¹) ^ i *
              |SCBatches.multB G d lam R θ a₀ x u k σ *
                SCBatches.partP G d lam R θ a₀ x w st (st + i) σ| :=
        fun i hi w hw => dW_bound G hd hdeg hc0 hR1 hθ hRow.dart hk hu hCpre hζpre_le_τ
          hβ0 hβ_dτ hi hw (hJ11_inst.1 i hi w hw) hPre_tail_σ
      have hT2_rough := fieldBat_T2_rough G hd sl P hCpre hCd4 hβ0 hqβ0 hqβ1 hζpre_le_ζ
        hdW_bd hanc_props (fun i hi => (hPre_mult i hi σ hσ).1)
        (fun i hi w hw hζw => (hD4_desc i hi w hw hζw σ hσ).1)
      have hT2_tested := fieldBat_T2_tested (j := j) G hd sl P hCpre hCd4 hβ0 hqβ0 hqβ1 hε
        (le_trans zero_le_one hCbf1) hbf_prod hdW_bd hanc_props (fun i hi => (hPre_mult i hi σ hσ).2)
        (fun i hi w hw hζw => (hD4_desc i hi w hw hζw σ hσ).2)
      -- Combine Terms 1, 2, 3
      have hexp_rough : ((d : ℝ)⁻¹) ^ st * (d : ℝ) ^ (ζ * (st : ℝ)) *
          (d : ℝ) ^ (-(1 - ζ) * (m : ℝ)) = (d : ℝ) ^ (-(1 - ζ) * (n0 : ℝ)) := by
        rw [hinv_rpow st, ← Real.rpow_add hd0, ← Real.rpow_add hd0]
        congr 1
        have hcast : (n0 : ℝ) = (st : ℝ) + (m : ℝ) := by simp only [n0]; push_cast; ring
        rw [hcast]; ring
      have hexp_test : ((d : ℝ)⁻¹) ^ st * (d : ℝ) ^ (-(m : ℝ) + ε / 3 * (j : ℝ)) ≤
          (d : ℝ) ^ (-(n0 : ℝ) + ε * (j : ℝ)) := by
        rw [hinv_rpow st, ← Real.rpow_add hd0]
        refine Real.rpow_le_rpow_of_exponent_le hd1.le ?_
        have hcast : (n0 : ℝ) = (st : ℝ) + (m : ℝ) := by simp only [n0]; push_cast; ring
        have hj : ε / 3 * (j : ℝ) ≤ ε * (j : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith only [hε]) (Nat.cast_nonneg j)
        rw [hcast]; linarith only [hj]
      constructor
      · -- Rough bound
        have hT1_r : ((d : ℝ)⁻¹) ^ st *
            |-(SCBatches.multB G d lam R θ a₀ x u k σ) * 2 *
              SCBatches.hbField G d sl P lam I r (1 / 2) wv_start σ ζv| ≤
            2 * Cpre * Cd4 * (d : ℝ) ^ (-(1 - ζ) * (n0 : ℝ)) := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          calc ((d : ℝ)⁻¹) ^ st *
                (|SCBatches.multB G d lam R θ a₀ x u k σ| * 2 *
                  |SCBatches.hbField G d sl P lam I r (1 / 2) wv_start σ ζv|)
              ≤ ((d : ℝ)⁻¹) ^ st *
                ((Cpre * (d : ℝ) ^ (ζ * (st : ℝ))) * 2 *
                  (Cd4 * (d : ℝ) ^ (-(1 - ζ) * (m : ℝ)))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul (mul_le_mul_of_nonneg_right hmult_bds.1 (by norm_num))
                    hD4_T1.1 (abs_nonneg _) (by positivity)) (by positivity)
            _ = 2 * Cpre * Cd4 *
                  (((d : ℝ)⁻¹) ^ st * (d : ℝ) ^ (ζ * (st : ℝ)) *
                    (d : ℝ) ^ (-(1 - ζ) * (m : ℝ))) := by ring
            _ = 2 * Cpre * Cd4 * (d : ℝ) ^ (-(1 - ζ) * (n0 : ℝ)) := by rw [hexp_rough]
        have hT3_r : ((d : ℝ)⁻¹) ^ st *
            |SCBatches.dRoot G d lam R θ a₀ x u k σ *
              SCBatches.hbField G d sl P lam I r 1 (fun _ => 0) σ ζv| ≤
            β⁻¹ * Cpre * Cpre * Cd4 * (d : ℝ) ^ (-(1 - ζ) * (n0 : ℝ)) := by
          rw [abs_mul]
          calc ((d : ℝ)⁻¹) ^ st *
                (|SCBatches.dRoot G d lam R θ a₀ x u k σ| *
                  |SCBatches.hbField G d sl P lam I r 1 (fun _ => 0) σ ζv|)
              ≤ ((d : ℝ)⁻¹) ^ st *
                ((β⁻¹ * Cpre * (Cpre * (d : ℝ) ^ (ζ * (st : ℝ)))) *
                  (Cd4 * (d : ℝ) ^ (-(1 - ζ) * (m : ℝ)))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul (hdRoot_bd.trans (mul_le_mul_of_nonneg_left hmult_bds.1 (by positivity)))
                    hD4_T3.1 (abs_nonneg _) (by positivity)) (by positivity)
            _ = β⁻¹ * Cpre * Cpre * Cd4 *
                  (((d : ℝ)⁻¹) ^ st * (d : ℝ) ^ (ζ * (st : ℝ)) *
                    (d : ℝ) ^ (-(1 - ζ) * (m : ℝ))) := by ring
            _ = β⁻¹ * Cpre * Cpre * Cd4 * (d : ℝ) ^ (-(1 - ζ) * (n0 : ℝ)) := by rw [hexp_rough]
        unfold SCBatches.fieldBat
        have hsum : 2 * Cpre * Cd4 * (d : ℝ) ^ (-(1 - ζ) * (n0 : ℝ)) +
            β⁻¹ * Cpre * (1 - qβ)⁻¹ * Cpre * Cd4 * (d : ℝ) ^ (-(1 - ζ) * (n0 : ℝ)) +
            β⁻¹ * Cpre * Cpre * Cd4 * (d : ℝ) ^ (-(1 - ζ) * (n0 : ℝ)) =
            Kgeom * Cpre * Cd4 * (d : ℝ) ^ (-(1 - ζ) * (n0 : ℝ)) := by
          simp only [Kgeom]; ring
        have hC_step : Kgeom * Cpre * Cd4 * (d : ℝ) ^ (-(1 - ζ) * (n0 : ℝ)) ≤
            C * (d : ℝ) ^ (-(1 - ζ) * (n0 : ℝ)) :=
          mul_le_mul_of_nonneg_right hC_bat_r (Real.rpow_nonneg hd0.le _)
        exact (abs_mul_add3_le (by positivity)).trans
          ((add_le_add (add_le_add hT1_r hT2_rough) hT3_r).trans (by rw [hsum]; exact hC_step))
      · -- Tested bound
        have hT1_t : ((d : ℝ)⁻¹) ^ st *
            |-(SCBatches.multB G d lam R θ a₀ x u k σ) * 2 *
              SCBatches.hbField G d sl P lam I r (1 / 2) wv_start σ ζv| ≤
            2 * Cpre * Cd4 * Cbf * (d : ℝ) ^ (-(n0 : ℝ) + ε * (j : ℝ)) *
              bfac ε μ (tl_pre ++ tl_d4) σ := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          calc ((d : ℝ)⁻¹) ^ st *
                (|SCBatches.multB G d lam R θ a₀ x u k σ| * 2 *
                  |SCBatches.hbField G d sl P lam I r (1 / 2) wv_start σ ζv|)
              ≤ ((d : ℝ)⁻¹) ^ st *
                ((Cpre * bfac (ε / 3) μ tl_pre σ) * 2 *
                  (Cd4 * (d : ℝ) ^ (-(m : ℝ) + ε / 3 * (j : ℝ)) * bfac (ε / 3) μ tl_d4 σ)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul (mul_le_mul_of_nonneg_right hmult_bds.2 (by norm_num))
                    hD4_T1.2 (abs_nonneg _) (by positivity)) (by positivity)
            _ = 2 * Cpre * Cd4 *
                  (((d : ℝ)⁻¹) ^ st * (d : ℝ) ^ (-(m : ℝ) + ε / 3 * (j : ℝ))) *
                  (bfac (ε / 3) μ tl_pre σ * bfac (ε / 3) μ tl_d4 σ) := by ring
            _ ≤ 2 * Cpre * Cd4 * (d : ℝ) ^ (-(n0 : ℝ) + ε * (j : ℝ)) *
                  (Cbf * bfac ε μ (tl_pre ++ tl_d4) σ) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hexp_test (by positivity)) hbf_prod
                  (mul_nonneg hbf_pre_nn hbf_d4_nn)
                  (mul_nonneg (by positivity) (Real.rpow_nonneg hd0.le _))
            _ = 2 * Cpre * Cd4 * Cbf * (d : ℝ) ^ (-(n0 : ℝ) + ε * (j : ℝ)) *
                  bfac ε μ (tl_pre ++ tl_d4) σ := by ring
        have hT3_t : ((d : ℝ)⁻¹) ^ st *
            |SCBatches.dRoot G d lam R θ a₀ x u k σ *
              SCBatches.hbField G d sl P lam I r 1 (fun _ => 0) σ ζv| ≤
            β⁻¹ * Cpre * Cpre * Cd4 * Cbf * (d : ℝ) ^ (-(n0 : ℝ) + ε * (j : ℝ)) *
              bfac ε μ (tl_pre ++ tl_d4) σ := by
          rw [abs_mul]
          calc ((d : ℝ)⁻¹) ^ st *
                (|SCBatches.dRoot G d lam R θ a₀ x u k σ| *
                  |SCBatches.hbField G d sl P lam I r 1 (fun _ => 0) σ ζv|)
              ≤ ((d : ℝ)⁻¹) ^ st *
                ((β⁻¹ * Cpre * (Cpre * bfac (ε / 3) μ tl_pre σ)) *
                  (Cd4 * (d : ℝ) ^ (-(m : ℝ) + ε / 3 * (j : ℝ)) * bfac (ε / 3) μ tl_d4 σ)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul (hdRoot_bd.trans (mul_le_mul_of_nonneg_left hmult_bds.2 (by positivity)))
                    hD4_T3.2 (abs_nonneg _) (by positivity)) (by positivity)
            _ = β⁻¹ * Cpre * Cpre * Cd4 *
                  (((d : ℝ)⁻¹) ^ st * (d : ℝ) ^ (-(m : ℝ) + ε / 3 * (j : ℝ))) *
                  (bfac (ε / 3) μ tl_pre σ * bfac (ε / 3) μ tl_d4 σ) := by ring
            _ ≤ β⁻¹ * Cpre * Cpre * Cd4 * (d : ℝ) ^ (-(n0 : ℝ) + ε * (j : ℝ)) *
                  (Cbf * bfac ε μ (tl_pre ++ tl_d4) σ) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hexp_test (by positivity)) hbf_prod
                  (mul_nonneg hbf_pre_nn hbf_d4_nn)
                  (mul_nonneg (by positivity) (Real.rpow_nonneg hd0.le _))
            _ = β⁻¹ * Cpre * Cpre * Cd4 * Cbf * (d : ℝ) ^ (-(n0 : ℝ) + ε * (j : ℝ)) *
                  bfac ε μ (tl_pre ++ tl_d4) σ := by ring
        unfold SCBatches.fieldBat
        have hsum : 2 * Cpre * Cd4 * Cbf * (d : ℝ) ^ (-(n0 : ℝ) + ε * (j : ℝ)) *
              bfac ε μ (tl_pre ++ tl_d4) σ +
            β⁻¹ * Cpre * (1 - qβ)⁻¹ * Cpre * Cd4 * Cbf * (d : ℝ) ^ (-(n0 : ℝ) + ε * (j : ℝ)) *
              bfac ε μ (tl_pre ++ tl_d4) σ +
            β⁻¹ * Cpre * Cpre * Cd4 * Cbf * (d : ℝ) ^ (-(n0 : ℝ) + ε * (j : ℝ)) *
              bfac ε μ (tl_pre ++ tl_d4) σ =
            Kgeom * Cpre * Cd4 * Cbf * (d : ℝ) ^ (-(n0 : ℝ) + ε * (j : ℝ)) *
              bfac ε μ (tl_pre ++ tl_d4) σ := by
          simp only [Kgeom]; ring
        have hC_step : Kgeom * Cpre * Cd4 * Cbf * (d : ℝ) ^ (-(n0 : ℝ) + ε * (j : ℝ)) *
              bfac ε μ (tl_pre ++ tl_d4) σ ≤
            C * (d : ℝ) ^ (-(n0 : ℝ) + ε * (j : ℝ)) * bfac ε μ (tl_pre ++ tl_d4) σ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC_main (Real.rpow_nonneg hd0.le _)) hbf_all_nn
        exact (abs_mul_add3_le (by positivity)).trans
          ((add_le_add (add_le_add hT1_t hT2_tested) hT3_t).trans (by rw [hsum]; exact hC_step))
  · -- ==========================================================================
    -- Part (2): Live final forward ball (`fieldFin`)
    -- ==========================================================================
    intro u hu hok hchk γ_in hγ
    set st := SCBatches.totLen θ
    set r := SCBatches.vtx x u st
    set m := γ_in.length - 1
    set n0 := st + m
    set ζv := γ_in.getLastD r
    obtain ⟨tl_pre, htl_pre_ok, htl_pre_cnt, hPre_fin⟩ := hPre_inst.2 u hu hok hchk
    obtain ⟨tl_d4, htl_d4_ok, htl_d4_cnt, hD4_fin⟩ := hD4_inst.2 u hu hok hchk γ_in hγ
    have hγ_sub : ∀ y ∈ γ_in, y ∈ u ++ γ_in.tail := by
      have hu_len : u.length = st + 1 := (rtPre_props G hu).2.2.2.1
      have hr_mem_u : r ∈ u := by
        show SCBatches.vtx x u st ∈ u
        rw [vtx_eq_getElem (by omega)]; exact List.getElem_mem (by omega)
      have hγ_head : γ_in.head? = some r :=
        (Walks.mem_pfrom.1 (Finset.mem_filter.1 hγ).1).1
      cases hγeq : γ_in with
      | nil => simp [hγeq] at hγ_head
      | cons a rest =>
        rw [hγeq] at hγ_head
        simp only [List.head?_cons, Option.some.injEq] at hγ_head
        subst hγ_head
        intro y hy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hyr
        · exact List.mem_append_left _ hr_mem_u
        · exact List.mem_append_right _ hyr
    refine ⟨tl_pre ++ tl_d4, ?_, ?_, ?_⟩
    · -- (2a) `TstOK`, scale bound, proximity to `u ++ γ_in.tail`
      intro t ht
      rw [List.mem_append] at ht
      rcases ht with ht | ht
      · obtain ⟨hokt, hsc, y, hyu, hyd⟩ := htl_pre_ok t ht
        refine ⟨htst2 t hokt, hsc.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (by positivity)), y, List.mem_append_left _ hyu, hyd⟩
      · obtain ⟨hokt, hsc, y, hyγ, hyd⟩ := htl_d4_ok t ht
        refine ⟨htst1 t hokt, hsc.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (by positivity)), y, hγ_sub y hyγ, hyd⟩
    · -- (2b) per-scale count
      intro s
      have hflt : ((tl_pre ++ tl_d4).filter (fun t => decide (t.sc = s))).length =
          (tl_pre.filter (fun t => decide (t.sc = s))).length +
            (tl_d4.filter (fun t => decide (t.sc = s))).length := by
        rw [List.filter_append, List.length_append]
      rw [hflt, Nat.cast_add]
      have h1s : (1 : ℝ) ≤ 1 + (s : ℝ) := by linarith only [Nat.cast_nonneg (α := ℝ) s]
      have h1 : ((tl_pre.filter (fun t => decide (t.sc = s))).length : ℝ) ≤
          Cpre * (1 + (s : ℝ)) ^ Cp :=
        (htl_pre_cnt s).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ h1s (le_max_left _ _)) hCpre)
      have h2 : ((tl_d4.filter (fun t => decide (t.sc = s))).length : ℝ) ≤
          Cd4 * (1 + (s : ℝ)) ^ Cp :=
        (htl_d4_cnt s).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ h1s (le_max_right _ _)) hCd4)
      calc _ ≤ (Cpre + Cd4) * (1 + (s : ℝ)) ^ Cp := by linarith only [h1, h2]
        _ ≤ C * (1 + (s : ℝ)) ^ Cp :=
            mul_le_mul_of_nonneg_right hC_cnt (by positivity)
    · -- (2c) rough and tested bounds on `d^{-st} * fieldFin`
      intro σ hσ
      set μ := SCProb.hcMu G lam
      have hbf_prod : bfac (ε / 3) μ tl_pre σ * bfac (ε / 3) μ tl_d4 σ ≤
          Cbf * bfac ε μ (tl_pre ++ tl_d4) σ :=
        hbf_mul μ tl_pre tl_d4 σ htl_pre_cnt htl_d4_cnt
      have hbf_pre_nn : 0 ≤ bfac (ε / 3) μ tl_pre σ := le_trans zero_le_one (bfac_ge_one _ _ _ _)
      have hbf_d4_nn : 0 ≤ bfac (ε / 3) μ tl_d4 σ := le_trans zero_le_one (bfac_ge_one _ _ _ _)
      have hbf_all_nn : 0 ≤ bfac ε μ (tl_pre ++ tl_d4) σ :=
        le_trans zero_le_one (bfac_ge_one _ _ _ _)
      obtain ⟨hJm_r, hJm_t⟩ := hPre_fin σ hσ
      obtain ⟨hHb_r, hHb_t⟩ := hD4_fin σ hσ
      have hJm_r' : |SCBatches.Jm G d lam R θ a₀ x u K σ| ≤ Cpre * (d : ℝ) ^ (ζ * (st : ℝ)) :=
        hJm_r.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hd1.le
            (mul_le_mul_of_nonneg_right hζpre_le_ζ (Nat.cast_nonneg st))) hCpre)
      have hEq_abs : |((d : ℝ)⁻¹) ^ st * SCBatches.fieldFin G d sl P lam R θ a₀ x u σ ζv| =
          ((d : ℝ)⁻¹) ^ st * |SCBatches.Jm G d lam R θ a₀ x u K σ| *
            |SCBatches.hbField G d sl P lam (SCBatches.finInt G R θ a₀ x u) r 1 (fun _ => 0) σ ζv| := by
        unfold SCBatches.fieldFin
        rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity), mul_assoc]
      change |((d : ℝ)⁻¹) ^ st * SCBatches.fieldFin G d sl P lam R θ a₀ x u σ ζv| ≤
          C * (d : ℝ) ^ (-(1 - ζ) * (n0 : ℝ)) ∧
        |((d : ℝ)⁻¹) ^ st * SCBatches.fieldFin G d sl P lam R θ a₀ x u σ ζv| ≤
          C * (d : ℝ) ^ (-(n0 : ℝ)) * bfac ε μ (tl_pre ++ tl_d4) σ
      rw [hEq_abs]
      constructor
      · have hexp : ((d : ℝ)⁻¹) ^ st * (d : ℝ) ^ (ζ * (st : ℝ)) *
            (d : ℝ) ^ (-(1 - ζ) * (m : ℝ)) = (d : ℝ) ^ (-(1 - ζ) * (n0 : ℝ)) := by
          rw [hinv_rpow st, ← Real.rpow_add hd0, ← Real.rpow_add hd0]
          congr 1
          have hcast : (n0 : ℝ) = (st : ℝ) + (m : ℝ) := by simp only [n0]; push_cast; ring
          rw [hcast]; ring
        calc ((d : ℝ)⁻¹) ^ st * |SCBatches.Jm G d lam R θ a₀ x u K σ| *
              |SCBatches.hbField G d sl P lam (SCBatches.finInt G R θ a₀ x u) r 1 (fun _ => 0) σ ζv|
            ≤ ((d : ℝ)⁻¹) ^ st * (Cpre * (d : ℝ) ^ (ζ * (st : ℝ))) *
                (Cd4 * (d : ℝ) ^ (-(1 - ζ) * (m : ℝ))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hJm_r' (by positivity)) hHb_r
                (abs_nonneg _) (by positivity)
          _ = Cpre * Cd4 * (((d : ℝ)⁻¹) ^ st * (d : ℝ) ^ (ζ * (st : ℝ)) *
                (d : ℝ) ^ (-(1 - ζ) * (m : ℝ))) := by ring
          _ = Cpre * Cd4 * (d : ℝ) ^ (-(1 - ζ) * (n0 : ℝ)) := by rw [hexp]
          _ ≤ C * (d : ℝ) ^ (-(1 - ζ) * (n0 : ℝ)) :=
              mul_le_mul_of_nonneg_right hC_fin_r (Real.rpow_nonneg hd0.le _)
      · have hexp : ((d : ℝ)⁻¹) ^ st * (d : ℝ) ^ (-(m : ℝ)) = (d : ℝ) ^ (-(n0 : ℝ)) := by
          rw [hinv_rpow st, ← Real.rpow_add hd0]
          congr 1
          have hcast : (n0 : ℝ) = (st : ℝ) + (m : ℝ) := by simp only [n0]; push_cast; ring
          rw [hcast]; ring
        calc ((d : ℝ)⁻¹) ^ st * |SCBatches.Jm G d lam R θ a₀ x u K σ| *
              |SCBatches.hbField G d sl P lam (SCBatches.finInt G R θ a₀ x u) r 1 (fun _ => 0) σ ζv|
            ≤ ((d : ℝ)⁻¹) ^ st * (Cpre * bfac (ε / 3) μ tl_pre σ) *
                (Cd4 * (d : ℝ) ^ (-(m : ℝ)) * bfac (ε / 3) μ tl_d4 σ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hJm_t (by positivity)) hHb_t
                (abs_nonneg _) (by positivity)
          _ = Cpre * Cd4 * (((d : ℝ)⁻¹) ^ st * (d : ℝ) ^ (-(m : ℝ))) *
                (bfac (ε / 3) μ tl_pre σ * bfac (ε / 3) μ tl_d4 σ) := by ring
          _ ≤ Cpre * Cd4 * (d : ℝ) ^ (-(n0 : ℝ)) * (Cbf * bfac ε μ (tl_pre ++ tl_d4) σ) := by
              rw [hexp]
              exact mul_le_mul_of_nonneg_left hbf_prod
                (mul_nonneg (by positivity) (Real.rpow_nonneg hd0.le _))
          _ = Cpre * Cd4 * Cbf * (d : ℝ) ^ (-(n0 : ℝ)) * bfac ε μ (tl_pre ++ tl_d4) σ := by ring
          _ ≤ C * (d : ℝ) ^ (-(n0 : ℝ)) * bfac ε μ (tl_pre ++ tl_d4) σ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hC_fin (Real.rpow_nonneg hd0.le _)) hbf_all_nn

end CritFPTAS.SCOverlap
