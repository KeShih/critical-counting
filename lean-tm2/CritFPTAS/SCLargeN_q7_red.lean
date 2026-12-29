import CritFPTAS.SCTransportBDefs

/-!
# TRANSPORT-B node `q7_red` (`proof/transport.md:107-113`): PROVED

Proves `q7_red_proof : TrBRedStmt d` (`SCTransportBNodes.lean:33`, `SCTransportBDefs.lean:181`).
-/

noncomputable section

set_option linter.unusedVariables false

namespace CritFPTAS.SCTransportB

open Finset SCPositive SCGen CritFPTAS.IntersectionBound

private lemma q7_isNBW_reverse {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] : ∀ w : List V, IsNBW G w → IsNBW G w.reverse
  | [], h => h
  | [_], h => h
  | [a, b], h => by simpa [IsNBW] using h.symm
  | a :: b :: c :: l, h => by
      obtain ⟨hab, hac, htl⟩ := h
      have hih := q7_isNBW_reverse (b :: c :: l) htl
      have heq : (a :: b :: c :: l).reverse = (c :: l).reverse ++ b :: [a] := by simp
      rw [heq]
      refine SCGen.N.nbJoin_decomp_isNBW_join b [a] (by simpa [IsNBW] using hab.symm)
        (c :: l).reverse (by simpa using hih) ?_
      intro u w hu hw
      rw [List.getLast?_reverse] at hu
      simp only [List.head?_cons, Option.some.injEq] at hu hw
      subst hu; subst hw
      exact Ne.symm hac

private lemma q7_posUl_symm {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (τ : V → ℝ) (l : ℕ) (x y : V) :
    posUl G d τ l x y = posUl G d τ l y x := by
  unfold posUl
  refine Finset.sum_nbij List.reverse ?_ ?_ ?_ ?_
  · intro w hw
    simp only [mem_filter, SCGen.N.nbJoin_decomp_mem_nbw] at hw ⊢
    obtain ⟨⟨hlen, hnb⟩, hx, hy⟩ := hw
    exact ⟨⟨by simpa using hlen, q7_isNBW_reverse w hnb⟩, by simpa using hy, by simpa using hx⟩
  · intro w₁ _ w₂ _ h
    exact List.reverse_injective h
  · intro w hw
    simp only [mem_coe, mem_filter, SCGen.N.nbJoin_decomp_mem_nbw] at hw
    obtain ⟨⟨hlen, hnb⟩, hy, hx⟩ := hw
    refine ⟨w.reverse, ?_, List.reverse_reverse w⟩
    simp only [mem_coe, mem_filter, SCGen.N.nbJoin_decomp_mem_nbw]
    exact ⟨⟨by simpa using hlen, q7_isNBW_reverse w hnb⟩, by simpa using hx, by simpa using hy⟩
  · intro w _
    exact (wtW_reverse (posS G d τ) (posS_symm G d τ) w).symm

private lemma q7_nbJoin_endpoints {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {l₁ l₂ : ℕ} {w₁ w₂ : List V} (h₁ : w₁ ∈ nbw G l₁) (h₂ : w₂ ∈ nbw G l₂)
    (hj : w₁.getLast? = w₂.head?) :
    (nbJoin w₁ w₂).1.head? = w₁.head? ∧ (nbJoin w₁ w₂).1.getLast? = w₂.getLast? ∧
      (nbJoin w₁ w₂).2 ≤ min l₁ l₂ := by
  obtain ⟨a, b, c, x, hρ, hw₁, hw₂, _, ha, hb, -, -⟩ := nbJoin_decomp h₁ h₂ hj
  refine ⟨?_, ?_, le_min (by omega) (by omega)⟩
  · rw [hρ, hw₁]
    cases a <;> simp
  · rw [hρ, hw₂, List.getLast?_append_of_ne_nil a (List.cons_ne_nil x b),
        List.getLast?_append_of_ne_nil c.reverse (List.cons_ne_nil x b)]

private lemma q7_nb_join_le_sum_min {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) (s : V → V → ℝ) {σ : ℝ}
    (hs0 : ∀ x y, 0 ≤ s x y) (hsσ : ∀ x y, G.Adj x y → s x y ≤ σ) (hsym : ∀ x y, s x y = s y x)
    (F : List V → ℝ) (hF : ∀ ρ, 0 ≤ F ρ) (l₁ l₂ : ℕ) :
    (∑ w₁ ∈ nbw G l₁, ∑ w₂ ∈ nbw G l₂,
      if w₁.getLast? = w₂.head? then wtW s w₁ * wtW s w₂ * F (nbJoin w₁ w₂).1 else 0) ≤
    ∑ j ∈ range (min l₁ l₂ + 1), nbKappa d σ j * ∑ ρ ∈ nbw G (l₁ + l₂ - 2 * j), wtW s ρ * F ρ := by
  have hsplit : ∀ w₁ ∈ nbw G l₁, ∀ w₂ ∈ nbw G l₂,
      (if w₁.getLast? = w₂.head? then wtW s w₁ * wtW s w₂ * F (nbJoin w₁ w₂).1 else 0) =
      ∑ j ∈ range (min l₁ l₂ + 1), (if w₁.getLast? = w₂.head? ∧ (nbJoin w₁ w₂).2 = j then
        wtW s w₁ * wtW s w₂ * F (nbJoin w₁ w₂).1 else 0) := by
    intro w₁ h₁ w₂ h₂
    by_cases hj : w₁.getLast? = w₂.head?
    · have hle := (q7_nbJoin_endpoints h₁ h₂ hj).2.2
      have hmem : (nbJoin w₁ w₂).2 ∈ range (min l₁ l₂ + 1) := mem_range.2 (by omega)
      rw [if_pos hj]
      simp only [hj, true_and]
      rw [sum_ite_eq, if_pos hmem]
    · rw [if_neg hj]
      exact (sum_eq_zero fun j _ => if_neg (fun h => hj h.1)).symm
  calc (∑ w₁ ∈ nbw G l₁, ∑ w₂ ∈ nbw G l₂,
        if w₁.getLast? = w₂.head? then wtW s w₁ * wtW s w₂ * F (nbJoin w₁ w₂).1 else 0)
      = ∑ j ∈ range (min l₁ l₂ + 1), ∑ w₁ ∈ nbw G l₁, ∑ w₂ ∈ nbw G l₂,
          (if w₁.getLast? = w₂.head? ∧ (nbJoin w₁ w₂).2 = j then
            wtW s w₁ * wtW s w₂ * F (nbJoin w₁ w₂).1 else 0) := by
        rw [Finset.sum_comm (s := range (min l₁ l₂ + 1)) (t := nbw G l₁)]
        refine sum_congr rfl fun w₁ h₁ => ?_
        rw [Finset.sum_comm (s := range (min l₁ l₂ + 1)) (t := nbw G l₂)]
        exact sum_congr rfl fun w₂ h₂ => hsplit w₁ h₁ w₂ h₂
    _ ≤ _ := sum_le_sum fun j _ => nb_join_le hdeg s hs0 hsσ hsym F hF l₁ l₂ j

private lemma q7_nbKappa_le {d : ℕ} (hd : 2 ≤ d) (j : ℕ) :
    nbKappa d ((d : ℝ)⁻¹) j ≤ 2 * ((d : ℝ)⁻¹) ^ j := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd_ge : (2 : ℝ) ≤ d := by exact_mod_cast hd
  cases j with
  | zero => simp [nbKappa]
  | succ k =>
    simp only [nbKappa]
    have hpow : ((d : ℝ)⁻¹) ^ (2 * (k + 1)) =
        ((d : ℝ)⁻¹) ^ k * (d : ℝ)⁻¹ * ((d : ℝ)⁻¹) ^ (k + 1) := by
      have h1 : 2 * (k + 1) = k + 1 + (k + 1) := by omega
      rw [h1, pow_add, pow_succ]
    have hcancel : (d : ℝ) ^ k * ((d : ℝ)⁻¹) ^ k = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hd_pos.ne', one_pow]
    have hfrac : ((d : ℝ) + 1) * (d : ℝ)⁻¹ ≤ 2 := by
      rw [add_mul, mul_inv_cancel₀ hd_pos.ne', one_mul]
      have : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      linarith
    have hmul : ((d : ℝ) + 1) * (d : ℝ) ^ k * ((d : ℝ)⁻¹) ^ (2 * (k + 1)) =
        (((d : ℝ) + 1) * (d : ℝ)⁻¹) * ((d : ℝ) ^ k * ((d : ℝ)⁻¹) ^ k) * ((d : ℝ)⁻¹) ^ (k + 1) := by
      rw [hpow]; ring
    rw [hmul, hcancel, mul_one]
    exact mul_le_mul_of_nonneg_right hfrac (by positivity)

private lemma q7_geom_half_sum (M : ℕ) : ∑ j ∈ range M, (1 / 2 : ℝ) ^ j ≤ 2 := by
  have h : ∀ n : ℕ, ∑ j ∈ range n, (1 / 2 : ℝ) ^ j = 2 - 2 * (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, pow_succ]
      ring
  rw [h M]
  have : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ M := by positivity
  linarith

private lemma q7_sum_nbKappa_le {d : ℕ} (hd : 2 ≤ d) (M : ℕ) :
    ∑ j ∈ range M, nbKappa d ((d : ℝ)⁻¹) j ≤ 4 := by
  have hd_ge : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hinv : (d : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hd_ge
  calc ∑ j ∈ range M, nbKappa d ((d : ℝ)⁻¹) j
      ≤ ∑ j ∈ range M, (2 * ((d : ℝ)⁻¹) ^ j) :=
        sum_le_sum fun j _ => q7_nbKappa_le hd j
    _ = 2 * ∑ j ∈ range M, ((d : ℝ)⁻¹) ^ j := by rw [← mul_sum]
    _ ≤ 2 * ∑ j ∈ range M, (1 / 2 : ℝ) ^ j := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (by norm_num)
        exact pow_le_pow_left₀ (by positivity) hinv j
    _ ≤ 2 * 2 := mul_le_mul_of_nonneg_left (q7_geom_half_sum M) (by norm_num)
    _ = 4 := by norm_num

private lemma q7_triple_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (z : V) (l m : ℕ) :
    ∑ x : V, ∑ y : V, posUl G d 0 l z x * posUl G d 0 m x y * posUl G d 0 l z y =
      ∑ w₁ ∈ nbw G l, ∑ w₂ ∈ nbw G m, ∑ w₃ ∈ nbw G l,
        if w₁.head? = some z ∧ w₁.getLast? = w₂.head? ∧ w₂.getLast? = w₃.head? ∧
            w₃.getLast? = some z
        then wtW (posS G d 0) w₁ * wtW (posS G d 0) w₂ * wtW (posS G d 0) w₃ else 0 := by
  set s := posS G d 0
  have hstep : ∀ x y : V,
      posUl G d 0 l z x * posUl G d 0 m x y * posUl G d 0 l z y =
        ∑ w₁ ∈ nbw G l, ∑ w₂ ∈ nbw G m, ∑ w₃ ∈ nbw G l,
          (if w₁.head? = some z ∧ w₁.getLast? = some x then wtW s w₁ else 0) *
          (if w₂.head? = some x ∧ w₂.getLast? = some y then wtW s w₂ else 0) *
          (if w₃.head? = some y ∧ w₃.getLast? = some z then wtW s w₃ else 0) := by
    intro x y
    rw [q7_posUl_symm G d 0 l z y]
    unfold posUl
    simp only [sum_filter]
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun w₁ _ => ?_
    rw [mul_sum (s := nbw G m), sum_mul]
    refine sum_congr rfl fun w₂ _ => ?_
    rw [mul_sum]
  simp_rw [hstep]
  have hL : (∑ x : V, ∑ y : V, ∑ w₁ ∈ nbw G l, ∑ w₂ ∈ nbw G m, ∑ w₃ ∈ nbw G l,
        (if w₁.head? = some z ∧ w₁.getLast? = some x then wtW s w₁ else 0) *
        (if w₂.head? = some x ∧ w₂.getLast? = some y then wtW s w₂ else 0) *
        (if w₃.head? = some y ∧ w₃.getLast? = some z then wtW s w₃ else 0)) =
      ∑ w₁ ∈ nbw G l, ∑ w₂ ∈ nbw G m, ∑ w₃ ∈ nbw G l, ∑ x : V, ∑ y : V,
        (if w₁.head? = some z ∧ w₁.getLast? = some x then wtW s w₁ else 0) *
        (if w₂.head? = some x ∧ w₂.getLast? = some y then wtW s w₂ else 0) *
        (if w₃.head? = some y ∧ w₃.getLast? = some z then wtW s w₃ else 0) := by
    have h0 : ∀ x : V,
        (∑ y : V, ∑ w₁ ∈ nbw G l, ∑ w₂ ∈ nbw G m, ∑ w₃ ∈ nbw G l,
          (if w₁.head? = some z ∧ w₁.getLast? = some x then wtW s w₁ else 0) *
          (if w₂.head? = some x ∧ w₂.getLast? = some y then wtW s w₂ else 0) *
          (if w₃.head? = some y ∧ w₃.getLast? = some z then wtW s w₃ else 0)) =
        ∑ w₁ ∈ nbw G l, ∑ w₂ ∈ nbw G m, ∑ w₃ ∈ nbw G l, ∑ y : V,
          (if w₁.head? = some z ∧ w₁.getLast? = some x then wtW s w₁ else 0) *
          (if w₂.head? = some x ∧ w₂.getLast? = some y then wtW s w₂ else 0) *
          (if w₃.head? = some y ∧ w₃.getLast? = some z then wtW s w₃ else 0) := by
      intro x
      rw [Finset.sum_comm]
      refine sum_congr rfl fun w₁ _ => ?_
      rw [Finset.sum_comm]
      refine sum_congr rfl fun w₂ _ => ?_
      rw [Finset.sum_comm]
    simp_rw [h0]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun w₁ _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun w₂ _ => ?_
    rw [Finset.sum_comm]
  rw [hL]
  refine sum_congr rfl fun w₁ hw₁ => sum_congr rfl fun w₂ hw₂ => sum_congr rfl fun w₃ _ => ?_
  have hl₁ : w₁.length = l + 1 := (SCGen.N.nbJoin_decomp_mem_nbw.1 hw₁).1
  have hl₂ : w₂.length = m + 1 := (SCGen.N.nbJoin_decomp_mem_nbw.1 hw₂).1
  rcases hx₁ : w₁.getLast? with _ | x₁
  · exfalso; have := List.getLast?_eq_none_iff.1 hx₁; subst this; simp at hl₁
  rcases hy₂ : w₂.getLast? with _ | y₂
  · exfalso; have := List.getLast?_eq_none_iff.1 hy₂; subst this; simp at hl₂
  rw [Finset.sum_eq_single x₁]
  · rw [Finset.sum_eq_single y₂]
    · by_cases h1 : w₁.head? = some z <;>
      by_cases h2 : w₂.head? = some x₁ <;>
      by_cases h3 : w₃.head? = some y₂ <;>
      by_cases h4 : w₃.getLast? = some z <;>
      simp [h1, h2, h3, h4, eq_comm]
    · intro y _ hy
      simp [Ne.symm hy]
    · intro hy; exact absurd (mem_univ y₂) hy
  · intro x _ hx
    exact sum_eq_zero fun y _ => by simp [Ne.symm hx]
  · intro hx; exact absurd (mem_univ x₁) hx

private lemma q7_term_le {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) (z : V) (l m : ℕ) :
    ∑ x : V, ∑ y : V, posUl G d 0 l z x * posUl G d 0 m x y * posUl G d 0 l z y ≤
      ∑ p ∈ range (min l m + 1), ∑ r ∈ range (min (l + m - 2 * p) l + 1),
        nbKappa d ((d : ℝ)⁻¹) p * nbKappa d ((d : ℝ)⁻¹) r *
          posUl G d 0 ((l + m - 2 * p) + l - 2 * r) z z := by
  set s := posS G d 0
  have hs0 : ∀ x y, 0 ≤ s x y := posS_nonneg G d 0
  have hsσ : ∀ x y, G.Adj x y → s x y ≤ (d : ℝ)⁻¹ := fun x y _ =>
    posS_le G d (fun _ => le_rfl) x y
  have hsym : ∀ x y, s x y = s y x := posS_symm G d 0
  set F₁ : List V → ℝ := fun ρ₁ =>
    ∑ w₃ ∈ nbw G l, if ρ₁.head? = some z ∧ ρ₁.getLast? = w₃.head? ∧ w₃.getLast? = some z
      then wtW s w₃ else 0
  have hF₁ : ∀ ρ₁, 0 ≤ F₁ ρ₁ := fun ρ₁ =>
    sum_nonneg fun w₃ _ => by split_ifs <;> [exact wtW_nonneg s hs0 w₃; exact le_rfl]
  set F₂ : List V → ℝ := fun ρ₂ =>
    if ρ₂.head? = some z ∧ ρ₂.getLast? = some z then 1 else 0
  have hF₂ : ∀ ρ₂, 0 ≤ F₂ ρ₂ := fun ρ₂ => by dsimp only [F₂]; split_ifs <;> norm_num
  have hrew1 : ∑ x : V, ∑ y : V, posUl G d 0 l z x * posUl G d 0 m x y * posUl G d 0 l z y =
      ∑ w₁ ∈ nbw G l, ∑ w₂ ∈ nbw G m,
        if w₁.getLast? = w₂.head? then wtW s w₁ * wtW s w₂ * F₁ (nbJoin w₁ w₂).1 else 0 := by
    rw [q7_triple_eq]
    refine sum_congr rfl fun w₁ hw₁ => sum_congr rfl fun w₂ hw₂ => ?_
    by_cases hj : w₁.getLast? = w₂.head?
    · obtain ⟨hhead, hlast, -⟩ := q7_nbJoin_endpoints hw₁ hw₂ hj
      rw [if_pos hj]
      dsimp only [F₁]
      rw [hhead, hlast, mul_sum]
      refine sum_congr rfl fun w₃ _ => ?_
      by_cases hc : w₁.head? = some z ∧ w₂.getLast? = w₃.head? ∧ w₃.getLast? = some z
      · obtain ⟨h1, h2, h3⟩ := hc
        simp [hj, h1, h2, h3, s]
      · have hnot : ¬ (w₁.head? = some z ∧ w₁.getLast? = w₂.head? ∧ w₂.getLast? = w₃.head? ∧
            w₃.getLast? = some z) := fun ⟨h1, _, h2, h3⟩ => hc ⟨h1, h2, h3⟩
        simp [hc, hnot]
    · rw [if_neg hj]
      exact sum_eq_zero fun w₃ _ => if_neg (fun h => hj h.2.1)
  have h1 := q7_nb_join_le_sum_min hdeg s hs0 hsσ hsym F₁ hF₁ l m
  rw [← hrew1] at h1
  refine h1.trans ?_
  refine sum_le_sum fun p _ => ?_
  set l₁ := l + m - 2 * p
  have hrew2 : ∑ ρ₁ ∈ nbw G l₁, wtW s ρ₁ * F₁ ρ₁ =
      ∑ ρ₁ ∈ nbw G l₁, ∑ w₃ ∈ nbw G l,
        if ρ₁.getLast? = w₃.head? then wtW s ρ₁ * wtW s w₃ * F₂ (nbJoin ρ₁ w₃).1 else 0 := by
    refine sum_congr rfl fun ρ₁ hρ₁ => ?_
    dsimp only [F₁]
    rw [mul_sum]
    refine sum_congr rfl fun w₃ hw₃ => ?_
    by_cases hj : ρ₁.getLast? = w₃.head?
    · obtain ⟨hhead, hlast, -⟩ := q7_nbJoin_endpoints hρ₁ hw₃ hj
      rw [if_pos hj]
      dsimp only [F₂]
      rw [hhead, hlast]
      by_cases hc : ρ₁.head? = some z ∧ w₃.getLast? = some z
      · simp [hj, hc.1, hc.2]
      · simp [hj, hc]
    · rw [if_neg hj]
      have hnot : ¬ (ρ₁.head? = some z ∧ ρ₁.getLast? = w₃.head? ∧ w₃.getLast? = some z) :=
        fun ⟨_, h2, _⟩ => hj h2
      simp [hnot]
  have h2 := q7_nb_join_le_sum_min hdeg s hs0 hsσ hsym F₂ hF₂ l₁ l
  rw [← hrew2] at h2
  have hF2eq : ∀ L : ℕ, ∑ ρ₂ ∈ nbw G L, wtW s ρ₂ * F₂ ρ₂ = posUl G d 0 L z z := by
    intro L
    unfold posUl
    rw [sum_filter]
    refine sum_congr rfl fun ρ₂ _ => ?_
    dsimp only [F₂]
    split_ifs <;> ring
  simp_rw [hF2eq] at h2
  calc nbKappa d ((d : ℝ)⁻¹) p * ∑ ρ₁ ∈ nbw G l₁, wtW s ρ₁ * F₁ ρ₁
      ≤ nbKappa d ((d : ℝ)⁻¹) p * ∑ r ∈ range (min l₁ l + 1),
          nbKappa d ((d : ℝ)⁻¹) r * posUl G d 0 (l₁ + l - 2 * r) z z :=
        mul_le_mul_of_nonneg_left h2 (nbKappa_nonneg d ((d : ℝ)⁻¹) p)
    _ = ∑ r ∈ range (min l₁ l + 1),
          nbKappa d ((d : ℝ)⁻¹) p * nbKappa d ((d : ℝ)⁻¹) r * posUl G d 0 (l₁ + l - 2 * r) z z := by
        rw [mul_sum]
        refine sum_congr rfl fun r _ => by ring

private lemma q7_range_filter_le (a b : ℕ) :
    (range (a + 1)).filter (fun i => i ≤ b) = range (min a b + 1) := by
  ext i
  simp only [mem_filter, mem_range]
  omega

private lemma q7_partial_sum_le {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (z : V) (l : ℕ)
    (hsum : Summable (fun L : ℕ => posUl G d 0 L z z))
    (hdiag : posU G d 0 z z ≤ 1 + SCPos0.posE G d z) (N : ℕ) :
    ∑ m ∈ range N, ∑ x : V, ∑ y : V,
        posUl G d 0 l z x * posUl G d 0 m x y * posUl G d 0 l z y ≤
      16 * (SCPos0.posE G d z + ((d : ℝ)⁻¹) ^ l) := by
  set κ := nbKappa d ((d : ℝ)⁻¹)
  have hκ0 : ∀ j, 0 ≤ κ j := fun j => nbKappa_nonneg d ((d : ℝ)⁻¹) j
  have hU0 : ∀ L, 0 ≤ posUl G d 0 L z z := fun L => posUl_nonneg G d 0 L z z
  set lenOf : (ℕ × ℕ) × ℕ → ℕ := fun t => (l + t.1.1 - 2 * t.1.2) + l - 2 * t.2
  set S : Finset ((ℕ × ℕ) × ℕ) :=
    ((range N ×ˢ range (l + 1)) ×ˢ range (l + 1)).filter
      (fun t => t.1.2 ≤ t.1.1 ∧ t.2 ≤ l + t.1.1 - 2 * t.1.2)
  have h1 : ∑ m ∈ range N, ∑ x : V, ∑ y : V,
        posUl G d 0 l z x * posUl G d 0 m x y * posUl G d 0 l z y ≤
      ∑ t ∈ S, κ t.1.2 * κ t.2 * posUl G d 0 (lenOf t) z z := by
    calc ∑ m ∈ range N, ∑ x : V, ∑ y : V,
          posUl G d 0 l z x * posUl G d 0 m x y * posUl G d 0 l z y
        ≤ ∑ m ∈ range N, ∑ p ∈ range (min l m + 1), ∑ r ∈ range (min (l + m - 2 * p) l + 1),
            κ p * κ r * posUl G d 0 ((l + m - 2 * p) + l - 2 * r) z z :=
          sum_le_sum fun m _ => q7_term_le hdeg z l m
      _ = ∑ t ∈ S, κ t.1.2 * κ t.2 * posUl G d 0 (lenOf t) z z := by
          rw [sum_filter, sum_product, sum_product]
          refine sum_congr rfl fun m _ => ?_
          rw [← q7_range_filter_le l m, sum_filter]
          refine sum_congr rfl fun p _ => ?_
          by_cases hpm : p ≤ m
          · rw [if_pos hpm, min_comm (l + m - 2 * p) l, ← q7_range_filter_le l (l + m - 2 * p),
              sum_filter]
            refine sum_congr rfl fun r _ => ?_
            simp [hpm, lenOf]
          · rw [if_neg hpm]
            exact (sum_eq_zero fun r _ => if_neg (fun h => hpm h.1)).symm
  refine h1.trans ?_
  rw [← sum_filter_add_sum_filter_not S (fun t => lenOf t = 0)]
  -- Piece A: empty reduced walks (`lenOf t = 0`), forcing `r = l` and `m = 2 * p`
  set S0 := S.filter (fun t => lenOf t = 0)
  have hA : ∑ t ∈ S0, κ t.1.2 * κ t.2 * posUl G d 0 (lenOf t) z z ≤ 8 * ((d : ℝ)⁻¹) ^ l := by
    have hS0_info : ∀ t ∈ S0, t.1.2 ∈ range (l + 1) ∧ t.2 = l ∧ t.1.1 = 2 * t.1.2 ∧
        lenOf t = 0 := by
      intro t ht
      simp only [S0, S, mem_filter, mem_product, mem_range] at ht
      obtain ⟨⟨⟨⟨_, hp⟩, hr⟩, hpm, hrl⟩, hlen⟩ := ht
      dsimp only [lenOf] at hlen
      refine ⟨mem_range.2 hp, by omega, by omega, hlen⟩
    have hinj0 : Set.InjOn (fun t : (ℕ × ℕ) × ℕ => t.1.2) S0 := by
      rintro ⟨⟨m₁, p₁⟩, r₁⟩ ht₁ ⟨⟨m₂, p₂⟩, r₂⟩ ht₂ hp
      obtain ⟨_, hr₁, hm₁, _⟩ := hS0_info _ ht₁
      obtain ⟨_, hr₂, hm₂, _⟩ := hS0_info _ ht₂
      dsimp only at hp hr₁ hm₁ hr₂ hm₂
      subst hp; subst hr₁; subst hr₂; subst hm₁; subst hm₂
      rfl
    have heq0 : ∀ t ∈ S0, κ t.1.2 * κ t.2 * posUl G d 0 (lenOf t) z z = κ t.1.2 * κ l := by
      intro t ht
      obtain ⟨_, hr, _, hlen⟩ := hS0_info t ht
      rw [hr, hlen, posUl_zero_len, if_pos rfl, mul_one]
    calc ∑ t ∈ S0, κ t.1.2 * κ t.2 * posUl G d 0 (lenOf t) z z
        = ∑ t ∈ S0, κ t.1.2 * κ l := sum_congr rfl heq0
      _ = ∑ p ∈ S0.image (fun t => t.1.2), κ p * κ l :=
          (Finset.sum_image (f := fun p => κ p * κ l) hinj0).symm
      _ ≤ ∑ p ∈ range (l + 1), κ p * κ l := by
          refine sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => mul_nonneg (hκ0 p) (hκ0 l))
          intro p hp
          obtain ⟨t, ht, rfl⟩ := mem_image.1 hp
          exact (hS0_info t ht).1
      _ = (∑ p ∈ range (l + 1), κ p) * κ l := by rw [← sum_mul]
      _ ≤ 4 * (2 * ((d : ℝ)⁻¹) ^ l) :=
          mul_le_mul (q7_sum_nbKappa_le hd (l + 1)) (q7_nbKappa_le hd l) (hκ0 l) (by norm_num)
      _ = 8 * ((d : ℝ)⁻¹) ^ l := by ring
  -- Piece B: nonempty reduced walks (`lenOf t ≠ 0`)
  set S1 := S.filter (fun t => ¬ lenOf t = 0)
  set φ₁ : (ℕ × ℕ) × ℕ → (ℕ × ℕ) × ℕ := fun t => ((lenOf t, t.1.2), t.2)
  set T1 : Finset ((ℕ × ℕ) × ℕ) :=
    ((range (2 * l + N + 1)).erase 0 ×ˢ range (l + 1)) ×ˢ range (l + 1)
  have hB : ∑ t ∈ S1, κ t.1.2 * κ t.2 * posUl G d 0 (lenOf t) z z ≤ 16 * SCPos0.posE G d z := by
    have hinj1 : Set.InjOn φ₁ S1 := by
      rintro ⟨⟨m₁, p₁⟩, r₁⟩ ht₁ ⟨⟨m₂, p₂⟩, r₂⟩ ht₂ hφ
      simp only [mem_coe, S1, S, mem_filter, mem_product, mem_range] at ht₁ ht₂
      obtain ⟨⟨⟨⟨_, hp₁⟩, hr₁⟩, hpm₁, hrl₁⟩, _⟩ := ht₁
      obtain ⟨⟨⟨⟨_, hp₂⟩, hr₂⟩, hpm₂, hrl₂⟩, _⟩ := ht₂
      have hlen : lenOf ((m₁, p₁), r₁) = lenOf ((m₂, p₂), r₂) := congrArg (fun u => u.1.1) hφ
      have hp : p₁ = p₂ := congrArg (fun u => u.1.2) hφ
      have hr : r₁ = r₂ := congrArg Prod.snd hφ
      dsimp only [lenOf] at hlen
      have hm : m₁ = m₂ := by omega
      subst hp; subst hr; subst hm; rfl
    have hsub1 : S1.image φ₁ ⊆ T1 := by
      intro u hu
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hu
      simp only [S1, S, mem_filter, mem_product, mem_range] at ht
      obtain ⟨⟨⟨⟨hm, hp⟩, hr⟩, hpm, hrl⟩, hne⟩ := ht
      simp only [T1, φ₁, mem_product, mem_erase, mem_range]
      refine ⟨⟨⟨hne, ?_⟩, hp⟩, hr⟩
      dsimp only [lenOf]
      omega
    have hsum_posUl : ∑ L ∈ (range (2 * l + N + 1)).erase 0, posUl G d 0 L z z ≤
        SCPos0.posE G d z := by
      have h0mem : (0 : ℕ) ∈ range (2 * l + N + 1) := mem_range.2 (by omega)
      have hsplit := Finset.add_sum_erase (range (2 * l + N + 1)) (fun L => posUl G d 0 L z z) h0mem
      have hle : ∑ L ∈ range (2 * l + N + 1), posUl G d 0 L z z ≤ posU G d 0 z z :=
        hsum.sum_le_tsum (range (2 * l + N + 1)) (fun L _ => hU0 L)
      rw [posUl_zero_len, if_pos rfl] at hsplit
      linarith
    have hfac : ∑ u ∈ T1, κ u.1.2 * κ u.2 * posUl G d 0 u.1.1 z z =
        (∑ p ∈ range (l + 1), κ p) * (∑ r ∈ range (l + 1), κ r) *
          (∑ L ∈ (range (2 * l + N + 1)).erase 0, posUl G d 0 L z z) := by
      simp only [T1, sum_product]
      rw [Finset.mul_sum]
      refine sum_congr rfl fun L _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    calc ∑ t ∈ S1, κ t.1.2 * κ t.2 * posUl G d 0 (lenOf t) z z
        = ∑ u ∈ S1.image φ₁, κ u.1.2 * κ u.2 * posUl G d 0 u.1.1 z z :=
          (Finset.sum_image (f := fun u : (ℕ × ℕ) × ℕ =>
            κ u.1.2 * κ u.2 * posUl G d 0 u.1.1 z z) hinj1).symm
      _ ≤ ∑ u ∈ T1, κ u.1.2 * κ u.2 * posUl G d 0 u.1.1 z z :=
          sum_le_sum_of_subset_of_nonneg hsub1 (fun u _ _ =>
            mul_nonneg (mul_nonneg (hκ0 u.1.2) (hκ0 u.2)) (hU0 u.1.1))
      _ = (∑ p ∈ range (l + 1), κ p) * (∑ r ∈ range (l + 1), κ r) *
            (∑ L ∈ (range (2 * l + N + 1)).erase 0, posUl G d 0 L z z) := hfac
      _ ≤ (4 * 4) * SCPos0.posE G d z := by
          have hκsum1 := q7_sum_nbKappa_le hd (l + 1)
          have hκnn : 0 ≤ ∑ p ∈ range (l + 1), κ p := sum_nonneg fun p _ => hκ0 p
          have hP : (∑ p ∈ range (l + 1), κ p) * (∑ r ∈ range (l + 1), κ r) ≤ 4 * 4 :=
            mul_le_mul hκsum1 hκsum1 hκnn (by norm_num)
          have hLnn : 0 ≤ ∑ L ∈ (range (2 * l + N + 1)).erase 0, posUl G d 0 L z z :=
            sum_nonneg fun L _ => hU0 L
          exact mul_le_mul hP hsum_posUl hLnn (by norm_num)
      _ = 16 * SCPos0.posE G d z := by ring
  have hdl0 : 0 ≤ ((d : ℝ)⁻¹) ^ l := by positivity
  linarith

/-- **[Q7-RED] PROVED** (`SCTransportBNodes.lean:33`, `proof/transport.md:107-113`). -/
theorem q7_red_proof {d : ℕ} (hd : 2 ≤ d) (hU : SCPositive.PosUStmt d) : TrBRedStmt d := by
  obtain ⟨_, _, HU⟩ := hU
  refine ⟨16, by norm_num, fun V _ _ G _ hdeg z l => ?_⟩
  obtain ⟨hsum, -, hdiag, -⟩ := HU V G hdeg 0 (fun _ => ⟨le_rfl, zero_le_one⟩)
  set T : ℕ → ℝ := fun m =>
    ∑ x : V, ∑ y : V, posUl G d 0 l z x * posUl G d 0 m x y * posUl G d 0 l z y
  have hxy : ∀ x y : V,
      Summable (fun m : ℕ => posUl G d 0 l z x * posUl G d 0 m x y * posUl G d 0 l z y) :=
    fun x y => ((hsum x y).mul_left _).mul_right _
  have hxy_tsum : ∀ x y : V,
      ∑' m : ℕ, posUl G d 0 l z x * posUl G d 0 m x y * posUl G d 0 l z y =
        posUl G d 0 l z x * posU G d 0 x y * posUl G d 0 l z y := by
    intro x y
    rw [tsum_mul_right, tsum_mul_left]
    rfl
  have hx : ∀ x : V,
      Summable (fun m : ℕ => ∑ y : V, posUl G d 0 l z x * posUl G d 0 m x y * posUl G d 0 l z y) :=
    fun x => summable_sum fun y _ => hxy x y
  have hT_eq : ∑ x : V, ∑ y : V, posUl G d 0 l z x * posU G d 0 x y * posUl G d 0 l z y =
      ∑' m : ℕ, T m := by
    dsimp only [T]
    rw [Summable.tsum_finsetSum (fun x _ => hx x)]
    refine sum_congr rfl fun x _ => ?_
    rw [Summable.tsum_finsetSum (fun y _ => hxy x y)]
    exact sum_congr rfl fun y _ => (hxy_tsum x y).symm
  have hT0 : ∀ m : ℕ, 0 ≤ T m := fun m =>
    sum_nonneg fun x _ => sum_nonneg fun y _ =>
      mul_nonneg (mul_nonneg (posUl_nonneg G d 0 l z x) (posUl_nonneg G d 0 m x y))
        (posUl_nonneg G d 0 l z y)
  rw [hT_eq]
  exact Real.tsum_le_of_sum_range_le hT0 (q7_partial_sum_le hd hdeg z l (hsum z z) (hdiag z))

end CritFPTAS.SCTransportB
