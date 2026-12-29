import CritFPTAS.PublicTableLemmas
import CritFPTAS.IntegI12

/-!
# (I14) proof DAG: joint-tuple (A2), the tube weight, the neighbourhood matrix, the Schur bound

Helper for node N-TUBE (`tube_bound`), draft node T-A2 of `I14-design.md` §5.3.  Source:
`proof/integration.md` line 3 ("a single trial satisfies `E e^{a|T|} ≤ 1+C_J`") and lines 56–57
("each factor has norm at most `1+C_a r e^{a m_i}1_{\{tuple touches P\}}` … by bounding
`2(1+m_i)(1+r)^{m_i}`. Conditional independence and (A2) bound the mean of the product of the
norms by `\exp(C_a r v(Q)^\top Jv(P))`").

* `trial_exp_le` — one trial: `E e^{a|T|} ≤ 1 + C_J`;
* `joint_exp_le`, `joint_exp_mem_le` — the `k` independent trials of a departure:
  `E e^{a ∑|T_x|} ≤ (1+C_J)^{k₀}` and `E[e^{a ∑|T_x|} ∑_x 1{v ∈ T_x}] ≤ (1+C_J)^{k₀} J(u,v)`;
* `tube_weight_le` — `2e r (1+r)^{e−1} ≤ r K_a e^{a s}` for `e = 1 + s + (d+2)`, `0 ≤ r ≤ a/2`;
* `nbr2`, `nbr2_row_le`, `nbr2_col_le` — the matrix `1{u ~ v} + #{w : u ~ w ~ v}` of `Gs P`
  (closed neighbourhoods of the arrival lie in it), with row/column sums `≤ (d+1) + (d+1)²`;
* `schur_bound` — `xᵀ K y ≤ C ‖x‖‖y‖` for a nonnegative `K` with row/column sums `≤ C`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace I14

open Finset

section Trials

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (𝔗 : PublicTable V d)

/-- **One trial** (integration.md line 3): `E e^{a|T|} ≤ 1 + C_J`. -/
theorem trial_exp_le {a CJ : ℝ} {J : V → V → ℝ} (hJ : RowColBounded J CJ) (hA2 : 𝔗.A2 a J)
    (x : Fin 𝔗.k) (t : ℕ) (p : Option V) (c : V) (ℓ : Letter d) :
    ∑ T ∈ 𝔗.supp x t p c ℓ, (𝔗.law x t p c ℓ T : ℝ) * Real.exp (a * T.length) ≤ 1 + CJ := by
  have hlaw : ∀ T, (0 : ℝ) ≤ 𝔗.law x t p c ℓ T := fun T => by exact_mod_cast 𝔗.law_nonneg _ _ _ _ _ _
  have hpt : ∀ T : List V, Real.exp (a * T.length) ≤
      1 + ∑ v, Real.exp (a * T.length) * (if v ∈ T then 1 else 0) := by
    intro T
    rcases T with _ | ⟨b, T⟩
    · simp
    · have h1 : Real.exp (a * (b :: T).length) ≤
          ∑ v, Real.exp (a * (b :: T).length) * (if v ∈ b :: T then 1 else 0) := by
        refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun v =>
          Real.exp (a * (b :: T).length) * (if v ∈ b :: T then 1 else 0))
          (fun v _ => by positivity) (Finset.mem_univ b))
        simp
      linarith
  have hsum1 : ∑ T ∈ 𝔗.supp x t p c ℓ, (𝔗.law x t p c ℓ T : ℝ) = 1 := by
    exact_mod_cast 𝔗.law_sum x t p c ℓ
  calc ∑ T ∈ 𝔗.supp x t p c ℓ, (𝔗.law x t p c ℓ T : ℝ) * Real.exp (a * T.length)
      ≤ ∑ T ∈ 𝔗.supp x t p c ℓ, (𝔗.law x t p c ℓ T : ℝ) *
          (1 + ∑ v, Real.exp (a * T.length) * (if v ∈ T then 1 else 0)) :=
        Finset.sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (hpt T) (hlaw T)
    _ = 1 + ∑ v, ∑ T ∈ 𝔗.supp x t p c ℓ,
          (𝔗.law x t p c ℓ T : ℝ) * Real.exp (a * T.length) * (if v ∈ T then 1 else 0) := by
        simp only [mul_add, mul_one, Finset.sum_add_distrib, hsum1, Finset.mul_sum]
        rw [Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun T _ => by ring
    _ ≤ 1 + ∑ v, J c v := by
        refine add_le_add le_rfl (Finset.sum_le_sum fun v _ => ?_)
        refine le_trans ?_ (hA2 t p c ℓ v)
        exact Finset.single_le_sum (f := fun i => ∑ T ∈ 𝔗.supp i t p c ℓ,
          (𝔗.law i t p c ℓ T : ℝ) * Real.exp (a * T.length) * (if v ∈ T then 1 else 0))
          (fun i _ => Finset.sum_nonneg fun T _ => by
            have := (show (0 : ℝ) ≤ 𝔗.law i t p c ℓ T from
              by exact_mod_cast 𝔗.law_nonneg _ _ _ _ _ _)
            positivity) (Finset.mem_univ x)
    _ ≤ 1 + CJ := add_le_add le_rfl (hJ.2.1 c)

theorem one_le_trial_exp (x : Fin 𝔗.k) (t : ℕ) (p : Option V) (c : V) (ℓ : Letter d) {a : ℝ}
    (ha : 0 ≤ a) :
    1 ≤ ∑ T ∈ 𝔗.supp x t p c ℓ, (𝔗.law x t p c ℓ T : ℝ) * Real.exp (a * T.length) := by
  have hsum1 : ∑ T ∈ 𝔗.supp x t p c ℓ, (𝔗.law x t p c ℓ T : ℝ) = 1 := by
    exact_mod_cast 𝔗.law_sum x t p c ℓ
  rw [← hsum1]
  refine Finset.sum_le_sum fun T _ => ?_
  have h0 : (0 : ℝ) ≤ 𝔗.law x t p c ℓ T := by exact_mod_cast 𝔗.law_nonneg _ _ _ _ _ _
  have h1 : 1 ≤ Real.exp (a * T.length) := Real.one_le_exp (by positivity)
  nlinarith

/-- **Joint tuple, exponential moment**: `E e^{a ∑_x |T_x|} ≤ (1+C_J)^{k₀}` for `k ≤ k₀` trials. -/
theorem joint_exp_le {a CJ : ℝ} {k₀ : ℕ} (hCJ : 0 ≤ CJ) {J : V → V → ℝ}
    (hJ : RowColBounded J CJ) (hA2 : 𝔗.A2 a J) (hk : 𝔗.k ≤ k₀) (t : ℕ) (p : Option V) (c : V)
    (ℓ : Letter d) :
    ∑ T ∈ Fintype.piFinset (fun x => 𝔗.supp x t p c ℓ),
      (∏ x, (𝔗.law x t p c ℓ (T x) : ℝ)) * Real.exp (a * ∑ x, ((T x).length : ℝ)) ≤
        (1 + CJ) ^ k₀ := by
  have heq : ∀ T : Fin 𝔗.k → List V, (∏ x, (𝔗.law x t p c ℓ (T x) : ℝ)) *
      Real.exp (a * ∑ x, ((T x).length : ℝ)) =
      ∏ x, ((𝔗.law x t p c ℓ (T x) : ℝ) * Real.exp (a * (T x).length)) := by
    intro T
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  simp only [heq]
  rw [← Finset.prod_univ_sum (fun x => 𝔗.supp x t p c ℓ)
    (fun x T => (𝔗.law x t p c ℓ T : ℝ) * Real.exp (a * T.length))]
  calc ∏ x, ∑ T ∈ 𝔗.supp x t p c ℓ, (𝔗.law x t p c ℓ T : ℝ) * Real.exp (a * T.length)
      ≤ ∏ _x : Fin 𝔗.k, (1 + CJ) :=
        Finset.prod_le_prod₀ (fun x _ => Finset.sum_nonneg fun T _ => by
          have := (show (0 : ℝ) ≤ 𝔗.law x t p c ℓ T from
            by exact_mod_cast 𝔗.law_nonneg _ _ _ _ _ _)
          positivity) (fun x _ => trial_exp_le 𝔗 hJ hA2 x t p c ℓ)
    _ = (1 + CJ) ^ 𝔗.k := by simp
    _ ≤ (1 + CJ) ^ k₀ := pow_le_pow_right₀ (by linarith) hk

/-- **Joint tuple (A2)**: `E[e^{a ∑_x |T_x|} ∑_x 1{v ∈ T_x}] ≤ (1+C_J)^{k₀} J(c, v)`. -/
theorem joint_exp_mem_le {a CJ : ℝ} {k₀ : ℕ} (ha : 0 ≤ a) (hCJ : 0 ≤ CJ) {J : V → V → ℝ}
    (hJ : RowColBounded J CJ) (hA2 : 𝔗.A2 a J) (hk : 𝔗.k ≤ k₀) (t : ℕ) (p : Option V) (c : V)
    (ℓ : Letter d) (v : V) :
    ∑ T ∈ Fintype.piFinset (fun x => 𝔗.supp x t p c ℓ),
      (∏ x, (𝔗.law x t p c ℓ (T x) : ℝ)) * Real.exp (a * ∑ x, ((T x).length : ℝ)) *
        (∑ x, if v ∈ T x then (1 : ℝ) else 0) ≤ (1 + CJ) ^ k₀ * J c v := by
  set f : Fin 𝔗.k → List V → ℝ := fun x T => (𝔗.law x t p c ℓ T : ℝ) * Real.exp (a * T.length)
    with hf
  have hf0 : ∀ x T, 0 ≤ f x T := fun x T => by
    have := (show (0 : ℝ) ≤ 𝔗.law x t p c ℓ T from by exact_mod_cast 𝔗.law_nonneg _ _ _ _ _ _)
    simp only [hf]; positivity
  have heq : ∀ T : Fin 𝔗.k → List V, (∏ x, (𝔗.law x t p c ℓ (T x) : ℝ)) *
      Real.exp (a * ∑ x, ((T x).length : ℝ)) * (∑ x, if v ∈ T x then (1 : ℝ) else 0) =
      ∑ y, ∏ x, (f x (T x) * (if x = y then (if v ∈ T x then 1 else 0) else 1)) := by
    intro T
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ y, if_pos (Finset.mem_univ _)]
    congr 1
    simp only [hf]
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  simp only [heq]
  rw [Finset.sum_comm]
  have hy : ∀ y : Fin 𝔗.k, ∑ T ∈ Fintype.piFinset (fun x => 𝔗.supp x t p c ℓ),
      ∏ x, (f x (T x) * (if x = y then (if v ∈ T x then 1 else 0) else 1)) ≤
      (1 + CJ) ^ k₀ * ∑ T ∈ 𝔗.supp y t p c ℓ, f y T * (if v ∈ T then 1 else 0) := by
    intro y
    rw [← Finset.prod_univ_sum (fun x => 𝔗.supp x t p c ℓ)
      (fun x T => f x T * (if x = y then (if v ∈ T then 1 else 0) else 1)),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ y)]
    have hyy : ∀ j : List V, (f y j * if y = y then (if v ∈ j then (1 : ℝ) else 0) else 1) =
        f y j * (if v ∈ j then 1 else 0) := fun j => by rw [if_pos rfl]
    simp only [hyy]
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun T _ =>
      mul_nonneg (hf0 y T) (by split_ifs <;> norm_num))
    calc ∏ x ∈ Finset.univ.erase y, ∑ T ∈ 𝔗.supp x t p c ℓ,
          f x T * (if x = y then (if v ∈ T then 1 else 0) else 1)
        ≤ ∏ _x ∈ Finset.univ.erase y, (1 + CJ) := by
          refine Finset.prod_le_prod₀ (fun x _ => Finset.sum_nonneg fun T _ =>
            mul_nonneg (hf0 x T) (by split_ifs <;> norm_num)) (fun x hx => ?_)
          have hxy : x ≠ y := (Finset.mem_erase.1 hx).1
          simp only [if_neg hxy, mul_one, hf]
          exact trial_exp_le 𝔗 hJ hA2 x t p c ℓ
      _ = (1 + CJ) ^ (Finset.univ.erase y).card := by rw [Finset.prod_const]
      _ ≤ (1 + CJ) ^ k₀ := by
          refine pow_le_pow_right₀ (by linarith) ?_
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          omega
  calc ∑ y, ∑ T ∈ Fintype.piFinset (fun x => 𝔗.supp x t p c ℓ),
        ∏ x, (f x (T x) * (if x = y then (if v ∈ T x then 1 else 0) else 1))
      ≤ ∑ y, (1 + CJ) ^ k₀ * ∑ T ∈ 𝔗.supp y t p c ℓ, f y T * (if v ∈ T then 1 else 0) :=
        Finset.sum_le_sum fun y _ => hy y
    _ = (1 + CJ) ^ k₀ * ∑ y, ∑ T ∈ 𝔗.supp y t p c ℓ,
          (𝔗.law y t p c ℓ T : ℝ) * Real.exp (a * T.length) * (if v ∈ T then 1 else 0) := by
        rw [Finset.mul_sum]
    _ ≤ (1 + CJ) ^ k₀ * J c v :=
        mul_le_mul_of_nonneg_left (hA2 t p c ℓ v) (pow_nonneg (by linarith) _)

end Trials

/-! ## The tube weight -/

/-- The constant `K_a = 2(d+3)(1+2/a) e^{a(d+2)/2}` of the tube weight. -/
noncomputable def tubeK (d : ℕ) (a : ℝ) : ℝ :=
  2 * ((d : ℝ) + 3) * (1 + 2 / a) * Real.exp (a * ((d : ℝ) + 2) / 2)

theorem tubeK_pos (d : ℕ) {a : ℝ} (ha : 0 < a) : 0 < tubeK d a := by
  unfold tubeK; positivity

/-- **The tube weight** (integration.md line 57, "by bounding `2(1+m_i)(1+r)^{m_i}`"): for the
exponent `e = 1 + s + (d + 2)` and `0 ≤ r ≤ a/2`, `2 e r (1+r)^{e−1} ≤ r K_a e^{a s}`. -/
theorem tube_weight_le (d s : ℕ) {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (hra : r ≤ a / 2) :
    2 * ((1 + s + (d + 2) : ℕ) : ℝ) * r * (1 + r) ^ (1 + s + (d + 2) - 1) ≤
      r * tubeK d a * Real.exp (a * s) := by
  have he1 : 1 + s + (d + 2) - 1 = s + (d + 2) := by omega
  rw [he1]
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  -- `(1+r)^{s+d+2} ≤ e^{(a/2)(s+d+2)}`
  have h1 : (1 + r) ^ (s + (d + 2)) ≤ Real.exp (a / 2 * ((s : ℝ) + d + 2)) := by
    calc (1 + r) ^ (s + (d + 2)) ≤ (Real.exp r) ^ (s + (d + 2)) := by
          refine pow_le_pow_left₀ (by linarith) ?_ _
          have := Real.add_one_le_exp r; linarith
      _ = Real.exp (r * ((s : ℝ) + d + 2)) := by
          rw [← Real.exp_nat_mul]; push_cast; ring_nf
      _ ≤ Real.exp (a / 2 * ((s : ℝ) + d + 2)) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hra (by positivity))
  -- `1 + s ≤ (1 + 2/a) e^{a s/2}`
  have h2 : 1 + (s : ℝ) ≤ (1 + 2 / a) * Real.exp (a * s / 2) := by
    have hx := Real.add_one_le_exp (a * s / 2)
    have hE : 1 ≤ Real.exp (a * s / 2) := Real.one_le_exp (by positivity)
    have : (s : ℝ) ≤ 2 / a * Real.exp (a * s / 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ha]
      nlinarith
    nlinarith
  have h3 : ((1 + s + (d + 2) : ℕ) : ℝ) ≤ ((d : ℝ) + 3) * (1 + s) := by
    push_cast; nlinarith
  have hexp : Real.exp (a * s / 2) * Real.exp (a / 2 * ((s : ℝ) + d + 2)) =
      Real.exp (a * ((d : ℝ) + 2) / 2) * Real.exp (a * s) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  calc 2 * ((1 + s + (d + 2) : ℕ) : ℝ) * r * (1 + r) ^ (s + (d + 2))
      ≤ 2 * (((d : ℝ) + 3) * ((1 + 2 / a) * Real.exp (a * s / 2))) * r *
          Real.exp (a / 2 * ((s : ℝ) + d + 2)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (h3.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) (by norm_num)) hr) h1
          (by positivity) (by positivity)
    _ = r * tubeK d a * Real.exp (a * s) := by
        unfold tubeK
        rw [show 2 * (((d : ℝ) + 3) * ((1 + 2 / a) * Real.exp (a * s / 2))) * r *
            Real.exp (a / 2 * ((s : ℝ) + d + 2)) = 2 * ((d : ℝ) + 3) * (1 + 2 / a) * r *
            (Real.exp (a * s / 2) * Real.exp (a / 2 * ((s : ℝ) + d + 2))) by ring, hexp]
        ring

/-! ## The neighbourhood matrix of `Gs P` and the Schur bound -/

section Nbr

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

open Classical in
/-- `nbr2 u v = 1{u ~ v} + #{w : u ~ w ~ v}` in `Gs P`. -/
noncomputable def nbr2 (u v : V) : ℝ :=
  (if (I12.Gs P).Adj u v then 1 else 0) +
    ((Finset.univ.filter fun w => (I12.Gs P).Adj u w ∧ (I12.Gs P).Adj w v).card : ℝ)

theorem nbr2_nonneg (u v : V) : 0 ≤ nbr2 P u v := by
  unfold nbr2; split_ifs <;> positivity

open Classical in
theorem nbr2_symm (u v : V) : nbr2 P u v = nbr2 P v u := by
  unfold nbr2
  congr 1
  · by_cases h : (I12.Gs P).Adj u v
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (fun h' => h h'.symm)]
  · congr 2
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, (I12.Gs P).adj_comm]
    tauto

open Classical in
/-- The closed neighbourhood of an arrival `u` of `c` lies in `nbr2 c`. -/
theorem le_nbr2 {c u v : V} (hcu : (I12.Gs P).Adj c u) (hv : v = u ∨ (I12.Gs P).Adj u v) :
    1 ≤ nbr2 P c v := by
  unfold nbr2
  rcases hv with rfl | hv
  · rw [if_pos hcu]
    have : (0 : ℝ) ≤ ((Finset.univ.filter fun w => (I12.Gs P).Adj c w ∧
        (I12.Gs P).Adj w v).card : ℝ) := Nat.cast_nonneg _
    linarith
  · have hpos : 1 ≤ (Finset.univ.filter fun w => (I12.Gs P).Adj c w ∧ (I12.Gs P).Adj w v).card :=
      Finset.card_pos.2 ⟨u, by simp [hcu, hv]⟩
    have : (1 : ℝ) ≤ ((Finset.univ.filter fun w => (I12.Gs P).Adj c w ∧
        (I12.Gs P).Adj w v).card : ℝ) := by exact_mod_cast hpos
    split_ifs <;> linarith

open Classical in
theorem nbr2_row_le (u : V) : ∑ v, nbr2 P u v ≤ ((d : ℝ) + 1) + ((d : ℝ) + 1) ^ 2 := by
  have hdeg : ∀ x : V, ((Finset.univ.filter fun v => (I12.Gs P).Adj x v).card : ℝ) ≤ d + 1 := by
    intro x
    have h := I12.Gs_degree_le P x
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at h
    have : (Finset.univ.filter fun v => (I12.Gs P).Adj x v) = (I12.Gs P).neighborFinset x := by
      ext v; simp
    rw [this]; exact_mod_cast h
  unfold nbr2
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => (I12.Gs P).Adj u v)]
    simp only [Finset.sum_ite, Finset.sum_const, Finset.filter_filter]
    simp only [nsmul_eq_mul, mul_one, mul_zero, add_zero]
    have : (Finset.univ.filter fun v => (I12.Gs P).Adj u v ∧ (I12.Gs P).Adj u v) =
        Finset.univ.filter fun v => (I12.Gs P).Adj u v := by
      ext v; simp
    rw [this]
    have h0 : ((Finset.filter (fun v => ¬ (I12.Gs P).Adj u v)
        (Finset.univ.filter fun v => (I12.Gs P).Adj u v)).card : ℝ) = 0 := by
      rw [Finset.filter_filter]; simp
    simp only [Finset.filter_filter] at h0 ⊢
    have h1 : (Finset.univ.filter fun v => ¬ (I12.Gs P).Adj u v ∧ (I12.Gs P).Adj u v) = ∅ := by
      ext v; simp
    rw [h1]
    simp only [Finset.card_empty, Nat.cast_zero, add_zero]
    exact hdeg u
  · have hcnt : ∀ v, ((Finset.univ.filter fun w => (I12.Gs P).Adj u w ∧
        (I12.Gs P).Adj w v).card : ℝ) = ∑ w ∈ Finset.univ.filter (fun w => (I12.Gs P).Adj u w),
          (if (I12.Gs P).Adj w v then 1 else 0) := by
      intro v
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        mul_one, Finset.filter_filter]
    simp only [hcnt]
    rw [Finset.sum_comm]
    calc ∑ w ∈ Finset.univ.filter (fun w => (I12.Gs P).Adj u w), ∑ v,
          (if (I12.Gs P).Adj w v then (1 : ℝ) else 0)
        ≤ ∑ _w ∈ Finset.univ.filter (fun w => (I12.Gs P).Adj u w), ((d : ℝ) + 1) := by
          refine Finset.sum_le_sum fun w _ => ?_
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            mul_one]
          exact hdeg w
      _ = ((Finset.univ.filter fun w => (I12.Gs P).Adj u w).card : ℝ) * ((d : ℝ) + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((d : ℝ) + 1) * ((d : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right (hdeg u) (by positivity)
      _ = ((d : ℝ) + 1) ^ 2 := by ring

theorem nbr2_col_le (v : V) : ∑ u, nbr2 P u v ≤ ((d : ℝ) + 1) + ((d : ℝ) + 1) ^ 2 := by
  simp only [nbr2_symm P _ v]
  exact nbr2_row_le P v

end Nbr

/-- **Schur bound**: a nonnegative matrix with row and column sums `≤ C` has
`xᵀ K y ≤ C ‖x‖₂ ‖y‖₂` (the `κ` of (I13)). -/
theorem schur_bound {V : Type*} [Fintype V] (K : V → V → ℝ) (C : ℝ) (hK : ∀ u v, 0 ≤ K u v)
    (hrow : ∀ u, ∑ v, K u v ≤ C) (hcol : ∀ v, ∑ u, K u v ≤ C) (x y : V → ℝ)
    (hx : ∀ w, 0 ≤ x w) (hy : ∀ w, 0 ≤ y w) :
    ∑ u, ∑ v, x u * K u v * y v ≤ C * Real.sqrt (∑ w, x w ^ 2) * Real.sqrt (∑ w, y w ^ 2) := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨u₀⟩⟩
  · simp
  have hC : 0 ≤ C := le_trans (Finset.sum_nonneg fun v _ => hK u₀ v) (hrow u₀)
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ ×ˢ Finset.univ)
    (fun uv : V × V => x uv.1 * Real.sqrt (K uv.1 uv.2))
    (fun uv : V × V => Real.sqrt (K uv.1 uv.2) * y uv.2)
  have hL : ∑ uv ∈ (Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V),
      x uv.1 * Real.sqrt (K uv.1 uv.2) * (Real.sqrt (K uv.1 uv.2) * y uv.2) =
      ∑ u, ∑ v, x u * K u v * y v := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    have := Real.mul_self_sqrt (hK u v)
    calc x u * Real.sqrt (K u v) * (Real.sqrt (K u v) * y v) =
        x u * (Real.sqrt (K u v) * Real.sqrt (K u v)) * y v := by ring
      _ = x u * K u v * y v := by rw [this]
  have hX : ∑ uv ∈ (Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V),
      (x uv.1 * Real.sqrt (K uv.1 uv.2)) ^ 2 ≤ C * ∑ w, x w ^ 2 := by
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    calc ∑ v, (x u * Real.sqrt (K u v)) ^ 2 = x u ^ 2 * ∑ v, K u v := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [mul_pow, Real.sq_sqrt (hK u v)]
      _ ≤ x u ^ 2 * C := mul_le_mul_of_nonneg_left (hrow u) (sq_nonneg _)
      _ = C * x u ^ 2 := by ring
  have hY : ∑ uv ∈ (Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V),
      (Real.sqrt (K uv.1 uv.2) * y uv.2) ^ 2 ≤ C * ∑ w, y w ^ 2 := by
    rw [Finset.sum_product, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    calc ∑ u, (Real.sqrt (K u v) * y v) ^ 2 = y v ^ 2 * ∑ u, K u v := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [mul_pow, Real.sq_sqrt (hK u v)]; ring
      _ ≤ y v ^ 2 * C := mul_le_mul_of_nonneg_left (hcol v) (sq_nonneg _)
      _ = C * y v ^ 2 := by ring
  rw [hL] at h2
  have hsx : 0 ≤ ∑ w, x w ^ 2 := Finset.sum_nonneg fun w _ => sq_nonneg _
  have hsy : 0 ≤ ∑ w, y w ^ 2 := Finset.sum_nonneg fun w _ => sq_nonneg _
  have hlhs : 0 ≤ ∑ u, ∑ v, x u * K u v * y v :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
      mul_nonneg (mul_nonneg (hx u) (hK u v)) (hy v)
  have hsq : (∑ u, ∑ v, x u * K u v * y v) ^ 2 ≤
      (C * Real.sqrt (∑ w, x w ^ 2) * Real.sqrt (∑ w, y w ^ 2)) ^ 2 := by
    calc (∑ u, ∑ v, x u * K u v * y v) ^ 2 ≤ (C * ∑ w, x w ^ 2) * (C * ∑ w, y w ^ 2) :=
          h2.trans (mul_le_mul hX hY (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (mul_nonneg hC hsx))
      _ = (C * Real.sqrt (∑ w, x w ^ 2) * Real.sqrt (∑ w, y w ^ 2)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hsx, Real.sq_sqrt hsy]; ring
  exact (pow_le_pow_iff_left₀ hlhs (by positivity) two_ne_zero).1 hsq

end I14
end CritFPTAS
