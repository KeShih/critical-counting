import CritFPTAS.AngularContraction
import Mathlib.Analysis.MeanInequalities

/-!
# The powered critical contraction (C5), with an explicit exponent above two

Source: `proof/clocks.md` (C5): there is `p_* > 2` with `E_i (d√(p p_i))^{p_*} ≤ 1` off the initial
row; and the extension Lemma C5⁺ (reviewer W-N) to child occupancies above the critical range with an
untilted parent `λ ≤ λ_c`. The source proves (C5) by Taylor expansion and compactness; here the proof
is explicit: with `x_i = w_i² = d² P p_i` and `b = 2 + 2s`,
`E x^{1+s} ≤ 1 - (1+s) D + s K E(x-1)²` by `rpow_one_add_le`, the deficit `D ≥ κ ‖p - 1/d‖²` is
`angular_contraction`, and `E(x-1)² ≤ M ‖p - 1/d‖²` is a Lipschitz bound; take `s = min(1, κ/(K M))`.
Children may range over `[0, p̄]` for any fixed `p̄ < 1` (this covers the tilted children of
positive.md (F4)); the parent activity must be at most `λ_c`.
-/

namespace CritFPTAS

/-- The parent occupancy `P = λ/(∏(1-p_i)⁻¹ + λ)` at activity `lam`. -/
noncomputable def parentOcc (lam : ℝ) {d : ℕ} (p : Fin d → ℝ) : ℝ :=
  lam / ((∏ i, (1 - p i)⁻¹) + lam)

/-- Scalar inequality: `x^{1+s} ≤ x + s(x-1) + s(1+X²)(x-1)²` for `0 ≤ x ≤ X`, `1 ≤ X`, `0 ≤ s ≤ 1`. -/
theorem rpow_one_add_le {x X s : ℝ} (hx0 : 0 ≤ x) (hxX : x ≤ X) (hX : 1 ≤ X) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) :
    x ^ (1 + s) ≤ x + s * (x - 1) + s * (1 + X ^ 2) * (x - 1) ^ 2 := by
  -- weighted AM-GM: x^{1+s} = x^{1-s} (x²)^s ≤ (1-s) x + s x² = x + s(x-1) + s(x-1)²
  rcases eq_or_lt_of_le hx0 with h | h
  · subst h
    rw [Real.zero_rpow (by linarith)]
    nlinarith [sq_nonneg X]
  · have hamgm := Real.geom_mean_le_arith_mean2_weighted (by linarith : (0 : ℝ) ≤ 1 - s) hs0 hx0
      (sq_nonneg x) (by ring : (1 - s) + s = 1)
    have hpow : x ^ (1 - s) * (x ^ 2) ^ s = x ^ (1 + s) := by
      rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx0, ← Real.rpow_add h]
      congr 1; push_cast; ring
    rw [hpow] at hamgm
    have hsq : 0 ≤ s * X ^ 2 * (x - 1) ^ 2 := by positivity
    nlinarith

/-- Product difference: `|∏a - ∏b| ≤ A^{|s|} ∑|a_i - b_i|` for entries in `[0, A]`, `A ≥ 1`. -/
private lemma pc_prod_sub_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (a b : ι → ℝ) {A : ℝ}
    (hA : 1 ≤ A) (ha0 : ∀ i ∈ s, 0 ≤ a i) (haA : ∀ i ∈ s, a i ≤ A) (hb0 : ∀ i ∈ s, 0 ≤ b i)
    (hbA : ∀ i ∈ s, b i ≤ A) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ A ^ s.card * ∑ i ∈ s, |a i - b i| := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    have ih' := ih (fun i hi => ha0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => haA i (Finset.mem_insert_of_mem hi)) (fun i hi => hb0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hbA i (Finset.mem_insert_of_mem hi))
    have haj0 := ha0 j (Finset.mem_insert_self j s)
    have hajA := haA j (Finset.mem_insert_self j s)
    have hbprod0 : 0 ≤ ∏ i ∈ s, b i := Finset.prod_nonneg fun i hi => hb0 i (Finset.mem_insert_of_mem hi)
    have hbprodA : ∏ i ∈ s, b i ≤ A ^ s.card := by
      calc ∏ i ∈ s, b i ≤ ∏ _i ∈ s, A :=
            Finset.prod_le_prod₀ (fun i hi => hb0 i (Finset.mem_insert_of_mem hi))
              (fun i hi => hbA i (Finset.mem_insert_of_mem hi))
        _ = A ^ s.card := by simp
    have hsum0 : 0 ≤ ∑ i ∈ s, |a i - b i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    have hApow : 1 ≤ A ^ s.card := one_le_pow₀ hA
    have key : a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i =
        a j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a j - b j) * ∏ i ∈ s, b i := by ring
    rw [key]
    calc |a j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a j - b j) * ∏ i ∈ s, b i|
        ≤ |a j| * |∏ i ∈ s, a i - ∏ i ∈ s, b i| + |a j - b j| * |∏ i ∈ s, b i| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ A * (A ^ s.card * ∑ i ∈ s, |a i - b i|) + |a j - b j| * A ^ s.card := by
          rw [abs_of_nonneg haj0, abs_of_nonneg hbprod0]
          gcongr
      _ ≤ A ^ (s.card + 1) * (|a j - b j| + ∑ i ∈ s, |a i - b i|) := by
          rw [pow_succ]
          nlinarith [abs_nonneg (a j - b j), mul_le_mul_of_nonneg_left hA (abs_nonneg (a j - b j)),
            mul_nonneg (sub_nonneg.2 hA) (mul_nonneg (le_trans zero_le_one hApow) (abs_nonneg (a j - b j)))]

/-- Lipschitz bound at the critical activity: `(d² P p_i - 1)² ≤ M ∑_j (p_j - 1/d)²` on `[0, p̄]^d`,
with `M` depending only on `d` and `p̄`. (At `λ < λ_c` this fails at `p = 1/d`, where `x_i ≠ 1`;
smaller activities are handled by monotonicity in `powered_contraction`.) -/
theorem sq_weight_sub_one_le {d : ℕ} (hd : 2 ≤ d) {pbar : ℝ} (hp0 : 0 ≤ pbar) (hp1 : pbar < 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p : Fin d → ℝ, (∀ i, 0 ≤ p i) → (∀ i, p i ≤ pbar) → ∀ i,
        ((d : ℝ) ^ 2 * parentOcc (lamc d) p * p i - 1) ^ 2 ≤ M * ∑ j, (p j - 1 / d) ^ 2 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hd1 : (0 : ℝ) < d - 1 := by linarith
  have hlam := lamc_pos hd
  set lam := lamc d with hlamdef
  set A : ℝ := max (1 / (1 - pbar)) ((d : ℝ) / (d - 1)) with hAdef
  have hdd1 : (1 : ℝ) ≤ (d : ℝ) / (d - 1) := by rw [le_div_iff₀ hd1]; linarith
  have hA1 : 1 ≤ A := le_trans hdd1 (le_max_right _ _)
  refine ⟨2 * (d : ℝ) ^ 5 * lam ^ 2 * A ^ (2 * d + 4) + 2 * (d : ℝ) ^ 2, by positivity, ?_⟩
  intro p hp0 hpb i
  have hp1 : ∀ j, p j < 1 := fun j => lt_of_le_of_lt (hpb j) hp1
  have hbval : (1 - 1 / (d : ℝ))⁻¹ = (d : ℝ) / (d - 1) := by field_simp
  -- entries in [1, A]
  have ha : ∀ j, 1 ≤ (1 - p j)⁻¹ ∧ (1 - p j)⁻¹ ≤ A := by
    intro j
    have h1 : 0 < 1 - p j := by linarith [hp1 j]
    refine ⟨?_, le_trans ?_ (le_max_left _ _)⟩
    · rw [le_inv_comm₀ one_pos h1]; simp; linarith [hp0 j]
    · rw [one_div]; apply inv_anti₀ (by linarith) (by linarith [hpb j])
  have hb : 1 ≤ (1 - 1 / (d : ℝ))⁻¹ ∧ (1 - 1 / (d : ℝ))⁻¹ ≤ A := by
    rw [hbval]; exact ⟨hdd1, le_max_right _ _⟩
  have hab : ∀ j, |(1 - p j)⁻¹ - (1 - 1 / (d : ℝ))⁻¹| ≤ A ^ 2 * |p j - 1 / d| := by
    intro j
    have h1 : 0 < 1 - p j := by linarith [hp1 j]
    have h2 : (0 : ℝ) < 1 - 1 / d := by rw [sub_pos, div_lt_one hdpos]; linarith
    have heq : (1 - p j)⁻¹ - (1 - 1 / (d : ℝ))⁻¹ = (1 - p j)⁻¹ * (1 - 1 / (d : ℝ))⁻¹ * (p j - 1 / d) := by
      field_simp; ring
    rw [heq, abs_mul, abs_mul, abs_of_pos (inv_pos.2 h1), abs_of_pos (inv_pos.2 h2), sq]
    gcongr
    · exact (ha j).2
    · exact hb.2
  -- products
  set U := ∏ j, (1 - p j)⁻¹ with hU
  set U0 := ∏ _j : Fin d, (1 - 1 / (d : ℝ))⁻¹ with hU0
  have hUdiff : |U - U0| ≤ A ^ d * (A ^ 2 * ∑ j, |p j - 1 / d|) := by
    have := pc_prod_sub_le Finset.univ (fun j => (1 - p j)⁻¹) (fun _ => (1 - 1 / (d : ℝ))⁻¹) hA1
      (fun j _ => le_trans zero_le_one (ha j).1) (fun j _ => (ha j).2)
      (fun _ _ => le_trans zero_le_one hb.1) (fun _ _ => hb.2)
    rw [Finset.card_univ, Fintype.card_fin] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hab j
  have hUge : 1 ≤ U := by
    calc (1 : ℝ) = ∏ _j : Fin d, (1 : ℝ) := by simp
      _ ≤ U := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun j _ => (ha j).1)
  have hU0ge : 1 ≤ U0 := by
    calc (1 : ℝ) = ∏ _j : Fin d, (1 : ℝ) := by simp
      _ ≤ U0 := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun _ _ => hb.1)
  -- fixed point: lam/(U0 + lam) = 1/d
  have hfix : lam / (U0 + lam) = 1 / d := by
    have hU0v : U0 = ((d : ℝ) / (d - 1)) ^ d := by
      rw [hU0, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hbval]
    rw [hU0v, hlamdef]
    simp only [lamc]
    rw [div_pow, pow_succ]
    field_simp
    ring
  have hP : |parentOcc lam p - 1 / d| ≤ lam * |U - U0| := by
    rw [← hfix]
    simp only [parentOcc]
    rw [← hU]
    have h1 : 1 ≤ U + lam := by linarith
    have h2 : 1 ≤ U0 + lam := by linarith
    have hden : 1 ≤ (U + lam) * (U0 + lam) := by
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
    have heq : lam / (U + lam) - lam / (U0 + lam) = lam * (U0 - U) / ((U + lam) * (U0 + lam)) := by
      field_simp; ring
    rw [heq, abs_div, abs_mul, abs_of_pos hlam, abs_sub_comm,
      abs_of_pos (lt_of_lt_of_le one_pos hden)]
    exact div_le_of_le_mul₀ (by positivity) (by positivity)
      (le_mul_of_one_le_right (by positivity) hden)
  -- x_i - 1 = d²(P - 1/d) p_i + d (p_i - 1/d)
  have hxi : (d : ℝ) ^ 2 * parentOcc lam p * p i - 1 =
      (d : ℝ) ^ 2 * (parentOcc lam p - 1 / d) * p i + d * (p i - 1 / d) := by
    field_simp; ring
  have hpi1 : p i ≤ 1 := (hp1 i).le
  have hS : (∑ j, |p j - 1 / d|) ^ 2 ≤ d * ∑ j, (p j - 1 / d) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => |p j - 1 / d|)
    simpa [Finset.card_univ, sq_abs] using this
  have hδi : (p i - 1 / d) ^ 2 ≤ ∑ j, (p j - 1 / d) ^ 2 :=
    Finset.single_le_sum (f := fun j => (p j - 1 / d) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hterm1 : |(d : ℝ) ^ 2 * (parentOcc lam p - 1 / d) * p i| ≤
      (d : ℝ) ^ 2 * (lam * (A ^ (d + 2) * ∑ j, |p j - 1 / d|)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ 2), abs_of_nonneg (hp0 i)]
    have h1 : |parentOcc lam p - 1 / d| ≤ lam * (A ^ (d + 2) * ∑ j, |p j - 1 / d|) := by
      refine hP.trans (mul_le_mul_of_nonneg_left ?_ hlam.le)
      calc |U - U0| ≤ A ^ d * (A ^ 2 * ∑ j, |p j - 1 / d|) := hUdiff
        _ = A ^ (d + 2) * ∑ j, |p j - 1 / d| := by ring
    calc (d : ℝ) ^ 2 * |parentOcc lam p - 1 / d| * p i ≤ (d : ℝ) ^ 2 * |parentOcc lam p - 1 / d| * 1 := by
          gcongr
      _ ≤ (d : ℝ) ^ 2 * (lam * (A ^ (d + 2) * ∑ j, |p j - 1 / d|)) := by
          rw [mul_one]; gcongr
  rw [hxi]
  set T := ∑ j, |p j - 1 / d| with hT
  set Q := ∑ j, (p j - 1 / d) ^ 2 with hQ
  have hsq1 : ((d : ℝ) ^ 2 * (parentOcc lam p - 1 / d) * p i) ^ 2 ≤
      ((d : ℝ) ^ 2 * (lam * (A ^ (d + 2) * T))) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hterm1 2
  have hT2 : ((d : ℝ) ^ 2 * (lam * (A ^ (d + 2) * T))) ^ 2 ≤ (d : ℝ) ^ 5 * lam ^ 2 * A ^ (2 * d + 4) * Q := by
    have hA2 : (A ^ (d + 2)) ^ 2 = A ^ (2 * d + 4) := by rw [← pow_mul]; ring_nf
    calc ((d : ℝ) ^ 2 * (lam * (A ^ (d + 2) * T))) ^ 2
        = (d : ℝ) ^ 4 * lam ^ 2 * (A ^ (d + 2)) ^ 2 * T ^ 2 := by ring
      _ ≤ (d : ℝ) ^ 4 * lam ^ 2 * (A ^ (d + 2)) ^ 2 * (d * Q) := by gcongr
      _ = (d : ℝ) ^ 5 * lam ^ 2 * A ^ (2 * d + 4) * Q := by rw [hA2]; ring
  have hsum2 : ((d : ℝ) ^ 2 * (parentOcc lam p - 1 / d) * p i + d * (p i - 1 / d)) ^ 2 ≤
      2 * ((d : ℝ) ^ 2 * (parentOcc lam p - 1 / d) * p i) ^ 2 + 2 * (d * (p i - 1 / d)) ^ 2 := by
    nlinarith [sq_nonneg ((d : ℝ) ^ 2 * (parentOcc lam p - 1 / d) * p i - d * (p i - 1 / d))]
  have hlast : (d * (p i - 1 / d)) ^ 2 ≤ (d : ℝ) ^ 2 * Q := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left hδi (by positivity)
  linarith [hsum2, hsq1, hT2, hlast]

/-- **(C5), explicit form.** For every `p̄ < 1` there is `s > 0` (so `b = 2 + 2s > 2`) such that at
every parent activity `0 ≤ λ ≤ λ_c` and every child vector in `[0, p̄]^d`,
`E_i w_i^b = d⁻¹ ∑_i (d² P p_i)^{1+s} ≤ 1`. -/
theorem powered_contraction {d : ℕ} (hd : 2 ≤ d) {pbar : ℝ} (hp0 : 0 ≤ pbar) (hp1 : pbar < 1) :
    ∃ s : ℝ, 0 < s ∧ ∀ lam : ℝ, 0 ≤ lam → lam ≤ lamc d → ∀ p : Fin d → ℝ,
      (∀ i, 0 ≤ p i) → (∀ i, p i ≤ pbar) →
        (1 / (d : ℝ)) * ∑ i, ((d : ℝ) ^ 2 * parentOcc lam p * p i) ^ (1 + s) ≤ 1 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hd1 : (0 : ℝ) < d - 1 := by linarith
  obtain ⟨M, hM0, hMb⟩ := sq_weight_sub_one_le hd hp0 hp1
  have hlc := lamc_pos hd
  set A : ℝ := max (1 / (1 - pbar)) ((d : ℝ) / (d - 1)) with hAdef
  have hA1 : 1 ≤ A := le_trans (by rw [le_div_iff₀ hd1]; linarith) (le_max_right _ _)
  set κ : ℝ := ((d : ℝ) / (d - 1)) ^ d / 6 / (A ^ d + lamc d) with hκ
  have hκpos : 0 < κ := by positivity
  set K : ℝ := 1 + ((d : ℝ) ^ 2) ^ 2 with hK
  have hKpos : 0 < K := by positivity
  refine ⟨min 1 (κ / (K * (M + 1))), lt_min one_pos (by positivity), ?_⟩
  set s := min 1 (κ / (K * (M + 1))) with hs
  have hs0 : 0 ≤ s := le_min zero_le_one (by positivity)
  have hs1 : s ≤ 1 := min_le_left _ _
  have hsK : s * K * M ≤ κ := by
    have h1 : s ≤ κ / (K * (M + 1)) := min_le_right _ _
    have h2 : s * (K * (M + 1)) ≤ κ := by rwa [le_div_iff₀ (by positivity)] at h1
    nlinarith [mul_nonneg hs0 hKpos.le]
  intro lam hl0 hl p hp0' hpb
  have hp1' : ∀ i, p i < 1 := fun i => lt_of_le_of_lt (hpb i) hp1
  have hU : 0 < ∏ i, (1 - p i)⁻¹ := Finset.prod_pos fun i _ => inv_pos.2 (by linarith [hp1' i])
  have hUA : ∏ i, (1 - p i)⁻¹ ≤ A ^ d := by
    calc ∏ i, (1 - p i)⁻¹ ≤ ∏ _i : Fin d, A :=
          Finset.prod_le_prod₀ (fun i _ => (inv_pos.2 (by linarith [hp1' i])).le)
            (fun i _ => le_trans (by rw [one_div]; exact inv_anti₀ (by linarith) (by linarith [hpb i]))
              (le_max_left _ _))
      _ = A ^ d := by simp
  -- monotone reduction to λ_c
  have hPle : parentOcc lam p ≤ parentOcc (lamc d) p := by
    simp only [parentOcc]
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hPc0 : 0 ≤ parentOcc (lamc d) p := by simp only [parentOcc]; positivity
  have hPc1 : parentOcc (lamc d) p ≤ 1 := by
    simp only [parentOcc]; rw [div_le_one (by linarith)]; linarith
  have hP0 : 0 ≤ parentOcc lam p := by simp only [parentOcc]; positivity
  have hred : ∑ i, ((d : ℝ) ^ 2 * parentOcc lam p * p i) ^ (1 + s) ≤
      ∑ i, ((d : ℝ) ^ 2 * parentOcc (lamc d) p * p i) ^ (1 + s) := by
    refine Finset.sum_le_sum fun i _ =>
      Real.rpow_le_rpow (mul_nonneg (mul_nonneg (by positivity) hP0) (hp0' i)) ?_ (by linarith)
    have := hp0' i
    gcongr
  -- the critical case
  set x : Fin d → ℝ := fun i => (d : ℝ) ^ 2 * parentOcc (lamc d) p * p i with hx
  have hx0 : ∀ i, 0 ≤ x i := fun i => by simp only [hx]; have := hp0' i; positivity
  have hxX : ∀ i, x i ≤ (d : ℝ) ^ 2 := by
    intro i; simp only [hx]
    have h1 : p i ≤ 1 := (hp1' i).le
    calc (d : ℝ) ^ 2 * parentOcc (lamc d) p * p i ≤ (d : ℝ) ^ 2 * 1 * 1 := by
          gcongr; exact hp0' i
      _ = (d : ℝ) ^ 2 := by ring
  have hX1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  have hstep : ∀ i, x i ^ (1 + s) ≤ x i + s * (x i - 1) + s * K * (x i - 1) ^ 2 := fun i =>
    rpow_one_add_le (hx0 i) (hxX i) hX1 hs0 hs1
  set Q := ∑ j, (p j - 1 / d) ^ 2 with hQ
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun j _ => sq_nonneg _
  -- mean of x is d P ∑ p
  have hmean : (1 / (d : ℝ)) * ∑ i, x i = d * parentOcc (lamc d) p * ∑ i, p i := by
    simp only [hx, ← Finset.mul_sum]; field_simp
  have hang := angular_contraction hd p hp0' hp1'
  have hdef : κ * Q ≤ ((d : ℝ) / (d - 1)) ^ d / 6 * Q / ((∏ i, (1 - p i)⁻¹) + lamc d) := by
    simp only [hκ]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ ((d : ℝ) / (d - 1)) ^ d / 6 * Q := by positivity
    nlinarith
  have hE : d * parentOcc (lamc d) p * ∑ i, p i ≤ 1 - κ * Q := by
    have : d * parentOcc (lamc d) p * ∑ i, p i +
        ((d : ℝ) / (d - 1)) ^ d / 6 * Q / ((∏ i, (1 - p i)⁻¹) + lamc d) ≤ 1 := by
      simpa [parentOcc, hQ] using hang
    linarith
  have hvar : (1 / (d : ℝ)) * ∑ i, (x i - 1) ^ 2 ≤ M * Q := by
    have : ∑ i, (x i - 1) ^ 2 ≤ ∑ _i : Fin d, M * Q :=
      Finset.sum_le_sum fun i _ => by simpa [hx, hQ] using hMb p hp0' hpb i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hdpos]; linarith
  have hsum : (1 / (d : ℝ)) * ∑ i, x i ^ (1 + s) ≤
      (1 / (d : ℝ)) * ∑ i, x i + s * ((1 / (d : ℝ)) * ∑ i, x i - 1) +
        s * K * ((1 / (d : ℝ)) * ∑ i, (x i - 1) ^ 2) := by
    have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hstep i
    have heq : (1 / (d : ℝ)) * ∑ i, (x i + s * (x i - 1) + s * K * (x i - 1) ^ 2) =
        (1 / (d : ℝ)) * ∑ i, x i + s * ((1 / (d : ℝ)) * ∑ i, x i - 1) +
          s * K * ((1 / (d : ℝ)) * ∑ i, (x i - 1) ^ 2) := by
      clear_value x
      have hd0 : (d : ℝ) ≠ 0 := hdpos.ne'
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [← heq]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  rw [hmean] at hsum
  have hmain : (1 / (d : ℝ)) * ∑ i, x i ^ (1 + s) ≤ 1 := by
    have hsKMQ : s * K * (M * Q) ≤ κ * Q := by nlinarith
    have hsKv : s * K * ((1 / (d : ℝ)) * ∑ i, (x i - 1) ^ 2) ≤ s * K * (M * Q) :=
      mul_le_mul_of_nonneg_left hvar (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hE (by linarith : (0 : ℝ) ≤ 1 + s), mul_nonneg hs0 hκpos.le,
      mul_nonneg (mul_nonneg hs0 hκpos.le) hQ0]
  calc (1 / (d : ℝ)) * ∑ i, ((d : ℝ) ^ 2 * parentOcc lam p * p i) ^ (1 + s)
      ≤ (1 / (d : ℝ)) * ∑ i, x i ^ (1 + s) :=
        mul_le_mul_of_nonneg_left hred (by positivity)
    _ ≤ 1 := hmain

end CritFPTAS
