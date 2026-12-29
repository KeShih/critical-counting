import CritFPTAS.SCClkSibMajDefs
import CritFPTAS.SCArmsN_geo_cnt

/-!
# SIB-MAJ node `presc_trunc` ([PRESC-TRUNC]): proof

Frozen statement: `SCClkSibMajNodes.lean:47` (`N.presc_trunc`), conclusion `PrescTruncStmt d`
(`SCClkSibMajDefs.lean:1775`), input `H_u : PrescUBoundsStmt d`.
Sources: `proof/clocks.md:279-286` (C22); `paper/parts/prescribed.tex:93-98` (Lemma `truncdrift`).
Reused: `SCClkRows.NP.rd_occf_mem`, `SCClkRows.restr_le`, `SCArms.N.geo_cnt_ball_card`,
`Real.sum_mul_le_sqrt_mul_sqrt`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace CritFPTAS
namespace SCClkSib
namespace SM
namespace N

open Finset SimpleGraph SCClkRows SCClkRows.NP

/-! ## §1. Elementary product-minus-linear-part estimates -/

section prod_alg

private lemma presc_trunc_abs_one_add_pow_le {u : ℝ} {e : ℕ} (he : e ≤ 2) :
    |(1 + u) ^ e| ≤ Real.exp (2 * |u|) := by
  have h1 : |1 + u| ≤ Real.exp |u| :=
    (abs_add_le 1 u).trans (by rw [abs_one, add_comm]; exact Real.add_one_le_exp |u|)
  have hpow : |1 + u| ^ e ≤ (Real.exp |u|) ^ e := pow_le_pow_left₀ (abs_nonneg _) h1 e
  rw [abs_pow]
  refine hpow.trans ?_
  rw [← Real.exp_nat_mul]
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast he) (abs_nonneg u))

private lemma presc_trunc_abs_prod_le {ι : Type*} (s : Finset ι) (a : ι → ℕ) (x : ι → ℝ)
    (ha : ∀ i ∈ s, a i ≤ 2) :
    |∏ i ∈ s, (1 + x i) ^ a i| ≤ Real.exp (2 * ∑ i ∈ s, |x i|) := by
  rw [Finset.abs_prod, Finset.mul_sum, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i _ => abs_nonneg _)
    (fun i hi => presc_trunc_abs_one_add_pow_le (ha i hi))

private lemma presc_trunc_abs_pow_sub_pow_le {u v : ℝ} {e : ℕ} (he : e ≤ 2) (hv : |v| ≤ |u|) :
    |(1 + u) ^ e - (1 + v) ^ e| ≤ 2 * Real.exp (2 * |u|) * |u - v| := by
  have hexp1 : (1 : ℝ) ≤ Real.exp (2 * |u|) := Real.one_le_exp (by positivity)
  have he_cases : e = 0 ∨ e = 1 ∨ e = 2 := by omega
  rcases he_cases with rfl | rfl | rfl
  · simp only [pow_zero, sub_self, abs_zero]
    positivity
  · simp only [pow_one]
    have hsub : 1 + u - (1 + v) = u - v := by ring
    rw [hsub]
    nlinarith [abs_nonneg (u - v)]
  · have hfac : (1 + u) ^ 2 - (1 + v) ^ 2 = (2 + u + v) * (u - v) := by ring
    rw [hfac, abs_mul]
    have hsum : |2 + u + v| ≤ 2 * Real.exp (2 * |u|) := by
      have h1 : |2 + u + v| ≤ 2 + |u| + |v| := by
        calc |2 + u + v| ≤ |2 + u| + |v| := abs_add_le _ _
          _ ≤ (|2| + |u|) + |v| := by gcongr; exact abs_add_le _ _
          _ = 2 + |u| + |v| := by norm_num
      have h2 : 1 + |u| ≤ Real.exp |u| := by
        rw [add_comm]; exact Real.add_one_le_exp |u|
      have h3 : Real.exp |u| ≤ Real.exp (2 * |u|) :=
        Real.exp_le_exp.2 (by linarith [abs_nonneg u])
      linarith
    exact mul_le_mul_of_nonneg_right hsum (abs_nonneg _)

private lemma presc_trunc_abs_prod_sub_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a : ι → ℕ) (x y : ι → ℝ) (ha : ∀ i ∈ s, a i ≤ 2) (hy : ∀ i ∈ s, |y i| ≤ |x i|) :
    |∏ i ∈ s, (1 + x i) ^ a i - ∏ i ∈ s, (1 + y i) ^ a i| ≤
      2 * Real.exp (2 * ∑ i ∈ s, |x i|) * ∑ i ∈ s, |x i - y i| := by
  induction s using Finset.induction with
  | empty => simp
  | @insert j s hj ih =>
    have ha_s : ∀ i ∈ s, a i ≤ 2 := fun i hi => ha i (mem_insert_of_mem hi)
    have hy_s : ∀ i ∈ s, |y i| ≤ |x i| := fun i hi => hy i (mem_insert_of_mem hi)
    have haj : a j ≤ 2 := ha j (mem_insert_self j s)
    have hyj : |y j| ≤ |x j| := hy j (mem_insert_self j s)
    have ihs := ih ha_s hy_s
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj, Finset.sum_insert hj]
    set Px := ∏ i ∈ s, (1 + x i) ^ a i
    set Py := ∏ i ∈ s, (1 + y i) ^ a i
    set A := ∑ i ∈ s, |x i|
    set T := ∑ i ∈ s, |x i - y i|
    have hsplit : (1 + x j) ^ a j * Px - (1 + y j) ^ a j * Py =
        ((1 + x j) ^ a j - (1 + y j) ^ a j) * Px + (1 + y j) ^ a j * (Px - Py) := by ring
    rw [hsplit]
    have hPx : |Px| ≤ Real.exp (2 * A) := presc_trunc_abs_prod_le s a x ha_s
    have hpow_diff : |(1 + x j) ^ a j - (1 + y j) ^ a j| ≤
        2 * Real.exp (2 * |x j|) * |x j - y j| :=
      presc_trunc_abs_pow_sub_pow_le haj hyj
    have hpow_y : |(1 + y j) ^ a j| ≤ Real.exp (2 * |x j|) :=
      (presc_trunc_abs_one_add_pow_le haj).trans (Real.exp_le_exp.2 (by linarith))
    have hexp_mul : Real.exp (2 * |x j|) * Real.exp (2 * A) = Real.exp (2 * (|x j| + A)) := by
      rw [← Real.exp_add]; ring_nf
    calc |((1 + x j) ^ a j - (1 + y j) ^ a j) * Px + (1 + y j) ^ a j * (Px - Py)|
        ≤ |((1 + x j) ^ a j - (1 + y j) ^ a j) * Px| + |(1 + y j) ^ a j * (Px - Py)| :=
          abs_add_le _ _
      _ = |(1 + x j) ^ a j - (1 + y j) ^ a j| * |Px| + |(1 + y j) ^ a j| * |Px - Py| := by
          rw [abs_mul, abs_mul]
      _ ≤ (2 * Real.exp (2 * |x j|) * |x j - y j|) * Real.exp (2 * A) +
            Real.exp (2 * |x j|) * (2 * Real.exp (2 * A) * T) := by
          gcongr
      _ = 2 * (Real.exp (2 * |x j|) * Real.exp (2 * A)) * (|x j - y j| + T) := by ring
      _ = 2 * Real.exp (2 * (|x j| + A)) * (|x j - y j| + T) := by rw [hexp_mul]

private lemma presc_trunc_abs_prod_sub_one_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a : ι → ℕ) (x : ι → ℝ) (ha : ∀ i ∈ s, a i ≤ 2) :
    |∏ i ∈ s, (1 + x i) ^ a i - 1| ≤
      2 * Real.exp (2 * ∑ i ∈ s, |x i|) * ∑ i ∈ s, |x i| := by
  have h := presc_trunc_abs_prod_sub_prod_le s a x (fun _ => 0) ha (fun i _ => by simp)
  simpa using h

private lemma presc_trunc_quad_rem_bounds {u v : ℝ} {e : ℕ} (he : e ≤ 2) (hv : |v| ≤ |u|) :
    |(1 + v) ^ e - 1 - (e : ℝ) * v| ≤ |u| ^ 2 ∧
      |((1 + u) ^ e - 1 - (e : ℝ) * u) - ((1 + v) ^ e - 1 - (e : ℝ) * v)| ≤
        2 * |u| * |u - v| := by
  have he_cases : e = 0 ∨ e = 1 ∨ e = 2 := by omega
  rcases he_cases with rfl | rfl | rfl
  · constructor <;> (simp; positivity)
  · constructor
    · simp only [pow_one, Nat.cast_one, one_mul]
      have : 1 + v - 1 - v = 0 := by ring
      rw [this, abs_zero]; positivity
    · simp only [pow_one, Nat.cast_one, one_mul]
      have : 1 + u - 1 - u - (1 + v - 1 - v) = 0 := by ring
      rw [this, abs_zero]; positivity
  · constructor
    · have : (1 + v) ^ 2 - 1 - (2 : ℝ) * v = v ^ 2 := by ring
      rw [Nat.cast_ofNat, this, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg v) hv 2
    · have : (1 + u) ^ 2 - 1 - (2 : ℝ) * u - ((1 + v) ^ 2 - 1 - (2 : ℝ) * v) =
          (u + v) * (u - v) := by ring
      rw [Nat.cast_ofNat, this, abs_mul]
      have huv : |u + v| ≤ 2 * |u| := (abs_add_le u v).trans (by linarith)
      exact mul_le_mul_of_nonneg_right huv (abs_nonneg _)

/-- Difference bound on `∏(1 + x_i)^{a_i} − 1 − Σ a_i x_i` (`prescribed.tex:93-95`). -/
private lemma presc_trunc_prod_sub_lin_diff {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a : ι → ℕ) (x y : ι → ℝ) (ha : ∀ i ∈ s, a i ≤ 2) (hy : ∀ i ∈ s, |y i| ≤ |x i|) :
    |(∏ i ∈ s, (1 + x i) ^ a i - 1 - ∑ i ∈ s, (a i : ℝ) * x i) -
        (∏ i ∈ s, (1 + y i) ^ a i - 1 - ∑ i ∈ s, (a i : ℝ) * y i)| ≤
      5 * Real.exp (2 * ∑ i ∈ s, |x i|) * (∑ i ∈ s, |x i|) * (∑ i ∈ s, |x i - y i|) := by
  induction s using Finset.induction with
  | empty => simp
  | @insert j s hj ih =>
    have ha_s : ∀ i ∈ s, a i ≤ 2 := fun i hi => ha i (mem_insert_of_mem hi)
    have hy_s : ∀ i ∈ s, |y i| ≤ |x i| := fun i hi => hy i (mem_insert_of_mem hi)
    have haj : a j ≤ 2 := ha j (mem_insert_self j s)
    have hyj : |y j| ≤ |x j| := hy j (mem_insert_self j s)
    have ihs := ih ha_s hy_s
    rw [Finset.prod_insert hj, Finset.prod_insert hj,
      Finset.sum_insert hj, Finset.sum_insert hj,
      Finset.sum_insert hj, Finset.sum_insert hj]
    set Px := ∏ i ∈ s, (1 + x i) ^ a i
    set Py := ∏ i ∈ s, (1 + y i) ^ a i
    set Sx := ∑ i ∈ s, (a i : ℝ) * x i
    set Sy := ∑ i ∈ s, (a i : ℝ) * y i
    set A := ∑ i ∈ s, |x i|
    set T := ∑ i ∈ s, |x i - y i|
    set u := x j
    set v := y j
    set e := a j
    set qu := (1 + u) ^ e - 1 - (e : ℝ) * u
    set qv := (1 + v) ^ e - 1 - (e : ℝ) * v
    set E := Real.exp (2 * A)
    set E' := Real.exp (2 * (|u| + A))
    have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => abs_nonneg _
    have hT0 : 0 ≤ T := Finset.sum_nonneg fun i _ => abs_nonneg _
    have hE0 : 0 ≤ E := (Real.exp_pos _).le
    have hEE' : E ≤ E' := Real.exp_le_exp.2 (by linarith [abs_nonneg u])
    have hexp_mul : Real.exp (2 * |u|) * E = E' := by
      simp only [E, E']; rw [← Real.exp_add]; ring_nf
    have h2u_exp : 2 * |u| ≤ Real.exp (2 * |u|) := by
      linarith [Real.add_one_le_exp (2 * |u|)]
    have hPx : |Px| ≤ E := presc_trunc_abs_prod_le s a x ha_s
    have hPx1 : |Px - 1| ≤ 2 * E * A := presc_trunc_abs_prod_sub_one_le s a x ha_s
    have hPxy : |Px - Py| ≤ 2 * E * T := presc_trunc_abs_prod_sub_prod_le s a x y ha_s hy_s
    have hq := presc_trunc_quad_rem_bounds haj hyj
    have he_real : (e : ℝ) ≤ 2 := by exact_mod_cast haj
    have hdecomp :
        ((1 + u) ^ e * Px - 1 - ((e : ℝ) * u + Sx)) -
          ((1 + v) ^ e * Py - 1 - ((e : ℝ) * v + Sy)) =
        ((Px - 1 - Sx) - (Py - 1 - Sy)) +
          ((e : ℝ) * ((u - v) * (Px - 1)) + (e : ℝ) * (v * (Px - Py))) +
          ((qu - qv) * Px + qv * (Px - Py)) := by
      simp only [qu, qv]; ring
    rw [hdecomp]
    have ht1 : |(Px - 1 - Sx) - (Py - 1 - Sy)| ≤ 5 * E' * A * T := by
      refine ihs.trans ?_
      have h1 : 5 * E ≤ 5 * E' := by linarith
      nlinarith [mul_nonneg hA0 hT0]
    have ht2 : |(e : ℝ) * ((u - v) * (Px - 1))| ≤ 4 * E' * A * |u - v| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg e)]
      calc (e : ℝ) * (|u - v| * |Px - 1|)
          ≤ 2 * (|u - v| * (2 * E * A)) := by gcongr
        _ = 4 * E * A * |u - v| := by ring
        _ ≤ 4 * E' * A * |u - v| := by gcongr
    have ht3 : |(e : ℝ) * (v * (Px - Py))| ≤ 4 * E' * |u| * T := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg e)]
      calc (e : ℝ) * (|v| * |Px - Py|)
          ≤ 2 * (|u| * (2 * E * T)) := by gcongr
        _ = 4 * E * |u| * T := by ring
        _ ≤ 4 * E' * |u| * T := by gcongr
    have ht4 : |(qu - qv) * Px| ≤ 2 * E' * |u| * |u - v| := by
      rw [abs_mul]
      calc |qu - qv| * |Px|
          ≤ (2 * |u| * |u - v|) * E := by gcongr; exact hq.2
        _ = 2 * E * |u| * |u - v| := by ring
        _ ≤ 2 * E' * |u| * |u - v| := by gcongr
    have ht5 : |qv * (Px - Py)| ≤ E' * |u| * T := by
      rw [abs_mul]
      calc |qv| * |Px - Py|
          ≤ |u| ^ 2 * (2 * E * T) := by gcongr; exact hq.1
        _ = (2 * |u|) * E * (|u| * T) := by ring
        _ ≤ Real.exp (2 * |u|) * E * (|u| * T) := by gcongr
        _ = E' * |u| * T := by rw [hexp_mul]; ring
    have htri : |((Px - 1 - Sx) - (Py - 1 - Sy)) +
          ((e : ℝ) * ((u - v) * (Px - 1)) + (e : ℝ) * (v * (Px - Py))) +
          ((qu - qv) * Px + qv * (Px - Py))| ≤
        |(Px - 1 - Sx) - (Py - 1 - Sy)| +
          |(e : ℝ) * ((u - v) * (Px - 1))| + |(e : ℝ) * (v * (Px - Py))| +
          |(qu - qv) * Px| + |qv * (Px - Py)| := by
      have h1 := abs_add_le (((Px - 1 - Sx) - (Py - 1 - Sy)) +
          ((e : ℝ) * ((u - v) * (Px - 1)) + (e : ℝ) * (v * (Px - Py))))
          ((qu - qv) * Px + qv * (Px - Py))
      have h2 := abs_add_le ((Px - 1 - Sx) - (Py - 1 - Sy))
          ((e : ℝ) * ((u - v) * (Px - 1)) + (e : ℝ) * (v * (Px - Py)))
      have h3 := abs_add_le ((e : ℝ) * ((u - v) * (Px - 1))) ((e : ℝ) * (v * (Px - Py)))
      have h4 := abs_add_le ((qu - qv) * Px) (qv * (Px - Py))
      linarith
    have hE'0 : 0 ≤ E' := (Real.exp_pos _).le
    have hAu : 0 ≤ E' * A * |u - v| := by positivity
    have huuv : 0 ≤ E' * |u| * |u - v| := by positivity
    calc _ ≤ 5 * E' * A * T + 4 * E' * A * |u - v| + 4 * E' * |u| * T +
              2 * E' * |u| * |u - v| + E' * |u| * T := by linarith
      _ ≤ 5 * E' * (|u| + A) * (|u - v| + T) := by nlinarith

private lemma presc_trunc_prod_sub_lin_abs_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a : ι → ℕ) (x : ι → ℝ) (ha : ∀ i ∈ s, a i ≤ 2) :
    |∏ i ∈ s, (1 + x i) ^ a i - 1 - ∑ i ∈ s, (a i : ℝ) * x i| ≤
      5 * Real.exp (2 * ∑ i ∈ s, |x i|) * (∑ i ∈ s, |x i|) ^ 2 := by
  have h := presc_trunc_prod_sub_lin_diff s a x (fun _ => 0) ha (fun i _ => by simp)
  simpa [sq, mul_assoc] using h

end prod_alg

/-! ## §2. Pointwise occupancy, truncation and graph-counting helpers -/

section helpers

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma presc_trunc_actK_nonneg {d : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) (b : V → ℝ) (hb : ∀ x ∈ T, 0 < b x ∧ b x ≤ lamc d)
    {ε : ℝ} (hε1 : ε < 1) (k : ℕ) (v : V) :
    0 ≤ (presM G T b ε).actK k v := by
  simp only [SCClock.ClockData.actK, presM, rdA]
  have h1 : 0 ≤ 1 - ε := by linarith
  split_ifs with hv
  · exact mul_nonneg (hb v hv).1.le (pow_nonneg h1 k)
  · exact zero_le_one

private lemma presc_trunc_presP_mem {d : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) (b : V → ℝ) (hb : ∀ x ∈ T, 0 < b x ∧ b x ≤ lamc d)
    {ε : ℝ} (hε1 : ε < 1) (A : Finset V) (k : ℕ) (z : V) :
    0 ≤ presP (presM G T b ε) A k z ∧ presP (presM G T b ε) A k z ≤ 1 :=
  rd_occf_mem G (presc_trunc_actK_nonneg G T b hb hε1 k) _ z

private lemma presc_trunc_presPv_mem {d : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) (b : V → ℝ) (hb : ∀ x ∈ T, 0 < b x ∧ b x ≤ lamc d)
    (L : PresList V) {ε : ℝ} (hε1 : ε < 1) (n : ℕ) (A : Finset V) (k : ℕ) (z : V) :
    0 ≤ presPv (presM G T b ε) L n A k z ∧ presPv (presM G T b ε) L n A k z ≤ 1 :=
  rd_occf_mem G (presc_trunc_actK_nonneg G T b hb hε1 k) _ z

private lemma presc_trunc_restr_degree_le {d : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) (T : Finset V) (v : V) :
    (restr G T).degree v ≤ d + 1 :=
  (SimpleGraph.degree_le_of_le (restr_le G T)).trans (hdeg v)

private lemma presc_trunc_killSet_card_le {d : ℕ} (hd : 2 ≤ d) (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1) (T : Finset V)
    (L : PresList V) (kt : ℕ → ℕ) (k : ℕ) (s : Finset V)
    (hs : ∀ z ∈ s, ∃ n ∈ presAct L kt k, (restr G T).edist (L.x n) z ≤ 1) :
    (s.card : ℝ) ≤ (3 * d : ℝ) * ((presAct L kt k).card : ℝ) := by
  have hsub : s ⊆ (presAct L kt k).biUnion
      (fun n => SCArms.N.geo_cnt_ball (restr G T) (L.x n) 1) := by
    intro z hz
    obtain ⟨n, hn, hdist⟩ := hs z hz
    refine Finset.mem_biUnion.2 ⟨n, hn, ?_⟩
    rw [SCArms.N.geo_cnt_mem_ball]
    simpa using hdist
  have hcard : s.card ≤ 3 * d * (presAct L kt k).card := by
    calc _ ≤ ((presAct L kt k).biUnion
            (fun n => SCArms.N.geo_cnt_ball (restr G T) (L.x n) 1)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ n ∈ presAct L kt k, (SCArms.N.geo_cnt_ball (restr G T) (L.x n) 1).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _n ∈ presAct L kt k, 3 * d ^ 1 :=
          Finset.sum_le_sum fun n _ =>
            SCArms.N.geo_cnt_ball_card hd (presc_trunc_restr_degree_le G hdeg T) (L.x n) 1
      _ = 3 * d * (presAct L kt k).card := by
          rw [Finset.sum_const, smul_eq_mul, pow_one, mul_comm]
  exact_mod_cast hcard

private lemma presc_trunc_presUR_abs_le (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V)
    (b : V → ℝ) (L : PresList V) (ε : ℝ) (R : ℕ) (n : ℕ) (A : Finset V) (k : ℕ) (z : V) :
    |presUR (presM G T b ε) L (some R) n A k z| ≤ |presU (presM G T b ε) L n A k z| := by
  simp only [presUR]
  split_ifs
  · exact le_rfl
  · simp

private lemma presc_trunc_presU_sub_presUR (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V)
    (b : V → ℝ) (L : PresList V) (ε : ℝ) (R : ℕ) (n : ℕ) (A : Finset V) (k : ℕ) (z : V) :
    presU (presM G T b ε) L n A k z - presUR (presM G T b ε) L (some R) n A k z =
      if (R : ℕ∞) < (restr G T).edist (L.x n) z then presU (presM G T b ε) L n A k z else 0 := by
  dsimp only [presUR]
  split_ifs with h1 h2 h3
  · exfalso; exact (not_lt.2 h1) h2
  · exact sub_self _
  · exact sub_zero _
  · exfalso; exact h1 (le_of_not_gt h3)

private lemma presc_trunc_abs_presU_sub_presUR (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) (b : V → ℝ) (L : PresList V) (ε : ℝ) (R : ℕ) (n : ℕ) (A : Finset V)
    (k : ℕ) (z : V) :
    |presU (presM G T b ε) L n A k z - presUR (presM G T b ε) L (some R) n A k z| =
      if (R : ℕ∞) < (restr G T).edist (L.x n) z then |presU (presM G T b ε) L n A k z| else 0 := by
  rw [presc_trunc_presU_sub_presUR]
  split_ifs <;> simp

private lemma presc_trunc_ex_le_two {L : PresList V} {kt : ℕ → ℕ} {k : ℕ}
    (hex : ∀ n < L.N, 1 ≤ L.ex n ∧ L.ex n ≤ 2) {n : ℕ} (hn : n ∈ presAct L kt k) :
    L.ex n ≤ 2 :=
  (hex n (Finset.mem_range.1 (Finset.mem_filter.1 hn).1)).2

private lemma presc_trunc_sqrt_prod_eq {a b m δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ m)
    (hδ : 0 ≤ δ) :
    Real.sqrt (a * m) * Real.sqrt (b * m * δ ^ 2) = Real.sqrt (a * b) * m * δ := by
  rw [← Real.sqrt_mul (mul_nonneg ha hm)]
  have heq : a * m * (b * m * δ ^ 2) = (a * b) * (m * δ) ^ 2 := by ring
  rw [heq, Real.sqrt_mul (mul_nonneg ha hb), Real.sqrt_sq (mul_nonneg hm hδ), mul_assoc]

end helpers

/-! ## §3. The four bounds of `PrescTruncStmt` -/

section bounds

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma presc_trunc_presJ_abs_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {T : Finset V} {b : V → ℝ} {L : PresList V} {ε : ℝ} {kt : ℕ → ℕ} {A : Finset V} {k : ℕ}
    {C₁ : ℝ} (hex : ∀ n < L.N, 1 ≤ L.ex n ∧ L.ex n ≤ 2)
    (hAsup : ∀ z, ∑ n ∈ presAct L kt k, |presU (presM G T b ε) L n A k z| ≤ C₁)
    (R : Option ℕ) (z : V) :
    |presJ (presM G T b ε) L kt R A k z| ≤ Real.exp (2 * C₁) := by
  unfold presJ
  split_ifs
  · rw [abs_zero]; exact (Real.exp_pos _).le
  · refine (presc_trunc_abs_prod_le _ _ _ fun n hn => presc_trunc_ex_le_two hex hn).trans ?_
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    cases R with
    | none => exact hAsup z
    | some R =>
      exact (Finset.sum_le_sum fun n _ => presc_trunc_presUR_abs_le G T b L ε R n A k z).trans
        (hAsup z)

/-- Full drift bound `|𝓛| ≤ K (m² + m)` (`prescribed.tex:97-98`). -/
private lemma presc_trunc_drift_abs_le {d : ℕ} (hd : 2 ≤ d) {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1) {T : Finset V} {b : V → ℝ}
    (hb : ∀ x ∈ T, 0 < b x ∧ b x ≤ lamc d) {L : PresList V} {ε : ℝ} (hε1 : ε < 1)
    {kt : ℕ → ℕ} {A : Finset V} {k : ℕ} {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hex : ∀ n < L.N, 1 ≤ L.ex n ∧ L.ex n ≤ 2)
    (hU2 : ∀ n ∈ presAct L kt k,
      ∑ z, presU (presM G T b ε) L n A k z ^ 2 ≤ C₁ ∧
      ∑ z, (presP (presM G T b ε) A k z - presPv (presM G T b ε) L n A k z) ^ 2 ≤ C₁)
    (hAsup : ∀ z, ∑ n ∈ presAct L kt k, |presU (presM G T b ε) L n A k z| ≤ C₁)
    (hAl2 : ∑ z, (∑ n ∈ presAct L kt k, |presU (presM G T b ε) L n A k z|) ^ 2 ≤
      C₁ * ((presAct L kt k).card : ℝ) ^ 2) :
    |presDrift (presM G T b ε) L kt none A k| ≤
      max (5 * Real.exp (2 * C₁) * C₁) ((3 * d : ℝ) * (1 + 2 * C₁) + 2 * C₁) *
        (((presAct L kt k).card : ℝ) ^ 2 + (presAct L kt k).card) := by
  classical
  set M := presM G T b ε
  set act := presAct L kt k
  set m : ℝ := (act.card : ℝ)
  set kill : V → Prop := fun z => ∃ n ∈ act, (restr G T).edist (L.x n) z ≤ 1
  set killSet : Finset V := univ.filter kill
  set nonKill : Finset V := univ.filter (fun z => ¬ kill z)
  have hsplit : presDrift M L kt none A k =
      (∑ z, presP M A k z * (presJ M L kt none A k z - 1 -
          ∑ n ∈ act, (L.ex n : ℝ) * presU M L n A k z)) +
        ∑ z, ∑ n ∈ act, (L.ex n : ℝ) * (presP M A k z - presPv M L n A k z) *
          presU M L n A k z := by
    simp only [presDrift, presTerm, presUR, Finset.sum_add_distrib]; rfl
  rw [hsplit]
  -- First sum: split into killing and non-killing sites
  have hS1_split :
      ∑ z, presP M A k z * (presJ M L kt none A k z - 1 -
          ∑ n ∈ act, (L.ex n : ℝ) * presU M L n A k z) =
      (∑ z ∈ killSet, presP M A k z * (presJ M L kt none A k z - 1 -
          ∑ n ∈ act, (L.ex n : ℝ) * presU M L n A k z)) +
        ∑ z ∈ nonKill, presP M A k z * (presJ M L kt none A k z - 1 -
          ∑ n ∈ act, (L.ex n : ℝ) * presU M L n A k z) := by
    rw [← Finset.sum_filter_add_sum_filter_not univ kill]
  have hKill_bound :
      |∑ z ∈ killSet, presP M A k z * (presJ M L kt none A k z - 1 -
          ∑ n ∈ act, (L.ex n : ℝ) * presU M L n A k z)| ≤
        (3 * d : ℝ) * (1 + 2 * C₁) * m := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hpt : ∀ z ∈ killSet,
        |presP M A k z * (presJ M L kt none A k z - 1 -
            ∑ n ∈ act, (L.ex n : ℝ) * presU M L n A k z)| ≤ 1 + 2 * C₁ := by
      intro z hz
      have hkz : kill z := (Finset.mem_filter.1 hz).2
      have hJz : presJ M L kt none A k z = 0 := by
        unfold presJ; exact if_pos hkz
      have hp := presc_trunc_presP_mem G T b hb hε1 A k z
      rw [hJz, abs_mul, abs_of_nonneg hp.1]
      have hlin : |∑ n ∈ act, (L.ex n : ℝ) * presU M L n A k z| ≤ 2 * C₁ := by
        calc |∑ n ∈ act, (L.ex n : ℝ) * presU M L n A k z|
            ≤ ∑ n ∈ act, |(L.ex n : ℝ) * presU M L n A k z| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ n ∈ act, 2 * |presU M L n A k z| := by
              refine Finset.sum_le_sum fun n hn => ?_
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
              have he2 : (L.ex n : ℝ) ≤ 2 := by exact_mod_cast presc_trunc_ex_le_two hex hn
              exact mul_le_mul_of_nonneg_right he2 (abs_nonneg _)
          _ = 2 * ∑ n ∈ act, |presU M L n A k z| := by rw [← Finset.mul_sum]
          _ ≤ 2 * C₁ := mul_le_mul_of_nonneg_left (hAsup z) zero_le_two
      have h2 : |0 - 1 - ∑ n ∈ act, (L.ex n : ℝ) * presU M L n A k z| ≤ 1 + 2 * C₁ := by
        have : 0 - 1 - ∑ n ∈ act, (L.ex n : ℝ) * presU M L n A k z =
            -(1 + ∑ n ∈ act, (L.ex n : ℝ) * presU M L n A k z) := by ring
        rw [this, abs_neg]
        exact (abs_add_le 1 _).trans (by rw [abs_one]; linarith)
      calc presP M A k z * |0 - 1 - ∑ n ∈ act, (L.ex n : ℝ) * presU M L n A k z|
          ≤ 1 * (1 + 2 * C₁) := mul_le_mul hp.2 h2 (abs_nonneg _) zero_le_one
        _ = 1 + 2 * C₁ := one_mul _
    calc ∑ z ∈ killSet, |presP M A k z * (presJ M L kt none A k z - 1 -
            ∑ n ∈ act, (L.ex n : ℝ) * presU M L n A k z)|
        ≤ ∑ _z ∈ killSet, (1 + 2 * C₁) := Finset.sum_le_sum hpt
      _ = (killSet.card : ℝ) * (1 + 2 * C₁) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((3 * d : ℝ) * m) * (1 + 2 * C₁) :=
          mul_le_mul_of_nonneg_right
            (presc_trunc_killSet_card_le hd G hdeg T L kt k killSet fun _ hz =>
              (Finset.mem_filter.1 hz).2) (by linarith)
      _ = (3 * d : ℝ) * (1 + 2 * C₁) * m := by ring
  have hNonKill_bound :
      |∑ z ∈ nonKill, presP M A k z * (presJ M L kt none A k z - 1 -
          ∑ n ∈ act, (L.ex n : ℝ) * presU M L n A k z)| ≤
        5 * Real.exp (2 * C₁) * C₁ * m ^ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hpt : ∀ z ∈ nonKill,
        |presP M A k z * (presJ M L kt none A k z - 1 -
            ∑ n ∈ act, (L.ex n : ℝ) * presU M L n A k z)| ≤
          5 * Real.exp (2 * C₁) * (∑ n ∈ act, |presU M L n A k z|) ^ 2 := by
      intro z hz
      have hnk : ¬ kill z := (Finset.mem_filter.1 hz).2
      have hJz : presJ M L kt none A k z = ∏ n ∈ act, (1 + presU M L n A k z) ^ L.ex n := by
        unfold presJ; exact if_neg hnk
      have hp := presc_trunc_presP_mem G T b hb hε1 A k z
      rw [hJz, abs_mul, abs_of_nonneg hp.1]
      have hprod := presc_trunc_prod_sub_lin_abs_le act L.ex (fun n => presU M L n A k z)
        (fun n hn => presc_trunc_ex_le_two hex hn)
      have hexp : Real.exp (2 * ∑ n ∈ act, |presU M L n A k z|) ≤ Real.exp (2 * C₁) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hAsup z) zero_le_two)
      have h3 : |∏ n ∈ act, (1 + presU M L n A k z) ^ L.ex n - 1 -
            ∑ n ∈ act, (L.ex n : ℝ) * presU M L n A k z| ≤
          5 * Real.exp (2 * C₁) * (∑ n ∈ act, |presU M L n A k z|) ^ 2 :=
        hprod.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp (by norm_num)) (sq_nonneg _))
      calc presP M A k z * |∏ n ∈ act, (1 + presU M L n A k z) ^ L.ex n - 1 -
              ∑ n ∈ act, (L.ex n : ℝ) * presU M L n A k z|
          ≤ 1 * (5 * Real.exp (2 * C₁) * (∑ n ∈ act, |presU M L n A k z|) ^ 2) :=
            mul_le_mul hp.2 h3 (abs_nonneg _) zero_le_one
        _ = 5 * Real.exp (2 * C₁) * (∑ n ∈ act, |presU M L n A k z|) ^ 2 := one_mul _
    calc ∑ z ∈ nonKill, |presP M A k z * (presJ M L kt none A k z - 1 -
            ∑ n ∈ act, (L.ex n : ℝ) * presU M L n A k z)|
        ≤ ∑ z ∈ nonKill, 5 * Real.exp (2 * C₁) * (∑ n ∈ act, |presU M L n A k z|) ^ 2 :=
          Finset.sum_le_sum hpt
      _ ≤ ∑ z : V, 5 * Real.exp (2 * C₁) * (∑ n ∈ act, |presU M L n A k z|) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ = 5 * Real.exp (2 * C₁) * ∑ z : V, (∑ n ∈ act, |presU M L n A k z|) ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ 5 * Real.exp (2 * C₁) * (C₁ * m ^ 2) :=
          mul_le_mul_of_nonneg_left hAl2 (by positivity)
      _ = 5 * Real.exp (2 * C₁) * C₁ * m ^ 2 := by ring
  -- Second sum: swap sums and Cauchy-Schwarz
  have hS2_bound :
      |∑ z, ∑ n ∈ act, (L.ex n : ℝ) * (presP M A k z - presPv M L n A k z) *
          presU M L n A k z| ≤ 2 * C₁ * m := by
    rw [Finset.sum_comm]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hpt : ∀ n ∈ act,
        |∑ z, (L.ex n : ℝ) * (presP M A k z - presPv M L n A k z) *
            presU M L n A k z| ≤ 2 * C₁ := by
      intro n hn
      have hfac : ∑ z, (L.ex n : ℝ) * (presP M A k z - presPv M L n A k z) *
            presU M L n A k z =
          (L.ex n : ℝ) * ∑ z, (presP M A k z - presPv M L n A k z) * presU M L n A k z := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hfac, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hcs : |∑ z, (presP M A k z - presPv M L n A k z) * presU M L n A k z| ≤ C₁ := by
        calc |∑ z, (presP M A k z - presPv M L n A k z) * presU M L n A k z|
            ≤ ∑ z, |(presP M A k z - presPv M L n A k z) * presU M L n A k z| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ z, |presP M A k z - presPv M L n A k z| * |presU M L n A k z| :=
              Finset.sum_congr rfl fun _ _ => abs_mul _ _
          _ ≤ Real.sqrt (∑ z, |presP M A k z - presPv M L n A k z| ^ 2) *
                Real.sqrt (∑ z, |presU M L n A k z| ^ 2) :=
              Real.sum_mul_le_sqrt_mul_sqrt _ _ _
          _ = Real.sqrt (∑ z, (presP M A k z - presPv M L n A k z) ^ 2) *
                Real.sqrt (∑ z, presU M L n A k z ^ 2) := by simp_rw [sq_abs]
          _ ≤ Real.sqrt C₁ * Real.sqrt C₁ :=
              mul_le_mul (Real.sqrt_le_sqrt (hU2 n hn).2) (Real.sqrt_le_sqrt (hU2 n hn).1)
                (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          _ = C₁ := Real.mul_self_sqrt hC₁
      have he2 : (L.ex n : ℝ) ≤ 2 := by exact_mod_cast presc_trunc_ex_le_two hex hn
      exact mul_le_mul he2 hcs (abs_nonneg _) zero_le_two
    calc ∑ n ∈ act, |∑ z, (L.ex n : ℝ) * (presP M A k z - presPv M L n A k z) *
            presU M L n A k z|
        ≤ ∑ _n ∈ act, (2 * C₁) := Finset.sum_le_sum hpt
      _ = 2 * C₁ * m := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  set K := max (5 * Real.exp (2 * C₁) * C₁) ((3 * d : ℝ) * (1 + 2 * C₁) + 2 * C₁)
  have hK1 : 5 * Real.exp (2 * C₁) * C₁ ≤ K := le_max_left _ _
  have hK2 : (3 * d : ℝ) * (1 + 2 * C₁) + 2 * C₁ ≤ K := le_max_right _ _
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have h1 := abs_add_le
    (∑ z, presP M A k z * (presJ M L kt none A k z - 1 -
        ∑ n ∈ act, (L.ex n : ℝ) * presU M L n A k z))
    (∑ z, ∑ n ∈ act, (L.ex n : ℝ) * (presP M A k z - presPv M L n A k z) *
        presU M L n A k z)
  have h2 : |∑ z, presP M A k z * (presJ M L kt none A k z - 1 -
        ∑ n ∈ act, (L.ex n : ℝ) * presU M L n A k z)| ≤
      (3 * d : ℝ) * (1 + 2 * C₁) * m + 5 * Real.exp (2 * C₁) * C₁ * m ^ 2 := by
    rw [hS1_split]
    exact (abs_add_le _ _).trans (add_le_add hKill_bound hNonKill_bound)
  calc _ ≤ (5 * Real.exp (2 * C₁) * C₁) * m ^ 2 +
            ((3 * d : ℝ) * (1 + 2 * C₁) + 2 * C₁) * m := by linarith
    _ ≤ K * m ^ 2 + K * m := by gcongr
    _ = K * (m ^ 2 + m) := by ring

/-- Unified truncation error bound for both `s ≥ S⁻⁶` and the tree case (`clocks.md:279-286`). -/
private lemma presc_trunc_diff_abs_le {d : ℕ} (hd : 2 ≤ d) {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1) {T : Finset V} {b : V → ℝ}
    (hb : ∀ x ∈ T, 0 < b x ∧ b x ≤ lamc d) {L : PresList V} {ε : ℝ} (hε1 : ε < 1)
    {kt : ℕ → ℕ} {A : Finset V} {k R : ℕ} {C₁ C₂ δ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hδ : 0 ≤ δ) (hex : ∀ n < L.N, 1 ≤ L.ex n ∧ L.ex n ≤ 2)
    (hp2 : ∀ n ∈ presAct L kt k,
      ∑ z, (presP (presM G T b ε) A k z - presPv (presM G T b ε) L n A k z) ^ 2 ≤ C₁)
    (hAsup : ∀ z, ∑ n ∈ presAct L kt k, |presU (presM G T b ε) L n A k z| ≤ C₁)
    (hAnk : ∀ s : Finset V,
      (∀ z ∈ s, ∀ n ∈ presAct L kt k, ¬ (restr G T).edist (L.x n) z ≤ 1) →
      ∑ z ∈ s, (∑ n ∈ presAct L kt k, |presU (presM G T b ε) L n A k z|) ^ 2 ≤
        C₂ * ((presAct L kt k).card : ℝ))
    (hTl2 : ∑ z, (∑ n ∈ presAct L kt k,
        if (R : ℕ∞) < (restr G T).edist (L.x n) z then
          |presU (presM G T b ε) L n A k z| else 0) ^ 2 ≤
      C₂ * ((presAct L kt k).card : ℝ) * δ ^ 2)
    (hTind : ∀ n ∈ presAct L kt k, ∑ z,
        (if (R : ℕ∞) < (restr G T).edist (L.x n) z then
          presU (presM G T b ε) L n A k z else 0) ^ 2 ≤
      C₂ * δ ^ 2) :
    |presDrift (presM G T b ε) L kt none A k - presDrift (presM G T b ε) L kt (some R) A k| ≤
      (2 * Real.sqrt ((3 * d : ℝ) * C₂) + 5 * Real.exp (2 * C₁) * C₂ +
          2 * Real.sqrt (C₁ * C₂)) * ((presAct L kt k).card : ℝ) * δ := by
  classical
  set M := presM G T b ε
  set act := presAct L kt k
  set m : ℝ := (act.card : ℝ)
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  set kill : V → Prop := fun z => ∃ n ∈ act, (restr G T).edist (L.x n) z ≤ 1
  set killSet : Finset V := univ.filter kill
  set nonKill : Finset V := univ.filter (fun z => ¬ kill z)
  set Az : V → ℝ := fun z => ∑ n ∈ act, |presU M L n A k z|
  set Tz : V → ℝ := fun z =>
    ∑ n ∈ act, if (R : ℕ∞) < (restr G T).edist (L.x n) z then |presU M L n A k z| else 0
  have hTz_eq : ∀ z, ∑ n ∈ act, |presU M L n A k z - presUR M L (some R) n A k z| = Tz z :=
    fun z => Finset.sum_congr rfl fun n _ => presc_trunc_abs_presU_sub_presUR G T b L ε R n A k z
  have hTz_nonneg : ∀ z, 0 ≤ Tz z := fun z => Finset.sum_nonneg fun n _ => by
    split_ifs <;> positivity
  have hsplit : presDrift M L kt none A k - presDrift M L kt (some R) A k =
      (∑ z, presP M A k z *
        ((presJ M L kt none A k z - 1 - ∑ n ∈ act, (L.ex n : ℝ) * presU M L n A k z) -
         (presJ M L kt (some R) A k z - 1 -
            ∑ n ∈ act, (L.ex n : ℝ) * presUR M L (some R) n A k z))) +
      ∑ z, ∑ n ∈ act, (L.ex n : ℝ) * (presP M A k z - presPv M L n A k z) *
        (presU M L n A k z - presUR M L (some R) n A k z) := by
    simp only [presDrift, presTerm, presUR, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    have h1 : ∑ n ∈ act, (L.ex n : ℝ) * (presP M A k z - presPv M L n A k z) *
          presU M L n A k z -
        ∑ n ∈ act, (L.ex n : ℝ) * (presP M A k z - presPv M L n A k z) *
          presUR M L (some R) n A k z =
      ∑ n ∈ act, (L.ex n : ℝ) * (presP M A k z - presPv M L n A k z) *
        (presU M L n A k z - presUR M L (some R) n A k z) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun n _ => by ring
    simp only [presUR] at h1 ⊢
    linarith
  rw [hsplit]
  -- Split first sum over killSet and nonKill
  have hD1_split :
      ∑ z, presP M A k z *
        ((presJ M L kt none A k z - 1 - ∑ n ∈ act, (L.ex n : ℝ) * presU M L n A k z) -
         (presJ M L kt (some R) A k z - 1 -
            ∑ n ∈ act, (L.ex n : ℝ) * presUR M L (some R) n A k z)) =
      (∑ z ∈ killSet, presP M A k z *
        ((presJ M L kt none A k z - 1 - ∑ n ∈ act, (L.ex n : ℝ) * presU M L n A k z) -
         (presJ M L kt (some R) A k z - 1 -
            ∑ n ∈ act, (L.ex n : ℝ) * presUR M L (some R) n A k z))) +
      ∑ z ∈ nonKill, presP M A k z *
        ((presJ M L kt none A k z - 1 - ∑ n ∈ act, (L.ex n : ℝ) * presU M L n A k z) -
         (presJ M L kt (some R) A k z - 1 -
            ∑ n ∈ act, (L.ex n : ℝ) * presUR M L (some R) n A k z)) := by
    rw [← Finset.sum_filter_add_sum_filter_not univ kill]
  -- Bound on killSet
  have hKill_bound :
      |∑ z ∈ killSet, presP M A k z *
        ((presJ M L kt none A k z - 1 - ∑ n ∈ act, (L.ex n : ℝ) * presU M L n A k z) -
         (presJ M L kt (some R) A k z - 1 -
            ∑ n ∈ act, (L.ex n : ℝ) * presUR M L (some R) n A k z))| ≤
      2 * Real.sqrt ((3 * d : ℝ) * C₂) * m * δ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hpt : ∀ z ∈ killSet,
        |presP M A k z *
          ((presJ M L kt none A k z - 1 - ∑ n ∈ act, (L.ex n : ℝ) * presU M L n A k z) -
           (presJ M L kt (some R) A k z - 1 -
              ∑ n ∈ act, (L.ex n : ℝ) * presUR M L (some R) n A k z))| ≤ 2 * Tz z := by
      intro z hz
      have hkz : kill z := (Finset.mem_filter.1 hz).2
      have hJ1 : presJ M L kt none A k z = 0 := by unfold presJ; exact if_pos hkz
      have hJ2 : presJ M L kt (some R) A k z = 0 := by unfold presJ; exact if_pos hkz
      have hp := presc_trunc_presP_mem G T b hb hε1 A k z
      rw [hJ1, hJ2, abs_mul, abs_of_nonneg hp.1]
      have hsub : (0 - 1 - ∑ n ∈ act, (L.ex n : ℝ) * presU M L n A k z) -
            (0 - 1 - ∑ n ∈ act, (L.ex n : ℝ) * presUR M L (some R) n A k z) =
          -(∑ n ∈ act, (L.ex n : ℝ) * (presU M L n A k z - presUR M L (some R) n A k z)) := by
        have h1 : ∑ n ∈ act, (L.ex n : ℝ) * presU M L n A k z -
              ∑ n ∈ act, (L.ex n : ℝ) * presUR M L (some R) n A k z =
            ∑ n ∈ act, (L.ex n : ℝ) * (presU M L n A k z - presUR M L (some R) n A k z) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun n _ => by ring
        linarith
      rw [hsub, abs_neg]
      have hlin : |∑ n ∈ act, (L.ex n : ℝ) *
            (presU M L n A k z - presUR M L (some R) n A k z)| ≤ 2 * Tz z := by
        calc _ ≤ ∑ n ∈ act, |(L.ex n : ℝ) *
                  (presU M L n A k z - presUR M L (some R) n A k z)| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ n ∈ act, 2 * |presU M L n A k z - presUR M L (some R) n A k z| := by
                refine Finset.sum_le_sum fun n hn => ?_
                rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
                have he2 : (L.ex n : ℝ) ≤ 2 := by exact_mod_cast presc_trunc_ex_le_two hex hn
                exact mul_le_mul_of_nonneg_right he2 (abs_nonneg _)
          _ = 2 * ∑ n ∈ act, |presU M L n A k z - presUR M L (some R) n A k z| := by
                rw [← Finset.mul_sum]
          _ = 2 * Tz z := by rw [hTz_eq]
      calc presP M A k z * |∑ n ∈ act, (L.ex n : ℝ) *
              (presU M L n A k z - presUR M L (some R) n A k z)|
          ≤ 1 * (2 * Tz z) := mul_le_mul hp.2 hlin (abs_nonneg _) zero_le_one
        _ = 2 * Tz z := one_mul _
    calc ∑ z ∈ killSet, |presP M A k z *
            ((presJ M L kt none A k z - 1 - ∑ n ∈ act, (L.ex n : ℝ) * presU M L n A k z) -
             (presJ M L kt (some R) A k z - 1 -
                ∑ n ∈ act, (L.ex n : ℝ) * presUR M L (some R) n A k z))|
        ≤ ∑ z ∈ killSet, 2 * Tz z := Finset.sum_le_sum hpt
      _ = 2 * ∑ z ∈ killSet, 1 * Tz z := by rw [← Finset.mul_sum]; simp
      _ ≤ 2 * (Real.sqrt (∑ _z ∈ killSet, (1 : ℝ) ^ 2) *
            Real.sqrt (∑ z ∈ killSet, Tz z ^ 2)) :=
          mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) zero_le_two
      _ ≤ 2 * (Real.sqrt ((3 * d : ℝ) * m) * Real.sqrt (C₂ * m * δ ^ 2)) := by
          gcongr
          · simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
            exact presc_trunc_killSet_card_le hd G hdeg T L kt k killSet fun _ hz =>
              (Finset.mem_filter.1 hz).2
          · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => sq_nonneg _).trans hTl2
      _ = 2 * Real.sqrt ((3 * d : ℝ) * C₂) * m * δ := by
          rw [presc_trunc_sqrt_prod_eq (by positivity) hC₂ hm0 hδ]; ring
  -- Bound on nonKill
  have hNonKill_bound :
      |∑ z ∈ nonKill, presP M A k z *
        ((presJ M L kt none A k z - 1 - ∑ n ∈ act, (L.ex n : ℝ) * presU M L n A k z) -
         (presJ M L kt (some R) A k z - 1 -
            ∑ n ∈ act, (L.ex n : ℝ) * presUR M L (some R) n A k z))| ≤
      5 * Real.exp (2 * C₁) * C₂ * m * δ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hpt : ∀ z ∈ nonKill,
        |presP M A k z *
          ((presJ M L kt none A k z - 1 - ∑ n ∈ act, (L.ex n : ℝ) * presU M L n A k z) -
           (presJ M L kt (some R) A k z - 1 -
              ∑ n ∈ act, (L.ex n : ℝ) * presUR M L (some R) n A k z))| ≤
        5 * Real.exp (2 * C₁) * (Az z * Tz z) := by
      intro z hz
      have hnk : ¬ kill z := (Finset.mem_filter.1 hz).2
      have hJ1 : presJ M L kt none A k z = ∏ n ∈ act, (1 + presU M L n A k z) ^ L.ex n := by
        unfold presJ; exact if_neg hnk
      have hJ2 : presJ M L kt (some R) A k z =
          ∏ n ∈ act, (1 + presUR M L (some R) n A k z) ^ L.ex n := by
        unfold presJ; exact if_neg hnk
      have hp := presc_trunc_presP_mem G T b hb hε1 A k z
      rw [hJ1, hJ2, abs_mul, abs_of_nonneg hp.1]
      have hdiff := presc_trunc_prod_sub_lin_diff act L.ex
        (fun n => presU M L n A k z) (fun n => presUR M L (some R) n A k z)
        (fun n hn => presc_trunc_ex_le_two hex hn)
        (fun n _ => presc_trunc_presUR_abs_le G T b L ε R n A k z)
      rw [hTz_eq z] at hdiff
      have hexp : Real.exp (2 * Az z) ≤ Real.exp (2 * C₁) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hAsup z) zero_le_two)
      have hAz0 : 0 ≤ Az z := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have h3 : |(∏ n ∈ act, (1 + presU M L n A k z) ^ L.ex n - 1 -
              ∑ n ∈ act, (L.ex n : ℝ) * presU M L n A k z) -
            (∏ n ∈ act, (1 + presUR M L (some R) n A k z) ^ L.ex n - 1 -
              ∑ n ∈ act, (L.ex n : ℝ) * presUR M L (some R) n A k z)| ≤
          5 * Real.exp (2 * C₁) * (Az z * Tz z) := by
        calc _ ≤ 5 * Real.exp (2 * Az z) * Az z * Tz z := hdiff
          _ ≤ 5 * Real.exp (2 * C₁) * Az z * Tz z := by gcongr
          _ = 5 * Real.exp (2 * C₁) * (Az z * Tz z) := by ring
      calc presP M A k z * _ ≤ 1 * (5 * Real.exp (2 * C₁) * (Az z * Tz z)) :=
            mul_le_mul hp.2 h3 (abs_nonneg _) zero_le_one
        _ = 5 * Real.exp (2 * C₁) * (Az z * Tz z) := one_mul _
    calc ∑ z ∈ nonKill, |presP M A k z *
            ((presJ M L kt none A k z - 1 - ∑ n ∈ act, (L.ex n : ℝ) * presU M L n A k z) -
             (presJ M L kt (some R) A k z - 1 -
                ∑ n ∈ act, (L.ex n : ℝ) * presUR M L (some R) n A k z))|
        ≤ ∑ z ∈ nonKill, 5 * Real.exp (2 * C₁) * (Az z * Tz z) := Finset.sum_le_sum hpt
      _ = 5 * Real.exp (2 * C₁) * ∑ z ∈ nonKill, Az z * Tz z := by rw [← Finset.mul_sum]
      _ ≤ 5 * Real.exp (2 * C₁) *
            (Real.sqrt (∑ z ∈ nonKill, Az z ^ 2) * Real.sqrt (∑ z ∈ nonKill, Tz z ^ 2)) :=
          mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (by positivity)
      _ ≤ 5 * Real.exp (2 * C₁) *
            (Real.sqrt (C₂ * m) * Real.sqrt (C₂ * m * δ ^ 2)) := by
          gcongr
          · exact hAnk nonKill fun z hz n hn hdist => (Finset.mem_filter.1 hz).2 ⟨n, hn, hdist⟩
          · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => sq_nonneg _).trans hTl2
      _ = 5 * Real.exp (2 * C₁) * C₂ * m * δ := by
          rw [presc_trunc_sqrt_prod_eq hC₂ hC₂ hm0 hδ, Real.sqrt_mul_self hC₂]; ring
  -- Bound on D2
  have hD2_bound :
      |∑ z, ∑ n ∈ act, (L.ex n : ℝ) * (presP M A k z - presPv M L n A k z) *
          (presU M L n A k z - presUR M L (some R) n A k z)| ≤
      2 * Real.sqrt (C₁ * C₂) * m * δ := by
    rw [Finset.sum_comm]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hpt : ∀ n ∈ act,
        |∑ z, (L.ex n : ℝ) * (presP M A k z - presPv M L n A k z) *
            (presU M L n A k z - presUR M L (some R) n A k z)| ≤
        2 * Real.sqrt (C₁ * C₂) * δ := by
      intro n hn
      have hfac : ∑ z, (L.ex n : ℝ) * (presP M A k z - presPv M L n A k z) *
            (presU M L n A k z - presUR M L (some R) n A k z) =
          (L.ex n : ℝ) * ∑ z, (presP M A k z - presPv M L n A k z) *
            (presU M L n A k z - presUR M L (some R) n A k z) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hfac, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hcs : |∑ z, (presP M A k z - presPv M L n A k z) *
            (presU M L n A k z - presUR M L (some R) n A k z)| ≤
          Real.sqrt (C₁ * C₂) * δ := by
        calc |∑ z, (presP M A k z - presPv M L n A k z) *
                (presU M L n A k z - presUR M L (some R) n A k z)|
            ≤ ∑ z, |(presP M A k z - presPv M L n A k z) *
                (presU M L n A k z - presUR M L (some R) n A k z)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ z, |presP M A k z - presPv M L n A k z| *
                |presU M L n A k z - presUR M L (some R) n A k z| :=
              Finset.sum_congr rfl fun _ _ => abs_mul _ _
          _ ≤ Real.sqrt (∑ z, |presP M A k z - presPv M L n A k z| ^ 2) *
                Real.sqrt (∑ z, |presU M L n A k z - presUR M L (some R) n A k z| ^ 2) :=
              Real.sum_mul_le_sqrt_mul_sqrt _ _ _
          _ = Real.sqrt (∑ z, (presP M A k z - presPv M L n A k z) ^ 2) *
                Real.sqrt (∑ z, (if (R : ℕ∞) < (restr G T).edist (L.x n) z then
                  presU M L n A k z else 0) ^ 2) := by
              simp_rw [sq_abs]
              congr 2
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [presc_trunc_presU_sub_presUR]
          _ ≤ Real.sqrt C₁ * Real.sqrt (C₂ * δ ^ 2) :=
              mul_le_mul (Real.sqrt_le_sqrt (hp2 n hn)) (Real.sqrt_le_sqrt (hTind n hn))
                (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          _ = Real.sqrt (C₁ * C₂) * δ := by
              rw [← Real.sqrt_mul hC₁, ← mul_assoc, Real.sqrt_mul (mul_nonneg hC₁ hC₂),
                Real.sqrt_sq hδ]
      have he2 : (L.ex n : ℝ) ≤ 2 := by exact_mod_cast presc_trunc_ex_le_two hex hn
      calc (L.ex n : ℝ) * |∑ z, (presP M A k z - presPv M L n A k z) *
              (presU M L n A k z - presUR M L (some R) n A k z)|
          ≤ 2 * (Real.sqrt (C₁ * C₂) * δ) := mul_le_mul he2 hcs (abs_nonneg _) zero_le_two
        _ = 2 * Real.sqrt (C₁ * C₂) * δ := by ring
    calc ∑ n ∈ act, |∑ z, (L.ex n : ℝ) * (presP M A k z - presPv M L n A k z) *
            (presU M L n A k z - presUR M L (some R) n A k z)|
        ≤ ∑ _n ∈ act, (2 * Real.sqrt (C₁ * C₂) * δ) := Finset.sum_le_sum hpt
      _ = 2 * Real.sqrt (C₁ * C₂) * m * δ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have h1 := abs_add_le
    (∑ z, presP M A k z *
      ((presJ M L kt none A k z - 1 - ∑ n ∈ act, (L.ex n : ℝ) * presU M L n A k z) -
       (presJ M L kt (some R) A k z - 1 -
          ∑ n ∈ act, (L.ex n : ℝ) * presUR M L (some R) n A k z)))
    (∑ z, ∑ n ∈ act, (L.ex n : ℝ) * (presP M A k z - presPv M L n A k z) *
      (presU M L n A k z - presUR M L (some R) n A k z))
  have h2 : |∑ z, presP M A k z *
      ((presJ M L kt none A k z - 1 - ∑ n ∈ act, (L.ex n : ℝ) * presU M L n A k z) -
       (presJ M L kt (some R) A k z - 1 -
          ∑ n ∈ act, (L.ex n : ℝ) * presUR M L (some R) n A k z))| ≤
      2 * Real.sqrt ((3 * d : ℝ) * C₂) * m * δ + 5 * Real.exp (2 * C₁) * C₂ * m * δ := by
    rw [hD1_split]
    exact (abs_add_le _ _).trans (add_le_add hKill_bound hNonKill_bound)
  linarith

/-- Assigned truncated sum bound `|presAssigned| ≤ C_R` (`prescribed.tex:102`). -/
private lemma presc_trunc_assigned_abs_le {d : ℕ} (hd : 2 ≤ d) {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1) {T : Finset V} {b : V → ℝ}
    (hb : ∀ x ∈ T, 0 < b x ∧ b x ≤ lamc d) {L : PresList V} {ε : ℝ} (hε1 : ε < 1)
    {kt : ℕ → ℕ} {A : Finset V} {k R n : ℕ} {C₁ : ℝ}
    (hex : ∀ n < L.N, 1 ≤ L.ex n ∧ L.ex n ≤ 2)
    (hAsup : ∀ z, ∑ n' ∈ presAct L kt k, |presU (presM G T b ε) L n' A k z| ≤ C₁) :
    |presAssigned (presM G T b ε) L kt R A k n| ≤
      (3 * (d : ℝ) ^ R) * (Real.exp (2 * C₁) + 1 + 4 * C₁) := by
  classical
  set M := presM G T b ε
  set act := presAct L kt k
  set ball := SCArms.N.geo_cnt_ball (restr G T) (L.x n) R
  have hpt : ∀ z, |presTerm M L kt (some R) A k z| ≤ Real.exp (2 * C₁) + 1 + 4 * C₁ := by
    intro z
    unfold presTerm
    have hp := presc_trunc_presP_mem G T b hb hε1 A k z
    have hJ : |presJ M L kt (some R) A k z| ≤ Real.exp (2 * C₁) :=
      presc_trunc_presJ_abs_le hex hAsup (some R) z
    have hsum1 : |∑ n' ∈ act, (L.ex n' : ℝ) * presUR M L (some R) n' A k z| ≤ 2 * C₁ := by
      calc _ ≤ ∑ n' ∈ act, |(L.ex n' : ℝ) * presUR M L (some R) n' A k z| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n' ∈ act, 2 * |presU M L n' A k z| := by
              refine Finset.sum_le_sum fun n' hn' => ?_
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
              have he2 : (L.ex n' : ℝ) ≤ 2 := by exact_mod_cast presc_trunc_ex_le_two hex hn'
              exact mul_le_mul he2 (presc_trunc_presUR_abs_le G T b L ε R n' A k z)
                (abs_nonneg _) zero_le_two
        _ = 2 * ∑ n' ∈ act, |presU M L n' A k z| := by rw [← Finset.mul_sum]
        _ ≤ 2 * C₁ := mul_le_mul_of_nonneg_left (hAsup z) zero_le_two
    have hsum2 : |∑ n' ∈ act, (L.ex n' : ℝ) * (presP M A k z - presPv M L n' A k z) *
          presUR M L (some R) n' A k z| ≤ 2 * C₁ := by
      calc _ ≤ ∑ n' ∈ act, |(L.ex n' : ℝ) * (presP M A k z - presPv M L n' A k z) *
                presUR M L (some R) n' A k z| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n' ∈ act, 2 * |presU M L n' A k z| := by
              refine Finset.sum_le_sum fun n' hn' => ?_
              rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
              have hpv := presc_trunc_presPv_mem G T b hb L hε1 n' A k z
              have hppv : |presP M A k z - presPv M L n' A k z| ≤ 1 := by
                rw [abs_le]; constructor <;> linarith
              have he2 : (L.ex n' : ℝ) ≤ 2 := by exact_mod_cast presc_trunc_ex_le_two hex hn'
              have h1 : (L.ex n' : ℝ) * |presP M A k z - presPv M L n' A k z| ≤ 2 := by
                calc _ ≤ 2 * 1 := mul_le_mul he2 hppv (abs_nonneg _) zero_le_two
                  _ = 2 := mul_one 2
              exact mul_le_mul h1 (presc_trunc_presUR_abs_le G T b L ε R n' A k z)
                (abs_nonneg _) zero_le_two
        _ = 2 * ∑ n' ∈ act, |presU M L n' A k z| := by rw [← Finset.mul_sum]
        _ ≤ 2 * C₁ := mul_le_mul_of_nonneg_left (hAsup z) zero_le_two
    have hpart1 : |presP M A k z * (presJ M L kt (some R) A k z - 1 -
          ∑ n' ∈ act, (L.ex n' : ℝ) * presUR M L (some R) n' A k z)| ≤
        Real.exp (2 * C₁) + 1 + 2 * C₁ := by
      rw [abs_mul, abs_of_nonneg hp.1]
      have hmid : |presJ M L kt (some R) A k z - 1 -
            ∑ n' ∈ act, (L.ex n' : ℝ) * presUR M L (some R) n' A k z| ≤
          Real.exp (2 * C₁) + 1 + 2 * C₁ := by
        have h1 := abs_sub (presJ M L kt (some R) A k z - 1)
          (∑ n' ∈ act, (L.ex n' : ℝ) * presUR M L (some R) n' A k z)
        have h2 := abs_sub (presJ M L kt (some R) A k z) 1
        rw [abs_one] at h2
        linarith
      calc presP M A k z * _ ≤ 1 * (Real.exp (2 * C₁) + 1 + 2 * C₁) :=
            mul_le_mul hp.2 hmid (abs_nonneg _) zero_le_one
        _ = Real.exp (2 * C₁) + 1 + 2 * C₁ := one_mul _
    exact (abs_add_le _ _).trans (by linarith)
  have hsub : univ.filter (fun z => presNearest M L kt R k z n) ⊆ ball := by
    intro z hz
    have hnr := (Finset.mem_filter.1 hz).2
    rw [SCArms.N.geo_cnt_mem_ball]
    exact hnr.2.1
  have hcard : (ball.card : ℝ) ≤ 3 * (d : ℝ) ^ R := by
    exact_mod_cast SCArms.N.geo_cnt_ball_card hd (presc_trunc_restr_degree_le G hdeg T) (L.x n) R
  have hC_nn : 0 ≤ Real.exp (2 * C₁) + 1 + 4 * C₁ := by
    have h0 : 0 ≤ C₁ := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans (hAsup (L.x n))
    linarith [Real.exp_pos (2 * C₁)]
  unfold presAssigned
  calc |∑ z, if presNearest M L kt R k z n then presTerm M L kt (some R) A k z else 0|
      = |∑ z ∈ univ.filter (fun z => presNearest M L kt R k z n),
          presTerm M L kt (some R) A k z| := by
        rw [Finset.sum_filter]
    _ ≤ ∑ z ∈ univ.filter (fun z => presNearest M L kt R k z n),
          |presTerm M L kt (some R) A k z| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _z ∈ univ.filter (fun z => presNearest M L kt R k z n),
          (Real.exp (2 * C₁) + 1 + 4 * C₁) := Finset.sum_le_sum fun z _ => hpt z
    _ ≤ ∑ _z ∈ ball, (Real.exp (2 * C₁) + 1 + 4 * C₁) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hC_nn
    _ = (ball.card : ℝ) * (Real.exp (2 * C₁) + 1 + 4 * C₁) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * (d : ℝ) ^ R) * (Real.exp (2 * C₁) + 1 + 4 * C₁) :=
        mul_le_mul_of_nonneg_right hcard hC_nn

end bounds

/-! ## §4. Main theorem -/

/-- [PRESC-TRUNC] clocks.md (C22); prescribed.tex Lemma `truncdrift` (second half). -/
theorem presc_trunc_proof {d : ℕ} (hd : 2 ≤ d) (H_u : PrescUBoundsStmt d) : PrescTruncStmt d := by
  obtain ⟨⟨C₁, hC₁, hRow⟩, ⟨C₂, c, hC₂, hc, hTail⟩⟩ := H_u
  set K_drift := max (5 * Real.exp (2 * C₁) * C₁) ((3 * d : ℝ) * (1 + 2 * C₁) + 2 * C₁)
  set K_trunc := 2 * Real.sqrt ((3 * d : ℝ) * C₂) + 5 * Real.exp (2 * C₁) * C₂ +
    2 * Real.sqrt (C₁ * C₂)
  set C := max (Real.exp (2 * C₁)) (max K_drift K_trunc)
  have hC_exp : Real.exp (2 * C₁) ≤ C := le_max_left _ _
  have hC_drift : K_drift ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC_trunc : K_trunc ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC0 : 0 ≤ C := (Real.exp_pos _).le.trans hC_exp
  refine ⟨C, c, hC0, hc, ?_, ?_⟩
  · intro V _ _ G _ hdeg T b hb S L ε kt A k hst hex
    have hε1 : ε < 1 := hst.2.2.2.1
    obtain ⟨hU2, hAsup, hAl2⟩ := hRow V G hdeg T b hb S L ε kt A k hst
    obtain ⟨hAl2_s, hTail_s, hTail_tree⟩ := hTail V G hdeg T b hb S L ε kt A k hst
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- (1) Uniform bound on J_z
      intro z
      exact (le_abs_self _).trans
        ((presc_trunc_presJ_abs_le hex hAsup none z).trans hC_exp)
    · -- (2) Uniform bound on |𝓛|
      have h := presc_trunc_drift_abs_le hd hdeg hb hε1 hC₁ hex hU2 hAsup hAl2
      refine h.trans (mul_le_mul_of_nonneg_right hC_drift (by positivity))
    · -- (3) Truncation error at s ≥ S⁻⁶
      intro hs R hR1 hRR0
      have hAnk : ∀ s : Finset V,
          (∀ z ∈ s, ∀ n ∈ presAct L kt k, ¬ (restr G T).edist (L.x n) z ≤ 1) →
          ∑ z ∈ s, (∑ n ∈ presAct L kt k, |presU (presM G T b ε) L n A k z|) ^ 2 ≤
            C₂ * ((presAct L kt k).card : ℝ) := fun s _ =>
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
          fun _ _ _ => sq_nonneg _).trans (hAl2_s hs)
      obtain ⟨hTl2, hTind⟩ := hTail_s hs R hR1 hRR0
      have hδ : 0 ≤ Real.exp (-(c * R)) + ((S : ℝ) ^ 10)⁻¹ := by positivity
      have h := presc_trunc_diff_abs_le hd hdeg hb hε1 hC₁ hC₂ hδ hex
        (fun n hn => (hU2 n hn).2) hAsup hAnk hTl2 hTind
      refine h.trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC_trunc (Nat.cast_nonneg _)) hδ
    · -- (4) Tree truncation error at k = 0, A = ∅
      intro htree hk0 hA0 R hR1
      have hAnk : ∀ s : Finset V,
          (∀ z ∈ s, ∀ n ∈ presAct L kt k, ¬ (restr G T).edist (L.x n) z ≤ 1) →
          ∑ z ∈ s, (∑ n ∈ presAct L kt k, |presU (presM G T b ε) L n A k z|) ^ 2 ≤
            C₂ * ((presAct L kt k).card : ℝ) := by
        intro s hs
        obtain ⟨hT1, _⟩ := hTail_tree htree hk0 hA0 1 le_rfl
        have heq : ∑ z ∈ s, (∑ n ∈ presAct L kt k, |presU (presM G T b ε) L n A k z|) ^ 2 =
            ∑ z ∈ s, (∑ n ∈ presAct L kt k, if ((1 : ℕ) : ℕ∞) < (restr G T).edist (L.x n) z then
              |presU (presM G T b ε) L n A k z| else 0) ^ 2 := by
          refine Finset.sum_congr rfl fun z hz => ?_
          congr 1
          refine Finset.sum_congr rfl fun n hn => ?_
          have hlt : ((1 : ℕ) : ℕ∞) < (restr G T).edist (L.x n) z := by
            simpa using lt_of_not_ge (hs z hz n hn)
          rw [if_pos hlt]
        rw [heq]
        have hexp1 : Real.exp (-(c * (1 : ℕ))) ^ 2 ≤ 1 := by
          have h1 : Real.exp (-(c * (1 : ℕ))) ≤ 1 := by
            rw [Real.exp_le_one_iff]; simp; linarith
          nlinarith [Real.exp_pos (-(c * (1 : ℕ)))]
        calc _ ≤ ∑ z, (∑ n ∈ presAct L kt k,
                if ((1 : ℕ) : ℕ∞) < (restr G T).edist (L.x n) z then
                  |presU (presM G T b ε) L n A k z| else 0) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
                fun _ _ _ => sq_nonneg _
          _ ≤ C₂ * ((presAct L kt k).card : ℝ) * Real.exp (-(c * (1 : ℕ))) ^ 2 := hT1
          _ ≤ C₂ * ((presAct L kt k).card : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left hexp1 (mul_nonneg hC₂ (Nat.cast_nonneg _))
          _ = C₂ * ((presAct L kt k).card : ℝ) := mul_one _
      obtain ⟨hTl2, hTind⟩ := hTail_tree htree hk0 hA0 R hR1
      have hδ : 0 ≤ Real.exp (-(c * R)) := (Real.exp_pos _).le
      have h := presc_trunc_diff_abs_le hd hdeg hb hε1 hC₁ hC₂ hδ hex
        (fun n hn => (hU2 n hn).2) hAsup hAnk hTl2 hTind
      refine h.trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC_trunc (Nat.cast_nonneg _)) hδ
  · -- (5) Assigned truncated sum bound
    intro R _
    refine ⟨(3 * (d : ℝ) ^ R) * (Real.exp (2 * C₁) + 1 + 4 * C₁), by positivity, ?_⟩
    intro V _ _ G _ hdeg T b hb S L ε kt A k hst hex _ n _
    obtain ⟨_, hAsup, _⟩ := hRow V G hdeg T b hb S L ε kt A k hst
    exact presc_trunc_assigned_abs_le hd hdeg hb hst.2.2.2.1 hex hAsup

end N
end SM
end SCClkSib
end CritFPTAS
