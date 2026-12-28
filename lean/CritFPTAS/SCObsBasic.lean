import CritFPTAS.SCObsDefs

/-!
# SC-OBS (obligation `scobs`): node-free helper lemmas (sorry-free)

Round-1 plan (report `formalization/reports/SCOBS-design.md` §11). This module holds, **verbatim**,
the node-free part of the frozen template `SCObs.lean` (lines 37–179 of the v0 file, sha256
`5331f7e3…c846`): the elementary facts `eRep_nonneg`, `L0_nonneg`, `Nk_nonneg`, `Kobs_nonneg`,
`KSel_nonneg`, `KRem_nonneg`, `Jobs_nonneg`, `qObs_nonneg`, `qObs_le_zero`, `obsMoment_pos`, and
the proved lemmas `lr_sum`, `gronwall_rec_lt`. It imports only `SCObsDefs`, so node proof files
(`SCObsN_*.lean`) and the final assembly `SCObsFinal.lean` can use these lemmas without importing
the templates `SCObsNodes`/`SCObs` (which contain `sorry`). It is never imported together with
`SCObs.lean` (same declaration names).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCObs

open Finset SimpleGraph Walks SCGreen SCClock Filter Topology

/-! ## Elementary facts -/

section basic

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] (d : ℕ)

lemma eRep_nonneg (v : V) : 0 ≤ eRep H d v := by
  unfold eRep
  refine sum_nonneg fun l _ => sum_nonneg fun a _ => ?_
  split_ifs
  · positivity
  · exact le_rfl

lemma L0_nonneg (D : Finset V) (v : V) : 0 ≤ L0 H d D v := by
  unfold L0
  split_ifs
  · exact zero_le_one
  · exact sum_nonneg fun x _ => by positivity

lemma Nk_nonneg (D : Finset V) (b : ℝ) (k : ℕ) (f : V → ℝ) : 0 ≤ Nk D b k f := by
  unfold Nk
  refine Real.rpow_nonneg (mul_nonneg (by positivity) (sum_nonneg fun z _ => ?_)) _
  exact Real.rpow_nonneg (abs_nonneg _) _

lemma Kobs_nonneg (D : Finset V) (b : ℝ) (v : V) : 0 ≤ Kobs H d D b v :=
  sum_nonneg fun _ _ => Real.rpow_nonneg (Nk_nonneg _ _ _ _) _

lemma KSel_nonneg (D : Finset V) (b : ℝ) (v : V) : 0 ≤ KSel H d D b v :=
  sum_nonneg fun _ _ => Real.rpow_nonneg (Nk_nonneg _ _ _ _) _

lemma KRem_nonneg (D : Finset V) (b : ℝ) (v : V) : 0 ≤ KRem H d D b v :=
  sum_nonneg fun _ _ => Real.rpow_nonneg (Nk_nonneg _ _ _ _) _

lemma Jobs_nonneg (D : Finset V) (b : ℝ) (v : V) : 0 ≤ Jobs H d D b v := by
  unfold Jobs
  split_ifs with h
  · obtain ⟨z, hz⟩ := h
    exact le_trans (Real.rpow_nonneg (greenFn_nonneg H d v z) _)
      (le_sup' (fun z => greenFn H d v z ^ (1 + 1 / b)) hz)
  · exact le_rfl

lemma qObs_nonneg (D : Finset V) (b C c : ℝ) (i : V) (t : ℝ) : 0 ≤ qObs H d D b C c i t := by
  unfold qObs; positivity

/-- `q_i` is largest at `t = 0` (each summand decreases in `t ≥ 0`). -/
lemma qObs_le_zero (D : Finset V) (b : ℝ) {C c : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c) (i : V) {t : ℝ}
    (ht : 0 ≤ t) : qObs H d D b C c i t ≤ qObs H d D b C c i 0 := by
  unfold qObs
  refine pow_le_pow_left₀ (sum_nonneg fun j _ => Real.sqrt_nonneg _)
    (sum_le_sum fun j _ => Real.sqrt_le_sqrt ?_) 2
  have hN : 0 ≤ Nk D b (2 ^ j) (Mk H d D i (2 ^ j)) ^ (1 + 1 / b) :=
    Real.rpow_nonneg (Nk_nonneg _ _ _ _) _
  have hmin : 0 ≤ min t 1 := le_min ht zero_le_one
  have h1 : Real.exp (-(c * 2 ^ j * min t 1 + c * t)) ≤
      Real.exp (-(c * 2 ^ j * min (0 : ℝ) 1 + c * 0)) := by
    rw [Real.exp_le_exp]
    have : 0 ≤ c * 2 ^ j * min t 1 + c * t := by positivity
    have h0 : min (0 : ℝ) 1 = 0 := min_eq_left zero_le_one
    rw [h0]; linarith
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- The left side of (O1) is positive (so its logarithm is the source's quantity). -/
lemma obsMoment_pos {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) (D : Finset V) (w : V → ℝ) (c : ℝ) :
    0 < obsMoment H lam D w c := by
  unfold obsMoment hcE
  refine div_pos ?_ (Zw_pos (G := H) hlam univ)
  refine sum_pos' (fun J _ => mul_nonneg (prod_nonneg fun v _ => hlam v) (Real.exp_pos _).le)
    ⟨∅, empty_mem_indepSets (G := H) univ, ?_⟩
  simp [Real.exp_pos]

end basic

/-- **Summation of the step exponents** (observations.md §3: "The integral is at most
`C Σ_i w_i(K_i² + J_i²)`"): `Σ_{k<K} ε q_k B(k+1) = A Σ_{k<j<K} (εq_k)(εq_j) ≤ A Q²`. -/
theorem lr_sum {V : Type*} [Fintype V] (w J : V → ℝ) (q : V → ℝ → ℝ) {A ε θ Cs : ℝ} (C' : ℝ)
    (K : ℕ) (hw : ∀ i, 0 ≤ w i) (hq : ∀ i t, 0 ≤ q i t) (hA : 0 ≤ A)
    (hε : 0 ≤ ε) (hθ : 0 ≤ θ) (hCs : 0 ≤ Cs) :
    ∑ k ∈ range K, stepExp A ε θ Cs C' w J q K k ≤
      θ * Cs * ∑ i, w i * (A * Qsum ε q K i ^ 2 + J i * Qsum ε q K i) +
        C' * K * ε ^ ((4 : ℝ) / 3) := by
  have hpen : ∀ i k, penB A ε q K (k + 1) i ≤ A * Qsum ε q K i := by
    intro i k
    unfold penB Qsum
    refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_ ?_) hA
    · intro j hj
      rw [mem_Ico] at hj
      exact mem_range.mpr hj.2
    · intro j _ _
      exact mul_nonneg hε (hq i _)
  unfold stepExp
  rw [sum_add_distrib]
  have h2 : ∑ k ∈ range K, C' * ε ^ ((4 : ℝ) / 3) = C' * K * ε ^ ((4 : ℝ) / 3) := by
    rw [sum_const, card_range, nsmul_eq_mul]; ring
  rw [h2]
  refine add_le_add_left ?_ _
  have h1 : ∑ k ∈ range K, ε * θ * Cs * ∑ i, w i * q i (gridT ε k) *
        (penB A ε q K (k + 1) i + J i) =
      θ * Cs * ∑ i, w i * ∑ k ∈ range K, ε * q i (gridT ε k) *
        (penB A ε q K (k + 1) i + J i) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  rw [h1]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i))
    (mul_nonneg hθ hCs)
  calc ∑ k ∈ range K, ε * q i (gridT ε k) * (penB A ε q K (k + 1) i + J i)
      ≤ ∑ k ∈ range K, ε * q i (gridT ε k) * (A * Qsum ε q K i + J i) :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (add_le_add (hpen i k) le_rfl)
          (mul_nonneg hε (hq i _))
    _ = Qsum ε q K i * (A * Qsum ε q K i + J i) := by rw [← sum_mul]; rfl
    _ = A * Qsum ε q K i ^ 2 + J i * Qsum ε q K i := by ring

/-- **Discrete Grönwall on a finite horizon** (adapted from `SCClock.ClockData.gronwall_rec`, same
proof): the one-step bound is needed only for the steps `k < K`. -/
theorem gronwall_rec_lt {V : Type*} [DecidableEq V] {M : ClockData V} (hM : M.Valid)
    (F : List (Finset V) → ℝ) (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k) :
    ∀ K : ℕ, (∀ k < K, ∀ r ∈ M.recs k, M.recordProb r ≠ 0 →
      ∑ N ∈ M.B.powerset, M.transProb (annSet r) k N * F (N :: r) ≤ c k * F r) →
      ∑ r ∈ M.recs K, M.recordProb r * F r ≤ (∏ k ∈ range K, c k) * F [] := by
  intro K
  induction K with
  | zero =>
    intro _
    have h1 : M.recordProb [] = 1 := by
      simpa [ClockData.recs] using ClockData.sum_recordProb hM 0
    simp [ClockData.recs, h1]
  | succ K ih =>
    intro h
    have ih' := ih fun k hk => h k (Nat.lt_succ_of_lt hk)
    rw [ClockData.sum_recs_succ hM K, prod_range_succ]
    calc ∑ r ∈ M.recs K, M.recordProb r *
          ∑ N ∈ M.B.powerset, M.transProb (annSet r) K N * F (N :: r)
        ≤ ∑ r ∈ M.recs K, M.recordProb r * (c K * F r) := by
          refine sum_le_sum fun r hr => ?_
          by_cases h0 : M.recordProb r = 0
          · simp [h0]
          · exact mul_le_mul_of_nonneg_left (h K (Nat.lt_succ_self K) r hr h0)
              (ClockData.recordProb_nonneg hM r)
      _ = c K * ∑ r ∈ M.recs K, M.recordProb r * F r := by
          rw [mul_sum]; exact sum_congr rfl fun r _ => by ring
      _ ≤ c K * ((∏ k ∈ range K, c k) * F []) := mul_le_mul_of_nonneg_left ih' (hc K)
      _ = _ := by ring

end CritFPTAS.SCObs
