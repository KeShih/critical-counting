import CritFPTAS.SCArmsDefsPlan
import CritFPTAS.SCArmsAssembly
import CritFPTAS.sngreenN_class_supermart
import CritFPTAS.sngreenN_barePath_wpre
import CritFPTAS.SCGreenFore

/-!
# SC-ARMS node [A3] `a3_static`: proof (the frozen type `A3Stmt`, from [A3-TC] and [A3-ROUTE])

Source (arms.md:28–50): "For `M>0`, sufficiently small fixed `ξ>0`, and sufficiently large fixed `J`,
`Σ_v d^{−2r(v)}e^{ξr(v)}(1+r(v))^M B_0(v)^J ≤ CZ` (A3). … A first discrepancy of at least `t` …
requires the bare probability of these obstructions within `R=⌈Ct^{−2}⌉` further steps to be at least
`ct²`. … Prepend to each obstructed route the arm from its pivot through the root to `v`. … This bounds
the total forecast cost by `C(a+R+4)Z` using forest §1. … One may take `J>5`." Used at `M = UJ = 24`,
`J = 6`, `ξ = 0`.

Frozen statement: `A3Stmt` (`SCArmsDefsNodes.lean:146`; template `SCArmsNodes.lean:49`). Plan
signature (`scratch/scarms/plan/PlanSigs.lean:83`): `N.a3_static hd (H_a3_tc : A3TcStmt d)
(H_a3_route : A3RouteStmt d) : A3Stmt d`; the two hypotheses are the frozen sub-node propositions of
`SCArmsDefsPlan.lean` (sha256 `805de1f548c528563601b50dfcefbfb7fa00340f3f1ee38b9d4ba15f554049f8`),
verbatim, as the `may_assume` binders.

## Proof

Constants (all fixed before the problem): `C_T` of [A3-TC], `C_R` of [A3-ROUTE], `K = C_T + 1`,
`T ≥ Σ_a d^{−a}(a+1)^{25}`, `G ≥ Σ_k 4^{−k}` (`a3_static_polygeo`), the cost norm
`M_F = 20 G T + 1`; the charge has rate `1/(2M_F)` (`SCForest.isCharge_of_unifRem`) and the final
constant is `C = 4K⁶C_R(1+M_F) + K⁶T`.

* **Pointwise** (`a3_static_pt`). With `m(R) = obsMass(v, R)` (`m(0) = 0`: no first obstruction is
  the empty word) [A3-TC] gives `B ≤ K` and, for `R_k = 16·4^k`, `K/√(R_k+1) ≤ K 2^{−k}/4`. If
  `2^{−k−1} < B/K ≤ 2^{−k}` then `K√m(R_k) ≥ B/2`, so `B⁶ ≤ 4K⁶ 16^{−k} m(R_k)`; truncation at
  `k ≤ K_c` leaves `B⁶ ≤ K⁶ 2^{−K_c}`. So `B⁶ ≤ 4K⁶ Σ_{k≤K_c} 16^{−k} m(R_k) + K⁶ 2^{−K_c}`.
* **Sum over the active trees** (`a3_static_sum_rooted`). Drop `i(v) ∈ Y'` (nonnegative terms), apply
  the pointwise bound with `K_c = |V|`; the residue is `≤ K⁶ 2^{−|V|} |V| T ≤ K⁶ T`.
* **Depths** (`a3_static_regroup`): every rooted depth is `< |V|`; group by depth `a`, and apply
  [A3-ROUTE] at `(a, R_k)` on the prefix `wpre w t`.
* **Forecast** (`a3_static_fc`): `a_s = Σ_{k≤|V|} Σ_{a<|V|} 16^{−k}(1+a)^{24} d^{−a}
  bareWindow(a+R_k+4)_s`; nonnegative, and its cost norm is
  `≤ Σ_{k,a} 16^{−k}(1+a)^{24}d^{−a}(a+R_k+4) ≤ 20 G T` (`SCGreen.bare_window_unifRem`, linearity of
  `remSum`: `s1_remSum_add`, `s1_remSum_smul`).
* **Prefix bookkeeping** (`a3_static_prefix_sum`): `Σ_{j≤t} a_j(P_j) ≤ cumSum_N + M_F`
  (`a3_static_cumSum_ge` for `j < t`, the row `j = t` by the cost norm; `cumSum ≥ 0`
  from the charge property `Z ≥ 1`), with
  `wpre (wpre w t) j = wpre w j` (`SCGreen.class_supermart_wpre_wpre`).
* **Hypotheses of [A3-TC] on `exH P l`**: degree `≤ d+1` (`SCArms.exH_degree_le`), degree `≤ d` at
  the roots (`a3_static_root_deg`: a root is adjacent in `G[S]` to the removed path,
  `DirectedProblem.GS_degree_le`), labels in `[0,1]` on `X` (`a3_static_labels`, from `LabelsAdm`).

Reused (exact names): `SCForest.isCharge_of_unifRem` (SCForestCharge);
`SCGreen.class_supermart_wpre_wpre` (sngreenN_class_supermart); `SCGreen.barePath_wpre_self`,
`SCGreen.barePath_wpre_tail` (sngreenN_barePath_wpre); `s1_ext_self`; `SCGreen.bare_window_unifRem`
(SCGreenFore); `s1_remSum_add`, `s1_remSum_smul` (ScaleLemma1); `DirectedProblem.bareSurv_bounds`,
`DirectedProblem.bareLive_closed`, `DirectedProblem.GS_degree_le` (ScaleLocal);
`SCArms.exH_degree_le` (SCArmsAssembly); Mathlib `exists_nat_pow_near_of_lt_one`,
`Finset.sum_fiberwise_of_maps_to`, `Finset.sum_mul_sum`, `Fin.sum_univ_eq_sum_range`,
`SimpleGraph.Walk.bypass_isPath`, `SimpleGraph.Walk.IsPath.length_lt`, `Nat.lt_two_pow_self`,
`Real.le_sqrt`, `Real.sq_sqrt`, `summable_pow_mul_geometric_of_norm_lt_one`,
`summable_geometric_of_lt_one`, `Summable.sum_le_tsum`. Adapted (re-proved, renamed; node files and
upstream proof files `SCForestN_*` are not imported by node files, plan §11.2):
`SCArms.N.a3_tc_mem_wordsLe` (→ `a3_static_len_of_mem_wordsLe`), `covrows_of_row_pt`
(→ `a3_static_le_of_unifRem`), `SCForest.N.same_charged_cumSum_ge` (→ `a3_static_cumSum_ge`),
`SCForest.N.f10_polygeo` (→ `a3_static_polygeo`).

Sorry-free.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCArms
namespace N

open Finset SimpleGraph SCGreen SCForest

/-! ## 1. Pointwise: the static error from [A3-TC] -/

/-- **Pointwise dyadic decomposition.** If `B ≤ K/√(R+1) + K√(m R)` for every `R` and `m 0 = 0`,
then `B⁶ ≤ 4K⁶ Σ_{k≤K_c} 16^{−k} m(16·4^k) + K⁶ 2^{−K_c}`. -/
theorem a3_static_pt {K B : ℝ} (hK : 0 < K) (hB : 0 ≤ B) (m : ℕ → ℝ) (hm : ∀ R, 0 ≤ m R)
    (hm0 : m 0 = 0) (h : ∀ R : ℕ, B ≤ K / Real.sqrt ((R : ℝ) + 1) + K * Real.sqrt (m R))
    (Kc : ℕ) :
    B ^ 6 ≤ 4 * K ^ 6 * ∑ k ∈ range (Kc + 1), (1 / 16 : ℝ) ^ k * m (16 * 4 ^ k) +
      K ^ 6 * (1 / 2 : ℝ) ^ Kc := by
  have hS : 0 ≤ ∑ k ∈ range (Kc + 1), (1 / 16 : ℝ) ^ k * m (16 * 4 ^ k) :=
    sum_nonneg fun k _ => mul_nonneg (by positivity) (hm _)
  have hBK : B ≤ K := by
    have h0 := h 0
    simp only [Nat.cast_zero, zero_add, Real.sqrt_one, div_one, hm0, Real.sqrt_zero, mul_zero,
      add_zero] at h0
    exact h0
  have hK6 : 0 ≤ K ^ 6 := by positivity
  rcases hB.eq_or_lt with h0 | hpos
  · rw [← h0]
    have : (0 : ℝ) ^ 6 = 0 := by norm_num
    rw [this]
    have : 0 ≤ K ^ 6 * (1 / 2 : ℝ) ^ Kc := by positivity
    have : 0 ≤ 4 * K ^ 6 * ∑ k ∈ range (Kc + 1), (1 / 16 : ℝ) ^ k * m (16 * 4 ^ k) := by
      positivity
    linarith
  · obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one (x := B / K) (y := (1 / 2 : ℝ))
      (div_pos hpos hK) ((div_le_one hK).2 hBK) (by norm_num) (by norm_num)
    set x : ℝ := (1 / 2 : ℝ) ^ n with hx
    have hx0 : 0 < x := by positivity
    have hx1 : x ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hup : B ≤ K * x := by
      rw [div_le_iff₀ hK] at hn2; linarith
    have hlow : K * x / 2 < B := by
      rw [pow_succ, lt_div_iff₀ hK] at hn1; linarith
    have hB6 : B ^ 6 ≤ K ^ 6 * x ^ 6 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hB hup 6
    by_cases hnK : n ≤ Kc
    · -- the dyadic scale `n` is kept
      have hR : (((16 * 4 ^ n : ℕ) : ℝ)) = 16 * 4 ^ n := by push_cast; ring
      have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
      have h2x : (2 : ℝ) ^ n * x = 1 := by rw [hx, ← mul_pow]; norm_num
      have hsq : 4 * 2 ^ n ≤ Real.sqrt (((16 * 4 ^ n : ℕ) : ℝ) + 1) := by
        rw [Real.le_sqrt (by positivity) (by positivity), hR, h4]
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
      have hsq0 : 0 < Real.sqrt (((16 * 4 ^ n : ℕ) : ℝ) + 1) :=
        lt_of_lt_of_le (by positivity) hsq
      have hinv : K / Real.sqrt (((16 * 4 ^ n : ℕ) : ℝ) + 1) ≤ K * x / 4 := by
        rw [div_le_iff₀ hsq0]
        have e : K * x / 4 * (4 * 2 ^ n) = K := by
          calc K * x / 4 * (4 * 2 ^ n) = K * (2 ^ n * x) := by ring
            _ = K := by rw [h2x, mul_one]
        have : K * x / 4 * (4 * 2 ^ n) ≤ K * x / 4 * Real.sqrt (((16 * 4 ^ n : ℕ) : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
        linarith
      have hm' := h (16 * 4 ^ n)
      set s : ℝ := Real.sqrt (m (16 * 4 ^ n)) with hs
      have hs0 : 0 ≤ s := Real.sqrt_nonneg _
      have hss : s ^ 2 = m (16 * 4 ^ n) := Real.sq_sqrt (hm _)
      have hKs : B / 2 < K * s := by linarith
      have hB2 : B ^ 2 ≤ 4 * K ^ 2 * m (16 * 4 ^ n) := by
        rw [← hss]
        have h1 : 0 ≤ B / 2 := by linarith
        have h2 : (B / 2) ^ 2 ≤ (K * s) ^ 2 := pow_le_pow_left₀ h1 hKs.le 2
        nlinarith
      have hx4 : x ^ 4 = (1 / 16 : ℝ) ^ n := by
        rw [hx, ← pow_mul, mul_comm, pow_mul]; norm_num
      have hB4 : B ^ 4 ≤ K ^ 4 * x ^ 4 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ hB hup 4
      have key : B ^ 6 ≤ 4 * K ^ 6 * ((1 / 16 : ℝ) ^ n * m (16 * 4 ^ n)) := by
        calc B ^ 6 = B ^ 4 * B ^ 2 := by ring
          _ ≤ (K ^ 4 * x ^ 4) * (4 * K ^ 2 * m (16 * 4 ^ n)) :=
            mul_le_mul hB4 hB2 (by positivity) (by positivity)
          _ = 4 * K ^ 6 * ((1 / 16 : ℝ) ^ n * m (16 * 4 ^ n)) := by rw [hx4]; ring
      have hsingle : (1 / 16 : ℝ) ^ n * m (16 * 4 ^ n) ≤
          ∑ k ∈ range (Kc + 1), (1 / 16 : ℝ) ^ k * m (16 * 4 ^ k) :=
        single_le_sum (f := fun k => (1 / 16 : ℝ) ^ k * m (16 * 4 ^ k))
          (fun k _ => mul_nonneg (by positivity) (hm _)) (mem_range.2 (by omega))
      have e1 := mul_le_mul_of_nonneg_left hsingle (by positivity : (0 : ℝ) ≤ 4 * K ^ 6)
      have e2 : 0 ≤ K ^ 6 * (1 / 2 : ℝ) ^ Kc := by positivity
      linarith
    · -- the residue below the truncation scale
      have hxK : x ≤ (1 / 2 : ℝ) ^ Kc := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hx6 : x ^ 6 ≤ x := pow_le_of_le_one hx0.le hx1 (by norm_num)
      have e1 : 0 ≤ 4 * K ^ 6 * ∑ k ∈ range (Kc + 1), (1 / 16 : ℝ) ^ k * m (16 * 4 ^ k) := by
        positivity
      have e2 : K ^ 6 * x ^ 6 ≤ K ^ 6 * (1 / 2 : ℝ) ^ Kc :=
        mul_le_mul_of_nonneg_left (hx6.trans hxK) hK6
      linarith

/-! ## 2. Graph facts -/

/-- Words of `wordsLe d R` have length at most `R` (adapted from `a3_tc_mem_wordsLe`). -/
theorem a3_static_len_of_mem_wordsLe {d R : ℕ} {γ : List (Fin d)} (h : γ ∈ wordsLe d R) :
    γ.length ≤ R := by
  unfold wordsLe at h
  simp only [mem_biUnion, mem_range, mem_image, mem_univ, true_and] at h
  obtain ⟨k, hk, f, rfl⟩ := h
  rw [List.length_ofFn]; omega

section graph

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
  (X : Finset V)

/-- No first obstruction is the empty word, so the nominal mass within depth `0` vanishes. -/
theorem a3_static_obsMass_zero (d : ℕ) (par : V → Option V) (v : V) :
    obsMass H X d par v 0 = 0 := by
  classical
  unfold obsMass
  refine sum_eq_zero fun γ hγ => ?_
  rw [mem_filter] at hγ
  exfalso
  have hlen : γ.length ≤ 0 := a3_static_len_of_mem_wordsLe hγ.1
  exact hγ.2.1.1 (List.eq_nil_of_length_eq_zero (by omega))

theorem a3_static_obsMass_nonneg (d : ℕ) (par : V → Option V) (v : V) (R : ℕ) :
    0 ≤ obsMass H X d par v R := by
  unfold obsMass
  exact sum_nonneg fun γ _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _

theorem a3_static_bStat_nonneg (d : ℕ) (par : V → Option V) (u : V → ℝ) (v : V) :
    0 ≤ bStat H X d par u v := by
  unfold bStat
  split_ifs
  · exact abs_nonneg _
  · exact abs_nonneg _

/-- Rooted depths are smaller than the number of vertices (a shortest walk is a path). -/
theorem a3_static_depth_lt {v : V} (hv : Rooted H X v) : depth H X v < Fintype.card V := by
  obtain ⟨i, hi, ⟨p⟩⟩ := hv
  have h1 : depth H X v ≤ p.bypass.length := Nat.sInf_le ⟨i, hi, p.bypass, rfl⟩
  exact lt_of_le_of_lt h1 p.bypass_isPath.length_lt

open Classical in
/-- **Grouping by depth.** -/
theorem a3_static_regroup (d : ℕ) (m : V → ℝ) :
    ∑ v ∈ univ.filter (fun v => Rooted H X v),
        ((d : ℝ)⁻¹) ^ (2 * depth H X v) * (1 + (depth H X v : ℝ)) ^ 24 * m v =
      ∑ a ∈ range (Fintype.card V), (1 + (a : ℝ)) ^ 24 * ((d : ℝ)⁻¹) ^ a *
        ∑ v ∈ univ.filter (fun v => Rooted H X v ∧ depth H X v = a), ((d : ℝ)⁻¹) ^ a * m v := by
  rw [← sum_fiberwise_of_maps_to (s := univ.filter (fun v => Rooted H X v))
    (t := range (Fintype.card V)) (g := depth H X)
    (fun v hv => mem_range.2 (a3_static_depth_lt H X (mem_filter.1 hv).2))]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr (by ext v; simp [mem_filter]) fun v hv => ?_
  have hva : depth H X v = a := (mem_filter.1 hv).2.2
  rw [hva, two_mul, pow_add]
  ring

open Classical in
/-- **Sum over the active trees.** Pointwise bound summed; the residue costs `K⁶T`. -/
theorem a3_static_sum_rooted (d : ℕ) (par : V → Option V) (u : V → ℝ) (Y' : Finset V)
    {K T : ℝ} (hK : 0 < K)
    (hT : ∀ n : ℕ, ∑ a ∈ range n, ((d : ℝ)⁻¹) ^ a * ((a : ℝ) + 1) ^ 25 ≤ T)
    (hB : ∀ v, Rooted H X v → ∀ R : ℕ,
      bStat H X d par u v ≤ K / Real.sqrt ((R : ℝ) + 1) + K * Real.sqrt (obsMass H X d par v R)) :
    s3Sum H X d par u Y' ≤
      4 * K ^ 6 * ∑ k ∈ range (Fintype.card V + 1), (1 / 16 : ℝ) ^ k *
        ∑ v ∈ univ.filter (fun v => Rooted H X v),
          ((d : ℝ)⁻¹) ^ (2 * depth H X v) * (1 + (depth H X v : ℝ)) ^ 24 *
            obsMass H X d par v (16 * 4 ^ k) + K ^ 6 * T := by
  set A := Fintype.card V with hA
  set S := univ.filter (fun v => Rooted H X v) with hSdef
  have hdi0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have hdi1 : (d : ℝ)⁻¹ ≤ 1 := by
    rcases Nat.eq_zero_or_pos d with h | h
    · simp [h]
    · exact inv_le_one_of_one_le₀ (by exact_mod_cast h)
  set wt : V → ℝ := fun v => ((d : ℝ)⁻¹) ^ (2 * depth H X v) * (1 + (depth H X v : ℝ)) ^ 24
    with hwt
  have hwt0 : ∀ v, 0 ≤ wt v := fun v => by
    simp only [hwt]; positivity
  have hwtT : ∀ v, wt v ≤ T := by
    intro v
    set r := depth H X v
    have h1 : ((d : ℝ)⁻¹) ^ (2 * r) ≤ ((d : ℝ)⁻¹) ^ r :=
      pow_le_pow_of_le_one hdi0 hdi1 (by omega : r ≤ 2 * r)
    have h2 : (1 + (r : ℝ)) ^ 24 ≤ ((r : ℝ) + 1) ^ 25 := by
      rw [add_comm]
      exact pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]) (by norm_num)
    have h3 : ((d : ℝ)⁻¹) ^ r * ((r : ℝ) + 1) ^ 25 ≤
        ∑ a ∈ range (r + 1), ((d : ℝ)⁻¹) ^ a * ((a : ℝ) + 1) ^ 25 :=
      single_le_sum (f := fun a : ℕ => ((d : ℝ)⁻¹) ^ a * ((a : ℝ) + 1) ^ 25)
        (fun a _ => mul_nonneg (pow_nonneg hdi0 a) (by positivity)) (a := r)
        (mem_range.2 (Nat.lt_succ_self r))
    calc wt v = ((d : ℝ)⁻¹) ^ (2 * r) * (1 + (r : ℝ)) ^ 24 := rfl
      _ ≤ ((d : ℝ)⁻¹) ^ r * ((r : ℝ) + 1) ^ 25 := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ ≤ _ := h3
      _ ≤ T := hT _
  -- step 1: drop the activity condition
  have step1 : s3Sum H X d par u Y' ≤ ∑ v ∈ S, wt v * bStat H X d par u v ^ 6 := by
    unfold s3Sum
    simp only [show armsJ = 6 from rfl]
    refine sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro v hv
      simp only [hSdef, mem_filter, mem_univ, true_and] at hv ⊢
      exact hv.1
    · intro v _ _
      exact mul_nonneg (hwt0 v) (pow_nonneg (a3_static_bStat_nonneg H X d par u v) 6)
  -- step 2: the pointwise bound
  set c : ℕ → ℝ := fun k => (1 / 16 : ℝ) ^ k with hc
  set mm : V → ℕ → ℝ := fun v k => obsMass H X d par v (16 * 4 ^ k) with hmm
  have step2 : ∑ v ∈ S, wt v * bStat H X d par u v ^ 6 ≤
      ∑ v ∈ S, wt v * (4 * K ^ 6 * ∑ k ∈ range (A + 1), c k * mm v k + K ^ 6 * (1 / 2 : ℝ) ^ A) := by
    refine sum_le_sum fun v hv => mul_le_mul_of_nonneg_left ?_ (hwt0 v)
    exact a3_static_pt hK (a3_static_bStat_nonneg H X d par u v)
      (fun R => obsMass H X d par v R) (a3_static_obsMass_nonneg H X d par v)
      (a3_static_obsMass_zero H X d par v) (hB v (mem_filter.1 hv).2) A
  -- step 3: rearrange
  have step3 : ∑ v ∈ S, wt v * (4 * K ^ 6 * ∑ k ∈ range (A + 1), c k * mm v k +
      K ^ 6 * (1 / 2 : ℝ) ^ A) =
      4 * K ^ 6 * ∑ k ∈ range (A + 1), c k * ∑ v ∈ S, wt v * mm v k +
        K ^ 6 * (1 / 2 : ℝ) ^ A * ∑ v ∈ S, wt v := by
    have e1 : ∑ v ∈ S, wt v * (4 * K ^ 6 * ∑ k ∈ range (A + 1), c k * mm v k) =
        4 * K ^ 6 * ∑ k ∈ range (A + 1), c k * ∑ v ∈ S, wt v * mm v k := by
      calc ∑ v ∈ S, wt v * (4 * K ^ 6 * ∑ k ∈ range (A + 1), c k * mm v k)
          = ∑ v ∈ S, ∑ k ∈ range (A + 1), 4 * K ^ 6 * (c k * (wt v * mm v k)) := by
            refine sum_congr rfl fun v _ => ?_
            rw [mul_sum, mul_sum]
            exact sum_congr rfl fun k _ => by ring
        _ = ∑ k ∈ range (A + 1), ∑ v ∈ S, 4 * K ^ 6 * (c k * (wt v * mm v k)) := sum_comm
        _ = 4 * K ^ 6 * ∑ k ∈ range (A + 1), c k * ∑ v ∈ S, wt v * mm v k := by
            rw [mul_sum]
            refine sum_congr rfl fun k _ => ?_
            rw [mul_sum, mul_sum]
    have e2 : ∑ v ∈ S, wt v * (K ^ 6 * (1 / 2 : ℝ) ^ A) = K ^ 6 * (1 / 2 : ℝ) ^ A * ∑ v ∈ S, wt v := by
      rw [mul_sum]; exact sum_congr rfl fun v _ => by ring
    rw [← e1, ← e2, ← sum_add_distrib]
    exact sum_congr rfl fun v _ => by ring
  -- step 4: the residue
  have hT0 : 0 ≤ T := by have := hT 0; simpa using this
  have step4 : K ^ 6 * (1 / 2 : ℝ) ^ A * ∑ v ∈ S, wt v ≤ K ^ 6 * T := by
    have hsum : ∑ v ∈ S, wt v ≤ (A : ℝ) * T := by
      calc ∑ v ∈ S, wt v ≤ ∑ _v ∈ S, T := sum_le_sum fun v _ => hwtT v
        _ = (S.card : ℝ) * T := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (A : ℝ) * T := by
          refine mul_le_mul_of_nonneg_right ?_ hT0
          exact_mod_cast card_le_univ S
    have hA2 : (A : ℝ) * (1 / 2 : ℝ) ^ A ≤ 1 := by
      have h1 : (A : ℝ) ≤ 2 ^ A := by exact_mod_cast (Nat.lt_two_pow_self (n := A)).le
      have h2 : (2 : ℝ) ^ A * (1 / 2 : ℝ) ^ A = 1 := by rw [← mul_pow]; norm_num
      have h3 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ A := by positivity
      nlinarith
    have hK6 : 0 ≤ K ^ 6 := by positivity
    calc K ^ 6 * (1 / 2 : ℝ) ^ A * ∑ v ∈ S, wt v ≤ K ^ 6 * (1 / 2 : ℝ) ^ A * ((A : ℝ) * T) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = K ^ 6 * T * ((A : ℝ) * (1 / 2 : ℝ) ^ A) := by ring
      _ ≤ K ^ 6 * T * 1 := mul_le_mul_of_nonneg_left hA2 (by positivity)
      _ = K ^ 6 * T := mul_one _
  calc s3Sum H X d par u Y' ≤ ∑ v ∈ S, wt v * bStat H X d par u v ^ 6 := step1
    _ ≤ _ := step2
    _ = _ := step3
    _ ≤ 4 * K ^ 6 * ∑ k ∈ range (A + 1), c k * ∑ v ∈ S, wt v * mm v k + K ^ 6 * T := by
      linarith [step4]

end graph

/-! ## 3. The forecast and its cost norm -/

/-- `Σ_{a < N} q^a (a+1)^A` is bounded uniformly in `N` (`0 ≤ q < 1`). Adapted verbatim from
`SCForest.N.f10_polygeo` (`SCForestN_f10_of_f8.lean`, an upstream proof file, not imported, plan §11.2). -/
theorem a3_static_polygeo {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (A : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, ∑ a ∈ range N, q ^ a * ((a : ℝ) + 1) ^ A ≤ K := by
  set f : ℕ → ℝ := fun a => q ^ a * ((a : ℝ) + 1) ^ A with hf
  have hf0 : ∀ a, 0 ≤ f a := fun a => by positivity
  have hg : Summable (fun a : ℕ => 2 ^ A * ((a : ℝ) ^ A * q ^ a) + 2 ^ A * q ^ a) := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one A
      (by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1)
    have h2 := summable_geometric_of_lt_one hq0 hq1
    exact (h1.mul_left _).add (h2.mul_left _)
  have hle : ∀ a : ℕ, f a ≤ 2 ^ A * ((a : ℝ) ^ A * q ^ a) + 2 ^ A * q ^ a := by
    intro a
    have hqa : 0 ≤ q ^ a := pow_nonneg hq0 a
    have key : ((a : ℝ) + 1) ^ A ≤ 2 ^ A * ((a : ℝ) ^ A + 1) := by
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · have h0 : (0 : ℝ) ≤ ((0 : ℕ) : ℝ) ^ A := by positivity
        have h2A : (1 : ℝ) ≤ 2 ^ A := one_le_pow₀ (by norm_num)
        simp only [Nat.cast_zero, zero_add, one_pow] at h0 ⊢
        nlinarith
      · have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
        calc ((a : ℝ) + 1) ^ A ≤ (2 * (a : ℝ)) ^ A :=
              pow_le_pow_left₀ (by positivity) (by linarith) A
          _ = 2 ^ A * (a : ℝ) ^ A := mul_pow _ _ _
          _ ≤ 2 ^ A * ((a : ℝ) ^ A + 1) := by
              have : (0 : ℝ) ≤ 2 ^ A := by positivity
              nlinarith
    calc f a = q ^ a * ((a : ℝ) + 1) ^ A := rfl
      _ ≤ q ^ a * (2 ^ A * ((a : ℝ) ^ A + 1)) := mul_le_mul_of_nonneg_left key hqa
      _ = _ := by ring
  have hs : Summable f := Summable.of_nonneg_of_le hf0 hle hg
  exact ⟨∑' a, f a, tsum_nonneg hf0, fun N => hs.sum_le_tsum (range N) (fun a _ => hf0 a)⟩

section forecast

variable {d : ℕ}

/-- `UnifRem` is monotone in the bound. -/
theorem a3_static_unifRem_mono {live : LiveP d} {F : Fn d} {M M' : ℝ} (h : UnifRem live F M)
    (hM : M ≤ M') : UnifRem live F M' := fun k t x => (h k t x).trans hM

/-- `remSum` is additive over finite sums. -/
theorem a3_static_remSum_sum {ι : Type*} (live : LiveP d) (s : Finset ι) (f : ι → Fn d) :
    ∀ (k t : ℕ) (x : Word d t),
      remSum live (fun t x => ∑ i ∈ s, f i t x) k t x = ∑ i ∈ s, remSum live (f i) k t x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k t x
    simp only [sum_empty]
    have h := s1_remSum_smul live 0 (fun _ _ => (0 : ℝ)) k t x
    simpa using h
  | insert i s hi ih =>
    intro k t x
    rw [sum_insert hi]
    have e : (fun t x => ∑ j ∈ insert i s, f j t x) = fun t x => f i t x + ∑ j ∈ s, f j t x := by
      funext t x; rw [sum_insert hi]
    rw [e, s1_remSum_add, ih]

/-- Cost norms add over finite sums. -/
theorem a3_static_unifRem_sum {ι : Type*} (live : LiveP d) (s : Finset ι) (f : ι → Fn d)
    (M : ι → ℝ) (h : ∀ i ∈ s, UnifRem live (f i) (M i)) :
    UnifRem live (fun t x => ∑ i ∈ s, f i t x) (∑ i ∈ s, M i) := by
  intro k t x
  rw [a3_static_remSum_sum]
  exact sum_le_sum fun i hi => h i hi k t x

/-- Cost norms scale. -/
theorem a3_static_unifRem_smul (live : LiveP d) {c : ℝ} (hc : 0 ≤ c) (F : Fn d) {M : ℝ}
    (h : UnifRem live F M) : UnifRem live (fun t x => c * F t x) (c * M) := by
  intro k t x
  rw [s1_remSum_smul]
  exact mul_le_mul_of_nonneg_left (h k t x) hc

/-- The current row of a live history is at most the cost norm (adapted from
`covrows_of_row_pt`). -/
theorem a3_static_le_of_unifRem {live : LiveP d} {F : Fn d} {M : ℝ} (hM : UnifRem live F M)
    {t : ℕ} (x : Word d t) (hx : live t x) : F t x ≤ M := by
  have h := hM 1 t x
  simp only [remSum, if_pos hx] at h
  unfold DeletionTree.avgL at h
  simpa using h

open Classical in
/-- `Σ_{j < t} a(P_j) ≤ Σ_{s < N, P_s live} a(P_s)` at a live prefix `P_t`, `t ≤ N` (`a ≥ 0`).
Adapted verbatim from `SCForest.N.same_charged_cumSum_ge` (`SCForestN_same_charged.lean`, an upstream
proof file, not imported, plan §11.2). -/
theorem a3_static_cumSum_ge (live : LiveP d)
    (hclosed : ∀ t (w : Word d t) ℓ, live (t + 1) (ext w ℓ) → live t w) (a : Fn d)
    (ha : ∀ t w, 0 ≤ a t w) : ∀ (N : ℕ) (w : Word d N) (t : ℕ) (ht : t ≤ N),
      live t (wpre w t ht) → ∑ j ∈ range t, preVal a w j ≤ cumSum live a N w
  | 0, w, t, ht, _ => by
    obtain rfl : t = 0 := by omega
    simp [cumSum]
  | N + 1, w, t, ht, hlive => by
    have hpre : ∀ j, j ≤ N → preVal a w j = preVal a (Fin.tail w) j := fun j hj => by
      unfold preVal
      rw [dif_pos (by omega : j ≤ N + 1), dif_pos hj, barePath_wpre_tail w j (by omega) hj]
    have hcs : cumSum live a (N + 1) w = cumSum live a N (Fin.tail w) +
        if live N (Fin.tail w) then a N (Fin.tail w) else 0 := rfl
    have hnn : 0 ≤ (if live N (Fin.tail w) then a N (Fin.tail w) else 0) := by
      split_ifs
      · exact ha _ _
      · exact le_rfl
    rcases Nat.lt_or_ge t (N + 1) with hlt | hge
    · have ht' : t ≤ N := by omega
      rw [Finset.sum_congr rfl fun j hj => hpre j (by have := Finset.mem_range.1 hj; omega)]
      have ih := a3_static_cumSum_ge live hclosed a ha N (Fin.tail w) t ht'
        (by rwa [← barePath_wpre_tail w t ht ht'])
      rw [hcs]; linarith
    · obtain rfl : t = N + 1 := by omega
      rw [barePath_wpre_self w ht] at hlive
      have hlive' : live N (Fin.tail w) := hclosed N (Fin.tail w) (w 0) (by rwa [s1_ext_self])
      rw [Finset.sum_range_succ,
        Finset.sum_congr rfl fun j hj => hpre j (by have := Finset.mem_range.1 hj; omega)]
      have ih := a3_static_cumSum_ge live hclosed a ha N (Fin.tail w) N le_rfl
        (by rwa [barePath_wpre_self])
      have hN : preVal a w N = a N (Fin.tail w) := by
        unfold preVal
        rw [dif_pos (by omega), barePath_wpre_tail w N (by omega) le_rfl, barePath_wpre_self]
      rw [hcs, if_pos hlive', hN]; linarith

/-- The coefficient `16^{−k}(1+a)^{24}d^{−a}` of the window forecast at scale `k` and depth `a`. -/
def a3_static_ck (d k a : ℕ) : ℝ := (1 / 16 : ℝ) ^ k * ((1 + (a : ℝ)) ^ 24 * ((d : ℝ)⁻¹) ^ a)

theorem a3_static_ck_nonneg (d k a : ℕ) : 0 ≤ a3_static_ck d k a := by
  unfold a3_static_ck; positivity

/-- `16^{−k}(1+a)^{24}d^{−a}(a + 16·4^k + 4) ≤ 20·4^{−k}·d^{−a}(a+1)^{25}`. -/
theorem a3_static_ck_le (d k a : ℕ) :
    a3_static_ck d k a * (((a + 16 * 4 ^ k + 4 : ℕ)) : ℝ) ≤
      20 * ((1 / 4 : ℝ) ^ k * ((k : ℝ) + 1) ^ 0) * (((d : ℝ)⁻¹) ^ a * ((a : ℝ) + 1) ^ 25) := by
  unfold a3_static_ck
  set y : ℝ := (1 / 4 : ℝ) ^ k with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h16 : (1 / 16 : ℝ) ^ k = y ^ 2 := by
    rw [hy, ← pow_mul, mul_comm, pow_mul]; norm_num
  have h4 : (4 : ℝ) ^ k * y = 1 := by rw [hy, ← mul_pow]; norm_num
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have key : y ^ 2 * ((a : ℝ) + 16 * 4 ^ k + 4) ≤ 20 * y * (1 + a) := by
    have e : y ^ 2 * (16 * 4 ^ k) = 16 * y := by
      calc y ^ 2 * (16 * 4 ^ k) = 16 * y * ((4 : ℝ) ^ k * y) := by ring
        _ = 16 * y := by rw [h4, mul_one]
    have e2 : y ^ 2 * ((a : ℝ) + 4) ≤ y * ((a : ℝ) + 4) := by
      have : y ^ 2 ≤ y := by nlinarith
      exact mul_le_mul_of_nonneg_right this (by linarith)
    nlinarith
  have hD : (0 : ℝ) ≤ (1 + (a : ℝ)) ^ 24 * ((d : ℝ)⁻¹) ^ a := by positivity
  push_cast
  rw [h16, pow_zero, mul_one]
  calc y ^ 2 * ((1 + (a : ℝ)) ^ 24 * ((d : ℝ)⁻¹) ^ a) * ((a : ℝ) + 16 * 4 ^ k + 4)
      = ((1 + (a : ℝ)) ^ 24 * ((d : ℝ)⁻¹) ^ a) * (y ^ 2 * ((a : ℝ) + 16 * 4 ^ k + 4)) := by ring
    _ ≤ ((1 + (a : ℝ)) ^ 24 * ((d : ℝ)⁻¹) ^ a) * (20 * y * (1 + a)) :=
        mul_le_mul_of_nonneg_left key hD
    _ = 20 * y * (((d : ℝ)⁻¹) ^ a * ((a : ℝ) + 1) ^ 25) := by ring

variable {V : Type*} [DecidableEq V]

/-- **The forecast** `a_s = Σ_{k≤A} Σ_{a<A} 16^{−k}(1+a)^{24}d^{−a} Pr(T ≤ s + a + R_k + 4 | 𝓕_s)`,
`R_k = 16·4^k` (arms.md:44 "the masses … of first failures on fresh walks of length at most
`a+R+4`"; the window forecasts of forest §1). -/
def a3_static_fc (P : DirectedProblem V d) (A : ℕ) : Fn d := fun s x =>
  ∑ k ∈ range (A + 1), ∑ a ∈ range A, a3_static_ck d k a * bareWindow P (a + 16 * 4 ^ k + 4) s x

theorem a3_static_fc_nonneg (hd : 2 ≤ d) (P : DirectedProblem V d) (A : ℕ) :
    ∀ t (x : Word d t), 0 ≤ a3_static_fc P A t x := by
  intro t x
  unfold a3_static_fc
  refine sum_nonneg fun k _ => sum_nonneg fun a _ => mul_nonneg (a3_static_ck_nonneg d k a) ?_
  unfold bareWindow
  linarith [(P.bareSurv_bounds hd (a + 16 * 4 ^ k + 4) t x).2]

/-- **Cost norm of the forecast**: `≤ 20 G T + 1`, uniformly in the problem and in `A`. -/
theorem a3_static_fc_unifRem (hd : 2 ≤ d) (P : DirectedProblem V d) (A : ℕ) {T G : ℝ}
    (hT : ∀ n : ℕ, ∑ a ∈ range n, ((d : ℝ)⁻¹) ^ a * ((a : ℝ) + 1) ^ 25 ≤ T)
    (hG : ∀ n : ℕ, ∑ k ∈ range n, (1 / 4 : ℝ) ^ k * ((k : ℝ) + 1) ^ 0 ≤ G) :
    UnifRem P.bareLiveP (a3_static_fc P A) (20 * G * T + 1) := by
  have hU : UnifRem P.bareLiveP (a3_static_fc P A)
      (∑ k ∈ range (A + 1), ∑ a ∈ range A,
        a3_static_ck d k a * (((a + 16 * 4 ^ k + 4 : ℕ)) : ℝ)) :=
    a3_static_unifRem_sum P.bareLiveP (range (A + 1))
      (fun k => fun t x => ∑ a ∈ range A, a3_static_ck d k a * bareWindow P (a + 16 * 4 ^ k + 4) t x)
      (fun k => ∑ a ∈ range A, a3_static_ck d k a * (((a + 16 * 4 ^ k + 4 : ℕ)) : ℝ))
      fun k _ => a3_static_unifRem_sum P.bareLiveP (range A)
        (fun a => fun t x => a3_static_ck d k a * bareWindow P (a + 16 * 4 ^ k + 4) t x)
        (fun a => a3_static_ck d k a * (((a + 16 * 4 ^ k + 4 : ℕ)) : ℝ))
        fun a _ => a3_static_unifRem_smul P.bareLiveP (a3_static_ck_nonneg d k a) _
          (bare_window_unifRem P hd _)
  refine a3_static_unifRem_mono hU ?_
  have hT0 : 0 ≤ T := by have := hT 0; simpa using this
  have hG0 : 0 ≤ G := by have := hG 0; simpa using this
  calc ∑ k ∈ range (A + 1), ∑ a ∈ range A, a3_static_ck d k a * (((a + 16 * 4 ^ k + 4 : ℕ)) : ℝ)
      ≤ ∑ k ∈ range (A + 1), ∑ a ∈ range A,
          20 * ((1 / 4 : ℝ) ^ k * ((k : ℝ) + 1) ^ 0) * (((d : ℝ)⁻¹) ^ a * ((a : ℝ) + 1) ^ 25) :=
        sum_le_sum fun k _ => sum_le_sum fun a _ => a3_static_ck_le d k a
    _ = 20 * ((∑ k ∈ range (A + 1), (1 / 4 : ℝ) ^ k * ((k : ℝ) + 1) ^ 0) *
          (∑ a ∈ range A, ((d : ℝ)⁻¹) ^ a * ((a : ℝ) + 1) ^ 25)) := by
        rw [sum_mul_sum, mul_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun a _ => by ring
    _ ≤ 20 * (G * T) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (hG _) (hT _)
          (sum_nonneg fun a _ => by positivity) hG0) (by norm_num)
    _ ≤ 20 * G * T + 1 := by linarith

/-- The forecast summed over the prefixes of a history, expanded. -/
theorem a3_static_fc_sum (P : DirectedProblem V d) (A : ℕ) {t : ℕ} (u : Word d t) :
    ∑ j : Fin (t + 1), a3_static_fc P A j (wpre u j (Nat.lt_succ_iff.mp j.2)) =
      ∑ k ∈ range (A + 1), ∑ a ∈ range A, a3_static_ck d k a *
        ∑ j : Fin (t + 1), bareWindow P (a + 16 * 4 ^ k + 4) j (wpre u j (Nat.lt_succ_iff.mp j.2)) := by
  simp only [a3_static_fc, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]

/-- **Prefix bookkeeping.** At a bare-live prefix `P_t` (`t ≤ N`) of `w`, the sum of a
nonnegative forecast of cost norm `M` over the prefixes `j ≤ t` is at most `cumSum_N + M` (the row
`j = t = N` is not in `cumSum`; it costs at most `M`). -/
theorem a3_static_prefix_sum (P : DirectedProblem V d) (F : Fn d) (hF : ∀ t x, 0 ≤ F t x)
    {M : ℝ} (hU : UnifRem P.bareLiveP F M) {N : ℕ} (w : Word d N) (t : ℕ) (ht : t ≤ N)
    (hlive : P.bareLiveP t (wpre w t ht)) :
    ∑ j : Fin (t + 1), F j (wpre (wpre w t ht) j (Nat.lt_succ_iff.mp j.2)) ≤
      cumSum P.bareLiveP F N w + M := by
  have e : ∀ j : Fin (t + 1), F j (wpre (wpre w t ht) j (Nat.lt_succ_iff.mp j.2)) =
      preVal F w j := by
    intro j
    unfold preVal
    rw [dif_pos ((Nat.lt_succ_iff.mp j.2).trans ht), class_supermart_wpre_wpre]
  rw [sum_congr rfl (fun j _ => e j), Fin.sum_univ_eq_sum_range (fun j => preVal F w j) (t + 1),
    sum_range_succ]
  have h1 := a3_static_cumSum_ge P.bareLiveP P.bareLive_closed F hF N w t ht hlive
  have h2 : preVal F w t ≤ M := by
    unfold preVal
    rw [dif_pos ht]
    exact a3_static_le_of_unifRem hU _ hlive
  linarith

end forecast

/-! ## 4. The exterior graph -/

/-- Admissible labels lie in `[0, 1]` on the roots. -/
theorem a3_static_labels {V : Type*} [DecidableEq V] {a : ℝ} (ha : 0 < a) {X Y' Y : Finset V}
    {u : V → ℝ} (hu : LabelsAdm a X Y' Y u) : ∀ i ∈ X, 0 ≤ u i ∧ u i ≤ 1 := by
  obtain ⟨h1, h2, h3⟩ := hu
  intro i hi
  by_cases hiY : i ∈ Y
  · by_cases hiY' : i ∈ Y'
    · obtain ⟨a0, a1⟩ := h1 i hiY'
      exact ⟨a0, by linarith⟩
    · rw [h2 i (mem_sdiff.2 ⟨hiY, hiY'⟩)]
      norm_num
  · rcases h3 i (mem_sdiff.2 ⟨hi, hiY⟩) with ⟨a0, a1⟩ | h
    · exact ⟨a0, by linarith⟩
    · rw [h]; norm_num

/-- **Roots of the exterior have degree `≤ d`**: a root is adjacent in `G[S]` to a vertex of the
removed path (`exX = N(P_t) ∖ P_t`), and `G[S]` has maximum degree `d + 1`. -/
theorem a3_static_root_deg {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (l : List V) : ∀ i ∈ exX P l, (exH P l).degree i ≤ d := by
  intro i hi
  have hi' : i ∉ l.toFinset ∧ ∃ v ∈ l.toFinset, P.GS.Adj v i := (mem_filter.1 hi).2
  obtain ⟨-, v, hv, hvi⟩ := hi'
  have hc1 : (P.GS.neighborFinset i).card = P.GS.degree i := card_neighborFinset_eq_degree _ _
  have hc2 : ((exH P l).neighborFinset i).card = (exH P l).degree i :=
    card_neighborFinset_eq_degree _ _
  have hvn : v ∈ P.GS.neighborFinset i := by rw [mem_neighborFinset]; exact hvi.symm
  have hsub : (exH P l).neighborFinset i ⊆ (P.GS.neighborFinset i).erase v := by
    intro y hy
    rw [mem_neighborFinset] at hy
    have hy' : P.GS.Adj i y ∧ i ∉ l.toFinset ∧ y ∉ l.toFinset := hy
    rw [mem_erase, mem_neighborFinset]
    refine ⟨fun h => hy'.2.2 (h ▸ hv), hy'.1⟩
  have h1 := card_le_card hsub
  rw [card_erase_of_mem hvn] at h1
  have h2 := P.GS_degree_le i
  omega

/-! ## 5. The node theorem -/

/-- **[A3] `a3_static`** (arms.md:28–50; repair: TC = `SCAng.critSSMGen_tc_full`), from the
sub-nodes [A3-TC] (`B_0(v) ≤ C/√(R+1) + C√obsMass(v,R)`) and [A3-ROUTE] (`Σ_{r(v)=a} d^{−a}
obsMass(v,R) ≤ C Σ_{j≤t} Pr(T ≤ j+a+R+4 | 𝓕_j)`). Plan signature, `may_assume = [a3_tc, a3_route]`. -/
theorem a3_static {d : ℕ} (hd : 2 ≤ d)
    (H_a3_tc : A3TcStmt d) (H_a3_route : A3RouteStmt d) :
    A3Stmt d := by
  classical
  obtain ⟨CT, hCT0, HT⟩ := H_a3_tc
  obtain ⟨CR, hCR0, HR⟩ := H_a3_route
  have hdi0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have hdi1 : (d : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < d))
  obtain ⟨T, hT0, hT⟩ := a3_static_polygeo hdi0 hdi1 25
  obtain ⟨G, hG0, hG⟩ := a3_static_polygeo (q := (1 / 4 : ℝ)) (by norm_num) (by norm_num) 0
  set K : ℝ := CT + 1 with hK
  have hK0 : 0 < K := by linarith
  set MF : ℝ := 20 * G * T + 1 with hMF
  have hMF0 : 0 < MF := by positivity
  intro a ha
  refine ⟨1 / (2 * MF), 1 + 1 / (2 * MF * Real.log 2), 4 * K ^ 6 * CR * (1 + MF) + K ^ 6 * T,
    by positivity, by positivity, ?_⟩
  intro V _ _ P n hn N
  set A := Fintype.card V with hA
  have hU := a3_static_fc_unifRem hd P A hT hG
  have hF0 := a3_static_fc_nonneg hd P A
  refine ⟨fun w => 1 + cumSum P.bareLiveP (a3_static_fc P A) N w,
    isCharge_of_unifRem P _ hF0 hMF0 hU N n, ?_⟩
  intro w t ht hlive
  dsimp only
  intro par hpar Y' Y hY' hY u hu
  have hu01 := a3_static_labels ha hu
  -- [A3-TC] on the exterior, with `C_T ≤ K`
  have hB : ∀ v, Rooted (exH P (barePath P (wpre w t ht))) (exX P (barePath P (wpre w t ht))) v →
      ∀ R : ℕ, bStat (exH P (barePath P (wpre w t ht))) (exX P (barePath P (wpre w t ht))) d par u v ≤
        K / Real.sqrt ((R : ℝ) + 1) + K * Real.sqrt
          (obsMass (exH P (barePath P (wpre w t ht))) (exX P (barePath P (wpre w t ht))) d par v R) := by
    intro v hv R
    have h := HT V (exH P (barePath P (wpre w t ht))) (exX P (barePath P (wpre w t ht))) par
      (exH_degree_le P _) (a3_static_root_deg P _) hpar u hu01 v hv R
    have hs0 : 0 ≤ Real.sqrt
        (obsMass (exH P (barePath P (wpre w t ht))) (exX P (barePath P (wpre w t ht))) d par v R) :=
      Real.sqrt_nonneg _
    have e1 : CT / Real.sqrt ((R : ℝ) + 1) ≤ K / Real.sqrt ((R : ℝ) + 1) :=
      div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    have e2 := mul_le_mul_of_nonneg_right (by linarith : CT ≤ K) hs0
    linarith
  have h2 := a3_static_sum_rooted (exH P (barePath P (wpre w t ht)))
    (exX P (barePath P (wpre w t ht))) d par u Y' hK0 hT hB
  -- [A3-ROUTE] per depth and scale
  have h3 : ∑ k ∈ range (A + 1), (1 / 16 : ℝ) ^ k *
      ∑ v ∈ univ.filter (fun v => Rooted (exH P (barePath P (wpre w t ht)))
          (exX P (barePath P (wpre w t ht))) v),
        ((d : ℝ)⁻¹) ^ (2 * depth (exH P (barePath P (wpre w t ht)))
          (exX P (barePath P (wpre w t ht))) v) *
        (1 + (depth (exH P (barePath P (wpre w t ht))) (exX P (barePath P (wpre w t ht))) v : ℝ)) ^ 24 *
          obsMass (exH P (barePath P (wpre w t ht))) (exX P (barePath P (wpre w t ht))) d par v
            (16 * 4 ^ k) ≤
      CR * ∑ j : Fin (t + 1), a3_static_fc P A j
        (wpre (wpre w t ht) j (Nat.lt_succ_iff.mp j.2)) := by
    rw [a3_static_fc_sum]
    calc _ = ∑ k ∈ range (A + 1), (1 / 16 : ℝ) ^ k * ∑ a ∈ range A, (1 + (a : ℝ)) ^ 24 *
            ((d : ℝ)⁻¹) ^ a * ∑ v ∈ univ.filter (fun v =>
              Rooted (exH P (barePath P (wpre w t ht))) (exX P (barePath P (wpre w t ht))) v ∧
              depth (exH P (barePath P (wpre w t ht))) (exX P (barePath P (wpre w t ht))) v = a),
              ((d : ℝ)⁻¹) ^ a * obsMass (exH P (barePath P (wpre w t ht)))
                (exX P (barePath P (wpre w t ht))) d par v (16 * 4 ^ k) := by
          refine sum_congr rfl fun k _ => ?_
          rw [a3_static_regroup]
      _ ≤ ∑ k ∈ range (A + 1), (1 / 16 : ℝ) ^ k * ∑ a ∈ range A, (1 + (a : ℝ)) ^ 24 *
            ((d : ℝ)⁻¹) ^ a * (CR * ∑ j : Fin (t + 1), bareWindow P (a + 16 * 4 ^ k + 4) j
              (wpre (wpre w t ht) j (Nat.lt_succ_iff.mp j.2))) := by
          refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
            (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
          exact HR V P (wpre w t ht) hlive par hpar a (16 * 4 ^ k)
      _ = CR * ∑ k ∈ range (A + 1), ∑ a ∈ range A, a3_static_ck d k a *
            ∑ j : Fin (t + 1), bareWindow P (a + 16 * 4 ^ k + 4) j
              (wpre (wpre w t ht) j (Nat.lt_succ_iff.mp j.2)) := by
          rw [mul_sum]
          refine sum_congr rfl fun k _ => ?_
          rw [mul_sum, mul_sum]
          refine sum_congr rfl fun a _ => ?_
          unfold a3_static_ck
          ring
  have h4 := a3_static_prefix_sum P (a3_static_fc P A) hF0 hU w t ht hlive
  have hcs : 0 ≤ cumSum P.bareLiveP (a3_static_fc P A) N w := by
    have := (isCharge_of_unifRem P _ hF0 hMF0 hU N n).1 w
    linarith
  have hcard : (0 : ℝ) ≤ ((exX P (barePath P (wpre w t ht)) \ Y).card : ℝ) := Nat.cast_nonneg _
  set cs := cumSum P.bareLiveP (a3_static_fc P A) N w with hcsdef
  set X1 := ∑ k ∈ range (A + 1), (1 / 16 : ℝ) ^ k *
      ∑ v ∈ univ.filter (fun v => Rooted (exH P (barePath P (wpre w t ht)))
          (exX P (barePath P (wpre w t ht))) v),
        ((d : ℝ)⁻¹) ^ (2 * depth (exH P (barePath P (wpre w t ht)))
          (exX P (barePath P (wpre w t ht))) v) *
        (1 + (depth (exH P (barePath P (wpre w t ht))) (exX P (barePath P (wpre w t ht))) v : ℝ)) ^ 24 *
          obsMass (exH P (barePath P (wpre w t ht))) (exX P (barePath P (wpre w t ht))) d par v
            (16 * 4 ^ k) with hX1
  have hX1' : X1 ≤ CR * (cs + MF) := h3.trans (mul_le_mul_of_nonneg_left h4 hCR0)
  have hK6 : 0 ≤ K ^ 6 := by positivity
  have e1 : 4 * K ^ 6 * X1 ≤ 4 * K ^ 6 * CR * (1 + MF) * (1 + cs) := by
    have h5 : CR * (cs + MF) ≤ CR * ((1 + MF) * (1 + cs)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hCR0
    calc 4 * K ^ 6 * X1 ≤ 4 * K ^ 6 * (CR * (cs + MF)) :=
          mul_le_mul_of_nonneg_left hX1' (by positivity)
      _ ≤ 4 * K ^ 6 * (CR * ((1 + MF) * (1 + cs))) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = 4 * K ^ 6 * CR * (1 + MF) * (1 + cs) := by ring
  have e2 : K ^ 6 * T ≤ K ^ 6 * T * (1 + cs) := by
    have : 0 ≤ K ^ 6 * T := by positivity
    nlinarith
  have hC0 : 0 ≤ 4 * K ^ 6 * CR * (1 + MF) + K ^ 6 * T := by positivity
  have e3 : (4 * K ^ 6 * CR * (1 + MF) + K ^ 6 * T) * (1 + cs) ≤
      (4 * K ^ 6 * CR * (1 + MF) + K ^ 6 * T) *
        (1 + cs + ((exX P (barePath P (wpre w t ht)) \ Y).card : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) hC0
  calc s3Sum (exH P (barePath P (wpre w t ht))) (exX P (barePath P (wpre w t ht))) d par u Y'
      ≤ 4 * K ^ 6 * X1 + K ^ 6 * T := h2
    _ ≤ (4 * K ^ 6 * CR * (1 + MF) + K ^ 6 * T) *
        (1 + cs + ((exX P (barePath P (wpre w t ht)) \ Y).card : ℝ)) := by nlinarith
    _ = _ := rfl

end N

/-- **[A3] proved from [A3-TC] and [A3-ROUTE]** (alias of `N.a3_static`; the plan signature with
the `may_assume` binders verbatim). -/
theorem a3_static_proof {d : ℕ} (hd : 2 ≤ d) (H_a3_tc : A3TcStmt d) (H_a3_route : A3RouteStmt d) :
    A3Stmt d := N.a3_static hd H_a3_tc H_a3_route

end SCArms
end CritFPTAS
