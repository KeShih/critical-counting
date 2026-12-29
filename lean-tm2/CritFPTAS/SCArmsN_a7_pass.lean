import CritFPTAS.SCArmsDefsPlan
import CritFPTAS.SCArmsAssembly

/-!
# SC-ARMS sub-node [A7-PASS] `a7_pass`: proof

Design report: `formalization/reports/SCARMS-design.md` §12.a7_pass. Frozen statement `A7PassStmt`
(`SCArmsDefsPlan.lean:429`, sha256 `805de1f5…49f8`); the `may_assume` input `A6Stmt` (`a6_alg`,
`SCArmsDefsNodes.lean`) enters as the binder `H_a6_alg` (plan signature, `PlanSigs.lean`).

Source (arms.md:123–130): "When the arm is intact and passes all tests, the root is ordinary and
`|p(i(x))−b_{i(x)}^0| ≤ B_0(i(x))+B_1(i(x))`. By (A6),
`|log(g_x²/(c_{i(x)}²d^{−2r}))| ≤ C(d^{−r}+ε₀(1+r)^{1−U}+ε₀Σ_{v⪯x}t(v))`. Thus the entire left side of
(S9) over these targets costs `CZ` by (A1) and (A2), since the endpoint errors in (A6) have the same
bound as the log error. For instance one may dominate the product of a small sum `s≥0` and `e^s` by
`e^{2s}−1` and choose `2Cε₀≤κ`."

## Proof outline
1. Arm bookkeeping (`a7p_arm_*`): `armAt x k` for `k ≤ r(x)` is rooted at depth `r(x) − k`, off `X`
   for `k < r(x)` with parent `armAt x (k+1)`, the root `treeRoot x` at `k = r(x)`; the arm is
   injective, so `Σ_{v ∈ Γ_x} f = Σ_{k ≤ r} f(armAt x k)`.
2. Occupancy bounds (`a7p_occ_*`): activities in `[0, λ_c]` give occupancies in `[0, λ_c/(1+λ_c)]`;
   activity `≥ λ_lo` on a vertex of `J` gives occupancy `≥ λ_lo/((1+λ_c)^{d+1}+λ_c)` (bounded degree).
3. The analytic core `a7p_core` (real sequences `p_k`, `T_k`): (A6)(i) writes
   `g² = c² d^{−2r} e^ℓ` with `ℓ = log V(p_r) − log V(b⁰) + log V(p₀) − log V(p_x) + Σ 2 log(d a_k)`;
   (A6)(ii) and the test give `|a_k − 1/d| ≤ C₇ε(θ + t_k) ≤ 1/(2d)`; (A6)(iii) gives
   `|p_x − p₀| ≤ d^{−r} + C₇ε(θ' + S)`; so `|ℓ| ≤ X + Y` with `X ≤ K₂(1+r)^{−3}` bounded and
   `Y = K₁εS ≤ κS`; then `e^{X+Y}−1 ≤ e^X(X + e^Y − 1)` and `e^Y(e^{α'}−1) ≤ e^{α+κS} − 1`.
4. `α` against `W_* ⊆ ncEnds` (`J` avoids `D = crowdSet L`) is at most `α` against `ncEnds`.

The analytic core is split into `a7p_endpoint` ((A6)(iii)), `a7p_logerr` ((A6)(i), (ii) and the log
error) and `a7p_assemble` (the three terms of the (S9) summand), combined in `a7p_core`.

## Exports
* `CritFPTAS.SCArms.N.a7_pass {d} (hd : 2 ≤ d) (H_a6_alg : A6Stmt d) : A7PassStmt d` (the plan
  signature of `PlanSigs.lean`, verbatim);
* `CritFPTAS.SCArms.N.a7_pass_proof` (same type; the name the task text asks for).
With the proved `a6_alg_proof` (`SCArmsN_a6_alg.lean`) the node is unconditional.

No hypotheses beyond the frozen binders and `H_a6_alg`. All helpers are `private` with prefix `a7p_`.
Reuse: arm facts adapted from `SCForestCoreBase.lean` (`depth_le_walk`, `depth_spec`, `depth_of_mem`,
`mem_of_depth_zero`, `rooted_of_adj`, `arm_spec`, `arm_step`, `arm_end`); partition-function bounds
adapted from `SCClkRowsRd.lean` (`rd_Zw_mono`, `rd_Zw_erase_le`, `rd_Zw_sdiff_le`, `rd_vac_le`,
`rd_occ_lower`) and `SCObsN_lr_means.lr_means_hcOcc_nonneg` (none of these upstream proof modules is
imported, §4c); used directly: `SCClock.Zw_delete`, `Zw_pos`, `hcOcc_eq`, `hcOcc_of_notMem`,
`mem_indepSets` (`SCClockHC.lean`), `extAct_mem`, `expDistWt_nonneg`, `alphaArm_nonneg`
(`SCArmsAssembly.lean`), `lamc_pos`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCArms
namespace N

open Finset SimpleGraph SCForest

/-! ## 1. Arms of a breadth-first forest (adapted from `SCForestCoreBase.lean:1026–1650`) -/

section arm

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

private lemma a7p_depth_le_walk {X : Finset V} {x i : V} (hi : i ∈ X) (p : G.Walk x i) :
    depth G X x ≤ p.length :=
  Nat.sInf_le ⟨i, hi, p, rfl⟩

private lemma a7p_depth_spec {X : Finset V} {x : V} (hx : Rooted G X x) :
    ∃ i ∈ X, ∃ p : G.Walk x i, p.length = depth G X x := by
  obtain ⟨i₀, hi₀, hr⟩ := hx
  have hne : {r : ℕ | ∃ i ∈ X, ∃ p : G.Walk x i, p.length = r}.Nonempty :=
    ⟨_, i₀, hi₀, hr.some, rfl⟩
  exact Nat.sInf_mem hne

private lemma a7p_depth_of_mem {X : Finset V} {x : V} (hx : x ∈ X) : depth G X x = 0 :=
  Nat.le_zero.1 (a7p_depth_le_walk hx Walk.nil)

private lemma a7p_mem_of_depth_zero {X : Finset V} {x : V} (hx : Rooted G X x)
    (h0 : depth G X x = 0) : x ∈ X := by
  obtain ⟨i, hi, p, hp⟩ := a7p_depth_spec hx
  rw [h0] at hp
  have hxi : x = i := Walk.eq_of_length_eq_zero hp
  subst hxi
  exact hi

private lemma a7p_rooted_of_adj {X : Finset V} {x y : V} (h : G.Adj x y) (hy : Rooted G X y) :
    Rooted G X x := by
  obtain ⟨i, hi, hr⟩ := hy
  exact ⟨i, hi, h.reachable.trans hr⟩

private lemma a7p_arm_spec {X : Finset V} {par : V → Option V} (hpar : IsBFSForest G X par)
    {x : V} (hx : Rooted G X x) : ∀ k, k ≤ depth G X x →
      armAt G X par x k = (fun y => (par y).getD y)^[k] x ∧
      Rooted G X (armAt G X par x k) ∧ depth G X (armAt G X par x k) + k = depth G X x
  | 0, _ => by simp [armAt, hx]
  | k + 1, hk => by
    obtain ⟨e, hr, hd⟩ := a7p_arm_spec hpar hx k (by omega)
    have hnot : armAt G X par x k ∉ X := fun h => by rw [a7p_depth_of_mem h] at hd; omega
    obtain ⟨y, hy, hadj, hdy⟩ := (hpar _).1 ⟨hr, hnot⟩
    have e' : armAt G X par x (k + 1) = (fun y => (par y).getD y)^[k + 1] x := by
      simp [armAt, Nat.min_eq_left hk]
    have hstep : (fun y => (par y).getD y)^[k + 1] x = y := by
      rw [Function.iterate_succ_apply', ← e, hy]; rfl
    refine ⟨e', ?_, ?_⟩
    · rw [e', hstep]; exact a7p_rooted_of_adj hadj.symm hr
    · rw [e', hstep]; omega

private lemma a7p_arm_zero (X : Finset V) (par : V → Option V) (x : V) :
    armAt G X par x 0 = x := by
  simp [armAt]

private lemma a7p_treeRoot_eq (X : Finset V) (par : V → Option V) (x : V) :
    treeRoot G X par x = armAt G X par x (depth G X x) := by
  simp [treeRoot, armAt]

private lemma a7p_arm_step {X : Finset V} {par : V → Option V} (hpar : IsBFSForest G X par)
    {x : V} (hx : Rooted G X x) {k : ℕ} (hk : k < depth G X x) :
    armAt G X par x k ∉ X ∧ parentOf par (armAt G X par x k) = armAt G X par x (k + 1) := by
  obtain ⟨e, hr, hd⟩ := a7p_arm_spec hpar hx k hk.le
  obtain ⟨e1, -, -⟩ := a7p_arm_spec hpar hx (k + 1) hk
  have hnot : armAt G X par x k ∉ X := fun h => by rw [a7p_depth_of_mem h] at hd; omega
  obtain ⟨y, hy, -, -⟩ := (hpar _).1 ⟨hr, hnot⟩
  have hy' : armAt G X par x (k + 1) = y := by
    rw [e1, Function.iterate_succ_apply', ← e, hy]; rfl
  refine ⟨hnot, ?_⟩
  rw [hy']
  unfold parentOf
  rw [hy]
  rfl

private lemma a7p_arm_end {X : Finset V} {par : V → Option V} (hpar : IsBFSForest G X par)
    {x : V} (hx : Rooted G X x) : armAt G X par x (depth G X x) ∈ X := by
  obtain ⟨-, hr, hd⟩ := a7p_arm_spec hpar hx _ le_rfl
  exact a7p_mem_of_depth_zero hr (by omega)

private lemma a7p_mem_armSet (X : Finset V) (par : V → Option V) (x : V) {k : ℕ}
    (hk : k ≤ depth G X x) : armAt G X par x k ∈ armSet G X par x :=
  mem_image.2 ⟨k, mem_range.2 (by omega), rfl⟩

private lemma a7p_sum_armSet {X : Finset V} {par : V → Option V} (hpar : IsBFSForest G X par)
    {x : V} (hx : Rooted G X x) (f : V → ℝ) :
    ∑ v ∈ armSet G X par x, f v = ∑ k ∈ range (depth G X x + 1), f (armAt G X par x k) := by
  unfold armSet
  rw [sum_image]
  intro k hk k' hk' hkk'
  have hk1 : k < depth G X x + 1 := mem_range.1 hk
  have hk1' : k' < depth G X x + 1 := mem_range.1 hk'
  have h1 := (a7p_arm_spec hpar hx k (by omega)).2.2
  have h2 := (a7p_arm_spec hpar hx k' (by omega)).2.2
  rw [hkk'] at h1
  omega

end arm

/-! ## 2. Occupancy bounds (adapted from `SCClkRowsRd.lean:1397–1470` and
`SCObsN_lr_means.lean:102`) -/

section occ

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma a7p_Zw_mono {c : V → ℝ} (hc : ∀ v, 0 ≤ c v) {S R : Finset V} (h : S ⊆ R) :
    SCClock.Zw G c S ≤ SCClock.Zw G c R := by
  unfold SCClock.Zw
  refine sum_le_sum_of_subset_of_nonneg (fun J hJ => ?_)
    (fun J _ _ => prod_nonneg fun v _ => hc v)
  rw [SCClock.mem_indepSets] at hJ ⊢
  exact ⟨hJ.1.trans h, hJ.2⟩

private lemma a7p_Zw_erase_le {c : V → ℝ} (hc : ∀ v, 0 ≤ c v) {lam : ℝ} (hcl : ∀ v, c v ≤ lam)
    (R : Finset V) (u : V) : SCClock.Zw G c R ≤ (1 + lam) * SCClock.Zw G c (R.erase u) := by
  have hlam : 0 ≤ lam := (hc u).trans (hcl u)
  by_cases hu : u ∈ R
  · rw [SCClock.Zw_delete (G := G) c hu]
    have h1 : SCClock.Zw G c (delN G R u) ≤ SCClock.Zw G c (R.erase u) :=
      a7p_Zw_mono G hc (filter_subset _ _)
    have h2 : c u * SCClock.Zw G c (delN G R u) ≤ lam * SCClock.Zw G c (R.erase u) :=
      mul_le_mul (hcl u) h1 (SCClock.Zw_pos hc _).le hlam
    linarith
  · rw [erase_eq_of_notMem hu]
    have h0 := (SCClock.Zw_pos (G := G) hc R).le
    nlinarith [mul_nonneg hlam h0]

private lemma a7p_Zw_sdiff_le {c : V → ℝ} (hc : ∀ v, 0 ≤ c v) {lam : ℝ} (hcl : ∀ v, c v ≤ lam)
    (R F : Finset V) : SCClock.Zw G c R ≤ (1 + lam) ^ F.card * SCClock.Zw G c (R \ F) := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert a F ha ih =>
    rw [card_insert_of_notMem ha, pow_succ]
    have e : R \ insert a F = (R \ F).erase a := by
      ext y; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
    rw [e]
    have h1 := a7p_Zw_erase_le G hc hcl (R \ F) a
    have hp : 0 ≤ (1 + lam) ^ F.card := by
      have : 0 ≤ lam := (hc a).trans (hcl a)
      positivity
    calc SCClock.Zw G c R ≤ (1 + lam) ^ F.card * SCClock.Zw G c (R \ F) := ih
      _ ≤ (1 + lam) ^ F.card * ((1 + lam) * SCClock.Zw G c ((R \ F).erase a)) :=
          mul_le_mul_of_nonneg_left h1 hp
      _ = _ := by ring

private lemma a7p_vac_le [Fintype V] {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) {c : V → ℝ}
    (hc : ∀ v, 0 ≤ c v) {lam : ℝ} (hcl : ∀ v, c v ≤ lam) {S : Finset V} {z : V} (hz : z ∈ S) :
    SCClock.Zw G c S ≤ ((1 + lam) ^ (d + 1) + lam) * SCClock.Zw G c (delN G S z) := by
  have hlam : 0 ≤ lam := (hc z).trans (hcl z)
  rw [SCClock.Zw_delete (G := G) c hz]
  have e : delN G S z = (S.erase z) \ G.neighborFinset z := by
    ext y; simp [delN, mem_sdiff, mem_neighborFinset]
  have h1 := a7p_Zw_sdiff_le G hc hcl (S.erase z) (G.neighborFinset z)
  rw [← e] at h1
  have hcard : (1 + lam) ^ (G.neighborFinset z).card ≤ (1 + lam) ^ (d + 1) := by
    apply pow_le_pow_right₀ (by linarith)
    rw [card_neighborFinset_eq_degree]; exact hdeg z
  have hZ0 : 0 ≤ SCClock.Zw G c (delN G S z) := (SCClock.Zw_pos hc _).le
  have h2 : c z * SCClock.Zw G c (delN G S z) ≤ lam * SCClock.Zw G c (delN G S z) :=
    mul_le_mul_of_nonneg_right (hcl z) hZ0
  have h3 : (1 + lam) ^ (G.neighborFinset z).card * SCClock.Zw G c (delN G S z) ≤
      (1 + lam) ^ (d + 1) * SCClock.Zw G c (delN G S z) := mul_le_mul_of_nonneg_right hcard hZ0
  linarith

/-- Occupancy lower bound: `p(z) ≥ c_z / ((1+λ)^{d+1} + λ)` on a graph of maximum degree `d+1`. -/
private lemma a7p_occ_lower [Fintype V] {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) {c : V → ℝ}
    (hc : ∀ v, 0 ≤ c v) {lam : ℝ} (hcl : ∀ v, c v ≤ lam) {S : Finset V} {z : V} (hz : z ∈ S) :
    c z / ((1 + lam) ^ (d + 1) + lam) ≤ SCClock.hcOcc G c S z := by
  have hlam : 0 ≤ lam := (hc z).trans (hcl z)
  rw [SCClock.hcOcc_eq (G := G) hc hz]
  have hK : 0 < (1 + lam) ^ (d + 1) + lam := by positivity
  have hZ := SCClock.Zw_pos (G := G) hc S
  rw [div_le_div_iff₀ hK hZ]
  have := a7p_vac_le G hdeg hc hcl hz
  have := mul_le_mul_of_nonneg_left this (hc z)
  nlinarith

private lemma a7p_occ_nonneg {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T : Finset V) (z : V) :
    0 ≤ SCClock.hcOcc G b T z := by
  unfold SCClock.hcOcc SCClock.hcE
  refine div_nonneg (sum_nonneg fun J _ => mul_nonneg (prod_nonneg fun v _ => hb v) ?_)
    (SCClock.Zw_pos (G := G) hb T).le
  unfold SCClock.occ; split_ifs <;> norm_num

/-- Occupancy upper bound: activities in `[0, λ]` give `p(z) ≤ λ/(1+λ)`. -/
private lemma a7p_occ_upper {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) {lam : ℝ} (hbl : ∀ v, b v ≤ lam)
    (T : Finset V) (z : V) : SCClock.hcOcc G b T z ≤ lam / (1 + lam) := by
  have hlam : 0 ≤ lam := (hb z).trans (hbl z)
  by_cases hz : z ∈ T
  · rw [SCClock.hcOcc_eq (G := G) hb hz]
    have hZ := SCClock.Zw_pos (G := G) hb T
    have hdel := SCClock.Zw_delete (G := G) b hz
    have hmono : SCClock.Zw G b (delN G T z) ≤ SCClock.Zw G b (T.erase z) :=
      a7p_Zw_mono G hb (filter_subset _ _)
    have h0 : 0 ≤ SCClock.Zw G b (delN G T z) := (SCClock.Zw_pos hb _).le
    have hp : b z * SCClock.Zw G b (delN G T z) ≤ lam * SCClock.Zw G b (T.erase z) :=
      mul_le_mul (hbl z) hmono h0 hlam
    rw [div_le_div_iff₀ hZ (by linarith), hdel]
    nlinarith
  · rw [SCClock.hcOcc_of_notMem b hz]; positivity

end occ

/-! ## 3. Real-analysis helpers -/

private lemma a7p_abs_log_sub_le {m s t : ℝ} (hm : 0 < m) (hs : m ≤ s) (ht : m ≤ t) :
    |Real.log s - Real.log t| ≤ |s - t| / m := by
  have hs0 : 0 < s := lt_of_lt_of_le hm hs
  have ht0 : 0 < t := lt_of_lt_of_le hm ht
  have h1 : Real.log s - Real.log t ≤ (s - t) / t := by
    rw [← Real.log_div hs0.ne' ht0.ne']
    have := Real.log_le_sub_one_of_pos (div_pos hs0 ht0)
    have e : (s - t) / t = s / t - 1 := by field_simp
    linarith
  have h2 : Real.log t - Real.log s ≤ (t - s) / s := by
    rw [← Real.log_div ht0.ne' hs0.ne']
    have := Real.log_le_sub_one_of_pos (div_pos ht0 hs0)
    have e : (t - s) / s = t / s - 1 := by field_simp
    linarith
  have h3 : (s - t) / t ≤ |s - t| / m :=
    calc (s - t) / t ≤ |s - t| / t := div_le_div_of_nonneg_right (le_abs_self _) ht0.le
      _ ≤ |s - t| / m := div_le_div_of_nonneg_left (abs_nonneg _) hm ht
  have h4 : (t - s) / s ≤ |s - t| / m :=
    calc (t - s) / s ≤ |t - s| / s := div_le_div_of_nonneg_right (le_abs_self _) hs0.le
      _ ≤ |t - s| / m := div_le_div_of_nonneg_left (abs_nonneg _) hm hs
      _ = |s - t| / m := by rw [abs_sub_comm]
  rw [abs_le]
  constructor <;> linarith

private lemma a7p_varB_lower {m M s : ℝ} (hm : 0 ≤ m) (hM : M ≤ 1) (h1 : m ≤ s) (h2 : s ≤ M) :
    m * (1 - M) ≤ varB s := by
  unfold varB; nlinarith

private lemma a7p_varB_lip {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |varB s - varB t| ≤ |s - t| := by
  have e : varB s - varB t = (s - t) * (1 - s - t) := by unfold varB; ring
  rw [e, abs_mul]
  have : |1 - s - t| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  calc |s - t| * |1 - s - t| ≤ |s - t| * 1 := mul_le_mul_of_nonneg_left this (abs_nonneg _)
    _ = |s - t| := mul_one _

private lemma a7p_cube_le (r : ℕ) : (1 + (r : ℝ)) ^ 3 ≤ 8 * 2 ^ r := by
  induction r with
  | zero => norm_num
  | succ n ih =>
    rcases Nat.lt_or_ge n 3 with h | h
    · interval_cases n <;> norm_num
    · have hn : (3 : ℝ) ≤ n := by exact_mod_cast h
      have key : (1 + ((n + 1 : ℕ) : ℝ)) ^ 3 ≤ 2 * (1 + (n : ℝ)) ^ 3 := by
        push_cast
        nlinarith [mul_le_mul hn hn (by norm_num) (by linarith), sq_nonneg (n : ℝ)]
      calc (1 + ((n + 1 : ℕ) : ℝ)) ^ 3 ≤ 2 * (1 + (n : ℝ)) ^ 3 := key
        _ ≤ 2 * (8 * 2 ^ n) := by linarith
        _ = 8 * 2 ^ (n + 1) := by ring

private lemma a7p_dinv_pow_le {d : ℕ} (hd : 2 ≤ d) (r : ℕ) :
    ((d : ℝ)⁻¹) ^ r ≤ 8 * ((1 + (r : ℝ)) ^ 3)⁻¹ := by
  have hD : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : ((d : ℝ)⁻¹) ^ r ≤ ((2 : ℝ)⁻¹) ^ r :=
    pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) hD) r
  have h2 := a7p_cube_le r
  have hpos : 0 < (1 + (r : ℝ)) ^ 3 := by positivity
  calc ((d : ℝ)⁻¹) ^ r ≤ ((2 : ℝ)⁻¹) ^ r := h1
    _ = 1 / 2 ^ r := by rw [inv_pow, one_div]
    _ ≤ 8 / (1 + (r : ℝ)) ^ 3 := by
        rw [div_le_div_iff₀ (by positivity) hpos]; linarith
    _ = 8 * ((1 + (r : ℝ)) ^ 3)⁻¹ := by rw [div_eq_mul_inv]

private lemma a7p_abs_exp_sub_one_le (l : ℝ) : |Real.exp l - 1| ≤ Real.exp |l| - 1 := by
  rcases le_or_gt 0 l with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by linarith [Real.add_one_le_exp l])]
  · have hle : Real.exp l ≤ 1 := by
      have := Real.exp_le_exp.2 h.le; rwa [Real.exp_zero] at this
    rw [abs_of_neg h, abs_of_nonpos (by linarith)]
    linarith [Real.add_one_le_exp l, Real.add_one_le_exp (-l)]

private lemma a7p_exp_add_sub_one_le (X Y : ℝ) :
    Real.exp (X + Y) - 1 ≤ Real.exp X * (X + (Real.exp Y - 1)) := by
  have h1 : Real.exp X - 1 ≤ X * Real.exp X := by
    have h := Real.add_one_le_exp (-X)
    have hX' : Real.exp (-X) * Real.exp X = 1 := by rw [← Real.exp_add]; simp
    have := mul_le_mul_of_nonneg_right h (Real.exp_pos X).le
    nlinarith
  rw [Real.exp_add]
  nlinarith [Real.exp_pos X]

/-! ## 4. The analytic core (real sequences along the arm) -/

/-- (A6)(iii) along the arm, with the passed tests: `|p_x − p₀| ≤ d^{−r} + C₇ε(θ' + S)`. -/
private lemma a7p_endpoint {d : ℕ} (hd : 2 ≤ d) (H_a6_alg : A6Stmt d) {r : ℕ} {p T : ℕ → ℝ}
    {C7 ε θ θ' S : ℝ} (hC7 : 0 ≤ C7) (hε0 : 0 ≤ ε) (hp01 : ∀ k ≤ r, 0 < p k ∧ p k < 1)
    (hpZ0 : 0 ≤ pZero d) (hpZ1 : pZero d ≤ 1) (hrθ : (r : ℝ) * θ ≤ θ')
    (hSr : ∑ k ∈ range r, T k ≤ S)
    (hA : ∀ k < r, |p k / (1 - p (k + 1)) - 1 / d| ≤ C7 * ε * (θ + T k)) :
    |p 0 - pZero d| ≤ ((d : ℝ)⁻¹) ^ r + C7 * ε * (θ' + S) := by
  have hD2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h := H_a6_alg.2.2 r p (fun k hk => ⟨(hp01 k hk).1.le, (hp01 k hk).2⟩)
  have h1 : |p r - pZero d| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [(hp01 r le_rfl).1, (hp01 r le_rfl).2]
  have h2 : ∑ k ∈ range r, ((d : ℝ)⁻¹) ^ k * |p k / (1 - p (k + 1)) - 1 / d| ≤
      ∑ k ∈ range r, C7 * ε * (θ + T k) := by
    refine sum_le_sum fun k hk => ?_
    have hk' := mem_range.1 hk
    have hdk : ((d : ℝ)⁻¹) ^ k ≤ 1 :=
      pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
    calc ((d : ℝ)⁻¹) ^ k * |p k / (1 - p (k + 1)) - 1 / d| ≤
          1 * |p k / (1 - p (k + 1)) - 1 / d| := mul_le_mul_of_nonneg_right hdk (abs_nonneg _)
      _ = |p k / (1 - p (k + 1)) - 1 / d| := one_mul _
      _ ≤ _ := hA k hk'
  have h3 : ∑ k ∈ range r, C7 * ε * (θ + T k) =
      C7 * ε * ((r : ℝ) * θ + ∑ k ∈ range r, T k) := by
    rw [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  have h4 : C7 * ε * ((r : ℝ) * θ + ∑ k ∈ range r, T k) ≤ C7 * ε * (θ' + S) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC7 hε0)
  have h5 : ((d : ℝ)⁻¹) ^ r * |p r - pZero d| ≤ ((d : ℝ)⁻¹) ^ r := by
    calc ((d : ℝ)⁻¹) ^ r * |p r - pZero d| ≤ ((d : ℝ)⁻¹) ^ r * 1 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := mul_one _
  linarith only [h, h2, h3, h4, h5]

/-- (A6)(i) with the passed tests: `g² = c² d^{−2r} e^ℓ` with
`|ℓ| ≤ d^{−r}/V_m + ((1+C₇)/V_m + 4dC₇) ε(θ' + S)`, `V_m = m(1−M)` ("By (A6),
`|log(g_x²/(c_{i(x)}²d^{−2r}))| ≤ C(d^{−r}+ε₀(1+r)^{1−U}+ε₀Σ_{v⪯x}t(v))`", arms.md:126). -/
private lemma a7p_logerr {d : ℕ} (hd : 2 ≤ d) (H_a6_alg : A6Stmt d) {r : ℕ} {p T : ℕ → ℝ}
    {m M b0 C7 ε θ θ' S : ℝ} (hm : 0 < m) (hM : M < 1)
    (hp : ∀ k ≤ r, m ≤ p k ∧ p k ≤ M) (hb0m : m ≤ b0) (hb0M : b0 ≤ M)
    (hpZm : m ≤ pZero d) (hpZM : pZero d ≤ M) (hC7 : 0 ≤ C7) (hε0 : 0 ≤ ε)
    (hεa : 4 * d * C7 * ε ≤ 1) (hT : ∀ k ≤ r, 0 ≤ T k ∧ T k ≤ 1)
    (hθθ' : θ ≤ θ') (hθ'1 : θ' ≤ 1) (hrθ : (r : ℝ) * θ ≤ θ')
    (hS : ∑ k ∈ range (r + 1), T k ≤ S)
    (hA : ∀ k < r, |p k / (1 - p (k + 1)) - 1 / d| ≤ C7 * ε * (θ + T k))
    (hR : |p r - b0| ≤ ε * (θ + T r)) :
    ∃ ℓ : ℝ, (∏ k ∈ range r, Real.sqrt (p k * p (k + 1) / ((1 - p k) * (1 - p (k + 1))))) ^ 2 =
        Real.sqrt (varB b0 / varB (pZero d)) ^ 2 * ((d : ℝ)⁻¹) ^ (2 * r) * Real.exp ℓ ∧
      |ℓ| ≤ ((d : ℝ)⁻¹) ^ r / (m * (1 - M)) +
        ((1 + C7) / (m * (1 - M)) + 4 * d * C7) * (ε * (θ' + S)) := by
  have H1 := H_a6_alg.1
  have hD2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hD0 : (0 : ℝ) < d := by linarith
  have hM1 : M ≤ 1 := hM.le
  have hpZ0' : (0 : ℝ) < pZero d := by unfold pZero; positivity
  have hpZ1' : pZero d < 1 := by
    unfold pZero; rw [div_lt_one (by positivity)]; linarith
  have hpZ0 : 0 < varB (pZero d) := by unfold varB; nlinarith
  have hVm0 : 0 < m * (1 - M) := mul_pos hm (by linarith)
  have hp01 : ∀ k ≤ r, 0 < p k ∧ p k < 1 := fun k hk =>
    ⟨lt_of_lt_of_le hm (hp k hk).1, lt_of_le_of_lt (hp k hk).2 hM⟩
  have hpV : ∀ k ≤ r, m * (1 - M) ≤ varB (p k) := fun k hk =>
    a7p_varB_lower hm.le hM1 (hp k hk).1 (hp k hk).2
  have hbV : m * (1 - M) ≤ varB b0 := a7p_varB_lower hm.le hM1 hb0m hb0M
  have hzV : m * (1 - M) ≤ varB (pZero d) := a7p_varB_lower hm.le hM1 hpZm hpZM
  have hb00 : 0 ≤ b0 := hm.le.trans hb0m
  have hb01 : b0 ≤ 1 := hb0M.trans hM1
  have hTsum : ∑ k ∈ range r, T k + T r ≤ S := by rw [← sum_range_succ]; exact hS
  have hTr0 : 0 ≤ ∑ k ∈ range r, T k :=
    sum_nonneg fun k hk => (hT k (by have := mem_range.1 hk; omega)).1
  have hTrr : 0 ≤ T r := (hT r le_rfl).1
  have hSr : ∑ k ∈ range r, T k ≤ S := by linarith
  have hTrS : T r ≤ S := by linarith
  -- `|a_k − 1/d| ≤ 1/(2d)` and `|log(d a_k)| ≤ 2d|a_k − 1/d|`
  have ha_small : ∀ k < r, |p k / (1 - p (k + 1)) - 1 / d| ≤ 1 / (2 * d) := by
    intro k hk
    have h1 := hA k hk
    have hTk := hT k hk.le
    have hθ1 : θ ≤ 1 := hθθ'.trans hθ'1
    have h0 : θ + T k ≤ 2 := by linarith [hTk.2]
    have h2 : C7 * ε * (θ + T k) ≤ C7 * ε * 2 :=
      mul_le_mul_of_nonneg_left h0 (mul_nonneg hC7 hε0)
    have h3 : C7 * ε * 2 ≤ 1 / (2 * d) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  have hlog_a : ∀ k < r, |Real.log (d * (p k / (1 - p (k + 1))))| ≤
      2 * d * |p k / (1 - p (k + 1)) - 1 / d| ∧ 0 < (d : ℝ) * (p k / (1 - p (k + 1))) := by
    intro k hk
    have h1 := ha_small k hk
    have e : (d : ℝ) * (p k / (1 - p (k + 1))) - 1 = d * (p k / (1 - p (k + 1)) - 1 / d) := by
      rw [mul_sub, mul_one_div_cancel hD0.ne']
    have h2 : |(d : ℝ) * (p k / (1 - p (k + 1))) - 1| = d * |p k / (1 - p (k + 1)) - 1 / d| := by
      rw [e, abs_mul, abs_of_pos hD0]
    have h3 : |(d : ℝ) * (p k / (1 - p (k + 1))) - 1| ≤ 1 / 2 := by
      rw [h2]
      calc (d : ℝ) * |p k / (1 - p (k + 1)) - 1 / d| ≤ d * (1 / (2 * d)) :=
            mul_le_mul_of_nonneg_left h1 hD0.le
        _ = 1 / 2 := by field_simp
    have h4 : (1 : ℝ) / 2 ≤ d * (p k / (1 - p (k + 1))) := by
      have := (abs_le.1 h3).1; linarith
    have h5 := a7p_abs_log_sub_le (by norm_num : (0 : ℝ) < 1 / 2) h4
      (by norm_num : (1 : ℝ) / 2 ≤ 1)
    rw [Real.log_one, sub_zero] at h5
    refine ⟨?_, by linarith⟩
    calc |Real.log (d * (p k / (1 - p (k + 1))))| ≤
          |(d : ℝ) * (p k / (1 - p (k + 1))) - 1| / (1 / 2) := h5
      _ = 2 * d * |p k / (1 - p (k + 1)) - 1 / d| := by rw [h2]; ring
  have hGid := H1 r p hp01
  have hV0 : 0 < varB (p 0) := lt_of_lt_of_le hVm0 (hpV 0 (Nat.zero_le _))
  have hVr : 0 < varB (p r) := lt_of_lt_of_le hVm0 (hpV r le_rfl)
  have hVb : 0 < varB b0 := lt_of_lt_of_le hVm0 hbV
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = (Real.log (varB (p r)) - Real.log (varB b0)) +
      (Real.log (varB (pZero d)) - Real.log (varB (p 0))) +
      ∑ k ∈ range r, 2 * Real.log (d * (p k / (1 - p (k + 1)))) := ⟨_, rfl⟩
  have hexpℓ : Real.exp ℓ = varB (p r) / varB b0 * (varB (pZero d) / varB (p 0)) *
      ∏ k ∈ range r, ((d : ℝ) * (p k / (1 - p (k + 1)))) ^ 2 := by
    rw [hℓ, Real.exp_add, Real.exp_add, Real.exp_sub, Real.exp_sub, Real.exp_log hVr,
      Real.exp_log hVb, Real.exp_log hpZ0, Real.exp_log hV0, Real.exp_sum]
    congr 1
    refine prod_congr rfl fun k hk => ?_
    have hk' := (hlog_a k (mem_range.1 hk)).2
    rw [show (2 : ℝ) * Real.log (d * (p k / (1 - p (k + 1)))) =
        Real.log (d * (p k / (1 - p (k + 1)))) + Real.log (d * (p k / (1 - p (k + 1)))) by ring,
      Real.exp_add, Real.exp_log hk']
    ring
  have hprod2 : ∏ k ∈ range r, ((d : ℝ) * (p k / (1 - p (k + 1)))) ^ 2 =
      (d : ℝ) ^ (2 * r) * (∏ k ∈ range r, p k / (1 - p (k + 1))) ^ 2 := by
    rw [prod_pow, prod_mul_distrib, prod_const, card_range, mul_pow, ← pow_mul, mul_comm r 2]
  have hdd : ((d : ℝ)⁻¹) ^ (2 * r) * (d : ℝ) ^ (2 * r) = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hD0.ne', one_pow]
  refine ⟨ℓ, ?_, ?_⟩
  · rw [hGid, mul_pow, Real.sq_sqrt (div_nonneg hVr.le hV0.le),
      Real.sq_sqrt (div_nonneg hVb.le hpZ0.le), hexpℓ, hprod2]
    generalize (∏ k ∈ range r, p k / (1 - p (k + 1))) = Pa
    generalize ((d : ℝ)⁻¹) ^ (2 * r) = DI at hdd ⊢
    have hb := hVb.ne'
    have hz := hpZ0.ne'
    calc varB (p r) / varB (p 0) * Pa ^ 2
        = varB (p r) / varB (p 0) * Pa ^ 2 * (DI * (d : ℝ) ^ (2 * r)) * (varB b0 / varB b0) *
            (varB (pZero d) / varB (pZero d)) := by
          rw [hdd, div_self hb, div_self hz]; ring
      _ = _ := by ring
  · have hp0 := a7p_endpoint hd H_a6_alg hC7 hε0 hp01 hpZ0'.le hpZ1'.le hrθ hSr hA
    have he1 : |Real.log (varB (p r)) - Real.log (varB b0)| ≤ ε * (θ' + S) / (m * (1 - M)) := by
      have h1 := a7p_abs_log_sub_le hVm0 (hpV r le_rfl) hbV
      have h2 : |varB (p r) - varB b0| ≤ |p r - b0| :=
        a7p_varB_lip (hp01 r le_rfl).1.le (hp01 r le_rfl).2.le hb00 hb01
      have h3 : |p r - b0| ≤ ε * (θ' + S) :=
        hR.trans (mul_le_mul_of_nonneg_left (by linarith) hε0)
      calc _ ≤ |varB (p r) - varB b0| / (m * (1 - M)) := h1
        _ ≤ ε * (θ' + S) / (m * (1 - M)) := div_le_div_of_nonneg_right (h2.trans h3) hVm0.le
    have he2 : |Real.log (varB (pZero d)) - Real.log (varB (p 0))| ≤
        (((d : ℝ)⁻¹) ^ r + C7 * ε * (θ' + S)) / (m * (1 - M)) := by
      have h1 := a7p_abs_log_sub_le hVm0 hzV (hpV 0 (Nat.zero_le _))
      have h2 : |varB (pZero d) - varB (p 0)| ≤ |pZero d - p 0| :=
        a7p_varB_lip hpZ0'.le hpZ1'.le (hp01 0 (Nat.zero_le _)).1.le
          (hp01 0 (Nat.zero_le _)).2.le
      rw [abs_sub_comm (pZero d)] at h2
      calc _ ≤ |varB (pZero d) - varB (p 0)| / (m * (1 - M)) := h1
        _ ≤ _ := div_le_div_of_nonneg_right (h2.trans hp0) hVm0.le
    have he3 : |∑ k ∈ range r, 2 * Real.log (d * (p k / (1 - p (k + 1))))| ≤
        4 * d * C7 * ε * (θ' + S) := by
      calc _ ≤ ∑ k ∈ range r, |2 * Real.log (d * (p k / (1 - p (k + 1))))| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ range r, 4 * d * (C7 * ε * (θ + T k)) := by
            refine sum_le_sum fun k hk => ?_
            have hk' := mem_range.1 hk
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            have h1 := (hlog_a k hk').1
            have h2 := mul_le_mul_of_nonneg_left (hA k hk') hD0.le
            linarith only [h1, h2]
        _ = 4 * d * C7 * ε * ((r : ℝ) * θ + ∑ k ∈ range r, T k) := by
            rw [← mul_sum, ← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]; ring
        _ ≤ 4 * d * C7 * ε * (θ' + S) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have habs : |ℓ| ≤ |Real.log (varB (p r)) - Real.log (varB b0)| +
        |Real.log (varB (pZero d)) - Real.log (varB (p 0))| +
        |∑ k ∈ range r, 2 * Real.log (d * (p k / (1 - p (k + 1))))| := by
      rw [hℓ]; exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have e : ε * (θ' + S) / (m * (1 - M)) + (((d : ℝ)⁻¹) ^ r + C7 * ε * (θ' + S)) / (m * (1 - M)) +
        4 * d * C7 * ε * (θ' + S) =
        ((d : ℝ)⁻¹) ^ r / (m * (1 - M)) + ((1 + C7) / (m * (1 - M)) + 4 * d * C7) * (ε * (θ' + S)) := by
      ring
    linarith only [habs, he1, he2, he3, e]

/-- The final assembly on abstract reals: with `g² = c² D e^ℓ`, `|ℓ| ≤ X + Y`, `X ≤ K₂θ'` bounded and
`Y ≤ κS`, the three terms of the (S9) summand cost `C D (θ' + (e^{α+κS} − 1))` ("one may dominate the
product of a small sum `s≥0` and `e^s` by `e^{2s}−1` and choose `2Cε₀≤κ`", arms.md:130). -/
private lemma a7p_assemble {G2 c2 DI ℓ X Y K2 cc C7 θ' α α' S κ E : ℝ}
    (hG : G2 = c2 * DI * Real.exp ℓ) (hℓ : |ℓ| ≤ X + Y)
    (hc20 : 0 ≤ c2) (hc2 : c2 ≤ cc) (hDI : 0 ≤ DI) (hcc : 0 ≤ cc) (hC7 : 0 ≤ C7)
    (hX0 : 0 ≤ X) (hXK : X ≤ K2 * θ') (hXK2 : X ≤ K2) (hK2 : 0 ≤ K2)
    (hθ' : 0 ≤ θ') (hY0 : 0 ≤ Y) (hY : Y ≤ κ * S) (hα' : 0 ≤ α') (hαα : α' ≤ α)
    (hE : E ≤ (9 + C7) * θ' + Y) :
    |G2 - c2 * DI| + G2 * (Real.exp α' - 1) + DI * E ≤
      (cc * Real.exp K2 * K2 + 9 + C7 + 2 * cc * Real.exp K2 + 1) * DI *
        (θ' + (Real.exp (α + κ * S) - 1)) := by
  have hα0 : 0 ≤ α := hα'.trans hαα
  have hYexp : Real.exp Y - 1 ≤ Real.exp (α + κ * S) - 1 := by
    have : Y ≤ α + κ * S := by linarith
    linarith [Real.exp_le_exp.2 this]
  have hEm0 : 0 ≤ Real.exp (α + κ * S) - 1 := by
    linarith [Real.add_one_le_exp (α + κ * S)]
  have hYle : Y ≤ Real.exp Y - 1 := by linarith [Real.add_one_le_exp Y]
  have hexpl : Real.exp ℓ ≤ Real.exp X * Real.exp Y := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 ((le_abs_self ℓ).trans hℓ)
  have ht1 : |G2 - c2 * DI| ≤
      DI * (cc * Real.exp K2 * K2 * θ' + cc * Real.exp K2 * (Real.exp (α + κ * S) - 1)) := by
    have e : G2 - c2 * DI = c2 * DI * (Real.exp ℓ - 1) := by rw [hG]; ring
    rw [e, abs_mul, abs_of_nonneg (mul_nonneg hc20 hDI)]
    have h1 : |Real.exp ℓ - 1| ≤ Real.exp (X + Y) - 1 :=
      (a7p_abs_exp_sub_one_le ℓ).trans (by linarith [Real.exp_le_exp.2 hℓ])
    have h2 := a7p_exp_add_sub_one_le X Y
    have h3 : Real.exp X * (X + (Real.exp Y - 1)) ≤
        Real.exp K2 * (K2 * θ' + (Real.exp (α + κ * S) - 1)) :=
      mul_le_mul (Real.exp_le_exp.2 hXK2) (by linarith) (by linarith) (Real.exp_pos _).le
    have h4 : |Real.exp ℓ - 1| ≤ Real.exp K2 * (K2 * θ' + (Real.exp (α + κ * S) - 1)) := by
      linarith
    have hB0 : 0 ≤ Real.exp K2 * (K2 * θ' + (Real.exp (α + κ * S) - 1)) :=
      mul_nonneg (Real.exp_pos _).le (add_nonneg (mul_nonneg hK2 hθ') hEm0)
    calc c2 * DI * |Real.exp ℓ - 1| ≤
          c2 * DI * (Real.exp K2 * (K2 * θ' + (Real.exp (α + κ * S) - 1))) :=
          mul_le_mul_of_nonneg_left h4 (mul_nonneg hc20 hDI)
      _ ≤ cc * DI * (Real.exp K2 * (K2 * θ' + (Real.exp (α + κ * S) - 1))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc2 hDI) hB0
      _ = _ := by ring
  have ht2 : G2 * (Real.exp α' - 1) ≤ DI * (cc * Real.exp K2 * (Real.exp (α + κ * S) - 1)) := by
    have hα'1 : 0 ≤ Real.exp α' - 1 := by linarith [Real.add_one_le_exp α']
    have h1 : Real.exp Y * (Real.exp α' - 1) ≤ Real.exp (α + κ * S) - 1 := by
      have h := Real.exp_le_exp.2 hαα
      have h2 : Real.exp Y * (Real.exp α - 1) = Real.exp (α + Y) - Real.exp Y := by
        rw [Real.exp_add]; ring
      have h3 : Real.exp (α + Y) ≤ Real.exp (α + κ * S) := Real.exp_le_exp.2 (by linarith)
      have h4 : 1 ≤ Real.exp Y := by linarith [Real.add_one_le_exp Y]
      have h5 := mul_le_mul_of_nonneg_left (show Real.exp α' - 1 ≤ Real.exp α - 1 by linarith)
        (Real.exp_pos Y).le
      linarith
    rw [hG]
    calc c2 * DI * Real.exp ℓ * (Real.exp α' - 1) ≤
          c2 * DI * (Real.exp X * Real.exp Y) * (Real.exp α' - 1) := by
          apply mul_le_mul_of_nonneg_right _ hα'1
          exact mul_le_mul_of_nonneg_left hexpl (mul_nonneg hc20 hDI)
      _ = c2 * DI * Real.exp X * (Real.exp Y * (Real.exp α' - 1)) := by ring
      _ ≤ cc * DI * Real.exp K2 * (Real.exp (α + κ * S) - 1) := by
          apply mul_le_mul _ h1 (mul_nonneg (Real.exp_pos _).le hα'1)
            (mul_nonneg (mul_nonneg hcc hDI) (Real.exp_pos _).le)
          exact mul_le_mul (mul_le_mul_of_nonneg_right hc2 hDI) (Real.exp_le_exp.2 hXK2)
            (Real.exp_pos _).le (mul_nonneg hcc hDI)
      _ = _ := by ring
  have ht3 : DI * E ≤ DI * ((9 + C7) * θ' + (Real.exp (α + κ * S) - 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) hDI
  have hA0 : 0 ≤ cc * Real.exp K2 * K2 + 9 + C7 := by positivity
  have hB0 : 0 ≤ 2 * cc * Real.exp K2 + 1 := by positivity
  have hfin : (cc * Real.exp K2 * K2 + 9 + C7) * θ' +
      (2 * cc * Real.exp K2 + 1) * (Real.exp (α + κ * S) - 1) ≤
      (cc * Real.exp K2 * K2 + 9 + C7 + 2 * cc * Real.exp K2 + 1) *
        (θ' + (Real.exp (α + κ * S) - 1)) := by
    nlinarith only [mul_nonneg hA0 hEm0, mul_nonneg hB0 hθ']
  calc |G2 - c2 * DI| + G2 * (Real.exp α' - 1) + DI * E
      ≤ DI * (cc * Real.exp K2 * K2 * θ' + cc * Real.exp K2 * (Real.exp (α + κ * S) - 1)) +
          DI * (cc * Real.exp K2 * (Real.exp (α + κ * S) - 1)) +
          DI * ((9 + C7) * θ' + (Real.exp (α + κ * S) - 1)) := add_le_add (add_le_add ht1 ht2) ht3
    _ = DI * ((cc * Real.exp K2 * K2 + 9 + C7) * θ' +
          (2 * cc * Real.exp K2 + 1) * (Real.exp (α + κ * S) - 1)) := by ring
    _ ≤ DI * ((cc * Real.exp K2 * K2 + 9 + C7 + 2 * cc * Real.exp K2 + 1) *
          (θ' + (Real.exp (α + κ * S) - 1))) := mul_le_mul_of_nonneg_left hfin hDI
    _ = _ := by ring

/-- **The analytic core of [A7-PASS]** (arms.md:123–130), on real sequences indexed by the arm
(`k = 0` at the target `x`, `k = r` at the root): occupancies `p_k ∈ [m, M]`, test weights
`T_k ∈ [0, 1]` with `Σ_{k ≤ r} T_k ≤ S`, the root reference `b⁰ ∈ [m, M]`, and the passed tests in
the form `|a_k − 1/d| ≤ C₇ε₁((1+r)^{−U} + T_k)` (`a_k = p_k/(1−p_{k+1})`) and
`|p_r − b⁰| ≤ ε₁((1+r)^{−U} + T_r)`. Then the summand of (S9) is at most
`C d^{−2r}((1+r)^{1−U} + (e^{α+κS} − 1))` for every `0 ≤ α' ≤ α`. -/
private theorem a7p_core {d : ℕ} (hd : 2 ≤ d) (H_a6_alg : A6Stmt d) {m M C7 κ : ℝ}
    (hm : 0 < m) (hM : M < 1) (hC7 : 0 ≤ C7) (hκ : 0 < κ) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℕ) (p T : ℕ → ℝ) (b0 α α' S : ℝ),
      (∀ k ≤ r, m ≤ p k ∧ p k ≤ M) → m ≤ b0 → b0 ≤ M → m ≤ pZero d → pZero d ≤ M →
      (∀ k ≤ r, 0 ≤ T k ∧ T k ≤ 1) → ∑ k ∈ range (r + 1), T k ≤ S →
      (∀ k < r, |p k / (1 - p (k + 1)) - 1 / d| ≤
        C7 * ε₁ * (((1 + (r : ℝ)) ^ armsU)⁻¹ + T k)) →
      |p r - b0| ≤ ε₁ * (((1 + (r : ℝ)) ^ armsU)⁻¹ + T r) →
      0 ≤ α' → α' ≤ α →
      |(∏ k ∈ range r, Real.sqrt (p k * p (k + 1) / ((1 - p k) * (1 - p (k + 1))))) ^ 2 -
          Real.sqrt (varB b0 / varB (pZero d)) ^ 2 * ((d : ℝ)⁻¹) ^ (2 * r)| +
        (∏ k ∈ range r, Real.sqrt (p k * p (k + 1) / ((1 - p k) * (1 - p (k + 1))))) ^ 2 *
          (Real.exp α' - 1) +
        ((d : ℝ)⁻¹) ^ (2 * r) * (|p 0 - pZero d| + |p r - b0|) ≤
      C * ((d : ℝ)⁻¹) ^ (2 * r) *
        (((1 + (r : ℝ)) ^ (armsU - 1))⁻¹ + (Real.exp (α + κ * S) - 1)) := by
  have hD2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hD0 : (0 : ℝ) < d := by linarith
  have hpZ0' : (0 : ℝ) < pZero d := by unfold pZero; positivity
  have hpZ1' : pZero d < 1 := by
    unfold pZero; rw [div_lt_one (by positivity)]; linarith
  have hpZ0 : 0 < varB (pZero d) := by unfold varB; nlinarith
  obtain ⟨Vm, hVm⟩ : ∃ Vm : ℝ, Vm = m * (1 - M) := ⟨_, rfl⟩
  have hVm0 : 0 < Vm := by rw [hVm]; exact mul_pos hm (by linarith)
  obtain ⟨K1, hK1⟩ : ∃ K1 : ℝ, K1 = (1 + C7) / Vm + 4 * d * C7 + (1 + C7) := ⟨_, rfl⟩
  have hK10 : 0 ≤ K1 := by rw [hK1]; positivity
  obtain ⟨K2, hK2⟩ : ∃ K2 : ℝ, K2 = 8 / Vm + K1 := ⟨_, rfl⟩
  have hK20 : 0 ≤ K2 := by rw [hK2]; positivity
  obtain ⟨cc, hcc⟩ : ∃ cc : ℝ, cc = 1 / varB (pZero d) := ⟨_, rfl⟩
  have hcc0 : 0 ≤ cc := by rw [hcc]; positivity
  obtain ⟨ε₁, hε₁⟩ : ∃ ε₁ : ℝ, ε₁ = min 1 (min (1 / (4 * d * C7 + 1)) (κ / (K1 + 1))) :=
    ⟨_, rfl⟩
  have hε0 : 0 < ε₁ := by
    rw [hε₁]; exact lt_min one_pos (lt_min (by positivity) (by positivity))
  have hε1 : ε₁ ≤ 1 := by rw [hε₁]; exact min_le_left _ _
  have hεa : 4 * d * C7 * ε₁ ≤ 1 := by
    have h : ε₁ ≤ 1 / (4 * d * C7 + 1) := by
      rw [hε₁]; exact (min_le_right _ _).trans (min_le_left _ _)
    have hpos : 0 < 4 * (d : ℝ) * C7 + 1 := by positivity
    rw [le_div_iff₀ hpos] at h
    linarith
  have hεκ : K1 * ε₁ ≤ κ := by
    have h : ε₁ ≤ κ / (K1 + 1) := by
      rw [hε₁]; exact (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by linarith)] at h
    linarith
  refine ⟨ε₁, hε0, cc * Real.exp K2 * K2 + 9 + C7 + 2 * cc * Real.exp K2 + 1, by positivity, ?_⟩
  intro r p T b0 α α' S hp hb0m hb0M hpZm hpZM hT hS hA hR hα'0 hα'α
  rw [show armsU - 1 = 3 from rfl]
  rw [show armsU = 4 from rfl] at hA hR
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = ((1 + (r : ℝ)) ^ 4)⁻¹ := ⟨_, rfl⟩
  obtain ⟨θ', hθ'⟩ : ∃ θ' : ℝ, θ' = ((1 + (r : ℝ)) ^ 3)⁻¹ := ⟨_, rfl⟩
  rw [← hθ] at hA hR
  rw [← hθ']
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hθ'0 : 0 ≤ θ' := by rw [hθ']; positivity
  have e4 : θ = θ' * (1 + (r : ℝ))⁻¹ := by rw [hθ, hθ', pow_succ, mul_inv]
  have hinv1 : (1 + (r : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hrinv : (r : ℝ) * (1 + (r : ℝ))⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]; linarith
  have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
  have hθθ' : θ ≤ θ' := by
    rw [e4]
    calc θ' * (1 + (r : ℝ))⁻¹ ≤ θ' * 1 := mul_le_mul_of_nonneg_left hinv1 hθ'0
      _ = θ' := mul_one _
  have hrθ : (r : ℝ) * θ ≤ θ' := by
    rw [e4]
    calc (r : ℝ) * (θ' * (1 + (r : ℝ))⁻¹) = θ' * ((r : ℝ) * (1 + (r : ℝ))⁻¹) := by ring
      _ ≤ θ' * 1 := mul_le_mul_of_nonneg_left hrinv hθ'0
      _ = θ' := mul_one _
  have hθ'1 : θ' ≤ 1 := by rw [hθ']; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hdr : ((d : ℝ)⁻¹) ^ r ≤ 8 * θ' := by rw [hθ']; exact a7p_dinv_pow_le hd r
  have hTsum : ∑ k ∈ range r, T k + T r ≤ S := by rw [← sum_range_succ]; exact hS
  have hTr0 : 0 ≤ ∑ k ∈ range r, T k :=
    sum_nonneg fun k hk => (hT k (by have := mem_range.1 hk; omega)).1
  have hTrr : 0 ≤ T r := (hT r le_rfl).1
  have hSr : ∑ k ∈ range r, T k ≤ S := by linarith
  have hTrS : T r ≤ S := by linarith
  have hS0 : 0 ≤ S := by linarith
  have hp01 : ∀ k ≤ r, 0 < p k ∧ p k < 1 := fun k hk =>
    ⟨lt_of_lt_of_le hm (hp k hk).1, lt_of_le_of_lt (hp k hk).2 hM⟩
  have hb01 : b0 ≤ 1 := hb0M.trans hM.le
  have hb00 : 0 ≤ b0 := hm.le.trans hb0m
  obtain ⟨ℓ, hGℓ, hℓ⟩ := a7p_logerr hd H_a6_alg hm hM hp hb0m hb0M hpZm hpZM hC7 hε0.le hεa
    hT hθθ' hθ'1 hrθ hS hA hR
  have hp0 := a7p_endpoint hd H_a6_alg hC7 hε0.le hp01 hpZ0'.le hpZ1'.le hrθ hSr hA
  rw [← hVm] at hℓ
  have hXY : |ℓ| ≤ (((d : ℝ)⁻¹) ^ r / Vm + K1 * ε₁ * θ') + K1 * ε₁ * S := by
    have hK : ((1 + C7) / Vm + 4 * d * C7) * (ε₁ * (θ' + S)) ≤ K1 * (ε₁ * (θ' + S)) :=
      mul_le_mul_of_nonneg_right (by rw [hK1]; linarith) (mul_nonneg hε0.le (by linarith))
    have e2 : ((d : ℝ)⁻¹) ^ r / Vm + K1 * ε₁ * θ' + K1 * ε₁ * S =
        ((d : ℝ)⁻¹) ^ r / Vm + K1 * (ε₁ * (θ' + S)) := by ring
    rw [e2]; linarith only [hℓ, hK]
  have hX0 : 0 ≤ ((d : ℝ)⁻¹) ^ r / Vm + K1 * ε₁ * θ' := by positivity
  have hXK : ((d : ℝ)⁻¹) ^ r / Vm + K1 * ε₁ * θ' ≤ K2 * θ' := by
    have h2 : ((d : ℝ)⁻¹) ^ r / Vm ≤ 8 * θ' / Vm := div_le_div_of_nonneg_right hdr hVm0.le
    have h3 : K1 * θ' * ε₁ ≤ K1 * θ' * 1 :=
      mul_le_mul_of_nonneg_left hε1 (mul_nonneg hK10 hθ'0)
    have e : K2 * θ' = 8 * θ' / Vm + K1 * θ' := by rw [hK2]; ring
    linarith only [h2, h3, e]
  have hXK2 : ((d : ℝ)⁻¹) ^ r / Vm + K1 * ε₁ * θ' ≤ K2 := by
    have := mul_le_mul_of_nonneg_left hθ'1 hK20
    linarith only [hXK, this]
  have hY0 : 0 ≤ K1 * ε₁ * S := mul_nonneg (mul_nonneg hK10 hε0.le) hS0
  have hYκ : K1 * ε₁ * S ≤ κ * S := mul_le_mul_of_nonneg_right hεκ hS0
  have hVb : 0 ≤ varB b0 / varB (pZero d) := by
    unfold varB; exact div_nonneg (mul_nonneg hb00 (by linarith)) (by unfold varB at hpZ0; linarith)
  have hc2e : Real.sqrt (varB b0 / varB (pZero d)) ^ 2 = varB b0 / varB (pZero d) :=
    Real.sq_sqrt hVb
  have hc2cc : Real.sqrt (varB b0 / varB (pZero d)) ^ 2 ≤ cc := by
    rw [hc2e, hcc]
    refine div_le_div_of_nonneg_right ?_ hpZ0.le
    unfold varB; exact mul_le_one₀ hb01 (by linarith) (by linarith)
  have hE : |p 0 - pZero d| + |p r - b0| ≤ (9 + C7) * θ' + K1 * ε₁ * S := by
    have h2 : C7 * θ' * ε₁ ≤ C7 * θ' * 1 := mul_le_mul_of_nonneg_left hε1 (mul_nonneg hC7 hθ'0)
    have h3a : ε₁ * T r ≤ ε₁ * S := mul_le_mul_of_nonneg_left hTrS hε0.le
    have h3b : ε₁ * θ ≤ 1 * θ := mul_le_mul_of_nonneg_right hε1 hθ0
    have h4 : (1 + C7) * (ε₁ * S) ≤ K1 * (ε₁ * S) := by
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hε0.le hS0)
      rw [hK1]
      have : 0 ≤ (1 + C7) / Vm + 4 * d * C7 := by positivity
      linarith
    linarith only [hp0, hdr, h2, hR, h3a, h3b, hθθ', h4]
  exact a7p_assemble hGℓ hXY (sq_nonneg _) hc2cc (by positivity) hcc0 hC7 hX0 hXK hXK2 hK20
    hθ'0 hY0 hYκ hα'0 hα'α hE

/-! ## 5. Graph-side helpers -/

section graph

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
  (X : Finset V)

/-- `W_* ⊆ ncEnds L`: a chord surviving in `J` has its endpoints off `D = crowdSet L`, so it is not
crowded (W-J §3.1 step 1: "`α_x^I ≤ α_x` computed against all non-crowded chords"). -/
private lemma a7p_wStar_sub (par : V → Option V) (L : ℕ) (act : V → ℝ) (ω : Finset V) :
    wStar H X par (jSet H act (crowdSet H X par L) ω) ⊆ ncEnds H X par L := by
  intro z hz
  simp only [wStar, mem_filter, mem_univ, true_and] at hz
  obtain ⟨e, he, hJ, hze⟩ := hz
  simp only [ncEnds, mem_filter, mem_univ, true_and]
  refine ⟨e, he, fun hcr => ?_, hze⟩
  have hzJ := hJ z hze
  simp only [jSet, mem_filter, mem_univ, true_and] at hzJ
  apply hzJ.1
  simp only [crowdSet, mem_filter, mem_univ, true_and]
  exact ⟨e, he, hcr, hze⟩

omit [DecidableRel H.Adj] in
private lemma a7p_expDistWt_mono {κ : ℝ} (hκ : 0 ≤ κ) (v : V) {B B' : Finset V} (h : B ⊆ B') :
    expDistWt H κ v B ≤ expDistWt H κ v B' := by
  have hle : setEDist H v B' ≤ setEDist H v B := Finset.inf_mono h
  unfold expDistWt
  by_cases hB : setEDist H v B = ⊤
  · rw [if_pos hB]
    split_ifs
    · exact le_rfl
    · exact (Real.exp_pos _).le
  · have hB' : setEDist H v B' ≠ ⊤ := ne_top_of_le_ne_top hB hle
    rw [if_neg hB, if_neg hB']
    apply Real.exp_le_exp.2
    have h1 := ENat.toNat_le_toNat hle hB
    have h2 : ((setEDist H v B').toNat : ℝ) ≤ (setEDist H v B).toNat := by exact_mod_cast h1
    have := mul_le_mul_of_nonneg_left h2 hκ
    linarith

omit [DecidableRel H.Adj] in
private lemma a7p_expDistWt_le_one {κ : ℝ} (hκ : 0 ≤ κ) (v : V) (B : Finset V) :
    expDistWt H κ v B ≤ 1 := by
  unfold expDistWt
  split_ifs
  · exact zero_le_one
  · have h0 : (0 : ℝ) ≤ ((setEDist H v B).toNat : ℝ) := Nat.cast_nonneg _
    have := mul_nonneg hκ h0
    calc Real.exp (-κ * ((setEDist H v B).toNat : ℝ)) ≤ Real.exp 0 :=
          Real.exp_le_exp.2 (by linarith)
      _ = 1 := Real.exp_zero

omit [DecidableRel H.Adj] in
private lemma a7p_alphaArm_mono (par : V → Option V) {δ : ℝ} (hδ : 0 ≤ δ) {W W' : Finset V}
    (h : W ⊆ W') (x y : V) : alphaArm H X par δ W x y ≤ alphaArm H X par δ W' x y :=
  sum_le_sum fun v _ => a7p_expDistWt_mono H hδ v (sdiff_subset_sdiff h (subset_refl _))

end graph

/-- An active root (label in `[0, 1−a]`) has activity at least `λ_c a/2`. -/
private lemma a7p_rootAct_lower {d : ℕ} (hd : 2 ≤ d) {a u : ℝ} (ha : 0 < a) (h0 : 0 ≤ u)
    (h1 : u ≤ 1 - a) : lamc d * a / 2 ≤ rootAct d u := by
  have hl := lamc_pos hd
  have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hq : u / ((d : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hq0 : 0 ≤ u / ((d : ℝ) - 1) := div_nonneg h0 (by linarith)
  unfold rootAct
  rw [le_div_iff₀ (by linarith)]
  have hla : 0 ≤ lamc d * a / 2 := by positivity
  have e1 := mul_le_mul_of_nonneg_left hq hla
  have e2 := mul_le_mul_of_nonneg_left (show a ≤ 1 - u by linarith) hl.le
  linarith

/-! ## 6. The sub-node -/

/-- **[A7-PASS] `a7_pass`** (arms.md:123–130 "When the arm is intact and passes all tests, the root
is ordinary and `|p(i(x))−b_{i(x)}^0| ≤ B_0(i(x))+B_1(i(x))`. By (A6),
`|log(g_x²/(c_{i(x)}²d^{−2r}))| ≤ C(d^{−r}+ε₀(1+r)^{1−U}+ε₀Σ_{v⪯x}t(v))`. Thus the entire left side
of (S9) over these targets costs `CZ` by (A1) and (A2), since the endpoint errors in (A6) have the
same bound as the log error"). Plan signature: the frozen `A7PassStmt d` from `A6Stmt d`. -/
theorem a7_pass {d : ℕ} (hd : 2 ≤ d)
    (H_a6_alg : A6Stmt d) :
    A7PassStmt d := by
  intro a A δ b κ ha hA hδ hb hκ
  have hl := lamc_pos hd
  have hD2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hD0 : (0 : ℝ) < d := by linarith
  have hPb : lamc d / (1 + lamc d) < 1 := by rw [div_lt_one (by linarith)]; linarith
  obtain ⟨C6, hC6, H6⟩ := H_a6_alg.2.1 (lamc d / (1 + lamc d)) hPb
  have hK : 0 < (1 + lamc d) ^ (d + 1) + lamc d := by positivity
  have hpZ : 0 < pZero d := by unfold pZero; positivity
  have hm : 0 < min (min (lamc d * a / 2 / ((1 + lamc d) ^ (d + 1) + lamc d)) (a / d)) (pZero d) :=
    lt_min (lt_min (by positivity) (div_pos ha hD0)) hpZ
  have hd1 : (1 : ℝ) / d < 1 := by rw [div_lt_one hD0]; linarith
  have hM : max (lamc d / (1 + lamc d)) (1 / d) < 1 := max_lt hPb hd1
  have hC7 : (0 : ℝ) ≤ max 1 C6 := zero_le_one.trans (le_max_left _ _)
  obtain ⟨ε₁, hε₁, C, hC, Hcore⟩ := a7p_core hd H_a6_alg hm hM hC7 hκ
  refine ⟨ε₁, hε₁, C, hC, ?_⟩
  intro L V _ _ H _ X par hdeg hpar Y' Y hY' hY u hu ω xy hxy hus hpass
  -- the chord endpoint `x = xy.1` is rooted; its arm lies in `J`; its root is active
  have hxR : Rooted H X xy.1 := by
    classical
    have h1 : s(xy.1, xy.2) ∈ chords H X par := by
      unfold chordPairs at hxy; exact (Finset.mem_filter.1 hxy).2
    have h2 : IsChord H X par s(xy.1, xy.2) := by
      unfold chords at h1; exact (Finset.mem_filter.1 h1).2
    exact h2.2.1 xy.1 (Sym2.mem_mk_left _ _)
  have hJarm : armSet H X par xy.1 ⊆ jSet H (extAct d X u) (crowdSet H X par L) ω := hus.2.2.1
  have hiY' : treeRoot H X par xy.1 ∈ Y' := hus.2.2.2
  obtain ⟨hui0, hui1⟩ := hu.1 _ hiY'
  have ha1 : a ≤ 1 := by linarith
  have hact0 : ∀ v, 0 ≤ extAct d X u v := fun v => (extAct_mem hd ha hu v).1
  have hact1 : ∀ v, extAct d X u v ≤ lamc d := fun v => (extAct_mem hd ha hu v).2
  have hir : treeRoot H X par xy.1 = armAt H X par xy.1 (depth H X xy.1) :=
    a7p_treeRoot_eq X par xy.1
  have hiX : armAt H X par xy.1 (depth H X xy.1) ∈ X := a7p_arm_end hpar hxR
  have hx0 : armAt H X par xy.1 0 = xy.1 := a7p_arm_zero X par xy.1
  -- activities on the arm are at least `λ_c a/2`
  have hactlo : ∀ k ≤ depth H X xy.1, lamc d * a / 2 ≤ extAct d X u (armAt H X par xy.1 k) := by
    intro k hk
    rcases lt_or_eq_of_le hk with hk' | hk'
    · have hnot := (a7p_arm_step hpar hxR hk').1
      unfold extAct
      rw [if_neg hnot]
      have := mul_le_mul_of_nonneg_left ha1 hl.le
      linarith
    · rw [hk']
      unfold extAct
      rw [if_pos hiX, ← hir]
      exact a7p_rootAct_lower hd ha hui0 hui1
  -- occupancies on the arm lie in `[m, M]`
  have hpk : ∀ k ≤ depth H X xy.1,
      min (min (lamc d * a / 2 / ((1 + lamc d) ^ (d + 1) + lamc d)) (a / d)) (pZero d) ≤
          pJ H X d u (crowdSet H X par L) ω (armAt H X par xy.1 k) ∧
        pJ H X d u (crowdSet H X par L) ω (armAt H X par xy.1 k) ≤
          max (lamc d / (1 + lamc d)) (1 / d) := by
    intro k hk
    have hmem := hJarm (a7p_mem_armSet X par xy.1 hk)
    have hlo := a7p_occ_lower H hdeg hact0 hact1 hmem
    have hup := a7p_occ_upper H hact0 hact1 (jSet H (extAct d X u) (crowdSet H X par L) ω)
      (armAt H X par xy.1 k)
    refine ⟨?_, hup.trans (le_max_left _ _)⟩
    calc min (min (lamc d * a / 2 / ((1 + lamc d) ^ (d + 1) + lamc d)) (a / d)) (pZero d)
        ≤ lamc d * a / 2 / ((1 + lamc d) ^ (d + 1) + lamc d) :=
          (min_le_left _ _).trans (min_le_left _ _)
      _ ≤ extAct d X u (armAt H X par xy.1 k) / ((1 + lamc d) ^ (d + 1) + lamc d) :=
          div_le_div_of_nonneg_right (hactlo k hk) hK.le
      _ ≤ _ := hlo
  -- the root reference `b_i^0 = (1−u_i)/d ∈ [a/d, 1/d]`
  have hb0lo : a / d ≤ bRef d (u (treeRoot H X par xy.1)) := by
    unfold bRef; exact div_le_div_of_nonneg_right (by linarith) hD0.le
  have hb0hi : bRef d (u (treeRoot H X par xy.1)) ≤ 1 / d := by
    unfold bRef; exact div_le_div_of_nonneg_right (by linarith) hD0.le
  have hpZM : pZero d ≤ 1 / d := by
    unfold pZero; exact one_div_le_one_div_of_le hD0 (by linarith)
  -- the test weights `t(v) ∈ [0, 1]`, summed along the arm
  have hblog : 0 ≤ b * Real.log d := mul_nonneg hb.le (Real.log_nonneg (by linarith))
  have hT : ∀ k ≤ depth H X xy.1,
      0 ≤ expDistWt H (b * Real.log d) (armAt H X par xy.1 k) (crowdSet H X par L) ∧
        expDistWt H (b * Real.log d) (armAt H X par xy.1 k) (crowdSet H X par L) ≤ 1 :=
    fun k _ => ⟨expDistWt_nonneg H _ _ _, a7p_expDistWt_le_one H hblog _ _⟩
  have hS : ∑ k ∈ range (depth H X xy.1 + 1),
      expDistWt H (b * Real.log d) (armAt H X par xy.1 k) (crowdSet H X par L) ≤
      ∑ v ∈ armSet H X par xy.1, expDistWt H (b * Real.log d) v (crowdSet H X par L) :=
    le_of_eq (a7p_sum_armSet hpar hxR
      (fun v => expDistWt H (b * Real.log d) v (crowdSet H X par L))).symm
  -- the passed tests at nonroots, through (A6)(ii)
  have hAk : ∀ k < depth H X xy.1,
      |pJ H X d u (crowdSet H X par L) ω (armAt H X par xy.1 k) /
          (1 - pJ H X d u (crowdSet H X par L) ω (armAt H X par xy.1 (k + 1))) - 1 / d| ≤
        max 1 C6 * ε₁ * (((1 + (depth H X xy.1 : ℝ)) ^ armsU)⁻¹ +
          expDistWt H (b * Real.log d) (armAt H X par xy.1 k) (crowdSet H X par L)) := by
    intro k hk
    obtain ⟨hnot, hparent⟩ := a7p_arm_step hpar hxR hk
    have hp := hpass _ (a7p_mem_armSet X par xy.1 hk.le)
    unfold ArmPass bStat bPost at hp
    rw [if_neg hnot, if_neg hnot, hparent] at hp
    have hJ0 := a7p_occ_nonneg H hact0 (jSet H (extAct d X u) (crowdSet H X par L) ω)
    have hJ1 := a7p_occ_upper H hact0 hact1 (jSet H (extAct d X u) (crowdSet H X par L) ω)
    have hH0 := a7p_occ_nonneg H hact0 univ
    have hH1 := a7p_occ_upper H hact0 hact1 univ
    have h6 := H6 (pJ H X d u (crowdSet H X par L) ω (armAt H X par xy.1 k))
      (pJ H X d u (crowdSet H X par L) ω (armAt H X par xy.1 (k + 1)))
      (SCObs.pOcc H (extAct d X u) (armAt H X par xy.1 k))
      (SCObs.pOcc H (extAct d X u) (armAt H X par xy.1 (k + 1)))
      (hJ0 _) (hJ1 _) (hJ0 _) (hJ1 _) (hH0 _) (hH1 _) (hH0 _) (hH1 _)
    have hB0 : 0 ≤ |SCObs.pOcc H (extAct d X u) (armAt H X par xy.1 k) /
        (1 - SCObs.pOcc H (extAct d X u) (armAt H X par xy.1 (k + 1))) - 1 / d| := abs_nonneg _
    have hB1 : 0 ≤ |pJ H X d u (crowdSet H X par L) ω (armAt H X par xy.1 k) -
          SCObs.pOcc H (extAct d X u) (armAt H X par xy.1 k)| +
        |pJ H X d u (crowdSet H X par L) ω (armAt H X par xy.1 (k + 1)) -
          SCObs.pOcc H (extAct d X u) (armAt H X par xy.1 (k + 1))| := by positivity
    have e1 := mul_le_mul_of_nonneg_right (le_max_left 1 C6) hB0
    have e2 := mul_le_mul_of_nonneg_right (le_max_right 1 C6) hB1
    have e3 := mul_le_mul_of_nonneg_left hp hC7
    linarith only [h6, e1, e2, e3]
  -- the passed test at the root
  have hRk : |pJ H X d u (crowdSet H X par L) ω (armAt H X par xy.1 (depth H X xy.1)) -
        bRef d (u (treeRoot H X par xy.1))| ≤
      ε₁ * (((1 + (depth H X xy.1 : ℝ)) ^ armsU)⁻¹ +
        expDistWt H (b * Real.log d) (armAt H X par xy.1 (depth H X xy.1)) (crowdSet H X par L)) := by
    have hp := hpass _ (a7p_mem_armSet X par xy.1 le_rfl)
    unfold ArmPass bStat bPost at hp
    rw [if_pos hiX, if_pos hiX, ← hir] at hp
    rw [← hir]
    have := abs_sub_le (pJ H X d u (crowdSet H X par L) ω (treeRoot H X par xy.1))
      (SCObs.pOcc H (extAct d X u) (treeRoot H X par xy.1)) (bRef d (u (treeRoot H X par xy.1)))
    linarith only [this, hp]
  -- `α` against `W_*` is at most `α` against `ncEnds`
  have hα'0 : 0 ≤ A * alphaArm H X par δ
      (wStar H X par (jSet H (extAct d X u) (crowdSet H X par L) ω)) xy.1 xy.2 :=
    mul_nonneg hA.le (alphaArm_nonneg H X par δ _ _ _)
  have hα'α : A * alphaArm H X par δ
      (wStar H X par (jSet H (extAct d X u) (crowdSet H X par L) ω)) xy.1 xy.2 ≤
      A * alphaArm H X par δ (ncEnds H X par L) xy.1 xy.2 :=
    mul_le_mul_of_nonneg_left
      (a7p_alphaArm_mono H X par hδ.le (a7p_wStar_sub H X par L _ ω) _ _) hA.le
  -- assemble
  have e1 : pJ H X d u (crowdSet H X par L) ω xy.1 =
      pJ H X d u (crowdSet H X par L) ω (armAt H X par xy.1 0) := by rw [hx0]
  have e2 : pJ H X d u (crowdSet H X par L) ω (treeRoot H X par xy.1) =
      pJ H X d u (crowdSet H X par L) ω (armAt H X par xy.1 (depth H X xy.1)) := by rw [hir]
  unfold s9Term
  rw [e1, e2]
  exact Hcore (depth H X xy.1) (fun k => pJ H X d u (crowdSet H X par L) ω (armAt H X par xy.1 k))
    (fun k => expDistWt H (b * Real.log d) (armAt H X par xy.1 k) (crowdSet H X par L))
    (bRef d (u (treeRoot H X par xy.1))) (A * alphaArm H X par δ (ncEnds H X par L) xy.1 xy.2)
    (A * alphaArm H X par δ (wStar H X par (jSet H (extAct d X u) (crowdSet H X par L) ω))
      xy.1 xy.2)
    (∑ v ∈ armSet H X par xy.1, expDistWt H (b * Real.log d) v (crowdSet H X par L))
    hpk (((min_le_left _ _).trans (min_le_right _ _)).trans hb0lo)
    (hb0hi.trans (le_max_right _ _)) (min_le_right _ _) (hpZM.trans (le_max_right _ _))
    hT hS hAk hRk hα'0 hα'α

/-- The name the task text asks for: the same statement as `N.a7_pass`. -/
theorem a7_pass_proof {d : ℕ} (hd : 2 ≤ d) (H_a6_alg : A6Stmt d) : A7PassStmt d :=
  a7_pass hd H_a6_alg

end N
end SCArms
end CritFPTAS
