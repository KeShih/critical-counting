import CritFPTAS.SCArmsDefsPlan
import CritFPTAS.SCArmsAssembly

/-!
# SC-ARMS node [A5] `a5_sq`: proof (`N.a5_sq`, `N.a5_sq_proof`; the frozen type `A5Stmt d`)

arms.md:92–102 (repair `CORRECTIONS.md` R-A5, C-2 §6). "For `v` on an ordinary arm and `s≥0`,
uniformly in the observation, `Σ_{x⪰v, r(x)=r(v)+s}(∏_{e' on [v,x]}k(e'))² ≤ Ce^{−cs}` (A5), where a
broken product is zero. First remove the surviving chords from `J`. For this forest law … Thus the
summed squares cost at most `Cd^{−s}` by (C5). Restore the chords. At sites far from the surviving
chord endpoints the occupancy changes uniformly little by the critical angular contraction [R-A5:
computation-tree agreement, `|Δp| ≤ C_d(R−1)^{−1/2}`] … In a segment of length `s` at most `C_ρ+ρs`
sites are within a prescribed fixed radius of such endpoints, by the spacing argument of §1 … Thus
for any fixed small `ε>0` the total multiplicative loss is at most `C_εe^{εs}` by choosing the radius
and then `L`."

Frozen statement: `A5Stmt` (`SCArmsDefsNodes.lean:201`, frozen v0 sha256 `273df4f6…`); template
theorem `a5_sq` (`SCArmsNodes.lean:98`). Plan signature (`PlanSigs.lean`, `SCArmsDefsPlan.lean` sha256
`805de1f548c528563601b50dfcefbfb7fa00340f3f1ee38b9d4ba15f554049f8`): the `may_assume` sub-nodes
`A5ForestStmt d` ([A5-FOREST]), `A5AgreeStmt d` ([A5-AGREE]) and `GeoSpaceStmt` ([GEO-SPACE]) are
explicit hypotheses (verbatim the frozen propositions of `SCArmsDefsPlan.lean`), never imports.

**Proof.** Let `act = extAct d X u`, `J = jSet act D ω`, `p = hcOcc H act J`, `q = hcOcc F act J`
(`F = forestG H par`).
1. *Activities.* Every `z ∈ J` has `act z ≠ 0`; a root of label `1` has activity `0`, so every
   `z ∈ J` has `act z ≥ λ_min = min(λ_c, rootAct(1 − min(a,1)))` (`a5_sq_act_lower`). Hence
   [A5-FOREST] at `λ_min` gives `descSq q ≤ C_f d^{−s}`.
2. *Occupancy window.* On `J` both `p, q ∈ [m, M]` with `m = λ_min/((1+λ_c)^{d+1}+λ_c)`,
   `M = 1 − 1/(1+λ_c)` (`a5_sq_occ_lower`, `a5_sq_occ_le`; `F` has degree `≤ d+1`); off `J`, `p = 0`.
3. *Edge comparison.* `k_p(vw)² = f(p_v) f(p_w)`, `f(t) = t/(1−t)`, and on `[m, M]`
   `f(P) ≤ f(Q) e^{K|P−Q|}`, `K = 1/m + 1/(1−M)` (`a5_sq_ratio`). So along an arm
   `(∏ k_p)² ≤ (∏ k_q)² exp(2K Σ_{k≤s}|Δp(y_k)|)` (`a5_sq_prod_le`; a broken product is `0`).
4. *Far / near sites.* `W_* = wStar J ⊆ ncEnds L` (a surviving chord has both ends in `J`, outside
   `D = crowdSet L`, so it is not crowded; `a5_sq_wStar_sub`). At an arm site at distance `> R₀` from
   `W_*`, [A5-AGREE] gives `|Δp| ≤ C_a/√R₀`; the near sites number at most
   `(4R₀+2)(1 + s/(L−2R₀))` by [GEO-SPACE] (i); there `|Δp| ≤ 1`.
5. *Constants.* `μ = log d`; `R₀ = ⌈(8KC_a/μ)²⌉₊ + 1` (so `2KC_a/√R₀ ≤ μ/4`); `L₀ = 2R₀ + 1 +
   ⌈8K(4R₀+2)/μ⌉₊` (so `2K(4R₀+2)/(L−2R₀) ≤ μ/4`); then
   `2K Σ|Δp| ≤ C₁ + (μ/2)s`, `C₁ = 2K(4R₀+2) + 2KC_a/√R₀`, and
   `descSq p ≤ e^{C₁ + (μ/2)s} C_f d^{−s} = C_f e^{C₁} e^{−(μ/2)s}`: `c = (log d)/2`, `C = C_f e^{C₁}`.

Helpers are prefixed `a5_sq_` (one helper definition, `A5SqVert`, the vertex comparison of
step 3; and `a5_sq_lmin`). The occupancy bounds `a5_sq_Zw_mono`, `a5_sq_Zw_erase_le`,
`a5_sq_Zw_sdiff_le`, `a5_sq_vac_le`, `a5_sq_occ_lower` are copied (renamed) from
`SCClkRowsRd.lean` (`rd_Zw_mono`, `rd_Zw_erase_le`, `rd_Zw_sdiff_le`, `rd_vac_le`, `rd_occ_lower`;
another workstream's planner module, not in the root, so not imported), and `a5_sq_occ_le` from
`SCArmsN_a7_pref.lean` (`a7_pref_occ_le`, another node file). Imports only the sorry-free
`SCArmsDefsPlan` and `SCArmsAssembly` (`extAct_mem`).
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

noncomputable section

namespace CritFPTAS
namespace SCArms
namespace N

open Finset SimpleGraph SCForest SCClock

/-! ## 1. Occupancy bounds on a graph of maximum degree `≤ d + 1` -/

section a5_sq_occ

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem a5_sq_Zw_mono {c : V → ℝ} (hc : ∀ v, 0 ≤ c v) {S R : Finset V} (h : S ⊆ R) :
    Zw G c S ≤ Zw G c R := by
  unfold Zw
  refine sum_le_sum_of_subset_of_nonneg (fun J hJ => ?_) (fun J _ _ => prod_nonneg fun v _ => hc v)
  rw [mem_indepSets] at hJ ⊢
  exact ⟨hJ.1.trans h, hJ.2⟩

theorem a5_sq_Zw_erase_le {c : V → ℝ} (hc : ∀ v, 0 ≤ c v) {lam : ℝ} (hcl : ∀ v, c v ≤ lam)
    (R : Finset V) (u : V) : Zw G c R ≤ (1 + lam) * Zw G c (R.erase u) := by
  have hlam : 0 ≤ lam := (hc u).trans (hcl u)
  have hZ0 : 0 ≤ Zw G c (R.erase u) := (Zw_pos hc _).le
  by_cases hu : u ∈ R
  · rw [Zw_delete (G := G) c hu]
    have h1 : Zw G c (delN G R u) ≤ Zw G c (R.erase u) :=
      a5_sq_Zw_mono G hc (filter_subset _ _)
    have h2 : c u * Zw G c (delN G R u) ≤ lam * Zw G c (R.erase u) :=
      mul_le_mul (hcl u) h1 (Zw_pos hc _).le hlam
    linarith
  · rw [erase_eq_of_notMem hu]
    have h0 := (Zw_pos (G := G) hc R).le
    nlinarith [mul_nonneg hlam h0]

theorem a5_sq_Zw_sdiff_le {c : V → ℝ} (hc : ∀ v, 0 ≤ c v) {lam : ℝ} (hcl : ∀ v, c v ≤ lam)
    (R F : Finset V) : Zw G c R ≤ (1 + lam) ^ F.card * Zw G c (R \ F) := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert a F ha ih =>
    rw [card_insert_of_notMem ha, pow_succ]
    have e : R \ insert a F = (R \ F).erase a := by
      ext y; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
    rw [e]
    have h1 := a5_sq_Zw_erase_le G hc hcl (R \ F) a
    have hp : 0 ≤ (1 + lam) ^ F.card := by
      have : 0 ≤ lam := (hc a).trans (hcl a)
      positivity
    calc Zw G c R ≤ (1 + lam) ^ F.card * Zw G c (R \ F) := ih
      _ ≤ (1 + lam) ^ F.card * ((1 + lam) * Zw G c ((R \ F).erase a)) :=
          mul_le_mul_of_nonneg_left h1 hp
      _ = _ := by ring

/-- The vacancy lower bound: `Z_S ≤ ((1+λ)^{d+1} + λ) Z_{S−N[z]}`. -/
theorem a5_sq_vac_le {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) {c : V → ℝ} (hc : ∀ v, 0 ≤ c v)
    {lam : ℝ} (hcl : ∀ v, c v ≤ lam) {S : Finset V} {z : V} (hz : z ∈ S) :
    Zw G c S ≤ ((1 + lam) ^ (d + 1) + lam) * Zw G c (delN G S z) := by
  have hlam : 0 ≤ lam := (hc z).trans (hcl z)
  rw [Zw_delete (G := G) c hz]
  have e : delN G S z = (S.erase z) \ G.neighborFinset z := by
    ext y; simp [delN, mem_sdiff, mem_neighborFinset]
  have h1 := a5_sq_Zw_sdiff_le G hc hcl (S.erase z) (G.neighborFinset z)
  rw [← e] at h1
  have hcard : (1 + lam) ^ (G.neighborFinset z).card ≤ (1 + lam) ^ (d + 1) := by
    apply pow_le_pow_right₀ (by linarith)
    rw [card_neighborFinset_eq_degree]; exact hdeg z
  have hZ0 : 0 ≤ Zw G c (delN G S z) := (Zw_pos hc _).le
  have h2 : c z * Zw G c (delN G S z) ≤ lam * Zw G c (delN G S z) :=
    mul_le_mul_of_nonneg_right (hcl z) hZ0
  have h3 : (1 + lam) ^ (G.neighborFinset z).card * Zw G c (delN G S z) ≤
      (1 + lam) ^ (d + 1) * Zw G c (delN G S z) := mul_le_mul_of_nonneg_right hcard hZ0
  linarith

/-- The occupancy is comparable to the activity: `p(z) ≥ c_z / ((1+λ)^{d+1} + λ)`. -/
theorem a5_sq_occ_lower {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) {c : V → ℝ} (hc : ∀ v, 0 ≤ c v)
    {lam : ℝ} (hcl : ∀ v, c v ≤ lam) {S : Finset V} {z : V} (hz : z ∈ S) :
    c z / ((1 + lam) ^ (d + 1) + lam) ≤ hcOcc G c S z := by
  have hlam : 0 ≤ lam := (hc z).trans (hcl z)
  rw [hcOcc_eq (G := G) hc hz]
  have hK : 0 < (1 + lam) ^ (d + 1) + lam := by positivity
  have hZ := Zw_pos (G := G) hc S
  rw [div_le_div_iff₀ hK hZ]
  have := a5_sq_vac_le G hdeg hc hcl hz
  have := mul_le_mul_of_nonneg_left this (hc z)
  nlinarith

/-- Every hard-core occupancy at activities in `[0, Λ]` lies in `[0, 1 − 1/(1+Λ)]`. -/
theorem a5_sq_occ_le {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) {Λ : ℝ} (hbl : ∀ v, b v ≤ Λ) (T : Finset V)
    (z : V) : 0 ≤ hcOcc G b T z ∧ hcOcc G b T z ≤ 1 - 1 / (1 + Λ) := by
  have hΛ : 0 ≤ Λ := (hb z).trans (hbl z)
  by_cases hz : z ∈ T
  · have h1 := hcOcc_eq (G := G) hb hz
    have h2 := Zw_delete (G := G) b hz
    have h3 := (SCGen.vacf_bounds (G := G) hb hbl T z).1
    have hZ := Zw_pos (G := G) hb T
    have hN := (Zw_pos (G := G) hb (delN G T z)).le
    have h3' : 1 / (1 + Λ) ≤ Zw G b (T.erase z) / Zw G b T := h3
    rw [h1]
    refine ⟨div_nonneg (mul_nonneg (hb z) hN) hZ.le, ?_⟩
    have e : b z * Zw G b (delN G T z) / Zw G b T = 1 - Zw G b (T.erase z) / Zw G b T := by
      rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hZ.ne', h2]
      ring
    rw [e]
    linarith
  · rw [hcOcc_of_notMem b hz]
    refine ⟨le_rfl, ?_⟩
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith

end a5_sq_occ

/-! ## 2. Real comparison of `t/(1−t)` and the squared edge products -/

/-- On `[m, M]` (`0 < m`, `M < 1`): `P/(1−P) ≤ Q/(1−Q) · exp((1/m + 1/(1−M))|P − Q|)`. -/
theorem a5_sq_ratio {m M P Q : ℝ} (hm : 0 < m) (hM : M < 1) (hP1 : P ≤ M)
    (hQ : m ≤ Q) (hQ1 : Q ≤ M) :
    P / (1 - P) ≤ Q / (1 - Q) * Real.exp ((1 / m + 1 / (1 - M)) * |P - Q|) := by
  have hQpos : 0 < Q := lt_of_lt_of_le hm hQ
  have h1P : 0 < 1 - P := by linarith
  have h1Q : 0 < 1 - Q := by linarith
  have h1M : 0 < 1 - M := by linarith
  have e1 : P / Q ≤ Real.exp (|P - Q| / m) := by
    have e : P / Q = (P - Q) / Q + 1 := by field_simp; ring
    rw [e]
    have h2 : (P - Q) / Q ≤ |P - Q| / m :=
      calc (P - Q) / Q ≤ |P - Q| / Q := div_le_div_of_nonneg_right (le_abs_self _) hQpos.le
        _ ≤ |P - Q| / m := div_le_div_of_nonneg_left (abs_nonneg _) hm hQ
    linarith [Real.add_one_le_exp (|P - Q| / m)]
  have e2 : (1 - Q) / (1 - P) ≤ Real.exp (|P - Q| / (1 - M)) := by
    have e : (1 - Q) / (1 - P) = (P - Q) / (1 - P) + 1 := by field_simp; ring
    rw [e]
    have h2 : (P - Q) / (1 - P) ≤ |P - Q| / (1 - M) :=
      calc (P - Q) / (1 - P) ≤ |P - Q| / (1 - P) :=
            div_le_div_of_nonneg_right (le_abs_self _) h1P.le
        _ ≤ |P - Q| / (1 - M) := div_le_div_of_nonneg_left (abs_nonneg _) h1M (by linarith)
    linarith [Real.add_one_le_exp (|P - Q| / (1 - M))]
  have e3 : P / (1 - P) = Q / (1 - Q) * (P / Q) * ((1 - Q) / (1 - P)) := by
    field_simp
  have e4 : Real.exp ((1 / m + 1 / (1 - M)) * |P - Q|) =
      Real.exp (|P - Q| / m) * Real.exp (|P - Q| / (1 - M)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e3, e4, mul_assoc]
  have hQQ : 0 ≤ Q / (1 - Q) := div_nonneg hQpos.le h1Q.le
  refine mul_le_mul_of_nonneg_left ?_ hQQ
  exact mul_le_mul e1 e2 (div_nonneg (by linarith) h1P.le) (Real.exp_pos _).le

/-- `k(vw)² = f(p_v) f(p_w)`, `f(t) = t/(1−t)`, for occupancies in `[0, 1)`. -/
theorem a5_sq_kEdge_sq {V : Type*} {p : V → ℝ} {v w : V} (h0v : 0 ≤ p v) (h1v : p v < 1)
    (h0w : 0 ≤ p w) (h1w : p w < 1) :
    kEdge p v w ^ 2 = p v / (1 - p v) * (p w / (1 - p w)) := by
  unfold kEdge
  rw [Real.sq_sqrt (div_nonneg (mul_nonneg h0v h0w) (mul_nonneg (by linarith) (by linarith))),
    div_mul_div_comm]

/-- The vertex comparison (step 3) hypothesis, at every vertex. -/
def A5SqVert {V : Type*} (p q : V → ℝ) (K : ℝ) : Prop :=
  ∀ z, 0 ≤ p z ∧ p z < 1 ∧ 0 ≤ q z ∧ q z < 1 ∧
    p z / (1 - p z) ≤ q z / (1 - q z) * Real.exp (K * |p z - q z|)

theorem a5_sq_edge {V : Type*} {p q : V → ℝ} {K : ℝ} (hvert : A5SqVert p q K) (v w : V) :
    kEdge p v w ^ 2 ≤ kEdge q v w ^ 2 * Real.exp (K * (|p v - q v| + |p w - q w|)) := by
  obtain ⟨hp0v, hp1v, hq0v, hq1v, hrv⟩ := hvert v
  obtain ⟨hp0w, hp1w, hq0w, hq1w, hrw⟩ := hvert w
  rw [a5_sq_kEdge_sq hp0v hp1v hp0w hp1w, a5_sq_kEdge_sq hq0v hq1v hq0w hq1w, mul_add,
    Real.exp_add]
  have h2 : 0 ≤ p w / (1 - p w) := div_nonneg hp0w (by linarith)
  have h3 : 0 ≤ q v / (1 - q v) := div_nonneg hq0v (by linarith)
  calc p v / (1 - p v) * (p w / (1 - p w)) ≤
        (q v / (1 - q v) * Real.exp (K * |p v - q v|)) *
          (q w / (1 - q w) * Real.exp (K * |p w - q w|)) :=
        mul_le_mul hrv hrw h2 (mul_nonneg h3 (Real.exp_pos _).le)
    _ = _ := by ring

/-- Step 3 along a path `y 0, …, y s`: `(∏ k_p)² ≤ (∏ k_q)² exp(2K Σ_{k≤s} |Δp(y_k)|)`. -/
theorem a5_sq_prod_le {V : Type*} {p q : V → ℝ} {K : ℝ} (hK : 0 ≤ K) (hvert : A5SqVert p q K)
    (y : ℕ → V) (s : ℕ) :
    (∏ k ∈ range s, kEdge p (y k) (y (k + 1))) ^ 2 ≤
      (∏ k ∈ range s, kEdge q (y k) (y (k + 1))) ^ 2 *
        Real.exp (2 * K * ∑ k ∈ range (s + 1), |p (y k) - q (y k)|) := by
  rw [← prod_pow, ← prod_pow]
  have hsum : ∑ k ∈ range s, K * (|p (y k) - q (y k)| + |p (y (k + 1)) - q (y (k + 1))|) ≤
      2 * K * ∑ k ∈ range (s + 1), |p (y k) - q (y k)| := by
    rw [← mul_sum, sum_add_distrib]
    have h1 : ∑ k ∈ range s, |p (y k) - q (y k)| ≤ ∑ k ∈ range (s + 1), |p (y k) - q (y k)| := by
      rw [sum_range_succ]; linarith [abs_nonneg (p (y s) - q (y s))]
    have h2 : ∑ k ∈ range s, |p (y (k + 1)) - q (y (k + 1))| ≤
        ∑ k ∈ range (s + 1), |p (y k) - q (y k)| := by
      rw [sum_range_succ']; linarith [abs_nonneg (p (y 0) - q (y 0))]
    nlinarith
  calc ∏ k ∈ range s, kEdge p (y k) (y (k + 1)) ^ 2 ≤
        ∏ k ∈ range s, (kEdge q (y k) (y (k + 1)) ^ 2 *
          Real.exp (K * (|p (y k) - q (y k)| + |p (y (k + 1)) - q (y (k + 1))|))) :=
        prod_le_prod₀ (fun k _ => sq_nonneg _) (fun k _ => a5_sq_edge hvert (y k) (y (k + 1)))
    _ = (∏ k ∈ range s, kEdge q (y k) (y (k + 1)) ^ 2) *
          Real.exp (∑ k ∈ range s,
            K * (|p (y k) - q (y k)| + |p (y (k + 1)) - q (y (k + 1))|)) := by
        rw [prod_mul_distrib, Real.exp_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hsum)
          (prod_nonneg fun k _ => sq_nonneg _)

/-- Step 3 summed over the descendants: `descSq p ≤ e^E descSq q` when every descendant arm has
`2K Σ|Δp| ≤ E`. -/
theorem a5_sq_core {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (X : Finset V)
    (par : V → Option V) {p q : V → ℝ} {K : ℝ} (hK : 0 ≤ K) (hvert : A5SqVert p q K) (v : V)
    (s : ℕ) (E : ℝ)
    (hsum : ∀ x, depth H X x = depth H X v + s → armAt H X par x s = v →
      2 * K * ∑ k ∈ range (s + 1), |p (armAt H X par x k) - q (armAt H X par x k)| ≤ E) :
    descSq H X par p v s ≤ Real.exp E * descSq H X par q v s := by
  unfold descSq
  rw [mul_sum]
  refine sum_le_sum fun x hx => ?_
  have hx' := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).1 hx).2
  calc (∏ k ∈ range s, kEdge p (armAt H X par x k) (armAt H X par x (k + 1))) ^ 2 ≤
        (∏ k ∈ range s, kEdge q (armAt H X par x k) (armAt H X par x (k + 1))) ^ 2 *
          Real.exp (2 * K * ∑ k ∈ range (s + 1),
            |p (armAt H X par x k) - q (armAt H X par x k)|) :=
        a5_sq_prod_le hK hvert (armAt H X par x) s
    _ ≤ (∏ k ∈ range s, kEdge q (armAt H X par x k) (armAt H X par x (k + 1))) ^ 2 *
          Real.exp E :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hsum x hx'.1 hx'.2)) (sq_nonneg _)
    _ = _ := mul_comm _ _

/-! ## 3. Forest geometry -/

section a5_sq_graph

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem a5_sq_depth_of_not_rooted {H : SimpleGraph V} {X : Finset V} {x : V}
    (hx : ¬ Rooted H X x) : depth H X x = 0 := by
  unfold depth
  have : {r : ℕ | ∃ i ∈ X, ∃ p : H.Walk x i, p.length = r} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨i, hi, p, _⟩ => hx ⟨i, hi, p.reachable⟩
  rw [this, Nat.sInf_empty]

theorem a5_sq_rooted_step {H : SimpleGraph V} {X : Finset V} {par : V → Option V}
    (hbfs : IsBFSForest H X par) {y : V} (hy : Rooted H X y) : Rooted H X ((par y).getD y) := by
  cases hp : par y with
  | none => simpa using hy
  | some z =>
    simp only [Option.getD_some]
    have hyX : y ∉ X := fun h => by
      have := (hbfs y).2 (Or.inl h)
      rw [hp] at this
      simp at this
    obtain ⟨z', hz', hadj, -⟩ := (hbfs y).1 ⟨hy, hyX⟩
    rw [hp] at hz'
    obtain rfl := Option.some.inj hz'
    obtain ⟨i, hi, hr⟩ := hy
    exact ⟨i, hi, hadj.symm.reachable.trans hr⟩

theorem a5_sq_rooted_armAt {H : SimpleGraph V} {X : Finset V} {par : V → Option V}
    (hbfs : IsBFSForest H X par) {x : V} (hx : Rooted H X x) (k : ℕ) :
    Rooted H X (armAt H X par x k) := by
  unfold armAt
  generalize min k (depth H X x) = n
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact a5_sq_rooted_step hbfs ih

/-- `forestG H par` is a subgraph of `H`. -/
theorem a5_sq_forestG_le (H : SimpleGraph V) (par : V → Option V) : forestG H par ≤ H :=
  fun _ _ h => h.1

theorem a5_sq_armAt_zero (H : SimpleGraph V) (X : Finset V) (par : V → Option V) (x : V) :
    armAt H X par x 0 = x := by
  simp [armAt]

/-- A surviving chord has both endpoints in `J`, hence outside `D = crowdSet L`: it is not crowded,
so `W_* ⊆ ncEnds L`. -/
theorem a5_sq_wStar_sub (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V)
    (par : V → Option V) (L : ℕ) (act : V → ℝ) (ω : Finset V) :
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

theorem a5_sq_act_ne (H : SimpleGraph V) [DecidableRel H.Adj] {act : V → ℝ} {D ω : Finset V}
    {z : V} (hz : z ∈ jSet H act D ω) : act z ≠ 0 := by
  simp only [jSet, mem_filter, mem_univ, true_and] at hz
  exact hz.2.1

end a5_sq_graph

/-! ## 4. The activity lower bound `λ_min` -/

/-- `λ_min = min(λ_c, rootAct(1 − min(a, 1)))`: every nonzero exterior activity at admissible labels
is at least `λ_min`. -/
def a5_sq_lmin (d : ℕ) (a : ℝ) : ℝ := min (lamc d) (rootAct d (1 - min a 1))

theorem a5_sq_rootAct_pos {d : ℕ} (hd : 2 ≤ d) {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) :
    0 < rootAct d u := by
  have hl := lamc_pos hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  unfold rootAct
  apply div_pos (mul_pos hl (by linarith))
  have : 0 ≤ u / ((d : ℝ) - 1) := div_nonneg h0 hd1.le
  linarith

theorem a5_sq_rootAct_anti {d : ℕ} (hd : 2 ≤ d) {u u' : ℝ} (h0 : 0 ≤ u) (huu : u ≤ u')
    (h1 : u' ≤ 1) : rootAct d u' ≤ rootAct d u := by
  have hl := lamc_pos hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  unfold rootAct
  have hden : 0 < 1 + u / ((d : ℝ) - 1) := by
    have : 0 ≤ u / ((d : ℝ) - 1) := div_nonneg h0 hd1.le
    linarith
  have hden' : 1 + u / ((d : ℝ) - 1) ≤ 1 + u' / ((d : ℝ) - 1) := by
    have := div_le_div_of_nonneg_right huu hd1.le
    linarith
  exact div_le_div₀ (mul_nonneg hl.le (by linarith))
    (mul_le_mul_of_nonneg_left (by linarith) hl.le) hden hden'

theorem a5_sq_lmin_pos {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a) : 0 < a5_sq_lmin d a := by
  unfold a5_sq_lmin
  apply lt_min (lamc_pos hd)
  apply a5_sq_rootAct_pos hd
  · have := min_le_right a 1; linarith
  · have := lt_min ha one_pos; linarith

theorem a5_sq_act_lower {V : Type*} [DecidableEq V] {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a)
    {X Y' Y : Finset V} {u : V → ℝ} (hu : LabelsAdm a X Y' Y u) {z : V}
    (hz : extAct d X u z ≠ 0) : a5_sq_lmin d a ≤ extAct d X u z := by
  unfold extAct at hz ⊢
  split_ifs at hz ⊢ with hzX
  · have hcase : (0 ≤ u z ∧ u z ≤ 1 - a) ∨ u z = 1 := by
      obtain ⟨h1, h2, h3⟩ := hu
      by_cases hzY : z ∈ Y
      · by_cases hzY' : z ∈ Y'
        · exact Or.inl (h1 z hzY')
        · exact Or.inr (h2 z (mem_sdiff.2 ⟨hzY, hzY'⟩))
      · exact h3 z (mem_sdiff.2 ⟨hzX, hzY⟩)
    rcases hcase with ⟨h0, h1⟩ | h1
    · have ha1 : a ≤ 1 := by linarith
      have hmin : min a 1 = a := min_eq_left ha1
      unfold a5_sq_lmin
      rw [hmin]
      exact (min_le_right _ _).trans (a5_sq_rootAct_anti hd h0 h1 (by linarith))
    · exfalso
      apply hz
      rw [h1]
      unfold rootAct
      simp
  · exact min_le_left _ _

/-! ## 5. The node -/

/-- **[A5] `a5_sq`** (arms.md:92–102; repair R-A5), from [A5-FOREST], [A5-AGREE] and [GEO-SPACE]. -/
theorem a5_sq_proof {d : ℕ} (hd : 2 ≤ d)
    (H_a5_forest : A5ForestStmt d) (H_a5_agree : A5AgreeStmt d) (H_geo_space : GeoSpaceStmt) :
    A5Stmt d := by
  intro a ha
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hdpos : (0 : ℝ) < d := by linarith
  have hμ : 0 < Real.log d := Real.log_pos hd1
  refine ⟨Real.log d / 2, by positivity, ?_⟩
  have hlmin := a5_sq_lmin_pos hd ha
  obtain ⟨Cf, hCf0, hCf⟩ := H_a5_forest (a5_sq_lmin d a) hlmin
  obtain ⟨Cag, hCag0, hCag⟩ := H_a5_agree
  have hΛ := lamc_pos hd
  -- the occupancy window `[m, M]` and the Lipschitz constant `K`
  obtain ⟨m, hm_def⟩ : ∃ m : ℝ, m = a5_sq_lmin d a / ((1 + lamc d) ^ (d + 1) + lamc d) := ⟨_, rfl⟩
  have hm : 0 < m := by rw [hm_def]; positivity
  obtain ⟨M, hM_def⟩ : ∃ M : ℝ, M = 1 - 1 / (1 + lamc d) := ⟨_, rfl⟩
  have hM1 : M < 1 := by
    have : 0 < 1 / (1 + lamc d) := by positivity
    rw [hM_def]; linarith
  obtain ⟨K, hK_def⟩ : ∃ K : ℝ, K = 1 / m + 1 / (1 - M) := ⟨_, rfl⟩
  have hK : 0 ≤ K := by
    have : 0 < 1 - M := by linarith
    rw [hK_def]; positivity
  -- the radius `R₀`
  obtain ⟨T, hT_def⟩ : ∃ T : ℝ, T = 8 * K * Cag / Real.log d := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hT_def]; positivity
  obtain ⟨R₀, hR₀_def⟩ : ∃ R₀ : ℕ, R₀ = ⌈T ^ 2⌉₊ + 1 := ⟨_, rfl⟩
  have hR₀1 : 1 ≤ R₀ := by rw [hR₀_def]; exact Nat.le_add_left 1 _
  have hR₀pos : (0 : ℝ) < R₀ := by exact_mod_cast hR₀1
  have hsqpos : 0 < Real.sqrt R₀ := Real.sqrt_pos.2 hR₀pos
  have hF1 : 2 * K * (Cag / Real.sqrt R₀) ≤ Real.log d / 4 := by
    have hTR : T ≤ Real.sqrt R₀ := by
      rw [Real.le_sqrt hT0 hR₀pos.le]
      have h1 : T ^ 2 ≤ (⌈T ^ 2⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (R₀ : ℝ) = (⌈T ^ 2⌉₊ : ℝ) + 1 := by rw [hR₀_def]; push_cast; ring
      linarith
    have h8 : 8 * K * Cag ≤ Real.sqrt R₀ * Real.log d := by
      rw [hT_def, div_le_iff₀ hμ] at hTR
      exact hTR
    rw [show 2 * K * (Cag / Real.sqrt R₀) = 2 * K * Cag / Real.sqrt R₀ by ring,
      div_le_iff₀ hsqpos]
    nlinarith
  obtain ⟨A, hA_def⟩ : ∃ A : ℝ, A = 4 * (R₀ : ℝ) + 2 := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA_def]; positivity
  refine ⟨2 * R₀ + 1 + ⌈8 * K * A / Real.log d⌉₊, fun L hL => ?_⟩
  have hRL : 2 * R₀ < L := by omega
  have hLreal : 2 * (R₀ : ℝ) + 1 + 8 * K * A / Real.log d ≤ L := by
    have h1 : 8 * K * A / Real.log d ≤ (⌈8 * K * A / Real.log d⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((2 * R₀ + 1 + ⌈8 * K * A / Real.log d⌉₊ : ℕ) : ℝ) ≤ L := by exact_mod_cast hL
    push_cast at h2
    linarith
  have hLd : 0 < (L : ℝ) - 2 * R₀ := by
    have : 0 ≤ 8 * K * A / Real.log d := by positivity
    linarith
  have hF2 : 2 * K * A / ((L : ℝ) - 2 * R₀) ≤ Real.log d / 4 := by
    rw [div_le_iff₀ hLd]
    have h1 : 8 * K * A / Real.log d ≤ (L : ℝ) - 2 * R₀ - 1 := by linarith
    rw [div_le_iff₀ hμ] at h1
    nlinarith
  obtain ⟨C₁, hC₁_def⟩ : ∃ C₁ : ℝ, C₁ = 2 * K * A + 2 * K * (Cag / Real.sqrt R₀) := ⟨_, rfl⟩
  refine ⟨Cf * Real.exp C₁, by positivity, ?_⟩
  intro V _ _ H _ X par hdeg hbfs Y' Y hY' hY u hu ω hω v hv hvY' s
  -- facts about `J` before generalizing
  have hact : ∀ z, 0 ≤ extAct d X u z ∧ extAct d X u z ≤ lamc d := extAct_mem hd ha hu
  have hJact : ∀ z ∈ jSet H (extAct d X u) (crowdSet H X par L) ω,
      a5_sq_lmin d a ≤ extAct d X u z :=
    fun z hz => a5_sq_act_lower hd ha hu (a5_sq_act_ne H hz)
  have hZ := a5_sq_wStar_sub H X par L (extAct d X u) ω
  generalize jSet H (extAct d X u) (crowdSet H X par L) ω = J at hJact hZ ⊢
  generalize extAct d X u = act at hact hJact ⊢
  have hb0 : ∀ z, 0 ≤ act z := fun z => (hact z).1
  have hb1 : ∀ z, act z ≤ lamc d := fun z => (hact z).2
  have hdegF : ∀ z, (forestG H par).degree z ≤ d + 1 := fun z =>
    (degree_le_of_le (a5_sq_forestG_le H par)).trans (hdeg z)
  -- [A5-FOREST]
  have hq_forest := hCf V H X par hdeg hbfs act hact J v hv (fun x hx _ => hJact x hx) s
  -- the vertex comparison
  have hvert : A5SqVert (hcOcc H act J) (hcOcc (forestG H par) act J) K := by
    intro z
    obtain ⟨hp0, hpM⟩ := a5_sq_occ_le H hb0 hb1 J z
    obtain ⟨hq0, hqM⟩ := a5_sq_occ_le (forestG H par) hb0 hb1 J z
    rw [← hM_def] at hpM hqM
    refine ⟨hp0, by linarith, hq0, by linarith, ?_⟩
    by_cases hz : z ∈ J
    · have hl := hJact z hz
      have hpl := a5_sq_occ_lower H hdeg hb0 hb1 hz
      have hql := a5_sq_occ_lower (forestG H par) hdegF hb0 hb1 hz
      have hmz : m ≤ act z / ((1 + lamc d) ^ (d + 1) + lamc d) := by
        rw [hm_def]; exact div_le_div_of_nonneg_right hl (by positivity)
      rw [hK_def]
      exact a5_sq_ratio hm hM1 hpM (hmz.trans hql) hqM
    · rw [hcOcc_of_notMem act hz, sub_zero, zero_div]
      exact mul_nonneg (div_nonneg hq0 (by linarith)) (Real.exp_pos _).le
  -- the arm sums
  have habs1 : ∀ z, |hcOcc H act J z - hcOcc (forestG H par) act J z| ≤ 1 := by
    intro z
    obtain ⟨hp0, hp1, hq0, hq1, -⟩ := hvert z
    rw [abs_sub_le_iff]
    constructor <;> linarith
  have hsum : ∀ x, depth H X x = depth H X v + s → armAt H X par x s = v →
      2 * K * ∑ k ∈ range (s + 1),
        |hcOcc H act J (armAt H X par x k) - hcOcc (forestG H par) act J (armAt H X par x k)| ≤
        C₁ + Real.log d / 2 * s := by
    intro x hxd hxs
    have hxR : Rooted H X x := by
      by_cases hs : s = 0
      · subst hs
        rw [a5_sq_armAt_zero] at hxs
        rw [hxs]; exact hv
      · by_contra hn
        have := a5_sq_depth_of_not_rooted hn
        omega
    have hgeo := H_geo_space.1 R₀ L hRL V H X par hbfs (wStar H X par J) hZ x 0 s (Nat.zero_le s)
      (by omega)
    rw [Nat.sub_zero] at hgeo
    have hrange : range (s + 1) = Icc 0 s := by
      ext k; simp
    rw [hrange, ← sum_filter_add_sum_filter_not (Icc 0 s)
      (fun k => setEDist H (armAt H X par x k) (wStar H X par J) ≤ (R₀ : ℕ∞))]
    have h1 : ∑ k ∈ (Icc 0 s).filter
        (fun k => setEDist H (armAt H X par x k) (wStar H X par J) ≤ (R₀ : ℕ∞)),
        |hcOcc H act J (armAt H X par x k) - hcOcc (forestG H par) act J (armAt H X par x k)| ≤
        (((Icc 0 s).filter
          (fun k => setEDist H (armAt H X par x k) (wStar H X par J) ≤ (R₀ : ℕ∞))).card : ℝ) := by
      calc _ ≤ ∑ k ∈ (Icc 0 s).filter
            (fun k => setEDist H (armAt H X par x k) (wStar H X par J) ≤ (R₀ : ℕ∞)), (1 : ℝ) :=
            sum_le_sum fun k _ => habs1 _
        _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one]
    have h2 : ∑ k ∈ (Icc 0 s).filter
        (fun k => ¬ setEDist H (armAt H X par x k) (wStar H X par J) ≤ (R₀ : ℕ∞)),
        |hcOcc H act J (armAt H X par x k) - hcOcc (forestG H par) act J (armAt H X par x k)| ≤
        ((s : ℝ) + 1) * (Cag / Real.sqrt R₀) := by
      calc _ ≤ ∑ k ∈ (Icc 0 s).filter
            (fun k => ¬ setEDist H (armAt H X par x k) (wStar H X par J) ≤ (R₀ : ℕ∞)),
            Cag / Real.sqrt R₀ := by
            refine sum_le_sum fun k hk => ?_
            rw [mem_filter] at hk
            have hfar : ∀ z ∈ wStar H X par J, (R₀ : ℕ∞) ≤ H.edist (armAt H X par x k) z := by
              intro z hz
              have hlt := not_le.1 hk.2
              have hle : setEDist H (armAt H X par x k) (wStar H X par J) ≤
                  H.edist (armAt H X par x k) z := Finset.inf_le hz
              exact (lt_of_lt_of_le hlt hle).le
            exact hCag V H X par hdeg hbfs act hact J (armAt H X par x k)
              (a5_sq_rooted_armAt hbfs hxR k) R₀ hR₀1 hfar
        _ ≤ ∑ k ∈ Icc 0 s, Cag / Real.sqrt R₀ :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
        _ = _ := by
            rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.sub_zero]
            push_cast; ring
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have hgeo' : (((Icc 0 s).filter
        (fun k => setEDist H (armAt H X par x k) (wStar H X par J) ≤ (R₀ : ℕ∞))).card : ℝ) ≤
        A + A / ((L : ℝ) - 2 * R₀) * s := by
      rw [hA_def]
      calc _ ≤ (4 * (R₀ : ℝ) + 2) * (1 + (s : ℝ) / ((L : ℝ) - 2 * R₀)) := hgeo
        _ = _ := by ring
    have hp1 : 2 * K * A / ((L : ℝ) - 2 * R₀) * s ≤ Real.log d / 4 * s :=
      mul_le_mul_of_nonneg_right hF2 hs0
    have hp2 : 2 * K * (Cag / Real.sqrt R₀) * s ≤ Real.log d / 4 * s :=
      mul_le_mul_of_nonneg_right hF1 hs0
    have hsplit := add_le_add h1 h2
    have hK2 : 0 ≤ 2 * K := by positivity
    have hmain := mul_le_mul_of_nonneg_left (hsplit.trans (add_le_add hgeo' le_rfl)) hK2
    rw [hC₁_def]
    have e : 2 * K * (A + A / ((L : ℝ) - 2 * R₀) * s + ((s : ℝ) + 1) * (Cag / Real.sqrt R₀)) =
        2 * K * A + 2 * K * (Cag / Real.sqrt R₀) + 2 * K * A / ((L : ℝ) - 2 * R₀) * s +
          2 * K * (Cag / Real.sqrt R₀) * s := by ring
    rw [e] at hmain
    linarith
  -- assemble
  have hcore := a5_sq_core H X par hK hvert v s (C₁ + Real.log d / 2 * s) hsum
  have hdinv : ((d : ℝ)⁻¹) ^ s = Real.exp (-(Real.log d) * s) := by
    have : (d : ℝ)⁻¹ = Real.exp (-Real.log d) := by rw [Real.exp_neg, Real.exp_log hdpos]
    rw [this, ← Real.exp_nat_mul]; ring_nf
  have hkey : Real.exp (C₁ + Real.log d / 2 * s) * Real.exp (-(Real.log d) * s) =
      Real.exp C₁ * Real.exp (-(Real.log d / 2) * s) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  calc descSq H X par (hcOcc H act J) v s ≤
        Real.exp (C₁ + Real.log d / 2 * s) * descSq H X par (hcOcc (forestG H par) act J) v s :=
        hcore
    _ ≤ Real.exp (C₁ + Real.log d / 2 * s) * (Cf * ((d : ℝ)⁻¹) ^ s) :=
        mul_le_mul_of_nonneg_left hq_forest (Real.exp_pos _).le
    _ = Cf * (Real.exp (C₁ + Real.log d / 2 * s) * Real.exp (-(Real.log d) * s)) := by
        rw [hdinv]; ring
    _ = Cf * Real.exp C₁ * Real.exp (-(Real.log d / 2) * s) := by rw [hkey]; ring

/-- **[A5] `a5_sq`**, the plan signature (`PlanSigs.lean`): the frozen `A5Stmt d` from the
`may_assume` sub-nodes [A5-FOREST], [A5-AGREE], [GEO-SPACE]. -/
theorem a5_sq {d : ℕ} (hd : 2 ≤ d)
    (H_a5_forest : A5ForestStmt d) (H_a5_agree : A5AgreeStmt d) (H_geo_space : GeoSpaceStmt) :
    A5Stmt d :=
  a5_sq_proof hd H_a5_forest H_a5_agree H_geo_space

end N
end SCArms
end CritFPTAS
