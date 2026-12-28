import CritFPTAS.SCArmsDefsPlan
import CritFPTAS.SCArmsAssembly

/-!
# SC-ARMS sub-node [A7-FAIL] `a7_fail`: proof (`N.a7_fail`, the frozen type `A7FailStmt d`)

Source (arms.md:132–157): "It remains to sum over usable arms failing (A7). Split at the first
violation `v`, with `a=r(v)`, `s=r−a`. The squared product to just before `v`, including the edge
entering it at bounded cost, is at most `C d^{−2a}exp(Cε₀Σ_{u⪯v}t(u))` by (A6). … The squared products
from `v` to possible `x`'s sum to `Ce^{−cs}` by (A5), including also the nominal products by counting
descendants. The part of `exp(Aα_x)` after `v` costs `C_ρe^{ρs}` as in (A1). … If at every such `u` the
distance `l` to the nearest chord `f≠e` is at least `(a−r(u))/6`, this multiplier is uniformly bounded
by a geometric sum, as in (A1). Otherwise take the first violating `u` from the root, put `k=a−r(u)`,
and bound the multiplier by `C_ρe^{2ρk}`. … For fixed `s,k,l` in this second case the total of `d^{−2a}`
over possible `v` is at most `C d^{−k+3l} W_{s+k+l+2}`. … In the first case only the bounded prefix
multiplier remains. If (A7) fails at `v`, its indicator is bounded by `C_{ε₀}[(1+s)^{UJ}(1+a)^{UJ}B_0(v)^J
+ (1+s)^{4U}min{(1+a)^{4U},d^{4b dist_H(v,D)}}B_1(v)^4]`. Sum against `d^{−2a}e^{−(c−ρ)s}` and apply (A3)
and (A4)."

Frozen statement: `A7FailStmt` (`SCArmsDefsPlan.lean:476`, sha256
`805de1f548c528563601b50dfcefbfb7fa00340f3f1ee38b9d4ba15f554049f8`); template theorem `a7_fail`
(`SCArmsSubNodes.lean:113`, sha256 `7465764b6183af37d13515022f0125483609196f3df26e1276347995f8f2c1e8`).
Signature: verbatim `PlanSigs.lean` (sha256
`ad2b6cc69ef59eedd5d4775861bdd8fc5c43ec962d67af2f3ae3bc117347d0af`), with the `may_assume` binders
`H_a5_sq : A5Stmt d` (`SCArmsDefsNodes.lean`, sha256 `273df4f6…`), `H_pin_J : PinJStmt` (same module),
`H_a7_pref : A7PrefStmt d`, `H_geo_space : GeoSpaceStmt`, `H_geo_cnt : GeoCntStmt d`,
`H_geo_desc : GeoDescStmt d` (`SCArmsDefsPlan.lean`). No other hypothesis is used.

## Proof (one graph; `δ_ = d^{-1}`, `D = crowdSet L`, `J = jSet`, `p = pJ`, `t(u) = e^{−(b log d) dist(u,D)}`)

1. **First violation** (`a7_fail_sOf`, `a7_fail_sOf_spec`): `s` = the largest failing offset from the target
   `x` (closest to the root), `v = armAt x s`, `a = r(v) = r − s`; every arm vertex strictly above `v`
   passes (A7).
2. **The summand** (`a7_fail_s9Term_le`): `s9Term ≤ g_x² e^{Aα_x} + C₀ d^{−2r}`, `C₀ = (d+1)² + 2`.
3. **Prefix** by `H_a7_pref` (`g_v² ≤ C_p d^{−2a} exp(C_pε₀Σ_{u⪯v}t)`), `g_x = (∏_{[v,x]}k)·g_v`
   (`a7_fail_gArm_split`), `α_x ≤ α_{[v,x]} + α_{above v}` (`a7_fail_alpha_split`); the suffix part of `α` is
   `≤ C_ρ + ρs` by `H_geo_space` (ii) at `Z = W_*∖{x,y} ⊆ ncEnds` (`a7_fail_wStar_sub_nc`).
4. **Prefix multiplier** (`a7_fail_prefix`), `Z_e` = endpoints of the chords `≠ e` (`a7_fail_Zset`); both
   `W_*∖{x,y}` and `D` lie in `Z_e` (a usable chord is not crowded, `a7_fail_D_sub_Z`), so every prefix
   weight is `≤ (A+C_pε₀) e^{−c' dist(·,Z_e)}`, `c' = min(δ, b log d)` (`a7_fail_psi_le`). First case (no `u`
   with `dist < (a−r(u))/6`): the exponent is `≤ K₁ = (A+C_pε₀)/(1−e^{−c'/6})`, and the failure
   indicator gives `1 ≤ C_{ε₀}F(v,s)` (`a7_fail_fail_F`, `C_{ε₀} = (2/ε₀)^6+(2/ε₀)^4`, `B_1 = bPost` written
   with `condOcc` by `H_pin_J`). Second case (the violating `u` closest to the root, offset `k`, `l < k/6`):
   the exponent is `≤ K₁ + C_ρ + ρ + 2ρk` (`H_geo_space` on `[0,k]`, `C_pε₀ ≤ ρ`), and the chord `f ∋ z`
   at distance `l` from `u` is crowded at scale `s+k+l` (`e` is within `s+k+l`), i.e. `v ∈ G(k,l,s)`.
5. **Pointwise bound** (`a7_fail_pt`): `s9Term ≤ d^{−2a}[e^{K₁}C_{ε₀}F(v,s) + e^{K₁+C_ρ+ρ}G(v,s)]·Q(x,s)`,
   `Q = C_pe^{C_ρ}e^{ρs}(∏_{[v,x]}k)² + C₀d^{−2s}`, where `F, G` depend only on `(v,s)`.
6. **Summation** (`a7_fail_core`): fibres of `xy ↦ (v,s)` (`Finset.sum_fiberwise_of_maps_to`), at most `d+1`
   incidences per `x` (`a7_fail_incid_le`), all descendants at offset `s` (`a7_fail_sumQ`: `H_a5_sq` at
   `ω = I ∩ D`, `jSet_inter`, and `H_geo_desc`) give `≤ K₂e^{−c₂s}`, `c₂ = min(c/2, log d)`; first case
   (`a7_fail_sumF`, `a7_fail_sumB1`): `≤ S₂₄ s3Sum + S₁₆(8 + 8(2^{16}+d^{4b})(d+1)) s4Sum` (`B_1^4 ≤ 8(Δ^4+Δ(v⁻)^4)`,
   `w_v ≤ (2^{16}+d^{4b})w_{v⁻}`, `≤ d+1` children); second case (`a7_fail_sumG`): `H_geo_cnt` with `F` = the
   chords crowded at `s+k+l`, `W_h ≤ hM`, and `e^{2ρk}d^{3l−k} ≤ e^{−(log d/4)k}` for `6l<k`,
   `ρ ≤ (log d)/8`: `≤ 2C_g S₁(c₂)S₂(log d/4) M`. Here `S_m(c) = Σ_n (1+n)^m e^{−cn}` (`a7_fail_ser`).

**Constants** (constants first): `c` from `H_a5_sq` at `a`; `ε₁^p, C_p` from `H_a7_pref` at `(a,b)`;
`ρ = min(c/2, (log d)/8)`; `ε₁ = min(ε₁^p, ρ/(C_p+1))`. For `ε₀ ∈ (0, ε₁]`: `C_ρ, L₀^g` from
`H_geo_space` (ii) at `(A, δ, ρ)`, `L₀ = max(L₀^{A5}, L₀^g)`. For `L ≥ L₀`: `C₅` from `H_a5_sq`, `C_g` from
`H_geo_cnt`, and `C = K_F + K_G` (`a7_fail_KF`, `a7_fail_KG`), all fixed definitions of the earlier constants.

Reused: `SCArmsAssembly` (`jSet_inter`, `extAct_mem`, `expDistWt_nonneg`, `w4_nonneg`); copied with the
prefix `a7_fail_` (node files are not imported, plan §11.2): the BFS/arm lemmas of `SCArmsN_geo_space.lean`
(`geo_space_depth_spec`, `_depth_le_walk`, `_depth_mem`, `_rooted_of_adj`, `_arm_spec`, `_arm_adj`,
`_edist_arm_le`), `a4l_sum_geom_le`, `a7_unus_chordPair`, `a7_unus_setEDist_le`, `a7_unus_armAt_depth`,
`o4_first_hcOcc_mem` (`SCObsN_o4_first.lean`). Mathlib: `Finset.sum_fiberwise_of_maps_to`,
`Finset.sum_image_le_of_nonneg`, `Finset.prod_range_add`, `Finset.sum_range_add`,
`Finset.exists_max_image`, `Finset.exists_mem_eq_sup`, `Finset.exists_mem_eq_inf`,
`Finset.card_le_card_of_injOn`, `Real.summable_pow_mul_exp_neg_nat_mul`, `summable_nat_add_iff`,
`Summable.sum_le_tsum`, `tsum_geometric_of_lt_one`, `SimpleGraph.exists_walk_of_edist_ne_top`,
`SimpleGraph.edist_triangle`, `SimpleGraph.edist_eq_one_iff_adj`, `Real.rpow_def_of_pos`,
`Real.rpow_add`, `Real.rpow_le_rpow_of_exponent_le`.

Sorry-free; axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

noncomputable section

namespace CritFPTAS
namespace SCArms
namespace N

open Finset SimpleGraph SCForest SCObs SCClock

/-! ## 1. Elementary real inequalities -/

section a7_fail_real

/-- Finite geometric sums over an arbitrary finite set of exponents. -/
lemma a7_fail_geom_le (T : Finset ℕ) {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) :
    ∑ k ∈ T, y ^ k ≤ (1 - y)⁻¹ := by
  rw [← tsum_geometric_of_lt_one h0 h1]
  exact (summable_geometric_of_lt_one h0 h1).sum_le_tsum T (fun k _ => pow_nonneg h0 k)

/-- The series `Σ_n (1+n)^m e^{−cn}`. -/
def a7_fail_ser (m : ℕ) (c : ℝ) : ℝ := ∑' n : ℕ, (1 + (n : ℝ)) ^ m * Real.exp (-c * n)

lemma a7_fail_ser_summable (m : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ => (1 + (n : ℝ)) ^ m * Real.exp (-c * n)) := by
  have h1 := Real.summable_pow_mul_exp_neg_nat_mul m hc
  have h2 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ m * Real.exp (-c * ((n + 1 : ℕ) : ℝ))) :=
    (summable_nat_add_iff 1).mpr h1
  have h3 := h2.mul_left (Real.exp c)
  refine h3.congr fun n => ?_
  push_cast
  rw [show -c * ((n : ℝ) + 1) = -c * n + -c by ring, Real.exp_add]
  rw [show (1 : ℝ) + n = n + 1 by ring]
  have : Real.exp c * Real.exp (-c) = 1 := by rw [← Real.exp_add]; simp
  calc Real.exp c * (((n : ℝ) + 1) ^ m * (Real.exp (-c * n) * Real.exp (-c)))
      = ((n : ℝ) + 1) ^ m * Real.exp (-c * n) * (Real.exp c * Real.exp (-c)) := by ring
    _ = _ := by rw [this, mul_one]

lemma a7_fail_ser_le (m : ℕ) {c : ℝ} (hc : 0 < c) (T : Finset ℕ) :
    ∑ n ∈ T, (1 + (n : ℝ)) ^ m * Real.exp (-c * n) ≤ a7_fail_ser m c :=
  (a7_fail_ser_summable m hc).sum_le_tsum T (fun n _ => by positivity)

lemma a7_fail_ser_nonneg (m : ℕ) (c : ℝ) : 0 ≤ a7_fail_ser m c :=
  tsum_nonneg fun n => by positivity

/-- `(x+y)^4 ≤ 8(x^4+y^4)`. -/
lemma a7_fail_pow4 {x y : ℝ} (_hx : 0 ≤ x) (_hy : 0 ≤ y) : (x + y) ^ 4 ≤ 8 * (x ^ 4 + y ^ 4) := by
  have h1 : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (x - y)]
  have h2 : (x ^ 2 + y ^ 2) ^ 2 ≤ 2 * (x ^ 4 + y ^ 4) := by nlinarith [sq_nonneg (x ^ 2 - y ^ 2)]
  have h0 : 0 ≤ (x + y) ^ 2 := sq_nonneg _
  calc (x + y) ^ 4 = ((x + y) ^ 2) ^ 2 := by ring
    _ ≤ (2 * (x ^ 2 + y ^ 2)) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = 4 * (x ^ 2 + y ^ 2) ^ 2 := by ring
    _ ≤ 4 * (2 * (x ^ 4 + y ^ 4)) := by linarith
    _ = 8 * (x ^ 4 + y ^ 4) := by ring

/-- **The failure indicator** (arms.md:155): if `B₀ + B₁ > ε τ` then
`1 ≤ (2/ε)^6 X B₀^6 + (2/ε)^4 Y B₁^4` whenever `τ^{-6} ≤ X`, `τ^{-4} ≤ Y`. -/
lemma a7_fail_fail_one {B0 B1 ε τ X Y : ℝ} (hε : 0 < ε) (_hB0 : 0 ≤ B0) (_hB1 : 0 ≤ B1) (hτ : 0 < τ)
    (hX : (τ ^ 6)⁻¹ ≤ X) (hY : (τ ^ 4)⁻¹ ≤ Y) (hfail : ε * τ < B0 + B1) :
    1 ≤ (2 / ε) ^ 6 * X * B0 ^ 6 + (2 / ε) ^ 4 * Y * B1 ^ 4 := by
  have hX0 : 0 ≤ X := le_trans (by positivity) hX
  have hY0 : 0 ≤ Y := le_trans (by positivity) hY
  have hA : 0 ≤ (2 / ε) ^ 6 * X * B0 ^ 6 := by positivity
  have hB : 0 ≤ (2 / ε) ^ 4 * Y * B1 ^ 4 := by positivity
  rcases le_or_gt (ε * τ / 2) B0 with h0 | h0
  · -- `B₀ ≥ ετ/2`
    have hb : (2 / ε) * B0 ≥ τ := by
      rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ hε]; linarith
    have hb' : τ ^ 6 ≤ ((2 / ε) * B0) ^ 6 := pow_le_pow_left₀ hτ.le hb 6
    have : 1 ≤ (2 / ε) ^ 6 * X * B0 ^ 6 := by
      have h6 : (τ ^ 6)⁻¹ * τ ^ 6 = 1 := inv_mul_cancel₀ (by positivity)
      calc (1 : ℝ) = (τ ^ 6)⁻¹ * τ ^ 6 := h6.symm
        _ ≤ X * ((2 / ε) * B0) ^ 6 := mul_le_mul hX hb' (by positivity) hX0
        _ = (2 / ε) ^ 6 * X * B0 ^ 6 := by ring
    linarith
  · -- then `B₁ > ετ/2`
    have h1 : ε * τ / 2 ≤ B1 := by linarith
    have hb : (2 / ε) * B1 ≥ τ := by
      rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ hε]; linarith
    have hb' : τ ^ 4 ≤ ((2 / ε) * B1) ^ 4 := pow_le_pow_left₀ hτ.le hb 4
    have : 1 ≤ (2 / ε) ^ 4 * Y * B1 ^ 4 := by
      have h4 : (τ ^ 4)⁻¹ * τ ^ 4 = 1 := inv_mul_cancel₀ (by positivity)
      calc (1 : ℝ) = (τ ^ 4)⁻¹ * τ ^ 4 := h4.symm
        _ ≤ Y * ((2 / ε) * B1) ^ 4 := mul_le_mul hY hb' (by positivity) hY0
        _ = (2 / ε) ^ 4 * Y * B1 ^ 4 := by ring
    linarith

/-- `d^{−n} = e^{−(log d) n}`. -/
lemma a7_fail_dinv_pow {d : ℕ} (hd : 0 < d) (n : ℕ) :
    ((d : ℝ)⁻¹) ^ n = Real.exp (-Real.log d * n) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  rw [show -Real.log d * n = (n : ℝ) * (-Real.log d) by ring, Real.exp_nat_mul,
    Real.exp_neg, Real.exp_log hd0]

/-- `d^{n} = e^{(log d) n}`. -/
lemma a7_fail_d_pow {d : ℕ} (hd : 0 < d) (n : ℕ) :
    (d : ℝ) ^ n = Real.exp (Real.log d * n) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  rw [show Real.log d * n = (n : ℝ) * Real.log d by ring, Real.exp_nat_mul, Real.exp_log hd0]

end a7_fail_real


/-! ## 2. Breadth-first forest facts (copied patterns, prefix `a7_fail_`) -/

section a7_fail_bfs

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {X : Finset V}
  {par : V → Option V}

/-- Copy of `geo_space_depth_spec` (`SCForest.N.fd_depth_spec`). -/
lemma a7_fail_depth_spec {x : V} (hx : Rooted H X x) :
    ∃ i ∈ X, ∃ p : H.Walk x i, p.length = depth H X x := by
  obtain ⟨i₀, hi₀, hr⟩ := hx
  have hne : {r : ℕ | ∃ i ∈ X, ∃ p : H.Walk x i, p.length = r}.Nonempty :=
    ⟨_, i₀, hi₀, hr.some, rfl⟩
  exact Nat.sInf_mem hne

lemma a7_fail_depth_le_walk {x i : V} (hi : i ∈ X) (p : H.Walk x i) : depth H X x ≤ p.length :=
  Nat.sInf_le ⟨i, hi, p, rfl⟩

lemma a7_fail_depth_mem {i : V} (hi : i ∈ X) : depth H X i = 0 :=
  Nat.eq_zero_of_le_zero (a7_fail_depth_le_walk hi SimpleGraph.Walk.nil)

lemma a7_fail_rooted_of_adj {x y : V} (hx : Rooted H X x) (hxy : H.Adj y x) : Rooted H X y := by
  obtain ⟨i, hi, hr⟩ := hx
  exact ⟨i, hi, hxy.reachable.trans hr⟩

lemma a7_fail_mem_of_depth_zero {x : V} (hx : Rooted H X x) (h0 : depth H X x = 0) : x ∈ X := by
  obtain ⟨i, hi, p, hp⟩ := a7_fail_depth_spec hx
  rw [h0] at hp
  have := SimpleGraph.Walk.eq_of_length_eq_zero hp
  subst this
  exact hi

/-- Copy of `geo_space_arm_spec`: arms descend one level per step. -/
lemma a7_fail_arm_spec (hpar : IsBFSForest H X par) {x : V}
    (hx : Rooted H X x) : ∀ k, k ≤ depth H X x →
      armAt H X par x k = (fun y => (par y).getD y)^[k] x ∧
      Rooted H X (armAt H X par x k) ∧ depth H X (armAt H X par x k) + k = depth H X x
  | 0, _ => by simp [armAt, hx]
  | k + 1, hk => by
    obtain ⟨e, hr, hd⟩ := a7_fail_arm_spec hpar hx k (by omega)
    have hnot : armAt H X par x k ∉ X := fun h => by
      rw [a7_fail_depth_mem (H := H) h] at hd; omega
    obtain ⟨y, hy, hadj, hdy⟩ := (hpar _).1 ⟨hr, hnot⟩
    have e' : armAt H X par x (k + 1) = (fun y => (par y).getD y)^[k + 1] x := by
      simp [armAt, Nat.min_eq_left hk]
    have hstep : (fun y => (par y).getD y)^[k + 1] x = y := by
      rw [Function.iterate_succ_apply', ← e, hy]; rfl
    refine ⟨e', ?_, ?_⟩
    · rw [e', hstep]; exact a7_fail_rooted_of_adj hr hadj.symm
    · rw [e', hstep]; omega

/-- Copy of `geo_space_arm_adj`: consecutive arm vertices are adjacent. -/
lemma a7_fail_arm_adj (hpar : IsBFSForest H X par) {x : V}
    (hx : Rooted H X x) {k : ℕ} (hk : k < depth H X x) :
    H.Adj (armAt H X par x k) (armAt H X par x (k + 1)) := by
  obtain ⟨e, hr, hd⟩ := a7_fail_arm_spec hpar hx k hk.le
  obtain ⟨e1, -, -⟩ := a7_fail_arm_spec hpar hx (k + 1) hk
  have hnot : armAt H X par x k ∉ X := fun h => by
    rw [a7_fail_depth_mem (H := H) h] at hd; omega
  obtain ⟨y, hy, hadj, -⟩ := (hpar _).1 ⟨hr, hnot⟩
  have : armAt H X par x (k + 1) = y := by
    rw [e1, Function.iterate_succ_apply', ← e, hy]; rfl
  rw [this]; exact hadj

/-- Copy of `geo_space_edist_arm_le`: along the arm, `edist ≤ k − j`. -/
lemma a7_fail_edist_arm_le (hpar : IsBFSForest H X par) {x : V}
    (hx : Rooted H X x) {j : ℕ} : ∀ k, j ≤ k → k ≤ depth H X x →
      H.edist (armAt H X par x j) (armAt H X par x k) ≤ ((k - j : ℕ) : ℕ∞) := by
  intro k hjk
  induction k, hjk using Nat.le_induction with
  | base => intro _; simp
  | succ k hjk ih =>
    intro hk
    have h1 := ih (by omega)
    have hadj := a7_fail_arm_adj hpar hx (k := k) (by omega)
    calc H.edist (armAt H X par x j) (armAt H X par x (k + 1))
        ≤ H.edist (armAt H X par x j) (armAt H X par x k) +
            H.edist (armAt H X par x k) (armAt H X par x (k + 1)) := SimpleGraph.edist_triangle
      _ ≤ ((k - j : ℕ) : ℕ∞) + 1 := add_le_add h1 (SimpleGraph.edist_eq_one_iff_adj.2 hadj).le
      _ = ((k + 1 - j : ℕ) : ℕ∞) := by
          rw [show k + 1 - j = (k - j) + 1 by omega]; push_cast; rfl

lemma a7_fail_arm_zero (x : V) : armAt H X par x 0 = x := by
  simp [armAt]

lemma a7_fail_arm_rooted (hpar : IsBFSForest H X par) {x : V} (hx : Rooted H X x) {k : ℕ}
    (hk : k ≤ depth H X x) : Rooted H X (armAt H X par x k) :=
  (a7_fail_arm_spec hpar hx k hk).2.1

lemma a7_fail_arm_depth (hpar : IsBFSForest H X par) {x : V} (hx : Rooted H X x) {k : ℕ}
    (hk : k ≤ depth H X x) : depth H X (armAt H X par x k) = depth H X x - k := by
  have := (a7_fail_arm_spec hpar hx k hk).2.2
  omega

lemma a7_fail_arm_arm (hpar : IsBFSForest H X par) {x : V} (hx : Rooted H X x) {j m : ℕ}
    (hjm : j + m ≤ depth H X x) :
    armAt H X par (armAt H X par x j) m = armAt H X par x (j + m) := by
  have hj : j ≤ depth H X x := by omega
  have hm : m ≤ depth H X (armAt H X par x j) := by
    rw [a7_fail_arm_depth hpar hx hj]; omega
  rw [(a7_fail_arm_spec hpar (a7_fail_arm_rooted hpar hx hj) m hm).1, (a7_fail_arm_spec hpar hx j hj).1,
    (a7_fail_arm_spec hpar hx (j + m) hjm).1, ← Function.iterate_add_apply, Nat.add_comm m j]

lemma a7_fail_arm_top (x : V) : armAt H X par x (depth H X x) = treeRoot H X par x := by
  simp [armAt, treeRoot]

lemma a7_fail_treeRoot_arm (hpar : IsBFSForest H X par) {x : V} (hx : Rooted H X x) {j : ℕ}
    (hj : j ≤ depth H X x) : treeRoot H X par (armAt H X par x j) = treeRoot H X par x := by
  rw [← a7_fail_arm_top, ← a7_fail_arm_top, a7_fail_arm_arm hpar hx (by rw [a7_fail_arm_depth hpar hx hj]; omega),
    a7_fail_arm_depth hpar hx hj, show j + (depth H X x - j) = depth H X x by omega]

lemma a7_fail_mem_armSet {x : V} {k : ℕ} (hk : k ≤ depth H X x) :
    armAt H X par x k ∈ armSet H X par x :=
  mem_image.2 ⟨k, mem_range.2 (Nat.lt_succ_of_le hk), rfl⟩

lemma a7_fail_armSet_sub (hpar : IsBFSForest H X par) {x : V} (hx : Rooted H X x) {s : ℕ}
    (hs : s ≤ depth H X x) : armSet H X par (armAt H X par x s) ⊆ armSet H X par x := by
  intro w hw
  obtain ⟨j, hj, rfl⟩ := mem_image.1 hw
  have hj' : j ≤ depth H X (armAt H X par x s) := Nat.lt_succ_iff.1 (mem_range.1 hj)
  rw [a7_fail_arm_depth hpar hx hs] at hj'
  rw [a7_fail_arm_arm hpar hx (by omega)]
  exact a7_fail_mem_armSet (by omega)

/-- The parent of a rooted non-root vertex: `v⁻ = armAt v 1`, adjacent, one level up. -/
lemma a7_fail_parent (hpar : IsBFSForest H X par) {v : V} (hv : Rooted H X v) (hvX : v ∉ X) :
    par v = some (parentOf par v) ∧ H.Adj v (parentOf par v) ∧
      depth H X (parentOf par v) + 1 = depth H X v ∧ parentOf par v = armAt H X par v 1 ∧
      Rooted H X (parentOf par v) := by
  obtain ⟨y, hy, hadj, hdy⟩ := (hpar v).1 ⟨hv, hvX⟩
  have hpy : parentOf par v = y := by simp [parentOf, hy]
  have h1 : 1 ≤ depth H X v := by omega
  have harm : armAt H X par v 1 = y := by
    rw [(a7_fail_arm_spec hpar hv 1 h1).1]
    simp [hy]
  rw [hpy]
  exact ⟨hy, hadj, hdy, harm.symm, a7_fail_rooted_of_adj hv hadj.symm⟩

lemma a7_fail_depth_pos {v : V} (hv : Rooted H X v) (hvX : v ∉ X) : 1 ≤ depth H X v := by
  by_contra h
  exact hvX (a7_fail_mem_of_depth_zero hv (by omega))

/-- A chord incidence is an edge between rooted vertices, and its chord is a chord. -/
lemma a7_fail_chordPair {xy : V × V} (h : xy ∈ chordPairs H X par) :
    H.Adj xy.1 xy.2 ∧ Rooted H X xy.1 ∧ Rooted H X xy.2 ∧ s(xy.1, xy.2) ∈ chords H X par := by
  classical
  have h1 : s(xy.1, xy.2) ∈ chords H X par := (mem_filter.1 h).2
  have h2 : IsChord H X par s(xy.1, xy.2) := (mem_filter.1 h1).2
  obtain ⟨he, hr, _⟩ := h2
  exact ⟨(SimpleGraph.mem_edgeSet H).1 he, hr _ (Sym2.mem_mk_left _ _), hr _ (Sym2.mem_mk_right _ _), h1⟩

end a7_fail_bfs


/-! ## 3. Distances to sets and the weights `e^{−κ dist}` -/

section a7_fail_dist

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}

lemma a7_fail_setEDist_le {v z : V} {B : Finset V} (hz : z ∈ B) :
    setEDist H v B ≤ H.edist v z :=
  Finset.inf_le (f := fun z => H.edist v z) hz

lemma a7_fail_setEDist_anti {v : V} {B B' : Finset V} (h : B ⊆ B') :
    setEDist H v B' ≤ setEDist H v B :=
  Finset.inf_mono h

/-- A finite distance to a set is attained. -/
lemma a7_fail_setEDist_attained {v : V} {B : Finset V} (h : setEDist H v B ≠ ⊤) :
    ∃ z ∈ B, H.edist v z = setEDist H v B := by
  have hne : B.Nonempty := by
    by_contra hB
    rw [Finset.not_nonempty_iff_eq_empty] at hB
    subst hB
    exact h (by simp [setEDist])
  obtain ⟨z, hz, hzeq⟩ := Finset.exists_mem_eq_inf B hne (fun z => H.edist v z)
  exact ⟨z, hz, hzeq.symm⟩

/-- `dist(v, B) ≤ dist(w, B) + 1` for adjacent `v, w`. -/
lemma a7_fail_setEDist_adj {v w : V} {B : Finset V} (hadj : H.Adj v w) :
    setEDist H v B ≤ setEDist H w B + 1 := by
  rcases eq_or_ne (setEDist H w B) ⊤ with htop | htop
  · rw [htop]; simp
  · obtain ⟨z, hz, hzeq⟩ := a7_fail_setEDist_attained htop
    calc setEDist H v B ≤ H.edist v z := a7_fail_setEDist_le hz
      _ ≤ H.edist v w + H.edist w z := SimpleGraph.edist_triangle
      _ = 1 + setEDist H w B := by rw [SimpleGraph.edist_eq_one_iff_adj.2 hadj, hzeq]
      _ = setEDist H w B + 1 := add_comm _ _

/-- `e^{−κ dist}` decreases as the set shrinks. -/
lemma a7_fail_expDistWt_anti {κ : ℝ} (hκ : 0 ≤ κ) {v : V} {B B' : Finset V} (h : B ⊆ B') :
    expDistWt H κ v B ≤ expDistWt H κ v B' := by
  unfold expDistWt
  by_cases hB : setEDist H v B = ⊤
  · rw [if_pos hB]; split_ifs <;> positivity
  · have hle := a7_fail_setEDist_anti (H := H) (v := v) h
    have hB' : setEDist H v B' ≠ ⊤ := ne_top_of_le_ne_top hB hle
    rw [if_neg hB, if_neg hB']
    apply Real.exp_le_exp.2
    have : (setEDist H v B').toNat ≤ (setEDist H v B).toNat := ENat.toNat_le_toNat hle hB
    have : ((setEDist H v B').toNat : ℝ) ≤ (setEDist H v B).toNat := by exact_mod_cast this
    nlinarith

/-- `e^{−κ dist}` decreases in `κ`. -/
lemma a7_fail_expDistWt_kappa {κ κ' : ℝ} (h : κ' ≤ κ) (v : V) (B : Finset V) :
    expDistWt H κ v B ≤ expDistWt H κ' v B := by
  unfold expDistWt
  split_ifs
  · exact le_rfl
  · apply Real.exp_le_exp.2
    have : (0 : ℝ) ≤ (setEDist H v B).toNat := Nat.cast_nonneg _
    nlinarith

lemma a7_fail_expDistWt_le_one {κ : ℝ} (hκ : 0 ≤ κ) (v : V) (B : Finset V) :
    expDistWt H κ v B ≤ 1 := by
  unfold expDistWt
  split_ifs
  · exact zero_le_one
  · apply Real.exp_le_one_iff.2
    have : (0 : ℝ) ≤ (setEDist H v B).toNat := Nat.cast_nonneg _
    nlinarith

/-- Away from a violation (`dist ≥ j/6`) the weight is at most `(e^{−κ/6})^j`. -/
lemma a7_fail_expDistWt_noviol {κ : ℝ} (hκ : 0 ≤ κ) {v : V} {B : Finset V} {j : ℕ}
    (h : ∀ m : ℕ, setEDist H v B ≤ m → j ≤ 6 * m) :
    expDistWt H κ v B ≤ Real.exp (-κ / 6) ^ j := by
  unfold expDistWt
  split_ifs with htop
  · positivity
  · have hj : j ≤ 6 * (setEDist H v B).toNat :=
      h _ (by rw [ENat.natCast_toNat htop])
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    have : (j : ℝ) ≤ 6 * ((setEDist H v B).toNat : ℝ) := by exact_mod_cast hj
    nlinarith

end a7_fail_dist


/-! ## 4. The objects of the first-violation split (fixed definitions) -/

section a7_fail_defs

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
  (X : Finset V)

open Classical in
/-- The offset `s` (from the target `x`) of the **first violation from the root**: the largest
offset `k ≤ r(x)` at which the arm vertex `armAt x k` fails (A7) (arms.md:132 "Split at the first
violation `v`, with `a=r(v)`, `s=r−a`"). -/
def a7_fail_sOf (d : ℕ) (par : V → Option V) (u : V → ℝ) (D ω : Finset V) (b ε₀ : ℝ) (xy : V × V) : ℕ :=
  ((range (depth H X xy.1 + 1)).filter
    (fun k => ¬ ArmPass H X d par u D ω b ε₀ (depth H X xy.1) (armAt H X par xy.1 k))).sup id

open Classical in
/-- `Z_e`: the endpoints of the chords other than `e` ("the distance `l` to the nearest chord
`f ≠ e`", arms.md:140). -/
def a7_fail_Zset (par : V → Option V) (e : Sym2 V) : Finset V :=
  univ.filter (fun z => ∃ f ∈ chords H X par, f ≠ e ∧ z ∈ f)

/-- The factor of `w4` after `d^{−2r(v)}`: `min{(1+r)^{16}, d^{4b dist(v,D)}}`. -/
def a7_fail_Wt (d : ℕ) (D : Finset V) (b : ℝ) (v : V) : ℝ :=
  if setEDist H v D = ⊤ then (1 + (depth H X v : ℝ)) ^ (4 * armsU)
  else min ((1 + (depth H X v : ℝ)) ^ (4 * armsU))
    ((d : ℝ) ^ (4 * b * ((setEDist H v D).toNat : ℝ)))

/-- `Δ(w) = |π[σ_w | σ_D](I) − π σ_w|`, the integrand of `s4Sum`. -/
def a7_fail_dc (act : V → ℝ) (D I : Finset V) (w : V) : ℝ :=
  |condOcc H act D w I - pOcc H act w|

/-- `B_1(v)` written with `condOcc` (equal to `bPost` on a usable arm by [PIN-J]). -/
def a7_fail_B1c (par : V → Option V) (act : V → ℝ) (D I : Finset V) (v : V) : ℝ :=
  a7_fail_dc H act D I v + (if v ∈ X then 0 else a7_fail_dc H act D I (parentOf par v))

/-- The failure majorant of arms.md:155:
`(1+s)^{UJ}(1+a)^{UJ}B_0(v)^J + (1+s)^{4U} min{(1+a)^{4U}, d^{4b dist}} B_1(v)^4`. -/
def a7_fail_F (d : ℕ) (par : V → Option V) (u : V → ℝ) (D I : Finset V) (b : ℝ) (v : V) (s : ℕ) : ℝ :=
  (1 + (s : ℝ)) ^ (armsU * armsJ) *
      ((1 + (depth H X v : ℝ)) ^ (armsU * armsJ) * bStat H X d par u v ^ armsJ) +
    (1 + (s : ℝ)) ^ (4 * armsU) *
      (a7_fail_Wt H X d D b v * a7_fail_B1c H X par (extAct d X u) D I v ^ 4)

open Classical in
/-- The chords crowded at scale `h`. -/
def a7_fail_Fset (par : V → Option V) (h : ℕ) : Finset (Sym2 V) :=
  (chords H X par).filter (Crowded H X par h)

/-- The second-case event at `(k, l, s)` (arms.md:140–150): the ancestor of `v` at offset `k` is
within `l` of an endpoint of a chord crowded at scale `s+k+l`. -/
def a7_fail_Gp (par : V → Option V) (v : V) (k l s : ℕ) : Prop :=
  Rooted H X v ∧ k ≤ depth H X v ∧
    ∃ f ∈ a7_fail_Fset H X par (s + k + l), ∃ z ∈ f, H.edist (armAt H X par v k) z ≤ (l : ℕ∞)

open Classical in
/-- The second-case multiplier `Σ_{k,l<N, 6l<k} e^{2ρk} 1{v ∈ G(k,l,s)}`. -/
def a7_fail_G (par : V → Option V) (N : ℕ) (ρ : ℝ) (v : V) (s : ℕ) : ℝ :=
  ∑ kl ∈ range N ×ˢ range N,
    if 6 * kl.2 < kl.1 ∧ a7_fail_Gp H X par v kl.1 kl.2 s then Real.exp (2 * ρ * kl.1) else 0

/-- The squared product from `x` up to its ancestor at offset `s`. -/
def a7_fail_prodS (par : V → Option V) (p : V → ℝ) (x : V) (s : ℕ) : ℝ :=
  ∏ k ∈ range s, kEdge p (armAt H X par x k) (armAt H X par x (k + 1))

end a7_fail_defs

/-! ## 5. Set inclusions -/

section a7_fail_incl

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {X : Finset V} {par : V → Option V}

lemma a7_fail_mem_Zset {e : Sym2 V} {z : V} :
    z ∈ a7_fail_Zset H X par e ↔ ∃ f ∈ chords H X par, f ≠ e ∧ z ∈ f := by
  classical
  unfold a7_fail_Zset
  simp only [mem_filter, mem_univ, true_and]

lemma a7_fail_mem_Fset {h : ℕ} {f : Sym2 V} :
    f ∈ a7_fail_Fset H X par h ↔ f ∈ chords H X par ∧ Crowded H X par h f := by
  classical
  unfold a7_fail_Fset
  rw [mem_filter]

lemma a7_fail_mem_jSet {act : V → ℝ} {D ω : Finset V} {v : V} :
    v ∈ jSet H act D ω ↔ v ∉ D ∧ act v ≠ 0 ∧ ∀ z ∈ D, z ∈ ω → ¬ H.Adj v z := by
  classical
  unfold jSet
  simp only [mem_filter, mem_univ, true_and]

lemma a7_fail_mem_wStar {J : Finset V} {z : V} :
    z ∈ wStar H X par J ↔ ∃ e ∈ chords H X par, (∀ y ∈ e, y ∈ J) ∧ z ∈ e := by
  classical
  unfold wStar
  simp only [mem_filter, mem_univ, true_and]

lemma a7_fail_mem_crowdSet {L : ℕ} {z : V} :
    z ∈ crowdSet H X par L ↔ ∃ e ∈ chords H X par, Crowded H X par L e ∧ z ∈ e := by
  classical
  unfold crowdSet
  simp only [mem_filter, mem_univ, true_and]

lemma a7_fail_mem_ncEnds {L : ℕ} {z : V} :
    z ∈ ncEnds H X par L ↔ ∃ e ∈ chords H X par, ¬ Crowded H X par L e ∧ z ∈ e := by
  classical
  unfold ncEnds
  simp only [mem_filter, mem_univ, true_and]

/-- Surviving chords are not crowded: `W_* ⊆ ncEnds` (a crowded chord has its endpoints in `D`,
disjoint from `J`). -/
lemma a7_fail_wStar_sub_nc {act : V → ℝ} {L : ℕ} {ω : Finset V} :
    wStar H X par (jSet H act (crowdSet H X par L) ω) ⊆ ncEnds H X par L := by
  intro z hz
  obtain ⟨f, hf, hJ, hzf⟩ := a7_fail_mem_wStar.1 hz
  refine a7_fail_mem_ncEnds.2 ⟨f, hf, fun hc => ?_, hzf⟩
  have hzJ := hJ z hzf
  exact (a7_fail_mem_jSet.1 hzJ).1 (a7_fail_mem_crowdSet.2 ⟨f, hf, hc, hzf⟩)

lemma a7_fail_wStar_sub_Z {J : Finset V} {x y : V} :
    wStar H X par J \ {x, y} ⊆ a7_fail_Zset H X par s(x, y) := by
  intro z hz
  obtain ⟨hzW, hzxy⟩ := mem_sdiff.1 hz
  obtain ⟨f, hf, _, hzf⟩ := a7_fail_mem_wStar.1 hzW
  refine a7_fail_mem_Zset.2 ⟨f, hf, fun hfe => hzxy ?_, hzf⟩
  rw [hfe, Sym2.mem_iff] at hzf
  rcases hzf with h | h <;> simp [h]

lemma a7_fail_D_sub_Z {L : ℕ} {x y : V} (hx : x ∉ crowdSet H X par L) (hy : y ∉ crowdSet H X par L) :
    crowdSet H X par L ⊆ a7_fail_Zset H X par s(x, y) := by
  intro z hz
  obtain ⟨f, hf, hc, hzf⟩ := a7_fail_mem_crowdSet.1 hz
  refine a7_fail_mem_Zset.2 ⟨f, hf, fun hfe => ?_, hzf⟩
  rw [hfe, Sym2.mem_iff] at hzf
  rcases hzf with h | h
  · exact hx (h ▸ hz)
  · exact hy (h ▸ hz)

end a7_fail_incl


/-! ## 6. The constants -/

/-- `c' = min(δ, b log d)`: both prefix weights decay at least like `e^{−c' l}`. -/
def a7_fail_cc (d : ℕ) (δ b : ℝ) : ℝ := min δ (b * Real.log d)

/-- `q = e^{−c'/6} < 1`, the ratio of the geometric prefix sum of the first case. -/
def a7_fail_q (d : ℕ) (δ b : ℝ) : ℝ := Real.exp (-(a7_fail_cc d δ b) / 6)

/-- `K₁ = (A + C_p ε₀)/(1 − q)`, the bounded prefix multiplier (in the exponent). -/
def a7_fail_K1 (d : ℕ) (A δ b ε₀ Cp : ℝ) : ℝ := (A + Cp * ε₀) * (1 - a7_fail_q d δ b)⁻¹

/-- `C_{ε₀} = (2/ε₀)^6 + (2/ε₀)^4`, the constant of the failure indicator. -/
def a7_fail_K (ε₀ : ℝ) : ℝ := (2 / ε₀) ^ 6 + (2 / ε₀) ^ 4

/-- `C₀ = (d+1)² + 2`, the constant of the nominal terms of `s9Term`. -/
def a7_fail_C0 (d : ℕ) : ℝ := ((d : ℝ) + 1) ^ 2 + 2

lemma a7_fail_cc_pos {d : ℕ} (hd : 2 ≤ d) {δ b : ℝ} (hδ : 0 < δ) (hb : 0 < b) : 0 < a7_fail_cc d δ b := by
  have : 0 < Real.log d := Real.log_pos (by exact_mod_cast (show 1 < d by omega))
  exact lt_min hδ (mul_pos hb this)

lemma a7_fail_q_mem {d : ℕ} (hd : 2 ≤ d) {δ b : ℝ} (hδ : 0 < δ) (hb : 0 < b) :
    0 ≤ a7_fail_q d δ b ∧ a7_fail_q d δ b < 1 := by
  refine ⟨(Real.exp_pos _).le, Real.exp_lt_one_iff.2 ?_⟩
  have := a7_fail_cc_pos hd hδ hb
  linarith

lemma a7_fail_K1_nonneg {d : ℕ} (hd : 2 ≤ d) {A δ b ε₀ Cp : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ) (hb : 0 < b)
    (hε : 0 ≤ ε₀) (hCp : 0 ≤ Cp) : 0 ≤ a7_fail_K1 d A δ b ε₀ Cp := by
  have hq := a7_fail_q_mem hd hδ hb
  unfold a7_fail_K1
  have : 0 < 1 - a7_fail_q d δ b := by linarith
  positivity

/-! ## 7. The terms along one arm -/

section a7_fail_arm

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {X : Finset V}
  {par : V → Option V}

/-- `g_x = (∏_{[v,x]} k) · g_v` for `v = armAt x s`. -/
lemma a7_fail_gArm_split (hpar : IsBFSForest H X par) {x : V} (hx : Rooted H X x) {s : ℕ}
    (hs : s ≤ depth H X x) (p : V → ℝ) :
    gArm H X par p x = a7_fail_prodS H X par p x s * gArm H X par p (armAt H X par x s) := by
  unfold gArm a7_fail_prodS
  rw [a7_fail_arm_depth hpar hx hs]
  conv_lhs => rw [show depth H X x = s + (depth H X x - s) by omega, prod_range_add]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  have hj' := mem_range.1 hj
  rw [a7_fail_arm_arm hpar hx (by omega), a7_fail_arm_arm hpar hx (by omega), Nat.add_assoc]

/-- A sum over the arm is at most the sum over the offsets. -/
lemma a7_fail_sum_armSet_le (g : V → ℝ) (hg : ∀ w, 0 ≤ g w) (x : V) :
    ∑ w ∈ armSet H X par x, g w ≤ ∑ k ∈ range (depth H X x + 1), g (armAt H X par x k) :=
  sum_image_le_of_nonneg fun w _ => hg w

/-- `α_x ≤ Σ_{k ≤ s} φ(x_k) + Σ_{j < a} φ(v_{j+1})`: the suffix `[v, x]` and the part strictly
above `v = armAt x s`. -/
lemma a7_fail_alpha_split (hpar : IsBFSForest H X par) {x : V} (hx : Rooted H X x) {s : ℕ}
    (hs : s ≤ depth H X x) (δ : ℝ) (Wset : Finset V) (y : V) :
    alphaArm H X par δ Wset x y ≤
      ∑ k ∈ range (s + 1), expDistWt H δ (armAt H X par x k) (Wset \ {x, y}) +
      ∑ j ∈ range (depth H X x - s),
        expDistWt H δ (armAt H X par (armAt H X par x s) (j + 1)) (Wset \ {x, y}) := by
  unfold alphaArm
  refine (a7_fail_sum_armSet_le _ (fun w => expDistWt_nonneg H δ w _) x).trans (le_of_eq ?_)
  rw [show depth H X x + 1 = (s + 1) + (depth H X x - s) by omega, sum_range_add]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.1 hj
  rw [a7_fail_arm_arm hpar hx (by omega)]
  congr 2
  omega

end a7_fail_arm

/-! ## 8. The summand of (S9) -/

section a7_fail_term

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {X : Finset V}
  {par : V → Option V}

lemma a7_fail_cRef_sq_le {d : ℕ} (hd : 2 ≤ d) {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    cRef d w ^ 2 ≤ ((d : ℝ) + 1) ^ 2 := by
  have hd0 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hb0 : 0 ≤ bRef d w := by unfold bRef; exact div_nonneg (by linarith) (by linarith)
  have hb1 : bRef d w ≤ 1 := by
    unfold bRef; rw [div_le_one (by linarith)]; linarith
  have hv0 : 0 ≤ varB (bRef d w) := by unfold varB; nlinarith
  have hv1 : varB (bRef d w) ≤ 1 := by unfold varB; nlinarith
  have hp : varB (pZero d) = (d : ℝ) / ((d : ℝ) + 1) ^ 2 := by
    unfold varB pZero; field_simp; ring
  have hp0 : 0 < varB (pZero d) := by rw [hp]; positivity
  unfold cRef
  rw [Real.sq_sqrt (div_nonneg hv0 hp0.le), div_le_iff₀ hp0, hp]
  have : ((d : ℝ) + 1) ^ 2 * ((d : ℝ) / ((d : ℝ) + 1) ^ 2) = d := by field_simp
  rw [this]; linarith

/-- **The summand of (S9) on a usable arm** (sparse.md:121): `s9Term ≤ g_x² e^{Aα_x} + C₀ d^{−2r}`
for occupancies in `[0, 1]` and a root label in `[0, 1]`. -/
lemma a7_fail_s9Term_le {d : ℕ} (hd : 2 ≤ d) (u p : V → ℝ) (hp : ∀ w, 0 ≤ p w ∧ p w ≤ 1)
    (Wset : Finset V) (A δ : ℝ) (xy : V × V)
    (hu0 : 0 ≤ u (treeRoot H X par xy.1)) (hu1 : u (treeRoot H X par xy.1) ≤ 1) :
    s9Term H X d par u p Wset A δ xy ≤
      gArm H X par p xy.1 ^ 2 * Real.exp (A * alphaArm H X par δ Wset xy.1 xy.2) +
        a7_fail_C0 d * ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) := by
  have hd0 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set g2 := gArm H X par p xy.1 ^ 2
  set δr := ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1)
  have hg2 : 0 ≤ g2 := sq_nonneg _
  have hδr : 0 ≤ δr := pow_nonneg (inv_nonneg.2 (by linarith)) _
  have hc := a7_fail_cRef_sq_le hd hu0 hu1
  have hc0 : 0 ≤ cRef d (u (treeRoot H X par xy.1)) ^ 2 := sq_nonneg _
  have h1 : |g2 - cRef d (u (treeRoot H X par xy.1)) ^ 2 * δr| ≤
      g2 + cRef d (u (treeRoot H X par xy.1)) ^ 2 * δr := by
    rw [abs_le]; constructor <;> nlinarith
  have hpz0 : 0 ≤ pZero d := by unfold pZero; positivity
  have hpz1 : pZero d ≤ 1 := by unfold pZero; rw [div_le_one (by linarith)]; linarith
  have hb0 : 0 ≤ bRef d (u (treeRoot H X par xy.1)) := by
    unfold bRef; exact div_nonneg (by linarith) (by linarith)
  have hb1 : bRef d (u (treeRoot H X par xy.1)) ≤ 1 := by
    unfold bRef; rw [div_le_one (by linarith)]; linarith
  have h2 : |p xy.1 - pZero d| ≤ 1 := by
    have := hp xy.1; rw [abs_le]; constructor <;> linarith
  have h3 : |p (treeRoot H X par xy.1) - bRef d (u (treeRoot H X par xy.1))| ≤ 1 := by
    have := hp (treeRoot H X par xy.1); rw [abs_le]; constructor <;> linarith
  unfold s9Term
  unfold a7_fail_C0
  have h4 : cRef d (u (treeRoot H X par xy.1)) ^ 2 * δr ≤ ((d : ℝ) + 1) ^ 2 * δr :=
    mul_le_mul_of_nonneg_right hc hδr
  have h5 : δr * (|p xy.1 - pZero d| + |p (treeRoot H X par xy.1) -
      bRef d (u (treeRoot H X par xy.1))|) ≤ δr * 2 :=
    mul_le_mul_of_nonneg_left (by linarith) hδr
  nlinarith

end a7_fail_term


/-! ## 9. The failure indicator at the first violation -/

section a7_fail_failind

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {X : Finset V} {par : V → Option V}

lemma a7_fail_bStat_nonneg (d : ℕ) (par : V → Option V) (u : V → ℝ) (v : V) :
    0 ≤ bStat H X d par u v := by
  unfold bStat; split_ifs <;> exact abs_nonneg _

lemma a7_fail_B1c_nonneg (par : V → Option V) (act : V → ℝ) (D I : Finset V) (v : V) :
    0 ≤ a7_fail_B1c H X par act D I v := by
  unfold a7_fail_B1c a7_fail_dc
  split_ifs <;> positivity

lemma a7_fail_Wt_nonneg (d : ℕ) (D : Finset V) (b : ℝ) (v : V) : 0 ≤ a7_fail_Wt H X d D b v := by
  unfold a7_fail_Wt
  split_ifs
  · positivity
  · exact le_min (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

lemma a7_fail_F_nonneg (d : ℕ) (par : V → Option V) (u : V → ℝ) (D I : Finset V) (b : ℝ) (v : V)
    (s : ℕ) : 0 ≤ a7_fail_F H X d par u D I b v s := by
  unfold a7_fail_F
  have := a7_fail_bStat_nonneg (H := H) (X := X) d par u v
  have := a7_fail_B1c_nonneg (H := H) (X := X) par (extAct d X u) D I v
  have := a7_fail_Wt_nonneg (H := H) (X := X) d D b v
  positivity

/-- **The failure indicator** (arms.md:153–156): if (A7) fails at `v` for a target of depth
`r = s + r(v)`, then `1 ≤ C_{ε₀} [(1+s)^{24}(1+a)^{24}B_0(v)^6 +
(1+s)^{16}min{(1+a)^{16}, d^{4b dist}}B_1(v)^4]`. -/
lemma a7_fail_fail_F {d : ℕ} (hd : 2 ≤ d) {b ε₀ : ℝ} (_hb : 0 < b) (hε : 0 < ε₀)
    (u : V → ℝ) (D I : Finset V) (v : V) (s r : ℕ) (hr : r = s + depth H X v)
    (hfail : ¬ ArmPass H X d par u D I b ε₀ r v)
    (hB1 : bPost H X d par u D I v = a7_fail_B1c H X par (extAct d X u) D I v) :
    1 ≤ a7_fail_K ε₀ * a7_fail_F H X d par u D I b v s := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hlog : 0 < Real.log d := Real.log_pos hd1
  set a := depth H X v with ha
  set t := expDistWt H (b * Real.log d) v D with ht
  have ht0 : 0 ≤ t := expDistWt_nonneg H _ v D
  have hr1 : (1 : ℝ) + r ≤ (1 + s) * (1 + a) := by
    rw [hr]; push_cast; nlinarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s), (Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
  have hr0 : (0 : ℝ) < 1 + r := by positivity
  set τ := ((1 + (r : ℝ)) ^ 4)⁻¹ + t with hτ
  have hτ1 : ((1 + (r : ℝ)) ^ 4)⁻¹ ≤ τ := by linarith
  have hτ0 : 0 < τ := lt_of_lt_of_le (by positivity) hτ1
  have hf : ε₀ * τ < bStat H X d par u v + a7_fail_B1c H X par (extAct d X u) D I v := by
    unfold ArmPass at hfail
    rw [← hB1]
    push Not at hfail
    simpa [armsU] using hfail
  -- the polynomial factors
  have hX : (τ ^ 6)⁻¹ ≤ (1 + (s : ℝ)) ^ 24 * (1 + (a : ℝ)) ^ 24 := by
    have h1 : (((1 + (r : ℝ)) ^ 4)⁻¹) ^ 6 ≤ τ ^ 6 := pow_le_pow_left₀ (by positivity) hτ1 6
    have h2 : (τ ^ 6)⁻¹ ≤ ((((1 + (r : ℝ)) ^ 4)⁻¹) ^ 6)⁻¹ := inv_anti₀ (by positivity) h1
    rw [inv_pow, inv_inv, ← pow_mul] at h2
    calc (τ ^ 6)⁻¹ ≤ (1 + (r : ℝ)) ^ (4 * 6) := h2
      _ ≤ ((1 + s) * (1 + a)) ^ 24 := pow_le_pow_left₀ hr0.le hr1 24
      _ = _ := by rw [mul_pow]
  have hY : (τ ^ 4)⁻¹ ≤ (1 + (s : ℝ)) ^ 16 * a7_fail_Wt H X d D b v := by
    have h1 : (((1 + (r : ℝ)) ^ 4)⁻¹) ^ 4 ≤ τ ^ 4 := pow_le_pow_left₀ (by positivity) hτ1 4
    have h2 : (τ ^ 4)⁻¹ ≤ ((((1 + (r : ℝ)) ^ 4)⁻¹) ^ 4)⁻¹ := inv_anti₀ (by positivity) h1
    rw [inv_pow, inv_inv, ← pow_mul] at h2
    have hpoly : (τ ^ 4)⁻¹ ≤ (1 + (s : ℝ)) ^ 16 * (1 + (a : ℝ)) ^ 16 :=
      calc (τ ^ 4)⁻¹ ≤ (1 + (r : ℝ)) ^ (4 * 4) := h2
        _ ≤ ((1 + s) * (1 + a)) ^ 16 := pow_le_pow_left₀ hr0.le hr1 16
        _ = _ := by rw [mul_pow]
    unfold a7_fail_Wt
    split_ifs with htop
    · simpa [armsU] using hpoly
    · have hs16 : (1 : ℝ) ≤ (1 + (s : ℝ)) ^ 16 := one_le_pow₀ (by linarith [(Nat.cast_nonneg s : (0:ℝ) ≤ s)])
      set n := (setEDist H v D).toNat
      have htv : t = Real.exp (-(b * Real.log d) * n) := by
        rw [ht]; unfold expDistWt; rw [if_neg htop]
      have htpos : 0 < t := by rw [htv]; exact Real.exp_pos _
      have htτ : t ≤ τ := by
        rw [hτ]
        have : (0 : ℝ) ≤ ((1 + (r : ℝ)) ^ 4)⁻¹ := by positivity
        linarith
      have h3 : t ^ 4 ≤ τ ^ 4 := pow_le_pow_left₀ ht0 htτ 4
      have h4 : (τ ^ 4)⁻¹ ≤ (t ^ 4)⁻¹ := inv_anti₀ (by positivity) h3
      have h5 : (t ^ 4)⁻¹ = (d : ℝ) ^ (4 * b * (n : ℝ)) := by
        rw [htv, ← Real.exp_nat_mul, ← Real.exp_neg,
          Real.rpow_def_of_pos (by linarith : (0 : ℝ) < d)]
        congr 1; push_cast; ring
      have h6 : (d : ℝ) ^ (4 * b * (n : ℝ)) ≤ (1 + (s : ℝ)) ^ 16 * (d : ℝ) ^ (4 * b * (n : ℝ)) :=
        le_mul_of_one_le_left (Real.rpow_nonneg (by linarith) _) hs16
      rw [show 4 * armsU = 16 by rfl, mul_min_of_nonneg _ _ (by positivity)]
      exact le_min hpoly (h4.trans (h5 ▸ h6))
  have hB0 := a7_fail_bStat_nonneg (H := H) (X := X) d par u v
  have hB1' := a7_fail_B1c_nonneg (H := H) (X := X) par (extAct d X u) D I v
  have key := a7_fail_fail_one hε hB0 hB1' hτ0 hX hY hf
  have hWt := a7_fail_Wt_nonneg (H := H) (X := X) d D b v
  have hK6 : (2 / ε₀) ^ 6 ≤ a7_fail_K ε₀ := by
    unfold a7_fail_K
    have : 0 ≤ (2 / ε₀) ^ 4 := by positivity
    linarith
  have hK4 : (2 / ε₀) ^ 4 ≤ a7_fail_K ε₀ := by
    unfold a7_fail_K
    have : 0 ≤ (2 / ε₀) ^ 6 := by positivity
    linarith
  have eF : a7_fail_F H X d par u D I b v s =
      (1 + (s : ℝ)) ^ 24 * (1 + (a : ℝ)) ^ 24 * bStat H X d par u v ^ 6 +
      (1 + (s : ℝ)) ^ 16 * a7_fail_Wt H X d D b v * a7_fail_B1c H X par (extAct d X u) D I v ^ 4 := by
    unfold a7_fail_F; simp only [armsU, armsJ]; ring
  rw [eF]
  have hP1 : 0 ≤ (1 + (s : ℝ)) ^ 24 * (1 + (a : ℝ)) ^ 24 * bStat H X d par u v ^ 6 := by positivity
  have hP2 : 0 ≤ (1 + (s : ℝ)) ^ 16 * a7_fail_Wt H X d D b v *
      a7_fail_B1c H X par (extAct d X u) D I v ^ 4 := by positivity
  calc (1 : ℝ) ≤ (2 / ε₀) ^ 6 * ((1 + (s : ℝ)) ^ 24 * (1 + (a : ℝ)) ^ 24) *
          bStat H X d par u v ^ 6 +
        (2 / ε₀) ^ 4 * ((1 + (s : ℝ)) ^ 16 * a7_fail_Wt H X d D b v) *
          a7_fail_B1c H X par (extAct d X u) D I v ^ 4 := key
    _ = (2 / ε₀) ^ 6 * ((1 + (s : ℝ)) ^ 24 * (1 + (a : ℝ)) ^ 24 * bStat H X d par u v ^ 6) +
        (2 / ε₀) ^ 4 * ((1 + (s : ℝ)) ^ 16 * a7_fail_Wt H X d D b v *
          a7_fail_B1c H X par (extAct d X u) D I v ^ 4) := by ring
    _ ≤ a7_fail_K ε₀ * ((1 + (s : ℝ)) ^ 24 * (1 + (a : ℝ)) ^ 24 * bStat H X d par u v ^ 6) +
        a7_fail_K ε₀ * ((1 + (s : ℝ)) ^ 16 * a7_fail_Wt H X d D b v *
          a7_fail_B1c H X par (extAct d X u) D I v ^ 4) :=
        add_le_add (mul_le_mul_of_nonneg_right hK6 hP1) (mul_le_mul_of_nonneg_right hK4 hP2)
    _ = _ := by ring

end a7_fail_failind


/-! ## 10. The prefix multiplier (arms.md:136–150) -/

section a7_fail_prefix

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {X : Finset V} {par : V → Option V}

lemma a7_fail_range_eq_Icc (k : ℕ) : range (k + 1) = Icc 0 k := by
  ext j; simp only [mem_range, mem_Icc]; omega

/-- Each prefix weight is at most `(A + C_p ε₀) e^{−c' dist(·, Z_e)}`. -/
lemma a7_fail_psi_le {d : ℕ} (hd : 2 ≤ d) {A δ b ε₀ Cp : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ) (hb : 0 < b)
    (hε : 0 ≤ ε₀) (hCp : 0 ≤ Cp) {Z D Ze : Finset V} (hZ : Z ⊆ Ze) (hD : D ⊆ Ze) (w : V) :
    A * expDistWt H δ w Z + Cp * ε₀ * expDistWt H (b * Real.log d) w D ≤
      (A + Cp * ε₀) * expDistWt H (a7_fail_cc d δ b) w Ze := by
  have hlog : 0 < Real.log d := Real.log_pos (by exact_mod_cast (show 1 < d by omega))
  have hc := a7_fail_cc_pos hd hδ hb
  have h1 : expDistWt H δ w Z ≤ expDistWt H (a7_fail_cc d δ b) w Ze :=
    (a7_fail_expDistWt_anti hδ.le hZ).trans (a7_fail_expDistWt_kappa (min_le_left _ _) w Ze)
  have h2 : expDistWt H (b * Real.log d) w D ≤ expDistWt H (a7_fail_cc d δ b) w Ze :=
    (a7_fail_expDistWt_anti (mul_pos hb hlog).le hD).trans (a7_fail_expDistWt_kappa (min_le_right _ _) w Ze)
  have hCe : 0 ≤ Cp * ε₀ := mul_nonneg hCp hε
  nlinarith [mul_le_mul_of_nonneg_left h1 hA, mul_le_mul_of_nonneg_left h2 hCe]

/-- **The prefix multiplier.** For the first violation `v = armAt x s` of an arm whose chord
`e = s(x,y)` survives, `exp(Σ_{u ⪯ v}(A e^{−δ dist(u, W_*∖e)} + C_p ε₀ t(u)))` is at most
`e^{K₁}·C_{ε₀}F(v,s)` (first case, every `u` at distance `≥ (a−r(u))/6` from the chords `f ≠ e`, where
the failure indicator `1 ≤ C_{ε₀}F` is used) plus `e^{K₁+C_ρ+ρ} G(v,s)` (second case, the first
violating `u` at offset `k` with `l < k/6`, where `v` is counted by `G`). -/
lemma a7_fail_prefix {d : ℕ} (hd : 2 ≤ d) {A δ b ε₀ Cp ρ Cρ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ)
    (hb : 0 < b) (hε : 0 ≤ ε₀) (hCp : 0 ≤ Cp) (hρ : 0 ≤ ρ) (hCpε : Cp * ε₀ ≤ ρ)
    (hpar : IsBFSForest H X par) {L N : ℕ} (hN : ∀ w, depth H X w < N)
    (hgeo : ∀ Z : Finset V, Z ⊆ ncEnds H X par L → ∀ (x : V) (k₀ k₁ : ℕ), k₀ ≤ k₁ →
      k₁ ≤ depth H X x →
        ∑ k ∈ Icc k₀ k₁, A * expDistWt H δ (armAt H X par x k) Z ≤ Cρ + ρ * ((k₁ - k₀ : ℕ) : ℝ))
    {Z : Finset V} {x y : V} (hx : Rooted H X x) (he : s(x, y) ∈ chords H X par)
    (hZe : Z ⊆ a7_fail_Zset H X par s(x, y))
    (hDe : crowdSet H X par L ⊆ a7_fail_Zset H X par s(x, y)) (hZnc : Z ⊆ ncEnds H X par L)
    {s : ℕ} (hs : s ≤ depth H X x)
    {Kv Fv : ℝ} (hKv : 0 ≤ Kv) (hFv : 0 ≤ Fv) (hKF : 1 ≤ Kv * Fv) :
    Real.exp (∑ j ∈ range (depth H X (armAt H X par x s) + 1),
        (A * expDistWt H δ (armAt H X par (armAt H X par x s) j) Z +
          Cp * ε₀ * expDistWt H (b * Real.log d) (armAt H X par (armAt H X par x s) j)
            (crowdSet H X par L))) ≤
      Real.exp (a7_fail_K1 d A δ b ε₀ Cp) * Kv * Fv +
        Real.exp (a7_fail_K1 d A δ b ε₀ Cp + Cρ + ρ) * a7_fail_G H X par N ρ (armAt H X par x s) s := by
  classical
  set v := armAt H X par x s with hvdef
  set a := depth H X v with hadef
  set D := crowdSet H X par L with hD
  set Ze := a7_fail_Zset H X par s(x, y) with hZedef
  set c := a7_fail_cc d δ b with hcdef
  set q := a7_fail_q d δ b with hqdef
  set K₁ := a7_fail_K1 d A δ b ε₀ Cp with hK₁def
  have hv : Rooted H X v := a7_fail_arm_rooted hpar hx hs
  have hc : 0 < c := a7_fail_cc_pos hd hδ hb
  have hq := a7_fail_q_mem hd hδ hb
  have hK₁ : 0 ≤ K₁ := a7_fail_K1_nonneg hd hA hδ hb hε hCp
  have hCe : 0 ≤ Cp * ε₀ := mul_nonneg hCp hε
  have hAC : 0 ≤ A + Cp * ε₀ := add_nonneg hA hCe
  have hG0 : 0 ≤ a7_fail_G H X par N ρ v s := by
    unfold a7_fail_G
    exact sum_nonneg fun kl _ => by split_ifs <;> positivity
  -- the summand `ψ`
  set ψ : ℕ → ℝ := fun j => A * expDistWt H δ (armAt H X par v j) Z +
    Cp * ε₀ * expDistWt H (b * Real.log d) (armAt H X par v j) D with hψ
  have hψle : ∀ j, ψ j ≤ (A + Cp * ε₀) * expDistWt H c (armAt H X par v j) Ze :=
    fun j => a7_fail_psi_le hd hA hδ hb hε hCp hZe hDe _
  -- the violation predicate
  let Viol : ℕ → Prop := fun j => ∃ m : ℕ, 6 * m < j ∧ setEDist H (armAt H X par v j) Ze ≤ m
  have hnv : ∀ j, ¬ Viol j → ψ j ≤ (A + Cp * ε₀) * q ^ j := by
    intro j hj
    refine (hψle j).trans (mul_le_mul_of_nonneg_left ?_ hAC)
    refine a7_fail_expDistWt_noviol hc.le fun m hm => ?_
    by_contra hlt
    exact hj ⟨m, by omega, hm⟩
  have hgeomK : ∀ T : Finset ℕ, (∀ j ∈ T, ¬ Viol j) → ∑ j ∈ T, ψ j ≤ K₁ := by
    intro T hT
    calc ∑ j ∈ T, ψ j ≤ ∑ j ∈ T, (A + Cp * ε₀) * q ^ j := sum_le_sum fun j hj => hnv j (hT j hj)
      _ = (A + Cp * ε₀) * ∑ j ∈ T, q ^ j := by rw [mul_sum]
      _ ≤ (A + Cp * ε₀) * (1 - q)⁻¹ := mul_le_mul_of_nonneg_left (a7_fail_geom_le T hq.1 hq.2) hAC
      _ = K₁ := rfl
  have hsum_eq : ∑ j ∈ range (a + 1), (A * expDistWt H δ (armAt H X par v j) Z +
        Cp * ε₀ * expDistWt H (b * Real.log d) (armAt H X par v j) D) =
      ∑ j ∈ range (a + 1), ψ j := rfl
  rw [hsum_eq]
  by_cases hcase : ∃ j ∈ range (a + 1), Viol j
  · -- second case: the first violating `u` from the root, at offset `k` from `v`
    have hne : ((range (a + 1)).filter Viol).Nonempty := by
      obtain ⟨j, hj, hvj⟩ := hcase
      exact ⟨j, mem_filter.2 ⟨hj, hvj⟩⟩
    obtain ⟨k, hk, hkmax⟩ := Finset.exists_max_image ((range (a + 1)).filter Viol) id hne
    obtain ⟨hkr, hkV⟩ := mem_filter.1 hk
    have hka : k ≤ a := Nat.lt_succ_iff.1 (mem_range.1 hkr)
    obtain ⟨m, hm6, hmd⟩ := hkV
    have hntop : setEDist H (armAt H X par v k) Ze ≠ ⊤ := ne_top_of_le_ne_top (by simp) hmd
    set l := (setEDist H (armAt H X par v k) Ze).toNat with hldef
    have hl_eq : setEDist H (armAt H X par v k) Ze = (l : ℕ∞) := (ENat.natCast_toNat hntop).symm
    have hlm : l ≤ m := ENat.toNat_le_of_le_natCast hmd
    have hl6 : 6 * l < k := by omega
    -- the event `G(k, l, s)` holds at `v`
    obtain ⟨z, hzZ, hzd⟩ := a7_fail_setEDist_attained hntop
    obtain ⟨f, hf, hfe, hzf⟩ := a7_fail_mem_Zset.1 hzZ
    have hzx : H.edist z x ≤ ((s + k + l : ℕ) : ℕ∞) := by
      have h1 : H.edist z (armAt H X par v k) = (l : ℕ∞) := by
        rw [SimpleGraph.edist_comm, hzd, hl_eq]
      have h2 : H.edist (armAt H X par v k) v ≤ (k : ℕ∞) := by
        have := a7_fail_edist_arm_le hpar hv (j := 0) k (Nat.zero_le _) hka
        rw [a7_fail_arm_zero, Nat.sub_zero] at this
        rwa [SimpleGraph.edist_comm]
      have h3 : H.edist v x ≤ (s : ℕ∞) := by
        have := a7_fail_edist_arm_le hpar hx (j := 0) s (Nat.zero_le _) hs
        rw [a7_fail_arm_zero, Nat.sub_zero] at this
        rwa [SimpleGraph.edist_comm]
      calc H.edist z x ≤ H.edist z (armAt H X par v k) + H.edist (armAt H X par v k) x :=
            SimpleGraph.edist_triangle
        _ ≤ H.edist z (armAt H X par v k) +
              (H.edist (armAt H X par v k) v + H.edist v x) :=
            add_le_add le_rfl SimpleGraph.edist_triangle
        _ ≤ (l : ℕ∞) + ((k : ℕ∞) + (s : ℕ∞)) := add_le_add h1.le (add_le_add h2 h3)
        _ = ((s + k + l : ℕ) : ℕ∞) := by push_cast; ring
    have hcrowd : Crowded H X par (s + k + l) f := by
      refine ⟨s(x, y), he, fun h => hfe h.symm, z, hzf, x, Sym2.mem_mk_left _ _, ?_⟩
      have hnt : H.edist z x ≠ ⊤ := ne_top_of_le_ne_top (by simp) hzx
      obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hnt
      refine ⟨p, ?_⟩
      have : ((p.length : ℕ) : ℕ∞) ≤ ((s + k + l : ℕ) : ℕ∞) := by rw [hp]; exact hzx
      exact_mod_cast this
    have hGp : a7_fail_Gp H X par v k l s := by
      refine ⟨hv, hka, f, a7_fail_mem_Fset.2 ⟨hf, hcrowd⟩, z, hzf, ?_⟩
      rw [hzd, hl_eq]
    have hkN : k < N := lt_of_le_of_lt hka (hN v)
    have hG : Real.exp (2 * ρ * k) ≤ a7_fail_G H X par N ρ v s := by
      unfold a7_fail_G
      have hmem : (k, l) ∈ range N ×ˢ range N :=
        mem_product.2 ⟨mem_range.2 hkN, mem_range.2 (by omega)⟩
      have := single_le_sum (f := fun kl : ℕ × ℕ =>
          if 6 * kl.2 < kl.1 ∧ a7_fail_Gp H X par v kl.1 kl.2 s then Real.exp (2 * ρ * kl.1) else 0)
        (fun kl _ => by split_ifs <;> positivity) hmem
      simp only at this
      rwa [if_pos ⟨hl6, hGp⟩] at this
    -- the exponent
    have hsplit : ∑ j ∈ range (a + 1), ψ j =
        ∑ j ∈ range (k + 1), ψ j + ∑ i ∈ range (a - k), ψ (k + 1 + i) := by
      rw [show a + 1 = (k + 1) + (a - k) by omega, sum_range_add]
    have hpart1 : ∑ j ∈ range (k + 1), ψ j ≤ Cρ + ρ * k + ρ * (k + 1) := by
      have e1 : ∑ j ∈ range (k + 1), ψ j =
          ∑ j ∈ Icc 0 k, A * expDistWt H δ (armAt H X par v j) Z +
            ∑ j ∈ range (k + 1), Cp * ε₀ * expDistWt H (b * Real.log d) (armAt H X par v j) D := by
        rw [hψ, sum_add_distrib, a7_fail_range_eq_Icc]
      have g1 := hgeo Z hZnc v 0 k (Nat.zero_le _) hka
      rw [Nat.sub_zero] at g1
      have g2 : ∑ j ∈ range (k + 1), Cp * ε₀ * expDistWt H (b * Real.log d) (armAt H X par v j) D
          ≤ ρ * (k + 1) := by
        have hlog : 0 ≤ b * Real.log d :=
          mul_nonneg hb.le (Real.log_nonneg (by exact_mod_cast (show 1 ≤ d by omega)))
        calc ∑ j ∈ range (k + 1), Cp * ε₀ * expDistWt H (b * Real.log d) (armAt H X par v j) D
            ≤ ∑ j ∈ range (k + 1), ρ := sum_le_sum fun j _ => by
              have := a7_fail_expDistWt_le_one (H := H) hlog (armAt H X par v j) D
              have h0 := expDistWt_nonneg H (b * Real.log d) (armAt H X par v j) D
              nlinarith
          _ = ρ * (k + 1) := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
      rw [e1]; linarith
    have hpart2 : ∑ i ∈ range (a - k), ψ (k + 1 + i) ≤ K₁ := by
      calc ∑ i ∈ range (a - k), ψ (k + 1 + i)
          ≤ ∑ i ∈ range (a - k), (A + Cp * ε₀) * q ^ i := by
            refine sum_le_sum fun i hi => ?_
            have hi' := mem_range.1 hi
            have hnV : ¬ Viol (k + 1 + i) := by
              intro hV
              have hmem : k + 1 + i ∈ (range (a + 1)).filter Viol :=
                mem_filter.2 ⟨mem_range.2 (by omega), hV⟩
              have := hkmax _ hmem
              simp only [id] at this
              omega
            refine (hnv _ hnV).trans (mul_le_mul_of_nonneg_left ?_ hAC)
            exact pow_le_pow_of_le_one hq.1 hq.2.le (by omega)
        _ = (A + Cp * ε₀) * ∑ i ∈ range (a - k), q ^ i := by rw [mul_sum]
        _ ≤ (A + Cp * ε₀) * (1 - q)⁻¹ :=
            mul_le_mul_of_nonneg_left (a7_fail_geom_le _ hq.1 hq.2) hAC
        _ = K₁ := rfl
    have hexp : Real.exp (∑ j ∈ range (a + 1), ψ j) ≤
        Real.exp (K₁ + Cρ + ρ) * Real.exp (2 * ρ * k) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      rw [hsplit]; nlinarith
    have hF0 : 0 ≤ Real.exp K₁ * Kv * Fv := by positivity
    calc Real.exp (∑ j ∈ range (a + 1), ψ j)
        ≤ Real.exp (K₁ + Cρ + ρ) * Real.exp (2 * ρ * k) := hexp
      _ ≤ Real.exp (K₁ + Cρ + ρ) * a7_fail_G H X par N ρ v s :=
          mul_le_mul_of_nonneg_left hG (Real.exp_pos _).le
      _ ≤ _ := by linarith
  · -- first case: every `u` is far from the chords `f ≠ e`
    push Not at hcase
    have h1 : ∑ j ∈ range (a + 1), ψ j ≤ K₁ := hgeomK _ fun j hj => hcase j hj
    have hG' : 0 ≤ Real.exp (K₁ + Cρ + ρ) * a7_fail_G H X par N ρ v s :=
      mul_nonneg (Real.exp_pos _).le hG0
    calc Real.exp (∑ j ∈ range (a + 1), ψ j) ≤ Real.exp K₁ := Real.exp_le_exp.2 h1
      _ = Real.exp K₁ * 1 := (mul_one _).symm
      _ ≤ Real.exp K₁ * (Kv * Fv) := mul_le_mul_of_nonneg_left hKF (Real.exp_pos _).le
      _ ≤ _ := by rw [← mul_assoc]; linarith

end a7_fail_prefix


/-! ## 11. The first violation and the pointwise bound (arms.md:132–157) -/

section a7_fail_point

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {X : Finset V} {par : V → Option V}

/-- Copy of `o4_first_hcOcc_mem` (`SCObsN_o4_first.lean`): occupancies lie in `[0,1]`. -/
lemma a7_fail_hcOcc_mem {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T : Finset V) (i : V) :
    0 ≤ hcOcc H b T i ∧ hcOcc H b T i ≤ 1 := by
  unfold hcOcc hcE
  have hZ := Zw_pos (G := H) hb T
  have hn0 : 0 ≤ ∑ J ∈ indepSets H T, (∏ v ∈ J, b v) * SCClock.occ i J :=
    sum_nonneg fun J _ =>
      mul_nonneg (prod_nonneg fun v _ => hb v) (by unfold SCClock.occ; split_ifs <;> norm_num)
  have hn1 : ∑ J ∈ indepSets H T, (∏ v ∈ J, b v) * SCClock.occ i J ≤ Zw H b T := by
    unfold Zw
    refine sum_le_sum fun J _ => ?_
    have h0 := prod_nonneg (s := J) fun v _ => hb v
    unfold SCClock.occ; split_ifs <;> nlinarith
  exact ⟨div_nonneg hn0 hZ.le, (div_le_one hZ).mpr hn1⟩

/-- The first violation from the root: `s = sOf` is a failing offset, and every larger offset
(closer to the root) passes. -/
lemma a7_fail_sOf_spec (d : ℕ) (u : V → ℝ) (D ω : Finset V) (b ε₀ : ℝ) (xy : V × V)
    (hfail : ¬ ∀ v ∈ armSet H X par xy.1, ArmPass H X d par u D ω b ε₀ (depth H X xy.1) v) :
    a7_fail_sOf H X d par u D ω b ε₀ xy ≤ depth H X xy.1 ∧
      ¬ ArmPass H X d par u D ω b ε₀ (depth H X xy.1)
        (armAt H X par xy.1 (a7_fail_sOf H X d par u D ω b ε₀ xy)) ∧
      ∀ k, k ≤ depth H X xy.1 → a7_fail_sOf H X d par u D ω b ε₀ xy < k →
        ArmPass H X d par u D ω b ε₀ (depth H X xy.1) (armAt H X par xy.1 k) := by
  classical
  push Not at hfail
  obtain ⟨w, hw, hnw⟩ := hfail
  obtain ⟨k₀, hk₀, rfl⟩ := mem_image.1 hw
  unfold a7_fail_sOf
  set Fk := (range (depth H X xy.1 + 1)).filter
    (fun k => ¬ ArmPass H X d par u D ω b ε₀ (depth H X xy.1) (armAt H X par xy.1 k)) with hFk
  have hne : Fk.Nonempty := ⟨k₀, mem_filter.2 ⟨hk₀, hnw⟩⟩
  obtain ⟨s, hs, hseq⟩ := Finset.exists_mem_eq_sup Fk hne id
  rw [hseq]
  simp only [id_eq]
  obtain ⟨hsr, hsn⟩ := mem_filter.1 hs
  refine ⟨Nat.lt_succ_iff.1 (mem_range.1 hsr), hsn, fun k hk hsk => ?_⟩
  by_contra hnk
  have hkF : k ∈ Fk := mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le hk), hnk⟩
  have := Finset.le_sup (f := id) hkF
  rw [hseq] at this
  simp only [id_eq] at this
  omega

/-- **The pointwise bound** for a failing usable incidence `xy` with first violation
`v = armAt x s` (`s = sOf xy`, `a = r(v)`):
`s9Term ≤ d^{−2a} · [e^{K₁}C_{ε₀}F(v,s) + e^{K₁+C_ρ+ρ}G(v,s)] · Q(x,s)`,
`Q(x,s) = C_p e^{C_ρ} e^{ρs} (∏_{[v,x]} k)² + C₀ d^{−2s}`. -/
lemma a7_fail_pt {d : ℕ} (hd : 2 ≤ d) {a A δ b ε₀ Cp ρ Cρ : ℝ} (ha : 0 < a) (hA : 0 ≤ A)
    (hδ : 0 < δ) (hb : 0 < b) (hε : 0 < ε₀) (hCp : 0 ≤ Cp) (hρ : 0 ≤ ρ) (hCpε : Cp * ε₀ ≤ ρ)
    (_hCρ : 0 ≤ Cρ)
    (hpar : IsBFSForest H X par) {L N : ℕ} (hN : ∀ w, depth H X w < N)
    {Y' Y : Finset V} {u : V → ℝ} (hu : LabelsAdm a X Y' Y u) {I : Finset V}
    (hgeo : ∀ Z : Finset V, Z ⊆ ncEnds H X par L → ∀ (x : V) (k₀ k₁ : ℕ), k₀ ≤ k₁ →
      k₁ ≤ depth H X x →
        ∑ k ∈ Icc k₀ k₁, A * expDistWt H δ (armAt H X par x k) Z ≤ Cρ + ρ * ((k₁ - k₀ : ℕ) : ℝ))
    (hpref : ∀ (r : ℕ) (v : V), Rooted H X v → treeRoot H X par v ∈ Y' → depth H X v ≤ r →
      armSet H X par v ⊆ jSet H (extAct d X u) (crowdSet H X par L) I →
      (∀ w ∈ armSet H X par v, w ≠ v →
        ArmPass H X d par u (crowdSet H X par L) I b ε₀ r w) →
        gArm H X par (pJ H X d u (crowdSet H X par L) I) v ^ 2 ≤
          Cp * ((d : ℝ)⁻¹) ^ (2 * depth H X v) *
            Real.exp (Cp * ε₀ * ∑ w ∈ armSet H X par v,
              expDistWt H (b * Real.log d) w (crowdSet H X par L)))
    (hpin : ∀ w ∈ jSet H (extAct d X u) (crowdSet H X par L) I,
      condOcc H (extAct d X u) (crowdSet H X par L) w I =
        hcOcc H (extAct d X u) (jSet H (extAct d X u) (crowdSet H X par L) I) w)
    {xy : V × V} (hxy : xy ∈ chordPairs H X par)
    (hUs : Usable H X par (jSet H (extAct d X u) (crowdSet H X par L) I) Y' xy)
    (hfail : ¬ ∀ v ∈ armSet H X par xy.1,
      ArmPass H X d par u (crowdSet H X par L) I b ε₀ (depth H X xy.1) v) :
    s9Term H X d par u (pJ H X d u (crowdSet H X par L) I)
        (wStar H X par (jSet H (extAct d X u) (crowdSet H X par L) I)) A δ xy ≤
      ((d : ℝ)⁻¹) ^ (2 * depth H X (armAt H X par xy.1
          (a7_fail_sOf H X d par u (crowdSet H X par L) I b ε₀ xy))) *
        (Real.exp (a7_fail_K1 d A δ b ε₀ Cp) * a7_fail_K ε₀ *
            a7_fail_F H X d par u (crowdSet H X par L) I b
              (armAt H X par xy.1 (a7_fail_sOf H X d par u (crowdSet H X par L) I b ε₀ xy))
              (a7_fail_sOf H X d par u (crowdSet H X par L) I b ε₀ xy) +
          Real.exp (a7_fail_K1 d A δ b ε₀ Cp + Cρ + ρ) *
            a7_fail_G H X par N ρ
              (armAt H X par xy.1 (a7_fail_sOf H X d par u (crowdSet H X par L) I b ε₀ xy))
              (a7_fail_sOf H X d par u (crowdSet H X par L) I b ε₀ xy)) *
        (Cp * Real.exp Cρ * Real.exp (ρ * (a7_fail_sOf H X d par u (crowdSet H X par L) I b ε₀ xy)) *
            a7_fail_prodS H X par (pJ H X d u (crowdSet H X par L) I) xy.1
              (a7_fail_sOf H X d par u (crowdSet H X par L) I b ε₀ xy) ^ 2 +
          a7_fail_C0 d * ((d : ℝ)⁻¹) ^ (2 * a7_fail_sOf H X d par u (crowdSet H X par L) I b ε₀ xy)) := by
  classical
  obtain ⟨x, y⟩ := xy
  obtain ⟨hsr0, hsfail0, hspass0⟩ :=
    a7_fail_sOf_spec (H := H) (X := X) (par := par) d u (crowdSet H X par L) I b ε₀ (x, y) hfail
  generalize a7_fail_sOf H X d par u (crowdSet H X par L) I b ε₀ (x, y) = s at hsr0 hsfail0 hspass0 ⊢
  obtain ⟨hadjxy0, hxR0, hyR0, he0⟩ := a7_fail_chordPair hxy
  obtain ⟨hxJ0, hyJ0, harmJ0, hroot0⟩ := hUs
  set D := crowdSet H X par L with hD
  set act := extAct d X u with hact
  set J := jSet H act D I with hJ
  set p := pJ H X d u D I with hp
  set r := depth H X x with hrdef
  set v := armAt H X par x s with hvdef
  set a := depth H X v with hadef
  set K₁ := a7_fail_K1 d A δ b ε₀ Cp with hK₁def
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hdi0 : 0 ≤ (d : ℝ)⁻¹ := inv_nonneg.2 hd0.le
  -- the incidence
  have hxR : Rooted H X x := hxR0
  have he' : s(x, y) ∈ chords H X par := he0
  have hxJ : x ∈ J := hxJ0
  have hyJ : y ∈ J := hyJ0
  have harmJ : armSet H X par x ⊆ J := harmJ0
  have hroot : treeRoot H X par x ∈ Y' := hroot0
  have hxD : x ∉ D := (a7_fail_mem_jSet.1 hxJ).1
  have hyD : y ∉ D := (a7_fail_mem_jSet.1 hyJ).1
  -- the first violation
  have hsr : s ≤ r := hsr0
  have hsfail : ¬ ArmPass H X d par u D I b ε₀ r v := hsfail0
  have hspass : ∀ k, k ≤ r → s < k → ArmPass H X d par u D I b ε₀ r (armAt H X par x k) := hspass0
  have hvR : Rooted H X v := a7_fail_arm_rooted hpar hxR hsr
  have hadep : a = r - s := a7_fail_arm_depth hpar hxR hsr
  have hra : r = s + a := by omega
  have hvroot : treeRoot H X par v = treeRoot H X par x := a7_fail_treeRoot_arm hpar hxR hsr
  have hvarm : armSet H X par v ⊆ armSet H X par x := a7_fail_armSet_sub hpar hxR hsr
  have hvJ' : armSet H X par v ⊆ J := hvarm.trans harmJ
  have hvpass : ∀ w ∈ armSet H X par v, w ≠ v → ArmPass H X d par u D I b ε₀ r w := by
    intro w hw hwv
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hw
    have hj' : j ≤ a := Nat.lt_succ_iff.1 (mem_range.1 hj)
    have hj0 : j ≠ 0 := by rintro rfl; exact hwv (a7_fail_arm_zero _)
    rw [a7_fail_arm_arm hpar hxR (by omega)]
    exact hspass (s + j) (by omega) (by omega)
  -- activities, occupancies and the root label
  have hact0 : ∀ w, 0 ≤ act w := fun w => (extAct_mem hd ha hu w).1
  have hp01 : ∀ w, 0 ≤ p w ∧ p w ≤ 1 := fun w => a7_fail_hcOcc_mem hact0 J w
  have hroot' : treeRoot H X par x ∈ Y' := hroot
  have hu0 : 0 ≤ u (treeRoot H X par x) := (hu.1 _ hroot').1
  have hu1 : u (treeRoot H X par x) ≤ 1 := by linarith [(hu.1 _ hroot').2]
  -- (1) the summand
  have h1 : s9Term H X d par u p (wStar H X par J) A δ (x, y) ≤
      gArm H X par p x ^ 2 * Real.exp (A * alphaArm H X par δ (wStar H X par J) x y) +
        a7_fail_C0 d * ((d : ℝ)⁻¹) ^ (2 * depth H X x) :=
    a7_fail_s9Term_le (H := H) (X := X) (par := par) hd u p hp01 (wStar H X par J) A δ (x, y) hu0 hu1
  -- (2) the prefix (A7-PREF)
  have hg2v := hpref r v hvR (hvroot ▸ hroot') (by omega) hvJ' hvpass
  -- (3) the factorization of `g_x`
  have hgx : gArm H X par p x = a7_fail_prodS H X par p x s * gArm H X par p v :=
    a7_fail_gArm_split hpar hxR hsr p
  -- (4) the split of `α_x`
  set Z := wStar H X par J \ {x, y} with hZ
  have hZe : Z ⊆ a7_fail_Zset H X par s(x, y) := a7_fail_wStar_sub_Z
  have hDe : D ⊆ a7_fail_Zset H X par s(x, y) := a7_fail_D_sub_Z hxD hyD
  have hZnc : Z ⊆ ncEnds H X par L := sdiff_subset.trans a7_fail_wStar_sub_nc
  have hα := a7_fail_alpha_split hpar hxR hsr δ (wStar H X par J) y
  rw [← hadep] at hα
  have hsuf : A * ∑ k ∈ range (s + 1), expDistWt H δ (armAt H X par x k) Z ≤ Cρ + ρ * s := by
    have := hgeo Z hZnc x 0 s (Nat.zero_le _) hsr
    rw [Nat.sub_zero, ← a7_fail_range_eq_Icc, ← mul_sum] at this
    exact this
  -- (5) the prefix exponent
  set Ψ := ∑ j ∈ range (a + 1), (A * expDistWt H δ (armAt H X par v j) Z +
      Cp * ε₀ * expDistWt H (b * Real.log d) (armAt H X par v j) D) with hΨ
  have hP : Cp * ε₀ * ∑ w ∈ armSet H X par v, expDistWt H (b * Real.log d) w D +
      A * ∑ j ∈ range a, expDistWt H δ (armAt H X par v (j + 1)) Z ≤ Ψ := by
    have e1 : Ψ = A * ∑ j ∈ range (a + 1), expDistWt H δ (armAt H X par v j) Z +
        Cp * ε₀ * ∑ j ∈ range (a + 1), expDistWt H (b * Real.log d) (armAt H X par v j) D := by
      rw [hΨ, sum_add_distrib, mul_sum, mul_sum]
    have e2 : ∑ w ∈ armSet H X par v, expDistWt H (b * Real.log d) w D ≤
        ∑ j ∈ range (a + 1), expDistWt H (b * Real.log d) (armAt H X par v j) D :=
      a7_fail_sum_armSet_le _ (fun w => expDistWt_nonneg H _ w D) v
    have e3 : ∑ j ∈ range a, expDistWt H δ (armAt H X par v (j + 1)) Z ≤
        ∑ j ∈ range (a + 1), expDistWt H δ (armAt H X par v j) Z := by
      rw [sum_range_succ' (fun j => expDistWt H δ (armAt H X par v j) Z)]
      linarith [expDistWt_nonneg H δ (armAt H X par v 0) Z]
    rw [e1]
    have hCe : 0 ≤ Cp * ε₀ := mul_nonneg hCp hε.le
    nlinarith [mul_le_mul_of_nonneg_left e2 hCe, mul_le_mul_of_nonneg_left e3 hA]
  -- (6) the failure indicator and the prefix multiplier
  have hB1 : bPost H X d par u D I v = a7_fail_B1c H X par act D I v := by
    have hvself : v ∈ armSet H X par v := by
      have := a7_fail_mem_armSet (H := H) (X := X) (par := par) (x := v) (k := 0) (Nat.zero_le _)
      rwa [a7_fail_arm_zero] at this
    have hvJ : v ∈ J := hvJ' hvself
    unfold bPost a7_fail_B1c a7_fail_dc pJ
    by_cases hvX : v ∈ X
    · rw [if_pos hvX, if_pos hvX, add_zero, hpin v hvJ]
    · rw [if_neg hvX, if_neg hvX]
      obtain ⟨-, -, -, hpa, -⟩ := a7_fail_parent hpar hvR hvX
      have hpJ : parentOf par v ∈ J := by
        rw [hpa]; exact hvJ' (a7_fail_mem_armSet (a7_fail_depth_pos hvR hvX))
      rw [hpin v hvJ, hpin _ hpJ]
  have hKF : 1 ≤ a7_fail_K ε₀ * a7_fail_F H X d par u D I b v s :=
    a7_fail_fail_F hd hb hε u D I v s r hra hsfail hB1
  have hK0 : 0 ≤ a7_fail_K ε₀ := by unfold a7_fail_K; positivity
  have hpre := a7_fail_prefix hd hA hδ hb hε.le hCp hρ hCpε hpar hN hgeo hxR he' hZe hDe hZnc hsr hK0
    (a7_fail_F_nonneg d par u D I b v s) hKF
  -- (7) assembly
  set Φ := Real.exp K₁ * a7_fail_K ε₀ * a7_fail_F H X d par u D I b v s +
    Real.exp (K₁ + Cρ + ρ) * a7_fail_G H X par N ρ v s with hΦ
  have hΨΦ : Real.exp Ψ ≤ Φ := hpre
  have hΨ1 : 1 ≤ Real.exp Ψ := by
    have : 0 ≤ Ψ := sum_nonneg fun j _ => by
      have := expDistWt_nonneg H δ (armAt H X par v j) Z
      have := expDistWt_nonneg H (b * Real.log d) (armAt H X par v j) D
      have := mul_nonneg hCp hε.le
      positivity
    exact Real.one_le_exp this
  set ps := a7_fail_prodS H X par p x s with hps
  set δa := ((d : ℝ)⁻¹) ^ (2 * a) with hδa
  set δs := ((d : ℝ)⁻¹) ^ (2 * s) with hδs
  have hδa0 : 0 ≤ δa := pow_nonneg hdi0 _
  have hδs0 : 0 ≤ δs := pow_nonneg hdi0 _
  have hδr : ((d : ℝ)⁻¹) ^ (2 * depth H X x) = δa * δs := by
    rw [hδa, hδs, ← pow_add]; congr 1; rw [← hrdef, hra]; ring
  have hexpα : Real.exp (A * alphaArm H X par δ (wStar H X par J) x y) ≤
      Real.exp (Cρ + ρ * s) *
        Real.exp (A * ∑ j ∈ range a, expDistWt H δ (armAt H X par v (j + 1)) Z) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have := mul_le_mul_of_nonneg_left hα hA
    rw [mul_add] at this
    linarith
  have hps2 : 0 ≤ ps ^ 2 := sq_nonneg _
  have hC0 : 0 ≤ a7_fail_C0 d := by unfold a7_fail_C0; positivity
  have hQ0 : 0 ≤ Cp * Real.exp Cρ * Real.exp (ρ * s) * ps ^ 2 + a7_fail_C0 d * δs := by positivity
  have hmain : gArm H X par p x ^ 2 * Real.exp (A * alphaArm H X par δ (wStar H X par J) x y) ≤
      δa * Real.exp Ψ * (Cp * Real.exp Cρ * Real.exp (ρ * s) * ps ^ 2) := by
    rw [hgx, mul_pow]
    have hg2v0 : 0 ≤ gArm H X par p v ^ 2 := sq_nonneg _
    calc ps ^ 2 * gArm H X par p v ^ 2 * Real.exp (A * alphaArm H X par δ (wStar H X par J) x y)
        ≤ ps ^ 2 * (Cp * δa * Real.exp (Cp * ε₀ * ∑ w ∈ armSet H X par v,
              expDistWt H (b * Real.log d) w D)) *
            (Real.exp (Cρ + ρ * s) *
              Real.exp (A * ∑ j ∈ range a, expDistWt H δ (armAt H X par v (j + 1)) Z)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hg2v hps2) hexpα (Real.exp_pos _).le
          exact mul_nonneg hps2 (by positivity)
      _ = δa * Real.exp (Cp * ε₀ * ∑ w ∈ armSet H X par v, expDistWt H (b * Real.log d) w D +
              A * ∑ j ∈ range a, expDistWt H δ (armAt H X par v (j + 1)) Z) *
            (Cp * Real.exp Cρ * Real.exp (ρ * s) * ps ^ 2) := by
          rw [Real.exp_add, Real.exp_add (Cp * ε₀ * _)]; ring
      _ ≤ δa * Real.exp Ψ * (Cp * Real.exp Cρ * Real.exp (ρ * s) * ps ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hP) hδa0
  calc s9Term H X d par u p (wStar H X par J) A δ (x, y)
      ≤ gArm H X par p x ^ 2 * Real.exp (A * alphaArm H X par δ (wStar H X par J) x y) +
          a7_fail_C0 d * ((d : ℝ)⁻¹) ^ (2 * depth H X x) := h1
    _ ≤ δa * Real.exp Ψ * (Cp * Real.exp Cρ * Real.exp (ρ * s) * ps ^ 2) +
          δa * Real.exp Ψ * (a7_fail_C0 d * δs) := by
        rw [hδr]
        refine add_le_add hmain ?_
        have : a7_fail_C0 d * (δa * δs) ≤ a7_fail_C0 d * (δa * δs) * Real.exp Ψ :=
          le_mul_of_one_le_right (by positivity) hΨ1
        linarith
    _ = δa * Real.exp Ψ * (Cp * Real.exp Cρ * Real.exp (ρ * s) * ps ^ 2 + a7_fail_C0 d * δs) := by ring
    _ ≤ δa * Φ * (Cp * Real.exp Cρ * Real.exp (ρ * s) * ps ^ 2 + a7_fail_C0 d * δs) := by
        apply mul_le_mul_of_nonneg_right _ hQ0
        exact mul_le_mul_of_nonneg_left hΨΦ hδa0

end a7_fail_point


/-! ## 12. Counting lemmas -/

section a7_fail_count

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {X : Finset V} {par : V → Option V}

/-- At most `d+1` chord incidences per endpoint: `Σ_{xy∈T} g(x) ≤ (d+1) Σ_{x∈Ds} g(x)`. -/
lemma a7_fail_incid_le {d : ℕ} (hdeg : ∀ v, H.degree v ≤ d + 1) (T : Finset (V × V)) (Ds : Finset V)
    (g : V → ℝ) (hg : ∀ x, 0 ≤ g x) (hT : ∀ xy ∈ T, xy.1 ∈ Ds ∧ H.Adj xy.1 xy.2) :
    ∑ xy ∈ T, g xy.1 ≤ ((d : ℝ) + 1) * ∑ x ∈ Ds, g x := by
  rw [← sum_fiberwise_of_maps_to (g := Prod.fst) (t := Ds) (fun xy hxy => (hT xy hxy).1), mul_sum]
  refine sum_le_sum fun x _ => ?_
  have e1 : ∑ xy ∈ T with xy.1 = x, g xy.1 = ∑ xy ∈ T with xy.1 = x, g x :=
    sum_congr rfl fun xy hxy => by rw [(mem_filter.1 hxy).2]
  rw [e1, sum_const, nsmul_eq_mul]
  have hcard : (#(T.filter (fun xy => xy.1 = x)) : ℝ) ≤ (d : ℝ) + 1 := by
    have h1 : #(T.filter (fun xy => xy.1 = x)) ≤ #(H.neighborFinset x) := by
      refine card_le_card_of_injOn Prod.snd (fun xy hxy => ?_) (fun xy hxy xy' hxy' he => ?_)
      · obtain ⟨hT1, hx⟩ := mem_filter.1 hxy
        rw [mem_coe, SimpleGraph.mem_neighborFinset, ← hx]
        exact (hT xy hT1).2
      · have h1 := (mem_filter.1 hxy).2
        have h2 := (mem_filter.1 hxy').2
        exact Prod.ext (h1.trans h2.symm) he
    rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
    exact_mod_cast h1.trans (hdeg x)
  exact mul_le_mul_of_nonneg_right hcard (hg x)

/-- At most `d+1` children per parent: `Σ_{v∈T} g(v⁻) ≤ (d+1) Σ_w g(w)`. -/
lemma a7_fail_parent_sum_le {d : ℕ} (hdeg : ∀ v, H.degree v ≤ d + 1) (hpar : IsBFSForest H X par)
    (T : Finset V) (hT : ∀ v ∈ T, Rooted H X v ∧ v ∉ X) (g : V → ℝ) (hg : ∀ w, 0 ≤ g w) :
    ∑ v ∈ T, g (parentOf par v) ≤ ((d : ℝ) + 1) * ∑ w, g w := by
  rw [← sum_fiberwise_of_maps_to (g := parentOf par) (t := univ) (fun v _ => mem_univ _), mul_sum]
  refine sum_le_sum fun w _ => ?_
  have e1 : ∑ v ∈ T with parentOf par v = w, g (parentOf par v) =
      ∑ v ∈ T with parentOf par v = w, g w :=
    sum_congr rfl fun v hv => by rw [(mem_filter.1 hv).2]
  rw [e1, sum_const, nsmul_eq_mul]
  have hcard : (#(T.filter (fun v => parentOf par v = w)) : ℝ) ≤ (d : ℝ) + 1 := by
    have h1 : #(T.filter (fun v => parentOf par v = w)) ≤ #(H.neighborFinset w) := by
      refine card_le_card_of_injOn id (fun v hv => ?_) (fun v _ v' _ he => he)
      obtain ⟨hT1, hw⟩ := mem_filter.1 hv
      obtain ⟨hR, hX⟩ := hT v hT1
      obtain ⟨-, hadj, -⟩ := a7_fail_parent hpar hR hX
      rw [mem_coe, SimpleGraph.mem_neighborFinset, ← hw]
      exact hadj.symm
    rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
    exact_mod_cast h1.trans (hdeg w)
  exact mul_le_mul_of_nonneg_right hcard (hg w)

/-- `min(αX, βY) ≤ (α+β) min(X, Y)` for nonnegative reals. -/
lemma a7_fail_min_le {α β x y : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    min (α * x) (β * y) ≤ (α + β) * min x y := by
  rcases le_total x y with h | h
  · rw [min_eq_left h]
    calc min (α * x) (β * y) ≤ α * x := min_le_left _ _
      _ ≤ (α + β) * x := by nlinarith
  · rw [min_eq_right h]
    calc min (α * x) (β * y) ≤ β * y := min_le_right _ _
      _ ≤ (α + β) * y := by nlinarith

/-- `w_v ≤ C_w w_{v⁻}`, `C_w = 2^{16} + d^{4b}` (bounded ratios on parent-child edges). -/
lemma a7_fail_w4_parent {d : ℕ} (hd : 2 ≤ d) {b : ℝ} (hb : 0 < b) (hpar : IsBFSForest H X par)
    (D Y' : Finset V) {v : V} (hv : Rooted H X v) (hvX : v ∉ X) (hvY : treeRoot H X par v ∈ Y') :
    w4 H X d par D Y' b v ≤ (2 ^ 16 + (d : ℝ) ^ (4 * b)) * w4 H X d par D Y' b (parentOf par v) := by
  classical
  obtain ⟨hpv, hadj, hdep, harm, hpR⟩ := a7_fail_parent hpar hv hvX
  set w := parentOf par v with hw
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hd0 : (0 : ℝ) < d := by linarith
  have hdi0 : 0 ≤ (d : ℝ)⁻¹ := inv_nonneg.2 hd0.le
  have hdi1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hd1
  have hwroot : treeRoot H X par w = treeRoot H X par v := by
    rw [harm]; exact a7_fail_treeRoot_arm hpar hv (a7_fail_depth_pos hv hvX)
  have hwY : Rooted H X w ∧ treeRoot H X par w ∈ Y' := ⟨hpR, hwroot ▸ hvY⟩
  have hvY' : Rooted H X v ∧ treeRoot H X par v ∈ Y' := ⟨hv, hvY⟩
  set a' := depth H X w with ha'
  have hav : depth H X v = a' + 1 := hdep.symm
  have hδ : ((d : ℝ)⁻¹) ^ (2 * depth H X v) ≤ ((d : ℝ)⁻¹) ^ (2 * a') :=
    pow_le_pow_of_le_one hdi0 hdi1 (by omega)
  have hpoly : (1 + (depth H X v : ℝ)) ^ (4 * armsU) ≤ 2 ^ 16 * (1 + (a' : ℝ)) ^ (4 * armsU) := by
    rw [hav, show 4 * armsU = 16 by rfl]; push_cast
    have : (1 + ((a' : ℝ) + 1)) ≤ 2 * (1 + a') := by
      have := (Nat.cast_nonneg a' : (0 : ℝ) ≤ a'); linarith
    calc (1 + ((a' : ℝ) + 1)) ^ 16 ≤ (2 * (1 + a')) ^ 16 := pow_le_pow_left₀ (by positivity) this 16
      _ = 2 ^ 16 * (1 + (a' : ℝ)) ^ 16 := by rw [mul_pow]
  have hdb0 : 0 ≤ (d : ℝ) ^ (4 * b) := Real.rpow_nonneg hd0.le _
  have hP0 : 0 ≤ (1 + (a' : ℝ)) ^ (4 * armsU) := by positivity
  have hCw : (2 : ℝ) ^ 16 ≤ 2 ^ 16 + (d : ℝ) ^ (4 * b) := by linarith
  -- the factor
  have hWt : a7_fail_Wt H X d D b v ≤ (2 ^ 16 + (d : ℝ) ^ (4 * b)) * a7_fail_Wt H X d D b w := by
    unfold a7_fail_Wt
    have hvw := a7_fail_setEDist_adj (B := D) hadj
    have hwv := a7_fail_setEDist_adj (B := D) hadj.symm
    by_cases hwt : setEDist H w D = ⊤
    · have hvt : setEDist H v D = ⊤ := by
        by_contra h
        have h1 : setEDist H v D + 1 ≠ ⊤ := by simpa using h
        exact (ne_top_of_le_ne_top h1 hwv) hwt
      rw [if_pos hvt, if_pos hwt, ← ha']
      calc (1 + (depth H X v : ℝ)) ^ (4 * armsU) ≤ 2 ^ 16 * (1 + (a' : ℝ)) ^ (4 * armsU) := hpoly
        _ ≤ _ := mul_le_mul_of_nonneg_right hCw hP0
    · have hvt : setEDist H v D ≠ ⊤ := ne_top_of_le_ne_top (by simpa using hwt) hvw
      rw [if_neg hvt, if_neg hwt, ← ha']
      set n := (setEDist H v D).toNat
      set n' := (setEDist H w D).toNat
      have hnn : n ≤ n' + 1 := by
        have h1 : setEDist H v D ≤ ((n' + 1 : ℕ) : ℕ∞) := by
          rw [Nat.cast_add, ENat.natCast_toNat hwt]; simpa using hvw
        exact ENat.toNat_le_of_le_natCast h1
      have hrp : (d : ℝ) ^ (4 * b * (n : ℝ)) ≤ (d : ℝ) ^ (4 * b) * (d : ℝ) ^ (4 * b * (n' : ℝ)) := by
        rw [← Real.rpow_add hd0]
        apply Real.rpow_le_rpow_of_exponent_le hd1
        have : (n : ℝ) ≤ n' + 1 := by exact_mod_cast hnn
        nlinarith
      calc min ((1 + (depth H X v : ℝ)) ^ (4 * armsU)) ((d : ℝ) ^ (4 * b * (n : ℝ)))
          ≤ min (2 ^ 16 * (1 + (a' : ℝ)) ^ (4 * armsU))
              ((d : ℝ) ^ (4 * b) * (d : ℝ) ^ (4 * b * (n' : ℝ))) := min_le_min hpoly hrp
        _ ≤ (2 ^ 16 + (d : ℝ) ^ (4 * b)) *
              min ((1 + (a' : ℝ)) ^ (4 * armsU)) ((d : ℝ) ^ (4 * b * (n' : ℝ))) :=
            a7_fail_min_le (by positivity) hdb0 hP0 (Real.rpow_nonneg hd0.le _)
  have hWt0 := a7_fail_Wt_nonneg (H := H) (X := X) d D b w
  have hw4v : w4 H X d par D Y' b v = ((d : ℝ)⁻¹) ^ (2 * depth H X v) * a7_fail_Wt H X d D b v := by
    unfold w4 a7_fail_Wt; rw [if_pos hvY']
  have hw4w : w4 H X d par D Y' b w = ((d : ℝ)⁻¹) ^ (2 * a') * a7_fail_Wt H X d D b w := by
    unfold w4 a7_fail_Wt; rw [if_pos hwY]
  rw [hw4v, hw4w]
  have hWv0 := a7_fail_Wt_nonneg (H := H) (X := X) d D b v
  calc ((d : ℝ)⁻¹) ^ (2 * depth H X v) * a7_fail_Wt H X d D b v
      ≤ ((d : ℝ)⁻¹) ^ (2 * a') * ((2 ^ 16 + (d : ℝ) ^ (4 * b)) * a7_fail_Wt H X d D b w) :=
        mul_le_mul hδ hWt hWv0 (pow_nonneg hdi0 _)
    _ = _ := by ring

end a7_fail_count


/-! ## 13. The first case summed: `s3Sum` and `s4Sum` (arms.md:156 "apply (A3) and (A4)") -/

section a7_fail_sumF

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {X : Finset V} {par : V → Option V}

open Classical in
/-- `Σ_v Σ_s d^{−2a} e^{−c₂s} F(v,s) ≤ S₂₄ s3Sum + S₁₆ Σ_v w_v B_1(v)^4`. -/
lemma a7_fail_sumF {d : ℕ} {c₂ : ℝ} (hc₂ : 0 < c₂) (u : V → ℝ) (D I Y' : Finset V) (b : ℝ) (N : ℕ) :
    ∑ v ∈ univ.filter (fun v => Rooted H X v ∧ treeRoot H X par v ∈ Y'), ∑ s ∈ range N,
        ((d : ℝ)⁻¹) ^ (2 * depth H X v) * Real.exp (-c₂ * s) * a7_fail_F H X d par u D I b v s ≤
      a7_fail_ser 24 c₂ * s3Sum H X d par u Y' +
        a7_fail_ser 16 c₂ * ∑ v ∈ univ.filter (fun v => Rooted H X v ∧ treeRoot H X par v ∈ Y'),
          w4 H X d par D Y' b v * a7_fail_B1c H X par (extAct d X u) D I v ^ 4 := by
  have hdi0 : 0 ≤ (d : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have hS3 : s3Sum H X d par u Y' = ∑ v ∈ univ.filter (fun v => Rooted H X v ∧
      treeRoot H X par v ∈ Y'), ((d : ℝ)⁻¹) ^ (2 * depth H X v) *
        ((1 + (depth H X v : ℝ)) ^ (armsU * armsJ) * bStat H X d par u v ^ armsJ) := by
    unfold s3Sum
    exact sum_congr rfl fun v _ => by ring
  have hS4 : ∑ v ∈ univ.filter (fun v => Rooted H X v ∧ treeRoot H X par v ∈ Y'),
        w4 H X d par D Y' b v * a7_fail_B1c H X par (extAct d X u) D I v ^ 4 =
      ∑ v ∈ univ.filter (fun v => Rooted H X v ∧ treeRoot H X par v ∈ Y'),
        ((d : ℝ)⁻¹) ^ (2 * depth H X v) *
          (a7_fail_Wt H X d D b v * a7_fail_B1c H X par (extAct d X u) D I v ^ 4) := by
    refine sum_congr rfl fun v hv => ?_
    have hv' := (mem_filter.1 hv).2
    unfold w4 a7_fail_Wt
    rw [if_pos hv']; ring
  rw [hS3, hS4, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  set X₁ := ((d : ℝ)⁻¹) ^ (2 * depth H X v) *
    ((1 + (depth H X v : ℝ)) ^ (armsU * armsJ) * bStat H X d par u v ^ armsJ)
  set X₂ := ((d : ℝ)⁻¹) ^ (2 * depth H X v) *
    (a7_fail_Wt H X d D b v * a7_fail_B1c H X par (extAct d X u) D I v ^ 4)
  have hX₁ : 0 ≤ X₁ := by
    have := a7_fail_bStat_nonneg (H := H) (X := X) d par u v
    positivity
  have hX₂ : 0 ≤ X₂ := by
    have := a7_fail_Wt_nonneg (H := H) (X := X) d D b v
    have := a7_fail_B1c_nonneg (H := H) (X := X) par (extAct d X u) D I v
    positivity
  have e1 : ∑ s ∈ range N, ((d : ℝ)⁻¹) ^ (2 * depth H X v) * Real.exp (-c₂ * s) *
        a7_fail_F H X d par u D I b v s =
      X₁ * ∑ s ∈ range N, (1 + (s : ℝ)) ^ 24 * Real.exp (-c₂ * s) +
        X₂ * ∑ s ∈ range N, (1 + (s : ℝ)) ^ 16 * Real.exp (-c₂ * s) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    unfold a7_fail_F
    simp only [X₁, X₂, armsU, armsJ]
    ring
  rw [e1]
  have h1 := a7_fail_ser_le 24 hc₂ (range N)
  have h2 := a7_fail_ser_le 16 hc₂ (range N)
  nlinarith [mul_le_mul_of_nonneg_left h1 hX₁, mul_le_mul_of_nonneg_left h2 hX₂]

open Classical in
/-- `Σ_v w_v B_1(v)^4 ≤ (8 + 8C_w(d+1)) s4Sum` (`B_1^4 ≤ 8(Δ(v)^4+Δ(v⁻)^4)`, `w_v ≤ C_w w_{v⁻}`,
at most `d+1` children). -/
lemma a7_fail_sumB1 {d : ℕ} (hd : 2 ≤ d) {b : ℝ} (hb : 0 < b) (hdeg : ∀ v, H.degree v ≤ d + 1)
    (hpar : IsBFSForest H X par) (u : V → ℝ) (D I Y' : Finset V) :
    ∑ v ∈ univ.filter (fun v => Rooted H X v ∧ treeRoot H X par v ∈ Y'),
        w4 H X d par D Y' b v * a7_fail_B1c H X par (extAct d X u) D I v ^ 4 ≤
      (8 + 8 * (2 ^ 16 + (d : ℝ) ^ (4 * b)) * ((d : ℝ) + 1)) * s4Sum H X d par u D Y' b I := by
  classical
  set act := extAct d X u
  set Vact := univ.filter (fun v => Rooted H X v ∧ treeRoot H X par v ∈ Y') with hVact
  set Cw := (2 : ℝ) ^ 16 + (d : ℝ) ^ (4 * b) with hCw
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hCw0 : 0 ≤ Cw := by positivity
  have hw0 : ∀ v, 0 ≤ w4 H X d par D Y' b v := fun v => w4_nonneg H X d par D Y' b v
  set g : V → ℝ := fun w => w4 H X d par D Y' b w * a7_fail_dc H act D I w ^ 4 with hg
  have hg0 : ∀ w, 0 ≤ g w := fun w => mul_nonneg (hw0 w) (by unfold a7_fail_dc; positivity)
  have hs4 : s4Sum H X d par u D Y' b I = ∑ w, g w := rfl
  have hstep : ∀ v ∈ Vact, w4 H X d par D Y' b v * a7_fail_B1c H X par act D I v ^ 4 ≤
      8 * g v + 8 * (if v ∈ X then 0 else Cw * g (parentOf par v)) := by
    intro v hv
    obtain ⟨hvR, hvY⟩ := (mem_filter.1 hv).2
    have hdc0 : 0 ≤ a7_fail_dc H act D I v := by unfold a7_fail_dc; positivity
    have hdcp0 : 0 ≤ a7_fail_dc H act D I (parentOf par v) := by unfold a7_fail_dc; positivity
    unfold a7_fail_B1c
    by_cases hvX : v ∈ X
    · rw [if_pos hvX, if_pos hvX, add_zero, mul_zero, add_zero]
      have : a7_fail_dc H act D I v ^ 4 ≤ 8 * a7_fail_dc H act D I v ^ 4 := by
        have := pow_nonneg hdc0 4; linarith
      calc w4 H X d par D Y' b v * a7_fail_dc H act D I v ^ 4
          ≤ w4 H X d par D Y' b v * (8 * a7_fail_dc H act D I v ^ 4) :=
            mul_le_mul_of_nonneg_left this (hw0 v)
        _ = 8 * g v := by simp only [hg]; ring
    · rw [if_neg hvX, if_neg hvX]
      have h4 := a7_fail_pow4 hdc0 hdcp0
      have hwp := a7_fail_w4_parent hd hb hpar D Y' hvR hvX hvY
      have hpp : 0 ≤ a7_fail_dc H act D I (parentOf par v) ^ 4 := pow_nonneg hdcp0 4
      calc w4 H X d par D Y' b v * (a7_fail_dc H act D I v + a7_fail_dc H act D I (parentOf par v)) ^ 4
          ≤ w4 H X d par D Y' b v * (8 * (a7_fail_dc H act D I v ^ 4 +
              a7_fail_dc H act D I (parentOf par v) ^ 4)) := mul_le_mul_of_nonneg_left h4 (hw0 v)
        _ = 8 * g v + 8 * (w4 H X d par D Y' b v * a7_fail_dc H act D I (parentOf par v) ^ 4) := by
            simp only [hg]; ring
        _ ≤ 8 * g v + 8 * (Cw * w4 H X d par D Y' b (parentOf par v) *
              a7_fail_dc H act D I (parentOf par v) ^ 4) := by
            have := mul_le_mul_of_nonneg_right hwp hpp
            linarith
        _ = 8 * g v + 8 * (Cw * g (parentOf par v)) := by simp only [hg]; ring
  calc ∑ v ∈ Vact, w4 H X d par D Y' b v * a7_fail_B1c H X par act D I v ^ 4
      ≤ ∑ v ∈ Vact, (8 * g v + 8 * (if v ∈ X then 0 else Cw * g (parentOf par v))) :=
        sum_le_sum hstep
    _ = 8 * ∑ v ∈ Vact, g v + 8 * Cw * ∑ v ∈ Vact.filter (fun v => v ∉ X), g (parentOf par v) := by
        have e : ∑ v ∈ Vact, (if v ∈ X then 0 else Cw * g (parentOf par v)) =
            Cw * ∑ v ∈ Vact.filter (fun v => v ∉ X), g (parentOf par v) := by
          rw [mul_sum, Finset.sum_filter (p := fun v => v ∉ X)]
          exact sum_congr rfl fun v _ => by split_ifs <;> simp_all
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, e]; ring
    _ ≤ 8 * ∑ w, g w + 8 * Cw * (((d : ℝ) + 1) * ∑ w, g w) := by
        refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num))
          (mul_le_mul_of_nonneg_left ?_ (by positivity))
        · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun w _ _ => hg0 w
        · refine a7_fail_parent_sum_le hdeg hpar _ (fun v hv => ?_) g hg0
          obtain ⟨hv1, hv2⟩ := mem_filter.1 hv
          exact ⟨(mem_filter.1 hv1).2.1, hv2⟩
    _ = (8 + 8 * Cw * ((d : ℝ) + 1)) * s4Sum H X d par u D Y' b I := by rw [hs4]; ring

end a7_fail_sumF


/-! ## 14. The second case summed (arms.md:144–150 "these terms cost `CZ` by (S2)") -/

section a7_fail_sumG

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {X : Finset V} {par : V → Option V}

/-- The scalar bound behind the convergence of the second-case double sum: for `6l < k` and
`ρ ≤ (log d)/8`, `e^{2ρk} d^{3l} d^{−k} (s+k+l) ≤ 2(1+s)(1+k) e^{−(log d/4) k}`. -/
lemma a7_fail_termG {d : ℕ} (hd : 2 ≤ d) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρd : ρ ≤ Real.log d / 8)
    {s k l : ℕ} (hkl : 6 * l < k) :
    Real.exp (2 * ρ * k) * ((d : ℝ) ^ (3 * l) * ((d : ℝ)⁻¹) ^ k) * ((s + k + l : ℕ) : ℝ) ≤
      2 * ((1 + (s : ℝ)) * ((1 + (k : ℝ)) * Real.exp (-(Real.log d / 4) * k))) := by
  have hd0 : 0 < d := by omega
  have hlog : 0 < Real.log d := Real.log_pos (by exact_mod_cast (show 1 < d by omega))
  rw [a7_fail_d_pow hd0, a7_fail_dinv_pow hd0, ← Real.exp_add, ← Real.exp_add]
  have hk : (6 * l : ℝ) ≤ k := by exact_mod_cast hkl.le
  have hexp : Real.exp (2 * ρ * k + (Real.log d * ((3 * l : ℕ) : ℝ) + -Real.log d * k)) ≤
      Real.exp (-(Real.log d / 4) * k) := by
    apply Real.exp_le_exp.2
    push_cast
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have hlin : ((s + k + l : ℕ) : ℝ) ≤ 2 * ((1 + (s : ℝ)) * (1 + (k : ℝ))) := by
    push_cast
    have : (l : ℝ) ≤ k := by exact_mod_cast (show l ≤ k by omega)
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have hE0 : 0 ≤ Real.exp (-(Real.log d / 4) * k) := (Real.exp_pos _).le
  calc Real.exp (2 * ρ * k + (Real.log d * ((3 * l : ℕ) : ℝ) + -Real.log d * k)) *
        ((s + k + l : ℕ) : ℝ)
      ≤ Real.exp (-(Real.log d / 4) * k) * (2 * ((1 + (s : ℝ)) * (1 + (k : ℝ)))) :=
        mul_le_mul hexp hlin (Nat.cast_nonneg _) hE0
    _ = _ := by ring

open Classical in
/-- **The second case summed**: `Σ_v Σ_s d^{−2a} e^{−c₂s} G(v,s) ≤ 2 C_g S₁(c₂) S₂(log d/4) M`, by
[GEO-CNT] at `F` = the chords crowded at scale `s+k+l`, `W_h ≤ hM`, and `l < k/6`. -/
lemma a7_fail_sumG {d : ℕ} (hd : 2 ≤ d) {ρ c₂ Cg M : ℝ} (hρ : 0 ≤ ρ) (hρd : ρ ≤ Real.log d / 8)
    (hc₂ : 0 < c₂) (hCg : 0 ≤ Cg) (hM0 : 0 ≤ M)
    (hcnt : ∀ F : Finset (Sym2 V), F ⊆ chords H X par → ∀ k l : ℕ,
      ∑ v ∈ univ.filter (fun v => Rooted H X v ∧ k ≤ depth H X v ∧
          ∃ f ∈ F, ∃ z ∈ f, H.edist (armAt H X par v k) z ≤ (l : ℕ∞)),
        ((d : ℝ)⁻¹) ^ (2 * depth H X v) ≤
      Cg * (d : ℝ) ^ (3 * l) * ((d : ℝ)⁻¹) ^ k * ∑ f ∈ F, ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X f))
    (hM : ∀ h : ℕ, 1 ≤ h → crowdW H X d par h ≤ h * M) (Y' : Finset V) (N : ℕ) :
    ∑ v ∈ univ.filter (fun v => Rooted H X v ∧ treeRoot H X par v ∈ Y'), ∑ s ∈ range N,
        ((d : ℝ)⁻¹) ^ (2 * depth H X v) * Real.exp (-c₂ * s) * a7_fail_G H X par N ρ v s ≤
      2 * Cg * a7_fail_ser 1 c₂ * a7_fail_ser 2 (Real.log d / 4) * M := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hdi0 : 0 ≤ (d : ℝ)⁻¹ := inv_nonneg.2 hd0.le
  have hlog : 0 < Real.log d := Real.log_pos (by exact_mod_cast (show 1 < d by omega))
  set Vact := univ.filter (fun v => Rooted H X v ∧ treeRoot H X par v ∈ Y') with hVact
  set As : ℕ → ℝ := fun s => (1 + (s : ℝ)) * Real.exp (-c₂ * s) with hAs
  set Bk : ℕ → ℝ := fun k => (1 + (k : ℝ)) * Real.exp (-(Real.log d / 4) * k) with hBk
  have hAs0 : ∀ s, 0 ≤ As s := fun s => by simp only [hAs]; positivity
  have hBk0 : ∀ k, 0 ≤ Bk k := fun k => by simp only [hBk]; positivity
  -- (1) the count at fixed `(s, k, l)`
  have hcount : ∀ s k l : ℕ, 6 * l < k →
      ∑ v ∈ Vact, (if a7_fail_Gp H X par v k l s then ((d : ℝ)⁻¹) ^ (2 * depth H X v) else 0) ≤
        Cg * ((d : ℝ) ^ (3 * l) * ((d : ℝ)⁻¹) ^ k) * ((s + k + l : ℕ) : ℝ) * M := by
    intro s k l hkl
    have hF : a7_fail_Fset H X par (s + k + l) ⊆ chords H X par := filter_subset _ _
    have hc := hcnt _ hF k l
    have hcw : ∑ f ∈ a7_fail_Fset H X par (s + k + l), ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X f) =
        crowdW H X d par (s + k + l) := by
      unfold a7_fail_Fset crowdW
      rw [sum_filter]
    have hMh := hM (s + k + l) (by omega)
    rw [hcw] at hc
    rw [← sum_filter]
    calc ∑ v ∈ Vact.filter (fun v => a7_fail_Gp H X par v k l s), ((d : ℝ)⁻¹) ^ (2 * depth H X v)
        ≤ ∑ v ∈ univ.filter (fun v => Rooted H X v ∧ k ≤ depth H X v ∧
            ∃ f ∈ a7_fail_Fset H X par (s + k + l), ∃ z ∈ f,
              H.edist (armAt H X par v k) z ≤ (l : ℕ∞)), ((d : ℝ)⁻¹) ^ (2 * depth H X v) := by
          refine sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) fun v _ _ => pow_nonneg hdi0 _
          obtain ⟨-, hG⟩ := mem_filter.1 hv
          exact mem_filter.2 ⟨mem_univ _, hG⟩
      _ ≤ Cg * (d : ℝ) ^ (3 * l) * ((d : ℝ)⁻¹) ^ k * crowdW H X d par (s + k + l) := hc
      _ ≤ Cg * (d : ℝ) ^ (3 * l) * ((d : ℝ)⁻¹) ^ k * (((s + k + l : ℕ) : ℝ) * M) :=
          mul_le_mul_of_nonneg_left hMh (by positivity)
      _ = _ := by ring
  -- (2) the bound at fixed `(s, (k, l))`
  have hterm : ∀ s : ℕ, ∀ kl : ℕ × ℕ,
      ∑ v ∈ Vact, ((d : ℝ)⁻¹) ^ (2 * depth H X v) * Real.exp (-c₂ * s) *
          (if 6 * kl.2 < kl.1 ∧ a7_fail_Gp H X par v kl.1 kl.2 s then Real.exp (2 * ρ * kl.1) else 0) ≤
        if 6 * kl.2 < kl.1 then 2 * Cg * M * (As s * Bk kl.1) else 0 := by
    intro s kl
    obtain ⟨k, l⟩ := kl
    by_cases h6 : 6 * l < k
    · simp only [h6, true_and, if_true]
      have e1 : ∑ v ∈ Vact, ((d : ℝ)⁻¹) ^ (2 * depth H X v) * Real.exp (-c₂ * s) *
            (if a7_fail_Gp H X par v k l s then Real.exp (2 * ρ * k) else 0) =
          Real.exp (-c₂ * s) * Real.exp (2 * ρ * k) *
            ∑ v ∈ Vact, (if a7_fail_Gp H X par v k l s then ((d : ℝ)⁻¹) ^ (2 * depth H X v) else 0) := by
        rw [mul_sum]
        exact sum_congr rfl fun v _ => by split_ifs <;> ring
      rw [e1]
      have ht := a7_fail_termG hd hρ hρd (s := s) h6
      calc Real.exp (-c₂ * s) * Real.exp (2 * ρ * k) *
            ∑ v ∈ Vact, (if a7_fail_Gp H X par v k l s then ((d : ℝ)⁻¹) ^ (2 * depth H X v) else 0)
          ≤ Real.exp (-c₂ * s) * Real.exp (2 * ρ * k) *
              (Cg * ((d : ℝ) ^ (3 * l) * ((d : ℝ)⁻¹) ^ k) * ((s + k + l : ℕ) : ℝ) * M) :=
            mul_le_mul_of_nonneg_left (hcount s k l h6) (by positivity)
        _ = Real.exp (-c₂ * s) * Cg * M * (Real.exp (2 * ρ * k) *
              ((d : ℝ) ^ (3 * l) * ((d : ℝ)⁻¹) ^ k) * ((s + k + l : ℕ) : ℝ)) := by ring
        _ ≤ Real.exp (-c₂ * s) * Cg * M *
              (2 * ((1 + (s : ℝ)) * ((1 + (k : ℝ)) * Real.exp (-(Real.log d / 4) * k)))) :=
            mul_le_mul_of_nonneg_left ht (by positivity)
        _ = 2 * Cg * M * (As s * Bk k) := by simp only [hAs, hBk]; ring
    · simp only [h6, false_and, if_false, mul_zero, sum_const_zero, le_refl]
  -- (3) the `l`-count
  have hlcount : ∀ s k : ℕ, ∑ l ∈ range N,
      (if 6 * l < k then 2 * Cg * M * (As s * Bk k) else 0) ≤
        (k + 1 : ℝ) * (2 * Cg * M * (As s * Bk k)) := by
    intro s k
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by have := hAs0 s; have := hBk0 k; positivity)
    have : #((range N).filter (fun l => 6 * l < k)) ≤ #(range (k + 1)) := by
      refine card_le_card fun l hl => ?_
      have := (mem_filter.1 hl).2
      exact mem_range.2 (by omega)
    rw [card_range] at this
    exact_mod_cast this
  -- (4) assembly
  have hS1 := a7_fail_ser_le 1 hc₂ (range N)
  have hS2 := a7_fail_ser_le 2 (show 0 < Real.log d / 4 by positivity) (range N)
  calc ∑ v ∈ Vact, ∑ s ∈ range N,
        ((d : ℝ)⁻¹) ^ (2 * depth H X v) * Real.exp (-c₂ * s) * a7_fail_G H X par N ρ v s
      = ∑ s ∈ range N, ∑ kl ∈ range N ×ˢ range N, ∑ v ∈ Vact,
          ((d : ℝ)⁻¹) ^ (2 * depth H X v) * Real.exp (-c₂ * s) *
            (if 6 * kl.2 < kl.1 ∧ a7_fail_Gp H X par v kl.1 kl.2 s then
              Real.exp (2 * ρ * kl.1) else 0) := by
        unfold a7_fail_G
        simp_rw [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun s _ => sum_comm
    _ ≤ ∑ s ∈ range N, ∑ kl ∈ range N ×ˢ range N,
          (if 6 * kl.2 < kl.1 then 2 * Cg * M * (As s * Bk kl.1) else 0) :=
        sum_le_sum fun s _ => sum_le_sum fun kl _ => hterm s kl
    _ = ∑ s ∈ range N, ∑ k ∈ range N, ∑ l ∈ range N,
          (if 6 * l < k then 2 * Cg * M * (As s * Bk k) else 0) := by
        refine sum_congr rfl fun s _ => ?_
        rw [sum_product]
    _ ≤ ∑ s ∈ range N, ∑ k ∈ range N, (k + 1 : ℝ) * (2 * Cg * M * (As s * Bk k)) :=
        sum_le_sum fun s _ => sum_le_sum fun k _ => hlcount s k
    _ = 2 * Cg * M * ((∑ s ∈ range N, As s) *
          ∑ k ∈ range N, (1 + (k : ℝ)) ^ 2 * Real.exp (-(Real.log d / 4) * k)) := by
        rw [sum_mul_sum, mul_sum]
        refine sum_congr rfl fun s _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun k _ => ?_
        simp only [hBk]; ring
    _ ≤ 2 * Cg * M * (a7_fail_ser 1 c₂ * a7_fail_ser 2 (Real.log d / 4)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hA : ∑ s ∈ range N, As s ≤ a7_fail_ser 1 c₂ := by
          simpa [hAs, pow_one] using hS1
        exact mul_le_mul hA hS2 (sum_nonneg fun k _ => by positivity) (a7_fail_ser_nonneg 1 c₂)
    _ = _ := by ring

end a7_fail_sumG


/-! ## 15. The suffix: all descendants at offset `s` (arms.md:134 "The squared products from `v`
to possible `x`'s sum to `Ce^{−cs}` by (A5), including also the nominal products by counting
descendants") -/

section a7_fail_sumQ

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {X : Finset V} {par : V → Option V}

open Classical in
/-- `Σ_{x ⪰ v, r(x)=r(v)+s} Q(x,s) ≤ K₂ e^{−c₂ s}` with `K₂ = C_q C₅ + C₀(d+1)`. -/
lemma a7_fail_sumQ {d : ℕ} (hd : 2 ≤ d) {ρ c c₂ C5 Cq : ℝ} (hρc : ρ ≤ c / 2) (hc₂c : c₂ ≤ c / 2)
    (hc₂d : c₂ ≤ Real.log d) (hCq : 0 ≤ Cq) (hC5 : 0 ≤ C5) (p : V → ℝ) (v : V) (s : ℕ)
    (hA5 : descSq H X par p v s ≤ C5 * Real.exp (-c * s))
    (hdesc : ((univ.filter (fun x => Rooted H X x ∧ depth H X x = depth H X v + s ∧
        armAt H X par x s = v)).card : ℝ) ≤ ((d : ℝ) + 1) * (d : ℝ) ^ s) :
    ∑ x ∈ univ.filter (fun x => Rooted H X x ∧ depth H X x = depth H X v + s ∧
        armAt H X par x s = v),
      (Cq * Real.exp (ρ * s) * a7_fail_prodS H X par p x s ^ 2 + a7_fail_C0 d * ((d : ℝ)⁻¹) ^ (2 * s)) ≤
      (Cq * C5 + a7_fail_C0 d * ((d : ℝ) + 1)) * Real.exp (-c₂ * s) := by
  have hd0 : 0 < d := by omega
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
  have hdi0 : 0 ≤ (d : ℝ)⁻¹ := inv_nonneg.2 hdr.le
  have hC0 : 0 ≤ a7_fail_C0 d := by unfold a7_fail_C0; positivity
  set Ds := univ.filter (fun x => Rooted H X x ∧ depth H X x = depth H X v + s ∧
      armAt H X par x s = v) with hDs
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  -- the squared products
  have h1 : ∑ x ∈ Ds, a7_fail_prodS H X par p x s ^ 2 ≤ descSq H X par p v s := by
    unfold descSq
    refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => sq_nonneg _
    obtain ⟨-, -, h2, h3⟩ := mem_filter.1 hx
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨h2, h3⟩
  have h2 : Cq * Real.exp (ρ * s) * ∑ x ∈ Ds, a7_fail_prodS H X par p x s ^ 2 ≤
      Cq * C5 * Real.exp (-c₂ * s) := by
    calc Cq * Real.exp (ρ * s) * ∑ x ∈ Ds, a7_fail_prodS H X par p x s ^ 2
        ≤ Cq * Real.exp (ρ * s) * (C5 * Real.exp (-c * s)) :=
          mul_le_mul_of_nonneg_left (h1.trans hA5) (by positivity)
      _ = Cq * C5 * Real.exp (ρ * s + -c * s) := by rw [Real.exp_add]; ring
      _ ≤ Cq * C5 * Real.exp (-c₂ * s) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hCq hC5)
          apply Real.exp_le_exp.2
          nlinarith
  -- the nominal products
  have h3 : (Ds.card : ℝ) * (a7_fail_C0 d * ((d : ℝ)⁻¹) ^ (2 * s)) ≤
      a7_fail_C0 d * ((d : ℝ) + 1) * Real.exp (-c₂ * s) := by
    have e1 : ((d : ℝ)⁻¹) ^ (2 * s) * (d : ℝ) ^ s = ((d : ℝ)⁻¹) ^ s := by
      rw [pow_mul, ← mul_pow, show ((d : ℝ)⁻¹) ^ 2 * d = (d : ℝ)⁻¹ by field_simp]
    have e2 : ((d : ℝ)⁻¹) ^ s ≤ Real.exp (-c₂ * s) := by
      rw [a7_fail_dinv_pow hd0]
      apply Real.exp_le_exp.2
      nlinarith
    calc (Ds.card : ℝ) * (a7_fail_C0 d * ((d : ℝ)⁻¹) ^ (2 * s))
        ≤ ((d : ℝ) + 1) * (d : ℝ) ^ s * (a7_fail_C0 d * ((d : ℝ)⁻¹) ^ (2 * s)) :=
          mul_le_mul_of_nonneg_right hdesc (by positivity)
      _ = a7_fail_C0 d * ((d : ℝ) + 1) * (((d : ℝ)⁻¹) ^ (2 * s) * (d : ℝ) ^ s) := by ring
      _ ≤ a7_fail_C0 d * ((d : ℝ) + 1) * Real.exp (-c₂ * s) := by
          rw [e1]; exact mul_le_mul_of_nonneg_left e2 (by positivity)
  calc Cq * Real.exp (ρ * s) * ∑ x ∈ Ds, a7_fail_prodS H X par p x s ^ 2 +
        (Ds.card : ℝ) * (a7_fail_C0 d * ((d : ℝ)⁻¹) ^ (2 * s))
      ≤ Cq * C5 * Real.exp (-c₂ * s) + a7_fail_C0 d * ((d : ℝ) + 1) * Real.exp (-c₂ * s) :=
        add_le_add h2 h3
    _ = _ := by ring

end a7_fail_sumQ


/-! ## 16. The final constants and the assembly at one graph -/

/-- `c₂ = min(c/2, log d)`: the decay rate of the suffix sums. -/
def a7_fail_c2 (d : ℕ) (c : ℝ) : ℝ := min (c / 2) (Real.log d)

/-- `K₂ = C_p e^{C_ρ} C₅ + C₀ (d+1)`: the constant of the suffix sums. -/
def a7_fail_K2 (d : ℕ) (Cp Cρ C5 : ℝ) : ℝ := Cp * Real.exp Cρ * C5 + a7_fail_C0 d * ((d : ℝ) + 1)

/-- The coefficient of `s3Sum + s4Sum` (first case). -/
def a7_fail_KF (d : ℕ) (A δ b ε₀ Cp Cρ c C5 : ℝ) : ℝ :=
  ((d : ℝ) + 1) * a7_fail_K2 d Cp Cρ C5 * (Real.exp (a7_fail_K1 d A δ b ε₀ Cp) * a7_fail_K ε₀) *
    (a7_fail_ser 24 (a7_fail_c2 d c) +
      a7_fail_ser 16 (a7_fail_c2 d c) * (8 + 8 * (2 ^ 16 + (d : ℝ) ^ (4 * b)) * ((d : ℝ) + 1)))

/-- The coefficient of `M` (second case). -/
def a7_fail_KG (d : ℕ) (A δ b ε₀ Cp ρ Cρ c C5 Cg : ℝ) : ℝ :=
  ((d : ℝ) + 1) * a7_fail_K2 d Cp Cρ C5 * Real.exp (a7_fail_K1 d A δ b ε₀ Cp + Cρ + ρ) *
    (2 * Cg * a7_fail_ser 1 (a7_fail_c2 d c) * a7_fail_ser 2 (Real.log d / 4))

section a7_fail_core

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {X : Finset V} {par : V → Option V}

/-- `Φ(v,s) = e^{K₁}C_{ε₀}F(v,s) + e^{K₁+C_ρ+ρ}G(v,s)`. -/
def a7_fail_Phi (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) (d : ℕ) (par : V → Option V)
    (u : V → ℝ) (D I : Finset V) (b : ℝ) (N : ℕ) (ρ E₁ E₂ : ℝ) (v : V) (s : ℕ) : ℝ :=
  E₁ * a7_fail_F H X d par u D I b v s + E₂ * a7_fail_G H X par N ρ v s

/-- `Q(x,s) = C_q e^{ρs} (∏_{[v,x]} k)² + C₀ d^{−2s}`. -/
def a7_fail_Q (H : SimpleGraph V) (X : Finset V) (d : ℕ) (par : V → Option V) (p : V → ℝ)
    (Cq ρ : ℝ) (x : V) (s : ℕ) : ℝ :=
  Cq * Real.exp (ρ * s) * a7_fail_prodS H X par p x s ^ 2 + a7_fail_C0 d * ((d : ℝ)⁻¹) ^ (2 * s)

open Classical in
/-- **The assembly at one graph** (arms.md:132–157): the failing usable part of (S9) is at most
`K_F (s3Sum + s4Sum) + K_G M`. -/
lemma a7_fail_core {d : ℕ} (hd : 2 ≤ d) {a A δ b ε₀ Cp ρ Cρ c C5 Cg M : ℝ} (ha : 0 < a) (hA : 0 ≤ A)
    (hδ : 0 < δ) (hb : 0 < b) (hε : 0 < ε₀) (hCp : 0 ≤ Cp) (hρ : 0 ≤ ρ) (hCpε : Cp * ε₀ ≤ ρ)
    (hCρ : 0 ≤ Cρ) (hc : 0 < c) (hρc : ρ ≤ c / 2) (hρd : ρ ≤ Real.log d / 8) (hC5 : 0 ≤ C5)
    (hCg : 0 ≤ Cg) (hM0 : 0 ≤ M)
    (hdeg : ∀ v, H.degree v ≤ d + 1) (hpar : IsBFSForest H X par)
    (hM : ∀ h : ℕ, 1 ≤ h → crowdW H X d par h ≤ h * M)
    {L : ℕ} {Y' Y : Finset V} {u : V → ℝ} (hu : LabelsAdm a X Y' Y u) {I : Finset V}
    (hgeo : ∀ Z : Finset V, Z ⊆ ncEnds H X par L → ∀ (x : V) (k₀ k₁ : ℕ), k₀ ≤ k₁ →
      k₁ ≤ depth H X x →
        ∑ k ∈ Icc k₀ k₁, A * expDistWt H δ (armAt H X par x k) Z ≤ Cρ + ρ * ((k₁ - k₀ : ℕ) : ℝ))
    (hpref : ∀ (r : ℕ) (v : V), Rooted H X v → treeRoot H X par v ∈ Y' → depth H X v ≤ r →
      armSet H X par v ⊆ jSet H (extAct d X u) (crowdSet H X par L) I →
      (∀ w ∈ armSet H X par v, w ≠ v →
        ArmPass H X d par u (crowdSet H X par L) I b ε₀ r w) →
        gArm H X par (pJ H X d u (crowdSet H X par L) I) v ^ 2 ≤
          Cp * ((d : ℝ)⁻¹) ^ (2 * depth H X v) *
            Real.exp (Cp * ε₀ * ∑ w ∈ armSet H X par v,
              expDistWt H (b * Real.log d) w (crowdSet H X par L)))
    (hpin : ∀ w ∈ jSet H (extAct d X u) (crowdSet H X par L) I,
      condOcc H (extAct d X u) (crowdSet H X par L) w I =
        hcOcc H (extAct d X u) (jSet H (extAct d X u) (crowdSet H X par L) I) w)
    (hA5 : ∀ v : V, Rooted H X v → treeRoot H X par v ∈ Y' → ∀ s : ℕ,
      descSq H X par (pJ H X d u (crowdSet H X par L) I) v s ≤ C5 * Real.exp (-c * s))
    (hcnt : ∀ F : Finset (Sym2 V), F ⊆ chords H X par → ∀ k l : ℕ,
      ∑ v ∈ univ.filter (fun v => Rooted H X v ∧ k ≤ depth H X v ∧
          ∃ f ∈ F, ∃ z ∈ f, H.edist (armAt H X par v k) z ≤ (l : ℕ∞)),
        ((d : ℝ)⁻¹) ^ (2 * depth H X v) ≤
      Cg * (d : ℝ) ^ (3 * l) * ((d : ℝ)⁻¹) ^ k * ∑ f ∈ F, ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X f))
    (hdesc : ∀ (w : V) (k : ℕ),
      ((univ.filter (fun x => Rooted H X x ∧ depth H X x = depth H X w + k ∧
          armAt H X par x k = w)).card : ℝ) ≤ ((d : ℝ) + 1) * (d : ℝ) ^ k)
    (S : Finset (V × V))
    (hS : ∀ xy ∈ S, xy ∈ chordPairs H X par ∧
      Usable H X par (jSet H (extAct d X u) (crowdSet H X par L) I) Y' xy ∧
      ¬ ∀ v ∈ armSet H X par xy.1,
        ArmPass H X d par u (crowdSet H X par L) I b ε₀ (depth H X xy.1) v) :
    ∑ xy ∈ S, s9Term H X d par u (pJ H X d u (crowdSet H X par L) I)
        (wStar H X par (jSet H (extAct d X u) (crowdSet H X par L) I)) A δ xy ≤
      a7_fail_KF d A δ b ε₀ Cp Cρ c C5 *
          (s3Sum H X d par u Y' + s4Sum H X d par u (crowdSet H X par L) Y' b I) +
        a7_fail_KG d A δ b ε₀ Cp ρ Cρ c C5 Cg * M := by
  set D := crowdSet H X par L with hD
  set p := pJ H X d u D I with hp
  set N := (univ.sup (fun w => depth H X w)) + 1 with hNdef
  have hN : ∀ w, depth H X w < N :=
    fun w => Nat.lt_succ_of_le (le_sup (f := fun w => depth H X w) (mem_univ w))
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hdi0 : 0 ≤ (d : ℝ)⁻¹ := inv_nonneg.2 hd0.le
  have hlog : 0 < Real.log d := Real.log_pos (by exact_mod_cast (show 1 < d by omega))
  set c₂ := a7_fail_c2 d c with hc₂def
  have hc₂ : 0 < c₂ := lt_min (by linarith) hlog
  have hc₂c : c₂ ≤ c / 2 := min_le_left _ _
  have hc₂d : c₂ ≤ Real.log d := min_le_right _ _
  set K₁ := a7_fail_K1 d A δ b ε₀ Cp with hK₁def
  set E₁ := Real.exp K₁ * a7_fail_K ε₀ with hE₁def
  set E₂ := Real.exp (K₁ + Cρ + ρ) with hE₂def
  set Cq := Cp * Real.exp Cρ with hCqdef
  set K₂ := a7_fail_K2 d Cp Cρ C5 with hK₂def
  have hK0 : 0 ≤ a7_fail_K ε₀ := by unfold a7_fail_K; positivity
  have hE₁ : 0 ≤ E₁ := by positivity
  have hE₂ : 0 ≤ E₂ := by positivity
  have hCq : 0 ≤ Cq := by positivity
  have hC0 : 0 ≤ a7_fail_C0 d := by unfold a7_fail_C0; positivity
  have hK₂ : 0 ≤ K₂ := by simp only [hK₂def, a7_fail_K2]; positivity
  set Vact := univ.filter (fun v => Rooted H X v ∧ treeRoot H X par v ∈ Y') with hVact
  set sOf : V × V → ℕ := fun xy => a7_fail_sOf H X d par u D I b ε₀ xy with hsOf
  set π : V × V → V × ℕ := fun xy => (armAt H X par xy.1 (sOf xy), sOf xy) with hπ
  have hΦ0 : ∀ v s, 0 ≤ a7_fail_Phi H X d par u D I b N ρ E₁ E₂ v s := by
    intro v s
    unfold a7_fail_Phi
    have := a7_fail_F_nonneg (H := H) (X := X) d par u D I b v s
    have : 0 ≤ a7_fail_G H X par N ρ v s := by
      unfold a7_fail_G; exact sum_nonneg fun kl _ => by split_ifs <;> positivity
    positivity
  have hQ0 : ∀ x s, 0 ≤ a7_fail_Q H X d par p Cq ρ x s := by
    intro x s; unfold a7_fail_Q; positivity
  -- (1) the pointwise bound
  have h1 : ∑ xy ∈ S, s9Term H X d par u p (wStar H X par (jSet H (extAct d X u) D I)) A δ xy ≤
      ∑ xy ∈ S, ((d : ℝ)⁻¹) ^ (2 * depth H X (π xy).1) *
        a7_fail_Phi H X d par u D I b N ρ E₁ E₂ (π xy).1 (π xy).2 *
          a7_fail_Q H X d par p Cq ρ xy.1 (π xy).2 := by
    refine sum_le_sum fun xy hxy => ?_
    obtain ⟨h1, h2, h3⟩ := hS xy hxy
    exact a7_fail_pt hd ha hA hδ hb hε hCp hρ hCpε hCρ hpar hN hu hgeo hpref hpin h1 h2 h3
  -- (2) the first violation lies on an active tree
  have hmaps : ∀ xy ∈ S, π xy ∈ Vact ×ˢ range N := by
    intro xy hxy
    obtain ⟨h1, h2, h3⟩ := hS xy hxy
    obtain ⟨-, hxR, -, -⟩ := a7_fail_chordPair h1
    obtain ⟨hsr, -, -⟩ := a7_fail_sOf_spec d u D I b ε₀ xy h3
    refine mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, a7_fail_arm_rooted hpar hxR hsr, ?_⟩,
      mem_range.2 (lt_of_le_of_lt hsr (hN _))⟩
    rw [a7_fail_treeRoot_arm hpar hxR hsr]
    exact h2.2.2.2
  -- (3) one fibre `(v, s)`
  have h3 : ∀ vs ∈ Vact ×ˢ range N,
      ∑ xy ∈ S with π xy = vs, ((d : ℝ)⁻¹) ^ (2 * depth H X (π xy).1) *
          a7_fail_Phi H X d par u D I b N ρ E₁ E₂ (π xy).1 (π xy).2 *
            a7_fail_Q H X d par p Cq ρ xy.1 (π xy).2 ≤
        ((d : ℝ)⁻¹) ^ (2 * depth H X vs.1) * a7_fail_Phi H X d par u D I b N ρ E₁ E₂ vs.1 vs.2 *
          (((d : ℝ) + 1) * (K₂ * Real.exp (-c₂ * vs.2))) := by
    rintro ⟨v, s⟩ hvs
    obtain ⟨hvA, -⟩ := mem_product.1 hvs
    obtain ⟨hvR, hvY⟩ := (mem_filter.1 hvA).2
    have e1 : ∑ xy ∈ S with π xy = (v, s), ((d : ℝ)⁻¹) ^ (2 * depth H X (π xy).1) *
          a7_fail_Phi H X d par u D I b N ρ E₁ E₂ (π xy).1 (π xy).2 *
            a7_fail_Q H X d par p Cq ρ xy.1 (π xy).2 =
        ((d : ℝ)⁻¹) ^ (2 * depth H X v) * a7_fail_Phi H X d par u D I b N ρ E₁ E₂ v s *
          ∑ xy ∈ S with π xy = (v, s), a7_fail_Q H X d par p Cq ρ xy.1 s := by
      rw [mul_sum]
      refine sum_congr rfl fun xy hxy => ?_
      rw [(mem_filter.1 hxy).2]
    rw [e1]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (pow_nonneg hdi0 _) (hΦ0 v s))
    have hinc := a7_fail_incid_le hdeg (S.filter (fun xy => π xy = (v, s)))
      (univ.filter (fun x => Rooted H X x ∧ depth H X x = depth H X v + s ∧
        armAt H X par x s = v))
      (fun x => a7_fail_Q H X d par p Cq ρ x s) (fun x => hQ0 x s) (by
        intro xy hxy
        obtain ⟨hxyS, hπv⟩ := mem_filter.1 hxy
        obtain ⟨h1, -, h3⟩ := hS xy hxyS
        obtain ⟨hadj, hxR, -, -⟩ := a7_fail_chordPair h1
        obtain ⟨hsr, -, -⟩ := a7_fail_sOf_spec d u D I b ε₀ xy h3
        have hv' : armAt H X par xy.1 (a7_fail_sOf H X d par u D I b ε₀ xy) = v :=
          congrArg Prod.fst hπv
        have hs' : a7_fail_sOf H X d par u D I b ε₀ xy = s := congrArg Prod.snd hπv
        rw [hs'] at hsr hv'
        refine ⟨mem_filter.2 ⟨mem_univ _, hxR, ?_, hv'⟩, hadj⟩
        have := a7_fail_arm_depth hpar hxR hsr
        rw [hv'] at this
        omega)
    refine hinc.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact a7_fail_sumQ hd hρc hc₂c hc₂d hCq hC5 p v s (hA5 v hvR hvY s) (hdesc v s)
  -- (4) all fibres
  have h4 : ∑ xy ∈ S, s9Term H X d par u p (wStar H X par (jSet H (extAct d X u) D I)) A δ xy ≤
      ∑ v ∈ Vact, ∑ s ∈ range N, ((d : ℝ)⁻¹) ^ (2 * depth H X v) *
        a7_fail_Phi H X d par u D I b N ρ E₁ E₂ v s * (((d : ℝ) + 1) * (K₂ * Real.exp (-c₂ * s))) := by
    refine h1.trans ?_
    rw [← sum_fiberwise_of_maps_to hmaps, sum_product]
    exact sum_le_sum fun v hv => sum_le_sum fun s hs => h3 (v, s) (mem_product.2 ⟨hv, hs⟩)
  -- (5) split `Φ`
  have h5 : ∑ v ∈ Vact, ∑ s ∈ range N, ((d : ℝ)⁻¹) ^ (2 * depth H X v) *
        a7_fail_Phi H X d par u D I b N ρ E₁ E₂ v s * (((d : ℝ) + 1) * (K₂ * Real.exp (-c₂ * s))) =
      ((d : ℝ) + 1) * K₂ * E₁ * (∑ v ∈ Vact, ∑ s ∈ range N,
          ((d : ℝ)⁻¹) ^ (2 * depth H X v) * Real.exp (-c₂ * s) * a7_fail_F H X d par u D I b v s) +
        ((d : ℝ) + 1) * K₂ * E₂ * (∑ v ∈ Vact, ∑ s ∈ range N,
          ((d : ℝ)⁻¹) ^ (2 * depth H X v) * Real.exp (-c₂ * s) * a7_fail_G H X par N ρ v s) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    unfold a7_fail_Phi; ring
  have hF := a7_fail_sumF (H := H) (X := X) (par := par) (d := d) hc₂ u D I Y' b N
  have hB1 := a7_fail_sumB1 (H := H) (X := X) (par := par) hd hb hdeg hpar u D I Y'
  have hG := a7_fail_sumG (H := H) (X := X) (par := par) hd hρ hρd hc₂ hCg hM0 hcnt hM Y' N
  have hs3 : 0 ≤ s3Sum H X d par u Y' := by
    unfold s3Sum
    exact sum_nonneg fun v _ => by
      have := a7_fail_bStat_nonneg (H := H) (X := X) d par u v; positivity
  have hs4 : 0 ≤ s4Sum H X d par u D Y' b I := by
    unfold s4Sum
    exact sum_nonneg fun i _ => mul_nonneg (w4_nonneg H X d par D Y' b i) (by positivity)
  have hS24 := a7_fail_ser_nonneg 24 c₂
  have hS16 := a7_fail_ser_nonneg 16 c₂
  set Cw := (2 : ℝ) ^ 16 + (d : ℝ) ^ (4 * b) with hCw
  have hCw0 : 0 ≤ Cw := by positivity
  have hpre : ((d : ℝ) + 1) * K₂ * E₁ ≥ 0 := by positivity
  have hpre2 : ((d : ℝ) + 1) * K₂ * E₂ ≥ 0 := by positivity
  have hFF : ∑ v ∈ Vact, ∑ s ∈ range N,
        ((d : ℝ)⁻¹) ^ (2 * depth H X v) * Real.exp (-c₂ * s) * a7_fail_F H X d par u D I b v s ≤
      (a7_fail_ser 24 c₂ + a7_fail_ser 16 c₂ * (8 + 8 * Cw * ((d : ℝ) + 1))) *
        (s3Sum H X d par u Y' + s4Sum H X d par u D Y' b I) := by
    have hcoef : 0 ≤ 8 + 8 * Cw * ((d : ℝ) + 1) := by positivity
    have := mul_le_mul_of_nonneg_left hB1 hS16
    nlinarith [mul_nonneg hS24 hs4, mul_nonneg (mul_nonneg hS16 hcoef) hs3]
  calc _ ≤ _ := h4
    _ = _ := h5
    _ ≤ ((d : ℝ) + 1) * K₂ * E₁ * ((a7_fail_ser 24 c₂ + a7_fail_ser 16 c₂ * (8 + 8 * Cw * ((d : ℝ) + 1))) *
          (s3Sum H X d par u Y' + s4Sum H X d par u D Y' b I)) +
        ((d : ℝ) + 1) * K₂ * E₂ * (2 * Cg * a7_fail_ser 1 c₂ * a7_fail_ser 2 (Real.log d / 4) * M) :=
        add_le_add (mul_le_mul_of_nonneg_left hFF hpre) (mul_le_mul_of_nonneg_left hG hpre2)
    _ = _ := by
        simp only [a7_fail_KF, a7_fail_KG, hK₂def, hE₁def, hE₂def, hK₁def, hc₂def, hCw]
        ring

end a7_fail_core


/-! ## 17. The node -/

/-- **[A7-FAIL] proved from [A5], [PIN-J], [A7-PREF], [GEO-SPACE], [GEO-CNT], [GEO-DESC]** (the
frozen type `A7FailStmt d`; signature of `PlanSigs.lean`). arms.md:132 "It remains to sum over usable
arms failing (A7). Split at the first violation `v`"; arms.md:157 "Sum against `d^{−2a}e^{−(c−ρ)s}`
and apply (A3) and (A4)". Constants: `c` from [A5] at `a`; `ε₁^p, C_p` from [A7-PREF] at `(a, b)`;
`ρ = min(c/2, (log d)/8)`; `ε₁ = min(ε₁^p, ρ/(C_p+1))`; then for `ε₀ ≤ ε₁`: `C_ρ, L₀^g` from
[GEO-SPACE] (ii) at `(A, δ, ρ)`, `L₀ = max(L₀^{A5}, L₀^g)`; for `L ≥ L₀`: `C₅` from [A5], `C_g` from
[GEO-CNT], `C = K_F + K_G`. -/
theorem a7_fail {d : ℕ} (hd : 2 ≤ d)
    (H_a5_sq : A5Stmt d) (H_pin_J : PinJStmt) (H_a7_pref : A7PrefStmt d) (H_geo_space : GeoSpaceStmt) (H_geo_cnt : GeoCntStmt d) (H_geo_desc : GeoDescStmt d) :
    A7FailStmt d := by
  intro a A δ b ha hA hδ hb
  obtain ⟨c, hc, L₀₅, H5⟩ := H_a5_sq a ha
  obtain ⟨ε₁p, hε₁p, Cp, hCp, Hpref⟩ := H_a7_pref a b ha hb
  have hlog : 0 < Real.log d := Real.log_pos (by exact_mod_cast (show 1 < d by omega))
  set ρ := min (c / 2) (Real.log d / 8) with hρdef
  have hρ : 0 < ρ := lt_min (by linarith) (by positivity)
  have hρc : ρ ≤ c / 2 := min_le_left _ _
  have hρd : ρ ≤ Real.log d / 8 := min_le_right _ _
  refine ⟨min ε₁p (ρ / (Cp + 1)), lt_min hε₁p (div_pos hρ (by linarith)), ?_⟩
  intro ε₀ hε₀ hε₀₁
  have hε₀p : ε₀ ≤ ε₁p := hε₀₁.trans (min_le_left _ _)
  have hCpε : Cp * ε₀ ≤ ρ := by
    have h1 : ε₀ ≤ ρ / (Cp + 1) := hε₀₁.trans (min_le_right _ _)
    rw [le_div_iff₀ (by linarith)] at h1
    nlinarith
  obtain ⟨Cρ, hCρ, L₀g, Hgeo⟩ := H_geo_space.2 A δ ρ hA hδ hρ
  refine ⟨max L₀₅ L₀g, fun L hL => ?_⟩
  obtain ⟨C5, hC5, H5L⟩ := H5 L (le_of_max_le_left hL)
  obtain ⟨Cg, hCg, Hcnt⟩ := H_geo_cnt
  have hK2 : 0 ≤ a7_fail_K2 d Cp Cρ C5 := by unfold a7_fail_K2 a7_fail_C0; positivity
  have hK : 0 ≤ a7_fail_K ε₀ := by unfold a7_fail_K; positivity
  have hKF : 0 ≤ a7_fail_KF d A δ b ε₀ Cp Cρ c C5 := by
    unfold a7_fail_KF
    have h1 := a7_fail_ser_nonneg 24 (a7_fail_c2 d c)
    have h2 := a7_fail_ser_nonneg 16 (a7_fail_c2 d c)
    have h3 : 0 ≤ 8 + 8 * (2 ^ 16 + (d : ℝ) ^ (4 * b)) * ((d : ℝ) + 1) := by positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hK2)
      (mul_nonneg (Real.exp_pos _).le hK)) (add_nonneg h1 (mul_nonneg h2 h3))
  have hKG : 0 ≤ a7_fail_KG d A δ b ε₀ Cp ρ Cρ c C5 Cg := by
    unfold a7_fail_KG
    have h1 := a7_fail_ser_nonneg 1 (a7_fail_c2 d c)
    have h2 := a7_fail_ser_nonneg 2 (Real.log d / 4)
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hK2) (Real.exp_pos _).le)
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCg) h1) h2)
  refine ⟨a7_fail_KF d A δ b ε₀ Cp Cρ c C5 + a7_fail_KG d A δ b ε₀ Cp ρ Cρ c C5 Cg,
    add_nonneg hKF hKG, ?_⟩
  intro V _ _ H _ X par hdeg hpar M hM Y' Y hY'Y hYX u hu I hI hIpos
  classical
  have hM0 : 0 ≤ M := by
    have h := hM 1 le_rfl
    have : 0 ≤ crowdW H X d par 1 := by
      unfold crowdW; exact sum_nonneg fun e _ => by split_ifs <;> positivity
    push_cast at h; linarith
  have hact0 : ∀ v, 0 ≤ extAct d X u v := fun v => (extAct_mem hd ha hu v).1
  have hpin := H_pin_J V H (extAct d X u) hact0 (crowdSet H X par L) I hI hIpos
  have hpref := fun r v h1 h2 h3 h4 h5 =>
    Hpref L V H X par hdeg hpar Y' Y hY'Y hYX u hu I ε₀ hε₀.le hε₀p r v h1 h2 h3 h4 h5
  have hgeo := Hgeo L (le_of_max_le_right hL) V H X par hpar
  have hA5 : ∀ v : V, Rooted H X v → treeRoot H X par v ∈ Y' → ∀ s : ℕ,
      descSq H X par (pJ H X d u (crowdSet H X par L) I) v s ≤ C5 * Real.exp (-c * s) := by
    intro v hv hvY s
    have := H5L V H X par hdeg hpar Y' Y hY'Y hYX u hu (I ∩ crowdSet H X par L)
      inter_subset_right v hv hvY s
    rwa [jSet_inter] at this
  have hcnt := Hcnt V H X par hdeg hpar
  have hdesc := H_geo_desc V H X par hdeg hpar
  have hs3 : 0 ≤ s3Sum H X d par u Y' := by
    unfold s3Sum
    exact sum_nonneg fun v _ => by
      have := a7_fail_bStat_nonneg (H := H) (X := X) d par u v; positivity
  have hs4 : 0 ≤ s4Sum H X d par u (crowdSet H X par L) Y' b I := by
    unfold s4Sum
    exact sum_nonneg fun i _ =>
      mul_nonneg (w4_nonneg H X d par (crowdSet H X par L) Y' b i) (by positivity)
  unfold s9Fail
  refine le_trans (a7_fail_core hd ha hA.le hδ hb hε₀ hCp hρ.le hCpε hCρ hc hρc hρd hC5 hCg hM0
    hdeg hpar hM hu hgeo hpref hpin hA5 hcnt hdesc _ fun xy hxy =>
      ⟨(mem_filter.1 hxy).1, (mem_filter.1 hxy).2.1, (mem_filter.1 hxy).2.2⟩) ?_
  nlinarith [mul_nonneg hKF hM0, mul_nonneg hKG hs3, mul_nonneg hKG hs4]

/-- Alias of `N.a7_fail` (the name of the task text), the same type. -/
theorem a7_fail_proof {d : ℕ} (hd : 2 ≤ d)
    (H_a5_sq : A5Stmt d) (H_pin_J : PinJStmt) (H_a7_pref : A7PrefStmt d) (H_geo_space : GeoSpaceStmt) (H_geo_cnt : GeoCntStmt d) (H_geo_desc : GeoDescStmt d) :
    A7FailStmt d :=
  a7_fail hd H_a5_sq H_pin_J H_a7_pref H_geo_space H_geo_cnt H_geo_desc

end N
end SCArms
end CritFPTAS
