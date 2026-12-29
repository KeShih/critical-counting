import CritFPTAS.SCObsDefsPlan
import CritFPTAS.SCObsBasic
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# SC-OBS (obligation `scobs`): node `o2_J` (node file, sorry-free)

Round-1 parallel proving plan (report `formalization/reports/SCOBS-design.md` §11, §12.o2_J).
Frozen statement: `SCObsNodes.lean:190` (`CritFPTAS.SCObs.o2_J`), may assume: none.

Source (observations.md §1): "For `J_v` use the first estimate in (O3) and boundedness of `e(v)`."

Proof. By definition `G(v,z) = R(z) + s(z)` with `s(z) = d^{-dist(v,z)}` if `z` is reachable and
`0` otherwise (`remW`). For `z ∈ D` reachable, the `D`-vertex `x` nearest to `v` (among the
reachable `D`-vertices) is a first visit (`IsFirstVis`: a shortest path to `x` meets `D` only at
`x`, since every earlier vertex is strictly closer to `v`), and `dist(v,x) ≤ dist(v,z)`; hence
`s(z)² ≤ d^{-2 dist(v,x)} ≤ L^0_v` (if `v ∈ D`, `L^0_v = 1 ≥ s(z)²`). So
`G² ≤ 2R² + 2s² ≤ 2C₃e + 2L^0`, and with `p = 1 + 1/b`,
`(G^p)² = (G²)^p ≤ 2^{p-1}((2L^0)^p + (2C₃e)^p) ≤ 2^{1/b}2^p(L^{0p} + C₃^p Ce^{1/b} e)`
(`e^p = e·e^{1/b} ≤ Ce^{1/b} e`). The supremum over `z ∈ D` is attained
(`Finset.exists_mem_eq_sup'`); for empty `D`, `J_v = 0`.

Main theorem `CritFPTAS.SCObs.N.o2_J` (§11.2 convention); `N.o2_J_proof` is the same theorem
under the name requested by the prover task. Both have the frozen type verbatim.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCObs.N

open Finset SimpleGraph Walks SCGreen SCClock

/-- The `D`-vertex nearest to `v` is a first visit: for `z ∈ D` reachable from `v` there is
`x ∈ B_v` (`IsFirstVis H D v x`) with `dist(v,x) ≤ dist(v,z)`. -/
theorem o2_J_firstVis {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (D : Finset V) (v z : V) (hz : z ∈ D) (hr : H.Reachable v z) :
    ∃ x, IsFirstVis H D v x ∧ H.dist v x ≤ H.dist v z := by
  classical
  obtain ⟨x, hxS, hmin⟩ := (D.filter (fun x => H.Reachable v x)).exists_min_image
    (fun x => H.dist v x) ⟨z, mem_filter.mpr ⟨hz, hr⟩⟩
  obtain ⟨hxD, hxr⟩ := mem_filter.mp hxS
  obtain ⟨p, hp, hlen⟩ := hxr.exists_path_of_dist
  refine ⟨x, ⟨hxD, p.support, ?_, ?_, ?_⟩, hmin z (mem_filter.mpr ⟨hz, hr⟩)⟩
  · rw [mem_pl]
    refine ⟨?_, ?_, hp.support_nodup, p.isChain_adj_support⟩
    · rw [List.head?_eq_some_head p.support_ne_nil, Walk.head_support]
    · rw [List.getLast?_eq_some_getLast p.support_ne_nil, Walk.getLast_support]
  · rw [Walk.length_support, hlen]
  · intro y hy hyD
    by_contra hyx
    have hlt := Walk.length_takeUntil_lt_length hy hyx
    have h1 := hmin y (mem_filter.mpr ⟨hyD, ⟨p.takeUntil y hy⟩⟩)
    have h2 := SimpleGraph.dist_le (p.takeUntil y hy)
    omega

/-- The selected-route weight is controlled by `L^0`: for `z ∈ D` reachable from `v`,
`d^{-2 dist(v,z)} ≤ L^0_v`. -/
theorem o2_J_pow_le_L0 {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {d : ℕ} (hd : 1 ≤ d) (D : Finset V) (v z : V) (hz : z ∈ D)
    (hr : H.Reachable v z) : ((d : ℝ)⁻¹) ^ (2 * H.dist v z) ≤ L0 H d D v := by
  have h0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := by positivity
  have h1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hd)
  unfold L0
  split_ifs with hv
  · exact pow_le_one₀ h0 h1
  · classical
    obtain ⟨x, hx, hxz⟩ := o2_J_firstVis H D v z hz hr
    refine le_trans
      (pow_le_pow_of_le_one h0 h1 (show 2 * H.dist v x ≤ 2 * H.dist v z by omega)) ?_
    refine single_le_sum (f := fun x => ((d : ℝ)⁻¹) ^ (2 * H.dist v x))
      (fun _ _ => by positivity) ?_
    rw [mem_filter]
    exact ⟨hx.1, hx⟩

/-- **(O2), the `J_v` part** (observations.md §1): "For `J_v` use the first estimate in (O3) and
boundedness of `e(v)`." (`G(v,z) = d^{-dist(v,z)} + R(z)`; the nearest `D`-vertex on a shortest path
is a first visit, so `d^{-2dist(v,z)} ≤ L_v^0` for `z ∈ D`.) May assume: none beyond its hypotheses. -/
theorem o2_J {d : ℕ} (hd : 2 ≤ d) {b C₃ Ce : ℝ} (hb : 2 < b) (hC₃ : 0 ≤ C₃) (hCe : 0 ≤ Ce) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
      [DecidableRel H.Adj], (∀ v, H.degree v ≤ d + 1) → ∀ (D : Finset V) (v : V),
        (∀ z, remW H d v z ^ 2 ≤ C₃ * eRep H d v) → eRep H d v ≤ Ce →
        Jobs H d D b v ^ 2 ≤ C * (eRep H d v + L0 H d D v ^ (1 + 1 / b)) := by
  have hb0 : 0 < b := by linarith
  have hib : 0 < 1 / b := by positivity
  have hq1 : (1 : ℝ) ≤ 1 + 1 / b := by linarith
  have hq0 : (0 : ℝ) ≤ 1 + 1 / b := by linarith
  -- the power mean step (as in `N.kObs_le_split`)
  have hpow : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      (x + y) ^ (1 + 1 / b) ≤ 2 ^ (1 / b) * (x ^ (1 + 1 / b) + y ^ (1 + 1 / b)) := by
    intro x y hx hy
    have h := NNReal.rpow_add_le_mul_rpow_add_rpow ⟨x, hx⟩ ⟨y, hy⟩ hq1
    have h' := NNReal.coe_le_coe.mpr h
    push_cast at h'
    rwa [show 1 + 1 / b - 1 = 1 / b by ring] at h'
  have hA0 : (0 : ℝ) ≤ 2 ^ (1 / b) * 2 ^ (1 + 1 / b) := by positivity
  have hB0 : (0 : ℝ) ≤ C₃ ^ (1 + 1 / b) * Ce ^ (1 / b) := by positivity
  refine ⟨2 ^ (1 / b) * 2 ^ (1 + 1 / b) * (1 + C₃ ^ (1 + 1 / b) * Ce ^ (1 / b)),
    by positivity, ?_⟩
  intro V _ _ H _ _ D v hR he
  have he0 : 0 ≤ eRep H d v := eRep_nonneg H d v
  have hL0 : 0 ≤ L0 H d D v := L0_nonneg H d D v
  have hLp : 0 ≤ L0 H d D v ^ (1 + 1 / b) := Real.rpow_nonneg hL0 _
  -- `e^{1+1/b} ≤ Ce^{1/b} e`
  have hep : eRep H d v ^ (1 + 1 / b) ≤ Ce ^ (1 / b) * eRep H d v := by
    rw [Real.rpow_add' he0 (by linarith), Real.rpow_one, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow he0 he hib.le) he0
  -- the pointwise bound at `z ∈ D`
  have key : ∀ z ∈ D, (greenFn H d v z ^ (1 + 1 / b)) ^ 2 ≤
      2 ^ (1 / b) * 2 ^ (1 + 1 / b) *
        (L0 H d D v ^ (1 + 1 / b) + C₃ ^ (1 + 1 / b) * Ce ^ (1 / b) * eRep H d v) := by
    intro z hz
    have hG0 := greenFn_nonneg H d v z
    have hCe0 : 0 ≤ C₃ * eRep H d v := mul_nonneg hC₃ he0
    -- `G² ≤ 2 L^0 + 2 C₃ e`
    have hG2 : greenFn H d v z ^ 2 ≤ 2 * L0 H d D v + 2 * (C₃ * eRep H d v) := by
      have hRz := hR z
      unfold remW at hRz
      split_ifs at hRz with hr
      · have hs := o2_J_pow_le_L0 H (d := d) (by omega) D v z hz hr
        rw [pow_mul'] at hs
        nlinarith [sq_nonneg (greenFn H d v z - 2 * ((d : ℝ)⁻¹) ^ H.dist v z)]
      · rw [sub_zero] at hRz
        linarith
    rw [Real.rpow_pow_comm hG0]
    calc (greenFn H d v z ^ 2) ^ (1 + 1 / b)
        ≤ (2 * L0 H d D v + 2 * (C₃ * eRep H d v)) ^ (1 + 1 / b) :=
          Real.rpow_le_rpow (sq_nonneg _) hG2 hq0
      _ ≤ 2 ^ (1 / b) * ((2 * L0 H d D v) ^ (1 + 1 / b) +
            (2 * (C₃ * eRep H d v)) ^ (1 + 1 / b)) :=
          hpow _ _ (by positivity) (by positivity)
      _ = 2 ^ (1 / b) * 2 ^ (1 + 1 / b) * (L0 H d D v ^ (1 + 1 / b) +
            C₃ ^ (1 + 1 / b) * eRep H d v ^ (1 + 1 / b)) := by
          rw [Real.mul_rpow (by norm_num) hL0, Real.mul_rpow (by norm_num) hCe0,
            Real.mul_rpow hC₃ he0]
          ring
      _ ≤ 2 ^ (1 / b) * 2 ^ (1 + 1 / b) *
            (L0 H d D v ^ (1 + 1 / b) + C₃ ^ (1 + 1 / b) * Ce ^ (1 / b) * eRep H d v) := by
          refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) hA0
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hep (Real.rpow_nonneg hC₃ _)
  have hfin : 2 ^ (1 / b) * 2 ^ (1 + 1 / b) *
        (L0 H d D v ^ (1 + 1 / b) + C₃ ^ (1 + 1 / b) * Ce ^ (1 / b) * eRep H d v) ≤
      2 ^ (1 / b) * 2 ^ (1 + 1 / b) * (1 + C₃ ^ (1 + 1 / b) * Ce ^ (1 / b)) *
        (eRep H d v + L0 H d D v ^ (1 + 1 / b)) := by
    nlinarith [mul_nonneg hA0 he0, mul_nonneg (mul_nonneg hA0 hB0) hLp]
  unfold Jobs
  split_ifs with hD
  · obtain ⟨z, hz, hzeq⟩ := D.exists_mem_eq_sup' hD (fun z => greenFn H d v z ^ (1 + 1 / b))
    rw [hzeq]
    exact (key z hz).trans hfin
  · rw [zero_pow two_ne_zero]
    positivity

/-- `o2_J` under the name requested by the prover task (type verbatim the frozen statement). -/
theorem o2_J_proof {d : ℕ} (hd : 2 ≤ d) {b C₃ Ce : ℝ} (hb : 2 < b) (hC₃ : 0 ≤ C₃) (hCe : 0 ≤ Ce) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
      [DecidableRel H.Adj], (∀ v, H.degree v ≤ d + 1) → ∀ (D : Finset V) (v : V),
        (∀ z, remW H d v z ^ 2 ≤ C₃ * eRep H d v) → eRep H d v ≤ Ce →
        Jobs H d D b v ^ 2 ≤ C * (eRep H d v + L0 H d D v ^ (1 + 1 / b)) :=
  o2_J hd hb hC₃ hCe

end CritFPTAS.SCObs.N
