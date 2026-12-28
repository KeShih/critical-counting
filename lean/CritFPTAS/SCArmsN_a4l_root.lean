import CritFPTAS.SCArmsDefsPlan

/-!
# SC-ARMS sub-node [A4L-ROOT] `a4l_root`: proof (the frozen type `A4LRootStmt d`)

arms.md:72: "`Σ_{i∈X}L_i ≤ CZ` by (S2). Indeed every endpoint at distance `l` from `D` belongs to a
chord having a second chord within `l+L+2`." Frozen statement: `A4LRootStmt` in
`SCArmsDefsPlan.lean` (sha256 `805de1f548c528563601b50dfcefbfb7fa00340f3f1ee38b9d4ba15f554049f8`);
template `SCArmsSubNodes.lean:59` (sha256
`7465764b6183af37d13515022f0125483609196f3df26e1276347995f8f2c1e8`). No `may_assume` hypotheses.

Proof (deterministic, finite sums only; `r = d⁻¹`, `D = crowdSet L`):
1. `Σ_{i∈X} L_i ≤ Σ_z r^{2r(z)} h_z`: for `i ∈ X`, `r(i) = 0`, so `L_i` is a sum over the `z` whose
   arm at offset `r(z)` is `i`; these fibres are disjoint (`Finset.sum_fiberwise`).
2. If `h_z ≠ 0`, `z` is an endpoint of a chord `e` and `l = dist_H(z, D) < ∞` is attained at some
   `w ∈ D` (`Finset.exists_mem_eq_inf`), `w` an endpoint of a chord `f` crowded at scale `L`. If
   `f ≠ e`, `e` is crowded at scale `l` (the walk `z → w`); if `f = e`, `e` is crowded at scale `L`.
   Either way `e` is crowded at scale `l+L+1`, and `r^{2r(z)} h_z = r^{2r(z)} r^l ≤ r^l r^{2r_e}`.
3. Summing over `z` (each chord has at most two endpoints) and `l`:
   `Σ_z r^{2r(z)} h_z ≤ Σ_l r^l · 2 W_{l+L+1} ≤ 2M Σ_l (l+L+1) r^l ≤ 2 T M`,
   `T = Σ'_l (l+L+1) d^{−l}` (summable since `d⁻¹ < 1`), and `M ≥ 0` from `W_1 ≤ M`.
So `C = 2T` (a constant of `d` and `L`, quantified before the graph). No degree bound is needed.

Main theorems: `CritFPTAS.SCArms.N.a4l_root` (the name of the generated check
`scratch/scarms/plan/checks/Check_a4l_root.lean`) and its alias `CritFPTAS.SCArms.a4l_root_proof`.
Reuse: `SCForest.crowdW_nonneg` (`SCForestCharge`), `SimpleGraph.exists_walk_of_edist_eq_coe`,
`Finset.exists_mem_eq_inf`, `Finset.sum_fiberwise`, `summable_pow_mul_geometric_of_norm_lt_one`,
`summable_geometric_of_lt_one`, `Summable.sum_le_tsum`; the depth/edge-depth facts are re-proved
locally in the pattern of `SCForest.N.core_of_f10_aux.depth_of_mem` / `edgeDepth_le`
(`SCForestCoreBase.lean`, a work-in-progress upstream module that node files must not import).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCArms

open Finset SimpleGraph SCForest

section helpers

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {X : Finset V}

/-- A root has depth `0`. -/
private lemma a4l_root_depth_of_mem {x : V} (hx : x ∈ X) : depth H X x = 0 :=
  Nat.le_zero.1 (Nat.sInf_le ⟨x, hx, Walk.nil, rfl⟩)

/-- `r_e ≤ r(x)` for an endpoint `x` of `e`. -/
private lemma a4l_root_edgeDepth_le {e : Sym2 V} {x : V} (hx : x ∈ e) :
    edgeDepth H X e ≤ depth H X x := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [edgeDepth, Sym2.lift_mk]
    rcases Sym2.mem_iff.1 hx with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _

/-- An edge has at most two endpoints: `Σ_z 1_{z ∈ e} c ≤ 2c`. -/
private lemma a4l_root_sum_mem_le (e : Sym2 V) {c : ℝ} (hc : 0 ≤ c) :
    ∑ z, (if z ∈ e then c else 0) ≤ 2 * c := by
  induction e using Sym2.ind with
  | _ a b =>
    calc ∑ z, (if z ∈ s(a, b) then c else 0)
        ≤ ∑ z, ((if z = a then c else 0) + (if z = b then c else 0)) := by
          refine sum_le_sum fun z _ => ?_
          by_cases hz : z ∈ s(a, b)
          · rw [if_pos hz]
            rcases Sym2.mem_iff.1 hz with h | h
            · rw [if_pos h]; split_ifs <;> linarith
            · rw [if_pos h]; split_ifs <;> linarith
          · rw [if_neg hz]; split_ifs <;> linarith
      _ = c + c := by rw [sum_add_distrib]; simp
      _ = 2 * c := by ring

/-- **The crowding step** (arms.md:72 "every endpoint at distance `l` from `D` belongs to a chord
having a second chord within `l+L+2`"): an endpoint `z` of a chord `e` at distance `l` from a point
of `D = crowdSet L` makes `e` crowded at scale `l + L + 1`. -/
private lemma a4l_root_crowded {par : V → Option V} {L l : ℕ} {e : Sym2 V}
    (he : e ∈ chords H X par) {z w : V} (hz : z ∈ e) (hw : w ∈ crowdSet H X par L)
    (hzw : H.edist z w = l) : Crowded H X par (l + L + 1) e := by
  classical
  obtain ⟨f, hf, hfc, hwf⟩ := (mem_filter.1 hw).2
  obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe hzw
  by_cases hfe : f = e
  · subst hfe
    obtain ⟨g, hg, hgf, a, ha, b, hb, q, hq⟩ := hfc
    exact ⟨g, hg, hgf, a, ha, b, hb, q, by omega⟩
  · exact ⟨f, hf, hfe, z, hz, w, hwf, p, by omega⟩

open Classical in
/-- **The pointwise bound**: `r^{2r(z)} h_z ≤ Σ_{l<N} Σ_{e chord} r^l 1_{z∈e, e crowded at l+L+1}
r^{2r_e}`, `r = d⁻¹`, whenever every finite distance to `D` is `< N`. -/
private lemma a4l_root_point {d : ℕ} (hd : 2 ≤ d) (par : V → Option V) (L N : ℕ)
    (hN : ∀ z, (setEDist H z (crowdSet H X par L)).toNat < N) (z : V) :
    ((d : ℝ)⁻¹) ^ (2 * depth H X z) * hWt H X d par (crowdSet H X par L) z ≤
      ∑ l ∈ range N, ∑ e ∈ chords H X par,
        ((d : ℝ)⁻¹) ^ l * (if z ∈ e ∧ Crowded H X par (l + L + 1) e then
          ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X e) else 0) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hr0 : 0 ≤ (d : ℝ)⁻¹ := inv_nonneg.2 hd0.le
  have hr1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ d by omega))
  have hT0 : ∀ l e, 0 ≤ ((d : ℝ)⁻¹) ^ l * (if z ∈ e ∧ Crowded H X par (l + L + 1) e then
      ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X e) else 0) := fun l e =>
    mul_nonneg (pow_nonneg hr0 _) (by split_ifs <;> positivity)
  have hS0 : 0 ≤ ∑ l ∈ range N, ∑ e ∈ chords H X par,
      ((d : ℝ)⁻¹) ^ l * (if z ∈ e ∧ Crowded H X par (l + L + 1) e then
        ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X e) else 0) :=
    sum_nonneg fun l _ => sum_nonneg fun e _ => hT0 l e
  unfold hWt
  by_cases hzW : z ∈ chordEnds H X par
  swap
  · rw [if_neg hzW, mul_zero]; exact hS0
  rw [if_pos hzW]
  unfold expDistWt
  by_cases htop : setEDist H z (crowdSet H X par L) = ⊤
  · rw [if_pos htop, mul_zero]; exact hS0
  rw [if_neg htop]
  set l0 := (setEDist H z (crowdSet H X par L)).toNat with hl0
  have hcoe : setEDist H z (crowdSet H X par L) = (l0 : ℕ∞) := (ENat.natCast_toNat htop).symm
  have hDne : (crowdSet H X par L).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hD
    apply htop
    simp [setEDist, hD]
  obtain ⟨w, hwD, hw⟩ := Finset.exists_mem_eq_inf (crowdSet H X par L) hDne (fun w => H.edist z w)
  have hzw : H.edist z w = l0 := by rw [← hw]; exact hcoe
  obtain ⟨e, he, hze⟩ := (mem_filter.1 hzW).2
  have hcr : Crowded H X par (l0 + L + 1) e := a4l_root_crowded he hze hwD hzw
  have hexp : Real.exp (-Real.log d * (l0 : ℝ)) = ((d : ℝ)⁻¹) ^ l0 := by
    rw [show -Real.log d * (l0 : ℝ) = (l0 : ℝ) * (-Real.log d) by ring, Real.exp_nat_mul,
      Real.exp_neg, Real.exp_log hd0]
  rw [hexp]
  have hde : edgeDepth H X e ≤ depth H X z := a4l_root_edgeDepth_le hze
  calc ((d : ℝ)⁻¹) ^ (2 * depth H X z) * ((d : ℝ)⁻¹) ^ l0
      ≤ ((d : ℝ)⁻¹) ^ l0 * ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X e) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1 (by omega))
          (pow_nonneg hr0 _)
    _ = ((d : ℝ)⁻¹) ^ l0 * (if z ∈ e ∧ Crowded H X par (l0 + L + 1) e then
          ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X e) else 0) := by rw [if_pos ⟨hze, hcr⟩]
    _ ≤ ∑ e' ∈ chords H X par, ((d : ℝ)⁻¹) ^ l0 *
          (if z ∈ e' ∧ Crowded H X par (l0 + L + 1) e' then
            ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X e') else 0) :=
        single_le_sum (f := fun e' => ((d : ℝ)⁻¹) ^ l0 *
          (if z ∈ e' ∧ Crowded H X par (l0 + L + 1) e' then
            ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X e') else 0)) (fun e' _ => hT0 l0 e') he
    _ ≤ _ :=
        single_le_sum (f := fun l => ∑ e' ∈ chords H X par, ((d : ℝ)⁻¹) ^ l *
          (if z ∈ e' ∧ Crowded H X par (l + L + 1) e' then
            ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X e') else 0))
          (fun l _ => sum_nonneg fun e' _ => hT0 l e') (mem_range.2 (hN z))

end helpers

/-- **[A4L-ROOT] proved** (the frozen type `A4LRootStmt d`; arms.md:72 "`Σ_{i∈X}L_i ≤ CZ` by
(S2). Indeed every endpoint at distance `l` from `D` belongs to a chord having a second chord within
`l+L+2`"). -/
theorem N.a4l_root {d : ℕ} (hd : 2 ≤ d) : A4LRootStmt d := by
  intro L
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hr0 : 0 ≤ (d : ℝ)⁻¹ := inv_nonneg.2 hd0.le
  have hr1 : (d : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < d by omega))
  have hrn : ‖(d : ℝ)⁻¹‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1
  have hsum : Summable (fun l : ℕ => ((l : ℝ) + L + 1) * ((d : ℝ)⁻¹) ^ l) := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hrn
    have h0 := (summable_geometric_of_lt_one hr0 hr1).mul_left ((L : ℝ) + 1)
    refine (h1.add h0).congr fun l => ?_
    simp only [pow_one]
    ring
  set T := ∑' l : ℕ, ((l : ℝ) + L + 1) * ((d : ℝ)⁻¹) ^ l with hT
  have hT0 : 0 ≤ T := tsum_nonneg fun l => by positivity
  refine ⟨2 * T, by positivity, fun V _ _ H _ X par _ M hM => ?_⟩
  classical
  -- `M ≥ 0` from `W_1 ≤ M`
  have hM0 : 0 ≤ M := by
    have h1 := hM 1 le_rfl
    have h0 := crowdW_nonneg H X d par 1
    norm_num at h1
    linarith
  set D := crowdSet H X par L with hD
  let f : V → ℝ := fun z => ((d : ℝ)⁻¹) ^ (2 * depth H X z) * hWt H X d par D z
  have hf0 : ∀ z, 0 ≤ f z := fun z => mul_nonneg (pow_nonneg hr0 _) (by
    unfold hWt expDistWt
    split_ifs
    · exact le_rfl
    · exact (Real.exp_pos _).le
    · exact le_rfl)
  -- step 1: the roots' sums are disjoint fibres of `z ↦ armAt z (r(z))`
  have step1 : ∑ i ∈ X, lSub H X d par D i ≤ ∑ z, f z := by
    have hi : ∀ i ∈ X, lSub H X d par D i ≤
        ∑ z ∈ univ.filter (fun z => armAt H X par z (depth H X z) = i), f z := by
      intro i hiX
      have h0 := a4l_root_depth_of_mem (H := H) hiX
      unfold lSub
      calc _ ≤ ∑ z ∈ univ.filter (fun z => armAt H X par z (depth H X z) = i),
            ((d : ℝ)⁻¹) ^ (2 * (depth H X z - depth H X i)) * hWt H X d par D z := by
            refine sum_le_sum_of_subset_of_nonneg ?_ ?_
            · intro z hz
              simp only [mem_filter, mem_univ, true_and] at hz ⊢
              rw [h0, Nat.sub_zero] at hz
              exact hz.2.2
            · intro z _ _
              rw [h0, Nat.sub_zero]
              exact hf0 z
        _ = _ := by
            refine sum_congr rfl fun z _ => ?_
            rw [h0, Nat.sub_zero]
    calc ∑ i ∈ X, lSub H X d par D i
        ≤ ∑ i ∈ X, ∑ z ∈ univ.filter (fun z => armAt H X par z (depth H X z) = i), f z :=
          sum_le_sum hi
      _ ≤ ∑ i, ∑ z ∈ univ.filter (fun z => armAt H X par z (depth H X z) = i), f z :=
          sum_le_sum_of_subset_of_nonneg (subset_univ X)
            (fun i _ _ => sum_nonneg fun z _ => hf0 z)
      _ = ∑ z, f z := Finset.sum_fiberwise univ (fun z => armAt H X par z (depth H X z)) f
  -- step 2: endpoints to crowded chords, at every scale `l + L + 1`
  set N := univ.sup (fun z => (setEDist H z D).toNat) + 1 with hN
  have hNz : ∀ z, (setEDist H z D).toNat < N := fun z =>
    Nat.lt_succ_of_le (le_sup (f := fun z => (setEDist H z D).toNat) (mem_univ z))
  have step2 : ∑ z, f z ≤
      ∑ l ∈ range N, ((d : ℝ)⁻¹) ^ l * (2 * crowdW H X d par (l + L + 1)) := by
    calc ∑ z, f z
        ≤ ∑ z, ∑ l ∈ range N, ∑ e ∈ chords H X par,
            ((d : ℝ)⁻¹) ^ l * (if z ∈ e ∧ Crowded H X par (l + L + 1) e then
              ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X e) else 0) :=
          sum_le_sum fun z _ => a4l_root_point hd par L N hNz z
      _ = ∑ l ∈ range N, ∑ e ∈ chords H X par, ∑ z,
            ((d : ℝ)⁻¹) ^ l * (if z ∈ e ∧ Crowded H X par (l + L + 1) e then
              ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X e) else 0) := by
          rw [sum_comm]
          exact sum_congr rfl fun l _ => sum_comm
      _ ≤ _ := by
          refine sum_le_sum fun l _ => ?_
          unfold crowdW
          rw [mul_sum, mul_sum]
          refine sum_le_sum fun e _ => ?_
          by_cases hC : Crowded H X par (l + L + 1) e
          · rw [if_pos hC]
            have hz : ∀ z, ((d : ℝ)⁻¹) ^ l * (if z ∈ e ∧ Crowded H X par (l + L + 1) e then
                ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X e) else 0) =
                ((d : ℝ)⁻¹) ^ l * (if z ∈ e then ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X e) else 0) := by
              intro z
              by_cases hze : z ∈ e
              · rw [if_pos ⟨hze, hC⟩, if_pos hze]
              · rw [if_neg (fun h => hze h.1), if_neg hze]
            rw [sum_congr rfl fun z _ => hz z, ← mul_sum]
            exact mul_le_mul_of_nonneg_left (a4l_root_sum_mem_le e (pow_nonneg hr0 _))
              (pow_nonneg hr0 _)
          · rw [if_neg hC, mul_zero, mul_zero]
            refine le_of_eq (sum_eq_zero fun z _ => ?_)
            rw [if_neg (fun h => hC h.2), mul_zero]
  -- step 3: `W_h ≤ hM` and the summable series
  have step3 : ∑ l ∈ range N, ((d : ℝ)⁻¹) ^ l * (2 * crowdW H X d par (l + L + 1)) ≤
      2 * T * M := by
    calc ∑ l ∈ range N, ((d : ℝ)⁻¹) ^ l * (2 * crowdW H X d par (l + L + 1))
        ≤ ∑ l ∈ range N, ((d : ℝ)⁻¹) ^ l * (2 * (((l + L + 1 : ℕ) : ℝ) * M)) := by
          refine sum_le_sum fun l _ => ?_
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hM (l + L + 1) (by omega)) (by norm_num))
            (pow_nonneg hr0 _)
      _ = 2 * M * ∑ l ∈ range N, ((l : ℝ) + L + 1) * ((d : ℝ)⁻¹) ^ l := by
          rw [mul_sum]
          refine sum_congr rfl fun l _ => ?_
          push_cast
          ring
      _ ≤ 2 * M * T := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact hsum.sum_le_tsum (range N) (fun l _ => by positivity)
      _ = 2 * T * M := by ring
  linarith

/-- Alias with the name of the task (`a4l_root_proof`). -/
theorem a4l_root_proof {d : ℕ} (hd : 2 ≤ d) : A4LRootStmt d := N.a4l_root hd

end SCArms
end CritFPTAS
