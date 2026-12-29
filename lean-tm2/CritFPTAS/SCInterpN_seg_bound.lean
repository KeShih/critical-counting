import CritFPTAS.SCInterpBasic

/-!
# SC-INTERP node `[SEG]` (`seg_bound`): pathwise segment bound

Proves `CritFPTAS.SCInterp.N.seg_bound_proof : SegStmt d Qd` (`SCInterpNodes.lean:162`,
`proof/interpolation.md:169–174`) from `I9Stmt d Qd` and `SCSparse.FwCondStmt d`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCInterp
namespace N

open Finset AH MeasureTheory
open scoped Topology

/-! ## §1. Weighted Hölder, concave-power Jensen, and elementary inequalities -/

/-- Weighted multi-factor Hölder inequality on finite sums (`interpolation.md:169`). -/
private lemma weighted_holder_finset {ι κ : Type*} (I : Finset ι) (S : Finset κ)
    (μ : ι → ℝ) (hμ : ∀ i ∈ I, 0 ≤ μ i)
    (f : κ → ι → ℝ) (hf : ∀ k ∈ S, ∀ i ∈ I, 0 ≤ f k i)
    (θ : κ → ℝ) (hθ : ∀ k ∈ S, 0 < θ k) (hθsum : ∑ k ∈ S, θ k = 1) :
    ∑ i ∈ I, μ i * ∏ k ∈ S, f k i ^ θ k ≤
      ∏ k ∈ S, (∑ i ∈ I, μ i * f k i) ^ θ k := by
  set A : κ → ℝ := fun k => ∑ i ∈ I, μ i * f k i
  have hA_nonneg : ∀ k ∈ S, 0 ≤ A k := fun k hk =>
    Finset.sum_nonneg fun i hi => mul_nonneg (hμ i hi) (hf k hk i hi)
  by_cases hzero : ∃ k₀ ∈ S, A k₀ = 0
  · obtain ⟨k₀, hk₀, hAk₀⟩ := hzero
    have hRHS : ∏ k ∈ S, A k ^ θ k = 0 :=
      Finset.prod_eq_zero hk₀ (by rw [hAk₀, Real.zero_rpow (hθ k₀ hk₀).ne'])
    rw [hRHS]
    have hLHS : ∑ i ∈ I, μ i * ∏ k ∈ S, f k i ^ θ k = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi0 : μ i * f k₀ i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg
          (fun j hj => mul_nonneg (hμ j hj) (hf k₀ hk₀ j hj))).1 hAk₀ i hi
      rcases mul_eq_zero.1 hi0 with hμi | hfi
      · rw [hμi, zero_mul]
      · have hp0 : ∏ k ∈ S, f k i ^ θ k = 0 :=
          Finset.prod_eq_zero hk₀ (by rw [hfi, Real.zero_rpow (hθ k₀ hk₀).ne'])
        rw [hp0, mul_zero]
    rw [hLHS]
  · push Not at hzero
    have hA_pos : ∀ k ∈ S, 0 < A k := fun k hk =>
      lt_of_le_of_ne (hA_nonneg k hk) (Ne.symm (hzero k hk))
    set P : ℝ := ∏ k ∈ S, A k ^ θ k
    have hP_pos : 0 < P :=
      Finset.prod_pos fun k hk => Real.rpow_pos_of_pos (hA_pos k hk) (θ k)
    rw [← div_le_one hP_pos]
    calc (∑ i ∈ I, μ i * ∏ k ∈ S, f k i ^ θ k) / P
        = ∑ i ∈ I, μ i * ∏ k ∈ S, (f k i / A k) ^ θ k := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [mul_div_assoc]
          congr 1
          have hdiv : ∀ k ∈ S, (f k i / A k) ^ θ k = f k i ^ θ k / A k ^ θ k := fun k hk =>
            Real.div_rpow (hf k hk i hi) (hA_pos k hk).le (θ k)
          rw [Finset.prod_congr rfl hdiv, Finset.prod_div_distrib]
      _ ≤ ∑ i ∈ I, μ i * ∑ k ∈ S, θ k * (f k i / A k) := by
          refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hμ i hi)
          exact Real.geom_mean_le_arith_mean_weighted S θ (fun k => f k i / A k)
            (fun k hk => (hθ k hk).le) hθsum
            (fun k hk => div_nonneg (hf k hk i hi) (hA_pos k hk).le)
      _ = ∑ k ∈ S, θ k * ((∑ i ∈ I, μ i * f k i) / A k) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.sum_div, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => by ring
      _ = ∑ k ∈ S, θ k := by
          refine Finset.sum_congr rfl fun k hk => ?_
          change θ k * (A k / A k) = θ k
          rw [div_self (hA_pos k hk).ne', mul_one]
      _ = 1 := hθsum

/-- Five-factor weighted Hölder with weights `1 - 4ε` and four copies of `ε` (`interpolation.md:169`). -/
private lemma five_factor_holder {ι : Type*} (I : Finset ι) (μ : ι → ℝ)
    (hμ : ∀ i ∈ I, 0 ≤ μ i) (f0 : ι → ℝ) (hf0 : ∀ i ∈ I, 0 ≤ f0 i)
    (fb : Fin 4 → ι → ℝ) (hfb : ∀ b, ∀ i ∈ I, 0 ≤ fb b i)
    {ε : ℝ} (hε0 : 0 < ε) (hε4 : 4 * ε < 1) :
    ∑ i ∈ I, μ i * (f0 i ^ (1 - 4 * ε) * ∏ b : Fin 4, fb b i ^ ε) ≤
      (∑ i ∈ I, μ i * f0 i) ^ (1 - 4 * ε) * ∏ b : Fin 4, (∑ i ∈ I, μ i * fb b i) ^ ε := by
  let f : Option (Fin 4) → ι → ℝ := fun k i => match k with | none => f0 i | some b => fb b i
  let θ : Option (Fin 4) → ℝ := fun k => match k with | none => 1 - 4 * ε | some _ => ε
  have hθsum : ∑ k : Option (Fin 4), θ k = 1 := by
    rw [Fintype.sum_option]
    simp only [θ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hhold := weighted_holder_finset I Finset.univ μ hμ f
    (fun k _ i hi => by cases k with | none => exact hf0 i hi | some b => exact hfb b i hi)
    θ
    (fun k _ => by cases k with | none => linarith | some _ => exact hε0)
    hθsum
  simpa [f, θ, Fintype.prod_option] using hhold

/-- Concave-power Jensen inequality on a finite probability space (`interpolation.md:170`). -/
private lemma weighted_jensen_rpow {ι : Type*} (I : Finset ι) (μ : ι → ℝ)
    (hμ : ∀ i ∈ I, 0 ≤ μ i) (hμ1 : ∑ i ∈ I, μ i = 1)
    (g : ι → ℝ) (hg : ∀ i ∈ I, 0 ≤ g i) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ∑ i ∈ I, μ i * g i ^ θ ≤ (∑ i ∈ I, μ i * g i) ^ θ := by
  rcases eq_or_lt_of_le hθ1 with rfl | hlt
  · simp [Real.rpow_one]
  · have h1θ : 0 < 1 - θ := by linarith
    have hhold := weighted_holder_finset I (Finset.univ : Finset Bool) μ hμ
      (fun b i => if b then g i else 1)
      (fun b _ i hi => by cases b <;> simp [hg i hi])
      (fun b => if b then θ else 1 - θ)
      (fun b _ => by cases b <;> simp [hθ0, h1θ])
      (by simp)
    simp only [Fintype.prod_bool, ↓reduceIte, Bool.false_eq_true, Real.one_rpow, mul_one,
      hμ1] at hhold
    exact hhold

/-- `exp (max 0 (log r)) ≤ 1 + r` for `r ≥ 0` (`interpolation.md:170`). -/
private lemma exp_max_zero_log_le {r : ℝ} (hr : 0 ≤ r) :
    Real.exp (max 0 (Real.log r)) ≤ 1 + r := by
  by_cases h1 : r ≤ 1
  · have hlog : Real.log r ≤ 0 := by
      rcases eq_or_lt_of_le hr with rfl | hrpos
      · simp
      · exact Real.log_nonpos hr h1
    rw [max_eq_left hlog, Real.exp_zero]
    linarith
  · push Not at h1
    have hrpos : 0 < r := lt_trans zero_lt_one h1
    have hlog : 0 ≤ Real.log r := Real.log_nonneg h1.le
    rw [max_eq_right hlog, Real.exp_log hrpos]
    linarith

/-! ## §2. Quadrature margin and ordinary root label bounds -/

/-- Strict interior margin for a priority quadrature and `p₀` (`AHHidden.lean:221`). -/
private lemma quad_margin {d m : ℕ} (hd : 2 ≤ d) (Qd : Quadrature d m) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ l : Fin m, δ ≤ Qd.node l ∧ Qd.node l ≤ 1 - δ) ∧
      δ ≤ p0 d ∧ p0 d ≤ 1 - δ := by
  have hm : 0 < m := by
    by_contra h
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h
    subst hm0
    have h0 := Qd.exact 0 (by omega)
    simp at h0
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let δ₁ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun l => min (Qd.node l) (1 - Qd.node l))
  have hδ₁_pos : 0 < δ₁ := by
    rw [Finset.lt_inf'_iff]
    intro l _
    exact lt_min (Qd.node_mem l).1 (by linarith [(Qd.node_mem l).2])
  have hp0_pos : 0 < p0 d := by
    unfold p0
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    positivity
  have hp0_lt1 : p0 d < 1 := by
    unfold p0
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    rw [div_lt_one (by linarith)]
    linarith
  refine ⟨min δ₁ (min (p0 d) (1 - p0 d)),
    lt_min hδ₁_pos (lt_min hp0_pos (by linarith)), ?_, ?_, ?_⟩
  · intro l
    have hl : δ₁ ≤ min (Qd.node l) (1 - Qd.node l) := Finset.inf'_le _ (Finset.mem_univ l)
    have hmin : min δ₁ (min (p0 d) (1 - p0 d)) ≤ δ₁ := min_le_left _ _
    constructor
    · exact le_trans hmin (le_trans hl (min_le_left _ _))
    · have : min δ₁ (min (p0 d) (1 - p0 d)) ≤ 1 - Qd.node l :=
        le_trans hmin (le_trans hl (min_le_right _ _))
      linarith
  · exact le_trans (min_le_right _ _) (min_le_left _ _)
  · have : min δ₁ (min (p0 d) (1 - p0 d)) ≤ 1 - p0 d :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    linarith

/-- Sum of `ℕ`-valued function equals `1` iff it equals `1` at a unique point. -/
private lemma nat_sum_eq_one_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℕ)
    (h : ∑ k : ι, f k = 1) : ∃ k₀ : ι, f k₀ = 1 ∧ ∀ k : ι, k ≠ k₀ → f k = 0 := by
  have hex : ∃ k₀ : ι, 0 < f k₀ := by
    by_contra hall
    push Not at hall
    have h0 : ∑ k : ι, f k = 0 :=
      Finset.sum_eq_zero fun k _ => Nat.eq_zero_of_le_zero (hall k)
    omega
  obtain ⟨k₀, hk₀⟩ := hex
  have hsplit := Finset.add_sum_erase Finset.univ f (Finset.mem_univ k₀)
  rw [h] at hsplit
  have hfk0 : f k₀ = 1 := by omega
  have hrest : ∑ k ∈ Finset.univ.erase k₀, f k = 0 := by omega
  refine ⟨k₀, hfk0, fun k hne => ?_⟩
  exact (Finset.sum_eq_zero_iff.1 hrest) k (Finset.mem_erase.2 ⟨hne, Finset.mem_univ k⟩)

/-- Unique addressing slot for an ordinary root (`SCInterpDefs.lean:105–138`). -/
private lemma ordRoot_unique_slot {V : Type*} [Fintype V] [DecidableEq V] {d m t : ℕ}
    (P : DirectedProblem V d) (Qd : Quadrature d m) (w : Word d t) (ρ : Fin t → Fin m)
    {i : V} (hi : i ∈ ordRoots P w) :
    ∃ (k₀ : Fin t) (s₀ : Fin d),
      dirD P Qd w ρ i = Qd.node (ρ (Fin.rev k₀)) - p0 d ∧
      dirE P Qd w ρ i = markOf (letterAt w k₀) s₀ - Qd.node (ρ (Fin.rev k₀)) := by
  have haddr : addrCount P w i = 1 := (Finset.mem_filter.1 hi).2.1
  obtain ⟨k₀, hk₀, hrest⟩ := nat_sum_eq_one_iff (fun k => (slotsTo P w k i).card) haddr
  obtain ⟨s₀, hs₀⟩ := Finset.card_eq_one.1 hk₀
  refine ⟨k₀, s₀, ?_, ?_⟩
  · unfold dirD
    rw [Finset.sum_eq_single k₀]
    · rw [hk₀]; simp [dirDs]
    · intro k _ hne; rw [hrest k hne]; simp
    · intro h; exact absurd (Finset.mem_univ k₀) h
  · unfold dirE
    rw [Finset.sum_eq_single k₀]
    · rw [hs₀, Finset.sum_singleton]; rfl
    · intro k _ hne
      have hempty : slotsTo P w k i = ∅ := Finset.card_eq_zero.1 (hrest k hne)
      rw [hempty, Finset.sum_empty]
    · intro h; exact absurd (Finset.mem_univ k₀) h

/-- Base and real-test labels of an ordinary root lie strictly in `(0, 1)` (`SCInterpDefs.lean:138`). -/
private lemma ordRoot_lab_bounds {V : Type*} [Fintype V] [DecidableEq V] {d m t : ℕ}
    (P : DirectedProblem V d) (Qd : Quadrature d m) (w : Word d t) (ρ : Fin t → Fin m)
    {δ : ℝ} (hδ_node : ∀ l : Fin m, δ ≤ Qd.node l ∧ Qd.node l ≤ 1 - δ)
    (hδ_p0_lo : δ ≤ p0 d) (hδ_p0_hi : p0 d ≤ 1 - δ)
    {x₀ : ℝ} (hx₀0 : 0 ≤ x₀) (hx₀1 : x₀ ≤ 1)
    {aT : ℝ} (haT0 : 0 < aT) (haT : aT ≤ δ / 2)
    {i : V} (hi : i ∈ ordRoots P w) :
    (δ ≤ rootLabR P Qd w ρ x₀ 0 i ∧ rootLabR P Qd w ρ x₀ 0 i ≤ 1 - δ) ∧
      ∀ b : Fin 4,
        δ / 2 ≤ rootLabR P Qd w ρ (x₀ + (testPt aT b).1) (testPt aT b).2 i ∧
        rootLabR P Qd w ρ (x₀ + (testPt aT b).1) (testPt aT b).2 i ≤ 1 - δ / 2 := by
  obtain ⟨k₀, s₀, hD, hE⟩ := ordRoot_unique_slot P Qd w ρ hi
  set r := Qd.node (ρ (Fin.rev k₀))
  set M := markOf (letterAt w k₀) s₀
  have hr_lo : δ ≤ r := (hδ_node _).1
  have hr_hi : r ≤ 1 - δ := (hδ_node _).2
  have hM0 : 0 ≤ M := by unfold M markOf; split_ifs <;> norm_num
  have hM1 : M ≤ 1 := by unfold M markOf; split_ifs <;> norm_num
  have hbase_eq : rootLabR P Qd w ρ x₀ 0 i = (1 - x₀) * p0 d + x₀ * r := by
    unfold rootLabR; rw [hD]; ring
  have hbase_lo : δ ≤ rootLabR P Qd w ρ x₀ 0 i := by
    rw [hbase_eq]; nlinarith
  have hbase_hi : rootLabR P Qd w ρ x₀ 0 i ≤ 1 - δ := by
    rw [hbase_eq]; nlinarith
  have hδ0 : 0 ≤ δ := by linarith
  have hr0 : 0 ≤ r := by linarith
  have hr1 : r ≤ 1 := by linarith
  have hp0 : 0 ≤ p0 d := by linarith
  have hp1 : p0 d ≤ 1 := by linarith
  have hD_abs : |dirD P Qd w ρ i| ≤ 1 := by
    rw [hD, abs_le]; constructor <;> linarith
  have hE_abs : |dirE P Qd w ρ i| ≤ 1 := by
    rw [hE, abs_le]; constructor <;> linarith
  refine ⟨⟨hbase_lo, hbase_hi⟩, fun b => ?_⟩
  have hstep : rootLabR P Qd w ρ (x₀ + (testPt aT b).1) (testPt aT b).2 i =
      rootLabR P Qd w ρ x₀ 0 i + (testPt aT b).1 * dirD P Qd w ρ i +
        (testPt aT b).2 * dirE P Qd w ρ i := by
    unfold rootLabR; ring
  rw [hstep]
  have hD1 : -1 ≤ dirD P Qd w ρ i ∧ dirD P Qd w ρ i ≤ 1 := abs_le.1 hD_abs
  have hE1 : -1 ≤ dirE P Qd w ρ i ∧ dirE P Qd w ρ i ≤ 1 := abs_le.1 hE_abs
  have htest : (testPt aT b).1 = aT ∧ (testPt aT b).2 = 0 ∨
      (testPt aT b).1 = -aT ∧ (testPt aT b).2 = 0 ∨
      (testPt aT b).1 = 0 ∧ (testPt aT b).2 = aT ∨
      (testPt aT b).1 = 0 ∧ (testPt aT b).2 = -aT := by
    fin_cases b
    · left; simp [testPt]
    · right; left; simp [testPt]
    · right; right; left; simp [testPt]
    · right; right; right; simp [testPt]
  rcases htest with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rw [h1, h2] <;> constructor <;> nlinarith

/-! ## §3. `Fw` algebra and the segment ODE / first-root bound -/

/-- `ellC d (u : ℂ) b ≠ 0` for `u ∈ [0, 1)` (`SCSparseDefs.lean:94`). -/
private lemma ellC_ofReal_ne_zero {d : ℕ} (hd : 2 ≤ d) {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1)
    (b : Bool) : SCSparse.ellC d (u : ℂ) b ≠ 0 := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  unfold SCSparse.ellC SCSparse.xSpin
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hpos : (0 : ℝ) < 1 + u * (1 / ((d : ℝ) - 1)) := by positivity
    have hcast : (1 : ℂ) + (u : ℂ) * ((1 / ((d : ℝ) - 1) : ℝ) : ℂ) =
        ((1 + u * (1 / ((d : ℝ) - 1)) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast]
    exact Complex.ofReal_ne_zero.2 hpos.ne'
  · simp only [↓reduceIte]
    have hpos : (0 : ℝ) < 1 - u := by linarith
    have hcast : (1 : ℂ) + (u : ℂ) * ((-1 : ℝ) : ℂ) = ((1 - u : ℝ) : ℂ) := by push_cast; ring
    rw [hcast]
    exact Complex.ofReal_ne_zero.2 hpos.ne'

/-- Single-coordinate affineness of `SCSparse.fNum` (`SCSparseDefs.lean:182`). -/
private lemma fNum_update_affine {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (X : Finset V) (d : ℕ) (u : V → ℝ) (Y' D ω : Finset V)
    (y : V → ℂ) {i : V} (hi : i ∈ Y') :
    ∃ A B : ℂ, ∀ z : ℂ, SCSparse.fNum H X d u Y' D ω (Function.update y i z) = A + z * B := by
  set J := SCArms.jSet H (SCArms.extAct d X u) D ω
  let c : Finset V → ℂ := fun I => ((∏ v ∈ I, SCArms.extAct d X u v : ℝ) : ℂ)
  let R : Finset V → ℂ := fun I =>
    ∏ k ∈ Y'.erase i, SCSparse.ellC d (y k) (decide (k ∈ I)) /
      SCSparse.ellC d (u k : ℂ) (decide (k ∈ I))
  let e : Finset V → ℂ := fun I => SCSparse.ellC d (u i : ℂ) (decide (i ∈ I))
  let x : Finset V → ℂ := fun I => (SCSparse.xSpin d (decide (i ∈ I)) : ℂ)
  refine ⟨∑ I ∈ indepSets H J, c I * (1 / e I) * R I,
    ∑ I ∈ indepSets H J, c I * (x I / e I) * R I, fun z => ?_⟩
  unfold SCSparse.fNum
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [← Finset.mul_prod_erase Y' _ hi]
  have hrest : ∏ k ∈ Y'.erase i, SCSparse.ellC d (Function.update y i z k) (decide (k ∈ I)) /
      SCSparse.ellC d (u k : ℂ) (decide (k ∈ I)) = R I :=
    Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hrest, Function.update_self]
  show c I * (SCSparse.ellC d z (decide (i ∈ I)) / e I * R I) =
    c I * (1 / e I) * R I + z * (c I * (x I / e I) * R I)
  unfold SCSparse.ellC
  rw [add_div]
  ring

/-- `SCSparse.Fw` is multiaffine in `Y'` (`SCSparseDefs.lean:190`). -/
private lemma fw_isMultiAffine {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (X : Finset V) (d : ℕ) (u : V → ℝ) (Y' D ω : Finset V) :
    SCSparse.IsMultiAffine Y' (SCSparse.Fw H X d u Y' D ω) := by
  refine ⟨fun y y' hyy' => ?_, fun i hi y => ?_⟩
  · unfold SCSparse.Fw SCSparse.fNum
    congr 1
    refine Finset.sum_congr rfl fun I _ => ?_
    congr 1
    exact Finset.prod_congr rfl fun k hk => by rw [hyy' k hk]
  · obtain ⟨A, B, hAB⟩ := fNum_update_affine H X d u Y' D ω y hi
    have hy : y = Function.update y i (y i) := (Function.update_eq_self i y).symm
    unfold SCSparse.dPart SCSparse.Fw
    conv_lhs => rw [hy]
    rw [hAB (y i), hAB 0, hAB 1]
    ring

/-- Real-positivity of `SCSparse.fNum` on `[0, 1]^{Y'}` (`SCSparseDefs.lean:182`). -/
private lemma fNum_cl_real_pos {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (X : Finset V) {d : ℕ} (hd : 2 ≤ d) (u : V → ℝ) (Y' D ω : Finset V)
    (hact : ∀ v, 0 ≤ SCArms.extAct d X u v) (hu : ∀ i ∈ Y', 0 ≤ u i ∧ u i < 1)
    (x : V → ℝ) (hx : ∀ i ∈ Y', 0 ≤ x i ∧ x i ≤ 1) :
    ∃ r : ℝ, 0 < r ∧ SCSparse.fNum H X d u Y' D ω (SCSparse.cl x) = (r : ℂ) := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  let ellR : ℝ → Bool → ℝ := fun y b => 1 + y * SCSparse.xSpin d b
  have hell_eq : ∀ (y : ℝ) (b : Bool), SCSparse.ellC d (y : ℂ) b = ((ellR y b : ℝ) : ℂ) := by
    intro y b; simp [SCSparse.ellC, ellR]
  have hell_u_pos : ∀ i ∈ Y', ∀ b : Bool, 0 < ellR (u i) b := by
    intro i hi b
    unfold ellR SCSparse.xSpin
    cases b
    · have : 0 ≤ u i * (1 / ((d : ℝ) - 1)) := mul_nonneg (hu i hi).1 (by positivity)
      simp only [Bool.false_eq_true, if_false]; linarith
    · simp only [if_true]; linarith [(hu i hi).2]
  have hell_x_nn : ∀ i ∈ Y', ∀ b : Bool, 0 ≤ ellR (x i) b := by
    intro i hi b
    unfold ellR SCSparse.xSpin
    cases b
    · have : 0 ≤ x i * (1 / ((d : ℝ) - 1)) := mul_nonneg (hx i hi).1 (by positivity)
      simp only [Bool.false_eq_true, if_false]; linarith
    · simp only [if_true]; linarith [(hx i hi).2]
  have hell_x_false_pos : ∀ i ∈ Y', 0 < ellR (x i) false := by
    intro i hi
    unfold ellR SCSparse.xSpin
    have : 0 ≤ x i * (1 / ((d : ℝ) - 1)) := mul_nonneg (hx i hi).1 (by positivity)
    simp only [Bool.false_eq_true, if_false]; linarith
  set J := SCArms.jSet H (SCArms.extAct d X u) D ω
  set r : ℝ := ∑ I ∈ indepSets H J, (∏ v ∈ I, SCArms.extAct d X u v) *
      ∏ i ∈ Y', ellR (x i) (decide (i ∈ I)) / ellR (u i) (decide (i ∈ I)) with hr_def
  refine ⟨r, ?_, ?_⟩
  · have h0 : (∅ : Finset V) ∈ indepSets H J := SCClock.empty_mem_indepSets J
    have hterm_pos : 0 < (∏ v ∈ (∅ : Finset V), SCArms.extAct d X u v) *
        ∏ i ∈ Y', ellR (x i) (decide (i ∈ (∅ : Finset V))) /
          ellR (u i) (decide (i ∈ (∅ : Finset V))) := by
      rw [Finset.prod_empty, one_mul]
      refine Finset.prod_pos fun i hi => ?_
      simp only [Finset.notMem_empty, decide_false]
      exact div_pos (hell_x_false_pos i hi) (hell_u_pos i hi false)
    have hterm_nn : ∀ I ∈ indepSets H J, 0 ≤ (∏ v ∈ I, SCArms.extAct d X u v) *
        ∏ i ∈ Y', ellR (x i) (decide (i ∈ I)) / ellR (u i) (decide (i ∈ I)) := fun I _ =>
      mul_nonneg (Finset.prod_nonneg fun v _ => hact v)
        (Finset.prod_nonneg fun i hi => div_nonneg (hell_x_nn i hi _) (hell_u_pos i hi _).le)
    exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum hterm_nn h0)
  · unfold SCSparse.fNum
    rw [hr_def]
    push_cast
    refine Finset.sum_congr rfl fun I _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [SCSparse.cl, hell_eq]

/-- `Fw (cl u) = 1` and `Fw (cl x) = ‖Fw (cl x)‖` for real `x ∈ [0, 1]^{Y'}` (`SCSparseDefs.lean:190`). -/
private lemma fw_cl_u_eq_one_and_real_pos {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) {d : ℕ} (hd : 2 ≤ d)
    (u : V → ℝ) (Y' D ω : Finset V)
    (hact : ∀ v, 0 ≤ SCArms.extAct d X u v) (hu : ∀ i ∈ Y', 0 ≤ u i ∧ u i < 1) :
    SCSparse.Fw H X d u Y' D ω (SCSparse.cl u) = 1 ∧
      ∀ x : V → ℝ, (∀ i ∈ Y', 0 ≤ x i ∧ x i ≤ 1) →
        SCSparse.Fw H X d u Y' D ω (SCSparse.cl x) =
          ((‖SCSparse.Fw H X d u Y' D ω (SCSparse.cl x)‖ : ℝ) : ℂ) := by
  obtain ⟨ru, hru, hfu⟩ := fNum_cl_real_pos H X hd u Y' D ω hact hu u
    (fun i hi => ⟨(hu i hi).1, (hu i hi).2.le⟩)
  refine ⟨?_, fun x hx => ?_⟩
  · unfold SCSparse.Fw
    rw [hfu, div_self (Complex.ofReal_ne_zero.2 hru.ne')]
  · obtain ⟨rx, hrx, hfx⟩ := fNum_cl_real_pos H X hd u Y' D ω hact hu x hx
    have hq_pos : 0 < rx / ru := div_pos hrx hru
    have hFw : SCSparse.Fw H X d u Y' D ω (SCSparse.cl x) = ((rx / ru : ℝ) : ℂ) := by
      unfold SCSparse.Fw
      rw [hfx, hfu, Complex.ofReal_div]
    rw [hFw, Complex.norm_real, Real.norm_of_nonneg hq_pos.le]

/-- `dPart F i` stays multiaffine on `Y'` (`SCSparseDefs.lean:129`). -/
private lemma isMultiAffine_dPart {V : Type*} [DecidableEq V] (Y' : Finset V)
    (F : (V → ℂ) → ℂ) (hF : SCSparse.IsMultiAffine Y' F) (i : V) :
    SCSparse.IsMultiAffine Y' (SCSparse.dPart F i) := by
  refine ⟨?_, ?_⟩
  · intro y y' hyy'
    have hupd : ∀ c : ℂ, F (Function.update y i c) = F (Function.update y' i c) := fun c =>
      hF.1 _ _ fun k hk => by
        by_cases hki : k = i
        · subst hki; simp
        · simp [Function.update_of_ne hki, hyy' k hk]
    simp only [SCSparse.dPart, hupd 1, hupd 0]
  · intro k hk y
    by_cases hki : k = i
    · subst hki
      have hconst : ∀ c : ℂ, SCSparse.dPart F k (Function.update y k c) = SCSparse.dPart F k y :=
        fun c => by simp only [SCSparse.dPart, Function.update_idem]
      change SCSparse.dPart F k y =
        SCSparse.dPart F k (Function.update y k 0) +
          y k * (SCSparse.dPart F k (Function.update y k 1) -
            SCSparse.dPart F k (Function.update y k 0))
      rw [hconst 0, hconst 1]
      ring
    · have h1 := hF.2 k hk (Function.update y i 1)
      have h0 := hF.2 k hk (Function.update y i 0)
      rw [Function.update_of_ne hki] at h1 h0
      have hc : ∀ a b : ℂ,
          Function.update (Function.update y i a) k b =
            Function.update (Function.update y k b) i a := fun a b =>
        Function.update_comm (Ne.symm hki) a b y
      simp only [SCSparse.dPart] at h1 h0 ⊢
      rw [hc 1 0, hc 1 1] at h1
      rw [hc 0 0, hc 0 1] at h0
      rw [h1, h0]
      ring

/-- Directional derivative of a multiaffine function along a real line (`SCSparseDefs.lean:133`). -/
private lemma hasDerivAt_line_ma {V : Type*} [DecidableEq V] (Y' : Finset V)
    (F : (V → ℂ) → ℂ) (hF : SCSparse.IsMultiAffine Y' F) (a h : V → ℂ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => F (fun v => a v + (t : ℂ) * h v))
      (∑ i ∈ Y', SCSparse.dPart F i (fun v => a v + (θ : ℂ) * h v) * h i) θ := by
  induction Y' using Finset.induction_on generalizing F with
  | empty =>
    have hconst : (fun t : ℝ => F (fun v => a v + (t : ℂ) * h v)) = fun _ => F a := by
      funext t
      exact hF.1 _ _ fun _ hi => absurd hi (Finset.notMem_empty _)
    rw [hconst, Finset.sum_empty]
    exact hasDerivAt_const θ (F a)
  | @insert j S hj ih =>
    let G₀ : (V → ℂ) → ℂ := fun y => F (Function.update y j 0)
    let G₁ : (V → ℂ) → ℂ := SCSparse.dPart F j
    have hG₀ : SCSparse.IsMultiAffine S G₀ := by
      refine ⟨?_, ?_⟩
      · intro y y' hyy'
        exact hF.1 _ _ fun k hk => by
          rcases Finset.mem_insert.1 hk with rfl | hkS
          · simp
          · have hkj : k ≠ j := fun h => hj (h ▸ hkS)
            simp [Function.update_of_ne hkj, hyy' k hkS]
      · intro k hkS y
        have hkj : k ≠ j := fun h => hj (h ▸ hkS)
        have hstep := hF.2 k (Finset.mem_insert_of_mem hkS) (Function.update y j 0)
        rw [Function.update_of_ne hkj] at hstep
        have hc : ∀ b : ℂ,
            Function.update (Function.update y j 0) k b =
              Function.update (Function.update y k b) j 0 := fun b =>
          Function.update_comm (Ne.symm hkj) 0 b y
        simp only [G₀, SCSparse.dPart] at hstep ⊢
        rw [hc 0, hc 1] at hstep
        exact hstep
    have hG₁ : SCSparse.IsMultiAffine S G₁ := by
      have hG₁_ins := isMultiAffine_dPart (insert j S) F hF j
      refine ⟨?_, fun k hkS => hG₁_ins.2 k (Finset.mem_insert_of_mem hkS)⟩
      intro y y' hyy'
      have hupd : ∀ c : ℂ, F (Function.update y j c) = F (Function.update y' j c) := fun c =>
        hF.1 _ _ fun k hk => by
          rcases Finset.mem_insert.1 hk with rfl | hkS
          · simp
          · have hkj : k ≠ j := fun h => hj (h ▸ hkS)
            simp [Function.update_of_ne hkj, hyy' k hkS]
      simp only [G₁, SCSparse.dPart, hupd 1, hupd 0]
    have hsplit : ∀ y : V → ℂ, F y = G₀ y + y j * G₁ y := hF.2 j (Finset.mem_insert_self j S)
    have hd_off : ∀ k ∈ S, ∀ y : V → ℂ,
        SCSparse.dPart F k y = SCSparse.dPart G₀ k y + y j * SCSparse.dPart G₁ k y := by
      intro k hkS y
      have hjk : j ≠ k := fun h => hj (h ▸ hkS)
      simp only [SCSparse.dPart]
      rw [hsplit (Function.update y k 1), hsplit (Function.update y k 0),
        Function.update_of_ne hjk, Function.update_of_ne hjk]
      ring
    have hz : HasDerivAt (fun t : ℝ => a j + (t : ℂ) * h j) (h j) θ := by
      simpa using (((hasDerivAt_id θ).ofReal_comp).mul_const (h j)).const_add (a j)
    have hcomb := (ih G₀ hG₀).add (hz.mul (ih G₁ hG₁))
    have hfun : (fun t : ℝ => F (fun v => a v + (t : ℂ) * h v)) =
        fun t : ℝ => G₀ (fun v => a v + (t : ℂ) * h v) +
          (a j + (t : ℂ) * h j) * G₁ (fun v => a v + (t : ℂ) * h v) :=
      funext fun t => hsplit (fun v => a v + (t : ℂ) * h v)
    rw [hfun]
    refine hcomb.congr_deriv ?_
    rw [Finset.sum_insert hj]
    set zθ : V → ℂ := fun v => a v + (θ : ℂ) * h v
    have hsum_eq :
        ∑ k ∈ S, SCSparse.dPart F k zθ * h k =
          (∑ k ∈ S, SCSparse.dPart G₀ k zθ * h k) +
            zθ j * ∑ k ∈ S, SCSparse.dPart G₁ k zθ * h k := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hkS => ?_
      rw [hd_off k hkS zθ]
      ring
    rw [hsum_eq]
    change (∑ k ∈ S, SCSparse.dPart G₀ k zθ * h k) +
        (h j * G₁ zθ + zθ j * ∑ k ∈ S, SCSparse.dPart G₁ k zθ * h k) =
      G₁ zθ * h j + ((∑ k ∈ S, SCSparse.dPart G₀ k zθ * h k) +
        zθ j * ∑ k ∈ S, SCSparse.dPart G₁ k zθ * h k)
    ring

/-- Segment ODE: if a multiaffine `F` with `F u = 1` does not vanish on `[u, y]`, `exp(logSeg) = F y`. -/
private lemma exp_logSeg_of_segment_ne_zero {V : Type*} [DecidableEq V] (Y' : Finset V)
    (F : (V → ℂ) → ℂ) (u y : V → ℂ) (hF : SCSparse.IsMultiAffine Y' F) (hFu : F u = 1)
    (hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, F (fun v => u v + (t : ℂ) * (y v - u v)) ≠ 0) :
    Complex.exp (SCSparse.logSeg F Y' u y) = F y := by
  let h : V → ℂ := fun v => y v - u v
  let z : ℝ → V → ℂ := fun t v => u v + (t : ℂ) * h v
  let φ : ℝ → ℂ := fun t => ∑ i ∈ Y', SCSparse.gradLog F i (z t) * h i
  let g : ℝ → ℂ := fun t => ∫ θ in (0 : ℝ)..t, φ θ
  let G : ℝ → ℂ := fun t => Complex.exp (-g t) * F (z t)
  let U : Set ℝ := {t : ℝ | F (z t) ≠ 0}
  have hIccU : Set.Icc (0 : ℝ) 1 ⊆ U := hne
  have hFd : ∀ t : ℝ, HasDerivAt (fun s => F (z s))
      (∑ i ∈ Y', SCSparse.dPart F i (z t) * h i) t :=
    fun t => hasDerivAt_line_ma Y' F hF u h t
  have hFc : Continuous (fun s => F (z s)) :=
    continuous_iff_continuousAt.2 fun t => (hFd t).continuousAt
  have hdi_c : ∀ i ∈ Y', Continuous (fun s => SCSparse.dPart F i (z s)) := fun i _ =>
    continuous_iff_continuousAt.2 fun t =>
      (hasDerivAt_line_ma Y' (SCSparse.dPart F i) (isMultiAffine_dPart Y' F hF i) u h t).continuousAt
  have hUo : IsOpen U := isOpen_ne.preimage hFc
  have hφ_cont : ContinuousOn φ U :=
    continuousOn_finsetSum Y' fun i hi =>
      ((hdi_c i hi).continuousOn.div hFc.continuousOn fun _ ht => ht).mul continuousOn_const
  have hφ_Icc : ContinuousOn φ (Set.Icc (0 : ℝ) 1) := hφ_cont.mono hIccU
  have hGd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt G 0 t := by
    intro t ht
    have hφ_int : IntervalIntegrable φ volume 0 t := by
      refine (hφ_Icc.mono ?_).intervalIntegrable
      rw [Set.uIcc_of_le ht.1]
      exact Set.Icc_subset_Icc_right ht.2
    have hφ_meas : StronglyMeasurableAtFilter φ (𝓝 t) volume :=
      hφ_cont.stronglyMeasurableAtFilter hUo t (hIccU ht)
    have hφ_at : ContinuousAt φ t := hφ_cont.continuousAt (hUo.mem_nhds (hIccU ht))
    have hgd : HasDerivAt g (φ t) t :=
      intervalIntegral.integral_hasDerivAt_right hφ_int hφ_meas hφ_at
    have hFt : F (z t) ≠ 0 := hIccU ht
    have hsum : ∑ i ∈ Y', SCSparse.dPart F i (z t) * h i = F (z t) * φ t := by
      simp only [φ, SCSparse.gradLog, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, mul_div_cancel₀ _ hFt]
    refine (hgd.neg.cexp.mul (hFd t)).congr_deriv ?_
    rw [hsum]
    ring
  have hG_cont : ContinuousOn G (Set.Icc (0 : ℝ) 1) := fun t ht =>
    (hGd t ht).continuousAt.continuousWithinAt
  have hG_eq : G 1 = G 0 :=
    constant_of_has_deriv_right_zero hG_cont
      (fun t ht => (hGd t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
      1 (Set.right_mem_Icc.2 zero_le_one)
  have hz0 : z 0 = u := funext fun v => by simp [z]
  have hz1 : z 1 = y := funext fun v => by simp [z, h]
  have hG0 : G 0 = 1 := by simp [G, g, hz0, hFu]
  have hG1 : Complex.exp (-SCSparse.logSeg F Y' u y) * F y = 1 := by
    simpa [G, g, SCSparse.logSeg, z, h, hz1, hG0] using hG_eq
  calc Complex.exp (SCSparse.logSeg F Y' u y)
      = Complex.exp (SCSparse.logSeg F Y' u y) *
          (Complex.exp (-SCSparse.logSeg F Y' u y) * F y) := by rw [hG1, mul_one]
    _ = (Complex.exp (SCSparse.logSeg F Y' u y) *
          Complex.exp (-SCSparse.logSeg F Y' u y)) * F y := by ring
    _ = F y := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

/-- Uniform bound on `‖logSeg‖` along `[0, 1]` prevents zeros and yields `‖F(u+dir)‖ ≤ exp M`. -/
private lemma norm_le_exp_of_logSeg_bound {V : Type*} [DecidableEq V] (Y' : Finset V)
    (F : (V → ℂ) → ℂ) (u dir : V → ℂ) (M : ℝ)
    (hF : SCSparse.IsMultiAffine Y' F) (hFu : F u = 1)
    (hlog : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖SCSparse.logSeg F Y' u (fun v => u v + (s : ℂ) * dir v)‖ ≤ M) :
    ‖F (fun v => u v + dir v)‖ ≤ Real.exp M := by
  let z : ℝ → V → ℂ := fun t v => u v + (t : ℂ) * dir v
  let g : ℝ → ℂ := fun t => F (z t)
  have hgc : Continuous g :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_line_ma Y' F hF u dir t).continuousAt
  have hg0 : g 0 = 1 := by
    have hz0 : z 0 = u := funext fun v => by simp [z]
    simp [g, hz0, hFu]
  have hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≠ 0 := by
    by_contra hex
    push Not at hex
    let S : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ {t | g t = 0}
    have hS_ne : S.Nonempty := by
      obtain ⟨t, ht, hgt⟩ := hex
      exact ⟨t, ht, hgt⟩
    have hS_cl : IsClosed S := isClosed_Icc.inter (isClosed_eq hgc continuous_const)
    have hS_bdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
    set t₀ := sInf S
    have ht₀_mem : t₀ ∈ S := hS_cl.csInf_mem hS_ne hS_bdd
    have ht₀_0 : 0 ≤ t₀ := ht₀_mem.1.1
    have ht₀_1 : t₀ ≤ 1 := ht₀_mem.1.2
    have hgt₀ : g t₀ = 0 := ht₀_mem.2
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_0 fun h0 => by
      have : g 0 = 0 := h0 ▸ hgt₀
      rw [hg0] at this
      exact one_ne_zero this
    have hlb : ∀ s ∈ Set.Ico (0 : ℝ) t₀, Real.exp (-M) ≤ ‖g s‖ := by
      intro s hs
      have hseg_ne : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
          F (fun v => u v + (θ : ℂ) * (z s v - u v)) ≠ 0 := by
        intro θ hθ
        have hfun : (fun v => u v + (θ : ℂ) * (z s v - u v)) = z (θ * s) := by
          funext v; simp only [z]; push_cast; ring
        rw [hfun]
        intro hzero
        have hθs_mem : θ * s ∈ S := by
          refine ⟨⟨mul_nonneg hθ.1 hs.1, ?_⟩, hzero⟩
          calc θ * s ≤ 1 * s := mul_le_mul_of_nonneg_right hθ.2 hs.1
            _ = s := one_mul s
            _ ≤ 1 := hs.2.le.trans ht₀_1
        have hle : t₀ ≤ θ * s := csInf_le hS_bdd hθs_mem
        have hlt : θ * s < t₀ := by
          calc θ * s ≤ 1 * s := mul_le_mul_of_nonneg_right hθ.2 hs.1
            _ = s := one_mul s
            _ < t₀ := hs.2
        exact absurd hle (not_le.2 hlt)
      have hexp := exp_logSeg_of_segment_ne_zero Y' F u (z s) hF hFu hseg_ne
      have hnorm : ‖g s‖ = Real.exp (SCSparse.logSeg F Y' u (z s)).re := by
        change ‖F (z s)‖ = _
        rw [← hexp, Complex.norm_exp]
      rw [hnorm]
      refine Real.exp_le_exp.2 ?_
      have hbd := hlog s ⟨hs.1, hs.2.le.trans ht₀_1⟩
      have hre : -(SCSparse.logSeg F Y' u (z s)).re ≤ ‖SCSparse.logSeg F Y' u (z s)‖ :=
        (neg_le_abs _).trans (Complex.abs_re_le_norm _)
      linarith
    have hcont_at : ContinuousAt (fun t => ‖g t‖) t₀ := hgc.norm.continuousAt
    rw [Metric.continuousAt_iff] at hcont_at
    obtain ⟨δ, hδ_pos, hδ⟩ := hcont_at (Real.exp (-M)) (Real.exp_pos _)
    set s := max 0 (t₀ - δ / 2)
    have hs0 : 0 ≤ s := le_max_left _ _
    have hst₀ : s < t₀ := max_lt ht₀_pos (by linarith)
    have hdist : dist s t₀ < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.2 hst₀)]
      have : t₀ - δ / 2 ≤ s := le_max_right _ _
      linarith
    have hlt := hδ hdist
    rw [hgt₀, norm_zero, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
    exact absurd (hlb s ⟨hs0, hst₀⟩) (not_le.2 hlt)
  have hz1 : z 1 = fun v => u v + dir v := funext fun v => by simp [z]
  have hseg1 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      F (fun v => u v + (t : ℂ) * ((fun v => u v + dir v) v - u v)) ≠ 0 := by
    intro t ht
    have hfun : (fun v => u v + (t : ℂ) * ((u v + dir v) - u v)) = z t := by
      funext v; simp [z]
    rw [hfun]
    exact hne t ht
  have hexp1 := exp_logSeg_of_segment_ne_zero Y' F u (fun v => u v + dir v) hF hFu hseg1
  rw [← hexp1, Complex.norm_exp]
  refine Real.exp_le_exp.2 ?_
  have h1 := hlog 1 ⟨zero_le_one, le_rfl⟩
  have heq : (fun v => u v + ((1 : ℝ) : ℂ) * dir v) = fun v => u v + dir v := by
    funext v; simp
  rw [heq] at h1
  exact (Complex.re_le_norm _).trans h1

/-! ## §4. Exterior tilt identity, isolated-vertex factorization, and score bridge -/

/-- Roots belong to `SCClkRows.extV P l` (`SCForestDefs.lean:105`, `SCClkRowsDefs.lean:107`). -/
private lemma root_mem_extV {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (l : List V) {i : V} (hi : i ∈ SCForest.exX P l) :
    i ∈ SCClkRows.extV P l := by
  have h : i ∉ l.toFinset ∧ ∃ v ∈ l.toFinset, P.GS.Adj v i := by
    simpa [SCForest.exX, SCForest.extRoots] using hi
  obtain ⟨hil, v, -, hvi⟩ := h
  have hvi' : P.G.Adj v i ∧ v ∈ P.S ∧ i ∈ P.S := hvi
  exact Finset.mem_sdiff.2 ⟨hvi'.2.2, hil⟩

/-- `AH.Xsp J (some i) = SCSparse.xSpin d (decide (i ∈ J))` (`AHPivotData.lean:163`). -/
private lemma Xsp_eq_xSpin {V : Type*} [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    (J : Finset V) (i : V) :
    AH.Xsp (d := d) J (some i) = SCSparse.xSpin d (decide (i ∈ J)) := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (d : ℝ) ≠ 0 := by linarith
  have e : AH.Xsp (d := d) J (some i) = (1 - (if i ∈ J then (1 : ℝ) else 0)) / qd d - 1 := rfl
  rw [e]
  unfold SCSparse.xSpin
  by_cases hi : i ∈ J
  · simp [hi]
  · simp only [hi, ↓reduceIte, decide_false, Bool.false_eq_true, sub_zero]
    unfold qd
    field_simp
    ring

/-- `SCArms.extAct` coincides with `SCScores.labAct` (`SCArmsDefs.lean:102`, `SCScoresDefs.lean:201`). -/
private lemma extAct_eq_labAct {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (l : List V) (u : V → ℝ) :
    SCArms.extAct d (SCForest.exX P l) u = SCScores.labAct P l u := rfl

/-- Nonnegativity and positivity of `extAct` on cube labels (`SCArmsDefs.lean:102`). -/
private lemma extAct_nonneg_and_pos {V : Type*} [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    (X Y' : Finset V) (hY'X : Y' ⊆ X) (u : V → ℝ)
    (hu : u ∈ SCScores.cube X) (huY' : ∀ i ∈ Y', 0 ≤ u i ∧ u i < 1) :
    (∀ v, 0 ≤ SCArms.extAct d X u v) ∧ (∀ i ∈ Y', 0 < SCArms.extAct d X u i) := by
  have hlam : 0 < lamc d := lamc_pos hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  constructor
  · intro v
    unfold SCArms.extAct
    split_ifs with hv
    · unfold SCArms.rootAct
      have hv0 := (hu v hv).1
      have hv1 := (hu v hv).2
      have hden : 0 < 1 + u v / ((d : ℝ) - 1) := by
        have : 0 ≤ u v / ((d : ℝ) - 1) := div_nonneg hv0 hd1.le
        linarith
      exact div_nonneg (mul_nonneg hlam.le (by linarith)) hden.le
    · exact hlam.le
  · intro i hi
    unfold SCArms.extAct
    rw [if_pos (hY'X hi)]
    unfold SCArms.rootAct
    have hi0 := (huY' i hi).1
    have hi1 := (huY' i hi).2
    have hden : 0 < 1 + u i / ((d : ℝ) - 1) := by
      have : 0 ≤ u i / ((d : ℝ) - 1) := div_nonneg hi0 hd1.le
      linarith
    exact div_pos (mul_pos hlam (by linarith)) hden

/-- Positivity of `SCScores.labF` on the cube (`SCScoresDefs.lean:182`). -/
private lemma labF_pos_of_cube {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    (P : DirectedProblem V d) (l : List V) {u : V → ℝ}
    (hu : u ∈ SCScores.cube (SCForest.exX P l)) : 0 < SCScores.labF P l u := by
  unfold SCScores.labF SCClock.hcE
  have hlam := lamc_pos hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hfac : ∀ (J : Finset V), ∀ i ∈ SCForest.exX P l,
      0 ≤ 1 + u i * AH.Xsp (d := d) J (some i) := by
    intro J i hi
    rw [Xsp_eq_xSpin hd]
    unfold SCSparse.xSpin
    by_cases hiJ : i ∈ J
    · simp [hiJ]; linarith [(hu i hi).2]
    · simp only [hiJ, decide_false, Bool.false_eq_true, ↓reduceIte]
      have : 0 ≤ u i * (1 / ((d : ℝ) - 1)) := mul_nonneg (hu i hi).1 (by positivity)
      linarith
  have hterm : ∀ J ∈ indepSets P.GS (SCClkRows.extV P l),
      0 ≤ (∏ _v ∈ J, lamc d) *
        ∏ i ∈ SCForest.exX P l, (1 + u i * AH.Xsp (d := d) J (some i)) :=
    fun J _ => mul_nonneg (Finset.prod_nonneg fun _ _ => hlam.le)
      (Finset.prod_nonneg fun i hi => hfac J i hi)
  have hempty : 0 < (∏ _v ∈ (∅ : Finset V), lamc d) *
      ∏ i ∈ SCForest.exX P l, (1 + u i * AH.Xsp (d := d) (∅ : Finset V) (some i)) := by
    rw [Finset.prod_empty, one_mul]
    refine Finset.prod_pos fun i hi => ?_
    rw [Xsp_eq_xSpin hd]
    simp only [Finset.notMem_empty, decide_false, SCSparse.xSpin, Bool.false_eq_true, ↓reduceIte]
    have : 0 ≤ u i * (1 / ((d : ℝ) - 1)) := mul_nonneg (hu i hi).1 (by positivity)
    linarith
  refine div_pos ?_ (SCClock.Zw_pos (fun _ => hlam.le) _)
  exact lt_of_lt_of_le hempty (Finset.single_le_sum hterm (SCClock.empty_mem_indepSets _))

/-- Sum expansion of `labFC` over independent sets of `extV P l` (`SCInterpDefs.lean:162`). -/
private lemma labFC_eq_sum {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    (P : DirectedProblem V d) (l : List V) (y : V → ℂ) :
    labFC P l y =
      (∑ J ∈ indepSets P.GS (SCClkRows.extV P l),
        ((∏ _v ∈ J, lamc d : ℝ) : ℂ) *
          ∏ i ∈ SCForest.exX P l, SCSparse.ellC d (y i) (decide (i ∈ J))) /
      ((SCClock.Zw P.GS (fun _ => lamc d) (SCClkRows.extV P l) : ℝ) : ℂ) := by
  unfold labFC maEvalC SCScores.labCoef SCClock.hcE
  have hcast : ∀ D ∈ (SCForest.exX P l).powerset,
      (((∑ J ∈ indepSets P.GS (SCClkRows.extV P l),
          (∏ _v ∈ J, lamc d) * ∏ i ∈ D, AH.Xsp (d := d) J (some i)) /
        SCClock.Zw P.GS (fun _ => lamc d) (SCClkRows.extV P l) : ℝ) : ℂ) * ∏ i ∈ D, y i =
      (∑ J ∈ indepSets P.GS (SCClkRows.extV P l),
        ((∏ _v ∈ J, lamc d : ℝ) : ℂ) * ∏ i ∈ D, (y i * (AH.Xsp (d := d) J (some i) : ℂ))) /
      ((SCClock.Zw P.GS (fun _ => lamc d) (SCClkRows.extV P l) : ℝ) : ℂ) := by
    intro D _
    rw [Complex.ofReal_div, div_mul_eq_mul_div]
    congr 1
    rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Complex.ofReal_mul, mul_assoc]
    congr 1
    rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => by ring
  rw [Finset.sum_congr rfl hcast, ← Finset.sum_div, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  unfold SCSparse.ellC
  rw [Finset.prod_one_add]
  refine Finset.sum_congr rfl fun D _ => ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Xsp_eq_xSpin hd]

/-- Per-configuration reweighting at real labels `u ∈ cube X` (`SCScoresN_lab_repr.lean:82`). -/
private lemma perJ_reweight_real {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    (P : DirectedProblem V d) (l : List V) {u : V → ℝ}
    (hu : u ∈ SCScores.cube (SCForest.exX P l)) (J : Finset V) :
    (∏ _v ∈ J, lamc d) *
        ∏ k ∈ SCForest.exX P l, (1 + u k * SCSparse.xSpin d (decide (k ∈ J))) =
      (∏ k ∈ SCForest.exX P l, SCScores.labB d (u k)) *
        ∏ v ∈ J, SCArms.extAct d (SCForest.exX P l) u v := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hb : ∀ k ∈ SCForest.exX P l, SCScores.labB d (u k) ≠ 0 := by
    intro k hk
    unfold SCScores.labB
    have : 0 ≤ u k / ((d : ℝ) - 1) := div_nonneg (hu k hk).1 hd1.le
    linarith
  have h1 : ∀ k ∈ SCForest.exX P l,
      1 + u k * SCSparse.xSpin d (decide (k ∈ J)) =
        SCScores.labB d (u k) * (if k ∈ J then (1 - u k) / SCScores.labB d (u k) else 1) := by
    intro k hk
    unfold SCSparse.xSpin
    by_cases hkJ : k ∈ J
    · simp only [hkJ, decide_true, ↓reduceIte]
      have := hb k hk
      field_simp
      ring
    · simp only [hkJ, decide_false, Bool.false_eq_true, ↓reduceIte]
      unfold SCScores.labB
      ring
  have h2 : ∀ v, SCArms.extAct d (SCForest.exX P l) u v =
      lamc d * (if v ∈ SCForest.exX P l then (1 - u v) / SCScores.labB d (u v) else 1) := by
    intro v
    unfold SCArms.extAct SCArms.rootAct SCScores.labB
    split_ifs <;> ring
  rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib,
    Finset.prod_congr rfl (fun v _ => h2 v), Finset.prod_mul_distrib,
    Finset.prod_ite_mem, Finset.prod_ite_mem, Finset.inter_comm]
  ring

/-- Per-configuration complex tilt identity when `y` agrees with `u` outside `Y'`. -/
private lemma perJ_reweight_complex {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    (P : DirectedProblem V d) (l : List V) {Y' : Finset V} (hY'X : Y' ⊆ SCForest.exX P l)
    {u : V → ℝ} (hu : u ∈ SCScores.cube (SCForest.exX P l))
    (huY' : ∀ i ∈ Y', 0 ≤ u i ∧ u i < 1) {y : V → ℂ}
    (hy : ∀ i ∈ SCForest.exX P l \ Y', y i = (u i : ℂ)) (J : Finset V) :
    ((∏ _v ∈ J, lamc d : ℝ) : ℂ) *
        ∏ k ∈ SCForest.exX P l, SCSparse.ellC d (y k) (decide (k ∈ J)) =
      ((∏ k ∈ SCForest.exX P l, SCScores.labB d (u k) : ℝ) : ℂ) *
        ((∏ v ∈ J, SCArms.extAct d (SCForest.exX P l) u v : ℝ) : ℂ) *
        ∏ k ∈ Y', SCSparse.ellC d (y k) (decide (k ∈ J)) /
          SCSparse.ellC d (u k : ℂ) (decide (k ∈ J)) := by
  have hsplit_y :
      ∏ k ∈ SCForest.exX P l, SCSparse.ellC d (y k) (decide (k ∈ J)) =
        (∏ k ∈ SCForest.exX P l, SCSparse.ellC d (u k : ℂ) (decide (k ∈ J))) *
          ∏ k ∈ Y', SCSparse.ellC d (y k) (decide (k ∈ J)) /
            SCSparse.ellC d (u k : ℂ) (decide (k ∈ J)) := by
    rw [← Finset.prod_sdiff hY'X, ← Finset.prod_sdiff hY'X]
    have hrest :
        ∏ k ∈ SCForest.exX P l \ Y', SCSparse.ellC d (y k) (decide (k ∈ J)) =
          ∏ k ∈ SCForest.exX P l \ Y', SCSparse.ellC d (u k : ℂ) (decide (k ∈ J)) :=
      Finset.prod_congr rfl fun k hk => by rw [hy k hk]
    have hY'eq :
        ∏ k ∈ Y', SCSparse.ellC d (y k) (decide (k ∈ J)) =
          (∏ k ∈ Y', SCSparse.ellC d (u k : ℂ) (decide (k ∈ J))) *
            ∏ k ∈ Y', SCSparse.ellC d (y k) (decide (k ∈ J)) /
              SCSparse.ellC d (u k : ℂ) (decide (k ∈ J)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k hk => ?_
      have hne := ellC_ofReal_ne_zero hd (huY' k hk).1 (huY' k hk).2 (decide (k ∈ J))
      rw [mul_div_cancel₀ _ hne]
    rw [hrest, hY'eq]
    ring
  have hreal := congrArg (fun r : ℝ => (r : ℂ)) (perJ_reweight_real hd P l hu J)
  rw [Complex.ofReal_mul, Complex.ofReal_mul] at hreal
  have hell_u : ∏ k ∈ SCForest.exX P l, SCSparse.ellC d (u k : ℂ) (decide (k ∈ J)) =
      ((∏ k ∈ SCForest.exX P l, (1 + u k * SCSparse.xSpin d (decide (k ∈ J))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    unfold SCSparse.ellC
    push_cast
    rfl
  rw [hsplit_y, ← mul_assoc, hell_u, hreal]

/-- Isolated-vertex factorization between `indepSets (exH P l) univ` and `indepSets P.GS (extV P l)`. -/
private lemma sum_indepSets_exH_factor {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (l : List V) (b : V → ℝ) (f : Finset V → ℂ)
    (hf : ∀ I : Finset V, f I = f (I ∩ SCClkRows.extV P l)) :
    ∑ I ∈ indepSets (SCForest.exH P l) Finset.univ, ((∏ v ∈ I, b v : ℝ) : ℂ) * f I =
      ((∑ K ∈ (Finset.univ \ SCClkRows.extV P l).powerset, ∏ v ∈ K, b v : ℝ) : ℂ) *
        ∑ J ∈ indepSets P.GS (SCClkRows.extV P l), ((∏ v ∈ J, b v : ℝ) : ℂ) * f J := by
  set E := SCClkRows.extV P l
  set O := Finset.univ \ E
  have hEO_disj : Disjoint E O := disjoint_sdiff_self_right
  have hEO_union : E ∪ O = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ E)
  have hprod_sum :
      ((∑ K ∈ O.powerset, ∏ v ∈ K, b v : ℝ) : ℂ) *
          ∑ J ∈ indepSets P.GS E, ((∏ v ∈ J, b v : ℝ) : ℂ) * f J =
        ∑ p ∈ indepSets P.GS E ×ˢ O.powerset,
          ((∏ v ∈ p.1, b v : ℝ) : ℂ) * ((∏ v ∈ p.2, b v : ℝ) : ℂ) * f p.1 := by
    rw [Complex.ofReal_sum, Finset.sum_mul, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => by ring
  rw [hprod_sum]
  refine Finset.sum_bij' (fun I _ => (I ∩ E, I ∩ O)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro I hI
    have hInd := (SCClock.mem_indepSets.1 hI).2
    refine Finset.mem_product.2 ⟨SCClock.mem_indepSets.2 ⟨Finset.inter_subset_right, ?_⟩,
      Finset.mem_powerset.2 Finset.inter_subset_right⟩
    intro x hx y hy hadj
    have hxE := (Finset.mem_inter.1 hx).2
    have hyE := (Finset.mem_inter.1 hy).2
    have hxl : x ∉ l.toFinset := (Finset.mem_sdiff.1 hxE).2
    have hyl : y ∉ l.toFinset := (Finset.mem_sdiff.1 hyE).2
    exact hInd x (Finset.mem_inter.1 hx).1 y (Finset.mem_inter.1 hy).1 ⟨hadj, hxl, hyl⟩
  · intro p hp
    rcases Finset.mem_product.1 hp with ⟨hJ, hK⟩
    have hJE := (SCClock.mem_indepSets.1 hJ).1
    have hJind := (SCClock.mem_indepSets.1 hJ).2
    have hKO := Finset.mem_powerset.1 hK
    refine SCClock.mem_indepSets.2 ⟨Finset.subset_univ _, fun x hx y hy hadj => ?_⟩
    have hxS : x ∈ P.S := hadj.1.2.1
    have hyS : y ∈ P.S := hadj.1.2.2
    have hxE : x ∈ E := Finset.mem_sdiff.2 ⟨hxS, hadj.2.1⟩
    have hyE : y ∈ E := Finset.mem_sdiff.2 ⟨hyS, hadj.2.2⟩
    have hxJ : x ∈ p.1 := by
      rcases Finset.mem_union.1 hx with h | h
      · exact h
      · exact absurd hxE (Finset.disjoint_left.1 hEO_disj.symm (hKO h))
    have hyJ : y ∈ p.1 := by
      rcases Finset.mem_union.1 hy with h | h
      · exact h
      · exact absurd hyE (Finset.disjoint_left.1 hEO_disj.symm (hKO h))
    exact hJind x hxJ y hyJ hadj.1
  · intro I _
    rw [← Finset.inter_union_distrib_left, hEO_union, Finset.inter_univ]
  · intro p hp
    rcases Finset.mem_product.1 hp with ⟨hJ, hK⟩
    have hJE := (SCClock.mem_indepSets.1 hJ).1
    have hKO := Finset.mem_powerset.1 hK
    ext x
    · simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hxE⟩
        · exact hx
        · exact absurd hxE (Finset.disjoint_left.1 hEO_disj.symm (hKO hx))
      · intro hx; exact ⟨Or.inl hx, hJE hx⟩
    · simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hxO⟩
        · exact absurd (hJE hx) (Finset.disjoint_left.1 hEO_disj.symm hxO)
        · exact hx
      · intro hx; exact ⟨Or.inr hx, hKO hx⟩
  · intro I _
    have hdisj : Disjoint (I ∩ E) (I ∩ O) := hEO_disj.mono Finset.inter_subset_right Finset.inter_subset_right
    have hunion : I = (I ∩ E) ∪ (I ∩ O) := by
      rw [← Finset.inter_union_distrib_left, hEO_union, Finset.inter_univ]
    conv_lhs => rw [hunion, Finset.prod_union hdisj, Complex.ofReal_mul]
    rw [← hunion, hf I]

/-- Real partition-function version of the isolated-vertex factorization. -/
private lemma Zw_exH_factor {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (l : List V) (b : V → ℝ) :
    SCClock.Zw (SCForest.exH P l) b Finset.univ =
      (∑ K ∈ (Finset.univ \ SCClkRows.extV P l).powerset, ∏ v ∈ K, b v) *
        SCClock.Zw P.GS b (SCClkRows.extV P l) := by
  have h := sum_indepSets_exH_factor P l b (fun _ => (1 : ℂ)) (fun _ => rfl)
  simp only [mul_one] at h
  have hL : ∑ I ∈ indepSets (SCForest.exH P l) Finset.univ, ((∏ v ∈ I, b v : ℝ) : ℂ) =
      ((SCClock.Zw (SCForest.exH P l) b Finset.univ : ℝ) : ℂ) := by
    unfold SCClock.Zw; rw [Complex.ofReal_sum]
  have hR : ∑ J ∈ indepSets P.GS (SCClkRows.extV P l), ((∏ v ∈ J, b v : ℝ) : ℂ) =
      ((SCClock.Zw P.GS b (SCClkRows.extV P l) : ℝ) : ℂ) := by
    unfold SCClock.Zw; rw [Complex.ofReal_sum]
  rw [hL, hR, ← Complex.ofReal_mul] at h
  exact Complex.ofReal_injective h

/-- Marginal probability of spin pattern `ω` on `D` under `hcE H b univ`. -/
private def pD {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (b : V → ℝ) (D ω : Finset V) : ℝ :=
  (∑ I ∈ indepSets H Finset.univ, if I ∩ D = ω then ∏ v ∈ I, b v else 0) /
    SCClock.Zw H b Finset.univ

/-- `pD` is a probability distribution on `D.powerset` whose expectation equals `hcE` (`SCClockHC.lean:39`). -/
private lemma pD_prob_and_expect {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (D : Finset V) :
    (∀ ω, 0 ≤ pD H b D ω) ∧
      (∑ ω ∈ D.powerset, pD H b D ω = 1) ∧
      ∀ φ : Finset V → ℝ,
        ∑ ω ∈ D.powerset, pD H b D ω * φ ω =
          SCClock.hcE H b Finset.univ (fun I => φ (I ∩ D)) := by
  have hZpos : 0 < SCClock.Zw H b Finset.univ := SCClock.Zw_pos hb Finset.univ
  have hnn : ∀ ω, 0 ≤ pD H b D ω := fun ω => by
    unfold pD
    refine div_nonneg (Finset.sum_nonneg fun I _ => ?_) hZpos.le
    split_ifs
    · exact Finset.prod_nonneg fun v _ => hb v
    · exact le_rfl
  have hexp : ∀ φ : Finset V → ℝ,
      ∑ ω ∈ D.powerset, pD H b D ω * φ ω =
        SCClock.hcE H b Finset.univ (fun I => φ (I ∩ D)) := by
    intro φ
    unfold pD SCClock.hcE
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Finset.sum_eq_single (I ∩ D)]
    · simp
    · intro ω _ hne; simp [hne.symm]
    · intro hnot
      exact absurd (Finset.mem_powerset.2 Finset.inter_subset_right) hnot
  refine ⟨hnn, ?_, hexp⟩
  have h1 := hexp (fun _ => 1)
  simp only [mul_one] at h1
  rw [h1]
  unfold SCClock.hcE SCClock.Zw
  simp only [mul_one]
  exact div_self hZpos.ne'

/-- Exterior tilt identity: `labFC y / labF u = ∑_{ω ⊆ D} pD(ω) Fw_ω(y)` (`interpolation.md:169`). -/
private lemma labFC_div_labF_eq_Fw_avg {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (hd : 2 ≤ d) (H_fwc : SCSparse.FwCondStmt d)
    (P : DirectedProblem V d) (l : List V) {Y' D : Finset V}
    (hY'X : Y' ⊆ SCForest.exX P l) (hFar : SCSparse.FarFromD (SCForest.exH P l) D Y')
    {u : V → ℝ} (hu : u ∈ SCScores.cube (SCForest.exX P l))
    (huY' : ∀ i ∈ Y', 0 ≤ u i ∧ u i < 1) {y : V → ℂ}
    (hy : ∀ i ∈ SCForest.exX P l \ Y', y i = (u i : ℂ)) :
    labFC P l y / (SCScores.labF P l u : ℂ) =
      ∑ ω ∈ D.powerset,
        ((pD (SCForest.exH P l) (SCArms.extAct d (SCForest.exX P l) u) D ω : ℝ) : ℂ) *
          SCSparse.Fw (SCForest.exH P l) (SCForest.exX P l) d u Y' D ω y := by
  set H := SCForest.exH P l
  set X := SCForest.exX P l
  set E := SCClkRows.extV P l
  set act := SCArms.extAct d X u
  obtain ⟨hact_nn, hact_pos⟩ := extAct_nonneg_and_pos hd X Y' hY'X u hu huY'
  have hlam : 0 < lamc d := lamc_pos hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hPb_pos : 0 < ∏ k ∈ X, SCScores.labB d (u k) := by
    refine Finset.prod_pos fun k hk => ?_
    unfold SCScores.labB
    have : 0 ≤ u k / ((d : ℝ) - 1) := div_nonneg (hu k hk).1 hd1.le
    linarith
  have hZlam_pos : 0 < SCClock.Zw P.GS (fun _ => lamc d) E := SCClock.Zw_pos (fun _ => hlam.le) E
  have hZactE_pos : 0 < SCClock.Zw P.GS act E := SCClock.Zw_pos hact_nn E
  have hZactH_pos : 0 < SCClock.Zw H act Finset.univ := SCClock.Zw_pos hact_nn Finset.univ
  have hCO_pos : 0 < ∑ K ∈ (Finset.univ \ E).powerset, ∏ v ∈ K, act v := by
    have h0 : (∅ : Finset V) ∈ (Finset.univ \ E).powerset := Finset.empty_mem_powerset _
    have hnn : ∀ K ∈ (Finset.univ \ E).powerset, 0 ≤ ∏ v ∈ K, act v := fun K _ =>
      Finset.prod_nonneg fun v _ => hact_nn v
    have h1 := Finset.single_le_sum hnn h0
    rw [Finset.prod_empty] at h1
    linarith
  -- Step 1: express `labF P l u` in terms of `Zw P.GS act E`
  have hlabF_eq : SCScores.labF P l u =
      (∏ k ∈ X, SCScores.labB d (u k)) * SCClock.Zw P.GS act E /
        SCClock.Zw P.GS (fun _ => lamc d) E := by
    unfold SCScores.labF SCClock.hcE
    congr 1
    unfold SCClock.Zw
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    have := perJ_reweight_real hd P l hu J
    simp_rw [Xsp_eq_xSpin hd]
    exact this
  -- Step 2: express `labFC P l y / labF P l u` over `indepSets P.GS E`
  have hratio_E :
      labFC P l y / (SCScores.labF P l u : ℂ) =
        (∑ J ∈ indepSets P.GS E, ((∏ v ∈ J, act v : ℝ) : ℂ) *
          ∏ k ∈ Y', SCSparse.ellC d (y k) (decide (k ∈ J)) /
            SCSparse.ellC d (u k : ℂ) (decide (k ∈ J))) /
        ((SCClock.Zw P.GS act E : ℝ) : ℂ) := by
    rw [labFC_eq_sum hd P l y, hlabF_eq, Complex.ofReal_div, Complex.ofReal_mul]
    have hnum :
        ∑ J ∈ indepSets P.GS E,
            ((∏ _v ∈ J, lamc d : ℝ) : ℂ) *
              ∏ k ∈ X, SCSparse.ellC d (y k) (decide (k ∈ J)) =
          ((∏ k ∈ X, SCScores.labB d (u k) : ℝ) : ℂ) *
            ∑ J ∈ indepSets P.GS E, ((∏ v ∈ J, act v : ℝ) : ℂ) *
              ∏ k ∈ Y', SCSparse.ellC d (y k) (decide (k ∈ J)) /
                SCSparse.ellC d (u k : ℂ) (decide (k ∈ J)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [perJ_reweight_complex hd P l hY'X hu huY' hy J]
      ring
    rw [hnum]
    have hZne : ((SCClock.Zw P.GS (fun _ => lamc d) E : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 hZlam_pos.ne'
    have hPne : ((∏ k ∈ X, SCScores.labB d (u k) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 hPb_pos.ne'
    have hAne : ((SCClock.Zw P.GS act E : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 hZactE_pos.ne'
    field_simp
    exact mul_div_cancel_right₀ _ hZne
  -- Step 3: lift from `indepSets P.GS E` to `indepSets H univ` via isolated-vertex factorization
  let f : Finset V → ℂ := fun I =>
    ∏ k ∈ Y', SCSparse.ellC d (y k) (decide (k ∈ I)) /
      SCSparse.ellC d (u k : ℂ) (decide (k ∈ I))
  have hf_dep : ∀ I : Finset V, f I = f (I ∩ E) := by
    intro I
    refine Finset.prod_congr rfl fun k hk => ?_
    have hkE : k ∈ E := root_mem_extV P l (hY'X hk)
    simp only [Finset.mem_inter, hkE, and_true]
  have hlift_num := sum_indepSets_exH_factor P l act f hf_dep
  have hlift_den := congrArg (fun r : ℝ => (r : ℂ)) (Zw_exH_factor P l act)
  rw [Complex.ofReal_mul] at hlift_den
  have hCO_ne : ((∑ K ∈ (Finset.univ \ E).powerset, ∏ v ∈ K, act v : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 hCO_pos.ne'
  have hratio_H :
      labFC P l y / (SCScores.labF P l u : ℂ) =
        (∑ I ∈ indepSets H Finset.univ, ((∏ v ∈ I, act v : ℝ) : ℂ) * f I) /
        ((SCClock.Zw H act Finset.univ : ℝ) : ℂ) := by
    rw [hratio_E, hlift_num, hlift_den, mul_div_mul_left _ _ hCO_ne]
  -- Step 4: partition by `ω = I ∩ D` and apply `H_fwc`
  rw [hratio_H]
  have hpart :
      ∑ I ∈ indepSets H Finset.univ, ((∏ v ∈ I, act v : ℝ) : ℂ) * f I =
        ∑ ω ∈ D.powerset, ∑ I ∈ indepSets H Finset.univ,
          if I ∩ D = ω then ((∏ v ∈ I, act v : ℝ) : ℂ) * f I else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Finset.sum_eq_single (I ∩ D)]
    · simp
    · intro ω _ hne; simp [hne.symm]
    · intro hnot
      exact absurd (Finset.mem_powerset.2 Finset.inter_subset_right) hnot
  rw [hpart, Finset.sum_div]
  refine Finset.sum_congr rfl fun ω hω => ?_
  have hcond := H_fwc V H X u Y' D hact_nn hact_pos huY' hFar ω (Finset.mem_powerset.1 hω) y
  change (∑ I ∈ indepSets H Finset.univ,
      if I ∩ D = ω then ((∏ v ∈ I, act v : ℝ) : ℂ) * f I else 0) /
    ((SCClock.Zw H act Finset.univ : ℝ) : ℂ) = _
  rw [hcond]
  unfold pD
  rw [Complex.ofReal_div]
  ring

/-- `maEval(u[i ↦ 1]) - maEval(u[i ↦ 0]) = maDer {i} u` (`SCScoresDefs.lean:68–73`). -/
private lemma maEval_update_sub {ι : Type*} [DecidableEq ι] (X : Finset ι) (c : Finset ι → ℝ)
    (u : ι → ℝ) {i : ι} (_hi : i ∈ X) :
    SCScores.maEval X c (Function.update u i 1) - SCScores.maEval X c (Function.update u i 0) =
      SCScores.maDer X c {i} u := by
  unfold SCScores.maEval SCScores.maDer
  rw [← Finset.sum_sub_distrib, ← Finset.sum_filter_add_sum_filter_not X.powerset (fun D => i ∈ D)]
  have hnot :
      ∑ D ∈ X.powerset.filter (fun D => ¬ i ∈ D),
        (c D * ∏ k ∈ D, Function.update u i 1 k - c D * ∏ k ∈ D, Function.update u i 0 k) = 0 := by
    refine Finset.sum_eq_zero fun D hD => ?_
    have hiD : i ∉ D := (Finset.mem_filter.1 hD).2
    have hprod : ∏ k ∈ D, Function.update u i 1 k = ∏ k ∈ D, Function.update u i 0 k :=
      Finset.prod_congr rfl fun k hk => by
        have hki : k ≠ i := fun h => hiD (h ▸ hk)
        rw [Function.update_of_ne hki, Function.update_of_ne hki]
    rw [hprod, sub_self]
  rw [hnot, add_zero]
  have hfilt : X.powerset.filter (fun D => i ∈ D) = X.powerset.filter (fun D => {i} ⊆ D) := by
    ext D; simp [Finset.singleton_subset_iff]
  rw [hfilt]
  refine Finset.sum_congr rfl fun D hD => ?_
  have hiD : i ∈ D := Finset.singleton_subset_iff.1 (Finset.mem_filter.1 hD).2
  rw [← Finset.mul_prod_erase D _ hiD, ← Finset.mul_prod_erase D _ hiD,
    Function.update_self, Function.update_self, one_mul, zero_mul, mul_zero, sub_zero]
  congr 1
  have hset : D.erase i = D \ {i} := by
    ext k; simp [Finset.mem_erase, Finset.mem_sdiff, and_comm]
  rw [hset]
  refine Finset.prod_congr rfl fun k hk => ?_
  have hki : k ≠ i := by simpa [Finset.mem_sdiff] using (Finset.mem_sdiff.1 hk).2
  rw [Function.update_of_ne hki]

/-- Unconditional `gradLog (Fw ... ∅ ∅)` squared sum is at most `SCScores.hcZsq` (`interpolation.md:154`). -/
private lemma gradLog_Fw_empty_sq_le_hcZsq {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (hd : 2 ≤ d) (H_fwc : SCSparse.FwCondStmt d)
    (P : DirectedProblem V d) (l : List V) {Y' : Finset V}
    (hY'X : Y' ⊆ SCForest.exX P l) {u : V → ℝ}
    (hu : u ∈ SCScores.cube (SCForest.exX P l)) (huY' : ∀ i ∈ Y', 0 ≤ u i ∧ u i < 1) :
    ∑ i ∈ Y', ‖SCSparse.gradLog
        (SCSparse.Fw (SCForest.exH P l) (SCForest.exX P l) d u Y' ∅ ∅)
        i (SCSparse.cl u)‖ ^ 2 ≤
      SCScores.hcZsq P l u := by
  set H := SCForest.exH P l
  set X := SCForest.exX P l
  set act := SCArms.extAct d X u
  obtain ⟨hact_nn, -⟩ := extAct_nonneg_and_pos hd X Y' hY'X u hu huY'
  have hFar0 : SCSparse.FarFromD H ∅ Y' := fun _ _ _ hz => (Finset.notMem_empty _ hz).elim
  have hp0_eq : pD H act ∅ ∅ = 1 := by
    have hsum := (pD_prob_and_expect H hact_nn ∅).2.1
    simpa using hsum
  have hFw_empty : ∀ y : V → ℂ, (∀ k ∈ X \ Y', y k = (u k : ℂ)) →
      SCSparse.Fw H X d u Y' ∅ ∅ y = labFC P l y / (SCScores.labF P l u : ℂ) := by
    intro y hy
    have h := labFC_div_labF_eq_Fw_avg hd H_fwc P l hY'X hFar0 hu huY' hy
    rw [Finset.powerset_empty, Finset.sum_singleton, hp0_eq] at h
    simpa using h.symm
  have hFw_u : SCSparse.Fw H X d u Y' ∅ ∅ (SCSparse.cl u) = 1 :=
    (fw_cl_u_eq_one_and_real_pos H X hd u Y' ∅ ∅ hact_nn huY').1
  have hterm : ∀ i ∈ Y',
      ‖SCSparse.gradLog (SCSparse.Fw H X d u Y' ∅ ∅) i (SCSparse.cl u)‖ ^ 2 =
        SCScores.maZ X (SCScores.labCoef P l) u i ^ 2 := by
    intro i hi
    have hupd_agree : ∀ (c : ℝ), ∀ k ∈ X \ Y',
        Function.update (SCSparse.cl u) i (c : ℂ) k = (u k : ℂ) := by
      intro c k hk
      have hki : k ≠ i := fun h => (Finset.mem_sdiff.1 hk).2 (h ▸ hi)
      rw [Function.update_of_ne hki]; rfl
    have hcl_upd : ∀ (c : ℝ),
        Function.update (SCSparse.cl u) i (c : ℂ) = fun k => (Function.update u i c k : ℂ) := by
      intro c; funext k
      by_cases hki : k = i
      · subst hki; simp
      · simp [Function.update_of_ne hki, SCSparse.cl]
    have h1 := hFw_empty (Function.update (SCSparse.cl u) i 1) (by simpa using hupd_agree 1)
    have h0 := hFw_empty (Function.update (SCSparse.cl u) i 0) (by simpa using hupd_agree 0)
    have hgrad : SCSparse.gradLog (SCSparse.Fw H X d u Y' ∅ ∅) i (SCSparse.cl u) =
        ((SCScores.maZ X (SCScores.labCoef P l) u i : ℝ) : ℂ) := by
      unfold SCSparse.gradLog SCSparse.dPart
      rw [hFw_u, div_one, h1, h0, ← sub_div]
      have h1' : labFC P l (Function.update (SCSparse.cl u) i 1) =
          ((SCScores.labF P l (Function.update u i 1) : ℝ) : ℂ) := by
        have := hcl_upd 1
        simp only [Complex.ofReal_one] at this
        rw [this, labFC_ofReal]
      have h0' : labFC P l (Function.update (SCSparse.cl u) i 0) =
          ((SCScores.labF P l (Function.update u i 0) : ℝ) : ℂ) := by
        have := hcl_upd 0
        simp only [Complex.ofReal_zero] at this
        rw [this, labFC_ofReal]
      rw [h1', h0', ← Complex.ofReal_sub, ← Complex.ofReal_div]
      congr 1
      rw [SCScores.labF_eq_maEval, SCScores.labF_eq_maEval, SCScores.labF_eq_maEval,
        maEval_update_sub X (SCScores.labCoef P l) u (hY'X hi)]
      rfl
    rw [hgrad, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_congr rfl hterm]
  unfold SCScores.hcZsq SCScores.maZsq
  exact Finset.sum_le_sum_of_subset_of_nonneg hY'X (fun _ _ _ => sq_nonneg _)

/-! ## §5. Main theorem `[SEG]` (`seg_bound_proof`) -/

variable {d : ℕ} (hd : 2 ≤ d)
include hd

/-- **[SEG]** (`SCInterpNodes.lean:162`, `proof/interpolation.md:169–174`). -/
theorem seg_bound_proof {m : ℕ} (Qd : Quadrature d m) (H_i9 : I9Stmt d Qd)
    (H_fwc : SCSparse.FwCondStmt d) : SegStmt d Qd := by
  obtain ⟨δQ, hδQ_pos, hδQ_node, hδQ_p0_lo, hδQ_p0_hi⟩ := quad_margin hd Qd
  obtain ⟨L₀, hL₀⟩ := H_i9
  obtain ⟨a₀_i9, ha₀_i9_pos, haT_i9⟩ := hL₀ L₀ le_rfl
  refine ⟨L₀, min a₀_i9 (δQ / 2), lt_min ha₀_i9_pos (by linarith), ?_⟩
  intro aT haT_pos haT_le
  obtain ⟨c₁, C₁, c', C₃, Clin, v₀_i9, hc₁, hc', hC₃, hClin, hv₀_i9, H_prob⟩ :=
    haT_i9 aT haT_pos (haT_le.trans (min_le_left _ _))
  set κ : ℝ := min (c' / 2) 1
  have hκ_pos : 0 < κ := lt_min (by linarith) one_pos
  have hκ_le1 : κ ≤ 1 := min_le_right _ _
  have hκ_lec' : κ ≤ c' / 2 := min_le_left _ _
  set C : ℝ := C₃ * κ / c'
  have hC_nn : 0 ≤ C := div_nonneg (mul_nonneg hC₃ hκ_pos.le) hc'.le
  let v₀ : ℝ → ℝ := fun ε => v₀_i9 (κ * ε)
  have hv₀_pos : ∀ ε : ℝ, 0 < ε → 0 < v₀ ε := fun ε hε => hv₀_i9 (κ * ε) (mul_pos hκ_pos hε)
  refine ⟨c₁, C₁, C, v₀, hc₁, hC_nn, hv₀_pos, ?_⟩
  intro V _ _ P n hn t
  obtain ⟨Z, hZ, H_w⟩ := H_prob V P n hn t
  refine ⟨Z, hZ, ?_⟩
  intro w hw ρ par hpar Y' hY' hFar x₀ hx₀0 hx₀1 U hU ε hε_pos hε_le v₁ v₂ hv₁ hv₂
  obtain ⟨B, hB_lb, hB_mom, hB_ω⟩ := H_w w hw ρ par hpar Y' hY' hFar x₀ hx₀0 hx₀1 U hU
  set l := SCGreen.barePath P w
  set H := SCForest.exH P l
  set X := SCForest.exX P l
  set D := SCArms.crowdSet H X par L₀
  set u := pinGlue Y' (rootLabR P Qd w ρ x₀ 0) U
  set y_v := pinGlue Y' (rootLabC P Qd w ρ ((x₀ : ℂ) + v₁) v₂) U
  let y_b : Fin 4 → V → ℝ := fun b =>
    pinGlue Y' (rootLabR P Qd w ρ (x₀ + (testPt aT b).1) (testPt aT b).2) U
  set act := SCArms.extAct d X u
  set H₀ := SCScores.labF P l u
  let H_b : Fin 4 → ℝ := fun b => SCScores.labF P l (y_b b)
  set T := Z w ρ + ((X \ Y').card : ℝ) + SCScores.hcZsq P l u
  set ε' := κ * ε
  have hε'_pos : 0 < ε' := mul_pos hκ_pos hε_pos
  have h14ε_pos : 0 < 1 - 4 * ε := by linarith
  have h4ε_lt1 : 4 * ε < 1 := by linarith
  have hY'X : Y' ⊆ X := hY'.trans (ordRoots_subset P w)
  have haT_δ : aT ≤ δQ / 2 := haT_le.trans (min_le_right _ _)
  -- Label bounds on `Y'` and cube membership
  have hlab_bd : ∀ i ∈ Y',
      (δQ ≤ rootLabR P Qd w ρ x₀ 0 i ∧ rootLabR P Qd w ρ x₀ 0 i ≤ 1 - δQ) ∧
      ∀ b : Fin 4,
        δQ / 2 ≤ rootLabR P Qd w ρ (x₀ + (testPt aT b).1) (testPt aT b).2 i ∧
        rootLabR P Qd w ρ (x₀ + (testPt aT b).1) (testPt aT b).2 i ≤ 1 - δQ / 2 :=
    fun i hi => ordRoot_lab_bounds P Qd w ρ hδQ_node hδQ_p0_lo hδQ_p0_hi hx₀0 hx₀1
      haT_pos haT_δ (hY' hi)
  have huY' : ∀ i ∈ Y', 0 ≤ u i ∧ u i < 1 := fun i hi => by
    have h1 := (hlab_bd i hi).1
    have hui : u i = rootLabR P Qd w ρ x₀ 0 i := by unfold u pinGlue; rw [if_pos hi]
    rw [hui]
    exact ⟨by linarith, by linarith⟩
  have hu_cube : u ∈ SCScores.cube X :=
    pinGlue_mem_cube X Y' _ U (fun i hi =>
      ⟨by linarith [(hlab_bd i hi).1.1], by linarith [(hlab_bd i hi).1.2]⟩)
  have hyb_Y' : ∀ b : Fin 4, ∀ i ∈ Y', 0 ≤ y_b b i ∧ y_b b i ≤ 1 := fun b i hi => by
    have h1 := (hlab_bd i hi).2 b
    have hyi : y_b b i = rootLabR P Qd w ρ (x₀ + (testPt aT b).1) (testPt aT b).2 i := by
      unfold y_b pinGlue; rw [if_pos hi]
    rw [hyi]
    exact ⟨by linarith, by linarith⟩
  have hyb_cube : ∀ b : Fin 4, y_b b ∈ SCScores.cube X := fun b =>
    pinGlue_mem_cube X Y' _ U (fun i hi =>
      ⟨by linarith [((hlab_bd i hi).2 b).1], by linarith [((hlab_bd i hi).2 b).2]⟩)
  obtain ⟨hact_nn, hact_pos⟩ := extAct_nonneg_and_pos hd X Y' hY'X u hu_cube huY'
  have hH₀_pos : 0 < H₀ := labF_pos_of_cube hd P l hu_cube
  have hHb_pos : ∀ b : Fin 4, 0 < H_b b := fun b => labF_pos_of_cube hd P l (hyb_cube b)
  -- Coordinate agreement between `pinGlue` endpoints and affine shifts on `Y'`, and off `Y'`
  have hyv_off : ∀ i ∈ X \ Y', y_v i = (u i : ℂ) := fun i hi => by
    have hni : i ∉ Y' := (Finset.mem_sdiff.1 hi).2
    unfold y_v u pinGlue
    by_cases hiU : i ∈ U <;> simp [hni, hiU]
  have hyb_off : ∀ b : Fin 4, ∀ i ∈ X \ Y', SCSparse.cl (y_b b) i = (u i : ℂ) := fun b i hi => by
    have hni : i ∉ Y' := (Finset.mem_sdiff.1 hi).2
    unfold SCSparse.cl y_b u pinGlue
    simp [hni]
  let dir : V → ℂ := fun i => v₁ * (dirD P Qd w ρ i : ℂ) + v₂ * (dirE P Qd w ρ i : ℂ)
  have hyv_on : ∀ i ∈ Y', SCSparse.cl u i + dir i = y_v i := fun i hi => by
    unfold SCSparse.cl dir y_v u pinGlue rootLabR rootLabC
    rw [if_pos hi, if_pos hi]
    push_cast
    ring
  have hyb_on : ∀ b : Fin 4, ∀ i ∈ Y',
      ((u i : ℝ) : ℂ) + ((testPt aT b).1 : ℂ) * (dirD P Qd w ρ i : ℂ) +
        ((testPt aT b).2 : ℂ) * (dirE P Qd w ρ i : ℂ) = SCSparse.cl (y_b b) i := fun b i hi => by
    unfold SCSparse.cl y_b u pinGlue rootLabR
    rw [if_pos hi, if_pos hi]
    push_cast
    ring
  -- Define `L_ω b ω := ‖Fw_ω (cl (y_b b))‖`
  let L_ω : Fin 4 → Finset V → ℝ := fun b ω =>
    ‖SCSparse.Fw H X d u Y' D ω (SCSparse.cl (y_b b))‖
  -- Step 1: Pointwise bound on `‖Fw_ω y_v‖` for each `ω` via `norm_le_exp_of_logSeg_bound`
  have hFw_pt : ∀ ω : Finset V,
      ‖SCSparse.Fw H X d u Y' D ω y_v‖ ≤
        Real.exp (ε' * B ω) * ∏ b : Fin 4, Real.exp (ε' * max 0 (Real.log (L_ω b ω))) := by
    intro ω
    set F := SCSparse.Fw H X d u Y' D ω
    have hMA : SCSparse.IsMultiAffine Y' F := fw_isMultiAffine H X d u Y' D ω
    have hFu : F (SCSparse.cl u) = 1 :=
      (fw_cl_u_eq_one_and_real_pos H X hd u Y' D ω hact_nn huY').1
    set M := ε' * (B ω + ∑ b : Fin 4, max 0 (Real.log (L_ω b ω)))
    have hlog_seg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ‖SCSparse.logSeg F Y' (SCSparse.cl u) (fun i => SCSparse.cl u i + (s : ℂ) * dir i)‖ ≤ M := by
      intro s hs
      have hsv₁ : ‖(s : ℂ) * v₁‖ ≤ v₀_i9 ε' := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
        calc s * ‖v₁‖ ≤ 1 * v₀_i9 ε' := mul_le_mul hs.2 hv₁ (norm_nonneg _) zero_le_one
          _ = v₀_i9 ε' := one_mul _
      have hsv₂ : ‖(s : ℂ) * v₂‖ ≤ v₀_i9 ε' := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
        calc s * ‖v₂‖ ≤ 1 * v₀_i9 ε' := mul_le_mul hs.2 hv₂ (norm_nonneg _) zero_le_one
          _ = v₀_i9 ε' := one_mul _
      have hi9 := (hB_ω ω).2 ε' hε'_pos ((s : ℂ) * v₁) ((s : ℂ) * v₂) hsv₁ hsv₂
      have hend : (fun i => SCSparse.cl u i + (s : ℂ) * dir i) =
          fun i => ((u i : ℝ) : ℂ) + ((s : ℂ) * v₁) * (dirD P Qd w ρ i : ℂ) +
            ((s : ℂ) * v₂) * (dirE P Qd w ρ i : ℂ) := by
        funext i; unfold SCSparse.cl dir; ring
      have htest_eq : ∀ b : Fin 4,
          F (fun i => ((u i : ℝ) : ℂ) + ((testPt aT b).1 : ℂ) * (dirD P Qd w ρ i : ℂ) +
              ((testPt aT b).2 : ℂ) * (dirE P Qd w ρ i : ℂ)) =
            F (SCSparse.cl (y_b b)) :=
        fun b => hMA.1 _ _ (fun i hi => hyb_on b i hi)
      have hi9' :
          ‖SCSparse.logSeg F Y' (SCSparse.cl u)
              (fun i => ((u i : ℝ) : ℂ) + ((s : ℂ) * v₁) * (dirD P Qd w ρ i : ℂ) +
                ((s : ℂ) * v₂) * (dirE P Qd w ρ i : ℂ))‖ ≤
            ε' * (B ω + ∑ b : Fin 4, max 0 (Real.log ‖F
              (fun i => ((u i : ℝ) : ℂ) + ((testPt aT b).1 : ℂ) * (dirD P Qd w ρ i : ℂ) +
                ((testPt aT b).2 : ℂ) * (dirE P Qd w ρ i : ℂ))‖)) := hi9
      rw [hend]
      simpa only [M, htest_eq, L_ω] using hi9'
    have hbd := norm_le_exp_of_logSeg_bound Y' F (SCSparse.cl u) dir M hMA hFu hlog_seg
    have hy_eq : F y_v = F (fun i => SCSparse.cl u i + dir i) :=
      hMA.1 _ _ (fun i hi => (hyv_on i hi).symm)
    rw [hy_eq]
    calc ‖F (fun i => SCSparse.cl u i + dir i)‖
        ≤ Real.exp M := hbd
      _ = Real.exp (ε' * B ω + ∑ b : Fin 4, ε' * max 0 (Real.log (L_ω b ω))) := by
          congr 1; simp only [M, mul_add, Finset.mul_sum]
      _ = Real.exp (ε' * B ω) * ∏ b : Fin 4, Real.exp (ε' * max 0 (Real.log (L_ω b ω))) := by
          rw [Real.exp_add, Real.exp_sum]
  -- Step 2: Average over `ω ∈ D.powerset` with `pD`
  obtain ⟨hpD_nn, hpD_sum, hpD_exp⟩ := pD_prob_and_expect H hact_nn D
  have havg_v : ‖labFC P l y_v‖ / H₀ ≤
      ∑ ω ∈ D.powerset, pD H act D ω *
        (Real.exp (ε' * B ω) * ∏ b : Fin 4, Real.exp (ε' * max 0 (Real.log (L_ω b ω)))) := by
    have hdiv := labFC_div_labF_eq_Fw_avg hd H_fwc P l hY'X hFar hu_cube huY' hyv_off
    have hnorm_div : ‖labFC P l y_v‖ / H₀ = ‖labFC P l y_v / (H₀ : ℂ)‖ := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hH₀_pos.le]
    rw [hnorm_div, hdiv]
    calc ‖∑ ω ∈ D.powerset, ((pD H act D ω : ℝ) : ℂ) * SCSparse.Fw H X d u Y' D ω y_v‖
        ≤ ∑ ω ∈ D.powerset, ‖((pD H act D ω : ℝ) : ℂ) * SCSparse.Fw H X d u Y' D ω y_v‖ :=
          norm_sum_le _ _
      _ = ∑ ω ∈ D.powerset, pD H act D ω * ‖SCSparse.Fw H X d u Y' D ω y_v‖ := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hpD_nn ω)]
      _ ≤ ∑ ω ∈ D.powerset, pD H act D ω *
            (Real.exp (ε' * B ω) * ∏ b : Fin 4, Real.exp (ε' * max 0 (Real.log (L_ω b ω)))) :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hFw_pt ω) (hpD_nn ω)
  -- Step 3: Five-factor Hölder on `D.powerset`
  let f0 : Finset V → ℝ := fun ω => Real.exp ((ε' / (1 - 4 * ε)) * B ω)
  let fb : Fin 4 → Finset V → ℝ := fun b ω => Real.exp (κ * max 0 (Real.log (L_ω b ω)))
  have hrewrite : ∀ ω : Finset V,
      Real.exp (ε' * B ω) * ∏ b : Fin 4, Real.exp (ε' * max 0 (Real.log (L_ω b ω))) =
        f0 ω ^ (1 - 4 * ε) * ∏ b : Fin 4, fb b ω ^ ε := by
    intro ω
    congr 1
    · unfold f0
      rw [← Real.exp_mul]
      congr 1
      have hne : 1 - 4 * ε ≠ 0 := h14ε_pos.ne'
      field_simp
    · refine Finset.prod_congr rfl fun b _ => ?_
      unfold fb
      rw [← Real.exp_mul]
      congr 1
      simp only [ε']
      ring
  have hholder : ‖labFC P l y_v‖ / H₀ ≤
      (∑ ω ∈ D.powerset, pD H act D ω * f0 ω) ^ (1 - 4 * ε) *
        ∏ b : Fin 4, (∑ ω ∈ D.powerset, pD H act D ω * fb b ω) ^ ε := by
    calc ‖labFC P l y_v‖ / H₀
        ≤ ∑ ω ∈ D.powerset, pD H act D ω *
            (f0 ω ^ (1 - 4 * ε) * ∏ b : Fin 4, fb b ω ^ ε) := by
          simpa only [hrewrite] using havg_v
      _ ≤ (∑ ω ∈ D.powerset, pD H act D ω * f0 ω) ^ (1 - 4 * ε) *
            ∏ b : Fin 4, (∑ ω ∈ D.powerset, pD H act D ω * fb b ω) ^ ε :=
          five_factor_holder D.powerset (pD H act D) (fun ω _ => hpD_nn ω)
            f0 (fun ω _ => (Real.exp_pos _).le)
            fb (fun b ω _ => (Real.exp_pos _).le) hε_pos h4ε_lt1
  -- Step 4: Bound Factor 0 via Jensen + `hB_mom` + `gradLog_Fw_empty_sq_le_hcZsq`
  have hfac0 : (∑ ω ∈ D.powerset, pD H act D ω * f0 ω) ^ (1 - 4 * ε) ≤ Real.exp (C * ε * T) := by
    set θ : ℝ := (ε' / (1 - 4 * ε)) / c'
    have hθ_pos : 0 < θ := div_pos (div_pos hε'_pos h14ε_pos) hc'
    have hθ_le1 : θ ≤ 1 := by
      rw [div_le_one hc', div_le_iff₀ h14ε_pos]
      have h12 : (1 / 2 : ℝ) ≤ 1 - 4 * ε := by linarith
      calc ε' = κ * ε := rfl
        _ ≤ (c' / 2) * (1 / 8) := mul_le_mul hκ_lec' hε_le hε_pos.le (by linarith)
        _ ≤ c' * (1 / 2) := by linarith
        _ ≤ c' * (1 - 4 * ε) := mul_le_mul_of_nonneg_left h12 hc'.le
    have hf0_eq : ∀ ω, f0 ω = Real.exp (c' * B ω) ^ θ := fun ω => by
      unfold f0
      rw [← Real.exp_mul]
      congr 1
      dsimp only [θ]
      field_simp [hc'.ne']
    have hjensen : ∑ ω ∈ D.powerset, pD H act D ω * f0 ω ≤
        (∑ ω ∈ D.powerset, pD H act D ω * Real.exp (c' * B ω)) ^ θ := by
      simp_rw [hf0_eq]
      exact weighted_jensen_rpow D.powerset (pD H act D) (fun ω _ => hpD_nn ω) hpD_sum
        (fun ω => Real.exp (c' * B ω)) (fun ω _ => (Real.exp_pos _).le) hθ_pos hθ_le1
    have hscore := gradLog_Fw_empty_sq_le_hcZsq hd H_fwc P l hY'X hu_cube huY'
    have hmom_T : ∑ ω ∈ D.powerset, pD H act D ω * Real.exp (c' * B ω) ≤ Real.exp (C₃ * T) := by
      rw [hpD_exp (fun ω => Real.exp (c' * B ω))]
      exact hB_mom.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hC₃))
    have hsum_nn : 0 ≤ ∑ ω ∈ D.powerset, pD H act D ω * f0 ω :=
      Finset.sum_nonneg fun ω _ => mul_nonneg (hpD_nn ω) (Real.exp_pos _).le
    have hmom_nn : 0 ≤ ∑ ω ∈ D.powerset, pD H act D ω * Real.exp (c' * B ω) :=
      Finset.sum_nonneg fun ω _ => mul_nonneg (hpD_nn ω) (Real.exp_pos _).le
    calc (∑ ω ∈ D.powerset, pD H act D ω * f0 ω) ^ (1 - 4 * ε)
        ≤ ((∑ ω ∈ D.powerset, pD H act D ω * Real.exp (c' * B ω)) ^ θ) ^ (1 - 4 * ε) :=
          Real.rpow_le_rpow hsum_nn hjensen h14ε_pos.le
      _ ≤ (Real.exp (C₃ * T) ^ θ) ^ (1 - 4 * ε) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hmom_nn _)
            (Real.rpow_le_rpow hmom_nn hmom_T hθ_pos.le) h14ε_pos.le
      _ = Real.exp (C * ε * T) := by
          rw [← Real.exp_mul, ← Real.exp_mul]
          congr 1
          dsimp only [C, θ, ε']
          have h1 : κ * ε / (1 - 4 * ε) / c' * (1 - 4 * ε) = κ * ε / c' := by
            rw [div_right_comm, div_mul_cancel₀ _ h14ε_pos.ne']
          calc C₃ * T * (κ * ε / (1 - 4 * ε) / c') * (1 - 4 * ε)
              = C₃ * T * (κ * ε / (1 - 4 * ε) / c' * (1 - 4 * ε)) := by ring
            _ = C₃ * T * (κ * ε / c') := by rw [h1]
            _ = C₃ * κ / c' * ε * T := by ring
  -- Step 5: Bound Factors `b : Fin 4` via `exp_max_zero_log_le` and real-positivity of `Fw`
  have hfac_b : ∀ b : Fin 4,
      (∑ ω ∈ D.powerset, pD H act D ω * fb b ω) ^ ε ≤ (H₀ + H_b b) ^ ε / H₀ ^ ε := by
    intro b
    have hfb_le : ∀ ω : Finset V, fb b ω ≤ 1 + L_ω b ω := fun ω => by
      unfold fb
      have hmax_nn : 0 ≤ max 0 (Real.log (L_ω b ω)) := le_max_left _ _
      calc Real.exp (κ * max 0 (Real.log (L_ω b ω)))
          ≤ Real.exp (1 * max 0 (Real.log (L_ω b ω))) :=
            Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hκ_le1 hmax_nn)
        _ = Real.exp (max 0 (Real.log (L_ω b ω))) := by rw [one_mul]
        _ ≤ 1 + L_ω b ω := exp_max_zero_log_le (norm_nonneg _)
    have hL_avg : ∑ ω ∈ D.powerset, pD H act D ω * L_ω b ω = H_b b / H₀ := by
      have hdiv := labFC_div_labF_eq_Fw_avg hd H_fwc P l hY'X hFar hu_cube huY' (hyb_off b)
      have hreal_fw : ∀ ω ∈ D.powerset,
          SCSparse.Fw H X d u Y' D ω (SCSparse.cl (y_b b)) = ((L_ω b ω : ℝ) : ℂ) := fun ω _ =>
        (fw_cl_u_eq_one_and_real_pos H X hd u Y' D ω hact_nn huY').2 (y_b b) (hyb_Y' b)
      have hlhs : labFC P l (SCSparse.cl (y_b b)) / (H₀ : ℂ) = ((H_b b / H₀ : ℝ) : ℂ) := by
        rw [Complex.ofReal_div]
        exact congrArg (· / (H₀ : ℂ)) (labFC_ofReal P l (y_b b))
      have hrhs :
          ∑ ω ∈ D.powerset,
              ((pD H act D ω : ℝ) : ℂ) * SCSparse.Fw H X d u Y' D ω (SCSparse.cl (y_b b)) =
            ((∑ ω ∈ D.powerset, pD H act D ω * L_ω b ω : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun ω hω => ?_
        rw [hreal_fw ω hω, Complex.ofReal_mul]
      rw [hlhs, hrhs] at hdiv
      exact (Complex.ofReal_injective hdiv).symm
    have hsum_le : ∑ ω ∈ D.powerset, pD H act D ω * fb b ω ≤ (H₀ + H_b b) / H₀ := by
      calc ∑ ω ∈ D.powerset, pD H act D ω * fb b ω
          ≤ ∑ ω ∈ D.powerset, pD H act D ω * (1 + L_ω b ω) :=
            Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hfb_le ω) (hpD_nn ω)
        _ = (∑ ω ∈ D.powerset, pD H act D ω) + ∑ ω ∈ D.powerset, pD H act D ω * L_ω b ω := by
            simp_rw [mul_add, mul_one]; rw [Finset.sum_add_distrib]
        _ = 1 + H_b b / H₀ := by rw [hpD_sum, hL_avg]
        _ = (H₀ + H_b b) / H₀ := by field_simp [hH₀_pos.ne']
    have hsum_nn : 0 ≤ ∑ ω ∈ D.powerset, pD H act D ω * fb b ω :=
      Finset.sum_nonneg fun ω _ => mul_nonneg (hpD_nn ω) (Real.exp_pos _).le
    calc (∑ ω ∈ D.powerset, pD H act D ω * fb b ω) ^ ε
        ≤ ((H₀ + H_b b) / H₀) ^ ε := Real.rpow_le_rpow hsum_nn hsum_le hε_pos.le
      _ = (H₀ + H_b b) ^ ε / H₀ ^ ε :=
          Real.div_rpow (add_nonneg hH₀_pos.le (hHb_pos b).le) hH₀_pos.le ε
  -- Step 6: Combine factors and clear the `H₀` denominator
  have hprod_b :
      ∏ b : Fin 4, (∑ ω ∈ D.powerset, pD H act D ω * fb b ω) ^ ε ≤
        (∏ b : Fin 4, (H₀ + H_b b) ^ ε) / H₀ ^ (4 * ε) := by
    have h1 :
        ∏ b : Fin 4, (∑ ω ∈ D.powerset, pD H act D ω * fb b ω) ^ ε ≤
          ∏ b : Fin 4, ((H₀ + H_b b) ^ ε / H₀ ^ ε) :=
      Finset.prod_le_prod₀
        (fun b _ => Real.rpow_nonneg
          (Finset.sum_nonneg fun ω _ => mul_nonneg (hpD_nn ω) (Real.exp_pos _).le) ε)
        (fun b _ => hfac_b b)
    have hden : ∏ _b : Fin 4, H₀ ^ ε = H₀ ^ (4 * ε) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
        ← Real.rpow_mul hH₀_pos.le]
      congr 1; push_cast; ring
    rw [Finset.prod_div_distrib, hden] at h1
    exact h1
  have hdiv_bound : ‖labFC P l y_v‖ / H₀ ≤
      Real.exp (C * ε * T) * ((∏ b : Fin 4, (H₀ + H_b b) ^ ε) / H₀ ^ (4 * ε)) :=
    hholder.trans (mul_le_mul hfac0 hprod_b
      (Finset.prod_nonneg fun b _ => Real.rpow_nonneg
        (Finset.sum_nonneg fun ω _ => mul_nonneg (hpD_nn ω) (Real.exp_pos _).le) ε)
      (Real.exp_pos _).le)
  have hmul := (div_le_iff₀ hH₀_pos).1 hdiv_bound
  have hpow_H₀ : H₀ / H₀ ^ (4 * ε) = H₀ ^ (1 - 4 * ε) := by
    rw [Real.rpow_sub hH₀_pos, Real.rpow_one]
  calc ‖labFC P l y_v‖
      ≤ Real.exp (C * ε * T) * ((∏ b : Fin 4, (H₀ + H_b b) ^ ε) / H₀ ^ (4 * ε)) * H₀ := hmul
    _ = Real.exp (C * ε * T) * (H₀ / H₀ ^ (4 * ε)) * ∏ b : Fin 4, (H₀ + H_b b) ^ ε := by ring
    _ = Real.exp (C * ε * T) * H₀ ^ (1 - 4 * ε) * ∏ b : Fin 4, (H₀ + H_b b) ^ ε := by
        rw [hpow_H₀]

end N
end SCInterp
end CritFPTAS
