import CritFPTAS.SCCutsPreStmts
import CritFPTAS.sngreenFinal
import CritFPTAS.Walks

/-!
# CUTS-PRE node [P4-CHARGE] `p4_charge`: proof (`cuts.md:34`, `SCCutsPreNodes.lean:113`)
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCCutsPre.N

open CritFPTAS.SCCutsPre

namespace p4_charge_aux

/-- Telescoping bound on partial sums of `(1 + j)⁻²`. -/
lemma inv_sq_sum_le (n : ℕ) :
    ∑ j ∈ range n, (((1 : ℝ) + j) ^ 2)⁻¹ ≤ 2 - 2 / ((n : ℝ) + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have key : (((1 : ℝ) + n) ^ 2)⁻¹ ≤
        2 / ((n : ℝ) + 1) - 2 / (((n + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      have h1 : (0 : ℝ) < n + 1 := by linarith
      have h2 : (0 : ℝ) < n + 1 + 1 := by linarith
      rw [inv_eq_one_div, div_sub_div _ _ h1.ne' h2.ne',
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (n : ℝ)]
    linarith

/-- Summability of `j ↦ (1 + j)⁻²`. -/
lemma summable_inv_sq : Summable (fun j : ℕ => (((1 : ℝ) + j) ^ 2)⁻¹) := by
  refine summable_of_sum_range_le (c := 2) (fun _ => by positivity) fun n => ?_
  have h := inv_sq_sum_le n
  have : (0 : ℝ) ≤ 2 / ((n : ℝ) + 1) := by positivity
  linarith

/-- Upper bound `∑' j, (1 + j)⁻² ≤ 2`. -/
lemma tsum_inv_sq_le : ∑' j : ℕ, (((1 : ℝ) + j) ^ 2)⁻¹ ≤ 2 := by
  refine Real.tsum_le_of_sum_range_le (fun _ => by positivity) fun n => ?_
  have h := inv_sq_sum_le n
  have : (0 : ℝ) ≤ 2 / ((n : ℝ) + 1) := by positivity
  linarith

/-- Pointwise bound `(1 + j)⁻⁶ ≤ (1 + j)⁻²`. -/
lemma inv_pow_six_le_inv_sq (j : ℕ) : (((1 : ℝ) + j) ^ 6)⁻¹ ≤ (((1 : ℝ) + j) ^ 2)⁻¹ := by
  have h1 : (1 : ℝ) ≤ 1 + (j : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by decide))

/-- `failProb ≤ 1` (`WalksPhi.lean:49`). -/
lemma failProb_le_one {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d j : ℕ) (x : V) : Walks.failProb G d j x ≤ 1 := by
  unfold Walks.failProb
  have h0 : 0 ≤ ∑ l ∈ (Walks.liveSet G x).filter (fun l => l.length = j + 1),
      Walks.liveWt d l := Finset.sum_nonneg fun l _ => Walks.liveWt_nonneg d l
  linarith

/-- `0 ≤ degDefect` under degree bound `≤ d + 1` (`SCGenDart.lean:62`). -/
lemma degDefect_nonneg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V) :
    0 ≤ SCGen.degDefect G d x := by
  unfold SCGen.degDefect
  have hdx : (G.degree x : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hdeg x
  have : (G.degree x : ℝ) / ((d : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 hdx
  linarith

/-- Summability of the failure-probability series in `cutCharge` (`SCCutsPreDefs.lean:86`). -/
lemma failTerm_summable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V) :
    Summable (fun j : ℕ => ((1 + (j : ℝ)) ^ 6)⁻¹ * Walks.failProb G d j x) := by
  refine Summable.of_nonneg_of_le
    (fun j => mul_nonneg (by positivity) (Walks.failProb_nonneg hd hdeg j x))
    (fun j => ?_) summable_inv_sq
  exact (mul_le_of_le_one_right (by positivity) (failProb_le_one G d j x)).trans
    (inv_pow_six_le_inv_sq j)

/-- Bound `∑_{l < j} (l + 1) ≤ (1 + j)²`. -/
lemma sum_range_add_one_le (j : ℕ) :
    ∑ l ∈ range j, ((l : ℝ) + 1) ≤ (1 + (j : ℝ)) ^ 2 := by
  calc ∑ l ∈ range j, ((l : ℝ) + 1)
      ≤ ∑ _l ∈ range j, (1 + (j : ℝ)) := by
        refine Finset.sum_le_sum fun l hl => ?_
        have : (l : ℝ) < j := by exact_mod_cast Finset.mem_range.1 hl
        linarith
    _ = (j : ℝ) * (1 + (j : ℝ)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (1 + (j : ℝ)) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) j]

end p4_charge_aux

/-- **[P4-CHARGE]** (`cuts.md:34`, frozen template `SCCutsPreNodes.lean:113`). -/
theorem p4_charge_proof {d : ℕ} (hd : 2 ≤ d) (h4f : P4FailStmt d) : P4ChargeStmt d := by
  obtain ⟨Cf, hCf0, hCf⟩ := h4f
  obtain ⟨B₀, hB₀⟩ := Walks.green_square_sum.{0} d hd
  obtain ⟨CD₀, hCD₀⟩ := green_cycle_bound hd
  set B : ℝ := max B₀ 0
  set CD : ℝ := max CD₀ 0
  set M : ℝ := CD + 2
  set Ch : ℝ := (2 * Cf * B + 1) * M
  have hB0 : 0 ≤ B := le_max_right _ _
  have hCD0 : 0 ≤ CD := le_max_right _ _
  have hM0 : 0 ≤ M := by positivity
  have hCh0 : 0 ≤ Ch := by positivity
  have hd1 : 1 ≤ d := by omega
  refine ⟨Ch, hCh0, fun V _ _ G _ hdeg => ?_⟩
  have hB : ∀ x : V, ∑ y, Walks.greenFn G d x y ^ 2 ≤ B := fun x =>
    (hB₀ V G hdeg x).trans (le_max_left _ _)
  have hGD : ∀ x : V, ∑ y, Walks.greenFn G d x y * cycleSum G d y ≤ CD := fun x =>
    (hCD₀ V G hdeg x).trans (le_max_left _ _)
  have hGm : ∀ x : V, ∑ y, Walks.greenFn G d x y * SCGen.degDefect G d y ≤ 2 := fun x =>
    SCGreen.green_miss_le hd1 hdeg x
  have hGdm : ∀ x : V,
      ∑ y, Walks.greenFn G d x y * (cycleSum G d y + SCGen.degDefect G d y) ≤ M := fun x => by
    have hsplit : ∑ y, Walks.greenFn G d x y * (cycleSum G d y + SCGen.degDefect G d y) =
        (∑ y, Walks.greenFn G d x y * cycleSum G d y) +
        ∑ y, Walks.greenFn G d x y * SCGen.degDefect G d y := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [hsplit]
    linarith [hGD x, hGm x]
  have hdm0 : ∀ z : V, 0 ≤ cycleSum G d z + SCGen.degDefect G d z := fun z =>
    add_nonneg (SCPos0.cycleSum_nonneg G d z) (p4_charge_aux.degDefect_nonneg G hdeg z)
  have hsum_y : ∀ y : V,
      Summable (fun j : ℕ => ((1 + (j : ℝ)) ^ 6)⁻¹ * Walks.failProb G d j y) := fun y =>
    p4_charge_aux.failTerm_summable G hd1 hdeg y
  have hcc0 : ∀ x : V, 0 ≤ cutCharge G d x := fun x => by
    unfold cutCharge
    have h1 : 0 ≤ ∑' j : ℕ, ((1 + (j : ℝ)) ^ 6)⁻¹ * Walks.failProb G d j x :=
      tsum_nonneg fun j => mul_nonneg (by positivity) (Walks.failProb_nonneg hd1 hdeg j x)
    linarith [SCPos0.cycleSum_nonneg G d x, p4_charge_aux.degDefect_nonneg G hdeg x]
  have hGcc : ∀ x : V, ∑ y, Walks.greenFn G d x y * cutCharge G d y ≤ Ch := by
    intro x
    -- `G G_l ≤ (l + 1) B G` entrywise
    have hsp : ∀ (l : ℕ) (z : V), ∑ y, Walks.greenFn G d x y * Walks.greenLen G d l y z ≤
        ((l : ℝ) + 1) * B * Walks.greenFn G d x z := fun l z =>
      le_trans (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
        (SCPos0.greenLen_le_greenLe G d l y z) (Walks.greenFn_nonneg G d x y))
        (SCGreen.splice_green_le hB l x z)
    -- Per-`j` bound on `G b_j`
    have hGfail : ∀ j : ℕ, ∑ y, Walks.greenFn G d x y * Walks.failProb G d j y ≤
        Cf * ((1 + (j : ℝ)) ^ 2 * (B * M)) := by
      intro j
      have h1 : ∑ y, Walks.greenFn G d x y * Walks.failProb G d j y ≤
          ∑ y, Walks.greenFn G d x y * (Cf * ∑ l ∈ range j, ∑ z, Walks.greenLen G d l y z *
            (cycleSum G d z + SCGen.degDefect G d z)) :=
        Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (hCf V G hdeg j y) (Walks.greenFn_nonneg G d x y)
      have hswap : ∑ y, Walks.greenFn G d x y * (Cf * ∑ l ∈ range j, ∑ z,
            Walks.greenLen G d l y z * (cycleSum G d z + SCGen.degDefect G d z)) =
          Cf * ∑ l ∈ range j, ∑ z, (∑ y, Walks.greenFn G d x y * Walks.greenLen G d l y z) *
            (cycleSum G d z + SCGen.degDefect G d z) := by
        calc ∑ y, Walks.greenFn G d x y * (Cf * ∑ l ∈ range j, ∑ z,
                Walks.greenLen G d l y z * (cycleSum G d z + SCGen.degDefect G d z))
            = ∑ y, ∑ l ∈ range j, ∑ z, Cf * (Walks.greenFn G d x y *
                Walks.greenLen G d l y z * (cycleSum G d z + SCGen.degDefect G d z)) := by
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun z _ => by ring
          _ = ∑ l ∈ range j, ∑ z, ∑ y, Cf * (Walks.greenFn G d x y *
                Walks.greenLen G d l y z * (cycleSum G d z + SCGen.degDefect G d z)) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun l _ => Finset.sum_comm
          _ = Cf * ∑ l ∈ range j, ∑ z, (∑ y, Walks.greenFn G d x y * Walks.greenLen G d l y z) *
                (cycleSum G d z + SCGen.degDefect G d z) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [← Finset.mul_sum, Finset.sum_mul]
      have hinner : ∀ l ∈ range j, ∑ z, (∑ y, Walks.greenFn G d x y * Walks.greenLen G d l y z) *
            (cycleSum G d z + SCGen.degDefect G d z) ≤ ((l : ℝ) + 1) * (B * M) := by
        intro l _
        have hstep : ∑ z, (∑ y, Walks.greenFn G d x y * Walks.greenLen G d l y z) *
              (cycleSum G d z + SCGen.degDefect G d z) ≤
            ((l : ℝ) + 1) * B *
              ∑ z, Walks.greenFn G d x z * (cycleSum G d z + SCGen.degDefect G d z) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun z _ => ?_
          calc (∑ y, Walks.greenFn G d x y * Walks.greenLen G d l y z) *
                  (cycleSum G d z + SCGen.degDefect G d z)
              ≤ (((l : ℝ) + 1) * B * Walks.greenFn G d x z) *
                  (cycleSum G d z + SCGen.degDefect G d z) :=
                mul_le_mul_of_nonneg_right (hsp l z) (hdm0 z)
            _ = ((l : ℝ) + 1) * B *
                  (Walks.greenFn G d x z * (cycleSum G d z + SCGen.degDefect G d z)) := by ring
        calc ∑ z, (∑ y, Walks.greenFn G d x y * Walks.greenLen G d l y z) *
                (cycleSum G d z + SCGen.degDefect G d z)
            ≤ ((l : ℝ) + 1) * B * M :=
              hstep.trans (mul_le_mul_of_nonneg_left (hGdm x) (by positivity))
          _ = ((l : ℝ) + 1) * (B * M) := by ring
      refine h1.trans ?_
      rw [hswap]
      refine mul_le_mul_of_nonneg_left ?_ hCf0
      calc ∑ l ∈ range j, ∑ z, (∑ y, Walks.greenFn G d x y * Walks.greenLen G d l y z) *
              (cycleSum G d z + SCGen.degDefect G d z)
          ≤ ∑ l ∈ range j, ((l : ℝ) + 1) * (B * M) := Finset.sum_le_sum hinner
        _ = (∑ l ∈ range j, ((l : ℝ) + 1)) * (B * M) := (Finset.sum_mul _ _ _).symm
        _ ≤ (1 + (j : ℝ)) ^ 2 * (B * M) :=
          mul_le_mul_of_nonneg_right (p4_charge_aux.sum_range_add_one_le j) (by positivity)
    -- Per-`j` weighted bound
    have hterm : ∀ j : ℕ, ∑ y, Walks.greenFn G d x y *
          (((1 + (j : ℝ)) ^ 6)⁻¹ * Walks.failProb G d j y) ≤
        (Cf * B * M) * (((1 + (j : ℝ)) ^ 2)⁻¹) := by
      intro j
      have heq : ∑ y, Walks.greenFn G d x y *
            (((1 + (j : ℝ)) ^ 6)⁻¹ * Walks.failProb G d j y) =
          ((1 + (j : ℝ)) ^ 6)⁻¹ * ∑ y, Walks.greenFn G d x y * Walks.failProb G d j y := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
      have hpow : ((1 + (j : ℝ)) ^ 6)⁻¹ * (1 + (j : ℝ)) ^ 2 ≤ ((1 + (j : ℝ)) ^ 2)⁻¹ := by
        have h1 : (0 : ℝ) < 1 + (j : ℝ) := by positivity
        have h4 : ((1 + (j : ℝ)) ^ 6)⁻¹ * (1 + (j : ℝ)) ^ 2 = ((1 + (j : ℝ)) ^ 4)⁻¹ := by
          field_simp
        rw [h4]
        exact inv_anti₀ (by positivity)
          (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by decide))
      rw [heq]
      calc ((1 + (j : ℝ)) ^ 6)⁻¹ * ∑ y, Walks.greenFn G d x y * Walks.failProb G d j y
          ≤ ((1 + (j : ℝ)) ^ 6)⁻¹ * (Cf * ((1 + (j : ℝ)) ^ 2 * (B * M))) :=
            mul_le_mul_of_nonneg_left (hGfail j) (by positivity)
        _ = (Cf * B * M) * (((1 + (j : ℝ)) ^ 6)⁻¹ * (1 + (j : ℝ)) ^ 2) := by ring
        _ ≤ (Cf * B * M) * (((1 + (j : ℝ)) ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
    -- Sum over `j`
    have hGser : ∑ y, Walks.greenFn G d x y *
        (∑' j : ℕ, ((1 + (j : ℝ)) ^ 6)⁻¹ * Walks.failProb G d j y) ≤ 2 * Cf * B * M := by
      have heq : ∑ y, Walks.greenFn G d x y *
          (∑' j : ℕ, ((1 + (j : ℝ)) ^ 6)⁻¹ * Walks.failProb G d j y) =
          ∑' j : ℕ, ∑ y, Walks.greenFn G d x y *
            (((1 + (j : ℝ)) ^ 6)⁻¹ * Walks.failProb G d j y) := by
        rw [Summable.tsum_finsetSum fun y _ => (hsum_y y).mul_left (Walks.greenFn G d x y)]
        exact Finset.sum_congr rfl fun y _ => tsum_mul_left.symm
      rw [heq]
      have hsumm_lhs : Summable (fun j : ℕ => ∑ y, Walks.greenFn G d x y *
          (((1 + (j : ℝ)) ^ 6)⁻¹ * Walks.failProb G d j y)) :=
        summable_sum fun y _ => (hsum_y y).mul_left (Walks.greenFn G d x y)
      have hle := hsumm_lhs.tsum_le_tsum hterm
        (p4_charge_aux.summable_inv_sq.mul_left (Cf * B * M))
      rw [tsum_mul_left] at hle
      have h2 := mul_le_mul_of_nonneg_left p4_charge_aux.tsum_inv_sq_le
        (by positivity : 0 ≤ Cf * B * M)
      linarith
    -- Combine the three terms of `cutCharge`
    unfold cutCharge
    calc ∑ y, Walks.greenFn G d x y * ((∑' j : ℕ, ((1 + (j : ℝ)) ^ 6)⁻¹ *
            Walks.failProb G d j y) + cycleSum G d y + SCGen.degDefect G d y)
        = (∑ y, Walks.greenFn G d x y * (∑' j : ℕ, ((1 + (j : ℝ)) ^ 6)⁻¹ *
            Walks.failProb G d j y)) +
          ∑ y, Walks.greenFn G d x y * (cycleSum G d y + SCGen.degDefect G d y) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun y _ => by ring
      _ ≤ 2 * Cf * B * M + M := add_le_add hGser (hGdm x)
      _ = Ch := by simp only [Ch]; ring
  have hcc_le : ∀ x : V, cutCharge G d x ≤ Ch := fun x => by
    have h1 := Finset.single_le_sum
      (f := fun y => Walks.greenFn G d x y * cutCharge G d y)
      (fun y _ => mul_nonneg (Walks.greenFn_nonneg G d x y) (hcc0 y)) (Finset.mem_univ x)
    rw [Walks.greenFn_self G d x, one_mul] at h1
    exact h1.trans (hGcc x)
  refine ⟨fun x => ⟨hcc0 x, hcc_le x⟩, hGcc, fun j x => ?_⟩
  have hle1 : ((1 + (j : ℝ)) ^ 6)⁻¹ * Walks.failProb G d j x ≤
      ∑' k : ℕ, ((1 + (k : ℝ)) ^ 6)⁻¹ * Walks.failProb G d k x :=
    (hsum_y x).le_tsum j (fun k _ => mul_nonneg (by positivity)
      (Walks.failProb_nonneg hd1 hdeg k x))
  have hle2 : ((1 + (j : ℝ)) ^ 6)⁻¹ * Walks.failProb G d j x ≤ cutCharge G d x := by
    unfold cutCharge
    linarith [SCPos0.cycleSum_nonneg G d x, p4_charge_aux.degDefect_nonneg G hdeg x]
  have hp : (0 : ℝ) < (1 + (j : ℝ)) ^ 6 := by positivity
  calc Walks.failProb G d j x
      = (1 + (j : ℝ)) ^ 6 * (((1 + (j : ℝ)) ^ 6)⁻¹ * Walks.failProb G d j x) := by field_simp
    _ ≤ (1 + (j : ℝ)) ^ 6 * cutCharge G d x := mul_le_mul_of_nonneg_left hle2 hp.le

end CritFPTAS.SCCutsPre.N

#print axioms CritFPTAS.SCCutsPre.N.p4_charge_proof
