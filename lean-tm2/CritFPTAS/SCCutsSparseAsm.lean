import CritFPTAS.SCCutsSparseStmts
import CritFPTAS.SCLargeBasic

/-!
# CUTS-SPARSE (obligation `sccutssparse`): proved helpers and the assemblies (sorry-free)

Every theorem here is proved. The assemblies take the nodes and the upstream interface theorems as
hypotheses typed by their frozen `Prop` forms (`SCCutsSparseStmts.lean`, `SCLargeDefs.lean`,
`SCCutsPreStmts.lean`); `SCCutsSparse.lean` wires them to the node templates.

* Helpers: the critical law is a probability law (`muC_nonneg`, `muC_sum_one`), `|condE| ≤ M`,
  linearity of `condE`, `0 ≤ s_{ax} ≤ 1` and `|Y_i| ≤ 1` (`sRow_mem`, `abs_Yrow_le_one`),
  `|M_i|, |M_i^0| ≤ 1`, `|Q_i| ≤ 2`, the log-moment calculus (`logE_mono_supp`, `logE_add_const`),
  `FlipRatio` for the critical law (`flipRatio_muC`), `V_i ≤ d^{1−n_i}`, the dyadic radius bound
  `2⌊R/10⌋ ≤ ⌊(R−1)/5⌋`, and `pinErr_le_pinSup` (the optimum `pinSup` is a genuine supremum).
* `sparse_p2_of_nodes`: [SPARSE-P2] from [P20] and [Q44] (cuts.md:268 "Combine with (P20) by
  Cauchy–Schwarz").
* `p17_of_nodes`: [P17] from [P17-MSG] and [P17-ENERGY] (local sums, bounded multiplicity).
* `q44_of_nodes`: [Q44] from [Q-GRAPH], [Q-TILT], [P19] and (P4) (full balls).
* `p20_of_nodes`: [P20] from SC-LARGE **REG-NET** and (L2), [P18], [P19], [BALL-BIAS] and (P4)
  (cuts.md:248: "apply large §§5.1–5.4 to these regular forward predictions … with (P18) instead of
  (L7)").

Reused (exact names): `SCLarge.sum_mu_exp_pos`, `logE_mono`, `logE_add_half`, `fullBall_mono`
(`SCLargeBasic`, frozen); `SCPositive.hcMu_nonneg`, `hcMu_sum_one` (`SCPositiveBasic`);
`SCProb.hcMu_pos_iff` (`snprobFinal`); `SCTransport.q2r_Hset_anti`, `v0_bundle`, `v_bundle`;
`SCCutsPre.inv_pow_rIdx_le` (`SCCutsPreLemmas`, frozen v1); Mathlib `Real.sSup_nonneg`,
`le_csSup`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCCutsSparse

/-! ## Log-moment calculus -/

section logE

variable {Ω : Type*} [Fintype Ω]

lemma logE_mono_supp {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1) {F F' : Ω → ℝ}
    (h : ∀ ω, 0 < μ ω → F ω ≤ F' ω) :
    Real.log (∑ ω, μ ω * Real.exp (F ω)) ≤ Real.log (∑ ω, μ ω * Real.exp (F' ω)) := by
  refine Real.log_le_log (SCLarge.sum_mu_exp_pos hμ hμ1 F) (Finset.sum_le_sum fun ω _ => ?_)
  rcases (hμ ω).lt_or_eq with hp | h0
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (h ω hp)) (hμ ω)
  · rw [← h0, zero_mul, zero_mul]

lemma logE_add_const {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1) (F : Ω → ℝ) (a : ℝ) :
    Real.log (∑ ω, μ ω * Real.exp (F ω + a)) = Real.log (∑ ω, μ ω * Real.exp (F ω)) + a := by
  have hpos := SCLarge.sum_mu_exp_pos hμ hμ1 F
  have e : ∑ ω, μ ω * Real.exp (F ω + a) = (∑ ω, μ ω * Real.exp (F ω)) * Real.exp a := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun ω _ => by rw [Real.exp_add]; ring
  rw [e, Real.log_mul hpos.ne' (Real.exp_pos a).ne', Real.log_exp]

/-- Monotonicity on the support with an additive constant. -/
lemma logE_le_add {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1) {F F' : Ω → ℝ} {a : ℝ}
    (h : ∀ ω, 0 < μ ω → F ω ≤ F' ω + a) :
    Real.log (∑ ω, μ ω * Real.exp (F ω)) ≤ Real.log (∑ ω, μ ω * Real.exp (F' ω)) + a := by
  rw [← logE_add_const hμ hμ1]
  exact logE_mono_supp hμ hμ1 h

end logE

/-! ## The critical law, conditional expectations, rows -/

section law

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}

lemma muC_nonneg (hd : 2 ≤ d) (σ : V → Bool) : 0 ≤ SCCutsPre.muC G d σ :=
  SCPositive.hcMu_nonneg G (fun _ => (lamc_pos hd).le) σ

lemma muC_sum_one (hd : 2 ≤ d) : ∑ σ, SCCutsPre.muC G d σ = 1 :=
  SCPositive.hcMu_sum_one G (fun _ => (lamc_pos hd).le)

lemma muC_pos_iff (hd : 2 ≤ d) (σ : V → Bool) :
    0 < SCCutsPre.muC G d σ ↔ IsIndep G (SCProb.occSet σ) :=
  SCProb.hcMu_pos_iff G (fun _ => lamc d) (fun _ => lamc_pos hd) σ

lemma muC_empty_pos (hd : 2 ≤ d) : 0 < SCCutsPre.muC G d (fun _ => false) := by
  rw [muC_pos_iff G hd]
  intro x hx
  simp [SCProb.occSet] at hx

/-- `|E_μ[f | σ_B]| ≤ M` when `|f| ≤ M`. -/
lemma abs_condE_le {μ : (V → Bool) → ℝ} (hμ : ∀ σ, 0 ≤ μ σ) (B : Finset V) {f : (V → Bool) → ℝ}
    {M : ℝ} (hf : ∀ τ, |f τ| ≤ M) (σ : V → Bool) : |SCCutsPre.condE μ B f σ| ≤ M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hf σ)
  unfold SCCutsPre.condE
  set N := ∑ τ, if (∀ z ∈ B, τ z = σ z) then μ τ * f τ else 0
  set D := ∑ τ, if (∀ z ∈ B, τ z = σ z) then μ τ else 0
  have hD : 0 ≤ D := Finset.sum_nonneg fun τ _ => by split_ifs <;> simp [hμ τ]
  have hN : |N| ≤ M * D := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun τ _ => ?_
    split_ifs
    · rw [abs_mul, abs_of_nonneg (hμ τ), mul_comm M]
      exact mul_le_mul_of_nonneg_left (hf τ) (hμ τ)
    · simp
  rcases hD.lt_or_eq with hDp | hD0
  · rw [abs_div, abs_of_pos hDp, div_le_iff₀ hDp]; exact hN
  · rw [← hD0, div_zero, abs_zero]; exact hM

/-- Linearity of `E_μ[· | σ_B]`. -/
lemma condE_add_smul (μ : (V → Bool) → ℝ) (B : Finset V) (f g : (V → Bool) → ℝ) (r : ℝ)
    (σ : V → Bool) :
    SCCutsPre.condE μ B (fun τ => f τ + r * g τ) σ =
      SCCutsPre.condE μ B f σ + r * SCCutsPre.condE μ B g σ := by
  unfold SCCutsPre.condE
  have e : (∑ τ, if (∀ z ∈ B, τ z = σ z) then μ τ * (f τ + r * g τ) else 0) =
      (∑ τ, if (∀ z ∈ B, τ z = σ z) then μ τ * f τ else 0) +
        r * ∑ τ, if (∀ z ∈ B, τ z = σ z) then μ τ * g τ else 0 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun τ _ => by split_ifs <;> ring
  rw [e, add_div, mul_div_assoc]

/-- On the support of the critical law, an edge is never fully occupied. -/
lemma not_both_of_pos (hd : 2 ≤ d) {a x : V} (hax : G.Adj a x) {τ : V → Bool}
    (hτ : 0 < SCCutsPre.muC G d τ) : ¬ (τ a = true ∧ τ x = true) := by
  rintro ⟨ha, hx⟩
  have hI := (muC_pos_iff G hd τ).1 hτ
  exact hI a (by simp [SCProb.occSet, ha]) x (by simp [SCProb.occSet, hx]) hax

/-- `0 ≤ s_{ax} ≤ 1` for a directed row of the critical law (`s_{ax} = μ(σ_x=1 | σ_a=0)`). -/
lemma sRow_mem (hd : 2 ≤ d) {a x : V} (hax : G.Adj a x) :
    0 ≤ SCCutsPre.sRow (SCCutsPre.muC G d) a x ∧ SCCutsPre.sRow (SCCutsPre.muC G d) a x ≤ 1 := by
  set μ := SCCutsPre.muC G d
  have hμ := muC_nonneg G hd
  have hμ1 := muC_sum_one G hd
  have hocc0 : ∀ (z : V) τ, 0 ≤ SCCutsPre.occB z τ := fun z τ => by
    unfold SCCutsPre.occB; split_ifs <;> norm_num
  have hocc1 : ∀ (z : V) τ, SCCutsPre.occB z τ ≤ 1 := fun z τ => by
    unfold SCCutsPre.occB; split_ifs <;> norm_num
  -- `E σ_x ≤ 1 − E σ_a`
  have hle : SCCutsPre.Ex μ (SCCutsPre.occB x) ≤ 1 - SCCutsPre.Ex μ (SCCutsPre.occB a) := by
    unfold SCCutsPre.Ex
    rw [← hμ1, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun τ _ => ?_
    rcases (hμ τ).lt_or_eq with hp | h0
    · have hnb := not_both_of_pos G hd hax hp
      have : SCCutsPre.occB x τ ≤ 1 - SCCutsPre.occB a τ := by
        unfold SCCutsPre.occB
        by_cases ha : τ a = true <;> by_cases hx : τ x = true <;> simp_all
      nlinarith [hμ τ]
    · have h0' : μ τ = 0 := h0.symm
      rw [h0']; simp only [zero_mul]; linarith [hμ τ]
  -- `E σ_a < 1`
  have hlt : SCCutsPre.Ex μ (SCCutsPre.occB a) < 1 := by
    unfold SCCutsPre.Ex
    rw [← hμ1]
    have hτ0 := muC_empty_pos G hd
    have hsplit : ∀ τ, μ τ * SCCutsPre.occB a τ ≤ μ τ := fun τ => by
      nlinarith [hμ τ, hocc1 a τ]
    have h0 : μ (fun _ => false) * SCCutsPre.occB a (fun _ => false) < μ (fun _ => false) := by
      simp [SCCutsPre.occB]; exact hτ0
    exact Finset.sum_lt_sum (fun τ _ => hsplit τ) ⟨fun _ => false, Finset.mem_univ _, h0⟩
  have hden : 0 < 1 - SCCutsPre.Ex μ (SCCutsPre.occB a) := by linarith
  have hnum : 0 ≤ SCCutsPre.Ex μ (SCCutsPre.occB x) :=
    Finset.sum_nonneg fun τ _ => mul_nonneg (hμ τ) (hocc0 x τ)
  unfold SCCutsPre.sRow
  exact ⟨div_nonneg hnum hden.le, (div_le_one hden).2 hle⟩

/-- `E_μσ_a < 1` in the critical law (the empty configuration has positive mass). -/
lemma Ex_occB_lt_one (hd : 2 ≤ d) (a : V) :
    SCCutsPre.Ex (SCCutsPre.muC G d) (SCCutsPre.occB a) < 1 := by
  have hμ := muC_nonneg G hd
  have hμ1 := muC_sum_one G hd
  unfold SCCutsPre.Ex
  rw [← hμ1]
  have hτ0 := muC_empty_pos G hd
  have hsplit : ∀ τ, SCCutsPre.muC G d τ * SCCutsPre.occB a τ ≤ SCCutsPre.muC G d τ := fun τ => by
    have : SCCutsPre.occB a τ ≤ 1 := by unfold SCCutsPre.occB; split_ifs <;> norm_num
    nlinarith [hμ τ]
  have h0 : SCCutsPre.muC G d (fun _ => false) * SCCutsPre.occB a (fun _ => false) <
      SCCutsPre.muC G d (fun _ => false) := by
    simp [SCCutsPre.occB]; exact hτ0
  exact Finset.sum_lt_sum (fun τ _ => hsplit τ) ⟨fun _ => false, Finset.mem_univ _, h0⟩

/-- `s_{ax}(1 − E_μσ_a) = E_μσ_x`, i.e. `E_μY_i = 0` (cuts.md:225 "Use the centered observable"). -/
lemma sRow_mul_eq (hd : 2 ≤ d) (a x : V) :
    SCCutsPre.sRow (SCCutsPre.muC G d) a x * (1 - SCCutsPre.Ex (SCCutsPre.muC G d) (SCCutsPre.occB a)) =
      SCCutsPre.Ex (SCCutsPre.muC G d) (SCCutsPre.occB x) := by
  have h := Ex_occB_lt_one G hd a
  unfold SCCutsPre.sRow
  exact div_mul_cancel₀ _ (by linarith)

/-- `|Y_i| ≤ 1` everywhere. -/
lemma abs_Yrow_le_one (hd : 2 ≤ d) {a x : V} (hax : G.Adj a x) (τ : V → Bool) :
    |SCCutsPre.Yrow (SCCutsPre.muC G d) a x τ| ≤ 1 := by
  obtain ⟨h0, h1⟩ := sRow_mem G hd hax
  unfold SCCutsPre.Yrow SCCutsPre.occB
  set s := SCCutsPre.sRow (SCCutsPre.muC G d) a x
  rw [abs_le]
  by_cases ha : τ a = true <;> by_cases hx : τ x = true <;> simp [ha, hx] <;>
    constructor <;> linarith

lemma abs_M0_le_one (hd : 2 ≤ d) {a x : V} (hax : G.Adj a x) (s : ℕ) (σ : V → Bool) :
    |M0 G d a x s σ| ≤ 1 :=
  abs_condE_le (muC_nonneg G hd) _ (abs_Yrow_le_one G hd hax) σ

lemma abs_M0pin_le_one (hd : 2 ≤ d) {a x : V} (hax : G.Adj a x) (s : ℕ) (S : Finset V)
    (σ : V → Bool) : |M0pin G d a x s S σ| ≤ 1 :=
  abs_condE_le (muC_nonneg G hd) _ (abs_Yrow_le_one G hd hax) σ

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma abs_Mi_le_one (hd : 2 ≤ d) (F : CutRows V d ι) (i : ι) (hax : G.Adj (F.a i) (F.x i))
    (σ : V → Bool) : |Mi G d F i σ| ≤ 1 :=
  abs_condE_le (muC_nonneg G hd) _ (abs_Yrow_le_one G hd hax) σ

lemma abs_Qi_le_two (hd : 2 ≤ d) (F : CutRows V d ι) (i : ι) (hax : G.Adj (F.a i) (F.x i))
    (σ : V → Bool) : |Qi G d F i σ| ≤ 2 := by
  unfold Qi
  have h1 := abs_Mi_le_one G hd F i hax σ
  have h2 := abs_M0_le_one G hd hax (ballRad (F.R i)) σ
  calc |Mi G d F i σ - M0 G d (F.a i) (F.x i) (ballRad (F.R i)) σ|
      ≤ |Mi G d F i σ| + |M0 G d (F.a i) (F.x i) (ballRad (F.R i)) σ| := abs_sub _ _
    _ ≤ 2 := by linarith

lemma sq_Mi_le (F : CutRows V d ι) (i : ι) (σ : V → Bool) :
    Mi G d F i σ ^ 2 ≤ 2 * M0 G d (F.a i) (F.x i) (ballRad (F.R i)) σ ^ 2 + 2 * Qi G d F i σ ^ 2 := by
  unfold Qi
  nlinarith [sq_nonneg (Mi G d F i σ - 2 * M0 G d (F.a i) (F.x i) (ballRad (F.R i)) σ)]

end law

/-! ## The optimum `pinSup` is a genuine supremum -/

section pins

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}

lemma pinErr_le_two (hd : 2 ≤ d) {H : V → ℝ} {a x : V} (hax : G.Adj a x) (s : ℕ) (σ : V → Bool)
    {π : Finset V → ℝ} (hπ : IsPinLaw H π) : pinErr G d a x s σ π ≤ 2 := by
  unfold pinErr
  have hterm : ∀ S, π S * |M0 G d a x s σ - M0pin G d a x s S σ| ≤ π S * 2 := fun S => by
    have h1 := abs_M0_le_one G hd hax s σ
    have h2 := abs_M0pin_le_one G hd hax s S σ
    have h3 : |M0 G d a x s σ - M0pin G d a x s S σ| ≤ 2 :=
      (abs_sub _ _).trans (by linarith)
    exact mul_le_mul_of_nonneg_left h3 (hπ.1 S)
  calc ∑ S, π S * |M0 G d a x s σ - M0pin G d a x s S σ| ≤ ∑ S, π S * 2 :=
        Finset.sum_le_sum fun S _ => hterm S
    _ = 2 := by rw [← Finset.sum_mul, hπ.2.1, one_mul]

lemma pinErr_nonneg {a x : V} (s : ℕ) (σ : V → Bool) {H : V → ℝ} {π : Finset V → ℝ}
    (hπ : IsPinLaw H π) : 0 ≤ pinErr G d a x s σ π :=
  Finset.sum_nonneg fun S _ => mul_nonneg (hπ.1 S) (abs_nonneg _)

lemma pinSup_nonneg (H : V → ℝ) (a x : V) (s : ℕ) : 0 ≤ pinSup G d H a x s := by
  refine Real.sSup_nonneg fun e he => ?_
  obtain ⟨σ, π, -, hπ, rfl⟩ := he
  exact pinErr_nonneg G s σ hπ

/-- **Non-vacuity of `pinSup`**: it bounds `E_pin|M_i−M_i^{pin}|` at every feasible assignment and
every pin law with envelope `H` (the set is bounded by `2`), so (P17) is a statement about the true
optimal bound `b_i^*`. -/
theorem pinErr_le_pinSup (hd : 2 ≤ d) {H : V → ℝ} {a x : V} (hax : G.Adj a x) (s : ℕ)
    {σ : V → Bool} (hσ : 0 < SCCutsPre.muC G d σ) {π : Finset V → ℝ} (hπ : IsPinLaw H π) :
    pinErr G d a x s σ π ≤ pinSup G d H a x s := by
  refine le_csSup ⟨2, fun e he => ?_⟩ ⟨σ, π, hσ, hπ, rfl⟩
  obtain ⟨σ', π', -, hπ', rfl⟩ := he
  exact pinErr_le_two G hd hax s σ' hπ'

/-- The Dirac law at the empty set is a pin law for every nonnegative envelope (so the supremum
defining `pinSup` is over a nonempty set). -/
lemma isPinLaw_empty {H : V → ℝ} (hH : ∀ z, 0 ≤ H z) :
    IsPinLaw H (fun S => if S = ∅ then 1 else 0) := by
  refine ⟨fun S => by dsimp only; split_ifs <;> norm_num, by simp, fun z => ?_⟩
  rw [Finset.sum_filter]
  refine le_of_eq_of_le (Finset.sum_eq_zero fun S _ => ?_) (hH z)
  by_cases h1 : z ∈ S
  · have h2 : S ≠ ∅ := fun h => by simp [h] at h1
    simp [h1, h2]
  · simp [h1]

end pins

/-! ## Local sums (bounded degree) -/

section local_sums

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}

lemma card_nbClosed_le (hdeg : ∀ v, G.degree v ≤ d + 1) (z : V) : (nbClosed G z).card ≤ d + 2 := by
  unfold nbClosed
  calc (insert z (G.neighborFinset z)).card ≤ (G.neighborFinset z).card + 1 := card_insert_le _ _
    _ = G.degree z + 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree]
    _ ≤ d + 2 := by linarith [hdeg z]

lemma mem_nbClosed_comm {y z : V} : z ∈ nbClosed G y ↔ y ∈ nbClosed G z := by
  unfold nbClosed
  simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset]
  constructor
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm

lemma mem_nb2_comm {x z : V} : z ∈ nb2 G x ↔ x ∈ nb2 G z := by
  unfold nb2
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨y, hy, hz⟩
    exact ⟨y, (mem_nbClosed_comm G).1 hz, (mem_nbClosed_comm G).1 hy⟩
  · rintro ⟨y, hy, hz⟩
    exact ⟨y, (mem_nbClosed_comm G).1 hz, (mem_nbClosed_comm G).1 hy⟩

lemma card_nb2_le (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V) : (nb2 G x).card ≤ (d + 2) ^ 2 := by
  unfold nb2
  calc ((nbClosed G x).biUnion (nbClosed G)).card ≤ ∑ y ∈ nbClosed G x, (nbClosed G y).card :=
        card_biUnion_le
    _ ≤ ∑ _y ∈ nbClosed G x, (d + 2) := Finset.sum_le_sum fun y _ => card_nbClosed_le G hdeg y
    _ = (nbClosed G x).card * (d + 2) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (d + 2) * (d + 2) := Nat.mul_le_mul_right _ (card_nbClosed_le G hdeg x)
    _ = (d + 2) ^ 2 := by ring

lemma nb2_subset {A : Finset V} {x : V} (hx : x ∈ A) : nb2 G x ⊆ nbSet G (nbSet G A) := by
  intro z hz
  unfold nb2 at hz
  unfold nbSet
  simp only [Finset.mem_biUnion] at hz ⊢
  obtain ⟨y, hy, hz⟩ := hz
  exact ⟨y, ⟨x, hx, hy⟩, hz⟩

/-- **Double counting of local sums**: rows at roots in `A` with multiplicity `≤ m` see each site of
`N[N[A]]` at most `m(d+2)²` times. -/
lemma sum_nb2_le {ι : Type} [Fintype ι] [DecidableEq ι] (hdeg : ∀ v, G.degree v ≤ d + 1)
    {A : Finset V} {m : ℕ} (x : ι → V) (J : Finset ι) (hxA : ∀ i ∈ J, x i ∈ A)
    (hm : ∀ z, (J.filter (fun i => x i = z)).card ≤ m) (g : V → ℝ) (hg : ∀ z, 0 ≤ g z) :
    ∑ i ∈ J, ∑ z ∈ nb2 G (x i), g z ≤
      ((m : ℝ) * ((d : ℝ) + 2) ^ 2) * ∑ z ∈ nbSet G (nbSet G A), g z := by
  set N := nbSet G (nbSet G A)
  have e1 : ∀ i ∈ J, ∑ z ∈ nb2 G (x i), g z = ∑ z ∈ N, if z ∈ nb2 G (x i) then g z else 0 := by
    intro i hi
    rw [← Finset.sum_filter]
    congr 1
    ext z
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨nb2_subset G (hxA i hi) h, h⟩, fun h => h.2⟩
  rw [Finset.sum_congr rfl e1, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hg z)
  -- the number of rows seeing `z`
  have hmaps : ((J.filter (fun i => z ∈ nb2 G (x i)) : Finset ι) : Set ι).MapsTo x (nb2 G z) := by
    intro i hi
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hi
    exact (mem_nb2_comm G).1 hi.2
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ y ∈ nb2 G z,
      ((J.filter (fun i => z ∈ nb2 G (x i))).filter (fun i => x i = y)).card ≤ m := fun y _ =>
    (Finset.card_le_card (fun i hi => by
      simp only [Finset.mem_filter] at hi ⊢; exact ⟨hi.1.1, hi.2⟩)).trans (hm y)
  have hsum : ∑ y ∈ nb2 G z, ((J.filter (fun i => z ∈ nb2 G (x i))).filter (fun i => x i = y)).card
      ≤ (nb2 G z).card * m := by
    calc _ ≤ ∑ _y ∈ nb2 G z, m := Finset.sum_le_sum hfib
      _ = (nb2 G z).card * m := by rw [Finset.sum_const, smul_eq_mul]
  have hc := card_nb2_le G hdeg z
  have : ((∑ y ∈ nb2 G z, ((J.filter (fun i => z ∈ nb2 G (x i))).filter
      (fun i => x i = y)).card : ℕ) : ℝ) ≤ (m : ℝ) * ((d : ℝ) + 2) ^ 2 := by
    have h2 : ((nb2 G z).card * m : ℕ) ≤ m * (d + 2) ^ 2 := by
      rw [mul_comm]; exact Nat.mul_le_mul_left _ hc
    have h3 := le_trans hsum h2
    exact_mod_cast h3
  exact this

end local_sums

/-! ## [P17] from [P17-MSG] and [P17-ENERGY] -/

/-- **[P17] assembled**: each optimal pin bound is at most `C` times a local sum of `H` and `f`
([P17-MSG]); squaring, `(Σ_{N²[x]}·)² ≤ (d+2)²Σ_{N²[x]}·²`, bounded multiplicity (`sum_nb2_le`), and
the energy bound of `f` on `N[N[A]]` ([P17-ENERGY]) give `Σ_i(b_i^*)² ≤ C(Θ+‖H‖²)`. -/
theorem p17_of_nodes {d : ℕ} (hd : 2 ≤ d) (hmsg : P17MsgStmt d) (hen : P17EnergyStmt d) :
    P17Stmt d := by
  obtain ⟨q, c, U, Cm, hq1, hq2, hc, hU, hCm, Hm⟩ := hmsg
  intro Kt m hKt
  obtain ⟨Ce, hCe, He⟩ := hen q c U Cm Kt hq1 hq2 hc hU hCm hKt
  set N2 : ℝ := ((d : ℝ) + 2) ^ 2 with hN2
  have hN20 : 0 ≤ N2 := by positivity
  refine ⟨2 * Cm ^ 2 * N2 * ((m : ℝ) * N2) * (1 + Ce), by positivity, ?_⟩
  intro V _ _ G _ hdeg A ι _ _ B J hJ hmult H hH hsupp
  obtain ⟨u, hu, hsup, hpin⟩ := Hm V G hdeg H hH
  set f := SCGen.incMax G u with hf
  have hf0 : ∀ z, 0 ≤ f z := fun z => NNReal.coe_nonneg _
  have hE := He V G hdeg A H hH hsupp u hu hsup
  have hΘ := SCLarge.thetaDy_nonneg' G d Kt A
  -- one row
  have hrow : ∀ i ∈ J, pinSup G d H (B.a i) (B.x i) (B.s i) ^ 2 ≤
      2 * Cm ^ 2 * N2 * ∑ z ∈ nb2 G (B.x i), (H z ^ 2 + f z ^ 2) := by
    intro i hi
    obtain ⟨hax, -, hs1, hball⟩ := hJ i hi
    have h1 := hpin (B.a i) (B.x i) (B.s i) hax hs1 hball
    have h0 := pinSup_nonneg G (d := d) H (B.a i) (B.x i) (B.s i)
    have hS0 : 0 ≤ ∑ z ∈ nb2 G (B.x i), (H z + f z) :=
      Finset.sum_nonneg fun z _ => add_nonneg (hH z).1 (hf0 z)
    have hsq : pinSup G d H (B.a i) (B.x i) (B.s i) ^ 2 ≤
        Cm ^ 2 * (∑ z ∈ nb2 G (B.x i), (H z + f z)) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ h0 h1 2
    have hcs := sq_sum_le_card_mul_sum_sq (s := nb2 G (B.x i)) (f := fun z => H z + f z)
    have hcard : ((nb2 G (B.x i)).card : ℝ) ≤ N2 := by
      rw [hN2]; exact_mod_cast card_nb2_le G hdeg (B.x i)
    have hab : ∑ z ∈ nb2 G (B.x i), (H z + f z) ^ 2 ≤ 2 * ∑ z ∈ nb2 G (B.x i), (H z ^ 2 + f z ^ 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun z _ => by nlinarith [sq_nonneg (H z - f z)]
    have hq0 : 0 ≤ ∑ z ∈ nb2 G (B.x i), (H z + f z) ^ 2 := Finset.sum_nonneg fun z _ => sq_nonneg _
    calc pinSup G d H (B.a i) (B.x i) (B.s i) ^ 2
        ≤ Cm ^ 2 * (∑ z ∈ nb2 G (B.x i), (H z + f z)) ^ 2 := hsq
      _ ≤ Cm ^ 2 * (((nb2 G (B.x i)).card : ℝ) * ∑ z ∈ nb2 G (B.x i), (H z + f z) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ ≤ Cm ^ 2 * (N2 * (2 * ∑ z ∈ nb2 G (B.x i), (H z ^ 2 + f z ^ 2))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul hcard hab hq0 hN20
      _ = 2 * Cm ^ 2 * N2 * ∑ z ∈ nb2 G (B.x i), (H z ^ 2 + f z ^ 2) := by ring
  have hJA : ∀ i ∈ J, B.x i ∈ A := fun i hi => (hJ i hi).2.1
  have hdc := sum_nb2_le G hdeg B.x J hJA hmult (fun z => H z ^ 2 + f z ^ 2)
    (fun z => add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hH2 : ∑ z ∈ nbSet G (nbSet G A), H z ^ 2 ≤ ∑ z, H z ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun z _ _ => sq_nonneg _
  have hloc : ∑ z ∈ nbSet G (nbSet G A), (H z ^ 2 + f z ^ 2) ≤
      (1 + Ce) * (SCTransport.thetaDy G d Kt A + ∑ z, H z ^ 2) := by
    rw [Finset.sum_add_distrib]
    have hH20 : 0 ≤ ∑ z, H z ^ 2 := Finset.sum_nonneg fun z _ => sq_nonneg _
    nlinarith
  calc ∑ i ∈ J, pinSup G d H (B.a i) (B.x i) (B.s i) ^ 2
      ≤ ∑ i ∈ J, 2 * Cm ^ 2 * N2 * ∑ z ∈ nb2 G (B.x i), (H z ^ 2 + f z ^ 2) :=
        Finset.sum_le_sum hrow
    _ = 2 * Cm ^ 2 * N2 * ∑ i ∈ J, ∑ z ∈ nb2 G (B.x i), (H z ^ 2 + f z ^ 2) := by
        rw [Finset.mul_sum]
    _ ≤ 2 * Cm ^ 2 * N2 * (((m : ℝ) * ((d : ℝ) + 2) ^ 2) *
          ∑ z ∈ nbSet G (nbSet G A), (H z ^ 2 + f z ^ 2)) :=
        mul_le_mul_of_nonneg_left hdc (by positivity)
    _ ≤ 2 * Cm ^ 2 * N2 * (((m : ℝ) * N2) *
          ((1 + Ce) * (SCTransport.thetaDy G d Kt A + ∑ z, H z ^ 2))) := by
        rw [← hN2]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hloc (by positivity))
          (by positivity)
    _ = 2 * Cm ^ 2 * N2 * ((m : ℝ) * N2) * (1 + Ce) *
          (SCTransport.thetaDy G d Kt A + ∑ z, H z ^ 2) := by ring

/-! ## Scales, `V₀`, flips of the critical law -/

section scales

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}

/-- `v ≤ d · d^{-⌈log_d(1/v)⌉}` for `0 < v ≤ 1` (so `V_i ≤ d^{1−n_i}`). -/
lemma le_mul_pow_rIdx (hd : 2 ≤ d) {v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) :
    v ≤ (d : ℝ) * ((d : ℝ)⁻¹) ^ SCTransport.rIdx d v := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hd0 : (0 : ℝ) < d := by linarith
  unfold SCTransport.rIdx
  set t := Real.logb d (1 / v) with ht
  have h1v : 1 ≤ 1 / v := by rw [le_div_iff₀ hv]; linarith
  have ht0 : 0 ≤ t := Real.logb_nonneg hd1 h1v
  have hlt : ((⌈t⌉₊ : ℕ) : ℝ) < t + 1 := Nat.ceil_lt_add_one ht0
  have h1 : (d : ℝ) ^ t = 1 / v := Real.rpow_logb hd0 hd1.ne' (by positivity)
  have h2 : (d : ℝ) ^ ((⌈t⌉₊ : ℕ) : ℝ) < (d : ℝ) ^ (t + 1) :=
    Real.rpow_lt_rpow_of_exponent_lt hd1 hlt
  rw [Real.rpow_natCast, Real.rpow_add hd0, Real.rpow_one, h1] at h2
  have hpow : 0 < (d : ℝ) ^ ⌈t⌉₊ := by positivity
  have h3 : (d : ℝ) ^ ⌈t⌉₊ * v < d := by
    calc (d : ℝ) ^ ⌈t⌉₊ * v < (1 / v * d) * v := mul_lt_mul_of_pos_right h2 hv
      _ = d := by field_simp
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpow]
  linarith

lemma mul_inv_pow_eq {n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) :
    (d : ℝ) * ((d : ℝ)⁻¹) ^ n = ((d : ℝ)⁻¹) ^ (n - 1) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ]
  field_simp

/-- `V₀ > 0` (TRANSPORT-A `v0_bundle`, with the charge bounds of [P4-CHARGE]). -/
lemma V0c_pos (hd : 2 ≤ d) (h4c : SCCutsPre.P4ChargeStmt d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (x : V) : 0 < SCCutsPre.V0c G d x := by
  obtain ⟨Ch, hCh, H⟩ := h4c
  obtain ⟨hb, hG, -⟩ := H V G hdeg
  obtain ⟨C, -, Hv⟩ := SCTransport.v0_bundle hd Ch
  have h := ((Hv V G hdeg (SCCutsPre.cutCharge G d) hb hG).1 x).1
  have hcard : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨x⟩
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ)⁻¹ := by positivity
  exact lt_of_lt_of_le hpos h

lemma dyScale_eq (n : ℕ) : SCCutsPre.dyScale n = 2 ^ Nat.log 2 n := rfl

lemma dyScale_le {n : ℕ} (hn : n ≠ 0) : SCCutsPre.dyScale n ≤ n :=
  Nat.pow_log_le_self 2 hn

lemma one_le_dyScale (n : ℕ) : 1 ≤ SCCutsPre.dyScale n := Nat.one_le_two_pow

/-- A dyadic scale is not divisible by `5`, so `2⌊R/10⌋ ≤ ⌊(R−1)/5⌋` (cuts.md:248 "The ambient full
ball through `2s−O(1)` suffices", with `s = ⌊R/10⌋`). -/
lemma two_ballRad_le (n : ℕ) :
    2 * ballRad (SCCutsPre.dyScale n) ≤ (SCCutsPre.dyScale n - 1) / 5 := by
  have h5 : ¬ 5 ∣ SCCutsPre.dyScale n := by
    intro h
    have := (Nat.Prime.dvd_of_dvd_pow Nat.prime_five h)
    omega
  unfold ballRad
  omega

/-- The rows with full balls: if `V₀(x) ≤ V_i ≤ 1`, `R_i ≥ 32 + h₀`, and (P4) gives full balls of
radius `h/5` when `V₀ ≤ d^{−h}`, `h ≥ h₀`, then the ball of radius `2⌊R_i/10⌋` at `x_i` is full. -/
lemma fullBall_of_P4 (hd : 2 ≤ d) {h₀ : ℕ}
    (H4 : ∀ (x : V) (h : ℕ), h₀ ≤ h → SCCutsPre.V0c G d x ≤ ((d : ℝ)⁻¹) ^ h →
      SCCutsPre.FullBall G d x (h / 5))
    {x : V} {v : ℝ} (hv0 : SCCutsPre.V0c G d x ≤ v) (hvpos : 0 < v) (hv1 : v ≤ 1)
    (hR : 32 + h₀ ≤ SCCutsPre.dyScale (SCTransport.rIdx d v)) :
    SCCutsPre.FullBall G d x (2 * ballRad (SCCutsPre.dyScale (SCTransport.rIdx d v))) := by
  set n := SCTransport.rIdx d v
  have hn0 : n ≠ 0 := by
    intro h; rw [h] at hR; simp [SCCutsPre.dyScale] at hR; omega
  have hRn := dyScale_le hn0
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn0
  have hV : SCCutsPre.V0c G d x ≤ ((d : ℝ)⁻¹) ^ (n - 1) := by
    rw [← mul_inv_pow_eq hd hn1]; exact hv0.trans (le_mul_pow_rIdx hd hvpos hv1)
  have hball := H4 x (n - 1) (by omega) hV
  have hrad : 2 * ballRad (SCCutsPre.dyScale n) ≤ (n - 1) / 5 :=
    (two_ballRad_le n).trans (Nat.div_le_div_right (by omega))
  exact SCLarge.fullBall_mono G (d := d) hball hrad

lemma occSet_update_true (σ : V → Bool) (z : V) :
    SCProb.occSet (Function.update σ z true) =
      insert z (SCProb.occSet (Function.update σ z false)) := by
  ext w
  by_cases h : w = z
  · subst h; simp [SCProb.occSet]
  · simp [SCProb.occSet, Function.update_apply, h]

lemma muC_update_true (hd : 2 ≤ d) (σ : V → Bool) (z : V)
    (h1 : 0 < SCCutsPre.muC G d (Function.update σ z true)) :
    SCCutsPre.muC G d (Function.update σ z true) =
      lamc d * SCCutsPre.muC G d (Function.update σ z false) := by
  have hI1 := (muC_pos_iff G hd _).1 h1
  have hsub : SCProb.occSet (Function.update σ z false) ⊆ SCProb.occSet (Function.update σ z true) := by
    rw [occSet_update_true]; exact Finset.subset_insert _ _
  have hI0 : IsIndep G (SCProb.occSet (Function.update σ z false)) :=
    fun x hx y hy => hI1 x (hsub hx) y (hsub hy)
  have hz : z ∉ SCProb.occSet (Function.update σ z false) := by simp [SCProb.occSet]
  unfold SCCutsPre.muC SCProb.hcMu SCProb.hcWeight
  rw [if_pos hI1, if_pos hI0, occSet_update_true, Finset.prod_insert hz]
  ring

/-- **The critical law has comparable flip ends** (`FlipRatio` with `min(λ_c, 1/λ_c)`, cuts.md:138
"by the fixed positive activity bounds"). -/
lemma flipRatio_muC (hd : 2 ≤ d) :
    SCCutsPre.FlipRatio (min (lamc d) (lamc d)⁻¹) (SCCutsPre.muC G d) := by
  intro σ z h1 h0
  have hl := lamc_pos hd
  have key := muC_update_true G hd σ z h1
  have hμ0 := muC_nonneg G hd (Function.update σ z false)
  have hm1 : min (lamc d) (lamc d)⁻¹ ≤ lamc d := min_le_left _ _
  have hm2 : min (lamc d) (lamc d)⁻¹ * lamc d ≤ 1 := by
    calc min (lamc d) (lamc d)⁻¹ * lamc d ≤ (lamc d)⁻¹ * lamc d :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hl.le
      _ = 1 := inv_mul_cancel₀ hl.ne'
  rw [key]
  constructor
  · exact mul_le_mul_of_nonneg_right hm1 hμ0
  · calc min (lamc d) (lamc d)⁻¹ * (lamc d * SCCutsPre.muC G d (Function.update σ z false))
        = (min (lamc d) (lamc d)⁻¹ * lamc d) * SCCutsPre.muC G d (Function.update σ z false) := by
          ring
      _ ≤ 1 * SCCutsPre.muC G d (Function.update σ z false) :=
          mul_le_mul_of_nonneg_right hm2 hμ0
      _ = _ := one_mul _

lemma sparseSet_subset {ι : Type} [Fintype ι] [DecidableEq ι] (Kt δ : ℝ) (A : Finset V)
    (F : CutRows V d ι) : sparseSet G d Kt δ A F ⊆ nonComp G d δ F := by
  classical
  intro i hi
  simp only [sparseSet, nonComp, Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, hi.2.2⟩

lemma zSp_ge {ι : Type} [Fintype ι] (Kt : ℝ) (P : List V) (Vi : ι → ℝ) :
    ∑ v ∈ SCTransport.setA G P, SCCutsPre.V0c G d v + ∑ i, Vi i ≤ zSp G d Kt P + ∑ i, Vi i := by
  unfold zSp
  have := SCLarge.thetaDy_nonneg' G d Kt (SCTransport.setA G P)
  linarith

lemma one_le_zSp_add {ι : Type} [Fintype ι] (hd : 2 ≤ d) (h4c : SCCutsPre.P4ChargeStmt d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (Kt : ℝ) (P : List V) (Vi : ι → ℝ) (hV : ∀ i, 0 ≤ Vi i) :
    1 ≤ zSp G d Kt P + ∑ i, Vi i := by
  unfold zSp
  have h1 := SCLarge.thetaDy_nonneg' G d Kt (SCTransport.setA G P)
  have h2 : 0 ≤ ∑ v ∈ SCTransport.setA G P, SCCutsPre.V0c G d v :=
    Finset.sum_nonneg fun v _ => (V0c_pos G hd h4c hdeg v).le
  have h3 : 0 ≤ ∑ i, Vi i := Finset.sum_nonneg fun i _ => hV i
  linarith

/-- Counting the rows of bounded scale by (P19): `#{i ∈ S : R_i < R₀} ≤ e^{b₀R₀} Σ_S e^{−b₀R_i}`. -/
lemma card_small_le {ι : Type} [Fintype ι] [DecidableEq ι] (S : Finset ι) (Rf : ι → ℕ) (R₀ : ℕ)
    {b₀ : ℝ} (hb₀ : 0 ≤ b₀) :
    ((S.filter (fun i => ¬ R₀ ≤ Rf i)).card : ℝ) ≤
      Real.exp (b₀ * R₀) * ∑ i ∈ S, Real.exp (-(b₀ * (Rf i : ℝ))) := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.mul_sum]
  calc ∑ i ∈ S.filter (fun i => ¬ R₀ ≤ Rf i), (1 : ℝ)
      ≤ ∑ i ∈ S.filter (fun i => ¬ R₀ ≤ Rf i), Real.exp (b₀ * R₀) * Real.exp (-(b₀ * (Rf i : ℝ))) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Finset.mem_filter] at hi
        have hlt : (Rf i : ℝ) ≤ R₀ := by exact_mod_cast (by omega : Rf i ≤ R₀)
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
    _ ≤ ∑ i ∈ S, Real.exp (b₀ * R₀) * Real.exp (-(b₀ * (Rf i : ℝ))) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun i _ _ => by positivity

end scales

/-! ## [Q44] from [Q-GRAPH], [Q-TILT], [P19] and (P4) -/

/-- **[Q44] assembled** (cuts.md:250–268): the rows of scale `R ≥ R₀` (full balls of radius
`⌊R/10⌋ ≥ 3` by (P4)) are fed to [Q-TILT] with the bounds of [Q-GRAPH], giving
`log E exp(t₀Σ Q_i²) ≤ CΣ_i e^{−c₁R_i}`, and (P19) with `b₀ = c₁` bounds the sum by `CB`; the rows of
bounded scale cost `|Q_i|² ≤ 4` each, and there are at most `e^{c₁R₀}CB` of them by (P19). -/
theorem q44_of_nodes {d : ℕ} (hd : 2 ≤ d) (hQG : QGraphStmt d) (hQT : QTiltStmt)
    (h19 : P19Stmt d) (h4 : SCCutsPre.P4Stmt d) (h4c : SCCutsPre.P4ChargeStmt d) : Q44Stmt d := by
  obtain ⟨c₁, hc₁, HQG⟩ := hQG
  obtain ⟨δ₀, hδ₀, H19⟩ := h19 c₁ hc₁
  refine ⟨δ₀, hδ₀, fun δ hδ hδle K C m Kt hKt => ?_⟩
  obtain ⟨C19, hC19, H19'⟩ := H19 δ hδ hδle m
  obtain ⟨C₁, C₂, C₃, hC₁, hC₂, hC₃, HG⟩ := HQG K C m Kt hKt
  have hl := lamc_pos hd
  have hcr : 0 < min (lamc d) (lamc d)⁻¹ := lt_min hl (inv_pos.2 hl)
  obtain ⟨t₀, CT, ht₀, hCT, HT⟩ := hQT _ C₁ C₂ C₃ c₁ hcr hC₁ hC₂ hC₃ hc₁
  obtain ⟨C4, h₀, hC4, H4⟩ := h4
  set R₀ : ℕ := 32 + h₀ with hR₀
  refine ⟨t₀, CT * C19 + 4 * t₀ * (Real.exp (c₁ * R₀) * C19), ht₀, by positivity, ?_⟩
  intro V _ _ G _ hdeg P ι _ _ F hF
  set A := SCTransport.setA G P with hA
  set J := sparseSet G d Kt δ A F with hJ
  set JL := J.filter (fun i => R₀ ≤ F.R i) with hJL
  set JS := J.filter (fun i => ¬ R₀ ≤ F.R i) with hJS
  set B := zSp G d Kt P + ∑ i, F.Vi i with hB
  have hμ := muC_nonneg G hd
  have hμ1 := muC_sum_one G hd
  have hVpos : ∀ i, 0 < F.Vi i := fun i =>
    lt_of_lt_of_le (V0c_pos G hd h4c hdeg (F.x i)) (hF.v0_le i)
  have h19i := H19' V G hdeg A ι F hF.root_mem hF.mult_le hVpos
  have hBge := zSp_ge G (d := d) Kt P F.Vi
  have hexp0 : ∀ i, 0 ≤ Real.exp (-(c₁ * (F.R i : ℝ))) := fun i => (Real.exp_pos _).le
  have hsumJ : ∑ i ∈ J, Real.exp (-(c₁ * (F.R i : ℝ))) ≤ C19 * B := by
    calc ∑ i ∈ J, Real.exp (-(c₁ * (F.R i : ℝ))) ≤ ∑ i ∈ nonComp G d δ F, Real.exp (-(c₁ * (F.R i : ℝ))) :=
          Finset.sum_le_sum_of_subset_of_nonneg (sparseSet_subset G Kt δ A F) fun i _ _ => hexp0 i
      _ ≤ C19 * (∑ v ∈ A, SCCutsPre.V0c G d v + ∑ i, F.Vi i) := h19i
      _ ≤ C19 * B := mul_le_mul_of_nonneg_left hBge hC19
  -- the large rows satisfy the hypotheses of [Q-GRAPH]
  have hJL' : ∀ i ∈ JL, SCCutsPre.Retained G d Kt A (F.R i) (F.x i) ∧ 2 ≤ ballRad (F.R i) ∧
      SCCutsPre.FullBall G d (F.x i) (ballRad (F.R i)) := by
    intro i hi
    rw [hJL, Finset.mem_filter] at hi
    obtain ⟨hiJ, hR⟩ := hi
    have hret : SCCutsPre.Retained G d Kt A (F.R i) (F.x i) := by
      rw [hJ] at hiJ
      simp only [sparseSet, Finset.mem_filter] at hiJ
      exact hiJ.2.1
    have hball := fullBall_of_P4 G hd (H4 V G hdeg).2.2 (hF.v0_le i) (hVpos i) (hF.le_one i) hR
    have hRdef : F.R i = SCCutsPre.dyScale (SCTransport.rIdx d (F.Vi i)) := rfl
    refine ⟨hret, ?_, SCLarge.fullBall_mono G (d := d) hball (by rw [hRdef]; omega)⟩
    unfold ballRad; omega
  obtain ⟨c, hrep, homit, hi, hii, hiii⟩ := HG V G hdeg A ι F hF JL hJL'
  have hT := HT V (SCCutsPre.muC G d) hμ hμ1 (flipRatio_muC G hd) ι JL
    (fun i => Nat.log 2 (F.n i)) (Qi G d F) c hrep homit hi hii hiii
  have hTsum : ∑ i ∈ JL, Real.exp (-(c₁ * 2 ^ Nat.log 2 (F.n i))) ≤ C19 * B := by
    refine le_trans ?_ hsumJ
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => hexp0 i)
    unfold CutRows.R SCCutsPre.dyScale; push_cast; rfl
  have hcardS : (JS.card : ℝ) ≤ Real.exp (c₁ * R₀) * (C19 * B) := by
    refine (card_small_le J F.R R₀ hc₁.le).trans ?_
    exact mul_le_mul_of_nonneg_left hsumJ (Real.exp_pos _).le
  -- split the exponent
  have hpt : ∀ σ, 0 < SCCutsPre.muC G d σ → t₀ * ∑ i ∈ J, Qi G d F i σ ^ 2 ≤
      t₀ * ∑ i ∈ JL, Qi G d F i σ ^ 2 + 4 * t₀ * (JS.card : ℝ) := by
    intro σ _
    rw [← Finset.sum_filter_add_sum_filter_not J (fun i => R₀ ≤ F.R i), mul_add]
    have hS : ∑ i ∈ JS, Qi G d F i σ ^ 2 ≤ 4 * (JS.card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have := abs_Qi_le_two G hd F i (hF.adj i) σ
      have h2 : Qi G d F i σ ^ 2 = |Qi G d F i σ| ^ 2 := (sq_abs _).symm
      nlinarith [abs_nonneg (Qi G d F i σ)]
    have : t₀ * ∑ i ∈ JS, Qi G d F i σ ^ 2 ≤ 4 * t₀ * (JS.card : ℝ) := by nlinarith
    linarith
  have hL := logE_le_add hμ hμ1 hpt
  unfold SCPositive.logMGF at hT ⊢
  calc Real.log (∑ σ, SCCutsPre.muC G d σ * Real.exp (t₀ * ∑ i ∈ J, Qi G d F i σ ^ 2))
      ≤ Real.log (∑ σ, SCCutsPre.muC G d σ * Real.exp (t₀ * ∑ i ∈ JL, Qi G d F i σ ^ 2)) +
          4 * t₀ * (JS.card : ℝ) := hL
    _ ≤ CT * (C19 * B) + 4 * t₀ * (Real.exp (c₁ * R₀) * (C19 * B)) := by
        have h1 : CT * ∑ i ∈ JL, Real.exp (-(c₁ * 2 ^ Nat.log 2 (F.n i))) ≤ CT * (C19 * B) :=
          mul_le_mul_of_nonneg_left hTsum hCT
        have h2 : 4 * t₀ * (JS.card : ℝ) ≤ 4 * t₀ * (Real.exp (c₁ * R₀) * (C19 * B)) :=
          mul_le_mul_of_nonneg_left hcardS (by positivity)
        linarith
    _ = (CT * C19 + 4 * t₀ * (Real.exp (c₁ * R₀) * C19)) * B := by ring

/-! ## [P20] from REG-NET -/

section p20

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}

/-- **Returning from `p` to `s_{ax}`** (cuts.md:248): SC-LARGE's projection with `p`-centering is
`M_i^0 + (p − s_{ax}) E_μ[1−σ_a | sphere]` (`φ_1(p) = p` at the critical head). -/
lemma Mproj_eq (hd : 2 ≤ d) (a x : V) (s : ℕ) (σ : V → Bool) :
    SCLarge.Mproj G d (fun _ => lamc d) a x s σ =
      M0 G d a x s σ + ((d : ℝ)⁻¹ - SCCutsPre.sRow (SCCutsPre.muC G d) a x) *
        SCCutsPre.condE (SCCutsPre.muC G d) (SCLarge.sphere G x s)
          (fun τ => 1 - SCCutsPre.occB a τ) σ := by
  have hl := (lamc_pos hd).ne'
  have hY : SCLarge.Yobs d (fun _ => lamc d) a x = fun τ =>
      SCCutsPre.Yrow (SCCutsPre.muC G d) a x τ +
        ((d : ℝ)⁻¹ - SCCutsPre.sRow (SCCutsPre.muC G d) a x) * (1 - SCCutsPre.occB a τ) := by
    funext τ
    unfold SCLarge.Yobs SCLarge.phiA SCCutsPre.Yrow SCCutsPre.occB SCPositive.spinR
    rw [div_self hl, one_mul, sub_add_cancel, div_one]
    ring
  have e1 : SCLarge.Mproj G d (fun _ => lamc d) a x s σ =
      SCCutsPre.condE (SCCutsPre.muC G d) (SCLarge.sphere G x s)
        (SCLarge.Yobs d (fun _ => lamc d) a x) σ := rfl
  rw [e1, hY]
  exact condE_add_smul _ _ _ _ _ _

lemma abs_Mproj_sub_le (hd : 2 ≤ d) (a x : V) (s : ℕ) (σ : V → Bool) :
    |SCLarge.Mproj G d (fun _ => lamc d) a x s σ - M0 G d a x s σ| ≤
      |SCCutsPre.sRow (SCCutsPre.muC G d) a x - (d : ℝ)⁻¹| := by
  rw [Mproj_eq G hd, add_sub_cancel_left, abs_mul, abs_sub_comm]
  have h1 : |SCCutsPre.condE (SCCutsPre.muC G d) (SCLarge.sphere G x s)
      (fun τ => 1 - SCCutsPre.occB a τ) σ| ≤ 1 := by
    refine abs_condE_le (muC_nonneg G hd) _ (fun τ => ?_) σ
    unfold SCCutsPre.occB; split_ifs <;> norm_num
  calc |SCCutsPre.sRow (SCCutsPre.muC G d) a x - (d : ℝ)⁻¹| *
        |SCCutsPre.condE (SCCutsPre.muC G d) (SCLarge.sphere G x s)
          (fun τ => 1 - SCCutsPre.occB a τ) σ|
      ≤ |SCCutsPre.sRow (SCCutsPre.muC G d) a x - (d : ℝ)⁻¹| * 1 :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = _ := mul_one _

/-- `v·M_p ≤ v·M + ½v² + ½r²` when `|M_p − M| ≤ |r|`. -/
lemma mul_le_of_abs_sub_le {v M Mp r : ℝ} (h : |Mp - M| ≤ |r|) :
    v * Mp ≤ v * M + ((1 / 2) * v ^ 2 + (1 / 2) * r ^ 2) := by
  have h1 : v * (Mp - M) ≤ |v| * |r| := by
    calc v * (Mp - M) ≤ |v * (Mp - M)| := le_abs_self _
      _ = |v| * |Mp - M| := abs_mul _ _
      _ ≤ |v| * |r| := mul_le_mul_of_nonneg_left h (abs_nonneg _)
  have h2 : |v| * |r| ≤ (1 / 2) * v ^ 2 + (1 / 2) * r ^ 2 := by
    nlinarith [sq_nonneg (|v| - |r|), sq_abs v, sq_abs r]
  nlinarith

/-- `M² ≤ 2C²F² + 2r²` when `|M_p − M| ≤ |r|` and `M_p² ≤ C²F²`. -/
lemma sq_le_of_abs_sub_le {M Mp Fv C r : ℝ} (h1 : |Mp - M| ≤ |r|) (h2 : Mp ^ 2 ≤ C ^ 2 * Fv ^ 2) :
    M ^ 2 ≤ 2 * C ^ 2 * Fv ^ 2 + 2 * r ^ 2 := by
  have h3 : (Mp - M) ^ 2 ≤ r ^ 2 := by
    rw [← sq_abs (Mp - M), ← sq_abs r]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  nlinarith [sq_nonneg (Mp + (Mp - M)), sq_nonneg (M - 2 * Mp)]

/-- `#S ≤ e^{b₀M}Σ_{i∈S}e^{−b₀R_i}` when every `R_i ≤ M`. -/
lemma card_le_exp_sum {ι : Type} [DecidableEq ι] (S : Finset ι) (Rf : ι → ℕ) {M b₀ : ℝ}
    (hb₀ : 0 ≤ b₀) (hR : ∀ i ∈ S, (Rf i : ℝ) ≤ M) :
    (S.card : ℝ) ≤ Real.exp (b₀ * M) * ∑ i ∈ S, Real.exp (-(b₀ * (Rf i : ℝ))) := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← Real.exp_add]
  exact Real.one_le_exp (by nlinarith [hR i hi])

set_option maxHeartbeats 1000000 in
/-- **[P20] assembled from SC-LARGE REG-NET** (cuts.md:244–248): "apply large §§5.1–5.4 to these
regular forward predictions, with scales `s≍R`, unit weights, and (P18) instead of (L7). … By (P19),
`N_R≤Ce^{b_0R}B` so the hypothesis on the number of rows is available with arbitrarily small exponent
in `s`. The ambient full ball through `2s−O(1)` suffices … All directed descendants at distance at
most `s/4` have exponentially small bias in `s` by (P6)–(P7) … Use (P18) with `p` in the scalar tests,
whose extra mean cost is bounded by (P19) and (P7). The forward prediction with neutral centering and
the full-ball projection of `p(1−σ_a)−σ_x` satisfy (L2). This gives (P20) on returning to `s_{ax}`,
with the same bias cost." Rows of scale `R ≥ R₀ = 32 + h₀` get weight one in REG-NET (depth
`s = ⌊R/10⌋`, balls `2s` from (P4), bias from [BALL-BIAS] with `c_b = 1/4`, count from (P19) with
`b₀ ≤ δ_reg/10`, scalar test from (P18) plus the bias sum `Σ(s_{ax}−p)² ≤ CB` from (P19) with
`b₀ ≤ κ/5`); the rows of bounded scale cost `|M_i^0|² ≤ 1` each. -/
theorem p20_of_nodes (hd : 2 ≤ d) (hRN : SCLarge.RegNetStmt d) (hL2 : SCLarge.LgL2Stmt d)
    (h18 : P18Stmt d) (h19 : P19Stmt d) (hBB : BallBiasStmt d) (h4 : SCCutsPre.P4Stmt d)
    (h4c : SCCutsPre.P4ChargeStmt d) : P20Stmt d := by
  obtain ⟨κ, Cb, hκ, hCb, HB⟩ := hBB
  have hl := lamc_pos hd
  obtain ⟨δr, hδr, HR⟩ := hRN (lamc d) κ (1 / 4) hl hκ (by norm_num) le_rfl
  obtain ⟨c₂, C₂, hc₂, hC₂, HL2⟩ := hL2 (lamc d) hl
  set b₀ : ℝ := min (δr / 10) (κ / 5) with hb₀
  have hb₀0 : 0 < b₀ := lt_min (by positivity) (by positivity)
  have hb₀1 : b₀ ≤ δr / 10 := min_le_left _ _
  have hb₀2 : b₀ ≤ κ / 5 := min_le_right _ _
  obtain ⟨δ₀, hδ₀, H19⟩ := h19 b₀ hb₀0
  refine ⟨δ₀, hδ₀, fun δ hδ hδle K C m Kt hKt => ?_⟩
  obtain ⟨C19, hC19, H19'⟩ := H19 δ hδ hδle m
  obtain ⟨C18, hC18, H18⟩ := h18 Kt m hKt
  obtain ⟨C4, h₀, hC4, H4⟩ := h4
  set R₀ : ℕ := 32 + h₀ with hR₀
  set CbS : ℝ := Cb ^ 2 * Real.exp (2 * κ) * C19 with hCbS
  have hCbS0 : 0 ≤ CbS := by positivity
  set Cs : ℝ := C18 + 1 + CbS with hCs
  set Ccnt : ℝ := Real.exp (10 * b₀) * C19 with hCcnt
  obtain ⟨cN, CN, hcN, hCN, HN⟩ := HR Cb Ccnt Cs m hCb (by positivity) (by positivity)
  set cf : ℝ := cN / (2 * (C₂ ^ 2 + 1)) with hcf
  have hcf0 : 0 < cf := by positivity
  refine ⟨cf, CN + 2 * cf * CbS + cf * (Real.exp (b₀ * R₀) * C19), hcf0, by positivity, ?_⟩
  intro V _ _ G _ hdeg P ι _ _ F hF
  set A := SCTransport.setA G P with hA
  set J := sparseSet G d Kt δ A F with hJ
  set JL := J.filter (fun i => R₀ ≤ F.R i) with hJL
  set JS := J.filter (fun i => ¬ R₀ ≤ F.R i) with hJS
  set B := zSp G d Kt P + ∑ i, F.Vi i with hB
  set μ := SCCutsPre.muC G d with hμdef
  have hμ := muC_nonneg G hd
  have hμ1 := muC_sum_one G hd
  have hVpos : ∀ i, 0 < F.Vi i := fun i =>
    lt_of_lt_of_le (V0c_pos G hd h4c hdeg (F.x i)) (hF.v0_le i)
  have h19i := H19' V G hdeg A ι F hF.root_mem hF.mult_le hVpos
  have hBge := zSp_ge G (d := d) Kt P F.Vi
  have hZ : 1 ≤ B := one_le_zSp_add G hd h4c hdeg Kt P F.Vi fun i => (hVpos i).le
  have hΘ := SCLarge.thetaDy_nonneg' G d Kt A
  have hΘB : SCTransport.thetaDy G d Kt A ≤ B := by
    rw [hB]; unfold zSp
    have h2 : 0 ≤ ∑ v ∈ A, SCCutsPre.V0c G d v :=
      Finset.sum_nonneg fun v _ => (V0c_pos G hd h4c hdeg v).le
    have h3 : 0 ≤ ∑ i, F.Vi i := Finset.sum_nonneg fun i _ => (hVpos i).le
    linarith
  have hexp0 : ∀ i, 0 ≤ Real.exp (-(b₀ * (F.R i : ℝ))) := fun i => (Real.exp_pos _).le
  have hsumJ : ∑ i ∈ J, Real.exp (-(b₀ * (F.R i : ℝ))) ≤ C19 * B := by
    calc ∑ i ∈ J, Real.exp (-(b₀ * (F.R i : ℝ))) ≤
          ∑ i ∈ nonComp G d δ F, Real.exp (-(b₀ * (F.R i : ℝ))) :=
          Finset.sum_le_sum_of_subset_of_nonneg (sparseSet_subset G Kt δ A F) fun i _ _ => hexp0 i
      _ ≤ C19 * (∑ v ∈ A, SCCutsPre.V0c G d v + ∑ i, F.Vi i) := h19i
      _ ≤ C19 * B := mul_le_mul_of_nonneg_left hBge hC19
  have hsumJL : ∑ i ∈ JL, Real.exp (-(b₀ * (F.R i : ℝ))) ≤ C19 * B :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun i _ _ => hexp0 i) hsumJ
  have hcardS : (JS.card : ℝ) ≤ Real.exp (b₀ * R₀) * (C19 * B) := by
    refine (card_small_le J F.R R₀ hb₀0.le).trans ?_
    exact mul_le_mul_of_nonneg_left hsumJ (Real.exp_pos _).le
  -- facts at the large rows
  have hlarge : ∀ i ∈ JL, 3 ≤ ballRad (F.R i) ∧ 10 * ballRad (F.R i) ≤ F.n i ∧
      SCCutsPre.Retained G d Kt A (F.R i) (F.x i) ∧
      SCCutsPre.FullBall G d (F.x i) (2 * ballRad (F.R i)) ∧
      SCCutsPre.V0c G d (F.x i) ≤ (d : ℝ) * ((d : ℝ)⁻¹) ^ (10 * ballRad (F.R i)) := by
    intro i hi
    rw [hJL, Finset.mem_filter] at hi
    obtain ⟨hiJ, hR⟩ := hi
    have hret : SCCutsPre.Retained G d Kt A (F.R i) (F.x i) := by
      rw [hJ] at hiJ
      simp only [sparseSet, Finset.mem_filter] at hiJ
      exact hiJ.2.1
    have hRdef : F.R i = SCCutsPre.dyScale (F.n i) := rfl
    have hn0 : F.n i ≠ 0 := by
      intro h; rw [hRdef, h] at hR; simp [SCCutsPre.dyScale] at hR; omega
    have hRn : F.R i ≤ F.n i := dyScale_le hn0
    have h10 : 10 * ballRad (F.R i) ≤ F.n i := by unfold ballRad; omega
    refine ⟨by unfold ballRad; omega, h10, hret,
      fullBall_of_P4 G hd (H4 V G hdeg).2.2 (hF.v0_le i) (hVpos i) (hF.le_one i) hR, ?_⟩
    have hd1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ d))
    have hd0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := by positivity
    calc SCCutsPre.V0c G d (F.x i) ≤ F.Vi i := hF.v0_le i
      _ ≤ (d : ℝ) * ((d : ℝ)⁻¹) ^ (F.n i) := le_mul_pow_rIdx hd (hVpos i) (hF.le_one i)
      _ ≤ (d : ℝ) * ((d : ℝ)⁻¹) ^ (10 * ballRad (F.R i)) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hd0 hd1 h10) (by positivity)
  have hbias : ∀ i ∈ JL,
      SCLarge.BiasOK G d (fun _ => lamc d) (F.a i) (F.x i) ⌊(1 / 4 : ℝ) * (ballRad (F.R i) : ℝ)⌋₊
          (Cb * Real.exp (-(κ * (ballRad (F.R i) : ℝ)))) ∧
        |SCCutsPre.sRow μ (F.a i) (F.x i) - (d : ℝ)⁻¹| ≤
          Cb * Real.exp (-(κ * (ballRad (F.R i) : ℝ))) := fun i hi =>
    HB V G hdeg (F.a i) (F.x i) (ballRad (F.R i)) (hF.adj i) (by linarith [(hlarge i hi).1])
      (hlarge i hi).2.2.2.2
  -- the bias sum
  have hbsum : ∑ i ∈ JL, (SCCutsPre.sRow μ (F.a i) (F.x i) - (d : ℝ)⁻¹) ^ 2 ≤ CbS * B := by
    have hterm : ∀ i ∈ JL, (SCCutsPre.sRow μ (F.a i) (F.x i) - (d : ℝ)⁻¹) ^ 2 ≤
        Cb ^ 2 * Real.exp (2 * κ) * Real.exp (-(b₀ * (F.R i : ℝ))) := by
      intro i hi
      have h1 := (hbias i hi).2
      have h2 : (SCCutsPre.sRow μ (F.a i) (F.x i) - (d : ℝ)⁻¹) ^ 2 ≤
          (Cb * Real.exp (-(κ * (ballRad (F.R i) : ℝ)))) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      refine h2.trans ?_
      rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      have hRle : (F.R i : ℝ) ≤ 10 * ((ballRad (F.R i) : ℝ) + 1) := by
        have : F.R i ≤ 10 * (ballRad (F.R i) + 1) := by unfold ballRad; omega
        exact_mod_cast this
      push_cast
      nlinarith [hRle, hb₀2, hb₀0.le]
    calc ∑ i ∈ JL, (SCCutsPre.sRow μ (F.a i) (F.x i) - (d : ℝ)⁻¹) ^ 2
        ≤ ∑ i ∈ JL, Cb ^ 2 * Real.exp (2 * κ) * Real.exp (-(b₀ * (F.R i : ℝ))) :=
          Finset.sum_le_sum hterm
      _ = Cb ^ 2 * Real.exp (2 * κ) * ∑ i ∈ JL, Real.exp (-(b₀ * (F.R i : ℝ))) := by
          rw [Finset.mul_sum]
      _ ≤ Cb ^ 2 * Real.exp (2 * κ) * (C19 * B) :=
          mul_le_mul_of_nonneg_left hsumJL (by positivity)
      _ = CbS * B := by rw [hCbS]; ring
  -- the REG-NET rows
  set Rr : SCLarge.RegRows ι V :=
    { tl := F.a, hd := F.x, dep := fun i => ballRad (F.R i),
      wt := fun i => if i ∈ JL then 1 else 0 } with hRr
  have hwt : ∀ i, Rr.wt i = if i ∈ JL then 1 else 0 := fun i => rfl
  have hw : ∀ i, 0 ≤ Rr.wt i := fun i => by rw [hwt]; split_ifs <;> norm_num
  have hwpos : ∀ i, 0 < Rr.wt i → i ∈ JL := fun i h => by
    rw [hwt] at h; split_ifs at h with hi
    · exact hi
    · norm_num at h
  have hloc : SCLarge.RegLocal G d (lamc d) κ (1 / 4) Cb (fun _ => lamc d) Rr := by
    intro i hi
    have hiL := hwpos i hi
    refine ⟨by rw [hwt, if_pos hiL], by show 2 ≤ ballRad (F.R i); linarith [(hlarge i hiL).1],
      hF.adj i, (hlarge i hiL).2.2.2.1, ⟨Or.inl rfl, fun _ _ _ _ _ => rfl⟩, (hbias i hiL).1⟩
  have hcnt : SCLarge.RegCount δr Ccnt B Rr := by
    intro t
    set S := univ.filter (fun i => Rr.dep i = t ∧ 0 < Rr.wt i) with hS
    have hSsub : S ⊆ J := fun i hi => by
      rw [hS, Finset.mem_filter] at hi
      exact (Finset.mem_filter.1 (hwpos i hi.2.2)).1
    have hRt : ∀ i ∈ S, (F.R i : ℝ) ≤ 10 * (t : ℝ) + 10 := fun i hi => by
      rw [hS, Finset.mem_filter] at hi
      have h1 : ballRad (F.R i) = t := hi.2.1
      have : F.R i ≤ 10 * t + 10 := by unfold ballRad at h1; omega
      exact_mod_cast this
    have hc1 := card_le_exp_sum S F.R hb₀0.le hRt
    have hc2 : ∑ i ∈ S, Real.exp (-(b₀ * (F.R i : ℝ))) ≤ C19 * B :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg hSsub fun i _ _ => hexp0 i) hsumJ
    have hc3 : Real.exp (b₀ * (10 * (t : ℝ) + 10)) ≤ Real.exp (10 * b₀) * Real.exp (δr * t) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      nlinarith
    calc (S.card : ℝ) ≤ Real.exp (b₀ * (10 * (t : ℝ) + 10)) *
          ∑ i ∈ S, Real.exp (-(b₀ * (F.R i : ℝ))) := hc1
      _ ≤ (Real.exp (10 * b₀) * Real.exp (δr * t)) * (C19 * B) :=
          mul_le_mul hc3 hc2 (Finset.sum_nonneg fun i _ => hexp0 i) (by positivity)
      _ = Ccnt * Real.exp (δr * t) * B := by rw [hCcnt]; ring
  have hmult : SCLarge.RegMult m Rr := by
    intro t a z
    refine (Finset.card_le_card fun i hi => ?_).trans (hF.mult_le z)
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, hi.2.2.2.1⟩
  -- the scalar test: (P18) plus the bias cost
  have hball_rows : BallRowsOK G d Kt A m ⟨F.a, F.x, fun i => ballRad (F.R i)⟩ JL := by
    refine ⟨fun i hi => ?_, fun z => ?_⟩
    · obtain ⟨h3, h10, hret, hball, -⟩ := hlarge i hi
      refine ⟨hF.adj i, hF.root_mem i, by show 2 ≤ ballRad (F.R i); omega,
        SCLarge.fullBall_mono G (d := d) hball (by show ballRad (F.R i) ≤ 2 * ballRad (F.R i); omega), ?_⟩
      -- retention at the dyadic scale of the radius
      have hs0 : ballRad (F.R i) ≠ 0 := by omega
      have hRs : SCCutsPre.dyScale (ballRad (F.R i)) ≤ F.R i :=
        (dyScale_le hs0).trans (by unfold ballRad; omega)
      have hR1 : (1 : ℝ) ≤ SCCutsPre.dyScale (ballRad (F.R i)) := by
        exact_mod_cast one_le_dyScale _
      have hRR : ((SCCutsPre.dyScale (ballRad (F.R i)) : ℕ) : ℝ) ≤ (F.R i : ℝ) := by
        exact_mod_cast hRs
      have hpos : (0 : ℝ) < 1 / (F.R i : ℝ) := by
        have : (0 : ℝ) < F.R i := by linarith
        positivity
      have hle : 1 / (F.R i : ℝ) ≤ 1 / ((SCCutsPre.dyScale (ballRad (F.R i)) : ℕ) : ℝ) :=
        one_div_le_one_div_of_le (by linarith) hRR
      intro hmem
      exact hret (SCTransport.q2r_Hset_anti hd G hdeg hpos hle A hmem)
    · exact (Finset.card_le_card fun i hi => by
        rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, hi.2⟩).trans (hF.mult_le z)
  have hsc : SCLarge.RegScalar G d (fun _ => lamc d) Cs B Rr := by
    intro v
    have hsqrt : ∀ i, Real.sqrt (Rr.wt i) = if i ∈ JL then 1 else 0 := fun i => by
      rw [hwt]; split_ifs <;> simp
    have hrw : ∀ σ, ∑ i, v i * Real.sqrt (Rr.wt i) * Rr.M G d (fun _ => lamc d) σ i =
        ∑ i ∈ JL, v i * SCLarge.Mproj G d (fun _ => lamc d) (F.a i) (F.x i) (ballRad (F.R i)) σ := by
      intro σ
      rw [← Finset.sum_filter_add_sum_filter_not univ (fun i => i ∈ JL)]
      have h2 : ∑ i ∈ univ.filter (fun i => i ∉ JL),
          v i * Real.sqrt (Rr.wt i) * Rr.M G d (fun _ => lamc d) σ i = 0 :=
        Finset.sum_eq_zero fun i hi => by
          rw [Finset.mem_filter] at hi; rw [hsqrt, if_neg hi.2]; ring
      rw [h2, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact Finset.sum_congr rfl fun i hi => by rw [hsqrt, if_pos hi, mul_one]; rfl
    have hpt : ∀ σ, 0 < μ σ → ∑ i, v i * Real.sqrt (Rr.wt i) * Rr.M G d (fun _ => lamc d) σ i ≤
        (∑ i ∈ JL, v i * M0 G d (F.a i) (F.x i) (ballRad (F.R i)) σ) +
          ((1 / 2) * ∑ i ∈ JL, v i ^ 2 +
            (1 / 2) * ∑ i ∈ JL, (SCCutsPre.sRow μ (F.a i) (F.x i) - (d : ℝ)⁻¹) ^ 2) := by
      intro σ _
      rw [hrw σ, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ =>
        mul_le_of_abs_sub_le (abs_Mproj_sub_le G hd (F.a i) (F.x i) (ballRad (F.R i)) σ)
    have hL := logE_le_add hμ hμ1 hpt
    have h18' := H18 V G hdeg A ι ⟨F.a, F.x, fun i => ballRad (F.R i)⟩ JL hball_rows v
    have hvJL : ∑ i ∈ JL, v i ^ 2 ≤ ∑ i, v i ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => sq_nonneg _
    have hv0 : 0 ≤ ∑ i ∈ JL, v i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    unfold SCPositive.logMGF at h18' ⊢
    have hμeq : SCProb.hcMu G (fun _ => lamc d) = μ := rfl
    rw [hμeq]
    calc Real.log (∑ σ, μ σ * Real.exp
          (∑ i, v i * Real.sqrt (Rr.wt i) * Rr.M G d (fun _ => lamc d) σ i))
        ≤ Real.log (∑ σ, μ σ * Real.exp
            (∑ i ∈ JL, v i * M0 G d (F.a i) (F.x i) (ballRad (F.R i)) σ)) +
          ((1 / 2) * ∑ i ∈ JL, v i ^ 2 +
            (1 / 2) * ∑ i ∈ JL, (SCCutsPre.sRow μ (F.a i) (F.x i) - (d : ℝ)⁻¹) ^ 2) := hL
      _ ≤ C18 * (SCTransport.thetaDy G d Kt A + ∑ i ∈ JL, v i ^ 2) +
          ((1 / 2) * ∑ i ∈ JL, v i ^ 2 + (1 / 2) * (CbS * B)) := by
          have := hbsum; nlinarith
      _ ≤ Cs * (B + ∑ i, v i ^ 2) := by
          rw [hCs]
          have hB0 : 0 ≤ B := by linarith
          nlinarith [mul_le_mul_of_nonneg_left hΘB hC18, mul_le_mul_of_nonneg_left hvJL hC18,
            mul_nonneg hCbS0 hB0]
  -- REG-NET
  have hlaw : SCCutsPre.LamOK d (lamc d) (fun _ : V => lamc d) := fun _ => Or.inr ⟨le_rfl, le_rfl⟩
  have hN := HN V G hdeg (fun _ => lamc d) hlaw B hZ ι Rr hw hloc hcnt hmult hsc
  -- (L2): `M = m F`, `m ≤ C₂`, on the support
  have hMF : ∀ i ∈ JL, ∀ σ, 0 < μ σ →
      SCLarge.Mproj G d (fun _ => lamc d) (F.a i) (F.x i) (ballRad (F.R i)) σ ^ 2 ≤
        C₂ ^ 2 * SCLarge.fwdF G d σ (ballRad (F.R i)) (F.a i) (F.x i) ^ 2 := by
    intro i hi σ hσ
    obtain ⟨h3, -, -, hball, -⟩ := hlarge i hi
    obtain ⟨-, hM⟩ := HL2 V G hdeg (fun _ => lamc d) hlaw (F.a i) (F.x i) (ballRad (F.R i))
      (hF.adj i) (by omega) (Or.inl rfl)
    obtain ⟨mm, hm1, hm2, hm3⟩ := hM (SCLarge.fullBall_mono G (d := d) hball (by omega))
      ⟨Or.inl rfl, fun _ _ _ _ _ => rfl⟩ σ hσ
    rw [hm3, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hm2 2) (sq_nonneg _)
  -- the final pointwise bound
  have hfin : ∀ σ, 0 < μ σ →
      cf * ∑ i ∈ J, M0 G d (F.a i) (F.x i) (ballRad (F.R i)) σ ^ 2 ≤
        cN * ∑ i, Rr.wt i * Rr.F G d σ i ^ 2 + (2 * cf * CbS * B + cf * (JS.card : ℝ)) := by
    intro σ hσ
    rw [← Finset.sum_filter_add_sum_filter_not J (fun i => R₀ ≤ F.R i), mul_add]
    have hS : ∑ i ∈ JS, M0 G d (F.a i) (F.x i) (ballRad (F.R i)) σ ^ 2 ≤ (JS.card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      refine Finset.sum_le_sum fun i _ => ?_
      have := abs_M0_le_one G hd (hF.adj i) (ballRad (F.R i)) σ
      rw [← sq_abs]; nlinarith [abs_nonneg (M0 G d (F.a i) (F.x i) (ballRad (F.R i)) σ)]
    have hLrow : ∀ i ∈ JL, M0 G d (F.a i) (F.x i) (ballRad (F.R i)) σ ^ 2 ≤
        2 * C₂ ^ 2 * SCLarge.fwdF G d σ (ballRad (F.R i)) (F.a i) (F.x i) ^ 2 +
          2 * (SCCutsPre.sRow μ (F.a i) (F.x i) - (d : ℝ)⁻¹) ^ 2 := by
      intro i hi
      exact sq_le_of_abs_sub_le (abs_Mproj_sub_le G hd (F.a i) (F.x i) (ballRad (F.R i)) σ)
        (hMF i hi σ hσ)
    have hL : ∑ i ∈ JL, M0 G d (F.a i) (F.x i) (ballRad (F.R i)) σ ^ 2 ≤
        2 * C₂ ^ 2 * ∑ i ∈ JL, SCLarge.fwdF G d σ (ballRad (F.R i)) (F.a i) (F.x i) ^ 2 +
          2 * (CbS * B) := by
      calc ∑ i ∈ JL, M0 G d (F.a i) (F.x i) (ballRad (F.R i)) σ ^ 2
          ≤ ∑ i ∈ JL, (2 * C₂ ^ 2 * SCLarge.fwdF G d σ (ballRad (F.R i)) (F.a i) (F.x i) ^ 2 +
              2 * (SCCutsPre.sRow μ (F.a i) (F.x i) - (d : ℝ)⁻¹) ^ 2) := Finset.sum_le_sum hLrow
        _ = 2 * C₂ ^ 2 * ∑ i ∈ JL, SCLarge.fwdF G d σ (ballRad (F.R i)) (F.a i) (F.x i) ^ 2 +
              2 * ∑ i ∈ JL, (SCCutsPre.sRow μ (F.a i) (F.x i) - (d : ℝ)⁻¹) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        _ ≤ _ := by linarith [hbsum]
    have hFw : ∑ i, Rr.wt i * Rr.F G d σ i ^ 2 =
        ∑ i ∈ JL, SCLarge.fwdF G d σ (ballRad (F.R i)) (F.a i) (F.x i) ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not univ (fun i => i ∈ JL)]
      have h2 : ∑ i ∈ univ.filter (fun i => i ∉ JL), Rr.wt i * Rr.F G d σ i ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi => by
          rw [Finset.mem_filter] at hi; rw [hwt, if_neg hi.2]; ring
      rw [h2, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact Finset.sum_congr rfl fun i hi => by rw [hwt, if_pos hi, one_mul]; rfl
    rw [hFw]
    have hF0 : 0 ≤ ∑ i ∈ JL, SCLarge.fwdF G d σ (ballRad (F.R i)) (F.a i) (F.x i) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have hkey : cf * (2 * C₂ ^ 2) ≤ cN := by
      rw [hcf]
      have hpos : 0 < 2 * (C₂ ^ 2 + 1) := by positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
      nlinarith [sq_nonneg C₂, hcN.le]
    have e1 : cf * ∑ i ∈ JL, M0 G d (F.a i) (F.x i) (ballRad (F.R i)) σ ^ 2 ≤
        cN * ∑ i ∈ JL, SCLarge.fwdF G d σ (ballRad (F.R i)) (F.a i) (F.x i) ^ 2 + 2 * cf * CbS * B := by
      calc cf * ∑ i ∈ JL, M0 G d (F.a i) (F.x i) (ballRad (F.R i)) σ ^ 2
          ≤ cf * (2 * C₂ ^ 2 * ∑ i ∈ JL, SCLarge.fwdF G d σ (ballRad (F.R i)) (F.a i) (F.x i) ^ 2 +
              2 * (CbS * B)) := mul_le_mul_of_nonneg_left hL hcf0.le
        _ = cf * (2 * C₂ ^ 2) * ∑ i ∈ JL, SCLarge.fwdF G d σ (ballRad (F.R i)) (F.a i) (F.x i) ^ 2 +
              2 * cf * CbS * B := by ring
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hkey hF0]
    have e2 : cf * ∑ i ∈ JS, M0 G d (F.a i) (F.x i) (ballRad (F.R i)) σ ^ 2 ≤ cf * (JS.card : ℝ) :=
      mul_le_mul_of_nonneg_left hS hcf0.le
    linarith
  have hL := logE_le_add hμ hμ1 hfin
  unfold SCPositive.logMGF at hN ⊢
  have hμeq : SCProb.hcMu G (fun _ => lamc d) = μ := rfl
  rw [hμeq] at hN
  calc Real.log (∑ σ, μ σ * Real.exp (cf * ∑ i ∈ J, M0 G d (F.a i) (F.x i) (ballRad (F.R i)) σ ^ 2))
      ≤ Real.log (∑ σ, μ σ * Real.exp (cN * ∑ i, Rr.wt i * Rr.F G d σ i ^ 2)) +
          (2 * cf * CbS * B + cf * (JS.card : ℝ)) := hL
    _ ≤ CN * B + (2 * cf * CbS * B + cf * (Real.exp (b₀ * R₀) * (C19 * B))) := by
        have := mul_le_mul_of_nonneg_left hcardS hcf0.le
        linarith
    _ = (CN + 2 * cf * CbS + cf * (Real.exp (b₀ * R₀) * C19)) * B := by ring

end p20

/-! ## The export: [SPARSE-P2] from [P20] and [Q44] -/

/-- **[SPARSE-P2] assembled** (cuts.md:268 "Combine with (P20) by Cauchy–Schwarz"):
`M_i² ≤ 2(M_i^0)² + 2Q_i²` and `log E e^{X+Y} ≤ ½log E e^{2X} + ½log E e^{2Y}`. -/
theorem sparse_p2_of_nodes {d : ℕ} (hd : 2 ≤ d) (h20 : P20Stmt d) (h44 : Q44Stmt d) :
    SparseP2Stmt d := by
  obtain ⟨δ₁, hδ₁, H20⟩ := h20
  obtain ⟨δ₂, hδ₂, H44⟩ := h44
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun K C m Kt hKt => ?_⟩
  obtain ⟨c₁, C₁, hc₁, hC₁, H1⟩ := H20 (min δ₁ δ₂) (lt_min hδ₁ hδ₂) (min_le_left _ _) K C m Kt hKt
  obtain ⟨c₂, C₂, hc₂, hC₂, H2⟩ := H44 (min δ₁ δ₂) (lt_min hδ₁ hδ₂) (min_le_right _ _) K C m Kt hKt
  refine ⟨min c₁ c₂ / 4, (C₁ + C₂) / 2, by positivity, by positivity,
    fun V _ _ G _ hdeg P ι _ _ F hF => ?_⟩
  have hμ := muC_nonneg G hd
  have hμ1 := muC_sum_one G hd
  set J := sparseSet G d Kt (min δ₁ δ₂) (SCTransport.setA G P) F
  set B := zSp G d Kt P + ∑ i, F.Vi i
  set c := min c₁ c₂ / 4 with hc
  have hc0 : 0 < c := by positivity
  set X : (V → Bool) → ℝ := fun σ => ∑ i ∈ J, M0 G d (F.a i) (F.x i) (ballRad (F.R i)) σ ^ 2
  set Y : (V → Bool) → ℝ := fun σ => ∑ i ∈ J, Qi G d F i σ ^ 2
  have hX0 : ∀ σ, 0 ≤ X σ := fun σ => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hY0 : ∀ σ, 0 ≤ Y σ := fun σ => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hpt : ∀ σ, c * ∑ i ∈ J, Mi G d F i σ ^ 2 ≤ 2 * c * X σ + 2 * c * Y σ := fun σ => by
    have : ∑ i ∈ J, Mi G d F i σ ^ 2 ≤ 2 * X σ + 2 * Y σ := by
      simp only [X, Y, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => sq_Mi_le G F i σ
    nlinarith
  have h1 := logE_mono_supp hμ hμ1 (F := fun σ => c * ∑ i ∈ J, Mi G d F i σ ^ 2)
    (F' := fun σ => 2 * c * X σ + 2 * c * Y σ) fun σ _ => hpt σ
  have h2 := SCLarge.logE_add_half hμ hμ1 (fun σ => 2 * c * X σ) (fun σ => 2 * c * Y σ)
  have hX : Real.log (∑ σ, SCCutsPre.muC G d σ * Real.exp (2 * (2 * c * X σ))) ≤ C₁ * B := by
    refine le_trans (logE_mono_supp hμ hμ1 fun σ _ => ?_) (H1 V G hdeg P ι F hF)
    have : 2 * (2 * c) ≤ c₁ := by rw [hc]; linarith [min_le_left c₁ c₂]
    nlinarith [hX0 σ]
  have hY : Real.log (∑ σ, SCCutsPre.muC G d σ * Real.exp (2 * (2 * c * Y σ))) ≤ C₂ * B := by
    refine le_trans (logE_mono_supp hμ hμ1 fun σ _ => ?_) (H2 V G hdeg P ι F hF)
    have : 2 * (2 * c) ≤ c₂ := by rw [hc]; linarith [min_le_right c₁ c₂]
    nlinarith [hY0 σ]
  unfold SCPositive.logMGF
  calc Real.log (∑ σ, SCCutsPre.muC G d σ * Real.exp (c * ∑ i ∈ J, Mi G d F i σ ^ 2))
      ≤ Real.log (∑ σ, SCCutsPre.muC G d σ * Real.exp (2 * c * X σ + 2 * c * Y σ)) := h1
    _ ≤ _ := h2
    _ ≤ (1 / 2) * (C₁ * B) + (1 / 2) * (C₂ * B) := by linarith
    _ = (C₁ + C₂) / 2 * B := by ring

end CritFPTAS.SCCutsSparse
