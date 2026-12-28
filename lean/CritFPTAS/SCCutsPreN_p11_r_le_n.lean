import CritFPTAS.SCCutsPreStmts
import CritFPTAS.SCTransportFinal

/-!
# CUTS-PRE node [P11-RN] `p11_r_le_n`: proof (the frozen type `P11RleNStmt`)

Source (cuts.md:118): "Always `r_{x_i}≤n_i`", in the setting of cuts.md:115 ("In (P2) take
`W(z)=Σ_{i:x_i=z}V_i`"). Frozen statement `P11RleNStmt` (`SCCutsPreStmts.lean`, round-0 sha256
`0221dd06…`). No `may_assume` inputs.

## Proof

`V(x) = min(1, V₀(x) + 𝒮W(x)) ≥ min(1, W(x)) ≥ V_i`: `V₀ ≥ 0` (all its inputs `e`, `1/n`, `cutCharge`
are nonnegative), and `𝒮W(x) ≥ G_0W(x) = W(x)` (the `l = 0` term, `G_0(x,x) = 1`). Then
`⌈log_d(1/·)⌉` is antitone.

Reused: `SCTransport.v0b_greenLen_zero_self`, `SCPos0.greenLen_nonneg`, `SCPos0.posE_nonneg`,
`SCPos0.cycleSum_nonneg`, `Walks.failProb_nonneg`; Mathlib `Real.logb_le_logb_of_le`, `Nat.ceil_mono`,
`tsum_nonneg`, `Finset.single_le_sum`.

Sorry-free; axioms `[propext, Classical.choice, Quot.sound]`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCCutsPre.N

open CritFPTAS.SCCutsPre

lemma sop_nonneg {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) {g : V → ℝ} (hg : ∀ y, 0 ≤ g y) (x : V) : 0 ≤ SCTransport.Sop G d g x := by
  unfold SCTransport.Sop
  exact Finset.sum_nonneg fun l _ => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun y _ => mul_nonneg (SCPos0.greenLen_nonneg G d l x y) (hg y))

lemma self_le_sop {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) {g : V → ℝ} (hg : ∀ y, 0 ≤ g y) (x : V) : g x ≤ SCTransport.Sop G d g x := by
  unfold SCTransport.Sop
  have hcard : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
  have h0 : (0 : ℕ) ∈ range (Fintype.card V) := mem_range.2 hcard
  have hnn : ∀ l ∈ range (Fintype.card V),
      0 ≤ (((1 : ℝ) + l) ^ 4)⁻¹ * ∑ y, Walks.greenLen G d l x y * g y := fun l _ =>
    mul_nonneg (by positivity)
      (Finset.sum_nonneg fun y _ => mul_nonneg (SCPos0.greenLen_nonneg G d l x y) (hg y))
  refine le_trans ?_ (Finset.single_le_sum hnn h0)
  have hx : g x ≤ ∑ y, Walks.greenLen G d 0 x y * g y := by
    have := Finset.single_le_sum (f := fun y => Walks.greenLen G d 0 x y * g y)
      (fun y _ => mul_nonneg (SCPos0.greenLen_nonneg G d 0 x y) (hg y)) (mem_univ x)
    simpa [SCTransport.v0b_greenLen_zero_self G d x] using this
  simpa using hx

lemma cutCharge_nonneg {d : ℕ} (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V) :
    0 ≤ cutCharge G d x := by
  unfold cutCharge
  have h1 : 0 ≤ ∑' j : ℕ, ((1 + (j : ℝ)) ^ 6)⁻¹ * Walks.failProb G d j x :=
    tsum_nonneg fun j => mul_nonneg (by positivity)
      (Walks.failProb_nonneg (G := G) (by omega) hdeg j x)
  have h2 := SCPos0.cycleSum_nonneg G d x
  have h3 : 0 ≤ SCGen.degDefect G d x := by
    unfold SCGen.degDefect
    have hdx : (G.degree x : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hdeg x
    have : (G.degree x : ℝ) / ((d : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 hdx
    linarith
  linarith

/-- **[P11-RN]**. -/
theorem p11_r_le_n_proof {d : ℕ} (hd : 2 ≤ d) : P11RleNStmt d := by
  intro V _ _ G _ hdeg W hW x Vi hVi hVi1 hViW
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  -- `V₀ ≥ 0`
  have hg : ∀ y, 0 ≤ SCPos0.posE G d y + (Fintype.card V : ℝ)⁻¹ + cutCharge G d y := fun y =>
    add_nonneg (add_nonneg (SCPos0.posE_nonneg G d y) (by positivity)) (cutCharge_nonneg hd G hdeg y)
  have hV0 : 0 ≤ V0c G d x := by
    unfold V0c SCTransport.V0
    exact le_min zero_le_one (sop_nonneg G d hg x)
  -- `V(x) ≥ V_i`
  have hVc : Vi ≤ Vc G d W x := by
    unfold Vc SCTransport.Vfun
    refine le_min hVi1 ?_
    have := self_le_sop G d hW x
    have e : SCTransport.V0 G d (cutCharge G d) x = V0c G d x := rfl
    rw [e]
    linarith
  have hVcpos : 0 < Vc G d W x := lt_of_lt_of_le hVi hVc
  unfold rx SCTransport.rIdx
  refine Nat.ceil_mono (Real.logb_le_logb_of_le hd1 (by positivity) ?_)
  exact one_div_le_one_div_of_le hVi hVc

end CritFPTAS.SCCutsPre.N

#print axioms CritFPTAS.SCCutsPre.N.p11_r_le_n_proof
