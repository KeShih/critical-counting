import CritFPTAS.CA1V2_P16_alt_kimiR2_Required

/-!
# P16 (`altKimiR2`). Exact required-cost aggregate identities

These identities expose the two numerical estimates in `ReqBounds` directly
as sums over permanent signatures, named keys, and allowed marked sets.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altKimiR2
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words Predict
open P16 altNamed altAgy altAgyR2

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

section Aggregates

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m) (δ : ℝ)

local notation "P₀" => (permBare x.P w)
local notation "K₀" => (Copies.names hd Q ε h p x w)
local notation "Z₀" => (Fibre.optional hd Q ε h p x w η a u z v θ)
local notation "R₀" => (Fibre.restrict hd Q ε h p x w η a u z v θ)
local notation "W₀" => (Witness.wt P₀ (D0.base0 hd ε h) (KBDTol.ρ (D0.tolerance hd ε h)))

/-- The cost of one required key before testing an allowed marked set. -/
def reqCost (D : Witness.Sig P₀) (k : Copies.Key d x.t) : ℝ :=
  D0.base0 hd ε h * (Connected.cost Z₀ (R₀ D k) δ / W₀ D)

lemma reqCost_nonneg (D : Witness.Sig P₀) (k : Copies.Key d x.t) :
    0 ≤ reqCost hd Q ε h p x w η a u z v θ δ D k := by
  have hW := Witness.price P₀ (zero_lt_one.trans_le (D0.base0_ge hd ε h))
    (D0.tolerance_pos hd ε h).2.2.2.2.1 D
  exact mul_nonneg (zero_lt_one.trans_le (D0.base0_ge hd ε h)).le
    (div_nonneg (Connected.cost_nonneg _ _ _) hW.le)

open Classical in
lemma reqWt_eq (γ : ReqPoly P₀ K₀) :
    reqWt hd Q ε h p x w η a u z v θ δ γ =
      if Copies.Allows x.P w γ.2.1.1 γ.2.2 then
        reqCost hd Q ε h p x w η a u z v θ δ γ.1 γ.2.1.1 else 0 := by
  unfold reqWt reqCost
  split_ifs <;> simp

open Classical in
/-- The unmarked aggregate is just the sum of the required costs whose keys
allow the empty marked set. -/
theorem reqUnmarkedSum_eq :
    reqUnmarkedSum hd Q ε h p x w η a u z v θ δ =
      ∑ D : Witness.Sig P₀, ∑ k : {k : Copies.Key d x.t // k ∈ K₀},
        if Copies.Allows x.P w k.1 ∅ then
          reqCost hd Q ε h p x w η a u z v θ δ D k.1 else 0 := by
  classical
  unfold reqUnmarkedSum
  simp_rw [reqWt_eq]
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp only [reqMk]
  apply sum_congr rfl
  intro D hD
  apply sum_congr rfl
  intro k hk
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro J hJ hne
    simp [hne]
  · simp

open Classical in
/-- The marked aggregate is the double sum over keys and all their allowed
marked sets containing `j`. -/
theorem reqMarkedSum_eq (j : Fin x.t) :
    reqMarkedSum hd Q ε h p x w η a u z v θ δ j =
      ∑ D : Witness.Sig P₀, ∑ k : {k : Copies.Key d x.t // k ∈ K₀},
        ∑ J : Finset (Fin x.t),
          if j ∈ J ∧ Copies.Allows x.P w k.1 J then
            reqCost hd Q ε h p x w η a u z v θ δ D k.1 else 0 := by
  classical
  unfold reqMarkedSum
  simp_rw [reqWt_eq]
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp only [reqMk]
  apply sum_congr rfl
  intro D hD
  apply sum_congr rfl
  intro k hk
  apply sum_congr rfl
  intro J hJ
  by_cases hj : j ∈ J <;> by_cases ha : Copies.Allows x.P w k.1 J <;> simp [hj, ha]

open Classical in
/-- For a simple key, the empty marked set is allowed exactly when its
support is empty. -/
theorem reqUnmarked_key_simple (D : Witness.Sig P₀) (k : Copies.Key d x.t)
    (hk : Copies.Simple x.P w k) :
    (if Copies.Allows x.P w k ∅ then reqCost hd Q ε h p x w η a u z v θ δ D k else 0) =
      if Copies.support k = ∅ then reqCost hd Q ε h p x w η a u z v θ δ D k else 0 := by
  rw [Copies.allows_simple x.P w hk]
  simp [eq_comm]

open Classical in
/-- For a simple key, all allowed marked sets collapse to `support k`. -/
theorem reqMarked_key_simple (D : Witness.Sig P₀) (k : Copies.Key d x.t) (j : Fin x.t)
    (hk : Copies.Simple x.P w k) :
    (∑ J : Finset (Fin x.t), if j ∈ J ∧ Copies.Allows x.P w k J then
        reqCost hd Q ε h p x w η a u z v θ δ D k else 0) =
      if j ∈ Copies.support k then reqCost hd Q ε h p x w η a u z v θ δ D k else 0 := by
  simp only [Copies.allows_simple x.P w hk]
  by_cases hj : j ∈ Copies.support k
  · rw [Finset.sum_eq_single (Copies.support k)]
    · simp [hj]
    · intro J hJ hne
      simp [hne]
    · simp
  · rw [if_neg hj]
    apply sum_eq_zero
    intro J hJ
    by_cases hJs : J = Copies.support k
    · subst J
      simp [hj]
    · simp [hJs]

lemma reqUnmarkedSum_nonneg : 0 ≤ reqUnmarkedSum hd Q ε h p x w η a u z v θ δ := by
  classical
  rw [reqUnmarkedSum_eq]
  exact sum_nonneg fun D _ => sum_nonneg fun k _ => by
    split_ifs
    · exact reqCost_nonneg hd Q ε h p x w η a u z v θ δ D k.1
    · exact le_rfl

lemma reqMarkedSum_nonneg (j : Fin x.t) :
    0 ≤ reqMarkedSum hd Q ε h p x w η a u z v θ δ j := by
  classical
  rw [reqMarkedSum_eq]
  exact sum_nonneg fun D _ => sum_nonneg fun k _ => sum_nonneg fun J _ => by
    split_ifs
    · exact reqCost_nonneg hd Q ε h p x w η a u z v θ δ D k.1
    · exact le_rfl

end Aggregates

end CritFPTAS.CA1V2J.P16.altKimiR2
end
