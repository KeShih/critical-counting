import CritFPTAS.SCTransportStmts
import CritFPTAS.SCTransportBasic

/-!
# SC-TRANSPORT-A node [Q4A] `q4_admissible`: proof from [Q3] and [GN]

`q4_admissible_proof hd h_q3_node h_greenLen_le_nbMat : Q4AStmt d`, where `Q4AStmt d` is the Prop
form of the frozen node `SCTransport.q4_admissible` (`SCTransportStmts`; identity checked by `rfl`
in `StmtCheck.lean`, and against the frozen text below). The two `may_assume` statements of report
§14 are explicit hypotheses: `Q3Stmt d` (frozen node `q3_node`: `Σ_{j ≤ BR} N_j ≤ C_B R_{1/R}` for
every integer `R ≥ 1`) and `GNStmt.{0} d` (frozen node `greenLen_le_nbMat`:
`G_j ≤ ((d+1)/d) N_j` entrywise). Source: transport.md §2, "By (Q3), (Q2) applies to (Q4)."

Proof. With `R = 2^k` and `C = ((d+1)/d) C_B`:
1. the indicator `1{V(z) ≤ d^{-HR}}` is at most one and the double sum is nonnegative
   (`SCPos0.greenLen_nonneg`), so `q4Maj ≤ R^{-1} Σ_{x∈S} Σ_{j ≤ BR} G_j(x,z)`;
2. [GN] termwise, then [Q3] at `R = 2^k ≥ 1`: `Σ_{j ≤ BR} G_j(x,z) ≤ ((d+1)/d) C_B R_{1/R}(x,z)`;
3. symmetry of `R_s` (`resolv_basic'`) gives `Σ_{x∈S} R_{1/R}(x,z) = (R_{1/R} 1_S)(z)`, and
   `R^{-1} = 1/((2^k : ℕ) : ℝ) = (1/2)^k`.

Reused (exact names): `SCTransport.resolv_basic'` (symmetry of `R_s`, `SCTransportBasic`),
`SCPos0.greenLen_nonneg`, Mathlib `Finset.sum_le_sum`, `Finset.mul_sum`, `Finset.sum_nonneg`,
`Finset.sum_ite_mem`, `Nat.one_le_two_pow`, `_root_.one_div_pow`, `inv_pow`. Imports only the
sorry-free `SCTransportStmts` and `SCTransportBasic`. AI work, not human-reviewed.
-/

namespace CritFPTAS
namespace SCTransport

open Finset Walks Matrix

section verbatim

-- The binder names of the frozen text are kept.
set_option linter.unusedVariables false

/-- The Prop forms are the frozen texts: `Q4AStmt d`, `Q3Stmt d` and `GNStmt.{0} d` unfold to the
statements of `q4_admissible`, `q3_node` and `greenLen_le_nbMat` (`SCTransportNodes.lean:238,153,
143`, sha `bc8fbc2d…`) after `{d : ℕ} (hd : 2 ≤ d)`, with `Type*` written `Type`. -/
example {d : ℕ} : Q4AStmt d = ∀ (B : ℕ), ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (c₀ : ℝ) (h W : V → ℝ) (S : Finset V) (k : ℕ) (z : V),
        q4Maj G d c₀ B h W S k z ≤
          C * (1 / 2 : ℝ) ^ k * (resolv G d ((1 / 2 : ℝ) ^ k) *ᵥ ind S) z := rfl

example {d : ℕ} : Q3Stmt d = ∀ (B : ℕ), ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ R : ℕ, 1 ≤ R → ∀ x y : V,
        ∑ j ∈ range (B * R + 1), nbMat G d j x y ≤ C * resolv G d (1 / (R : ℝ)) x y := rfl

example {d : ℕ} : GNStmt.{0} d = ∀ {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1) (j : ℕ)
    (x y : V), greenLen G d j x y ≤ ((d : ℝ) + 1) / d * nbMat G d j x y := rfl

end verbatim

/-- `(R_s 1_S)(z) = Σ_{x∈S} R_s(z,x)` (definition of `*ᵥ` and `ind`). -/
lemma q4a_mulVec_ind {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) (S : Finset V)
    (z : V) : (M *ᵥ ind S) z = ∑ x ∈ S, M z x := by
  simp only [Matrix.mulVec, dotProduct, ind, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- **[Q4A]** from [Q3] and [GN] (transport.md §2: "By (Q3), (Q2) applies to (Q4)"). -/
theorem q4_admissible_proof {d : ℕ} (hd : 2 ≤ d) (h_q3_node : Q3Stmt d)
    (h_greenLen_le_nbMat : GNStmt.{0} d) : Q4AStmt d := by
  intro B
  obtain ⟨C₃, hC₃, H₃⟩ := h_q3_node B
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hc0 : 0 ≤ ((d : ℝ) + 1) / d := by positivity
  refine ⟨((d : ℝ) + 1) / d * C₃, mul_nonneg hc0 hC₃,
    fun V _ _ G _ hdeg c₀ h W S k z => ?_⟩
  have hs : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
  have hinv : ((2 : ℝ) ^ k)⁻¹ = (1 / 2 : ℝ) ^ k := by rw [one_div, inv_pow]
  have hcast : 1 / ((2 ^ k : ℕ) : ℝ) = (1 / 2 : ℝ) ^ k := by
    rw [Nat.cast_pow, Nat.cast_ofNat, _root_.one_div_pow]
  obtain ⟨-, -, hsymm⟩ := resolv_basic' hd G hdeg hs
  -- Step 1: drop the indicator.
  have hsum0 : 0 ≤ ∑ x ∈ S, ∑ j ∈ range (B * 2 ^ k + 1), greenLen G d j x z :=
    sum_nonneg fun x _ => sum_nonneg fun j _ => SCPos0.greenLen_nonneg G d j x z
  have h1 : q4Maj G d c₀ B h W S k z ≤
      (1 / 2 : ℝ) ^ k * ∑ x ∈ S, ∑ j ∈ range (B * 2 ^ k + 1), greenLen G d j x z := by
    unfold q4Maj
    rw [hinv]
    split_ifs
    · rw [mul_one]
    · rw [mul_zero, zero_mul]; exact mul_nonneg hs.le hsum0
  -- Step 2: [GN] termwise, then [Q3] at `R = 2^k`, then symmetry of `R_s`.
  have h2 : ∀ x ∈ S, ∑ j ∈ range (B * 2 ^ k + 1), greenLen G d j x z ≤
      ((d : ℝ) + 1) / d * C₃ * resolv G d ((1 / 2 : ℝ) ^ k) z x := by
    intro x _
    calc ∑ j ∈ range (B * 2 ^ k + 1), greenLen G d j x z
        ≤ ∑ j ∈ range (B * 2 ^ k + 1), ((d : ℝ) + 1) / d * nbMat G d j x z :=
          sum_le_sum fun j _ => h_greenLen_le_nbMat G hdeg j x z
      _ = ((d : ℝ) + 1) / d * ∑ j ∈ range (B * 2 ^ k + 1), nbMat G d j x z := by
          rw [mul_sum]
      _ ≤ ((d : ℝ) + 1) / d * (C₃ * resolv G d (1 / ((2 ^ k : ℕ) : ℝ)) x z) :=
          mul_le_mul_of_nonneg_left (H₃ V G hdeg (2 ^ k) Nat.one_le_two_pow x z) hc0
      _ = ((d : ℝ) + 1) / d * C₃ * resolv G d ((1 / 2 : ℝ) ^ k) z x := by
          rw [hcast, hsymm x z, mul_assoc]
  -- Step 3: assemble.
  calc q4Maj G d c₀ B h W S k z
      ≤ (1 / 2 : ℝ) ^ k * ∑ x ∈ S, ∑ j ∈ range (B * 2 ^ k + 1), greenLen G d j x z := h1
    _ ≤ (1 / 2 : ℝ) ^ k * ∑ x ∈ S, ((d : ℝ) + 1) / d * C₃ * resolv G d ((1 / 2 : ℝ) ^ k) z x :=
        mul_le_mul_of_nonneg_left (sum_le_sum h2) hs.le
    _ = ((d : ℝ) + 1) / d * C₃ * (1 / 2 : ℝ) ^ k * (resolv G d ((1 / 2 : ℝ) ^ k) *ᵥ ind S) z := by
        rw [q4a_mulVec_ind, ← mul_sum]; ring

end SCTransport
end CritFPTAS
