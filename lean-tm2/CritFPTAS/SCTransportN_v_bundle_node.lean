import CritFPTAS.SCTransportStmts

/-!
# SC-TRANSPORT-A node [V] `v_bundle_node`: proof from [V0], [SPL], [SL1]

`v_bundle_node_proof hd h_v0_bundle_node h_sop_splice h_sop_l1 : VStmt d`, where `VStmt d` is the
Prop form of the frozen node `SCTransport.v_bundle_node` (`SCTransportNodes.lean:213`, sha
`bc8fbc2d…`; identity checked by `rfl` in `StmtCheck.lean` and in the `verbatim` section below) and
the three `may_assume` statements of report §14 are the explicit hypotheses `V0Stmt d`
(`v0_bundle_node`, `:197`), `SPLStmt d` (`sop_splice`, `:167`) and `SL1Stmt d` (`sop_l1`, `:185`).
Source: transport.md §2: "Allow also a nonnegative `W` chosen for this path before sampling spins,
and put `V = min(1, V₀ + 𝒮W)` … The `G_j` and neighbor comparisons hold uniformly, and
`‖𝒮W‖₁ ≤ C‖W‖₁` by reversal."

**Proof.** Let `C₀ ≥ 1` ([V0] at `C_h`), `C_s ≥ 0` ([SPL]), `C_l ≥ 0` ([SL1]),
`C₂ = C₀ + C_s + C_l` and `C = 32 d C₂`. Write `a = V₀ + 𝒮W`, so `V = min(1, a)`.
* `𝒮W ≥ 0` (`vb_Sop_nonneg`) and `1/n ≤ V₀ ≤ 1` ([V0]) give `0 < V ≤ 1` and `V₀ ≤ V`.
* Row sums (`vb_rowSum_le`): [SL1] at the point mass `δ_x` gives
  `(1+j)^{-4} Σ_y G_j(y,x) ≤ Σ_y 𝒮δ_x(y) ≤ C_l` for `j < n`, and `G_j = 0` for `j ≥ n`; with path
  reversal (`vb_greenLen_symm`) `Σ_y G_j(x,y) ≤ C_l (1+j)^4`.
* `G_jV ≤ C₂(1+j)^5 V`: `G_jV ≤ G_j1 ≤ C_l(1+j)^4` handles the cap (`V(x) = 1`), and
  `G_jV ≤ G_jV₀ + G_j𝒮W ≤ C₀(1+j)^5V₀ + C_s(1+j)^5 𝒮W` by [V0] and [SPL] handles `V(x) = a(x)`.
* Neighbour comparison from `j = 1`: an edge `y ∼ x` is a simple path of length one
  (`vb_inv_le_greenLen_one`), so `d⁻¹ V(x) ≤ G_1V(y) ≤ 32 C₂ V(y)`.
* `‖𝒮W‖₁ ≤ C_l ‖W‖₁` is [SL1].

Reused (exact names): `SCPos0.greenLen_nonneg`, `SCPos0.greenLen_eq_zero_of_card_le`,
`SimpleGraph.Path.singleton`, `SimpleGraph.Path.reverse`; the reversal proof is adapted from
`SCGreen.greenLe_symm`. Imports only `SCTransportStmts` (definitions; no open statement). Helper
names carry the prefix `vb_` to avoid clashes at assembly. AI work, not human-reviewed.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCTransport

open Finset Walks

section helpers

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- Reversal of paths: `G_l(x,y) = G_l(y,x)` (adapted from `SCGreen.greenLe_symm`). -/
lemma vb_greenLen_symm (l : ℕ) (x y : V) : greenLen G d l x y = greenLen G d l y x := by
  unfold greenLen
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Fintype.sum_equiv
    ⟨SimpleGraph.Path.reverse, SimpleGraph.Path.reverse, fun p => by ext1; simp,
      fun p => by ext1; simp⟩ _ _ ?_
  intro p
  simp [SimpleGraph.Path.reverse]

/-- `𝒮W ≥ 0` for `W ≥ 0`. -/
lemma vb_Sop_nonneg {W : V → ℝ} (hW : ∀ y, 0 ≤ W y) (x : V) : 0 ≤ Sop G d W x := by
  unfold Sop
  refine Finset.sum_nonneg fun l _ => mul_nonneg (by positivity) ?_
  exact Finset.sum_nonneg fun y _ => mul_nonneg (SCPos0.greenLen_nonneg G d l x y) (hW y)

/-- An edge is a simple path of length one: `d⁻¹ ≤ G_1(x,y)` for `x ∼ y`. -/
lemma vb_inv_le_greenLen_one {x y : V} (hxy : G.Adj x y) : (d : ℝ)⁻¹ ≤ greenLen G d 1 x y := by
  unfold greenLen
  have hmem : SimpleGraph.Path.singleton hxy ∈
      (univ : Finset (G.Path x y)).filter (fun p => p.1.length = 1) := by
    simp [SimpleGraph.Path.singleton]
  have := Finset.single_le_sum (f := fun p : G.Path x y => ((d : ℝ)⁻¹) ^ p.1.length)
    (fun _ _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _) hmem
  simpa [SimpleGraph.Path.singleton] using this

/-- Row sums of `G_j` from an `ℓ¹` bound for `𝒮` (the form of [SL1]) at a point mass, with path
reversal: `Σ_y G_j(x,y) ≤ C (1+j)^4`. -/
lemma vb_rowSum_le {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (W : V → ℝ), (∀ y, 0 ≤ W y) → ∑ x, Sop G d W x ≤ C * ∑ x, W x)
    (j : ℕ) (x : V) : ∑ y, greenLen G d j x y ≤ C * (1 + (j : ℝ)) ^ 4 := by
  rcases lt_or_ge j (Fintype.card V) with hj | hj
  · set W : V → ℝ := fun z => if z = x then 1 else 0 with hWdef
    have hW : ∀ y, 0 ≤ W y := fun y => by simp only [hWdef]; split_ifs <;> norm_num
    have hsumW : ∑ z, W z = 1 := by simp [hWdef]
    have hSop : ∀ y, ((1 + (j : ℝ)) ^ 4)⁻¹ * greenLen G d j y x ≤ Sop G d W y := by
      intro y
      unfold Sop
      have hin : ∀ l, ∑ z, greenLen G d l y z * W z = greenLen G d l y x := by
        intro l; simp [hWdef]
      simp_rw [hin]
      exact Finset.single_le_sum (f := fun l : ℕ => (((1 : ℝ) + l) ^ 4)⁻¹ * greenLen G d l y x)
        (fun l _ => mul_nonneg (by positivity) (SCPos0.greenLen_nonneg G d l y x))
        (Finset.mem_range.2 hj)
    have h2 : ((1 + (j : ℝ)) ^ 4)⁻¹ * ∑ y, greenLen G d j x y ≤ C := by
      rw [Finset.mul_sum]
      calc ∑ y, ((1 + (j : ℝ)) ^ 4)⁻¹ * greenLen G d j x y
          = ∑ y, ((1 + (j : ℝ)) ^ 4)⁻¹ * greenLen G d j y x := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [vb_greenLen_symm]
        _ ≤ ∑ y, Sop G d W y := Finset.sum_le_sum fun y _ => hSop y
        _ ≤ C * ∑ z, W z := hC W hW
        _ = C := by rw [hsumW, mul_one]
    have hpos : (0 : ℝ) < (1 + (j : ℝ)) ^ 4 := by positivity
    rw [inv_mul_le_iff₀ hpos] at h2
    linarith [h2]
  · have h0 : ∀ y, greenLen G d j x y = 0 := fun y =>
      SCPos0.greenLen_eq_zero_of_card_le G d hj x y
    simp only [h0, Finset.sum_const_zero]
    positivity

end helpers

/-- **[V] The bundle of `V`** from [V0], [SPL] and [SL1] (transport.md §2: "Allow also a
nonnegative `W` chosen for this path before sampling spins, and put `V = min(1, V₀ + 𝒮W)` … The
`G_j` and neighbor comparisons hold uniformly, and `‖𝒮W‖₁ ≤ C‖W‖₁` by reversal."). -/
theorem v_bundle_node_proof {d : ℕ} (hd : 2 ≤ d) (h_v0_bundle_node : V0Stmt d)
    (h_sop_splice : SPLStmt d) (h_sop_l1 : SL1Stmt d) : VStmt d := by
  intro Ch
  obtain ⟨C₀, hC₀, H₀⟩ := h_v0_bundle_node Ch
  obtain ⟨Cs, hCs, Hs⟩ := h_sop_splice
  obtain ⟨Cl, hCl, Hl⟩ := h_sop_l1
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hC₂1 : 1 ≤ C₀ + Cs + Cl := by linarith
  have hCbig : C₀ + Cs + Cl ≤ 32 * d * (C₀ + Cs + Cl) := by nlinarith
  refine ⟨32 * d * (C₀ + Cs + Cl), by nlinarith, ?_⟩
  intro V _ _ G _ hdeg h hh hGh W hW
  obtain ⟨hV0b, -, -, hV0j, -⟩ := H₀ V G hdeg h hh hGh
  have hSop0 := vb_Sop_nonneg G d hW
  have hV0nn : ∀ x, 0 ≤ V0 G d h x := fun x =>
    le_trans (inv_nonneg.2 (Nat.cast_nonneg _)) (hV0b x).1
  -- (i) positivity, the cap, and `V₀ ≤ V`
  have hpos : ∀ x, 0 < Vfun G d h W x ∧ Vfun G d h W x ≤ 1 ∧ V0 G d h x ≤ Vfun G d h W x := by
    intro x
    have hn : (0 : ℝ) < (Fintype.card V : ℝ)⁻¹ :=
      inv_pos.2 (by exact_mod_cast Fintype.card_pos_iff.2 ⟨x⟩)
    have h1 := hV0b x
    have h2 := hSop0 x
    unfold Vfun
    exact ⟨lt_min one_pos (by linarith), min_le_left _ _, le_min h1.2 (by linarith)⟩
  have hVnn : ∀ x, 0 ≤ Vfun G d h W x := fun x => (hpos x).1.le
  -- (ii) `G_j V ≤ C₂ (1+j)^5 V`
  have hjb : ∀ (j : ℕ) (x : V), ∑ y, greenLen G d j x y * Vfun G d h W y ≤
      (C₀ + Cs + Cl) * (1 + (j : ℝ)) ^ 5 * Vfun G d h W x := by
    intro j x
    have hg := fun y => SCPos0.greenLen_nonneg G d j x y
    have hj1 : (1 : ℝ) ≤ 1 + (j : ℝ) := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    have hj45 : (1 + (j : ℝ)) ^ 4 ≤ (1 + (j : ℝ)) ^ 5 := pow_le_pow_right₀ hj1 (by norm_num)
    have hP5 : 0 ≤ (1 + (j : ℝ)) ^ 5 := by positivity
    have hA : ∑ y, greenLen G d j x y * Vfun G d h W y ≤ (C₀ + Cs + Cl) * (1 + (j : ℝ)) ^ 5 := by
      calc ∑ y, greenLen G d j x y * Vfun G d h W y ≤ ∑ y, greenLen G d j x y :=
            Finset.sum_le_sum fun y _ => mul_le_of_le_one_right (hg y) (hpos y).2.1
        _ ≤ Cl * (1 + (j : ℝ)) ^ 4 := vb_rowSum_le G d hCl (Hl V G hdeg) j x
        _ ≤ (C₀ + Cs + Cl) * (1 + (j : ℝ)) ^ 5 :=
            mul_le_mul (by linarith) hj45 (by positivity) (by linarith)
    have hB : ∑ y, greenLen G d j x y * Vfun G d h W y ≤
        (C₀ + Cs + Cl) * (1 + (j : ℝ)) ^ 5 * (V0 G d h x + Sop G d W x) := by
      calc ∑ y, greenLen G d j x y * Vfun G d h W y
          ≤ ∑ y, (greenLen G d j x y * V0 G d h y + greenLen G d j x y * Sop G d W y) := by
            refine Finset.sum_le_sum fun y _ => ?_
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left (min_le_right _ _) (hg y)
        _ = ∑ y, greenLen G d j x y * V0 G d h y + ∑ y, greenLen G d j x y * Sop G d W y :=
            Finset.sum_add_distrib
        _ ≤ C₀ * (1 + (j : ℝ)) ^ 5 * V0 G d h x + Cs * (1 + (j : ℝ)) ^ 5 * Sop G d W x :=
            add_le_add (hV0j j x) (Hs V G hdeg W hW j x)
        _ ≤ (C₀ + Cs + Cl) * (1 + (j : ℝ)) ^ 5 * (V0 G d h x + Sop G d W x) := by
            have e1 : C₀ * (1 + (j : ℝ)) ^ 5 * V0 G d h x ≤
                (C₀ + Cs + Cl) * (1 + (j : ℝ)) ^ 5 * V0 G d h x :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hP5) (hV0nn x)
            have e2 : Cs * (1 + (j : ℝ)) ^ 5 * Sop G d W x ≤
                (C₀ + Cs + Cl) * (1 + (j : ℝ)) ^ 5 * Sop G d W x :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hP5) (hSop0 x)
            rw [mul_add]
            exact add_le_add e1 e2
    have hVx : Vfun G d h W x = min 1 (V0 G d h x + Sop G d W x) := rfl
    rw [hVx]
    rcases min_cases (1 : ℝ) (V0 G d h x + Sop G d W x) with ⟨hm, -⟩ | ⟨hm, -⟩
    · rw [hm, mul_one]; exact hA
    · rw [hm]; exact hB
  refine ⟨hpos, fun j x => ?_, fun x y hxy => ?_, ?_⟩
  · -- `G_j` comparison with the final constant
    refine (hjb j x).trans ?_
    have hP5 : 0 ≤ (1 + (j : ℝ)) ^ 5 := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCbig hP5) (hVnn x)
  · -- neighbour comparison from `j = 1`
    have h1 := hjb 1 y
    have hsingle : greenLen G d 1 y x * Vfun G d h W x ≤
        ∑ z, greenLen G d 1 y z * Vfun G d h W z :=
      Finset.single_le_sum (f := fun z => greenLen G d 1 y z * Vfun G d h W z)
        (fun z _ => mul_nonneg (SCPos0.greenLen_nonneg G d 1 y z) (hVnn z)) (Finset.mem_univ x)
    have hedge : (d : ℝ)⁻¹ * Vfun G d h W x ≤ greenLen G d 1 y x * Vfun G d h W x :=
      mul_le_mul_of_nonneg_right (vb_inv_le_greenLen_one G d hxy.symm) (hVnn x)
    have hcast : (1 + ((1 : ℕ) : ℝ)) ^ 5 = 32 := by norm_num
    rw [hcast] at h1
    have h3 : (d : ℝ)⁻¹ * Vfun G d h W x ≤ (C₀ + Cs + Cl) * 32 * Vfun G d h W y :=
      hedge.trans (hsingle.trans h1)
    have h4 : Vfun G d h W x = d * ((d : ℝ)⁻¹ * Vfun G d h W x) := by
      field_simp
    rw [h4]
    calc (d : ℝ) * ((d : ℝ)⁻¹ * Vfun G d h W x) ≤ d * ((C₀ + Cs + Cl) * 32 * Vfun G d h W y) :=
          mul_le_mul_of_nonneg_left h3 hd0.le
      _ = 32 * d * (C₀ + Cs + Cl) * Vfun G d h W y := by ring
  · -- `‖𝒮W‖₁ ≤ C ‖W‖₁` is [SL1]
    have hW1 : 0 ≤ ∑ x, W x := Finset.sum_nonneg fun x _ => hW x
    refine (Hl V G hdeg W hW).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) hW1

section verbatim

-- The binder names of the frozen text are kept.
set_option linter.unusedVariables false

/-- The Prop forms are the frozen texts: `VStmt d`, `V0Stmt d`, `SPLStmt d` and `SL1Stmt d` unfold
to the statements of `v_bundle_node`, `v0_bundle_node`, `sop_splice` and `sop_l1`
(`SCTransportNodes.lean:213,197,167,185`, sha `bc8fbc2d…`) after `{d : ℕ} (hd : 2 ≤ d)`. -/
example {d : ℕ} : VStmt d = ∀ (Ch : ℝ), ∃ C : ℝ, 1 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (h : V → ℝ), (∀ x, 0 ≤ h x ∧ h x ≤ Ch) →
        (∀ x, ∑ y, greenFn G d x y * h y ≤ Ch) → ∀ (W : V → ℝ), (∀ x, 0 ≤ W x) →
        (∀ x, 0 < Vfun G d h W x ∧ Vfun G d h W x ≤ 1 ∧ V0 G d h x ≤ Vfun G d h W x) ∧
        (∀ (j : ℕ) (x : V), ∑ y, greenLen G d j x y * Vfun G d h W y ≤
          C * (1 + (j : ℝ)) ^ 5 * Vfun G d h W x) ∧
        (∀ x y, G.Adj x y → Vfun G d h W x ≤ C * Vfun G d h W y) ∧
        (∑ x, Sop G d W x ≤ C * ∑ x, W x) := rfl

example {d : ℕ} : V0Stmt d = ∀ (Ch : ℝ), ∃ C : ℝ, 1 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (h : V → ℝ), (∀ x, 0 ≤ h x ∧ h x ≤ Ch) →
        (∀ x, ∑ y, greenFn G d x y * h y ≤ Ch) →
        (∀ x, (Fintype.card V : ℝ)⁻¹ ≤ V0 G d h x ∧ V0 G d h x ≤ 1) ∧
        (∀ x, SCPos0.posE G d x ≤ C * V0 G d h x ∧ h x ≤ C * V0 G d h x) ∧
        (∀ x, ∑ y, greenFn G d x y * V0 G d h y ≤ C) ∧
        (∀ (j : ℕ) (x : V), ∑ y, greenLen G d j x y * V0 G d h y ≤
          C * (1 + (j : ℝ)) ^ 5 * V0 G d h x) ∧
        (∀ x y, G.Adj x y → V0 G d h x ≤ C * V0 G d h y) := rfl

example {d : ℕ} : SPLStmt d = ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (h : V → ℝ), (∀ y, 0 ≤ h y) → ∀ (j : ℕ) (x : V),
        ∑ y, greenLen G d j x y * Sop G d h y ≤ C * (1 + (j : ℝ)) ^ 5 * Sop G d h x := rfl

example {d : ℕ} : SL1Stmt d = ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (W : V → ℝ), (∀ y, 0 ≤ W y) →
        ∑ x, Sop G d W x ≤ C * ∑ x, W x := rfl

end verbatim

end SCTransport
end CritFPTAS
