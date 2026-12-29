import CritFPTAS.IntegT4CITR

/-!
# Satisfiability of `ContactIntSpecT`, part 3: the sub-DAG of node CIT (integration.md §§3–4)

Design: `formalization/reports/I4-design.md` §3.

Node CIT is proved here as `contact_integration_of_real` (the statement consumed by
`jterm_approx` in `IntegT4Nodes.lean`, where `contact_integration` is this theorem) from two
nodes:

* **CITR** `contact_integration_real` (`IntegT4CITR.lean`, proved) — a **real** layered objective (`ObjRealT`, real cores) with
  entries bounded by `1`, error `η/2`, and width, entry count and key sizes polynomial.  This is
  integration.md §4 before rounding: "The finite signed matrices are `U_j^* L_{j,α} U_{j−1}`, with
  integration against one replacing `U_t^*`."
* **RND** `round_objReal` (`IntegT4Round.lean`) — "Using sufficiently accurate rational entries changes each transition
  against arbitrary contractions by at most the sum over letters of the operator errors. …
  Telescoping from the unrounded contraction estimates gives total error at most `η/2` for inverse
  polynomial precisions."

CITR in turn rests on (design report §3; the first node is stated here):

* **SUB** `subspace_exists` (`IntegT4Sub.lean`, proved) — (I14) (`I14.continuation_vector_decomp_T`, frozen and proved) plus the
  existence of the subspaces ((I16)/(I17), replaced for an existence proof by the top eigenvectors
  of the kernel `K(P,W) = (1+θ)^{|D(P)∩D(W)|}`, whose Hilbert–Schmidt norm is polynomial by (I12))
  plus the residual inequality `‖R ∑_S a_S‖ ≤ ‖RV‖ (∑_S θ^{-|S|}‖a_S‖²)^{1/2}`: one orthonormal
  family per cut and dart, independent of the unknown product, whose residual changes the pairing
  with every continuation vector `b(P)` by at most `ε`.
* **CHAIN** (draft in the report) — insertion of the projections "starting from the input side",
  telescoping over cuts, summing over darts.
* **MPS** (draft in the report) — the projected chain is the value of an explicit real objective.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS

namespace I4

open Finset
open scoped RealInnerProductSpace
open CriticalCounting.Ising.Cost (sizeQ)

variable {d : ℕ}

/-! ## Assembly of CIT from CITR and RND (proved) -/

/-- **CIT, proved from CITR and RND** — the statement of `contact_integration`
(`IntegT4Nodes.lean`), verbatim.  CITR at accuracy `η` (error `η/2`), then RND at `η/2`. -/
theorem contact_integration_of_real (hd : 2 ≤ d) (a CJ : ℝ) (k₀ : ℕ) (ha : 0 < a) (hCJ : 0 ≤ CJ) :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
      (𝔗 : PublicTable V d) (h : ℕ) (η : ℚ), 0 < η → TabConst a CJ k₀ 𝔗 →
      ∃ o : ObjRepT V d,
        (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
            (u v : E) (M : TKey V d → E →L[ℝ] E), UnitData u v M →
          |o.valT h M u v - liveInt P 𝔗 h u v M| ≤ η) ∧
        ∀ K Ns mm B : ℕ, TabBound 𝔗 K Ns mm B →
          o.size ≤ (Fintype.card V + tabW d K Ns mm B + h + ⌈η⁻¹⌉₊ + 2) ^ C := by
  obtain ⟨C₀, hC₀⟩ := contact_integration_real hd a CJ k₀ ha hCJ
  obtain ⟨c, hc⟩ := round_objReal (d := d)
  refine ⟨(C₀ + 3) * c, fun V _ _ P 𝔗 h η hη htc => ?_⟩
  obtain ⟨oR, hB, hacc, hsz⟩ := hC₀ V P 𝔗 h η hη htc
  have hη2 : (0 : ℚ) < η / 2 := by positivity
  obtain ⟨q, hq, hqs⟩ := hc oR h (η / 2) hη2 hB
  refine ⟨q, fun E _ _ _ u v M hU => ?_, fun K Ns mm B hTB => ?_⟩
  · have e1 := hq E u v M hU
    have e2 := hacc E u v M hU
    have : ((η / 2 : ℚ) : ℝ) = (η : ℝ) / 2 := by push_cast; ring
    rw [this] at e1
    calc |q.valT h M u v - liveInt P 𝔗 h u v M|
        = |(q.valT h M u v - oR.valR h M u v) + (oR.valR h M u v - liveInt P 𝔗 h u v M)| := by
          ring_nf
      _ ≤ |q.valT h M u v - oR.valR h M u v| + |oR.valR h M u v - liveInt P 𝔗 h u v M| :=
          abs_add_le _ _
      _ ≤ (η : ℝ) / 2 + (η : ℝ) / 2 := add_le_add e1 e2
      _ = η := by ring
  · set Y := Fintype.card V + tabW d K Ns mm B + h + ⌈η⁻¹⌉₊ + 2 with hY
    have hY2 : 2 ≤ Y := by omega
    have hY1 : 1 ≤ Y := by omega
    have hceil : ⌈(η / 2)⁻¹⌉₊ ≤ 2 * ⌈η⁻¹⌉₊ := by
      have : (η / 2)⁻¹ = 2 * η⁻¹ := by rw [inv_div, div_eq_mul_inv]
      rw [this]
      refine Nat.ceil_le.2 ?_
      push_cast
      exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num)
    have e0 := hsz K Ns mm B hTB
    have e1 : oR.r + oR.ent.length + oR.keySize ≤ Y ^ (C₀ + 2) :=
      e0.trans (pow_mono_exp hY1 (by omega))
    have e2 : h + ⌈(η / 2)⁻¹⌉₊ + 2 ≤ Y ^ (C₀ + 2) := by
      have hYY : 2 * Y ≤ Y * Y := Nat.mul_le_mul_right Y hY2
      calc h + ⌈(η / 2)⁻¹⌉₊ + 2 ≤ Y * Y := by omega
        _ = Y ^ 2 := by ring
        _ ≤ Y ^ (C₀ + 2) := pow_mono_exp hY1 (by omega)
    have e3 := add_le_pow_succ hY2 e1 e2
    calc q.size ≤ (oR.r + oR.ent.length + oR.keySize + h + ⌈(η / 2)⁻¹⌉₊ + 2) ^ c := hqs
      _ ≤ (Y ^ (C₀ + 2 + 1)) ^ c := Nat.pow_le_pow_left (by omega) c
      _ = Y ^ ((C₀ + 3) * c) := by rw [← pow_mul]

end I4

end CritFPTAS
