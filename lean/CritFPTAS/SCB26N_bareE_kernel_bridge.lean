import CritFPTAS.SCB26Defs
import CritFPTAS.snprobFinal

/-!
# SC-B26 node proof: `bareE_kernel_bridge`

Proves `SCB26.N.bareE_kernel_bridge` (`SCB26Nodes.lean:49`, `combination.md:23-28, 76-89`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCB26.N

open Finset Real
open CritFPTAS.SCB26
open CriticalCounting.HardCore.Walk.Entropy (IsKernel ex ex_congr)

/-- Node proof for `bareE_kernel_bridge` (`combination.md:23-28, 76-89`). -/
theorem bareE_kernel_bridge_proof {d : ℕ} (hd : 2 ≤ d) : BareEKernelBridgeStmt d := by
  have hcard : Fintype.card (Letter d) = d.factorial * d := by
    simp [Letter, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]
  have hcard_pos : 0 < d.factorial * d := mul_pos (Nat.factorial_pos d) (by omega)
  have hcard_ne : ((d.factorial * d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hcard_pos.ne'
  have hunif : ∀ v ℓ, SCProb.unifK d v ℓ = 1 / (Fintype.card (Letter d) : ℝ) := by
    intro v ℓ
    unfold SCProb.unifK
    rw [hcard, one_div]
  have hkern : IsKernel (SCProb.unifK d) := by
    refine ⟨fun v ℓ => by unfold SCProb.unifK; positivity, fun v => ?_⟩
    unfold SCProb.unifK
    rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, mul_inv_cancel₀ hcard_ne]
  have hbridge : ∀ (V : Type) [Fintype V] [DecidableEq V] (m : ℕ) (P : DirectedProblem V d)
      (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ) (t : ℕ) (f : Fn d),
      AH.bareE P Qd n T t (fun w _ => f t w) =
        ex (SCProb.unifK d) t [] (SCProb.liftFn (bareMaskFn P n T f)) := by
    intro V _ _ m P Qd n T t f
    rw [Probe2A5.bareE_free hd]
    have hnom : ∑ w : Word d t,
        (if (P.bareRun w).isSome then mass d t else 0) * AH.maskBare P n T w * f t w =
        nomE (bareMaskFn P n T f) t := by
      unfold nomE bareMaskFn
      refine Finset.sum_congr rfl fun w _ => ?_
      split_ifs <;> ring
    rw [hnom, nomE_eq_condE, SCProb.condE_eq_ex]
    have hnil : (List.ofFn (hroot d)).reverse = [] := by simp
    rw [hnil]
  refine ⟨hkern, hunif, hbridge, ?_, ?_⟩
  · intro V _ _ m P Qd n T t E c K hB26
    have heq := hbridge V m P Qd n T t (fun tt w => Real.exp (c * E tt w))
    rw [heq] at hB26
    refine le_of_eq_of_le (ex_congr t [] fun u _ => ?_) hB26
    simp only [List.nil_append]
    unfold bareMaskInd SCProb.liftFn bareMaskFn
    by_cases h : (P.bareRun (SCProb.wordOfList u)).isSome <;> simp [h]
  · intro C₂₈ ξ χ'' c_star h
    linarith

end CritFPTAS.SCB26.N
