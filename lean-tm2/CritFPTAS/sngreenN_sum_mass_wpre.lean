import CritFPTAS.SCGreenDefs

/-!
# SC-GREEN node [FC-MARG] `sum_mass_wpre` (obligation `sngreen`)

Frozen statement: `lean/CritFPTAS/SCGreenNodes.lean:306` (v2), proved here **unconditionally** as
`sum_mass_wpre_proof`, whose type is verbatim that of `sum_mass_wpre`. The plan allowed the
assumption `condE_wpre_mul`; it is not needed: only the constant-factor case of the tower identity
is used, and it is proved here directly (`sum_mass_wpre_condE_pre`). For the assembler
(`sngreenFinal.lean`, built from the frozen `PlanCheck.lean`), `sum_mass_wpre_of` is also provided
with the PlanCheck:369 signature verbatim; its hypothesis `h_condE_wpre_mul` is not used.

Source (design report, [FC-MARG]): "the nominal law of the prefix of length `j` of a word of length
`N ≥ j` is the nominal law at length `j` (independent uniform letters)."

Proof. Write `N = j + e`. By `nomE_condE` (ScaleDefs) at level `j + e`,
`Σ_w mass_N f(wpre w j) = Σ_u mass_j condE F e j u` with `F m w = f(wpre w j)` (`0` if `m < j`).
By induction on `e` (generalizing the current length `t ≥ j`), `condE F e t u = f(wpre u j)`:
appending a letter does not change the prefix of length `j` (`sum_mass_wpre_wpre_ext`), and the
letter average of a constant is the constant (`am_avgL_const hd`). Finally `wpre u j _ = u`
(`sum_mass_wpre_wpre_self`).

Reused (exact names): `CritFPTAS.nomE`, `CritFPTAS.nomE_condE`, `CritFPTAS.condE`,
`CritFPTAS.ext`, `CritFPTAS.DeletionTree.am_avgL_const`, `CritFPTAS.SCGreen.wpre`;
Mathlib `Nat.exists_eq_add_of_le`, `Fin.cons_succ`, `Fin.val_succ`, `Finset.sum_congr`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCGreen

open Finset Walks SimpleGraph DeletionTree

section forecast

variable {d : ℕ}

/-- The prefix of full length is the word itself. -/
theorem sum_mass_wpre_wpre_self {j : ℕ} (u : Word d j) (h : j ≤ j) : wpre u j h = u := by
  funext i
  simp only [wpre, Nat.sub_self, Nat.add_zero]

/-- Appending a newest letter does not change a prefix. -/
theorem sum_mass_wpre_wpre_ext {j t : ℕ} (u : Word d t) (ℓ : Letter d) (h : j ≤ t + 1)
    (h' : j ≤ t) : wpre (ext u ℓ) j h = wpre u j h' := by
  funext i
  have hi := i.2
  have hidx : (⟨i.1 + (t + 1 - j), by omega⟩ : Fin (t + 1)) =
      Fin.succ ⟨i.1 + (t - j), by omega⟩ := by
    ext; simp only [Fin.val_succ]; omega
  simp only [wpre, ext]
  rw [hidx, Fin.cons_succ]

/-- Constant-factor tower identity: the forecast of a quantity read on the prefix of length `j`,
made at any time `t ≥ j`, is its current value. -/
theorem sum_mass_wpre_condE_pre {j : ℕ} (hd : 2 ≤ d) (f : Word d j → ℝ) :
    ∀ (e t : ℕ) (u : Word d t) (ht : j ≤ t),
      condE (fun m w => if h : j ≤ m then f (wpre w j h) else 0) e t u = f (wpre u j ht)
  | 0, t, u, ht => by simp only [condE, dif_pos ht]
  | e + 1, t, u, ht => by
    simp only [condE]
    have hfun : (fun ℓ => condE (fun m w => if h : j ≤ m then f (wpre w j h) else 0) e (t + 1)
        (ext u ℓ)) = fun _ => f (wpre u j ht) := by
      funext ℓ
      rw [sum_mass_wpre_condE_pre hd f e (t + 1) (ext u ℓ) (by omega),
        sum_mass_wpre_wpre_ext u ℓ _ ht]
    rw [hfun, am_avgL_const hd]

/-- **[FC-MARG] Marginalization** (proof of the frozen `sum_mass_wpre`, SCGreenNodes.lean:306;
verbatim type, no assumption). -/
theorem sum_mass_wpre_proof (hd : 2 ≤ d) {N j : ℕ} (hj : j ≤ N) (f : Word d j → ℝ) :
    ∑ w : Word d N, mass d N * f (wpre w j hj) = ∑ u : Word d j, mass d j * f u := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hj
  have h := nomE_condE (fun m w => if h : j ≤ m then f (wpre w j h) else 0) e j
  simp only [nomE, dif_pos hj] at h
  rw [h]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [sum_mass_wpre_condE_pre hd f e j u le_rfl, sum_mass_wpre_wpre_self]

set_option linter.unusedVariables false in
/-- The assembler-facing form (PlanCheck.lean:369 signature, verbatim). The hypothesis
`h_condE_wpre_mul` is not needed (`sum_mass_wpre_proof` is unconditional). -/
theorem sum_mass_wpre_of
    (h_condE_wpre_mul : ∀ (k t : ℕ) (f : Word d t → ℝ) (F : Fn d) (t' : ℕ) (u : Word d t')
      (ht : t ≤ t'),
      condE (fun m w => (if h : t ≤ m then f (wpre w t h) else 0) * F m w) k t' u =
        f (wpre u t ht) * condE F k t' u)
    (hd : 2 ≤ d) {N j : ℕ} (hj : j ≤ N) (f : Word d j → ℝ) :
    ∑ w : Word d N, mass d N * f (wpre w j hj) = ∑ u : Word d j, mass d j * f u := by
  exact sum_mass_wpre_proof hd hj f

end forecast

end SCGreen
end CritFPTAS
