import CritFPTAS.SCGreenDefs

/-!
# SC-GREEN node [FC-TOWER] `condE_wpre_mul` (obligation `sngreen`)

Node proof of the frozen statement `CritFPTAS.SCGreen.condE_wpre_mul` (`SCGreenNodes.lean`
line 298, frozen v2; design report `reports/SCGREEN-design.md` §11.5 row 10). Leaf node:
`may_assume` is empty and no hypothesis is added. `condE_wpre_mul_proof` has, verbatim, the type of
the frozen statement (same section variable `{d : ℕ}`, same binders); the assembler binds
`condE_wpre_mul := condE_wpre_mul_proof` (the bare name is not declared here, so this file can be
imported next to `SCGreenNodes` for a type comparison).

Source (docstring of the frozen statement, forest.md §1): "A factor read on the prefix of length `t`
of the final word is known at every time `t' ≥ t`" ("Forecasts on a prefix use the fresh
continuation law from its stated history").

Proof. Induction on `k`, generalizing `t'`, `u`, `ht`. At `k = 0` both sides are the integrand at
`(t', u)` and the `dite` is taken on `ht`. At `k + 1`, `condE` is the letter average of `condE` at
`(t' + 1, ext u ℓ)`; the induction hypothesis (with `t ≤ t' + 1`) pulls out
`f (wpre (ext u ℓ) t _)`, which equals `f (wpre u t ht)` because prepending the most recent letter
does not change the oldest `t` letters (`condE_wpre_mul_wpre_ext`: `ext = Fin.cons`, the index
`i + (t' + 1 - t)` is `Fin.succ` of `i + (t' - t)`, `Fin.cons_succ`); then `am_avgL_smul`.

Reuse: `condE` (ScaleDefs), `ext` (Histories), `DeletionTree.am_avgL_smul` (AngularMax),
`SCGreen.wpre` (SCGreenDefs); the induction pattern of `s1_condE_smul` (ScaleLemma1); Mathlib
`Fin.cons_succ`, `Fin.ext`. Nothing new is defined.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCGreen

open Finset Walks SimpleGraph DeletionTree

section forecast

variable {d : ℕ}

/-- Prepending the most recent letter does not change the prefix of length `t ≤ t'` (the oldest
`t` letters): `wpre (ext u ℓ) t _ = wpre u t ht`. -/
lemma condE_wpre_mul_wpre_ext {t t' : ℕ} (u : Word d t') (ℓ : Letter d) (ht : t ≤ t')
    (ht1 : t ≤ t' + 1) :
    wpre (ext u ℓ) t ht1 = wpre u t ht := by
  funext i
  simp only [wpre, ext]
  have hi : (⟨i.1 + (t' + 1 - t), by have := i.2; omega⟩ : Fin (t' + 1)) =
      Fin.succ ⟨i.1 + (t' - t), by have := i.2; omega⟩ := by
    apply Fin.ext
    simp only [Fin.val_succ]
    omega
  rw [hi, Fin.cons_succ]

/-- **[FC-TOWER] Prefix-measurable factors leave the conditional expectation** (frozen statement
`condE_wpre_mul`, `SCGreenNodes.lean` line 298, verbatim type). Source (forest.md §1): "Forecasts
on a prefix use the fresh continuation law from its stated history"; a factor read on the prefix of
length `t` of the final word is known at every time `t' ≥ t`. -/
theorem condE_wpre_mul_proof (k : ℕ) {t : ℕ} (f : Word d t → ℝ) (F : Fn d) :
    ∀ (t' : ℕ) (u : Word d t') (ht : t ≤ t'),
      condE (fun m w => (if h : t ≤ m then f (wpre w t h) else 0) * F m w) k t' u =
        f (wpre u t ht) * condE F k t' u := by
  induction k with
  | zero =>
    intro t' u ht
    simp only [condE, dif_pos ht]
  | succ k ih =>
    intro t' u ht
    simp only [condE]
    have ht1 : t ≤ t' + 1 := by omega
    have hfun : (fun ℓ => condE (fun m w => (if h : t ≤ m then f (wpre w t h) else 0) * F m w)
        k (t' + 1) (ext u ℓ)) = fun ℓ => f (wpre u t ht) * condE F k (t' + 1) (ext u ℓ) := by
      funext ℓ
      rw [ih (t' + 1) (ext u ℓ) ht1, condE_wpre_mul_wpre_ext u ℓ ht ht1]
    rw [hfun, am_avgL_smul]

end forecast

end SCGreen
end CritFPTAS
