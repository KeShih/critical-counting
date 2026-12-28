import CritFPTAS.AlgTSpec

/-!
# Satisfiability of `CompressSpecT`, part 1: the reduction at the top (N0)

Design: `formalization/reports/I5-design.md`.  Inventory node SPEC-COMPRESS.  Target:
`CritFPTAS.I5.exists_compressSpecT` (file `IntegT5Nodes.lean`): **for every `d ≥ 2` there is a
procedure `compress` with `CompressSpecT hd compress`.**

`CompressSpecT` (AlgTSpec.lean) has no cost clause, but its procedure sees neither the table
constants `(a, CJ, k₀)` nor any table bound `(K, Ns, mm, B)`.  As for `ContactIntSpecT`
(`I4.contactIntSpecT_of_exists`) and `LinOracleSpecT` (`LOT.linOracleSpecT_linOracleMin`), the
procedure `compressMin` returns an accurate output (`CompAcc`: admissible, gauge `≤ 1`, level-`t`
live error `≤ η²`) of **minimal size** (`Nat.find`), or the empty mixture when there is none.
Accuracy does not depend on the constants or the bounds, so for every choice of them the minimal
output is no larger than the witness of the existence form `CompressExists`
(**N0 `compressSpecT_of_exists`**, proved here).  `compressMin` is a fixed, noncomputable Lean
definition; it is not the polynomial-time procedure of integration.md §5, and no running time is
claimed (inventory node ALG-COMPUTABLE).

Everything in this file is proved.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS

namespace I5

open Finset

variable {d : ℕ}

/-! ## The existence form of the specification -/

section Defs

variable (hd : 2 ≤ d)

/-- **Accuracy of a candidate compression output** (the accuracy clauses of `CompressSpecT`):
admissible, gauge `≤ 1`, and within `η` of the input in the level-`t` live norm on `𝔗`. -/
def CompAcc {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (𝔗 : PublicTable V d) (t : ℕ) (m : MixRepT V d) (η : ℚ) (y : MixRepT V d) : Prop :=
  y.Admissible ∧ y.gauge ≤ 1 ∧
    (P.toTree hd).levelNormSq (m.eval P 𝔗 - y.eval P 𝔗) t ≤ (η : ℝ) ^ 2

/-- **`CompressSpecT` in existence form**: the same quantifiers (constants first), but an output is
only required to exist for each input. -/
def CompressExists : Prop :=
  ∀ (a CJ : ℝ) (k₀ : ℕ), 0 < a → 0 ≤ CJ →
  ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (𝔗 : PublicTable V d) (t : ℕ) (m : MixRepT V d) (η : ℚ), 0 < η → TabConst a CJ k₀ 𝔗 →
    m.Admissible → m.gauge ≤ 1 →
      ∃ y : MixRepT V d, CompAcc hd P 𝔗 t m η y ∧
        ∀ K Ns mm B : ℕ, TabBound 𝔗 K Ns mm B →
          y.size ≤ (Fintype.card V + tabW d K Ns mm B + t + ⌈η⁻¹⌉₊ + 2) ^ C

open Classical in
/-- **The minimal-size compression procedure**: an accurate output (`CompAcc`) of minimal size, if
one exists (otherwise the empty mixture).  Noncomputable (`Nat.find`, choice); `CompressSpecT` has
no cost clause. -/
noncomputable def compressMin : CompressProcT d := fun V _ _ P 𝔗 t m η =>
  if h : ∃ n : ℕ, ∃ y : MixRepT V d, CompAcc hd P 𝔗 t m η y ∧ y.size = n then
    Classical.choose (Nat.find_spec h)
  else MixRepT.zero

end Defs

section N0

variable {hd : 2 ≤ d}

open Classical in
/-- **N0 (proved): the existence form implies the specification**, with the procedure
`compressMin`.  The procedure cannot see `(a, CJ, k₀)` or the table bounds; the minimal accurate
output is no larger than the existence witness for any of them. -/
theorem compressSpecT_of_exists (h : CompressExists hd) : CompressSpecT hd (compressMin hd) := by
  intro a CJ k₀ ha hCJ
  obtain ⟨C, hC⟩ := h a CJ k₀ ha hCJ
  refine ⟨C, fun V _ _ P 𝔗 t m η hη htc hm hg => ?_⟩
  obtain ⟨y, hacc, hsz⟩ := hC V P 𝔗 t m η hη htc hm hg
  have hex : ∃ n : ℕ, ∃ y : MixRepT V d, CompAcc hd P 𝔗 t m η y ∧ y.size = n :=
    ⟨_, y, hacc, rfl⟩
  have key : CompAcc hd P 𝔗 t m η (compressMin hd V P 𝔗 t m η) ∧
      (compressMin hd V P 𝔗 t m η).size ≤ y.size := by
    unfold compressMin
    rw [dif_pos hex]
    obtain ⟨hA, hS⟩ := Classical.choose_spec (Nat.find_spec hex)
    exact ⟨hA, by rw [hS]; exact Nat.find_min' hex ⟨y, hacc, rfl⟩⟩
  exact ⟨key.1.1, key.1.2.1, fun K Ns mm B hTB => key.2.trans (hsz K Ns mm B hTB), key.1.2.2⟩

/-- **Assembly of the top reduction**: `CompressExists ⇒ ∃ procedure meeting the spec`. -/
theorem exists_compressSpecT_of_exists (h : CompressExists hd) :
    ∃ compress : CompressProcT d, CompressSpecT hd compress :=
  ⟨compressMin hd, compressSpecT_of_exists h⟩

end N0

end I5

end CritFPTAS
