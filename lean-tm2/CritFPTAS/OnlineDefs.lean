import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic

/-!
# The online revelation process of Lemma 2 (`intersection.md` §2)

Definitions moved verbatim from `CritFPTAS.IntersectionBound` (same namespace), so that the files
proving Lemma 2 can import them while `IntersectionBound` imports those files.
-/

namespace CritFPTAS.IntersectionBound

/-- An adaptive strategy: at step `j`, given the matrix revealed so far (entries with both indices
`< j`), it stops (`none`) or returns the new column on the previous indices, whether the step is
exceptional (declared before the bit), and the diagonal value used at an exceptional step. -/
def Strategy := ℕ → (ℕ → ℕ → ZMod 2) → Option ((ℕ → ZMod 2) × Bool × ZMod 2)

/-- The process on the coins `ω`: after `j` steps, `none` if it has stopped, otherwise the
revealed matrix and the number of exceptional steps. At an ordinary step the diagonal entry is the
fresh coin `ω j`. -/
def runOnline (σ : Strategy) (ω : ℕ → Bool) : ℕ → Option ((ℕ → ℕ → ZMod 2) × ℕ)
  | 0 => some (fun _ _ => 0, 0)
  | j + 1 =>
    match runOnline σ ω j with
    | none => none
    | some (A, ex) =>
      match σ j A with
      | none => none
      | some (col, exc, val) =>
        some (fun a b =>
          if a = j ∧ b = j then (if exc then val else (if ω j then 1 else 0))
          else if a = j ∧ b < j then col b
          else if b = j ∧ a < j then col a
          else A a b, ex + if exc then 1 else 0)

/-- The `k × k` matrix revealed. -/
def toMat (A : ℕ → ℕ → ZMod 2) (k : ℕ) : Matrix (Fin k) (Fin k) (ZMod 2) := fun i j => A i j

/-- The coins of a vector `ω : Fin k → Bool`, padded with `false`. -/
def pad {k : ℕ} (ω : Fin k → Bool) : ℕ → Bool := fun j => if h : j < k then ω ⟨j, h⟩ else false

end CritFPTAS.IntersectionBound
