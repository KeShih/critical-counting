import CritFPTAS.AlgTSpec
import CriticalCounting.Walks.SolveCost
import CriticalCounting.Walks.Cost.HCPoly

/-!
# K-LA: the exact rational linear-algebra kit (pure definitions)

Obligation `klakit` (computable layer, Step 2), specification
`reports/simplify/COMPUTABLE-SIMPLIFIED.md` §2 (rows K-LDL, K-CERT, K-SQRT, K-PROJ, K-EVAL) and
§3 Step 2:

> `ldlQ`, with `ldlQ_sound` (`S = LDLᵀ`, `D ≥ 0` ⇒ PSD), `ldlQ_complete_psd`, `ldlQ_witness`
> (`xᵀSx < 0`) and `ldlQ_bits` (Bareiss). `solveQ` reusing `solveM`/`solve_grid`. `projRankOne`.
> `sqrtLo`/`sqrtHi` (from `lowerSqrt`). `contrCertOfLDL`; `shrinkRound`. `valQ`, `valQ_cast`.

Design log: `formalization/reports/KLA-design.md`.  Every definition here is computable (guard G1),
uses no `Classical`, and is the value of the TimeM mirror of the same name with suffix `M`
(`KLAMirror.lean`, value theorems `xM_val`).  The pure definitions follow the mirrors' evaluation
order operation by operation (e.g. `0 - a` for a negation, `a + a` for `2a`), so that every value
theorem is an unfolding.

## Contents

* **K-LDL** `ldlQ n S : LDLRes n` — exact symmetric Gaussian elimination with the zero-pivot rule
  (old `Walks.Solve.schur` on a positive pivot; a zero pivot with a zero row is skipped; a zero
  pivot with a nonzero row, or a negative pivot, stops with a negative direction).  Output either
  `psd L D` (`S = L·diag D·Lᵀ`, `L` unit lower triangular, `D ≥ 0`) or `neg x` (`xᵀSx < 0`).
* **solve / inverse** `solveQ = Walks.Solve.solve` (reused verbatim), `invQ` (columns by `solveQ`).
* **K-PROJ** `projRankOne Q b = Q − b bᵀ/(bᵀb)`.
* **K-SQRT** `sqrtLo = lowerSqrt`, `sqrtHi = lowerSqrt + τ`, `sqrtLoRel`, `sqrtHiRel` (relative
  tolerance; `sqrtHiRel` added in v1, statement review P6).
* **K-CERT** `gramDefect A = 1 − AᵀA`, `contrCertOfLDL A` (a `ContrCert` from `ldlQ`),
  `shrinkRound γ N A = ⌊(1−γ)A·N⌋/N`.
* **K-EVAL** `coreQ`, `aggQ`, `valQ` (rational `ObjRepT.valT` on rational data), `valRepQ`
  (rational `ObjRepT.valRep`).
-/

namespace CritFPTAS.KLA

open Matrix

/-! ## K-LDL: exact `LDLᵀ` with the zero-pivot rule -/

/-- The result of the exact `LDLᵀ` decomposition: factors `(L, D)`, or a negative direction. -/
inductive LDLRes (n : ℕ) : Type where
  /-- factors: `S = L · diag D · Lᵀ` -/
  | psd (L : Matrix (Fin n) (Fin n) ℚ) (D : Fin n → ℚ) : LDLRes n
  /-- a negative direction: `xᵀ S x < 0` -/
  | neg (x : Fin n → ℚ) : LDLRes n

namespace LDLRes

/-- Did the decomposition succeed? -/
def isPsd {n : ℕ} : LDLRes n → Bool
  | psd _ _ => true
  | neg _ => false

/-- Every rational of the output satisfies `P` (used for the bit bounds). -/
def AllQ {n : ℕ} (P : ℚ → Prop) : LDLRes n → Prop
  | psd L D => (∀ i j, P (L i j)) ∧ ∀ i, P (D i)
  | neg x => ∀ i, P (x i)

end LDLRes

/-- Border a unit lower-triangular factor: row `0` is `(1, 0, …, 0)`, row `i+1` is `(m i, L i)`. -/
def consL {n : ℕ} (m : Fin n → ℚ) (L : Matrix (Fin n) (Fin n) ℚ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
  (Fin.cons (Fin.cons 1 (fun _ => 0) : Fin (n + 1) → ℚ)
    (fun i => (Fin.cons (m i) (L i) : Fin (n + 1) → ℚ)) : Fin (n + 1) → Fin (n + 1) → ℚ)

/-- The two-coordinate negative direction at a zero pivot with `a = S 0 (j+1) ≠ 0`
(remote `H/LdlZeroWitness.ldlZeroWitness`): `x = (−c/(2a) − a) e₀ + e_{j+1}`, `c = S(j+1)(j+1)`,
so that `xᵀSx = −2a²` for symmetric `S`. -/
def zeroWit {n : ℕ} (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) (j : Fin n) : Fin (n + 1) → ℚ :=
  Fin.cons ((0 - S j.succ j.succ / (S 0 j.succ + S 0 j.succ)) - S 0 j.succ)
    (fun i : Fin n => if (i : ℕ) = j then 1 else 0)

/-- **Exact rational `LDLᵀ` with the zero-pivot rule.**  On the leading entry `p = S 0 0`:
* `p < 0`: stop with `x = e₀`;
* `p = 0` and some `S 0 (j+1) ≠ 0` (least such `j`): stop with `zeroWit S j`;
* `p = 0` and the leading row is zero: skip (pivot `0`, multipliers `0`), recurse on `S[1:,1:]`;
* `p > 0`: recurse on the Schur complement `Walks.Solve.schur S`; factors are bordered by the
  multipliers `S(i+1)0/p` and the pivot `p`; a negative direction `x'` of the Schur complement lifts
  to `(−(Σ_l S0(l+1) x'_l)/p, x')`. -/
def ldlQ : (n : ℕ) → Matrix (Fin n) (Fin n) ℚ → LDLRes n
  | 0, _ => .psd 0 0
  | n + 1, S =>
    if S 0 0 < 0 then .neg (Fin.cons 1 (fun _ => 0))
    else if S 0 0 = 0 then
      match (List.finRange n).find? (fun j => !decide (S 0 j.succ = 0)) with
      | some j => .neg (zeroWit S j)
      | none =>
        match ldlQ n (S.submatrix Fin.succ Fin.succ) with
        | .psd L D => .psd (consL (fun _ => 0) L) (Fin.cons 0 D)
        | .neg x => .neg (Fin.cons 0 x)
    else
      match ldlQ n (CriticalCounting.Walks.Solve.schur S) with
      | .psd L D => .psd (consL (fun i => S i.succ 0 / S 0 0) L) (Fin.cons (S 0 0) D)
      | .neg x => .neg (Fin.cons ((0 - ∑ l, S 0 l.succ * x l) / S 0 0) x)

/-! ## Solve and inverse (reused `Walks.Solve.solve`) -/

/-- Exact Gaussian elimination with zero-pivot skipping: the previous project's
`Walks.Solve.solve`, verbatim. -/
def solveQ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) (y : Fin n → ℚ) : Fin n → ℚ :=
  CriticalCounting.Walks.Solve.solve n A y

/-- The `j`-th unit vector (in the mirror's evaluation form). -/
def unitQ (n : ℕ) (j : Fin n) : Fin n → ℚ := fun k => if (k : ℕ) = j then 1 else 0

/-- The inverse, column by column: column `j` is `solveQ A e_j`. -/
def invQ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => solveQ n A (unitQ n j) i

/-! ## K-PROJ: rank-one projector update -/

/-- `Q − b bᵀ / (bᵀ b)` (exact rational). -/
def projRankOne {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℚ) (b : Fin n → ℚ) :
    Matrix (Fin n) (Fin n) ℚ :=
  fun i j => Q i j - b i * b j / (∑ k, b k * b k)

/-! ## K-SQRT: rational square-root brackets (from the old `lowerSqrt`) -/

open CriticalCounting.Walks.HardCore.Arith (lowerSqrt)

/-- Lower bracket: `0 ≤ sqrtLo x τ ≤ √x`, `√x − sqrtLo x τ ≤ τ` (old `lowerSqrt`). -/
def sqrtLo (x τ : ℚ) : ℚ := lowerSqrt x τ

/-- Upper bracket: `√x ≤ sqrtHi x τ = sqrtLo x τ + τ`. -/
def sqrtHi (x τ : ℚ) : ℚ := lowerSqrt x τ + τ

/-- Lower bracket with relative tolerance: `(1 − τ) x ≤ (sqrtLoRel x τ)² ≤ x` for `x > 0`,
`0 < τ ≤ 1` (absolute tolerance `(τ/2)·x/(x+1) ≤ (τ/2)√x`). -/
def sqrtLoRel (x τ : ℚ) : ℚ := lowerSqrt x (τ / 2 * x / (x + 1))

/-- Upper bracket with relative tolerance (v1, statement review P6; learner.md Lemma 13 "upper
brackets" `Δ ≤ s² ≤ Δ/(1−τ)`): `x ≤ (sqrtHiRel x τ)²` and `(1 − τ)(sqrtHiRel x τ)² ≤ x` for
`x > 0`, `0 < τ ≤ 1` (the same absolute tolerance `(τ/2)·x/(x+1)` as `sqrtLoRel`). -/
def sqrtHiRel (x τ : ℚ) : ℚ := sqrtHi x (τ / 2 * x / (x + 1))

/-! ## K-CERT: contraction certificates from `ldlQ`, shrink-and-round -/

/-- `1 − AᵀA`, entrywise in the mirror's evaluation form. -/
def gramDefect {r : ℕ} (A : Matrix (Fin r) (Fin r) ℚ) : Matrix (Fin r) (Fin r) ℚ :=
  fun i j => if (i : ℕ) = j then 1 - ∑ k, A k i * A k j else 0 - ∑ k, A k i * A k j

/-- **A contraction certificate from the exact `LDLᵀ` of `1 − AᵀA`** (learner.md Lemma 10):
if `1 − AᵀA = L·diag D·Lᵀ` then `ContrCert A Lᵀ D`; `none` if `ldlQ` finds a negative direction
(then `A` is not a contraction). -/
def contrCertOfLDL {r : ℕ} (A : Matrix (Fin r) (Fin r) ℚ) :
    Option (Matrix (Fin r) (Fin r) ℚ × (Fin r → ℚ)) :=
  match ldlQ r (gramDefect A) with
  | .psd L D => some (Lᵀ, D)
  | .neg _ => none

/-- **Shrink and round** (learner.md T3, compress.md §4.7 R2): `⌊(1−γ) A_{ij} · N⌋ / N`. -/
def shrinkRound {r : ℕ} (γ : ℚ) (N : ℕ) (A : Matrix (Fin r) (Fin r) ℚ) :
    Matrix (Fin r) (Fin r) ℚ :=
  fun i j => ((⌊(1 - γ) * A i j * N⌋ : ℤ) : ℚ) / (N : ℚ)

/-! ## K-EVAL: rational evaluation of layered objectives -/

section Eval

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- The rational core of entry `i` at layer `j` (`ObjRepT.cores` before the cast). -/
def coreQ (o : ObjRepT V d) (j : ℕ) (i : Fin o.ent.length) : Matrix (Fin o.r) (Fin o.r) ℚ :=
  fun p q => if (o.ent.get i).1.1 = j then (o.ent.get i).2 p q else 0

/-- Rational aggregate vectors (`GramSDP.agg` on rational data): `X_0[p] = f_p u`,
`X_{j+1}[p] = Σ_i Σ_q core_j(i)_{pq} · A_i X_j[q]`, where `A_i` is the matrix of entry `i`'s key. -/
def aggQ (o : ObjRepT V d) {w : ℕ} (A : Fin o.ent.length → Matrix (Fin w) (Fin w) ℚ)
    (u : Fin w → ℚ) : ℕ → Fin o.r → Fin w → ℚ
  | 0, p => fun k => o.f p * u k
  | j + 1, p => fun k => ∑ i, ∑ q, coreQ o j i p q * (A i *ᵥ aggQ o A u j q) k

/-- **The rational value of a layered objective** on rational data of width `w`
(`ObjRepT.valT` before the cast): `⟨v, Σ_p e_p X_t[p]⟩`. -/
def valQ (o : ObjRepT V d) (t : ℕ) {w : ℕ} (A : Fin o.ent.length → Matrix (Fin w) (Fin w) ℚ)
    (u v : Fin w → ℚ) : ℚ :=
  ∑ k, v k * ∑ p, o.e p * aggQ o A u t p k

/-- The entry-indexed matrices of a rational product `c` against the objective `o`. -/
def entMats (o : ObjRepT V d) (c : CPRepT V d) : Fin o.ent.length → Matrix (Fin c.r) (Fin c.r) ℚ :=
  fun i => c.mat (o.ent.get i).1

/-- **The rational value of a mixture** (`ObjRepT.valRep` before the cast). -/
def valRepQ (o : ObjRepT V d) (t : ℕ) (y : MixRepT V d) : ℚ :=
  ∑ j, y.coef j * valQ o t (entMats o (y.comp j)) (y.comp j).u (y.comp j).v

end Eval

end CritFPTAS.KLA
