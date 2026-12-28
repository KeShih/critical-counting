import CritFPTAS.EngADefs
import CritFPTAS.AlgTSpec

/-!
# DAMP-Q: the computable damping vector `D⁺` (definitions; obligation `enga`, pilot client)

Source: `reports/simplify/computable/damp.md` §4 (HERD-RETURN: pooled (I10) with an absorbing
return state), as a **client of Engine A** (`COMPUTABLE-SIMPLIFIED.md` §1.5, §3 Step 3; damp.md
check P2: "In client mode the plain absorbing automaton already pools lengths, with error
`m/√M`"):

> One herding run per `v ∈ S`. States are darts; the first step has weight `1/(d+1)` and later
> steps `1/d`. An absorbing return state at `v`; all lengths pooled in one run.
> `M = 4n²(n+1)²`. Gram entries are a forbidden-set avoidance DP.
> `D⁺ = min{1, ⌈4(n+1)D̂ + 3/2⌉/(4(n+1))}`.
> (damp.md Theorem 9) For `v ∉ S` put `D⁺(v) = 0`.

## The automaton instance (damp.md §4.2–4.3 "This is literally (I10)")

* States `DSt V`: `dead`, `absorbed`, `dart x y` (the walk is at `y`, coming from `x`).
* Letters `Fin d`; from `dart x y`, letter `j` reads the slot `P.slots y (some x) j` (the
  non-reverse neighbours of `y`, `slot_cover`/`slot_inj`); a slot outside `S` or missing is
  `dead` (the walk lives on `H = G[S] = P.GS`); arrival at `v` is `absorbed`.
* Arrival = the new vertex (none on absorption/death); erased set of a departure = `[new vertex]`
  ("erasure: departed vertex only" in the source's convention, here recorded at its arrival; the
  start record carries `E = [u]` for the first vertex `u`), so the pair factors are
  `1{Y_j ≠ Y_i}` (vertex-simple walks).
* Unary weight `0` on a step into `dead` (dead candidates dropped, damp.md §4.3), else `1`; final
  weight `1{absorbed}`.
* Start: one record `⟨dart v u, [u], 1, 1/(d+1)⟩` per `H`-neighbour `u` of `v`.
* Horizon `n − 1` letters (cycles through `v` have length `≤ |S| ≤ n`).

## The order of the neighbours (Q5; damp check P3)

`DampProcT` is polymorphic over `V` with no order. The neighbours of `v` are listed from one
neighbour `x0`: `x0` followed by the slots `P.slots v (some x0) j` in `S` (`nbrList`). The engine
is run for **every** neighbour `x0` and the minimum of the estimates is rounded (`dampHat`); every
run satisfies the same error bound, so the minimum does too. This needs no change of any type and
no enumeration of `V` (cost: a factor `≤ d + 1`).

Deviation from damp.md §4.3: the standalone simplifications (scalar accumulator, explicit pool
weights) are replaced by the generic engine's absorbing state, as damp check P2 prescribes for
client mode. The error is `(n−1)/√M` (Theorem 8's bound).
-/

namespace CritFPTAS.DampQ

open CritFPTAS.EngA

/-- The states of the DAMP automaton. -/
inductive DSt (V : Type) where
  | dead : DSt V
  | absorbed : DSt V
  | dart : V → V → DSt V
  deriving DecidableEq

/-- `DSt V ≃ Option (Option (V × V))`. -/
def DSt.equivOpt (V : Type) : DSt V ≃ Option (Option (V × V)) where
  toFun
    | .dead => none
    | .absorbed => some none
    | .dart x y => some (some (x, y))
  invFun
    | none => .dead
    | some none => .absorbed
    | some (some (x, y)) => .dart x y
  left_inv := by intro s; cases s <;> rfl
  right_inv := by intro o; rcases o with _ | _ | ⟨x, y⟩ <;> rfl

instance (V : Type) [Fintype V] : Fintype (DSt V) := Fintype.ofEquiv _ (DSt.equivOpt V).symm

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- The DAMP transitions (target `v`). -/
def dNext (P : DirectedProblem V d) (v : V) : DSt V → Fin d → DSt V
  | .dart x y, ℓ =>
    match P.slots y (some x) ℓ with
    | none => .dead
    | some z => if z ∈ P.S then (if z = v then .absorbed else .dart y z) else .dead
  | .dead, _ => .dead
  | .absorbed, _ => .absorbed

/-- The DAMP arrivals: the new vertex, none on death or absorption. -/
def dArr (P : DirectedProblem V d) (v : V) : DSt V → Fin d → Option V
  | .dart x y, ℓ =>
    match P.slots y (some x) ℓ with
    | none => none
    | some z => if z ∈ P.S then (if z = v then none else some z) else none
  | .dead, _ => none
  | .absorbed, _ => none

/-- The DAMP erased sets: the new vertex. -/
def dErs (P : DirectedProblem V d) (v : V) (u : DSt V) (ℓ : Fin d) : List V :=
  match dArr P v u ℓ with
  | none => []
  | some z => [z]

/-- The DAMP unary weights: `0` on a step into `dead`, else `1`. -/
def dWt (P : DirectedProblem V d) (v : V) (_j : ℕ) (u : DSt V) (ℓ : Fin d) : ℚ :=
  match dNext P v u ℓ with
  | .dead => 0
  | _ => 1

/-- The DAMP final weight `1{absorbed}`. -/
def dFin : DSt V → ℚ
  | .absorbed => 1
  | _ => 0

/-- **The DAMP automaton instance** for the target vertex `v` and size bound `n`. -/
def dampInst (P : DirectedProblem V d) (n : ℕ) (v : V) : Inst (DSt V) V :=
  ⟨d, n - 1, dNext P v, dArr P v, dErs P v, dWt P v, dFin⟩

/-- The slot `j` of `v` after `x0`, if it lies in `S`. -/
def nbrBlock (P : DirectedProblem V d) (v x0 : V) (j : Fin d) : List V :=
  match P.slots v (some x0) j with
  | none => []
  | some z => if z ∈ P.S then [z] else []

/-- The `H`-neighbours of `v`, listed from the neighbour `x0`: `x0`, then the slots
`P.slots v (some x0) j` lying in `S`. -/
def nbrList (P : DirectedProblem V d) (v x0 : V) : List V :=
  x0 :: (List.finRange d).flatMap (nbrBlock P v x0)

/-- The start records: first step to each neighbour with weight `1/(d+1)`. -/
def dampStart (P : DirectedProblem V d) (v x0 : V) : List (Rec (DSt V) V) :=
  (nbrList P v x0).map fun u => ⟨.dart v u, [u], 1, 1 / ((d : ℚ) + 1)⟩

/-- The herding size `M = 4n²(n+1)²` (damp.md §4.3, Theorem 9). -/
def dampM (n : ℕ) : ℕ := 4 * n ^ 2 * (n + 1) ^ 2

/-- The estimate `D̂(v) = ((d+1)/(2d)) · X̂(v)` from the run listed from `x0`. -/
def dampHatX (P : DirectedProblem V d) (n : ℕ) (v x0 : V) : ℚ :=
  ((d : ℚ) + 1) / (2 * d) * engA (dampInst P n v) (dampM n) (dampStart P v x0)

/-- The `H`-neighbourhood of `v` (a computable finset). -/
def nbrs (P : DirectedProblem V d) (v : V) : Finset V :=
  Finset.univ.filter (P.GS.Adj v)

/-- The estimate `D̂(v)`: the minimum over the listings (`0` if `v` has no `H`-neighbour). -/
def dampHat (P : DirectedProblem V d) (n : ℕ) (v : V) : ℚ :=
  if h : (nbrs P v).Nonempty then (nbrs P v).inf' h (dampHatX P n v) else 0

/-- **The rounding** of damp.md Theorem 9: `min{1, ⌈4(n+1)x + 3/2⌉/(4(n+1))}`. -/
def dampRoundUp (n : ℕ) (x : ℚ) : ℚ :=
  min 1 ((⌈4 * ((n : ℚ) + 1) * x + 3 / 2⌉₊ : ℚ) / (4 * ((n : ℚ) + 1)))

/-- **DAMP-Q: the computable damping procedure.** `D⁺(v) = 0` if `v` has no `H`-neighbour
(then `cycleSum = 0`; this covers `v ∉ S`), else the rounding of `D̂(v)`. -/
def dampQ : DampProcT d := fun _ _ _ P n v =>
  if (nbrs P v).Nonempty then dampRoundUp n (dampHat P n v) else 0

end CritFPTAS.DampQ
