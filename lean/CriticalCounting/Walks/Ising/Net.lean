import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Walks/Ising/Net: the turn network and the first-hit recursion (shared definitions)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §2
(`paper/critical-counting-walks.pdf`).  This file only fixes **definitions** shared by the lanes
of the Walks formalization; it proves the unfolding lemmas and nothing else.

> **The walk.** A dart is an oriented edge. ... On nonreversing turns use
> `Q_ab = w_b h_b / h_a` (2.1). Kill with the remaining probability. ...
> **The first hit.** On entering by `a`, let `S` be a frozen set containing the tail of `a`.
> ... Let `F_a(S)` be the vector of expected exit weights by dart. ... Write `U_ab(S)` for the
> continuation starting with the chosen departure `b` at `v = head(a)`, excluding the factor `r_a`.
> Put `S + v = S ∪ {v}` and let `P_S` keep the exit darts into `S`.
>   `F_a(S) = r_a e_a` if `v ∈ S`, `F_a(S) = r_a ∑_b Q_ab U_ab(S)` if `v ∉ S`,          (2.3)
>   `U_ab(S) = P_S F_b(S+v) − Q_cb [F_b(S+v)]_c U_ab(S)`  (`v ∉ S`).                     (2.4)
> The last term is zero if the third edge is missing.

## Conventions and deviations

* `TurnNet V D 𝕜`: vertices `V`, darts `D` with `head`/`tail`, turn weights `Q a b` (arrive by `a`,
  depart by `b`) and dart factors `r`, with scalars in `𝕜` (`ℚ` for the algorithm, `ℝ` for the
  analysis; `TurnNet.map` casts).  The abstract analysis only uses the axioms in `TurnNet.Valid`.
* **Solved form.** The recursion is defined by well-founded recursion on the number of vertices
  outside the frozen set, with (2.4) already solved:
  `U_ab(S) = (1 − z ∑_{c ≠ a} Q_cb [F_b(S+v)]_c)⁻¹ · P_S F_b(S+v)`.
  The paper's `F, U` are `firstHit N N.r (-1)` (`TurnNet.F`, `TurnNet.U`).  The parameters `ρ`
  (dart factor) and `z` (retry factor) give in addition the unsigned walk (`ρ = 1, z = 1`,
  `TurnNet.Fp`), whose `c`-coordinates define the retry probability `p_ab(S)` of §2.2
  (`TurnNet.retry`), and its generating-function versions used for Lemma 2.2.
* **The retry sum.** The paper writes the single third-edge dart `c`.  We sum over all darts
  `c ≠ a`.  This is the same quantity: `Q_cb = 0` unless `head c = v`, the reverse of `b` is a
  reversing turn (`Q = 0` in the port network), and `c = a` is excluded explicitly.  (For the
  exact recursion `[F_b(S+v)]_a = 0` anyway when `tail a ∈ S`; excluding it makes the algorithm's
  splice and the contraction bound independent of that support fact.)
* When the divisor vanishes, Lean's `0⁻¹ = 0` makes `U = 0`; the analysis shows the divisor is
  positive whenever it matters.
-/

noncomputable section

open Finset

namespace CriticalCounting.Walks.Ising

/-- A finite turn network: vertices `V`, darts `D` with heads and tails, turn weights
`Q a b` from the arrival dart `a` to the departure dart `b`, and dart factors `r`. -/
structure TurnNet (V D 𝕜 : Type*) where
  /-- Head of a dart. -/
  head : D → V
  /-- Tail of a dart. -/
  tail : D → V
  /-- Turn weight `Q_ab`. -/
  Q : D → D → 𝕜
  /-- Dart factor `r_a = t_a / w_a`. -/
  r : D → 𝕜

namespace TurnNet

variable {V D 𝕜 : Type*}

/-- Apply a map to the scalars (e.g. the cast `ℚ → ℝ`). -/
def map {𝕜' : Type*} (N : TurnNet V D 𝕜) (f : 𝕜 → 𝕜') : TurnNet V D 𝕜' :=
  ⟨N.head, N.tail, fun a b => f (N.Q a b), fun a => f (N.r a)⟩

@[simp] lemma map_head {𝕜' : Type*} (N : TurnNet V D 𝕜) (f : 𝕜 → 𝕜') : (N.map f).head = N.head :=
  rfl
@[simp] lemma map_tail {𝕜' : Type*} (N : TurnNet V D 𝕜) (f : 𝕜 → 𝕜') : (N.map f).tail = N.tail :=
  rfl
@[simp] lemma map_Q {𝕜' : Type*} (N : TurnNet V D 𝕜) (f : 𝕜 → 𝕜') (a b : D) :
    (N.map f).Q a b = f (N.Q a b) := rfl
@[simp] lemma map_r {𝕜' : Type*} (N : TurnNet V D 𝕜) (f : 𝕜 → 𝕜') (a : D) :
    (N.map f).r a = f (N.r a) := rfl

/-- The axioms of §2 used by the abstract analysis.

* `Q_support`: a turn has positive weight only if it continues at the head of the arrival dart.
* `row_le`: row sums at most one (the rest is killing).
* `r_abs`: `|r_a| ≤ 1` (`r = t/w` with `|t_e| ≤ 1/d` on external and `t = w = 1` on internal darts).
* `retry_le`: "In particular `Q_cb ≤ 1 − 1/d`": for a turn `a → b` of positive weight, every other
  arrival `c ≠ a` at the same vertex turns into `b` with weight at most `1 − 1/d` (in the port
  network the reverse of `a` is an alternative of weight at least `1/d`, or `c` is the reverse of
  `b` and `Q_cb = 0`). -/
structure Valid [Fintype D] (N : TurnNet V D ℝ) (d : ℕ) : Prop where
  two_le : 2 ≤ d
  noLoop : ∀ a, N.tail a ≠ N.head a
  Q_nonneg : ∀ a b, 0 ≤ N.Q a b
  Q_support : ∀ a b, N.Q a b ≠ 0 → N.tail b = N.head a
  row_le : ∀ a, ∑ b, N.Q a b ≤ 1
  r_abs : ∀ a, |N.r a| ≤ 1
  retry_le : ∀ a b c, N.Q a b ≠ 0 → N.head c = N.head a → c ≠ a → N.Q c b ≤ 1 - 1 / (d : ℝ)

variable [DecidableEq V] [Fintype D] [DecidableEq D]

/-- `P_S`: keep the coordinates of the darts whose head lies in `S`. -/
def projS (N : TurnNet V D ℝ) (S : Finset V) (f : D → ℝ) : D → ℝ :=
  fun e => if N.head e ∈ S then f e else 0

/-- The first-hit vector with dart factor `ρ` and retry factor `z`, by recursion on the number of
vertices outside the frozen set `S`:
`firstHit S a = ρ_a e_a` if `head a ∈ S`, and otherwise
`ρ_a ∑_b Q_ab (1 − z ∑_{c ≠ a} Q_cb [F_b(S+v)]_c)⁻¹ P_S F_b(S+v)` with `v = head a`,
`F_b(S+v) = firstHit (S+v) b`. -/
def firstHit [Fintype V] (N : TurnNet V D ℝ) (ρ : D → ℝ) (z : ℝ) (S : Finset V) (a : D) :
    D → ℝ :=
  if h : N.head a ∈ S then ρ a • Pi.single a 1
  else ρ a • ∑ b, N.Q a b •
    ((1 - z * ∑ c ∈ univ.erase a,
        N.Q c b * firstHit N ρ z (insert (N.head a) S) b c)⁻¹ •
      N.projS S (firstHit N ρ z (insert (N.head a) S) b))
termination_by Fintype.card V - S.card
decreasing_by
  all_goals
    have h1 : (insert (N.head a) S).card = S.card + 1 := card_insert_of_notMem h
    have h2 : (insert (N.head a) S).card ≤ Fintype.card V := card_le_univ _
    omega

variable [Fintype V]

/-- The continuation `U_ab(S)` (excluding the factor `ρ_a`), in solved form. -/
def cont (N : TurnNet V D ℝ) (ρ : D → ℝ) (z : ℝ) (S : Finset V) (a b : D) : D → ℝ :=
  (1 - z * ∑ c ∈ univ.erase a, N.Q c b * N.firstHit ρ z (insert (N.head a) S) b c)⁻¹ •
    N.projS S (N.firstHit ρ z (insert (N.head a) S) b)

/-- Unfolding (2.3). -/
theorem firstHit_eq (N : TurnNet V D ℝ) (ρ : D → ℝ) (z : ℝ) (S : Finset V) (a : D) :
    N.firstHit ρ z S a =
      if N.head a ∈ S then ρ a • Pi.single a 1 else ρ a • ∑ b, N.Q a b • N.cont ρ z S a b := by
  rw [firstHit.eq_1]
  split_ifs <;> rfl

theorem firstHit_of_mem (N : TurnNet V D ℝ) (ρ : D → ℝ) (z : ℝ) {S : Finset V} {a : D}
    (h : N.head a ∈ S) : N.firstHit ρ z S a = ρ a • Pi.single a 1 := by
  rw [firstHit_eq, if_pos h]

theorem firstHit_of_notMem (N : TurnNet V D ℝ) (ρ : D → ℝ) (z : ℝ) {S : Finset V} {a : D}
    (h : N.head a ∉ S) : N.firstHit ρ z S a = ρ a • ∑ b, N.Q a b • N.cont ρ z S a b := by
  rw [firstHit_eq, if_neg h]

/-- (2.4) in fixed-point form: `U = P_S F_b(S+v) + z (∑_{c≠a} Q_cb [F_b(S+v)]_c) U` whenever the
divisor is nonzero (the paper's signed case is `z = -1`). -/
theorem cont_fixed (N : TurnNet V D ℝ) (ρ : D → ℝ) (z : ℝ) (S : Finset V) (a b : D)
    (hdiv : 1 - z * ∑ c ∈ univ.erase a, N.Q c b * N.firstHit ρ z (insert (N.head a) S) b c ≠ 0) :
    N.cont ρ z S a b = N.projS S (N.firstHit ρ z (insert (N.head a) S) b) +
      (z * ∑ c ∈ univ.erase a, N.Q c b * N.firstHit ρ z (insert (N.head a) S) b c) •
        N.cont ρ z S a b := by
  set s := ∑ c ∈ univ.erase a, N.Q c b * N.firstHit ρ z (insert (N.head a) S) b c
  set P := N.projS S (N.firstHit ρ z (insert (N.head a) S) b)
  have hc : N.cont ρ z S a b = (1 - z * s)⁻¹ • P := rfl
  rw [hc, smul_smul]
  have key : z * s * (1 - z * s)⁻¹ = (1 - z * s)⁻¹ - 1 := by
    field_simp
    ring
  rw [key, sub_smul, one_smul]
  abel

/-- The paper's signed first-hit vector `F_a(S)` (dart factor `r`, retry sign `−1`). -/
def F (N : TurnNet V D ℝ) (S : Finset V) (a : D) : D → ℝ := N.firstHit N.r (-1) S a

/-- The paper's continuation `U_ab(S)`. -/
def U (N : TurnNet V D ℝ) (S : Finset V) (a b : D) : D → ℝ := N.cont N.r (-1) S a b

/-- The unsigned first-hit probabilities ("the stack walk without signs or `r` factors"). -/
def Fp (N : TurnNet V D ℝ) (S : Finset V) (a : D) : D → ℝ := N.firstHit (fun _ => 1) 1 S a

/-- The retry probability `p_ab(S)` of §2.2: starting on `b`, return to `v = head a` on a dart
`c ≠ a` before hitting `S` and choose `b` again. -/
def retry (N : TurnNet V D ℝ) (S : Finset V) (a b : D) : ℝ :=
  ∑ c ∈ univ.erase a, N.Q c b * N.Fp (insert (N.head a) S) b c

/-- The insertion ratio (2.5): `1 + Q_{c₀b₀} [F_{b₀}({x})]_{c₀}`. -/
def ratio (N : TurnNet V D ℝ) (x : V) (c₀ b₀ : D) : ℝ := 1 + N.Q c₀ b₀ * N.F {x} b₀ c₀

/-- The departure moment of Lemma 2.2 with exponent `q`:
`moment q h S a = ∑ over raw prefixes of `h` turns from `a` with distinct new vertices of
`∏ Q · ∏ (1 − p_i)^{-q}`, where `p_i` is the retry probability at the `i`th turn with the
preceding vertices frozen.  The departure at the last vertex is included; its head is not required
to be new. -/
def moment (N : TurnNet V D ℝ) (q : ℝ) : ℕ → Finset V → D → ℝ
  | 0, _, _ => 1
  | h + 1, S, a =>
    if N.head a ∈ S then 0
    else ∑ b, N.Q a b * (1 - N.retry S a b) ^ (-q) * moment N q h (insert (N.head a) S) b

/-- Auxiliary for `setLaw`: run `k` more raw turns from the current dart `a`, adding each head. -/
def setLawAux (N : TurnNet V D ℝ) : ℕ → D → Finset V → Finset V → ℝ
  | 0, _, S => fun S' => if S' = S then 1 else 0
  | k + 1, a, S => fun S' => ∑ b, N.Q a b * setLawAux N k b (insert (N.head b) S) S'

/-- The law `µ_h` of §2.1 ("Compression"): the set consisting of `x` and the first `h − 1`
arrivals of the raw `Q`-walk starting on `b₀` (whose head is the first arrival).  Repeats are
allowed and only surviving prefixes are kept, without renormalizing.  `setLaw x b₀ 0 = 0`. -/
def setLaw (N : TurnNet V D ℝ) (x : V) (b₀ : D) : ℕ → Finset V → ℝ
  | 0 => fun _ => 0
  | 1 => fun S => if S = {x} then 1 else 0
  | h + 2 => N.setLawAux h b₀ {x, N.head b₀}

/-! ### The interface between the table of lists and the error analysis -/

/-- The `ℓ¹` norm on dart vectors. -/
def l1 (f : D → ℝ) : ℝ := ∑ e, |f e|

/-- The fixed point `U*_ab(S)` of (2.4) with a supplied approximation `Fh` held fixed as input:
`U* = P_S Fh_b(S+v) − (∑_{c≠a} Q_cb [Fh_b(S+v)]_c) U*`, solved. -/
def contStar (N : TurnNet V D ℝ) (Fh : Finset V → D → D → ℝ) (S : Finset V) (a b : D) : D → ℝ :=
  (1 + ∑ c ∈ univ.erase a, N.Q c b * Fh (insert (N.head a) S) b c)⁻¹ •
    N.projS S (Fh (insert (N.head a) S) b)

/-- Step 3 of §2.1: the approximation `Fh` is assembled exactly from continuation approximations
`Uh` (prepending `(a,+1)` gives the exact answer `r_a e_a` when `head a ∈ S`). -/
def Assembled (N : TurnNet V D ℝ) (Fh : Finset V → D → D → ℝ)
    (Uh : Finset V → D → D → D → ℝ) : Prop :=
  ∀ S a, Fh S a =
    if N.head a ∈ S then N.r a • Pi.single a 1 else N.r a • ∑ b, N.Q a b • Uh S a b

/-- The local error `δ_ab(S) = ‖Û_ab(S) − U*_ab(S)‖₁` of (2.6). -/
def localErr (N : TurnNet V D ℝ) (Fh : Finset V → D → D → ℝ) (Uh : Finset V → D → D → D → ℝ)
    (S : Finset V) (a b : D) : ℝ :=
  l1 (Uh S a b - N.contStar Fh S a b)

/-- The sets on which (2.6) is asserted at level `h`: `|S| = h`, predecessor in `S`, `v ∉ S`. -/
def Indicated (N : TurnNet V D ℝ) (h : ℕ) (S : Finset V) (a : D) : Prop :=
  S.card = h ∧ N.tail a ∈ S ∧ N.head a ∉ S

/-- The number `A` of possible turns. -/
def turnCount (N : TurnNet V D ℝ) : ℕ := (univ.filter fun p : D × D => N.Q p.1 p.2 ≠ 0).card

end TurnNet

end CriticalCounting.Walks.Ising
