import CriticalCounting.HardCore.Params
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Walks/HardCore/Rows: the Horner check rows (shared definitions)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.2
(`paper/critical-counting-walks.pdf`).  Definitions only.  The statement of (3.9) is `CheckBoundSub` in `Walks/HardCore/Check.lean`
(proved there); the proposition `CheckBound` below omits the subprobability hypothesis and is
false (see its docstring).

> **Two real polynomials.** Take the least `m ≥ 4` with `4(2/3)^m ≤ τ`. Put `J = 2m + 1` and
> `C(x) = ∑_{r=0}^m x^{2r}/(2r)!`, `S(x) = ∑_{r=0}^m x^{2r+1}/(2r+1)!`.
> **The checks.** Choose a dyadic `b₀ ∈ [0, √λ]` within `τ` of `√λ`. We want `C(q_i) b_i = b_{i−1}`
> for `1 ≤ i ≤ d` and `S(p) = b_d`. Put `x = (q_1, …, q_d, p)`. For `1 ≤ i ≤ d + 1` take
> `u_{i,0} = b_{i−1}` and `u_{i,J} = 1_{i=d+1}`. ... form for `0 ≤ j < J`
>   `E_{i,j} = u_{i,j} − x_i/(j+1) u_{i,j+1} − (b_i 1_{j even} if i ≤ d; 1_{j odd} if i = d+1)`. (3.8)
> For either `ω = µ_t, ν_t` let `m_ω` be the maximum of `‖E_{i,j}‖_{2,ω}`. Then
>   `‖p − F(q)‖_{2,ω} ≤ 2(d+1)τ + 10(d+1)J² m_ω`.                                     (3.9)

## Indexing (deviation: zero-based)

Rows are `i : Fin (d + 1)`; row `i` is the paper's row `i + 1`.  `x i` is `q_{i+1}` for `i < d`
and `p` for `i = d` (`Fin.last d`).  `b : ℕ → _` is the paper's `b_0, …, b_d`; row `i` starts at
`u i 0 = b i` and, for `i < d`, subtracts `b (i + 1)` on even `j`.  `u i J = 1_{i = last}`.
The norm is the weighted `L²` norm `l2 ω f = (∑_o ω_o f_o²)^{1/2}` on an arbitrary finite type,
so that (3.9) applies to `µ_t` and `ν_t` alike.
-/

noncomputable section

open Finset Real

namespace CriticalCounting.Walks.HardCore

/-- `C(x) = ∑_{r=0}^m x^{2r}/(2r)!`. -/
def Cpoly (m : ℕ) (x : ℝ) : ℝ := ∑ r ∈ range (m + 1), x ^ (2 * r) / ((2 * r).factorial : ℝ)

/-- `S(x) = ∑_{r=0}^m x^{2r+1}/(2r+1)!`. -/
def Spoly (m : ℕ) (x : ℝ) : ℝ :=
  ∑ r ∈ range (m + 1), x ^ (2 * r + 1) / ((2 * r + 1).factorial : ℝ)

/-- The residual `E_{i,j}` of (3.8) (zero-based rows, see the module docstring). -/
def rowRes (d : ℕ) (x : Fin (d + 1) → ℝ) (u : Fin (d + 1) → ℕ → ℝ) (b : ℕ → ℝ)
    (i : Fin (d + 1)) (j : ℕ) : ℝ :=
  u i j - x i / ((j : ℝ) + 1) * u i (j + 1) -
    if (i : ℕ) < d then (if Even j then b ((i : ℕ) + 1) else 0) else (if Even j then 0 else 1)

/-- The weighted `L²` norm on a finite type. -/
def l2 {Ω : Type*} [Fintype Ω] (ω : Ω → ℝ) (f : Ω → ℝ) : ℝ := √(∑ o, ω o * f o ^ 2)

/-- The truncation order condition of §3.2: `m ≥ 4` and `4 (2/3)^m ≤ τ`. -/
def OrderOK (m : ℕ) (τ : ℝ) : Prop := 4 ≤ m ∧ 4 * (2 / 3 : ℝ) ^ m ≤ τ

/-- **Superseded — false as stated.** This was meant as the statement of (3.9), but it omits the
paper's implicit hypothesis that the weights form a subprobability (`∑ ω ≤ 1`; the paper's `µ_t`,
`ν_t` have total mass at most one).  Without it the statement is false for every `d ≥ 2`, `m`,
`τ ≥ 0` (`CheckCounter.not_checkBound_general`).  The correct statement, with `∑ ω ≤ 1`, is
`CheckBoundSub` (`Walks/HardCore/Check.lean`), proved there as `checkBound_sub`; every consumer
uses `CheckBoundSub`.  Kept only so that the counterexample can be stated.

Original intent: for every finite weighted space `(Ω, ω)`: if the boundary values are
`u_{i,0} = b_{i−1}`, `u_{i,J} = 1_{i=d+1}`, the constant `b₀ ∈ [0, √λ]` is within `τ` of `√λ`, and
every residual `E_{i,j}` (`0 ≤ j < J`) has `‖E_{i,j}‖_{2,ω} ≤ M`, then
`‖p − F(q)‖_{2,ω} ≤ 2(d+1)τ + 10(d+1)J² M`, with `F = angF λ` (`HardCore/Params.lean`) and
`λ = λ_c(d)`. -/
def CheckBound (d m : ℕ) (τ : ℝ) : Prop :=
  ∀ {Ω : Type} [Fintype Ω] (ω : Ω → ℝ), (∀ o, 0 ≤ ω o) →
  ∀ (b₀ M : ℝ), 0 ≤ b₀ → b₀ ≤ √(lamC d) → √(lamC d) - b₀ ≤ τ →
  ∀ (x : Fin (d + 1) → Ω → ℝ) (u : Fin (d + 1) → ℕ → Ω → ℝ) (b : ℕ → Ω → ℝ),
    (∀ o, b 0 o = b₀) →
    (∀ i o, u i 0 o = b i o) →
    (∀ i o, u i (2 * m + 1) o = if i = Fin.last d then 1 else 0) →
    (∀ i, ∀ j < 2 * m + 1,
      l2 ω (fun o => rowRes d (fun k => x k o) (fun k l => u k l o) (fun k => b k o) i j) ≤ M) →
    l2 ω (fun o => x (Fin.last d) o - angF (lamC d) (fun i : Fin d => x i.castSucc o)) ≤
      2 * (d + 1) * τ + 10 * (d + 1) * (2 * m + 1) ^ 2 * M

end CriticalCounting.Walks.HardCore
