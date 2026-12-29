import CritFPTAS.IntegT14Nodes

/-!
# (I14) on public tables — the frozen statement, proved

The statement `continuation_vector_decomp_T` was frozen in `IntegT14.lean` before any proof. It is
moved here verbatim, downstream of the proof DAG (`IntegT14Nodes.lean` and its helpers), and proved
by `continuation_vector_decomp_T_of_nodes`, whose type is the same (rfl- and pp.all-checked).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS

namespace I14

open Finset
open scoped RealInnerProductSpace

variable {d : ℕ}

/-- **(I14) on public tables — FROZEN STATEMENT** (`proof/integration.md` §2, lines 44–50 and
52–77; GAPS.md P16).

Source: "For every fixed `0<θ<1`, there is an approximation in live prefix `L²` at this dart of
error `ε`, `b(P) ≃ ∑_{S⊆D(P)} a_S`, `∑_S θ^{-|S|}‖a_S‖² ≤ ((n+2)/ε)^{C_θ}`. The bound is
independent of the dimensions of the contraction product." and (preamble) "a polynomial bound is
allowed to depend on `d`, fixed table constants, and the inverse accuracy in the problem. It is
uniform over fixed starting darts and horizons."

Quantifiers: the table constants `(a, CJ, k₀)` (at most `k₀` trials, (A2) with exponent `a` and a
majorant of row and column sums `≤ CJ`; `TabConst`, as in `ContactIntSpecT`) and `θ` come first;
then `C_θ`; then the graph, `n`, the table, the real Hilbert space `E` (any dimension), the
contraction product `M`, the terminal vector `v`, the cut `j`, the suffix length `m`, the dart `δ`
and `ε ∈ (0, 1]`.  The conclusion: fixed vectors `c_S ∈ E` (one per finite type set `S`) with
`∑_S θ^{-|S|}‖c_S‖² ≤ ((n+2)/ε)^{C_θ}` and squared live-prefix-`L²` error at `δ` at most `ε²`.

No tuple-length bound is assumed: the source's proof uses only the (A2) moments
`E[e^{a|T|} 1{v∈T}]` (the tube bound "by bounding `2(1+m_i)(1+r)^{m_i}`", (I15)), and the
interpolation order `k = O(1 + log((n+2)/ε))` does not depend on the degree in `w`. -/
theorem continuation_vector_decomp_T (hd : 2 ≤ d) (a CJ : ℝ) (k₀ : ℕ) (ha : 0 < a)
    (hCJ : 0 ≤ CJ) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ Cθ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ),
      P.S.card ≤ n → ∀ (𝔗 : PublicTable V d), TabConst a CJ k₀ 𝔗 →
      ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
        (M : TableMats V d 𝔗.k E) (v : E), (∀ t p c ℓ o, ‖M t p c ℓ o‖ ≤ 1) → ‖v‖ ≤ 1 →
      ∀ (j m : ℕ) (δ : Option V × V) (ε : ℝ), 0 < ε → ε ≤ 1 →
        ∃ c : Finset (V × MoveType V d) → E,
          wNorm θ c ≤ (((n : ℝ) + 2) / ε) ^ Cθ ∧ errSq P 𝔗 M v j m δ c ≤ ε ^ 2 :=
  continuation_vector_decomp_T_of_nodes hd a CJ k₀ ha hCJ θ hθ0 hθ1

end I14

end CritFPTAS
