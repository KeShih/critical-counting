import CritFPTAS.AlgTBridge
import CritFPTAS.AlgTCost
import CritFPTAS.UADAT
import CritFPTAS.ScaleHYPM

/-!
# algorithm.md §2, Proposition — accuracy part, conditional form

Source: `proof/algorithm.md` §2, "**Proposition.** The approximation hypothesis implies a
deterministic FPTAS for `Z` at `λ` on the graphs of maximum degree at most `Δ`. … The reduction uses
two independent results. The first is the moment estimate in scale, Theorem 3. The second is the
integration and compression result integration.md §§4–5 for (A2)."

`proposition_accuracy_of_approxHypT` composes three results:
* the moment estimate (HYP-M, `hypm`, proved);
* UA → DA on public tables (`ua_to_da_T`, proved);
* algorithm layer v2 (`proposition_accuracyT`).

It concludes that, given the approximation hypothesis on public tables (`ApproxHypT`) and any four
procedures meeting the specifications `CompressSpecT`, `LinOracleSpecT`, `ContactIntSpecT` and
`DampSpecT`, the algorithm's rational estimate `fptasEstT` has relative error at most `ε` on every
graph of maximum degree `≤ d + 1`. Its axioms are the standard three.

**What this is NOT.** A careful reader must be told all of the following (independent re-review of
algorithm layer v2, 2026-12-23):
1. **The integration and compression result is assumed, not proved.** The four specs are hypotheses
   about arbitrary, possibly noncomputable, functions:
   - `DampSpecT` is satisfiable (`dampSpecT_dampRound`, a noncomputable witness).
   - `LinOracleSpecT` is satisfiable (`LOT.linOracleSpecT_linOracleMin`, `LinOracleT.lean`, a
     noncomputable minimal-size witness); the spec does not formalize the polynomial-time SDP
     algorithm of §4.1.
   - `CompressSpecT` and `ContactIntSpecT` have unproved satisfiability. They carry the core of
     integration.md §4–5; their key input (I14) is proved (`I14.continuation_vector_decomp_T`).

   If a spec is unsatisfiable, the theorem is vacuous.
2. **No running time.** Neither the procedures nor the table construction carry a cost clause.
   `fptasT_of_specs`/`run_size_polyT` bound only the step count and the sizes of the
   representations, not the running time. Constructibility of the tables in `exp(O_d(L))` bit
   operations is not captured (GAPS.md P17).
3. **The approximation hypothesis `ApproxHypT` is assumed.** Its proof (readout, packets, (B25),
   (V8), spin core) is the main open mathematics (reports/APPROXHYP-design.md).
4. **Existential data.** The table construction, the constants and the HYP-M local table are
   existential. `ContactIntSpecT` must be met for that particular table.
5. **Scope.** Fixed `d ≥ 2`, activity `λ_c(d)`, maximum degree `≤ d + 1`, the graph given by
   duplicate-free adjacency lists and a complete duplicate-free elimination order, and rational
   `ε ∈ (0, 1]`.
-/

namespace CritFPTAS

/-- **algorithm.md §2 Proposition — accuracy part, conditional form.** HYP-M and UA→DA are proved,
so the only remaining mathematical hypothesis is `ApproxHypT`. The four procedure specs remain
explicit hypotheses, and no running time is claimed (see the module docstring). -/
theorem proposition_accuracy_of_approxHypT {d : ℕ} (hd : 2 ≤ d) (hAH : ApproxHypT d hd) :
    ∃ (r : ℕ) (tab : LocalTable d r) (tabsF : TableCon d) (c : AlgConsts),
      ∀ (compress : CompressProcT d) (linOracle : LinOracleProcT d)
        (contactInt : ContactIntProcT d) (dampP : DampProcT d),
      CompressSpecT hd compress → LinOracleSpecT linOracle → ContactIntSpecT hd tab contactInt →
      DampSpecT dampP →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
        (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V), (∀ v, v ∈ order) → order.Nodup →
        ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
        |((fptasEstT c tabsF dampP compress linOracle contactInt G nbl hnbl hnodup hdeg order ε :
            ℚ) : ℝ) / Z G (lamc d) Finset.univ - 1| ≤ ε :=
  proposition_accuracyT hd (fun hH hA => ua_to_da_T hd hH hA) (hypm hd) hAH

end CritFPTAS
