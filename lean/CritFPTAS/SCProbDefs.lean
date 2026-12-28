import CritFPTAS.SCProbKernel
import CritFPTAS.PartitionFunction

/-!
# SCPROB v1 definitions (sorry-free): sequence-model bridge and the hard-core Gibbs measure

Design: `formalization/reports/SCPROB-design.md` §11 (statement review 2026-12-23) and §12 (the
parallel proving plan).  The frozen statements that use these definitions are in the skeleton
`SCProbNodes.lean`; this module contains definitions only.

## Sequences (MART-CANON)

M2's finite sequential experiments (`CritFPTAS.AH.SeqKer`, `AHRDMart.lean`) live on sequences
`Fin n → α` (chronological order) with kernels `κ j ω a` that depend on `ω` only through `ω_{<j}`.
The kernel model `ex` of `SCProbKernel` lives on oldest-first histories `List α`.  The bridge uses
* `seqOfList a₀ l : Fin n → α` — the history `l` read as a sequence, padded with `a₀`;
* `listKer a₀ κ : List α → α → ℝ` — the list kernel of a sequential kernel family (`0` beyond the
  horizon; no normalization is required by `ex`, so sub-probability kernels need no dead letter).

## The hard-core Gibbs measure on `Z → Bool` (TILT-HC)

* `occSet σ` — the occupied set `{z : σ_z = 1}`;
* `hcWeight G lam σ` — `∏_{σ_z = 1} λ_z` on configurations whose occupied set is independent
  (root vocabulary `CritFPTAS.IsIndep`, `PartitionFunction.lean`), else `0`;
* `hcMu G lam` — the normalized measure.  Vacant pins are activities `0` (cf. the free-site
  encoding of `SCAnPoisson.hcΩ G S`, transferred by the node `hc_transfer`).

Reused: `CritFPTAS.IsIndep`, `CritFPTAS.indepSets` (root, `PartitionFunction`).
-/

noncomputable section

namespace CritFPTAS.SCProb

open Finset

section Seq

variable {α : Type*}

/-- The sequence of length `n` read off an oldest-first history `l`, padded with `a₀` beyond its
end: `seqOfList a₀ l i = l[i]` for `i < |l|`, and `a₀` otherwise. -/
def seqOfList {n : ℕ} (a₀ : α) (l : List α) : Fin n → α := fun i => l.getD (i : ℕ) a₀

/-- The list-history kernel of a sequential kernel family `κ j ω a` (step `j` drawn from `κ j ω`):
at a history `v` of length `j < n` it is `κ j` evaluated at the padded sequence of `v`; beyond the
horizon it is `0`. -/
def listKer {n : ℕ} (a₀ : α) (κ : Fin n → (Fin n → α) → α → ℝ) (v : List α) (a : α) : ℝ :=
  if h : v.length < n then κ ⟨v.length, h⟩ (seqOfList a₀ v) a else 0

end Seq

section HardCore

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

/-- The occupied set `{z : σ_z = 1}` of a configuration. -/
def occSet (σ : Z → Bool) : Finset Z := univ.filter fun z => σ z = true

/-- Unnormalized hard-core weight with per-site activities: `∏_{σ_z = 1} λ_z` if the occupied set
is independent in `G`, and `0` otherwise. -/
def hcWeight (G : SimpleGraph Z) [DecidableRel G.Adj] (lam : Z → ℝ) (σ : Z → Bool) : ℝ :=
  if IsIndep G (occSet σ) then ∏ z ∈ occSet σ, lam z else 0

/-- The hard-core Gibbs measure on `Z → Bool`: `hcWeight G lam σ / Σ_τ hcWeight G lam τ`. -/
def hcMu (G : SimpleGraph Z) [DecidableRel G.Adj] (lam : Z → ℝ) (σ : Z → Bool) : ℝ :=
  hcWeight G lam σ / ∑ τ, hcWeight G lam τ

end HardCore

end CritFPTAS.SCProb
