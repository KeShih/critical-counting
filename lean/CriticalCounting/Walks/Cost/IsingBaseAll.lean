import CriticalCounting.Walks.Cost.IsingBase
import CriticalCounting.Walks.Cost.IsingBaseGram
import CriticalCounting.Walks.Cost.IsingBaseHerd
import CriticalCounting.Walks.Cost.IsingBaseLists
import CriticalCounting.Walks.Cost.IsingBaseListsTime
import CriticalCounting.Walks.Cost.IsingBasePorts
import CriticalCounting.Walks.Cost.IsingBaseCompress

/-!
# Walks/Cost/IsingBaseAll: the Ising building blocks in `TimeM` (lane I-cost-pre), with NOTES

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §2, last
paragraph:

> There are `O_Δ((M+1)²)` candidates per compression, each with at most `N` signed darts.
> Compression resets the weights to `1/M`. The only other mixture weights use a bounded number of
> the input fractions and turn probabilities. The Gram calculations use at most `N` raw steps.
> Each transition has denominator at most `d`, so a common denominator for raw path
> probabilities divides `(d!)^N`. All arithmetic and comparisons therefore take polynomial bit
> time in the input size and `1/ε`.

This file only imports the `IsingBase*` files (cost model `Ising/Cost/TimeM.lean`, unchanged).
No deviation beyond those listed in the imported files.

## NOTES for the table / outer-loop cost lane (I-cost)

**Conventions.** Network primitives are monadic oracles `o : NetOps V D` (`IsingBase.lean`) with
`o.Computes N` (values) and `o.TimeLe c` (every call `≤ c`); `NetOps.ofNet N c` is a declared
tariff.  Bit sizes go through clearing witnesses `Wit x D B` (`0 < D`, `x·D ∈ ℤ`, `|x·D| ≤ B`),
`Wit.sizeQ_le : sizeQ x ≤ size B + size D`, closed under `Wit.add/sub/mul/scale/dvd/list_sum/
finset_sum/abs`, `Wit.of_abs_le_one`, `Wit.inv_nat` (`1/M` has `(M, 1)`), `Wit.one`,
`Wit.natCast`, `Wit.sizeQ_le_of` (domination).  `sumL_time_wit` costs a `sumL` whose summands
share a witness.  All Gram/DP value theorems need `ds.Nodup` and `∀ b, b ∈ ds`.

**Port networks (`IsingBasePorts.lean`).** `rawNet_netBits G ok hΔ k : NetBits (rawNet G ok k)
(Nat.factorial (Δ-1))` (only `2 ≤ Δ`; `rawNet_row_le`, `rawNet_Q_nonneg`);
`rawNet_wit_Q : Wit Q d! d!`; `rawNet_wit_r : Wit (r f) (rDen G f) (rDen G f)` (`rDen = 1`
internal, `den t_e` external; needs `3 ≤ Δ`, `|t_e| ≤ 1/d`; `rawNet_r_int` without them);
`rawNet_wit_avoidAux` (`(d!)^j`), `rawNet_wit_gramDP`; `size_factorial_le`;
`portNetQ_Q_eq` (`Q = 0` or `wNum b / hNum a`, `hNum a ∈ [1,d]`).

**Gram (`IsingBaseGram.lean`).** Mirrors `avoidTabM`, `avoidMassDPM`, `termsM`, `gramDPM`,
`gramTableM` with `avoidTabM_val`, `avoidMassDPM_val`, `gramDPM_val : (gramDPM o ds x b₀ h L₁ L₂).val
= gramDP N ds x b₀ h L₁ L₂`, `gramTableM_val`, `gramTable_entry`.  Times: `avoidTabM_time_le`,
`avoidMassDPM_time_le`, **`gramDPM_time_le : time ≤ gramCost |ds| c D0 h |L₁| |L₂|`**,
**`gramTableM_time_le : time ≤ (|m|+1)² (gramCost |ds| c D0 h ℓ ℓ + 1)`** (`gramCost_mono`).
Sizes: `wit_avoidAux`, `wit_avoidMass`, `wit_gramDP`, `wit_gramTable_entry`
(`(D0^h, ℓ(ℓ(2 D0^h)))`).

**Herd (`IsingBaseHerd.lean`).** `herdM s M wt Kt` (tables as lists), **`herdM_val : … = herd M
(wOf wt) (KOf Kt)`**, **`herdM_time_le`** (weights `(Dw,Bw)`, Gram entries `(DK,BK)`):
`time ≤ herdCost s M (herdZ s M Dw Bw DK BK) = 40 (M+1)(s+1)³ (2Z+1)²`; `wit_cgram`.

**One compression (`IsingBaseCompress.lean`).** `compressM o ds x b₀ h M m`,
**`compressM_val : … = Table.compress N ds x b₀ h M m`**, **`compressM_time_le`**
(`NetBits N D0`, lists `≤ ℓ`, weights `(Dw,Bw)`): `≤ compressCost |m| M |ds| c D0 h ℓ Dw Bw`;
`wit_compress` (output weights `(M, 1)`).

**Lists (`IsingBaseLists.lean`, `IsingBaseListsTime.lean`).** Values: `ansItemM_val`
(+ `ans_eq_ansItem`), `signLM_val`, `retainM_val`, `cutAtM_val`, `pruneM_val`, `massM_val`,
`mulRM_val`, `spliceOneM_val`, **`spliceM_val : (spliceM o a b m₁ m₂).val = splice N a b m₁ m₂`**,
`dedupM_val`, `mixUM_val`, **`assembleM_val : (assembleM o ds a UM).val = assemble N ds a (fun b
=> (UM b).val)`**, `topM_val`.  Times: **`spliceM_time_le`** (`≤ spliceCost |m₁| |m₂| ℓ c
(spliceZ |m₂| D₁ B₁ D₂ B₂ DQ BQ)`), **`mulRM_time_le`**, **`mixUM_time_le`**,
**`assembleM_time_le`** (`UM` with time `≤ TU`, `≤ nU` entries, weights `(DU,BU)`, lists `≤ ℓ`),
**`topM_time_le`**, `retainM_time_le`, `cutAtM_time_le`, `ansItemM_time_le`, `pruneM_time_le`,
`massM_time_le`, `dedupM_time_le`, `mapL_time_le`.  Weights: `wit_splice` / `wit_flat_splice`
(`(D₁D₂DQ, B₁B₂(|m₂|+1)(DQ+BQ))`), `wit_mulR`, `wit_mixU`, `wit_assemble`, `wit_top`,
`wit_mass`.  Lengths: `length_flat_splice_le`, `entry_length_spliceOne`, `length_mulR_le`,
`length_mixU_le`, `length_retainAux_le`, `length_cutAt_le`.

**Suggested composition for the table.** `iterUM j+1 := do let s ← spliceM o a b Fb it;
compressM o ds x b₀ h M s` (values `spliceM_val`, `compressM_val` give `Table.iterU`); weights:
iterates `(M,1)` (`wit_compress`; `(1,1)` at `j = 0`), `F_b` mixtures from `wit_assemble`/`wit_top`
with `DQ = BQ = d!` (`rawNet_wit_Q`), `(Dr, Br) = (rDen, rDen)` (`rawNet_wit_r`); candidate
counts and list lengths from `Table.length_candidates_le`, `Table.length_tblU_le_M`,
`Table.length_tblF_le_of_deg`, `Table.length_le_card_*`; level `h ≤ N` in `gramCost`.  The step
`assembleM` takes the iterates as the monadic family `UM b := iterUM … J`.
-/
