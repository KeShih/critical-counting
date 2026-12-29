import CritFPTAS.SCAngHC
import CritFPTAS.SCAngSSM
import CritFPTAS.snangN_hc_rows_row
import CritFPTAS.snangN_angPower_hc_stopped
import CritFPTAS.snangN_angPower_hc_max
import CritFPTAS.snangN_psh_hc
import CritFPTAS.snangN_angPower_hc_stopped_desc
import CritFPTAS.snangN_angPower_hc_max_desc
import CritFPTAS.snangN_psh_hc_desc
import CritFPTAS.snangN_c5t_raised_full
import CritFPTAS.snangN_c5t_common
import CritFPTAS.snangN_sand_antitone
import CritFPTAS.snangN_isAngTree_of_succ
import CritFPTAS.snangN_critSSMGen_root_near
import CritFPTAS.snangN_critSSMGen_tc_cmp
import CritFPTAS.snangN_critSSMGen_tc_full
import CritFPTAS.snangN_crit_deficit_lc

/-!
# `snang` assembly (round 1): the 15 frozen v2 statements, proved from the node files

Obligation `snang` (spin-core shared nodes C5T, ANG-POWER/PSH, CRIT-SSM-GEN). Design log:
`formalization/reports/SCANG-design.md` (plan §13.3–§13.4, round log §14).

This is the **assembly file**. It restates, **verbatim and under the same names** (docstrings
included), the 15 frozen statements of `CritFPTAS/SCAngNodes.lean` (frozen copy
`frozen/snang/SCAngNodes.lean`, SHA-256
`dcc81a52411e08bc7d6fff19a69992d43e2612c17d667b491800c075a3d1cfa1`), and proves each one by
applying its node theorem `N.<name>` from the node file `CritFPTAS/snangN_<name>.lean`. A node's
`may_assume` hypotheses are instances of earlier frozen statements and are discharged by those
statements, proved earlier in this file (the file order is a topological order of the acyclic
assumption graph):

```
hc_rows_row ← angPower_hc_stopped ← angPower_hc_stopped_desc
hc_rows_row ← angPower_hc_max     ← angPower_hc_max_desc
hc_rows_row ← psh_hc              ← psh_hc_desc
c5t_raised_full, angPower_hc_stopped, angPower_hc_max, psh_hc ← c5t_common
critSSMGen_tc_cmp ← critSSMGen_tc_full
independent: sand_antitone, isAngTree_of_succ, critSSMGen_root_near, crit_deficit_lc
```

| frozen statement (proved here) | node theorem (file `snangN_<name>`) | hypotheses discharged by |
|---|---|---|
| `hc_rows_row` | `N.hc_rows_row` | — |
| `angPower_hc_stopped` | `N.angPower_hc_stopped` | `hc_rows_row` |
| `angPower_hc_max` | `N.angPower_hc_max` | `hc_rows_row` |
| `psh_hc` | `N.psh_hc` | `hc_rows_row` |
| `angPower_hc_stopped_desc` | `N.angPower_hc_stopped_desc` | `angPower_hc_stopped` |
| `angPower_hc_max_desc` | `N.angPower_hc_max_desc` | `angPower_hc_max` |
| `psh_hc_desc` | `N.psh_hc_desc` | `psh_hc` |
| `c5t_raised_full` | `N.c5t_raised_full` | — |
| `c5t_common` | `N.c5t_common` | `c5t_raised_full`, `angPower_hc_stopped`, `angPower_hc_max`, `psh_hc` |
| `sand_antitone` | `N.sand_antitone` | — |
| `isAngTree_of_succ` | `N.isAngTree_of_succ` | — |
| `critSSMGen_root_near` | `N.critSSMGen_root_near` | — |
| `critSSMGen_tc_cmp` | `N.critSSMGen_tc_cmp` | — |
| `critSSMGen_tc_full` | `N.critSSMGen_tc_full` | `critSSMGen_tc_cmp` |
| `crit_deficit_lc` (optional, P4) | `N.crit_deficit_lc` | — |

The v1 targets of `snang` are proved in the imported sorry-free modules `SCAngTree`, `SCAngC5T`,
`SCAngSSM`, `SCAngHC` and are not restated. The import closure of this module therefore contains
the whole obligation; it is the single module to splice (design log §13.6). **Never import
`CritFPTAS.SCAngNodes` together with this file**: it declares the same names (with `sorry`).

No new definitions and no hypotheses beyond those of the frozen statements; every object is a
sorry-free definition of `SCAngTree`, `SCAngC5T`, `SCAngSSM` or `SCAngHC`.

## Status

All 15 statements proved; no `sorry`. `#print axioms` = `propext, Classical.choice, Quot.sound`
for each (scratch check `scratch/snang/asm/FinalCheck.lean`).
-/

noncomputable section

open Finset

namespace CritFPTAS.SCAng

open CritFPTAS

/-! ### ANG-POWER / PSH on the hard-core row frame (P1, P2) -/

/-- **Row condition on the row frame** (node `hc_rows_row`). observations.md:76: "Cap the parent
activity at `λ_c e^{-t1_D}` in each factor, always using the same child inputs even in computing the
capped parent. By (C5), for some `a>2` the `a`-powers of the capped factors, divided by `d`, form a
substochastic transition from every noninitial row." G3 check S12: "one global `b` also serves (C5)
and (P16)." Here for every exponent `b ∈ (0, 2+2s]` at once, with the inflated weights `rowW`. -/
theorem hc_rows_row {d : ℕ} (hd : 2 ≤ d) {pbar : ℝ} (hp0 : 0 ≤ pbar) (hp1 : pbar < 1) :
    ∃ s : ℝ, 0 < s ∧ ∀ b : ℝ, 0 < b → b ≤ 2 + 2 * s → ∀ lam t occ : List (Fin d) → ℝ,
      IsHCRows d pbar lam t occ → ∀ γ : List (Fin d),
        ∑ i, (d : ℝ)⁻¹ * rowW d lam t occ γ i ^ b ≤ 1 :=
  N.hc_rows_row hd hp0 hp1

/-- **ANG-POWER, hard-core row frame (stopped moment)** (node `angPower_hc_stopped`; v2 of the v1
target of the same name). exterior.tex Lemma `descend`: "Under the nominal stopped walk with uniform
choices, `Ŵ^{ρ₊}` has bounded expectation at any stopping time." clocks.md §2: "the product of the
inflated weights in (C5) has bounded `p_*`-moment at every fixed length and stopping time by
iteration." For every exponent `b ∈ (0, 2+2s]`, every row frame and every finite prefix-free set
`S` (a stopping rule), `∑_{σ∈S} d^{-|σ|} Ŵ(σ)^b ≤ 1`. -/
theorem angPower_hc_stopped {d : ℕ} (hd : 2 ≤ d) {pbar : ℝ} (hp0 : 0 ≤ pbar) (hp1 : pbar < 1) :
    ∃ s : ℝ, 0 < s ∧ ∀ b : ℝ, 0 < b → b ≤ 2 + 2 * s → ∀ lam t occ : List (Fin d) → ℝ,
      IsHCRows d pbar lam t occ → ∀ S : Finset (List (Fin d)), PrefixFree S →
        ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length * pathW (rowW d lam t occ) σ ^ b ≤ 1 :=
  N.angPower_hc_stopped @hc_rows_row hd hp0 hp1

/-- **ANG-POWER, hard-core row frame (maximal moments)** (node `angPower_hc_max`; v2 of the v1
target of the same name). exterior.tex Lemma `descend`: "Its running maximum before stopping, with
exponent any fixed positive `b<ρ₊` on `Ŵ`, has bounded expectation." clocks.md §2: "Its maximum has
bounded moments of every smaller positive order, by the first crossing bound." For every
`b ∈ (0, 2+2s]`, every `p ∈ (0, b)`, every row frame and every length `T`. -/
theorem angPower_hc_max {d : ℕ} (hd : 2 ≤ d) {pbar : ℝ} (hp0 : 0 ≤ pbar) (hp1 : pbar < 1) :
    ∃ s : ℝ, 0 < s ∧ ∀ b : ℝ, 0 < b → b ≤ 2 + 2 * s → ∀ p : ℝ, 0 < p → p < b →
      ∀ lam t occ : List (Fin d) → ℝ, IsHCRows d pbar lam t occ → ∀ T : ℕ,
        ∑ f : Fin T → Fin d, ((d : ℝ)⁻¹) ^ T * maxW (rowW d lam t occ) (List.ofFn f) ^ p ≤
          maxMomentC 1 b p :=
  N.angPower_hc_max @hc_rows_row hd hp0 hp1

/-- **PSH, hard-core row frame** (node `psh_hc`; v2 of the v1 target of the same name). G3 check
M1: "Take any finite tree with branching ≤ d, activities ≤ λ_c, any assignment, and a prefix-free
set S. Then `Σ_{γ∈S} ∏_{t<|γ|} a_t ≤ C·(Σ_{γ∈S} d^{−|γ|})^{1−1/b}`." For every `b ∈ [1, 2+2s]`,
with `a = d⁻¹ · rowW` and `C = 1`. -/
theorem psh_hc {d : ℕ} (hd : 2 ≤ d) {pbar : ℝ} (hp0 : 0 ≤ pbar) (hp1 : pbar < 1) :
    ∃ s : ℝ, 0 < s ∧ ∀ b : ℝ, 1 ≤ b → b ≤ 2 + 2 * s → ∀ lam t occ : List (Fin d) → ℝ,
      IsHCRows d pbar lam t occ → ∀ S : Finset (List (Fin d)), PrefixFree S →
        ∑ γ ∈ S, pathW (fun δ i => (d : ℝ)⁻¹ * rowW d lam t occ δ i) γ ≤
          (∑ γ ∈ S, ((d : ℝ)⁻¹) ^ γ.length) ^ (1 - b⁻¹) :=
  N.psh_hc @hc_rows_row hd hp0 hp1

/-! ### The descent forms (corollaries; v1 targets with the P2 exponent range) -/

/-- **ANG-POWER, descent form (stopped moment)** (node `angPower_hc_stopped_desc`). exterior.tex
Lemma `descend`: "Under the nominal stopped walk with uniform choices, `Ŵ^{ρ₊}` has bounded
expectation at any stopping time." The v1 statement on hard-core descent trees, now for every
`b ∈ (0, 2+2s]`. -/
theorem angPower_hc_stopped_desc {d : ℕ} (hd : 2 ≤ d) {pbar : ℝ} (hp0 : 0 ≤ pbar)
    (hp1 : pbar < 1) :
    ∃ s : ℝ, 0 < s ∧ ∀ b : ℝ, 0 < b → b ≤ 2 + 2 * s → ∀ lam t occ : List (Fin d) → ℝ,
      IsHCDescent d pbar lam t occ → ∀ S : Finset (List (Fin d)), PrefixFree S →
        ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length * pathW (hcW d t occ) σ ^ b ≤ 1 :=
  N.angPower_hc_stopped_desc @angPower_hc_stopped hd hp0 hp1

/-- **ANG-POWER, descent form (maximal moments)** (node `angPower_hc_max_desc`). exterior.tex Lemma
`descend`: "Its running maximum before stopping, with exponent any fixed positive `b<ρ₊` on `Ŵ`, has
bounded expectation." The v1 statement on descent trees, now for every `b ∈ (0, 2+2s]`. -/
theorem angPower_hc_max_desc {d : ℕ} (hd : 2 ≤ d) {pbar : ℝ} (hp0 : 0 ≤ pbar) (hp1 : pbar < 1) :
    ∃ s : ℝ, 0 < s ∧ ∀ b : ℝ, 0 < b → b ≤ 2 + 2 * s → ∀ p : ℝ, 0 < p → p < b →
      ∀ lam t occ : List (Fin d) → ℝ, IsHCDescent d pbar lam t occ → ∀ T : ℕ,
        ∑ f : Fin T → Fin d, ((d : ℝ)⁻¹) ^ T * maxW (hcW d t occ) (List.ofFn f) ^ p ≤
          maxMomentC 1 b p :=
  N.angPower_hc_max_desc @angPower_hc_max hd hp0 hp1

/-- **PSH, descent form** (node `psh_hc_desc`). G3 check M1: "Then
`Σ_{γ∈S} ∏_{t<|γ|} a_t ≤ C·(Σ_{γ∈S} d^{−|γ|})^{1−1/b}`." The v1 statement on descent trees, now
for every `b ∈ [1, 2+2s]`. -/
theorem psh_hc_desc {d : ℕ} (hd : 2 ≤ d) {pbar : ℝ} (hp0 : 0 ≤ pbar) (hp1 : pbar < 1) :
    ∃ s : ℝ, 0 < s ∧ ∀ b : ℝ, 1 ≤ b → b ≤ 2 + 2 * s → ∀ lam t occ : List (Fin d) → ℝ,
      IsHCDescent d pbar lam t occ → ∀ S : Finset (List (Fin d)), PrefixFree S →
        ∑ γ ∈ S, pathW (fun δ i => (d : ℝ)⁻¹ * hcW d t occ δ i) γ ≤
          (∑ γ ∈ S, ((d : ℝ)⁻¹) ^ γ.length) ^ (1 - b⁻¹) :=
  N.psh_hc_desc @psh_hc hd hp0 hp1

/-! ### One common exponent (P2) -/

/-- **Raised row inequality with full inflation** (node `c5t_raised_full`). exterior.tex Lemma
`raised` (activity raise dropped, R-2): "for `2≤b≤ρ₊`, `E_i(e^{γ min(s,1)} w_i)^b ≤ 1−c E_i(Y_i−y_*)²`
… The row inequality holds for arbitrary child inputs in the compact range." Stated with the full
inflation `e^{h t}` (`infW`), which dominates `e^{h min(t,1)}`; so it implies `c5t_raised`. -/
theorem c5t_raised_full {d : ℕ} (hd : 2 ≤ d) {pbar : ℝ} (hp0 : 0 ≤ pbar) (hp1 : pbar < 1) :
    ∃ ρ c : ℝ, 2 < ρ ∧ 0 < c ∧ ∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∀ lam t : ℝ, 0 ≤ lam → lam ≤ lamc d →
      0 ≤ t → ∀ p : Fin d → ℝ, (∀ i, 0 ≤ p i) → (∀ i, p i ≤ pbar) →
        rowMean b (infW d lam t p) ≤ 1 - c * angDef p :=
  N.c5t_raised_full hd hp0 hp1

/-- **The common exponent record** (node `c5t_common`; PARAMS-SC). SPINCORE-SIMPLIFIED §3.3,
PARAMS-SC: "One record of the constant order … with one global b". exterior.tex: "There exist
`ρ₊>2` … for `2≤b≤ρ₊`" (Lemma `raised`), "`Ŵ^{ρ₊}` has bounded expectation at any stopping time. Its
running maximum before stopping, with exponent any fixed positive `b<ρ₊` on `Ŵ`, has bounded
expectation" (Lemma `descend`), "`1−E_j w_j^{ρ₊}+d^{−1}w_i^{ρ₊}≥c_d`" (removedslot), and
`ρ₋ = ρ₊/(ρ₊−1)` in (firstholder). One `ρ₊ = ρ > 2` and one `c > 0` serve, at every exponent of the
indicated ranges: (1) the global row bound, (2) the raised deficit, (3) the removed slot, (4) the
stopped moment, (5) PSH and (6) the maximal moments on the hard-core row frame. -/
theorem c5t_common {d : ℕ} (hd : 2 ≤ d) {pbar : ℝ} (hp0 : 0 ≤ pbar) (hp1 : pbar < 1) :
    ∃ ρ c : ℝ, 2 < ρ ∧ 0 < c ∧
      (∀ b : ℝ, 0 < b → b ≤ ρ → ∀ lam t : ℝ, 0 ≤ lam → lam ≤ lamc d → 0 ≤ t →
        ∀ p : Fin d → ℝ, (∀ i, 0 ≤ p i) → (∀ i, p i ≤ pbar) →
          rowMean b (infW d lam t p) ≤ 1) ∧
      (∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∀ lam t : ℝ, 0 ≤ lam → lam ≤ lamc d → 0 ≤ t →
        ∀ p : Fin d → ℝ, (∀ i, 0 ≤ p i) → (∀ i, p i ≤ pbar) →
          rowMean b (infW d lam t p) ≤ 1 - c * angDef p) ∧
      (∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∀ lam t : ℝ, 0 ≤ lam → lam ≤ lamc d → 0 ≤ t →
        ∀ p : Fin d → ℝ, (∀ i, 0 ≤ p i) → (∀ i, p i ≤ pbar) → ∀ i : Fin d,
          c ≤ 1 - rowMean b (infW d lam t p) + (d : ℝ)⁻¹ * infW d lam t p i ^ b) ∧
      (∀ b : ℝ, 0 < b → b ≤ ρ → ∀ lam t occ : List (Fin d) → ℝ, IsHCRows d pbar lam t occ →
        ∀ S : Finset (List (Fin d)), PrefixFree S →
          ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length * pathW (rowW d lam t occ) σ ^ b ≤ 1) ∧
      (∀ b : ℝ, 1 ≤ b → b ≤ ρ → ∀ lam t occ : List (Fin d) → ℝ, IsHCRows d pbar lam t occ →
        ∀ S : Finset (List (Fin d)), PrefixFree S →
          ∑ γ ∈ S, pathW (fun δ i => (d : ℝ)⁻¹ * rowW d lam t occ δ i) γ ≤
            (∑ γ ∈ S, ((d : ℝ)⁻¹) ^ γ.length) ^ (1 - b⁻¹)) ∧
      (∀ b : ℝ, 0 < b → b ≤ ρ → ∀ p : ℝ, 0 < p → p < b →
        ∀ lam t occ : List (Fin d) → ℝ, IsHCRows d pbar lam t occ → ∀ T : ℕ,
          ∑ f : Fin T → Fin d, ((d : ℝ)⁻¹) ^ T * maxW (rowW d lam t occ) (List.ofFn f) ^ p ≤
            maxMomentC 1 b p) :=
  N.c5t_common @c5t_raised_full @angPower_hc_stopped @angPower_hc_max @psh_hc hd hp0 hp1

/-! ### CRIT-SSM-GEN glue (P5) -/

/-- **Antitone sandwich** (node `sand_antitone`). G6 check (Z5): "Also `f_y^0 ∈ I_{L+b} ⊂ I_b`."
WI §2: "the intervals are nested, `I_{h+1}⊂I_h`." For all `1 ≤ h ≤ h'`, `I_{h'} ⊆ I_h`. -/
theorem sand_antitone {d : ℕ} (hd : 2 ≤ d) {h h' : ℕ} (hh : 1 ≤ h) (hhh : h ≤ h') :
    sandI d h' ⊆ sandI d h :=
  N.sand_antitone hd hh hhh

/-- **Leaf shift** (node `isAngTree_of_succ`). CRIT-SSM-GEN row: "critical recurrence only within
the agreement depth, arbitrary values below". A recursion of depth `R+1` with activities in
`[0, λ_c]` and **arbitrary** real values at depth `R+1` is an angle tree of depth `R`: the live
leaf range `[0, A₀]` of `IsAngTree` costs one level and is not a restriction. -/
theorem isAngTree_of_succ {d R : ℕ} {act y : List (Fin d) → ℝ}
    (ha0 : ∀ γ : List (Fin d), γ.length < R + 1 → 0 ≤ act γ)
    (ha1 : ∀ γ : List (Fin d), γ.length < R + 1 → act γ ≤ lamc d)
    (hrec : ∀ γ : List (Fin d), γ.length < R + 1 →
      y γ = CriticalCounting.angF (act γ) (fun i => y (γ ++ [i]))) :
    IsAngTree d R act y :=
  N.isAngTree_of_succ ha0 ha1 hrec

/-- **Near the fixed point at a root of any degree** (node `critSSMGen_root_near`; for the first
line of chain (R1), roots of degree `d+1`). CRIT-SSM-GEN row: "roots of degree d+1, critical
recurrence only within the agreement depth, arbitrary values below". arms.md (A5): "the
undetermined depth-`R` inputs change the answer by at most `C/√R` by critical angular contraction."
A root of activity `λ ≥ 0` with `k` subtrees, each critical within depth `R`, has angle within
`k · C/√(R+1)` of the root angle with all `k` inputs at the fixed point `y_*`. -/
theorem critSSMGen_root_near {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k R : ℕ) (lam : ℝ), 0 ≤ lam →
      ∀ (acts ys : Fin k → List (Fin d) → ℝ), (∀ j, IsAngTree d R (acts j) (ys j)) →
        (∀ j, ∀ γ : List (Fin d), γ.length < R → acts j γ = lamc d) →
          |CriticalCounting.angF lam (fun j => ys j []) -
            CriticalCounting.angF lam (fun _ : Fin k => am_y0 d)| ≤ k * (C / Real.sqrt (R + 1)) :=
  N.critSSMGen_root_near hd

/-- **TC given the comparison tree** (node `critSSMGen_tc_cmp`; SPINCORE M-3). arms.md (A5): "With
the earlier obstructions replaced by the fixed point, the undetermined depth-`R` inputs change the
answer by at most `C/√R` by critical angular contraction. Restore the original obstruction inputs
up to depth `R`. Each row contracts the mean squared change of its inputs by the squared angular
gradient bound. Hence the change is at most `C√Pr(obstruction by R)`." Here `y'` is a critical
angle tree of depth `R` (the comparison tree), `y` follows the critical recursion off the first
discrepancies `S`, agrees with `y'` at the unstopped depth-`R` nodes and is live-range valued on `S`:
`|y[] − y_*| ≤ C/√(R+1) + A₀ √(∑_{σ∈S} d^{-|σ|})`. -/
theorem critSSMGen_tc_cmp {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℕ) (y y' : List (Fin d) → ℝ) (S : Finset (List (Fin d))),
      PrefixFree S → (∀ σ ∈ S, σ.length ≤ R) →
      IsAngTree d R (fun _ => lamc d) y' →
      (∀ γ : List (Fin d), γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
        y γ = CriticalCounting.angF (lamc d) (fun i => y (γ ++ [i]))) →
      (∀ γ : List (Fin d), γ.length = R → (∀ σ ∈ S, ¬ σ <+: γ) → y γ = y' γ) →
      (∀ σ ∈ S, 0 ≤ y σ ∧ y σ ≤ am_A0 d) →
        |y [] - am_y0 d| ≤ C / Real.sqrt (R + 1) +
          am_A0 d * Real.sqrt (∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length) :=
  N.critSSMGen_tc_cmp hd

/-- **TC, full form** (node `critSSMGen_tc_full`; SPINCORE M-3 "the tree comparison"). arms.md
(A5), as for `critSSMGen_tc_cmp`, with the comparison tree ("the earlier obstructions replaced by
the fixed point") **constructed in the proof** rather than assumed: if `y` follows the critical
recursion at every node of depth `< R` with no prefix in the prefix-free set `S` (depths `≤ R`),
and `y` is live-range valued on `S` and at the unstopped depth-`R` nodes, then
`|y[] − y_*| ≤ C/√(R+1) + A₀ √(∑_{σ∈S} d^{-|σ|})`. -/
theorem critSSMGen_tc_full {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℕ) (y : List (Fin d) → ℝ) (S : Finset (List (Fin d))),
      PrefixFree S → (∀ σ ∈ S, σ.length ≤ R) →
      (∀ γ : List (Fin d), γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
        y γ = CriticalCounting.angF (lamc d) (fun i => y (γ ++ [i]))) →
      (∀ γ : List (Fin d), γ.length = R → (∀ σ ∈ S, ¬ σ <+: γ) → 0 ≤ y γ ∧ y γ ≤ am_A0 d) →
      (∀ σ ∈ S, 0 ≤ y σ ∧ y σ ≤ am_A0 d) →
        |y [] - am_y0 d| ≤ C / Real.sqrt (R + 1) +
          am_A0 d * Real.sqrt (∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length) :=
  N.critSSMGen_tc_full @critSSMGen_tc_cmp hd

/-! ### Optional (P4): the critical deficit by log-convexity -/

/-- **Critical squared deficit for all exponents near two, by log-convexity** (node
`crit_deficit_lc`, OPTIONAL; same statement as `SCAngC5T.crit_deficit`). G1 check: "Both follow from
`angular_contraction` (the deficit at 2), Hölder interpolation in the exponent (log-convexity of
moments) and compactness." To be proved from `powered_contraction` and `angular_contraction` used as
black boxes, so that it can replace the copied proof of `crit_deficit`. -/
theorem crit_deficit_lc {d : ℕ} (hd : 2 ≤ d) {pbar : ℝ} (hp0 : 0 ≤ pbar) (hp1 : pbar < 1) :
    ∃ s₁ c : ℝ, 0 < s₁ ∧ s₁ ≤ 1 ∧ 0 < c ∧ ∀ s : ℝ, 0 ≤ s → s ≤ s₁ → ∀ p : Fin d → ℝ,
      (∀ i, 0 ≤ p i) → (∀ i, p i ≤ pbar) →
        (d : ℝ)⁻¹ * ∑ i, ((d : ℝ) ^ 2 * parentOcc (lamc d) p * p i) ^ (1 + s) ≤
          1 - c * occDef p :=
  N.crit_deficit_lc hd hp0 hp1

end CritFPTAS.SCAng
