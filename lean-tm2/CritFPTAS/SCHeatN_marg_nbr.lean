import CritFPTAS.SCHeatDefs
import CritFPTAS.SCClockHC

/-!
# SC-HEAT node `marg_nbr` — proof (node file)

Obligation `scheat`; design log `formalization/reports/SCHEAT-design.md` §11.3 (row `marg_nbr`).
This file proves the frozen statement `CritFPTAS.SCHeat.marg_nbr` of `SCHeatNodes.lean:95`
(restated verbatim below as the conclusion of `CritFPTAS.SCHeat.marg_nbr_proof`, alias
`CritFPTAS.SCHeat.N.marg_nbr`) from its single `may_assume` entry `cfg_split`, taken as the
explicit hypothesis `H_cfg_split` (verbatim the frozen statement of `cfg_split`, at universe `u`).
It does **not** import `SCHeatNodes`.

Proof (heat.md (H11): "splitting the edge into two directed conditional probabilities"). Write
`T = subtree S [i]` and `W₀ = Σ_{I ∈ Cfg(S∖T), [] ∉ I} wt I`. Apply `cfg_split S lam [i]` twice
(`[i].dropLast = []`):
* with `F(out, in) = σ_{[i]}(in)`: `Σ_{I} wt I · σ_{[i]}(I) = W₀ · Σ_{J ∈ Cfg T} wt J σ_{[i]}(J)`
  (the branch `[] ∈ out` sums over `Cfg (T.erase [i])`, where `σ_{[i]} = 0`);
* with `F(out, in) = 1{[] ∉ out}`: `Z(S) − Σ_I wt I · σ_o(I) = W₀ · Z(T)` (`[] ∉ T`).
The ratio gives `μ(σ_{[i]}) = (1 − μ(σ_o)) · p_{[i]}`; the partition functions are positive
(`Z ≥ wt ∅ = 1`, activities nonnegative on `S`). No case split on `[i] ∈ S` is needed.

Reused: `SCAn.Poisson.mem_indepSets_iff` (configurations are independent subsets of `S`),
`SCClock.empty_mem_indepSets` (root module `SCClockHC`; the empty configuration), the
definitions `wt`, `hcZ`, `hcE`, `marg`, `ind`, `subtree`, `occMsg` of `SCHeatDefs`; Mathlib
`Finset.single_le_sum`, `Finset.prod_nonneg`, `Finset.sum_mul`, `Finset.sum_congr`.
-/

noncomputable section

open Finset

universe u

namespace CritFPTAS.SCHeat

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson

section MargNbr

variable {α : Type u} [Fintype α] [DecidableEq α]

/-- A configuration of `T` is a subset of `T`. -/
private lemma marg_nbr_sub {T : Finset (List α)} (I : Cfg T) : I.1 ⊆ T :=
  ((mem_indepSets_iff (treeG α)).1 I.2).1

/-- Hard-core weights are nonnegative when the activities are nonnegative on `S ⊇ T`. -/
private lemma marg_nbr_wt_nonneg {S T : Finset (List α)} (hT : T ⊆ S) {lam : List α → ℝ}
    (hlam : ∀ v ∈ S, 0 ≤ lam v) (I : Cfg T) : 0 ≤ wt T lam I :=
  prod_nonneg fun v hv => hlam v (hT (marg_nbr_sub I hv))

/-- The partition function is positive: `Z(T) ≥ wt ∅ = 1`. -/
private lemma marg_nbr_Z_pos {S T : Finset (List α)} (hT : T ⊆ S) {lam : List α → ℝ}
    (hlam : ∀ v ∈ S, 0 ≤ lam v) : 0 < hcZ T lam := by
  have h0 : (∅ : Finset (List α)) ∈ indepSets (treeG α) T :=
    SCClock.empty_mem_indepSets (G := treeG α) T
  have hle := single_le_sum (f := fun I : Cfg T => wt T lam I)
    (fun I _ => marg_nbr_wt_nonneg hT hlam I) (mem_univ (⟨∅, h0⟩ : Cfg T))
  have hw : wt T lam ⟨∅, h0⟩ = 1 := by simp [wt, hcWt]
  unfold hcZ
  linarith

/-- **Neighbour marginal** (node `marg_nbr`; verbatim restatement of the frozen statement), from
the frozen statement `cfg_split` (hypothesis `H_cfg_split`). heat.md (H11): "A linear neighbor
observable costs a constant by splitting the edge into two directed conditional probabilities. Its
joint law is the product of the two directed Bernoulli laws restricted to exclude two ones." The
marginal of a neighbour `[i]` of the root is `(1 − μ(σ_o=1)) · p_{[i]}`. -/
theorem marg_nbr_proof
    (H_cfg_split : ∀ {α : Type u} [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ) (v : List α) (F : Finset (List α) → Finset (List α) → ℝ),
      ∑ I : Cfg S, wt S lam I * F (I.1 \ subtree S v) (I.1 ∩ subtree S v) =
        ∑ I : Cfg (S \ subtree S v), wt (S \ subtree S v) lam I *
          (if v ≠ [] ∧ v.dropLast ∈ I.1 then
            ∑ J : Cfg ((subtree S v).erase v), wt ((subtree S v).erase v) lam J * F I.1 J.1
          else ∑ J : Cfg (subtree S v), wt (subtree S v) lam J * F I.1 J.1))
    {α : Type u} [Fintype α] [DecidableEq α] (S : Finset (List α))
    (lam : List α → ℝ) (hlam : ∀ v ∈ S, 0 ≤ lam v) (i : α) :
    marg S lam [i] = (1 - marg S lam []) * occMsg S lam [i] := by
  have hTS : subtree S [i] ⊆ S := filter_subset _ _
  have hnil : ([] : List α) ∉ subtree S [i] := by
    intro h
    have := (mem_filter.1 h).2
    simp at this
  have hc : ∀ O : Finset (List α), ([i] ≠ [] ∧ [i].dropLast ∈ O) ↔ ([] : List α) ∈ O := by
    intro O; simp
  -- the outside weight `W₀`
  have h1 : ∑ I : Cfg S, wt S lam I * ind [i] I.1 =
      (∑ I : Cfg (S \ subtree S [i]), wt (S \ subtree S [i]) lam I *
          (if ([] : List α) ∈ I.1 then 0 else 1)) *
        ∑ J : Cfg (subtree S [i]), wt (subtree S [i]) lam J * ind [i] J.1 := by
    have hs := H_cfg_split S lam [i] (fun _ J => ind [i] J)
    simp only [hc] at hs
    have hl : ∀ I : Cfg S, ind [i] (I.1 ∩ subtree S [i]) = ind [i] I.1 := by
      intro I
      by_cases h : [i] ∈ I.1
      · have hS : [i] ∈ S := marg_nbr_sub I h
        have hT : [i] ∈ subtree S [i] := mem_filter.2 ⟨hS, List.prefix_refl _⟩
        simp [ind, h, hT]
      · simp [ind, h]
    have h0 : ∑ J : Cfg ((subtree S [i]).erase [i]),
        wt ((subtree S [i]).erase [i]) lam J * ind [i] J.1 = 0 := by
      refine sum_eq_zero fun J _ => ?_
      have : [i] ∉ J.1 := fun h => by
        have := marg_nbr_sub J h
        simp at this
      simp [ind, this]
    rw [sum_congr rfl fun I _ => by rw [hl I]] at hs
    rw [hs, sum_mul]
    refine sum_congr rfl fun I _ => ?_
    split_ifs with h
    · rw [h0]; ring
    · ring
  have h2 : hcZ S lam - ∑ I : Cfg S, wt S lam I * ind [] I.1 =
      (∑ I : Cfg (S \ subtree S [i]), wt (S \ subtree S [i]) lam I *
          (if ([] : List α) ∈ I.1 then 0 else 1)) * hcZ (subtree S [i]) lam := by
    have hs := H_cfg_split S lam [i]
      (fun O _ => if ([] : List α) ∈ O then (0 : ℝ) else 1)
    simp only [hc] at hs
    have hl : ∀ I : Cfg S, wt S lam I *
        (if ([] : List α) ∈ I.1 \ subtree S [i] then (0 : ℝ) else 1) =
          wt S lam I - wt S lam I * ind [] I.1 := by
      intro I
      by_cases h : ([] : List α) ∈ I.1
      · simp [ind, h, hnil]
      · simp [ind, h]
    rw [sum_congr rfl fun I _ => hl I, sum_sub_distrib] at hs
    unfold hcZ
    rw [hs, sum_mul]
    refine sum_congr rfl fun I _ => ?_
    split_ifs with h
    · simp
    · simp
  have hZ : 0 < hcZ S lam := marg_nbr_Z_pos (le_refl S) hlam
  have hZT : 0 < hcZ (subtree S [i]) lam := marg_nbr_Z_pos hTS hlam
  have e1 : 1 - hcE S lam (ind []) =
      (hcZ S lam - ∑ I : Cfg S, wt S lam I * ind [] I.1) / hcZ S lam := by
    unfold hcE
    field_simp
  show hcE S lam (ind [i]) = (1 - hcE S lam (ind [])) * hcE (subtree S [i]) lam (ind [i])
  rw [e1, h2]
  unfold hcE
  rw [h1]
  field_simp

end MargNbr

/-- The node `marg_nbr` under the §11.2 naming convention (`CritFPTAS.SCHeat.N.<node>`). -/
theorem N.marg_nbr
    (H_cfg_split : ∀ {α : Type u} [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ) (v : List α) (F : Finset (List α) → Finset (List α) → ℝ),
      ∑ I : Cfg S, wt S lam I * F (I.1 \ subtree S v) (I.1 ∩ subtree S v) =
        ∑ I : Cfg (S \ subtree S v), wt (S \ subtree S v) lam I *
          (if v ≠ [] ∧ v.dropLast ∈ I.1 then
            ∑ J : Cfg ((subtree S v).erase v), wt ((subtree S v).erase v) lam J * F I.1 J.1
          else ∑ J : Cfg (subtree S v), wt (subtree S v) lam J * F I.1 J.1))
    {α : Type u} [Fintype α] [DecidableEq α] (S : Finset (List α))
    (lam : List α → ℝ) (hlam : ∀ v ∈ S, 0 ≤ lam v) (i : α) :
    marg S lam [i] = (1 - marg S lam []) * occMsg S lam [i] :=
  marg_nbr_proof H_cfg_split S lam hlam i

end CritFPTAS.SCHeat
