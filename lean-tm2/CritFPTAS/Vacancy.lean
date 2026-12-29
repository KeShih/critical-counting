import CritFPTAS.PartitionFunction

/-!
# Vacancy probabilities and the ordered deletion identity (A1)

`vac G λ S v = Z(S - v)/Z(S)` is the probability that `v` is vacant in `G[S]` (it equals `1` when
`v ∉ S`, matching the convention `z_i = 1` at a failed slot in `proof/algorithm.md` (A1)).

Source: `proof/algorithm.md` §1 (A1), `paper/parts/ratios.tex` (eq:recurrence).
-/

namespace CritFPTAS

open Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

variable (G) in
/-- Vacancy probability of `v` in `G[S]`. -/
noncomputable def vac (lam : ℝ) (S : Finset V) (v : V) : ℝ := Z G lam (S.erase v) / Z G lam S

variable (G) in
/-- Product of vacancies along the successive deletion of the list `l` from `S`:
`seqVac S [u₁,…,u_k] = vac(S,u₁) · vac(S-u₁,u₂) ⋯`. -/
noncomputable def seqVac (lam : ℝ) : Finset V → List V → ℝ
  | _, [] => 1
  | S, u :: l => vac G lam S u * seqVac lam (S.erase u) l

/-- At an absent vertex the vacancy is `1`. Skeleton correction (2026-12-21): the hypothesis
`0 ≤ lam` was missing; without it the statement is false (`not_vac_of_not_mem`, `lam = -1`). -/
theorem vac_of_not_mem {lam : ℝ} (hl : 0 ≤ lam) {S : Finset V} {v : V} (hv : v ∉ S) :
    vac G lam S v = 1 := by
  unfold vac
  rw [Finset.erase_eq_of_notMem hv]
  exact div_self (Z_pos hl S).ne'

/-- Counterexample to `vac_of_not_mem` as stated (it needs `0 ≤ lam`). -/
theorem not_vac_of_not_mem : ¬ (∀ {lam : ℝ} {S : Finset (Fin 2)} {v : Fin 2}, v ∉ S →
    vac (⊥ : SimpleGraph (Fin 2)) lam S v = 1) := by
  intro h
  have h1 := h (lam := -1) (S := {0}) (v := 1) (by decide)
  have hS : indepSets (⊥ : SimpleGraph (Fin 2)) {0} = {∅, {0}} := by decide
  have hZ : Z (⊥ : SimpleGraph (Fin 2)) (-1) {0} = 0 := by
    rw [Z, hS, Finset.sum_insert (by decide)]; simp
  simp [vac, hZ] at h1

/-- `vac_of_not_mem` under `0 ≤ lam` (where `Z > 0`). -/
theorem vac_of_not_mem_of_nonneg {lam : ℝ} (hl : 0 ≤ lam) {S : Finset V} {v : V} (hv : v ∉ S) :
    vac G lam S v = 1 := by
  unfold vac
  rw [Finset.erase_eq_of_notMem hv]
  exact div_self (Z_pos hl S).ne'

theorem vac_pos {lam : ℝ} (hl : 0 ≤ lam) (S : Finset V) (v : V) : 0 < vac G lam S v := by
  unfold vac
  exact div_pos (Z_pos hl _) (Z_pos hl _)

theorem vac_le_one {lam : ℝ} (hl : 0 ≤ lam) (S : Finset V) (v : V) : vac G lam S v ≤ 1 := by
  unfold vac
  rw [div_le_one (Z_pos hl S)]
  exact Z_mono hl (Finset.erase_subset v S)

theorem inv_one_add_le_vac {lam : ℝ} (hl : 0 ≤ lam) (S : Finset V) (v : V) :
    1 / (1 + lam) ≤ vac G lam S v := by
  by_cases hv : v ∈ S
  · unfold vac
    have hE := Z_pos (G := G) hl (S.erase v)
    have hS := Z_pos (G := G) hl S
    have hD : Z G lam (delN G S v) ≤ Z G lam (S.erase v) :=
      Z_mono hl (Finset.filter_subset _ _)
    rw [div_le_div_iff₀ (by linarith) hS, Z_delete lam hv]
    nlinarith
  · rw [vac_of_not_mem_of_nonneg hl hv]
    rw [div_le_one (by linarith)]
    linarith

/-- Telescoping: the product of vacancies along successive deletions is a ratio of partition
functions. No `Nodup` hypothesis is needed (a repeated vertex contributes vacancy `1`). -/
theorem seqVac_eq {lam : ℝ} (hl : 0 ≤ lam) (S : Finset V) (l : List V) :
    seqVac G lam S l = Z G lam (S \ l.toFinset) / Z G lam S := by
  induction l generalizing S with
  | nil =>
    simp only [seqVac, List.toFinset_nil, Finset.sdiff_empty]
    exact (div_self (Z_pos hl S).ne').symm
  | cons u l ih =>
    simp only [seqVac, ih, vac]
    have hE := (Z_pos (G := G) hl (S.erase u)).ne'
    have hset : S.erase u \ l.toFinset = S \ (u :: l).toFinset := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_erase, List.toFinset_cons, Finset.mem_insert,
        List.mem_toFinset]
      tauto
    rw [hset]
    field_simp

theorem seqVac_pos {lam : ℝ} (hl : 0 ≤ lam) (S : Finset V) (l : List V) :
    0 < seqVac G lam S l := by
  rw [seqVac_eq hl]
  exact div_pos (Z_pos hl _) (Z_pos hl _)

theorem seqVac_le_one {lam : ℝ} (hl : 0 ≤ lam) (S : Finset V) (l : List V) :
    seqVac G lam S l ≤ 1 := by
  rw [seqVac_eq hl, div_le_one (Z_pos hl S)]
  exact Z_mono hl Finset.sdiff_subset

/-- **The ordered deletion identity (A1), graph form.** If `l` lists (in any order, possibly with
vertices outside `S` or repeated) exactly the neighbours of `v` inside `S - v`, then
`1/z(v) = 1 + λ ∏_i z_i`, where `z_i` is the vacancy of the `i`-th listed vertex after deleting
`v` and the earlier listed vertices. -/
theorem inv_vac_eq {lam : ℝ} (hl : 0 ≤ lam) {S : Finset V} {v : V} (hv : v ∈ S) (l : List V)
    (hnb : ∀ u ∈ S.erase v, u ∈ l ↔ G.Adj v u) :
    1 / vac G lam S v = 1 + lam * seqVac G lam (S.erase v) l := by
  have hset : S.erase v \ l.toFinset = delN G S v := by
    ext u
    simp only [delN, Finset.mem_sdiff, Finset.mem_filter, List.mem_toFinset]
    constructor
    · rintro ⟨hu, hnl⟩
      exact ⟨hu, fun h => hnl ((hnb u hu).2 h)⟩
    · rintro ⟨hu, hna⟩
      exact ⟨hu, fun h => hna ((hnb u hu).1 h)⟩
  have hE := (Z_pos (G := G) hl (S.erase v)).ne'
  rw [seqVac_eq hl, hset, vac, one_div_div, Z_delete lam hv]
  field_simp

end CritFPTAS
