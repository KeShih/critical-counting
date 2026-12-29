import CritFPTAS.SCGenAPI

/-!
# SCGEN node `covFf_eq_one_step` (obligation `sngen`, ORDERED-PATH function family, round 1)

Proof of the frozen statement `CritFPTAS.SCGen.covFf_eq_one_step` (`SCGenOrdPathFun.lean:54`, node
**OPF-COV1**; `may_assume`: none).  Node-file convention of `reports/SCGEN-design.md` §12.2:
imports the sorry-free family module `CritFPTAS.SCGenAPI` only (never the template
`SCGenOrdPathFun`), namespace `CritFPTAS.SCGen.N`, the family's `open`/`variable` lines.

Source (template docstring, quoted): "**OPF-COV1** one step of the function covariance (clocks §2
"start a covariance descent at `z`"): `Cov_T(σ_i, f) = V(p_i) Δ_T(i, f)`."  Source sentence
(`proof/clocks.md` §2 `:70`): "For the column at `z`, start a covariance descent at `z`, stopping at
first entrance to a given function's support and bounding its conditional oscillation by a
constant."

Proof (the pattern of `covf_eq_one_step`, `SCGenOrdPath`, with `f` in place of `σ_j`).  Write
`Z = Z(T)`, `Z₀ = Z(T − i)`, `Z₁ = Z(T − N[i])`, `S₀ = Σ_{J ⊆ T−i} w(J) f(J)`,
`S₁ = Σ_{J ⊆ T−N[i]} w(J) f(J ∪ {i})`.  Pinning (`sum_pin`) gives `E_T[σ_i f] = b_i S₁ / Z`,
splitting (`sum_split`) gives `E_T f = (S₀ + b_i S₁) / Z`, and `p_i = b_i Z₁ / Z` (`occf_self`,
`occf_eq_Ef`).  With `Z = Z₀ + b_i Z₁` (`Zf_delete`) both sides equal `b_i (Z₀ S₁ − Z₁ S₀) / Z²`
(`field_simp`, `ring`); the three partition functions are nonzero by `hZ` (`erase_subset`,
`delN_subset`).

Reused (exact names): `CritFPTAS.SCGen.Ef`, `covFf`, `opDeltaF`, `occf_eq_Ef` (SCGenAPI);
`CritFPTAS.SCGen.Zf`, `occf`, `varf`, `sum_pin`, `sum_split`, `occf_self`, `Zf_delete`,
`delN_subset` (SCGenOrdPath); `CritFPTAS.indepSets`, `CritFPTAS.delN` (main line); Mathlib
`Finset.sum_filter`, `Finset.sum_congr`, `Finset.erase_subset`, `Finset.Subset.refl`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCGen.N

open Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {K : Type*} [Field K]

/-- **OPF-COV1** one step of the function covariance (clocks §2 "start a covariance descent at
`z`"): `Cov_T(σ_i, f) = V(p_i) Δ_T(i, f)`. -/
theorem covFf_eq_one_step (b : V → K) {T : Finset V} {i : V} (hi : i ∈ T) (f : Finset V → K)
    (hZ : ∀ R ⊆ T, Zf G b R ≠ 0) :
    covFf G b T i f = varf G b T i * opDeltaF G b T i f := by
  have hT := hZ T (Subset.refl T)
  have hTi : Zf G b (T.erase i) ≠ 0 := hZ _ (erase_subset i T)
  have hTN : Zf G b (delN G T i) ≠ 0 := hZ _ delN_subset
  -- `E_T[σ_i f] = b_i S₁ / Z` (pinning `σ_i = 1`)
  have h1 : Ef G b T (fun J => (if i ∈ J then 1 else 0) * f J) =
      b i * (∑ J ∈ indepSets G (delN G T i), (∏ u ∈ J, b u) * f (insert i J)) / Zf G b T := by
    unfold Ef
    congr 1
    rw [← sum_pin b hi f, sum_filter]
    exact sum_congr rfl fun J _ => by by_cases h : i ∈ J <;> simp [h]
  -- `E_T f = (S₀ + b_i S₁) / Z` (splitting on `σ_i`)
  have h2 : Ef G b T f = (∑ J ∈ indepSets G (T.erase i), (∏ u ∈ J, b u) * f J +
      b i * ∑ J ∈ indepSets G (delN G T i), (∏ u ∈ J, b u) * f (insert i J)) / Zf G b T := by
    unfold Ef
    rw [sum_split b hi f]
  -- `p_i = b_i Z₁ / Z`
  have h3 : Ef G b T (fun J => if i ∈ J then 1 else 0) = b i * Zf G b (delN G T i) / Zf G b T := by
    rw [← occf_eq_Ef, occf_self b hi]
  unfold covFf varf opDeltaF
  rw [h1, h2, h3, occf_self b hi]
  unfold Ef
  rw [Zf_delete (G := G) b hi] at hT ⊢
  generalize Zf G b (T.erase i) = Z₀ at hT hTi ⊢
  generalize Zf G b (delN G T i) = Z₁ at hT hTN ⊢
  generalize ∑ J ∈ indepSets G (T.erase i), (∏ u ∈ J, b u) * f J = S₀
  generalize ∑ J ∈ indepSets G (delN G T i), (∏ u ∈ J, b u) * f (insert i J) = S₁
  field_simp
  ring

/-- The node under the name requested by the node task (same type as `covFf_eq_one_step`). -/
theorem covFf_eq_one_step_proof (b : V → K) {T : Finset V} {i : V} (hi : i ∈ T)
    (f : Finset V → K) (hZ : ∀ R ⊆ T, Zf G b R ≠ 0) :
    covFf G b T i f = varf G b T i * opDeltaF G b T i f :=
  covFf_eq_one_step b hi f hZ

end CritFPTAS.SCGen.N
