import CritFPTAS.SCAnPoisson

/-!
# snan node 4, HC-UNIF: one Poisson constant for all small hard-core systems

Obligation `snan`, round 1, node **HC-UNIF**. Frozen statement:
`CritFPTAS.SCAn.Poisson.hc_poissonConst_uniform` (`CritFPTAS/SCAnAddStmt.lean:129`). Plan and
prover signature: `reports/SCAN-design.md` §11.2–§11.3 and the node stub in
`scratch/snan/PlanCheck.lean`.

## Source

`proof/words.md` §2, proof of (W4): "The operator is positive definite there by connectivity of
flips, and the bounded blocks have finitely many possible systems"; `proof/projection.md` §1.1:
"bounded linear maps on finitely many assignments".

## Content

`hc_poissonConst_uniform_node` (exactly the `PlanCheck.lean` signature). Its single hypothesis
`hREL` is the frozen statement HC-RELABEL (`hc_poissonConst_relabel`) at this `𝕜` and universe
`u`; the assembler discharges it by applying the frozen theorem (term in the mock assembly of
`PlanCheck.lean`). No other hypothesis.

Proof. The constant is the explicit finite sum
`C = Σ_{m ≤ k} Σ_{H : SimpleGraph (Fin m)} Σ_{ℓ : Fin m → Λ} poissonConst (hcWt H univ ℓ) …`
(classical decidability of `H.Adj`). Each term is an operator norm, so `C ≥ 0`. A system
`(G, S, λ)` with `|S| ≤ k` and `λ(S) ⊆ Λ` is relabelled along the enumeration
`τ i = S.equivFin.symm i` onto `Fin |S|` with graph `G.comap τ` and activities `λ ∘ τ` (HC-RELABEL);
that copy is one term of `C`.

## Status

Proved (no `sorry`), assuming only HC-RELABEL as the explicit hypothesis `hREL`. Axioms
`propext, Classical.choice, Quot.sound` (checked in the scratch
`scratch/snan/hcunif/Check.lean`, which also composes the node with
the frozen HC-RELABEL statement into the frozen HC-UNIF statement, verbatim).
-/

universe u

namespace CritFPTAS.SCAn.Poisson

open Finset

/-- The enumeration `Fin |S| ↪ V` of a finite site set `S`, by `S.equivFin`. -/
private noncomputable def snan4_enum {V : Type*} (S : Finset V) : Fin S.card ↪ V :=
  ⟨fun i => (S.equivFin.symm i : V), Subtype.val_injective.comp (Equiv.injective _)⟩

/-- The enumeration has image `S`. -/
private theorem snan4_enum_map {V : Type*} (S : Finset V) : univ.map (snan4_enum S) = S := by
  ext x
  simp only [mem_map, mem_univ, true_and, snan4_enum, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨i, rfl⟩
    exact (S.equivFin.symm i).2
  · intro hx
    exact ⟨S.equivFin ⟨x, hx⟩, by simp⟩

/-- **HC-UNIF node** (may assume HC-RELABEL at this `𝕜` and universe). Signature exactly as in
`PlanCheck.lean`; `hREL` is an instance of the frozen statement `hc_poissonConst_relabel`. -/
theorem hc_poissonConst_uniform_node {𝕜 : Type*} [RCLike 𝕜] (Λ : Finset ℝ) (k : ℕ)
    (hREL : ∀ (V : Type u) [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (S : Finset V) (lam : V → ℝ) {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
      (τ : Fin m ↪ V), Finset.univ.map τ = S → (∀ i j, H.Adj i j ↔ G.Adj (τ i) (τ j)) →
      poissonConst (𝕜 := 𝕜) (hcWt G S lam) (hcAgree G S) S =
        poissonConst (𝕜 := 𝕜) (hcWt H Finset.univ (fun i => lam (τ i))) (hcAgree H Finset.univ)
          Finset.univ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Type u) [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (S : Finset V) (lam : V → ℝ), S.card ≤ k → (∀ v ∈ S, lam v ∈ Λ) →
        poissonConst (𝕜 := 𝕜) (hcWt G S lam) (hcAgree G S) S ≤ C := by
  classical
  refine ⟨∑ m ∈ range (k + 1), ∑ H : SimpleGraph (Fin m), ∑ ℓ : Fin m → Λ,
      poissonConst (𝕜 := 𝕜) (hcWt H univ (fun i => (ℓ i : ℝ))) (hcAgree H univ) univ, ?_, ?_⟩
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _
  -- every system on `Fin m` (`m ≤ k`, classical decidability of `H.Adj`) is one term of `C`
  have key : ∀ m, m ≤ k → ∀ (H : SimpleGraph (Fin m)) (ℓ : Fin m → Λ),
      poissonConst (𝕜 := 𝕜) (hcWt H univ (fun i => (ℓ i : ℝ))) (hcAgree H univ) univ ≤
        ∑ m ∈ range (k + 1), ∑ H : SimpleGraph (Fin m), ∑ ℓ : Fin m → Λ,
          poissonConst (𝕜 := 𝕜) (hcWt H univ (fun i => (ℓ i : ℝ))) (hcAgree H univ) univ := by
    intro m hm H ℓ
    refine le_trans ?_ (single_le_sum (f := fun m => ∑ H : SimpleGraph (Fin m), ∑ ℓ : Fin m → Λ,
        poissonConst (𝕜 := 𝕜) (hcWt H univ (fun i => (ℓ i : ℝ))) (hcAgree H univ) univ)
      (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _)
      (mem_range.2 (Nat.lt_succ_of_le hm)))
    refine le_trans ?_ (single_le_sum (f := fun H : SimpleGraph (Fin m) => ∑ ℓ : Fin m → Λ,
        poissonConst (𝕜 := 𝕜) (hcWt H univ (fun i => (ℓ i : ℝ))) (hcAgree H univ) univ)
      (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (mem_univ H))
    exact single_le_sum (f := fun ℓ : Fin m → Λ =>
        poissonConst (𝕜 := 𝕜) (hcWt H univ (fun i => (ℓ i : ℝ))) (hcAgree H univ) univ)
      (fun _ _ => norm_nonneg _) (mem_univ ℓ)
  intro V _ G _ S lam hk hΛ
  let τ : Fin S.card ↪ V := snan4_enum S
  have hτ : univ.map τ = S := snan4_enum_map S
  have hτS : ∀ i, τ i ∈ S := fun i => (S.equivFin.symm i).2
  let ℓ : Fin S.card → Λ := fun i => ⟨lam (τ i), hΛ _ (hτS i)⟩
  -- relabel onto `Fin |S|` (HC-RELABEL), with the classical decidability instance used in `C`
  rw [@hREL V _ G _ S lam S.card (G.comap τ) (fun a b => Classical.propDecidable _) τ hτ
    (fun _ _ => Iff.rfl)]
  exact key S.card hk (G.comap τ) ℓ

end CritFPTAS.SCAn.Poisson
