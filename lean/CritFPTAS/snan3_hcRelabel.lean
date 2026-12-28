import CritFPTAS.SCAnPoisson

/-!
# HC-RELABEL node (obligation `snan`, round 1, node 3)

Proof file for the frozen statement **HC-RELABEL**
`CritFPTAS.SCAn.Poisson.hc_poissonConst_relabel` (`CritFPTAS/SCAnAddStmt.lean`, l. 113; design
log `reports/SCAN-design.md` §11). Source, `words.md` §2: "the bounded blocks have finitely many
possible systems".

The public theorem `hc_poissonConst_relabel_node` has exactly the prover signature of the plan
template (`scratch/snan/PlanCheck.lean`). Its only extra hypothesis `hTRC` is the instance of the
frozen statement **PI-TRC** (`poissonConst_transport`) for the pair of systems
`(hcΩ H univ, hcΩ G S)`, the site embedding `τ` and the site set `univ`. The assembly
`snanFinal.lean` discharges it with
`fun e hμ hs => poissonConst_transport (μ' := hcWt G S lam) e τ hμ hs`.

Proof. Pins are deleted, so `τ` identifies the configurations of the copy on `Fin m` with those
of `(G, S)`: `I ↦ I.map τ`, with inverse `J ↦ {i | τ i ∈ J}` (`snan3_equiv`). Weights match by
`Finset.prod_map` and "agree off `v`" matches "agree off `τ v`" by `Finset.map_erase` and
`Finset.map_inj`. PI-TRC then gives the equality at the sites `univ.map τ = S`.

Remaining hypotheses: only `hTRC` (an instance of the frozen PI-TRC). Nothing else is open.

Reused: `CritFPTAS.SCAn.Poisson.{hcΩ, hcWt, hcAgree, poissonConst, mem_indepSets_iff}`
(`SCAnPoisson.lean`); Mathlib `Finset.mem_map`, `Finset.mem_map'`, `Finset.map_subset_map`,
`Finset.subset_univ`, `Finset.prod_map`, `Finset.map_erase`, `Finset.map_inj`, `Subtype.ext`.
-/

namespace CritFPTAS.SCAn.Poisson

open Finset

section Snan3

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ}
  (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] (τ : Fin m ↪ V)

omit [DecidableEq V] in
/-- The image under `τ` of an independent set of the copy `H` is independent in `G` and lies in
`univ.map τ`. -/
private theorem snan3_map_mem (hH : ∀ i j, H.Adj i j ↔ G.Adj (τ i) (τ j))
    (I : hcΩ H Finset.univ) : I.1.map τ ∈ indepSets G (Finset.univ.map τ) := by
  obtain ⟨-, hI⟩ := (mem_indepSets_iff H).1 I.2
  refine (mem_indepSets_iff G).2 ⟨Finset.map_subset_map.2 (Finset.subset_univ _), ?_⟩
  intro x hx y hy hxy
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hy
  exact hI i hi j hj ((hH i j).2 hxy)

/-- The `τ`-preimage of an independent set of `G` inside `univ.map τ` is independent in `H`. -/
private theorem snan3_filter_mem (hH : ∀ i j, H.Adj i j ↔ G.Adj (τ i) (τ j))
    (J : hcΩ G (Finset.univ.map τ)) :
    Finset.univ.filter (fun i => τ i ∈ J.1) ∈ indepSets H Finset.univ := by
  obtain ⟨-, hJ⟩ := (mem_indepSets_iff G).1 J.2
  refine (mem_indepSets_iff H).2 ⟨Finset.subset_univ _, ?_⟩
  intro i hi j hj hij
  rw [Finset.mem_filter] at hi hj
  exact hJ _ hi.2 _ hj.2 ((hH i j).1 hij)

/-- The relabelling bijection of configurations, `I ↦ I.map τ`. -/
private def snan3_equiv (hH : ∀ i j, H.Adj i j ↔ G.Adj (τ i) (τ j)) :
    hcΩ H Finset.univ ≃ hcΩ G (Finset.univ.map τ) where
  toFun I := ⟨I.1.map τ, snan3_map_mem G H τ hH I⟩
  invFun J := ⟨Finset.univ.filter (fun i => τ i ∈ J.1), snan3_filter_mem G H τ hH J⟩
  left_inv I := by
    apply Subtype.ext
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map' τ]
  right_inv J := by
    apply Subtype.ext
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 ((mem_indepSets_iff G).1 J.2 |>.1 hx)
      exact ⟨i, hx, rfl⟩

private theorem snan3_equiv_val (hH : ∀ i j, H.Adj i j ↔ G.Adj (τ i) (τ j))
    (I : hcΩ H Finset.univ) : (snan3_equiv G H τ hH I).1 = I.1.map τ := rfl

end Snan3

/-- **HC-RELABEL node** (proved; prover signature of `PlanCheck.lean`). Source, `words.md` §2:
"the bounded blocks have finitely many possible systems".

A hard-core system `(G, S, λ)` (pins by deletion) has the same Poisson constant as its copy on
`Fin m`, given an enumeration `τ : Fin m ↪ V` with image `S` and the induced graph `H`. The
hypothesis `hTRC` is the frozen PI-TRC (`poissonConst_transport`) specialised to this pair of
systems; the relabelling `e` and its two relations are supplied here. -/
theorem hc_poissonConst_relabel_node {𝕜 V : Type*} [RCLike 𝕜] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (lam : V → ℝ) {m : ℕ} (H : SimpleGraph (Fin m))
    [DecidableRel H.Adj] (τ : Fin m ↪ V) (hτ : Finset.univ.map τ = S)
    (hH : ∀ i j, H.Adj i j ↔ G.Adj (τ i) (τ j))
    (hTRC : ∀ e : hcΩ H Finset.univ ≃ hcΩ G S,
      (∀ ω, hcWt G S lam (e ω) = hcWt H Finset.univ (fun i => lam (τ i)) ω) →
      (∀ v ∈ (Finset.univ : Finset (Fin m)), ∀ a b,
        hcAgree G S (τ v) (e a) (e b) ↔ hcAgree H Finset.univ v a b) →
      poissonConst (𝕜 := 𝕜) (hcWt G S lam) (hcAgree G S) (Finset.univ.map τ) =
        poissonConst (𝕜 := 𝕜) (hcWt H Finset.univ (fun i => lam (τ i))) (hcAgree H Finset.univ)
          Finset.univ) :
    poissonConst (𝕜 := 𝕜) (hcWt G S lam) (hcAgree G S) S =
      poissonConst (𝕜 := 𝕜) (hcWt H Finset.univ (fun i => lam (τ i))) (hcAgree H Finset.univ)
        Finset.univ := by
  subst hτ
  refine hTRC (snan3_equiv G H τ hH) (fun ω => ?_) (fun v _ a b => ?_)
  · unfold hcWt
    rw [snan3_equiv_val]
    exact Finset.prod_map _ _ _
  · unfold hcAgree
    rw [snan3_equiv_val, snan3_equiv_val, ← Finset.map_erase, ← Finset.map_erase, Finset.map_inj]

end CritFPTAS.SCAn.Poisson
