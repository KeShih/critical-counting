import CritFPTAS.Basic

/-!
# The hard-core partition function on induced subgraphs

`Z G λ S = ∑_{I ⊆ S independent} λ^{|I|}`, the partition function of the induced subgraph `G[S]`.
Source: `proof/algorithm.md` §1.
-/

namespace CritFPTAS

open Finset

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `I` is an independent set of `G`. -/
def IsIndep (I : Finset V) : Prop := ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y

instance : DecidablePred (IsIndep G) := fun I => by unfold IsIndep; infer_instance

/-- Independent subsets of `S`. -/
def indepSets (S : Finset V) : Finset (Finset V) := S.powerset.filter (IsIndep G)

/-- The hard-core partition function of the induced subgraph `G[S]` at activity `lam`. -/
noncomputable def Z (lam : ℝ) (S : Finset V) : ℝ := ∑ I ∈ indepSets G S, lam ^ I.card

/-- `S \ N[v]`: delete `v` and its neighbours. -/
def delN (S : Finset V) (v : V) : Finset V := (S.erase v).filter (fun u => ¬ G.Adj v u)

variable {G}

omit [DecidableEq V] in
private lemma pf_mem_indepSets {S I : Finset V} : I ∈ indepSets G S ↔ I ⊆ S ∧ IsIndep G I := by
  unfold indepSets; simp

omit [DecidableEq V] in
private lemma pf_empty_mem (S : Finset V) : (∅ : Finset V) ∈ indepSets G S := by
  rw [pf_mem_indepSets]
  exact ⟨empty_subset _, fun x hx => absurd hx (notMem_empty x)⟩

theorem Z_empty (lam : ℝ) : Z G lam ∅ = 1 := by
  have h : indepSets G (∅ : Finset V) = {∅} := by
    ext I
    rw [pf_mem_indepSets, mem_singleton]
    constructor
    · rintro ⟨h, -⟩; exact subset_empty.mp h
    · rintro rfl; exact ⟨empty_subset _, fun x hx => absurd hx (notMem_empty x)⟩
  unfold Z; rw [h, sum_singleton, card_empty, pow_zero]

theorem one_le_Z {lam : ℝ} (hl : 0 ≤ lam) (S : Finset V) : 1 ≤ Z G lam S := by
  unfold Z
  have := single_le_sum (f := fun I : Finset V => lam ^ I.card)
    (fun I _ => pow_nonneg hl _) (pf_empty_mem (G := G) S)
  simpa using this

theorem Z_pos {lam : ℝ} (hl : 0 ≤ lam) (S : Finset V) : 0 < Z G lam S :=
  lt_of_lt_of_le one_pos (one_le_Z hl S)

/-- The deletion recurrence `Z(S) = Z(S - v) + λ Z(S - N[v])`. -/
theorem Z_delete (lam : ℝ) {S : Finset V} {v : V} (hv : v ∈ S) :
    Z G lam S = Z G lam (S.erase v) + lam * Z G lam (delN G S v) := by
  unfold Z
  rw [← sum_filter_add_sum_filter_not (indepSets G S) (fun I => v ∈ I), add_comm]
  congr 1
  · -- sets avoiding v
    congr 1
    ext I
    rw [mem_filter, pf_mem_indepSets, pf_mem_indepSets]
    constructor
    · rintro ⟨⟨hIS, hI⟩, hvI⟩
      refine ⟨fun x hx => mem_erase.mpr ⟨fun h => hvI (h ▸ hx), hIS hx⟩, hI⟩
    · rintro ⟨hIS, hI⟩
      refine ⟨⟨fun x hx => (mem_erase.mp (hIS hx)).2, hI⟩, fun h => ?_⟩
      exact (mem_erase.mp (hIS h)).1 rfl
  · -- sets containing v
    rw [mul_sum]
    refine sum_bij' (fun I _ => I.erase v) (fun J _ => insert v J) ?_ ?_ ?_ ?_ ?_
    · intro I hI
      rw [mem_filter, pf_mem_indepSets] at hI
      obtain ⟨⟨hIS, hI⟩, hvI⟩ := hI
      rw [pf_mem_indepSets]
      refine ⟨fun u hu => ?_, fun x hx y hy => hI x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)⟩
      have hu' := mem_erase.mp hu
      unfold delN
      rw [mem_filter, mem_erase]
      exact ⟨⟨hu'.1, hIS hu'.2⟩, hI v hvI u hu'.2⟩
    · intro J hJ
      rw [pf_mem_indepSets] at hJ
      obtain ⟨hJS, hJ⟩ := hJ
      have hJS' : ∀ u ∈ J, u ≠ v ∧ u ∈ S ∧ ¬ G.Adj v u := by
        intro u hu
        have := hJS hu
        unfold delN at this
        rw [mem_filter, mem_erase] at this
        exact ⟨this.1.1, this.1.2, this.2⟩
      rw [mem_filter, pf_mem_indepSets]
      refine ⟨⟨?_, ?_⟩, mem_insert_self v J⟩
      · intro u hu
        rcases mem_insert.mp hu with rfl | hu
        · exact hv
        · exact (hJS' u hu).2.1
      · intro x hx y hy
        rcases mem_insert.mp hx with hx | hx <;> rcases mem_insert.mp hy with hy | hy
        · rw [hx, hy]; exact G.irrefl
        · rw [hx]; exact (hJS' y hy).2.2
        · rw [hy]; exact fun h => (hJS' x hx).2.2 h.symm
        · exact hJ x hx y hy
    · intro I hI
      exact insert_erase (mem_filter.mp hI).2
    · intro J hJ
      apply erase_insert
      intro hvJ
      rw [pf_mem_indepSets] at hJ
      have := hJ.1 hvJ
      unfold delN at this
      rw [mem_filter, mem_erase] at this
      exact this.1.1 rfl
    · intro I hI
      have hvI := (mem_filter.mp hI).2
      rw [← card_erase_add_one hvI, pow_succ']

theorem Z_mono {lam : ℝ} (hl : 0 ≤ lam) {S T : Finset V} (h : S ⊆ T) :
    Z G lam S ≤ Z G lam T := by
  unfold Z
  apply sum_le_sum_of_subset_of_nonneg
  · intro I hI
    rw [pf_mem_indepSets] at hI ⊢
    exact ⟨hI.1.trans h, hI.2⟩
  · intro I _ _
    exact pow_nonneg hl _

end CritFPTAS
