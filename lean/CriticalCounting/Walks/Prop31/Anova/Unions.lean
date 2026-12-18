import CriticalCounting.Walks.Prop31.Anova.Swaps

/-!
# Replacement differences of a function of a union (blueprint lemma A5)

Paper (§4, "Replacing intervals"): *"On the product of passing words compute a virtual readout on
their union of erasures ... A difference between two assignments is the difference of their
increments to the common union. Tensoring gives `2^R` signed addition differences, each based at a
full draw with independent opposite words on `Q`."*

Blueprint `B1-sec4.md`, A5: finite type `V`, maps `D_a : Ω_a → Finset V`, `E₀ : Finset V`,
`F : Finset V → ℂ`, `φ(ω) := F(E₀ ∪ ⋃_a D_a(ω_a))`.  Then for all `Q, ω, ω'`
`Δ_Q φ(ω,ω') = ∑_{σ} (-1)^{|σ|} ∑_{I ⊆ Q} (-1)^{|Q∖I|} F(E₀ ∪ ⋃_a D_a(ω^σ_a) ∪ ⋃_{j∈I} D_j(ω^{¬σ}_j))`.

Here `σ : Q → {0,1}` is encoded by the subset `Σ ⊆ Q` where `σ = 1`; `ω^σ = Σ.piecewise ω' ω`
(coordinates of `Σ` from `ω'`) and `ω^{¬σ} = (Q ∖ Σ).piecewise ω' ω`.  The sign
`(-1)^{|Q|+|I|}` equals `(-1)^{|Q∖I|}`.

Proof: exchange the sums; for `I ≠ ∅` pick `j ∈ I`: toggling `j ∈ Σ` does not change the set
(both `D_j(ω_j)` and `D_j(ω'_j)` are present) and flips the sign, so the inner sum vanishes; the
term `I = ∅` is `Δ_Q φ`.
-/

namespace CriticalCounting.Walks.Prop31.Anova

open Finset Function

set_option linter.unusedSectionVars false

universe u v w

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {Ω : ι → Type v} [∀ i, Fintype (Ω i)]
variable {V : Type w} [DecidableEq V]

/-- A function of a union: `φ(ω) = F(E₀ ∪ ⋃_a D_a(ω_a))`. -/
def unionFun (D : ∀ a, Ω a → Finset V) (E₀ : Finset V) (F : Finset V → ℂ) (ω : ∀ i, Ω i) : ℂ :=
  F (E₀ ∪ univ.biUnion (fun a => D a (ω a)))

/-- The set in the right side of A5. -/
def unionSet (D : ∀ a, Ω a → Finset V) (E₀ : Finset V) (Q Sg I : Finset ι)
    (ω ω' : ∀ i, Ω i) : Finset V :=
  E₀ ∪ univ.biUnion (fun a => D a (Sg.piecewise ω' ω a)) ∪
    I.biUnion (fun j => D j ((Q \ Sg).piecewise ω' ω j))

lemma unionSet_toggle (D : ∀ a, Ω a → Finset V) (E₀ : Finset V) {Q Sg I : Finset ι} {j : ι}
    (hjQ : j ∈ Q) (hjI : j ∈ I) (hjS : j ∉ Sg) (ω ω' : ∀ i, Ω i) :
    unionSet D E₀ Q (insert j Sg) I ω ω' = unionSet D E₀ Q Sg I ω ω' := by
  unfold unionSet
  rw [← insert_erase (mem_univ j), biUnion_insert, biUnion_insert, ← insert_erase hjI,
    biUnion_insert, biUnion_insert]
  have h1 : (univ.erase j).biUnion (fun a => D a ((insert j Sg).piecewise ω' ω a)) =
      (univ.erase j).biUnion (fun a => D a (Sg.piecewise ω' ω a)) :=
    biUnion_congr rfl fun a ha => by rw [piecewise_insert, update_of_ne (ne_of_mem_erase ha)]
  have h2 : (I.erase j).biUnion (fun i => D i ((Q \ insert j Sg).piecewise ω' ω i)) =
      (I.erase j).biUnion (fun i => D i ((Q \ Sg).piecewise ω' ω i)) := by
    refine biUnion_congr rfl fun i hi => ?_
    have hij := ne_of_mem_erase hi
    by_cases h : i ∈ Q \ Sg
    · have h' : i ∈ Q \ insert j Sg := by simp at h ⊢; exact ⟨h.1, hij, h.2⟩
      rw [piecewise_eq_of_mem _ _ _ h, piecewise_eq_of_mem _ _ _ h']
    · have h' : i ∉ Q \ insert j Sg := by simp at h ⊢; intro hq _; exact h hq
      rw [piecewise_eq_of_notMem _ _ _ h, piecewise_eq_of_notMem _ _ _ h']
  rw [h1, h2]
  have a1 : (insert j Sg).piecewise ω' ω j = ω' j := piecewise_eq_of_mem _ _ _ (mem_insert_self _ _)
  have a2 : Sg.piecewise ω' ω j = ω j := piecewise_eq_of_notMem _ _ _ hjS
  have a3 : (Q \ insert j Sg).piecewise ω' ω j = ω j :=
    piecewise_eq_of_notMem _ _ _ (by simp)
  have a4 : (Q \ Sg).piecewise ω' ω j = ω' j := piecewise_eq_of_mem _ _ _ (by simp [hjQ, hjS])
  rw [a1, a2, a3, a4]
  ext v
  simp only [mem_union]
  tauto

/-- Blueprint A5: tensoring of replacement differences for a function of a union. -/
theorem swapDiff_unionFun (D : ∀ a, Ω a → Finset V) (E₀ : Finset V) (F : Finset V → ℂ)
    (Q : Finset ι) (ω ω' : ∀ i, Ω i) :
    swapDiff Q (unionFun D E₀ F) ω ω' =
      ∑ Sg ∈ Q.powerset, (-1 : ℂ) ^ Sg.card *
        ∑ I ∈ Q.powerset, (-1 : ℂ) ^ (Q.card + I.card) * F (unionSet D E₀ Q Sg I ω ω') := by
  simp only [mul_sum]
  rw [sum_comm]
  rw [sum_eq_single_of_mem ∅ (empty_mem_powerset Q)]
  · unfold swapDiff unionFun unionSet
    refine sum_congr rfl fun Sg _ => ?_
    simp only [card_empty, add_zero, biUnion_empty, union_empty]
    ring
  · intro I hI hI0
    obtain ⟨j, hjI⟩ := nonempty_iff_ne_empty.2 hI0
    have hjQ : j ∈ Q := mem_powerset.1 hI hjI
    rw [← insert_erase hjQ, sum_powerset_insert (notMem_erase j Q), ← sum_add_distrib]
    refine sum_eq_zero fun Sg hSg => ?_
    have hjS : j ∉ Sg := fun h => notMem_erase j Q (mem_powerset.1 hSg h)
    rw [insert_erase hjQ, unionSet_toggle D E₀ hjQ hjI hjS, card_insert_of_notMem hjS]
    ring

end CriticalCounting.Walks.Prop31.Anova
