import CriticalCounting.Ising.SpinePresentation
import CriticalCounting.Ising.PortEvents.GraphFirst

/-!
# Finite Ising input: construct and validate the port assignment

Give edge i as an ordered pair (l i, r i), in either orientation.
Index the 2b edge ends by the usual disjoint-sum order. Each port
read counts the preceding ends at the same vertex; no sorted array
or cached lookup is presumed. Testing that these counts are below Δ
involves only the input integer arrays.
Simple-graph data, the edge bijection and the chosen quotient orientation
are used in the theorem alone.

Integration notes (review 2026-12-13). Supplies `injective` (endPort injectivity) and a `Presents` witness (`assignment`) from raw arrays, used by SpineFinite. `fits` is a port-range guard, not a simplicity test.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-arrays (sha256 87f4c3c4...); rechecked here.
-/

open Finset
set_option linter.unusedSectionVars false
namespace CriticalCounting.Ising.Spine.Plan.ArrayInput
open WeightedMultigraph PortEvents.RationalPort.FiniteGraph

abbrev End (b : ℕ) := Fin b ⊕ Fin b

def code {b : ℕ} : End b → Fin (b+b) := finSumFinEquiv
def edge {b : ℕ} : End b → Fin b := Sum.elim id id

variable {v b : ℕ} (l r : Fin b → Fin v) (q : Fin b → ℚ)

def owner : End b → Fin v := Sum.elim l r

def incident (x : Fin v) : Finset (End b) := univ.filter fun i => owner l r i = x

def beforeEnd (i : End b) : Finset (End b) :=
  (incident l r (owner l r i)).filter fun j => code j < code i

def slot (i : End b) := (beforeEnd l r i).card

def fits (Δ : ℕ) : Prop := ∀ i, slot l r i < Δ

instance fitsDec (Δ : ℕ) : Decidable (fits l r Δ) :=
  inferInstanceAs (Decidable (∀ i, slot l r i < Δ))

theorem self_incident (i : End b) : i ∈ incident l r (owner l r i) :=
  mem_filter.mpr ⟨mem_univ i,rfl⟩

theorem slot_lt_degree (i : End b) : slot l r i < (incident l r (owner l r i)).card := by
  apply card_lt_card
  refine ⟨filter_subset _ _, fun h => ?_⟩
  exact (lt_irrefl (code i)) (mem_filter.mp (h (self_incident l r i))).2

theorem slot_lt {i j : End b} (h : owner l r i = owner l r j)
    (hlt : code i < code j) : slot l r i < slot l r j := by
  apply card_lt_card
  unfold beforeEnd
  rw [h]
  refine ⟨fun a ha => ?_,fun hsub => ?_⟩
  · obtain ⟨ha,hat⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨ha, hat.trans hlt⟩
  · have hi : i ∈ incident l r (owner l r j) := mem_filter.mpr ⟨mem_univ i,h⟩
    exact (lt_irrefl (code i)) (mem_filter.mp (hsub (mem_filter.mpr ⟨hi,hlt⟩))).2

theorem slot_injective {i j : End b} (h : owner l r i = owner l r j)
    (hs : slot l r i = slot l r j) : i = j := by
  rcases lt_trichotomy (code i) (code j) with hlt | he | hgt
  · exact absurd hs (slot_lt l r h hlt).ne
  · exact finSumFinEquiv.injective he
  · exact absurd hs.symm (slot_lt l r h.symm hgt).ne

variable {Δ : ℕ} (ok : fits l r Δ)

def position (i : End b) : Fin Δ := ⟨slot l r i, ok i⟩

def left (i : Fin b) := position l r ok (.inl i)
def right (i : Fin b) := position l r ok (.inr i)

theorem attached (i : End b) :
    (graph l r q).endPort (left l r ok) (right l r ok) i =
      (owner l r i,position l r ok i) := by cases i <;> rfl

theorem injective :
    Function.Injective ((graph l r q).endPort (left l r ok) (right l r ok)) := by
  intro i j h
  rw [attached,attached,Prod.mk.injEq] at h
  exact slot_injective l r h.1 (congrArg Fin.val h.2)

section Semantics

variable {G : SimpleGraph (Fin v)} [DecidableRel G.Adj]
  (e : Fin b ≃ G.edgeSet) (ends : ∀ i, s(l i,r i) = (e i).val)

include ends in
theorem different (i : Fin b) : l i ≠ r i := by
  have h : G.Adj (l i) (r i) := by
    rw [← SimpleGraph.mem_edgeSet, ends i]
    exact (e i).property
  exact h.ne

include ends in
theorem at_end (i : End b) : owner l r i ∈ (e (edge i)).val := by
  rw [← ends]
  cases i
  · exact Sym2.mem_mk_left _ _
  · exact Sym2.mem_mk_right _ _

include ends in
theorem identify (i j : End b) (h : owner l r i = owner l r j)
    (he : edge i = edge j) : i = j := by
  cases i with
  | inl i =>
    cases j with
    | inl j => exact congrArg Sum.inl (show i = j from he)
    | inr j =>
      have hij : i = j := he
      subst j
      exact absurd h (different l r e ends i)
  | inr i =>
    cases j with
    | inl j =>
      have hij : i = j := he
      subst j
      exact absurd h.symm (different l r e ends i)
    | inr j => exact congrArg Sum.inr (show i = j from he)

include ends in
theorem incidence_bound (x : Fin v) : (incident l r x).card ≤ G.degree x := by
  have hx (j : ↥(incident l r x)) : owner l r j.val = x := (mem_filter.mp j.property).2
  have hm (j : ↥(incident l r x)) : x ∈ (e (edge j.val)).val := by
    have ha := at_end l r e ends j.val
    rw [hx j] at ha
    exact ha
  let f : ↥(incident l r x) → G.incidenceSet x := fun j =>
    ⟨(e (edge j.val)).val,(e (edge j.val)).property,hm j⟩
  have hf : Function.Injective f := by
    intro i j h
    have hv : (f i).val = (f j).val :=
      congrArg (fun y : G.incidenceSet x => y.val) h
    have he : e (edge i.val) = e (edge j.val) := Subtype.ext hv
    exact Subtype.ext (identify l r e ends i j ((hx i).trans (hx j).symm) (e.injective he))
  simpa only [Fintype.card_coe,G.card_incidenceSet_eq_degree] using
    Fintype.card_le_of_injective f hf

include ends in
theorem fit_of_degree (h : ∀ x, G.degree x ≤ Δ) : fits l r Δ := fun i =>
  (slot_lt_degree l r i).trans_le ((incidence_bound l r e ends _).trans (h _))

/-- The semantic assignment points to actual ends. It is unnecessary to
number the unordered edges in the same orientation as their representatives. -/
noncomputable def fromEdge (x : Fin v) (f : G.incidenceSet x) : End b :=
  let i := e.symm ⟨f.val,f.property.1⟩
  if x = l i then .inl i else .inr i

theorem fromEdge_edge (x : Fin v) (f : G.incidenceSet x) :
    (e (edge (fromEdge l e x f))).val = f.val := by
  unfold fromEdge
  dsimp only
  split <;> simp [edge]

include ends in
theorem fromEdge_owner (x : Fin v) (f : G.incidenceSet x) :
    owner l r (fromEdge l e x f) = x := by
  let i := e.symm ⟨f.val,f.property.1⟩
  have hx : x ∈ s(l i,r i) := by
    rw [ends,show e i = ⟨f.val,f.property.1⟩ from e.apply_symm_apply _]
    exact f.property.2
  change owner l r (if x = l i then .inl i else .inr i) = x
  split
  next h => exact h.symm
  next h => exact ((Sym2.mem_iff.mp hx).resolve_left h).symm

include ends in
theorem assignment {t : Sym2 (Fin v) → ℝ} (weights : ∀ i, (q i:ℝ) = t (e i).val) :
    ∃ P : PortAssignment G Δ, Presents (graph l r q) (left l r ok) (right l r ok) t P := by
  let P : PortAssignment G Δ := fun x =>
    { toFun := fun f => position l r ok (fromEdge l e x f)
      inj' := by
        intro f g h
        have hh := slot_injective l r
          ((fromEdge_owner l r e ends x f).trans (fromEdge_owner l r e ends x g).symm)
          (congrArg Fin.val h)
        refine Subtype.ext ?_
        rw [← fromEdge_edge l e x f, hh, fromEdge_edge] }
  refine ⟨P,e,fun i => ⟨weights i,?_⟩⟩
  have hne := different l r e ends i
  have he : s(l i,r i) = s((e i).val.out.1,(e i).val.out.2) :=
    (ends i).trans (mk_out_fst_out_snd _).symm
  have key (x : Fin v) (h : (e i).val ∈ G.incidenceSet x) :
      P x ⟨(e i).val,h⟩ = if x = l i then left l r ok i else right l r ok i := by
    change position l r ok
      (if x = l (e.symm (e i)) then .inl (e.symm (e i)) else .inr (e.symm (e i))) = _
    rw [Equiv.symm_apply_apply]
    split <;> rfl
  have hF : portFst P (e i) =
      if (e i).val.out.1 = l i then left l r ok i else right l r ok i :=
    key _ ⟨(e i).property,Sym2.out_fst_mem _⟩
  have hS : portSnd P (e i) =
      if (e i).val.out.2 = l i then left l r ok i else right l r ok i :=
    key _ ⟨(e i).property,Sym2.out_snd_mem _⟩
  change s((l i,left l r ok i),(r i,right l r ok i)) = _
  rw [hF,hS]
  rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rw [if_pos h₁.symm,if_neg (show (e i).val.out.2 ≠ l i by rw [← h₂];exact hne.symm)]
    exact Sym2.eq_iff.mpr (Or.inl ⟨Prod.ext h₁ rfl,Prod.ext h₂ rfl⟩)
  · rw [if_pos h₁.symm,if_neg (show (e i).val.out.1 ≠ l i by rw [← h₂];exact hne.symm)]
    exact Sym2.eq_iff.mpr (Or.inr ⟨Prod.ext h₁ rfl,Prod.ext h₂ rfl⟩)

end Semantics
end CriticalCounting.Ising.Spine.Plan.ArrayInput
