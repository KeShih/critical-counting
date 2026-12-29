import CritFPTAS.SCTiesDefs

/-!
# SC-TIES node proof: `reaches_sink_iff` (`ties.md:3`, `cover.md:10–11,22`)
-/

noncomputable section

namespace CritFPTAS.SCTies.N

open Finset
open CritFPTAS.Probe2A2

private lemma reaches_sink_edge_iff {Row Word SetId : Type}
    (A : ArrowData Row Word SetId) {a b s : Row}
    (hs : arrowSucc A s = none) (he : A.edge a b) :
    Reaches A a s ↔ Reaches A b s := by
  constructor
  · intro h
    cases Relation.ReflTransGen.cases_head h with
    | inl hEq =>
        subst hEq
        rw [edge_iff_succ] at he
        rw [hs] at he
        cases he
    | inr hStep =>
        obtain ⟨u, hau, hus⟩ := hStep
        exact (edge_unique A hau he) ▸ hus
  · exact Relation.ReflTransGen.head he

private lemma reaches_sink_conn_iff {Row Word SetId : Type}
    (A : ArrowData Row Word SetId) {x y s : Row}
    (hs : arrowSucc A s = none) (hc : A.Conn x y) :
    Reaches A x s ↔ Reaches A y s := by
  induction hc with
  | refl => exact Iff.rfl
  | fwd _ he ih => exact ih.trans (reaches_sink_edge_iff A hs he)
  | bwd _ he ih => exact ih.trans (reaches_sink_edge_iff A hs he).symm

private lemma transGen_first_step {α : Type} {r : α → α → Prop} {a b : α}
    (h : Relation.TransGen r a b) : ∃ u, r a u ∧ (u = b ∨ Relation.TransGen r u b) := by
  induction h with
  | single hab => exact ⟨_, hab, Or.inl rfl⟩
  | tail _ hbc ih =>
      obtain ⟨u, hau, hub | hub⟩ := ih
      · exact ⟨u, hau, Or.inr (hub ▸ Relation.TransGen.single hbc)⟩
      · exact ⟨u, hau, Or.inr (Relation.TransGen.tail hub hbc)⟩

private lemma periodic_step {Row Word SetId : Type}
    (A : ArrowData Row Word SetId) {u v : Row}
    (hp : IsPeriodic A u) (he : A.edge u v) : IsPeriodic A v := by
  obtain ⟨w, huw, hw | hw⟩ := transGen_first_step hp
  · have hvu : v = u := (edge_unique A huw he).symm.trans hw
    exact hvu ▸ hp
  · have hwv : w = v := edge_unique A huw he
    subst hwv
    exact Relation.TransGen.tail hw he

private lemma periodic_of_reaches {Row Word SetId : Type}
    (A : ArrowData Row Word SetId) {u w : Row}
    (hr : Reaches A u w) (hp : IsPeriodic A u) : IsPeriodic A w := by
  induction hr with
  | refl => exact hp
  | tail _ he ih => exact periodic_step A ih he

/-- Sink component structure: unique sink, reachability, no periodic rows, singleton when unhit (`ties.md:3`, `cover.md:10–11,22`). -/
theorem reaches_sink_iff_proof : ReachesSinkStmt := by
  intro Row Word SetId _ _ A c s hs
  classical
  have hsmem : s ∈ compRows A c ∧ arrowSucc A s = none := by
    simpa [compSinks] using hs
  have hreach : ∀ x ∈ compRows A c, Reaches A x s := by
    intro x hx
    have hconn : A.Conn x s := compRows_conn A c hx hsmem.1
    exact (reaches_sink_conn_iff A hsmem.2 hconn).mpr .refl
  refine ⟨?_, hreach, ?_, ?_⟩
  · intro s' hs'
    have hs'mem : s' ∈ compRows A c ∧ arrowSucc A s' = none := by
      simpa [compSinks] using hs'
    cases Relation.ReflTransGen.cases_head (hreach s' hs'mem.1) with
    | inl hEq => exact hEq
    | inr hStep =>
        obtain ⟨u, he, -⟩ := hStep
        rw [edge_iff_succ, hs'mem.2] at he
        cases he
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    have hv' : v ∈ compRows A c ∧ IsPeriodic A v := by simpa [compPer] using hv
    have hps : IsPeriodic A s := periodic_of_reaches A (hreach v hv'.1) hv'.2
    obtain ⟨u, he, -⟩ := transGen_first_step hps
    rw [edge_iff_succ, hsmem.2] at he; cases he
  · intro hno x hx
    rw [mem_singleton]
    cases Relation.ReflTransGen.cases_tail (hreach x hx) with
    | inl hEq => exact hEq.symm
    | inr hStep =>
        obtain ⟨u, -, hus⟩ := hStep
        exact absurd ⟨u, hus⟩ hno

end CritFPTAS.SCTies.N
