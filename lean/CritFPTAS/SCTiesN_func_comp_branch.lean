import CritFPTAS.SCTiesDefs

/-!
# SC-TIES node proof: `func_comp_branch` (`geometry.md:101`, `ties.md:56`)
-/

noncomputable section

namespace CritFPTAS.SCTies.N

open Finset
open CritFPTAS.Probe2A2

private lemma transGen_first {α : Type} {r : α → α → Prop} {a b : α}
    (h : Relation.TransGen r a b) : ∃ u, r a u ∧ (u = b ∨ Relation.TransGen r u b) := by
  induction h with
  | single hab => exact ⟨_, hab, Or.inl rfl⟩
  | tail _ hbc ih =>
      obtain ⟨u, hau, hub | hub⟩ := ih
      · exact ⟨u, hau, Or.inr (hub ▸ Relation.TransGen.single hbc)⟩
      · exact ⟨u, hau, Or.inr (Relation.TransGen.tail hub hbc)⟩

private lemma periodic_step' {Row Word SetId : Type}
    (A : ArrowData Row Word SetId) {u v : Row}
    (hp : IsPeriodic A u) (he : A.edge u v) : IsPeriodic A v := by
  obtain ⟨w, huw, hw | hw⟩ := transGen_first hp
  · have hvu : v = u := (edge_unique A huw he).symm.trans hw
    exact hvu ▸ hp
  · have hwv : w = v := edge_unique A huw he
    subst hwv
    exact Relation.TransGen.tail hw he

private lemma periodic_of_reaches' {Row Word SetId : Type}
    (A : ArrowData Row Word SetId) {u w : Row}
    (hr : Reaches A u w) (hp : IsPeriodic A u) : IsPeriodic A w := by
  induction hr with
  | refl => exact hp
  | tail _ he ih => exact periodic_step' A ih he

private lemma first_hit_per {Row Word SetId : Type} [Fintype Row] [DecidableEq Row]
    (A : ArrowData Row Word SetId) (c : WeakComp A) {u v : Row}
    (huv : Reaches A u v) (hu : u ∈ compRows A c) (hup : u ∉ compPer A c) (hv : v ∈ compPer A c) :
    ∃ (R w : Row), R ∈ compPer A c ∧ w ∈ compRows A c ∧ w ∉ compPer A c ∧
      Reaches A u w ∧ A.edge w R := by
  induction huv using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd hv hup
  | @head x y hxy hyz ih =>
      have hy_row : y ∈ compRows A c := compRows_closed A c hu hxy
      by_cases hyp : y ∈ compPer A c
      · exact ⟨y, x, hyp, hu, hup, .refl, hxy⟩
      · obtain ⟨R, w, hR, hw_row, hw_not, hyw, hwR⟩ := ih hy_row hyp
        exact ⟨R, w, hR, hw_row, hw_not, Relation.ReflTransGen.head hxy hyw, hwR⟩

/-- Off-cycle branch decomposition on a sink-free weak component (`geometry.md:101`, `ties.md:56`). -/
theorem func_comp_branch_proof : FuncCompBranchStmt := by
  intro Row Word SetId _ _ A c _ hreach u hu hup
  classical
  obtain ⟨v, hv, huv⟩ := hreach u hu
  obtain ⟨R, w, hR, hw_row, hw_not, huw, hwR⟩ := first_hit_per A c huv hu hup hv
  let Br : Finset Row := (compRows A c \ compPer A c).filter (fun x => Reaches A x w)
  have hw_mem : w ∈ Br := by
    simp only [Br, mem_filter, mem_sdiff]
    exact ⟨⟨hw_row, hw_not⟩, .refl⟩
  have hu_mem : u ∈ Br := by
    simp only [Br, mem_filter, mem_sdiff]
    exact ⟨⟨hu, hup⟩, huw⟩
  have hBr_sub : Br ⊆ compRows A c \ compPer A c := filter_subset _ _
  refine ⟨R, w, Br, hR, hw_mem, hu_mem, hBr_sub, hwR, ?_⟩
  intro x hx hxw
  simp only [Br, mem_filter, mem_sdiff] at hx
  obtain ⟨⟨hx_row, _⟩, hreach_xw⟩ := hx
  cases Relation.ReflTransGen.cases_head hreach_xw with
  | inl hEq => exact absurd hEq hxw
  | inr hStep =>
      obtain ⟨y, hxy, hyw⟩ := hStep
      have hy_row : y ∈ compRows A c := compRows_closed A c hx_row hxy
      have hy_not : y ∉ compPer A c := by
        intro hyp
        have hp_y : IsPeriodic A y := (mem_filter.mp hyp).2
        have hp_w : IsPeriodic A w := periodic_of_reaches' A hyw hp_y
        exact hw_not (mem_filter.mpr ⟨hw_row, hp_w⟩)
      refine ⟨y, ?_, hxy⟩
      simp only [Br, mem_filter, mem_sdiff]
      exact ⟨⟨hy_row, hy_not⟩, hyw⟩

end CritFPTAS.SCTies.N
