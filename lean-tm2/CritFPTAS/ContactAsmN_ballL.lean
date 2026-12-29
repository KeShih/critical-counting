import CritFPTAS.ContactAsmDefsNodes

/-!
# CONTACT-ASM nodes CA-B1 `ballL_sub` and CA-B2 `ballL_complete` (proved)

Frozen statements: `ContactAsmNodes.lean` (`P_ballL_sub`, `P_ballL_complete`,
ContactAsmDefsNodes.lean). Design log `formalization/reports/CONTACTASM-design.md` §4.
* soundness: every searched dart has its head in `S`, one more `G[S]`-step away per round;
* completeness: from a *valid* dart (`(p = none → c = root) ∧ (p = some y → c ~ y)`, the run
  invariant Process.lean:99) the slot cover (Process.lean:33) and the reverse dart reach every
  `G[S]`-neighbour, and valid darts have valid successors.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.ContactAsm.N

open CritFPTAS.KEnum

variable {d : ℕ} {V : Type} [Fintype V] [DecidableEq V]

theorem ballIter_succ (P : DirectedProblem V d) (k : ℕ) (L : List (Option V × V)) :
    ballIter P (k + 1) L = ballIter P k (ballStep P L) := rfl

theorem mem_ballStep {P : DirectedProblem V d} {L : List (Option V × V)} {δ : Option V × V} :
    δ ∈ ballStep P L ↔ ∃ x ∈ L, δ = x ∨ δ ∈ dartSucc P x ∨ δ ∈ dartRev P x := by
  simp [ballStep, List.mem_flatMap]

theorem mem_dartRev {P : DirectedProblem V d} {x δ : Option V × V} :
    δ ∈ dartRev P x ↔ ∃ y, x.1 = some y ∧ y ∈ P.S ∧ P.G.Adj x.2 y ∧ δ = (some x.2, y) := by
  unfold dartRev
  rcases x with ⟨_ | y, c⟩
  · simp
  · by_cases h : y ∈ P.S ∧ P.G.Adj c y
    · simp [h]
    · simp only [if_neg h, List.not_mem_nil, false_iff, not_exists, not_and]
      intro y' hy h1 h2 _
      simp only [Option.some.injEq] at hy
      subst hy
      exact h ⟨h1, h2⟩

/-- Soundness invariant: heads in `S`, within `m + k` steps of `c`. -/
theorem ballIter_inv (P : DirectedProblem V d) (c : V) :
    ∀ (k m : ℕ) (L : List (Option V × V)), (∀ δ ∈ L, δ.2 ∈ P.S ∧ δ.2 ∈ P.gsBall m c) →
      ∀ δ ∈ ballIter P k L, δ.2 ∈ P.S ∧ δ.2 ∈ P.gsBall (m + k) c
  | 0, m, L, h => fun δ hδ => by simpa using h δ hδ
  | k + 1, m, L, h => by
    have h' : ∀ δ ∈ ballStep P L, δ.2 ∈ P.S ∧ δ.2 ∈ P.gsBall (m + 1) c := by
      intro δ hδ
      obtain ⟨x, hx, hδ⟩ := mem_ballStep.1 hδ
      obtain ⟨hxS, hxB⟩ := h x hx
      rcases hδ with rfl | hδ | hδ
      · exact ⟨hxS, P.gsBall_mono (by omega) c hxB⟩
      · obtain ⟨j, u, hj, huS, rfl⟩ := mem_dartSucc.1 hδ
        exact ⟨huS, P.mem_gsBall_succ_of_adj hxB ⟨(P.slot_adj _ _ _ _ hj).1, hxS, huS⟩⟩
      · obtain ⟨y, -, hyS, hadj, rfl⟩ := mem_dartRev.1 hδ
        exact ⟨hyS, P.mem_gsBall_succ_of_adj hxB ⟨hadj, hxS, hyS⟩⟩
    intro δ hδ
    have := ballIter_inv P c k (m + 1) (ballStep P L) h' δ (by rwa [ballIter_succ] at hδ)
    rwa [show m + 1 + k = m + (k + 1) by omega] at this

/-- **CA-B1.** -/
theorem ballL_sub : P_ballL_sub (d := d) := by
  intro V _ _ P r p c z
  unfold ballL
  split_ifs with hc
  · intro hz
    obtain ⟨δ, hδ, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hz)
    have := ballIter_inv P c r 0 [(p, c)] (by simp [hc, P.mem_gsBall_self]) δ hδ
    simpa using this.2
  · intro hz
    rw [List.mem_singleton.1 hz]
    exact P.mem_gsBall_self r c

/-- A valid dart. -/
def ValidD (P : DirectedProblem V d) (δ : Option V × V) : Prop :=
  δ.2 ∈ P.S ∧ (δ.1 = none → δ.2 = P.root) ∧ ∀ y, δ.1 = some y → P.G.Adj δ.2 y

theorem mem_ballIter_of_mem (P : DirectedProblem V d) :
    ∀ (k : ℕ) {L : List (Option V × V)} {δ : Option V × V}, δ ∈ L → δ ∈ ballIter P k L
  | 0, _, _, h => h
  | k + 1, L, δ, h => by
    rw [ballIter_succ]
    exact mem_ballIter_of_mem P k (mem_ballStep.2 ⟨δ, h, Or.inl rfl⟩)

/-- Completeness invariant: from a valid listed dart, the ball of radius `k` around its head is
covered by the heads after `k` rounds. -/
theorem ballIter_complete (P : DirectedProblem V d) :
    ∀ (k : ℕ) (L : List (Option V × V)) (δ : Option V × V), δ ∈ L → ValidD P δ →
      ∀ z ∈ P.gsBall k δ.2, ∃ δ' ∈ ballIter P k L, δ'.2 = z
  | 0, L, δ, hδ, _, z, hz => by
    have : z = δ.2 := by simpa [DirectedProblem.gsBall] using hz
    exact ⟨δ, hδ, this.symm⟩
  | k + 1, L, δ, hδ, hv, z, hz => by
    rw [ballIter_succ]
    have hz' : z ∈ insert δ.2 ((P.GS.neighborFinset δ.2).biUnion fun x => P.gsBall k x) := hz
    rcases Finset.mem_insert.1 hz' with rfl | hz'
    · exact ballIter_complete P k (ballStep P L) δ (mem_ballStep.2 ⟨δ, hδ, Or.inl rfl⟩) hv _
        (P.mem_gsBall_self k _)
    · obtain ⟨u, hu, hzu⟩ := Finset.mem_biUnion.1 hz'
      have hadj : P.GS.Adj δ.2 u := (SimpleGraph.mem_neighborFinset _ _ _).1 hu
      obtain ⟨hG, hxS, huS⟩ := hadj
      have hv' : ValidD P (some δ.2, u) :=
        ⟨huS, fun h => absurd h (by simp), fun y hy => by
          simp only [Option.some.injEq] at hy
          subst hy
          exact hG.symm⟩
      by_cases hp : δ.1 = some u
      · have hmem : (some δ.2, u) ∈ ballStep P L :=
          mem_ballStep.2 ⟨δ, hδ, Or.inr (Or.inr (mem_dartRev.2 ⟨u, hp, huS, hG, rfl⟩))⟩
        exact ballIter_complete P k (ballStep P L) _ hmem hv' z hzu
      · obtain ⟨j, hj⟩ := P.slot_cover δ.2 δ.1 u huS hG hp hv.2.1 hv.2.2
        have hmem : (some δ.2, u) ∈ ballStep P L :=
          mem_ballStep.2 ⟨δ, hδ, Or.inr (Or.inl (mem_dartSucc.2 ⟨j, u, hj, huS, rfl⟩))⟩
        exact ballIter_complete P k (ballStep P L) _ hmem hv' z hzu

/-- **CA-B2.** -/
theorem ballL_complete : P_ballL_complete (d := d) := by
  intro V _ _ P t w st hst r z hz
  have I := P.run_inv w st hst
  have hc : st.cur ∈ P.S := I.sub I.cur_mem
  have hv : ValidD P (st.pred, st.cur) := ⟨hc, I.root, I.adj⟩
  obtain ⟨δ', hδ', h'⟩ := ballIter_complete P r [(st.pred, st.cur)] (st.pred, st.cur)
    (List.mem_singleton_self _) hv z hz
  unfold ballL
  rw [if_pos hc]
  exact List.mem_dedup.2 (List.mem_map.2 ⟨δ', hδ', h'⟩)

end CritFPTAS.ContactAsm.N
