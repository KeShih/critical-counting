import CritFPTAS.MSATabDefs

/-! Node `covIso_rev` (`MSATabNodes.lean:103`), proof: `pathsC P p u b = AH.simplePathsFrom P u b` at covered darts (`AHRevTable.lean:59`, `Process.lean:33`). -/

namespace CritFPTAS.MSATab

variable {V : Type} [DecidableEq V] {d : ℕ}

private theorem rev_gsAdj_of_mem_portsC (P : DirectedProblem V d) {q : Option V} {x y : V}
    (hy : y ∈ portsC P q x) : P.GS.Adj x y := by
  unfold portsC at hy
  rcases List.mem_append.1 hy with hr | hs
  · unfold revPort at hr
    rcases q with _ | z
    · simp at hr
    · dsimp only at hr
      split_ifs at hr with h
      · rw [List.mem_singleton.1 hr]
        exact ⟨h.2.2, h.1, h.2.1⟩
      · simp at hr
  · unfold slotPorts at hs
    split_ifs at hs with hxS
    · rw [List.mem_flatMap] at hs
      obtain ⟨j, -, hj⟩ := hs
      rcases hsl : P.slots x q j with _ | z
      · rw [hsl] at hj; simp at hj
      · rw [hsl] at hj
        dsimp only at hj
        split_ifs at hj with hzS
        · rw [List.mem_singleton.1 hj]
          exact ⟨(P.slot_adj x q j z hsl).1, hxS, hzS⟩
        · simp at hj
    · simp at hs

private theorem rev_mem_portsC_of_gsAdj (P : DirectedProblem V d) {q : Option V} {x y : V}
    (hqx : CovCtx P q x) (hadj : P.GS.Adj x y) : y ∈ portsC P q x := by
  obtain ⟨hG, hxS, hyS⟩ := hadj
  unfold portsC
  by_cases hqy : q = some y
  · apply List.mem_append_left
    subst hqy
    simp [revPort, hxS, hyS, hG]
  · apply List.mem_append_right
    obtain ⟨j, hj⟩ := P.slot_cover x q y hyS hG hqy hqx.2.1 (fun z hz => (hqx.2.2 z hz).2)
    unfold slotPorts
    rw [if_pos hxS, List.mem_flatMap]
    exact ⟨j, List.mem_finRange j, by simp [hj, hyS]⟩

private theorem rev_pathsIter_sound (P : DirectedProblem V d) (p : Option V) (u : V) :
    ∀ (b : ℕ) (e : List V × (Option V × V)), e ∈ pathsIter P p u b →
      e.1.length = b + 1 ∧ e.1.head? = some e.2.2 ∧ e.1.getLast? = some u ∧
        e.1.IsChain P.GS.Adj ∧ e.1.Nodup
  | 0, e, h => by
    simp only [pathsIter, List.mem_singleton] at h
    subst h
    exact ⟨rfl, rfl, rfl, List.isChain_singleton _, List.nodup_singleton _⟩
  | b + 1, e, h => by
    simp only [pathsIter, pathStep, List.mem_flatMap] at h
    obtain ⟨e', he', y, hy, hmem⟩ := h
    split_ifs at hmem with hye
    · simp at hmem
    · simp only [List.mem_singleton] at hmem
      subst hmem
      obtain ⟨hlen, hhead, hlast, hch, hnd⟩ := rev_pathsIter_sound P p u b e' he'
      have hadj : P.GS.Adj y e'.2.2 := (rev_gsAdj_of_mem_portsC P hy).symm
      refine ⟨by simp [hlen], rfl, ?_, ?_, List.nodup_cons.2 ⟨hye, hnd⟩⟩
      · rcases hlist : e'.1 with _ | ⟨a, l⟩
        · simp [hlist] at hlen
        · simpa [hlist] using hlast
      · refine List.isChain_cons.2 ⟨fun z hz => ?_, hch⟩
        rw [hhead] at hz
        cases hz
        exact hadj

private theorem rev_pathsIter_complete (P : DirectedProblem V d) {p : Option V} {u : V}
    (hc : CovCtx P p u) :
    ∀ (b : ℕ) (R : List V),
      R.length = b + 1 → R.getLast? = some u → R.IsChain P.GS.Adj → R.Nodup →
      ∃ q x, (R, (q, x)) ∈ pathsIter P p u b ∧ R.head? = some x ∧ CovCtx P q x
  | 0, R, hlen, hlast, _, _ => by
    rcases R with _ | ⟨a, _ | ⟨_, _⟩⟩
    · simp at hlen
    · simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      exact ⟨p, a, by simp [pathsIter], rfl, hc⟩
    · simp at hlen
  | b + 1, R, hlen, hlast, hch, hnd => by
    rcases R with _ | ⟨y, R'⟩
    · simp at hlen
    · have hlen' : R'.length = b + 1 := by simp at hlen; omega
      have hlast' : R'.getLast? = some u := by
        rcases hR' : R' with _ | ⟨a, l⟩
        · simp [hR'] at hlen'
        · simpa [hR'] using hlast
      obtain ⟨hheadAdj, hch'⟩ := List.isChain_cons.1 hch
      obtain ⟨hynot, hnd'⟩ := List.nodup_cons.1 hnd
      obtain ⟨q', x', hmem', hhead', hcov'⟩ :=
        rev_pathsIter_complete P hc b R' hlen' hlast' hch' hnd'
      have hadj : P.GS.Adj x' y := (hheadAdj x' (Option.mem_def.2 hhead')).symm
      have hyport : y ∈ portsC P q' x' := rev_mem_portsC_of_gsAdj P hcov' hadj
      refine ⟨some x', y, ?_, rfl, ?_⟩
      · simp only [pathsIter, pathStep, List.mem_flatMap]
        exact ⟨(R', (q', x')), hmem', y, hyport, by simp [hynot]⟩
      · refine ⟨hadj.2.2, fun h => absurd h (by simp), fun z hz => ?_⟩
        obtain rfl : x' = z := Option.some.inj hz
        exact ⟨hadj.2.1, hadj.1.symm⟩

variable [Fintype V]

private theorem rev_pathsC_eq_simplePathsFrom (P : DirectedProblem V d) {p : Option V} {u : V}
    (hc : CovCtx P p u) (b : ℕ) : pathsC P p u b = AH.simplePathsFrom P u b := by
  ext L
  rw [pathsC, List.mem_toFinset, AH.mem_simplePathsFrom]
  constructor
  · intro hL
    simp only [simplePathsC, List.mem_map] at hL
    obtain ⟨e, he, rfl⟩ := hL
    obtain ⟨hlen, -, hlast, hch, hnd⟩ := rev_pathsIter_sound P p u b e he
    refine ⟨by simp [hlen], by rw [List.head?_reverse, hlast], ?_, List.nodup_reverse.2 hnd⟩
    rw [List.isChain_reverse]
    exact hch.imp fun _ _ h => h.symm
  · rintro ⟨hlen, hhead, hch, hnd⟩
    have hchR : L.reverse.IsChain P.GS.Adj := by
      rw [List.isChain_reverse]
      exact hch.imp fun _ _ h => h.symm
    obtain ⟨q, x, hmem, -, -⟩ := rev_pathsIter_complete P hc b L.reverse
      (by simp [hlen]) (by rw [List.getLast?_reverse, hhead]) hchR (List.nodup_reverse.2 hnd)
    simp only [simplePathsC, List.mem_map]
    exact ⟨(L.reverse, (q, x)), hmem, by simp⟩

theorem covIso_rev_proof (P : DirectedProblem V d) (H : ℕ) (κ c : ℚ) :
    CovIso P (AH.revTable P H κ c) (revTableC P H κ c) := by
  refine ⟨Equiv.refl _, fun t p u ℓ hc i => ?_⟩
  have hpath : pathsC P p u = AH.simplePathsFrom P u :=
    funext (rev_pathsC_eq_simplePathsFrom P hc)
  have hsupp : revSuppG (pathsC P) H p u = AH.revSupp P H u := by
    simp only [revSuppG, AH.revSupp, hpath]
  have hmass : revMassG d (pathsC P) H κ c p u = AH.revMass P H κ c u := by
    simp only [revMassG, AH.revMass, hpath]
  have hguard : revGuardG d (pathsC P) H κ c p u ↔ AH.revGuard P H κ c u := by
    simp only [revGuardG, AH.revGuard, hmass]
  have hlaw : ∀ T, revLawG d (pathsC P) H κ c p u T = AH.revLaw P H κ c u T := by
    intro T
    simp only [revLawG, AH.revLaw, hguard, hmass, hsupp]
  refine ⟨id, ?_, fun T _ => ⟨hlaw T, List.Perm.refl _⟩⟩
  show Set.BijOn id ((revSuppG (pathsC P) H p u : Finset (List V)) : Set (List V))
    ((AH.revSupp P H u : Finset (List V)) : Set (List V))
  rw [hsupp]
  exact Set.bijOn_id _

end CritFPTAS.MSATab
