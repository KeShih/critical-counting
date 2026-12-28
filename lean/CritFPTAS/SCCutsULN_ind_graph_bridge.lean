import CritFPTAS.SCCutsULDefs

/-!
# CUTS-UL node `ind_graph_bridge` (proved leaf node)

Proves `IndGraphBridgeStmt d` (`proof/cuts.md:24`): lifts `P.GS`, live prefix `l`, exterior graph
`exH`, roots `exX`, BFS forest `par`, `crowdW`, and `crowdSet` from `V` to the subtype `↥P.S`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset SimpleGraph

namespace CritFPTAS.SCCutsUL.N

open CritFPTAS.SCCutsUL

private lemma mem_S_of_live {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) {l : List V} (hl : Walks.IsLive P.GS P.root l) :
    ∀ v ∈ l, v ∈ P.S := by
  obtain ⟨hlast, -, hch⟩ := hl
  induction l with
  | nil => simp at hlast
  | cons x t ih =>
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      intro v hv
      rw [List.mem_singleton.1 hv, hlast]
      exact P.root_mem
    | cons y tl =>
      obtain ⟨hxy, hch'⟩ := List.isChain_cons_cons.1 hch
      have hlast' : (y :: tl).getLast? = some P.root := by simpa using hlast
      intro v hv
      rcases List.mem_cons.1 hv with rfl | hvt
      · exact hxy.2.1
      · exact ih hlast' hch' v hvt

private lemma map_val_liftPath {V : Type*} [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) {l : List V} (hS : ∀ v ∈ l, v ∈ P.S) :
    (liftPath P l).map Subtype.val = l := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    have hx : x ∈ P.S := hS x (List.mem_cons.2 (Or.inl rfl))
    have ht : ∀ v ∈ t, v ∈ P.S := fun v hv => hS v (List.mem_cons.2 (Or.inr hv))
    rw [liftPath, List.filterMap_cons_some (b := ⟨x, hx⟩) (dif_pos hx), List.map_cons]
    exact congrArg (x :: ·) (ih ht)

private lemma mem_liftPath_rev_toFinset {V : Type*} [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (l : List V) (v : ↥P.S) :
    v ∈ (liftPath P l).reverse.toFinset ↔ v.1 ∈ l.toFinset := by
  simp only [List.mem_toFinset, List.mem_reverse, liftPath, List.mem_filterMap]
  constructor
  · rintro ⟨a, hal, ha⟩
    by_cases h : a ∈ P.S
    · rw [dif_pos h] at ha
      have : (⟨a, h⟩ : ↥P.S) = v := Option.some.inj ha
      exact this ▸ hal
    · rw [dif_neg h] at ha; cases ha
  · intro hv
    exact ⟨v.1, hv, by rw [dif_pos v.2]⟩

private lemma exG_indGS_adj {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (l : List V) (u v : ↥P.S) :
    (Walks.exG (indGS P) (liftPath P l).reverse.toFinset).Adj u v ↔
      (SCForest.exH P l).Adj u.1 v.1 := by
  simp only [Walks.exG, SCForest.exH, SCForest.extG, indGS, SimpleGraph.induce_adj,
    mem_liftPath_rev_toFinset]

private lemma mem_S_of_mem_exX {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (l : List V) {v : V} (hv : v ∈ SCForest.exX P l) :
    v ∈ P.S := by
  obtain ⟨-, u, -, hadj⟩ := (Finset.mem_filter.1 hv).2
  exact hadj.2.2

private lemma exRoots_indGS_iff {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (l : List V) (v : ↥P.S) :
    v ∈ SCCutsPre.exRoots (indGS P) (liftPath P l).reverse ↔ v.1 ∈ SCForest.exX P l := by
  simp only [SCCutsPre.exRoots, SCTransport.setA, Finset.mem_sdiff, Finset.mem_union,
    Finset.mem_biUnion, SimpleGraph.mem_neighborFinset, SCForest.exX, SCForest.extRoots,
    Finset.mem_filter, Finset.mem_univ, true_and, mem_liftPath_rev_toFinset]
  constructor
  · rintro ⟨hv | ⟨u, hu, hadj⟩, hnot⟩
    · exact absurd hv hnot
    · exact ⟨hnot, u.1, hu, hadj⟩
  · rintro ⟨hnot, u, hu, hadj⟩
    exact ⟨Or.inr ⟨⟨u, hadj.2.1⟩, hu, hadj⟩, hnot⟩

private def exHom {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (l : List V) :
    Walks.exG (indGS P) (liftPath P l).reverse.toFinset →g SCForest.exH P l where
  toFun := Subtype.val
  map_rel' h := (exG_indGS_adj P l _ _).1 h

private def liftExWalk {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (l : List V) {a b : V} :
    (SCForest.exH P l).Walk a b → (ha : a ∈ P.S) → (hb : b ∈ P.S) →
      (Walks.exG (indGS P) (liftPath P l).reverse.toFinset).Walk ⟨a, ha⟩ ⟨b, hb⟩
  | .nil, _, _ => .nil
  | .cons h q, ha, hb =>
      .cons ((exG_indGS_adj P l ⟨_, ha⟩ ⟨_, h.1.2.2⟩).2 h) (liftExWalk P l q h.1.2.2 hb)

private lemma length_liftExWalk {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (l : List V) {a b : V} (p : (SCForest.exH P l).Walk a b)
    (ha : a ∈ P.S) (hb : b ∈ P.S) :
    (liftExWalk P l p ha hb).length = p.length := by
  induction p with
  | nil => rfl
  | cons h q ih => simp [liftExWalk, ih h.1.2.2 hb]

private lemma rooted_iff {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (l : List V) (x : ↥P.S) :
    SCForest.Rooted (Walks.exG (indGS P) (liftPath P l).reverse.toFinset)
        (SCCutsPre.exRoots (indGS P) (liftPath P l).reverse) x ↔
      SCForest.Rooted (SCForest.exH P l) (SCForest.exX P l) x.1 := by
  constructor
  · rintro ⟨i, hi, ⟨p⟩⟩
    exact ⟨i.1, (exRoots_indGS_iff P l i).1 hi, ⟨p.map (exHom P l)⟩⟩
  · rintro ⟨i, hi, ⟨p⟩⟩
    have hiS : i ∈ P.S := mem_S_of_mem_exX P l hi
    exact ⟨⟨i, hiS⟩, (exRoots_indGS_iff P l ⟨i, hiS⟩).2 hi, ⟨liftExWalk P l p x.2 hiS⟩⟩

private lemma depth_eq {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (l : List V) (x : ↥P.S) :
    SCForest.depth (Walks.exG (indGS P) (liftPath P l).reverse.toFinset)
        (SCCutsPre.exRoots (indGS P) (liftPath P l).reverse) x =
      SCForest.depth (SCForest.exH P l) (SCForest.exX P l) x.1 := by
  unfold SCForest.depth
  congr 1
  ext r
  constructor
  · rintro ⟨i, hi, p, rfl⟩
    exact ⟨i.1, (exRoots_indGS_iff P l i).1 hi, p.map (exHom P l), Walk.length_map _ _⟩
  · rintro ⟨i, hi, p, rfl⟩
    have hiS : i ∈ P.S := mem_S_of_mem_exX P l hi
    exact ⟨⟨i, hiS⟩, (exRoots_indGS_iff P l ⟨i, hiS⟩).2 hi,
      liftExWalk P l p x.2 hiS, length_liftExWalk P l p x.2 hiS⟩

private lemma liftPar_eq_some_iff {V : Type*} [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (par : V → Option V) (u v : ↥P.S) :
    liftPar P par u = some v ↔ par u.1 = some v.1 := by
  unfold liftPar
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨w, hw, h⟩
    by_cases hwS : w ∈ P.S
    · rw [dif_pos hwS] at h
      have hwv : (⟨w, hwS⟩ : ↥P.S) = v := Option.some.inj h
      rw [← hwv]; exact hw
    · rw [dif_neg hwS] at h; cases h
  · intro h
    exact ⟨v.1, h, by rw [dif_pos v.2]⟩

private lemma isForestEdge_iff {V : Type*} [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (par : V → Option V) (e : Sym2 ↥P.S) :
    SCForest.IsForestEdge (liftPar P par) e ↔
      SCForest.IsForestEdge par (e.map Subtype.val) := by
  refine Sym2.ind (fun u v => ?_) e
  simp only [Sym2.map_mk, SCForest.IsForestEdge]
  constructor
  · rintro ⟨a, b, hab, hpa⟩
    exact ⟨a.1, b.1, congrArg (Sym2.map Subtype.val) hab,
      (liftPar_eq_some_iff P par a b).1 hpa⟩
  · rintro ⟨a, b, hab, hpa⟩
    rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨u, v, rfl, (liftPar_eq_some_iff P par u v).2 hpa⟩
    · exact ⟨v, u, Sym2.eq_swap, (liftPar_eq_some_iff P par v u).2 hpa⟩

private lemma isChord_iff {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (l : List V) (par : V → Option V) (e : Sym2 ↥P.S) :
    SCForest.IsChord (Walks.exG (indGS P) (liftPath P l).reverse.toFinset)
        (SCCutsPre.exRoots (indGS P) (liftPath P l).reverse) (liftPar P par) e ↔
      SCForest.IsChord (SCForest.exH P l) (SCForest.exX P l) par (e.map Subtype.val) := by
  refine Sym2.ind (fun u v => ?_) e
  simp only [SCForest.IsChord, SimpleGraph.mem_edgeSet, exG_indGS_adj,
    Sym2.mem_iff, forall_eq_or_imp, forall_eq, rooted_iff, isForestEdge_iff, Sym2.map_mk]

private lemma chords_eq_map {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (l : List V) (par : V → Option V) :
    SCForest.chords (SCForest.exH P l) (SCForest.exX P l) par =
      (SCForest.chords (Walks.exG (indGS P) (liftPath P l).reverse.toFinset)
        (SCCutsPre.exRoots (indGS P) (liftPath P l).reverse) (liftPar P par)).map
        ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩ := by
  classical
  ext f
  simp only [SCForest.chords, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · intro hf
    refine Sym2.ind (fun a b hab => ?_) f hf
    have hadj : (SCForest.exH P l).Adj a b := hab.1
    have ha : a ∈ P.S := hadj.1.2.1
    have hb : b ∈ P.S := hadj.1.2.2
    exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), (isChord_iff P l par s(⟨a, ha⟩, ⟨b, hb⟩)).2 hab, rfl⟩
  · rintro ⟨e, he, rfl⟩
    exact (isChord_iff P l par e).1 he

private lemma edgeDepth_eq {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (l : List V) (e : Sym2 ↥P.S) :
    SCForest.edgeDepth (Walks.exG (indGS P) (liftPath P l).reverse.toFinset)
        (SCCutsPre.exRoots (indGS P) (liftPath P l).reverse) e =
      SCForest.edgeDepth (SCForest.exH P l) (SCForest.exX P l) (e.map Subtype.val) := by
  refine Sym2.ind (fun u v => ?_) e
  simp only [SCForest.edgeDepth, Sym2.map_mk, Sym2.lift_mk, depth_eq]

private lemma edgeNear_iff {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (l : List V) (h : ℕ) (e f : Sym2 ↥P.S) :
    SCForest.EdgeNear (Walks.exG (indGS P) (liftPath P l).reverse.toFinset) h e f ↔
      SCForest.EdgeNear (SCForest.exH P l) h (e.map Subtype.val) (f.map Subtype.val) := by
  constructor
  · rintro ⟨a, ha, b, hb, p, hp⟩
    exact ⟨a.1, Sym2.mem_map.2 ⟨a, ha, rfl⟩, b.1, Sym2.mem_map.2 ⟨b, hb, rfl⟩,
      p.map (exHom P l), le_of_eq_of_le (Walk.length_map (exHom P l) p) hp⟩
  · rintro ⟨a, ha, b, hb, p, hp⟩
    obtain ⟨a', ha', rfl⟩ := Sym2.mem_map.1 ha
    obtain ⟨b', hb', rfl⟩ := Sym2.mem_map.1 hb
    exact ⟨a', ha', b', hb', liftExWalk P l p a'.2 b'.2, by simpa [length_liftExWalk] using hp⟩

private lemma crowded_iff {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (l : List V) (par : V → Option V) (h : ℕ) (e : Sym2 ↥P.S) :
    SCForest.Crowded (Walks.exG (indGS P) (liftPath P l).reverse.toFinset)
        (SCCutsPre.exRoots (indGS P) (liftPath P l).reverse) (liftPar P par) h e ↔
      SCForest.Crowded (SCForest.exH P l) (SCForest.exX P l) par h (e.map Subtype.val) := by
  simp only [SCForest.Crowded, chords_eq_map P l par, Finset.mem_map,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨f, hf, hne, hnear⟩
    refine ⟨f.map Subtype.val, ⟨f, hf, rfl⟩, ?_, (edgeNear_iff P l h e f).1 hnear⟩
    intro heq
    exact hne (Sym2.map.injective Subtype.val_injective heq)
  · rintro ⟨g, ⟨f, hf, rfl⟩, hne, hnear⟩
    exact ⟨f, hf, fun heq => hne (congrArg (Sym2.map Subtype.val) heq),
      (edgeNear_iff P l h e f).2 hnear⟩

set_option linter.unusedVariables false in
/-- Exterior graph, BFS forest, and `crowdW` lift to `↥P.S` (`proof/cuts.md:24`). -/
theorem ind_graph_bridge_proof {d : ℕ} (hd : 2 ≤ d) : IndGraphBridgeStmt d := by
  intro V _ _ P l hlive par hpar
  have hlS : ∀ v ∈ l, v ∈ P.S := mem_S_of_live P hlive
  have hmap : (liftPath P l).map Subtype.val = l := map_val_liftPath P hlS
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    have hdeg : (indGS P).degree v ≤ P.GS.degree v.1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
        ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
      refine Finset.card_le_card fun w hw => ?_
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hw
      rw [SimpleGraph.mem_neighborFinset] at hu ⊢
      exact hu
    exact hdeg.trans (P.GS_degree_le v.1)
  · refine ⟨List.nodup_reverse.2 (List.Nodup.of_map Subtype.val (hmap.symm ▸ hlive.2.1)), ?_⟩
    have hch : (liftPath P l).IsChain (indGS P).Adj := by
      have h1 : ((liftPath P l).map Subtype.val).IsChain P.GS.Adj := hmap.symm ▸ hlive.2.2
      exact (List.isChain_map Subtype.val).1 h1
    exact List.isChain_reverse.2 (hch.imp fun _ _ hab => hab.symm)
  · intro hnil
    have h1 : liftPath P l = [] := List.reverse_eq_nil_iff.1 hnil
    have h2 : l = [] := by rw [← hmap, h1]; rfl
    have hlast := hlive.1
    rw [h2] at hlast
    simp at hlast
  · intro x
    constructor
    · rintro ⟨hroot, hnotX⟩
      have hroot1 : SCForest.Rooted (SCForest.exH P l) (SCForest.exX P l) x.1 :=
        (rooted_iff P l x).1 hroot
      have hnotX1 : x.1 ∉ SCForest.exX P l := fun h => hnotX ((exRoots_indGS_iff P l x).2 h)
      obtain ⟨y, hypar, hyadj, hydep⟩ := (hpar x.1).1 ⟨hroot1, hnotX1⟩
      have hyS : y ∈ P.S := hyadj.1.2.2
      refine ⟨⟨y, hyS⟩, (liftPar_eq_some_iff P par x ⟨y, hyS⟩).2 hypar,
        (exG_indGS_adj P l x ⟨y, hyS⟩).2 hyadj, ?_⟩
      rw [depth_eq, depth_eq]
      exact hydep
    · intro h
      have h1 : x.1 ∈ SCForest.exX P l ∨
          ¬ SCForest.Rooted (SCForest.exH P l) (SCForest.exX P l) x.1 :=
        h.imp (exRoots_indGS_iff P l x).1 (fun hn hr => hn ((rooted_iff P l x).2 hr))
      have hnone : par x.1 = none := (hpar x.1).2 h1
      simp [liftPar, hnone]
  · intro h
    unfold SCForest.crowdW
    rw [chords_eq_map P l par, Finset.sum_map]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Function.Embedding.coeFn_mk]
    by_cases hc : SCForest.Crowded (Walks.exG (indGS P) (liftPath P l).reverse.toFinset)
        (SCCutsPre.exRoots (indGS P) (liftPath P l).reverse) (liftPar P par) h e
    · rw [if_pos hc, if_pos ((crowded_iff P l par h e).1 hc), edgeDepth_eq]
    · rw [if_neg hc, if_neg (mt (crowded_iff P l par h e).2 hc)]
  · intro L v
    simp only [SCCutsPre.crowdSet, SCArms.crowdSet, Finset.mem_filter, Finset.mem_univ, true_and,
      chords_eq_map P l par, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨e, he, hcr, hv⟩
      exact ⟨e.map Subtype.val, ⟨e, he, rfl⟩, (crowded_iff P l par L e).1 hcr,
        Sym2.mem_map.2 ⟨v, hv, rfl⟩⟩
    · rintro ⟨_, ⟨e, he, rfl⟩, hcr, hv⟩
      obtain ⟨v', hv', hv'eq⟩ := Sym2.mem_map.1 hv
      have : v' = v := Subtype.ext hv'eq
      subst this
      exact ⟨e, he, (crowded_iff P l par L e).2 hcr, hv'⟩
  · exact exRoots_indGS_iff P l
  · exact fun v hv => mem_S_of_mem_exX P l hv

end CritFPTAS.SCCutsUL.N
