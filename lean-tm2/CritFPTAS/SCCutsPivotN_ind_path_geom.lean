import CritFPTAS.SCCutsPivotDefs
import CritFPTAS.SCCutsPreFinal

/-!
# CUTS-PIVOT node `ind_path_geom` (proved)

Proves `IndPathGeomStmt d` (`proof/cuts.md:272, 283–288`): lifts `P.GS`, a bare-live path `l`,
`l.toFinset`, and `SCForest.exX P l` to the induced graph `indGS P` on `↥P.S`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCCutsPivot.N

open CritFPTAS.SCCutsPivot

private lemma live_mem_S {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)
    {l : List V} (hl : Walks.IsLive P.GS P.root l) : ∀ v ∈ l, v ∈ P.S := by
  obtain ⟨hlast, -, hch⟩ := hl
  intro v hv
  match l with
  | [] => simp at hv
  | [x] =>
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    simp only [List.mem_singleton] at hv
    rw [hv, hlast]
    exact P.root_mem
  | a :: b :: t =>
    -- Every vertex of a chain of length ≥ 2 is adjacent in `P.GS` to some neighbour, hence in `P.S`
    have haux : ∀ {m : List V}, 2 ≤ m.length → m.IsChain P.GS.Adj → ∀ u ∈ m, u ∈ P.S := by
      intro m hm hmc
      induction m with
      | nil => simp at hm
      | cons x xs ih =>
        cases xs with
        | nil => simp at hm
        | cons y ys =>
          rw [List.isChain_cons_cons] at hmc
          intro u hu
          simp only [List.mem_cons] at hu
          rcases hu with rfl | rfl | huy
          · exact hmc.1.2.1
          · exact hmc.1.2.2
          · cases ys with
            | nil => simp at huy
            | cons z zs => exact ih (by simp) hmc.2 u (List.mem_cons_of_mem _ huy)
    exact haux (by simp) hch v hv

private lemma map_val_liftPath {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d) :
    ∀ {l : List V}, (∀ v ∈ l, v ∈ P.S) → (liftPath P l).map Subtype.val = l
  | [], _ => rfl
  | a :: t, h => by
    have ha : a ∈ P.S := h a (by simp)
    have ht : ∀ v ∈ t, v ∈ P.S := fun v hv => h v (by simp [hv])
    simp only [liftPath, List.filterMap_cons, dif_pos ha, List.map_cons]
    congr 1
    exact map_val_liftPath P ht

/-- **[IND-PATH-GEOM]** (`proof/cuts.md:272, 283–288`): lift `P.GS`, live `l`, and `exX` to
`↥P.S`. -/
theorem ind_path_geom_proof {d : ℕ} (hd : 2 ≤ d) : IndPathGeomStmt d := by
  intro V _ _ P l hl
  have hmemS : ∀ v ∈ l, v ∈ P.S := live_mem_S P hl
  have hmap : (liftPath P l).map Subtype.val = l := map_val_liftPath P hmemS
  -- 1. Degree bound on `indGS P`
  have hdeg' : ∀ v : ↥P.S, (indGS P).degree v ≤ d + 1 := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hcard : ((indGS P).neighborFinset v).card ≤ (P.GS.neighborFinset v.1).card := by
      refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
      intro u hu
      simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hu ⊢
      exact hu
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hcard
    exact hcard.trans (P.GS_degree_le v.1)
  -- 2. Simple path & nonempty for `(liftPath P l).reverse`
  obtain ⟨hlast, hnd, hch⟩ := hl
  have hnd_lift : (liftPath P l).Nodup := by
    refine List.Nodup.of_map Subtype.val ?_
    rwa [hmap]
  have hch_lift : (liftPath P l).IsChain (indGS P).Adj := by
    have hch_map : ((liftPath P l).map Subtype.val).IsChain P.GS.Adj := by rwa [hmap]
    exact (List.isChain_map Subtype.val).1 hch_map
  have hsimp' : SCTransport.IsSimplePath (indGS P) (liftPath P l).reverse := by
    refine ⟨List.nodup_reverse.2 hnd_lift, ?_⟩
    rw [List.isChain_reverse]
    exact hch_lift.imp fun _ _ h => h.symm
  have hne' : (liftPath P l).reverse ≠ [] := by
    intro h
    have h0 : liftPath P l = [] := List.reverse_eq_nil_iff.1 h
    have hl0 : l = [] := by rw [← hmap, h0]; rfl
    rw [hl0] at hlast
    simp at hlast
  -- 3. `l.toFinset` correspondence
  have hl_in_S : ∀ v ∈ l.toFinset, v ∈ P.S := fun v hv => hmemS v (List.mem_toFinset.1 hv)
  have hl_iff : ∀ v : ↥P.S, v ∈ (liftPath P l).reverse.toFinset ↔ v.1 ∈ l.toFinset := by
    intro v
    rw [List.mem_toFinset, List.mem_reverse, List.mem_toFinset]
    constructor
    · intro hv
      rw [← hmap]
      exact List.mem_map_of_mem hv
    · intro hv
      rw [← hmap] at hv
      obtain ⟨u, hu, huv⟩ := List.mem_map.1 hv
      rwa [← Subtype.ext huv]
  -- 4. `SCForest.exX P l` correspondence
  have hexX_S : ∀ v ∈ SCForest.exX P l, v ∈ P.S := by
    intro v hv
    obtain ⟨_, _, a, _, hadj⟩ := Finset.mem_filter.1 hv
    exact hadj.2.2
  have hexX_iff : ∀ v : ↥P.S,
      v ∈ SCCutsPre.exRoots (indGS P) (liftPath P l).reverse ↔ v.1 ∈ SCForest.exX P l := by
    intro v
    rw [SCCutsPre.N.p5_aux.mem_exRoots_iff]
    simp only [SCForest.exX, SCForest.extRoots, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hvnot, a, ha, hadj⟩
      refine ⟨fun hv => hvnot ((hl_iff v).2 hv), a.1, (hl_iff a).1 ha, hadj⟩
    · rintro ⟨hvnot, a, ha, hadj⟩
      have haS : a ∈ P.S := hl_in_S a ha
      refine ⟨fun hv => hvnot ((hl_iff v).1 hv), ⟨a, haS⟩, (hl_iff ⟨a, haS⟩).2 ha, hadj⟩
  exact ⟨hdeg', hsimp', hne', hl_in_S, hl_iff, hexX_S, hexX_iff⟩

end CritFPTAS.SCCutsPivot.N
