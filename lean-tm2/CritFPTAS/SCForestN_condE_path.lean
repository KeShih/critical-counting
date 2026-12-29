import CritFPTAS.SCForestDefsNodes

/-!
# SC-FOREST node [BARE-MARKOV] `condE_path` (obligation `scforest`, leaf helper)

Frozen statement: `lean/CritFPTAS/SCForestNodes.lean`, theorem `condE_path` (v1, unchanged in
v2). Proved here as
`condE_path_proof` with the verbatim type.

Source (forest.md §1): "Forecasts on a prefix use the fresh continuation law from its stated history
… The distribution of the subsequent walk after this prefix does not enter the change of direction."

## Proof

1. `condE_slots`: a forecast of a slot-measurable functional depends only on the selected slots of
   the history (induction on the remaining horizon; the extension by one letter preserves equality of
   slot sequences).
2. `cnp_pred`: on a bare-live word the arrival vertex is the second vertex of the bare path.
3. `cnp_slots`: two bare-live words with the same bare path select the same slots at every move: the
   state before each move is determined by the path (current vertex = head, arrival vertex = second
   vertex), and the slot holding the next vertex is unique (`slot_inj`).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCForest

open Finset Walks SimpleGraph SCGreen

section

variable {d : ℕ}

/-- Equal slot sequences are preserved by appending a letter. -/
lemma cnp_slots_ext {j : ℕ} {u u' : Word d j} (h : ∀ i, (u i).1 (u i).2 = (u' i).1 (u' i).2)
    (ℓ : Letter d) : ∀ i, ((ext u ℓ) i).1 ((ext u ℓ) i).2 = ((ext u' ℓ) i).1 ((ext u' ℓ) i).2 := by
  intro i
  refine Fin.cases ?_ (fun i' => ?_) i
  · simp [ext]
  · simp only [ext, Fin.cons_succ]; exact h i'

/-- A forecast of a slot-measurable functional depends only on the selected slots. -/
lemma condE_slots (F : Fn d) (hF : SlotMeas F) : ∀ (k j : ℕ) (u u' : Word d j),
    (∀ i, (u i).1 (u i).2 = (u' i).1 (u' i).2) → condE F k j u = condE F k j u'
  | 0, j, u, u', h => hF j u u' h
  | k + 1, j, u, u', h => by
    show DeletionTree.avgL (fun ℓ => condE F k (j + 1) (ext u ℓ)) =
      DeletionTree.avgL (fun ℓ => condE F k (j + 1) (ext u' ℓ))
    congr 1
    funext ℓ
    exact condE_slots F hF k (j + 1) (ext u ℓ) (ext u' ℓ) (cnp_slots_ext h ℓ)

end

section

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- On a bare-live word the arrival vertex is the second vertex of the bare path. -/
lemma cnp_pred : ∀ {t : ℕ} (w : Word d t) (bs : BareState V), P.bareRun w = some bs →
    bs.pred = (barePath P w)[1]?
  | 0, w, bs, h => by
    have h' : (some ⟨{P.root}, P.root, none⟩ : Option (BareState V)) = some bs := h
    cases (Option.some.inj h')
    rfl
  | t + 1, w, bs, h => by
    have h' : (P.bareRun (Fin.tail w)).bind (fun bs => P.bareStep bs (w 0)) = some bs := h
    obtain ⟨bs0, hb0, hstep⟩ := Option.bind_eq_some_iff.1 h'
    obtain ⟨u, -, -, -, rfl⟩ := P.bdc_step hstep
    have hp : barePath P w = u :: barePath P (Fin.tail w) := by simp only [barePath, h]
    obtain ⟨-, -, hhead, -⟩ := bare_path_mass_spec P (Fin.tail w) bs0 hb0
    rw [hp, List.getElem?_cons_succ]
    cases hl : barePath P (Fin.tail w) with
    | nil => rw [hl] at hhead; simp at hhead
    | cons a rest =>
      rw [hl] at hhead
      simp only [List.head?_cons, Option.some.injEq] at hhead
      simp [hhead]

/-- Two bare-live words with the same bare path select the same slots. -/
lemma cnp_slots : ∀ {j : ℕ} (u u' : Word d j), (P.bareRun u).isSome = true →
    (P.bareRun u').isSome = true → barePath P u = barePath P u' →
    ∀ i, (u i).1 (u i).2 = (u' i).1 (u' i).2
  | 0, _, _, _, _, _, i => i.elim0
  | j + 1, u, u', hu, hu', hp, i => by
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hu
    obtain ⟨bs', hbs'⟩ := Option.isSome_iff_exists.1 hu'
    have h1 : (P.bareRun (Fin.tail u)).bind (fun bs => P.bareStep bs (u 0)) = some bs := hbs
    have h1' : (P.bareRun (Fin.tail u')).bind (fun bs => P.bareStep bs (u' 0)) = some bs' := hbs'
    obtain ⟨b0, hb0, hst⟩ := Option.bind_eq_some_iff.1 h1
    obtain ⟨b0', hb0', hst'⟩ := Option.bind_eq_some_iff.1 h1'
    have hp1 : barePath P u = bs.cur :: barePath P (Fin.tail u) := by simp only [barePath, hbs]
    have hp1' : barePath P u' = bs'.cur :: barePath P (Fin.tail u') := by simp only [barePath, hbs']
    rw [hp1, hp1'] at hp
    obtain ⟨hcur, htail⟩ := List.cons.inj hp
    -- the states before the last move agree on `cur` and `pred`
    obtain ⟨-, -, hh0, -⟩ := bare_path_mass_spec P (Fin.tail u) b0 hb0
    obtain ⟨-, -, hh0', -⟩ := bare_path_mass_spec P (Fin.tail u') b0' hb0'
    have hc0 : b0.cur = b0'.cur := by
      rw [htail] at hh0; rw [hh0] at hh0'; exact Option.some.inj hh0'
    have hq0 : b0.pred = b0'.pred := by
      rw [cnp_pred P _ b0 hb0, cnp_pred P _ b0' hb0', htail]
    obtain ⟨v, hv, -, -, rfl⟩ := P.bdc_step hst
    obtain ⟨v', hv', -, -, rfl⟩ := P.bdc_step hst'
    simp only at hcur
    subst hcur
    rw [hc0, hq0] at hv
    have hslot : (u 0).1 (u 0).2 = (u' 0).1 (u' 0).2 := P.slot_inj _ _ _ _ _ hv hv'
    have hrest := cnp_slots (Fin.tail u) (Fin.tail u') (by rw [hb0]; rfl) (by rw [hb0']; rfl) htail
    refine Fin.cases ?_ (fun i' => ?_) i
    · exact hslot
    · exact hrest i'

/-- **[BARE-MARKOV]**, proved (verbatim type of `SCForestNodes.condE_path`; v2: this file
imports only the sorry-free `SCForestDefsNodes`, where `revPsi` and `SlotMeas` now live). -/
theorem condE_path_proof (F : Fn d) (hF : SlotMeas F) (k : ℕ) {j : ℕ} (u u' : Word d j)
    (hu : (P.bareRun u).isSome = true) (hu' : (P.bareRun u').isSome = true)
    (hp : barePath P u = barePath P u') :
    condE F k j u = condE F k j u' :=
  condE_slots F hF k j u u' (cnp_slots P u u' hu hu' hp)

end

end SCForest
end CritFPTAS
