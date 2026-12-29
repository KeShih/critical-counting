import CritFPTAS.ConcreteCDefs

/-!
# ConcreteC node `span_le_fact` (proof, sorry-free)

`SCPhi2Place.lean:396` (`WF2`: `supp ⊆ range (t+1)`), `SCPhiPlace.lean:332` (`FromFinal`),
`d6phiFinal.lean:136` (`final_facts`), `d6phiDefs.lean:68–85` (`gapRule_tail`, `gapRule_append`).
-/

namespace CritFPTAS.ConcreteC.N

open Finset
open CritFPTAS.SC.Phi

variable {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}

/-- Proof of the node `span_le_fact`. -/
theorem span_le_fact_proof (K : PhiConst2) (hK : K.Ok) (Gn : UnivGen d)
    (horig : ∀ src ∈ Gn.orig, InitOK K.g K.c1WL src) (P : DirectedProblem V d) (w : Word d t)
    (filt : IRec2 d → IRec2 d → Prop) (R : Finset (IRec2 d)) (hg : GenTerm K Gn P w filt R) :
    let X := fgeom P w R
    ∀ W, X.ω W ≤ X.N := by
  intro X W
  rcases W with ⟨⟨I, k⟩, hI, hk⟩
  show (ownRec I k).e ≤ t
  have hg2 : 2 ≤ K.g := by
    have h6 : 6 ≤ K.g := hK.v1.1
    omega
  obtain ⟨hprov, hwf⟩ := mem_univ2 (hg.univ I hI)
  obtain ⟨-, hf1, hfl, -, -, -, -, hsupp, -, -⟩ := hwf
  have hmem : I.base.last + K.g - 1 ∈ I.base.supp K.toV1 := by
    unfold IRec.supp IRec.pad
    apply mem_union_left
    apply mem_union_left
    unfold padIv ell0
    rw [mem_Icc]
    have : K.toV1.g = K.g := rfl
    rw [this]
    constructor <;> omega
  have hlt : I.base.last + K.g - 1 < t + 1 := mem_range.mp (hsupp hmem)
  have hterm_le : I.base.term.e ≤ t := by
    have hl : I.base.last = I.base.term.e := rfl
    omega
  by_cases hkl : k < I.base.str.length
  · obtain ⟨src, hsrc, f, hf, -, pre, suf, ws, -, hstr, -, hterm⟩ := hprov
    have hinv : Inv K.g f := final_facts (horig src hsrc) hg2 hf
    have hT : ∃ T : Item d, f = pre ++ ws.map .wd ++ T :: suf ∧ T.hi = I.base.term.e := by
      rcases hterm with ⟨tw, hfeq, htrec, -, -, -⟩ | ⟨a, b, att, hfeq, -, -, hb, -⟩
      · exact ⟨.wd tw, hfeq, by rw [← htrec]; rfl⟩
      · exact ⟨.ob a b att, hfeq, hb.symm⟩
    obtain ⟨T, hfeq, hThi⟩ := hT
    have hkw : k < ws.length := by simpa [hstr] using hkl
    have hws_split : ws = ws.take k ++ ws[k] :: ws.drop (k + 1) := by
      rw [← List.drop_eq_getElem_cons hkw, List.take_append_drop]
    have hf_split :
        f = (pre ++ (ws.take k).map .wd) ++
          (.wd ws[k] :: ((ws.drop (k + 1)).map .wd ++ T :: suf)) := by
      calc f = pre ++ (ws.take k ++ ws[k] :: ws.drop (k + 1)).map .wd ++ T :: suf := by
            rw [← hws_split, hfeq]
        _ = (pre ++ (ws.take k).map .wd) ++
            (.wd ws[k] :: ((ws.drop (k + 1)).map .wd ++ T :: suf)) := by
            simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
    have hgap : GapRule K.g (.wd ws[k] :: ((ws.drop (k + 1)).map .wd ++ T :: suf)) := by
      have h := hinv.gap
      rw [hf_split] at h
      exact gapRule_append h
    have hlh : ∀ it ∈ (ws.drop (k + 1)).map .wd ++ T :: suf, it.lo ≤ it.hi := fun it hit =>
      hinv.lohi it (hf_split ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hit))
    have hord : ws[k].e + K.g < T.lo := by
      simpa [Item.hi] using gapRule_tail hgap hlh T (by simp)
    have hTlohi : T.lo ≤ T.hi := hlh T (by simp)
    have hown : (ownRec I k).e = ws[k].e := by
      unfold ownRec
      rw [hstr, List.getD_eq_getElem _ _ (by simp [hkw]), List.getElem_map]
    omega
  · have hown : ownRec I k = I.base.term := by
      unfold ownRec
      exact List.getD_eq_default _ _ (Nat.le_of_not_lt hkl)
    rw [hown]
    exact hterm_le

end CritFPTAS.ConcreteC.N
