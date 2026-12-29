import CritFPTAS.ConcreteCDefs

/-!
# ConcreteC node `recPlace_of_univ2` (proof, sorry-free)

`SCPhiPlace.lean:332` (`FromFinal`), `d6phiFinal.lean:136` (`final_facts`), `d6phiDefs.lean:143`
(`Inv`), `SCPhiWords.lean:552` (`GapRule`).
-/

namespace CritFPTAS.ConcreteC.N

open Finset
open CritFPTAS.SC.Phi

variable {d t : ℕ}

private theorem gapRule_getElem {g : ℕ} :
    ∀ (l : List (Item d)) (k : ℕ) (hk : k + 1 < l.length),
      GapRule g l → (l[k]'(by omega)).hi + g < (l[k + 1]'hk).lo
  | [], _, hk, _ => by simp at hk
  | [_], _, hk, _ => by simp at hk
  | _ :: _ :: _, 0, _, h => h.1
  | _ :: B :: rest, k + 1, hk, h => gapRule_getElem (B :: rest) k (by simpa using hk) h.2

/-- Proof of the node `recPlace_of_univ2`. -/
theorem recPlace_of_univ2_proof (K : PhiConst2) (hK : K.Ok) (Gn : UnivGen d)
    (horig : ∀ src ∈ Gn.orig, InitOK K.g K.c1WL src) {I : IRec2 d} (hI : I ∈ univ2 K Gn t) :
    RecPlace K I := by
  obtain ⟨⟨src, hsrc, f, hf, _, pre, suf, ws, hws, hstr, hpiv, hterm⟩, -⟩ := mem_univ2 hI
  have hg2 : 2 ≤ K.g := by
    have h6 : 6 ≤ K.g := hK.v1.1
    omega
  have hinv : Inv K.g f := final_facts (horig src hsrc) hg2 hf
  have hterm_all : ∃ xt : Item d,
      f = pre ++ ws.map .wd ++ xt :: suf ∧
      xt.lo = I.base.term.s ∧ xt.hi = I.base.term.e ∧
      (I.base.tkind = OKind.D → I.base.term.s ≤ I.base.tmark ∧ I.base.tmark ≤ I.base.term.e) ∧
      (I.base.tkind ≠ OKind.D → I.base.tmark ≤ I.base.term.s ∧ I.base.term.s ≤ I.base.tmark + 1) := by
    rcases hterm with ⟨tw, hfeq, htrec, htfin, htk, htm⟩ | ⟨a, b, att, hfeq, htk, hs, he, htm⟩
    · refine ⟨.wd tw, hfeq, ?_, ?_, ?_, ?_⟩
      · rw [← htrec]; rfl
      · rw [← htrec]; rfl
      · intro hD
        have htw_mem : tw ∈ words f := mem_words (by rw [hfeq]; simp)
        have htpos : tw.StPos := (hinv.pos tw htw_mem).2
        unfold WWord.StPos at htpos
        cases hst : tw.st with
        | CD j =>
          rw [hst] at htpos htm
          simp only [WSt.cdPiv] at htm
          rw [← htrec, htm]
          exact htpos
        | CO x y => rw [hst] at htk; simp [kindOf] at htk; rw [htk] at hD; cases hD
        | CP x => rw [hst] at htk; simp [kindOf] at htk; rw [htk] at hD; cases hD
        | U1 x => rw [hst] at htfin; simp [WSt.unfinished] at htfin
        | U2 i L => rw [hst] at htfin; simp [WSt.unfinished] at htfin
        | U3 x i => rw [hst] at htfin; simp [WSt.unfinished] at htfin
      · intro hne
        cases hst : tw.st with
        | CD j => rw [hst] at htk; simp [kindOf] at htk; exact absurd htk hne
        | CO x y =>
          rw [hst] at htm; simp only [WSt.cdPiv] at htm
          have hs : I.base.term.s = tw.s := by rw [← htrec]
          omega
        | CP x =>
          rw [hst] at htm; simp only [WSt.cdPiv] at htm
          have hs : I.base.term.s = tw.s := by rw [← htrec]
          omega
        | U1 x => rw [hst] at htfin; simp [WSt.unfinished] at htfin
        | U2 i L => rw [hst] at htfin; simp [WSt.unfinished] at htfin
        | U3 x i => rw [hst] at htfin; simp [WSt.unfinished] at htfin
    · refine ⟨.ob a b att, hfeq, hs.symm, he.symm, ?_, ?_⟩
      · intro hD; rw [htk] at hD; cases hD
      · intro _; omega
  obtain ⟨xt, hfeq, hxt_lo, hxt_hi, htmD, htmN⟩ := hterm_all
  refine ⟨by rw [hpiv, hstr]; simp, ?_, ?_, htmD, htmN⟩
  · intro k hk
    have hk' : k < ws.length := by rw [hstr, List.length_map] at hk; exact hk
    set w := ws[k]'hk'
    have hw_mem_ws : w ∈ ws := List.getElem_mem hk'
    have hrec_k : ownRec I k = w.toRec := by
      unfold ownRec
      rw [hstr, List.getD_eq_getElem (ws.map (·.toRec)) I.base.term (by simp [hk']),
        List.getElem_map]
    obtain ⟨j, hj⟩ := hws w hw_mem_ws
    have hmark_k : ownMark I k = j := by
      unfold ownMark
      rw [if_pos hk, hpiv,
        List.getD_eq_getElem (ws.map fun x => x.st.cdPiv.getD 0) 0 (by simp [hk']),
        List.getElem_map, hj]
      rfl
    have hw_mem_f : w ∈ words f :=
      mem_words (by
        rw [hfeq]
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hw_mem_ws)))
    have hw_pos : w.s ≤ j ∧ j ≤ w.e := by
      have hp := (hinv.pos w hw_mem_f).2
      unfold WWord.StPos at hp
      rw [hj] at hp
      exact hp
    have hgap_L : GapRule K.g (ws.map Item.wd ++ xt :: suf) := by
      have hgap := hinv.gap
      rw [hfeq, List.append_assoc] at hgap
      exact gapRule_append hgap
    have hkL : k + 1 < (ws.map Item.wd ++ xt :: suf).length := by simp; omega
    have hstep := gapRule_getElem (ws.map Item.wd ++ xt :: suf) k hkL hgap_L
    have hLk : (ws.map Item.wd ++ xt :: suf)[k]'(by omega) = Item.wd w := by
      rw [List.getElem_append_left (by simp [hk']), List.getElem_map]
    have hLk1_lo : ((ws.map Item.wd ++ xt :: suf)[k + 1]'hkL).lo = (ownRec I (k + 1)).s := by
      by_cases hk1 : k + 1 < ws.length
      · rw [List.getElem_append_left (by simp [hk1]), List.getElem_map]
        unfold ownRec
        rw [hstr, List.getD_eq_getElem (ws.map (·.toRec)) I.base.term (by simp [hk1]),
          List.getElem_map]
        rfl
      · rw [List.getElem_append_right (by simp; omega)]
        have hsub : k + 1 - (ws.map Item.wd).length = 0 := by simp; omega
        simp only [hsub, List.getElem_cons_zero]
        unfold ownRec
        rw [List.getD_eq_default I.base.str I.base.term (by rw [hstr, List.length_map]; omega)]
        exact hxt_lo
    rw [hLk, hLk1_lo] at hstep
    rw [hrec_k, hmark_k]
    exact ⟨le_trans hw_pos.1 hw_pos.2, hstep, hw_pos.1, hw_pos.2⟩
  · have hxt_mem : xt ∈ f := by rw [hfeq]; simp
    have hlh := hinv.lohi xt hxt_mem
    rw [hxt_lo, hxt_hi] at hlh
    exact hlh

end CritFPTAS.ConcreteC.N
