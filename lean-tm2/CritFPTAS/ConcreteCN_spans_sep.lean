import CritFPTAS.ConcreteCDefs

/-!
# ConcreteC node `spans_sep` (proof, sorry-free)

`SCPhi2Place.lean:581` (`ValidR2` clause 1: padded spans disjoint), `SCPhiPlace.lean:105`
(`padIv_disjoint_iff`), `d6phiFinal.lean:136` (`final_facts`), `d6phiDefs.lean:68, 80`
(`gapRule_tail`, `gapRule_append`).
-/

namespace CritFPTAS.ConcreteC.N

open Finset
open CritFPTAS.SC.Phi

section helpers

variable {d : ℕ}

private theorem gapRule_getElem {g : ℕ} :
    ∀ {l : List (Item d)}, GapRule g l → (∀ it ∈ l, it.lo ≤ it.hi) →
      ∀ {i j : ℕ} (hi : i < l.length) (hj : j < l.length), i < j →
        l[i].hi + g < l[j].lo
  | [], _, _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: _, _, _, _, 0, _, _, hij => absurd hij (Nat.not_lt_zero _)
  | _ :: rest, hgap, hlh, 0, j + 1, _, hj, _ => by
      have hrest_lh : ∀ it ∈ rest, it.lo ≤ it.hi :=
        fun it hit => hlh it (List.mem_cons_of_mem _ hit)
      have hj' : j < rest.length := Nat.lt_of_succ_lt_succ hj
      exact gapRule_tail hgap hrest_lh rest[j] (List.getElem_mem hj')
  | a :: rest, hgap, hlh, i + 1, j + 1, hi, hj, hij => by
      have hgap' : GapRule g rest := gapRule_append (l₁ := [a]) (l₂ := rest) hgap
      have hrest_lh : ∀ it ∈ rest, it.lo ≤ it.hi :=
        fun it hit => hlh it (List.mem_cons_of_mem _ hit)
      exact gapRule_getElem hgap' hrest_lh
        (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hij)

private theorem ownRec_sep_of_prov (K : PhiConst2) (hK : K.Ok) (Gn : UnivGen d)
    (horig : ∀ src ∈ Gn.orig, InitOK K.g K.c1WL src) {I : IRec2 d}
    (hprov : ProvGen K Gn I) :
    (∀ j₁ j₂, j₁ < j₂ → j₂ ≤ I.base.str.length → (ownRec I j₁).e + K.g < (ownRec I j₂).s) ∧
      (∀ j, j ≤ I.base.str.length → I.base.first ≤ (ownRec I j).s ∧ (ownRec I j).e ≤ I.base.last) := by
  obtain ⟨src, hsrc, f, hf, -, pre, suf, ws, -, hstr, -, hterm⟩ := hprov
  have hg2 : 2 ≤ K.g := by
    have h6 : 6 ≤ K.g := hK.v1.1
    omega
  have hinv : Inv K.g f := final_facts (horig src hsrc) hg2 hf
  obtain ⟨tItem, hfeq, htlo, hthi⟩ :
      ∃ tItem : Item d, f = pre ++ ws.map .wd ++ tItem :: suf ∧
        tItem.lo = I.base.term.s ∧ tItem.hi = I.base.term.e := by
    rcases hterm with ⟨tw, hfeq, htrec, -⟩ | ⟨a, b, att, hfeq, -, hs, he, -⟩
    · refine ⟨.wd tw, hfeq, ?_, ?_⟩
      · change tw.toRec.s = I.base.term.s; rw [htrec]
      · change tw.toRec.e = I.base.term.e; rw [htrec]
    · exact ⟨.ob a b att, hfeq, hs.symm, he.symm⟩
  let L : List (Item d) := ws.map .wd ++ tItem :: suf
  have hfL : f = pre ++ L := by rw [hfeq, List.append_assoc]
  have hgapL : GapRule K.g L := by
    have h := hinv.gap
    rw [hfL] at h
    exact gapRule_append h
  have hlhL : ∀ it ∈ L, it.lo ≤ it.hi := fun it hit =>
    hinv.lohi it (by rw [hfL]; exact List.mem_append_right _ hit)
  have hlen : I.base.str.length = ws.length := by rw [hstr, List.length_map]
  have hkL : ∀ k, k ≤ I.base.str.length → k < L.length := by
    intro k hk
    simp only [L, List.length_append, List.length_map, List.length_cons]
    omega
  have hget : ∀ (k : ℕ) (hk : k ≤ I.base.str.length),
      (L[k]'(hkL k hk)).lo = (ownRec I k).s ∧ (L[k]'(hkL k hk)).hi = (ownRec I k).e := by
    intro k hk
    by_cases hlt : k < I.base.str.length
    · have hkw : k < (ws.map Item.wd).length := by simp [← hlen, hlt]
      have hkw' : k < ws.length := by omega
      have h1 : L[k]'(hkL k hk) = Item.wd (ws[k]'hkw') := by
        simp only [L, List.getElem_append_left hkw, List.getElem_map]
      have h2 : ownRec I k = (ws[k]'hkw').toRec := by
        unfold ownRec
        rw [List.getD_eq_getElem _ _ hlt]
        simp [hstr]
      rw [h1, h2]
      exact ⟨rfl, rfl⟩
    · have hkeq : k = ws.length := by omega
      have hkw : (ws.map Item.wd).length ≤ k := by simp [hkeq]
      have h1 : L[k]'(hkL k hk) = tItem := by
        dsimp only [L]
        rw [List.getElem_append_right hkw]
        simp [hkeq]
      have h2 : ownRec I k = I.base.term := by
        unfold ownRec
        rw [List.getD_eq_default _ _ (by omega)]
      rw [h1, h2]
      exact ⟨htlo, hthi⟩
  have hsep : ∀ j₁ j₂, j₁ < j₂ → j₂ ≤ I.base.str.length →
      (ownRec I j₁).e + K.g < (ownRec I j₂).s := by
    intro j₁ j₂ hlt hj₂
    have hj₁ : j₁ ≤ I.base.str.length := by omega
    have h := gapRule_getElem hgapL hlhL (hkL j₁ hj₁) (hkL j₂ hj₂) hlt
    rw [(hget j₁ hj₁).2, (hget j₂ hj₂).1] at h
    exact h
  have hse : ∀ j, j ≤ I.base.str.length → (ownRec I j).s ≤ (ownRec I j).e := by
    intro j hj
    have h := hlhL _ (List.getElem_mem (hkL j hj))
    rw [(hget j hj).1, (hget j hj).2] at h
    exact h
  have hfirst : I.base.first = (ownRec I 0).s := by
    unfold IRec.first ownRec
    cases I.base.str <;> rfl
  have hlast : I.base.last = (ownRec I I.base.str.length).e := by
    unfold IRec.last ownRec
    simp
  refine ⟨hsep, fun j hj => ⟨?_, ?_⟩⟩
  · rw [hfirst]
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · exact le_rfl
    · have h0 := hse 0 (Nat.zero_le _)
      have h0j := hsep 0 j hpos hj
      omega
  · rw [hlast]
    rcases eq_or_lt_of_le hj with rfl | hlt
    · exact le_rfl
    · have hjl := hsep j I.base.str.length hlt le_rfl
      have hl := hse I.base.str.length le_rfl
      omega

private theorem padIv_sep {g f₁ l₁ f₂ l₂ : ℕ} (hg : 1 ≤ g) (hf₁ : 1 ≤ f₁) (h₁ : f₁ ≤ l₁)
    (hf₂ : 1 ≤ f₂) (h₂ : f₂ ≤ l₂) (hd : Disjoint (padIv g f₁ l₁) (padIv g f₂ l₂)) :
    l₁ + g < f₂ ∨ l₂ + g < f₁ := by
  have hord : l₁ < f₂ ∨ l₂ < f₁ := by
    by_contra h
    have h12 : f₂ ≤ l₁ := le_of_not_gt fun hlt => h (Or.inl hlt)
    have h21 : f₁ ≤ l₂ := le_of_not_gt fun hlt => h (Or.inr hlt)
    have hm1 : max f₁ f₂ ∈ padIv g f₁ l₁ := by
      unfold padIv ell0; rw [mem_Icc]; omega
    have hm2 : max f₁ f₂ ∈ padIv g f₂ l₂ := by
      unfold padIv ell0; rw [mem_Icc]; omega
    exact Finset.disjoint_left.mp hd hm1 hm2
  rcases hord with h12 | h21
  · exact Or.inl ((padIv_disjoint_iff hg hf₁ h₁ h12 h₂).mp hd)
  · exact Or.inr ((padIv_disjoint_iff hg hf₂ h₂ h21 h₁).mp hd.symm)

end helpers

variable {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}

/-- Proof of the node `spans_sep`. -/
theorem spans_sep_proof (K : PhiConst2) (hK : K.Ok) (Gn : UnivGen d)
    (horig : ∀ src ∈ Gn.orig, InitOK K.g K.c1WL src) (P : DirectedProblem V d) (w : Word d t)
    (filt : IRec2 d → IRec2 d → Prop) (R : Finset (IRec2 d)) (hg : GenTerm K Gn P w filt R) :
    let X := fgeom P w R
    ∀ W W', W ≠ W' → X.ω W + K.g < X.α W' ∨ X.ω W' + K.g < X.α W := by
  intro X W W' hne
  obtain ⟨⟨I, j⟩, hI, hj⟩ := W
  obtain ⟨⟨I', j'⟩, hI', hj'⟩ := W'
  change I ∈ R at hI; change j ≤ I.base.str.length at hj
  change I' ∈ R at hI'; change j' ≤ I'.base.str.length at hj'
  show (ownRec I j).e + K.g < (ownRec I' j').s ∨ (ownRec I' j').e + K.g < (ownRec I j).s
  obtain ⟨hprov, hwf⟩ := mem_univ2 (hg.univ I hI)
  obtain ⟨hsepI, hboundsI⟩ := ownRec_sep_of_prov K hK Gn horig hprov
  by_cases hII' : I = I'
  · subst hII'
    have hjj' : j ≠ j' := fun h => hne (by subst h; rfl)
    rcases lt_or_gt_of_ne hjj' with hlt | hgt
    · exact Or.inl (hsepI j j' hlt hj')
    · exact Or.inr (hsepI j' j hgt hj)
  · obtain ⟨hprov', hwf'⟩ := mem_univ2 (hg.univ I' hI')
    obtain ⟨-, hboundsI'⟩ := ownRec_sep_of_prov K hK Gn horig hprov'
    have hdisj : Disjoint (padIv K.g I.base.first I.base.last)
        (padIv K.g I'.base.first I'.base.last) :=
      hg.valid.1.1 I hI I' hI' hII'
    have hg1 : 1 ≤ K.g := by
      have h6 : 6 ≤ K.g := hK.v1.1
      omega
    obtain ⟨-, hf1, hfl, -⟩ := hwf
    obtain ⟨-, hf1', hfl', -⟩ := hwf'
    have hpad := padIv_sep hg1 hf1 hfl hf1' hfl' hdisj
    have ⟨hI1, hI2⟩ := hboundsI j hj
    have ⟨hI'1, hI'2⟩ := hboundsI' j' hj'
    rcases hpad with h12 | h21
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

end CritFPTAS.ConcreteC.N
