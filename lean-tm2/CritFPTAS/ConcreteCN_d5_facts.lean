import CritFPTAS.ConcreteCDefs

/-!
# ConcreteC node `d5_facts` (proof, sorry-free)

R04 (D5) (`d5_mark`, `d5_issue`, `d5_run`): `d6phiFinal.lean:136` (`final_facts`),
`d6phiDefs.lean:80` (`gapRule_append`), `SCPhiPlace.lean:332` (`FromFinal`),
`SCPhi2Place.lean:581` (`ValidR2` clause 1).
-/

namespace CritFPTAS.ConcreteC.N

open Finset
open CritFPTAS.SC.Phi

private theorem gapRule_getElem {d g : ℕ} :
    ∀ {l : List (Item d)} (_ : GapRule g l) {k : ℕ} (hk : k + 1 < l.length),
      l[k].hi + g < l[k + 1].lo
  | [], _, _, hk => by simp at hk
  | [_], _, _, hk => by simp at hk
  | _ :: _ :: _, h, 0, _ => h.1
  | _ :: B :: rest, h, k + 1, hk =>
      gapRule_getElem (l := B :: rest) h.2 (k := k) (by simpa using hk)

private theorem recPlace_of_univ2_aux {d t : ℕ} (K : PhiConst2) (hK : K.Ok) (Gn : UnivGen d)
    (horig : ∀ src ∈ Gn.orig, InitOK K.g K.c1WL src) {I : IRec2 d} (hI : I ∈ univ2 K Gn t) :
    RecPlace K I := by
  obtain ⟨⟨src, hsrc, f, hf, -, pre, suf, ws, hws, hstr, hpiv, hterm⟩, -⟩ := mem_univ2 hI
  have hg2 : 2 ≤ K.g := by
    have h6 : 6 ≤ K.g := hK.v1.1
    omega
  have hinv : Inv K.g f := final_facts (horig src hsrc) hg2 hf
  have hterm_common :
      ∃ tItem : Item d, f = pre ++ ws.map Item.wd ++ tItem :: suf ∧
        tItem.lo = I.base.term.s ∧ tItem.hi = I.base.term.e ∧
        (I.base.tkind = OKind.D → I.base.term.s ≤ I.base.tmark ∧ I.base.tmark ≤ I.base.term.e) ∧
        (I.base.tkind ≠ OKind.D → I.base.tmark ≤ I.base.term.s ∧ I.base.term.s ≤ I.base.tmark + 1) := by
    rcases hterm with ⟨tw, hfeq, htrec, htfin, htk, htm⟩ | ⟨a, b, att, hfeq, htk, hs, he, htm⟩
    · refine ⟨Item.wd tw, hfeq, ?_, ?_, ?_, ?_⟩
      · simp [Item.lo, ← htrec]
      · simp [Item.hi, ← htrec]
      · intro hD
        have htw_mem : tw ∈ words f := mem_words (by rw [hfeq]; simp)
        have htpos := (hinv.pos tw htw_mem).2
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
      · intro hneD
        cases hst : tw.st with
        | CD j => rw [hst] at htk; simp [kindOf] at htk; exact absurd htk hneD
        | CO x y =>
          rw [hst] at htm; simp only [WSt.cdPiv] at htm
          have hts : I.base.term.s = tw.s := by rw [← htrec]
          omega
        | CP x =>
          rw [hst] at htm; simp only [WSt.cdPiv] at htm
          have hts : I.base.term.s = tw.s := by rw [← htrec]
          omega
        | U1 x => rw [hst] at htfin; simp [WSt.unfinished] at htfin
        | U2 i L => rw [hst] at htfin; simp [WSt.unfinished] at htfin
        | U3 x i => rw [hst] at htfin; simp [WSt.unfinished] at htfin
    · refine ⟨Item.ob a b att, hfeq, hs.symm, he.symm, ?_, ?_⟩
      · intro hD; rw [htk] at hD; cases hD
      · intro _; omega
  obtain ⟨tItem, hfeq, hlo, hhi, hDmark, hneDmark⟩ := hterm_common
  have hlen : I.base.strPiv.length = I.base.str.length := by simp [hstr, hpiv]
  have hterm_le : I.base.term.s ≤ I.base.term.e := by
    have htmem : tItem ∈ f := by rw [hfeq]; simp
    have := hinv.lohi tItem htmem
    omega
  refine ⟨hlen, ?_, hterm_le, hDmark, hneDmark⟩
  intro k hk
  have hkws : k < ws.length := by simpa [hstr] using hk
  let x : WWord d := ws[k]'hkws
  have hxmem : x ∈ ws := List.getElem_mem hkws
  obtain ⟨j, hj⟩ := hws x hxmem
  have hx_in_f : Item.wd x ∈ f := by
    rw [hfeq]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hxmem))
  have hxpos : x.s ≤ j ∧ j ≤ x.e := by
    have hp := (hinv.pos x (mem_words hx_in_f)).2
    unfold WWord.StPos at hp
    rw [hj] at hp
    exact hp
  have hownk : ownRec I k = x.toRec := by
    unfold ownRec
    rw [List.getD_eq_getElem _ _ hk]
    simp [hstr, x]
  have hmarkk : ownMark I k = j := by
    unfold ownMark
    rw [if_pos hk, List.getD_eq_getElem _ _ (by omega)]
    simp [hpiv, x, hj, WSt.cdPiv]
  have hgap_list : GapRule K.g (ws.map Item.wd ++ tItem :: suf) := by
    have h1 := hinv.gap
    rw [hfeq, List.append_assoc] at h1
    exact gapRule_append h1
  have hstep : (ws.map Item.wd ++ tItem :: suf)[k]'(by simp; omega) = Item.wd x := by
    rw [List.getElem_append_left (by simp; omega)]
    simp [x]
  have hgapk : x.e + K.g < (ownRec I (k + 1)).s := by
    have hg := gapRule_getElem hgap_list (k := k) (by simp; omega)
    rw [hstep] at hg
    by_cases hk1 : k + 1 < ws.length
    · have hnext : (ws.map Item.wd ++ tItem :: suf)[k + 1]'(by simp; omega) =
          Item.wd (ws[k + 1]'hk1) := by
        rw [List.getElem_append_left (by simp; omega)]
        simp
      have hownk1 : ownRec I (k + 1) = (ws[k + 1]'hk1).toRec := by
        unfold ownRec
        rw [List.getD_eq_getElem _ _ (by simpa [hstr] using hk1)]
        simp [hstr]
      rw [hnext] at hg
      simpa [Item.hi, Item.lo, hownk1] using hg
    · have hkeq : k + 1 = ws.length := by omega
      have hnext : (ws.map Item.wd ++ tItem :: suf)[k + 1]'(by simp; omega) = tItem := by
        rw [List.getElem_append_right (by simp; omega)]
        simp [hkeq]
      have hownk1 : ownRec I (k + 1) = I.base.term := by
        unfold ownRec
        rw [List.getD_eq_default _ _ (by simp [hstr]; omega)]
      rw [hnext, hlo] at hg
      simpa [Item.hi, hownk1] using hg
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hownk]; exact le_trans hxpos.1 hxpos.2
  · rw [hownk]; exact hgapk
  · rw [hownk, hmarkk]; exact hxpos.1
  · rw [hownk, hmarkk]; exact hxpos.2

private theorem ownRec_step_lt {d : ℕ} {K : PhiConst2} {I : IRec2 d} (hrec : RecPlace K I) :
    ∀ {k₁ k₂ : ℕ}, k₁ < k₂ → k₂ ≤ I.base.str.length → (ownRec I k₁).e + K.g < (ownRec I k₂).s
  | _, 0, hlt, _ => by omega
  | k₁, m + 1, hlt, hle => by
    by_cases heq : k₁ = m
    · subst heq
      exact (hrec.2.1 k₁ (by omega)).2.1
    · have h1 := ownRec_step_lt hrec (k₁ := k₁) (k₂ := m) (by omega) (by omega)
      have h2 := hrec.2.1 m (by omega)
      omega

private theorem ownRec_zero_s {d : ℕ} (I : IRec2 d) : (ownRec I 0).s = I.base.first := by
  unfold ownRec IRec.first
  cases I.base.str <;> rfl

private theorem ownRec_len {d : ℕ} (I : IRec2 d) : ownRec I I.base.str.length = I.base.term := by
  unfold ownRec
  simp

private theorem ownRec_bounds {d : ℕ} {K : PhiConst2} {I : IRec2 d} (hrec : RecPlace K I)
    {k : ℕ} (hk : k ≤ I.base.str.length) :
    I.base.first ≤ (ownRec I k).s ∧ (ownRec I k).s ≤ (ownRec I k).e ∧
      (ownRec I k).e ≤ I.base.last := by
  have hse : (ownRec I k).s ≤ (ownRec I k).e := by
    by_cases hlt : k < I.base.str.length
    · exact (hrec.2.1 k hlt).1
    · have heq : k = I.base.str.length := by omega
      rw [heq, ownRec_len]
      exact hrec.2.2.1
  have hfirst : I.base.first ≤ (ownRec I k).s := by
    by_cases hk0 : k = 0
    · rw [hk0, ownRec_zero_s]
    · have h0 := (hrec.2.1 0 (by omega)).1
      rw [ownRec_zero_s] at h0
      have hlt := ownRec_step_lt hrec (k₁ := 0) (k₂ := k) (by omega) hk
      omega
  have hlast : (ownRec I k).e ≤ I.base.last := by
    by_cases hlt : k < I.base.str.length
    · have hstep := ownRec_step_lt hrec (k₁ := k) (k₂ := I.base.str.length) hlt le_rfl
      rw [ownRec_len] at hstep
      have hte := hrec.2.2.1
      show (ownRec I k).e ≤ I.base.term.e
      omega
    · have heq : k = I.base.str.length := by omega
      rw [heq, ownRec_len]
      rfl
  exact ⟨hfirst, hse, hlast⟩

private theorem padIv_disjoint_sep {g f₁ l₁ f₂ l₂ : ℕ} (hg : 1 ≤ g)
    (h1 : f₁ ≤ l₁) (h2 : f₂ ≤ l₂) (hd : Disjoint (padIv g f₁ l₁) (padIv g f₂ l₂)) :
    l₁ < f₂ ∨ l₂ < f₁ := by
  by_contra h
  push Not at h
  have hm1 : max f₁ f₂ ∈ padIv g f₁ l₁ := by
    unfold padIv ell0
    rw [mem_Icc]
    omega
  have hm2 : max f₁ f₂ ∈ padIv g f₂ l₂ := by
    unfold padIv ell0
    rw [mem_Icc]
    omega
  exact Finset.disjoint_left.mp hd hm1 hm2

variable {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}

/-- Proof of the node `d5_facts`. -/
theorem d5_facts_proof (K : PhiConst2) (hK : K.Ok) (Gn : UnivGen d)
    (horig : ∀ src ∈ Gn.orig, InitOK K.g K.c1WL src) (P : DirectedProblem V d) (w : Word d t)
    (filt : IRec2 d → IRec2 d → Prop) (R : Finset (IRec2 d)) (hg : GenTerm K Gn P w filt R) :
    let X := fgeom P w R
    (∀ W, X.α W ≤ X.μ W + 1 ∧ X.μ W ≤ X.ω W) ∧
      (∀ r, X.μ (X.owner r) ≤ X.pos r) ∧
      (∀ Ω W, X.i₁ Ω ≤ X.μ Ω → W ≠ Ω → W ∉ X.strMem Ω → X.ω W < X.i₁ Ω ∨ X.ω Ω < X.α W) := by
  intro X
  have hrec : ∀ I ∈ R, RecPlace K I := fun I hI =>
    recPlace_of_univ2_aux K hK Gn horig (hg.univ I hI)
  have hg1 : 1 ≤ K.g := by
    have h6 : 6 ≤ K.g := hK.v1.1
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro W
    obtain ⟨⟨I, k⟩, hIR, hk⟩ := W
    dsimp only at hIR hk
    have hr := hrec I hIR
    show (ownRec I k).s ≤ ownMark I k + 1 ∧ ownMark I k ≤ (ownRec I k).e
    by_cases hlt : k < I.base.str.length
    · obtain ⟨-, -, h1, h2⟩ := hr.2.1 k hlt
      exact ⟨by omega, h2⟩
    · have heq : k = I.base.str.length := by omega
      rw [heq, ownRec_len]
      have hm : ownMark I I.base.str.length = I.base.tmark := by simp [ownMark]
      rw [hm]
      by_cases hD : I.base.tkind = OKind.D
      · obtain ⟨h1, h2⟩ := hr.2.2.2.1 hD
        exact ⟨by omega, h2⟩
      · obtain ⟨h1, h2⟩ := hr.2.2.2.2 hD
        have hte := hr.2.2.1
        exact ⟨h2, by omega⟩
  · intro r
    by_cases hD : X.isD r
    · rw [← hg.decor.row_D r hD]
    · have hspan : X.α (X.owner r) ≤ X.pos r := (hg.decor.row_span r).1
      have hI : r.1.1 ∈ R := r.2.1
      have hr := hrec r.1.1 hI
      let k := ownIdx r.1.1 (rowOf r).pos
      have hk_le : k ≤ r.1.1.base.str.length := ownIdx_le _ _
      have hnotlt : ¬ k < r.1.1.base.str.length := by
        intro hlt
        apply hD
        show ownKind r.1.1 k = OKind.D
        simp [ownKind, hlt]
      have hkeq : k = r.1.1.base.str.length := by omega
      have hneD : r.1.1.base.tkind ≠ OKind.D := by
        intro htk
        apply hD
        show ownKind r.1.1 k = OKind.D
        simp [ownKind, hkeq, htk]
      have hm : X.μ (X.owner r) = r.1.1.base.tmark := by
        show ownMark r.1.1 k = r.1.1.base.tmark
        simp [ownMark, hkeq]
      have ha : X.α (X.owner r) = r.1.1.base.term.s := by
        show (ownRec r.1.1 k).s = r.1.1.base.term.s
        rw [hkeq, ownRec_len]
      have htm := (hr.2.2.2.2 hneD).1
      omega
  · intro Ω W hi1 hne hnotstr
    obtain ⟨⟨I, kΩ⟩, hIR, hkΩ⟩ := Ω
    obtain ⟨⟨J, kW⟩, hJR, hkW⟩ := W
    dsimp only at hIR hkΩ hJR hkW
    have hrI := hrec I hIR
    have hrJ := hrec J hJR
    have hkΩ_eq : kΩ = I.base.str.length := by
      by_contra hne_len
      have h1 : X.i₁ ⟨(I, kΩ), hIR, hkΩ⟩ = ownMark I kΩ + 1 := by
        show i1Of I kΩ = ownMark I kΩ + 1
        simp [i1Of, hne_len]
      have h2 : X.μ ⟨(I, kΩ), hIR, hkΩ⟩ = ownMark I kΩ := rfl
      omega
    have hstr_pos : 0 < I.base.str.length := by
      have hlen := hrI.1
      cases hp : I.base.strPiv with
      | nil =>
        have h1 : X.i₁ ⟨(I, kΩ), hIR, hkΩ⟩ = I.base.tmark + 1 := by
          show i1Of I kΩ = I.base.tmark + 1
          simp [i1Of, hkΩ_eq, hp]
        have h2 : X.μ ⟨(I, kΩ), hIR, hkΩ⟩ = I.base.tmark := by
          show ownMark I kΩ = I.base.tmark
          simp [ownMark, hkΩ_eq]
        omega
      | cons _ _ =>
        rw [hp] at hlen
        simp at hlen
        omega
    have hfirst_le_i1 : I.base.first ≤ X.i₁ ⟨(I, kΩ), hIR, hkΩ⟩ := by
      have hi1_eq : X.i₁ ⟨(I, kΩ), hIR, hkΩ⟩ = ownMark I 0 := by
        show i1Of I kΩ = ownMark I 0
        have hlen := hrI.1
        cases hp : I.base.strPiv with
        | nil =>
          rw [hp] at hlen
          simp at hlen
          omega
        | cons p ps =>
          simp [i1Of, hkΩ_eq, ownMark, hstr_pos, hp]
      rw [hi1_eq, ← ownRec_zero_s I]
      exact (hrI.2.1 0 hstr_pos).2.2.1
    have hωΩ : X.ω ⟨(I, kΩ), hIR, hkΩ⟩ = I.base.last := by
      show (ownRec I kΩ).e = I.base.term.e
      rw [hkΩ_eq, ownRec_len]
    have hJI : J ≠ I := by
      intro hEq
      subst hEq
      by_cases hlt : kW < J.base.str.length
      · exact hnotstr ⟨rfl, hlt, hkΩ_eq⟩
      · have hkW_eq : kW = J.base.str.length := by omega
        apply hne
        exact Subtype.ext (Prod.ext rfl (by dsimp only; omega))
    have hdisj : Disjoint (padIv K.g I.base.first I.base.last)
        (padIv K.g J.base.first J.base.last) := by
      have hKg : K.toV1.g = K.g := rfl
      rw [← hKg]
      exact hg.valid.1.1 I hIR J hJR hJI.symm
    have hI_le : I.base.first ≤ I.base.last := (mem_univ2 (hg.univ I hIR)).2.2.2.1
    have hJ_le : J.base.first ≤ J.base.last := (mem_univ2 (hg.univ J hJR)).2.2.2.1
    have hW_bds := ownRec_bounds hrJ hkW
    rcases padIv_disjoint_sep hg1 hI_le hJ_le hdisj with hIL | hJL
    · right
      show X.ω ⟨(I, kΩ), hIR, hkΩ⟩ < (ownRec J kW).s
      omega
    · left
      show (ownRec J kW).e < X.i₁ ⟨(I, kΩ), hIR, hkΩ⟩
      omega

end CritFPTAS.ConcreteC.N
