import CritFPTAS.ConcreteCDefs

/-!
# ConcreteC node `d2_obs_fact` (proof, sorry-free)

`SCPhi3Valid.lean:177` (`ObsTests`, `WallCore`), `:130` (`obsOf`), `d6phiFinal.lean:136`
(`final_facts`), `d6phiDefs.lean:68–85` (`gapRule_tail`, `gapRule_append`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.ConcreteC.N

open Finset
open CritFPTAS.SC.Phi
open CritFPTAS.SC.Phi.Filter (FGeom IsWalk)

section term

variable {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}

private theorem padIv_disjoint_gt {g a b c d' : ℕ} (hg : 1 ≤ g) (hab : a ≤ b) (hcd : c ≤ d')
    (hd : Disjoint (padIv g a b) (padIv g c d')) : b + g < c ∨ d' + g < a := by
  by_contra h
  push Not at h
  have hx1 : max (a - 1) (c - 1) ∈ padIv g a b := by
    unfold padIv ell0; rw [mem_Icc]; omega
  have hx2 : max (a - 1) (c - 1) ∈ padIv g c d' := by
    unfold padIv ell0; rw [mem_Icc]; omega
  exact Finset.disjoint_left.mp hd hx1 hx2

private theorem padIv_subset {g a b f l : ℕ} (hf : f ≤ a) (hl : b ≤ l) :
    padIv g a b ⊆ padIv g f l := by
  intro x hx
  unfold padIv ell0 at hx ⊢
  rw [mem_Icc] at hx ⊢
  omega

private theorem gapRule_getElem_lt {g : ℕ} {l : List (Item d)}
    (hg : GapRule g l) (hlh : ∀ it ∈ l, it.lo ≤ it.hi)
    {a b : ℕ} (hab : a < b) (hb : b < l.length) :
    l[a].hi + g < l[b].lo := by
  induction l generalizing a b with
  | nil => simp at hb
  | cons A rest ih =>
    cases a with
    | zero =>
      cases b with
      | zero => omega
      | succ b' =>
        exact gapRule_tail hg (fun it hit => hlh it (List.mem_cons_of_mem _ hit))
          (rest[b']'(by simpa using hb)) (List.getElem_mem (by simpa using hb))
    | succ a' =>
      cases b with
      | zero => omega
      | succ b' =>
        have hrest : GapRule g rest := by
          cases rest with
          | nil => simp at hb
          | cons _ _ => exact hg.2
        exact ih hrest (fun it hit => hlh it (List.mem_cons_of_mem _ hit))
          (by omega) (by simpa using hb)

private theorem ownRec_bounds {K : PhiConst2} (hK : K.Ok) {Gn : UnivGen d}
    (horig : ∀ src ∈ Gn.orig, InitOK K.g K.c1WL src) {I : IRec2 d} (hI : I ∈ univ2 K Gn t)
    {j : ℕ} (hj : j ≤ I.base.str.length) :
    (ownRec I j).s ≤ (ownRec I j).e ∧
    I.base.first ≤ (ownRec I j).s ∧
    (ownRec I j).e ≤ I.base.last ∧
    (j < I.base.str.length → (ownRec I j).e + K.g < I.base.term.s) := by
  obtain ⟨⟨src, hsrc, f, hf, -, pre, suf, ws, -, hstr, -, hterm⟩, -⟩ := mem_univ2 hI
  have hg2 : 2 ≤ K.g := by
    have h6 : 6 ≤ K.g := hK.v1.1
    omega
  have hinv : Inv K.g f := final_facts (horig src hsrc) hg2 hf
  obtain ⟨termIt, hfeq, htlo, hthi⟩ :
      ∃ termIt : Item d, f = pre ++ ws.map Item.wd ++ termIt :: suf ∧
        termIt.lo = I.base.term.s ∧ termIt.hi = I.base.term.e := by
    rcases hterm with ⟨tw, hfeq, htrec, -, -, -⟩ | ⟨a, b, att, hfeq, -, ha, hb, -⟩
    · refine ⟨Item.wd tw, hfeq, ?_, ?_⟩
      · change tw.s = I.base.term.s; rw [← htrec]
      · change tw.e = I.base.term.e; rw [← htrec]
    · exact ⟨Item.ob a b att, hfeq, ha.symm, hb.symm⟩
  let L : List (Item d) := ws.map Item.wd ++ termIt :: suf
  have hgapL : GapRule K.g L := by
    have h := hinv.gap
    rw [hfeq, List.append_assoc] at h
    exact gapRule_append h
  have hlohiL : ∀ it ∈ L, it.lo ≤ it.hi := fun it hit =>
    hinv.lohi it (by rw [hfeq, List.append_assoc]; exact List.mem_append_right pre hit)
  have hlen : I.base.str.length = ws.length := by rw [hstr, List.length_map]
  have hLlen : ws.length < L.length := by simp [L]
  have hlo : ∀ k (hk : k ≤ ws.length), (L[k]'(by omega)).lo = (ownRec I k).s := by
    intro k hk
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · have hget : L[k]'(by omega) = Item.wd (ws[k]'hlt) := by
        simp [L, List.getElem_append_left, hlt]
      have hrec : ownRec I k = (ws[k]'hlt).toRec := by
        unfold ownRec
        rw [List.getD_eq_getElem _ _ (by omega)]
        simp [hstr]
      rw [hget, hrec]; rfl
    · have hget : L[ws.length]'(by omega) = termIt := by
        simp [L, List.getElem_append_right]
      have hrec : ownRec I ws.length = I.base.term := by
        unfold ownRec
        rw [List.getD_eq_default _ _ (by omega)]
      rw [hget, hrec, htlo]
  have hhi : ∀ k (hk : k ≤ ws.length), (L[k]'(by omega)).hi = (ownRec I k).e := by
    intro k hk
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · have hget : L[k]'(by omega) = Item.wd (ws[k]'hlt) := by
        simp [L, List.getElem_append_left, hlt]
      have hrec : ownRec I k = (ws[k]'hlt).toRec := by
        unfold ownRec
        rw [List.getD_eq_getElem _ _ (by omega)]
        simp [hstr]
      rw [hget, hrec]; rfl
    · have hget : L[ws.length]'(by omega) = termIt := by
        simp [L, List.getElem_append_right]
      have hrec : ownRec I ws.length = I.base.term := by
        unfold ownRec
        rw [List.getD_eq_default _ _ (by omega)]
      rw [hget, hrec, hthi]
  have hfirst : I.base.first = (ownRec I 0).s := by
    unfold IRec.first ownRec
    cases I.base.str <;> rfl
  have hlast : I.base.last = (ownRec I ws.length).e := by
    unfold IRec.last ownRec
    rw [List.getD_eq_default _ _ (by omega)]
  have hj' : j ≤ ws.length := by omega
  have hj_lh : (ownRec I j).s ≤ (ownRec I j).e := by
    rw [← hlo j hj', ← hhi j hj']
    exact hlohiL _ (List.getElem_mem _)
  have h0_lh : (ownRec I 0).s ≤ (ownRec I 0).e := by
    rw [← hlo 0 (Nat.zero_le _), ← hhi 0 (Nat.zero_le _)]
    exact hlohiL _ (List.getElem_mem _)
  have ht_lh : (ownRec I ws.length).s ≤ (ownRec I ws.length).e := by
    rw [← hlo ws.length le_rfl, ← hhi ws.length le_rfl]
    exact hlohiL _ (List.getElem_mem _)
  have hterm_s : (ownRec I ws.length).s = I.base.term.s := by
    unfold ownRec; rw [List.getD_eq_default _ _ (by omega)]
  refine ⟨hj_lh, ?_, ?_, ?_⟩
  · rw [hfirst]
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · exact le_rfl
    · have hlt := gapRule_getElem_lt hgapL hlohiL hpos (by omega : j < L.length)
      rw [hhi 0 (Nat.zero_le _), hlo j hj'] at hlt
      omega
  · rw [hlast]
    rcases Nat.lt_or_eq_of_le hj' with hltj | rfl
    · have hlt := gapRule_getElem_lt hgapL hlohiL hltj hLlen
      rw [hhi j hj', hlo ws.length le_rfl] at hlt
      omega
    · exact le_rfl
  · intro hjlt
    have hlt := gapRule_getElem_lt hgapL hlohiL (by omega : j < ws.length) hLlen
    rw [hhi j hj', hlo ws.length le_rfl, hterm_s] at hlt
    exact hlt

/-- Proof of the node `d2_obs_fact`. -/
theorem d2_obs_fact_proof (K : PhiConst2) (hK : K.Ok) (Gn : UnivGen d)
    (horig : ∀ src ∈ Gn.orig, InitOK K.g K.c1WL src) (P : DirectedProblem V d) (w : Word d t)
    (filt : IRec2 d → IRec2 d → Prop) (R : Finset (IRec2 d)) (hg : GenTerm K Gn P w filt R) :
    let X := fgeom P w R
    ∀ W k, X.isFree W → k ∈ X.Obs → X.ω W + G0c K + 1 ≤ k ∨ k + G0c K + 1 ≤ X.α W := by
  intro X W k hfree hk
  obtain ⟨⟨I, j⟩, hI, hj⟩ := W
  change I ∈ R at hI
  change j ≤ I.base.str.length at hj
  change ownKind I j ≠ OKind.wall at hfree
  have hg1 : 1 ≤ K.g := by
    have h6 : 6 ≤ K.g := hK.v1.1
    omega
  have hG0 : G0c K + 1 = K.g := by unfold G0c; omega
  obtain ⟨hse, hfa, hwl, hjterm⟩ := ownRec_bounds hK horig (hg.univ I hI) hj
  change (ownRec I j).e + G0c K + 1 ≤ k ∨ k + G0c K + 1 ≤ (ownRec I j).s
  rcases hk with hkPi | ⟨J, hJ, hJwall, hJs, hJe⟩
  · have hsub_k : padIv K.g k k ⊆ obsOf K.g (SCB25.permBare P w) := by
      unfold obsOf
      exact Finset.subset_biUnion_of_mem (fun o => padIv K.g o o) hkPi
    have hdisj : Disjoint (padIv K.g (ownRec I j).s (ownRec I j).e) (padIv K.g k k) := by
      by_cases hIwall : I.base.tkind = OKind.wall
      · have hjlt : j < I.base.str.length := by
          by_contra hge
          apply hfree
          unfold ownKind
          rw [if_neg hge]
          exact hIwall
        have hmem : ownRec I j ∈ I.base.str := by
          unfold ownRec
          rw [List.getD_eq_getElem _ _ hjlt]
          exact List.getElem_mem hjlt
        have hwc := (hg.valid.2.2 I hI).2 hIwall
        exact (hwc.2.2.2.2.2.2.1 _ hmem).mono_right hsub_k
      · have hpad := ((hg.valid.2.2 I hI).1 hIwall).1
        exact hpad.mono (padIv_subset hfa hwl) hsub_k
    rcases padIv_disjoint_gt hg1 hse le_rfl hdisj with h1 | h2
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · by_cases hJI : J = I
    · rw [hJI] at hJwall hJs
      have hjlt : j < I.base.str.length := by
        by_contra hge
        apply hfree
        unfold ownKind
        rw [if_neg hge]
        exact hJwall
      have hlt := hjterm hjlt
      exact Or.inl (by omega)
    · have hdisj : Disjoint (I.base.pad K.toV1) (J.base.pad K.toV1) :=
        hg.valid.1.1 I hI J hJ (Ne.symm hJI)
      have hwfI := (mem_univ2 (hg.univ I hI)).2
      have hwfJ := (mem_univ2 (hg.univ J hJ)).2
      have hflI : I.base.first ≤ I.base.last := hwfI.2.2.1
      have hflJ : J.base.first ≤ J.base.last := hwfJ.2.2.1
      have hJfirst : J.base.first ≤ J.base.term.s := by
        have h := (ownRec_bounds hK horig (hg.univ J hJ) le_rfl).2.1
        unfold ownRec at h
        rwa [List.getD_eq_default _ _ le_rfl] at h
      have hJlast : J.base.term.e = J.base.last := rfl
      rcases padIv_disjoint_gt hg1 hflI hflJ hdisj with h1 | h2
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)

end term

end CritFPTAS.ConcreteC.N
