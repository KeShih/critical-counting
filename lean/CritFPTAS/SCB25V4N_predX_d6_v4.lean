import CritFPTAS.SCB25V4Defs

/-!
# SC-B25 v4 node `predX_d6_v4` (`combination.md:94`; COMP-T14 §3 SC-B25 row, §8 risk 2)

Port of the root proof `SCB25N_predX_d6.predX_d6_proof` (whose helpers are `private` there and are
copied here) to D6 v4.  The v3 proof never uses `WallCore` (clause 1 or any other): the obstacle tests of
`O_*` are used as a black box, and optional items are directional records (`OptShape`), never walls.  The
changes are therefore: `univ4` and `WF4` for `O_*` (only the row-length clause, which is `WF2`'s verbatim,
is used), `SpatialLoc4`, `ValidR4`/`ObsTests4` (`WallCore4`) and `ItemValidOpt4`.  The helpers take the
row-length clause instead of `WF2`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCB25

open Finset Real MeasureTheory
open CritFPTAS.SC.Phi
open CritFPTAS.SCCube
open CritFPTAS.SCProb (pathSum)
open CriticalCounting.HardCore.Walk.Entropy (ex)

private theorem forb_sub_wins {d : ℕ} (I : IRec d) : I.forb ⊆ I.wins := by
  have row : ∀ r : RowD, r.forbWin ⊆ r.suppWin := by
    intro r x hx
    cases ha : r.alt with
    | none => simp [RowD.forbWin, ha] at hx
    | some a =>
      rcases a with ⟨h, b⟩
      cases b <;> simp only [RowD.forbWin, RowD.suppWin, ha, mem_Icc] at hx ⊢ <;> omega
  intro x hx
  have aux : ∀ rs : List RowD,
      x ∈ (rs.map RowD.forbWin).foldr (· ∪ ·) ∅ →
        x ∈ (rs.map RowD.suppWin).foldr (· ∪ ·) ∅ := by
    intro rs
    induction rs with
    | nil => simp
    | cons r rs ih =>
      simp only [List.map_cons, List.foldr_cons, mem_union]
      rintro (hx | hx)
      · exact Or.inl (row r hx)
      · exact Or.inr (ih hx)
  exact aux I.rows hx

private theorem pad_sub_supp {d : ℕ} {K : PhiConst} (I : IRec d) : I.pad K ⊆ I.supp K := by
  intro x hx
  simp only [IRec.supp, mem_union]
  exact Or.inl (Or.inl hx)

private theorem wins_sub_supp {d : ℕ} {K : PhiConst} (I : IRec d) : I.wins ⊆ I.supp K := by
  intro x hx
  simp only [IRec.supp, mem_union]
  exact Or.inl (Or.inr hx)

private theorem tgts_sub_supp {d : ℕ} {K : PhiConst} (I : IRec d) : I.tgts ⊆ I.supp K := by
  intro x hx
  simp only [IRec.supp, mem_union]
  exact Or.inr hx

private theorem mem_rowsOf_union {d : ℕ} {O C : Finset (IRec2 d)} {x : RowX d} :
    x ∈ rowsOf id (O ∪ C) ↔ x ∈ rowsOf id O ∨ x ∈ rowsOf id C := by
  simp only [rowsOf, List.mem_flatMap, Finset.mem_toList, mem_union]
  constructor
  · rintro ⟨I, hI | hI, hx⟩
    · exact Or.inl ⟨I, hI, hx⟩
    · exact Or.inr ⟨I, hI, hx⟩
  · rintro (⟨I, hI, hx⟩ | ⟨I, hI, hx⟩)
    · exact ⟨I, Or.inl hI, hx⟩
    · exact ⟨I, Or.inr hI, hx⟩

private theorem exists_of_view_out {d : ℕ} {rs : List (RowX d)} {r : ℕ}
    {o : Probe2A2.Out (ℕ ⊕ ℕ) ℕ ℕ}
    (h : (arrowView rs).out (.inl r) = o) (ho : o ≠ .none) :
    ∃ x ∈ rs, x.rid = r ∧ outOf x = o := by
  change ((lookupR rs r).map outOf).getD .none = o at h
  cases hl : lookupR rs r with
  | none =>
    rw [hl] at h
    simp only [Option.map_none, Option.getD_none] at h
    exact (ho h.symm).elim
  | some x =>
    rw [hl] at h
    simp only [Option.map_some, Option.getD_some] at h
    refine ⟨x, List.mem_of_find?_eq_some hl, ?_, h⟩
    simpa using (List.find?_some hl)

private theorem receiver_mem_rowsOf {d : ℕ} {K : PhiConst2} {filt : IRec2 d → IRec2 d → Prop}
    {R : Finset (IRec2 d)} (hv : ValidR2 K id filt R)
    (hwf : ∀ I ∈ R, I.rx.length = I.base.rows.length) {I : IRec2 d} (hI : I ∈ R) {x : RowX d}
    (hx : x ∈ I.rx) {b : ℕ} (hb : x.rcv = some b) :
    ∃ y ∈ rowsOf id R, y.rid = b := by
  obtain ⟨r, hr, hq⟩ := N2.ArrView.exists_row_of_rx (hwf I hI) hx
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hrecv, -, -⟩ := hv
  obtain ⟨J, hJ, hbJ, -⟩ := hrecv I hI (r, x) hq b hb
  unfold IRec2.rids at hbJ
  obtain ⟨y, hy, hyr⟩ := List.mem_map.mp hbJ
  exact ⟨y, N2.ArrView.mem_rowsOf hJ hy, hyr⟩

private theorem firstOfWord_rowsOf_mono {d : ℕ} {R U : Finset (IRec2 d)}
    (hRU : R ⊆ U)
    (hlocal : ∀ I ∈ U, ∀ J ∈ U, I ≠ J → Disjoint I.words J.words)
    {w : ℕ} {y : RowX d} (hf : firstOfWord (rowsOf id R) w = some y) :
    firstOfWord (rowsOf id U) w = some y := by
  unfold firstOfWord rowsOf at hf ⊢
  rw [List.find?_flatMap, List.findSome?_eq_some_iff] at hf ⊢
  obtain ⟨l₁, I, l₂, hlist, hfI, -⟩ := hf
  have hIR : I ∈ R := by
    apply Finset.mem_toList.mp
    rw [hlist]
    exact List.mem_append_right _ List.mem_cons_self
  have hIU : I ∈ U := hRU hIR
  have hyI : y ∈ I.rx := List.mem_of_find?_eq_some hfI
  have hyw : y.wd = w := by simpa using List.find?_some hfI
  obtain ⟨m₁, m₂, hm⟩ := List.mem_iff_append.mp (Finset.mem_toList.mpr hIU)
  refine ⟨m₁, I, m₂, hm, hfI, ?_⟩
  intro J hJm
  apply List.find?_eq_none.mpr
  intro z hz hzw
  have hJw : z.wd = w := by simpa using hzw
  have hJU : J ∈ U := by
    apply Finset.mem_toList.mp
    rw [hm]
    exact List.mem_append_left _ hJm
  have hzword : w ∈ J.words := by
    unfold IRec2.words
    rw [← hJw, List.mem_toFinset, List.mem_map]
    exact ⟨z, hz, rfl⟩
  have hyword : w ∈ I.words := by
    unfold IRec2.words
    rw [← hyw, List.mem_toFinset, List.mem_map]
    exact ⟨y, hyI, rfl⟩
  by_cases hJI : J = I
  · subst J
    have hnd := Finset.nodup_toList U
    rw [hm, List.nodup_append] at hnd
    exact hnd.2.2 I hJm I (by simp) rfl
  · exact Finset.disjoint_left.mp (hlocal J hJU I hIU hJI) hzword hyword

private theorem convRows_extension {d : ℕ} {K : PhiConst2} {filt : IRec2 d → IRec2 d → Prop}
    {R U : Finset (IRec2 d)} (hRU : R ⊆ U) (hv : ValidR2 K id filt R)
    (hwf : ∀ I ∈ R, I.rx.length = I.base.rows.length) (hndU : ((rowsOf id U).map (·.rid)).Nodup)
    (hlocal : ∀ I ∈ U, ∀ J ∈ U, I ≠ J → Disjoint I.words J.words)
    (hc : ConvRows (rowsOf id R)) :
    (∀ x ∈ rowsOf id R, ∀ s r', outOf x = .demand (.set s) r' →
      s ≠ (arrowView (rowsOf id U)).ownSet (.inl x.rid)) ∧
    (∀ x ∈ rowsOf id R, ∀ s r', outOf x = .demand (.set s) r' →
      (arrowView (rowsOf id U)).word r' = s) ∧
    (∀ x ∈ rowsOf id R, ∀ w r', outOf x = .demand (.stretch w) r' →
      r' = (arrowView (rowsOf id U)).carrier w) ∧
    (∀ x ∈ rowsOf id R, ∀ r', outOf x = .matrix r' →
      (arrowView (rowsOf id U)).word r' ≠ (arrowView (rowsOf id U)).word (.inl x.rid)) ∧
    (∀ x ∈ rowsOf id R, ∀ b,
      ((∃ z, outOf x = .demand z b) ∨ outOf x = .matrix b) →
      (arrowView (rowsOf id U)).copy (.inl x.rid) = (arrowView (rowsOf id U)).copy b) := by
  have hndR := rowsOf_nodup hv.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.1
  have memU : ∀ {z : RowX d}, z ∈ rowsOf id R → z ∈ rowsOf id U := by
    intro z hz
    obtain ⟨I, hI, hzI⟩ := List.mem_flatMap.mp hz
    exact List.mem_flatMap.mpr ⟨I, Finset.mem_toList.mpr (hRU (Finset.mem_toList.mp hI)), hzI⟩
  have outR : ∀ {x : RowX d}, x ∈ rowsOf id R →
      (arrowView (rowsOf id R)).out (.inl x.rid) = outOf x := by
    intro x hx
    show ((lookupR (rowsOf id R) x.rid).map outOf).getD .none = outOf x
    rw [lookupR_of_mem hndR hx]
    rfl
  have wordR : ∀ {x : RowX d}, x ∈ rowsOf id R →
      (arrowView (rowsOf id R)).word (.inl x.rid) = x.wd := by
    intro x hx
    simp [arrowView, viewWord, lookupR_of_mem hndR hx]
  have wordU : ∀ {x : RowX d}, x ∈ rowsOf id U →
      (arrowView (rowsOf id U)).word (.inl x.rid) = x.wd := by
    intro x hx
    simp [arrowView, viewWord, lookupR_of_mem hndU hx]
  have copyR : ∀ {x : RowX d}, x ∈ rowsOf id R →
      (arrowView (rowsOf id R)).copy (.inl x.rid) = x.cp := by
    intro x hx
    simp [arrowView, lookupR_of_mem hndR hx]
  have copyU : ∀ {x : RowX d}, x ∈ rowsOf id U →
      (arrowView (rowsOf id U)).copy (.inl x.rid) = x.cp := by
    intro x hx
    simp [arrowView, lookupR_of_mem hndU hx]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx s r' hout
    have h := hc.1 (.inl x.rid) s r' ((outR hx).trans hout)
    change s ≠ (arrowView (rowsOf id R)).word (.inl x.rid) at h
    change s ≠ (arrowView (rowsOf id U)).word (.inl x.rid)
    rw [wordR hx] at h
    rw [wordU (memU hx)]
    exact h
  · intro x hx s r' hout
    cases r' with
    | inr w =>
      cases ho : x.out <;> cases hr : x.rcv <;> simp [outOf, ho, hr] at hout
    | inl b =>
      have hb : x.rcv = some b := N2.ArrView.rcv_of_edge (Or.inl ⟨.set s, hout⟩)
      obtain ⟨I, hI, hxI⟩ := List.mem_flatMap.mp hx
      obtain ⟨y, hy, hyr⟩ := receiver_mem_rowsOf hv hwf (Finset.mem_toList.mp hI) hxI hb
      have h := hc.2.1 (.inl x.rid) s (.inl b) ((outR hx).trans hout)
      subst b
      change (arrowView (rowsOf id R)).word (.inl y.rid) = s at h
      change (arrowView (rowsOf id U)).word (.inl y.rid) = s
      rw [wordR hy] at h
      rw [wordU (memU hy)]
      exact h
  · intro x hx w r' hout
    cases r' with
    | inr v =>
      cases ho : x.out <;> cases hr : x.rcv <;> simp [outOf, ho, hr] at hout
    | inl b =>
      have h := hc.2.2.1 (.inl x.rid) w (.inl b) ((outR hx).trans hout)
      have hcarR : (arrowView (rowsOf id R)).carrier w = .inl b := h.symm
      cases hf : firstOfWord (rowsOf id R) w with
      | none => simp [arrowView, hf] at hcarR
      | some y =>
        have hfU := firstOfWord_rowsOf_mono hRU hlocal hf
        change (Sum.inl b) = (arrowView (rowsOf id U)).carrier w
        simp only [arrowView, hfU, Sum.inl.injEq]
        simp only [arrowView, hf, Sum.inl.injEq] at hcarR
        exact hcarR.symm
  · intro x hx r' hout
    cases r' with
    | inr w =>
      cases ho : x.out <;> cases hr : x.rcv <;> simp [outOf, ho, hr] at hout
    | inl b =>
      have hb : x.rcv = some b := N2.ArrView.rcv_of_edge (Or.inr hout)
      obtain ⟨I, hI, hxI⟩ := List.mem_flatMap.mp hx
      obtain ⟨y, hy, hyr⟩ := receiver_mem_rowsOf hv hwf (Finset.mem_toList.mp hI) hxI hb
      have h := hc.2.2.2.1 (.inl x.rid) (.inl b) ((outR hx).trans hout)
      subst b
      change (arrowView (rowsOf id R)).word (.inl y.rid) ≠
        (arrowView (rowsOf id R)).word (.inl x.rid) at h
      change (arrowView (rowsOf id U)).word (.inl y.rid) ≠
        (arrowView (rowsOf id U)).word (.inl x.rid)
      rw [wordR hy, wordR hx] at h
      rw [wordU (memU hy), wordU (memU hx)]
      exact h
  · intro x hx b he
    cases b with
    | inr w =>
      rcases he with ⟨z, hout⟩ | hout <;>
        cases ho : x.out <;> cases hr : x.rcv <;> simp [outOf, ho, hr] at hout
    | inl b =>
      have hb : x.rcv = some b := N2.ArrView.rcv_of_edge he
      obtain ⟨I, hI, hxI⟩ := List.mem_flatMap.mp hx
      obtain ⟨y, hy, hyr⟩ := receiver_mem_rowsOf hv hwf (Finset.mem_toList.mp hI) hxI hb
      have heR : (arrowView (rowsOf id R)).edge (.inl x.rid) (.inl b) := by
        unfold Probe2A2.ArrowData.edge
        rw [outR hx]
        exact he
      have h := hc.2.2.2.2 (.inl x.rid) (.inl b) heR
      subst b
      rw [copyR hx, copyR hy] at h
      rw [copyU (memU hx), copyU (memU hy)]
      exact h

private theorem implicit_static {d : ℕ} {I : IRec2 d}
    (hshape : I.base.implicitShape = true) :
    I.base.tkind ≠ OKind.wall ∧ ∀ r ∈ I.base.rows,
      r.term = .static ∧ r.alt.isNone ∧ r.tgt.isNone ∧ (r.ch = .fore ∨ r.ch = .stop) := by
  unfold IRec.implicitShape at hshape
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hshape
  refine ⟨hshape.1.1.1, fun r hr => ?_⟩
  have h := List.all_eq_true.mp hshape.1.1.2 r hr
  unfold RowD.isStatic at h
  simpa only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc] using h

private theorem implicit_tgts {d : ℕ} {I : IRec2 d}
    (hshape : I.base.implicitShape = true) : I.base.tgts = ∅ := by
  have hs := (implicit_static hshape).2
  ext a
  simp only [IRec.tgts, List.mem_toFinset, List.mem_filterMap, notMem_empty, iff_false]
  rintro ⟨r, hr, ha⟩
  rw [Option.isNone_iff_eq_none.mp (hs r hr).2.2.1] at ha
  cases ha

private theorem incoming_of_optShape {d : ℕ} {C : Finset (IRec2 d)}
    (hC : OptShape C) (hn : ¬ IsImplicitOpt C) {I : IRec2 d} (hI : I ∈ C)
    (himpl : I.base.implicitShape = true) : ∃ J ∈ C, I.base.tmark ∈ J.base.tgts := by
  have noOut : ∀ J, ¬ arr2 I J := by
    intro J h
    unfold arr2 at h
    rw [implicit_tgts himpl] at h
    exact notMem_empty _ h
  rcases hC.2 with hs | hc
  · obtain ⟨J, rfl, -, hno⟩ := hs
    rw [mem_singleton] at hI
    subst I
    exact (hn ⟨J, rfl, himpl, hno⟩).elim
  · obtain ⟨-, hconn, J, hJ, hcycle⟩ := hc
    by_cases hIJ : I = J
    · subst I
      cases hcycle with
      | single h => exact ⟨J, h.1, h.2.2⟩
      | tail h hlast => exact ⟨_, hlast.1, hlast.2.2⟩
    · rcases Relation.ReflTransGen.cases_head (hconn I hI J hJ) with heq | ⟨A, hIA, -⟩
      · exact (hIJ heq).elim
      · rcases hIA.2.2 with hout | hin
        · exact (noOut A hout).elim
        · exact ⟨A, hIA.2.1, hin⟩

private theorem validR2_item {d : ℕ} (K : PhiConst2) (t : ℕ) (filt : IRec2 d → IRec2 d → Prop)
    {C : Finset (IRec2 d)} (hC : OptShape C) (hn : ¬ IsImplicitOpt C)
    (hint : ItemInternal K filt C) (hwf : ∀ I ∈ C, WF2 K t I) : ValidR2 K id filt C := by
  have hrows := hint.2.2.2.2.2.1
  refine ⟨hint.1, hint.2.1, ?_, ?_, ?_, hint.2.2.2.2.2.2.1,
    hrows.1, hrows.2.1, hrows.2.2.1, hint.2.2.2.1, hrows.2.2.2.1,
    hrows.2.2.2.2.1, hrows.2.2.2.2.2⟩
  · intro I hI r hr hch
    obtain ⟨x, hx, hq⟩ := N2.ArrView.exists_rx_of_row (hwf I hI).1 hr
    obtain ⟨-, -, -, -, -, -, -, -, hcpl, -⟩ := hwf I hI
    have hc := hcpl (r, x) hq
    cases ht : r.tgt with
    | none =>
      have hout : x.out = .none := hc.1.mpr ht
      rcases hch with hch | hch | hch
      · have hh := hc.2.2.1.mpr (Or.inl hch)
        rcases hh with ⟨s, hs⟩ | ⟨w, hs⟩ | hs <;> rw [hout] at hs <;> simp at hs
      · have hh := hc.2.2.1.mpr (Or.inr hch)
        rcases hh with ⟨s, hs⟩ | ⟨w, hs⟩ | hs <;> rw [hout] at hs <;> simp at hs
      · have hs := hc.2.1.mpr hch
        rw [hout] at hs
        simp at hs
    | some a => rfl
  · intro I hI a ha
    unfold IRec.tgts at ha
    rw [List.mem_toFinset, List.mem_filterMap] at ha
    obtain ⟨r, hr, hrt⟩ := ha
    obtain ⟨x, hx, hq⟩ := N2.ArrView.exists_rx_of_row (hwf I hI).1 hr
    rcases hint.2.2.2.2.2.2.2 I hI (r, x) hq a hrt with
      ⟨J, hJ, -, hmark⟩ | ⟨rfl, -, -⟩
    · exact ⟨J, hJ, hmark⟩
    · exact ⟨I, hI, rfl⟩
  · intro I hI himpl
    exact incoming_of_optShape hC hn hI himpl

private theorem validR2_union {d : ℕ} (K : PhiConst2) (filt : IRec2 d → IRec2 d → Prop)
    {O C : Finset (IRec2 d)} (hVO : ValidR2 K id filt O) (hVC : ValidR2 K id filt C)
    (hwfO : ∀ I ∈ O, I.rx.length = I.base.rows.length)
    (hwfC : ∀ I ∈ C, I.rx.length = I.base.rows.length)
    (hCO : Disjoint C O)
    (hpad : ∀ I ∈ O, ∀ J ∈ C, Disjoint (I.base.pad K.toV1) (J.base.pad K.toV1))
    (hforbOC : ∀ I ∈ O, ∀ J ∈ C, Disjoint J.base.marks I.base.forb)
    (hforbCO : ∀ I ∈ C, ∀ J ∈ O, Disjoint J.base.marks I.base.forb)
    (harrOC : ∀ I ∈ O, ∀ J ∈ C, ¬ arr2 I J)
    (harrCO : ∀ I ∈ C, ∀ J ∈ O, ¬ arr2 I J)
    (hmark : ∀ I ∈ O, ∀ J ∈ C, I.base.tmark ≠ J.base.tmark)
    (hrid : ∀ I ∈ O, ∀ J ∈ C, Disjoint I.rids.toFinset J.rids.toFinset)
    (hword : ∀ I ∈ O, ∀ J ∈ C, Disjoint I.words J.words) : ValidR2 K id filt (O ∪ C) := by
  have hwfU : ∀ I ∈ O ∪ C, I.rx.length = I.base.rows.length := by
    intro I hI
    rcases mem_union.mp hI with hI | hI
    · exact hwfO I hI
    · exact hwfC I hI
  have hndU : ((rowsOf id (O ∪ C)).map (·.rid)).Nodup := by
    apply rowsOf_nodup
    · intro I hI
      rcases mem_union.mp hI with hI | hI
      · exact hVO.2.2.2.2.2.2.1 I hI
      · exact hVC.2.2.2.2.2.2.1 I hI
    · intro I hI J hJ hne
      rcases mem_union.mp hI with hIO | hIC <;> rcases mem_union.mp hJ with hJO | hJC
      · exact hVO.2.2.2.2.2.2.2.1 I hIO J hJO hne
      · exact hrid I hIO J hJC
      · exact (hrid J hJO I hIC).symm
      · exact hVC.2.2.2.2.2.2.2.1 I hIC J hJC hne
  have hlocal : ∀ I ∈ O ∪ C, ∀ J ∈ O ∪ C, I ≠ J → Disjoint I.words J.words := by
    intro I hI J hJ hne
    rcases mem_union.mp hI with hIO | hIC <;> rcases mem_union.mp hJ with hJO | hJC
    · exact hVO.2.2.2.2.2.2.2.2.1 I hIO J hJO hne
    · exact hword I hIO J hJC
    · exact (hword J hJO I hIC).symm
    · exact hVC.2.2.2.2.2.2.2.2.1 I hIC J hJC hne
  have extO := convRows_extension subset_union_left hVO hwfO hndU hlocal
    hVO.2.2.2.2.2.2.2.2.2.2.2.2
  have extC := convRows_extension subset_union_right hVC hwfC hndU hlocal
    hVC.2.2.2.2.2.2.2.2.2.2.2.2
  have arr_of_target : ∀ {I J : IRec2 d} {q : RowD × RowX d},
      q ∈ I.base.rows.zip I.rx → q.1.tgt = some J.base.tmark → arr2 I J := by
    intro I J q hq ht
    unfold arr2 IRec.tgts
    exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨q.1, (List.of_mem_zip hq).1, ht⟩)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro I hI J hJ hne
    rcases mem_union.mp hI with hIO | hIC <;> rcases mem_union.mp hJ with hJO | hJC
    · exact hVO.1 I hIO J hJO hne
    · exact hpad I hIO J hJC
    · exact (hpad J hJO I hIC).symm
    · exact hVC.1 I hIC J hJC hne
  · intro I hI J hJ
    rcases mem_union.mp hI with hIO | hIC <;> rcases mem_union.mp hJ with hJO | hJC
    · exact hVO.2.1 I hIO J hJO
    · exact hforbOC I hIO J hJC
    · exact hforbCO I hIC J hJO
    · exact hVC.2.1 I hIC J hJC
  · intro I hI
    rcases mem_union.mp hI with hI | hI
    · exact hVO.2.2.1 I hI
    · exact hVC.2.2.1 I hI
  · intro I hI a ha
    rcases mem_union.mp hI with hI | hI
    · obtain ⟨J, hJ, ht⟩ := hVO.2.2.2.1 I hI a ha
      exact ⟨J, mem_union_left _ hJ, ht⟩
    · obtain ⟨J, hJ, ht⟩ := hVC.2.2.2.1 I hI a ha
      exact ⟨J, mem_union_right _ hJ, ht⟩
  · intro I hI himpl
    rcases mem_union.mp hI with hI | hI
    · obtain ⟨J, hJ, ht⟩ := hVO.2.2.2.2.1 I hI himpl
      exact ⟨J, mem_union_left _ hJ, ht⟩
    · obtain ⟨J, hJ, ht⟩ := hVC.2.2.2.2.1 I hI himpl
      exact ⟨J, mem_union_right _ hJ, ht⟩
  · intro I hI J hJ hij
    rcases mem_union.mp hI with hIO | hIC <;> rcases mem_union.mp hJ with hJO | hJC
    · exact hVO.2.2.2.2.2.1 I hIO J hJO hij
    · rcases hij with rfl | ha
      · exact (Finset.disjoint_left.mp hCO hJC hIO).elim
      · exact (harrOC I hIO J hJC ha).elim
    · rcases hij with rfl | ha
      · exact (Finset.disjoint_left.mp hCO hIC hJO).elim
      · exact (harrCO I hIC J hJO ha).elim
    · exact hVC.2.2.2.2.2.1 I hIC J hJC hij
  · intro I hI
    rcases mem_union.mp hI with hI | hI
    · exact hVO.2.2.2.2.2.2.1 I hI
    · exact hVC.2.2.2.2.2.2.1 I hI
  · intro I hI J hJ hne
    rcases mem_union.mp hI with hIO | hIC <;> rcases mem_union.mp hJ with hJO | hJC
    · exact hVO.2.2.2.2.2.2.2.1 I hIO J hJO hne
    · exact hrid I hIO J hJC
    · exact (hrid J hJO I hIC).symm
    · exact hVC.2.2.2.2.2.2.2.1 I hIC J hJC hne
  · exact hlocal
  · intro I hI J hJ ht
    rcases mem_union.mp hI with hIO | hIC <;> rcases mem_union.mp hJ with hJO | hJC
    · exact hVO.2.2.2.2.2.2.2.2.2.1 I hIO J hJO ht
    · exact (hmark I hIO J hJC ht).elim
    · exact (hmark J hJO I hIC ht.symm).elim
    · exact hVC.2.2.2.2.2.2.2.2.2.1 I hIC J hJC ht
  · intro I hI q hq r' hr
    rcases mem_union.mp hI with hI | hI
    · obtain ⟨J, hJ, hrJ, ht⟩ := hVO.2.2.2.2.2.2.2.2.2.2.1 I hI q hq r' hr
      exact ⟨J, mem_union_left _ hJ, hrJ, ht⟩
    · obtain ⟨J, hJ, hrJ, ht⟩ := hVC.2.2.2.2.2.2.2.2.2.2.1 I hI q hq r' hr
      exact ⟨J, mem_union_right _ hJ, hrJ, ht⟩
  · intro I hI q hq J hJ ht
    rcases mem_union.mp hI with hIO | hIC <;> rcases mem_union.mp hJ with hJO | hJC
    · exact hVO.2.2.2.2.2.2.2.2.2.2.2.1 I hIO q hq J hJO ht
    · exact (harrOC I hIO J hJC (arr_of_target hq ht)).elim
    · exact (harrCO I hIC J hJO (arr_of_target hq ht)).elim
    · exact hVC.2.2.2.2.2.2.2.2.2.2.2.1 I hIC q hq J hJC ht
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro (r | r) s r' h
      · obtain ⟨x, hx, hxr, hout⟩ := exists_of_view_out (o := .demand (.set s) r') h (by simp)
        subst r
        rcases mem_rowsOf_union.mp hx with hx | hx
        · exact extO.1 x hx s r' hout
        · exact extC.1 x hx s r' hout
      · simp [arrowView] at h
    · rintro (r | r) s r' h
      · obtain ⟨x, hx, hxr, hout⟩ := exists_of_view_out (o := .demand (.set s) r') h (by simp)
        subst r
        rcases mem_rowsOf_union.mp hx with hx | hx
        · exact extO.2.1 x hx s r' hout
        · exact extC.2.1 x hx s r' hout
      · simp [arrowView] at h
    · rintro (r | r) w r' h
      · obtain ⟨x, hx, hxr, hout⟩ :=
          exists_of_view_out (o := .demand (.stretch w) r') h (by simp)
        subst r
        rcases mem_rowsOf_union.mp hx with hx | hx
        · exact extO.2.2.1 x hx w r' hout
        · exact extC.2.2.1 x hx w r' hout
      · simp [arrowView] at h
    · rintro (r | r) r' h
      · obtain ⟨x, hx, hxr, hout⟩ := exists_of_view_out (o := .matrix r') h (by simp)
        subst r
        rcases mem_rowsOf_union.mp hx with hx | hx
        · exact extO.2.2.2.1 x hx r' hout
        · exact extC.2.2.2.1 x hx r' hout
      · simp [arrowView] at h
    · rintro (a | a) b h
      · unfold Probe2A2.ArrowData.edge at h
        rcases h with ⟨z, h⟩ | h
        · obtain ⟨x, hx, hxr, hout⟩ := exists_of_view_out (o := .demand z b) h (by simp)
          subst a
          rcases mem_rowsOf_union.mp hx with hx | hx
          · exact extO.2.2.2.2 x hx b (Or.inl ⟨z, hout⟩)
          · exact extC.2.2.2.2 x hx b (Or.inl ⟨z, hout⟩)
        · obtain ⟨x, hx, hxr, hout⟩ := exists_of_view_out (o := .matrix b) h (by simp)
          subst a
          rcases mem_rowsOf_union.mp hx with hx | hx
          · exact extO.2.2.2.2 x hx b (Or.inr hout)
          · exact extC.2.2.2.2 x hx b (Or.inr hout)
      · simp [arrowView, Probe2A2.ArrowData.edge] at h

/-- Proof of node `predX_d6_v4`: every invalid formal optional item of `optFormI` meets `Xobs`, for a
v4 `O_*` (`proof/combination.md:94`). -/
theorem predX_d6_v4_proof {d : ℕ} (K : PhiConst2) (hg : 1 ≤ K.g) (Gn : UnivGen d) (t : ℕ)
    (filt : IRec2 d → IRec2 d → Prop) (Pi : Finset ℕ) (Ostar : Finset (IRec2 d))
    (hLoc : SpatialLoc4 K Gn t) (hOU : Ostar ⊆ univ4 K Gn t)
    (hOV : ValidR4 K id filt Pi Ostar) :
    PredXOpt4 K Gn t filt Pi Ostar := by
  classical
  intro C hCform hinvalid
  by_contra hempty
  have hD : Disjoint (suppItem K C) (Xobs K Pi Ostar) :=
    Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hempty)
  apply hinvalid
  have hC3 : C ∈ optForm3 K Gn t := (mem_filter.mp hCform).1
  have hint : ItemInternal K filt C := (mem_filter.mp hCform).2
  have hCU : C ⊆ univ2 K Gn t := mem_powerset.mp (mem_filter.mp hC3).1
  have hshape : OptShape C := (mem_filter.mp hC3).2.1
  have hCU4 : C ⊆ univ4 K Gn t := hCU.trans (univ2_subset_univ4 hg Gn t)
  have hwfC : ∀ I ∈ C, WF2 K t I := fun I hI => (mem_univ2 (hCU hI)).2
  have hwfO : ∀ I ∈ Ostar, WF4 K t I := fun I hI => (mem_univ4 (hOU hI)).2
  have suppC : ∀ I ∈ C, I.base.supp K.toV1 ⊆ suppItem K C := by
    intro I hI
    exact subset_biUnion_of_mem (fun J : IRec2 d => J.base.supp K.toV1) hI
  have suppO : ∀ I ∈ Ostar, I.base.supp K.toV1 ⊆ Xobs K Pi Ostar := by
    intro I hI x hx
    simp only [Xobs, mem_union]
    have hx' : x ∈ enl K I := by
      simp only [enl, mem_union]
      exact Or.inl hx
    exact Or.inr (mem_biUnion.mpr ⟨I, hI, hx'⟩)
  have obsX : obsOf K.g Pi ⊆ Xobs K Pi Ostar := subset_union_left
  have padC : ∀ I ∈ C, I.base.pad K.toV1 ⊆ suppItem K C := fun I hI =>
    (pad_sub_supp I.base).trans (suppC I hI)
  have padO : ∀ I ∈ Ostar, I.base.pad K.toV1 ⊆ Xobs K Pi Ostar := fun I hI =>
    (pad_sub_supp I.base).trans (suppO I hI)
  have marksC : ∀ I ∈ C, I.base.marks ⊆ suppItem K C := fun I hI =>
    (hLoc.1 I (hCU4 hI)).trans (padC I hI)
  have marksO : ∀ I ∈ Ostar, I.base.marks ⊆ Xobs K Pi Ostar := by
    intro I hI x hx
    have hp := (hLoc.1 I (hOU hI)) hx
    exact suppO I hI (pad_sub_supp I.base hp)
  have forbC : ∀ I ∈ C, I.base.forb ⊆ suppItem K C := fun I hI =>
    ((forb_sub_wins I.base).trans (wins_sub_supp I.base)).trans (suppC I hI)
  have forbO : ∀ I ∈ Ostar, I.base.forb ⊆ Xobs K Pi Ostar := fun I hI =>
    ((forb_sub_wins I.base).trans (wins_sub_supp I.base)).trans (suppO I hI)
  have tgtsC : ∀ I ∈ C, I.base.tgts ⊆ suppItem K C := fun I hI =>
    (tgts_sub_supp I.base).trans (suppC I hI)
  have tgtsO : ∀ I ∈ Ostar, I.base.tgts ⊆ Xobs K Pi Ostar := fun I hI =>
    (tgts_sub_supp I.base).trans (suppO I hI)
  have hpad : ∀ I ∈ Ostar, ∀ J ∈ C,
      Disjoint (I.base.pad K.toV1) (J.base.pad K.toV1) := fun I hI J hJ =>
    hD.symm.mono (padO I hI) (padC J hJ)
  have hforbOC : ∀ I ∈ Ostar, ∀ J ∈ C, Disjoint J.base.marks I.base.forb := by
    intro I hI J hJ
    exact (hD.symm.mono (forbO I hI) (marksC J hJ)).symm
  have hforbCO : ∀ I ∈ C, ∀ J ∈ Ostar, Disjoint J.base.marks I.base.forb := by
    intro I hI J hJ
    exact (hD.mono (forbC I hI) (marksO J hJ)).symm
  have harrOC : ∀ I ∈ Ostar, ∀ J ∈ C, ¬ arr2 I J := by
    intro I hI J hJ ha
    exact Finset.disjoint_left.mp hD (marksC J hJ (mem_insert_self _ _)) (tgtsO I hI ha)
  have harrCO : ∀ I ∈ C, ∀ J ∈ Ostar, ¬ arr2 I J := by
    intro I hI J hJ ha
    exact Finset.disjoint_left.mp hD (tgtsC I hI ha) (marksO J hJ (mem_insert_self _ _))
  have hmark : ∀ I ∈ Ostar, ∀ J ∈ C, I.base.tmark ≠ J.base.tmark := by
    intro I hI J hJ heq
    have hmI := marksO I hI (mem_insert_self _ _)
    have hmJ := marksC J hJ (mem_insert_self _ _)
    exact Finset.disjoint_left.mp hD hmJ (by simpa [heq] using hmI)
  have hCO : Disjoint C Ostar := by
    rw [Finset.disjoint_left]
    intro I hIC hIO
    exact Finset.disjoint_left.mp hD (marksC I hIC (mem_insert_self _ _))
      (marksO I hIO (mem_insert_self _ _))
  have hrid : ∀ I ∈ Ostar, ∀ J ∈ C, Disjoint I.rids.toFinset J.rids.toFinset :=
    fun I hI J hJ => (hLoc.2.1 I (hOU hI) J (hCU4 hJ) (hpad I hI J hJ)).1
  have hword : ∀ I ∈ Ostar, ∀ J ∈ C, Disjoint I.words J.words :=
    fun I hI J hJ => (hLoc.2.1 I (hOU hI) J (hCU4 hJ) (hpad I hI J hJ)).2
  by_cases himp : IsImplicitOpt C
  · rw [ItemValidOpt4, if_pos himp]
    obtain ⟨I, rfl, hshapeI, hnoI⟩ := himp
    refine ⟨hCO, ?_⟩
    intro J hJ
    rw [mem_singleton] at hJ
    subst J
    have hI : I ∈ ({I} : Finset (IRec2 d)) := mem_singleton_self _
    refine ⟨?_, ?_⟩
    · intro hp
      exact hp (hD.mono (padC I hI) obsX)
    · intro R hR hf
      unfold ForbidsR at hf
      rcases hf with hp | hm | ht
      · exact hp (hD.symm.mono (padO R hR) (padC I hI)).symm
      · exact hm (hD.mono (marksC I hI) (forbO R hR))
      · exact harrOC R hR I hI ht
  · have hVC : ValidR2 K id filt C := validR2_item K t filt hshape himp hint hwfC
    have hV2U : ValidR2 K id filt (Ostar ∪ C) :=
      validR2_union K filt hOV.1 hVC (fun I hI => (hwfO I hI).1) (fun I hI => (hwfC I hI).1)
        hCO hpad hforbOC hforbCO
        harrOC harrCO hmark hrid hword
    have hSN : SelfNarrow id (Ostar ∪ C) := by
      intro I hI q hq ht
      rcases mem_union.mp hI with hIO | hIC
      · exact hOV.2.1 I hIO q hq ht
      · rcases hint.2.2.2.2.2.2.2 I hIC q hq I.base.tmark ht with
          ⟨J, hJ, hne, hmark⟩ | ⟨-, hout, hstr⟩
        · exact (hne (hint.2.2.2.1 J hJ I hIC hmark)).elim
        · exact ⟨hout, hstr⟩
    have hOT : ObsTests4 K Pi id (Ostar ∪ C) := by
      intro I hI
      rcases mem_union.mp hI with hIO | hIC
      · exact hOV.2.2 I hIO
      · have hkind : I.base.tkind ≠ OKind.wall := by
          rw [hshape.1 I hIC]
          simp
        refine ⟨fun _ => ⟨?_, ?_⟩, fun hw => (hkind hw).elim⟩
        · exact hD.mono (padC I hIC) obsX
        · rw [Finset.disjoint_left]
          intro x hxforb hxwall
          have hxPi : x ∈ Pi := by simpa [wallMk] using hxwall
          exact Finset.disjoint_left.mp hD (forbC I hIC hxforb)
            (obsX (mem_obsOf_self hg hxPi))
    rw [ItemValidOpt4, if_neg himp]
    exact ⟨hCO, ⟨hV2U, hSN, hOT⟩, fun R hR I hI ht => harrOC R hR I hI ht⟩

end CritFPTAS.SCB25
