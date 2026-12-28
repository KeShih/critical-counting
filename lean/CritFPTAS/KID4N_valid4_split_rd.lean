import CritFPTAS.KID4Defs

/-!
# Node proof `valid4_split_rd` (`KID4N_valid4_split_rd`)

Proves `KID4Nodes.valid4_split_rd` verbatim (`SCPhi4Valid.lean:205–215`, `placement.md:49`).  Port of the
root `KIDN_valid3_split_rd` to v4 (`mkIn4Pi`, `pieceSet4`, `nameSet4`, `WF4`, `ValidR4Full`, `PValidR4`,
`ObsTests4`): only `WF4` clauses 1 (alignment) and 9 (`RowCouple`) are used, unchanged from `WF4`; the
obstacle tests are used record by record, and the split moves only implicit records (never walls).
-/

noncomputable section

set_option linter.unusedVariables false

namespace CritFPTAS.SC.KID

open Finset MeasureTheory
open CritFPTAS.SC.Phi

private lemma implicit_static_kid4 {d : ℕ} {J : IRec2 d}
    (hshape : J.base.implicitShape = true) :
    J.base.tkind ≠ OKind.wall ∧ ∀ r ∈ J.base.rows,
      r.term = .static ∧ r.alt.isNone ∧ r.tgt.isNone ∧ (r.ch = .fore ∨ r.ch = .stop) := by
  unfold IRec.implicitShape at hshape
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hshape
  refine ⟨hshape.1.1.1, fun r hr => ?_⟩
  have h := List.all_eq_true.mp hshape.1.1.2 r hr
  unfold RowD.isStatic at h
  simpa only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc] using h

private lemma implicit_tgts_kid4 {d : ℕ} {J : IRec2 d}
    (hshape : J.base.implicitShape = true) : J.base.tgts = ∅ := by
  have hs := (implicit_static_kid4 hshape).2
  ext a
  simp only [IRec.tgts, List.mem_toFinset, List.mem_filterMap, Finset.notMem_empty, iff_false]
  rintro ⟨r, hr, ha⟩
  rw [Option.isNone_iff_eq_none.mp (hs r hr).2.2.1] at ha
  cases ha

private lemma implicit_forb_kid4 {d : ℕ} {J : IRec2 d}
    (hshape : J.base.implicitShape = true) : J.base.forb = ∅ := by
  have hs := (implicit_static_kid4 hshape).2
  have h : ∀ r ∈ J.base.rows, r.alt = none := fun r hr =>
    Option.isNone_iff_eq_none.mp (hs r hr).2.1
  unfold IRec.forb
  generalize J.base.rows = rs at h ⊢
  induction rs with
  | nil => rfl
  | cons r rs ih =>
      simp only [List.map_cons, List.foldr_cons]
      rw [ih (fun q hq => h q (by simp [hq]))]
      simp [RowD.forbWin, h r (by simp)]

private lemma implicit_zip_out_kid4 {d t : ℕ} {K : PhiConst2} {J : IRec2 d}
    (hWF : WF4 K t J) (hshape : J.base.implicitShape = true) :
    ∀ q ∈ J.base.rows.zip J.rx, q.2.out = OutK.none := by
  intro q hq
  obtain ⟨hlen, -, -, -, -, -, -, -, hcouple, -⟩ := hWF
  have hr : q.1 ∈ J.base.rows := (List.of_mem_zip hq).1
  exact (hcouple q hq).1.mpr (Option.isNone_iff_eq_none.mp
    ((implicit_static_kid4 hshape).2 q.1 hr).2.2.1)

private lemma implicit_out_kid4 {d t : ℕ} {K : PhiConst2} {J : IRec2 d}
    (hWF : WF4 K t J) (hshape : J.base.implicitShape = true) :
    ∀ x ∈ J.rx, x.out = OutK.none := by
  intro x hx
  have hlen := hWF.1
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hi' : i < J.base.rows.length := hlen ▸ hi
  have hm := List.getElem_mem (l := J.base.rows.zip J.rx) (n := i) (by simp [hi, hi'])
  have hq : (J.base.rows[i], J.rx[i]) ∈ J.base.rows.zip J.rx := by
    simpa [List.getElem_zip] using hm
  exact implicit_zip_out_kid4 hWF hshape _ hq

private lemma implicit_word_mem_kid4 {d t : ℕ} {K : PhiConst2} {U : Finset (IRec2 d)}
    {filt : IRec2 d → IRec2 d → Prop} (hsp : SplitUnivOK K filt U)
    {J : IRec2 d} (hJ : J ∈ U) (hWF : WF4 K t J) :
    ∀ x ∈ J.rx, x.wd ∈ J.base.pad K.toV1 := by
  intro x hx
  obtain ⟨hlen, -, -, -, -, -, -, -, hcouple, -⟩ := hWF
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hi' : i < J.base.rows.length := hlen ▸ hi
  have hm := List.getElem_mem (l := J.base.rows.zip J.rx) (n := i) (by simp [hi, hi'])
  have hq : (J.base.rows[i], J.rx[i]) ∈ J.base.rows.zip J.rx := by
    simpa [List.getElem_zip] using hm
  rw [(hcouple _ hq).2.2.2.2.2.2]
  exact (hsp.1 J hJ).2 _ (List.getElem_mem hi')

private lemma lookupR_perm_kid4 {d : ℕ} {rs₁ rs₂ : List (RowX d)} (hp : rs₁.Perm rs₂)
    (hnd : (rs₁.map (·.rid)).Nodup) (r : ℕ) : lookupR rs₁ r = lookupR rs₂ r := by
  have hnd₂ : (rs₂.map (·.rid)).Nodup := (hp.map _).nodup_iff.mp hnd
  cases hl : lookupR rs₁ r with
  | some x =>
    have hx₁ : x ∈ rs₁ := List.mem_of_find?_eq_some hl
    have hxr : x.rid = r := by simpa using List.find?_some hl
    subst hxr
    exact (lookupR_of_mem hnd₂ (hp.subset hx₁)).symm
  | none =>
    symm
    unfold lookupR
    rw [List.find?_eq_none]
    intro x hx₂
    exact List.find?_eq_none.mp hl x (hp.symm.subset hx₂)

private lemma find_flatMap_unique_kid4 {ι α : Type*} (f : ι → List α) (p : α → Bool)
    {l : List ι} {i : ι} (hi : i ∈ l) (hnd : l.Nodup)
    (hother : ∀ j ∈ l, j ≠ i → (f j).find? p = none) :
    (l.flatMap f).find? p = (f i).find? p := by
  induction l with
  | nil => simp at hi
  | cons a t ih =>
    simp only [List.flatMap_cons, List.find?_append]
    obtain ⟨ha_not, hnd_t⟩ := List.nodup_cons.mp hnd
    by_cases hai : a = i
    · subst hai
      have hnone : (t.flatMap f).find? p = none := by
        rw [List.find?_eq_none]
        intro x hx
        obtain ⟨j, hj, hxj⟩ := List.mem_flatMap.mp hx
        have hja : j ≠ a := fun h => ha_not (h ▸ hj)
        exact List.find?_eq_none.mp (hother j (List.mem_cons_of_mem _ hj) hja) x hxj
      rw [hnone]
      cases (f a).find? p <;> rfl
    · have hit : i ∈ t := (List.mem_cons.mp hi).resolve_left (Ne.symm hai)
      rw [hother a List.mem_cons_self hai]
      exact ih hit hnd_t (fun j hj hji => hother j (List.mem_cons_of_mem _ hj) hji)

private lemma firstOfWord_perm_blocks_kid4 {ι : Type*} {d : ℕ} (f : ι → List (RowX d))
    {l₁ l₂ : List ι} (hp : l₁.Perm l₂) (hnd : l₁.Nodup)
    (hwd : ∀ i ∈ l₁, ∀ j ∈ l₁, i ≠ j → ∀ x ∈ f i, ∀ y ∈ f j, x.wd ≠ y.wd) (w : ℕ) :
    firstOfWord (l₁.flatMap f) w = firstOfWord (l₂.flatMap f) w := by
  have hnd₂ : l₂.Nodup := hp.nodup_iff.mp hnd
  by_cases hex : ∃ i ∈ l₁, ∃ x ∈ f i, x.wd = w
  · obtain ⟨i, hi₁, x, hx, hxw⟩ := hex
    have hi₂ : i ∈ l₂ := hp.subset hi₁
    have hother₁ : ∀ j ∈ l₁, j ≠ i → (f j).find? (fun y => decide (y.wd = w)) = none := by
      intro j hj hji
      rw [List.find?_eq_none]
      intro y hy
      simp only [decide_eq_true_eq]
      exact fun hyw => hwd j hj i hi₁ hji y hy x hx (hyw.trans hxw.symm)
    have hother₂ : ∀ j ∈ l₂, j ≠ i → (f j).find? (fun y => decide (y.wd = w)) = none :=
      fun j hj => hother₁ j (hp.symm.subset hj)
    unfold firstOfWord
    rw [find_flatMap_unique_kid4 f _ hi₁ hnd hother₁,
      find_flatMap_unique_kid4 f _ hi₂ hnd₂ hother₂]
  · simp only [not_exists, not_and] at hex
    have hnone : ∀ l : List ι, (∀ i ∈ l, i ∈ l₁) → firstOfWord (l.flatMap f) w = none := by
      intro l hl
      unfold firstOfWord
      rw [List.find?_eq_none]
      intro y hy
      obtain ⟨i, hi, hyi⟩ := List.mem_flatMap.mp hy
      simpa using hex i (hl i hi) y hyi
    rw [hnone l₁ (fun _ h => h), hnone l₂ (fun _ h => hp.symm.subset h)]

private lemma arrowView_eq_of_lookup_first_kid4 {d : ℕ} {rs₁ rs₂ : List (RowX d)}
    (hl : ∀ r, lookupR rs₁ r = lookupR rs₂ r) (hf : ∀ w, firstOfWord rs₁ w = firstOfWord rs₂ w) :
    arrowView rs₁ = arrowView rs₂ := by
  have hvw : viewWord rs₁ = viewWord rs₂ := by
    funext x; cases x with
    | inl r => simp [viewWord, hl r]
    | inr w => rfl
  unfold arrowView
  rw [hvw]
  congr 1
  · funext w; simp [hf w]
  · funext x; cases x with
    | inl r => simp [hl r]
    | inr _ => rfl
  · funext x; cases x with
    | inl r => simp [hl r]
    | inr _ => rfl

private lemma arrowView_perm_blocks_kid4 {ι : Type*} {d : ℕ} (f : ι → List (RowX d))
    {l₁ l₂ : List ι} (hp : l₁.Perm l₂) (hnd : l₁.Nodup)
    (hrid : ((l₁.flatMap f).map (·.rid)).Nodup)
    (hwd : ∀ i ∈ l₁, ∀ j ∈ l₁, i ≠ j → ∀ x ∈ f i, ∀ y ∈ f j, x.wd ≠ y.wd) :
    arrowView (l₁.flatMap f) = arrowView (l₂.flatMap f) :=
  arrowView_eq_of_lookup_first_kid4 (lookupR_perm_kid4 (hp.flatMap fun _ _ => List.Perm.refl _) hrid)
    (firstOfWord_perm_blocks_kid4 f hp hnd hwd)

private lemma append_view_out_left_kid4 {d : ℕ} {rs ss : List (RowX d)}
    (hnd : ((rs ++ ss).map (·.rid)).Nodup) {x : RowX d} (hx : x ∈ rs) :
    (arrowView (rs ++ ss)).out (Sum.inl x.rid) = outOf x := by
  show ((lookupR (rs ++ ss) x.rid).map outOf).getD .none = outOf x
  rw [lookupR_of_mem hnd (List.mem_append_left _ hx)]
  rfl

private lemma append_view_word_left_kid4 {d : ℕ} {rs ss : List (RowX d)}
    (hnd : ((rs ++ ss).map (·.rid)).Nodup) {x : RowX d} (hx : x ∈ rs) :
    (arrowView (rs ++ ss)).word (Sum.inl x.rid) = x.wd := by
  change ((lookupR (rs ++ ss) x.rid).map (·.wd)).getD 0 = x.wd
  rw [lookupR_of_mem hnd (List.mem_append_left _ hx)]
  rfl

private lemma view_word_left_kid4 {d : ℕ} {rs ss : List (RowX d)}
    (hnd : ((rs ++ ss).map (·.rid)).Nodup) {x : RowX d} (hx : x ∈ rs) :
    (arrowView rs).word (Sum.inl x.rid) = x.wd := by
  have hnd' : (rs.map (·.rid)).Nodup := by
    rw [List.map_append, List.nodup_append] at hnd
    exact hnd.1
  change ((lookupR rs x.rid).map (·.wd)).getD 0 = x.wd
  rw [lookupR_of_mem hnd' hx]
  rfl

private lemma append_view_copy_left_kid4 {d : ℕ} {rs ss : List (RowX d)}
    (hnd : ((rs ++ ss).map (·.rid)).Nodup) {x : RowX d} (hx : x ∈ rs) :
    (arrowView (rs ++ ss)).copy (Sum.inl x.rid) = x.cp := by
  change ((lookupR (rs ++ ss) x.rid).map (·.cp)).getD false = x.cp
  rw [lookupR_of_mem hnd (List.mem_append_left _ hx)]
  rfl

private lemma view_copy_left_kid4 {d : ℕ} {rs ss : List (RowX d)}
    (hnd : ((rs ++ ss).map (·.rid)).Nodup) {x : RowX d} (hx : x ∈ rs) :
    (arrowView rs).copy (Sum.inl x.rid) = x.cp := by
  have hnd' : (rs.map (·.rid)).Nodup := by
    rw [List.map_append, List.nodup_append] at hnd
    exact hnd.1
  change ((lookupR rs x.rid).map (·.cp)).getD false = x.cp
  rw [lookupR_of_mem hnd' hx]
  rfl

private lemma append_carrier_left_kid4 {d : ℕ} {rs ss : List (RowX d)}
    (hword : ∀ x ∈ rs, ∀ y ∈ ss, x.wd ≠ y.wd) {x : RowX d} (hx : x ∈ rs) :
    (arrowView (rs ++ ss)).carrier x.wd = (arrowView rs).carrier x.wd := by
  simp only [arrowView]
  congr 1
  unfold firstOfWord
  rw [List.find?_append]
  have hn : ss.find? (fun y => decide (y.wd = x.wd)) = none := by
    rw [List.find?_eq_none]
    intro y hy
    simp only [decide_eq_true_eq]
    exact fun hyx => hword x hx y hy hyx.symm
  rw [hn]
  cases List.find? (fun y => decide (y.wd = x.wd)) rs <;> rfl

private lemma convRows_append_inert_kid4 {d : ℕ} {rs ss : List (RowX d)}
    (hnd : ((rs ++ ss).map (·.rid)).Nodup)
    (hss : ∀ x ∈ ss, x.out = OutK.none)
    (hword : ∀ x ∈ rs, ∀ y ∈ ss, x.wd ≠ y.wd)
    (hrcv : ∀ x ∈ rs, ∀ b, x.rcv = some b → ∃ y ∈ rs, y.rid = b) :
    ConvRows (rs ++ ss) ↔ ConvRows rs := by
  have hnd' : (rs.map (·.rid)).Nodup := by
    rw [List.map_append, List.nodup_append] at hnd
    exact hnd.1
  have out_left : ∀ x ∈ rs, (arrowView rs).out (Sum.inl x.rid) = outOf x := by
    intro x hx
    show ((lookupR rs x.rid).map outOf).getD .none = outOf x
    rw [lookupR_of_mem hnd' hx]
    rfl
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro r s r' hr
      cases r with
      | inr w => simp [arrowView] at hr
      | inl n =>
          cases hl : lookupR rs n with
          | none =>
              change ((lookupR rs n).map outOf).getD .none = _ at hr
              simp [hl] at hr
          | some x =>
              have hx : x ∈ rs := List.mem_of_find?_eq_some hl
              have hxn : x.rid = n := by simpa using List.find?_some hl
              subst n
              rw [out_left x hx] at hr
              have hh := h.1 _ s r' (by rwa [append_view_out_left_kid4 hnd hx])
              change s ≠ (arrowView rs).word (Sum.inl x.rid)
              change s ≠ (arrowView (rs ++ ss)).word (Sum.inl x.rid) at hh
              rw [append_view_word_left_kid4 hnd hx] at hh
              rwa [view_word_left_kid4 hnd hx]
    · intro r s r' hr
      cases r with
      | inr w => simp [arrowView] at hr
      | inl n =>
          cases hl : lookupR rs n with
          | none =>
              change ((lookupR rs n).map outOf).getD .none = _ at hr
              simp [hl] at hr
          | some x =>
              have hx : x ∈ rs := List.mem_of_find?_eq_some hl
              have hxn : x.rid = n := by simpa using List.find?_some hl
              subst n
              rw [out_left x hx] at hr
              have hr' : (arrowView (rs ++ ss)).out (Sum.inl x.rid) =
                  Probe2A2.Out.demand (.set s) r' := by
                rwa [append_view_out_left_kid4 hnd hx]
              cases r' with
              | inr w =>
                  cases ho : x.out <;> cases hrv : x.rcv <;> simp [outOf, ho, hrv] at hr
              | inl b =>
                  have hb := N2.ArrView.rcv_of_edge (x := x) (b := b)
                    (Or.inl ⟨.set s, hr⟩)
                  obtain ⟨y, hy, hyb⟩ := hrcv x hx b hb
                  subst b
                  have hh := h.2.1 _ s (Sum.inl y.rid) hr'
                  rw [append_view_word_left_kid4 hnd hy] at hh
                  rw [view_word_left_kid4 hnd hy]
                  exact hh
    · intro r w r' hr
      cases r with
      | inr z => simp [arrowView] at hr
      | inl n =>
          cases hl : lookupR rs n with
          | none =>
              change ((lookupR rs n).map outOf).getD .none = _ at hr
              simp [hl] at hr
          | some x =>
              have hx : x ∈ rs := List.mem_of_find?_eq_some hl
              have hxn : x.rid = n := by simpa using List.find?_some hl
              subst n
              rw [out_left x hx] at hr
              have hr' : (arrowView (rs ++ ss)).out (Sum.inl x.rid) =
                  Probe2A2.Out.demand (.stretch w) r' := by
                rwa [append_view_out_left_kid4 hnd hx]
              cases r' with
              | inr z => cases ho : x.out <;> cases hrv : x.rcv <;> simp [outOf, ho, hrv] at hr
              | inl b =>
                  have hb := N2.ArrView.rcv_of_edge (x := x) (b := b)
                    (Or.inl ⟨.stretch w, hr⟩)
                  obtain ⟨y, hy, hyb⟩ := hrcv x hx b hb
                  subst b
                  have hh := h.2.2.1 _ w (Sum.inl y.rid) hr'
                  have hyw : y.wd = w := by
                    have hc := arrowView_carrierWord hnd w
                    rw [← hh, append_view_word_left_kid4 hnd hy] at hc
                    exact hc
                  subst w
                  rwa [append_carrier_left_kid4 hword hy] at hh
    · intro r r' hr
      cases r with
      | inr w => simp [arrowView] at hr
      | inl n =>
          cases hl : lookupR rs n with
          | none =>
              change ((lookupR rs n).map outOf).getD .none = _ at hr
              simp [hl] at hr
          | some x =>
              have hx : x ∈ rs := List.mem_of_find?_eq_some hl
              have hxn : x.rid = n := by simpa using List.find?_some hl
              subst n
              rw [out_left x hx] at hr
              have hr' : (arrowView (rs ++ ss)).out (Sum.inl x.rid) =
                  Probe2A2.Out.matrix r' := by
                rwa [append_view_out_left_kid4 hnd hx]
              cases r' with
              | inr z => cases ho : x.out <;> cases hrv : x.rcv <;> simp [outOf, ho, hrv] at hr
              | inl b =>
                  have hb := N2.ArrView.rcv_of_edge (x := x) (b := b) (Or.inr hr)
                  obtain ⟨y, hy, hyb⟩ := hrcv x hx b hb
                  subst b
                  have hh := h.2.2.2.1 _ (Sum.inl y.rid) hr'
                  rw [append_view_word_left_kid4 hnd hy, append_view_word_left_kid4 hnd hx] at hh
                  rw [view_word_left_kid4 hnd hy, view_word_left_kid4 hnd hx]
                  exact hh
    · intro a b hab
      cases a with
      | inr w => simp [Probe2A2.ArrowData.edge, arrowView] at hab
      | inl n =>
          cases hl : lookupR rs n with
          | none =>
              rcases hab with ⟨tg, he⟩ | he <;>
                change ((lookupR rs n).map outOf).getD .none = _ at he <;>
                simp [hl] at he
          | some x =>
              have hx : x ∈ rs := List.mem_of_find?_eq_some hl
              have hxn : x.rid = n := by simpa using List.find?_some hl
              subst n
              have hab' : (arrowView (rs ++ ss)).edge (Sum.inl x.rid) b := by
                rcases hab with ⟨tg, he⟩ | he
                · apply Or.inl
                  refine ⟨tg, ?_⟩
                  rw [out_left x hx] at he
                  rwa [append_view_out_left_kid4 hnd hx]
                · apply Or.inr
                  rw [out_left x hx] at he
                  rwa [append_view_out_left_kid4 hnd hx]
              have hh := h.2.2.2.2 _ b hab'
              cases b with
              | inr w =>
                  rcases hab with ⟨tg, he⟩ | he <;>
                    rw [out_left x hx] at he <;>
                    cases ho : x.out <;> cases hr : x.rcv <;> simp [outOf, ho, hr] at he
              | inl b =>
                  have hb : x.rcv = some b := by
                    apply N2.ArrView.rcv_of_edge (x := x) (b := b)
                    rw [← out_left x hx]
                    exact hab
                  obtain ⟨y, hy, hyb⟩ := hrcv x hx b hb
                  subst b
                  rw [view_copy_left_kid4 hnd hx, view_copy_left_kid4 hnd hy]
                  rwa [append_view_copy_left_kid4 hnd hx, append_view_copy_left_kid4 hnd hy] at hh
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro r s r' hr
      cases r with
      | inr w => simp [arrowView] at hr
      | inl n =>
          cases hl : lookupR (rs ++ ss) n with
          | none =>
              change ((lookupR (rs ++ ss) n).map outOf).getD .none = _ at hr
              simp [hl] at hr
          | some x =>
              have hx : x ∈ rs ++ ss := List.mem_of_find?_eq_some hl
              have hxn : x.rid = n := by simpa using List.find?_some hl
              subst n
              rcases List.mem_append.mp hx with hx | hx
              · have hh := h.1 _ s r' (by rwa [out_left x hx, ← append_view_out_left_kid4 hnd hx])
                change s ≠ (arrowView rs).word (Sum.inl x.rid) at hh
                change s ≠ (arrowView (rs ++ ss)).word (Sum.inl x.rid)
                rw [view_word_left_kid4 hnd hx] at hh
                rwa [append_view_word_left_kid4 hnd hx]
              · change ((lookupR (rs ++ ss) x.rid).map outOf).getD .none = _ at hr
                rw [hl] at hr
                simp [outOf, hss x hx] at hr
    · intro r s r' hr
      cases r with
      | inr w => simp [arrowView] at hr
      | inl n =>
          cases hl : lookupR (rs ++ ss) n with
          | none =>
              change ((lookupR (rs ++ ss) n).map outOf).getD .none = _ at hr
              simp [hl] at hr
          | some x =>
              have hx : x ∈ rs ++ ss := List.mem_of_find?_eq_some hl
              have hxn : x.rid = n := by simpa using List.find?_some hl
              subst n
              rcases List.mem_append.mp hx with hx | hx
              · have hr' : (arrowView rs).out (Sum.inl x.rid) =
                    Probe2A2.Out.demand (.set s) r' := by
                  rwa [out_left x hx, ← append_view_out_left_kid4 hnd hx]
                cases r' with
                | inr w =>
                    change ((lookupR (rs ++ ss) x.rid).map outOf).getD .none = _ at hr
                    rw [hl] at hr
                    cases ho : x.out <;> cases hrv : x.rcv <;> simp [outOf, ho, hrv] at hr
                | inl b =>
                    have hb := N2.ArrView.rcv_of_edge (x := x) (b := b)
                      (Or.inl ⟨.set s, by rwa [← append_view_out_left_kid4 hnd hx]⟩)
                    obtain ⟨y, hy, hyb⟩ := hrcv x hx b hb
                    subst b
                    have hh := h.2.1 _ s (Sum.inl y.rid) hr'
                    rw [view_word_left_kid4 hnd hy] at hh
                    rw [append_view_word_left_kid4 hnd hy]
                    exact hh
              · change ((lookupR (rs ++ ss) x.rid).map outOf).getD .none = _ at hr
                rw [hl] at hr
                simp [outOf, hss x hx] at hr
    · intro r w r' hr
      cases r with
      | inr z => simp [arrowView] at hr
      | inl n =>
          cases hl : lookupR (rs ++ ss) n with
          | none =>
              change ((lookupR (rs ++ ss) n).map outOf).getD .none = _ at hr
              simp [hl] at hr
          | some x =>
              have hx : x ∈ rs ++ ss := List.mem_of_find?_eq_some hl
              have hxn : x.rid = n := by simpa using List.find?_some hl
              subst n
              rcases List.mem_append.mp hx with hx | hx
              · have hr' : (arrowView rs).out (Sum.inl x.rid) =
                    Probe2A2.Out.demand (.stretch w) r' := by
                  rwa [out_left x hx, ← append_view_out_left_kid4 hnd hx]
                cases r' with
                | inr z =>
                    change ((lookupR (rs ++ ss) x.rid).map outOf).getD .none = _ at hr
                    rw [hl] at hr
                    cases ho : x.out <;> cases hrv : x.rcv <;> simp [outOf, ho, hrv] at hr
                | inl b =>
                    have hb := N2.ArrView.rcv_of_edge (x := x) (b := b)
                      (Or.inl ⟨.stretch w, by rwa [← append_view_out_left_kid4 hnd hx]⟩)
                    obtain ⟨y, hy, hyb⟩ := hrcv x hx b hb
                    subst b
                    have hh := h.2.2.1 _ w (Sum.inl y.rid) hr'
                    have hyw : y.wd = w := by
                      have hc := arrowView_carrierWord hnd' w
                      rw [← hh, view_word_left_kid4 hnd hy] at hc
                      exact hc
                    subst w
                    rwa [append_carrier_left_kid4 hword hy]
              · change ((lookupR (rs ++ ss) x.rid).map outOf).getD .none = _ at hr
                rw [hl] at hr
                simp [outOf, hss x hx] at hr
    · intro r r' hr
      cases r with
      | inr w => simp [arrowView] at hr
      | inl n =>
          cases hl : lookupR (rs ++ ss) n with
          | none =>
              change ((lookupR (rs ++ ss) n).map outOf).getD .none = _ at hr
              simp [hl] at hr
          | some x =>
              have hx : x ∈ rs ++ ss := List.mem_of_find?_eq_some hl
              have hxn : x.rid = n := by simpa using List.find?_some hl
              subst n
              rcases List.mem_append.mp hx with hx | hx
              · have hr' : (arrowView rs).out (Sum.inl x.rid) =
                    Probe2A2.Out.matrix r' := by
                  rwa [out_left x hx, ← append_view_out_left_kid4 hnd hx]
                cases r' with
                | inr z =>
                    change ((lookupR (rs ++ ss) x.rid).map outOf).getD .none = _ at hr
                    rw [hl] at hr
                    cases ho : x.out <;> cases hrv : x.rcv <;> simp [outOf, ho, hrv] at hr
                | inl b =>
                    have hb := N2.ArrView.rcv_of_edge (x := x) (b := b)
                      (Or.inr (by rwa [← append_view_out_left_kid4 hnd hx]))
                    obtain ⟨y, hy, hyb⟩ := hrcv x hx b hb
                    subst b
                    have hh := h.2.2.2.1 _ (Sum.inl y.rid) hr'
                    rw [view_word_left_kid4 hnd hy, view_word_left_kid4 hnd hx] at hh
                    rw [append_view_word_left_kid4 hnd hy, append_view_word_left_kid4 hnd hx]
                    exact hh
              · change ((lookupR (rs ++ ss) x.rid).map outOf).getD .none = _ at hr
                rw [hl] at hr
                simp [outOf, hss x hx] at hr
    · intro a b hab
      cases a with
      | inr w => simp [Probe2A2.ArrowData.edge, arrowView] at hab
      | inl n =>
          cases hl : lookupR (rs ++ ss) n with
          | none =>
              rcases hab with ⟨tg, he⟩ | he <;>
                change ((lookupR (rs ++ ss) n).map outOf).getD .none = _ at he <;>
                simp [hl] at he
          | some x =>
              have hx : x ∈ rs ++ ss := List.mem_of_find?_eq_some hl
              have hxn : x.rid = n := by simpa using List.find?_some hl
              subst n
              rcases List.mem_append.mp hx with hx | hx
              · have hab' : (arrowView rs).edge (Sum.inl x.rid) b := by
                  rcases hab with ⟨tg, he⟩ | he
                  · apply Or.inl
                    refine ⟨tg, ?_⟩
                    rw [append_view_out_left_kid4 hnd hx] at he
                    rwa [out_left x hx]
                  · apply Or.inr
                    rw [append_view_out_left_kid4 hnd hx] at he
                    rwa [out_left x hx]
                have hh := h.2.2.2.2 _ b hab'
                cases b with
                | inr w =>
                    rcases hab with ⟨tg, he⟩ | he <;>
                      rw [append_view_out_left_kid4 hnd hx] at he <;>
                      cases ho : x.out <;> cases hr : x.rcv <;> simp [outOf, ho, hr] at he
                | inl b =>
                    have hb : x.rcv = some b := by
                      apply N2.ArrView.rcv_of_edge (x := x) (b := b)
                      rw [← out_left x hx]
                      exact hab'
                    obtain ⟨y, hy, hyb⟩ := hrcv x hx b hb
                    subst b
                    rw [append_view_copy_left_kid4 hnd hx, append_view_copy_left_kid4 hnd hy]
                    rwa [view_copy_left_kid4 hnd hx, view_copy_left_kid4 hnd hy] at hh
              · have ho : outOf x = .none := by simp [outOf, hss x hx]
                rcases hab with ⟨tg, he⟩ | he <;>
                  change ((lookupR (rs ++ ss) x.rid).map outOf).getD .none = _ at he <;>
                  simp only [hl, Option.map_some, Option.getD_some, ho] at he <;> cases he

private lemma validFull_union_kid4 {d t : ℕ} {K : PhiConst2}
    {filt : IRec2 d → IRec2 d → Prop} {Pi U R D : Finset _} [DecidableEq (IRec2 d)]
    (hsp : SplitUnivOK K filt U) (hWF : ∀ I ∈ U, WF4 K t I)
    (hRU : R ⊆ U) (hDU : D ⊆ U) (himp : ∀ J ∈ D, J.base.implicitShape = true)
    (hv : PValidR4 K id id filt Pi R D) : ValidR4Full K id filt Pi (R ∪ D) := by
  classical
  obtain ⟨hV, hDpair, hDforb⟩ := hv
  obtain ⟨hR2, hSN, hObs⟩ := hV
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hR2
  simp only [id_eq] at *
  have hcross : ∀ I ∈ R, ∀ J ∈ D, ¬ ForbidsR K.toV1 I.base J.base :=
    fun I hI J hJ hf => hDforb J hJ (Or.inr ⟨I, hI, hf⟩)
  have hpadX : ∀ I ∈ R, ∀ J ∈ D, Disjoint (I.base.pad K.toV1) (J.base.pad K.toV1) := by
    intro I hI J hJ
    have h := hcross I hI J hJ
    unfold ForbidsR at h
    exact (not_not.mp (not_or.mp h).1).symm
  have hmfX : ∀ I ∈ R, ∀ J ∈ D, Disjoint J.base.marks I.base.forb := by
    intro I hI J hJ
    have h := hcross I hI J hJ
    unfold ForbidsR at h
    exact not_not.mp (not_or.mp (not_or.mp h).2).1
  have hnoArr : ∀ I ∈ R, ∀ J ∈ D, J.base.tmark ∉ I.base.tgts := by
    intro I hI J hJ ht
    exact hcross I hI J hJ (Or.inr (Or.inr ht))
  have hperm : ∀ J ∈ D, Disjoint (J.base.pad K.toV1) (obsOf K.g Pi) := by
    intro J hJ
    exact not_not.mp fun h => hDforb J hJ (Or.inl h)
  have hRD : Disjoint R D := by
    rw [Finset.disjoint_left]
    intro I hIR hID
    exact Finset.disjoint_left.mp (hpadX I hIR I hID)
      ((hsp.1 I (hRU hIR)).1) ((hsp.1 I (hDU hID)).1)
  have hword : ∀ I ∈ U, I.words ⊆ I.base.pad K.toV1 := by
    intro I hI w hw
    unfold IRec2.words at hw
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
    exact implicit_word_mem_kid4 hsp hI (hWF I hI) x hx
  have hwdX : ∀ I ∈ R, ∀ J ∈ D, Disjoint I.words J.words :=
    fun I hI J hJ => (hpadX I hI J hJ).mono (hword I (hRU hI)) (hword J (hDU hJ))
  have h7 : ∀ I ∈ R ∪ D, I.rids.Nodup := by
    intro I hI
    rcases Finset.mem_union.mp hI with hI | hI
    · exact h7 I hI
    · exact (hsp.2.2 I (hDU hI) (himp I hI)).1
  have h8 : ∀ I ∈ R ∪ D, ∀ J ∈ R ∪ D, I ≠ J → Disjoint I.rids.toFinset J.rids.toFinset := by
    intro I hI J hJ hIJ
    rcases Finset.mem_union.mp hI with hI | hI <;> rcases Finset.mem_union.mp hJ with hJ | hJ
    · exact h8 I hI J hJ hIJ
    · exact hsp.2.1 I (hRU hI) J (hDU hJ) (himp J hJ) (hpadX I hI J hJ)
    · exact (hsp.2.1 J (hRU hJ) I (hDU hI) (himp I hI) (hpadX J hJ I hI)).symm
    · exact hsp.2.1 I (hDU hI) J (hDU hJ) (himp J hJ) (hDpair hI hJ hIJ)
  have h9 : ∀ I ∈ R ∪ D, ∀ J ∈ R ∪ D, I ≠ J → Disjoint I.words J.words := by
    intro I hI J hJ hIJ
    rcases Finset.mem_union.mp hI with hI | hI <;> rcases Finset.mem_union.mp hJ with hJ | hJ
    · exact h9 I hI J hJ hIJ
    · exact hwdX I hI J hJ
    · exact (hwdX J hJ I hI).symm
    · exact (hDpair hI hJ hIJ).mono (hword I (hDU hI)) (hword J (hDU hJ))
  have hblock : (R ∪ D).toList.Perm (R.toList ++ D.toList) := by
    refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) ?_).mpr fun x => ?_
    · rw [List.nodup_append]
      refine ⟨Finset.nodup_toList _, Finset.nodup_toList _, fun a ha b hb hab => ?_⟩
      subst hab
      exact Finset.disjoint_left.mp hRD (Finset.mem_toList.mp ha) (Finset.mem_toList.mp hb)
    · simp only [Finset.mem_toList, Finset.mem_union, List.mem_append]
  have hndUnion : ((rowsOf id (R ∪ D)).map (·.rid)).Nodup := rowsOf_nodup h7 h8
  have hwdB : ∀ I ∈ (R ∪ D).toList, ∀ J ∈ (R ∪ D).toList, I ≠ J →
      ∀ x ∈ I.rx, ∀ y ∈ J.rx, x.wd ≠ y.wd := by
    intro I hI J hJ hIJ x hx y hy hxy
    exact Finset.disjoint_left.mp (h9 I (Finset.mem_toList.mp hI) J (Finset.mem_toList.mp hJ) hIJ)
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩))
      (hxy ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨y, hy, rfl⟩))
  have hview : arrowView (rowsOf id (R ∪ D)) = arrowView (rowsOf id R ++ rowsOf id D) := by
    have h := arrowView_perm_blocks_kid4 (fun I : IRec2 d => I.rx) hblock
      (Finset.nodup_toList _) hndUnion hwdB
    simpa only [rowsOf, List.flatMap_append, id_eq] using h
  have hndApp : ((rowsOf id R ++ rowsOf id D).map (·.rid)).Nodup := by
    have hp : (rowsOf id (R ∪ D)).Perm (rowsOf id R ++ rowsOf id D) := by
      simpa only [rowsOf, List.flatMap_append, id_eq] using
        hblock.flatMap (f := fun I : IRec2 d => I.rx) (fun _ _ => List.Perm.refl _)
    exact (hp.map _).nodup_iff.mp hndUnion
  have hss : ∀ x ∈ rowsOf id D, x.out = OutK.none := by
    intro x hx
    obtain ⟨J, hJ, hxJ⟩ := mem_rowsOf.mp hx
    exact implicit_out_kid4 (hWF J (hDU hJ)) (himp J hJ) x hxJ
  have hwordRows : ∀ x ∈ rowsOf id R, ∀ y ∈ rowsOf id D, x.wd ≠ y.wd := by
    intro x hx y hy hxy
    obtain ⟨I, hI, hxI⟩ := mem_rowsOf.mp hx
    obtain ⟨J, hJ, hyJ⟩ := mem_rowsOf.mp hy
    exact Finset.disjoint_left.mp (hwdX I hI J hJ)
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hxI, rfl⟩))
      (hxy ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨y, hyJ, rfl⟩))
  have hrcv : ∀ x ∈ rowsOf id R, ∀ b, x.rcv = some b → ∃ y ∈ rowsOf id R, y.rid = b := by
    intro x hx b hxb
    obtain ⟨I, hI, hxI⟩ := mem_rowsOf.mp hx
    obtain ⟨r, -, hq⟩ := N2.ArrView.exists_row_of_rx (hWF I (hRU hI)).1 hxI
    obtain ⟨J, hJ, hbJ, -⟩ := h11 I hI (r, x) hq b hxb
    obtain ⟨y, hyJ, hyr⟩ := List.mem_map.mp hbJ
    exact ⟨y, mem_rowsOf.mpr ⟨J, hJ, hyJ⟩, hyr⟩
  have hconvApp : ConvRows (rowsOf id R ++ rowsOf id D) :=
    (convRows_append_inert_kid4 hndApp hss hwordRows hrcv).mpr h13
  have hconv : ConvRows (rowsOf id (R ∪ D)) := by
    unfold ConvRows at hconvApp ⊢
    rwa [hview]
  change ValidR4Full K (fun I : IRec2 d => I) filt Pi (R ∪ D)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, h7, h8, h9, ?_, ?_, ?_, hconv⟩, ?_, ?_⟩
  · intro I hI J hJ hIJ
    rcases Finset.mem_union.mp hI with hI | hI <;> rcases Finset.mem_union.mp hJ with hJ | hJ
    · exact h1 I hI J hJ hIJ
    · exact hpadX I hI J hJ
    · exact (hpadX J hJ I hI).symm
    · exact hDpair hI hJ hIJ
  · intro I hI J hJ
    rcases Finset.mem_union.mp hI with hI | hI <;> rcases Finset.mem_union.mp hJ with hJ | hJ
    · exact h2 I hI J hJ
    · exact hmfX I hI J hJ
    · rw [implicit_forb_kid4 (himp I hI)]
      simp
    · rw [implicit_forb_kid4 (himp I hI)]
      simp
  · intro I hI r hr hch
    rcases Finset.mem_union.mp hI with hI | hI
    · exact h3 I hI r hr hch
    · have hs := (implicit_static_kid4 (himp I hI)).2 r hr
      rcases hs.2.2.2 with h | h <;> simp [h] at hch
  · intro I hI a ha
    rcases Finset.mem_union.mp hI with hI | hI
    · obtain ⟨J, hJ, hJa⟩ := h4 I hI a ha
      exact ⟨J, Finset.mem_union_left _ hJ, hJa⟩
    · rw [implicit_tgts_kid4 (himp I hI)] at ha
      simp at ha
  · intro I hI J hJ hcond
    rcases Finset.mem_union.mp hI with hI | hI <;> rcases Finset.mem_union.mp hJ with hJ | hJ
    · exact h6 I hI J hJ hcond
    · exfalso
      rcases hcond with rfl | ht
      · exact Finset.disjoint_left.mp hRD hI hJ
      · exact hnoArr I hI J hJ ht
    · exfalso
      rcases hcond with rfl | ht
      · exact Finset.disjoint_left.mp hRD hJ hI
      · rw [implicit_tgts_kid4 (himp I hI)] at ht
        simp at ht
    · rcases hcond with rfl | ht
      · exact (hsp.2.2 I (hDU hI) (himp I hI)).2.1
      · rw [implicit_tgts_kid4 (himp I hI)] at ht
        simp at ht
  · intro I hI J hJ heq
    rcases Finset.mem_union.mp hI with hI | hI <;> rcases Finset.mem_union.mp hJ with hJ | hJ
    · exact h10 I hI J hJ heq
    · exfalso
      have hd := hpadX I hI J hJ
      exact Finset.disjoint_left.mp hd ((hsp.1 I (hRU hI)).1)
        (heq ▸ (hsp.1 J (hDU hJ)).1)
    · exfalso
      have hd := hpadX J hJ I hI
      exact Finset.disjoint_left.mp hd ((hsp.1 J (hRU hJ)).1)
        (heq.symm ▸ (hsp.1 I (hDU hI)).1)
    · by_cases hIJ : I = J
      · exact hIJ
      · exfalso
        exact Finset.disjoint_left.mp (hDpair hI hJ hIJ) ((hsp.1 I (hDU hI)).1)
          (heq ▸ (hsp.1 J (hDU hJ)).1)
  · intro I hI q hq r' hr'
    rcases Finset.mem_union.mp hI with hI | hI
    · obtain ⟨J, hJ, hrJ, htJ⟩ := h11 I hI q hq r' hr'
      exact ⟨J, Finset.mem_union_left _ hJ, hrJ, htJ⟩
    · have hn := (hsp.2.2 I (hDU hI) (himp I hI)).2.2 q.2 (List.of_mem_zip hq).2
      rw [hn] at hr'
      cases hr'
  · intro I hI q hq J hJ htJ
    rcases Finset.mem_union.mp hI with hI | hI <;> rcases Finset.mem_union.mp hJ with hJ | hJ
    · exact h12 I hI q hq J hJ htJ
    · exfalso
      have ht : J.base.tmark ∈ I.base.tgts := by
        unfold IRec.tgts
        exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨q.1, (List.of_mem_zip hq).1, htJ⟩)
      exact hnoArr I hI J hJ ht
    · exfalso
      have hn := Option.isNone_iff_eq_none.mp
        ((implicit_static_kid4 (himp I hI)).2 q.1 (List.of_mem_zip hq).1).2.2.1
      rw [hn] at htJ
      cases htJ
    · exfalso
      have hn := Option.isNone_iff_eq_none.mp
        ((implicit_static_kid4 (himp I hI)).2 q.1 (List.of_mem_zip hq).1).2.2.1
      rw [hn] at htJ
      cases htJ
  · intro I hI q hq ht
    rcases Finset.mem_union.mp hI with hI | hI
    · exact hSN I hI q hq ht
    · have hn := Option.isNone_iff_eq_none.mp
        ((implicit_static_kid4 (himp I hI)).2 q.1 (List.of_mem_zip hq).1).2.2.1
      rw [hn] at ht
      cases ht
  · intro I hI
    rcases Finset.mem_union.mp hI with hI | hI
    · exact hObs I hI
    · have hs := implicit_static_kid4 (himp I hI)
      refine ⟨fun _ => ⟨hperm I hI, ?_⟩, fun hw => (hs.1 hw).elim⟩
      rw [implicit_forb_kid4 (himp I hI)]
      simp

private lemma validFull_split_kid4 {d t : ℕ} {K : PhiConst2}
    {filt : IRec2 d → IRec2 d → Prop} {Pi U F D : Finset _} [DecidableEq (IRec2 d)]
    (hsp : SplitUnivOK K filt U) (hWF : ∀ I ∈ U, WF4 K t I) (hFU : F ⊆ U)
    (hD : D = F.filter (fun J => J.base.implicitShape = true ∧
      ¬ ∃ I ∈ F, J.base.tmark ∈ I.base.tgts))
    (hv : ValidR4Full K id filt Pi F) : PValidR4 K id id filt Pi (F \ D) D := by
  classical
  obtain ⟨hNo, hSN, hObs⟩ := hv
  obtain ⟨h1, h2, h3, h4, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hNo
  simp only [id_eq] at *
  have hDF : D ⊆ F := by rw [hD]; exact Finset.filter_subset _ _
  have hRD : Disjoint (F \ D) D := Finset.sdiff_disjoint
  have hRF : (F \ D) ∪ D = F := Finset.sdiff_union_of_subset hDF
  have hDmem : ∀ J ∈ D, J ∈ F ∧ J.base.implicitShape = true ∧
      ¬ ∃ I ∈ F, J.base.tmark ∈ I.base.tgts := by
    intro J hJ
    rw [hD] at hJ
    exact Finset.mem_filter.mp hJ
  have hRmem : ∀ I ∈ F \ D, I ∈ F ∧ I ∉ D := fun I hI => Finset.mem_sdiff.mp hI
  have hpadX : ∀ I ∈ F \ D, ∀ J ∈ D, Disjoint (I.base.pad K.toV1) (J.base.pad K.toV1) := by
    intro I hI J hJ
    apply h1 I (hRmem I hI).1 J (hDF hJ)
    intro hIJ
    subst hIJ
    exact (hRmem I hI).2 hJ
  have hmfX : ∀ I ∈ F \ D, ∀ J ∈ D, Disjoint J.base.marks I.base.forb :=
    fun I hI J hJ => h2 I (hRmem I hI).1 J (hDF hJ)
  have hnoArr : ∀ I ∈ F \ D, ∀ J ∈ D, J.base.tmark ∉ I.base.tgts := by
    intro I hI J hJ ht
    exact (hDmem J hJ).2.2 ⟨I, (hRmem I hI).1, ht⟩
  have hperm : ∀ J ∈ D, Disjoint (J.base.pad K.toV1) (obsOf K.g Pi) := by
    intro J hJ
    have hh := (hObs J (hDF hJ)).1 (implicit_static_kid4 (hDmem J hJ).2.1).1
    exact hh.1
  have hword : ∀ I ∈ U, I.words ⊆ I.base.pad K.toV1 := by
    intro I hI w hw
    unfold IRec2.words at hw
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
    exact implicit_word_mem_kid4 hsp hI (hWF I hI) x hx
  have hwdX : ∀ I ∈ F \ D, ∀ J ∈ D, Disjoint I.words J.words :=
    fun I hI J hJ => (hpadX I hI J hJ).mono
      (hword I (hFU (hRmem I hI).1)) (hword J (hFU (hDF hJ)))
  have hblock : ((F \ D) ∪ D).toList.Perm ((F \ D).toList ++ D.toList) := by
    refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) ?_).mpr fun x => ?_
    · rw [List.nodup_append]
      refine ⟨Finset.nodup_toList _, Finset.nodup_toList _, fun a ha b hb hab => ?_⟩
      subst hab
      exact Finset.disjoint_left.mp hRD (Finset.mem_toList.mp ha) (Finset.mem_toList.mp hb)
    · simp only [Finset.mem_toList, Finset.mem_union, List.mem_append]
  have h7u : ∀ I ∈ (F \ D) ∪ D, I.rids.Nodup := fun I hI => h7 I (hRF ▸ hI)
  have h8u : ∀ I ∈ (F \ D) ∪ D, ∀ J ∈ (F \ D) ∪ D, I ≠ J →
      Disjoint I.rids.toFinset J.rids.toFinset := fun I hI J hJ => h8 I (hRF ▸ hI) J (hRF ▸ hJ)
  have h9u : ∀ I ∈ (F \ D) ∪ D, ∀ J ∈ (F \ D) ∪ D, I ≠ J →
      Disjoint I.words J.words := fun I hI J hJ => h9 I (hRF ▸ hI) J (hRF ▸ hJ)
  have hndUnion : ((rowsOf id ((F \ D) ∪ D)).map (·.rid)).Nodup := rowsOf_nodup h7u h8u
  have hwdB : ∀ I ∈ ((F \ D) ∪ D).toList, ∀ J ∈ ((F \ D) ∪ D).toList, I ≠ J →
      ∀ x ∈ I.rx, ∀ y ∈ J.rx, x.wd ≠ y.wd := by
    intro I hI J hJ hIJ x hx y hy hxy
    exact Finset.disjoint_left.mp (h9u I (Finset.mem_toList.mp hI) J (Finset.mem_toList.mp hJ) hIJ)
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩))
      (hxy ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨y, hy, rfl⟩))
  have hview : arrowView (rowsOf id ((F \ D) ∪ D)) =
      arrowView (rowsOf id (F \ D) ++ rowsOf id D) := by
    have h := arrowView_perm_blocks_kid4 (fun I : IRec2 d => I.rx) hblock
      (Finset.nodup_toList _) hndUnion hwdB
    simpa only [rowsOf, List.flatMap_append, id_eq] using h
  have hndApp : ((rowsOf id (F \ D) ++ rowsOf id D).map (·.rid)).Nodup := by
    have hp : (rowsOf id ((F \ D) ∪ D)).Perm (rowsOf id (F \ D) ++ rowsOf id D) := by
      simpa only [rowsOf, List.flatMap_append, id_eq] using
        hblock.flatMap (f := fun I : IRec2 d => I.rx) (fun _ _ => List.Perm.refl _)
    exact (hp.map _).nodup_iff.mp hndUnion
  have hss : ∀ x ∈ rowsOf id D, x.out = OutK.none := by
    intro x hx
    obtain ⟨J, hJ, hxJ⟩ := mem_rowsOf.mp hx
    exact implicit_out_kid4 (hWF J (hFU (hDF hJ))) (hDmem J hJ).2.1 x hxJ
  have hwordRows : ∀ x ∈ rowsOf id (F \ D), ∀ y ∈ rowsOf id D, x.wd ≠ y.wd := by
    intro x hx y hy hxy
    obtain ⟨I, hI, hxI⟩ := mem_rowsOf.mp hx
    obtain ⟨J, hJ, hyJ⟩ := mem_rowsOf.mp hy
    exact Finset.disjoint_left.mp (hwdX I hI J hJ)
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hxI, rfl⟩))
      (hxy ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨y, hyJ, rfl⟩))
  have h11R : ∀ I ∈ F \ D, ∀ q ∈ I.base.rows.zip I.rx, ∀ r' : ℕ, q.2.rcv = some r' →
      ∃ J ∈ F \ D, r' ∈ J.rids ∧ q.1.tgt = some J.base.tmark := by
    intro I hI q hq r' hr'
    obtain ⟨J, hJ, hrJ, htJ⟩ := h11 I (hRmem I hI).1 q hq r' hr'
    have hJD : J ∉ D := by
      intro hJD
      apply (hDmem J hJD).2.2
      refine ⟨I, (hRmem I hI).1, ?_⟩
      unfold IRec.tgts
      exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨q.1, (List.of_mem_zip hq).1, htJ⟩)
    exact ⟨J, Finset.mem_sdiff.mpr ⟨hJ, hJD⟩, hrJ, htJ⟩
  have hrcv : ∀ x ∈ rowsOf id (F \ D), ∀ b, x.rcv = some b →
      ∃ y ∈ rowsOf id (F \ D), y.rid = b := by
    intro x hx b hxb
    obtain ⟨I, hI, hxI⟩ := mem_rowsOf.mp hx
    obtain ⟨r, -, hq⟩ := N2.ArrView.exists_row_of_rx (hWF I (hFU (hRmem I hI).1)).1 hxI
    obtain ⟨J, hJ, hbJ, -⟩ := h11R I hI (r, x) hq b hxb
    obtain ⟨y, hyJ, hyr⟩ := List.mem_map.mp hbJ
    exact ⟨y, mem_rowsOf.mpr ⟨J, hJ, hyJ⟩, hyr⟩
  have hconvApp : ConvRows (rowsOf id (F \ D) ++ rowsOf id D) := by
    have hc := h13
    rw [← hRF] at hc
    unfold ConvRows at hc ⊢
    rwa [hview] at hc
  have hconvR : ConvRows (rowsOf id (F \ D)) :=
    (convRows_append_inert_kid4 hndApp hss hwordRows hrcv).mp hconvApp
  have h4R : ∀ I ∈ F \ D, ∀ a ∈ I.base.tgts, ∃ J ∈ F \ D, J.base.tmark = a := by
    intro I hI a ha
    obtain ⟨J, hJ, hJa⟩ := h4 I (hRmem I hI).1 a ha
    have hJD : J ∉ D := by
      intro hJD
      exact (hDmem J hJD).2.2 ⟨I, (hRmem I hI).1, hJa ▸ ha⟩
    exact ⟨J, Finset.mem_sdiff.mpr ⟨hJ, hJD⟩, hJa⟩
  have hRfull : ValidR4Full K id filt Pi (F \ D) := by
    refine ⟨⟨?_, ?_, ?_, h4R, ?_, ?_, ?_, ?_, ?_, h11R, ?_, hconvR⟩, ?_, ?_⟩
    · intro I hI J hJ hIJ
      exact h1 I (hRmem I hI).1 J (hRmem J hJ).1 hIJ
    · intro I hI J hJ
      exact h2 I (hRmem I hI).1 J (hRmem J hJ).1
    · intro I hI
      exact h3 I (hRmem I hI).1
    · intro I hI J hJ
      exact h6 I (hRmem I hI).1 J (hRmem J hJ).1
    · intro I hI
      exact h7 I (hRmem I hI).1
    · intro I hI J hJ hIJ
      exact h8 I (hRmem I hI).1 J (hRmem J hJ).1 hIJ
    · intro I hI J hJ hIJ
      exact h9 I (hRmem I hI).1 J (hRmem J hJ).1 hIJ
    · intro I hI J hJ
      exact h10 I (hRmem I hI).1 J (hRmem J hJ).1
    · intro I hI q hq J hJ
      exact h12 I (hRmem I hI).1 q hq J (hRmem J hJ).1
    · intro I hI
      exact hSN I (hRmem I hI).1
    · intro I hI
      exact hObs I (hRmem I hI).1
  have hL3 : ∀ I ∈ F \ D, I.base.implicitShape = true →
      ∃ J ∈ F \ D, I.base.tmark ∈ J.base.tgts := by
    intro I hI himp
    have hnot : ¬ ¬ ∃ J ∈ F, I.base.tmark ∈ J.base.tgts := by
      intro hn
      exact (hRmem I hI).2 (by rw [hD]; exact Finset.mem_filter.mpr ⟨(hRmem I hI).1, himp, hn⟩)
    obtain ⟨J, hJ, htJ⟩ := not_not.mp hnot
    have hJD : J ∉ D := by
      intro hJD
      rw [implicit_tgts_kid4 (hDmem J hJD).2.1] at htJ
      simp at htJ
    exact ⟨J, Finset.mem_sdiff.mpr ⟨hJ, hJD⟩, htJ⟩
  have hValidR : ValidR4 K (fun I : IRec2 d => I) filt Pi (F \ D) :=
    (validR4_iff_full_and_l3 K id filt Pi (F \ D)).mpr ⟨hRfull, hL3⟩
  change PValidR4 K (fun I : IRec2 d => I) (fun I : IRec2 d => I) filt Pi (F \ D) D
  refine ⟨hValidR, ?_, ?_⟩
  · intro I hI J hJ hIJ
    exact h1 I (hDF hI) J (hDF hJ) hIJ
  · intro J hJ
    rw [not_or]
    refine ⟨?_, ?_⟩
    · exact not_not.mpr (hperm J hJ)
    · push Not
      intro I hI
      unfold ForbidsR
      rw [not_or, not_or]
      exact ⟨not_not.mpr (hpadX I hI J hJ).symm,
        not_not.mpr (hmfX I hI J hJ), hnoArr I hI J hJ⟩

/-- Bijection `ValidR4Full F ↔ PValidR4 (F ∖ D, D)`, `D` the unhit implicit records (`SCPhi3Valid.lean:187–197`, `placement.md:49`). -/
theorem valid4_split_rd_proof {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ}
    {Tag : Type} [Fintype Tag] [DecidableEq Tag]
    (K : PhiConst2) (hK : K.Ok) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
    (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d t → Finset ℕ)
    (c : Finset (IRec2 d) → Finset (IRec2 d) → ℂ) (hc : ∀ R D, c R D = c (R ∪ D) ∅)
    (p : Word d t × (Fin t → Fin m)) (η : Hid2.Hid K X.toV2)
    (a : (mkIn4Pi K P X Gn Vl Pi).toIn2.A20H K) (v : ℂ)
    (hsp : SplitUnivOK K ((mkIn4Pi K P X Gn Vl Pi).toIn2.filt p η)
      ((mkIn4Pi K P X Gn Vl Pi).pieceSet4 K t)) :
    phiPolyFullW4 K P X Gn Vl Pi (fun F => c F ∅) t p η a v =
      phiPolyW4 K P X Gn Vl Pi c t p η a v := by
  classical
  let U := (mkIn4Pi K P X Gn Vl Pi).pieceSet4 K t
  let N := (mkIn4Pi K P X Gn Vl Pi).nameSet4 K t
  let filt := (mkIn4Pi K P X Gn Vl Pi).toIn2.filt p η
  have hWF : ∀ I ∈ U, WF4 K t I := by
    intro I hI
    exact (mem_univ4 (Finset.mem_filter.mp hI).1).2
  have hsp' : SplitUnivOK K filt U := hsp
  have hL : phiPolyFullW4 K P X Gn Vl Pi (fun F => c F ∅) t p η a v =
      ∑ F ∈ U.powerset.filter (ValidR4Full K id filt (Pi p.1)),
        MvPolynomial.C (c F ∅) * ∏ I ∈ F, wFun03 K P X Gn Vl Pi p I η a v := by
    unfold phiPolyFullW4
    rw [Finset.sum_filter]
  have hR : phiPolyW4 K P X Gn Vl Pi c t p η a v =
      ∑ RD ∈ (U.powerset ×ˢ N.powerset).filter (fun RD => PValidR4 K id id filt (Pi p.1) RD.1 RD.2),
        MvPolynomial.C (c RD.1 RD.2) *
          ((∏ I ∈ RD.1, wFun03 K P X Gn Vl Pi p I η a v) *
            ∏ J ∈ RD.2, wFun03 K P X Gn Vl Pi p J η a v) := by
    unfold phiPolyW4
    rw [Finset.sum_filter, Finset.sum_product]
  rw [hL, hR]
  refine Finset.sum_nbij'
    (fun F => (F \ F.filter (fun J => J.base.implicitShape = true ∧
      ¬ ∃ I ∈ F, J.base.tmark ∈ I.base.tgts),
      F.filter (fun J => J.base.implicitShape = true ∧
        ¬ ∃ I ∈ F, J.base.tmark ∈ I.base.tgts)))
    (fun RD => RD.1 ∪ RD.2) ?_ ?_ ?_ ?_ ?_
  · intro F hF
    obtain ⟨hFU, hv⟩ := Finset.mem_filter.mp hF
    have hFU' : F ⊆ U := Finset.mem_powerset.mp hFU
    let D := F.filter (fun J => J.base.implicitShape = true ∧
      ¬ ∃ I ∈ F, J.base.tmark ∈ I.base.tgts)
    have hDF : D ⊆ F := Finset.filter_subset _ _
    have hDN : D ⊆ N := by
      intro J hJ
      have hJ' := Finset.mem_filter.mp hJ
      unfold N PhiIn4.nameSet4
      exact Finset.mem_filter.mpr ⟨hFU' (hDF hJ), hJ'.2.1⟩
    have hv' : PValidR4 K id id filt (Pi p.1) (F \ D) D :=
      validFull_split_kid4 hsp' hWF hFU' rfl hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.sdiff_subset).trans hFU'),
        Finset.mem_powerset.mpr hDN⟩, hv'⟩
  · rintro ⟨R, D⟩ hRD
    obtain ⟨hmem, hv⟩ := Finset.mem_filter.mp hRD
    obtain ⟨hR, hD⟩ := Finset.mem_product.mp hmem
    have hRU : R ⊆ U := Finset.mem_powerset.mp hR
    have hDN : D ⊆ N := Finset.mem_powerset.mp hD
    have hDU : D ⊆ U := by
      intro J hJ
      exact (Finset.mem_filter.mp (hDN hJ)).1
    have himp : ∀ J ∈ D, J.base.implicitShape = true := by
      intro J hJ
      exact (Finset.mem_filter.mp (hDN hJ)).2
    have hvFull : ValidR4Full K id filt (Pi p.1) (R ∪ D) :=
      validFull_union_kid4 hsp' hWF hRU hDU himp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset hRU hDU), hvFull⟩
  · intro F hF
    exact Finset.sdiff_union_of_subset (Finset.filter_subset _ _)
  · rintro ⟨R, D⟩ hRD
    obtain ⟨hmem, hv⟩ := Finset.mem_filter.mp hRD
    obtain ⟨hR, hD⟩ := Finset.mem_product.mp hmem
    have hRU : R ⊆ U := Finset.mem_powerset.mp hR
    have hDN : D ⊆ N := Finset.mem_powerset.mp hD
    have hDU : D ⊆ U := by
      intro J hJ
      exact (Finset.mem_filter.mp (hDN hJ)).1
    have himp : ∀ J ∈ D, J.base.implicitShape = true := by
      intro J hJ
      exact (Finset.mem_filter.mp (hDN hJ)).2
    have hcross : ∀ I ∈ R, ∀ J ∈ D, ¬ ForbidsR K.toV1 I.base J.base :=
      fun I hI J hJ hf => hv.2.2 J hJ (Or.inr ⟨I, hI, hf⟩)
    have hpadX : ∀ I ∈ R, ∀ J ∈ D, Disjoint (I.base.pad K.toV1) (J.base.pad K.toV1) := by
      intro I hI J hJ
      have h := hcross I hI J hJ
      unfold ForbidsR at h
      exact (not_not.mp (not_or.mp h).1).symm
    have hnoArr : ∀ I ∈ R, ∀ J ∈ D, J.base.tmark ∉ I.base.tgts := by
      intro I hI J hJ ht
      exact hcross I hI J hJ (Or.inr (Or.inr ht))
    have hdisj : Disjoint R D := by
      rw [Finset.disjoint_left]
      intro I hIR hID
      exact Finset.disjoint_left.mp (hpadX I hIR I hID)
        ((hsp'.1 I (hRU hIR)).1) ((hsp'.1 I (hDU hID)).1)
    have hset : (R ∪ D).filter (fun J => J.base.implicitShape = true ∧
        ¬ ∃ I ∈ R ∪ D, J.base.tmark ∈ I.base.tgts) = D := by
      ext J
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hJ | hJ, himpJ, hunhit⟩
        · have hL3 := (ValidR4.toV2 hv.1).2.2.2.2.1 J hJ himpJ
          obtain ⟨I, hI, ht⟩ := hL3
          exact (hunhit ⟨I, Or.inl hI, ht⟩).elim
        · exact hJ
      · intro hJ
        refine ⟨Or.inr hJ, himp J hJ, ?_⟩
        rintro ⟨I, hI | hI, ht⟩
        · exact hnoArr I hI J hJ ht
        · rw [implicit_tgts_kid4 (himp I hI)] at ht
          simp at ht
    rw [hset]
    exact Prod.ext (Finset.union_sdiff_cancel_right hdisj) rfl
  · intro F hF
    rw [hc (F \ F.filter (fun J => J.base.implicitShape = true ∧
      ¬ ∃ I ∈ F, J.base.tmark ∈ I.base.tgts))
      (F.filter (fun J => J.base.implicitShape = true ∧
        ¬ ∃ I ∈ F, J.base.tmark ∈ I.base.tgts)),
      ← Finset.prod_union Finset.sdiff_disjoint,
      Finset.sdiff_union_of_subset (Finset.filter_subset _ _)]

end CritFPTAS.SC.KID
