import CritFPTAS.CA1V2_P16_alt_agy_W2Decor

/-!
# CA-1 v2, P16 (`altAgy`). `(W2)` Validity and Compatibility Factorization across Disjoint Sites

Completes the `(W2)` structural splitting/recombination of `ConvRows`, `D4.valid`, `D4.decorate`,
and `compatible` across any `Fibre.footprint`-disjoint partition `c = (c.filter P) ⋈ (c.filter (!P ·))`
with `InPad`:
- `convRows_split_iff`
- `valid_split_iff`
- `decorate_valid_split_iff`
- `compatible_split_iff`
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgy.W2

open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D4 P16 P21

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

section ValidSplit
variable {d : ℕ}

/-- Equivalence `Fin c.length ≃ Fin (c.filter P).length ⊕ Fin (c.filter (!P ·)).length` preserving
list elements. -/
private def splitEquiv {α : Type*} :
    ∀ (c : List α) (P : α → Bool),
      Fin c.length ≃ Fin (c.filter P).length ⊕ Fin (c.filter fun a => !P a).length
  | [], _ =>
    { toFun := fun i => Fin.elim0 i
      invFun := fun
        | Sum.inl j => Fin.elim0 j
        | Sum.inr k => Fin.elim0 k
      left_inv := fun i => Fin.elim0 i
      right_inv := fun
        | Sum.inl j => Fin.elim0 j
        | Sum.inr k => Fin.elim0 k }
  | a :: rest, P =>
    let e := splitEquiv rest P
    if hPa : P a = true then
      have hl₁ : ((a :: rest).filter P).length = (rest.filter P).length + 1 := by
        simp [List.filter_cons, hPa]
      have hl₂ : ((a :: rest).filter fun x => !P x).length =
          (rest.filter fun x => !P x).length := by
        simp [List.filter_cons, hPa]
      { toFun := fun i =>
          Fin.cases
            (Sum.inl (Fin.cast hl₁.symm 0))
            (fun j => match e j with
              | Sum.inl k => Sum.inl (Fin.cast hl₁.symm k.succ)
              | Sum.inr k => Sum.inr (Fin.cast hl₂.symm k))
            i
        invFun := fun
          | Sum.inl k =>
            Fin.cases 0 (fun k' => (e.symm (Sum.inl k')).succ) (Fin.cast hl₁ k)
          | Sum.inr k =>
            (e.symm (Sum.inr (Fin.cast hl₂ k))).succ
        left_inv := fun i => by
          refine Fin.cases ?_ ?_ i
          · simp
          · intro j
            simp only [Fin.cases_succ]
            cases he : e j with
            | inl k => simp [← he]
            | inr k => simp [← he]
        right_inv := fun x => by
          cases x with
          | inl k =>
            have hinv : ∀ m : Fin ((rest.filter P).length + 1),
                (Fin.cases (Sum.inl (Fin.cast hl₁.symm 0))
                  (fun j => match e j with
                    | Sum.inl k => Sum.inl (Fin.cast hl₁.symm k.succ)
                    | Sum.inr k => Sum.inr (Fin.cast hl₂.symm k))
                  (Fin.cases (0 : Fin (rest.length + 1))
                    (fun k' => (e.symm (Sum.inl k')).succ) m)) =
                  Sum.inl (Fin.cast hl₁.symm m) := by
              intro m
              refine Fin.cases ?_ ?_ m
              · simp
              · intro k'
                simp [Equiv.apply_symm_apply]
            simpa using hinv (Fin.cast hl₁ k)
          | inr k =>
            simp [Equiv.apply_symm_apply] }
    else
      have hPaF : P a = false := Bool.eq_false_iff.mpr hPa
      have hl₁ : ((a :: rest).filter P).length = (rest.filter P).length := by
        simp [List.filter_cons, hPaF]
      have hl₂ : ((a :: rest).filter fun x => !P x).length =
          (rest.filter fun x => !P x).length + 1 := by
        simp [List.filter_cons, hPaF]
      { toFun := fun i =>
          Fin.cases
            (Sum.inr (Fin.cast hl₂.symm 0))
            (fun j => match e j with
              | Sum.inl k => Sum.inl (Fin.cast hl₁.symm k)
              | Sum.inr k => Sum.inr (Fin.cast hl₂.symm k.succ))
            i
        invFun := fun
          | Sum.inl k =>
            (e.symm (Sum.inl (Fin.cast hl₁ k))).succ
          | Sum.inr k =>
            Fin.cases 0 (fun k' => (e.symm (Sum.inr k')).succ) (Fin.cast hl₂ k)
        left_inv := fun i => by
          refine Fin.cases ?_ ?_ i
          · simp
          · intro j
            simp only [Fin.cases_succ]
            cases he : e j with
            | inl k => simp [← he]
            | inr k => simp [← he]
        right_inv := fun x => by
          cases x with
          | inl k =>
            simp [Equiv.apply_symm_apply]
          | inr k =>
            have hinv : ∀ m : Fin ((rest.filter fun x => !P x).length + 1),
                (Fin.cases (Sum.inr (Fin.cast hl₂.symm 0))
                  (fun j => match e j with
                    | Sum.inl k => Sum.inl (Fin.cast hl₁.symm k)
                    | Sum.inr k => Sum.inr (Fin.cast hl₂.symm k.succ))
                  (Fin.cases (0 : Fin (rest.length + 1))
                    (fun k' => (e.symm (Sum.inr k')).succ) m)) =
                  Sum.inr (Fin.cast hl₂.symm m) := by
              intro m
              refine Fin.cases ?_ ?_ m
              · simp
              · intro k'
                simp [Equiv.apply_symm_apply]
            simpa using hinv (Fin.cast hl₂ k) }

private lemma splitEquiv_symm_get {α : Type*} (c : List α) (P : α → Bool) :
    (∀ j : Fin (c.filter P).length,
      c.get ((splitEquiv c P).symm (Sum.inl j)) = (c.filter P).get j) ∧
    (∀ k : Fin (c.filter fun a => !P a).length,
      c.get ((splitEquiv c P).symm (Sum.inr k)) = (c.filter fun a => !P a).get k) := by
  induction c with
  | nil => exact ⟨fun j => Fin.elim0 j, fun k => Fin.elim0 k⟩
  | cons a rest ih =>
    cases hPa : P a with
    | true =>
      have hl₁ : ((a :: rest).filter P).length = (rest.filter P).length + 1 := by
        simp [List.filter_cons, hPa]
      simp only [splitEquiv, hPa, ↓reduceDIte]
      constructor
      · intro j
        have hstep : ∀ (m : Fin ((rest.filter P).length + 1)),
            (a :: rest).get (Fin.cases (0 : Fin (rest.length + 1))
              (fun k' => ((splitEquiv rest P).symm (Sum.inl k')).succ) m) =
              ((a :: rest).filter P).get (Fin.cast hl₁.symm m) := by
          intro m
          refine Fin.cases ?_ ?_ m
          · simp [List.filter_cons, hPa]
          · intro k'
            simp only [Fin.cases_succ, List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ,
              Fin.val_cast]
            have h1 := ih.1 k'
            simp only [List.get_eq_getElem] at h1
            rw [h1]
            simp [List.filter_cons, hPa]
        simpa using hstep (Fin.cast hl₁ j)
      · intro k
        simp only [Equiv.coe_fn_symm_mk, List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ]
        have h1 := ih.2 (Fin.cast (by simp [List.filter_cons, hPa]) k)
        simp only [List.get_eq_getElem, Fin.val_cast] at h1
        rw [h1]
        simp [List.filter_cons, hPa]
    | false =>
      have hl₂ : ((a :: rest).filter fun x => !P x).length =
          (rest.filter fun x => !P x).length + 1 := by
        simp [List.filter_cons, hPa]
      simp only [splitEquiv, hPa, Bool.false_eq_true, ↓reduceDIte]
      constructor
      · intro j
        simp only [Equiv.coe_fn_symm_mk, List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ]
        have h1 := ih.1 (Fin.cast (by simp [List.filter_cons, hPa]) j)
        simp only [List.get_eq_getElem, Fin.val_cast] at h1
        rw [h1]
        simp [List.filter_cons, hPa]
      · intro k
        have hstep : ∀ (m : Fin ((rest.filter fun x => !P x).length + 1)),
            (a :: rest).get (Fin.cases (0 : Fin (rest.length + 1))
              (fun k' => ((splitEquiv rest P).symm (Sum.inr k')).succ) m) =
              ((a :: rest).filter fun x => !P x).get (Fin.cast hl₂.symm m) := by
          intro m
          refine Fin.cases ?_ ?_ m
          · simp [List.filter_cons, hPa]
          · intro k'
            simp only [Fin.cases_succ, List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ,
              Fin.val_cast]
            have h1 := ih.2 k'
            simp only [List.get_eq_getElem] at h1
            rw [h1]
            simp [List.filter_cons, hPa]
        simpa using hstep (Fin.cast hl₂ k)

private lemma find?_flatMap_eq_of_unique {α β : Type*} (l : List α) (f : α → List β)
    (Q : β → Bool) (hnd : l.Nodup) {a : α} (ha : a ∈ l)
    (hother : ∀ b ∈ l, b ≠ a → ∀ x ∈ f b, Q x = false) :
    (l.flatMap f).find? Q = (f a).find? Q := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    obtain ⟨hbn, hlnd⟩ := List.nodup_cons.mp hnd
    rw [List.flatMap_cons, List.find?_append]
    rcases List.mem_cons.mp ha with rfl | ha'
    · cases hf : (f a).find? Q with
      | some x => rfl
      | none =>
        rw [Option.none_or]
        apply List.find?_eq_none.mpr
        intro x hx
        obtain ⟨c, hc, hxc⟩ := List.mem_flatMap.mp hx
        have hca : c ≠ a := fun h => hbn (h ▸ hc)
        simp [hother c (List.mem_cons_of_mem _ hc) hca x hxc]
    · have hba : b ≠ a := fun h => hbn (h ▸ ha')
      have hfb : (f b).find? Q = none :=
        List.find?_eq_none.mpr fun x hx => by simp [hother b List.mem_cons_self hba x hx]
      rw [hfb, Option.none_or]
      exact ih hlnd ha' fun c hc hca => hother c (List.mem_cons_of_mem _ hc) hca

private lemma mem_rowsOf_iff {ι : Type*} {π : ι → IRec2 d} {R : Finset ι} {x : RowX d} :
    x ∈ rowsOf π R ↔ ∃ i ∈ R, x ∈ (π i).rx := by
  unfold rowsOf
  simp only [List.mem_flatMap, Finset.mem_toList]

private lemma lookupR_rowsOf_of_mem {ι : Type*} {π : ι → IRec2 d} {R : Finset ι}
    (h1 : ∀ i ∈ R, (π i).rids.Nodup)
    (h2 : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → Disjoint (π i).rids.toFinset (π j).rids.toFinset)
    {i : ι} (hi : i ∈ R) {x : RowX d} (hx : x ∈ (π i).rx) :
    lookupR (rowsOf π R) x.rid = some x :=
  SC.Phi.lookupR_of_mem (SC.Phi.rowsOf_nodup h1 h2) (mem_rowsOf_iff.mpr ⟨i, hi, hx⟩)

private lemma lookupR_rowsOf_none {ι : Type*} {π : ι → IRec2 d} {R : Finset ι} {r : ℕ}
    (h : ∀ i ∈ R, r ∉ (π i).rids) :
    lookupR (rowsOf π R) r = none := by
  apply List.find?_eq_none.mpr
  intro x hx
  obtain ⟨i, hi, hxi⟩ := mem_rowsOf_iff.mp hx
  simp only [decide_eq_true_eq]
  intro heq
  exact h i hi (List.mem_map.mpr ⟨x, hxi, heq⟩)

private lemma firstOfWord_rowsOf_of_mem {ι : Type*} {π : ι → IRec2 d} {R : Finset ι}
    (hw : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → Disjoint (π i).words (π j).words)
    {i : ι} (hi : i ∈ R) {w : ℕ} (hwi : w ∈ (π i).words) :
    firstOfWord (rowsOf π R) w = firstOfWord (π i).rx w := by
  unfold firstOfWord rowsOf
  refine find?_flatMap_eq_of_unique R.toList (fun j => (π j).rx) (fun x => decide (x.wd = w))
    (Finset.nodup_toList R) (Finset.mem_toList.mpr hi) fun j hj hji x hx => ?_
  have hjR := Finset.mem_toList.mp hj
  simp only [decide_eq_false_iff_not]
  intro heq
  exact disjoint_left.mp (hw i hi j hjR hji.symm) hwi
    (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, heq⟩))

private lemma firstOfWord_rowsOf_none {ι : Type*} {π : ι → IRec2 d} {R : Finset ι} {w : ℕ}
    (h : ∀ i ∈ R, w ∉ (π i).words) :
    firstOfWord (rowsOf π R) w = none := by
  apply List.find?_eq_none.mpr
  intro x hx
  obtain ⟨i, hi, hxi⟩ := mem_rowsOf_iff.mp hx
  simp only [decide_eq_true_eq]
  intro heq
  exact h i hi (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hxi, heq⟩))

private lemma convRows_side {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {π₁ : ι₁ → IRec2 d} {π₂ : ι₂ → IRec2 d}
    (hr1 : ∀ i, (π₁ i).rids.Nodup) (hr2 : ∀ i, (π₂ i).rids.Nodup)
    (hd1 : ∀ i j, i ≠ j → Disjoint (π₁ i).rids.toFinset (π₁ j).rids.toFinset)
    (hd2 : ∀ i j, i ≠ j → Disjoint (π₂ i).rids.toFinset (π₂ j).rids.toFinset)
    (hd12 : ∀ i j, Disjoint (π₁ i).rids.toFinset (π₂ j).rids.toFinset)
    (hw1 : ∀ i j, i ≠ j → Disjoint (π₁ i).words (π₁ j).words)
    (hw2 : ∀ i j, i ≠ j → Disjoint (π₂ i).words (π₂ j).words)
    (hw12 : ∀ i j, Disjoint (π₁ i).words (π₂ j).words)
    (hrcv1 : ∀ i, ∀ x ∈ (π₁ i).rx, ∀ r', x.rcv = some r' → ∃ j, r' ∈ (π₁ j).rids)
    (hconv : ConvRows (rowsOf (Sum.elim π₁ π₂) univ)) :
    ConvRows (rowsOf π₁ univ) := by
  set π := Sum.elim π₁ π₂
  set rs := rowsOf π univ
  set rs₁ := rowsOf π₁ univ
  have hr : ∀ i ∈ (univ : Finset (ι₁ ⊕ ι₂)), (π i).rids.Nodup := by
    rintro (i | j) _; exact hr1 i; exact hr2 j
  have hd : ∀ i ∈ (univ : Finset (ι₁ ⊕ ι₂)), ∀ j ∈ (univ : Finset (ι₁ ⊕ ι₂)),
      i ≠ j → Disjoint (π i).rids.toFinset (π j).rids.toFinset := by
    rintro (i | i) _ (j | j) _ hne
    · exact hd1 i j (fun h => hne (congrArg Sum.inl h))
    · exact hd12 i j
    · exact (hd12 j i).symm
    · exact hd2 i j (fun h => hne (congrArg Sum.inr h))
  have hw : ∀ i ∈ (univ : Finset (ι₁ ⊕ ι₂)), ∀ j ∈ (univ : Finset (ι₁ ⊕ ι₂)),
      i ≠ j → Disjoint (π i).words (π j).words := by
    rintro (i | i) _ (j | j) _ hne
    · exact hw1 i j (fun h => hne (congrArg Sum.inl h))
    · exact hw12 i j
    · exact (hw12 j i).symm
    · exact hw2 i j (fun h => hne (congrArg Sum.inr h))
  have hlook₁ : ∀ (i : ι₁) (x : RowX d), x ∈ (π₁ i).rx →
      lookupR rs x.rid = some x ∧ lookupR rs₁ x.rid = some x := fun i x hx =>
    ⟨lookupR_rowsOf_of_mem hr hd (mem_univ (Sum.inl i)) hx,
      lookupR_rowsOf_of_mem (fun k _ => hr1 k) (fun a _ b _ => hd1 a b) (mem_univ i) hx⟩
  have hlook_eq₁ : ∀ r : ℕ, (∃ j : ι₁, r ∈ (π₁ j).rids) → lookupR rs r = lookupR rs₁ r := by
    rintro r ⟨j, hj⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hj
    rw [(hlook₁ j x hx).1, (hlook₁ j x hx).2]
  have hfow_eq₁ : ∀ (j : ι₁) (w : ℕ), w ∈ (π₁ j).words →
      firstOfWord rs w = firstOfWord rs₁ w := fun j w hwj => by
    rw [firstOfWord_rowsOf_of_mem hw (mem_univ (Sum.inl j)) hwj,
      firstOfWord_rowsOf_of_mem (fun a _ b _ => hw1 a b) (mem_univ j) hwj]
    rfl
  have hout_some : ∀ {a : ℕ ⊕ ℕ} {o : Probe2A2.Out (ℕ ⊕ ℕ) ℕ ℕ},
      o ≠ .none → (arrowView rs₁).out a = o →
      ∃ r x, a = .inl r ∧ lookupR rs₁ r = some x ∧ outOf x = o := by
    intro a o hne hout
    cases a with
    | inr w => exact absurd hout.symm hne
    | inl r =>
      simp only [arrowView] at hout
      cases hl : lookupR rs₁ r with
      | none => simp [hl] at hout; exact absurd hout.symm hne
      | some x => simp [hl] at hout; exact ⟨r, x, rfl, hl, hout⟩
  have hrcv_of : ∀ {x : RowX d} {b : ℕ ⊕ ℕ},
      ((∃ t, outOf x = .demand t b) ∨ outOf x = .matrix b) →
      ∃ r', b = .inl r' ∧ x.rcv = some r' := by
    intro x b h
    unfold outOf at h
    cases hx : x.out <;> cases hr' : x.rcv <;> simp [hx, hr'] at h
    · rcases h with ⟨_, rfl⟩; exact ⟨_, rfl, rfl⟩
    · rcases h with ⟨_, rfl⟩; exact ⟨_, rfl, rfl⟩
    · subst h; exact ⟨_, rfl, rfl⟩
  have hmem_lookup : ∀ {r : ℕ} {x : RowX d},
      lookupR rs₁ r = some x → x ∈ rs₁ ∧ x.rid = r := fun hl =>
    ⟨List.mem_of_find?_eq_some hl, by simpa using List.find?_some hl⟩
  obtain ⟨hc2, hland, hc3, hc4, hcopy⟩ := hconv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a s b hout
    obtain ⟨r, x, rfl, hl, ho⟩ := hout_some (by simp) hout
    obtain ⟨i, _, hxi⟩ := mem_rowsOf_iff.mp (hmem_lookup hl).1
    have hl' : lookupR rs r = some x := (hmem_lookup hl).2 ▸ (hlook₁ i x hxi).1
    have hres := hc2 (.inl r) s b (by simp [arrowView, hl', ho])
    simpa [arrowView, viewWord, hl, hl'] using hres
  · intro a s b hout
    obtain ⟨r, x, rfl, hl, ho⟩ := hout_some (by simp) hout
    obtain ⟨i, _, hxi⟩ := mem_rowsOf_iff.mp (hmem_lookup hl).1
    have hl' : lookupR rs r = some x := (hmem_lookup hl).2 ▸ (hlook₁ i x hxi).1
    obtain ⟨r', rfl, hrc⟩ := hrcv_of (Or.inl ⟨_, ho⟩)
    have hres := hland (.inl r) s (.inl r') (by simp [arrowView, hl', ho])
    have hleq := hlook_eq₁ r' (hrcv1 i x hxi r' hrc)
    simpa [arrowView, viewWord, hleq] using hres
  · intro a w b hout
    obtain ⟨r, x, rfl, hl, ho⟩ := hout_some (by simp) hout
    obtain ⟨i, _, hxi⟩ := mem_rowsOf_iff.mp (hmem_lookup hl).1
    have hl' : lookupR rs r = some x := (hmem_lookup hl).2 ▸ (hlook₁ i x hxi).1
    obtain ⟨r', rfl, hrc⟩ := hrcv_of (Or.inl ⟨_, ho⟩)
    have hres := hc3 (.inl r) w (.inl r') (by simp [arrowView, hl', ho])
    obtain ⟨j, hjr⟩ := hrcv1 i x hxi r' hrc
    simp only [arrowView] at hres ⊢
    cases hf : firstOfWord rs w with
    | none => simp [hf] at hres
    | some y =>
      simp only [hf, Sum.inl.injEq] at hres
      obtain ⟨k, _, hyk⟩ := mem_rowsOf_iff.mp (List.mem_of_find?_eq_some hf)
      have hyw : y.wd = w := by simpa using List.find?_some hf
      have hk_eq : k = Sum.inl j := by
        by_contra hne
        exact disjoint_left.mp (hd k (mem_univ _) (Sum.inl j) (mem_univ _) hne)
          (List.mem_toFinset.mpr (List.mem_map.mpr ⟨y, hyk, hres.symm⟩))
          (List.mem_toFinset.mpr hjr)
      subst hk_eq
      have hwj : w ∈ (π₁ j).words := List.mem_toFinset.mpr (List.mem_map.mpr ⟨y, hyk, hyw⟩)
      rw [← hfow_eq₁ j w hwj, hf, hres]
  · intro a b hout
    obtain ⟨r, x, rfl, hl, ho⟩ := hout_some (by simp) hout
    obtain ⟨i, _, hxi⟩ := mem_rowsOf_iff.mp (hmem_lookup hl).1
    have hl' : lookupR rs r = some x := (hmem_lookup hl).2 ▸ (hlook₁ i x hxi).1
    obtain ⟨r', rfl, hrc⟩ := hrcv_of (Or.inr ho)
    have hres := hc4 (.inl r) (.inl r') (by simp [arrowView, hl', ho])
    have hleq := hlook_eq₁ r' (hrcv1 i x hxi r' hrc)
    simpa [arrowView, viewWord, hl, hl', hleq] using hres
  · intro a b hedge
    rcases hedge with ⟨t, hout⟩ | hout
    · obtain ⟨r, x, rfl, hl, ho⟩ := hout_some (by simp) hout
      obtain ⟨i, _, hxi⟩ := mem_rowsOf_iff.mp (hmem_lookup hl).1
      have hl' : lookupR rs r = some x := (hmem_lookup hl).2 ▸ (hlook₁ i x hxi).1
      obtain ⟨r', rfl, hrc⟩ := hrcv_of (Or.inl ⟨t, ho⟩)
      have hres := hcopy (.inl r) (.inl r') (Or.inl ⟨t, by simp [arrowView, hl', ho]⟩)
      have hleq := hlook_eq₁ r' (hrcv1 i x hxi r' hrc)
      simpa [arrowView, hl, hl', hleq] using hres
    · obtain ⟨r, x, rfl, hl, ho⟩ := hout_some (by simp) hout
      obtain ⟨i, _, hxi⟩ := mem_rowsOf_iff.mp (hmem_lookup hl).1
      have hl' : lookupR rs r = some x := (hmem_lookup hl).2 ▸ (hlook₁ i x hxi).1
      obtain ⟨r', rfl, hrc⟩ := hrcv_of (Or.inr ho)
      have hres := hcopy (.inl r) (.inl r') (Or.inr (by simp [arrowView, hl', ho]))
      have hleq := hlook_eq₁ r' (hrcv1 i x hxi r' hrc)
      simpa [arrowView, hl, hl', hleq] using hres

private lemma convRows_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι ≃ ι') {π : ι → IRec2 d} {π' : ι' → IRec2 d}
    (heq : ∀ i, π i = π' (e i))
    (hr : ∀ i, (π i).rids.Nodup)
    (hd : ∀ i j, i ≠ j → Disjoint (π i).rids.toFinset (π j).rids.toFinset)
    (hw : ∀ i j, i ≠ j → Disjoint (π i).words (π j).words) :
    ConvRows (rowsOf π univ) ↔ ConvRows (rowsOf π' univ) := by
  have hr' : ∀ i', (π' i').rids.Nodup := fun i' => by
    have := heq (e.symm i'); simp only [Equiv.apply_symm_apply] at this; rw [← this]; exact hr _
  have hd' : ∀ i' j', i' ≠ j' → Disjoint (π' i').rids.toFinset (π' j').rids.toFinset :=
    fun i' j' hne => by
      have h1 := heq (e.symm i'); have h2 := heq (e.symm j')
      simp only [Equiv.apply_symm_apply] at h1 h2
      rw [← h1, ← h2]
      exact hd _ _ fun h => hne (e.symm.injective h)
  have hw' : ∀ i' j', i' ≠ j' → Disjoint (π' i').words (π' j').words := fun i' j' hne => by
    have h1 := heq (e.symm i'); have h2 := heq (e.symm j')
    simp only [Equiv.apply_symm_apply] at h1 h2
    rw [← h1, ← h2]
    exact hw _ _ fun h => hne (e.symm.injective h)
  have hlook : ∀ r : ℕ, lookupR (rowsOf π univ) r = lookupR (rowsOf π' univ) r := by
    intro r
    by_cases hex : ∃ i : ι, r ∈ (π i).rids
    · obtain ⟨i, hi⟩ := hex
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
      rw [lookupR_rowsOf_of_mem (fun k _ => hr k) (fun a _ b _ => hd a b) (mem_univ i) hx,
        lookupR_rowsOf_of_mem (fun k _ => hr' k) (fun a _ b _ => hd' a b) (mem_univ (e i))
          (heq i ▸ hx)]
    · push_neg at hex
      rw [lookupR_rowsOf_none (fun i _ => hex i),
        lookupR_rowsOf_none fun i' _ => by
          have h1 := heq (e.symm i'); simp only [Equiv.apply_symm_apply] at h1
          rw [← h1]; exact hex _]
  have hfow : ∀ w : ℕ, firstOfWord (rowsOf π univ) w = firstOfWord (rowsOf π' univ) w := by
    intro w
    by_cases hex : ∃ i : ι, w ∈ (π i).words
    · obtain ⟨i, hi⟩ := hex
      rw [firstOfWord_rowsOf_of_mem (fun a _ b _ => hw a b) (mem_univ i) hi,
        firstOfWord_rowsOf_of_mem (fun a _ b _ => hw' a b) (mem_univ (e i)) (heq i ▸ hi), heq i]
    · push_neg at hex
      rw [firstOfWord_rowsOf_none (fun i _ => hex i),
        firstOfWord_rowsOf_none fun i' _ => by
          have h1 := heq (e.symm i'); simp only [Equiv.apply_symm_apply] at h1
          rw [← h1]; exact hex _]
  have hav : arrowView (rowsOf π univ) = arrowView (rowsOf π' univ) := by
    unfold arrowView viewWord
    simp only [hlook, hfow]
  simp only [ConvRows, hav]

/-- `ConvRows` splits and recombines across any partition of a finite record family with pairwise
disjoint `rids`, pairwise disjoint `words`, and no cross-`rcv` arrows. -/
theorem convRows_split_iff {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {π₁ : ι₁ → IRec2 d} {π₂ : ι₂ → IRec2 d}
    (hr1 : ∀ i, (π₁ i).rids.Nodup) (hr2 : ∀ i, (π₂ i).rids.Nodup)
    (hd1 : ∀ i j, i ≠ j → Disjoint (π₁ i).rids.toFinset (π₁ j).rids.toFinset)
    (hd2 : ∀ i j, i ≠ j → Disjoint (π₂ i).rids.toFinset (π₂ j).rids.toFinset)
    (hd12 : ∀ i j, Disjoint (π₁ i).rids.toFinset (π₂ j).rids.toFinset)
    (hw1 : ∀ i j, i ≠ j → Disjoint (π₁ i).words (π₁ j).words)
    (hw2 : ∀ i j, i ≠ j → Disjoint (π₂ i).words (π₂ j).words)
    (hw12 : ∀ i j, Disjoint (π₁ i).words (π₂ j).words)
    (hrcv1 : ∀ i, ∀ x ∈ (π₁ i).rx, ∀ r', x.rcv = some r' → ∃ j, r' ∈ (π₁ j).rids)
    (hrcv2 : ∀ i, ∀ x ∈ (π₂ i).rx, ∀ r', x.rcv = some r' → ∃ j, r' ∈ (π₂ j).rids) :
    ConvRows (rowsOf (Sum.elim π₁ π₂) univ) ↔
      ConvRows (rowsOf π₁ univ) ∧ ConvRows (rowsOf π₂ univ) := by
  set π := Sum.elim π₁ π₂
  set rs := rowsOf π univ
  set rs₁ := rowsOf π₁ univ
  set rs₂ := rowsOf π₂ univ
  have hr : ∀ i ∈ (univ : Finset (ι₁ ⊕ ι₂)), (π i).rids.Nodup := by
    rintro (i | j) _; exact hr1 i; exact hr2 j
  have hd : ∀ i ∈ (univ : Finset (ι₁ ⊕ ι₂)), ∀ j ∈ (univ : Finset (ι₁ ⊕ ι₂)),
      i ≠ j → Disjoint (π i).rids.toFinset (π j).rids.toFinset := by
    rintro (i | i) _ (j | j) _ hne
    · exact hd1 i j (fun h => hne (congrArg Sum.inl h))
    · exact hd12 i j
    · exact (hd12 j i).symm
    · exact hd2 i j (fun h => hne (congrArg Sum.inr h))
  have hw : ∀ i ∈ (univ : Finset (ι₁ ⊕ ι₂)), ∀ j ∈ (univ : Finset (ι₁ ⊕ ι₂)),
      i ≠ j → Disjoint (π i).words (π j).words := by
    rintro (i | i) _ (j | j) _ hne
    · exact hw1 i j (fun h => hne (congrArg Sum.inl h))
    · exact hw12 i j
    · exact (hw12 j i).symm
    · exact hw2 i j (fun h => hne (congrArg Sum.inr h))
  constructor
  · intro hconv
    refine ⟨convRows_side hr1 hr2 hd1 hd2 hd12 hw1 hw2 hw12 hrcv1 hconv, ?_⟩
    have hswap : ConvRows (rowsOf (Sum.elim π₂ π₁) univ) :=
      (convRows_equiv (Equiv.sumComm ι₁ ι₂) (fun x => by cases x <;> rfl)
        (fun i => hr i (mem_univ _)) (fun i j => hd i (mem_univ _) j (mem_univ _))
        (fun i j => hw i (mem_univ _) j (mem_univ _))).mp hconv
    exact convRows_side hr2 hr1 hd2 hd1 (fun i j => (hd12 j i).symm)
      hw2 hw1 (fun i j => (hw12 j i).symm) hrcv2 hswap
  · rintro ⟨⟨hc2₁, hland₁, hc3₁, hc4₁, hcopy₁⟩, ⟨hc2₂, hland₂, hc3₂, hc4₂, hcopy₂⟩⟩
    have hlook₁ : ∀ (i : ι₁) (x : RowX d), x ∈ (π₁ i).rx →
        lookupR rs x.rid = some x ∧ lookupR rs₁ x.rid = some x := fun i x hx =>
      ⟨lookupR_rowsOf_of_mem hr hd (mem_univ (Sum.inl i)) hx,
        lookupR_rowsOf_of_mem (fun k _ => hr1 k) (fun a _ b _ => hd1 a b) (mem_univ i) hx⟩
    have hlook₂ : ∀ (i : ι₂) (x : RowX d), x ∈ (π₂ i).rx →
        lookupR rs x.rid = some x ∧ lookupR rs₂ x.rid = some x := fun i x hx =>
      ⟨lookupR_rowsOf_of_mem hr hd (mem_univ (Sum.inr i)) hx,
        lookupR_rowsOf_of_mem (fun k _ => hr2 k) (fun a _ b _ => hd2 a b) (mem_univ i) hx⟩
    have hlook_eq₁ : ∀ r : ℕ, (∃ j : ι₁, r ∈ (π₁ j).rids) → lookupR rs r = lookupR rs₁ r := by
      rintro r ⟨j, hj⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hj
      rw [(hlook₁ j x hx).1, (hlook₁ j x hx).2]
    have hlook_eq₂ : ∀ r : ℕ, (∃ j : ι₂, r ∈ (π₂ j).rids) → lookupR rs r = lookupR rs₂ r := by
      rintro r ⟨j, hj⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hj
      rw [(hlook₂ j x hx).1, (hlook₂ j x hx).2]
    have hfow_eq₁ : ∀ (j : ι₁) (w : ℕ), w ∈ (π₁ j).words →
        firstOfWord rs w = firstOfWord rs₁ w := fun j w hwj => by
      rw [firstOfWord_rowsOf_of_mem hw (mem_univ (Sum.inl j)) hwj,
        firstOfWord_rowsOf_of_mem (fun a _ b _ => hw1 a b) (mem_univ j) hwj]
      rfl
    have hfow_eq₂ : ∀ (j : ι₂) (w : ℕ), w ∈ (π₂ j).words →
        firstOfWord rs w = firstOfWord rs₂ w := fun j w hwj => by
      rw [firstOfWord_rowsOf_of_mem hw (mem_univ (Sum.inr j)) hwj,
        firstOfWord_rowsOf_of_mem (fun a _ b _ => hw2 a b) (mem_univ j) hwj]
      rfl
    have hout_some : ∀ {a : ℕ ⊕ ℕ} {o : Probe2A2.Out (ℕ ⊕ ℕ) ℕ ℕ},
        o ≠ .none → (arrowView rs).out a = o →
        ∃ r x, a = .inl r ∧ lookupR rs r = some x ∧ outOf x = o := by
      intro a o hne hout
      cases a with
      | inr w => exact absurd hout.symm hne
      | inl r =>
        simp only [arrowView] at hout
        cases hl : lookupR rs r with
        | none => simp [hl] at hout; exact absurd hout.symm hne
        | some x => simp [hl] at hout; exact ⟨r, x, rfl, hl, hout⟩
    have hrcv_of : ∀ {x : RowX d} {b : ℕ ⊕ ℕ},
        ((∃ t, outOf x = .demand t b) ∨ outOf x = .matrix b) →
        ∃ r', b = .inl r' ∧ x.rcv = some r' := by
      intro x b h
      unfold outOf at h
      cases hx : x.out <;> cases hr' : x.rcv <;> simp [hx, hr'] at h
      · rcases h with ⟨_, rfl⟩; exact ⟨_, rfl, rfl⟩
      · rcases h with ⟨_, rfl⟩; exact ⟨_, rfl, rfl⟩
      · subst h; exact ⟨_, rfl, rfl⟩
    have hmem_lookup : ∀ {r : ℕ} {x : RowX d},
        lookupR rs r = some x → x ∈ rs ∧ x.rid = r := fun hl =>
      ⟨List.mem_of_find?_eq_some hl, by simpa using List.find?_some hl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a s b hout
      obtain ⟨r, x, rfl, hl, ho⟩ := hout_some (by simp) hout
      obtain ⟨k, _, hxk⟩ := mem_rowsOf_iff.mp (hmem_lookup hl).1
      cases k with
      | inl i =>
        have hl₁ : lookupR rs₁ r = some x := (hmem_lookup hl).2 ▸ (hlook₁ i x hxk).2
        have hres := hc2₁ (.inl r) s b (by simp [arrowView, hl₁, ho])
        simpa [arrowView, viewWord, hl, hl₁] using hres
      | inr i =>
        have hl₂ : lookupR rs₂ r = some x := (hmem_lookup hl).2 ▸ (hlook₂ i x hxk).2
        have hres := hc2₂ (.inl r) s b (by simp [arrowView, hl₂, ho])
        simpa [arrowView, viewWord, hl, hl₂] using hres
    · intro a s b hout
      obtain ⟨r, x, rfl, hl, ho⟩ := hout_some (by simp) hout
      obtain ⟨k, _, hxk⟩ := mem_rowsOf_iff.mp (hmem_lookup hl).1
      obtain ⟨r', rfl, hrc⟩ := hrcv_of (Or.inl ⟨_, ho⟩)
      cases k with
      | inl i =>
        have hl₁ : lookupR rs₁ r = some x := (hmem_lookup hl).2 ▸ (hlook₁ i x hxk).2
        have hres := hland₁ (.inl r) s (.inl r') (by simp [arrowView, hl₁, ho])
        have hleq := hlook_eq₁ r' (hrcv1 i x hxk r' hrc)
        simpa [arrowView, viewWord, hleq] using hres
      | inr i =>
        have hl₂ : lookupR rs₂ r = some x := (hmem_lookup hl).2 ▸ (hlook₂ i x hxk).2
        have hres := hland₂ (.inl r) s (.inl r') (by simp [arrowView, hl₂, ho])
        have hleq := hlook_eq₂ r' (hrcv2 i x hxk r' hrc)
        simpa [arrowView, viewWord, hleq] using hres
    · intro a w b hout
      obtain ⟨r, x, rfl, hl, ho⟩ := hout_some (by simp) hout
      obtain ⟨k, _, hxk⟩ := mem_rowsOf_iff.mp (hmem_lookup hl).1
      obtain ⟨r', rfl, hrc⟩ := hrcv_of (Or.inl ⟨_, ho⟩)
      cases k with
      | inl i =>
        have hl₁ : lookupR rs₁ r = some x := (hmem_lookup hl).2 ▸ (hlook₁ i x hxk).2
        have hres := hc3₁ (.inl r) w (.inl r') (by simp [arrowView, hl₁, ho])
        simp only [arrowView] at hres ⊢
        cases hf : firstOfWord rs₁ w with
        | none => simp [hf] at hres
        | some y =>
          simp only [hf, Sum.inl.injEq] at hres
          obtain ⟨j, _, hyj⟩ := mem_rowsOf_iff.mp (List.mem_of_find?_eq_some hf)
          have hyw : y.wd = w := by simpa using List.find?_some hf
          have hwj : w ∈ (π₁ j).words := List.mem_toFinset.mpr (List.mem_map.mpr ⟨y, hyj, hyw⟩)
          rw [hfow_eq₁ j w hwj, hf, hres]
      | inr i =>
        have hl₂ : lookupR rs₂ r = some x := (hmem_lookup hl).2 ▸ (hlook₂ i x hxk).2
        have hres := hc3₂ (.inl r) w (.inl r') (by simp [arrowView, hl₂, ho])
        simp only [arrowView] at hres ⊢
        cases hf : firstOfWord rs₂ w with
        | none => simp [hf] at hres
        | some y =>
          simp only [hf, Sum.inl.injEq] at hres
          obtain ⟨j, _, hyj⟩ := mem_rowsOf_iff.mp (List.mem_of_find?_eq_some hf)
          have hyw : y.wd = w := by simpa using List.find?_some hf
          have hwj : w ∈ (π₂ j).words := List.mem_toFinset.mpr (List.mem_map.mpr ⟨y, hyj, hyw⟩)
          rw [hfow_eq₂ j w hwj, hf, hres]
    · intro a b hout
      obtain ⟨r, x, rfl, hl, ho⟩ := hout_some (by simp) hout
      obtain ⟨k, _, hxk⟩ := mem_rowsOf_iff.mp (hmem_lookup hl).1
      obtain ⟨r', rfl, hrc⟩ := hrcv_of (Or.inr ho)
      cases k with
      | inl i =>
        have hl₁ : lookupR rs₁ r = some x := (hmem_lookup hl).2 ▸ (hlook₁ i x hxk).2
        have hres := hc4₁ (.inl r) (.inl r') (by simp [arrowView, hl₁, ho])
        have hleq := hlook_eq₁ r' (hrcv1 i x hxk r' hrc)
        simpa [arrowView, viewWord, hl, hl₁, hleq] using hres
      | inr i =>
        have hl₂ : lookupR rs₂ r = some x := (hmem_lookup hl).2 ▸ (hlook₂ i x hxk).2
        have hres := hc4₂ (.inl r) (.inl r') (by simp [arrowView, hl₂, ho])
        have hleq := hlook_eq₂ r' (hrcv2 i x hxk r' hrc)
        simpa [arrowView, viewWord, hl, hl₂, hleq] using hres
    · intro a b hedge
      rcases hedge with ⟨t, hout⟩ | hout
      · obtain ⟨r, x, rfl, hl, ho⟩ := hout_some (by simp) hout
        obtain ⟨k, _, hxk⟩ := mem_rowsOf_iff.mp (hmem_lookup hl).1
        obtain ⟨r', rfl, hrc⟩ := hrcv_of (Or.inl ⟨t, ho⟩)
        cases k with
        | inl i =>
          have hl₁ : lookupR rs₁ r = some x := (hmem_lookup hl).2 ▸ (hlook₁ i x hxk).2
          have hres := hcopy₁ (.inl r) (.inl r') (Or.inl ⟨t, by simp [arrowView, hl₁, ho]⟩)
          have hleq := hlook_eq₁ r' (hrcv1 i x hxk r' hrc)
          simpa [arrowView, hl, hl₁, hleq] using hres
        | inr i =>
          have hl₂ : lookupR rs₂ r = some x := (hmem_lookup hl).2 ▸ (hlook₂ i x hxk).2
          have hres := hcopy₂ (.inl r) (.inl r') (Or.inl ⟨t, by simp [arrowView, hl₂, ho]⟩)
          have hleq := hlook_eq₂ r' (hrcv2 i x hxk r' hrc)
          simpa [arrowView, hl, hl₂, hleq] using hres
      · obtain ⟨r, x, rfl, hl, ho⟩ := hout_some (by simp) hout
        obtain ⟨k, _, hxk⟩ := mem_rowsOf_iff.mp (hmem_lookup hl).1
        obtain ⟨r', rfl, hrc⟩ := hrcv_of (Or.inr ho)
        cases k with
        | inl i =>
          have hl₁ : lookupR rs₁ r = some x := (hmem_lookup hl).2 ▸ (hlook₁ i x hxk).2
          have hres := hcopy₁ (.inl r) (.inl r') (Or.inr (by simp [arrowView, hl₁, ho]))
          have hleq := hlook_eq₁ r' (hrcv1 i x hxk r' hrc)
          simpa [arrowView, hl, hl₁, hleq] using hres
        | inr i =>
          have hl₂ : lookupR rs₂ r = some x := (hmem_lookup hl).2 ▸ (hlook₂ i x hxk).2
          have hres := hcopy₂ (.inl r) (.inl r') (Or.inr (by simp [arrowView, hl₂, ho]))
          have hleq := hlook_eq₂ r' (hrcv2 i x hxk r' hrc)
          simpa [arrowView, hl, hl₂, hleq] using hres

/-- Exact splitting and recombination of `D4.valid` across any `Fibre.footprint`-disjoint partition
with `InPad`. -/
theorem valid_split_iff {L : Plan d} {x : Instc d} {w : Word d x.t}
    (hg : 1 ≤ L.block.g) (c : List (Part d x.t)) (P : Part d x.t → Bool)
    (hdj : Disjoint (Fibre.footprint L (c.filter P)) (Fibre.footprint L (c.filter fun I => !P I)))
    (hIp : ∀ I ∈ c, InPad L I) :
    D4.valid L x w c ↔
      D4.valid L x w (c.filter P) ∧ D4.valid L x w (c.filter fun I => !P I) := by
  set c₁ := c.filter P
  set c₂ := c.filter fun I => !P I
  set e := splitEquiv c P
  have he_get := splitEquiv_symm_get c P
  have hpl_eq : ∀ i : Fin c.length,
      D4.placed c i = Sum.elim (D4.placed c₁) (D4.placed c₂) (e i) := by
    intro i
    cases h : e i with
    | inl j =>
      have hi : i = e.symm (Sum.inl j) := by rw [← h, Equiv.symm_apply_apply]
      rw [hi, D4.placed, he_get.1 j]; rfl
    | inr k =>
      have hi : i = e.symm (Sum.inr k) := by rw [← h, Equiv.symm_apply_apply]
      rw [hi, D4.placed, he_get.2 k]; rfl
  have hcross : (∀ I ∈ c, WF4 L.block x.t I.recd) →
      (∀ (j : Fin c₁.length) (k : Fin c₂.length),
        Disjoint ((D4.placed c₁ j).base.pad L.block.toV1)
          ((D4.placed c₂ k).base.pad L.block.toV1) ∧
        Disjoint (D4.placed c₂ k).base.marks (D4.placed c₁ j).base.forb ∧
        Disjoint (D4.placed c₁ j).base.marks (D4.placed c₂ k).base.forb ∧
        (D4.placed c₂ k).base.tmark ∉ (D4.placed c₁ j).base.tgts ∧
        (D4.placed c₁ j).base.tmark ∉ (D4.placed c₂ k).base.tgts ∧
        Disjoint (D4.placed c₁ j).rids.toFinset (D4.placed c₂ k).rids.toFinset ∧
        Disjoint (D4.placed c₁ j).words (D4.placed c₂ k).words ∧
        (D4.placed c₁ j).base.tmark ≠ (D4.placed c₂ k).base.tmark) := by
    intro hwf j k
    have hj1 : c₁.get j ∈ c₁ := List.get_mem _ _
    have hk2 : c₂.get k ∈ c₂ := List.get_mem _ _
    have hjc : c₁.get j ∈ c := (List.mem_filter.mp hj1).1
    have hkc : c₂.get k ∈ c := (List.mem_filter.mp hk2).1
    have hsd := sites_disjoint_of_footprint hdj hj1 hk2
    exact ⟨pad_disjoint_of_sites hg (hwf _ hjc) (hwf _ hkc) hsd,
      marks_disjoint_forb_of_sites (hwf _ hjc) (hIp _ hkc) hsd,
      marks_disjoint_forb_of_sites (hwf _ hkc) (hIp _ hjc) hsd.symm,
      tmark_notMem_tgts_of_sites (hwf _ hjc) (hIp _ hkc) hsd,
      tmark_notMem_tgts_of_sites (hwf _ hkc) (hIp _ hjc) hsd.symm,
      rids_disjoint_of_sites hg (hwf _ hjc) (hwf _ hkc) (hIp _ hjc) (hIp _ hkc) hsd,
      words_disjoint_of_sites hg (hwf _ hjc) (hwf _ hkc) (hIp _ hjc) (hIp _ hkc) hsd,
      tmark_ne_of_sites hg (hwf _ hjc) (hwf _ hkc) (hIp _ hjc) (hIp _ hkc) hsd⟩
  constructor
  · rintro ⟨hobs, hsn, ⟨hpad, hforb, hreq, htgt, hfilt, hnd, hdr, hdw, htm, hrcv, hwall, hconv⟩⟩
    have hcr := hcross fun I hI => (hobs I hI).1
    have hrcv1 : ∀ (j : Fin c₁.length), ∀ q ∈ (D4.placed c₁ j).base.rows.zip (D4.placed c₁ j).rx,
        ∀ (r' : ℕ), q.2.rcv = some r' →
        ∃ j' : Fin c₁.length, r' ∈ (D4.placed c₁ j').rids ∧
          q.1.tgt = some (D4.placed c₁ j').base.tmark := by
      intro j q hq r' hr'
      let i := e.symm (Sum.inl j)
      have hi : D4.placed c i = D4.placed c₁ j := by rw [D4.placed, he_get.1 j]; rfl
      obtain ⟨k, _, hkr, hkt⟩ := hrcv i (mem_univ _) q (hi.symm ▸ hq) r' hr'
      cases hk : e k with
      | inl j' =>
        have hke : D4.placed c k = D4.placed c₁ j' := by rw [hpl_eq k, hk]; rfl
        exact ⟨j', hke ▸ hkr, hke ▸ hkt⟩
      | inr k' =>
        have hke : D4.placed c k = D4.placed c₂ k' := by rw [hpl_eq k, hk]; rfl
        exfalso
        exact (hcr j k').2.2.2.1 (List.mem_toFinset.mpr
          (List.mem_filterMap.mpr ⟨q.1, (List.of_mem_zip hq).1, hke ▸ hkt⟩))
    have hrcv2 : ∀ (j : Fin c₂.length), ∀ q ∈ (D4.placed c₂ j).base.rows.zip (D4.placed c₂ j).rx,
        ∀ (r' : ℕ), q.2.rcv = some r' →
        ∃ j' : Fin c₂.length, r' ∈ (D4.placed c₂ j').rids ∧
          q.1.tgt = some (D4.placed c₂ j').base.tmark := by
      intro j q hq r' hr'
      let i := e.symm (Sum.inr j)
      have hi : D4.placed c i = D4.placed c₂ j := by rw [D4.placed, he_get.2 j]; rfl
      obtain ⟨k, _, hkr, hkt⟩ := hrcv i (mem_univ _) q (hi.symm ▸ hq) r' hr'
      cases hk : e k with
      | inr j' =>
        have hke : D4.placed c k = D4.placed c₂ j' := by rw [hpl_eq k, hk]; rfl
        exact ⟨j', hke ▸ hkr, hke ▸ hkt⟩
      | inl k' =>
        have hke : D4.placed c k = D4.placed c₁ k' := by rw [hpl_eq k, hk]; rfl
        exfalso
        exact (hcr k' j).2.2.2.2.1 (List.mem_toFinset.mpr
          (List.mem_filterMap.mpr ⟨q.1, (List.of_mem_zip hq).1, hke ▸ hkt⟩))
    have hrcv1_rx : ∀ (j : Fin c₁.length), ∀ rx ∈ (D4.placed c₁ j).rx, ∀ (r' : ℕ),
        rx.rcv = some r' → ∃ j', r' ∈ (D4.placed c₁ j').rids := by
      intro j rx hrx r' hr'
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hrx
      have hwfj := (hobs _ (List.mem_filter.mp (List.get_mem c₁ j)).1).1
      have hidx' : idx < (D4.placed c₁ j).base.rows.length := hwfj.1 ▸ hidx
      have hq : ((D4.placed c₁ j).base.rows[idx], (D4.placed c₁ j).rx[idx]) ∈
          (D4.placed c₁ j).base.rows.zip (D4.placed c₁ j).rx := by
        have := List.getElem_mem (l := (D4.placed c₁ j).base.rows.zip (D4.placed c₁ j).rx)
          (n := idx) (by simp [hidx, hidx'])
        simpa using this
      obtain ⟨j', hj', _⟩ := hrcv1 j _ hq r' hr'
      exact ⟨j', hj'⟩
    have hrcv2_rx : ∀ (j : Fin c₂.length), ∀ rx ∈ (D4.placed c₂ j).rx, ∀ (r' : ℕ),
        rx.rcv = some r' → ∃ j', r' ∈ (D4.placed c₂ j').rids := by
      intro j rx hrx r' hr'
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hrx
      have hwfj := (hobs _ (List.mem_filter.mp (List.get_mem c₂ j)).1).1
      have hidx' : idx < (D4.placed c₂ j).base.rows.length := hwfj.1 ▸ hidx
      have hq : ((D4.placed c₂ j).base.rows[idx], (D4.placed c₂ j).rx[idx]) ∈
          (D4.placed c₂ j).base.rows.zip (D4.placed c₂ j).rx := by
        have := List.getElem_mem (l := (D4.placed c₂ j).base.rows.zip (D4.placed c₂ j).rx)
          (n := idx) (by simp [hidx, hidx'])
        simpa using this
      obtain ⟨j', hj', _⟩ := hrcv2 j _ hq r' hr'
      exact ⟨j', hj'⟩
    have hconv_sum : ConvRows (rowsOf (Sum.elim (D4.placed c₁) (D4.placed c₂)) univ) :=
      (convRows_equiv e hpl_eq (fun i => hnd i (mem_univ _))
        (fun i j => hdr i (mem_univ _) j (mem_univ _))
        (fun i j => hdw i (mem_univ _) j (mem_univ _))).mp hconv
    have ⟨hconv₁, hconv₂⟩ := (convRows_split_iff
      (fun j => by have := hnd (e.symm (Sum.inl j)) (mem_univ _); rw [D4.placed, he_get.1 j] at this; exact this)
      (fun k => by have := hnd (e.symm (Sum.inr k)) (mem_univ _); rw [D4.placed, he_get.2 k] at this; exact this)
      (fun a b hab => by
        have := hdr (e.symm (Sum.inl a)) (mem_univ _) (e.symm (Sum.inl b)) (mem_univ _)
          (fun h => hab (Sum.inl.inj (e.symm.injective h)))
        rw [D4.placed, he_get.1 a, D4.placed, he_get.1 b] at this; exact this)
      (fun a b hab => by
        have := hdr (e.symm (Sum.inr a)) (mem_univ _) (e.symm (Sum.inr b)) (mem_univ _)
          (fun h => hab (Sum.inr.inj (e.symm.injective h)))
        rw [D4.placed, he_get.2 a, D4.placed, he_get.2 b] at this; exact this)
      (fun j k => (hcr j k).2.2.2.2.2.1)
      (fun a b hab => by
        have := hdw (e.symm (Sum.inl a)) (mem_univ _) (e.symm (Sum.inl b)) (mem_univ _)
          (fun h => hab (Sum.inl.inj (e.symm.injective h)))
        rw [D4.placed, he_get.1 a, D4.placed, he_get.1 b] at this; exact this)
      (fun a b hab => by
        have := hdw (e.symm (Sum.inr a)) (mem_univ _) (e.symm (Sum.inr b)) (mem_univ _)
          (fun h => hab (Sum.inr.inj (e.symm.injective h)))
        rw [D4.placed, he_get.2 a, D4.placed, he_get.2 b] at this; exact this)
      (fun j k => (hcr j k).2.2.2.2.2.2.1)
      hrcv1_rx hrcv2_rx).mp hconv_sum
    refine ⟨⟨fun I hI => hobs I (List.mem_filter.mp hI).1, ?_, ?_⟩,
      ⟨fun I hI => hobs I (List.mem_filter.mp hI).1, ?_, ?_⟩⟩
    · intro j _ q hq hqt
      have := hsn (e.symm (Sum.inl j)) (mem_univ _)
      rw [D4.placed, he_get.1 j] at this
      exact this q hq hqt
    · refine ⟨fun a _ b _ hab => ?_, fun a _ b _ => ?_, fun a _ => ?_, fun a _ t ht => ?_,
        fun a _ b _ hor => ?_, fun a _ => ?_, fun a _ b _ hab => ?_, fun a _ b _ hab => ?_,
        fun a _ b _ heq => ?_, fun a _ q hq r' hr' => ?_, fun a _ q hq b _ hqt => ?_, hconv₁⟩
      · have := hpad (e.symm (Sum.inl a)) (mem_univ _) (e.symm (Sum.inl b)) (mem_univ _)
          (fun h => hab (Sum.inl.inj (e.symm.injective h)))
        rw [D4.placed, he_get.1 a, D4.placed, he_get.1 b] at this; exact this
      · have := hforb (e.symm (Sum.inl a)) (mem_univ _) (e.symm (Sum.inl b)) (mem_univ _)
        rw [D4.placed, D4.placed, he_get.1 b, he_get.1 a] at this; exact this
      · have := hreq (e.symm (Sum.inl a)) (mem_univ _)
        rw [D4.placed, he_get.1 a] at this; exact this
      · have hi : D4.placed c (e.symm (Sum.inl a)) = D4.placed c₁ a := by
          rw [D4.placed, he_get.1 a]; rfl
        obtain ⟨k, _, hkt⟩ := htgt (e.symm (Sum.inl a)) (mem_univ _) t (hi.symm ▸ ht)
        cases hk : e k with
        | inl b =>
          have hke : D4.placed c k = D4.placed c₁ b := by rw [hpl_eq k, hk]; rfl
          exact ⟨b, mem_univ _, hke ▸ hkt⟩
        | inr b =>
          have hke : D4.placed c k = D4.placed c₂ b := by rw [hpl_eq k, hk]; rfl
          rw [hke] at hkt
          exfalso; exact (hcr a b).2.2.2.1 (hkt.symm ▸ ht)
      · have := hfilt (e.symm (Sum.inl a)) (mem_univ _) (e.symm (Sum.inl b)) (mem_univ _)
          (by rcases hor with rfl | h; exact Or.inl rfl; exact Or.inr (by rw [D4.placed, he_get.1 a, D4.placed, he_get.1 b]; exact h))
        rw [D4.placed, he_get.1 a, D4.placed, he_get.1 b] at this; exact this
      · have := hnd (e.symm (Sum.inl a)) (mem_univ _)
        rw [D4.placed, he_get.1 a] at this; exact this
      · have := hdr (e.symm (Sum.inl a)) (mem_univ _) (e.symm (Sum.inl b)) (mem_univ _)
          (fun h => hab (Sum.inl.inj (e.symm.injective h)))
        rw [D4.placed, he_get.1 a, D4.placed, he_get.1 b] at this; exact this
      · have := hdw (e.symm (Sum.inl a)) (mem_univ _) (e.symm (Sum.inl b)) (mem_univ _)
          (fun h => hab (Sum.inl.inj (e.symm.injective h)))
        rw [D4.placed, he_get.1 a, D4.placed, he_get.1 b] at this; exact this
      · have := htm (e.symm (Sum.inl a)) (mem_univ _) (e.symm (Sum.inl b)) (mem_univ _)
          (by rw [D4.placed, he_get.1 a, D4.placed, he_get.1 b]; exact heq)
        exact Sum.inl.inj (e.symm.injective this)
      · obtain ⟨b, hb1, hb2⟩ := hrcv1 a q hq r' hr'
        exact ⟨b, mem_univ _, hb1, hb2⟩
      · have := hwall (e.symm (Sum.inl a)) (mem_univ _) q
          (by rw [D4.placed, he_get.1 a]; exact hq) (e.symm (Sum.inl b)) (mem_univ _)
          (by rw [D4.placed, he_get.1 b]; exact hqt)
        rw [D4.placed, he_get.1 b] at this; exact this
    · intro j _ q hq hqt
      have := hsn (e.symm (Sum.inr j)) (mem_univ _)
      rw [D4.placed, he_get.2 j] at this
      exact this q hq hqt
    · refine ⟨fun a _ b _ hab => ?_, fun a _ b _ => ?_, fun a _ => ?_, fun a _ t ht => ?_,
        fun a _ b _ hor => ?_, fun a _ => ?_, fun a _ b _ hab => ?_, fun a _ b _ hab => ?_,
        fun a _ b _ heq => ?_, fun a _ q hq r' hr' => ?_, fun a _ q hq b _ hqt => ?_, hconv₂⟩
      · have := hpad (e.symm (Sum.inr a)) (mem_univ _) (e.symm (Sum.inr b)) (mem_univ _)
          (fun h => hab (Sum.inr.inj (e.symm.injective h)))
        rw [D4.placed, he_get.2 a, D4.placed, he_get.2 b] at this; exact this
      · have := hforb (e.symm (Sum.inr a)) (mem_univ _) (e.symm (Sum.inr b)) (mem_univ _)
        rw [D4.placed, D4.placed, he_get.2 b, he_get.2 a] at this; exact this
      · have := hreq (e.symm (Sum.inr a)) (mem_univ _)
        rw [D4.placed, he_get.2 a] at this; exact this
      · have hi : D4.placed c (e.symm (Sum.inr a)) = D4.placed c₂ a := by
          rw [D4.placed, he_get.2 a]; rfl
        obtain ⟨k, _, hkt⟩ := htgt (e.symm (Sum.inr a)) (mem_univ _) t (hi.symm ▸ ht)
        cases hk : e k with
        | inr b =>
          have hke : D4.placed c k = D4.placed c₂ b := by rw [hpl_eq k, hk]; rfl
          exact ⟨b, mem_univ _, hke ▸ hkt⟩
        | inl b =>
          have hke : D4.placed c k = D4.placed c₁ b := by rw [hpl_eq k, hk]; rfl
          rw [hke] at hkt
          exfalso; exact (hcr b a).2.2.2.2.1 (hkt.symm ▸ ht)
      · have := hfilt (e.symm (Sum.inr a)) (mem_univ _) (e.symm (Sum.inr b)) (mem_univ _)
          (by rcases hor with rfl | h; exact Or.inl rfl; exact Or.inr (by rw [D4.placed, he_get.2 a, D4.placed, he_get.2 b]; exact h))
        rw [D4.placed, he_get.2 a, D4.placed, he_get.2 b] at this; exact this
      · have := hnd (e.symm (Sum.inr a)) (mem_univ _)
        rw [D4.placed, he_get.2 a] at this; exact this
      · have := hdr (e.symm (Sum.inr a)) (mem_univ _) (e.symm (Sum.inr b)) (mem_univ _)
          (fun h => hab (Sum.inr.inj (e.symm.injective h)))
        rw [D4.placed, he_get.2 a, D4.placed, he_get.2 b] at this; exact this
      · have := hdw (e.symm (Sum.inr a)) (mem_univ _) (e.symm (Sum.inr b)) (mem_univ _)
          (fun h => hab (Sum.inr.inj (e.symm.injective h)))
        rw [D4.placed, he_get.2 a, D4.placed, he_get.2 b] at this; exact this
      · have := htm (e.symm (Sum.inr a)) (mem_univ _) (e.symm (Sum.inr b)) (mem_univ _)
          (by rw [D4.placed, he_get.2 a, D4.placed, he_get.2 b]; exact heq)
        exact Sum.inr.inj (e.symm.injective this)
      · obtain ⟨b, hb1, hb2⟩ := hrcv2 a q hq r' hr'
        exact ⟨b, mem_univ _, hb1, hb2⟩
      · have := hwall (e.symm (Sum.inr a)) (mem_univ _) q
          (by rw [D4.placed, he_get.2 a]; exact hq) (e.symm (Sum.inr b)) (mem_univ _)
          (by rw [D4.placed, he_get.2 b]; exact hqt)
        rw [D4.placed, he_get.2 b] at this; exact this
  · rintro ⟨⟨hobs₁, hsn₁, ⟨hpad₁, hforb₁, hreq₁, htgt₁, hfilt₁, hnd₁, hdr₁, hdw₁, htm₁, hrcv₁, hwall₁, hconv₁⟩⟩,
            ⟨hobs₂, hsn₂, ⟨hpad₂, hforb₂, hreq₂, htgt₂, hfilt₂, hnd₂, hdr₂, hdw₂, htm₂, hrcv₂, hwall₂, hconv₂⟩⟩⟩
    have hobs : ∀ I ∈ c, WF4 L.block x.t I.recd ∧ D4.obstacles L.block (permanents x.P w) I.recd := by
      intro I hI
      cases hPI : P I with
      | true => exact hobs₁ I (List.mem_filter.mpr ⟨hI, hPI⟩)
      | false => exact hobs₂ I (List.mem_filter.mpr ⟨hI, by simp [hPI]⟩)
    have hcr := hcross fun I hI => (hobs I hI).1
    have hrcv1_rx : ∀ (j : Fin c₁.length), ∀ rx ∈ (D4.placed c₁ j).rx, ∀ (r' : ℕ),
        rx.rcv = some r' → ∃ j', r' ∈ (D4.placed c₁ j').rids := by
      intro j rx hrx r' hr'
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hrx
      have hwfj := (hobs₁ _ (List.get_mem c₁ j)).1
      have hidx' : idx < (D4.placed c₁ j).base.rows.length := hwfj.1 ▸ hidx
      have hq : ((D4.placed c₁ j).base.rows[idx], (D4.placed c₁ j).rx[idx]) ∈
          (D4.placed c₁ j).base.rows.zip (D4.placed c₁ j).rx := by
        have := List.getElem_mem (l := (D4.placed c₁ j).base.rows.zip (D4.placed c₁ j).rx)
          (n := idx) (by simp [hidx, hidx'])
        simpa using this
      obtain ⟨j', _, hj', _⟩ := hrcv₁ j (mem_univ _) _ hq r' hr'
      exact ⟨j', hj'⟩
    have hrcv2_rx : ∀ (j : Fin c₂.length), ∀ rx ∈ (D4.placed c₂ j).rx, ∀ (r' : ℕ),
        rx.rcv = some r' → ∃ j', r' ∈ (D4.placed c₂ j').rids := by
      intro j rx hrx r' hr'
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hrx
      have hwfj := (hobs₂ _ (List.get_mem c₂ j)).1
      have hidx' : idx < (D4.placed c₂ j).base.rows.length := hwfj.1 ▸ hidx
      have hq : ((D4.placed c₂ j).base.rows[idx], (D4.placed c₂ j).rx[idx]) ∈
          (D4.placed c₂ j).base.rows.zip (D4.placed c₂ j).rx := by
        have := List.getElem_mem (l := (D4.placed c₂ j).base.rows.zip (D4.placed c₂ j).rx)
          (n := idx) (by simp [hidx, hidx'])
        simpa using this
      obtain ⟨j', _, hj', _⟩ := hrcv₂ j (mem_univ _) _ hq r' hr'
      exact ⟨j', hj'⟩
    have hnd : ∀ i : Fin c.length, (D4.placed c i).rids.Nodup := by
      intro i; rw [hpl_eq i]; cases e i with
      | inl j => exact hnd₁ j (mem_univ _)
      | inr k => exact hnd₂ k (mem_univ _)
    have hdr : ∀ i j : Fin c.length, i ≠ j →
        Disjoint (D4.placed c i).rids.toFinset (D4.placed c j).rids.toFinset := by
      intro i j hij
      rw [hpl_eq i, hpl_eq j]
      cases hi : e i <;> cases hj : e j
      · exact hdr₁ _ (mem_univ _) _ (mem_univ _) fun h => hij (e.injective (by rw [hi, hj, h]))
      · exact (hcr _ _).2.2.2.2.2.1
      · exact (hcr _ _).2.2.2.2.2.1.symm
      · exact hdr₂ _ (mem_univ _) _ (mem_univ _) fun h => hij (e.injective (by rw [hi, hj, h]))
    have hdw : ∀ i j : Fin c.length, i ≠ j →
        Disjoint (D4.placed c i).words (D4.placed c j).words := by
      intro i j hij
      rw [hpl_eq i, hpl_eq j]
      cases hi : e i <;> cases hj : e j
      · exact hdw₁ _ (mem_univ _) _ (mem_univ _) fun h => hij (e.injective (by rw [hi, hj, h]))
      · exact (hcr _ _).2.2.2.2.2.2.1
      · exact (hcr _ _).2.2.2.2.2.2.1.symm
      · exact hdw₂ _ (mem_univ _) _ (mem_univ _) fun h => hij (e.injective (by rw [hi, hj, h]))
    have hconv_sum := (convRows_split_iff
      (fun j => hnd₁ j (mem_univ _)) (fun k => hnd₂ k (mem_univ _))
      (fun a b => hdr₁ a (mem_univ _) b (mem_univ _))
      (fun a b => hdr₂ a (mem_univ _) b (mem_univ _))
      (fun j k => (hcr j k).2.2.2.2.2.1)
      (fun a b => hdw₁ a (mem_univ _) b (mem_univ _))
      (fun a b => hdw₂ a (mem_univ _) b (mem_univ _))
      (fun j k => (hcr j k).2.2.2.2.2.2.1)
      hrcv1_rx hrcv2_rx).mpr ⟨hconv₁, hconv₂⟩
    have hconv : ConvRows (rowsOf (D4.placed c) univ) :=
      (convRows_equiv e hpl_eq hnd hdr hdw).mpr hconv_sum
    refine ⟨hobs, fun i _ => ?_, ?_⟩
    · rw [hpl_eq i]; cases e i with
      | inl j => exact hsn₁ j (mem_univ _)
      | inr k => exact hsn₂ k (mem_univ _)
    · refine ⟨fun i _ j _ hij => ?_, fun i _ j _ => ?_, fun i _ => ?_, fun i _ t ht => ?_,
        fun i _ j _ hor => ?_, fun i _ => hnd i, fun i _ j _ => hdr i j, fun i _ j _ => hdw i j,
        fun i _ j _ heq => ?_, fun i _ q hq r' hr' => ?_, fun i _ q hq j _ hqt => ?_, hconv⟩
      · rw [hpl_eq i, hpl_eq j]; cases hi : e i <;> cases hj : e j
        · exact hpad₁ _ (mem_univ _) _ (mem_univ _) fun h => hij (e.injective (by rw [hi, hj, h]))
        · exact (hcr _ _).1
        · exact (hcr _ _).1.symm
        · exact hpad₂ _ (mem_univ _) _ (mem_univ _) fun h => hij (e.injective (by rw [hi, hj, h]))
      · rw [hpl_eq i, hpl_eq j]; cases e i <;> cases e j
        · exact hforb₁ _ (mem_univ _) _ (mem_univ _)
        · exact (hcr _ _).2.1
        · exact (hcr _ _).2.2.1
        · exact hforb₂ _ (mem_univ _) _ (mem_univ _)
      · rw [hpl_eq i]; cases e i with
        | inl j => exact hreq₁ j (mem_univ _)
        | inr k => exact hreq₂ k (mem_univ _)
      · rw [hpl_eq i] at ht; cases hi : e i with
        | inl j =>
          rw [hi] at ht
          obtain ⟨j', _, hj'⟩ := htgt₁ j (mem_univ _) t ht
          exact ⟨e.symm (Sum.inl j'), mem_univ _, by rw [D4.placed, he_get.1 j']; exact hj'⟩
        | inr k =>
          rw [hi] at ht
          obtain ⟨k', _, hk'⟩ := htgt₂ k (mem_univ _) t ht
          exact ⟨e.symm (Sum.inr k'), mem_univ _, by rw [D4.placed, he_get.2 k']; exact hk'⟩
      · rw [hpl_eq i, hpl_eq j] at hor ⊢
        cases hi : e i <;> cases hj : e j <;> rw [hi, hj] at hor
        · exact hfilt₁ _ (mem_univ _) _ (mem_univ _) (by
            rcases hor with rfl | h
            · exact Or.inl (Sum.inl.inj (hi.symm.trans hj))
            · exact Or.inr h)
        · rcases hor with rfl | h
          · exact absurd (hi.symm.trans hj) (by simp)
          · exact absurd h (hcr _ _).2.2.2.1
        · rcases hor with rfl | h
          · exact absurd (hi.symm.trans hj) (by simp)
          · exact absurd h (hcr _ _).2.2.2.2.1
        · exact hfilt₂ _ (mem_univ _) _ (mem_univ _) (by
            rcases hor with rfl | h
            · exact Or.inl (Sum.inr.inj (hi.symm.trans hj))
            · exact Or.inr h)
      · rw [hpl_eq i, hpl_eq j] at heq
        cases hi : e i <;> cases hj : e j <;> rw [hi, hj] at heq
        · exact e.injective (by rw [hi, hj, htm₁ _ (mem_univ _) _ (mem_univ _) heq])
        · exact absurd heq (hcr _ _).2.2.2.2.2.2.2
        · exact absurd heq.symm (hcr _ _).2.2.2.2.2.2.2
        · exact e.injective (by rw [hi, hj, htm₂ _ (mem_univ _) _ (mem_univ _) heq])
      · rw [hpl_eq i] at hq
        cases hi : e i with
        | inl j =>
          rw [hi] at hq
          obtain ⟨j', _, h1, h2⟩ := hrcv₁ j (mem_univ _) q hq r' hr'
          exact ⟨e.symm (Sum.inl j'), mem_univ _,
            by rw [D4.placed, he_get.1 j']; exact h1,
            by rw [D4.placed, he_get.1 j']; exact h2⟩
        | inr k =>
          rw [hi] at hq
          obtain ⟨k', _, h1, h2⟩ := hrcv₂ k (mem_univ _) q hq r' hr'
          exact ⟨e.symm (Sum.inr k'), mem_univ _,
            by rw [D4.placed, he_get.2 k']; exact h1,
            by rw [D4.placed, he_get.2 k']; exact h2⟩
      · rw [hpl_eq i] at hq; rw [hpl_eq j] at hqt ⊢
        cases hi : e i <;> cases hj : e j <;> rw [hi] at hq <;> rw [hj] at hqt
        · exact hwall₁ _ (mem_univ _) q hq _ (mem_univ _) hqt
        · exact absurd (List.mem_toFinset.mpr
            (List.mem_filterMap.mpr ⟨q.1, (List.of_mem_zip hq).1, hqt⟩))
            (hcr _ _).2.2.2.1
        · exact absurd (List.mem_toFinset.mpr
            (List.mem_filterMap.mpr ⟨q.1, (List.of_mem_zip hq).1, hqt⟩))
            (hcr _ _).2.2.2.2.1
        · exact hwall₂ _ (mem_univ _) q hq _ (mem_univ _) hqt

lemma decorate_nil (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t) :
    ([] : List (Part d x.t)) ∈ D4.decorate L p x w [] := by
  classical
  simp [D4.decorate, D4.product, D4.matrix, D4.cyclesOK]

lemma valid_nil (L : Plan d) (x : Instc d) (w : Word d x.t) :
    D4.valid L x w [] := by
  refine ⟨by simp, fun i => Fin.elim0 i,
    fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
    fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
    fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
  have hnil : rowsOf (D4.placed ([] : List (Part d x.t))) univ = [] := by
    simp [rowsOf]
  rw [hnil]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r s r' h; cases r <;> simp [arrowView, lookupR] at h
  · intro r s r' h; cases r <;> simp [arrowView, lookupR] at h
  · intro r w' r' h; cases r <;> simp [arrowView, lookupR] at h
  · intro r r' h; cases r <;> simp [arrowView, lookupR] at h
  · intro a b h; rcases h with ⟨_, h⟩ | h <;> cases a <;> simp [arrowView, lookupR] at h

/-- **Main `(W2)` decoration + validity factorization theorem**: across any
`Fibre.footprint`-disjoint partition `c = (c.filter P) ⋈ (c.filter (!P ·))` whose parts satisfy
`InPad`, membership in `D4.decorate` and `D4.valid` splits and recombines identically without any
`implicitShape` assumption. -/
theorem decorate_valid_split_iff {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    (hg : 1 ≤ L.block.g) (c : List (Part d x.t)) (P : Part d x.t → Bool)
    (hdj : Disjoint (Fibre.footprint L (c.filter P)) (Fibre.footprint L (c.filter fun I => !P I)))
    (hIp : ∀ I ∈ c, InPad L I) :
    (c ∈ D4.decorate L p x w (c.map Part.hist) ∧ D4.valid L x w c) ↔
      (c.filter P ∈ D4.decorate L p x w ((c.filter P).map Part.hist) ∧
        D4.valid L x w (c.filter P)) ∧
      (c.filter (fun I => !P I) ∈ D4.decorate L p x w ((c.filter fun I => !P I).map Part.hist) ∧
        D4.valid L x w (c.filter fun I => !P I)) := by
  constructor
  · rintro ⟨hc, hv⟩
    have ⟨hv₁, hv₂⟩ := (valid_split_iff hg c P hdj hIp).mp hv
    have hc₁ := decorate_split_left hg c P hc hv hdj hIp
    have hdj' : Disjoint (Fibre.footprint L (c.filter fun I => !P I))
        (Fibre.footprint L (c.filter fun I => !!P I)) := by
      simpa using hdj.symm
    have hc₂ := decorate_split_left hg c (fun I => !P I) hc hv hdj' hIp
    exact ⟨⟨hc₁, hv₁⟩, ⟨hc₂, hv₂⟩⟩
  · rintro ⟨⟨hc₁, hv₁⟩, ⟨hc₂, hv₂⟩⟩
    exact ⟨decorate_merge_two hg c P hc₁ hv₁ hc₂ hv₂ hdj hIp,
      (valid_split_iff hg c P hdj hIp).mpr ⟨hv₁, hv₂⟩⟩

/-- Exact splitting and recombination of `compatible L p x w` across any `Fibre.footprint`-disjoint
partition with `InPad`. -/
theorem compatible_split_iff {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    (hg : 1 ≤ L.block.g) (c : List (Part d x.t)) (P : Part d x.t → Bool)
    (hdj : Disjoint (Fibre.footprint L (c.filter P)) (Fibre.footprint L (c.filter fun I => !P I)))
    (hIp : ∀ I ∈ c, InPad L I) :
    compatible L p x w c ↔
      compatible L p x w (c.filter P) ∧ compatible L p x w (c.filter fun I => !P I) := by
  have hiff := decorate_valid_split_iff (p := p) (x := x) (w := w) hg c P hdj hIp
  have hcomp_iff : ∀ u : List (Part d x.t),
      compatible L p x w u ↔ u ∈ D4.decorate L p x w (u.map Part.hist) ∧ D4.valid L x w u := by
    intro u
    unfold compatible
    constructor
    · rintro (rfl | h)
      · exact ⟨decorate_nil L p x w, valid_nil L x w⟩
      · exact h
    · exact Or.inr
  rw [hcomp_iff, hcomp_iff, hcomp_iff]
  exact hiff

end ValidSplit

end CritFPTAS.CA1V2J.P16.altAgy.W2
end
