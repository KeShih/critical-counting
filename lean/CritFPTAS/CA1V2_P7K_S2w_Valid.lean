import CritFPTAS.CA1V2_P7K_S2w_Reland

/-!
# P7K Step 2, every landing is valid (claim (ii) of the plan)

If an indexed family `π₀` of records passes the clauses of `validNF` and `π` is obtained by
relanding demand rows on declarations owned by marks of the family (`Global`), then `π`
passes them too. The destination-free clauses are unchanged; the destination clauses
(`RowCouple`, the targets in `[0,t]`, `SelfNarrow`, clauses 3, 4, 10, 11 of `ValidR2NoL3` and
`ConvRows`) hold for every landing.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S2w
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d : ℕ}

/-- The clauses of `validNF` for an indexed family of records. -/
def VP (K : PhiConst2) (t : ℕ) (Pi : Finset ℕ) {n : ℕ} (π : Fin n → IRec2 d) : Prop :=
  (∀ i, WF4 K t (π i) ∧ D4.obstacles K Pi (π i)) ∧ SelfNarrow π univ ∧
    SC.KID.ValidR2NoL3 K π (fun _ _ => True) univ

theorem vp_cast {K : PhiConst2} {t : ℕ} {Pi : Finset ℕ} {n m : ℕ} (h : n = m)
    (π : Fin m → IRec2 d) : VP K t Pi π ↔ VP K t Pi (fun i : Fin n => π (Fin.cast h i)) := by
  subst h
  rfl

section Global
variable (x : Instc d) (w : Word d x.t)

/-- A declaration owned by the record `j` of the family. -/
structure DeclOK {n : ℕ} (π₀ : Fin n → IRec2 d) (D : D4.Declaration x.V) (j : Fin n) : Prop where
  owner : D.owner = (π₀ j).base.tmark
  wall : D.wall = decide ((π₀ j).base.tkind = .wall)
  carrier : ∀ f ∈ D.faces, ∀ r, f.carrier = some r →
    ∃ y ∈ (π₀ j).rx, y.rid = r ∧ y.wd = (π₀ j).base.tmark
  some : (π₀ j).base.tkind ≠ .wall → ∀ f ∈ D.faces, f.carrier.isSome
  str : D.str = true → (π₀ j).base.str ≠ [] ∧
    ∀ f ∈ D.faces, f.carrier = (firstOfWord (π₀ j).rx (π₀ j).base.tmark).map (·.rid)

/-- The hypotheses of the transfer. -/
structure Global {n : ℕ} (π₀ : Fin n → IRec2 d) (qs : Fin n → List (D4.Inc d))
    (ds : List (D4.Declaration x.V)) (t : ℕ) : Prop where
  len : ∀ i, (π₀ i).rx.length = (π₀ i).base.rows.length
  rel : ∀ i, List.Forall₂ (RelRow x w ds) (qs i) (D4.rows (π₀ i))
  decl : ∀ D ∈ ds, ∃ j, DeclOK x π₀ D j
  dem : ∀ i, ∀ q ∈ D4.rows (π₀ i), D4.demand q.1 = true →
    q.2.wd = (π₀ i).base.tmark ∧ (π₀ i).base.tkind ≠ .wall
  bound : ∀ j, (π₀ j).base.tmark ≤ t
  cp : ∀ i, ∀ y ∈ (π₀ i).rx, y.cp = false

end Global

theorem mem_of_zipIdx {α : Type} {l : List α} {a : α} {n : ℕ} (h : (a, n) ∈ l.zipIdx) : a ∈ l := by
  have := List.mem_map_of_mem (f := Prod.fst) h
  rwa [List.zipIdx_map_fst] at this

/-! ## Generic facts on row lists -/

theorem lookupR_mem {rs : List (RowX d)} {k : ℕ} {y : RowX d} (h : lookupR rs k = some y) :
    y ∈ rs ∧ y.rid = k := by
  unfold lookupR at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem outOf_set {y : RowX d} {s : ℕ} {r' : ℕ ⊕ ℕ} (h : outOf y = .demand (.set s) r') :
    y.out = .dset s ∧ ∃ r'', y.rcv = some r'' ∧ r' = .inl r'' := by
  unfold outOf at h
  split at h <;> simp_all

theorem outOf_stretch {y : RowX d} {w' : ℕ} {r' : ℕ ⊕ ℕ} (h : outOf y = .demand (.stretch w') r') :
    y.out = .dstr w' ∧ ∃ r'', y.rcv = some r'' ∧ r' = .inl r'' := by
  unfold outOf at h
  split at h <;> simp_all

theorem outOf_matrix {y : RowX d} {r' : ℕ ⊕ ℕ} (h : outOf y = .matrix r') :
    y.out = .mat ∧ ∃ r'', y.rcv = some r'' ∧ r' = .inl r'' := by
  unfold outOf at h
  split at h <;> simp_all

theorem view_out {rs : List (RowX d)} {r : ℕ ⊕ ℕ} {o : Probe2A2.Out (ℕ ⊕ ℕ) ℕ ℕ}
    (h : (arrowView rs).out r = o) (ho : o ≠ .none) :
    ∃ k y, r = .inl k ∧ lookupR rs k = some y ∧ outOf y = o := by
  cases r with
  | inr _ => exact absurd h.symm ho
  | inl k =>
    change ((lookupR rs k).map outOf).getD .none = o at h
    cases hy : lookupR rs k with
    | none => rw [hy] at h; exact absurd h.symm ho
    | some y => rw [hy] at h; exact ⟨k, y, rfl, hy, h⟩

/-- `lookupR` on two lists with the same incidence ids finds related rows. -/
theorem lookupR_rel {R : RowX d → RowX d → Prop} (hR : ∀ y y₀, R y y₀ → y.rid = y₀.rid)
    {l l₀ : List (RowX d)} (h : List.Forall₂ R l l₀) (k : ℕ) :
    (∀ y, lookupR l k = some y → ∃ y₀, lookupR l₀ k = some y₀ ∧ R y y₀) ∧
      (lookupR l k = none → lookupR l₀ k = none) := by
  induction h with
  | nil => exact ⟨fun y h => by simp [lookupR] at h, fun _ => rfl⟩
  | @cons y y₀ l l₀ hy _ ih =>
    have he := hR y y₀ hy
    unfold lookupR at ih ⊢
    simp only [List.find?_cons, he]
    split
    · refine ⟨fun z hz => ⟨y₀, rfl, ?_⟩, fun hz => by simp at hz⟩
      simp only [Option.some.injEq] at hz
      rw [← hz]; exact hy
    · exact ih

theorem viewWord_rel {R : RowX d → RowX d → Prop} (hR : ∀ y y₀, R y y₀ → y.rid = y₀.rid ∧ y.wd = y₀.wd)
    {l l₀ : List (RowX d)} (h : List.Forall₂ R l l₀) (k : ℕ) :
    viewWord l (.inl k) = viewWord l₀ (.inl k) := by
  have hl := lookupR_rel (fun y y₀ hy => (hR y y₀ hy).1) h k
  change ((lookupR l k).map (·.wd)).getD 0 = ((lookupR l₀ k).map (·.wd)).getD 0
  cases hk : lookupR l k with
  | none => rw [hl.2 hk]
  | some y =>
    obtain ⟨y₀, hy₀, hyy⟩ := hl.1 y hk
    rw [hy₀]
    exact congrArg (fun n => n) (hR y y₀ hyy).2

theorem firstOfWord_flatMap {n : ℕ} (g : Fin n → List (RowX d)) {j : Fin n} {wd : ℕ}
    (hj : ∀ i, i ≠ j → ∀ y ∈ g i, y.wd ≠ wd) {l : List (Fin n)} (hn : l.Nodup) (hjl : j ∈ l) :
    firstOfWord (l.flatMap g) wd = firstOfWord (g j) wd := by
  induction l with
  | nil => simp at hjl
  | cons i l ih =>
    rw [List.nodup_cons] at hn
    unfold firstOfWord at ih ⊢
    rw [List.flatMap_cons, List.find?_append]
    by_cases hij : i = j
    · subst hij
      have hrest : (l.flatMap g).find? (fun x => decide (x.wd = wd)) = none := by
        rw [List.find?_eq_none]
        intro y hy
        obtain ⟨i', hi', hy'⟩ := List.mem_flatMap.mp hy
        have hne : i' ≠ i := fun he => hn.1 (he ▸ hi')
        simpa using hj i' hne y hy'
      rw [hrest]
      cases (g i).find? (fun x => decide (x.wd = wd)) <;> rfl
    · have hnone : (g i).find? (fun x => decide (x.wd = wd)) = none := by
        rw [List.find?_eq_none]
        intro y hy
        simpa using hj i hij y hy
      rw [hnone, Option.none_or]
      have hj' : j ∈ l := by
        rcases List.mem_cons.mp hjl with h | h
        · exact absurd h.symm hij
        · exact h
      exact ih hn.2 hj'

theorem firstOfWord_rel {l l₀ : List (RowX d)}
    (h : l.map (fun y => (y.wd, y.rid)) = l₀.map (fun y => (y.wd, y.rid))) (wd : ℕ) :
    (firstOfWord l wd).map (·.rid) = (firstOfWord l₀ wd).map (·.rid) := by
  induction l generalizing l₀ with
  | nil =>
    cases l₀ with
    | nil => rfl
    | cons _ _ => simp at h
  | cons y l ih =>
    cases l₀ with
    | nil => simp at h
    | cons y₀ l₀ =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
      unfold firstOfWord at ih ⊢
      simp only [List.find?_cons, h.1.1]
      split
      · simp [h.1.2]
      · exact ih h.2

theorem forall₂_flatMap {α β γ : Type} {R : β → γ → Prop} (f : α → List β) (g : α → List γ)
    (h : ∀ a, List.Forall₂ R (f a) (g a)) (l : List α) :
    List.Forall₂ R (l.flatMap f) (l.flatMap g) := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons a l ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact List.rel_append (h a) ih

theorem forall₂_of_map {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop} (f : α → γ)
    (g : β → δ) (h : ∀ a b, R a b → S (f a) (g b)) {l : List α} {l' : List β}
    (hl : List.Forall₂ R l l') : List.Forall₂ S (l.map f) (l'.map g) := by
  induction hl with
  | nil => exact List.Forall₂.nil
  | cons hab _ ih => exact List.Forall₂.cons (h _ _ hab) ih

theorem mem_rowsOf {n : ℕ} {π : Fin n → IRec2 d} {y : RowX d} :
    y ∈ rowsOf π univ ↔ ∃ i, y ∈ (π i).rx := by
  unfold rowsOf
  simp [List.mem_flatMap]

/-! ## Landings -/

theorem landOut_dset {V : Type} {D : D4.Declaration V} {s : ℕ} (h : landOut D = .dset s) :
    D.wall = false ∧ D.str = false ∧ s = D.owner := by
  unfold landOut at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i h1 h2
      cases h
      exact ⟨by simpa using h1, by simpa using h2, rfl⟩

theorem landOut_dstr {V : Type} {D : D4.Declaration V} {w' : ℕ} (h : landOut D = .dstr w') :
    D.wall = false ∧ D.str = true ∧ w' = D.owner := by
  unfold landOut at h
  split at h
  · cases h
  · split at h
    · rename_i h1 h2
      cases h
      exact ⟨by simpa using h1, h2, rfl⟩
    · cases h

theorem landOut_wall {V : Type} (D : D4.Declaration V) : landOut D = .wall ↔ D.wall = true := by
  unfold landOut
  split
  · simp_all
  · rename_i h1
    simp only [Bool.not_eq_true] at h1
    simp only [h1, Bool.false_eq_true, iff_false]
    split <;> simp

theorem landOut_ne_mat {V : Type} (D : D4.Declaration V) : landOut D ≠ .mat := by
  unfold landOut
  split
  · simp
  · split <;> simp

theorem nondem_out {I : IRec d} {r : RowD} {u : RowX d} (hc : RowCouple I r u)
    (hd : D4.demand r = false) : (∀ s, u.out ≠ .dset s) ∧ (∀ w', u.out ≠ .dstr w') ∧ u.out ≠ .wall := by
  have hch : ¬ (r.ch = .phys ∨ r.ch = .aux) := by simpa [D4.demand] using hd
  have h3 := hc.2.2.1
  refine ⟨fun s hs => hch (h3.mp (.inl ⟨s, hs⟩)), fun w' hw => hch (h3.mp (.inr (.inl ⟨w', hw⟩))),
    fun hw => hch (h3.mp (.inr (.inr hw)))⟩

/-! ## The transfer -/

section Transfer
variable {x : Instc d} {w : Word d x.t} {ds : List (D4.Declaration x.V)} {n : ℕ}
  {π₀ : Fin n → IRec2 d} {qs : Fin n → List (D4.Inc d)} {t : ℕ}

/-- The relanded family. -/
def relandF (π₀ : Fin n → IRec2 d) (qs : Fin n → List (D4.Inc d)) : Fin n → IRec2 d :=
  fun i => reland (π₀ i) (qs i)

theorem rel_of_mem (hg : Global x w π₀ qs ds t) {i : Fin n} {q : D4.Inc d} (hq : q ∈ qs i) :
    ∃ q₀ ∈ D4.rows (π₀ i), RelRow x w ds q q₀ := exists_of_forall₂ (hg.rel i) q hq

theorem rx_cases (hg : Global x w π₀ qs ds t) {i : Fin n} {y : RowX d}
    (hy : y ∈ (relandF π₀ qs i).rx) :
    ∃ q ∈ qs i, ∃ q₀ ∈ D4.rows (π₀ i), RelRow x w ds q q₀ ∧ y = q.2 := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
  obtain ⟨q₀, hq₀, hr⟩ := rel_of_mem hg hq
  exact ⟨q, hq, q₀, hq₀, hr, rfl⟩

theorem rowCouple₀ {K : PhiConst2} (hv : VP K t Pi π₀) {i : Fin n} {q₀ : D4.Inc d}
    (hq₀ : q₀ ∈ D4.rows (π₀ i)) : RowCouple (π₀ i).base q₀.1 q₀.2 :=
  ((hv.1 i).1.2.2.2.2.2.2.2.2.1) q₀ hq₀

theorem rx_reland_map (hg : Global x w π₀ qs ds t) (i : Fin n) {β : Type} (g : RowX d → β)
    (hgg : ∀ q : D4.Inc d, g (unw q).2 = g q.2) :
    (relandF π₀ qs i).rx.map g = (π₀ i).rx.map g :=
  rx_map (hg.len i) (hg.rel i) g hgg

theorem tgts_bound (hg : Global x w π₀ qs ds t) (i : Fin n)
    (h₀ : (π₀ i).base.tgts ⊆ range (t + 1)) : (relandF π₀ qs i).base.tgts ⊆ range (t + 1) := by
  intro a ha
  unfold IRec.tgts at ha
  rw [List.mem_toFinset, List.mem_filterMap] at ha
  obtain ⟨r, hr, hra⟩ := ha
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
  obtain ⟨q₀, hq₀, hrel⟩ := rel_of_mem hg hq
  cases hd : D4.demand q₀.1
  · rw [hrel.same hd] at hra
    apply h₀
    unfold IRec.tgts
    rw [List.mem_toFinset, List.mem_filterMap]
    exact ⟨q₀.1, (List.of_mem_zip hq₀).1, hra⟩
  · obtain ⟨a', D, f, k, hD, -, -, rfl⟩ := hrel.land hd
    obtain ⟨j, hj⟩ := hg.decl D hD
    have hae : a = D.owner := (Option.some.inj hra).symm
    rw [mem_range, hae, hj.owner]
    have := hg.bound j
    omega

theorem tgts₀ {K : PhiConst2} {I : IRec2 d} (h : SuppOK4 K t I) : I.base.tgts ⊆ range (t + 1) := by
  unfold SuppOK4 at h
  split_ifs at h
  · exact (Finset.subset_union_right).trans h.2
  · exact (Finset.subset_union_right).trans h

theorem suppOK4_reland {K : PhiConst2} (hg : Global x w π₀ qs ds t) (i : Fin n)
    (h₀ : SuppOK4 K t (π₀ i)) : SuppOK4 K t (relandF π₀ qs i) := by
  have htg := tgts_bound hg i (tgts₀ h₀)
  have hw : (relandF π₀ qs i).base.wins = (π₀ i).base.wins := wins_reland (hg.len i) (hg.rel i)
  unfold SuppOK4 at h₀ ⊢
  change (if (π₀ i).base.tkind = OKind.wall then _ else _)
  split_ifs at h₀ ⊢ with hk
  · refine ⟨h₀.1, Finset.union_subset ?_ htg⟩
    rw [hw]
    exact (Finset.subset_union_left).trans h₀.2
  · unfold IRec.supp at h₀ ⊢
    refine Finset.union_subset ?_ htg
    rw [hw]
    exact (Finset.subset_union_left).trans h₀

theorem wf4_transfer {K : PhiConst2} {Pi : Finset ℕ} (hv : VP K t Pi π₀)
    (hg : Global x w π₀ qs ds t) (i : Fin n) : WF4 K t (relandF π₀ qs i) := by
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10⟩ := (hv.1 i).1
  have hl := hg.len i
  have hr := hg.rel i
  refine ⟨?_, w2, w3, ?_, ?_, ?_, ?_, suppOK4_reland hg i w8, ?_, ?_⟩
  · change ((qs i).map Prod.snd).length = ((qs i).map Prod.fst).length
    simp
  · intro r hr'
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr'
    obtain ⟨q₀, hq₀, hrel⟩ := rel_of_mem hg hq
    have e1 : q.1.traj = q₀.1.traj := by
      have := congrArg (fun z : D4.Inc d => z.1.traj) hrel.hunw; exact this
    have e2 : legsEdgeCount q.1 = legsEdgeCount q₀.1 := by
      have := congrArg (fun z : D4.Inc d => legsEdgeCount z.1) hrel.hunw; exact this
    rw [e1, e2]
    exact w4 _ (List.of_mem_zip hq₀).1
  · change (π₀ i).base.aux ≤ K.Caux * (relandF π₀ qs i).base.cost K.toV1
    rw [show (relandF π₀ qs i).base.cost K.toV1 = (π₀ i).base.cost K.toV1 from cost_reland hl hr _]
    exact w5
  · intro p hp hrd
    rw [show (relandF π₀ qs i).base.rows.zip (relandF π₀ qs i).rx = qs i from rows_reland _ _] at hp
    obtain ⟨q₀, hq₀, hrel⟩ := rel_of_mem hg hp
    have e1 : p.2.rd = q₀.2.rd := by
      have := congrArg (fun z : D4.Inc d => z.2.rd) hrel.hunw; exact this
    have e2 : p.1.term = q₀.1.term := by
      have := congrArg (fun z : D4.Inc d => z.1.term) hrel.hunw; exact this
    rw [e1] at hrd
    rw [e2]
    exact w6 q₀ hq₀ hrd
  · intro hs
    have h1 := implicitShape_reland hl hr
    have h2 := emits_reland hl hr
    change (reland (π₀ i) (qs i)).base.implicitShape = true at hs
    rw [h1] at hs
    change (reland (π₀ i) (qs i)).emits.card ≤ 2 ∧
      ((π₀ i).base.tkind = .D → (reland (π₀ i) (qs i)).emits = ∅)
    rw [h2]
    exact w7 hs
  · intro q hq
    rw [show (relandF π₀ qs i).base.rows.zip (relandF π₀ qs i).rx = qs i from rows_reland _ _] at hq
    obtain ⟨q₀, hq₀, hrel⟩ := rel_of_mem hg hq
    cases hd : D4.demand q₀.1
    · rw [hrel.same hd]
      exact rowCouple_reland (w9 q₀ hq₀)
    · obtain ⟨a', D, f, k, hD, hfk, -, rfl⟩ := hrel.land hd
      obtain ⟨j, hj⟩ := hg.decl D hD
      apply rowCouple_reland
      refine rowCouple_landed (w9 q₀ hq₀) hd (fun hwall => ?_)
      have hk : (π₀ j).base.tkind ≠ .wall := by
        intro hk
        rw [hj.wall, hk] at hwall
        simp at hwall
      exact hj.some hk f (mem_of_zipIdx hfk)
  · intro y hy z hz
    obtain ⟨q, _, q₀, hq₀, hrel, rfl⟩ := rx_cases hg hy
    obtain ⟨q', _, q₀', hq₀', hrel', rfl⟩ := rx_cases hg hz
    have e1 : q.2.cp = q₀.2.cp := by
      have := congrArg (fun z : D4.Inc d => z.2.cp) hrel.hunw; exact this
    have e2 : q'.2.cp = q₀'.2.cp := by
      have := congrArg (fun z : D4.Inc d => z.2.cp) hrel'.hunw; exact this
    rw [e1, e2, hg.cp i _ (rows_mem_rx hq₀), hg.cp i _ (rows_mem_rx hq₀')]

theorem selfNarrow_transfer {K : PhiConst2} {Pi : Finset ℕ} (hv : VP K t Pi π₀)
    (hg : Global x w π₀ qs ds t) : SelfNarrow (relandF π₀ qs) univ := by
  intro i _ q hq htg
  rw [show (relandF π₀ qs i).base.rows.zip (relandF π₀ qs i).rx = qs i from rows_reland _ _] at hq
  obtain ⟨q₀, hq₀, hrel⟩ := rel_of_mem hg hq
  cases hd : D4.demand q₀.1
  · rw [hrel.same hd] at htg ⊢
    exact hv.2.1 i (mem_univ _) q₀ hq₀ htg
  · obtain ⟨a', D, f, k, hD, -, hguard, rfl⟩ := hrel.land hd
    obtain ⟨j, hj⟩ := hg.decl D hD
    have ho : D.owner = (π₀ i).base.tmark := Option.some.inj htg
    obtain ⟨-, -, -, -, -, -, -, -, v9, -, -, -⟩ := hv.2.2
    have hji : j = i := v9 j (mem_univ _) i (mem_univ _) (hj.owner.symm.trans ho)
    subst hji
    obtain ⟨hwd, hk⟩ := hg.dem j q₀ hq₀ hd
    have hs : D.str = true := by
      rcases hguard with h | h
      · exact absurd (hwd.trans ho.symm) h
      · exact h
    have hwall : D.wall = false := by rw [hj.wall]; simpa using hk
    refine ⟨?_, (hj.str hs).1⟩
    change landOut D = OutK.dstr (π₀ j).base.tmark
    unfold landOut
    rw [hwall, hs, ho]
    rfl

theorem convRows_transfer {K : PhiConst2} {Pi : Finset ℕ} (hv : VP K t Pi π₀)
    (hg : Global x w π₀ qs ds t) : ConvRows (rowsOf (relandF π₀ qs) univ) := by
  obtain ⟨-, -, -, -, -, v6, v7, v8, -, -, -, v12⟩ := hv.2.2
  have hrids : ∀ i, (relandF π₀ qs i).rids = (π₀ i).rids := fun i =>
    rids_reland (hg.len i) (hg.rel i)
  have hnd : ((rowsOf (relandF π₀ qs) univ).map (·.rid)).Nodup :=
    rowsOf_nodup (fun i hi => by rw [hrids]; exact v6 i hi)
      (fun i hi j hj hij => by rw [hrids, hrids]; exact v7 i hi j hj hij)
  let RelY : RowX d → RowX d → Prop := fun y y₀ => y.rid = y₀.rid ∧ y.wd = y₀.wd ∧ (y.out = .mat → y = y₀)
  have hF : List.Forall₂ RelY (rowsOf (relandF π₀ qs) univ) (rowsOf π₀ univ) := by
    apply forall₂_flatMap
    intro i
    have h1 := forall₂_of_map (S := RelY) Prod.snd Prod.snd (fun q q₀ hrel => by
      have e1 : q.2.rid = q₀.2.rid := by
        have := congrArg (fun z : D4.Inc d => z.2.rid) hrel.hunw; exact this
      have e2 : q.2.wd = q₀.2.wd := by
        have := congrArg (fun z : D4.Inc d => z.2.wd) hrel.hunw; exact this
      refine ⟨e1, e2, fun hm => ?_⟩
      cases hd : D4.demand q₀.1
      · rw [hrel.same hd]
      · obtain ⟨a', D, f, k, -, -, -, rfl⟩ := hrel.land hd
        exact absurd hm (landOut_ne_mat D)) (hg.rel i)
    rw [rows_snd (hg.len i)] at h1
    exact h1
  have RF : ∀ y ∈ rowsOf (relandF π₀ qs) univ, (∀ s, y.out = .dset s → s ≠ y.wd) ∧
      (∀ s r'', y.out = .dset s → y.rcv = some r'' →
        ∃ y' ∈ rowsOf (relandF π₀ qs) univ, y'.rid = r'' ∧ y'.wd = s) ∧
      (∀ w' r'', y.out = .dstr w' → y.rcv = some r'' →
        (firstOfWord (rowsOf (relandF π₀ qs) univ) w').map (·.rid) = some r'') ∧
      y.cp = false := by
    intro y hy
    obtain ⟨i, hyi⟩ := mem_rowsOf.mp hy
    obtain ⟨q, hq, q₀, hq₀, hrel, rfl⟩ := rx_cases hg hyi
    have hcp : q.2.cp = false := by
      have e : q.2.cp = q₀.2.cp := by
        have := congrArg (fun z : D4.Inc d => z.2.cp) hrel.hunw; exact this
      exact e.trans (hg.cp i q₀.2 (rows_mem_rx hq₀))
    cases hd : D4.demand q₀.1
    · have hqq := hrel.same hd
      rw [hqq] at hcp ⊢
      obtain ⟨n1, n2, -⟩ := nondem_out (rowCouple₀ hv hq₀) hd
      exact ⟨fun s hs => absurd hs (n1 s), fun s _ hs => absurd hs (n1 s),
        fun w' _ hs => absurd hs (n2 w'), hcp⟩
    · obtain ⟨a', D, f, k, hD, hfk, hguard, rfl⟩ := hrel.land hd
      obtain ⟨j, hj⟩ := hg.decl D hD
      refine ⟨?_, ?_, ?_, hcp⟩
      · intro s hs
        obtain ⟨-, hstr, rfl⟩ := landOut_dset hs
        change D.owner ≠ q₀.2.wd
        rcases hguard with h | h
        · exact fun he => h he.symm
        · rw [hstr] at h; cases h
      · intro s r'' hs hr
        obtain ⟨-, -, rfl⟩ := landOut_dset hs
        obtain ⟨y₀, hy₀, hrid, hwd⟩ := hj.carrier f (mem_of_zipIdx hfk) r'' hr
        have hmap := rx_reland_map hg j (fun y => (y.rid, y.wd)) (fun _ => rfl)
        have hm : (y₀.rid, y₀.wd) ∈ (relandF π₀ qs j).rx.map (fun y => (y.rid, y.wd)) := by
          rw [hmap]; exact List.mem_map_of_mem hy₀
        obtain ⟨y', hy', he⟩ := List.mem_map.mp hm
        simp only [Prod.mk.injEq] at he
        exact ⟨y', mem_rowsOf.mpr ⟨j, hy'⟩, he.1.trans hrid, he.2.trans (hwd.trans hj.owner.symm)⟩
      · intro w' r'' hs hr
        obtain ⟨-, hstr, rfl⟩ := landOut_dstr hs
        have hc := (hj.str hstr).2 f (mem_of_zipIdx hfk)
        change f.carrier = some r'' at hr
        rw [hc] at hr
        obtain ⟨z, hz, -, hzw⟩ := firstOfWord_some hr
        have hmem : (π₀ j).base.tmark ∈ (π₀ j).words :=
          List.mem_toFinset.mpr (List.mem_map.mpr ⟨z, hz, hzw⟩)
        have hfw : firstOfWord ((univ : Finset (Fin n)).toList.flatMap fun i => (relandF π₀ qs i).rx)
            (π₀ j).base.tmark = firstOfWord (relandF π₀ qs j).rx (π₀ j).base.tmark := by
          apply firstOfWord_flatMap
          · intro i hij y hy hyw
            have hd' := v8 i (mem_univ _) j (mem_univ _) hij
            have hin : (π₀ j).base.tmark ∈ (π₀ i).words := by
              rw [← words_reland (hg.len i) (hg.rel i)]
              exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨y, hy, hyw⟩)
            exact Finset.disjoint_left.mp hd' hin hmem
          · exact Finset.nodup_toList _
          · exact Finset.mem_toList.mpr (mem_univ _)
        change (firstOfWord ((univ : Finset (Fin n)).toList.flatMap fun i => (relandF π₀ qs i).rx)
          D.owner).map (·.rid) = some r''
        rw [hj.owner, hfw, ← hr]
        exact firstOfWord_rel (rx_reland_map hg j (fun y => (y.wd, y.rid)) (fun _ => rfl)) _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r s r' hr
    obtain ⟨k, y, rfl, hy, hyo⟩ := view_out hr (by intro h; cases h)
    obtain ⟨hyout, r'', -, rfl⟩ := outOf_set hyo
    change s ≠ viewWord (rowsOf (relandF π₀ qs) univ) (.inl k)
    have hvw : viewWord (rowsOf (relandF π₀ qs) univ) (.inl k) = y.wd := by
      simp only [viewWord, hy, Option.map_some, Option.getD_some]
    rw [hvw]
    exact (RF y (lookupR_mem hy).1).1 s hyout
  · intro r s r' hr
    obtain ⟨k, y, rfl, hy, hyo⟩ := view_out hr (by intro h; cases h)
    obtain ⟨hyout, r'', hrcv, rfl⟩ := outOf_set hyo
    obtain ⟨y', hy', hrid, hwd⟩ := (RF y (lookupR_mem hy).1).2.1 s r'' hyout hrcv
    change viewWord (rowsOf (relandF π₀ qs) univ) (.inl r'') = s
    have hl := lookupR_of_mem hnd hy'
    rw [hrid] at hl
    simp only [viewWord, hl, Option.map_some, Option.getD_some, hwd]
  · intro r w' r' hr
    obtain ⟨k, y, rfl, hy, hyo⟩ := view_out hr (by intro h; cases h)
    obtain ⟨hyout, r'', hrcv, rfl⟩ := outOf_stretch hyo
    have h3 := (RF y (lookupR_mem hy).1).2.2.1 w' r'' hyout hrcv
    obtain ⟨z, hz, hzr⟩ := Option.map_eq_some_iff.mp h3
    simp only [arrowView, hz, hzr]
  · intro r r' hr
    obtain ⟨k, y, rfl, hy, hyo⟩ := view_out hr (by intro h; cases h)
    obtain ⟨hyout, r'', -, rfl⟩ := outOf_matrix hyo
    obtain ⟨y₀, hy₀, hyy⟩ := (lookupR_rel (fun y y₀ (h : RelY y y₀) => h.1) hF k).1 y hy
    have heq : y = y₀ := hyy.2.2 hyout
    subst heq
    have hout₀ : (arrowView (rowsOf π₀ univ)).out (.inl k) = .matrix (.inl r'') := by
      change ((lookupR (rowsOf π₀ univ) k).map outOf).getD .none = _
      rw [hy₀]
      exact hyo
    have hc4 := v12.2.2.2.1 (.inl k) (.inl r'') hout₀
    have hw1 := viewWord_rel (fun y y₀ (h : RelY y y₀) => ⟨h.1, h.2.1⟩) hF r''
    have hw2 := viewWord_rel (fun y y₀ (h : RelY y y₀) => ⟨h.1, h.2.1⟩) hF k
    change viewWord (rowsOf (relandF π₀ qs) univ) (.inl r'') ≠
      viewWord (rowsOf (relandF π₀ qs) univ) (.inl k)
    rw [hw1, hw2]
    exact hc4
  · intro a b _
    have hcp : ∀ c, (arrowView (rowsOf (relandF π₀ qs) univ)).copy c = false := by
      intro c
      cases c with
      | inl k =>
        change ((lookupR (rowsOf (relandF π₀ qs) univ) k).map (·.cp)).getD false = false
        cases hk : lookupR (rowsOf (relandF π₀ qs) univ) k with
        | none => rfl
        | some y => exact (RF y (lookupR_mem hk).1).2.2.2
      | inr _ => rfl
    rw [hcp a, hcp b]

theorem validR2_transfer {K : PhiConst2} {Pi : Finset ℕ} (hv : VP K t Pi π₀)
    (hg : Global x w π₀ qs ds t) :
    SC.KID.ValidR2NoL3 K (relandF π₀ qs) (fun _ _ => True) univ := by
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12⟩ := hv.2.2
  have hrids : ∀ i, (relandF π₀ qs i).rids = (π₀ i).rids := fun i =>
    rids_reland (hg.len i) (hg.rel i)
  have hwords : ∀ i, (relandF π₀ qs i).words = (π₀ i).words := fun i =>
    words_reland (hg.len i) (hg.rel i)
  have hforb : ∀ i, (relandF π₀ qs i).base.forb = (π₀ i).base.forb := fun i =>
    forb_reland (hg.len i) (hg.rel i)
  have hrz : ∀ i, (relandF π₀ qs i).base.rows.zip (relandF π₀ qs i).rx = qs i := fun i =>
    rows_reland _ _
  refine ⟨fun i hi j hj hij => v1 i hi j hj hij, fun i hi j hj => by rw [hforb]; exact v2 i hi j hj,
    ?_, ?_, fun _ _ _ _ _ => trivial, fun i hi => by rw [hrids]; exact v6 i hi,
    fun i hi j hj hij => by rw [hrids, hrids]; exact v7 i hi j hj hij,
    fun i hi j hj hij => by rw [hwords, hwords]; exact v8 i hi j hj hij,
    fun i hi j hj h => v9 i hi j hj h, ?_, ?_, ?_⟩
  · -- clause 3
    intro i _ r hr hch
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    obtain ⟨q₀, hq₀, hrel⟩ := rel_of_mem hg hq
    cases hd : D4.demand q₀.1
    · rw [hrel.same hd] at hch ⊢
      exact v3 i (mem_univ _) q₀.1 (List.of_mem_zip hq₀).1 hch
    · obtain ⟨a', D, f, k, -, -, -, rfl⟩ := hrel.land hd
      rfl
  · -- clause 4
    intro i _ a ha
    unfold IRec.tgts at ha
    rw [List.mem_toFinset, List.mem_filterMap] at ha
    obtain ⟨r, hr, hra⟩ := ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    obtain ⟨q₀, hq₀, hrel⟩ := rel_of_mem hg hq
    cases hd : D4.demand q₀.1
    · rw [hrel.same hd] at hra
      refine v4 i (mem_univ _) a ?_
      unfold IRec.tgts
      rw [List.mem_toFinset, List.mem_filterMap]
      exact ⟨q₀.1, (List.of_mem_zip hq₀).1, hra⟩
    · obtain ⟨a', D, f, k, hD, -, -, rfl⟩ := hrel.land hd
      obtain ⟨j, hj⟩ := hg.decl D hD
      exact ⟨j, mem_univ _, hj.owner.symm.trans (Option.some.inj hra)⟩
  · -- clause 10
    intro i _ q hq r' hr'
    rw [hrz] at hq
    obtain ⟨q₀, hq₀, hrel⟩ := rel_of_mem hg hq
    cases hd : D4.demand q₀.1
    · rw [hrel.same hd] at hr' ⊢
      obtain ⟨j, hj, h1, h2⟩ := v10 i (mem_univ _) q₀ hq₀ r' hr'
      exact ⟨j, hj, by rw [hrids]; exact h1, h2⟩
    · obtain ⟨a', D, f, k, hD, hfk, -, rfl⟩ := hrel.land hd
      obtain ⟨j, hj⟩ := hg.decl D hD
      obtain ⟨y, hy, hyr, -⟩ := hj.carrier f (mem_of_zipIdx hfk) r' hr'
      refine ⟨j, mem_univ _, ?_, congrArg some hj.owner⟩
      rw [hrids]
      exact List.mem_map.mpr ⟨y, hy, hyr⟩
  · -- clause 11
    intro i _ q hq j _ htg
    rw [hrz] at hq
    obtain ⟨q₀, hq₀, hrel⟩ := rel_of_mem hg hq
    cases hd : D4.demand q₀.1
    · rw [hrel.same hd] at htg ⊢
      exact v11 i (mem_univ _) q₀ hq₀ j (mem_univ _) htg
    · obtain ⟨a', D, f, k, hD, -, -, rfl⟩ := hrel.land hd
      obtain ⟨j', hj'⟩ := hg.decl D hD
      have ho : D.owner = (π₀ j).base.tmark := Option.some.inj htg
      have hjj : j' = j := v9 j' (mem_univ _) j (mem_univ _) (hj'.owner.symm.trans ho)
      subst hjj
      change landOut D = OutK.wall ↔ (π₀ j').base.tkind = OKind.wall
      rw [landOut_wall, hj'.wall]
      simp
  · exact convRows_transfer hv hg

theorem vp_transfer {K : PhiConst2} {Pi : Finset ℕ} (hv : VP K t Pi π₀)
    (hg : Global x w π₀ qs ds t) : VP K t Pi (relandF π₀ qs) :=
  ⟨fun i => ⟨wf4_transfer hv hg i, obstacles_reland (hg.len i) (hg.rel i) (hv.1 i).2⟩,
    selfNarrow_transfer hv hg, validR2_transfer hv hg⟩

end Transfer

end CritFPTAS.CA1V2J.P7K.S2w
