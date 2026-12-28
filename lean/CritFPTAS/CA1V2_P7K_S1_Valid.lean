import CritFPTAS.CA1V2_P7K_S1_Closure

/-!
# CA-1 v2, P7K, Step 1. Validity under the row replacement

`validNF` of a placement depends on a row's term and face only through the (B22) windows
(`validNF_swap`): a menu entry whose window passes `winOK` keeps `validNF`. The filter clause
of `D4.valid` is unchanged by the replacement once the filter reads labels only
(`C5_swap`, from piece 1a). The actual row of a `validNF` placement passes `winOK`
(`winOK_self`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S1
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words

set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

variable {d : ℕ}

/-! ## Lists and transport -/

theorem mem_modify_of {α : Type} {l : List α} {k : ℕ} {f : α → α} {y : α} (h : y ∈ l.modify k f) :
    y ∈ l ∨ ∃ hk : k < l.length, y = f l[k] := by
  by_cases hk : k < l.length
  · rw [modify_eq_set_of l k f hk] at h
    rcases List.mem_or_eq_of_mem_set h with h | h
    · exact Or.inl h
    · exact Or.inr ⟨hk, h⟩
  · rw [List.modify_eq_self (by omega)] at h
    exact Or.inl h

theorem transport_fin {X : Type} (Q : ∀ n, (Fin n → X) → Prop) {m n : ℕ} (e : m = n)
    (f : Fin m → X) : Q m f ↔ Q n (fun i => f (Fin.cast e.symm i)) := by
  subst e; rfl

/-! ## The view of the row data -/

theorem lookupR_erx (rs : List (RowX d)) (r : ℕ) : lookupR (rs.map erx) r = (lookupR rs r).map erx := by
  unfold lookupR
  rw [List.find?_map]
  rfl

theorem firstOfWord_erx (rs : List (RowX d)) (j : ℕ) :
    firstOfWord (rs.map erx) j = (firstOfWord rs j).map erx := by
  unfold firstOfWord
  rw [List.find?_map]
  rfl

theorem arrowData_ext {A B : Probe2A2.ArrowData (ℕ ⊕ ℕ) ℕ ℕ} (h1 : A.word = B.word)
    (h2 : A.setWord = B.setWord) (h3 : A.ownSet = B.ownSet) (h4 : A.carrier = B.carrier)
    (h5 : A.out = B.out) (h6 : A.copy = B.copy) : A = B := by
  cases A; cases B; simp_all

theorem arrowView_erx (rs : List (RowX d)) : arrowView (rs.map erx) = arrowView rs := by
  have hv : viewWord (rs.map erx) = viewWord rs := by
    funext z
    cases z with
    | inl r =>
      show ((lookupR (rs.map erx) r).map (·.wd)).getD 0 = ((lookupR rs r).map (·.wd)).getD 0
      rw [lookupR_erx, Option.map_map]; rfl
    | inr w => rfl
  refine arrowData_ext hv rfl hv ?_ ?_ ?_
  · funext w
    show (match firstOfWord (rs.map erx) w with
      | some x => (Sum.inl x.rid : ℕ ⊕ ℕ)
      | none => .inr w) = match firstOfWord rs w with
      | some x => .inl x.rid
      | none => .inr w
    rw [firstOfWord_erx]
    cases firstOfWord rs w <;> rfl
  · funext z
    cases z with
    | inl r =>
      show ((lookupR (rs.map erx) r).map outOf).getD .none = ((lookupR rs r).map outOf).getD .none
      rw [lookupR_erx, Option.map_map]; rfl
    | inr _ => rfl
  · funext z
    cases z with
    | inl r =>
      show ((lookupR (rs.map erx) r).map (·.cp)).getD false = ((lookupR rs r).map (·.cp)).getD false
      rw [lookupR_erx, Option.map_map]; rfl
    | inr _ => rfl

theorem convRows_congr {rs rs' : List (RowX d)} (h : rs'.map erx = rs.map erx) :
    ConvRows rs' ↔ ConvRows rs := by
  unfold ConvRows
  rw [← arrowView_erx rs', h, arrowView_erx]

/-! ## Records related by a replacement -/

section Records
variable (K : PhiConst2)

theorem aux_le_cost (I : IRec d) (h : I.aux = (I.rows.map D4.auxGrade).sum) : I.aux ≤ I.cost K.toV1 := by
  rw [h]
  have hk : ∀ r : RowD, D4.auxGrade r ≤ r.kappa := by
    intro r
    unfold D4.auxGrade RowD.kappa
    cases r.term <;> simp <;> omega
  have : (I.rows.map D4.auxGrade).sum ≤ (I.rows.map RowD.kappa).sum :=
    List.sum_le_sum fun r _ => hk r
  unfold IRec.cost
  omega

theorem isStatic_false {r : RowD} (h : D4.short r = true) : r.isStatic = false := by
  unfold RowD.isStatic
  unfold D4.short at h
  cases hc : r.ch <;> simp_all

theorem rowWord_swapRec (I : IRec2 d) (k : ℕ) (t r : RowD) :
    (swapRec I k t).base.rowWord r = I.base.rowWord r := rfl

theorem rowCouple_swap (B : IRec d) {r t : RowD} (u : RowX d) (he : er t = er r) :
    RowCouple B t (setRd t u) ↔ RowCouple B r u := by
  obtain ⟨hp, hc, -, -, -, -, -, -, hw⟩ := er_fields he
  simp only [wf, Prod.mk.injEq] at hw
  obtain ⟨ht, hd, -⟩ := hw
  unfold RowCouple IRec.rowWord
  simp only [setRd, ht, hc, hd, hp]

theorem tgts_swapRec (I : IRec2 d) (k : ℕ) (t : RowD)
    (h : ∀ hk : k < I.base.rows.length, t.tgt = I.base.rows[k].tgt) :
    (swapRec I k t).base.tgts = I.base.tgts := by
  unfold IRec.tgts swapRec
  simp only
  rw [set_eq_modify, filterMap_modify_of _ _ _ _ fun hk => by simp only [h hk]]

/-- **`WF4` survives the replacement by a menu entry.** -/
theorem wf4_swapRec (tt : ℕ) (hC : 1 ≤ K.Caux) {I : IRec2 d} (hW : WF4 K tt I) {k : ℕ}
    {q : D4.Inc d} (hq : (D4.rows I)[k]? = some q) (hsh : D4.short q.1 = true) {t : RowD}
    (he : er t = er q.1) (htraj : t.traj = legsEdgeCount t)
    (halt : t.alt = none ∨ ∃ hh b, t.alt = some (hh, b) ∧ 1 ≤ hh ∧ t.pos + hh ≤ tt) :
    WF4 K tt (swapRec I k t) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hW
  obtain ⟨hr, hx⟩ := getElem?_zip_some hq
  obtain ⟨hkr, hrk⟩ := List.getElem?_eq_some_iff.mp hr
  obtain ⟨hkx, hxk⟩ := List.getElem?_eq_some_iff.mp hx
  have hwf := (er_fields he).2.2.2.2.2.2.2.2
  have htgt : t.tgt = q.1.tgt := congrArg Prod.fst hwf
  have hsw : D4.rows (swapRec I k t) = (D4.rows I).modify k (swapInc · t) := rows_swapRec I k t
  have hsupp : (swapRec I k t).base.wins ∪ (swapRec I k t).base.tgts ⊆ I.base.wins ∪ I.base.tgts ∪
      range (tt + 1) := by
    intro z hz
    rw [tgts_swapRec I k t (fun hk => by rw [hrk]; exact htgt)] at hz
    rcases Finset.mem_union.mp hz with hz | hz
    · rcases Finset.mem_union.mp (wins_swapRec I k t hz) with hz | hz
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hz)
      · apply Finset.mem_union_right
        unfold RowD.suppWin at hz
        rcases halt with ha | ⟨hh, b, ha, -, hb⟩
        · rw [ha] at hz; simp at hz
        · rw [ha] at hz
          simp only [Finset.mem_Icc] at hz
          exact Finset.mem_range.mpr (by omega)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hz)
  refine ⟨?_, h2, h3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (I.rx.modify k (setRd t)).length = (I.base.rows.set k t).length
    rw [List.length_modify, List.length_set, h1]
  · intro r hr'
    rcases List.mem_or_eq_of_mem_set hr' with hr' | rfl
    · exact h4 r hr'
    · exact htraj
  · have ha := aux_le_cost K (swapRec I k t).base rfl
    calc (swapRec I k t).base.aux ≤ (swapRec I k t).base.cost K.toV1 := ha
      _ ≤ K.Caux * (swapRec I k t).base.cost K.toV1 := Nat.le_mul_of_pos_left _ hC
  · intro pr hpr hrd
    change pr ∈ D4.rows (swapRec I k t) at hpr
    rw [hsw] at hpr
    rcases mem_modify_of hpr with hpr | ⟨_, rfl⟩
    · exact h6 pr hpr hrd
    · simp only [swapInc, setRd] at hrd ⊢
      split_ifs at hrd with hz
      · exact hz
      · simp at hrd
  · intro hi
    exfalso
    have hmem : t ∈ (swapRec I k t).base.rows := List.mem_set hkr t
    unfold IRec.implicitShape at hi
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hi
    have := hi.1.1.2 t hmem
    rw [isStatic_false (by rw [short_of_er he]; exact hsh)] at this
    exact absurd this (by decide)
  · unfold SuppOK4 at h8 ⊢
    have htk : (swapRec I k t).base.tkind = I.base.tkind := rfl
    rw [htk]
    split_ifs at h8 ⊢ with hwall
    · refine ⟨h8.1, fun z hz => ?_⟩
      rcases Finset.mem_union.mp (hsupp hz) with hz | hz
      · exact h8.2 hz
      · exact hz
    · intro z hz
      unfold IRec.supp at hz h8
      rcases Finset.mem_union.mp hz with hz | hz
      · rcases Finset.mem_union.mp hz with hz | hz
        · exact h8 (Finset.mem_union_left _ (Finset.mem_union_left _ hz))
        · rcases Finset.mem_union.mp (hsupp (Finset.mem_union_left _ hz)) with hz | hz
          · rcases Finset.mem_union.mp hz with hz | hz
            · exact h8 (Finset.mem_union_left _ (Finset.mem_union_right _ hz))
            · exact h8 (Finset.mem_union_right _ hz)
          · exact hz
      · rcases Finset.mem_union.mp (hsupp (Finset.mem_union_right _ hz)) with hz | hz
        · rcases Finset.mem_union.mp hz with hz | hz
          · exact h8 (Finset.mem_union_left _ (Finset.mem_union_right _ hz))
          · exact h8 (Finset.mem_union_right _ hz)
        · exact hz
  · intro pr hpr
    change pr ∈ D4.rows (swapRec I k t) at hpr
    rw [hsw] at hpr
    rcases mem_modify_of hpr with hpr | ⟨hk', rfl⟩
    · exact (h9 pr hpr : RowCouple I.base pr.1 pr.2)
    · have hq' : (D4.rows I)[k] = q := by
        have := List.getElem?_eq_getElem hk'
        rw [hq] at this; exact (Option.some.inj this).symm
      show RowCouple (swapRec I k t).base t (setRd t (D4.rows I)[k].2)
      rw [hq']
      exact (rowCouple_swap _ q.2 he).mpr (h9 q (List.mem_of_getElem? hq))
  · intro u hu v hv
    have hcp : ∀ y ∈ I.rx.modify k (setRd t), ∃ y' ∈ I.rx, y.cp = y'.cp := by
      intro y hy
      rcases mem_modify_of hy with hy | ⟨hk', rfl⟩
      · exact ⟨y, hy, rfl⟩
      · exact ⟨_, List.getElem_mem hk', rfl⟩
    obtain ⟨u', hu', e1⟩ := hcp u hu
    obtain ⟨v', hv', e2⟩ := hcp v hv
    rw [e1, e2]; exact h10 u' hu' v' hv'

theorem obstacles_swapRec (Pi : Finset ℕ) {I : IRec2 d} (h : D4.obstacles K Pi I) (k : ℕ) (t : RowD)
    (hw : Disjoint t.forbWin (wallMk Pi)) : D4.obstacles K Pi (swapRec I k t) := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨Finset.disjoint_of_subset_left (forb_swapRec I k t) (Finset.disjoint_union_left.mpr ⟨h1, hw⟩), h2⟩

end Records

/-! ## Families of records related by the replacement -/

section Family
variable (K : PhiConst2)

theorem tgts_erRec (I : IRec2 d) : (erRec I).base.tgts = I.base.tgts := by
  unfold IRec.tgts erRec
  simp only
  rw [List.filterMap_map]
  rfl

theorem rows_erRec (I : IRec2 d) :
    D4.rows (erRec I) = (D4.rows I).map fun p => (er p.1, erx p.2) := by
  unfold D4.rows erRec
  simp only
  rw [List.zip_map]
  rfl

theorem mem_rows_of_erRec {I I' : IRec2 d} (he : erRec I' = erRec I) {q' : D4.Inc d}
    (hq : q' ∈ D4.rows I') : ∃ q ∈ D4.rows I, er q.1 = er q'.1 ∧ erx q.2 = erx q'.2 := by
  have h := congrArg D4.rows he
  rw [rows_erRec, rows_erRec] at h
  have hm : (er q'.1, erx q'.2) ∈ (D4.rows I).map fun p => (er p.1, erx p.2) := by
    rw [← h]; exact List.mem_map.mpr ⟨q', hq, rfl⟩
  obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at hqe
  exact ⟨q, hq, hqe.1, hqe.2⟩

theorem mem_baseRows_of_erRec {I I' : IRec2 d} (he : erRec I' = erRec I) {r' : RowD}
    (hr : r' ∈ I'.base.rows) : ∃ r ∈ I.base.rows, er r = er r' := by
  have h : I'.base.rows.map er = I.base.rows.map er := congrArg (fun J => J.base.rows) he
  have hm : er r' ∈ I.base.rows.map er := by rw [← h]; exact List.mem_map.mpr ⟨r', hr, rfl⟩
  obtain ⟨r, hr, hre⟩ := List.mem_map.mp hm
  exact ⟨r, hr, hre⟩

theorem selfNarrow_transfer {n : ℕ} {π π' : Fin n → IRec2 d} (he : ∀ i, erRec (π' i) = erRec (π i))
    (hv : SelfNarrow π univ) : SelfNarrow π' univ := by
  intro i _ q' hq' htg
  obtain ⟨q, hq, h1, h2⟩ := mem_rows_of_erRec (he i) hq'
  have htm : (π' i).base.tmark = (π i).base.tmark := congrArg (fun J => J.base.tmark) (he i)
  have hstr : (π' i).base.str = (π i).base.str := congrArg (fun J => J.base.str) (he i)
  have ht : q.1.tgt = q'.1.tgt := congrArg Prod.fst (er_fields h1).2.2.2.2.2.2.2.2
  have ho : q.2.out = q'.2.out := by have := congrArg RowX.out h2; exact this
  obtain ⟨r1, r2⟩ := hv i (mem_univ _) q hq (by rw [ht, htg, htm])
  exact ⟨by rw [← ho, r1, htm], by rw [hstr]; exact r2⟩

theorem validR2_transfer {n : ℕ} {π π' : Fin n → IRec2 d} {W : Finset ℕ}
    (he : ∀ i, erRec (π' i) = erRec (π i)) (hm : ∀ i, (π' i).base.marks = (π i).base.marks)
    (hf : ∀ i, (π' i).base.forb ⊆ (π i).base.forb ∪ W) (hW : ∀ j, Disjoint (π j).base.marks W)
    {filt filt' : IRec2 d → IRec2 d → Prop} (hfilt : ∀ i j, filt (π i) (π j) → filt' (π' i) (π' j))
    (hv : SC.KID.ValidR2NoL3 K π filt univ) : SC.KID.ValidR2NoL3 K π' filt' univ := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ := hv
  have hpad : ∀ i, (π' i).base.pad K.toV1 = (π i).base.pad K.toV1 := fun i =>
    congrArg (fun J => J.base.pad K.toV1) (he i)
  have htm : ∀ i, (π' i).base.tmark = (π i).base.tmark := fun i =>
    congrArg (fun J => J.base.tmark) (he i)
  have htk : ∀ i, (π' i).base.tkind = (π i).base.tkind := fun i =>
    congrArg (fun J => J.base.tkind) (he i)
  have htg : ∀ i, (π' i).base.tgts = (π i).base.tgts := fun i => by
    rw [← tgts_erRec (π' i), he i, tgts_erRec]
  have hrx : ∀ i, (π' i).rx.map erx = (π i).rx.map erx := fun i => congrArg IRec2.rx (he i)
  have hrid : ∀ i, (π' i).rids = (π i).rids := fun i => by
    have := congrArg (List.map RowX.rid) (hrx i)
    simpa [List.map_map, IRec2.rids, Function.comp_def, erx] using this
  have hwd : ∀ i, (π' i).words = (π i).words := fun i => by
    have := congrArg (List.map RowX.wd) (hrx i)
    unfold IRec2.words
    simp only [List.map_map, Function.comp_def, erx] at this
    rw [this]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj hij; rw [hpad, hpad]; exact c1 i hi j hj hij
  · intro i hi j hj
    rw [hm]
    exact Finset.disjoint_of_subset_right (hf i) (Finset.disjoint_union_right.mpr ⟨c2 i hi j hj, hW j⟩)
  · intro i hi r hr hch
    obtain ⟨r₀, hr₀, hre⟩ := mem_baseRows_of_erRec (he i) hr
    have hf' := er_fields hre
    have ht : r₀.tgt = r.tgt := congrArg Prod.fst hf'.2.2.2.2.2.2.2.2
    rw [← ht]
    exact c3 i hi r₀ hr₀ (by rw [hf'.2.1]; exact hch)
  · intro i hi a ha
    rw [htg] at ha
    obtain ⟨j, hj, hja⟩ := c4 i hi a ha
    exact ⟨j, hj, by rw [htm]; exact hja⟩
  · intro i hi j hj hij
    rw [htm, htg] at hij
    exact hfilt i j (c5 i hi j hj (by rcases hij with h | h; exact Or.inl h; exact Or.inr h))
  · intro i hi; rw [hrid]; exact c6 i hi
  · intro i hi j hj hij; rw [hrid, hrid]; exact c7 i hi j hj hij
  · intro i hi j hj hij; rw [hwd, hwd]; exact c8 i hi j hj hij
  · intro i hi j hj hij; rw [htm, htm] at hij; exact c9 i hi j hj hij
  · intro i hi q' hq' r' hr'
    obtain ⟨q, hq, h1, h2⟩ := mem_rows_of_erRec (he i) hq'
    have hrc : q.2.rcv = q'.2.rcv := by have := congrArg RowX.rcv h2; exact this
    have ht : q.1.tgt = q'.1.tgt := congrArg Prod.fst (er_fields h1).2.2.2.2.2.2.2.2
    obtain ⟨j, hj, hj1, hj2⟩ := c10 i hi q hq r' (by rw [hrc]; exact hr')
    exact ⟨j, hj, by rw [hrid]; exact hj1, by rw [← ht, htm]; exact hj2⟩
  · intro i hi q' hq' j hj htj
    obtain ⟨q, hq, h1, h2⟩ := mem_rows_of_erRec (he i) hq'
    have ho : q.2.out = q'.2.out := by have := congrArg RowX.out h2; exact this
    have ht : q.1.tgt = q'.1.tgt := congrArg Prod.fst (er_fields h1).2.2.2.2.2.2.2.2
    rw [← ho, htk]
    exact c11 i hi q hq j hj (by rw [ht, htj, htm])
  · refine (convRows_congr ?_).mpr c12
    unfold rowsOf
    rw [List.map_flatMap, List.map_flatMap]
    exact congrArg (fun f => List.flatMap f _) (funext hrx)

end Family

/-! ## Placements -/

section Placements
variable {L : Plan d} {x : Instc d} {w : Word d x.t}

theorem placed_swap (c : List (Part d x.t)) (a k : ℕ) (t : RowD) (i : Fin c.length) :
    D4.placed (swap L x c a k t) (Fin.cast (length_swap L x c a k t).symm i) =
      if i.val = a then swapRec (D4.placed c i) k t else D4.placed c i := by
  unfold D4.placed
  simp only [List.get_eq_getElem, Fin.coe_cast]
  have h := getElem?_swap L x c a k t i
  rw [List.getElem?_eq_getElem (by simpa [length_swap] using i.isLt),
    List.getElem?_eq_getElem i.isLt] at h
  by_cases hia : i.val = a
  · rw [if_pos hia.symm] at h
    rw [if_pos hia, Option.some.inj h]
    rfl
  · rw [if_neg (Ne.symm hia)] at h
    rw [if_neg hia, Option.some.inj h]

/-- The filter clause of `D4.valid`. -/
def C5 (L : Plan d) (x : Instc d) (w : Word d x.t) (c : List (Part d x.t)) : Prop :=
  ∀ i ∈ (univ : Finset (Fin c.length)), ∀ j ∈ (univ : Finset (Fin c.length)),
    (i = j ∨ (D4.placed c j).base.tmark ∈ (D4.placed c i).base.tgts) →
      D4.filterPair L x w (D4.placed c i) (D4.placed c j)

theorem valid_iff (c : List (Part d x.t)) : D4.valid L x w c ↔ validNF L x w c ∧ C5 L x w c := by
  unfold D4.valid validNF SC.KID.ValidR2NoL3 C5
  constructor
  · rintro ⟨h1, h2, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩
    exact ⟨⟨h1, h2, a1, a2, a3, a4, fun _ _ _ _ _ => trivial, a6, a7, a8, a9, a10, a11, a12⟩, a5⟩
  · rintro ⟨⟨h1, h2, a1, a2, a3, a4, -, a6, a7, a8, a9, a10, a11, a12⟩, a5⟩
    exact ⟨h1, h2, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩

section Row
variable {c : List (Part d x.t)} {a k : ℕ} {P : Part d x.t} {q : D4.Inc d} {t : RowD}

theorem erRec_family (hP : c[a]? = some P) (hq : (D4.rows P.recd)[k]? = some q) (he : er t = er q.1)
    (i : Fin c.length) :
    erRec (if i.val = a then swapRec (D4.placed c i) k t else D4.placed c i) = erRec (D4.placed c i) := by
  split_ifs with hia
  · refine erRec_swapRec _ _ _ fun hk => ?_
    have hPi : D4.placed c i = P.recd := by
      unfold D4.placed
      have : c[i.val]? = some P := hia ▸ hP
      rw [List.getElem?_eq_getElem i.isLt] at this
      simp only [List.get_eq_getElem, Option.some.inj this]
    obtain ⟨hr, -⟩ := getElem?_zip_some hq
    have h3 : (D4.placed c i).base.rows[k]? = some q.1 := by rw [hPi]; exact hr
    rw [List.getElem?_eq_getElem hk] at h3
    rw [Option.some.inj h3]; exact he
  · rfl

/-- **`validNF` survives the replacement by an allowed menu entry.** -/
theorem validNF_swap (hC : 1 ≤ L.block.Caux) (hv : validNF L x w c)
    (hP : c[a]? = some P) (hq : (D4.rows P.recd)[k]? = some q) (hsh : D4.short q.1 = true)
    {s : Fin d} {dir : Bool} (ht : t ∈ rowMenu L x w s dir q.1) (hwin : winOK x w c t) :
    validNF L x w (swap L x c a k t) := by
  have he : er t = er q.1 := er_of_mem ht
  have htraj := traj_of_mem ht
  have halt : t.alt = none ∨ ∃ hh b, t.alt = some (hh, b) ∧ 1 ≤ hh ∧ t.pos + hh ≤ x.t := by
    rcases alt_of_mem ht with h | ⟨-, -, h⟩
    · exact Or.inl h
    · exact Or.inr h
  obtain ⟨hv1, hv2, hv3⟩ := hv
  have hPmem : P ∈ c := List.mem_of_getElem? hP
  refine ⟨?_, ?_, ?_⟩
  · intro P' hP'
    obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hP'
    have hb' : b < c.length := by simpa [length_swap] using hb
    have hg := getElem?_swap L x c a k t b
    rw [List.getElem?_eq_getElem hb, List.getElem?_eq_getElem hb'] at hg
    split_ifs at hg with hab
    · subst hab
      rw [List.getElem?_eq_getElem hb'] at hP
      simp only [Option.map_some, Option.some.injEq] at hg
      have hPa : c[a] = P := Option.some.inj hP
      rw [hg, hPa]
      obtain ⟨w4, ob⟩ := hv1 P hPmem
      exact ⟨wf4_swapRec L.block x.t hC w4 hq hsh he htraj halt,
        obstacles_swapRec L.block _ ob k t hwin.2⟩
    · rw [Option.some.inj hg]; exact hv1 _ (List.getElem_mem hb')
  · have hT := (transport_fin (fun n π => SelfNarrow (d := d) π univ) (length_swap L x c a k t)
      (D4.placed (swap L x c a k t))).mpr
    apply hT
    simp only [placed_swap]
    exact selfNarrow_transfer (erRec_family hP hq he) hv2
  · have hT := (transport_fin (fun n π => SC.KID.ValidR2NoL3 (d := d) L.block π (fun _ _ => True) univ)
      (length_swap L x c a k t) (D4.placed (swap L x c a k t))).mpr
    apply hT
    simp only [placed_swap]
    refine validR2_transfer L.block (W := t.forbWin) (erRec_family hP hq he) (fun i => ?_) (fun i => ?_)
      (fun j => ?_) (fun _ _ _ => trivial) hv3
    · split_ifs <;> rfl
    · split_ifs
      · exact forb_swapRec _ _ _
      · exact Finset.subset_union_left
    · exact hwin.1 _ (List.get_mem c j)

theorem C5_swap (h1a : ∀ I I' J J' : IRec2 d, erRec I = erRec I' → erRec J = erRec J' →
      (D4.filterPair L x w I J ↔ D4.filterPair L x w I' J'))
    (hP : c[a]? = some P) (hq : (D4.rows P.recd)[k]? = some q) (he : er t = er q.1) :
    C5 L x w (swap L x c a k t) ↔ C5 L x w c := by
  have hT := transport_fin (fun n π => ∀ i ∈ (univ : Finset (Fin n)), ∀ j ∈ (univ : Finset (Fin n)),
      (i = j ∨ (π j).base.tmark ∈ (π i).base.tgts) → D4.filterPair (d := d) L x w (π i) (π j))
    (length_swap L x c a k t) (D4.placed (swap L x c a k t))
  unfold C5
  rw [hT]
  simp only [placed_swap]
  have hf := erRec_family hP hq he
  have htm : ∀ i : Fin c.length,
      (if i.val = a then swapRec (D4.placed c i) k t else D4.placed c i).base.tmark =
        (D4.placed c i).base.tmark := fun i => by split_ifs <;> rfl
  have htg : ∀ i : Fin c.length,
      (if i.val = a then swapRec (D4.placed c i) k t else D4.placed c i).base.tgts =
        (D4.placed c i).base.tgts := fun i => by
    rw [← tgts_erRec, hf i, tgts_erRec]
  constructor
  · intro h i hi j hj hij
    have := h i hi j hj (by rw [htm, htg]; exact hij)
    exact (h1a _ _ _ _ (hf i).symm (hf j).symm).mpr this
  · intro h i hi j hj hij
    rw [htm, htg] at hij
    exact (h1a _ _ _ _ (hf i).symm (hf j).symm).mp (h i hi j hj hij)

theorem forbWin_sub (l : List RowD) (r : RowD) (h : r ∈ l) :
    r.forbWin ⊆ (l.map RowD.forbWin).foldr (· ∪ ·) ∅ := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Finset.subset_union_left
    · exact (ih h).trans Finset.subset_union_right

theorem winOK_self (hv : validNF L x w c) (hP : c[a]? = some P) (hq : (D4.rows P.recd)[k]? = some q) :
    winOK x w c q.1 := by
  obtain ⟨hv1, -, -, hv2, -⟩ := hv
  obtain ⟨hr, -⟩ := getElem?_zip_some hq
  have hmem : q.1 ∈ P.recd.base.rows := List.mem_of_getElem? hr
  have hsub : q.1.forbWin ⊆ P.recd.base.forb := by
    unfold IRec.forb
    exact forbWin_sub _ _ hmem
  obtain ⟨ha, hPa⟩ := List.getElem?_eq_some_iff.mp hP
  refine ⟨fun P' hP' => ?_, ?_⟩
  · obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hP'
    have := hv2 ⟨a, ha⟩ (mem_univ _) ⟨b, hb⟩ (mem_univ _)
    unfold D4.placed at this
    simp only [List.get_eq_getElem, hPa] at this
    exact Finset.disjoint_of_subset_right hsub this
  · have := (hv1 P (List.mem_of_getElem? hP)).2.1
    exact Finset.disjoint_of_subset_left hsub this

end Row

end Placements

end CritFPTAS.CA1V2J.P7K.S1
end
