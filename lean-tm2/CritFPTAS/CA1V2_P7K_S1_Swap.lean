import CritFPTAS.CA1V2_P7K_S1_Rows

/-!
# CA-1 v2, P7K, Step 1. Algebra of the row replacement

`swap` (CA1V2_P7K_S1_Defs.lean) changes one row and the fields derived from it. Everything
that the averaged target reads besides that row's own value is unchanged: signs, resolved
slots, declarations and tags, emissions and deliveries, marks; the averaged value of every
row reads its record only through the terminal, the stop gaps and the emissions
(`averagedRow_rec`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S1
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi SC.Words

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}

/-! ## Lists -/

theorem zip_set_modify {α β : Type} (l₁ : List α) (l₂ : List β) (k : ℕ) (a : α) (f : β → β) :
    (l₁.set k a).zip (l₂.modify k f) = (l₁.zip l₂).modify k (fun p => (a, f p.2)) := by
  induction l₁ generalizing l₂ k with
  | nil => simp
  | cons b l₁ ih =>
    cases l₂ with
    | nil => cases k <;> simp
    | cons c l₂ =>
      cases k with
      | zero => simp [List.modify_zero_cons]
      | succ k => simp [List.modify_succ_cons, ih]

theorem map_modify_of {α β : Type} (l : List α) (k : ℕ) (g : α → α) (f : α → β)
    (h : ∀ hk : k < l.length, f (g l[k]) = f l[k]) : (l.modify k g).map f = l.map f := by
  induction l generalizing k with
  | nil => simp
  | cons b l ih =>
    cases k with
    | zero =>
      rw [List.modify_zero_cons, List.map_cons, List.map_cons]
      exact congrArg (· :: _) (h (by simp))
    | succ k =>
      rw [List.modify_succ_cons, List.map_cons, List.map_cons]
      exact congrArg _ (ih k fun hk => h (by simp [hk]))

theorem filterMap_modify_of {α β : Type} (l : List α) (k : ℕ) (g : α → α) (f : α → Option β)
    (h : ∀ hk : k < l.length, f (g l[k]) = f l[k]) : (l.modify k g).filterMap f = l.filterMap f := by
  induction l generalizing k with
  | nil => simp
  | cons b l ih =>
    cases k with
    | zero =>
      rw [List.modify_zero_cons, List.filterMap_cons, List.filterMap_cons]
      have := h (by simp)
      simp only [List.getElem_cons_zero] at this
      rw [this]
    | succ k =>
      rw [List.modify_succ_cons, List.filterMap_cons, List.filterMap_cons]
      rw [ih k fun hk => h (by simp [hk])]

theorem set_eq_modify {α : Type} (l : List α) (k : ℕ) (a : α) : l.set k a = l.modify k fun _ => a := by
  induction l generalizing k with
  | nil => simp
  | cons b l ih => cases k <;> simp [List.modify_zero_cons, List.modify_succ_cons, ih]

/-! ## Rows -/

theorem setRd_setRd (t t' : RowD) (u : RowX d) : setRd t' (setRd t u) = setRd t' u := rfl

theorem swapInc_swapInc (q : D4.Inc d) (t t' : RowD) :
    swapInc (swapInc q t) t' = swapInc q t' := rfl

theorem erx_setRd (t : RowD) (u : RowX d) : erx (setRd t u) = erx u := rfl

/-! ## Records -/

theorem rows_swapRec (I : IRec2 d) (k : ℕ) (t : RowD) :
    D4.rows (swapRec I k t) = (D4.rows I).modify k (swapInc · t) := by
  unfold D4.rows swapRec
  exact zip_set_modify _ _ _ _ _

theorem erRec_swapRec (I : IRec2 d) (k : ℕ) (t : RowD)
    (h : ∀ hk : k < I.base.rows.length, er t = er I.base.rows[k]) :
    erRec (swapRec I k t) = erRec I := by
  unfold erRec swapRec
  simp only
  have h1 : (I.base.rows.set k t).map er = I.base.rows.map er := by
    rw [set_eq_modify]
    exact map_modify_of _ _ _ _ fun hk => h hk
  have h2 : (I.rx.modify k (setRd t)).map erx = I.rx.map erx :=
    map_modify_of _ _ _ _ fun _ => rfl
  rw [h1, h2]

theorem swapRec_swapRec (I : IRec2 d) (k : ℕ) (t t' : RowD) :
    swapRec (swapRec I k t) k t' = swapRec I k t' := by
  unfold swapRec
  simp only [List.set_set, List.modify_modify_eq]
  rfl

/-- The base fields of a record that a row replacement keeps. -/
theorem swapRec_base (I : IRec2 d) (k : ℕ) (t : RowD) :
    (swapRec I k t).base.tmark = I.base.tmark ∧ (swapRec I k t).base.strPiv = I.base.strPiv ∧
      (swapRec I k t).base.term = I.base.term ∧ (swapRec I k t).base.tkind = I.base.tkind ∧
      (swapRec I k t).base.str = I.base.str ∧ (swapRec I k t).base.sgn = I.base.sgn ∧
      (swapRec I k t).base.marks = I.base.marks ∧
      (∀ K : PhiConst, (swapRec I k t).base.pad K = I.base.pad K) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem foldr_union_set {α : Type} [DecidableEq α] (l : List (Finset α)) (k : ℕ) (a : Finset α) :
    (l.set k a).foldr (· ∪ ·) ∅ ⊆ l.foldr (· ∪ ·) ∅ ∪ a := by
  induction l generalizing k with
  | nil => simp
  | cons b l ih =>
    cases k with
    | zero =>
      simp only [List.set_cons_zero, List.foldr_cons]
      intro y hy
      rcases Finset.mem_union.mp hy with hy | hy
      · exact Finset.mem_union_right _ hy
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hy)
    | succ k =>
      simp only [List.set_cons_succ, List.foldr_cons]
      intro y hy
      rcases Finset.mem_union.mp hy with hy | hy
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hy)
      · rcases Finset.mem_union.mp (ih k hy) with hy | hy
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hy)
        · exact Finset.mem_union_right _ hy

theorem forb_swapRec (I : IRec2 d) (k : ℕ) (t : RowD) :
    (swapRec I k t).base.forb ⊆ I.base.forb ∪ t.forbWin := by
  unfold IRec.forb swapRec
  simp only
  rw [List.map_set]
  exact foldr_union_set _ _ _

theorem wins_swapRec (I : IRec2 d) (k : ℕ) (t : RowD) :
    (swapRec I k t).base.wins ⊆ I.base.wins ∪ t.suppWin := by
  unfold IRec.wins swapRec
  simp only
  rw [List.map_set]
  exact foldr_union_set _ _ _

/-! ## Parts and placements -/

section Parts
variable (L : Plan d) (x : Instc d)

theorem swapPart_swapPart (P : Part d x.t) (k : ℕ) (t t' : RowD) :
    swapPart L x (swapPart L x P k t) k t' = swapPart L x P k t' := by
  unfold swapPart
  simp only [swapRec_swapRec]

theorem swap_swap (c : List (Part d x.t)) (a k : ℕ) (t t' : RowD) :
    swap L x (swap L x c a k t) a k t' = swap L x c a k t' := by
  unfold swap
  rw [List.modify_modify_eq]
  congr 1
  funext P
  exact swapPart_swapPart L x P k t t'

theorem length_swap (c : List (Part d x.t)) (a k : ℕ) (t : RowD) :
    (swap L x c a k t).length = c.length := List.length_modify _ _ _

theorem getElem?_swap (c : List (Part d x.t)) (a k : ℕ) (t : RowD) (b : ℕ) :
    (swap L x c a k t)[b]? = if a = b then (c[b]?).map (swapPart L x · k t) else c[b]? := by
  unfold swap
  rw [List.getElem?_modify]
  split_ifs <;> cases c[b]? <;> rfl

theorem swap_hist (c : List (Part d x.t)) (a k : ℕ) (t : RowD) :
    (swap L x c a k t).map Part.hist = c.map Part.hist :=
  map_modify_of _ _ _ _ fun _ => rfl

theorem map_swap_of {β : Type} (c : List (Part d x.t)) (a k : ℕ) (t : RowD) (f : Part d x.t → β)
    (h : ∀ ha : a < c.length, f (swapPart L x c[a] k t) = f c[a]) :
    (swap L x c a k t).map f = c.map f :=
  map_modify_of _ _ _ _ h

theorem flatMap_swap_of {β : Type} (c : List (Part d x.t)) (a k : ℕ) (t : RowD)
    (f : Part d x.t → List β) (h : ∀ ha : a < c.length, f (swapPart L x c[a] k t) = f c[a]) :
    (swap L x c a k t).flatMap f = c.flatMap f := by
  rw [List.flatMap_def, List.flatMap_def, map_swap_of L x c a k t f h]

theorem mem_swap {c : List (Part d x.t)} {a k : ℕ} {t : RowD} {P : Part d x.t}
    (h : P ∈ swap L x c a k t) : P ∈ c ∨ ∃ Q ∈ c, P = swapPart L x Q k t := by
  obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem h
  have hb' : b < c.length := by rwa [length_swap] at hb
  have hg := getElem?_swap L x c a k t b
  rw [List.getElem?_eq_getElem hb, List.getElem?_eq_getElem hb'] at hg
  split_ifs at hg with hab
  · simp only [Option.map_some, Option.some.injEq] at hg
    exact Or.inr ⟨_, List.getElem_mem hb', hg⟩
  · exact Or.inl (Option.some.inj hg ▸ List.getElem_mem hb')

theorem marks_swap (c : List (Part d x.t)) (a k : ℕ) (t : RowD) :
    (swap L x c a k t).map (fun P => P.recd.base.marks) = c.map fun P => P.recd.base.marks :=
  map_swap_of L x c a k t _ fun _ => rfl

end Parts

/-! ## Invariance of the factors of the averaged target -/

section Factors
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

theorem cycleSign_swapPart (P : Part d x.t) (k : ℕ) (t : RowD) :
    P7.cycleSign x (swapPart L x P k t) = P7.cycleSign x P := rfl

theorem resolved_swapPart (P : Part d x.t) (k : ℕ) (t : RowD)
    (h : ∀ hk : k < (D4.rows P.recd).length, t.slot = (D4.rows P.recd)[k].1.slot) :
    D8.resolved (swapPart L x P k t) = D8.resolved P := by
  unfold D8.resolved
  change ((D4.rows (swapRec P.recd k t)).filterMap _) = _
  rw [rows_swapRec]
  refine filterMap_modify_of _ _ _ _ fun hk => ?_
  simp only [swapInc, setRd, h hk]

theorem slotProduct_swapPart (Q : Quadrature d m) (ρ : Fin x.t → Fin m) (σ : Finset x.V)
    (P : Part d x.t) (k : ℕ) (t : RowD)
    (h : ∀ hk : k < (D4.rows P.recd).length, t.slot = (D4.rows P.recd)[k].1.slot) :
    P7.slotProduct L p x Q w ρ σ (swapPart L x P k t) = P7.slotProduct L p x Q w ρ σ P := by
  unfold P7.slotProduct
  rw [resolved_swapPart L x P k t h]
  rfl

theorem firstOfWord_map_erx (rs : List (RowX d)) (j : ℕ) :
    (firstOfWord (rs.map erx) j).map (·.rid) = (firstOfWord rs j).map (·.rid) := by
  unfold firstOfWord
  rw [List.find?_map]
  have hp : ((fun x : RowX d => decide (x.wd = j)) ∘ erx) = fun x => decide (x.wd = j) := rfl
  rw [hp, Option.map_map]
  rfl

theorem terminalFaces_erRec (I : IRec2 d) :
    D4.terminalFaces L x w (erRec I) = D4.terminalFaces L x w I := by
  unfold D4.terminalFaces
  have h1 : (firstOfWord (erRec I).rx (erRec I).base.tmark).map (·.rid) =
      (firstOfWord I.rx I.base.tmark).map (·.rid) := firstOfWord_map_erx I.rx _
  have h2 : (D4.rows (erRec I)).flatMap (D4.rowFaces L x w) = (D4.rows I).flatMap (D4.rowFaces L x w) := by
    unfold D4.rows erRec
    simp only
    rw [List.zip_map, List.flatMap_map]
    rfl
  simp only [h1, h2]
  rfl

theorem declarations_erRec (h : Replay d x.t) (I : IRec2 d) :
    D4.declarations L x w h (erRec I) = D4.declarations L x w h I := by
  unfold D4.declarations
  have h1 : (firstOfWord (erRec I).rx (erRec I).base.tmark).map (·.rid) =
      (firstOfWord I.rx I.base.tmark).map (·.rid) := firstOfWord_map_erx I.rx _
  have h2 := terminalFaces_erRec L x w I
  have h3 : ((erRec I).base.rows.filterMap (D4.tagOf x)) = I.base.rows.filterMap (D4.tagOf x) := by
    unfold erRec
    simp only
    rw [List.filterMap_map]
    rfl
  simp only [h1, h2, h3]
  rfl

theorem declarations_congr (h : Replay d x.t) {I I' : IRec2 d} (he : erRec I' = erRec I) :
    D4.declarations L x w h I' = D4.declarations L x w h I := by
  rw [← declarations_erRec L x w h I', he, declarations_erRec]

theorem tags_swapPart (P : Part d x.t) (k : ℕ) (t : RowD)
    (h : ∀ hk : k < P.recd.base.rows.length, er t = er P.recd.base.rows[k]) :
    tags L x w (swapPart L x P k t) = tags L x w P := by
  unfold tags D4.tagSets
  change (D4.declarations L x w P.hist (swapRec P.recd k t)).map _ = _
  rw [declarations_congr L x w P.hist (erRec_swapRec P.recd k t h)]

theorem emissions_swapPart (P : Part d x.t) (k : ℕ) (t : RowD)
    (h : ∀ hk : k < (D4.rows P.recd).length, t.pos = (D4.rows P.recd)[k].1.pos) :
    emissions x (swapPart L x P k t) = emissions x P := by
  unfold emissions
  change ((D4.rows (swapRec P.recd k t)).filterMap _) = _
  rw [rows_swapRec]
  refine filterMap_modify_of _ _ _ _ fun hk => ?_
  simp only [D5.emission, swapInc, setRd, h hk]

end Factors

/-! ## The averaged value of a row reads its record only through three fields -/

section Record
variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}

theorem atDepth_rec (η : Ω L p x) {I I' : IRec2 d} (hg : D5.stopGap I'.base = D5.stopGap I.base)
    (r : RowD) (i : D6.Index d x.t) (n : ℕ) (e : D8.Deform d) :
    D8.atDepth L p x w η I' r i n e = D8.atDepth L p x w η I r i n e := by
  unfold D8.atDepth
  rw [hg]

theorem before_rec (η : Ω L p x) {I I' : IRec2 d} (hg : D5.stopGap I'.base = D5.stopGap I.base)
    (r : RowD) (i : D6.Index d x.t) :
    D8.before L p x w η I' r i = D8.before L p x w η I r i := by
  unfold D8.before
  simp only [atDepth_rec η hg, hg]

theorem exempt_rec {I I' : IRec2 d} (q : D4.Inc d) (i : D6.Index d x.t)
    (he : (D4.rows I').filterMap D5.emission = (D4.rows I).filterMap D5.emission) :
    D8.exempt x ⟨w, I', q, i⟩ = D8.exempt x ⟨w, I, q, i⟩ := by
  unfold D8.exempt
  simp only
  rw [he]

theorem stoppedProb_rec {I I' : IRec2 d} (q : D4.Inc d) (i : D6.Index d x.t)
    (he : (D4.rows I').filterMap D5.emission = (D4.rows I).filterMap D5.emission)
    (D : D8.Labels x) (B : D8.Mask d) :
    D8.stoppedProb L x ⟨w, I', q, i⟩ D B = D8.stoppedProb L x ⟨w, I, q, i⟩ D B := by
  unfold D8.stoppedProb D8.massAt
  simp only [exempt_rec q i he]
  rfl

theorem change_rec (η : Ω L p x) {I I' : IRec2 d} (hg : D5.stopGap I'.base = D5.stopGap I.base)
    (q : D4.Inc d) (i : D6.Index d x.t) (B : D8.Mask d) (v : ℂ) :
    D8.change L p x η ⟨w, I', q, i⟩ B v = D8.change L p x η ⟨w, I, q, i⟩ B v := by
  unfold D8.change
  simp only [atDepth_rec η hg]
  rfl

theorem meanChange_rec (η : Ω L p x) {I I' : IRec2 d}
    (hg : D5.stopGap I'.base = D5.stopGap I.base)
    (he : (D4.rows I').filterMap D5.emission = (D4.rows I).filterMap D5.emission)
    (q : D4.Inc d) (i : D6.Index d x.t) (D : D8.Labels x) (v : ℂ) :
    P7.meanChange L p x η ⟨w, I', q, i⟩ D v = P7.meanChange L p x η ⟨w, I, q, i⟩ D v := by
  unfold P7.meanChange
  simp only [stoppedProb_rec q i he, change_rec η hg]
  rfl

theorem lawRow_rec (η : Ω L p x) {I I' : IRec2 d}
    (hg : D5.stopGap I'.base = D5.stopGap I.base)
    (he : (D4.rows I').filterMap D5.emission = (D4.rows I).filterMap D5.emission)
    (i : D6.Index d x.t) (q : D4.Inc d) (D : D8.Labels x) (v : ℂ) :
    P7.lawRow L p x w η I' i q D v = P7.lawRow L p x w η I i q D v := by
  unfold P7.lawRow
  simp only [meanChange_rec η hg he, before_rec η hg]

theorem index_rec {I I' : IRec2 d} (ht : I'.base.term = I.base.term) (q : D4.Inc d) :
    D6.index x I' q = D6.index x I q := by
  unfold D6.index
  simp only [ht]

theorem averagedRow_rec (η : Ω L p x) {I I' : IRec2 d} (ht : I'.base.term = I.base.term)
    (hg : D5.stopGap I'.base = D5.stopGap I.base)
    (he : (D4.rows I').filterMap D5.emission = (D4.rows I).filterMap D5.emission)
    (q : D4.Inc d) (D : D8.Labels x) :
    P7.averagedRow L p x w η (I', q) D = P7.averagedRow L p x w η (I, q) D := by
  unfold P7.averagedRow
  simp only [index_rec ht q]
  cases D6.index x I q with
  | none => rfl
  | some i => simp only [lawRow_rec η hg he]

theorem stopGap_swapRec (I : IRec2 d) (k : ℕ) (t : RowD) :
    D5.stopGap (swapRec I k t).base = D5.stopGap I.base := by
  funext i
  unfold D5.stopGap
  rfl

theorem averagedRow_swapRec (η : Ω L p x) (I : IRec2 d) (k : ℕ) (t : RowD)
    (hp : ∀ hk : k < (D4.rows I).length, t.pos = (D4.rows I)[k].1.pos)
    (q : D4.Inc d) (D : D8.Labels x) :
    P7.averagedRow L p x w η (swapRec I k t, q) D = P7.averagedRow L p x w η (I, q) D := by
  have he : (D4.rows (swapRec I k t)).filterMap D5.emission = (D4.rows I).filterMap D5.emission := by
    rw [rows_swapRec]
    refine filterMap_modify_of _ _ _ _ fun hk => ?_
    simp only [D5.emission, swapInc, setRd, hp hk]
  exact averagedRow_rec η (swapRec_base I k t).2.2.1 (stopGap_swapRec I k t) he q D

end Record

end CritFPTAS.CA1V2J.P7K.S1
end
