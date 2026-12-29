import CritFPTAS.CA1V2_P7K_I

/-!
# CA-1 v2, P7K, Step 3 (base). Scalar destinations and the strip of an emitted part

`D4.land` and `D4.matchInput` change only the arrow data of an incidence (`tgt`, `decl`,
`wit` of the row, `out`, `rcv` of its v2 datum); `D4.eraseRow`/`D4.eraseOut` reset them.
Every other datum read by `D4.emit`, `D4.declarations`, `D4.obstacles` and the window
tests is untouched (`Same`). Hence `D4.strip` of an emitted part is the part emitted from
the erased frame (`strip_emit`, cover.md:30–32; CA1V2_D4.lean:790–809).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S3w
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}

/-! ## Lists -/

theorem product_map_iff {α β : Type} {xs : List α} {f : α → List β} {ys : List β} :
    ys ∈ D4.product (xs.map f) ↔ List.Forall₂ (fun a b => b ∈ f a) xs ys := by
  induction xs generalizing ys with
  | nil =>
    simp only [List.map_nil, D4.product, List.mem_singleton]
    constructor
    · rintro rfl
      exact .nil
    · intro h
      cases h
      rfl
  | cons a l ih =>
    rw [List.map_cons, D4.product]
    constructor
    · intro hm
      obtain ⟨b, hb, hs⟩ := List.mem_flatMap.mp hm
      obtain ⟨bs, hbs, rfl⟩ := List.mem_map.mp hs
      exact .cons hb (ih.mp hbs)
    · intro h
      cases h with
      | cons hb hr => exact List.mem_flatMap.mpr ⟨_, hb, List.mem_map.mpr ⟨_, ih.mpr hr, rfl⟩⟩

theorem product_iff {α : Type} {ls : List (List α)} {ys : List α} :
    ys ∈ D4.product ls ↔ List.Forall₂ (fun a b => b ∈ a) ls ys := by
  have h := product_map_iff (xs := ls) (f := id) (ys := ys)
  simpa using h

theorem forall₂_map_eq {α β γ : Type} {R : α → β → Prop} {u : α → γ} {v : β → γ}
    (h : ∀ a b, R a b → v b = u a) {xs : List α} {ys : List β} (hf : List.Forall₂ R xs ys) :
    ys.map v = xs.map u := by
  induction hf with
  | nil => rfl
  | cons hab _ ih => rw [List.map_cons, List.map_cons, h _ _ hab, ih]

theorem forall₂_mem {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (hf : List.Forall₂ R xs ys) {b : β} (hb : b ∈ ys) : ∃ a ∈ xs, R a b := by
  induction hf with
  | nil => simp at hb
  | cons hab _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨a, ha, h⟩ := ih hb
      exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

theorem forall₂_mem_left {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (hf : List.Forall₂ R xs ys) {a : α} (ha : a ∈ xs) : ∃ b ∈ ys, R a b := by
  induction hf with
  | nil => simp at ha
  | cons hab _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨b, hb, h⟩ := ih ha
      exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

theorem forall₂_imp {α β : Type} {R S : α → β → Prop} {xs : List α} {ys : List β}
    (hf : List.Forall₂ R xs ys) (h : ∀ a ∈ xs, ∀ b ∈ ys, R a b → S a b) :
    List.Forall₂ S xs ys := by
  induction hf with
  | nil => exact .nil
  | cons hab _ ih =>
    exact .cons (h _ (List.mem_cons_self ..) _ (List.mem_cons_self ..) hab)
      (ih fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))

theorem forall₂_map_right {α β γ : Type} {R : α → γ → Prop} {xs : List α} {ys : List β}
    (f : β → γ) : List.Forall₂ R xs (ys.map f) ↔ List.Forall₂ (fun a b => R a (f b)) xs ys := by
  induction ys generalizing xs with
  | nil => cases xs <;> simp
  | cons b ys ih =>
    cases xs with
    | nil => simp
    | cons a xs => simp [ih]

theorem forall₂_length {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (hf : List.Forall₂ R xs ys) : xs.length = ys.length := hf.length_eq

/-! ## Arrow data -/

/-- A row with its arrow data reset. -/
def coreRow (r : RowD) : RowD := {r with tgt := none, decl := none, wit := none}

/-- A v2 datum with its arrow data reset. -/
def coreX (u : RowX d) : RowX d := {u with out := .none, rcv := none}

/-- Two incidences that differ at most in their arrow data. -/
def Same (q q' : D4.Inc d) : Prop := coreRow q'.1 = coreRow q.1 ∧ coreX q'.2 = coreX q.2

theorem Same.refl (q : D4.Inc d) : Same q q := ⟨rfl, rfl⟩

theorem Same.trans {q q' q'' : D4.Inc d} (h : Same q q') (h' : Same q' q'') : Same q q'' :=
  ⟨h'.1.trans h.1, h'.2.trans h.2⟩

theorem Same.symm {q q' : D4.Inc d} (h : Same q q') : Same q' q := ⟨h.1.symm, h.2.symm⟩

section Fields
variable {q q' : D4.Inc d} (h : Same q q')
include h

theorem Same.pos : q'.1.pos = q.1.pos := by have e := congrArg RowD.pos h.1; exact e
theorem Same.ch : q'.1.ch = q.1.ch := by have e := congrArg RowD.ch h.1; exact e
theorem Same.term : q'.1.term = q.1.term := by have e := congrArg RowD.term h.1; exact e
theorem Same.alt : q'.1.alt = q.1.alt := by have e := congrArg RowD.alt h.1; exact e
theorem Same.traj : q'.1.traj = q.1.traj := by have e := congrArg RowD.traj h.1; exact e
theorem Same.rho : q'.1.rho = q.1.rho := by have e := congrArg RowD.rho h.1; exact e
theorem Same.qry : q'.1.qry = q.1.qry := by have e := congrArg RowD.qry h.1; exact e
theorem Same.slot : q'.1.slot = q.1.slot := by have e := congrArg RowD.slot h.1; exact e
theorem Same.site : q'.1.site = q.1.site := by have e := congrArg RowD.site h.1; exact e
theorem Same.phase : q'.1.phase = q.1.phase := by have e := congrArg RowD.phase h.1; exact e
theorem Same.matIO : q'.1.matIO = q.1.matIO := by have e := congrArg RowD.matIO h.1; exact e
theorem Same.legs : q'.1.legs = q.1.legs := by have e := congrArg RowD.legs h.1; exact e
theorem Same.tag : q'.1.tag = q.1.tag := by have e := congrArg RowD.tag h.1; exact e
theorem Same.rid : q'.2.rid = q.2.rid := by have e := congrArg RowX.rid h.2; exact e
theorem Same.wd : q'.2.wd = q.2.wd := by have e := congrArg RowX.wd h.2; exact e
theorem Same.cp : q'.2.cp = q.2.cp := by have e := congrArg RowX.cp h.2; exact e
theorem Same.nm : q'.2.nm = q.2.nm := by have e := congrArg RowX.nm h.2; exact e
theorem Same.rd : q'.2.rd = q.2.rd := by have e := congrArg RowX.rd h.2; exact e
theorem Same.em : q'.2.em = q.2.em := by have e := congrArg RowX.em h.2; exact e

theorem Same.row {α : Sort*} (f : RowD → α) (hf : ∀ r, f (coreRow r) = f r) :
    f q'.1 = f q.1 := by
  rw [← hf q'.1, h.1, hf]

theorem Same.inc {α : Sort*} (f : D4.Inc d → α) (hf : ∀ r u, f (coreRow r, coreX u) = f (r, u)) :
    f q' = f q := by
  have e1 : f q' = f (coreRow q'.1, coreX q'.2) := (hf q'.1 q'.2).symm
  have e2 : f q = f (coreRow q.1, coreX q.2) := (hf q.1 q.2).symm
  rw [e1, e2, h.1, h.2]

end Fields

theorem same_core (q : D4.Inc d) : Same q (coreRow q.1, coreX q.2) := ⟨rfl, rfl⟩

theorem eraseRow_core (r : RowD) : coreRow (D4.eraseRow r) = coreRow r := by
  unfold D4.eraseRow
  split <;> rfl

theorem eraseOut_core (u : RowX d) : coreX (D4.eraseOut u) = coreX u := by
  unfold D4.eraseOut
  split <;> rfl

theorem same_reduced (q : D4.Inc d) : Same q (P7.reducedInc q) :=
  ⟨eraseRow_core q.1, eraseOut_core q.2⟩

variable {x : Instc d} {w : Word d x.t}

/-- The incidence written by a landing (CA1V2_D4.lean:563). -/
def landInc (x : Instc d) (w : Word d x.t) (q : D4.Inc d) (a : Key x.V)
    (D : D4.Declaration x.V) (f : D4.Face x.V) (n : ℕ) : D4.Inc d :=
  let out := if D.wall then OutK.wall else if D.str then OutK.dstr D.owner else OutK.dset D.owner
  let r := { q.1 with tgt := some D.owner, decl := some D.id, wit := some (Nat.pair (D4.baseAt x w a f) n) }
  (r, {q.2 with out := out, rcv := f.carrier})

/-- The exact landing of a demand (CA1V2_D4.lean:563). -/
theorem land_eq {q q' : D4.Inc d} {a : Key x.V} {D : D4.Declaration x.V}
    (h : D4.land x w q a D = some q') :
    (q.2.wd ≠ D.owner ∨ D.str = true) ∧ ∃ f : D4.Face x.V, ∃ n : ℕ,
      D.faces.zipIdx.find? (fun z => decide (a ∈ z.1.tags)) = some (f, n) ∧
      q' = landInc x w q a D f n := by
  unfold D4.land at h
  obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨f, n⟩, hf, h⟩ := Option.bind_eq_some_iff.mp h
  have hg : q.2.wd ≠ D.owner ∨ D.str = true := by
    by_contra hn
    simp [guard, hn] at hz
  refine ⟨hg, f, n, hf, ?_⟩
  cases h
  rfl

theorem land_some {q : D4.Inc d} {a : Key x.V} {D : D4.Declaration x.V}
    (hg : q.2.wd ≠ D.owner ∨ D.str = true) {f : D4.Face x.V} {n : ℕ}
    (hf : D.faces.zipIdx.find? (fun z => decide (a ∈ z.1.tags)) = some (f, n)) :
    D4.land x w q a D = some (landInc x w q a D f n) := by
  unfold D4.land
  simp [guard, hg, hf]
  rfl

theorem land_same {q q' : D4.Inc d} {a : Key x.V} {D : D4.Declaration x.V}
    (h : D4.land x w q a D = some q') : Same q q' := by
  obtain ⟨_, f, n, _, rfl⟩ := land_eq h
  exact ⟨rfl, rfl⟩

/-- The exact matrix match (CA1V2_D4.lean:575). -/
theorem matchInput_eq {q y q' : D4.Inc d} (h : D4.matchInput q y = some q') :
    ∃ o e o', q.1.matIO = some (o, e) ∧ y.1.matIO = some (e, o') ∧ q.2.wd ≠ y.2.wd ∧
      q' = ({q.1 with tgt := some y.2.wd}, {q.2 with out := OutK.mat, rcv := some y.2.rid}) := by
  unfold D4.matchInput at h
  cases hq : q.1.matIO with
  | none => simp [hq] at h
  | some qe =>
    obtain ⟨o, e⟩ := qe
    cases hy : y.1.matIO with
    | none => simp [hq, hy] at h
    | some ya =>
      obtain ⟨a, o'⟩ := ya
      rw [hq, hy] at h
      by_cases hg : q.2.wd ≠ y.2.wd ∧ e = a
      · obtain ⟨hw, rfl⟩ := hg
        refine ⟨o, e, o', rfl, rfl, hw, ?_⟩
        simp [guard, hw] at h
        first | exact h.symm | exact h
      · simp [guard, hg] at h

theorem matchInput_same {q y q' : D4.Inc d} (h : D4.matchInput q y = some q') : Same q q' := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := matchInput_eq h
  exact ⟨rfl, rfl⟩

theorem arrows_same {ds : List (D4.Declaration x.V)} {rs : List (D4.Inc d)} {q q' : D4.Inc d}
    (h : q' ∈ D4.arrows x w ds rs q) : Same q q' := by
  unfold D4.arrows at h
  split at h
  · obtain ⟨y, _, hy⟩ := List.mem_filterMap.mp h
    exact matchInput_same hy
  split at h
  · split at h
    · obtain ⟨D, _, hD⟩ := List.mem_filterMap.mp h
      exact land_same hD
    · simp at h
  · rw [List.mem_singleton.mp h]
    exact Same.refl q

theorem arrowsPre_same {rs : List (D4.Inc d)} {q q' : D4.Inc d} (h : q' ∈ arrowsPre rs q) :
    Same q q' := by
  unfold arrowsPre at h
  split at h
  · obtain ⟨y, _, hy⟩ := List.mem_filterMap.mp h
    exact matchInput_same hy
  · rw [List.mem_singleton.mp h]
    exact Same.refl q

/-! ## Records with the same arrow-free data -/

/-- Two records that differ at most in arrow data and the sign. -/
structure RecSame (I J : IRec2 d) : Prop where
  str : I.base.str = J.base.str
  strPiv : I.base.strPiv = J.base.strPiv
  term : I.base.term = J.base.term
  tkind : I.base.tkind = J.base.tkind
  tmark : I.base.tmark = J.base.tmark
  tslot : I.base.tslot = J.base.tslot
  dec : I.base.dec = J.base.dec
  udeg : I.base.udeg = J.base.udeg
  aux : I.base.aux = J.base.aux
  rows : I.base.rows.map coreRow = J.base.rows.map coreRow
  rx : I.rx.map coreX = J.rx.map coreX

theorem RecSame.refl (I : IRec2 d) : RecSame I I :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem RecSame.symm {I J : IRec2 d} (h : RecSame I J) : RecSame J I :=
  ⟨h.1.symm, h.2.symm, h.3.symm, h.4.symm, h.5.symm, h.6.symm, h.7.symm, h.8.symm, h.9.symm,
    h.10.symm, h.11.symm⟩

theorem RecSame.trans {I J K : IRec2 d} (h : RecSame I J) (h' : RecSame J K) : RecSame I K :=
  ⟨h.1.trans h'.1, h.2.trans h'.2, h.3.trans h'.3, h.4.trans h'.4, h.5.trans h'.5,
    h.6.trans h'.6, h.7.trans h'.7, h.8.trans h'.8, h.9.trans h'.9, h.10.trans h'.10,
    h.11.trans h'.11⟩

theorem RecSame.first {I J : IRec2 d} (h : RecSame I J) : I.base.first = J.base.first := by
  unfold IRec.first
  rw [h.str, h.term]

theorem RecSame.last {I J : IRec2 d} (h : RecSame I J) : I.base.last = J.base.last := by
  unfold IRec.last
  rw [h.term]

theorem RecSame.pad {I J : IRec2 d} (h : RecSame I J) (K : PhiConst) :
    I.base.pad K = J.base.pad K := by
  unfold IRec.pad
  rw [h.first, h.last]

theorem RecSame.marks {I J : IRec2 d} (h : RecSame I J) : I.base.marks = J.base.marks := by
  unfold IRec.marks
  rw [h.tmark, h.strPiv]

theorem map_core_eq {α : Type*} {l l' : List RowD} (hl : l.map coreRow = l'.map coreRow)
    (f : RowD → α) (hf : ∀ r, f (coreRow r) = f r) : l.map f = l'.map f := by
  have e1 : l.map f = (l.map coreRow).map f := by
    rw [List.map_map]
    exact List.map_congr_left fun r _ => (hf r).symm
  have e2 : l'.map f = (l'.map coreRow).map f := by
    rw [List.map_map]
    exact List.map_congr_left fun r _ => (hf r).symm
  rw [e1, e2, hl]

theorem filterMap_core_eq {α : Type*} {l l' : List RowD} (hl : l.map coreRow = l'.map coreRow)
    (f : RowD → Option α) (hf : ∀ r, f (coreRow r) = f r) : l.filterMap f = l'.filterMap f := by
  have e1 : l.filterMap f = (l.map coreRow).filterMap f := by
    rw [List.filterMap_map]
    exact List.filterMap_congr rfl fun r _ => (hf r).symm
  have e2 : l'.filterMap f = (l'.map coreRow).filterMap f := by
    rw [List.filterMap_map]
    exact List.filterMap_congr rfl fun r _ => (hf r).symm
  rw [e1, e2, hl]

theorem RecSame.forb {I J : IRec2 d} (h : RecSame I J) : I.base.forb = J.base.forb := by
  unfold IRec.forb
  rw [map_core_eq h.rows RowD.forbWin (fun _ => rfl)]

theorem RecSame.wins {I J : IRec2 d} (h : RecSame I J) : I.base.wins = J.base.wins := by
  unfold IRec.wins
  rw [map_core_eq h.rows RowD.suppWin (fun _ => rfl)]

theorem RecSame.length {I J : IRec2 d} (h : RecSame I J) :
    I.base.rows.length = J.base.rows.length := by
  have := congrArg List.length h.rows
  simpa using this

theorem RecSame.rxLength {I J : IRec2 d} (h : RecSame I J) : I.rx.length = J.rx.length := by
  have := congrArg List.length h.rx
  simpa using this

theorem RecSame.cost {I J : IRec2 d} (h : RecSame I J) (K : PhiConst) :
    I.base.cost K = J.base.cost K := by
  unfold IRec.cost IRec.lCont
  rw [h.udeg, h.str, h.term, h.tkind, h.tmark, h.first, h.pad, h.dec, h.length,
    map_core_eq h.rows RowD.kappa (fun _ => rfl)]

theorem first_core (rs : List (RowX d)) (j : ℕ) :
    (firstOfWord rs j).map (·.rid) = ((rs.map coreX).find? fun u => decide (u.wd = j)).map (·.rid) := by
  unfold firstOfWord
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.find?_cons]
    have hw : (coreX r).wd = r.wd := rfl
    rw [hw]
    split
    · rfl
    · exact ih

theorem RecSame.firstOfWord {I J : IRec2 d} (h : RecSame I J) (j : ℕ) :
    (firstOfWord I.rx j).map (·.rid) = (firstOfWord J.rx j).map (·.rid) := by
  rw [first_core, first_core, h.rx]

theorem rows_core (I : IRec2 d) :
    (D4.rows I).map (fun q => (coreRow q.1, coreX q.2)) =
      (I.base.rows.map coreRow).zip (I.rx.map coreX) := by
  unfold D4.rows
  rw [List.zip_map]
  rfl

theorem flatMap_rows_core {α : Type*} (I : IRec2 d) (f : D4.Inc d → List α)
    (hf : ∀ q : D4.Inc d, f (coreRow q.1, coreX q.2) = f q) :
    (D4.rows I).flatMap f = ((I.base.rows.map coreRow).zip (I.rx.map coreX)).flatMap f := by
  rw [← rows_core, List.flatMap_map]
  exact List.flatMap_congr fun q _ => (hf q).symm

theorem RecSame.rowsFlat {α : Type*} {I J : IRec2 d} (h : RecSame I J) (f : D4.Inc d → List α)
    (hf : ∀ q : D4.Inc d, f (coreRow q.1, coreX q.2) = f q) :
    (D4.rows I).flatMap f = (D4.rows J).flatMap f := by
  rw [flatMap_rows_core I f hf, flatMap_rows_core J f hf, h.rows, h.rx]

theorem RecSame.rowsMap {α : Type*} {I J : IRec2 d} (h : RecSame I J) (f : D4.Inc d → α)
    (hf : ∀ q : D4.Inc d, f (coreRow q.1, coreX q.2) = f q) :
    (D4.rows I).map f = (D4.rows J).map f := by
  have e (K : IRec2 d) : (D4.rows K).map f = ((K.base.rows.map coreRow).zip (K.rx.map coreX)).map f := by
    rw [← rows_core, List.map_map]
    exact List.map_congr_left fun q _ => (hf q).symm
  rw [e I, e J, h.rows, h.rx]

variable (L : Plan d)

theorem rowFaces_core (q : D4.Inc d) :
    D4.rowFaces L x w (coreRow q.1, coreX q.2) = D4.rowFaces L x w q := rfl

theorem tagOf_core (r : RowD) : D4.tagOf x (coreRow r) = D4.tagOf x r := rfl

theorem RecSame.terminalFaces {I J : IRec2 d} (h : RecSame I J) :
    D4.terminalFaces L x w I = D4.terminalFaces L x w J := by
  unfold D4.terminalFaces
  dsimp only
  rw [h.rowsFlat (D4.rowFaces L x w) (rowFaces_core L), h.firstOfWord, h.tkind, h.term, h.tmark]

theorem RecSame.declarations {I J : IRec2 d} (h : RecSame I J) (hh : Replay d x.t) :
    D4.declarations L x w hh I = D4.declarations L x w hh J := by
  unfold D4.declarations
  dsimp only
  rw [h.firstOfWord, h.tmark, h.tkind, h.strPiv, h.terminalFaces L,
    filterMap_core_eq h.rows (D4.tagOf x) (tagOf_core)]

theorem RecSame.obstacles {I J : IRec2 d} (h : RecSame I J) (K : PhiConst2) (Pi : Finset ℕ) :
    D4.obstacles K Pi I ↔ D4.obstacles K Pi J := by
  unfold D4.obstacles Adv.WallSlice4
  rw [h.forb, h.tkind, h.term, h.str, h.first, h.pad]

/-! ## Erasure, signs and projections -/

/-- The record with every scalar destination erased (the record of `D4.strip`). -/
def eraseRec (I : IRec2 d) : IRec2 d :=
  ⟨{I.base with rows := I.base.rows.map D4.eraseRow}, I.rx.map D4.eraseOut⟩

def eraseF {t : ℕ} (F : D4.Frame d t) : D4.Frame d t := {F with recd := eraseRec F.recd}

theorem recSame_erase (I : IRec2 d) : RecSame (eraseRec I) I := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · change (I.base.rows.map D4.eraseRow).map coreRow = _
    rw [List.map_map]
    exact List.map_congr_left fun r _ => eraseRow_core r
  · change (I.rx.map D4.eraseOut).map coreX = _
    rw [List.map_map]
    exact List.map_congr_left fun r _ => eraseOut_core r

theorem recSame_signed (ms : List (D4.Inc d)) (I : IRec2 d) : RecSame (D4.signed ms I) I :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem rows_erase (I : IRec2 d) : D4.rows (eraseRec I) = (D4.rows I).map P7.reducedInc := by
  change (I.base.rows.map D4.eraseRow).zip (I.rx.map D4.eraseOut) =
    (I.base.rows.zip I.rx).map P7.reducedInc
  rw [List.zip_map]
  rfl

theorem parity_reduced (ms : List (D4.Inc d)) (q : D4.Inc d) :
    D4.parity ms (P7.reducedInc q) = D4.parity ms q := by
  have hc : (P7.reducedInc q).1.ch = q.1.ch := (same_reduced q).ch
  have hr : (P7.reducedInc q).2.rid = q.2.rid := (same_reduced q).rid
  unfold D4.parity
  rw [hc, hr]

theorem signed_erase (ms : List (D4.Inc d)) (I : IRec2 d) :
    eraseRec (D4.signed ms I) = D4.signed ms (eraseRec I) := by
  have hf : (D4.rows (eraseRec I)).foldl (fun b q => b ^^ D4.parity ms q) (eraseRec I).base.sgn =
      (D4.rows I).foldl (fun b q => b ^^ D4.parity ms q) I.base.sgn := by
    rw [rows_erase, List.foldl_map]
    simp only [parity_reduced]
    rfl
  unfold D4.signed
  rw [hf]
  rfl

theorem roles_same {t : ℕ} (hh : Replay d t) {I J : IRec2 d} (h : RecSame I J)
    (ms : List (D4.Inc d)) : D4.roles hh I ms = D4.roles hh J ms := by
  unfold D4.roles
  rw [h.first, h.term, h.tmark, h.rowsMap (fun q => (D4.parity ms q).toNat) (fun q => rfl)]

theorem part_ext {t : ℕ} {P P' : Part d t} (h1 : P.hist = P'.hist) (h2 : P.recd = P'.recd)
    (h3 : P.intrinsic = P'.intrinsic) (h4 : P.receive = P'.receive) (h5 : P.roles = P'.roles)
    (h6 : P.decl = P'.decl) (h7 : P.depends = P'.depends) (h8 : P.positive = P'.positive)
    (h9 : P.signedStops = P'.signedStops) (h10 : P.cost = P'.cost) (h11 : P.aux = P'.aux) :
    P = P' := by
  cases P
  cases P'
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  rfl

/-- **Strip of an emitted part** (CA1V2_D4.lean:790–809): stripping the scalar destinations
of a part emitted from a frame gives the part emitted from the erased frame. -/
theorem strip_emit (ms : List (D4.Inc d)) (F : D4.Frame d x.t) :
    D4.strip L (D4.emit L x w ms F) = D4.emit L x w ms (eraseF F) := by
  have hs := signed_erase ms F.recd
  have hR : RecSame (D4.signed ms (eraseRec F.recd)) (D4.signed ms F.recd) :=
    (recSame_signed ms _).trans ((recSame_erase _).trans (recSame_signed ms _).symm)
  have hdecl := RecSame.declarations L (w := w) hR F.hist
  have hroles := roles_same F.hist hR ms
  have htest : (D4.signed ms (eraseRec F.recd)).base.rows.filterMap D4.testAt =
      (D4.signed ms F.recd).base.rows.filterMap D4.testAt :=
    filterMap_core_eq hR.rows D4.testAt (fun _ => rfl)
  have hwin : (D4.signed ms (eraseRec F.recd)).base.rows.filterMap D4.window =
      (D4.signed ms F.recd).base.rows.filterMap D4.window :=
    filterMap_core_eq hR.rows D4.window (fun _ => rfl)
  have hcost := hR.cost L.block.toV1
  apply part_ext
  · rfl
  · exact hs
  · rfl
  · change D4.receipts (eraseRec (D4.signed ms F.recd)) = D4.receipts (D4.signed ms (eraseRec F.recd))
    rw [hs]
  · change D4.roles F.hist (D4.signed ms F.recd) ms = D4.roles F.hist (D4.signed ms (eraseRec F.recd)) ms
    exact hroles.symm
  · change (D4.declarations L x w F.hist (D4.signed ms F.recd)).map (·.spec) =
      (D4.declarations L x w F.hist (D4.signed ms (eraseRec F.recd))).map (·.spec)
    rw [hdecl]
  · change D4.depends L.block x.t (eraseRec (D4.signed ms F.recd)) =
      D4.depends L.block x.t (D4.signed ms (eraseRec F.recd))
    rw [hs]
  · change D4.wallTests L.block.g F.hist ++ (D4.signed ms F.recd).base.rows.filterMap D4.testAt =
      D4.wallTests L.block.g F.hist ++ (D4.signed ms (eraseRec F.recd)).base.rows.filterMap D4.testAt
    rw [htest]
  · change (D4.signed ms F.recd).base.rows.filterMap D4.window =
      (D4.signed ms (eraseRec F.recd)).base.rows.filterMap D4.window
    rw [hwin]
  · change (D4.signed ms F.recd).base.cost L.block.toV1 =
      (D4.signed ms (eraseRec F.recd)).base.cost L.block.toV1
    rw [hcost]
  · rfl

end CritFPTAS.CA1V2J.P7K.S3w
