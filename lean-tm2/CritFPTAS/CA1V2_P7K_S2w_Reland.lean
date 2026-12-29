import CritFPTAS.CA1V2_P7K_S2w_Decl

/-!
# P7K Step 2, relanding the demand rows of a record

`reland I qs` replaces the rows of `I` by `qs`. When every new row has the unwired form of
the old one, keeps every non-demand row and lands every demand row on a declaration
(`RelRow`), all destination-free data of the record are unchanged, and `WF4`, the obstacle
tests and `RowCouple` survive (given that every new target is at most `t` and that a
non-wall declaration has carriers).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S2w
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d : ℕ}

/-- Replace the rows of a record. -/
def reland (I : IRec2 d) (qs : List (D4.Inc d)) : IRec2 d :=
  ⟨{I.base with rows := qs.map Prod.fst}, qs.map Prod.snd⟩

theorem rows_reland (I : IRec2 d) (qs : List (D4.Inc d)) : D4.rows (reland I qs) = qs := by
  change (qs.map Prod.fst).zip (qs.map Prod.snd) = qs
  induction qs with
  | nil => rfl
  | cons q qs ih => rw [List.map_cons, List.map_cons, List.zip_cons_cons, ih]

section Rel
variable (x : Instc d) (w : Word d x.t) (ds : List (D4.Declaration x.V))

/-- A row of a relanded record against the row at the same place. -/
structure RelRow (q q₀ : D4.Inc d) : Prop where
  hunw : unw q = unw q₀
  same : D4.demand q₀.1 = false → q = q₀
  land : D4.demand q₀.1 = true → ∃ a D f n, D ∈ ds ∧ (f, n) ∈ D.faces.zipIdx ∧
    (q₀.2.wd ≠ D.owner ∨ D.str = true) ∧ q = landed x w (unw q₀) a D f n

variable {x w ds}

theorem map_unw_eq {β : Type} (g : D4.Inc d → β) (hg : ∀ q, g (unw q) = g q)
    {l l₀ : List (D4.Inc d)} (h : List.Forall₂ (RelRow x w ds) l l₀) : l.map g = l₀.map g := by
  induction h with
  | nil => rfl
  | cons hq _ ih => rw [List.map_cons, List.map_cons, ih, ← hg, hq.hunw, hg]

variable {I₀ : IRec2 d} {qs : List (D4.Inc d)}

theorem base_rows_map (hl : I₀.rx.length = I₀.base.rows.length)
    (hr : List.Forall₂ (RelRow x w ds) qs (D4.rows I₀)) {β : Type} (g : RowD → β)
    (hg : ∀ q : D4.Inc d, g (unw q).1 = g q.1) :
    (reland I₀ qs).base.rows.map g = I₀.base.rows.map g := by
  change (qs.map Prod.fst).map g = _
  rw [← rows_fst hl, List.map_map, List.map_map]
  exact map_unw_eq (g ∘ Prod.fst) hg hr

theorem rx_map (hl : I₀.rx.length = I₀.base.rows.length)
    (hr : List.Forall₂ (RelRow x w ds) qs (D4.rows I₀)) {β : Type} (g : RowX d → β)
    (hg : ∀ q : D4.Inc d, g (unw q).2 = g q.2) :
    (reland I₀ qs).rx.map g = I₀.rx.map g := by
  change (qs.map Prod.snd).map g = _
  rw [← rows_snd hl, List.map_map, List.map_map]
  exact map_unw_eq (g ∘ Prod.snd) hg hr

theorem rows_length_reland (hl : I₀.rx.length = I₀.base.rows.length)
    (hr : List.Forall₂ (RelRow x w ds) qs (D4.rows I₀)) :
    (reland I₀ qs).base.rows.length = I₀.base.rows.length := by
  have := base_rows_map hl hr (fun _ => ()) (fun _ => rfl)
  simpa using congrArg List.length this

theorem forb_reland (hl : I₀.rx.length = I₀.base.rows.length)
    (hr : List.Forall₂ (RelRow x w ds) qs (D4.rows I₀)) :
    (reland I₀ qs).base.forb = I₀.base.forb := by
  unfold IRec.forb
  rw [base_rows_map hl hr RowD.forbWin (fun _ => rfl)]

theorem wins_reland (hl : I₀.rx.length = I₀.base.rows.length)
    (hr : List.Forall₂ (RelRow x w ds) qs (D4.rows I₀)) :
    (reland I₀ qs).base.wins = I₀.base.wins := by
  unfold IRec.wins
  rw [base_rows_map hl hr RowD.suppWin (fun _ => rfl)]

theorem cost_reland (hl : I₀.rx.length = I₀.base.rows.length)
    (hr : List.Forall₂ (RelRow x w ds) qs (D4.rows I₀)) (K : PhiConst) :
    (reland I₀ qs).base.cost K = I₀.base.cost K := by
  unfold IRec.cost
  rw [base_rows_map hl hr RowD.kappa (fun _ => rfl), rows_length_reland hl hr]
  rfl

theorem isStatic_rel {q q₀ : D4.Inc d} (h : RelRow x w ds q q₀) : q.1.isStatic = q₀.1.isStatic := by
  cases hd : D4.demand q₀.1
  · rw [h.same hd]
  · have hch : q₀.1.ch = .phys ∨ q₀.1.ch = .aux := by simpa [D4.demand] using hd
    have hch' : q.1.ch = q₀.1.ch := by
      have := congrArg (fun z : D4.Inc d => z.1.ch) h.hunw
      exact this
    unfold RowD.isStatic
    rw [hch']
    rcases hch with hc | hc <;> simp [hc]

theorem all_static_rel {l l₀ : List (D4.Inc d)} (h : List.Forall₂ (RelRow x w ds) l l₀) :
    (l.map Prod.fst).all RowD.isStatic = (l₀.map Prod.fst).all RowD.isStatic := by
  induction h with
  | nil => rfl
  | cons hq _ ih => simp only [List.map_cons, List.all_cons, isStatic_rel hq, ih]

theorem implicitShape_reland (hl : I₀.rx.length = I₀.base.rows.length)
    (hr : List.Forall₂ (RelRow x w ds) qs (D4.rows I₀)) :
    (reland I₀ qs).base.implicitShape = I₀.base.implicitShape := by
  unfold IRec.implicitShape
  have h := all_static_rel hr
  rw [rows_fst hl] at h
  change (decide (I₀.base.tkind ≠ .wall) && (qs.map Prod.fst).all RowD.isStatic &&
    decide (I₀.base.dec = 0) && decide (I₀.base.aux = 0)) = _
  rw [h]

theorem emits_reland (hl : I₀.rx.length = I₀.base.rows.length)
    (hr : List.Forall₂ (RelRow x w ds) qs (D4.rows I₀)) :
    (reland I₀ qs).emits = I₀.emits := by
  unfold IRec2.emits
  rw [List.flatMap_def, List.flatMap_def, rx_map hl hr RowX.em (fun _ => rfl)]

theorem rids_reland (hl : I₀.rx.length = I₀.base.rows.length)
    (hr : List.Forall₂ (RelRow x w ds) qs (D4.rows I₀)) :
    (reland I₀ qs).rids = I₀.rids :=
  rx_map hl hr RowX.rid (fun _ => rfl)

theorem words_reland (hl : I₀.rx.length = I₀.base.rows.length)
    (hr : List.Forall₂ (RelRow x w ds) qs (D4.rows I₀)) :
    (reland I₀ qs).words = I₀.words := by
  unfold IRec2.words
  rw [rx_map hl hr RowX.wd (fun _ => rfl)]

theorem obstacles_reland (hl : I₀.rx.length = I₀.base.rows.length)
    (hr : List.Forall₂ (RelRow x w ds) qs (D4.rows I₀)) {K : PhiConst2} {Pi : Finset ℕ}
    (h : D4.obstacles K Pi I₀) : D4.obstacles K Pi (reland I₀ qs) := by
  unfold D4.obstacles at h ⊢
  rw [forb_reland hl hr]
  exact h

/-! ## `RowCouple` on a landing -/

theorem rowCouple_landed {I : IRec d} {q₀ : D4.Inc d} {a : Key x.V} {D : D4.Declaration x.V}
    {f : D4.Face x.V} {n : ℕ} (hc : RowCouple I q₀.1 q₀.2) (hd : D4.demand q₀.1 = true)
    (hcar : D.wall = false → f.carrier.isSome) :
    RowCouple I (landed x w (unw q₀) a D f n).1 (landed x w (unw q₀) a D f n).2 := by
  have hch : q₀.1.ch = .phys ∨ q₀.1.ch = .aux := by simpa [D4.demand] using hd
  have hnm : q₀.1.ch ≠ .mat := by rcases hch with h | h <;> rw [h] <;> intro h' <;> cases h'
  have hwd : (landed x w (unw q₀) a D f n).2.wd = I.rowWord (landed x w (unw q₀) a D f n).1 :=
    hc.2.2.2.2.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hwd⟩
  · simp only [landed, landOut]
    split <;> [simp; (split <;> simp)]
  · simp only [landed, landOut]
    constructor
    · intro h; split at h <;> [cases h; (split at h <;> cases h)]
    · intro h; exact absurd h hnm
  · simp only [landed]
    refine ⟨fun _ => hch, fun _ => ?_⟩
    unfold landOut
    split
    · exact .inr (.inr rfl)
    · split
      · exact .inr (.inl ⟨_, rfl⟩)
      · exact .inl ⟨_, rfl⟩
  · intro s _
    rfl
  · intro w' hw'
    simp only [landed, landOut] at hw' ⊢
    split at hw'
    · cases hw'
    · split at hw'
      · cases hw'; rfl
      · cases hw'
  · intro _ hw
    simp only [landed, landOut] at hw ⊢
    split at hw
    · exact absurd rfl hw
    · rename_i hwall
      exact hcar (by simpa using hwall)

/-- `RowCouple` only reads the stretch and the mark of the record. -/
theorem rowCouple_reland {r : RowD} {u : RowX d} (h : RowCouple I₀.base r u) :
    RowCouple (reland I₀ qs).base r u := h

end Rel

end CritFPTAS.CA1V2J.P7K.S2w
