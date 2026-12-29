import CritFPTAS.CA1V2_P7K_S1_Menu

/-!
# CA-1 v2, P7K, Step 1. Rows of the menus and their arrows

A terminal row of a frame comes from `D4.atSlot` (`mem_atSlot`); replacing its row by any
entry of its menu stays in `D4.atSlot` (`atSlot_swap`). The arrows of `D4.wire` commute with
the replacement (`arrows_swap`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S1
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d : ℕ}

/-! ## Labels and annotation -/

theorem label_props {x : Instc d} {w : Word d x.t} {i : ℕ} {s : Fin d} {ℓ : RowD}
    (h : ℓ ∈ D4.vacant i s .fore :: D4.outputs x w i s) :
    ℓ.term = .static ∧ ℓ.alt = none ∧ ℓ.rho = 0 ∧ ℓ.qry = 0 ∧ ℓ.slot = some s.val ∧
      ℓ.pos = i ∧ wf ℓ = (none, none, none) := by
  rcases List.mem_cons.mp h with rfl | h
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · unfold D4.outputs at h
    simp only [List.mem_flatMap, List.mem_cons, List.mem_filterMap] at h
    obtain ⟨path, -, h⟩ := h
    rcases h with rfl | ⟨q, -, h⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rcases h with rfl | ⟨⟨e, test⟩, -, h⟩
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · split at h
        · simp at h
        · cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem annotate_swap (wd : ℕ) (name : Option (TieName d)) {t t' : RowD}
    (hp : t'.pos = t.pos) (hs : t'.slot = t.slot) :
    D4.annotate wd name t' = swapInc (D4.annotate wd name t) t' := by
  simp only [D4.annotate, swapInc, setRd, rdLabel, hp, hs]

theorem annotate_setRd (wd : ℕ) (name : Option (TieName d)) (t : RowD) :
    setRd t (D4.annotate wd name t).2 = (D4.annotate wd name t).2 := by
  simp only [D4.annotate, setRd, rdLabel]

section Slot
variable {L : Plan d} {x : Instc d} {w : Word d x.t}

theorem mem_atSlot {wd i : ℕ} {name : Option (TieName d)} {s : Fin d} {u : D4.Inc d}
    (h : u ∈ D4.atSlot L x w wd i name s) :
    ∃ ℓ ∈ D4.vacant i s .fore :: D4.outputs x w i s,
      ∃ t ∈ (D4.alternatives x.t name.isNone ℓ).flatMap (D4.terms L x w s name.isNone 0),
        u = D4.annotate wd name t := by
  unfold D4.atSlot at h
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
  obtain ⟨v, hv, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨ℓ, hℓ, hv⟩ := List.mem_flatMap.mp hv
  exact ⟨ℓ, hℓ, t, List.mem_flatMap.mpr ⟨v, hv, ht⟩, rfl⟩

/-- The data of a row of `D4.atSlot`. -/
theorem atSlot_row {wd i : ℕ} {name : Option (TieName d)} {s : Fin d} {u : D4.Inc d}
    (h : u ∈ D4.atSlot L x w wd i name s) :
    u.1.slot = some s.val ∧ u.1.pos = i ∧ u.2.nm = name ∧ u.2.wd = wd ∧
      u.1 ∈ rowMenu L x w s name.isNone u.1 ∧ setRd u.1 u.2 = u.2 ∧ u.2.out = .none ∧
      u.2.rcv = none ∧ wf u.1 = (none, none, none) := by
  obtain ⟨ℓ, hℓ, t, ht, rfl⟩ := mem_atSlot h
  have hl := label_props hℓ
  obtain ⟨-, hm⟩ := mem_rowMenu_of_label ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1⟩ ht
  obtain ⟨v, hv, hu⟩ := List.mem_flatMap.mp ht
  obtain ⟨a, rfl, -⟩ := mem_alternatives hv
  have he := er_of_mem_terms hu
  have hf := er_fields he
  refine ⟨?_, ?_, rfl, rfl, hm, annotate_setRd _ _ _, rfl, rfl, ?_⟩
  · exact hf.2.2.1.trans hl.2.2.2.2.1
  · exact hf.1.trans hl.2.2.2.2.2.1
  · exact hf.2.2.2.2.2.2.2.2.trans hl.2.2.2.2.2.2

theorem atSlot_swap {wd i : ℕ} {name : Option (TieName d)} {s : Fin d} {u : D4.Inc d}
    (h : u ∈ D4.atSlot L x w wd i name s) {t' : RowD}
    (ht : t' ∈ rowMenu L x w s name.isNone u.1) :
    swapInc u t' ∈ D4.atSlot L x w wd i name s := by
  obtain ⟨ℓ, hℓ, t, htl, rfl⟩ := mem_atSlot h
  have hl := label_props hℓ
  obtain ⟨hmenu, -⟩ := mem_rowMenu_of_label ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1⟩ htl
  have ht' : t' ∈ (D4.alternatives x.t name.isNone ℓ).flatMap (D4.terms L x w s name.isNone 0) := by
    rw [← hmenu]; exact ht
  have hf := er_fields (er_of_mem ht)
  rw [← annotate_swap wd name (t := t) (t' := t') hf.1 hf.2.2.1]
  unfold D4.atSlot
  exact List.mem_map.mpr ⟨t', List.mem_flatMap.mpr (by
    obtain ⟨v, hv, hu⟩ := List.mem_flatMap.mp ht'
    exact ⟨v, List.mem_flatMap.mpr ⟨ℓ, hℓ, hv⟩, hu⟩), rfl⟩

end Slot

/-! ## Arrows -/

theorem matchInput_some {q y v : D4.Inc d} : D4.matchInput q y = some v ↔
    ∃ a e a' b, q.1.matIO = some (a, e) ∧ y.1.matIO = some (a', b) ∧ q.2.wd ≠ y.2.wd ∧ e = a' ∧
      v = ({q.1 with tgt := some y.2.wd}, {q.2 with out := .mat, rcv := some y.2.rid}) := by
  unfold D4.matchInput
  rcases hq : q.1.matIO with _ | ⟨a, e⟩ <;> rcases hy : y.1.matIO with _ | ⟨a', b⟩ <;> simp
  by_cases hg : q.2.wd ≠ y.2.wd ∧ e = a'
  · simp only [hg, guard_true]
    simp [eq_comm, hg.1, hg.2]
  · simp only [hg, guard_false]
    simp only [ne_eq, not_and] at hg
    simp
    tauto

theorem land_some (x : Instc d) (w : Word d x.t) {q v : D4.Inc d} {a : Key x.V}
    {D : D4.Declaration x.V} : D4.land x w q a D = some v ↔
    (q.2.wd ≠ D.owner ∨ D.str = true) ∧
      ∃ zf, D.faces.zipIdx.find? (fun z => decide (a ∈ z.1.tags)) = some zf ∧
      v = ({ q.1 with
              tgt := some D.owner
              decl := some D.id
              wit := some (Nat.pair (D4.baseAt x w a zf.1) zf.2) },
            { q.2 with
              out := if D.wall then .wall else if D.str then .dstr D.owner else .dset D.owner
              rcv := zf.1.carrier }) := by
  unfold D4.land
  by_cases hg : q.2.wd ≠ D.owner ∨ D.str = true
  · simp only [hg, guard_true, true_and]
    simp only [pure_bind, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq, exists_const, true_and]
    constructor
    · rintro ⟨zf, h1, h2⟩
      exact ⟨zf, h1, h2.symm⟩
    · rintro ⟨zf, h1, h2⟩
      exact ⟨zf, h1, h2.symm⟩
  · simp only [hg, guard_false]
    simp [hg]

/-- `D4.matchInput` reads the receiving row only through its output dart, word and id. -/
theorem matchInput_congr {q y y' : D4.Inc d} (h1 : y'.1.matIO = y.1.matIO) (h2 : y'.2.wd = y.2.wd)
    (h3 : y'.2.rid = y.2.rid) : D4.matchInput q y' = D4.matchInput q y := by
  apply Option.ext
  intro v
  rw [matchInput_some, matchInput_some, h1, h2, h3]

theorem matchInput_swap {u y : D4.Inc d} {t₂ : RowD} (he : er t₂ = er u.1) :
    D4.matchInput (swapInc u t₂) y =
      (D4.matchInput u y).map fun v => swapInc v (setW t₂ (wf v.1)) := by
  obtain ⟨-, -, -, -, -, hm, -, -, hw⟩ := er_fields he
  simp only [wf, Prod.mk.injEq] at hw
  obtain ⟨-, hd, hwt⟩ := hw
  apply Option.ext
  intro v
  rw [Option.map_eq_some_iff, matchInput_some]
  simp only [matchInput_some]
  constructor
  · rintro ⟨a, e, a', b, h1, h2, h3, h4, rfl⟩
    refine ⟨_, ⟨a, e, a', b, hm ▸ h1, h2, h3, h4, rfl⟩, ?_⟩
    simp only [swapInc, setW, wf, setRd, rdLabel, hd, hwt]
    rfl
  · rintro ⟨_, ⟨a, e, a', b, h1, h2, h3, h4, rfl⟩, rfl⟩
    refine ⟨a, e, a', b, hm.trans h1, h2, h3, h4, ?_⟩
    simp only [swapInc, setW, wf, setRd, rdLabel, hd, hwt]
    rfl

theorem land_swap (x : Instc d) (w : Word d x.t) {u : D4.Inc d} {t₂ : RowD} (a : Key x.V)
    (D : D4.Declaration x.V) :
    D4.land x w (swapInc u t₂) a D = (D4.land x w u a D).map fun v => swapInc v (setW t₂ (wf v.1)) := by
  apply Option.ext
  intro v
  rw [Option.map_eq_some_iff, land_some]
  simp only [land_some]
  constructor
  · rintro ⟨hg, zf, h1, rfl⟩
    exact ⟨_, ⟨hg, zf, h1, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨hg, zf, h1, rfl⟩, rfl⟩
    exact ⟨hg, zf, h1, rfl⟩

theorem arrows_swap (x : Instc d) (w : Word d x.t) (ds : List (D4.Declaration x.V))
    (rs : List (D4.Inc d)) {u : D4.Inc d} {t₂ : RowD} (hs : D4.short u.1 = true)
    (he : er t₂ = er u.1) :
    D4.arrows x w ds rs (swapInc u t₂) =
      (D4.arrows x w ds rs u).map fun v => swapInc v (setW t₂ (wf v.1)) := by
  have hf := er_fields he
  have hc : (swapInc u t₂).1.ch = u.1.ch := hf.2.1
  have hdm : D4.demand (swapInc u t₂).1 = D4.demand u.1 := demand_of_er he
  have htg : D4.tagOf x (swapInc u t₂).1 = D4.tagOf x u.1 := tagOf_of_er x he
  unfold D4.arrows
  rw [hc, hdm, htg]
  split
  · rw [List.map_filterMap]
    exact List.filterMap_congr rfl fun y _ => matchInput_swap he
  · split
    · cases D4.tagOf x u.1 with
      | none => rfl
      | some a =>
        simp only
        rw [List.map_filterMap]
        exact List.filterMap_congr rfl fun D _ => land_swap x w a D
    · exfalso
      rename_i h1 h2
      unfold D4.short at hs
      unfold D4.demand at h2
      cases hch : u.1.ch <;> simp_all

theorem arrows_shape (x : Instc d) (w : Word d x.t) (ds : List (D4.Declaration x.V))
    (rs : List (D4.Inc d)) {u v : D4.Inc d} (h : v ∈ D4.arrows x w ds rs u) :
    v.1 = setW u.1 (wf v.1) ∧ v.2 = {u.2 with out := v.2.out, rcv := v.2.rcv} := by
  unfold D4.arrows at h
  split at h
  · obtain ⟨y, -, hy⟩ := List.mem_filterMap.mp h
    obtain ⟨a, e, a', b, -, -, -, -, rfl⟩ := matchInput_some.mp hy
    exact ⟨rfl, rfl⟩
  · split at h
    · split at h
      · obtain ⟨D, -, hD⟩ := List.mem_filterMap.mp h
        obtain ⟨-, zf, -, rfl⟩ := (land_some x w).mp hD
        exact ⟨rfl, rfl⟩
      · simp at h
    · rcases List.mem_singleton.mp h with rfl
      exact ⟨rfl, rfl⟩

/-- `D4.arrows` reads the other rows only through their output darts, words and ids. -/
theorem arrows_congr (x : Instc d) (w : Word d x.t) (ds : List (D4.Declaration x.V))
    {rs rs' : List (D4.Inc d)}
    (h : rs'.map (fun y => (y.1.matIO, y.2.wd, y.2.rid)) = rs.map (fun y => (y.1.matIO, y.2.wd, y.2.rid)))
    (q : D4.Inc d) : D4.arrows x w ds rs' q = D4.arrows x w ds rs q := by
  unfold D4.arrows
  split
  · induction rs generalizing rs' with
    | nil =>
      cases rs' with
      | nil => rfl
      | cons _ _ => simp at h
    | cons y rs ih =>
      cases rs' with
      | nil => simp at h
      | cons y' rs' =>
        simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
        rw [List.filterMap_cons, List.filterMap_cons, matchInput_congr h.1.1 h.1.2.1 h.1.2.2,
          ih h.2]
  · rfl

end CritFPTAS.CA1V2J.P7K.S1
end
