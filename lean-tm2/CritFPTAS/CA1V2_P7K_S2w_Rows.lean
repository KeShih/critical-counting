import CritFPTAS.CA1V2_P7K_S2w_List
import CritFPTAS.CA1V2_P7K_I

/-!
# P7K Step 2, rows of a frame and their arrows

Every row of a D4 frame (CA1V2_D4.lean:420) is unwired (`unw q = q`), has copy `false`,
and records its physical or incidence tag in `tag` (`TagOK`). A row that is not a stopped
scalar is a terminal row: its word is the terminal mark and the terminal is a completed
word. A frame has at most one row per tag (`D4.pairOK`, CA1V2_D4.lean:384). Every arrow of
a row (`D4.arrows`) has the same unwired form as the row.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S2w
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words
open ConcreteC (vEnc vDec)

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d : ℕ}

/-- A row with its destination fields cleared. -/
def unw (q : D4.Inc d) : D4.Inc d :=
  ({q.1 with tgt := none, decl := none, wit := none}, {q.2 with out := .none, rcv := none})

/-- The erasure of `D4.strip` on one row (`P7.reducedInc`). -/
abbrev er (q : D4.Inc d) : D4.Inc d := P7.reducedInc q

theorem unw_unw (q : D4.Inc d) : unw (unw q) = unw q := rfl

theorem unw_er (q : D4.Inc d) : unw (er q) = unw q := by
  obtain ⟨r, u⟩ := q
  simp only [er, P7.reducedInc, unw, D4.eraseRow, D4.eraseOut]
  split <;> split <;> rfl

theorem er_er (q : D4.Inc d) : er (er q) = er q := by
  obtain ⟨r, u⟩ := q
  simp only [er, P7.reducedInc, D4.eraseRow, D4.eraseOut]
  congr 1
  · by_cases h : D4.demand r = true
    · have h' : D4.demand {r with tgt := none, decl := none, wit := none} = true := h
      simp [h, h']
    · simp [h]
  · cases hu : u.out <;> simp [hu]

/-! ## Data kept by `unw` -/

section Kept
variable (L : Plan d) (x : Instc d) (w : Word d x.t)

theorem tagOf_unw (q : D4.Inc d) : D4.tagOf x (unw q).1 = D4.tagOf x q.1 := rfl

theorem rowFaces_unw (q : D4.Inc d) : D4.rowFaces L x w (unw q) = D4.rowFaces L x w q := rfl

theorem demand_unw (q : D4.Inc d) : D4.demand (unw q).1 = D4.demand q.1 := rfl

theorem tagOf_er (q : D4.Inc d) : D4.tagOf x (er q).1 = D4.tagOf x q.1 := by
  simp only [er, P7.reducedInc, D4.eraseRow]
  split <;> rfl

end Kept

/-! ## Arrows -/

theorem matchInput_some {q y a : D4.Inc d} (h : D4.matchInput q y = some a) :
    a = ({q.1 with tgt := some y.2.wd}, {q.2 with out := .mat, rcv := some y.2.rid}) := by
  obtain ⟨r, u⟩ := q
  obtain ⟨r', u'⟩ := y
  unfold D4.matchInput at h
  dsimp only at h ⊢
  cases hq : r.matIO with
  | none => rw [hq] at h; cases h
  | some e =>
    obtain ⟨e1, e2⟩ := e
    cases hy : r'.matIO with
    | none => rw [hq, hy] at h; cases h
    | some f =>
      obtain ⟨f1, f2⟩ := f
      have h' := h
      rw [hq, hy] at h'
      simp only [Option.bind_eq_bind, Option.bind_some, guard] at h'
      split at h'
      · simp only [Option.pure_def, Option.bind_some, Option.some.injEq] at h'
        rw [← h']
      · cases h'

/-- The output of a landing on a declaration (CA1V2_D4.lean:568). -/
def landOut {V : Type} (D : D4.Declaration V) : OutK :=
  if D.wall then OutK.wall else if D.str then .dstr D.owner else .dset D.owner

/-- The landing of a row on the face `f` (index `n`) of a declaration (CA1V2_D4.lean:563). -/
def landed (x : Instc d) (w : Word d x.t) (q : D4.Inc d) (a : Key x.V) (D : D4.Declaration x.V)
    (f : D4.Face x.V) (n : ℕ) : D4.Inc d :=
  ({q.1 with tgt := some D.owner, decl := some D.id, wit := some (Nat.pair (D4.baseAt x w a f) n)}, {q.2 with out := landOut D, rcv := f.carrier})

theorem land_some {x : Instc d} {w : Word d x.t} {q : D4.Inc d} {a : Key x.V}
    {D : D4.Declaration x.V} {b : D4.Inc d} (h : D4.land x w q a D = some b) :
    (q.2.wd ≠ D.owner ∨ D.str = true) ∧ ∃ f n, (f, n) ∈ D.faces.zipIdx ∧ a ∈ f.tags ∧
      b = landed x w q a D f n := by
  unfold D4.land at h
  by_cases hg : q.2.wd ≠ D.owner ∨ D.str = true
  · refine ⟨hg, ?_⟩
    cases hf : D.faces.zipIdx.find? (fun z => decide (a ∈ z.1.tags)) with
    | none =>
      rw [hf] at h
      simp only [Option.bind_eq_bind, guard, hg, ↓reduceIte, Option.pure_def, Option.bind_some,
        Option.bind_none] at h
      cases h
    | some z =>
      obtain ⟨f, n⟩ := z
      rw [hf] at h
      simp only [Option.bind_eq_bind, guard, hg, ↓reduceIte, Option.pure_def, Option.bind_some,
        Option.some.injEq] at h
      refine ⟨f, n, List.mem_of_find?_eq_some hf, ?_, ?_⟩
      · have := List.find?_some hf
        simpa using this
      · rw [← h]
        rfl
  · simp [hg, guard] at h

theorem unw_matchInput {q y a : D4.Inc d} (h : D4.matchInput q y = some a) : unw a = unw q := by
  rw [matchInput_some h]
  rfl

theorem unw_land {x : Instc d} {w : Word d x.t} {q : D4.Inc d} {a : Key x.V}
    {D : D4.Declaration x.V} {b : D4.Inc d} (h : D4.land x w q a D = some b) : unw b = unw q := by
  obtain ⟨-, f, n, -, -, rfl⟩ := land_some h
  rfl

theorem unw_arrow {x : Instc d} {w : Word d x.t} {ds : List (D4.Declaration x.V)}
    {rs : List (D4.Inc d)} {q a : D4.Inc d} (h : a ∈ D4.arrows x w ds rs q) : unw a = unw q := by
  unfold D4.arrows at h
  split at h
  · obtain ⟨y, _, hy⟩ := List.mem_filterMap.mp h
    exact unw_matchInput hy
  · split at h
    · split at h
      · obtain ⟨D, _, hD⟩ := List.mem_filterMap.mp h
        exact unw_land hD
      · simp at h
    · rw [List.mem_singleton.mp h]

/-- A matrix arrow is not changed by the erasure; a scalar landing is erased to its row. -/
theorem er_arrow {x : Instc d} {w : Word d x.t} {ds : List (D4.Declaration x.V)}
    {rs : List (D4.Inc d)} {q a : D4.Inc d} (hq : unw q = q) (h : a ∈ D4.arrows x w ds rs q) :
    (D4.demand q.1 = true → er a = q) ∧ (D4.demand q.1 = false → er a = a) := by
  unfold D4.arrows at h
  split at h
  · rename_i hm
    obtain ⟨y, _, hy⟩ := List.mem_filterMap.mp h
    rw [matchInput_some hy]
    have hd : D4.demand q.1 = false := by simp [D4.demand, hm]
    refine ⟨fun h' => (by rw [hd] at h'; cases h'), fun _ => ?_⟩
    simp only [er, P7.reducedInc, D4.eraseRow, D4.eraseOut]
    have hd' : D4.demand {q.1 with tgt := some y.2.wd} = false := hd
    simp [hd']
  · split at h
    · rename_i hm hd
      split at h
      · rename_i a' ha
        obtain ⟨D, _, hD⟩ := List.mem_filterMap.mp h
        obtain ⟨-, f, n, -, -, rfl⟩ := land_some hD
        refine ⟨fun _ => ?_, fun h' => (by rw [hd] at h'; cases h')⟩
        have hd' : D4.demand (landed x w q a' D f n).1 = true := hd
        conv_rhs => rw [← hq]
        simp only [er, P7.reducedInc, D4.eraseRow, D4.eraseOut, hd', ↓reduceIte]
        unfold landed landOut
        split
        · rfl
        · split <;> rfl
      · simp at h
    · rename_i hm hd
      rw [List.mem_singleton.mp h]
      have hd' : D4.demand q.1 = false := by simpa using hd
      refine ⟨fun h' => (by rw [hd'] at h'; cases h'), fun _ => ?_⟩
      have hout : q.2.out = OutK.none := by rw [← hq]; rfl
      obtain ⟨r, u⟩ := q
      simp only [er, P7.reducedInc, D4.eraseRow, D4.eraseOut]
      simp only at hd' hout
      rw [hd', hout]
      rfl

/-- The scalar arrows of a demand row. -/
theorem arrows_demand {x : Instc d} {w : Word d x.t} {ds : List (D4.Declaration x.V)}
    {rs : List (D4.Inc d)} {q : D4.Inc d} (hd : D4.demand q.1 = true) :
    D4.arrows x w ds rs q =
      match D4.tagOf x q.1 with
      | some a => ds.filterMap (D4.land x w q a)
      | none => [] := by
  unfold D4.arrows
  have hm : q.1.ch ≠ .mat := by
    intro h; simp [D4.demand, h] at hd
  simp only [hm, ↓reduceIte, hd]
  rfl

theorem arrows_other {x : Instc d} {w : Word d x.t} {ds : List (D4.Declaration x.V)}
    {rs : List (D4.Inc d)} {q : D4.Inc d} (hm : q.1.ch ≠ .mat) (hd : D4.demand q.1 = false) :
    D4.arrows x w ds rs q = [q] := by
  unfold D4.arrows
  simp only [hm, ↓reduceIte, hd, Bool.false_eq_true]

theorem tagOf_some_demand {x : Instc d} {r : RowD} {a : Key x.V} (h : D4.tagOf x r = some a) :
    D4.demand r = true := by
  unfold D4.tagOf at h
  unfold D4.demand
  split at h <;> simp_all

end CritFPTAS.CA1V2J.P7K.S2w
