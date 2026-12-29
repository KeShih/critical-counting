import CriticalCounting.HardCore.Assembly
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Directed histories of the hard-core recursion

Paper, §2: "Start at a vertex with an incoming edge whose predecessor is fixed vacant ... At each
step choose uniformly one of the `d` ordered nonreverse slots, including missing slots. Erase the
departing vertex and all earlier physical neighbors. A missing edge or an unavailable arrival
kills the history. ... At a live history the angle `Y = arsinh √(occupation odds)` satisfies
`Y = F(y)` ... where `y_i` is the next angle, zero on failure. ... no live history reaches
`H = n + 1`."

* `PortNumbering G d`: each vertex lists its neighbours on `d + 1` ports (`none` = missing slot).
* `HState`: alive set `S`, current vertex `x`, incoming port `inc`.  The `d` nonreverse slots
  are the ports `inc.succAbove k`; the child through slot `k` lives on
  `childSet s k = (S − x) − {neighbours on earlier slots}` and is alive iff its vertex is there.
* `PortNumbering.Good s`: `x ∈ S` and the predecessor (the neighbour on port `inc`) is erased.
* `gibbs`: on a good state, `Y = F(Y(child_1), …, Y(child_d))` exactly (missing or dead children
  contribute angle `0`).  `child_good`: children of good states are good.
* `runF s t w`: the state reached by the slot word `w : Fin t → Fin d`; `Yt` its angle (`0` if
  dead); `Yt_gibbs`: the identity along words; `runF_lt_card`: a live word of length `t` has
  `t < |S|` (no live history at depth `|S|`).
* `cosh_sq_eq_delFactor_opt`: the deletion factor at an arbitrary vertex with its `k` ports listed
  (used for the deletion product, where all `d + 1` ports are slots).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting

open Finset Real

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Telescoping over slots that may be missing -/

variable (G) in
/-- Angles along a list of optional slots (`none` = missing slot, angle `0`); each present
vertex is erased before the next slot. -/
def slotAnglesOpt (lam : ℝ) : Finset V → List (Option V) → List ℝ
  | _, [] => []
  | T, none :: l => 0 :: slotAnglesOpt lam T l
  | T, some u :: l => hcAngle G lam T u :: slotAnglesOpt lam (T.erase u) l

lemma length_slotAnglesOpt (lam : ℝ) (T : Finset V) (l : List (Option V)) :
    (slotAnglesOpt G lam T l).length = l.length := by
  induction l generalizing T with
  | nil => rfl
  | cons a l ih => cases a <;> simp [slotAnglesOpt, ih]

/-- Slot telescoping with missing slots. -/
theorem hcZ_sdiff_somes {lam : ℝ} (hlam : 0 ≤ lam) (T : Finset V) (l : List (Option V)) :
    hcZ G lam (T \ (l.filterMap id).toFinset)
      = hcZ G lam T * ((slotAnglesOpt G lam T l).map (fun y => ((cosh y)⁻¹) ^ 2)).prod := by
  induction l generalizing T with
  | nil => simp [slotAnglesOpt]
  | cons a l ih =>
    cases a with
    | none =>
      rw [List.filterMap_cons_none (f := id) (a := none) rfl]
      simp only [slotAnglesOpt, List.map_cons, List.prod_cons, cosh_zero, inv_one, one_pow,
        one_mul]
      exact ih T
    | some u =>
      rw [List.filterMap_cons_some (f := id) (a := some u) rfl, sdiff_cons, ih]
      simp only [slotAnglesOpt, List.map_cons, List.prod_cons]
      rw [sech_sq_hcAngle hlam]
      have := hcZ_pos (G := G) hlam T
      field_simp

/-- The `k`-th slot angle: `0` for a missing slot, otherwise the angle of its vertex after
erasing the vertices of the earlier slots. -/
theorem slotAnglesOpt_getD (lam : ℝ) (T : Finset V) (l : List (Option V)) (k : ℕ) :
    (slotAnglesOpt G lam T l).getD k 0
      = (l.getD k none).elim 0
          (fun u => hcAngle G lam (T \ ((l.take k).filterMap id).toFinset) u) := by
  induction l generalizing T k with
  | nil => simp [slotAnglesOpt]
  | cons a l ih =>
    cases k with
    | zero => cases a <;> simp [slotAnglesOpt]
    | succ k =>
      cases a with
      | none =>
        rw [show slotAnglesOpt G lam T (none :: l) = 0 :: slotAnglesOpt G lam T l from rfl,
          List.getD_cons_succ, List.getD_cons_succ, List.take_succ_cons,
          List.filterMap_cons_none (f := id) (a := none) rfl, ih]
      | some u =>
        rw [show slotAnglesOpt G lam T (some u :: l)
            = hcAngle G lam T u :: slotAnglesOpt G lam (T.erase u) l from rfl,
          List.getD_cons_succ, List.getD_cons_succ, List.take_succ_cons,
          List.filterMap_cons_some (f := id) (a := some u) rfl, ih, sdiff_cons]

lemma prod_map_sq (ys : List ℝ) (f : ℝ → ℝ) :
    (ys.map (fun y => f y ^ 2)).prod = ((ys.map f).prod) ^ 2 := by
  induction ys with
  | nil => simp
  | cons y ys ih => simp only [List.map_cons, List.prod_cons, ih, mul_pow]

/-- Odds of `x` through an option-slot list covering its alive neighbours. -/
lemma hcOdds_eq_slots {lam : ℝ} (hlam : 0 ≤ lam) {S : Finset V} {x : V}
    (l : List (Option V)) (hl : (S.erase x) \ (l.filterMap id).toFinset = delNbhd G S x) :
    hcOdds (G := G) lam S x
      = lam * (((slotAnglesOpt G lam (S.erase x) l).map (fun y => (cosh y)⁻¹)).prod) ^ 2 := by
  rw [hcOdds, ← hl, hcZ_sdiff_somes hlam, prod_map_sq]
  have := hcZ_pos (G := G) hlam (S.erase x)
  field_simp

/-- `Y = F_k(slot angles)` for an option-slot list with at most `k` entries. -/
theorem hcAngle_eq_angF_opt {lam : ℝ} (hlam : 0 ≤ lam) {S : Finset V} {x : V} (hx : x ∈ S)
    (l : List (Option V)) (hl : (S.erase x) \ (l.filterMap id).toFinset = delNbhd G S x)
    {k : ℕ} (hk : l.length ≤ k) :
    hcAngle G lam S x
      = angF lam (fun i : Fin k => (slotAnglesOpt G lam (S.erase x) l).getD i 0) := by
  have hlen : (slotAnglesOpt G lam (S.erase x) l).length ≤ k := by
    rw [length_slotAnglesOpt]; exact hk
  unfold angF
  rw [prod_fin_sech_getD _ hlen]
  simp only [hcAngle, hx, if_true]
  congr 1
  rw [hcOdds_eq_slots hlam l hl, sqrt_mul hlam, sqrt_sq]
  apply List.prod_nonneg
  intro z hz
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hz
  exact (inv_pos.mpr (cosh_pos y)).le

/-- The deletion factor through an option-slot list: `cosh² Y = 1 + λ ∏ sech² y_i`. -/
theorem cosh_sq_eq_delFactor_opt {lam : ℝ} (hlam : 0 ≤ lam) {S : Finset V} {x : V}
    (hx : x ∈ S) (l : List (Option V))
    (hl : (S.erase x) \ (l.filterMap id).toFinset = delNbhd G S x) {k : ℕ} (hk : l.length ≤ k) :
    cosh (hcAngle G lam S x) ^ 2
      = delFactor lam (fun i : Fin k => (slotAnglesOpt G lam (S.erase x) l).getD i 0) := by
  have hlen : (slotAnglesOpt G lam (S.erase x) l).length ≤ k := by
    rw [length_slotAnglesOpt]; exact hk
  rw [cosh_sq', sinh_sq_hcAngle hlam hx, hcOdds_eq_slots hlam l hl, delFactor,
    prod_fin_sech_getD _ hlen]

/-! ### Port numberings and directed states -/

/-- A port numbering of `G` with `d + 1` ports per vertex: `nbr v i` is the neighbour on port
`i` (`none` for a missing slot). -/
structure PortNumbering (G : SimpleGraph V) (d : ℕ) where
  nbr : V → Fin (d + 1) → Option V
  adj_iff : ∀ v u, G.Adj v u ↔ ∃ i, nbr v i = some u

/-- A directed state: alive set, current vertex, incoming port. -/
structure HState (V : Type*) (d : ℕ) where
  S : Finset V
  x : V
  inc : Fin (d + 1)

namespace PortNumbering

variable {d : ℕ} (P : PortNumbering G d)

/-- The neighbour on nonreverse slot `k`. -/
def slotNbr (s : HState V d) (k : Fin d) : Option V := P.nbr s.x (s.inc.succAbove k)

/-- The `d` nonreverse slots in order. -/
def slots (s : HState V d) : List (Option V) := List.ofFn (P.slotNbr s)

/-- The alive set of the child through slot `k`: erase the departing vertex and the earlier
physical neighbours. -/
def childSet (s : HState V d) (k : Fin d) : Finset V :=
  (s.S.erase s.x) \ (((P.slots s).take k).filterMap id).toFinset

/-- A port of `u` leading back to `x` (if any). -/
def backPort (u x : V) : Fin (d + 1) := by
  classical exact if h : ∃ i, P.nbr u i = some x then Classical.choose h else 0

lemma nbr_backPort {u x : V} (h : ∃ i, P.nbr u i = some x) : P.nbr u (P.backPort u x) = some x := by
  classical
  unfold backPort
  rw [dif_pos h]
  exact Classical.choose_spec h

/-- The child through slot `k` (`none` if the slot is missing or its vertex is unavailable). -/
def child (s : HState V d) (k : Fin d) : Option (HState V d) :=
  (P.slotNbr s k).bind fun u =>
    if u ∈ P.childSet s k then some ⟨P.childSet s k, u, P.backPort u s.x⟩ else none

/-- Good states: the current vertex is alive and its predecessor is erased. -/
def Good (s : HState V d) : Prop := s.x ∈ s.S ∧ ∀ u, P.nbr s.x s.inc = some u → u ∉ s.S

variable (G) in
/-- The angle of an optional state (`0` for a dead history). -/
def stAngle (lam : ℝ) : Option (HState V d) → ℝ
  | none => 0
  | some s => hcAngle G lam s.S s.x

lemma mem_slots_somes (s : HState V d) (y : V) :
    y ∈ ((P.slots s).filterMap id).toFinset ↔ ∃ k, P.slotNbr s k = some y := by
  simp [slots, List.mem_filterMap, List.mem_ofFn]

lemma sdiff_slots {s : HState V d} (hs : P.Good s) :
    (s.S.erase s.x) \ ((P.slots s).filterMap id).toFinset = delNbhd G s.S s.x := by
  ext y
  simp only [mem_sdiff, mem_erase, P.mem_slots_somes, delNbhd, mem_insert,
    SimpleGraph.mem_neighborFinset, not_or]
  constructor
  · rintro ⟨⟨hyx, hyS⟩, hno⟩
    refine ⟨hyS, hyx, fun hadj => hno ?_⟩
    obtain ⟨i, hi⟩ := (P.adj_iff s.x y).mp hadj
    have hne : i ≠ s.inc := by
      rintro rfl; exact hs.2 y hi hyS
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hne
    exact ⟨k, by rw [slotNbr, hk, hi]⟩
  · rintro ⟨hyS, hyx, hnadj⟩
    refine ⟨⟨hyx, hyS⟩, fun ⟨k, hk⟩ => hnadj ((P.adj_iff s.x y).mpr ⟨_, hk⟩)⟩

lemma slots_getD (s : HState V d) (k : Fin d) : (P.slots s).getD k none = P.slotNbr s k := by
  simp [slots, List.getD_eq_getElem?_getD]

/-- The child's angle is the `k`-th slot angle. -/
lemma stAngle_child (lam : ℝ) (s : HState V d) (k : Fin d) :
    stAngle G lam (P.child s k) = (slotAnglesOpt G lam (s.S.erase s.x) (P.slots s)).getD k 0 := by
  rw [slotAnglesOpt_getD, P.slots_getD]
  unfold child
  rcases h : P.slotNbr s k with _ | u
  · simp [stAngle]
  · simp only [Option.bind_some, Option.elim_some]
    by_cases hu : u ∈ P.childSet s k
    · rw [if_pos hu]; rfl
    · rw [if_neg hu]
      exact (if_neg hu).symm

/-- **Exact recursion on good states**: `Y = F(Y(child_1), …, Y(child_d))`. -/
theorem gibbs {lam : ℝ} (hlam : 0 ≤ lam) {s : HState V d} (hs : P.Good s) :
    hcAngle G lam s.S s.x = angF lam (fun k => stAngle G lam (P.child s k)) := by
  rw [hcAngle_eq_angF_opt hlam hs.1 (P.slots s) (P.sdiff_slots hs) (k := d) (by simp [slots])]
  congr 1
  funext k
  rw [P.stAngle_child]

/-- Children of good states are good. -/
theorem child_good {s s' : HState V d} {k : Fin d} (h : P.child s k = some s') :
    P.Good s' := by
  unfold child at h
  rcases hu : P.slotNbr s k with _ | u
  · rw [hu] at h; simp at h
  · rw [hu] at h
    simp only [Option.bind_some] at h
    by_cases hmem : u ∈ P.childSet s k
    · rw [if_pos hmem] at h
      cases h
      refine ⟨hmem, fun w hw => ?_⟩
      have hadj : G.Adj s.x u := (P.adj_iff s.x u).mpr ⟨_, hu⟩
      have hback := P.nbr_backPort ((P.adj_iff u s.x).mp hadj.symm)
      rw [hback] at hw
      cases hw
      intro hx
      exact (mem_erase.mp (mem_sdiff.mp hx).1).1 rfl
    · rw [if_neg hmem] at h; cases h

lemma child_card_lt {s s' : HState V d} (hs : P.Good s) {k : Fin d} (h : P.child s k = some s') :
    s'.S.card < s.S.card := by
  unfold child at h
  rcases hu : P.slotNbr s k with _ | u
  · rw [hu] at h; simp at h
  · rw [hu] at h
    simp only [Option.bind_some] at h
    by_cases hmem : u ∈ P.childSet s k
    · rw [if_pos hmem] at h
      cases h
      calc (P.childSet s k).card ≤ (s.S.erase s.x).card := card_le_card sdiff_subset
        _ < s.S.card := card_erase_lt_of_mem hs.1
    · rw [if_neg hmem] at h; cases h

/-! ### Words -/

/-- The state reached by the slot word `w` of length `t` (`none` if the history died). -/
def runF (s : HState V d) : (t : ℕ) → (Fin t → Fin d) → Option (HState V d)
  | 0, _ => some s
  | t + 1, w => (runF s t (Fin.init w)).bind fun s' => P.child s' (w (Fin.last t))

lemma runF_snoc (s : HState V d) (t : ℕ) (w : Fin t → Fin d) (k : Fin d) :
    P.runF s (t + 1) (Fin.snoc w k) = (P.runF s t w).bind fun s' => P.child s' k := by
  simp [runF, Fin.init_snoc, Fin.snoc_last]

lemma runF_good {s : HState V d} (hs : P.Good s) :
    ∀ (t : ℕ) (w : Fin t → Fin d) {s'}, P.runF s t w = some s' → P.Good s' := by
  intro t
  induction t with
  | zero => intro w s' h; cases h; exact hs
  | succ t ih =>
    intro w s' h
    simp only [runF] at h
    rcases h1 : P.runF s t (Fin.init w) with _ | s''
    · rw [h1] at h; cases h
    · rw [h1] at h
      exact P.child_good h

lemma runF_card {s : HState V d} (hs : P.Good s) :
    ∀ (t : ℕ) (w : Fin t → Fin d) {s'}, P.runF s t w = some s' → s'.S.card + t ≤ s.S.card := by
  intro t
  induction t with
  | zero => intro w s' h; cases h; simp
  | succ t ih =>
    intro w s' h
    simp only [runF] at h
    rcases h1 : P.runF s t (Fin.init w) with _ | s''
    · rw [h1] at h; cases h
    · rw [h1] at h
      have := P.child_card_lt (P.runF_good hs t _ h1) h
      have := ih _ h1
      omega

/-- No live history at depth `|S|`: a live word has length `< |S|`. -/
theorem runF_lt_card {s : HState V d} (hs : P.Good s) {t : ℕ} {w : Fin t → Fin d} {s'}
    (h : P.runF s t w = some s') : t < s.S.card := by
  have h1 := P.runF_card hs t w h
  have h2 : 0 < s'.S.card := card_pos.mpr ⟨_, (P.runF_good hs t w h).1⟩
  omega

variable (G) in
/-- The angle along a word (`0` on a dead history). -/
def Yt (lam : ℝ) (s : HState V d) (t : ℕ) (w : Fin t → Fin d) : ℝ :=
  stAngle G lam (P.runF s t w)

/-- **The recursion along live words**: `Y(w) = F(Y(w·1), …, Y(w·d))`. -/
theorem Yt_gibbs {lam : ℝ} (hlam : 0 ≤ lam) {s : HState V d} (hs : P.Good s) {t : ℕ}
    {w : Fin t → Fin d} {s'} (h : P.runF s t w = some s') :
    P.Yt G lam s t w = angF lam (fun k => P.Yt G lam s (t + 1) (Fin.snoc w k)) := by
  unfold Yt
  rw [h]
  simp only [stAngle, runF_snoc, h, Option.bind_some]
  exact P.gibbs hlam (P.runF_good hs t w h)

end PortNumbering

end CriticalCounting
