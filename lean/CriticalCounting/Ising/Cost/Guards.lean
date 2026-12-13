import CriticalCounting.Ising.Cost.TimeM
import CriticalCounting.Ising.SpineArrays

/-!
# Cost of the array guards: endpoint slots and the `fits` test

Paper (§1.1): "Replace each original vertex by a path of `Δ` ports. Attach its incident edges
to distinct ports." The formalized input step (`Ising/SpineArrays.lean`) numbers the `2b` edge
ends in disjoint-sum order and gives each end the slot
`slot l r i = #{earlier ends at the same vertex}`; `fits l r Δ` tests `slot < Δ` for every end,
and `left`/`right` are the slots of the two ends of each edge.

Monadic mirrors (value theorems in brackets):
* `ownerM` reads one endpoint array entry, cost `index + 1` [`ownerM_val`];
* `slotM l r i` computes `slot l r i` by two list filters over all `2b` ends and a length
  [`slotM_val`], time `≤ slotBound b v` (`slotM_time_le`), i.e. `O(b² + b·log(bv))`;
* `tableM l r` tabulates all slots once (`tableM_val`: `(ends b).map (slot l r)`),
  time `≤ tableBound b v = 2b·slotBound b v + 2b + 1`;
* `checkM Δ t` decides `fits l r Δ` from the table (`checkM_val`),
  time `≤ checkBound b Δ`.
The table `t` is also the port table handed to the coefficient oracle (`left i = t[code (inl i)]`,
`right i = t[code (inr i)]`, `left_eq_table`); a callback may use it, but nothing enforces this.

Cost conventions: `Ising/Cost/TimeM.lean` (input reads cost `index + 1`).
-/

namespace CriticalCounting.Ising.Cost
open TimeM Finset
open CriticalCounting.Ising.Spine.Plan.ArrayInput

theorem sum_map_le {α : Type} (l : List α) (g : α → ℕ) (c : ℕ) (h : ∀ a ∈ l, g a ≤ c) :
    (l.map g).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have := h a List.mem_cons_self
    have := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem card_filter_eq_length {α : Type} [Fintype α] (L : List α) (hnd : L.Nodup)
    (hall : ∀ a, a ∈ L) (P : α → Prop) [DecidablePred P] :
    (univ.filter P).card = (L.filter (fun a => decide (P a))).length := by
  classical
  rw [← List.toFinset_card_of_nodup (hnd.filter _)]
  congr 1
  ext a
  simp [hall]

section Ends

/-- All `2b` edge ends, in the order of `code`. -/
def ends (b : ℕ) : List (End b) := List.ofFn (fun k : Fin (b+b) => finSumFinEquiv.symm k)

theorem ends_nodup (b : ℕ) : (ends b).Nodup :=
  List.nodup_ofFn.mpr (Equiv.injective _)

theorem ends_mem {b : ℕ} (i : End b) : i ∈ ends b :=
  List.mem_ofFn.mpr ⟨finSumFinEquiv i, Equiv.symm_apply_apply _ _⟩

@[simp] theorem ends_length (b : ℕ) : (ends b).length = b + b := by simp [ends]

theorem code_val_lt {b : ℕ} (i : End b) : (code i).val < b + b := (code i).isLt

theorem edge_lt {b : ℕ} (i : End b) : (edge i).val < b := (edge i).isLt

end Ends

variable {v b : ℕ} (l r : Fin b → Fin v) (q : Fin b → ℚ)

/-- Read the vertex of an end from the endpoint arrays. -/
def ownerM : End b → TimeM (Fin v)
  | .inl i => readF l i
  | .inr i => readF r i

@[simp] theorem ownerM_val (i : End b) : (ownerM l r i).val = owner l r i := by
  cases i <;> rfl

theorem ownerM_time (i : End b) : (ownerM l r i).time ≤ b := by
  cases i with
  | inl i => exact i.isLt
  | inr i => exact i.isLt

/-- Test whether end `j` sits at vertex `x` (one array read, one comparison). -/
def sameM (x : Fin v) (j : End b) : TimeM Bool := do
  let y ← ownerM l r j
  eqN y.val x.val

@[simp] theorem sameM_val (x : Fin v) (j : End b) :
    (sameM l r x j).val = decide ((owner l r j).val = x.val) := by
  simp [sameM, eqN]

theorem sameM_time (x : Fin v) (j : End b) :
    (sameM l r x j).time = (ownerM l r j).time + (sizeN (owner l r j).val + sizeN x.val + 1) := by
  simp [sameM, eqN]

/-- Test whether end `j` precedes end `i` (one comparison of codes). -/
def beforeM (i j : End b) : TimeM Bool := ltN (code j).val (code i).val

@[simp] theorem beforeM_val (i j : End b) :
    (beforeM i j).val = decide ((code j).val < (code i).val) := rfl

theorem beforeM_time (i j : End b) :
    (beforeM i j).time = sizeN (code j).val + sizeN (code i).val + 1 := rfl

/-- Monadic `slot`: filter the ends at the same vertex, then the earlier ones, then count. -/
def slotM (i : End b) : TimeM ℕ := do
  let x ← ownerM l r i
  let inc ← filterL (sameM l r x) (ends b)
  let bef ← filterL (beforeM i) inc
  lengthL bef

theorem slotM_val (i : End b) : (slotM l r i).val = slot l r i := by
  simp only [slotM, val_bind, filterL_val, ownerM_val, sameM_val, beforeM_val, lengthL,
    val_charge]
  rw [slot, beforeEnd, incident, Finset.filter_filter,
    card_filter_eq_length (ends b) (ends_nodup b) ends_mem, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro j _
  rw [Bool.decide_and, Bool.and_comm]
  simp only [Fin.val_inj, Fin.lt_def]

/-- Explicit bound for one slot. -/
def slotBound (b v : ℕ) : ℕ :=
  b + 2 * b * (b + 2 * Nat.size v + 1) + 2 * b * (2 * Nat.size (b + b) + 2) + 4 * b + 3

theorem slotM_time_le (i : End b) : (slotM l r i).time ≤ slotBound b v := by
  have hv : ∀ y : Fin v, Nat.size y.val ≤ Nat.size v := fun y => size_mono y.isLt.le
  have hc : ∀ j : End b, Nat.size (code j).val ≤ Nat.size (b + b) :=
    fun j => size_mono (code j).isLt.le
  simp only [slotM, time_bind, filterL_time, filterL_val, lengthL, time_charge, ownerM_val,
    sameM_val, sameM_time, beforeM_time]
  set inc := (ends b).filter (fun j => decide ((owner l r j).val = (owner l r i).val))
  have hinc : inc.length ≤ b + b := (List.length_filter_le _ _).trans (ends_length b).le
  set bef := inc.filter (fun j => decide ((code j).val < (code i).val))
  have hbef : bef.length ≤ b + b := (List.length_filter_le _ _).trans hinc
  have h1 := ownerM_time l r i
  have h2 : ((ends b).map (fun j => (ownerM l r j).time +
      (sizeN (owner l r j).val + sizeN (owner l r i).val + 1))).sum ≤
      (b + b) * (b + 2 * Nat.size v + 1) := by
    rw [← ends_length b]
    refine sum_map_le _ _ _ (fun j _ => ?_)
    have := ownerM_time l r j
    have := hv (owner l r j)
    have := hv (owner l r i)
    unfold sizeN; omega
  have h3 : (inc.map (fun j => sizeN (code j).val + sizeN (code i).val + 1)).sum ≤
      (b + b) * (2 * Nat.size (b + b) + 1) := by
    refine (sum_map_le _ _ (2 * Nat.size (b + b) + 1) (fun j _ => ?_)).trans
      (Nat.mul_le_mul_right _ hinc)
    have := hc j
    have := hc i
    unfold sizeN; omega
  rw [ends_length]
  have hbef' : (List.filter (fun a => (beforeM i a).val) inc).length ≤ b + b :=
    (List.length_filter_le _ _).trans hinc
  have e1 : (b + b) * (b + 2 * Nat.size v + 1) = 2 * b * (b + 2 * Nat.size v + 1) := by ring
  have e2 : (b + b) * (2 * Nat.size (b + b) + 1) + (b + b) = 2 * b * (2 * Nat.size (b + b) + 2) := by
    ring
  unfold slotBound
  omega

/-- The slot table (all `2b` slots, computed once). -/
def tableM : TimeM (List ℕ) := mapL (slotM l r) (ends b)

@[simp] theorem tableM_val : (tableM l r).val = (ends b).map (slot l r) := by
  simp [tableM, slotM_val]

def tableBound (b v : ℕ) : ℕ := (b + b) * slotBound b v + (b + b) + 1

theorem tableM_time_le : (tableM l r).time ≤ tableBound b v := by
  simp only [tableM, mapL_time, ends_length]
  have := sum_map_le (ends b) (fun i => (slotM l r i).time) (slotBound b v)
    (fun i _ => slotM_time_le l r i)
  rw [ends_length] at this
  unfold tableBound
  omega

theorem slot_le (i : End b) : slot l r i ≤ b + b := by
  have h := slot_lt_degree l r i
  have h2 : (incident l r (owner l r i)).card ≤ b + b := by
    refine (card_le_univ _).trans ?_
    simp
  omega

/-- `fits` from a table of slots (no short circuit). -/
def checkM (Δ : ℕ) (t : List ℕ) : TimeM Bool := allL (fun s => ltN s Δ) t

theorem fits_iff (Δ : ℕ) :
    fits l r Δ ↔ ((ends b).map (slot l r)).all (fun s => decide (s < Δ)) = true := by
  simp only [fits, List.all_eq_true, List.mem_map, decide_eq_true_eq]
  constructor
  · rintro h s ⟨i, -, rfl⟩
    exact h i
  · intro h i
    exact h _ ⟨i, ends_mem i, rfl⟩

/-- On the true table, the check decides `fits`. -/
theorem checkM_val (Δ : ℕ) : (checkM Δ ((ends b).map (slot l r))).val = decide (fits l r Δ) := by
  have h := fits_iff l r Δ
  simp only [checkM, allL_val, ltN_val]
  by_cases hf : fits l r Δ
  · rw [decide_eq_true hf]; exact h.mp hf
  · rw [decide_eq_false hf]
    exact Bool.eq_false_iff.mpr (fun h' => hf (h.mpr h'))

def checkBound (b Δ : ℕ) : ℕ := (b + b) * (Nat.size (b + b) + Nat.size Δ + 1) + (b + b) + 1

theorem checkM_time_le (Δ : ℕ) : (checkM Δ ((ends b).map (slot l r))).time ≤ checkBound b Δ := by
  simp only [checkM, allL_time, ltN_time, List.map_map, List.length_map, ends_length]
  have := sum_map_le (ends b) ((fun s => sizeN s + sizeN Δ + 1) ∘ slot l r)
    (Nat.size (b + b) + Nat.size Δ + 1)
    (fun i _ => by
      have := size_mono (slot_le l r i)
      simp only [Function.comp, sizeN]; omega)
  rw [ends_length] at this
  unfold checkBound
  omega

/-- The port table read by the oracle agrees with `left`/`right`. -/
theorem left_eq_table {Δ : ℕ} (ok : fits l r Δ) (i : Fin b) :
    ((left l r ok i : Fin Δ) : ℕ) = ((ends b).map (slot l r)).getD (code (.inl i : End b)).val 0 := by
  have h : (finSumFinEquiv.symm ⟨i.val, by omega⟩ : End b) = .inl i := by
    rw [Equiv.symm_apply_eq]; rfl
  have hi : i.val < b + b := by omega
  simp [List.getD_eq_getElem?_getD, ends, left, position, code, h, hi]

theorem right_eq_table {Δ : ℕ} (ok : fits l r Δ) (i : Fin b) :
    ((right l r ok i : Fin Δ) : ℕ) = ((ends b).map (slot l r)).getD (code (.inr i : End b)).val 0 := by
  have h : (finSumFinEquiv.symm ⟨i.val + b, by omega⟩ : End b) = .inr i := by
    rw [Equiv.symm_apply_eq]; ext; simp [Nat.add_comm]
  simp [List.getD_eq_getElem?_getD, ends, right, position, code, h]

end CriticalCounting.Ising.Cost
