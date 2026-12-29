import DegreeFree.Order
import Mathlib.Data.Fintype.Prod

/-! Each real slot remembers an edge and the endpoint on which it sits.
Padded places in a scan carry no slot and contribute no output coordinate.
-/

namespace CriticalCounting.Threshold.Spin
open Finset

abbrev Slot (E : Type) := E × Bool

namespace Slot
variable {V E : Type}
def opp (a : Slot E) : Slot E := (a.1,!a.2)
def site (edge : E → V × V) (a : Slot E) : V :=
  if a.2 then (edge a.1).1 else (edge a.1).2

@[simp] theorem opp_label (a : Slot E) : (opp a).1 = a.1 := rfl
@[simp] theorem opp_opp (a : Slot E) : opp (opp a) = a := by simp [opp]
@[simp] theorem opp_ne (a : Slot E) : opp a ≠ a := by
  rcases a with ⟨e,_|_⟩ <;> simp [opp]

theorem either {a b : Slot E} (h : b.1 = a.1) : b = a ∨ b = opp a := by
  rcases a with ⟨e,_|_⟩ <;> rcases b with ⟨f,_|_⟩ <;> simp_all [opp]

theorem ends (edge : E → V × V) (a : Slot E) : Ends (edge a.1) (site edge a) (site edge (opp a)) := by
  rcases a with ⟨e,_|_⟩ <;> simp [site,opp,Ends]

variable [DecidableEq V]

def atSite (edge : E → V × V) (v : V) (e : E) : Slot E :=
  (e,decide ((edge e).1 = v))

@[simp] theorem at_label (edge : E → V × V) (v : V) (e : E) : (atSite edge v e).1 = e := rfl

theorem at_correct {edge : E → V × V} {v : V} {e : E}
    (h : (edge e).1 = v ∨ (edge e).2 = v) : site edge (atSite edge v e) = v := by
  by_cases h' : (edge e).1 = v
  · simp [site,atSite,h']
  · simp [site,atSite,h',h.resolve_left h']

theorem at_unique {edge : E → V × V} {b : Slot E} (hs : (edge b.1).1 ≠ (edge b.1).2) :
    atSite edge (site edge b) b.1 = b := by
  rcases b with ⟨e,_|_⟩ <;> simp_all [site, atSite]

end Slot

open Slot

structure Layout (E : Type) (d : ℕ) where
  scan : Slot E → Fin d → Fin d → Option (Slot E)

namespace Layout
variable {V E : Type} {d : ℕ} [DecidableEq V]

structure Fits (L : Layout E d) (edge : E → V × V) where
  simple : ∀ e, (edge e).1 ≠ (edge e).2
  pos : Slot E → Slot E → Equiv.Perm (Fin d)
  read : ∀ a i j b, L.scan a i j = some b ↔
    b ≠ a ∧ site edge b = site edge a ∧ pos a b i = j

variable [DecidableEq E] (L : Layout E d)

def marks (a : Slot E) (i : Fin d) : ℕ → Finset (Slot E)
  | 0 => {a}
  | j+1 =>
    if hj : j < d then
      match L.scan a i ⟨j,hj⟩ with
      | none => marks a i j
      | some b => insert b (marks a i j)
    else marks a i j

theorem arrival (a : Slot E) (i : Fin d) (j : ℕ) : a ∈ L.marks a i j := by
  induction j with
  | zero => exact mem_singleton_self a
  | succ j ih =>
    rw [marks]
    split
    · split
      · exact ih
      · exact mem_insert_of_mem ih
    · exact ih

theorem marks_dummy {a : Slot E} {i j : Fin d} (h : L.scan a i j = none) :
    L.marks a i (j.val+1) = L.marks a i j.val := by
  simp [marks,j.isLt,h]

theorem marks_real {a b : Slot E} {i j : Fin d} (h : L.scan a i j = some b) :
    L.marks a i (j.val+1) = insert b (L.marks a i j.val) := by
  simp [marks,j.isLt,h]

namespace Fits
variable {L} {edge : E → V × V} (h : L.Fits edge)
    {a b : Slot E} {i j : Fin d}

include h in
omit [DecidableEq V] [DecidableEq E] in
theorem no_loop (a : Slot E) : site edge a ≠ site edge (opp a) :=
  (ends edge a).ne (h.simple _)

include h in
theorem real (he : L.scan a i j = some b) :
    b ≠ a ∧ site edge b = site edge a ∧ b.1 ≠ a.1 := by
  obtain ⟨hn,hs,_⟩ := (h.read _ _ _ _).mp he
  refine ⟨hn,hs,fun hh => ?_⟩
  rw [(either hh).resolve_left hn] at hs
  exact h.no_loop _ hs.symm

include h in
omit [DecidableEq V] in
theorem mem_marks (a b : Slot E) (i : Fin d) (k : ℕ) (hk : k ≤ d) :
    b ∈ L.marks a i k ↔ b = a ∨ (site edge b = site edge a ∧ (h.pos a b i).val < k) := by
  induction k with
  | zero => simp [marks]
  | succ k ih =>
    have ih' := ih (by omega)
    rw [marks,dite_eq_left (show k < d from hk)]
    let l : Fin d := ⟨k,hk⟩
    have hh : L.scan a i l = some b ↔ b ≠ a ∧ site edge b = site edge a ∧
        (h.pos a b i).val = k := by
      rw [h.read]
      simp [l,Fin.ext_iff]
    cases he : L.scan a i l with
    | none =>
      rw [he] at hh
      change b ∈ L.marks a i k ↔ _
      rw [ih']
      grind
    | some c =>
      rw [he] at hh
      change b ∈ insert c (L.marks a i k) ↔ _
      rw [mem_insert,ih']
      grind

include h in
theorem marked_site {k : ℕ} (hk : k ≤ d) (hb : b ∈ L.marks a i k) :
    site edge b = site edge a := by
  rcases (h.mem_marks _ _ _ _ hk).mp hb with he|hh
  · rw [he]
  · exact hh.1

include h in
theorem fresh (he : L.scan a i j = some b) : b ∉ L.marks a i j.val := by
  obtain ⟨hn,_,hp⟩ := (h.read _ _ _ _).mp he
  rw [h.mem_marks _ _ _ _ j.isLt.le]
  simp [hp,hn]

include h in
theorem last (a b : Slot E) (i : Fin d) : b ∈ L.marks a i d ↔ site edge b = site edge a := by
  rw [h.mem_marks _ _ _ _ le_rfl]
  simp only [(h.pos a b i).isLt,and_true]
  exact or_iff_right_of_imp (fun e => by rw [e])

end Fits
end Layout
end CriticalCounting.Threshold.Spin
