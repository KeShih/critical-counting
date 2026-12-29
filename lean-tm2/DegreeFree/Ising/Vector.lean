import DegreeFree.Ising.Query
import DegreeFree.Ising.Rule

/-!
The unnormalized visible vector. Missing slots are omitted throughout.
Before projection, only the two coordinates of the newly frozen edge
change visibility. A take can recover the common scalar using the arrival
coordinate alone. Every marked slot is still removed from its numerator.
-/

namespace CriticalCounting.Threshold.Spin
open Finset Slot
noncomputable section

variable {E V D : Type}

variable [DecidableEq E] [Fintype V] [DecidableEq V]

def raw (A : Finset E) (P : Finset (Slot E)) (edge : E → V × V) (t : E → ℝ)
    (v : V) (c : Slot E) : ℝ :=
  if c.1 ∈ A ∨ c ∈ P then 0 else corr A edge t (v,site edge c)

def visible (A : Finset E) (P : Finset (Slot E)) (edge : E → V × V) (t : E → ℝ)
    (v : V) (k : ℝ) (c : Slot E) := raw A P edge t v c / k

variable {A : Finset E} {P : Finset (Slot E)} {edge : E → V × V} {t : E → ℝ}
    {v : V} {a b : Slot E} {k : ℝ}

theorem visible_bound (ht : ∀ e ∈ A, |t e| < 1) (hk : k = 0 ∨ 1 ≤ k)
    (P : Finset (Slot E)) (v : V) (c : Slot E) :
    |visible A P edge t v k c| ≤ 1 := by
  rcases hk with rfl|hk
  · simp [visible]
  unfold visible raw
  split
  · simp
  · rw [abs_div,abs_of_pos (by linarith : 0 < k),div_le_iff₀ (by linarith),one_mul]
    exact (corr_le_one A edge t ht _ _).trans hk

theorem raw_frozen (ht : ∀ e ∈ A, |t e| < 1)
    (ha : b.1 ∉ A) (hb : b ∉ P) (hs : site edge b = v) (c : Slot E) :
    raw A P edge t v c = raw A (insert b P) edge t v c + (if c = b then 1 else 0) := by
  by_cases h : c = b
  · subst c
    simp [raw,ha,hb,hs,corr_self A edge t ht]
  · simp [raw,h]

theorem raw_active (ht : ∀ e ∈ insert b.1 A, |t e| < 1)
    (ha : b.1 ∉ A) (hs : site edge b = v) (P : Finset (Slot E)) (c : Slot E) :
    (1 + t b.1 * corr A edge t (v,site edge (opp b))) *
      raw (insert b.1 A) P edge t v c =
      mask (both b) (raw A (insert b P) edge t v) c +
      t b.1 * mask (P ∪ both b) (raw A {opp b} edge t (site edge (opp b))) c := by
  by_cases he : c.1 = b.1
  · simp [raw,mask,mem_both,he]
  have hne : c ≠ b := fun h => he (congrArg Prod.fst h)
  have hne' : c ≠ opp b := fun h => he (show c.1 = (opp b).1 from congrArg Prod.fst h)
  by_cases h : c.1 ∈ A ∨ c ∈ P
  · rcases h with h|h <;> simp [mask,raw,he,h,mem_both]
  obtain ⟨hn,hp⟩ := not_or.mp h
  simp only [mask,mem_both,mem_union,raw,mem_insert,mem_singleton]
  simp only [he,hne,hne',hn,hp,or_self,ite_false]
  exact corr_insert_ends A edge t ha ht _ (by rw [← hs]; exact ends _ _)

theorem raw_opposite (hn : b.1 ∉ A) (hs : site edge b = v)
    (hne : (edge b.1).1 ≠ (edge b.1).2) (hp : ∀ c ∈ P, site edge c = v) (t : E → ℝ) :
    raw A (insert b P) edge t v (opp b) = corr A edge t (v,site edge (opp b)) := by
  have hh : opp b ∉ P := by
    intro h
    exact (ends edge b).ne hne (hs.trans (hp _ h).symm)
  simp [raw,hh,hn]

theorem raw_arrival (ha : a.1 ∉ A) (hb : b.1 ≠ a.1) (edge : E → V × V) (t : E → ℝ) :
    raw A {opp b} edge t (site edge (opp b)) a = corr A edge t (site edge a,site edge (opp b)) := by
  have h : a ≠ opp b := fun hh => hb (congrArg Prod.fst hh).symm
  simp [raw,ha,h,corr_sym A edge t (site edge (opp b)) (site edge a)]

namespace Layout.Fits
variable {d : ℕ} {L : Layout E d} (h : L.Fits edge) (ha : a.1 ∉ A)

theorem raw_last (t : E → ℝ) (i : Fin d) (c : Slot E) :
    raw ((h.order a A ha).graph i d) (L.marks a i d) edge t (site edge a) c = 0 := by
  by_cases hs : site edge c = site edge a
  · simp [raw,(h.last a c i).mpr hs]
  unfold raw
  split
  · rfl
  · exact corr_eq_zero_of_isolated (h.graph_isolated ha i) (Ne.symm hs) t

theorem normalize (t : E → ℝ) (i : Fin d) (j : ℕ) (hj : j ≤ d) (c : Slot E) :
    ((d:ℝ)-j) * visible ((h.order a A ha).graph i j) (L.marks a i j) edge t (site edge a)
      ((d:ℝ)-j) c =
    raw ((h.order a A ha).graph i j) (L.marks a i j) edge t (site edge a) c := by
  rcases hj.eq_or_lt with rfl|hj
  · rw [sub_self,zero_mul,h.raw_last ha]
  · exact mul_div_cancel₀ _ (sub_ne_zero.mpr (by exact_mod_cast hj.ne'))

end Layout.Fits
end
end CriticalCounting.Threshold.Spin
