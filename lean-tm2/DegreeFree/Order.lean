import DegreeFree.Geometry
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Group.Fin.Basic

/-!
A scan is specified by positions of real, active edges and their partial
inverse. For a fixed edge its position must be a permutation of the
starting positions. Frozen and padding positions have no active edge.
-/

namespace CriticalCounting.Threshold.Spin
open Finset
variable {V E : Type} {T : Finset E} {d : ℕ}

structure Order (T : Finset E) (d : ℕ) where
  pos : E → Equiv.Perm (Fin d)
  read : Fin d → ℕ → Option E
  find : ∀ i j e, read i j = some e ↔ e ∈ T ∧ (pos e i).val = j

namespace Order
variable (o : Order T d)

def remaining (i : Fin d) (j : ℕ) := T.filter fun e => j ≤ (o.pos e i).val

theorem mem {i : Fin d} {j : ℕ} {e : E} : e ∈ o.remaining i j ↔ e ∈ T ∧ j ≤ (o.pos e i).val :=
  mem_filter

theorem first (i : Fin d) : o.remaining i 0 = T := by simp [remaining]

theorem last (i : Fin d) : o.remaining i d = ∅ := by
  ext e
  simp [mem, (o.pos e i).isLt.not_ge]

theorem inj (i : Fin d) {e f : E} (he : e ∈ T) (hf : f ∈ T)
    (h : (o.pos e i).val = (o.pos f i).val) : e = f := by
  have h1 := (o.find i _ e).mpr ⟨he,h⟩
  have h2 := (o.find i _ f).mpr ⟨hf,rfl⟩
  exact Option.some.inj (h1.symm.trans h2)

theorem size (i : Fin d) (j : ℕ) : (o.remaining i j).card ≤ d - j := by
  rw [← Nat.card_Ico]
  apply card_le_card_of_injOn (fun e => (o.pos e i).val)
  · exact fun e he => mem_Ico.mpr ⟨(o.mem.mp he).2, (o.pos e i).isLt⟩
  · exact fun _ he _ hf hh => o.inj i (o.mem.mp he).1 (o.mem.mp hf).1 hh

theorem unchanged {i : Fin d} {j : ℕ} (h : o.read i j = none) :
    o.remaining i j = o.remaining i (j+1) := by
  ext e
  rw [o.mem,o.mem]
  refine ⟨fun h' => ⟨h'.1, Nat.lt_of_le_of_ne h'.2 ?_⟩, fun h' => ⟨h'.1, Nat.le_of_lt h'.2⟩⟩
  intro he
  have hh := (o.find i j e).mpr ⟨h'.1,he.symm⟩
  simp [h] at hh

variable [DecidableEq E]

theorem removed {i : Fin d} {j : ℕ} {e : E} (h : o.read i j = some e) :
    e ∉ o.remaining i (j+1) ∧ o.remaining i j = insert e (o.remaining i (j+1)) := by
  obtain ⟨he,hpos⟩ := (o.find i j e).mp h
  refine ⟨by simp [mem,hpos], ?_⟩
  ext f
  rw [o.mem,mem_insert,o.mem]
  constructor
  · intro hf
    rcases hf.2.eq_or_lt with h'|h'
    · exact .inl (o.inj i hf.1 he (h'.symm.trans hpos.symm))
    · exact .inr ⟨hf.1,h'⟩
  · rintro (rfl|⟨hf,h'⟩)
    · exact ⟨he,hpos.ge⟩
    · exact ⟨hf,Nat.le_of_lt h'⟩

variable [DecidableEq V] {A : Finset E} {edge : E → V × V} {v : V}

def base (A : Finset E) (edge : E → V × V) (v : V) := A \ star A edge v

variable (p : Order (star A edge v) d)

def graph (i : Fin d) (j : ℕ) := p.remaining i j ∪ base A edge v

theorem graph_subset (i : Fin d) (j : ℕ) : p.graph i j ⊆ A := by
  exact union_subset (Subset.trans (filter_subset _ _) (filter_subset _ _)) sdiff_subset

theorem graph_start (i : Fin d) : p.graph i 0 = A := by
  rw [graph,first,base,union_comm,sdiff_union_of_subset (show star A edge v ⊆ A from filter_subset _ _)]

theorem graph_star (i : Fin d) (j : ℕ) :
    star (p.graph i j) edge v = p.remaining i j := by
  ext e
  constructor
  · intro he
    obtain ⟨he,hv⟩ := mem_filter.mp he
    rcases mem_union.mp he with he|he
    · exact he
    · obtain ⟨hm,hn⟩ := mem_sdiff.mp he
      exact (hn (mem_filter.mpr ⟨hm,hv⟩)).elim
  · intro he
    exact mem_filter.mpr ⟨mem_union_left _ he,(mem_filter.mp (p.mem.mp he).1).2⟩

theorem graph_degree (i : Fin d) {j : ℕ} (hj : j ≤ d) :
    degree (p.graph i j) edge v + j ≤ d := by
  rw [degree,p.graph_star]
  exact Nat.add_le_of_le_sub hj (p.size i j)

theorem disjoint (i : Fin d) (j : ℕ) : Disjoint (p.remaining i j) (base A edge v) := by
  exact disjoint_left.mpr fun _ he hf => (mem_sdiff.mp hf).2 (p.mem.mp he).1

theorem graph_removed {i : Fin d} {j : ℕ} {e : E} (h : p.read i j = some e) :
    e ∉ p.graph i (j+1) ∧ p.graph i j = insert e (p.graph i (j+1)) := by
  obtain ⟨hn,he⟩ := p.removed h
  have hx := ((p.find _ _ _).mp h).1
  constructor
  · intro h'
    exact (mem_sdiff.mp ((mem_union.mp h').resolve_left hn)).2 hx
  · rw [graph,he,insert_union,graph]

theorem graph_fixed {i : Fin d} {j : ℕ} (h : p.read i j = none) : p.graph i j = p.graph i (j+1) := by
  rw [graph,p.unchanged h,graph]

omit [DecidableEq E] in
theorem graph_ends {i : Fin d} {j : ℕ} {e : E} (h : p.read i j = some e) :
    Ends (edge e) v (other v (edge e)) :=
  ends_other (mem_filter.mp ((p.find _ _ _).mp h).1).2

theorem graph_next (hf : Feasible A edge d) {i : Fin d} {j : ℕ} {e : E}
    (h : p.read i j = some e) : degree (p.graph i (j+1)) edge (other v (edge e)) ≤ d := by
  have hb := (hf.mono (p.graph_subset i j)).bound (other v (edge e))
  obtain ⟨hn,he⟩ := p.graph_removed h
  rw [he,degree_insert_ends hn (p.graph_ends h).symm] at hb
  omega

end Order
end CriticalCounting.Threshold.Spin
