import CritFPTAS.AlgBridge

/-! For an increasing list, the remaining set depends only on the current entry
and the original list. This makes both ordered products independent maps. -/

open CritFPTAS
namespace FPTASBoth.Ordered

variable {V : Type} [LinearOrder V]

def remaining (s : Finset V) (l : List V) (v : V) : Finset V :=
  s.filter fun w => v ≤ w ∨ w ∉ l

theorem remaining_first (s : Finset V) (v : V) (l : List V) (h : ∀ w ∈ l, v < w) :
    remaining s (v::l) v = s := by
  ext w
  rw [remaining, Finset.mem_filter]
  refine ⟨And.left,fun hw => ⟨hw,?_⟩⟩
  by_cases ha : w ∈ v::l
  · rcases List.mem_cons.mp ha with rfl | ha
    · exact Or.inl le_rfl
    · exact Or.inl (h w ha).le
  · exact Or.inr ha

theorem remaining_cons (s : Finset V) (v : V) (l : List V) {u : V} (hu : v < u) :
    remaining s (v::l) u = remaining (s.erase v) l u := by
  ext w
  simp only [remaining, Finset.mem_filter, List.mem_cons, Finset.mem_erase]
  by_cases hw : w = v
  · subst w; simp [not_le_of_gt hu]
  · simp [hw]

def terms (k : Finset V → V → ℚ) (s : Finset V) (l : List V) :=
  l.map fun u => k (remaining s l u) u

theorem terms_cons (k : Finset V → V → ℚ) (s : Finset V) (v : V)
    (l : List V) (h : ∀ w ∈ l, v < w) :
    terms k s (v::l) = k s v :: terms k (s.erase v) l := by
  rw [terms,List.map_cons,remaining_first s v l h,terms]
  exact congrArg (List.cons _) (List.map_congr_left fun u hu => by rw [remaining_cons s v l (h u hu)])

variable (z : Finset V → V → ℚ)

def col (t : Finset V) (u : V) : ℚ := if u ∈ t then clip01Q (z t u) else 1

theorem seq_eq (s : Finset V) (l : List V) (h : l.Pairwise (· < ·)) :
    seqEstQ z s l = (terms (col z) s l).prod := by
  induction l generalizing s with
  | nil => simp [seqEstQ,terms]
  | cons v l ih =>
    obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp h
    rw [seqEstQ, terms_cons _ s v l h₁, List.prod_cons, ih _ h₂]
    rfl

variable (lam : ℚ) (nbl : V → List V)

def factor (s : Finset V) (v : V) : ℚ :=
  if v ∈ s then 1 + lam * seqEstQ z (s.erase v) (nbl v) else 1

theorem z_eq (s : Finset V) (l : List V) (h : l.Pairwise (· < ·)) :
    zEstQ lam nbl z s l = (terms (factor z lam nbl) s l).prod := by
  induction l generalizing s with
  | nil => simp [zEstQ,terms]
  | cons v l ih =>
    obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp h
    rw [zEstQ,terms_cons _ s v l h₁,List.prod_cons,ih _ h₂]
    rfl

end FPTASBoth.Ordered

