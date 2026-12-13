import CriticalCounting.Fourier.SelectorCNFCore

namespace CriticalCounting.Fourier.SelectorCNF

universe u v
variable {n : Nat} {Ω : Fin n → Type u} {I : Sort v}

/-- Coordinates on which each conjunct is supported, repetitions allowed.
The index sort need not be finite. -/
structure Support (P : I → (∀ i, Ω i) → Prop) where
  left : I → Fin n
  right : I → Fin n
  local_iff : ∀ a x y, x (left a) = y (left a) → x (right a) = y (right a) →
    (P a x ↔ P a y)

variable {P : I → (∀ i, Ω i) → Prop}

def Support.tests (s : Support P) : List (Test Ω) :=
  (List.finRange n).flatMap fun i => (List.finRange n).map fun j =>
    ⟨i, j, fun a b => ∀ k, s.left k = i → s.right k = j →
      ∀ w : ∀ r, Ω r, w i = a → w j = b → P k w⟩

theorem Support.holds (s : Support P) (x : ∀ i, Ω i) :
    Holds s.tests x ↔ ∀ k, P k x := by
  constructor
  · intro h k
    exact h _ (List.mem_flatMap.mpr ⟨s.left k, List.mem_finRange _,
      List.mem_map.mpr ⟨s.right k, List.mem_finRange _, rfl⟩⟩) k rfl rfl x rfl rfl
  · intro h t ht
    obtain ⟨i, _, hm⟩ := List.mem_flatMap.mp ht
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hm
    intro k hi hj w hwi hwj
    subst i
    subst j
    exact (s.local_iff k w x hwi hwj).mpr (h k)

theorem Support.size (s : Support P) (x y : ∀ i, Ω i) :
    (compile s.tests x y).length ≤ 4 * (n * n) := by
  apply Nat.le_trans (length_le s.tests x y)
  simp only [Support.tests, List.length_flatMap, List.length_map, List.length_finRange]
  change 4 * ((List.finRange n).map (Function.const _ n)).sum ≤ _
  rw [List.map_const, List.length_finRange, List.sum_replicate_nat]
  exact Nat.le_refl _

theorem Support.correct (s : Support P) (x y : ∀ i, Ω i) (z : Fin n → Bool) :
    ((compile s.tests x y).all (fun c => c.any fun l => z l.1 == l.2) = true) ↔
      ∀ k, P k (fun i => if z i then y i else x i) :=
  (compile_iff s.tests x y z).trans (s.holds _)

end CriticalCounting.Fourier.SelectorCNF
