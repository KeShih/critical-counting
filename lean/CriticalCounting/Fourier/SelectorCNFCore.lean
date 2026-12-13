namespace CriticalCounting.Fourier.SelectorCNF

universe u

/-- A unary test is a binary test that ignores the second coordinate. -/
structure Test {n : Nat} (Ω : Fin n → Type u) where
  i : Fin n
  j : Fin n
  accepts : Ω i → Ω j → Prop

variable {n : Nat} {Ω : Fin n → Type u}

def unary (i : Fin n) (p : Ω i → Prop) : Test Ω := ⟨i,i,fun a _ => p a⟩

def Holds (tests : List (Test Ω)) (w : ∀ i, Ω i) : Prop :=
  ∀ t ∈ tests, t.accepts (w t.i) (w t.j)

private def rows : List (Bool × Bool) :=
  [(false,false), (false,true), (true,false), (true,true)]

private theorem mem_rows (a b : Bool) : (a,b) ∈ rows := by
  cases a <;> cases b <;> decide

private def pick (x y : ∀ i, Ω i) (i : Fin n) (b : Bool) : Ω i :=
  if b then y i else x i

private noncomputable def gate (x y : ∀ i, Ω i) (t : Test Ω) :
    List (List (Fin n × Bool)) := by
  classical
  exact (rows.filter fun ab =>
    decide (¬ t.accepts (pick x y t.i ab.1) (pick x y t.j ab.2))).map
    fun ab => [(t.i, !ab.1), (t.j, !ab.2)]

/-- Every forbidden Boolean row contributes one clause. If i = j, off-diagonal
rows give tautologies, while diagonal rows give a repeated literal. -/
noncomputable def compile (tests : List (Test Ω)) (x y : ∀ i, Ω i) :
    List (List (Fin n × Bool)) :=
  tests.flatMap (gate x y)

theorem width (tests : List (Test Ω)) (x y : ∀ i, Ω i) :
    ∀ c ∈ compile tests x y, c.length ≤ 2 := by
  intro c hc
  obtain ⟨t, _, hm⟩ := List.mem_flatMap.mp hc
  obtain ⟨ab, _, rfl⟩ := List.mem_map.mp hm
  exact Nat.le_refl 2

theorem length_le (tests : List (Test Ω)) (x y : ∀ i, Ω i) :
    (compile tests x y).length ≤ 4 * tests.length := by
  unfold compile
  induction tests with
  | nil => simp
  | cons t ts ih =>
    have h : (gate x y t).length ≤ 4 := by
      unfold gate
      rw [List.length_map]
      exact List.length_filter_le _ rows
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ,
      Nat.add_comm (4 * ts.length)]
    exact Nat.add_le_add h ih

private theorem agrees (a b : Bool) : (a == !b) = true ↔ a ≠ b := by
  cases a <;> cases b <;> decide

private theorem gate_iff (x y : ∀ i, Ω i) (t : Test Ω) (z : Fin n → Bool) :
    ((gate x y t).all (fun c => c.any fun l => z l.1 == l.2) = true) ↔
      t.accepts (pick x y t.i (z t.i)) (pick x y t.j (z t.j)) := by
  classical
  rw [List.all_eq_true]
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    have hm := h _ (List.mem_map.mpr ⟨(z t.i, z t.j),
      List.mem_filter.mpr ⟨mem_rows _ _, decide_eq_true hn⟩, rfl⟩)
    simp only [List.any_cons, List.any_nil, Bool.or_eq_true, agrees,
      Bool.false_eq_true, or_false, ne_self_iff_false] at hm
  · intro h c hc
    obtain ⟨⟨a,b⟩, hab, rfl⟩ := List.mem_map.mp hc
    have hn := of_decide_eq_true (List.mem_filter.mp hab).2
    simp only [List.any_cons, List.any_nil, Bool.or_eq_true, agrees,
      Bool.false_eq_true, or_false]
    by_cases ha : z t.i = a
    · right
      intro hb
      apply hn
      simpa only [ha, hb] using h
    · exact Or.inl ha

theorem compile_iff (tests : List (Test Ω)) (x y : ∀ i, Ω i) (z : Fin n → Bool) :
    ((compile tests x y).all (fun c => c.any fun l => z l.1 == l.2) = true) ↔
      Holds tests (fun i => if z i then y i else x i) := by
  rw [List.all_eq_true]
  constructor
  · intro h t ht
    apply (gate_iff x y t z).mp
    rw [List.all_eq_true]
    exact fun c hc => h c (List.mem_flatMap.mpr ⟨t, ht, hc⟩)
  · intro h c hc
    obtain ⟨t, ht, hm⟩ := List.mem_flatMap.mp hc
    exact List.all_eq_true.mp ((gate_iff x y t z).mpr (h t ht)) c hm

universe v

noncomputable def truth {R : Type v} (yes no : R)
    (tests : List (Test Ω)) (w : ∀ i, Ω i) : R := by
  classical
  exact if Holds tests w then yes else no

theorem truth_pullback {R : Type v} (yes no : R)
    (tests : List (Test Ω)) (x y : ∀ i, Ω i) :
    (fun z : Fin n → Bool => truth yes no tests (fun i => if z i then y i else x i)) =
    (fun z : Fin n → Bool =>
      if (compile tests x y).all (fun c => c.any fun l => z l.1 == l.2)
      then yes else no) := by
  classical
  funext z
  simp only [truth, compile_iff]

end CriticalCounting.Fourier.SelectorCNF
