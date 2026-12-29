import Ising64.CandidateGrid

/-! Number of rows and number of signed slots per row. Only
uncut candidates can have more than one occurrence of a label. -/
namespace CriticalCounting.Threshold.Spin.Fast.Meter
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists
open CriticalCounting.Walks.Cost Finset Mixture

variable {A : Type} {n D M W d : ℕ}

structure Profile (n W D : ℕ) (m : Mix A) : Prop where
  den : 0 < D
  law : IsProb m
  grid : Grid D m
  width : m.length ≤ W
  short : Short n m

theorem Profile.slice {m : Mix A} (h : Profile n W D m) : Slice D m :=
  ⟨h.den,h.grid,h.law.1,h.law.2.le⟩

theorem blank_profile (n : ℕ) (hw : 1 ≤ W) (hd : 0 < D) :
    Profile n W D (blank (D := A)) :=
  ⟨hd,blank_prob,Grid.blank _,hw,Short.blank _⟩

theorem signed_rows (r : ℚ) (m : Mix A) : (mulR r m).length ≤ m.length+1 := by
  unfold mulR prune
  exact (List.length_filter_le _ _).trans_eq (by simp)

theorem signed_short (r : ℚ) {m : Mix A} (h : Short n m) : Short n (mulR r m) := by
  intro p hp
  rcases List.mem_cons.mp (List.mem_filter.mp hp).1 with rfl|hy
  · exact Nat.zero_le _
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hy
  simp only [signL]
  split
  · exact h q hq
  · simpa only [List.length_map] using h q hq

theorem Short.put {m : Mix A} (h : Short n m) (a : A) (b : Bool) :
    Short (n+1) (Mixture.put a b m) := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact Nat.add_le_add_right (h q hq) _

theorem Short.enlarge {m : Mix A} (h : Short n m) {N : ℕ} (hl : n ≤ N) : Short N m :=
  fun p hp => (h p hp).trans hl

theorem pool_rows (m : Fin d → Mix A) (h : ∀ i, (m i).length ≤ W) :
    (pool m).length ≤ d*W := by
  rw [pool,List.length_flatMap]
  refine (sum_map_le_mul _ _ W ?_).trans_eq (by rw [List.length_finRange])
  intro i _
  simpa only [times,List.length_map] using h i

theorem pool_short (m : Fin d → Mix A) (h : ∀ i, Short n (m i)) :
    Short n (pool m) := by
  intro p hp
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hp
  exact (h i).times _ p hi

variable [DecidableEq A] {x m : Mix A}

theorem single_rows (C : Finset A) (keep : Bool) (a : A) (r : ℚ) (m : Mix A) (l : SList A) :
    (cutOne C keep a r m l).length ≤ m.length+1 := by
  induction l with
  | nil => simp [cutOne,blank]
  | cons p l ih =>
    rcases p with ⟨b,σ⟩
    have ht : (retryMix a b σ r m).length ≤ m.length+1 := by
      rw [retryMix]
      split
      · exact signed_rows _ _
      · simp [blank]
    rw [cutOne]
    split
    · cases keep <;> simpa only [Bool.false_eq_true,ite_false,ite_true,put,List.length_map] using ht
    · simpa only [put,List.length_map] using ih

theorem single_short (C : Finset A) (keep : Bool) (a : A) (r : ℚ) (hm : Short n m)
    (l : SList A) : Short (n+l.length) (cutOne C keep a r m l) := by
  induction l with
  | nil => exact Short.blank _
  | cons p l ih =>
    rcases p with ⟨b,σ⟩
    have ht : Short n (retryMix a b σ r m) := by
      rw [retryMix]
      split
      · exact signed_short _ hm
      · exact Short.blank _
    rw [cutOne,List.length_cons]
    split
    · cases keep
      · exact ht.enlarge (by omega)
      · exact (ht.put _ _).enlarge (by omega)
    · exact (ih.put _ _).enlarge (by omega)

theorem cut_rows (C : Finset A) (keep : Bool) (a : A) (r : ℚ) (x m : Mix A) :
    (cut C keep a r x m).length ≤ x.length*(m.length+1) := by
  rw [cut,Mixture.bind,List.length_flatMap]
  apply sum_map_le_mul
  intro p _
  simp only [times,List.length_map]
  exact single_rows _ _ _ _ _ _

theorem cut_short (C : Finset A) (keep : Bool) (a : A) (r : ℚ) (hx : Short n x) (hm : Short n m) :
    Short (n+n) (cut C keep a r x m) := by
  intro p hp
  obtain ⟨q,hq,hy⟩ := List.mem_flatMap.mp hp
  exact ((single_short C keep a r hm q.2).enlarge (Nat.add_le_add_left (hx _ hq) _)).times _ p hy

theorem levels_upper (hd : 0 < d) (hm : 0 < M) :
    2 ^ levels d M ≤ 32*d*M := by
  rw [levels,pow_succ]
  exact (Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2
    (by positivity : 16*d*M ≠ 0))).trans_eq (by ring)

theorem levels_capacity (hd : 0 < d) (hm : 0 < M) :
    2*d*M*(M+1)+1 ≤ M*2^levels d M := by
  have hw : 16*d*M < 2^levels d M := Nat.lt_pow_succ_log_self (by norm_num) _
  have ht := Nat.mul_le_mul_left M hw.le
  have h1 : 1 ≤ d*M := Nat.mul_pos hd hm
  have h2 : d*M ≤ d*M*M := Nat.le_mul_of_pos_right _ hm
  linarith only [ht,h1,h2]

#print axioms single_short
#print axioms levels_capacity
end CriticalCounting.Threshold.Spin.Fast.Meter
