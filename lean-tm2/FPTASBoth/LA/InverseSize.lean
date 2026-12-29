import FPTASBoth.LA.InverseSteps
import FPTASBoth.LA.LDLSize
import CriticalCounting.Walks.Cost.HCLevelBase

/-! A size certificate for every intermediate stack in the two elimination
passes. Solving the augmented system uses one more row than the dimension.
The old Bareiss invariant controls both right-hand sides and solutions. -/

open Turing.MultiTapeTM
open CriticalCounting.Ising.Cost (sizeQ sizeQ_zero size_mul_le size_le_self)
open CriticalCounting.Walks.Cost (solSig aug_size_le)
open CriticalCounting.Walks.Solve (solve schur schurRhs ElimInv aug denProd
  denProd_pos scaled_denProd elimInv_size solveSize solveSize_le size_denProd_le)

namespace FPTASBoth.LA.Elim

open LDL (Stack Square encStack vCap mCap tCap)

abbrev Within (σ n : ℕ) :=
  ElimInv (fun q => sizeQ q ≤ σ) (fun q => sizeQ q ≤ σ) n

variable {n N σ s : ℕ}

/-- The internal bit bound used in solveM_time_input also holds as an
invariant, before summing the costs. -/
theorem within_input (A : Square n) (y : Fin n → ℚ)
    (ha : ∀ i j, sizeQ (A i j) ≤ s) (hy : ∀ i, sizeQ (y i) ≤ s) :
    Within (solSig n s) n A y := by
  have hs := aug_size_le ha hy
  let L := denProd (aug A y)
  have hL : 0 < L := denProd_pos _
  have hB : 1 ≤ 2 ^ s * L :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by positivity) hL.ne')
  have h := elimInv_size A y (scaled_denProd (aug A y) hs) hB hL
  have hSL : Nat.size L ≤ n * ((n + 1) * s + 1) + 1 := by
    simpa [L,Fintype.card_option,Fintype.card_fin] using size_denProd_le (aug A y) hs
  have hSB : Nat.size (2 ^ s * L) ≤ (n * ((n + 1) * s + 1) + 1) + s + 1 := by
    have hmul := size_mul_le (2 ^ s) L
    rw [Nat.size_pow] at hmul
    omega
  have he : solveSize n (2 ^ s * L) L ≤ solSig n s := by
    refine (solveSize_le n _ L).trans ?_
    unfold solSig
    have hm := Nat.mul_le_mul_left (6 * n) (Nat.add_le_add_left hSB (Nat.size n))
    omega
  exact h.mono (fun _ hx => hx.trans he) (fun _ hx => hx.trans he)

theorem within_step {A : Square (n+1)} {y : Fin (n+1) → ℚ}
    (h : Within σ (n+1) A y) : Within σ n (schur A) (schurRhs A y) := by
  by_cases hp : A 0 0 = 0
  · rw [schur_zero A hp,rhs_zero A y hp]
    exact h.2.2.2.1 hp
  · exact (h.2.2.2.2 hp).2

theorem within_level {A : Square n} {y : Fin n → ℚ} (h : Within σ n A y) :
    (∀ i j, sizeQ (A i j) ≤ σ) ∧ (∀ i, sizeQ (y i) ≤ σ) ∧
    (∀ i, sizeQ (solve n A y i) ≤ σ) := by
  cases n with
  | zero => exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n => exact ⟨h.1,h.2.1,h.2.2.1⟩

theorem frame_length {A : Square n} {y : Fin n → ℚ}
    (hn : n+1 ≤ N) (h : Within σ n A y) :
    (encMat (vec y :: mat A)).length ≤ mCap N σ := by
  obtain ⟨ha,hy,_⟩ := within_level h
  refine BitLength.framed encVec (l := vec y :: mat A) (n := N) (b := vCap N σ)
    (by simpa only [List.length_cons,length_mat] using hn) ?_
  intro u hu
  rcases List.mem_cons.mp hu with rfl|hu
  · exact LDL.length_vec_le (by omega) hy
  · unfold mat at hu
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
    exact LDL.length_vec_le (by omega) (ha i)

theorem result_length {A : Square n} {y : Fin n → ℚ}
    (hn : n+1 ≤ N) (h : Within σ n A y) :
    (encMat [vec (solve n A y)]).length ≤ mCap N σ := by
  refine BitLength.framed encVec (l := [vec (solve n A y)]) (n := N) (b := vCap N σ)
    (by rw [List.length_singleton]; omega) ?_
  intro u hu
  obtain rfl := List.mem_singleton.mp hu
  exact LDL.length_vec_le (by omega) (within_level h).2.2

theorem push_length {M : Mat} {t : Stack}
    (ht : t.length + 1 ≤ N) (hm : (encMat M).length ≤ mCap N σ)
    (hf : ∀ B ∈ t, (encMat B).length ≤ mCap N σ) :
    (encStack (M :: t)).length ≤ tCap N σ := by
  refine BitLength.framed encMat (l := M :: t) (n := N) (b := mCap N σ)
    (by simpa only [List.length_cons] using ht) ?_
  intro B hb
  rcases List.mem_cons.mp hb with rfl|hb
  · exact hm
  · exact hf _ hb

/-- The count includes the current augmented frame, even at dimension zero.
Every proper prefix of the return pass is a return prefix one level lower.
The full return is bounded using the exact value of sweep. -/
theorem trace_lengths (A : Square n) (y : Fin n → ℚ) (t : Stack)
    (ht : n + t.length + 1 ≤ N) (hf : ∀ B ∈ t, (encMat B).length ≤ mCap N σ)
    (h : Within σ n A y) :
    (∀ i ≤ n, (encStack (descend i (mat A) (vec y) t)).length ≤ tCap N σ) ∧
    (∀ i ≤ n, (encStack (up^[i] (descend n (mat A) (vec y) t))).length ≤ tCap N σ) := by
  induction n generalizing t with
  | zero =>
    have h0 := push_length (by omega) (frame_length (N := N) (by omega) h) hf
    constructor
    · intro i hi
      obtain rfl : i = 0 := by omega
      exact h0
    · intro i hi
      obtain rfl : i = 0 := by omega
      exact h0
  | succ n ih =>
    have hm := frame_length (N := N) (by omega) h
    have hf' : ∀ B ∈ (vec y :: mat A) :: t, (encMat B).length ≤ mCap N σ := by
      intro B hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact hm
      · exact hf B hb
    obtain ⟨hd,hu⟩ := ih (schur A) (schurRhs A y) ((vec y :: mat A) :: t)
      (by rw [List.length_cons]; omega) hf' (within_step h)
    constructor
    · intro i hi
      cases i with
      | zero => exact push_length (by omega) hm hf
      | succ i =>
        rw [descend_succ]
        exact hd i (by omega)
    · intro i hi
      by_cases hi' : i ≤ n
      · rw [descend_succ]
        exact hu i hi'
      · obtain rfl : i = n+1 := by omega
        change (encStack (sweep (n+1) (mat A) (vec y) t)).length ≤ _
        rw [sweep_eq]
        exact push_length (by omega) (result_length (by omega) h) hf

theorem readV_size (y : Vec) (j : ℕ) : sizeQ (readV y j) ≤ (encVec y).length + 1 := by
  by_cases h : j < y.length
  · rw [readV,List.getD_eq_getElem _ _ h]
    have hv := SizedListEncoding.length_elem_le (encA := encRat) (encL := encVec)
      y _ (List.getElem_mem h)
    have hq := (BitLength.bounds y[j]).1
    omega
  · rw [readV,List.getD_eq_default _ _ (not_lt.mp h),sizeQ_zero]
    omega

abbrev encInput := encProd encMat encVec
def inputSize (z : Mat × Vec) := (encInput z).length
def bound (z : Mat × Vec) :=
  tCap (z.1.length + 1) (solSig z.1.length (inputSize z + 1))

theorem uniform_bound (z : Mat × Vec) :
    (∀ i ≤ z.1.length, (encStack (descend i (LDL.square z.1) (pad z.1 z.2) [])).length ≤ bound z) ∧
    (∀ i ≤ z.1.length, (encStack (up^[i]
      (descend z.1.length (LDL.square z.1) (pad z.1 z.2) []))).length ≤ bound z) := by
  have ha : ∀ i j, sizeQ (LDL.unpack z.1 i j) ≤ inputSize z + 1 :=
    fun i j => (LDL.unpack_size z.1 i j).trans
      (Nat.add_le_add_right (length_le_encProd_left encMat encVec z) 1)
  have hy : ∀ i : Fin z.1.length, sizeQ (readV z.2 i.val) ≤ inputSize z + 1 :=
    fun i => (readV_size z.2 i.val).trans
      (Nat.add_le_add_right (length_le_encProd_right encMat encVec z) 1)
  rw [LDL.square_mat,pad,tab_eq]
  exact trace_lengths (N := z.1.length + 1) (LDL.unpack z.1)
    (fun i => readV z.2 i.val) [] (by simp) (by simp)
    (within_input _ _ ha hy)

theorem solSig_poly {X : Type} {L a b : X → ℕ}
    (ha : PolyBounded L a) (hb : PolyBounded L b) :
    PolyBounded L (fun x => solSig (a x) (b x)) := by
  have hs : PolyBounded L (fun x => Nat.size (a x)) := ha.mono (fun x => size_le_self _)
  have hd := (ha.mul (((ha.add (.const 1)).mul hb).add (.const 1))).add (.const 1)
  have hm := ((PolyBounded.const 6).mul ha).mul (hs.add ((hd.add hb).add (.const 1)))
  exact ((hm.add hs).add ((PolyBounded.const 2).mul hd)).add (.const 12)

theorem tCap_poly {X : Type} {L a b : X → ℕ}
    (ha : PolyBounded L a) (hb : PolyBounded L b) :
    PolyBounded L (fun x => tCap (a x) (b x)) := by
  have hv := ha.mul (((PolyBounded.const 4).mul hb).add (.const 5))
  have hm := ha.mul (((PolyBounded.const 2).mul hv).add (.const 1))
  exact ha.mul (((PolyBounded.const 2).mul hm).add (.const 1))

theorem bound_poly : PolyBounded inputSize bound := by
  have hn : PolyBounded inputSize (fun z => z.1.length) :=
    PolyBounded.self.mono fun z =>
      (SizedListEncoding.length_le (encA := encVec) (encL := encMat) z.1).trans
        (length_le_encProd_left encMat encVec z)
  exact tCap_poly (hn.add (.const 1)) (solSig_poly hn (PolyBounded.self.add (.const 1)))

#print axioms within_input
#print axioms trace_lengths
#print axioms uniform_bound
#print axioms bound_poly

end FPTASBoth.LA.Elim
