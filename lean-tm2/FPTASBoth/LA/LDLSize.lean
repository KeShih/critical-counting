import FPTASBoth.LA.LDL
import FPTASBoth.BitLength
import CritFPTAS.klakitN_ldlInv_bits
import CritFPTAS.klakitN_ldlInv_of_lev
import CritFPTAS.klakitN_ldlLev_bits
import CritFPTAS.klakitN_ldlFac_bits
import CritFPTAS.klakitN_ldlWit_grid

/-! The Bareiss level invariant bounds every matrix on the stack. On the
return pass the stored answer at each level is the exact KLA result, so the
same invariant bounds both outcomes, including every lifted negative vector.
The resulting bound applies to every prefix of both iterations. -/

open Turing.MultiTapeTM
open CriticalCounting.Ising.Cost (sizeQ sizeQ_zero)
open CritFPTAS.KLA (LDLRes LDLInv ldlQ ldlInv_allQ)

namespace FPTASBoth.LA.LDL

variable {n N σ : ℕ}

def vCap (N σ : ℕ) := N * (4 * σ + 5)
def mCap (N σ : ℕ) := N * (2 * vCap N σ + 1)
def tCap (N σ : ℕ) := N * (2 * mCap N σ + 1)
def oCap (N σ : ℕ) := 3 + (2 * mCap N σ + 1 + vCap N σ)
def cap (N σ : ℕ) := 2 * mCap N σ + 1 + (2 * tCap N σ + 1 + oCap N σ)

theorem length_vec_le {x : Fin n → ℚ} (hn : n ≤ N) (hx : ∀ i, sizeQ (x i) ≤ σ) :
    (encVec (vec x)).length ≤ vCap N σ := by
  refine BitLength.vector (l := vec x) (n := N) (b := σ) (by simpa using hn) ?_
  intro q hq
  unfold vec at hq
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
  exact hx i

theorem length_mat_le {S : Square n} (hn : n ≤ N) (hs : ∀ i j, sizeQ (S i j) ≤ σ) :
    (encMat (mat S)).length ≤ mCap N σ := by
  refine BitLength.framed encVec (l := mat S) (n := N) (b := vCap N σ)
    (by simpa using hn) ?_
  intro r hr
  unfold mat at hr
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
  exact length_vec_le hn (hs i)

theorem length_inv {S : Square n} (hn : n ≤ N) (hi : LDLInv σ n S) :
    (encMat (mat S)).length ≤ mCap N σ := by
  apply length_mat_le hn
  cases n with
  | zero => exact fun i => i.elim0
  | succ n => exact hi.1

theorem length_nil_mat : (encMat []).length ≤ mCap N σ := by simp [encMat]
theorem length_nil_vec : (encVec []).length ≤ vCap N σ := by simp [encVec]

theorem length_out {b : Bool} {M : Mat} {v : Vec}
    (hm : (encMat M).length ≤ mCap N σ) (hv : (encVec v).length ≤ vCap N σ) :
    (encOut (b,M,v)).length ≤ oCap N σ := by
  simp only [encOut,length_encProd,encBool_apply,List.length_singleton,oCap]
  omega

theorem length_pack {o : LDLRes n} (hn : n ≤ N) (ho : o.AllQ (fun q => sizeQ q ≤ σ)) :
    (encOut (pack o)).length ≤ oCap N σ := by
  cases o with
  | psd L D =>
    exact length_out (length_mat_le (S := L) hn ho.1) (length_vec_le (x := D) hn ho.2)
  | neg x => exact length_out length_nil_mat (length_vec_le (x := x) hn ho)

theorem length_state {M : Mat} {t : Stack} {o : Out}
    (hm : (encMat M).length ≤ mCap N σ)
    (ht : t.length ≤ N) (hf : ∀ A ∈ t, (encMat A).length ≤ mCap N σ)
    (ho : (encOut o).length ≤ oCap N σ) :
    (encState (M,t,o)).length ≤ cap N σ := by
  have hb : (encStack t).length ≤ tCap N σ := BitLength.framed encMat ht hf
  rw [encState,length_encProd,length_encProd,cap]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hm) 1)
    (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hb) 1) ho)

/-- A stack of caller frames is untouched after the two passes. It counts
toward the bound throughout the subcomputation. -/
theorem trace_lengths (k : ℕ) (S : Square n) (t : Stack)
    (hn : n ≤ k) (ht : k + t.length ≤ N)
    (hf : ∀ A ∈ t, (encMat A).length ≤ mCap N σ) (hi : LDLInv σ n S) :
    (∀ i ≤ k, (encState (descend i (mat S) t)).length ≤ cap N σ) ∧
    (∀ i ≤ k, (encState (up^[i] (descend k (mat S) t))).length ≤ cap N σ) := by
  induction k generalizing n t with
  | zero =>
    have hs : (encState (start (mat S) t)).length ≤ cap N σ :=
      length_state (length_inv (by omega) hi) (by omega) hf
        (length_out (b := true) length_nil_mat length_nil_vec)
    constructor
    · intro i hi'
      obtain rfl : i = 0 := by omega
      exact hs
    · intro i hi'
      obtain rfl : i = 0 := by omega
      exact hs
  | succ k ih =>
    obtain ⟨m,hm,B,hb,_,hBi⟩ := level S
    have hs := length_inv (N := N) (by omega) hi
    have hft : ∀ A ∈ mat S :: t, (encMat A).length ≤ mCap N σ := by
      intro A ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact hs
      · exact hf A ha
    obtain ⟨hd,hu⟩ := ih (n := m) B (mat S :: t) (by omega)
      (by rw [List.length_cons]; omega) hft (hBi σ hi)
    constructor
    · intro i hi'
      cases i with
      | zero =>
        exact length_state hs (by omega) hf
          (length_out (b := true) length_nil_mat length_nil_vec)
      | succ i =>
        rw [descend_succ,hb]
        exact hd i (by omega)
    · intro i hi'
      by_cases h : i ≤ k
      · rw [descend_succ,hb]
        exact hu i h
      · obtain rfl : i = k+1 := by omega
        change (encState (sweep (k+1) (mat S) t)).length ≤ cap N σ
        rw [sweep_eq _ _ _ hn]
        exact length_state length_nil_mat (by omega) hf
          (length_pack (by omega) (ldlInv_allQ hi))

def unpack (A : Mat) : Square A.length := fun i j => readM A i.val j.val

theorem square_mat (A : Mat) : square A = mat (unpack A) :=
  tabMat_eq A.length A.length (readM A)

theorem unpack_size (A : Mat) (i j : Fin A.length) :
    sizeQ (unpack A i j) ≤ (encMat A).length + 1 := by
  have hi : row A i.val ∈ A := by
    rw [row,List.getD_eq_getElem _ _ i.isLt]
    exact List.getElem_mem i.isLt
  change sizeQ ((row A i.val).getD j.val 0) ≤ _
  by_cases h : j.val < (row A i.val).length
  · rw [List.getD_eq_getElem _ _ h]
    have hr := SizedListEncoding.length_elem_le (encA := encVec) (encL := encMat)
      A _ hi
    have hc := SizedListEncoding.length_elem_le (encA := encRat) (encL := encVec)
      (row A i.val) _ (List.getElem_mem h)
    have hs := (BitLength.bounds ((row A i.val)[j.val])).1
    omega
  · rw [List.getD_eq_default _ _ (not_lt.mp h),sizeQ_zero]
    omega

theorem cap_poly {E : Type} {L a b : E → ℕ}
    (ha : PolyBounded L a) (hb : PolyBounded L b) :
    PolyBounded L (fun e => cap (a e) (b e)) := by
  have hv := ha.mul (((PolyBounded.const 4).mul hb).add (.const 5))
  have hm := ha.mul (((PolyBounded.const 2).mul hv).add (.const 1))
  have ht := ha.mul (((PolyBounded.const 2).mul hm).add (.const 1))
  have ho := (PolyBounded.const 3).add ((((PolyBounded.const 2).mul hm).add (.const 1)).add hv)
  exact (((PolyBounded.const 2).mul hm).add (.const 1)).add
    ((((PolyBounded.const 2).mul ht).add (.const 1)).add ho)

/-- The exponent comes from the same size lemmas assembled by klakitFinal.
It is fixed before a raw input is supplied. -/
theorem uniform_bound :
    ∃ b : Mat → ℕ, PolyBounded (fun A => (encMat A).length) b ∧
      ∀ A : Mat,
        (∀ i ≤ A.length, (encState (descend i (square A) [])).length ≤ b A) ∧
        (∀ i ≤ A.length, (encState (up^[i] (descend A.length (square A) []))).length ≤ b A) := by
  obtain ⟨C,hC⟩ := CritFPTAS.KLA.N.ldlInv_bits CritFPTAS.KLA.N.ldlLev_bits
    (CritFPTAS.KLA.N.ldlInv_of_lev CritFPTAS.KLA.N.ldlWit_grid CritFPTAS.KLA.N.ldlFac_bits)
  let L (A : Mat) := (encMat A).length
  have hn : PolyBounded L (fun A => A.length) :=
    PolyBounded.self.mono fun A =>
      SizedListEncoding.length_le (encA := encVec) (encL := encMat) A
  have hs : PolyBounded L (fun A => L A + 1) := PolyBounded.self.add (.const 1)
  refine ⟨_,cap_poly hn (((hn.add hs).add (.const 2)).pow C),?_⟩
  intro A
  rw [square_mat]
  exact trace_lengths A.length (unpack A) [] le_rfl (by simp)
    (by simp) (hC A.length (L A + 1) (unpack A) (unpack_size A))

#print axioms trace_lengths
#print axioms uniform_bound
end FPTASBoth.LA.LDL
