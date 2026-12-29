import DegreeFree.Machine.Scan
import CriticalCounting.Ising.Cost.TimeM

/-! The same address list is used for integer counts and mixtures.
A row count at time i has at most d + i d² + 1 binary digits. -/
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CriticalCounting.Threshold.Spin CriticalCounting.Ising.Cost

namespace FPTASBoth.Ising.Uniform

def addrSize (x : Input) := 4 * x.2.1.length + 3 * block x + 6
def tabSize (x : Input) (b : ℕ) :=
  (keys x).length * (2 * (2 * addrSize x + 1 + b) + 1)
def wordSize (x : Input) (h : ℕ) := block x + (h * (block x)^2 + 1)

theorem addr_length (x : Input) (k : Cell x) : (encAddr (addr k)).length ≤ addrSize x := by
  have h1 : k.1.1.val < x.2.1.length := k.1.1.isLt
  have hi := k.2.1.isLt
  have hj := k.2.2.isLt
  simp only [encAddr,encPort,length_encProd,addr,port,encUnary_apply,List.length_replicate,
    encBool_apply,List.length_cons,List.length_nil,addrSize]
  omega

theorem dump_length {A : Type} (ea : A ↪ List Bool) (x : Input) (v : Cell x → A) {b : ℕ}
    (hb : ∀ k, (ea (v k)).length ≤ b) :
    (encTab ea (dump x v)).length ≤ tabSize x b := by
  refine (length_encList_le _ _ (b := 2 * addrSize x + 1 + b) ?_).trans ?_
  · intro p hp
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hp
    rw [length_encProd]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (addr_length x k)) _) (hb k)
  · simp only [tabSize,keys,dump,List.length_map,le_refl]

theorem count_length (x : Input) (b : Cell x) (H : Finset (Ix x)) {i h : ℕ} (hi : i ≤ h) :
    (encTab encNat (dump x ((layout x).count b H i))).length ≤ tabSize x (wordSize x h) := by
  apply dump_length
  intro k
  rw [encNat_apply,Nat.size_eq_bits_len]
  have hs : Nat.size (space k) ≤ block x :=
    (size_le_self _).trans (Nat.sub_le _ _)
  have hp : Nat.size (((block x)^2)^i) ≤ h * (block x)^2 + 1 :=
    (size_pow_le _ _).trans (Nat.add_le_add_right (Nat.mul_le_mul hi (size_le_self _)) _)
  exact (Nat.size_le_size ((layout x).count_le b H i k)).trans
    ((size_mul_le _ _).trans (Nat.add_le_add hs hp))

theorem addrSize_poly : ComputableInPolyTime addrSize encInput encUnary :=
  unary_add' (unary_add' (unary_mul' (const 4) (length_list' rows_poly))
    (unary_mul' (const 3) block_poly)) (const 6)

variable {A : Type} {e : A ↪ List Bool} {x : A → Input} {b : A → ℕ}

theorem tabSize_poly (hx : ComputableInPolyTime x e encInput)
    (hb : ComputableInPolyTime b e encUnary) :
    ComputableInPolyTime (fun p => tabSize (x p) (b p)) e encUnary :=
  unary_mul' (length_list' (keys_poly.comp hx))
    (unary_add' (unary_mul' (const 2)
      (unary_add' (unary_add' (unary_mul' (const 2) (addrSize_poly.comp hx)) (const 1)) hb))
      (const 1))

theorem wordSize_poly (hx : ComputableInPolyTime x e encInput)
    (hb : ComputableInPolyTime b e encUnary) :
    ComputableInPolyTime (fun p => wordSize (x p) (b p)) e encUnary :=
  unary_add' (block_poly.comp hx)
    (unary_add' (unary_mul' hb ((unary_pow 2).comp (block_poly.comp hx))) (const 1))

#print axioms count_length
end FPTASBoth.Ising.Uniform
