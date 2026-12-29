import DegreeFree.Ising.Compress
import DegreeFree.Ising.Mixture

/-! A batch of nonnegative weights may have total mass zero. Otherwise
normalize before greedy selection and restore the total weight afterwards.
An internal node receives only the two compressed outputs of its children. -/
namespace CriticalCounting.Threshold.Spin.Fast
open Finset CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists
open Mixture
variable {D : Type} {G : Gram D} {M : ℕ} {m : Mix D}

def Positive (m : Mix D) := ∀ p ∈ m, 0 ≤ p.1

theorem Positive.mass_nonneg (hm : Positive m) : 0 ≤ mass m :=
  List.sum_nonneg fun _ hw => by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw
    exact hm _ hp

theorem Positive.append {l r : Mix D} (hl : Positive l) (hr : Positive r) :
    Positive (l ++ r) := by
  intro p hp
  rcases List.mem_append.mp hp with h|h
  · exact hl p h
  · exact hr p h

theorem Positive.take (hm : Positive m) (i : ℕ) : Positive (m.take i) :=
  fun _ h => hm _ (List.mem_of_mem_take h)
theorem Positive.drop (hm : Positive m) (i : ℕ) : Positive (m.drop i) :=
  fun _ h => hm _ (List.mem_of_mem_drop h)

def normalize (m : Mix D) := times (mass m)⁻¹ m
def reduce (G : Gram D) (M : ℕ) (m : Mix D) : Mix D :=
  if mass m = 0 then [] else times (mass m) (shrink G M (normalize m))

def batch (G : Gram D) (M : ℕ) : ℕ → Mix D → Mix D
  | 0, m => reduce G M m
  | h+1, m =>
    let k := m.length / 2
    reduce G M (batch G M h (m.take k) ++ batch G M h (m.drop k))

theorem normalized_prob (hm : Positive m) (hz : mass m ≠ 0) : IsProb (normalize m) := by
  classical
  constructor
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact mul_nonneg (inv_nonneg.mpr hm.mass_nonneg) (hm _ hq)
  · rw [normalize,times,mass_smul,inv_mul_cancel₀ hz]

theorem reduce_size (G : Gram D) (M : ℕ) (m : Mix D) : (reduce G M m).length ≤ M := by
  rw [reduce]
  split
  · exact Nat.zero_le _
  · rw [times,List.length_map]
    exact shrink_size _ _ _

theorem batch_size (G : Gram D) (M h : ℕ) (m : Mix D) : (batch G M h m).length ≤ M := by
  cases h <;> rw [batch] <;> exact reduce_size _ _ _

variable [Fintype D] [DecidableEq D]

theorem reduced (G : Gram D) (hM : 1 ≤ M) (hm : Positive m) :
    Positive (reduce G M m) ∧ mass (reduce G M m) = mass m := by
  rw [reduce]
  split
  next hz => exact ⟨by simp [Positive],hz.symm⟩
  next hz =>
    have h := shrink_prob G hM (normalized_prob hm hz)
    exact ⟨times_nonneg hm.mass_nonneg h,by rw [times,mass_smul,h.2,mul_one]⟩

theorem batched (G : Gram D) (hM : 1 ≤ M) (hm : Positive m) (h : ℕ) :
    Positive (batch G M h m) ∧ mass (batch G M h m) = mass m := by
  induction h generalizing m with
  | zero => exact reduced G hM hm
  | succ h ih =>
    obtain ⟨hl,hml⟩ := ih (hm.take (m.length/2))
    obtain ⟨hr,hmr⟩ := ih (hm.drop (m.length/2))
    obtain ⟨ha,hb⟩ := reduced G hM (hl.append hr)
    rw [mass_append,hml,hmr,← mass_append,List.take_append_drop] at hb
    exact ⟨ha,hb⟩

theorem batch_prob (G : Gram D) (hM : 1 ≤ M) (hm : IsProb m) (h : ℕ) :
    IsProb (batch G M h m) := by
  obtain ⟨ha,hb⟩ := batched G hM hm.1 h
  exact ⟨ha,hb.trans hm.2⟩

#print axioms batch_prob
end CriticalCounting.Threshold.Spin.Fast
