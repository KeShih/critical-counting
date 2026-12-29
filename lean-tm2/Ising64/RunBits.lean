import Ising64.Tape
import Ising64.Theorem

/-! The complete evaluator, from a binary input to a reduced rational.
The sequential scan exposes no long integer to the array computations. -/
namespace FPTASBoth.Ising.Explicit
open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Final

def readAndRun (l : List Bool) : TimeM ℚ := do
  let u ← parseM l
  addressed (scale u.1 u.2.1) (finishM u.1 u.2.1 u.2.2)

@[simp] theorem readAndRun_val (n : ℕ) (rows : List Row) (ε : ℚ) :
    (readAndRun (tape n rows ε)).val = (charged n rows ε).val := by
  simp only [readAndRun,val_bind,parseM_val,charged,scanM_val]

theorem readAndRun_time (n : ℕ) (rows : List Row) (ε : ℚ) :
    (readAndRun (tape n rows ε)).time ≤ (charged n rows ε).time + 10*inputBits n rows ε := by
  simp only [readAndRun,time_bind,parseM_val,charged,scanM_val]
  rw [add_right_comm (scanM n rows ε).time]
  exact Nat.add_le_add_right (parseM_time n rows ε) _

theorem bit_length (n : ℕ) (rows : List Row) (ε : ℚ) :
    inputBits n rows ε ≤ 2*(tape n rows ε).length := by
  have h := (input_length n rows ε).1
  have h' : 3 ≤ (tape n rows ε).length := by
    simp only [tape,List.length_append,field_length,value_length]
    omega
  omega

/-- The input length below is the length of the actual binary list.
One constant works for every graph, tolerance and maximum degree. -/
theorem binary_bit_operations :
    ∃ C : ℝ, 0 < C ∧ ∀ {n Δ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (β : Sym2 (Fin n) → ℚ) (ε : ℚ), 1 ≤ n → 3 ≤ Δ → G.maxDegree ≤ Δ →
      (∀ e ∈ G.edgeSet, ((Δ:ℚ)-2) / Δ ≤ β e ∧ β e ≤ (Δ:ℚ) / (Δ-2)) →
      0 < ε → ε ≤ 1 →
      let l := tape n ((simpleEdges G).map (row β)) ε
      let z := readAndRun l
      0 < Paper.partition G β ∧
      |(z.val:ℝ) / Paper.partition G β - 1| ≤ (ε:ℝ) ∧
      (z.time:ℝ) ≤ 36*(l.length:ℝ) + C*((n:ℝ)/ε)^64 := by
  obtain ⟨C,hC,h⟩ := bit_operations
  refine ⟨C,hC,?_⟩
  intro n Δ G _ β ε hn hΔ hd hb hp he
  dsimp only
  obtain ⟨hz,ha,ht⟩ := h G β ε hn hΔ hd hb hp he
  refine ⟨hz,by rw [readAndRun_val]; exact ha,?_⟩
  let rows := (simpleEdges G).map (row β)
  have hu := Nat.cast_le (α := ℝ) |>.mpr (readAndRun_time n rows ε)
  have hl := Nat.cast_le (α := ℝ) |>.mpr (bit_length n rows ε)
  push_cast at hu hl
  dsimp only [rows] at hu hl
  linarith only [hu,hl,ht]

#print axioms readAndRun_val
#print axioms binary_bit_operations
end FPTASBoth.Ising.Explicit
