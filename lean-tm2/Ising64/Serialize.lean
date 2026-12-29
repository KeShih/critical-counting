import Ising64.RunBits

/-! Binary output for the explicit exponent. The writer uses the emission
charge already present at the end of the arithmetic program. Its result
has a left inverse on the full rational type. -/
namespace FPTASBoth.Ising.Explicit
open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Final

def outputValue (l : List Bool) : ℚ :=
  let v := (valueM l).val
  let a : ℤ := number v.1
  mkRat (if l.headD false then -a else a) (number v.2.1)

@[simp] theorem outputValue_field (x : ℚ) : outputValue (valueField x) = x := by
  have h := valueM_val x []
  rw [List.append_nil] at h
  have hh : (valueField x).headD false = decide (x < 0) := rfl
  simp only [outputValue,h,hh,number_bits]
  have he : (if decide (x < 0) then -(x.num.natAbs:ℤ) else (x.num.natAbs:ℤ)) = x.num := by
    by_cases hx : x < 0
    · have hn : x.num < 0 := lt_of_not_ge (fun hz => hx.not_ge (Rat.num_nonneg.mp hz))
      rw [ite_eq_left (decide_eq_true hx)]
      omega
    · have hn := Rat.num_nonneg.mpr (le_of_not_gt hx)
      rw [ite_eq_right (fun h => hx (of_decide_eq_true h))]
      omega
  rw [he,Rat.mkRat_self]

def writeM (n q : ℕ) (u : List Frame) : TimeM (List Bool) := do
  let s ← scaleM n q
  let rows ← mapL decodeM u
  let y ← innerM (n,rows,q) s
  TimeM.charge (valueField y) (valueField y).length

theorem writeM_spec (n q : ℕ) (u : List Frame) :
    (writeM n q u).val = valueField (finishM n q u).val ∧
    (writeM n q u).time = (finishM n q u).time := by
  simp only [writeM,finishM,emitM,time_bind,val_bind,time_charge,val_charge,value_length,
    and_self]

def binaryEvaluator (l : List Bool) : TimeM (List Bool) := do
  let u ← parseM l
  addressed (scale u.1 u.2.1) (writeM u.1 u.2.1 u.2.2)

theorem binaryEvaluator_spec (l : List Bool) :
    (binaryEvaluator l).val = valueField (readAndRun l).val ∧
    (binaryEvaluator l).time = (readAndRun l).time := by
  let u := (parseM l).val
  have hw := writeM_spec u.1 u.2.1 u.2.2
  dsimp only [u] at hw
  simp only [binaryEvaluator,readAndRun,time_bind,val_bind,addressed,hw.1,hw.2,and_self]

/-- A fixed bit-string program. The coefficient is uniform even as the
degree grows. Both the read length and the output code are explicit. -/
theorem exponent_64 :
    ∃ C : ℝ, 0 < C ∧ ∀ {n Δ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (β : Sym2 (Fin n) → ℚ) (ε : ℚ), 1 ≤ n → 3 ≤ Δ → G.maxDegree ≤ Δ →
      (∀ e ∈ G.edgeSet, ((Δ:ℚ)-2) / Δ ≤ β e ∧ β e ≤ (Δ:ℚ) / (Δ-2)) →
      0 < ε → ε ≤ 1 →
      let l := tape n ((simpleEdges G).map (row β)) ε
      let z := binaryEvaluator l
      0 < Paper.partition G β ∧
      z.val = valueField (outputValue z.val) ∧
      |(outputValue z.val:ℝ) / Paper.partition G β - 1| ≤ (ε:ℝ) ∧
      (z.time:ℝ) ≤ 36*(l.length:ℝ) + C*((n:ℝ)/ε)^64 := by
  obtain ⟨C,hC,h⟩ := binary_bit_operations
  refine ⟨C,hC,?_⟩
  intro n Δ G _ β ε hn hΔ hd hb hp he
  dsimp only
  obtain ⟨hz,ha,ht⟩ := h G β ε hn hΔ hd hb hp he
  have hw := binaryEvaluator_spec (tape n ((simpleEdges G).map (row β)) ε)
  rw [hw.1,hw.2,outputValue_field]
  exact ⟨hz,rfl,ha,ht⟩

#print axioms outputValue_field
#print axioms exponent_64
end FPTASBoth.Ising.Explicit
