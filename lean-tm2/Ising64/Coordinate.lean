import Ising64.Deck
import Ising64.Branch

/-! Extract one requested coordinate of the final answer. A signed
row contributes 0, 1 or -1. This gives a shared denominator under a
single scalar sum, including the restart averaging factor. -/
namespace CriticalCounting.Threshold.Spin.Fast.Meter
open Finset CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists Mixture
open CriticalCounting.Walks.Cost

variable {E : Type} [DecidableEq E] {d s : ℕ}

def readM (S : Finset E) (e : Slot E) : SList (Slot E) → TimeM ℚ
  | [] => TimeM.charge 0 1
  | (a,σ)::l => do
    let found ← TimeM.charge (decide (a.1 ∈ S)) (2*S.card+4)
    if found then TimeM.charge (if e = a then sgnK σ else 0) 4
    else readM S e l

@[simp] theorem readM_val (S : Finset E) (e : Slot E) (l : SList (Slot E)) :
    (readM S e l).val = Final.ansQ (network E) l S e := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨a,σ⟩
    by_cases h : a.1 ∈ S <;> simp [readM,h,Final.ansQ,network,ih]

theorem readM_wit (S : Finset E) (e : Slot E) (l : SList (Slot E)) :
    Wit (readM S e l).val 1 1 := by
  rw [readM_val]
  have hz : Wit 0 1 1 := (Wit.zero one_pos).mono (by decide)
  induction l with
  | nil => exact hz
  | cons p l ih =>
    rcases p with ⟨a,σ⟩
    rw [Final.ansQ]
    split
    · split
      · cases σ
        · exact Wit.one.neg
        · exact Wit.one
      · exact hz
    · exact ih

theorem readM_time (S : Finset E) (e : Slot E) (l : SList (Slot E)) :
    (readM S e l).time ≤ 1+l.length*(2*S.card+8) := by
  induction l with
  | nil => simp [readM]
  | cons p l ih =>
    rcases p with ⟨a,σ⟩
    rw [readM,time_bind,time_charge,List.length_cons,Nat.succ_mul l.length]
    split
    · rw [time_charge]; omega
    · omega

def projectM (S : Finset E) (e : Slot E) (p : ℚ × SList (Slot E)) : TimeM ℚ := do
  let y ← readM S e p.2
  mulQ p.1 y

def answerM (S : Finset E) (e : Slot E) (x : Mix (Slot E)) : TimeM ℚ :=
  sumL (projectM S e) x

@[simp] theorem answerM_val (S : Finset E) (e : Slot E) (x : Mix (Slot E)) :
    (answerM S e x).val = Final.mansQ (network E) x S e := by
  simp only [answerM,sumL_val,projectM,val_bind,mulQ_val,readM_val,Final.mansQ]

def projectCost (s : ℕ) := 1+labels s*(2*labels s+8) + scalar (grain s)
def answerCost (s : ℕ) :=
  sumCost (spanRows s) (projectCost s) (3*grain s) (3*grain s)
def answerBits (s : ℕ) := (spanRows s).size+3*grain s+3*grain s

variable [Fintype E] {x : Mix (Slot E)}

theorem answer_bound (S : Finset E) (e : Slot E)
    (f : Limits (Fintype.card E) d s) (hx : Stock s d x) :
    sizeQ (answerM S e x).val ≤ answerBits s ∧ (answerM S e x).time ≤ answerCost s := by
  obtain ⟨D,hD,h⟩ := hx
  have hw := (stock_bound h f).width
  have hc := (card_le_univ S).trans f.edges
  have hu (p) (hp : p ∈ x) : Wit (projectM S e p).val D D ∧
      (projectM S e p).time ≤ projectCost s := by
    have ha := readM_wit S e p.2
    have hb := h.slice.entry p hp
    constructor
    · have hg := hb.mul ha
      rw [mul_one] at hg
      exact hg
    · have hr := ha.sizeQ_le
      have hs := hb.sizeQ_le
      have ho := size_one
      have hl := (h.short p hp).trans f.edges
      rw [projectM,time_bind,mulQ_time,projectCost]
      exact Nat.add_le_add ((readM_time _ _ _).trans (by gcongr))
        (arithmetic (by omega) (by omega))
  obtain ⟨hg,ht⟩ := sum_bounds h.den hw hD hD hu
  exact ⟨hg.sizeQ_le.trans (Nat.add_le_add ((size_mul_le _ _).trans
    (Nat.add_le_add_left hD _)) hD),ht⟩

#print axioms answerM_val
#print axioms answer_bound
end CriticalCounting.Threshold.Spin.Fast.Meter
