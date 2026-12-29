import Ising64.Degrees
import Ising64.Center

/-! Materialize the interaction array from the short edge records. -/
namespace FPTASBoth.Ising.Explicit
open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Threshold.Spin CriticalCounting.Threshold.Spin.Fast
open CriticalCounting.Threshold.Spin.Fast.Meter CriticalCounting.Walks.Cost
open CriticalCounting.Walks.Ising FPTASBoth.Ising.Uniform

def couplingM (x : ℚ) : TimeM ℚ := do
  let a ← subQ x 1
  let b ← addQ x 1
  divQ a b

@[simp] theorem couplingM_val (x : ℚ) : (couplingM x).val = Paper.coupling x := by
  simp only [couplingM,val_bind,subQ_val,addQ_val,divQ_val,Paper.coupling]

def couplingCost (s : ℕ) := scalar s + (scalar s + scalar s)

theorem coupling_bound {x : ℚ} {s : ℕ} (h : sizeQ x ≤ 4*s+24) :
    sizeQ (Paper.coupling x) ≤ rateBits s ∧ (couplingM x).time ≤ couplingCost s := by
  have ho := sizeQ_one
  have ha := sizeQ_sub_le x 1
  have hb := sizeQ_add_le x 1
  constructor
  · exact (sizeQ_div_le _ _).trans (by unfold rateBits; omega)
  · simp only [couplingM,time_bind,subQ_val,subQ_time,addQ_val,
      addQ_time,divQ_time,couplingCost]
    exact Nat.add_le_add (arithmetic (by omega) (by omega))
      (Nat.add_le_add (arithmetic (by omega) (by omega))
        (arithmetic (by omega) (by omega)))

def ratesM {m : ℕ} (a : Fin m → Row) : TimeM (Fin m → ℚ) :=
  tab fun i => do
    let w ← TimeM.charge (a i).2.2 2
    couplingM w

theorem ratesM_val (x : Input) : (ratesM (pack x.2.1).val).val = interaction x := by
  funext i
  simp only [ratesM,tab_val,val_bind,val_charge,couplingM_val,pack_val,interaction]

def ratesCost (s : ℕ) := tabCost (labels s) (2+couplingCost s)

theorem Dimensions.rates {x : Input} {s : ℕ} (h : Dimensions x s) :
    Rates (interaction x) s ∧ (ratesM (pack x.2.1).val).time ≤ ratesCost s := by
  have hc (i : Ix x) := coupling_bound (h.small _ (List.getElem_mem i.isLt))
  refine ⟨fun i => (hc i).1,?_⟩
  rw [pack_val,ratesM]
  exact tab_fin h.fit.edges (fun i => Nat.add_le_add le_rfl (hc i).2)

#print axioms ratesM_val
#print axioms Dimensions.rates
end FPTASBoth.Ising.Explicit
