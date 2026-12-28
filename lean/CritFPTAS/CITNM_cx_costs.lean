import CritFPTAS.CITNM_cx_params

/-! Sample and rounding parameters of coreM (CITNMDefs.lean:474–493).
The operation prices depend on the input sizes. The next stage uses the resulting natural values. -/

set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false

namespace CritFPTAS.CITNM.cx

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM CriticalCounting.Walks.Cost
open CriticalCounting.Walks.Solve (readM)
open CritFPTAS.EngA CritFPTAS.KLA CritFPTAS.KEnum CritFPTAS.CITN

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

structure NormBd (S : ℕ) (x : ℚ) (e : ℕ) : Prop where
  nonneg : 0 ≤ x
  bits : Bd S (sizeQ x) e
  value : Bd S ⌈x⌉₊ e

theorem sample_bound (a b c rE : ℕ) : ∃ e : ℕ, ∀ (p : Prec) (n h : ℕ) (η : ℚ)
    {S nK r : ℕ} {wa wb : ℚ},
    let q := mkPar p n h η
    ParBd S q a → Bd S (Xb n h η) 10 → Bd S h 1 → Bd S nK c → Bd S r rE →
    NormBd S wa b → NormBd S wb b →
    Bd S (MA3M q nK wa wb).time e ∧ Bd S (MA3M q nK wa wb).val e ∧
      Bd S (NrM q nK r).time e ∧ Bd S (NrM q nK r).val e := by
  apply Exists.intro
  intro p n h η S nK r wa wb q hq hx hh hk hr ha hb
  have hz := (((((hk.cast.add ha.bits).add hb.bits).add (hq.bs.times 2)).add hq.hh).add hq.z).plus 20
  have ht := ((((hz.times 2).plus 2).pow 2).times 10).sub (MA3M_time_le q nK wa wb)
  have hu := (((((hk.times 4).mul ha.value).mul hb.value).mul (hq.bv.pow 2)).mul (hh.plus 1)).mul hx
  have hv := ((hu.pow 2).plus 1).sub (ma3_value p n h η nK wa wb ha.nonneg hb.nonneg hq.bp)
  have hw := ((hk.cast.add ((hr.bits.plus 1).times 2)).add hq.z).plus 20
  have ht' := ((((hw.times 2).plus 2).pow 2).times 10).sub (NrM_time_le q nK r)
  have hv' := ((((hk.times 4).mul (hr.pow 2)).mul hx).plus 1).sub
    (CITN.N.citN_size_Nr_le p n h η nK r)
  rw [NV.MA3M_val, NV.NrM_val]
  have all := (ht.add hv).add (ht'.add hv')
  exact ⟨all.left.left, all.left.right, all.right.left, all.right.right⟩

end CritFPTAS.CITNM.cx
