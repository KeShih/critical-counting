import CritFPTAS.MSARunDefs
import CritFPTAS.MSAN_coreM_time
import CritFPTAS.KLAPrimTime

namespace CritFPTAS.MSARun

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost (allL_time_le countL_time_le countL_val filterL_time_le)
open CriticalCounting.Walks.Solve (readV readV_val tabM_time_le)
open MSA.FPTASInputQ MSA.N

variable {d : ℕ}

/-- Polynomial cost of the charged root test (MSARunNodes.lean:249). -/
theorem nbOKM_time_proof : ∃ C : ℕ, ∀ (x : FPTASInput) (Tl : List (Fin x.n)) (u : Fin x.n), Tl.Nodup →
    (nbOKM d x (MSA.graphSpec x) Tl u).time + (rootSlotsM x (MSA.graphSpec x) Tl).time ≤
      ((inputEnc x).length + 2) ^ C := by
  refine ⟨(d + 1) * 22, fun x Tl u hTl => ?_⟩
  let R := (inputEnc x).length + 2
  let B := R ^ (d + 1)
  have hR : 2 ≤ R := Nat.le_add_left _ _
  have hRB : R ≤ B := cmt_pow_self hR (Nat.succ_pos d)
  have hB := hR.trans hRB
  have hd : d ≤ B := Nat.lt_two_pow_self.le.trans
    ((Nat.pow_le_pow_left hR d).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ d)))
  have hL : (inputEnc x).length ≤ B := (Nat.le_add_right _ 2).trans hRB
  have hn := (cmt_input_parts x).1.trans hL
  have hE := (cmt_input_parts x).2.2.trans hL
  have hT : Tl.length ≤ B := (show Tl.length ≤ x.n by simpa using hTl.length_le_card).trans hn
  have hnb := cmt_nblOf_length hn
  have hvs : (List.finRange x.n).length ≤ B ^ 1 := by simpa using hn
  have hread (v : Fin x.n) : (readV (nblOf x) v).time ≤ B ^ 10 := by
    rw [KLA.readV_time]
    exact (Nat.succ_le_of_lt v.isLt).trans (hn.trans (cmt_pow_self hB (by decide)))
  have hcmp {a b : ℕ} (ha : a ≤ B) (hb : b ≤ B) : sizeN a + sizeN b + 1 ≤ B ^ 3 := by
    have hs {z : ℕ} (hz : z ≤ B) : sizeN z ≤ B ^ 1 := by
      rw [pow_one]
      exact (size_le_self z).trans hz
    exact cmt_pow_add hB (cmt_pow_add hB (hs ha) (hs hb)) (cmt_pow_one hB _)
  rw [pow_mul]
  simp only [nbOKM, graphSpec_nb, time_bind, time_pure, Nat.add_zero, readV_val]
  refine cmt_pow_add hB (i := 21) ?_ ?_
  · simp only [← Nat.add_assoc]
    refine cmt_pow_sum7 hB (i := 18) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · unfold nodupLM
      refine cmt_pow_mono hB (i := 10) ?_ (by decide)
      have hv : Tl.length ≤ B ^ 1 := by simpa using hT
      refine (allL_time_le _ (c := B ^ 7) (fun y => ?_) _).trans
        (cmt_pow_list hB hv (le_refl (B ^ 7)))
      simp only [time_bind, eqN_time, countL_val]
      refine cmt_pow_add hB (i := 6) ?_ ?_
      · refine (countL_time_le _ (c := B ^ 3) (fun z => ?_) _).trans ?_
        · rw [eqN_time]
          exact hcmp (z.isLt.le.trans hn) (y.isLt.le.trans hn)
        · have htwo : 2 ≤ B ^ 3 := hB.trans (cmt_pow_self hB (by decide))
          exact cmt_pow_add hB (cmt_pow_mul hv (cmt_pow_add hB (le_refl _) htwo))
            (cmt_pow_mono hB htwo (by decide))
      · exact cmt_pow_mono hB (hcmp ((List.length_filter_le _ _).trans hT) (by omega))
          (by decide)
    · exact cmt_pow_mono hB (cmt_degOKM_time hB hn hd _ hnb) (by decide)
    · exact cmt_pow_mono hB (cmt_memLM_time hB hn u Tl hT) (by decide)
    · exact cmt_pow_mono hB (hread u) (by decide)
    · refine (filterL_time_le _ (fun y => cmt_memLM_time hB hn y Tl hT) _).trans ?_
      exact cmt_pow_mono hB (cmt_pow_list hB (i := 1) (by simpa using hnb u)
        (le_refl (B ^ 5))) (by decide)
    · simp only [lengthL, time_charge, filterL_val]
      exact cmt_pow_add hB (i := 17)
        (((List.length_filter_le _ _).trans (hnb u)).trans (cmt_pow_self hB (by decide)))
        (cmt_pow_one hB _)
    · simp only [leN_time, lengthL, val_charge, filterL_val]
      exact cmt_pow_mono hB (hcmp ((List.length_filter_le _ _).trans (hnb u)) hd) (by decide)

  · simp only [rootSlotsM, graphSpec_nb]
    refine (tabM_time_le _ _ _ (B ^ 11) (fun v => ?_)).trans ?_
    · simp only [time_bind, readV_val]
      refine cmt_pow_add hB (hread v) ?_
      refine (filterL_time_le _ (fun y => cmt_memLM_time hB hn y Tl hT) _).trans ?_
      exact cmt_pow_mono hB (cmt_pow_list hB (i := 1) (by simpa using hnb v)
        (le_refl (B ^ 5))) (by decide)
    · refine cmt_pow_mono hB (i := 14) ?_ (by decide)
      simpa only [Nat.mul_add, Nat.mul_one] using
        cmt_pow_list hB (i := 1) (by simpa using hn) (le_refl (B ^ 11))

end CritFPTAS.MSARun
