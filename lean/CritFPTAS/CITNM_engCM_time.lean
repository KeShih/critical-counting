import CritFPTAS.CITNM_cStepM_time

/-!
# CN-M2 helper: the time of Engine A on a counter instance (`engCM`) from the root `engAM_time_le`

`EngA.engAM_time_le` (`engaFinal.lean:267`) at the instance `cInst P cs K s fin` started at the
root record, with: validity and the erased-set bound `d + 1` as in the proof of `N.engA_err_c`
(`citnN_engA_err_c.lean:84`, reusing its lemmas `engA_err_c_wt01`, `engA_err_c_ers_le`), and the
polynomial honesty price `nL d + cStepB + cF` of `CS.cHonest_poly` (`CITNM_cStepM_time.lean`).
Searches: no `engCM_time`, `cInst_valid`, `cInst_ersLE` in `CritFPTAS`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.CITNM.CS

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM CriticalCounting.Walks.Cost
open CritFPTAS CritFPTAS.EngA CritFPTAS.KEnum CritFPTAS.CITN CritFPTAS.CITNM

/-- `0` and `1` lie on every grid with modulus `1`. -/
theorem grid01 (D : ℕ) (x : ℚ) (hx : x = 0 ∨ x = 1) : OnGrid D 1 x := by
  rcases hx with rfl | rfl
  · exact OnGrid.zero.mono zero_le_one
  · simpa using (OnGrid.natCast (D := D) (B := 1) (n := 1) le_rfl)

/-- The counter instance started at the root record is valid (`d ≥ 1`, final weight on `1/D`). -/
theorem cInst_valid {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 1 ≤ d)
    (P : DirectedProblem V d) (cs : CSpec V d) (K s : ℕ) (fin : CSt V cs.J K → ℚ) (D : ℕ)
    (hD : 0 < D) (hfin : ∀ u, OnGrid D 1 (fin u)) :
    (cInst P cs K s fin).Valid D [cStart P cs.J K] where
  L_pos := by
    show 0 < (lettersQ d).length
    rw [length_lettersQ]
    exact Nat.mul_pos (Nat.factorial_pos d) hd
  D_pos := hD
  wt_grid := fun _ u ℓ => grid01 D _ (N.engA_err_c_wt01 P cs K u (letQ ℓ))
  fin_grid := hfin
  start_w := by
    intro c hc
    rw [List.mem_singleton] at hc
    subst hc
    exact grid01 D _ (Or.inr rfl)
  start_m := by
    intro c hc
    rw [List.mem_singleton] at hc
    subst hc
    exact ⟨grid01 D _ (Or.inr rfl), zero_le_one⟩
  mass_le := by simp [cStart]

/-- Erased sets of the counter instance have length `≤ d + 1`. -/
theorem cInst_ersLE {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)
    (cs : CSpec V d) (K s : ℕ) (fin : CSt V cs.J K → ℚ) :
    ErsLE (cInst P cs K s fin) [cStart P cs.J K] (d + 1) := by
  refine ⟨fun u ℓ => N.engA_err_c_ers_le P cs K u (letQ ℓ), ?_⟩
  intro c hc
  rw [List.mem_singleton] at hc
  subst hc
  simp [cStart]

/-- **Time of `engCM` from the root record** (`d ≥ 1`; final weight on the grid `1/D`, its
mirror honest at price `cF`). -/
theorem engCM_time_le : ∃ C : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}, 1 ≤ d →
    ∀ (P : DirectedProblem V d) (cs : CSpec V d) (K s : ℕ) (fin : CSt V cs.J K → ℚ)
    (finM : CSt V cs.J K → TimeM ℚ) (cF D M : ℕ), 0 < D → (∀ u, OnGrid D 1 (fin u)) →
    (∀ u, (finM u).val = fin u ∧ (finM u).time ≤ cF) →
      (engCM P cs K s fin finM M [cStart P cs.J K]).time ≤
        (s + CITN.nL d + M + Fintype.card (CSt V cs.J K) + (d + 1) + 1 + Nat.size D +
          (CITN.nL d + cStepB V d cs K + cF) + ceS V d cs.J K + gT V d + 2) ^ C := by
  obtain ⟨C, hC⟩ := EngA.engAM_time_le
  refine ⟨C, ?_⟩
  intro V _ _ d hd P cs K s fin finM cF D M hD hfg hfin
  have h := hC (CSt V cs.J K) V (cInst P cs K s fin)
    ⟨cNextM P cs K, cArrM P cs K, cErsM P cs K, fun _ => cWtM P cs K, finM, ceS V d cs.J K,
      gT V d⟩ [cStart P cs.J K] M D (d + 1)
    (CITN.nL d + cStepB V d cs K + cF) (cInst_valid hd P cs K s fin D hD hfg)
    (cInst_ersLE P cs K s fin) (cHonest_poly P cs K s fin finM cF hfin)
  exact h

/-- **Size of `engCM`'s value from the root record** (`EngA.engA_spec`, size clause, with
`NV.engCM_val`). -/
theorem engCM_size_le : ∃ C : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}, 1 ≤ d →
    ∀ (P : DirectedProblem V d) (cs : CSpec V d) (K s : ℕ) (fin : CSt V cs.J K → ℚ)
    (finM : CSt V cs.J K → TimeM ℚ) (cF D M : ℕ), 0 < D → (∀ u, OnGrid D 1 (fin u)) →
    (∀ u, (finM u).val = fin u ∧ (finM u).time ≤ cF) → 1 ≤ M →
      sizeQ (engCM P cs K s fin finM M [cStart P cs.J K]).val ≤
        (s + CITN.nL d + M + Nat.size D + 2) ^ C := by
  obtain ⟨C, hC⟩ := EngA.engA_spec
  refine ⟨C, ?_⟩
  intro V _ _ d hd P cs K s fin finM cF D M hD hfg hfin hM
  rw [NV.engCM_val P cs K s fin finM (fun u => (hfin u).1)]
  exact (hC (CSt V cs.J K) V (cInst P cs K s fin)
    ⟨cNextM P cs K, cArrM P cs K, cErsM P cs K, fun _ => cWtM P cs K, finM, ceS V d cs.J K,
      gT V d⟩ [cStart P cs.J K] M D (d + 1)
    (CITN.nL d + cStepB V d cs K + cF) (cInst_valid hd P cs K s fin D hD hfg)
    (cInst_ersLE P cs K s fin) (cHonest_poly P cs K s fin finM cF hfin) hM).2.1

end CritFPTAS.CITNM.CS
