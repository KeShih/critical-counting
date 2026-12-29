import CritFPTAS.SCLevelsN1518Defs

/-!
# SC-LEVELS F3a/F3b quick node `n15_low_bridge` (`levels.md:233, 240`)

Proves `N15LowBridgeStmt d` verbatim as `CritFPTAS.SCLevelsN1518.N.n15_low_bridge_proof`.
Zero `sorry`, standard axioms only.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Real

namespace CritFPTAS.SCLevelsN1518.N

open CritFPTAS.SCLevelsN1518 CritFPTAS.ConcreteD CritFPTAS.SCLevels

/-- **Node 9 (`n15_low_bridge`) proved** (`levels.md:233, 240`): low levels `r < N₁` of
`PerLevelN15` from `LVN5Stmt d` and root `Probe3LEVELS.{n5_exp_of_poly, n15_low, low_level_const}`. -/
theorem n15_low_bridge_proof {d : ℕ} (hd : 2 ≤ d) : N15LowBridgeStmt d := by
  classical
  intro hN5 rc N1 κ hCm hCp hmult hκ
  obtain ⟨C5poly, hC5poly, hN5'⟩ := hN5
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hL : 0 < Real.log d := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
  set C5 : ℝ := C5poly * (d : ℝ) * ((Nat.factorial 6 : ℕ) : ℝ) * Real.exp (Real.log d) /
    (Real.log d) ^ 6 with hC5def
  have hC5 : 0 ≤ C5 := by positivity
  have hb5 : 0 ≤ b5N5 d := by unfold b5N5; positivity
  set Clow : ℝ := rc.mult * C5 *
    (9 * Real.exp ((b5N5 d / (rc.Cm : ℝ) + κ) * N1) +
      3 * Real.exp ((b5N5 d / (rc.Cp : ℝ) + κ) * N1)) with hClowdef
  refine ⟨Clow, by positivity, ?_⟩
  intro V _ _ G _ hdeg v t hbb rp hpos hmult_rp m₁ o₁ r hr hlow ν hν hν1 hac
  set J := winLongRows rp m₁ o₁ with hJdef
  set Zc := zN5 G d (bbList v t) with hZcdef
  have hZ1 : 1 ≤ Zc := zN5_ge_one G hd hdeg _
  have hZ0 : 0 ≤ Zc := by linarith
  have hK0 : 0 ≤ SCProb.kl ν (SCCutsPre.muC G d) :=
    SCProb.kl_nonneg_of_le ν _ hν (muC_nonneg G hd) hac (by rw [muC_sum G hd, hν1])
  -- Exponential `(N5)` pivot counts on `Fin (t + 1)`
  have hN5m_exp : ∀ h : ℕ,
      ∑ p : Fin (t + 1), Probe3LEVELS.ind (SC.Phi.Geo3.aMinus G v p.val ≤ (h : ℕ∞)) ≤
        C5 * Real.exp (b5N5 d * h) * Zc := by
    have hpoly : ∀ h : ℕ, ((capCntM G v t h : ℕ) : ℝ) ≤
        C5poly * (1 + (h : ℝ)) ^ 6 * (d : ℝ) ^ (2 * h + 1) * Zc := fun h =>
      (hN5' V G hdeg v t hbb h).1
    have hexp := Probe3LEVELS.n5_exp_of_poly hC5poly hd1 hZ0 hL hpoly
    intro h
    rw [sum_ind_fin t (fun i => SC.Phi.Geo3.aMinus G v i ≤ (h : ℕ∞))]
    have hrate : 2 * Real.log d + Real.log d = b5N5 d := by unfold b5N5; ring
    simpa [capCntM, hC5def, hrate] using hexp h
  have hN5p_exp : ∀ h : ℕ,
      ∑ p : Fin (t + 1), Probe3LEVELS.ind (SC.Phi.Geo3.aPlus G v t p.val ≤ (h : ℕ∞)) ≤
        C5 * Real.exp (b5N5 d * h) * Zc := by
    have hpoly : ∀ h : ℕ, ((capCntP G v t h : ℕ) : ℝ) ≤
        C5poly * (1 + (h : ℝ)) ^ 6 * (d : ℝ) ^ (2 * h + 1) * Zc := fun h =>
      (hN5' V G hdeg v t hbb h).2
    have hexp := Probe3LEVELS.n5_exp_of_poly hC5poly hd1 hZ0 hL hpoly
    intro h
    rw [sum_ind_fin t (fun i => SC.Phi.Geo3.aPlus G v t i ≤ (h : ℕ∞))]
    have hrate : 2 * Real.log d + Real.log d = b5N5 d := by unfold b5N5; ring
    simpa [capCntP, hC5def, hrate] using hexp h
  -- Restrict rows to `ι := {i // i ∈ J}` and apply `Probe3LEVELS.n15_low`
  let piv : {i // i ∈ J} → Fin (t + 1) := fun i =>
    ⟨rp.F.pos i.1, Nat.lt_succ_of_le (hpos i.1 (mem_filter.1 i.2).1)⟩
  have hmult_sub : ∀ p : Fin (t + 1), ∑ i : {i // i ∈ J}, Probe3LEVELS.ind (piv i = p) ≤ rc.mult := by
    intro p
    have heq : ∀ i : {i // i ∈ J}, Probe3LEVELS.ind (piv i = p) =
        Probe3LEVELS.ind (rp.F.pos i.1 = p.val) := fun i => by
      congr 1; exact propext Fin.ext_iff
    simp_rw [heq]
    rw [Finset.sum_coe_sort J (fun i => Probe3LEVELS.ind (rp.F.pos i = p.val))]
    have hsub : J ⊆ (rowsL rp).filter (fun i => i.len = m₁ ∧ i.off = o₁) := by
      intro i hi
      rw [hJdef, winLongRows, mem_filter] at hi
      rw [mem_filter]; exact ⟨hi.1, hi.2.1, hi.2.2.1⟩
    exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Probe3LEVELS.ind_nonneg _).trans
      (hmult_rp m₁ o₁ p.val)
  have hlow_res := Probe3LEVELS.n15_low (Z := V) (ι := {i // i ∈ J}) (P := Fin (t + 1))
    (by omega : 0 < rc.Cm) (by omega : 0 < rc.Cp) hC5 hb5 hmult hZ0 ν hν hν1 r piv
    (fun p => SC.Phi.Geo3.aMinus G v p.val) (fun p => SC.Phi.Geo3.aPlus G v t p.val)
    (fun i => rp.F.R i.1) (fun i σ => ellC rp i.1 σ)
    (fun x σ => rowS G v rp.F r (x.1.1, x.2) σ)
    hN5m_exp hN5p_exp hmult_sub
    (fun x σ => rowS_abs_le_one G hd v rp.F r (x.1.1, x.2) σ)
    (fun i σ hR => hlow i.1 i.2 σ hR)
  -- Convert subtype sum back to `∑ i ∈ J`
  have hlhs : ∑ σ, ν σ * ∑ i ∈ J,
        (rowA G v rc.Cm rp.F r (ellC rp) i σ ^ 2 + |rowE G v t rc.Cm rc.Cp rp.F r i σ|) =
      ∑ σ, ν σ * ∑ i : {i // i ∈ J},
        (Probe3LEVELS.Aval r (fun j => rp.F.R j.1)
            (fun j => Probe3LEVELS.capH rc.Cm (SC.Phi.Geo3.aMinus G v (piv j).val))
            (fun j σ => ellC rp j.1 σ) (fun x σ => rowS G v rp.F r (x.1.1, x.2) σ) i σ ^ 2 +
          |Probe3LEVELS.Eval r (fun j => rp.F.R j.1)
            (fun j => Probe3LEVELS.capH rc.Cm (SC.Phi.Geo3.aMinus G v (piv j).val))
            (fun j => Probe3LEVELS.capH rc.Cp (SC.Phi.Geo3.aPlus G v t (piv j).val))
            (fun x σ => rowS G v rp.F r (x.1.1, x.2) σ) i σ|) := by
    refine sum_congr rfl fun σ _ => congrArg (ν σ * ·) ?_
    rw [← Finset.sum_coe_sort J]
    rfl
  rw [hlhs]
  have hlow_m := Probe3LEVELS.low_level_const (b := b5N5 d / (rc.Cm : ℝ)) (κ := κ)
    (by positivity) hκ hr.le
  have hlow_p := Probe3LEVELS.low_level_const (b := b5N5 d / (rc.Cp : ℝ)) (κ := κ)
    (by positivity) hκ hr.le
  have hstep : rc.mult * C5 *
      (9 * Real.exp (b5N5 d / (rc.Cm : ℝ) * r) + 3 * Real.exp (b5N5 d / (rc.Cp : ℝ) * r)) * Zc ≤
      Clow * Real.exp (-κ * r) * Zc := by
    rw [hClowdef]
    have hbr : 9 * Real.exp (b5N5 d / (rc.Cm : ℝ) * r) + 3 * Real.exp (b5N5 d / (rc.Cp : ℝ) * r) ≤
        (9 * Real.exp ((b5N5 d / (rc.Cm : ℝ) + κ) * N1) +
          3 * Real.exp ((b5N5 d / (rc.Cp : ℝ) + κ) * N1)) * Real.exp (-κ * r) := by linarith
    have hmc : 0 ≤ rc.mult * C5 := mul_nonneg hmult hC5
    calc rc.mult * C5 *
            (9 * Real.exp (b5N5 d / (rc.Cm : ℝ) * r) + 3 * Real.exp (b5N5 d / (rc.Cp : ℝ) * r)) * Zc
        ≤ rc.mult * C5 * ((9 * Real.exp ((b5N5 d / (rc.Cm : ℝ) + κ) * N1) +
            3 * Real.exp ((b5N5 d / (rc.Cp : ℝ) + κ) * N1)) * Real.exp (-κ * r)) * Zc :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbr hmc) hZ0
      _ = _ := by ring
  have hZK : Zc ≤ Zc + SCProb.kl ν (SCCutsPre.muC G d) := by linarith
  exact (hlow_res.trans hstep).trans (mul_le_mul_of_nonneg_left hZK (by positivity))

end CritFPTAS.SCLevelsN1518.N
