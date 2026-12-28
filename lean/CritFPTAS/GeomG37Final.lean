import CritFPTAS.GeomG37Defs
import CritFPTAS.GeomG37N_receiver_prox
import CritFPTAS.GeomG37N_un_rowcol
import CritFPTAS.GeomG37N_sh_rowcol
import CritFPTAS.GeomG37N_un_small
import CritFPTAS.GeomG37N_sh_small
import CritFPTAS.GeomG37N_g7_retain_loop
import CritFPTAS.GeomG37N_g7_retain_long
import CritFPTAS.GeomG37N_g7_cs_loop
import CritFPTAS.GeomG37N_g7_cs_long
import CritFPTAS.GeomG37N_g37_nonvacuous
import CritFPTAS.SCLevelsFinal
import CritFPTAS.SCCutsPreFinal

/-!
# F7a (`G3Steps` / `G7Steps`, GEOM-G2 line): final assembly (`GeomG37Final`, sorry-free)

Obligation `g37steps` (`formalization/reports/G37STEPS-design.md`). Restates all 10 frozen nodes of
`GeomG37Nodes.lean` verbatim in `CritFPTAS.GeomG37.N` (proved from `GeomG37N_*.lean`) and all
targets/corollaries of `GeomG37.lean` verbatim in `CritFPTAS.GeomG37` with their frozen proofs.
Never imports `GeomG37Nodes` or `GeomG37`. Zero remaining external interface hypotheses beyond
`2 ≤ d` and `1 ≤ Cm`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.GeomG37.N

open Finset CritFPTAS.GeomG37

/-- Node `receiver_prox` (`GeomG37Nodes.lean:39`, `geometry.md:44`). -/
theorem receiver_prox {d : ℕ} (hd : 2 ≤ d) : ReceiverProxStmt d :=
  receiver_prox_proof hd

/-- Node `un_rowcol` (`GeomG37Nodes.lean:42`, `geometry.md:44`). -/
theorem un_rowcol {d Cm : ℕ} (hd : 2 ≤ d) (hCm : 1 ≤ Cm) (hN6 : SCLevels.LVN6Stmt d)
    (θ : Param) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r s : ℕ, s ≤ r → ∀ u : UnPair d Cm θ r s,
      u.ratio ≤ C * (1 + (r : ℝ)) ^ 4 *
        ((d : ℝ) ^ (-(SCGeom.gammaG1 Cm * s)) + (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * r))) :=
  un_rowcol_proof hd hCm hN6 θ

/-- Node `sh_rowcol` (`GeomG37Nodes.lean:50`, `geometry.md:44`). -/
theorem sh_rowcol {d Cm : ℕ} (hd : 2 ≤ d) (hCm : 1 ≤ Cm) (hN6 : SCLevels.LVN6Stmt d)
    (θ : Param) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ, ∀ u : ShPair d Cm θ r,
      u.ratio ≤ C * (1 + (r : ℝ)) ^ 4 *
        ((d : ℝ) ^ (-(SCGeom.gammaG1 Cm * (0 : ℕ))) + (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * r))) :=
  sh_rowcol_proof hd hCm hN6 θ

/-- Node `un_small` (`GeomG37Nodes.lean:59`, `geometry.md:44`). -/
theorem un_small {d Cm : ℕ} (hd : 2 ≤ d) (hCm : 1 ≤ Cm)
    (hN5 : SCLevels.LVN5Stmt d) (hN6 : SCLevels.LVN6Stmt d)
    (hProx : ReceiverProxStmt d) (θ : Param) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r s : ℕ, s ≤ r →
      s < SCGeom.aG3 (SCGeom.gammaG1 Cm) r → θ.D0 + 1 < SCGeom.aG3 (SCGeom.gammaG1 Cm) r →
      ∀ u : UnPair d Cm θ r s,
        u.ratio ≤ C * (1 + (r : ℝ)) ^ 6 *
          ((d : ℝ) ^ ((6 * SCGeom.aG3 (SCGeom.gammaG1 Cm) r : ℝ) - SCGeom.gammaG1 Cm * r) +
            (1 + SCGeom.aG3 (SCGeom.gammaG1 Cm) r) *
              (d : ℝ) ^ (-(SCGeom.aG3 (SCGeom.gammaG1 Cm) r : ℝ)) +
            (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * r))) :=
  un_small_proof hd hCm hN5 hN6 hProx θ

/-- Node `sh_small` (`GeomG37Nodes.lean:74`, `geometry.md:44`). -/
theorem sh_small {d Cm : ℕ} (hd : 2 ≤ d) (hCm : 1 ≤ Cm)
    (hN5 : SCLevels.LVN5Stmt d) (hN6 : SCLevels.LVN6Stmt d)
    (hProx : ReceiverProxStmt d) (θ : Param) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ,
      0 < SCGeom.aG3 (SCGeom.gammaG1 Cm) r → θ.D0 + 1 < SCGeom.aG3 (SCGeom.gammaG1 Cm) r →
      ∀ u : ShPair d Cm θ r,
        u.ratio ≤ C * (1 + (r : ℝ)) ^ 6 *
          ((d : ℝ) ^ ((6 * SCGeom.aG3 (SCGeom.gammaG1 Cm) r : ℝ) - SCGeom.gammaG1 Cm * r) +
            (1 + SCGeom.aG3 (SCGeom.gammaG1 Cm) r) *
              (d : ℝ) ^ (-(SCGeom.aG3 (SCGeom.gammaG1 Cm) r : ℝ)) +
            (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * r))) :=
  sh_small_proof hd hCm hN5 hN6 hProx θ

/-- Node `g7_retain_loop` (`GeomG37Nodes.lean:89`, `geometry.md:79`). -/
theorem g7_retain_loop {d Cm : ℕ} (hd : 2 ≤ d) {c : ℝ} (hc0 : 0 < c)
    (θ : Param) {C₃ : ℝ} (hC₃ : 0 ≤ C₃)
    (hBdd : ∀ r s : ℕ, s ≤ r → BddAbove (g3RatioSet d Cm θ r s))
    (hQ : ∀ r s : ℕ, s ≤ r → g3Q d Cm θ r s ≤ C₃ * (d : ℝ) ^ (-(c * r)))
    (A : ℕ) (u : LoopCycle d Cm θ A) :
    u.ratio ≤ (1 + C₃) * (d : ℝ) ^ (-(c * A / 2)) :=
  g7_retain_loop_proof hd hc0 θ hC₃ hBdd hQ A u

/-- Node `g7_retain_long` (`GeomG37Nodes.lean:99`, `geometry.md:79`). -/
theorem g7_retain_long {d Cm : ℕ} (hd : 2 ≤ d) {c : ℝ} (hc0 : 0 < c)
    (θ : Param) {C₃ : ℝ} (hC₃ : 0 ≤ C₃)
    (hBdd : ∀ r s : ℕ, s ≤ r → BddAbove (g3RatioSet d Cm θ r s))
    (hQ : ∀ r s : ℕ, s ≤ r → g3Q d Cm θ r s ≤ C₃ * (d : ℝ) ^ (-(c * r))) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m A B : ℕ, ∀ u : LongCycle d Cm θ m A B,
      u.ratio ≤ C ^ (m + 2) * (1 + C₃) * (d : ℝ) ^ (-(c * A / 2)) :=
  g7_retain_long_proof hd hc0 θ hC₃ hBdd hQ

/-- Node `g7_cs_loop` (`GeomG37Nodes.lean:108`, `geometry.md:73, :79`). -/
theorem g7_cs_loop {d Cm : ℕ} (hd : 2 ≤ d) (θ : Param) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ A : ℕ, ∀ u : LoopCycle d Cm θ A,
      u.ratio ≤ C * (1 + (A : ℝ) + (0 : ℕ)) ^ 4 *
        (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * (0 : ℕ) / 2)) :=
  g7_cs_loop_proof hd θ

/-- Node `g7_cs_long` (`GeomG37Nodes.lean:116`, `geometry.md:69–73, :79`). -/
theorem g7_cs_long {d Cm : ℕ} (hd : 2 ≤ d) (hCm : 1 ≤ Cm) (θ : Param) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m A B : ℕ, ∀ u : LongCycle d Cm θ m A B,
      u.ratio ≤ C ^ (m + 2) * (1 + (A : ℝ) + B) ^ 4 *
        (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * B / 2)) :=
  g7_cs_long_proof hd hCm θ

/-- Node `g37_nonvacuous` (`GeomG37Nodes.lean:125`, `LOCAL_WORKFLOW.md` §2). -/
theorem g37_nonvacuous {d Cm : ℕ} (hd : 2 ≤ d) (hCm : 1 ≤ Cm)
    (θ : Param) (hD0 : 1 ≤ θ.D0) (hCsup : 1 ≤ θ.Csup) (hCext : 1 ≤ θ.Cext)
    (hCf : 1 ≤ θ.Cf) (hCb : 1 ≤ θ.Cb)
    (hBddQ11 : BddAbove (g3RatioSet d Cm θ 1 1))
    (hBddQ10 : BddAbove (g3RatioSet d Cm θ 1 0))
    (hBddF1 : BddAbove (g7RatioSet d Cm θ 1 1 0))
    (hBddF2 : BddAbove (g7RatioSet d Cm θ 2 1 1)) :
    0 < g3Q d Cm θ 1 1 ∧ 0 < g3Q d Cm θ 1 0 ∧
      0 < g7F d Cm θ 1 1 0 ∧ 0 < g7F d Cm θ 2 1 1 :=
  g37_nonvacuous_proof hd hCm θ hD0 hCsup hCext hCf hCb hBddQ11 hBddQ10 hBddF1 hBddF2

end CritFPTAS.GeomG37.N

namespace CritFPTAS.GeomG37

open Finset

/-- `g3RatioSet d Cm θ r s` is bounded above for every `r s : ℕ` (including `r < s`, via
`UnPair.transpose`). -/
theorem g3Q_bddAbove {d Cm : ℕ} (hd : 2 ≤ d) (hCm : 1 ≤ Cm) (θ : Param) (r s : ℕ) :
    BddAbove (g3RatioSet d Cm θ r s) := by
  have hN6 : SCLevels.LVN6Stmt d := SCLevels.lv_n6 hd
  obtain ⟨C₁, hC₁, h1⟩ := N.un_rowcol hd hCm hN6 θ
  obtain ⟨C₂, hC₂, h2⟩ := N.sh_rowcol hd hCm hN6 θ
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  by_cases hsr : s ≤ r
  · refine ⟨(C₁ + C₂) * (1 + (r : ℝ)) ^ 4 *
        ((d : ℝ) ^ (-(SCGeom.gammaG1 Cm * s)) + (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * r))), ?_⟩
    rintro q (⟨u, rfl⟩ | ⟨rfl, u, rfl⟩)
    · have hu := h1 r s hsr u
      have hfac : 0 ≤ (1 + (r : ℝ)) ^ 4 *
          ((d : ℝ) ^ (-(SCGeom.gammaG1 Cm * s)) + (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * r))) :=
        mul_nonneg (by positivity)
          (add_nonneg (Real.rpow_pos_of_pos hd0 _).le (Real.rpow_pos_of_pos hd0 _).le)
      nlinarith
    · have hu := h2 r u
      have hfac : 0 ≤ (1 + (r : ℝ)) ^ 4 *
          ((d : ℝ) ^ (-(SCGeom.gammaG1 Cm * (0 : ℕ))) + (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * r))) :=
        mul_nonneg (by positivity)
          (add_nonneg (Real.rpow_pos_of_pos hd0 _).le (Real.rpow_pos_of_pos hd0 _).le)
      nlinarith
  · have hrs : r ≤ s := by omega
    have hsne : s ≠ 0 := by omega
    refine ⟨C₁ * (1 + (s : ℝ)) ^ 4 *
        ((d : ℝ) ^ (-(SCGeom.gammaG1 Cm * r)) + (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * s))), ?_⟩
    rintro q (⟨u, rfl⟩ | ⟨hs0, -⟩)
    · rw [← u.transpose_ratio]
      exact h1 s r hrs u.transpose
    · exact absurd hs0 hsne

/-- **TARGET 1: `SCGeom.G3Steps`** (`SCGeomRates.lean:86`, `OPEN-CENSUS-20261225.md` F7a),
unconditional for all `d ≥ 2` and `Cm ≥ 1`. -/
theorem g3Steps {d Cm : ℕ} (hd : 2 ≤ d) (hCm : 1 ≤ Cm) :
    SCGeom.G3Steps Param.D0 (d : ℝ) (SCGeom.gammaG1 Cm) (g3Q d Cm) := by
  have hN5 : SCLevels.LVN5Stmt d := SCLevels.lv_n5 hd (SCCutsPre.p4 hd)
  have hN6 : SCLevels.LVN6Stmt d := SCLevels.lv_n6 hd
  have hProx : ReceiverProxStmt d := N.receiver_prox hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  refine ⟨?_, ?_⟩
  · intro θ
    obtain ⟨C₁, hC₁, h1⟩ := N.un_rowcol hd hCm hN6 θ
    obtain ⟨C₂, hC₂, h2⟩ := N.sh_rowcol hd hCm hN6 θ
    refine ⟨C₁ + C₂, by linarith, 4, fun r s hsr => ?_⟩
    have hfac : 0 ≤ (1 + (r : ℝ)) ^ 4 *
        ((d : ℝ) ^ (-(SCGeom.gammaG1 Cm * s)) + (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * r))) :=
      mul_nonneg (by positivity)
        (add_nonneg (Real.rpow_pos_of_pos hd0 _).le (Real.rpow_pos_of_pos hd0 _).le)
    refine Real.sSup_le ?_ (mul_nonneg (mul_nonneg (by linarith) (by positivity))
      (add_nonneg (Real.rpow_pos_of_pos hd0 _).le (Real.rpow_pos_of_pos hd0 _).le))
    rintro q (⟨u, rfl⟩ | ⟨rfl, u, rfl⟩)
    · have hu := h1 r s hsr u
      nlinarith
    · have hu := h2 r u
      nlinarith
  · intro θ
    obtain ⟨C₁, hC₁, h1⟩ := N.un_small hd hCm hN5 hN6 hProx θ
    obtain ⟨C₂, hC₂, h2⟩ := N.sh_small hd hCm hN5 hN6 hProx θ
    refine ⟨C₁ + C₂, by linarith, 6, fun r s hsr hsa haD => ?_⟩
    set a := SCGeom.aG3 (SCGeom.gammaG1 Cm) r
    have hfac : 0 ≤ (1 + (r : ℝ)) ^ 6 *
        ((d : ℝ) ^ ((6 * a : ℝ) - SCGeom.gammaG1 Cm * r) +
          (1 + a) * (d : ℝ) ^ (-(a : ℝ)) + (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * r))) :=
      mul_nonneg (by positivity)
        (add_nonneg (add_nonneg (Real.rpow_pos_of_pos hd0 _).le
          (mul_nonneg (by positivity) (Real.rpow_pos_of_pos hd0 _).le))
          (Real.rpow_pos_of_pos hd0 _).le)
    refine Real.sSup_le ?_ (mul_nonneg (mul_nonneg (by linarith) (by positivity))
      (add_nonneg (add_nonneg (Real.rpow_pos_of_pos hd0 _).le
        (mul_nonneg (by positivity) (Real.rpow_pos_of_pos hd0 _).le))
        (Real.rpow_pos_of_pos hd0 _).le))
    rintro q (⟨u, rfl⟩ | ⟨rfl, u, rfl⟩)
    · have hu := h1 r s hsr hsa haD u
      nlinarith
    · have hu := h2 r hsa haD u
      nlinarith

/-- `g7RatioSet d Cm θ k A B` is bounded above for every `k A B : ℕ`. -/
theorem g7F_bddAbove {d Cm : ℕ} (hd : 2 ≤ d) (hCm : 1 ≤ Cm) (θ : Param) (k A B : ℕ) :
    BddAbove (g7RatioSet d Cm θ k A B) := by
  obtain ⟨C₁, hC₁, h1⟩ := N.g7_cs_loop (Cm := Cm) hd θ
  obtain ⟨C₂, hC₂, h2⟩ := N.g7_cs_long hd hCm θ
  set C := max C₁ C₂
  have hC1 : 1 ≤ C := le_trans hC₁ (le_max_left _ _)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  refine ⟨C ^ k * (1 + (A : ℝ) + B) ^ 4 * (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * B / 2)), ?_⟩
  rintro q (⟨rfl, rfl, u, rfl⟩ | ⟨m, rfl, u, rfl⟩)
  · have hu := h1 A u
    have hpow : C₁ ≤ C ^ 1 := by rw [pow_one]; exact le_max_left _ _
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ (1 + (A : ℝ) + (0 : ℕ)) ^ 4))
      (Real.rpow_pos_of_pos hd0 (-(SCGeom.gammaG1 Cm * (0 : ℕ) / 2))).le
    exact hu.trans hmul
  · have hu := h2 m A B u
    have hpow : C₂ ^ (m + 2) ≤ C ^ (m + 2) :=
      pow_le_pow_left₀ (by linarith) (le_max_right _ _) (m + 2)
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ (1 + (A : ℝ) + B) ^ 4))
      (Real.rpow_pos_of_pos hd0 (-(SCGeom.gammaG1 Cm * B / 2))).le
    exact hu.trans hmul

/-- **TARGET 2: `SCGeom.G7Steps`** (`SCGeomRates.lean:271`, `OPEN-CENSUS-20261225.md` F7a),
unconditional for all `d ≥ 2` and `Cm ≥ 1`. -/
theorem g7Steps {d Cm : ℕ} (hd : 2 ≤ d) (hCm : 1 ≤ Cm) :
    SCGeom.G7Steps (d : ℝ) (SCGeom.gammaG1 Cm) (g3Q d Cm) (g7F d Cm) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  refine ⟨fun θ k A B => g7F_nonneg hd θ k A B, ?_, ?_⟩
  · intro c θ C₃ hc0 _ hC₃ hQ
    have hBdd : ∀ r s : ℕ, s ≤ r → BddAbove (g3RatioSet d Cm θ r s) :=
      fun r s _ => g3Q_bddAbove hd hCm θ r s
    obtain ⟨C, hC1, hlong⟩ := N.g7_retain_long hd hc0 θ hC₃ hBdd hQ
    refine ⟨C, by linarith, fun k A B => ?_⟩
    have hfac : 0 ≤ (1 + C₃) * (d : ℝ) ^ (-(c * A / 2)) :=
      mul_nonneg (by linarith) (Real.rpow_pos_of_pos hd0 _).le
    refine Real.sSup_le ?_ (mul_nonneg (mul_nonneg (pow_nonneg (by linarith) k) (by linarith))
      (Real.rpow_pos_of_pos hd0 _).le)
    rintro q (⟨rfl, rfl, u, rfl⟩ | ⟨m, rfl, u, rfl⟩)
    · have hu := N.g7_retain_loop hd hc0 θ hC₃ hBdd hQ A u
      calc u.ratio ≤ (1 + C₃) * (d : ℝ) ^ (-(c * A / 2)) := hu
        _ = 1 * ((1 + C₃) * (d : ℝ) ^ (-(c * A / 2))) := (one_mul _).symm
        _ ≤ C ^ 1 * ((1 + C₃) * (d : ℝ) ^ (-(c * A / 2))) := by
            rw [pow_one]; exact mul_le_mul_of_nonneg_right hC1 hfac
        _ = C ^ 1 * (1 + C₃) * (d : ℝ) ^ (-(c * A / 2)) := by ring
    · exact hlong m A B u
  · intro θ
    obtain ⟨C₁, hC₁, h1⟩ := N.g7_cs_loop (Cm := Cm) hd θ
    obtain ⟨C₂, hC₂, h2⟩ := N.g7_cs_long hd hCm θ
    set C := max C₁ C₂
    have hC1 : 1 ≤ C := le_trans hC₁ (le_max_left _ _)
    refine ⟨C, by linarith, 4, fun k A B => ?_⟩
    refine Real.sSup_le ?_ (mul_nonneg (mul_nonneg (pow_nonneg (by linarith) k) (by positivity))
      (Real.rpow_pos_of_pos hd0 _).le)
    rintro q (⟨rfl, rfl, u, rfl⟩ | ⟨m, rfl, u, rfl⟩)
    · have hu := h1 A u
      have hpow : C₁ ≤ C ^ 1 := by rw [pow_one]; exact le_max_left _ _
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ (1 + (A : ℝ) + (0 : ℕ)) ^ 4))
        (Real.rpow_pos_of_pos hd0 (-(SCGeom.gammaG1 Cm * (0 : ℕ) / 2))).le
      exact hu.trans hmul
    · have hu := h2 m A B u
      have hpow : C₂ ^ (m + 2) ≤ C ^ (m + 2) :=
        pow_le_pow_left₀ (by linarith) (le_max_right _ _) (m + 2)
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ (1 + (A : ℝ) + B) ^ 4))
        (Real.rpow_pos_of_pos hd0 (-(SCGeom.gammaG1 Cm * B / 2))).le
      exact hu.trans hmul

/-! ## Consumer corollaries (exact forms for `SCGeom.g3_rate` and `SCGeom.g7_C1G7`) -/

/-- Second bound of `(G3)` for any `UnPair` at any rate `c < γ²/32`. -/
theorem g3_second_un {d Cm : ℕ} (hd : 2 ≤ d) (hCm : 1 ≤ Cm) {c : ℝ}
    (hc0 : 0 < c) (hce : c < (SCGeom.gammaG1 Cm) ^ 2 / 32) (θ : Param) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r s : ℕ, ∀ u : UnPair d Cm θ r s,
      u.sqSum ≤ C * (d : ℝ) ^ (-(c * (max r s : ℕ))) * GeomG2.zG u.X.G d u.X.v u.X.N := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hγ := SCGeom.gammaG1_pos_le hCm
  obtain ⟨C, hC, hrate⟩ := SCGeom.g3_rate hd1 hγ.1 hγ.2 (g3Steps hd hCm) c hc0 hce θ
  refine ⟨C, hC, fun r s u => ?_⟩
  have hZ := zG_pos hd u.X u.hdeg
  have hle : u.ratio ≤ C * (d : ℝ) ^ (-(c * (max r s : ℕ))) := by
    by_cases hsr : s ≤ r
    · rw [max_eq_left hsr]
      exact (le_csSup (g3Q_bddAbove hd hCm θ r s) (Or.inl ⟨u, rfl⟩)).trans (hrate r s hsr)
    · have hrs : r ≤ s := by omega
      rw [max_eq_right hrs, ← u.transpose_ratio]
      exact (le_csSup (g3Q_bddAbove hd hCm θ s r) (Or.inl ⟨u.transpose, rfl⟩)).trans
        (hrate s r hrs)
  exact (div_le_iff₀ hZ).1 hle

/-- Second bound of `(G3)` for any `ShPair` at any rate `c < γ²/32`. -/
theorem g3_second_sh {d Cm : ℕ} (hd : 2 ≤ d) (hCm : 1 ≤ Cm) {c : ℝ}
    (hc0 : 0 < c) (hce : c < (SCGeom.gammaG1 Cm) ^ 2 / 32) (θ : Param) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ, ∀ u : ShPair d Cm θ r,
      u.sqSum ≤ C * (d : ℝ) ^ (-(c * r)) * GeomG2.zG u.X.G d u.X.v u.X.N := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hγ := SCGeom.gammaG1_pos_le hCm
  obtain ⟨C, hC, hrate⟩ := SCGeom.g3_rate hd1 hγ.1 hγ.2 (g3Steps hd hCm) c hc0 hce θ
  refine ⟨C, hC, fun r u => ?_⟩
  have hZ := zG_pos hd u.X u.hdeg
  have hle : u.ratio ≤ C * (d : ℝ) ^ (-(c * r)) :=
    (le_csSup (g3Q_bddAbove hd hCm θ r 0) (Or.inr ⟨rfl, u, rfl⟩)).trans
      (hrate r 0 (Nat.zero_le r))
  exact (div_le_iff₀ hZ).1 hle

/-- `(G7)` bound at the frozen rate `c₁ = γ²/256` for any `LoopCycle`, in the exact `hG7` shape
of `SCGeom.g5_chain`, `g5_second_chain`, `h101_shape`, `g11_class2_shape`, `g11_class3_shape`. -/
theorem g7_loop {d Cm : ℕ} (hd : 2 ≤ d) (hCm : 1 ≤ Cm) (θ : Param) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : ℕ, ∀ u : LoopCycle d Cm θ A,
      g7Sum u.D u.ℓ₀ {u.R} u.R u.pivR ≤
        C ^ 1 * SCGeom.dneg (Real.log d) (SCGeom.c1G7 (SCGeom.gammaG1 Cm) * ((A : ℝ) + (0 : ℕ))) *
          GeomG2.zG u.X.G d u.X.v u.X.N := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hγ := SCGeom.gammaG1_pos_le hCm
  obtain ⟨C, hC, hg7⟩ := SCGeom.g7_C1G7 hd1 hγ.1 hγ.2 (g3Steps hd hCm) (g7Steps hd hCm) θ
  refine ⟨C, hC, fun A u => ?_⟩
  have hZ := zG_pos hd u.X u.hdeg
  have hF : g7Sum u.D u.ℓ₀ {u.R} u.R u.pivR ≤
      g7F d Cm θ 1 A 0 * GeomG2.zG u.X.G d u.X.v u.X.N :=
    (div_le_iff₀ hZ).1 (le_csSup (g7F_bddAbove hd hCm θ 1 A 0) (Or.inl ⟨rfl, rfl, u, rfl⟩))
  exact hg7 1 A 0 (GeomG2.zG u.X.G d u.X.v u.X.N) (g7Sum u.D u.ℓ₀ {u.R} u.R u.pivR)
    le_rfl hZ.le hF

/-- `(G7)` bound at the frozen rate `c₁ = γ²/256` for any `LongCycle`, in the exact `hG7` shape
of `SCGeom.g5_chain`, `g5_second_chain`, `h101_shape`, `g11_class2_shape`, `g11_class3_shape`. -/
theorem g7_long {d Cm : ℕ} (hd : 2 ≤ d) (hCm : 1 ≤ Cm) (θ : Param) :
    ∃ C : ℝ, 0 < C ∧ ∀ m A B : ℕ, ∀ u : LongCycle d Cm θ m A B,
      g7Sum u.D u.ℓ₀ (univ.map u.c) (u.c 0) u.pivR ≤
        C ^ (m + 2) * SCGeom.dneg (Real.log d) (SCGeom.c1G7 (SCGeom.gammaG1 Cm) * ((A : ℝ) + B)) *
          GeomG2.zG u.X.G d u.X.v u.X.N := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hγ := SCGeom.gammaG1_pos_le hCm
  obtain ⟨C, hC, hg7⟩ := SCGeom.g7_C1G7 hd1 hγ.1 hγ.2 (g3Steps hd hCm) (g7Steps hd hCm) θ
  refine ⟨C, hC, fun m A B u => ?_⟩
  have hZ := zG_pos hd u.X u.hdeg
  have hF : g7Sum u.D u.ℓ₀ (univ.map u.c) (u.c 0) u.pivR ≤
      g7F d Cm θ (m + 2) A B * GeomG2.zG u.X.G d u.X.v u.X.N :=
    (div_le_iff₀ hZ).1 (le_csSup (g7F_bddAbove hd hCm θ (m + 2) A B) (Or.inr ⟨m, rfl, u, rfl⟩))
  exact hg7 (m + 2) A B (GeomG2.zG u.X.G d u.X.v u.X.N)
    (g7Sum u.D u.ℓ₀ (univ.map u.c) (u.c 0) u.pivR) (by omega) hZ.le hF

/-- **Joint non-vacuity**: `g3Q` and `g7F` are strictly positive across all four instance classes
for every `d ≥ 2`, `Cm ≥ 1`, and `θ` with `1 ≤ D0, Csup, Cext, Cf, Cb`. -/
theorem nonvacuous {d Cm : ℕ} (hd : 2 ≤ d) (hCm : 1 ≤ Cm)
    (θ : Param) (hD0 : 1 ≤ θ.D0) (hCsup : 1 ≤ θ.Csup) (hCext : 1 ≤ θ.Cext)
    (hCf : 1 ≤ θ.Cf) (hCb : 1 ≤ θ.Cb) :
    0 < g3Q d Cm θ 1 1 ∧ 0 < g3Q d Cm θ 1 0 ∧
      0 < g7F d Cm θ 1 1 0 ∧ 0 < g7F d Cm θ 2 1 1 :=
  N.g37_nonvacuous hd hCm θ hD0 hCsup hCext hCf hCb
    (g3Q_bddAbove hd hCm θ 1 1) (g3Q_bddAbove hd hCm θ 1 0)
    (g7F_bddAbove hd hCm θ 1 1 0) (g7F_bddAbove hd hCm θ 2 1 1)

end CritFPTAS.GeomG37
