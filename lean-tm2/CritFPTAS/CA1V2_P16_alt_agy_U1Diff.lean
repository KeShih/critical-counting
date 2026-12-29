import CritFPTAS.CA1V2_P16_alt_agy_U6Diff
import CritFPTAS.CA1V2_P16_alt_agy_OptShortGeom
import CritFPTAS.CA1V2_P16_alt_agyR2_Z4ShortK
import CritFPTAS.SCProjN_k3_local

/-!
# CA-1 v2, P16 (`altAgy`). Shifted `(U1)` Difference Bound for `.phys`/`.aux`/`.mat` Rows (`U1Diff`)

Proves the exact `(U1)` perturbation bound on `SampleGood` for every physical non-`stat` row `i`
and terminal channel `r_row.ch ∈ {.phys, .aux, .mat}` at truncation depth
`r ≥ SCStops.Ng (plan hd Q ε h).M (D4.firstLevel (plan hd Q ε h)) g`:
1. **`bC_abs_and_diff_le`**: uniform ceiling and Lipschitz stability of the single-block interior
   Poisson coefficient `bC` via `Z4ShortK.poisC_sub`, `Z4ShortK.norm_poisC_le`, `Z4Disk.fullV_lip_ball`,
   and `U6Diff.bA_abs_and_diff_le`.
2. **`k3C_diff_le`**: full route coefficient `k3C` perturbation for BOTH `ov = none` and
   `ov = some (a, pN n)` with full `d^{-(1 - epsZ8/2) * z.length}` decay.
3. **`arm_length_eq`**, **`arm_unique_of_isCut`**, **`unitOutput_eq_empty_pins_of_deep`**,
   **`u1_output_le`**: on deep trees, every `z` matching `mainLeg` is unique with
   `z.length + 2 = mainLeg.length`, the terminal set `T` is empty, the remote `.mat` branch is
   `False`, and `unitOutput` reduces linearly via `OptShortGeom.unitOutput_sub` and
   `RowBounds.unitOutput_norm_le`.
4. **`u1_diff_bound` (`(U1)`)**: for arbitrary `hd : 2 ≤ d`, on `SampleGood`,
   `‖unitAtDepth ... r none - unitAtDepth ... (r + 1) none‖ ≤ C_u1 * thetaR2 ^ (mainLeg.length - 2) * Δ_obs(g + Dc)`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgy

open Finset AH SCB25 ReadoutAsm CA2 SC.Phi D4 P16 ConcreteD
open SC.Proj SCShort SCCutsPre SCLevels CompT11 Probe2Layout Probe2Layout.PTree
open CritFPTAS.CA1V2J.P16.altAgyR2

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-! ## 1. Single-block interior coefficient `bC` and route coefficient `k3C` perturbation -/

section RoutePerturb

variable {n : ℕ}

/-- Uniform ceiling for `|bC|` on deep trees. -/
def C_bC_abs {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) : ℝ :=
  2 * poisMax hd ε * (2 + 2 * (d : ℝ) ^ (D0.len d (D0.small hd ε)))

lemma C_bC_abs_nonneg {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) : 0 ≤ C_bC_abs hd ε := by
  have := poisMax_nonneg hd ε
  unfold C_bC_abs; positivity

/-- Uniform Lipschitz constant for `|bC₁ - bC₂|` in the shell `tf` differences. -/
def C_bC_diff {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) : ℝ :=
  let Lblk := D0.len d (D0.small hd ε)
  2 * poisMax hd ε * (1 + (d : ℝ) ^ Lblk * (128 * (d : ℝ) * (Lblk : ℝ) + 1))

lemma C_bC_diff_nonneg {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) : 0 ≤ C_bC_diff hd ε := by
  have := poisMax_nonneg hd ε
  unfold C_bC_diff; dsimp only; positivity

open private blkA_eq blkC_eq from CritFPTAS.SCProjN_k3_local

/-- Uniform norm and difference bound for `bC` at a single regular block root `v`. -/
theorem bC_abs_and_diff_le (hd : 2 ≤ n + 1) (ε : ℝ) (h : 0 < ε)
    (T₁ T₂ : PTree n) (ov : Option (Pos n × ℝ)) (hpa : ∀ a pa, ov = some (a, pa) → pa = pN n)
    (σu : Bool) (σ₁ σ₂ : Pos n → Bool) (v γ : Pos n)
    (hmn₁ : v.length + D0.len (n + 1) (D0.small hd ε) +
      ConcreteCA1.L.bblkT (n + 1) (D0.small hd ε) + 1 ≤ T₁.mn)
    (hmn₂ : v.length + D0.len (n + 1) (D0.small hd ε) +
      ConcreteCA1.L.bblkT (n + 1) (D0.small hd ε) + 1 ≤ T₂.mn)
    (hnb : ∀ s' : Pos n, s'.length = D0.len (n + 1) (D0.small hd ε) → NotBelowOv ov (v ++ s'))
    (hσ : ∀ p : Pos n, p.length ≤ v.length + D0.len (n + 1) (D0.small hd ε) → σ₁ p = σ₂ p) :
    let Lblk := D0.len (n + 1) (D0.small hd ε)
    |bC Lblk T₁ ov σu σ₁ v γ| ≤ C_bC_abs hd ε ∧
    |bC Lblk T₂ ov σu σ₂ v γ| ≤ C_bC_abs hd ε ∧
    |bC Lblk T₁ ov σu σ₁ v γ - bC Lblk T₂ ov σu σ₂ v γ| ≤
      C_bC_diff hd ε *
        ∑ s' ∈ leaves (PTree.full Lblk : PTree n),
          |tf T₁ σ₁ ov (v ++ s') - tf T₂ σ₂ ov (v ++ s')| := by
  dsimp only
  let Lblk := D0.len (n + 1) (D0.small hd ε)
  let b := ConcreteCA1.L.bblkT (n + 1) (D0.small hd ε)
  let r0 := 4 * D0.small hd ε
  have hd2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by linarith only [hd2]
  have hb1 : 1 ≤ b := le_trans (by decide : 1 ≤ 2) (ConcreteCA1.L.blocks_pos (n + 1) (D0.small hd ε)).2
  have hr0 : 0 ≤ r0 := mul_nonneg (by norm_num) (D0.small_pos hd h).le
  have hr100 : r0 ≤ 1 / 100 := four_small_le_100 hd ε h
  have hpar_eq : parS σu σ₁ v = parS σu σ₂ v := by
    unfold parS
    split_ifs with hv0
    · rfl
    · exact hσ v.dropLast (by rw [List.length_dropLast]; omega)
  by_cases hpar : parS σu σ₁ v = true
  · have hpar2 : parS σu σ₂ v = true := hpar_eq ▸ hpar
    simp only [bC, hpar, hpar2, ↓reduceIte, abs_zero, sub_self]
    exact ⟨C_bC_abs_nonneg hd ε, C_bC_abs_nonneg hd ε,
      mul_nonneg (C_bC_diff_nonneg hd ε) (sum_nonneg fun _ _ => abs_nonneg _)⟩
  · have hpar1 : parS σu σ₁ v = false := Bool.eq_false_iff.mpr hpar
    have hpar2 : parS σu σ₂ v = false := hpar_eq ▸ hpar1
    simp only [bC, hpar1, hpar2, Bool.false_eq_true, ↓reduceIte]
    let t₁R : Pos n → ℝ := fun s => tf T₁ σ₁ ov (v ++ s)
    let t₂R : Pos n → ℝ := fun s => tf T₂ σ₂ ov (v ++ s)
    let τ₁ : Pos n → Bool := fun s => σ₁ (v ++ s)
    let τ₂ : Pos n → Bool := fun s => σ₂ (v ++ s)
    have hτ_agree : ∀ p : Pos n, p.length ≤ Lblk → τ₁ p = τ₂ p := fun p hp =>
      hσ (v ++ p) (by simp; omega)
    have hblkC_τ2 : blkC (𝕜 := ℝ) Lblk t₂R τ₂ γ = blkC (𝕜 := ℝ) Lblk t₂R τ₁ γ :=
      blkC_eq Lblk t₂R (fun p hp => (hτ_agree p hp).symm) γ
    rw [hblkC_τ2]
    -- Move to `ℂ` via `SC.Proj.k1_ofReal` to reuse `Z4ShortK.norm_poisC_le` and `Z4ShortK.poisC_sub`
    let t₁C : Pos n → ℂ := fun s => (t₁R s : ℂ)
    let t₂C : Pos n → ℂ := fun s => (t₂R s : ℂ)
    have hC1 : ((blkC (𝕜 := ℝ) Lblk t₁R τ₁ γ : ℝ) : ℂ) = blkC (𝕜 := ℂ) Lblk t₁C τ₁ γ :=
      ((SC.Proj.k1_ofReal (n := n) Lblk t₁R).2.2 τ₁ γ).symm
    have hC2 : ((blkC (𝕜 := ℝ) Lblk t₂R τ₁ γ : ℝ) : ℂ) = blkC (𝕜 := ℂ) Lblk t₂C τ₁ γ :=
      ((SC.Proj.k1_ofReal (n := n) Lblk t₂R).2.2 τ₁ γ).symm
    have hSsub : blkFree Lblk τ₁ ⊆ nodes (PTree.full Lblk : PTree n) := Finset.filter_subset _ _
    have hfullV_sand : ∀ (T : PTree n) (σ : Pos n → Bool),
        v.length + Lblk + b + 1 ≤ T.mn → ∀ (k : ℕ) (p : Pos n), p.length + k = Lblk →
        InBall n r0 (fullV (𝕜 := ℂ) k (fun δ => ((tf T σ ov (v ++ (p ++ δ)) : ℝ) : ℂ))) := by
      intro T σ hmn k p hpk
      rw [(SC.Proj.k1_ofReal (n := n) k (fun δ => tf T σ ov (v ++ (p ++ δ)))).1]
      refine sandI_inBall hd ε h (fullV_mem_sandI hd hb1 k _ fun s' hs' => ?_)
      have hlen : (p ++ s').length = Lblk := by simp [hs', hpk]
      obtain ⟨st, hst, hstmn⟩ := sub_some_of_lt_mn T (v ++ (p ++ s')) (by simp [hlen]; omega)
      exact tf_mem_sandB hd hb1 T σ ov hpa (v ++ (p ++ s')) (hnb _ hlen) st hst (by simp [hlen] at hstmn; omega)
    -- `InBall` and `[0, 1]` bounds for `t₁R`, `t₂R`, `fullV`
    have ht1_Icc : ∀ s ∈ leaves (PTree.full Lblk : PTree n), 0 ≤ t₁R s ∧ t₁R s ≤ 1 := fun s hs => by
      have hsl := (SC.Proj.mem_leaves_full Lblk s).mp hs
      have hb' := hfullV_sand T₁ σ₁ hmn₁ 0 s (by omega)
      simpa only [fullV, List.append_nil] using inBall_mem_Icc hd hr0 hr100 hb'
    have ht2_Icc : ∀ s ∈ leaves (PTree.full Lblk : PTree n), 0 ≤ t₂R s ∧ t₂R s ≤ 1 := fun s hs => by
      have hsl := (SC.Proj.mem_leaves_full Lblk s).mp hs
      have hb' := hfullV_sand T₂ σ₂ hmn₂ 0 s (by omega)
      simpa only [fullV, List.append_nil] using inBall_mem_Icc hd hr0 hr100 hb'
    have hfv1_Icc : 0 ≤ fullV (𝕜 := ℝ) Lblk t₁R ∧ fullV (𝕜 := ℝ) Lblk t₁R ≤ 1 := by
      have hb' := hfullV_sand T₁ σ₁ hmn₁ Lblk [] (by simp)
      change InBall n r0 (fullV (𝕜 := ℂ) Lblk (fun s => (t₁R s : ℂ))) at hb'
      rw [(SC.Proj.k1_ofReal (n := n) Lblk t₁R).1] at hb'
      exact inBall_mem_Icc hd hr0 hr100 hb'
    have hfv2_Icc : 0 ≤ fullV (𝕜 := ℝ) Lblk t₂R ∧ fullV (𝕜 := ℝ) Lblk t₂R ≤ 1 := by
      have hb' := hfullV_sand T₂ σ₂ hmn₂ Lblk [] (by simp)
      change InBall n r0 (fullV (𝕜 := ℂ) Lblk (fun s => (t₂R s : ℂ))) at hb'
      rw [(SC.Proj.k1_ofReal (n := n) Lblk t₂R).1] at hb'
      exact inBall_mem_Icc hd hr0 hr100 hb'
    -- `blkA` bounds and difference bounds via `bA_abs_and_diff_le`
    have hdp_le1 : dpow n ((1 - epsZ8 hd ε / 2) * (Lblk : ℝ)) ≤ 1 := by
      have h1 := dpow_epsZ8_le_thetaR2_pow hd ε h Lblk
      exact h1.trans (pow_le_one₀ (thetaR2_pos hd ε).le (thetaR2_lt_one hd ε h).le)
    have hblkA_info : ∀ s ∈ leaves (PTree.full Lblk : PTree n),
        |blkA (𝕜 := ℝ) Lblk t₁R τ₁ s| ≤ 1 ∧ |blkA (𝕜 := ℝ) Lblk t₂R τ₁ s| ≤ 1 ∧
        |blkA (𝕜 := ℝ) Lblk t₁R τ₁ s - blkA (𝕜 := ℝ) Lblk t₂R τ₁ s| ≤
          64 * ((n + 1 : ℕ) : ℝ) * (Lblk : ℝ) *
            ∑ s' ∈ leaves (PTree.full Lblk : PTree n), |t₁R s' - t₂R s'| := by
      intro s hs
      have hsl := (SC.Proj.mem_leaves_full Lblk s).mp hs
      have hba := bA_abs_and_diff_le hd ε h T₁ T₂ ov hpa σu σ₁ σ₂ v s hsl hmn₁ hmn₂ hnb hσ
      dsimp only at hba
      simp only [bA, hpar1, hpar2, Bool.false_eq_true, ↓reduceIte] at hba
      have h2eq : blkA (𝕜 := ℝ) Lblk t₂R τ₂ s = blkA (𝕜 := ℝ) Lblk t₂R τ₁ s :=
        blkA_eq Lblk t₂R (fun p hp => (hτ_agree p hp.le).symm) s
      rw [h2eq] at hba
      refine ⟨hba.1.trans hdp_le1, hba.2.1.trans hdp_le1, hba.2.2.trans ?_⟩
      have h1 : 64 * ((n + 1 : ℕ) : ℝ) * (Lblk : ℝ) * dpow n ((1 - epsZ8 hd ε / 2) * (Lblk : ℝ)) ≤
          64 * ((n + 1 : ℕ) : ℝ) * (Lblk : ℝ) := by
        have hc : 0 ≤ 64 * ((n + 1 : ℕ) : ℝ) * (Lblk : ℝ) := by positivity
        nlinarith only [hc, hdp_le1]
      exact mul_le_mul_of_nonneg_right h1 (sum_nonneg fun _ _ => abs_nonneg _)
    -- `fullV` difference bound via `Z4Disk.fullV_lip_ball`
    have hfv_diff : |fullV (𝕜 := ℝ) Lblk t₁R - fullV (𝕜 := ℝ) Lblk t₂R| ≤
        ∑ s' ∈ leaves (PTree.full Lblk : PTree n), |t₁R s' - t₂R s'| := by
      have hM_le1 : Real.exp (6 * r0) / ((n + 1 : ℕ) : ℝ) ≤ 1 := by
        have h6nn : 0 ≤ 6 * r0 := mul_nonneg (by norm_num) hr0
        have h6 : 6 * r0 ≤ 1 / 10 := by linarith only [hr100]
        have h2 := Real.exp_bound (x := 6 * r0) (n := 1)
          (by rw [abs_of_nonneg h6nn]; linarith only [h6]) (by decide)
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
          pow_zero, pow_one, zero_add, Nat.cast_one, div_one, abs_of_nonneg h6nn,
          Nat.succ_eq_add_one] at h2
        norm_num at h2
        rw [div_le_one hd0]; linarith only [(abs_le.mp h2).2, h6, hd2]
      have hlip := fullV_lip_ball hd hr0 hr100 Lblk t₁C t₂C fun k0 q0 hkq =>
        ⟨hfullV_sand T₁ σ₁ hmn₁ k0 q0 (by omega), hfullV_sand T₂ σ₂ hmn₂ k0 q0 (by omega)⟩
      dsimp only [t₁C,t₂C] at hlip
      rw [(SC.Proj.k1_ofReal (n := n) Lblk t₁R).1, (SC.Proj.k1_ofReal (n := n) Lblk t₂R).1,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hlip
      have hpow1 : (Real.exp (6 * r0) / ((n + 1 : ℕ) : ℝ)) ^ Lblk ≤ 1 :=
        pow_le_one₀ (by positivity) hM_le1
      calc |fullV (𝕜 := ℝ) Lblk t₁R - fullV (𝕜 := ℝ) Lblk t₂R|
          ≤ 1 * ∑ s' ∈ leaves (PTree.full Lblk : PTree n), ‖t₁C s' - t₂C s'‖ :=
            hlip.trans (mul_le_mul_of_nonneg_right hpow1 (sum_nonneg fun _ _ => norm_nonneg _))
        _ = ∑ s' ∈ leaves (PTree.full Lblk : PTree n), |t₁R s' - t₂R s'| := by
            rw [one_mul]; refine sum_congr rfl fun s' _ => ?_
            dsimp only [t₁C,t₂C]; rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hcard_lf : ((leaves (PTree.full Lblk : PTree n)).card : ℝ) = ((n + 1 : ℕ) : ℝ) ^ Lblk := by
      exact_mod_cast card_leaves_full (n := n) Lblk
    have hW_abs : ∀ (tR : Pos n → ℝ) (tC : Pos n → ℂ), (∀ s, tC s = (tR s : ℂ)) →
        (0 ≤ fullV (𝕜 := ℝ) Lblk tR ∧ fullV (𝕜 := ℝ) Lblk tR ≤ 1) →
        (∀ s ∈ leaves (PTree.full Lblk : PTree n), 0 ≤ tR s ∧ tR s ≤ 1 ∧ |blkA (𝕜 := ℝ) Lblk tR τ₁ s| ≤ 1) →
        ‖(fun I : SCAn.Poisson.hcΩ (tG n) (blkFree Lblk τ₁) => blkW (𝕜 := ℂ) Lblk tC τ₁ I.1)‖ ≤
          2 + 2 * ((n + 1 : ℕ) : ℝ) ^ Lblk := by
      intro tR tC htC hfv htA
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro I
      have hcastW : blkW (𝕜 := ℂ) Lblk tC τ₁ I.1 = ((blkW (𝕜 := ℝ) Lblk tR τ₁ I.1 : ℝ) : ℂ) := by
        unfold blkW
        have htC_eq : tC = fun s => (tR s : ℂ) := funext htC
        rw [htC_eq, (SC.Proj.k1_ofReal (n := n) Lblk tR).1]
        have hbK_eq : ∀ b : Bool, (bK (𝕜 := ℂ) b) = ((bK (𝕜 := ℝ) b : ℝ) : ℂ) := fun b => by
          cases b <;> simp [bK]
        simp_rw [(SC.Proj.k1_ofReal (n := n) Lblk tR).2.1, hbK_eq]
        push_cast; rfl
      rw [hcastW, Complex.norm_real, Real.norm_eq_abs]
      unfold blkW
      have hhead : |fullV (𝕜 := ℝ) Lblk tR - bK (blkSpin Lblk τ₁ I.1 [])| ≤ 2 := by
        have hb : 0 ≤ bK (𝕜 := ℝ) (blkSpin Lblk τ₁ I.1 []) ∧ bK (𝕜 := ℝ) (blkSpin Lblk τ₁ I.1 []) ≤ 1 := by
          cases blkSpin Lblk τ₁ I.1 [] <;> simp [bK]
        rw [abs_le]; constructor <;> linarith only [hfv.1, hfv.2, hb.1, hb.2]
      have htail : |∑ s ∈ leaves (PTree.full Lblk : PTree n),
          blkA (𝕜 := ℝ) Lblk tR τ₁ s * (tR s * (1 - bK (parS false (blkSpin Lblk τ₁ I.1) s)) - bK (τ₁ s))| ≤
          2 * ((n + 1 : ℕ) : ℝ) ^ Lblk := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hpt : ∀ s ∈ leaves (PTree.full Lblk : PTree n),
            |blkA (𝕜 := ℝ) Lblk tR τ₁ s * (tR s * (1 - bK (parS false (blkSpin Lblk τ₁ I.1) s)) - bK (τ₁ s))| ≤ 2 := by
          intro s hs
          obtain ⟨ht0, ht1, hA1⟩ := htA s hs
          have hb1' : 0 ≤ 1 - bK (𝕜 := ℝ) (parS false (blkSpin Lblk τ₁ I.1) s) ∧
              1 - bK (𝕜 := ℝ) (parS false (blkSpin Lblk τ₁ I.1) s) ≤ 1 := by
            cases parS false (blkSpin Lblk τ₁ I.1) s <;> simp [bK]
          have hb2' : 0 ≤ bK (𝕜 := ℝ) (τ₁ s) ∧ bK (𝕜 := ℝ) (τ₁ s) ≤ 1 := by
            cases τ₁ s <;> simp [bK]
          have hfac : |tR s * (1 - bK (parS false (blkSpin Lblk τ₁ I.1) s)) - bK (τ₁ s)| ≤ 2 := by
            have h0 : 0 ≤ tR s * (1 - bK (parS false (blkSpin Lblk τ₁ I.1) s)) := mul_nonneg ht0 hb1'.1
            have h1 : tR s * (1 - bK (parS false (blkSpin Lblk τ₁ I.1) s)) ≤ 1 := by
              nlinarith only [ht0, ht1, hb1'.1, hb1'.2]
            rw [abs_le]; constructor <;> linarith only [h0, h1, hb2'.1, hb2'.2]
          rw [abs_mul]
          exact (mul_le_mul hA1 hfac (abs_nonneg _) zero_le_one).trans (by norm_num)
        calc _ ≤ ∑ _s ∈ leaves (PTree.full Lblk : PTree n), (2 : ℝ) := sum_le_sum hpt
          _ = ((leaves (PTree.full Lblk : PTree n)).card : ℝ) * 2 := by rw [sum_const, nsmul_eq_mul]
          _ = 2 * ((n + 1 : ℕ) : ℝ) ^ Lblk := by rw [hcard_lf]; ring
      exact (abs_sub _ _).trans (add_le_add hhead htail)
    have hW_diff :
        ‖(fun I : SCAn.Poisson.hcΩ (tG n) (blkFree Lblk τ₁) => blkW (𝕜 := ℂ) Lblk t₁C τ₁ I.1) -
          (fun I : SCAn.Poisson.hcΩ (tG n) (blkFree Lblk τ₁) => blkW (𝕜 := ℂ) Lblk t₂C τ₁ I.1)‖ ≤
        (1 + ((n + 1 : ℕ) : ℝ) ^ Lblk * (128 * ((n + 1 : ℕ) : ℝ) * (Lblk : ℝ) + 1)) *
          ∑ s' ∈ leaves (PTree.full Lblk : PTree n), |t₁R s' - t₂R s'| := by
      let Δs := ∑ s' ∈ leaves (PTree.full Lblk : PTree n), |t₁R s' - t₂R s'|
      have hΔs0 : 0 ≤ Δs := sum_nonneg fun _ _ => abs_nonneg _
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro I
      show ‖blkW (𝕜 := ℂ) Lblk t₁C τ₁ I.1 - blkW (𝕜 := ℂ) Lblk t₂C τ₁ I.1‖ ≤ _
      have hcastW : ∀ (tR : Pos n → ℝ),
          blkW (𝕜 := ℂ) Lblk (fun s => (tR s : ℂ)) τ₁ I.1 = ((blkW (𝕜 := ℝ) Lblk tR τ₁ I.1 : ℝ) : ℂ) := by
        intro tR; unfold blkW
        rw [(SC.Proj.k1_ofReal (n := n) Lblk tR).1]
        have hbK_eq : ∀ b : Bool, (bK (𝕜 := ℂ) b) = ((bK (𝕜 := ℝ) b : ℝ) : ℂ) := fun b => by
          cases b <;> simp [bK]
        simp_rw [(SC.Proj.k1_ofReal (n := n) Lblk tR).2.1, hbK_eq]
        push_cast; rfl
      dsimp only [t₁C,t₂C]
      rw [hcastW t₁R, hcastW t₂R, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      unfold blkW
      have hrew : (fullV (𝕜 := ℝ) Lblk t₁R - bK (blkSpin Lblk τ₁ I.1 []) -
            ∑ s ∈ leaves (PTree.full Lblk : PTree n),
              blkA (𝕜 := ℝ) Lblk t₁R τ₁ s * (t₁R s * (1 - bK (parS false (blkSpin Lblk τ₁ I.1) s)) - bK (τ₁ s))) -
          (fullV (𝕜 := ℝ) Lblk t₂R - bK (blkSpin Lblk τ₁ I.1 []) -
            ∑ s ∈ leaves (PTree.full Lblk : PTree n),
              blkA (𝕜 := ℝ) Lblk t₂R τ₁ s * (t₂R s * (1 - bK (parS false (blkSpin Lblk τ₁ I.1) s)) - bK (τ₁ s))) =
          (fullV (𝕜 := ℝ) Lblk t₁R - fullV (𝕜 := ℝ) Lblk t₂R) -
          ∑ s ∈ leaves (PTree.full Lblk : PTree n),
            ((blkA (𝕜 := ℝ) Lblk t₁R τ₁ s - blkA (𝕜 := ℝ) Lblk t₂R τ₁ s) *
                (t₁R s * (1 - bK (parS false (blkSpin Lblk τ₁ I.1) s)) - bK (τ₁ s)) +
              blkA (𝕜 := ℝ) Lblk t₂R τ₁ s * (t₁R s - t₂R s) *
                (1 - bK (parS false (blkSpin Lblk τ₁ I.1) s))) := by
        rw [sub_sub_sub_comm, ← Finset.sum_sub_distrib]
        have hsub : ∀ s, blkA (𝕜 := ℝ) Lblk t₁R τ₁ s * (t₁R s * (1 - bK (parS false (blkSpin Lblk τ₁ I.1) s)) - bK (τ₁ s)) -
            blkA (𝕜 := ℝ) Lblk t₂R τ₁ s * (t₂R s * (1 - bK (parS false (blkSpin Lblk τ₁ I.1) s)) - bK (τ₁ s)) =
            (blkA (𝕜 := ℝ) Lblk t₁R τ₁ s - blkA (𝕜 := ℝ) Lblk t₂R τ₁ s) *
              (t₁R s * (1 - bK (parS false (blkSpin Lblk τ₁ I.1) s)) - bK (τ₁ s)) +
            blkA (𝕜 := ℝ) Lblk t₂R τ₁ s * (t₁R s - t₂R s) *
              (1 - bK (parS false (blkSpin Lblk τ₁ I.1) s)) := fun s => by ring
        simp_rw [hsub]; ring
      rw [hrew]
      have htail : |∑ s ∈ leaves (PTree.full Lblk : PTree n),
          ((blkA (𝕜 := ℝ) Lblk t₁R τ₁ s - blkA (𝕜 := ℝ) Lblk t₂R τ₁ s) *
              (t₁R s * (1 - bK (parS false (blkSpin Lblk τ₁ I.1) s)) - bK (τ₁ s)) +
            blkA (𝕜 := ℝ) Lblk t₂R τ₁ s * (t₁R s - t₂R s) *
              (1 - bK (parS false (blkSpin Lblk τ₁ I.1) s)))| ≤
          ((n + 1 : ℕ) : ℝ) ^ Lblk * (128 * ((n + 1 : ℕ) : ℝ) * (Lblk : ℝ) + 1) * Δs := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hpt : ∀ s ∈ leaves (PTree.full Lblk : PTree n),
            |(blkA (𝕜 := ℝ) Lblk t₁R τ₁ s - blkA (𝕜 := ℝ) Lblk t₂R τ₁ s) *
                (t₁R s * (1 - bK (parS false (blkSpin Lblk τ₁ I.1) s)) - bK (τ₁ s)) +
              blkA (𝕜 := ℝ) Lblk t₂R τ₁ s * (t₁R s - t₂R s) *
                (1 - bK (parS false (blkSpin Lblk τ₁ I.1) s))| ≤
            (128 * ((n + 1 : ℕ) : ℝ) * (Lblk : ℝ) + 1) * Δs := by
          intro s hs
          obtain ⟨_, hA2, hAdiff⟩ := hblkA_info s hs
          obtain ⟨ht0, ht1⟩ := ht1_Icc s hs
          have hb1' : 0 ≤ 1 - bK (𝕜 := ℝ) (parS false (blkSpin Lblk τ₁ I.1) s) ∧
              1 - bK (𝕜 := ℝ) (parS false (blkSpin Lblk τ₁ I.1) s) ≤ 1 := by
            cases parS false (blkSpin Lblk τ₁ I.1) s <;> simp [bK]
          have hb2' : 0 ≤ bK (𝕜 := ℝ) (τ₁ s) ∧ bK (𝕜 := ℝ) (τ₁ s) ≤ 1 := by
            cases τ₁ s <;> simp [bK]
          have hfac : |t₁R s * (1 - bK (parS false (blkSpin Lblk τ₁ I.1) s)) - bK (τ₁ s)| ≤ 2 := by
            have h0 : 0 ≤ t₁R s * (1 - bK (parS false (blkSpin Lblk τ₁ I.1) s)) := mul_nonneg ht0 hb1'.1
            have h1 : t₁R s * (1 - bK (parS false (blkSpin Lblk τ₁ I.1) s)) ≤ 1 := by
              nlinarith only [ht0, ht1, hb1'.1, hb1'.2]
            rw [abs_le]; constructor <;> linarith only [h0, h1, hb2'.1, hb2'.2]
          have hts_le : |t₁R s - t₂R s| ≤ Δs :=
            Finset.single_le_sum (f := fun q => |t₁R q - t₂R q|) (fun _ _ => abs_nonneg _) hs
          have hp1 : |(blkA (𝕜 := ℝ) Lblk t₁R τ₁ s - blkA (𝕜 := ℝ) Lblk t₂R τ₁ s) *
              (t₁R s * (1 - bK (parS false (blkSpin Lblk τ₁ I.1) s)) - bK (τ₁ s))| ≤
              128 * ((n + 1 : ℕ) : ℝ) * (Lblk : ℝ) * Δs := by
            rw [abs_mul]
            exact (mul_le_mul hAdiff hfac (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
          have hp2 : |blkA (𝕜 := ℝ) Lblk t₂R τ₁ s * (t₁R s - t₂R s) *
              (1 - bK (parS false (blkSpin Lblk τ₁ I.1) s))| ≤ Δs := by
            rw [abs_mul, abs_mul, abs_of_nonneg hb1'.1]
            calc |blkA (𝕜 := ℝ) Lblk t₂R τ₁ s| * |t₁R s - t₂R s| * (1 - bK (parS false (blkSpin Lblk τ₁ I.1) s))
                ≤ 1 * Δs * 1 := mul_le_mul (mul_le_mul hA2 hts_le (abs_nonneg _) zero_le_one)
                    hb1'.2 hb1'.1 (by linarith only [hΔs0])
              _ = Δs := by ring
          exact (abs_add_le _ _).trans (by linarith only [hp1, hp2])
        calc _ ≤ ∑ _s ∈ leaves (PTree.full Lblk : PTree n), ((128 * ((n + 1 : ℕ) : ℝ) * (Lblk : ℝ) + 1) * Δs) :=
              sum_le_sum hpt
          _ = ((leaves (PTree.full Lblk : PTree n)).card : ℝ) * ((128 * ((n + 1 : ℕ) : ℝ) * (Lblk : ℝ) + 1) * Δs) := by
              rw [sum_const, nsmul_eq_mul]
          _ = _ := by rw [hcard_lf]; ring
      exact (abs_sub _ _).trans (by linarith only [hfv_diff, htail])
    have hb1 : |blkC (𝕜 := ℝ) Lblk t₁R τ₁ γ| ≤ C_bC_abs hd ε := by
      have h1 := norm_poisC_le (d := n + 1) hd ε hSsub
        (fun I => blkW (𝕜 := ℂ) Lblk t₁C τ₁ I.1) (blkOcc Lblk τ₁) γ
      have h2 := hW_abs t₁R t₁C (fun _ => rfl) hfv1_Icc
        fun s hs => ⟨(ht1_Icc s hs).1, (ht1_Icc s hs).2, (hblkA_info s hs).1⟩
      rw [← Real.norm_eq_abs, ← Complex.norm_real, hC1]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg zero_le_two (poisMax_nonneg hd ε)))
    have hb2 : |blkC (𝕜 := ℝ) Lblk t₂R τ₁ γ| ≤ C_bC_abs hd ε := by
      have h1 := norm_poisC_le (d := n + 1) hd ε hSsub
        (fun I => blkW (𝕜 := ℂ) Lblk t₂C τ₁ I.1) (blkOcc Lblk τ₁) γ
      have h2 := hW_abs t₂R t₂C (fun _ => rfl) hfv2_Icc
        fun s hs => ⟨(ht2_Icc s hs).1, (ht2_Icc s hs).2, (hblkA_info s hs).2.1⟩
      rw [← Real.norm_eq_abs, ← Complex.norm_real, hC2]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg zero_le_two (poisMax_nonneg hd ε)))
    have hbd : |blkC (𝕜 := ℝ) Lblk t₁R τ₁ γ - blkC (𝕜 := ℝ) Lblk t₂R τ₁ γ| ≤
        C_bC_diff hd ε * ∑ s' ∈ leaves (PTree.full Lblk : PTree n), |t₁R s' - t₂R s'| := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, hC1, hC2]
      change ‖poisC (S := blkFree Lblk τ₁) (fun I => blkW (𝕜 := ℂ) Lblk t₁C τ₁ I.1) (blkOcc Lblk τ₁) γ -
        poisC (S := blkFree Lblk τ₁) (fun I => blkW (𝕜 := ℂ) Lblk t₂C τ₁ I.1) (blkOcc Lblk τ₁) γ‖ ≤ _
      rw [poisC_sub (d := n + 1)]
      have h1 := norm_poisC_le (d := n + 1) hd ε hSsub
        ((fun I => blkW (𝕜 := ℂ) Lblk t₁C τ₁ I.1) - (fun I => blkW (𝕜 := ℂ) Lblk t₂C τ₁ I.1))
        (blkOcc Lblk τ₁) γ
      exact h1.trans ((mul_le_mul_of_nonneg_left hW_diff
        (mul_nonneg zero_le_two (poisMax_nonneg hd ε))).trans (le_of_eq (by unfold C_bC_diff; dsimp only; ring)))
    exact ⟨hb1, hb2, hbd⟩


/-- Explicit `(d, ε)`-only constant for `|k3C₁ - k3C₂|`. -/
def C_k3C {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) : ℝ :=
  let Lblk := D0.len d (D0.small hd ε)
  (d : ℝ) ^ Lblk * (64 * (d : ℝ) * (Lblk : ℝ) * C_bC_abs hd ε + C_bC_diff hd ε)

lemma C_k3C_nonneg {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) : 0 ≤ C_k3C hd ε := by
  have := C_bC_abs_nonneg hd ε
  have := C_bC_diff_nonneg hd ε
  unfold C_k3C; dsimp only; positivity

/-- Perturbation of the full route coefficient `k3C` for `ov ∈ {none, some (a, pN n)}` on deep trees. -/
theorem k3C_diff_le (hd : 2 ≤ n + 1) (ε : ℝ) (h : 0 < ε)
    (T₁ T₂ : PTree n) (isReg₁ isReg₂ : Pos n → Bool)
    (ov : Option (Pos n × ℝ)) (hpa : ∀ a pa, ov = some (a, pa) → pa = pN n)
    (σu : Bool) (σ₁ σ₂ : Pos n → Bool) (z : Pos n)
    (hz₁ : z ∈ nodes T₁) (hz₂ : z ∈ nodes T₂)
    (hreg₁ : ∀ k ≤ z.length / D0.len (n + 1) (D0.small hd ε),
      isReg₁ (z.take (k * D0.len (n + 1) (D0.small hd ε))) = true)
    (hreg₂ : ∀ k ≤ z.length / D0.len (n + 1) (D0.small hd ε),
      isReg₂ (z.take (k * D0.len (n + 1) (D0.small hd ε))) = true)
    (hmn₁ : (z.length / D0.len (n + 1) (D0.small hd ε) + 1) * D0.len (n + 1) (D0.small hd ε) +
      ConcreteCA1.L.bblkT (n + 1) (D0.small hd ε) + 1 ≤ T₁.mn)
    (hmn₂ : (z.length / D0.len (n + 1) (D0.small hd ε) + 1) * D0.len (n + 1) (D0.small hd ε) +
      ConcreteCA1.L.bblkT (n + 1) (D0.small hd ε) + 1 ≤ T₂.mn)
    (hσ : ∀ p : Pos n, p.length ≤
      (z.length / D0.len (n + 1) (D0.small hd ε) + 1) * D0.len (n + 1) (D0.small hd ε) →
      σ₁ p = σ₂ p)
    (hnb_or_hit :
      (∃ k < z.length / D0.len (n + 1) (D0.small hd ε),
        ov.map Prod.fst = some (z.take ((k + 1) * D0.len (n + 1) (D0.small hd ε)))) ∨
      ((∀ k < z.length / D0.len (n + 1) (D0.small hd ε),
        ov.map Prod.fst ≠ some (z.take ((k + 1) * D0.len (n + 1) (D0.small hd ε)))) ∧
        ∀ k ≤ z.length / D0.len (n + 1) (D0.small hd ε), ∀ s' : Pos n,
          s'.length = D0.len (n + 1) (D0.small hd ε) →
          NotBelowOv ov (z.take (k * D0.len (n + 1) (D0.small hd ε)) ++ s'))) :
    let Lblk := D0.len (n + 1) (D0.small hd ε)
    let q := z.length / Lblk
    |k3C Lblk T₁ isReg₁ ov σu σ₁ z - k3C Lblk T₂ isReg₂ ov σu σ₂ z| ≤
      C_k3C hd ε * dpow n ((1 - epsZ8 hd ε / 2) * (z.length : ℝ)) *
        ∑ k ∈ range (q + 1), ∑ s' ∈ leaves (PTree.full Lblk : PTree n),
          |tf T₁ σ₁ ov (z.take (k * Lblk) ++ s') - tf T₂ σ₂ ov (z.take (k * Lblk) ++ s')| := by
  classical
  dsimp only
  let Lblk := D0.len (n + 1) (D0.small hd ε)
  let q := z.length / Lblk
  have hL1 : 1 ≤ Lblk := le_trans (by decide : 1 ≤ 8) (le_max_left 8 _)
  have hd2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by linarith only [hd2]
  have hqL : q * Lblk ≤ z.length := Nat.div_mul_le_self z.length Lblk
  have hzq : z.length < q * Lblk + Lblk := by
    have := Nat.lt_div_mul_add (a := z.length) (b := Lblk) (by omega)
    dsimp only [q]; omega
  unfold k3C
  rw [if_pos hz₁, if_pos hz₂]
  rcases hnb_or_hit with hex | ⟨hnohit, hnb⟩
  · -- Case 1: override hit at some `k₀ < q` ⇒ both `expC` are `0`!
    let k0 := Nat.find hex
    have hk0_lt : k0 < q := (Nat.find_spec hex).1
    have hk0_eq : ov.map Prod.fst = some (z.take ((k0 + 1) * Lblk)) := (Nat.find_spec hex).2
    have hno_lt : ∀ k < k0, ov.map Prod.fst ≠ some (z.take ((k + 1) * Lblk)) := fun k hk => by
      have hmin := Nat.find_min hex hk
      push Not at hmin
      exact hmin (hk.trans hk0_lt)
    have hzero : ∀ (T : PTree n) (isReg : Pos n → Bool) (σ : Pos n → Bool),
        (∀ k ≤ q, isReg (z.take (k * Lblk)) = true) →
        expC Lblk T isReg ov σu σ (z.length + 1) [] z = 0 := by
      intro T isReg σ hreg
      have hsp := expC_split_regular (d := n + 1) hd ε T isReg ov σu σ z k0 (z.length + 1) 0
        (Nat.zero_le _) (le_trans (Nat.mul_le_mul_right Lblk hk0_lt.le) hqL)
        (by
          have : k0 ≤ k0 * Lblk := Nat.le_mul_of_pos_right k0 (by omega)
          have : k0 * Lblk ≤ z.length := le_trans (Nat.mul_le_mul_right Lblk hk0_lt.le) hqL
          omega)
        (fun k _ hk => hreg k (hk.le.trans hk0_lt.le))
        (fun k _ hk => hno_lt k hk)
      simp only [zero_mul, List.take_zero, Nat.sub_zero] at hsp
      rw [hsp]
      have hfuel : 1 ≤ z.length + 1 - k0 := by
        have : k0 ≤ k0 * Lblk := Nat.le_mul_of_pos_right k0 (by omega)
        have : k0 * Lblk ≤ z.length := le_trans (Nat.mul_le_mul_right Lblk hk0_lt.le) hqL
        omega
      obtain ⟨f', hf'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z.length + 1 - k0 ≠ 0)
      rw [hf', expC, if_pos (List.take_prefix _ _), if_pos (hreg k0 hk0_lt.le)]
      have htk : (z.take (k0 * Lblk)).length = k0 * Lblk := by
        rw [List.length_take, min_eq_left (le_trans (Nat.mul_le_mul_right Lblk hk0_lt.le) hqL)]
      have hnotlt : ¬ z.length < (z.take (k0 * Lblk)).length + Lblk := by
        rw [htk]
        have : (k0 + 1) * Lblk ≤ q * Lblk := Nat.mul_le_mul_right Lblk hk0_lt
        rw [add_mul, one_mul] at this
        exact not_lt_of_ge (this.trans hqL)
      rw [if_neg hnotlt, htk, show k0 * Lblk + Lblk = (k0 + 1) * Lblk by ring]
      split
      · exact mul_zero _
      next hne => exact (hne hk0_eq).elim
    rw [hzero T₁ isReg₁ σ₁ hreg₁, hzero T₂ isReg₂ σ₂ hreg₂, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg (C_k3C_nonneg hd ε) (dpow_nonneg _ _))
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
  · -- Case 2: no override hit `< q` ⇒ split at `q` into `(∏_{k < q} bA) * bC`
    have hsplit : ∀ (T : PTree n) (isReg : Pos n → Bool) (σ : Pos n → Bool),
        (∀ k ≤ q, isReg (z.take (k * Lblk)) = true) →
        expC Lblk T isReg ov σu σ (z.length + 1) [] z =
          (∏ k ∈ range q, bA Lblk T ov σu σ (z.take (k * Lblk)) ((z.take ((k + 1) * Lblk)).drop (k * Lblk))) *
            bC Lblk T ov σu σ (z.take (q * Lblk)) (z.drop (q * Lblk)) := by
      intro T isReg σ hreg
      have hq_le_z : q ≤ z.length := (Nat.le_mul_of_pos_right q (by omega : 0 < Lblk)).trans hqL
      have hsp := expC_split_regular (d := n + 1) hd ε T isReg ov σu σ z q (z.length + 1) 0
        (Nat.zero_le _) hqL (by omega)
        (fun k _ hk => hreg k hk.le) (fun k _ hk => hnohit k hk)
      simp only [zero_mul, List.take_zero, Nat.sub_zero, Nat.Ico_zero_eq_range] at hsp
      rw [hsp]
      obtain ⟨f', hf'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z.length + 1 - q ≠ 0)
      rw [hf', expC, if_pos (List.take_prefix _ _), if_pos (hreg q le_rfl)]
      have htk : (z.take (q * Lblk)).length = q * Lblk := by rw [List.length_take, min_eq_left hqL]
      rw [htk, if_pos hzq]
    rw [hsplit T₁ isReg₁ σ₁ hreg₁, hsplit T₂ isReg₂ σ₂ hreg₂]
    let f1 : ℕ → ℝ := fun k => bA Lblk T₁ ov σu σ₁ (z.take (k * Lblk)) ((z.take ((k + 1) * Lblk)).drop (k * Lblk))
    let f2 : ℕ → ℝ := fun k => bA Lblk T₂ ov σu σ₂ (z.take (k * Lblk)) ((z.take ((k + 1) * Lblk)).drop (k * Lblk))
    let c1 : ℝ := bC Lblk T₁ ov σu σ₁ (z.take (q * Lblk)) (z.drop (q * Lblk))
    let c2 : ℝ := bC Lblk T₂ ov σu σ₂ (z.take (q * Lblk)) (z.drop (q * Lblk))
    let ρ : ℝ := dpow n ((1 - epsZ8 hd ε / 2) * (Lblk : ℝ))
    let D : ℕ → ℝ := fun k => ∑ s' ∈ leaves (PTree.full Lblk : PTree n),
      |tf T₁ σ₁ ov (z.take (k * Lblk) ++ s') - tf T₂ σ₂ ov (z.take (k * Lblk) ++ s')|
    have hρ0 : 0 ≤ ρ := dpow_nonneg _ _
    have hstep : ∀ k < q, |f1 k| ≤ ρ ∧ |f2 k| ≤ ρ ∧
        |f1 k - f2 k| ≤ 64 * ((n + 1 : ℕ) : ℝ) * (Lblk : ℝ) * ρ * D k := by
      intro k hk
      have hkl : (k + 1) * Lblk ≤ z.length := (Nat.mul_le_mul_right Lblk hk).trans hqL
      have htk : (z.take (k * Lblk)).length = k * Lblk := by
        rw [List.length_take, min_eq_left ((Nat.mul_le_mul_right Lblk hk.le).trans hqL)]
      have hsl : ((z.take ((k + 1) * Lblk)).drop (k * Lblk)).length = Lblk := by
        rw [List.length_drop, List.length_take, min_eq_left hkl, add_mul, one_mul, Nat.add_sub_cancel_left]
      have hkm : k * Lblk + Lblk ≤ (q + 1) * Lblk := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right Lblk (by omega)
      exact bA_abs_and_diff_le hd ε h T₁ T₂ ov hpa σu σ₁ σ₂
        (z.take (k * Lblk)) ((z.take ((k + 1) * Lblk)).drop (k * Lblk)) hsl
        (by rw [htk]; exact (Nat.add_le_add_right (Nat.add_le_add_right hkm _) _).trans hmn₁)
        (by rw [htk]; exact (Nat.add_le_add_right (Nat.add_le_add_right hkm _) _).trans hmn₂)
        (hnb k hk.le)
        (fun p hp => hσ p (by rw [htk] at hp; exact hp.trans hkm))
    have hP1 : |∏ k ∈ range q, f1 k| ≤ ρ ^ q := by
      rw [Finset.abs_prod]
      calc ∏ k ∈ range q, |f1 k| ≤ ∏ _k ∈ range q, ρ :=
            prod_le_prod₀ (fun _ _ => abs_nonneg _) fun k hk => (hstep k (mem_range.mp hk)).1
        _ = ρ ^ q := by rw [prod_const, card_range]
    have hPdiff : |∏ k ∈ range q, f1 k - ∏ k ∈ range q, f2 k| ≤
        64 * ((n + 1 : ℕ) : ℝ) * (Lblk : ℝ) * ρ ^ q * ∑ k ∈ range q, D k := by
      have htele : ∀ m : ℕ, m ≤ q →
          |∏ k ∈ range m, f1 k - ∏ k ∈ range m, f2 k| ≤
            64 * ((n + 1 : ℕ) : ℝ) * (Lblk : ℝ) * ρ ^ m * ∑ k ∈ range m, D k := by
        intro m; induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hm
          rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.sum_range_succ]
          have hsp : (∏ k ∈ range m, f1 k) * f1 m - (∏ k ∈ range m, f2 k) * f2 m =
              (∏ k ∈ range m, f1 k) * (f1 m - f2 m) + (∏ k ∈ range m, f1 k - ∏ k ∈ range m, f2 k) * f2 m := by ring
          rw [hsp]
          have hp1m : |∏ k ∈ range m, f1 k| ≤ ρ ^ m := by
            rw [Finset.abs_prod]
            calc _ ≤ ∏ _k ∈ range m, ρ := prod_le_prod₀ (fun _ _ => abs_nonneg _) fun k hk =>
                  (hstep k (lt_of_lt_of_le (mem_range.mp hk) (Nat.le_of_succ_le hm))).1
              _ = ρ ^ m := by rw [prod_const, card_range]
          obtain ⟨_, hf2m, hdiffm⟩ := hstep m (Nat.lt_of_succ_le hm)
          have hih := ih (Nat.le_of_succ_le hm)
          calc |(∏ k ∈ range m, f1 k) * (f1 m - f2 m) + (∏ k ∈ range m, f1 k - ∏ k ∈ range m, f2 k) * f2 m|
              ≤ |∏ k ∈ range m, f1 k| * |f1 m - f2 m| + |∏ k ∈ range m, f1 k - ∏ k ∈ range m, f2 k| * |f2 m| := by
                rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
            _ ≤ ρ ^ m * (64 * ((n + 1 : ℕ) : ℝ) * (Lblk : ℝ) * ρ * D m) +
                  (64 * ((n + 1 : ℕ) : ℝ) * (Lblk : ℝ) * ρ ^ m * ∑ k ∈ range m, D k) * ρ :=
                add_le_add (mul_le_mul hp1m hdiffm (abs_nonneg _) (pow_nonneg hρ0 _))
                  (mul_le_mul hih hf2m (abs_nonneg _) (by positivity))
            _ = 64 * ((n + 1 : ℕ) : ℝ) * (Lblk : ℝ) * ρ ^ (m + 1) * ((∑ k ∈ range m, D k) + D m) := by
                rw [pow_succ]; ring
      exact htele q le_rfl
    have htkq : (z.take (q * Lblk)).length = q * Lblk := by rw [List.length_take, min_eq_left hqL]
    obtain ⟨_, hc2_abs, hcdiff⟩ := bC_abs_and_diff_le hd ε h T₁ T₂ ov hpa σu σ₁ σ₂
      (z.take (q * Lblk)) (z.drop (q * Lblk))
      (by rw [htkq]; exact (Nat.succ_mul q Lblk) ▸ hmn₁)
      (by rw [htkq]; exact (Nat.succ_mul q Lblk) ▸ hmn₂)
      (hnb q le_rfl)
      (fun p hp => hσ p (by rw [htkq] at hp; exact (Nat.succ_mul q Lblk).symm ▸ hp))
    -- Convert `ρ ^ q ≤ d ^ Lblk * dpow ((1 - epsZ8/2) * z.length)`
    have hρ_shift : ρ ^ q ≤ ((n + 1 : ℕ) : ℝ) ^ Lblk * dpow n ((1 - epsZ8 hd ε / 2) * (z.length : ℝ)) := by
      have hρq : ρ ^ q = dpow n ((1 - epsZ8 hd ε / 2) * ((q * Lblk : ℕ) : ℝ)) := by
        dsimp only [ρ]; unfold dpow
        rw [← Real.rpow_natCast, ← Real.rpow_mul hd0.le]
        congr 1; push_cast; ring
      rw [hρq]
      have hd1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by linarith only [hd2]
      have hlog0 : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) := Real.log_nonneg hd1
      have h1e0 : 0 ≤ 1 - epsZ8 hd ε / 2 := by
        have h1 := epsZ8_le_decRate_half hd ε
        have h2 := beta_le_tiny_log hd ε h
        have hlogp : 0 < Real.log ((n + 1 : ℕ) : ℝ) := ConcreteCA1.L.log_pos_of_two_le hd
        have hdec : decRate hd ε ≤ 1 := by
          unfold decRate; rw [div_le_one (by positivity)]; linarith only [h2, hlogp]
        linarith only [h1, hdec]
      have h1e1 : 1 - epsZ8 hd ε / 2 ≤ 1 := by linarith only [epsZ8_pos hd ε h]
      unfold dpow
      rw [← Real.rpow_natCast ((n + 1 : ℕ) : ℝ) Lblk, ← Real.rpow_add hd0]
      refine Real.rpow_le_rpow_of_exponent_le hd1 ?_
      have hz_le : (z.length : ℝ) ≤ ((q * Lblk : ℕ) : ℝ) + (Lblk : ℝ) := by exact_mod_cast hzq.le
      nlinarith only [hz_le, h1e0, h1e1, Nat.cast_nonneg (α := ℝ) Lblk]
    have hDsum0 : 0 ≤ ∑ k ∈ range (q + 1), D k := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
    have hDq_le : ∑ k ∈ range q, D k ≤ ∑ k ∈ range (q + 1), D k := by
      rw [Finset.sum_range_succ]; linarith only [show 0 ≤ D q from sum_nonneg fun _ _ => abs_nonneg _]
    have hDlast_le : D q ≤ ∑ k ∈ range (q + 1), D k :=
      Finset.single_le_sum (f := D) (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_range.mpr (Nat.lt_succ_self q))
    have hsplit_prod : (∏ k ∈ range q, f1 k) * c1 - (∏ k ∈ range q, f2 k) * c2 =
        (∏ k ∈ range q, f1 k) * (c1 - c2) + (∏ k ∈ range q, f1 k - ∏ k ∈ range q, f2 k) * c2 := by ring
    change |(∏ k ∈ range q, f1 k) * c1 - (∏ k ∈ range q, f2 k) * c2| ≤ _
    rw [hsplit_prod]
    have hT1 : |(∏ k ∈ range q, f1 k) * (c1 - c2)| ≤ ρ ^ q * (C_bC_diff hd ε * ∑ k ∈ range (q + 1), D k) := by
      rw [abs_mul]
      exact mul_le_mul hP1 (hcdiff.trans (mul_le_mul_of_nonneg_left hDlast_le (C_bC_diff_nonneg hd ε)))
        (abs_nonneg _) (pow_nonneg hρ0 _)
    have hT2 : |(∏ k ∈ range q, f1 k - ∏ k ∈ range q, f2 k) * c2| ≤
        (64 * ((n + 1 : ℕ) : ℝ) * (Lblk : ℝ) * ρ ^ q * ∑ k ∈ range (q + 1), D k) * C_bC_abs hd ε := by
      rw [abs_mul]
      exact mul_le_mul (hPdiff.trans (mul_le_mul_of_nonneg_left hDq_le (by positivity)))
        hc2_abs (abs_nonneg _) (by positivity)
    calc |(∏ k ∈ range q, f1 k) * (c1 - c2) + (∏ k ∈ range q, f1 k - ∏ k ∈ range q, f2 k) * c2|
        ≤ |(∏ k ∈ range q, f1 k) * (c1 - c2)| + |(∏ k ∈ range q, f1 k - ∏ k ∈ range q, f2 k) * c2| := abs_add_le _ _
      _ ≤ ρ ^ q * (C_bC_diff hd ε * ∑ k ∈ range (q + 1), D k) +
            (64 * ((n + 1 : ℕ) : ℝ) * (Lblk : ℝ) * ρ ^ q * ∑ k ∈ range (q + 1), D k) * C_bC_abs hd ε :=
          add_le_add hT1 hT2
      _ = ρ ^ q * (64 * ((n + 1 : ℕ) : ℝ) * (Lblk : ℝ) * C_bC_abs hd ε + C_bC_diff hd ε) *
            ∑ k ∈ range (q + 1), D k := by ring
      _ ≤ (((n + 1 : ℕ) : ℝ) ^ Lblk * dpow n ((1 - epsZ8 hd ε / 2) * (z.length : ℝ))) *
            (64 * ((n + 1 : ℕ) : ℝ) * (Lblk : ℝ) * C_bC_abs hd ε + C_bC_diff hd ε) *
            ∑ k ∈ range (q + 1), D k :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hρ_shift
              (add_nonneg (mul_nonneg (by positivity) (C_bC_abs_nonneg hd ε)) (C_bC_diff_nonneg hd ε)))
            hDsum0
      _ = C_k3C hd ε * dpow n ((1 - epsZ8 hd ε / 2) * (z.length : ℝ)) * ∑ k ∈ range (q + 1), D k := by
          unfold C_k3C; dsimp only; ring

end RoutePerturb

/-! ## 2. Arm uniqueness and deep-tree `unitOutput` reduction -/

section DeepOutput

variable {n m : ℕ}

lemma arm_length_eq (x : Instc (n + 1)) (D : D8.SlotD x.V (n + 1)) (z : Pos n) (leg : List ℕ)
    (harm : D8.arm x D z = some leg) : z.length + 2 = leg.length := by
  exact (altAgyR2.arm_length_eq x D harm).symm

private lemma mapOpt_some_u1 {α : Type} :
    ∀ {l : List (Option α)} {vs : List α}, l.mapM id = some vs → vs.map some = l
  | [], vs, h => by simp at h; subst h; rfl
  | none :: _, _, h => by simp at h
  | some a :: _, _, h => by
      simp only [List.mapM_cons, id_eq, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
        Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨ws, hws, rfl⟩ := h
      simp [mapOpt_some_u1 hws]

private lemma mapOpt_total_u1 {α : Type} :
    ∀ (l : List (Option α)), (∀ v ∈ l, v.isSome) → ∃ vs, l.mapM id = some vs
  | [], _ => ⟨[], rfl⟩
  | none :: _, h => by have := h none (List.mem_cons_self); contradiction
  | some a :: l, h => by
      obtain ⟨vs, hvs⟩ := mapOpt_total_u1 l (fun v hv => h v (List.mem_cons_of_mem _ hv))
      exact ⟨a :: vs, by simp [List.mapM_cons, hvs]⟩

private lemma arm_total_u1 (x : Instc (n + 1)) (D : D8.SlotD x.V (n + 1)) (z : Pos n)
    (h : (CompT11.layLab D.c z).isSome) : ∃ vs, D8.arm x D z = some vs := by
  have ht : ∀ v ∈ (List.range (z.length + 1)).map (fun k => CompT11.layLab D.c (z.take k)), v.isSome := by
    intro v hv
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hv
    unfold CompT11.layLab at h ⊢
    rw [← List.take_append_drop k z, wordOf_append] at h
    cases he : CompT11.wordOf D.c [] (z.take k) <;> simp [he] at h ⊢
  obtain ⟨vs, hvs⟩ := mapOpt_total_u1 _ ht
  unfold D8.arm SCShort.armOf
  dsimp only
  rw [hvs]
  exact ⟨_, rfl⟩

lemma arm_layLab_eq (x : Instc (n + 1)) (D : D8.SlotD x.V (n + 1)) (z : Pos n) (leg : List ℕ)
    (harm : D8.arm x D z = some leg) :
    ∃ v : x.V, CompT11.layLab D.c z = some v ∧ leg.getLast? = some (ConcreteC.vEnc v) := by
  unfold D8.arm SCShort.armOf at harm
  dsimp only at harm
  cases hm : ((List.range (z.length + 1)).map fun k => CompT11.layLab D.c (z.take k)).mapM id with
  | none => simp [hm] at harm
  | some vs =>
    simp only [hm, Option.map_some, Option.some.injEq] at harm
    have hLlast : (vs.map some).getLast? = some (CompT11.layLab D.c z) := by
      rw [mapOpt_some_u1 hm, List.range_succ, List.map_append, List.map_singleton,
        List.getLast?_concat, List.take_length]
    rw [List.getLast?_map] at hLlast
    obtain ⟨v, hv, he⟩ := Option.map_eq_some_iff.mp hLlast
    exact ⟨v, he.symm, by rw [← harm, List.map_cons, List.getLast?_cons, List.getLast?_map, hv]; rfl⟩

lemma arm_unique_of_isCut (x : Instc (n + 1)) (D : D8.SlotD x.V (n + 1)) (u : x.V)
    {pre : Option x.V} (hcut : IsCut x.P.GS (n + 1) u pre D.c) (leg : List ℕ) {z₁ z₂ : Pos n}
    (hz₁ : z₁ ∈ nodes (D8.T0D D)) (hz₂ : z₂ ∈ nodes (D8.T0D D))
    (h₁ : D8.arm x D z₁ = some leg) (h₂ : D8.arm x D z₂ = some leg) : z₁ = z₂ := by
  obtain ⟨v₁, hlab₁, hlast₁⟩ := arm_layLab_eq x D z₁ leg h₁
  obtain ⟨v₂, hlab₂, hlast₂⟩ := arm_layLab_eq x D z₂ leg h₂
  have hv_enc : ConcreteC.vEnc v₁ = ConcreteC.vEnc v₂ := Option.some.inj (hlast₁.symm.trans hlast₂)
  have hv_eq : v₁ = v₂ := by
    have := congrArg (ConcreteC.vDec x.P) hv_enc
    rwa [ConcreteC.vDec_vEnc, ConcreteC.vDec_vEnc] at this
  subst hv_eq
  obtain ⟨w₁, hw₁S, hw₁, _, hy₁⟩ := wordOf_some_of_mem_nodes D.c hz₁
  obtain ⟨w₂, hw₂S, hw₂, _, hy₂⟩ := wordOf_some_of_mem_nodes D.c hz₂
  have h1 : D.c.lab w₁ = v₁ := Option.some.inj (hy₁.symm.trans hlab₁)
  have h2 : D.c.lab w₂ = v₁ := Option.some.inj (hy₂.symm.trans hlab₂)
  have hw_eq : w₁ = w₂ := hcut.inj hw₁S hw₂S (h1.trans h2.symm)
  exact wordOf_inj z₁ z₂ [] w₁ hw₁ (hw_eq.symm ▸ hw₂)

lemma unitOutput_eq_empty_pins_of_deep (hd : 2 ≤ n + 1) (Q : Quadrature (n + 1) m)
    (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc (n + 1)) (η : D6.Sample (plan hd Q ε h) p x)
    (r_row : RowD) (D : D8.SlotD x.V (n + 1)) (z : Pos n) (pm : D8.Dart x → Bool)
    (R : (D8.Dart x → Bool) → ℂ) {depth : ℕ}
    (hmn : depth + 1 ≤ (D8.T0D D).mn) (hz : z.length < depth)
    (hlegs : ∀ leg ∈ r_row.legs, leg.length - 2 ≤ depth) :
    let L₀ := plan hd Q ε h
    let K₀ := D6.Grid L₀ p x
    let pins := D8.terminals x K₀ D none
    unitOutput L₀ p x η r_row D pins z pm R = unitOutput L₀ p x η r_row D ∅ z pm R := by
  dsimp only
  let L₀ := plan hd Q ε h
  let K₀ := D6.Grid L₀ p x
  let pins := D8.terminals x K₀ D none
  have hpin_len : ∀ γ ∈ pins, depth + 1 ≤ γ.length := fun γ hγ => by
    have hlf : γ ∈ leaves (D8.T0D D) := (mem_filter.mp hγ).1
    exact hmn.trans (mn_le_leaf_length (D8.T0D D) γ hlf)
  have hT_empty : (pins.filter fun γ => γ ≠ [] ∧ γ.dropLast = z) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro γ hγ ⟨_, hdl⟩
    have h1 := hpin_len γ hγ
    have h2 : γ.dropLast.length = z.length := congrArg List.length hdl
    rw [List.length_dropLast] at h2
    omega
  have hno_rem : ¬ ∃ γ ∈ pins, D8.occEdgeD D γ = D4.undart x (r_row.matIO.getD (0, 0)).2 ∧
      D8.arm x D γ = r_row.legs[1]? := by
    rintro ⟨γ, hγ, _, harm⟩
    cases hl1 : r_row.legs[1]? with
    | none =>
      obtain ⟨vs, hvs⟩ := arm_total_u1 x D γ (mem_filter.mp hγ).2
      rw [hl1, hvs] at harm
      contradiction
    | some leg =>
      rw [hl1] at harm
      have hlen := arm_length_eq x D γ leg harm
      have hmem : leg ∈ r_row.legs := List.mem_of_getElem? hl1
      have hle := hlegs leg hmem
      have hpin := hpin_len γ hγ
      omega
  change unitOutput L₀ p x η r_row D pins z pm R = unitOutput L₀ p x η r_row D ∅ z pm R
  simp only [unitOutput, Finset.filter_empty, hno_rem, Finset.notMem_empty, false_and,
    exists_false, ↓reduceIte]
  erw [hT_empty]

lemma unitOutput_slot_congr_empty_pins (hd : 2 ≤ n + 1) (Q : Quadrature (n + 1) m)
    (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc (n + 1)) (η : D6.Sample (plan hd Q ε h) p x)
    (r_row : RowD) (D₁ D₂ : D8.SlotD x.V (n + 1)) (z : Pos n) (pm : D8.Dart x → Bool)
    (R : (D8.Dart x → Bool) → ℂ) (hzv : D8.zVD D₁ z = D8.zVD D₂ z) :
    unitOutput (plan hd Q ε h) p x η r_row D₁ ∅ z pm R =
      unitOutput (plan hd Q ε h) p x η r_row D₂ ∅ z pm R := by
  unfold unitOutput
  dsimp only
  simp only [Finset.filter_empty, Finset.image_empty, hzv, Finset.notMem_empty, false_and, exists_false,
    ↓reduceIte]

end DeepOutput

/-! ## 3. Main `(U1)` Theorem (`u1_diff_bound`) -/

section U1Chain
variable {n : ℕ}
open SC.Phi.K4

private lemma below_zero (T : PTree n) (a : Pos n) (i : Fin (n+1)) (s : Pos n) :
    (cutAt T a).sub (a ++ i :: s) = none := by
  induction a generalizing T with
  | nil => simp [cutAt, PTree.sub]
  | cons j a ih =>
    cases T with
    | leaf => simp [cutAt, PTree.sub]
    | node c => simp [cutAt, PTree.sub, ih]

private lemma u1_sites_override (hd : 2 ≤ n+1) (ε : ℝ) (h : 0 < ε)
    (T₁ T₂ : PTree n) (σ₁ σ₂ : Pos n → Bool)
    (J : ℕ → Fin (n+1)) (l reach : ℕ) (hl : l ≤ reach)
    (hmn₁ : l + ConcreteCA1.L.bblkT (n+1) (D0.small hd ε) + 1 ≤ T₁.mn)
    (hmn₂ : l + ConcreteCA1.L.bblkT (n+1) (D0.small hd ε) + 1 ≤ T₂.mn)
    (Δ : ℝ) (hs : ∀ U : Finset (Pos n), (∀ y ∈ U, y.length ≤ reach) →
      ∑ y ∈ U, |tv T₁ σ₁ y - tv T₂ σ₂ y| ≤ Δ)
    (U : Finset (Pos n)) (hU : ∀ y ∈ U, y.length ≤ reach) :
    let ov := some (chainPath J l, pN n)
    ∑ y ∈ U, |tf T₁ σ₁ ov y - tf T₂ σ₂ ov y| ≤ 3 * Δ := by
  classical
  let a := chainPath J l
  let f := fun y : Pos n => |tvO T₁ σ₁ a (pN n) y - tvO T₂ σ₂ a (pN n) y|
  have hlo : ∑ y ∈ U.filter (fun y => ¬ y <+: a), f y ≤ Δ := by
    refine (sum_le_sum ?_).trans (hs _ (fun y hy => hU y (mem_filter.mp hy).1))
    intro y hy
    have hp := (mem_filter.mp hy).2
    unfold f
    by_cases ha : a <+: y
    · obtain ⟨s, rfl⟩ := ha
      cases s with
      | nil => exact (hp (by simp)).elim
      | cons i s =>
        simp only [tvO, Bridge.occ, below_zero, sub_self, abs_zero]
        exact abs_nonneg _
    rw [tvO_eq_tv_of_not_prefix _ _ _ _ _ hp ha, tvO_eq_tv_of_not_prefix _ _ _ _ _ hp ha]
  have hhi : ∑ y ∈ U.filter (fun y => y <+: a), f y ≤ 2 * Δ := by
    have hi : (U.filter (fun y => y <+: a)) ⊆ (range (l + 1)).image (chainPath J) := by
      intro y hy
      have hp := (mem_filter.mp hy).2
      have hk : y.length ≤ l := by simpa [a, chainPath] using hp.length_le
      exact mem_image.mpr ⟨y.length, mem_range.mpr (Nat.lt_succ_of_le hk),
        (chainPath_take_eq hk).symm.trans (List.prefix_iff_eq_take.mp hp).symm⟩
    refine (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => abs_nonneg _)).trans ?_
    rw [Finset.sum_image (fun j _ k _ he => by simpa [chainPath] using congrArg List.length he)]
    apply (sum_tvO_diff_chain_le hd ε h T₁ T₂ σ₁ σ₂ J l hmn₁ hmn₂).trans
    apply mul_le_mul_of_nonneg_left _ zero_le_two
    let U' := (range l).biUnion (fun j => (univ.erase (J j)).image fun t => chainPath J j ++ [t])
    have hU' : ∀ y ∈ U', y.length ≤ reach := by
      intro y hy
      obtain ⟨j, hj, hj'⟩ := mem_biUnion.mp hy
      obtain ⟨t, _, rfl⟩ := mem_image.mp hj'
      simp only [List.length_append, List.length_singleton, chainPath, List.length_map, List.length_range]
      exact Nat.le_trans (mem_range.mp hj) hl
    have hdisj : Set.PairwiseDisjoint (range l : Set ℕ)
        (fun j => (univ.erase (J j)).image fun t => chainPath J j ++ [t]) := by
      intro j _ k _ hne
      apply Finset.disjoint_left.mpr
      intro y hy hy'
      obtain ⟨t, _, rfl⟩ := mem_image.mp hy
      obtain ⟨u, _, he⟩ := mem_image.mp hy'
      exact hne (by simpa [chainPath] using congrArg List.length he.symm)
    have hh := hs U' hU'
    unfold U' at hh
    rw [Finset.sum_biUnion hdisj] at hh
    refine le_trans (le_of_eq ?_) hh
    refine sum_congr rfl fun j _ => ?_
    rw [Finset.sum_image (fun i _ k _ he => (List.cons.inj (List.append_cancel_left he)).1)]
  change ∑ y ∈ U, f y ≤ _
  rw [← sum_filter_add_sum_filter_not U (fun y => y <+: a) f]
  linarith only [hlo, hhi]

private lemma u1_shell_sum (L q : ℕ) (hL : 1 ≤ L) (z : Pos n) (hqL : q*L ≤ z.length)
    (reach : ℕ) (hr : (q+1)*L ≤ reach) (f : Pos n → ℝ) (Δ : ℝ)
    (hs : ∀ U : Finset (Pos n), (∀ y ∈ U, y.length ≤ reach) → ∑ y ∈ U, f y ≤ Δ) :
    ∑ k ∈ range (q+1), ∑ s ∈ leaves (PTree.full L : PTree n), f (z.take (k*L) ++ s) ≤ Δ := by
  let S := fun k => (leaves (PTree.full L : PTree n)).image (fun s => z.take (k*L) ++ s)
  have hlen (k) (hk : k ∈ range (q+1)) (y) (hy : y ∈ S k) : y.length = (k+1)*L := by
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hy
    have hkl := (Nat.mul_le_mul_right L (Nat.lt_succ_iff.mp (mem_range.mp hk))).trans hqL
    rw [List.length_append, List.length_take, min_eq_left hkl,
      (SC.Proj.mem_leaves_full L s).mp hs, add_mul, one_mul]
  have hdisj : Set.PairwiseDisjoint (range (q+1) : Set ℕ) S := by
    intro j hj k hk hne
    apply Finset.disjoint_left.mpr
    intro y hy hy'
    have heq := (hlen j hj y hy).symm.trans (hlen k hk y hy')
    exact hne (Nat.succ.inj (Nat.eq_of_mul_eq_mul_right hL heq))
  have hh := hs ((range (q+1)).biUnion S) (by
    intro y hy
    obtain ⟨k, hk, hy⟩ := mem_biUnion.mp hy
    rw [hlen k hk y hy]
    exact (Nat.mul_le_mul_right L (mem_range.mp hk)).trans hr)
  rw [Finset.sum_biUnion hdisj] at hh
  refine le_trans (le_of_eq ?_) hh
  refine sum_congr rfl fun k _ => ?_
  unfold S
  rw [Finset.sum_image (fun _ _ _ _ he => List.append_cancel_left he)]

private lemma k3_shell_u1 {n : ℕ} (hd : 2 ≤ n+1) (ε : ℝ) (h : 0 < ε)
    (T₁ T₂ : PTree n) (isReg₁ isReg₂ : Pos n → Bool) (σu : Bool) (σ₁ σ₂ : Pos n → Bool) (z : Pos n)
    (reach : ℕ) (Δ : ℝ)
    (hs : ∀ U : Finset (Pos n), (∀ y ∈ U, y.length ≤ reach) →
      ∑ y ∈ U, |tv T₁ σ₁ y - tv T₂ σ₂ y| ≤ Δ)
    (hmn₁ : reach + ConcreteCA1.L.bblkT (n+1) (D0.small hd ε) + 1 ≤ T₁.mn)
    (hmn₂ : reach + ConcreteCA1.L.bblkT (n+1) (D0.small hd ε) + 1 ≤ T₂.mn)
    (hag : ∀ y : Pos n, y.length ≤ reach → σ₁ y = σ₂ y)
    (ov : Option (Pos n × ℝ)) :
    let L := D0.len (n+1) (D0.small hd ε)
    let q := z.length / L
    z.length + L ≤ reach →
    (∀ k ≤ q, isReg₁ (z.take (k * L)) = true) →
    (∀ k ≤ q, isReg₂ (z.take (k * L)) = true) →
    (∀ a pa, ov = some (a,pa) → pa = pN n ∧ ∃ (J : ℕ → Fin (n+1)) (m : ℕ),
      1 ≤ m ∧ m * L ≤ reach ∧ a = SC.Phi.K4.chainPath J (m * L)) →
    |k3C L T₁ isReg₁ ov σu σ₁ z - k3C L T₂ isReg₂ ov σu σ₂ z| ≤
      3 * C_k3C hd ε * dpow n ((1 - epsZ8 hd ε / 2) * z.length) * Δ := by
  classical
  intro L q hz hreg₁ hreg₂ hov
  have hL : 1 ≤ L := le_trans (by decide : 1 ≤ 8) (le_max_left 8 _)
  have hqL : q * L ≤ z.length := Nat.div_mul_le_self _ _
  have hr : (q + 1) * L ≤ reach := by rw [Nat.succ_mul]; omega
  have h1 : z ∈ nodes T₁ := mem_nodes_of_lt_mn T₁ z (by omega)
  have h2 : z ∈ nodes T₂ := mem_nodes_of_lt_mn T₂ z (by omega)
  have hk := k3C_diff_le hd ε h T₁ T₂ isReg₁ isReg₂ ov (fun a pa e => (hov a pa e).1)
    σu σ₁ σ₂ z h1 h2 hreg₁ hreg₂
    ((Nat.add_le_add_right (Nat.add_le_add_right hr _) _).trans hmn₁)
    ((Nat.add_le_add_right (Nat.add_le_add_right hr _) _).trans hmn₂)
    (fun y hy => hag y (hy.trans hr))
  have hk' : |k3C L T₁ isReg₁ ov σu σ₁ z - k3C L T₂ isReg₂ ov σu σ₂ z| ≤
      C_k3C hd ε * dpow n ((1 - epsZ8 hd ε / 2) * z.length) *
        ∑ k ∈ range (q+1), ∑ s ∈ leaves (PTree.full L : PTree n),
          |tf T₁ σ₁ ov (z.take (k * L) ++ s) - tf T₂ σ₂ ov (z.take (k * L) ++ s)| := by
    apply hk
    by_cases he : ∃ k < q, ov.map Prod.fst = some (z.take ((k+1) * L))
    · exact Or.inl he
    refine Or.inr ⟨fun k hk hhit => he ⟨k,hk,hhit⟩, ?_⟩
    intro k hkl s hs' a pa heq
    change s.length = L at hs'
    obtain ⟨_, J, m, hm, _, ha⟩ := hov a pa heq
    rintro ⟨hp, hne⟩
    have hlen : a.length = m * L := by simp [ha, SC.Phi.K4.chainPath]
    have hpre : (z.take (k*L)).length = k*L := by
      rw [List.length_take, min_eq_left ((Nat.mul_le_mul_right L hkl).trans hqL)]
    have hlt : a.length < (z.take (k*L) ++ s).length := by
      refine lt_of_le_of_ne hp.length_le (fun hh => hne ?_)
      have := List.prefix_iff_eq_take.mp hp
      rwa [hh, List.take_length] at this
    have hmk : m ≤ k := by
      by_contra! hgt
      have hle : (k + 1) * L ≤ m * L := Nat.mul_le_mul_right L hgt
      rw [Nat.succ_mul] at hle
      rw [List.length_append, hpre, hs'] at hlt
      omega
    have htk := List.prefix_iff_eq_take.mp hp
    have hml := Nat.mul_le_mul_right L hmk
    rw [hlen, List.take_append_of_le_length (by rw [hpre]; exact hml),
      List.take_take, min_eq_left hml] at htk
    apply he
    refine ⟨m-1, lt_of_lt_of_le (show m - 1 < m by omega) (hmk.trans hkl), ?_⟩
    rw [heq, show m - 1 + 1 = m by omega]
    exact congrArg some htk
  have hd0 : 0 ≤ Δ := by simpa using hs ∅ (by simp)
  have hs' : ∀ U : Finset (Pos n), (∀ y ∈ U, y.length ≤ reach) →
      ∑ y ∈ U, |tf T₁ σ₁ ov y - tf T₂ σ₂ ov y| ≤ 3 * Δ := by
    cases ov with
    | none =>
      exact fun U hU => (hs U hU).trans (by linarith only [hd0])
    | some ov =>
      obtain ⟨a, pa⟩ := ov
      obtain ⟨rfl, J, m, _, hmr, rfl⟩ := hov a pa rfl
      exact u1_sites_override hd ε h T₁ T₂ σ₁ σ₂ J (m * L) reach hmr
        ((Nat.add_le_add_right (Nat.add_le_add_right hmr _) _).trans hmn₁)
        ((Nat.add_le_add_right (Nat.add_le_add_right hmr _) _).trans hmn₂) Δ hs
  have hh := u1_shell_sum L q hL z hqL reach hr
    (fun y => |tf T₁ σ₁ ov y - tf T₂ σ₂ ov y|) (3 * Δ) hs'
  refine hk'.trans ((mul_le_mul_of_nonneg_left hh
    (mul_nonneg (C_k3C_nonneg hd ε) (dpow_nonneg _ _))).trans ?_)
  apply le_of_eq
  ring

end U1Chain

private lemma u1_endpoint {d : ℕ} (x : Instc d) (w : Word d x.t) (r : RowD)
    (K₁ K₂ : Option ℕ → ℂ) (g : ℕ) (halt : ∀ k b, r.alt = some (k,b) → k ≤ g)
    (B : ℝ) (hf : ∀ s, (∀ k, s = some k → k ≤ g) → ‖K₁ s - K₂ s‖ ≤ B) :
    ‖D8.endpoint x w r K₁ - D8.endpoint x w r K₂‖ ≤ B + B := by
  have h0 := hf none (by simp)
  have hB := (norm_nonneg _).trans h0
  unfold D8.endpoint
  cases he : r.alt with
  | none => exact h0.trans (le_add_of_nonneg_right hB)
  | some p =>
    obtain ⟨k,b⟩ := p
    have hk := hf (some k) (by intro a h; cases h; exact halt _ _ he)
    have hx : ‖(K₁ (some k) - K₁ none) - (K₂ (some k) - K₂ none)‖ ≤ B + B := by
      rw [show (K₁ (some k) - K₁ none) - (K₂ (some k) - K₂ none) =
        (K₁ (some k) - K₂ (some k)) - (K₁ none - K₂ none) by ring]
      exact (norm_sub_le _ _).trans (add_le_add hk h0)
    by_cases hs : D8.successor x w r
    · cases b
      · simp only [hs, ↓reduceIte, Bool.false_eq_true, neg_sub_neg, norm_sub_rev (K₂ (some k) - K₂ none)]
        exact hx
      · simpa only [hs, ↓reduceIte] using hx
    · simp only [hs, Bool.false_eq_true, ↓reduceIte, sub_self, norm_zero]; exact add_nonneg hB hB

private lemma u1_tr_eq {n : ℕ} (σu : Bool) (σ₁ σ₂ : Pos n → Bool) (z : Pos n)
    {D : ℕ} (hz : z.length + 1 ≤ D)
    (hσ : ∀ q : Pos n, q.length ≤ D → σ₁ q = σ₂ q) :
    trD σu σ₂ z = trD σu σ₁ z := by
  unfold trD sp parS
  rw [← hσ z (by omega), ← hσ z.dropLast (by rw [List.length_dropLast]; omega)]
  congr 2
  refine prod_congr rfl fun j _ => ?_
  rw [← hσ (z ++ [j]) (by simp; omega)]

private lemma u1_output_le {n m : ℕ} (hd : 2 ≤ n + 1) (Q : Quadrature (n + 1) m)
    (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc (n+1)) (η : D6.Sample (plan hd Q ε h) p x)
    (r : RowD) (D₁ D₂ : D8.SlotD x.V (n + 1)) (z : Pos n) (pm : D8.Dart x → Bool)
    (R₁ R₂ : (D8.Dart x → Bool) → ℂ) {depth : ℕ}
    (hmn₁ : depth + 1 ≤ (D8.T0D D₁).mn)
    (hmn₂ : depth + 1 ≤ (D8.T0D D₂).mn)
    (hz : z.length < depth) (hlegs : ∀ leg ∈ r.legs, leg.length - 2 ≤ depth)
    (hzv : D8.zVD D₁ z = D8.zVD D₂ z) :
    let L := plan hd Q ε h
    let K := D6.Grid L p x
    ‖unitOutput L p x η r D₁ (D8.terminals x K D₁ none) z pm R₁ -
      unitOutput L p x η r D₂ (D8.terminals x K D₂ none) z pm R₂‖ ≤
      outputConst (n+1) * ‖R₁ pm - R₂ pm‖ := by
  dsimp only
  rw [unitOutput_eq_empty_pins_of_deep hd Q ε h p x η r D₁ z pm R₁ hmn₁ hz hlegs,
    unitOutput_eq_empty_pins_of_deep hd Q ε h p x η r D₂ z pm R₂ hmn₂ hz hlegs,
    unitOutput_slot_congr_empty_pins hd Q ε h p x η r D₂ D₁ z pm R₂ hzv.symm, unitOutput_sub]
  let R : (D8.Dart x → Bool) → ℂ := fun _ => R₁ pm - R₂ pm
  have hr : unitOutput (plan hd Q ε h) p x η r D₁ ∅ z pm (fun s => R₁ s - R₂ s) =
      unitOutput (plan hd Q ε h) p x η r D₁ ∅ z pm R := by
    simp only [unitOutput, Finset.notMem_empty, false_and, exists_false, ↓reduceIte, R]
  rw [hr]
  exact unitOutput_norm_le hd Q ε h p x η r D₁ ∅ z pm R (norm_nonneg _) (fun _ => le_rfl)

section U1Main

/-- Explicit `(d, ε, h)`-only constant for the `(U1)` `.phys`/`.aux`/`.mat` difference bound. -/
def C_u1 {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (_h : 0 < ε) : ℝ :=
  outputConst d * 2 * (6 * C_k3C hd ε)

lemma C_u1_nonneg {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε) : 0 ≤ C_u1 hd ε h := by
  have := outputConst_nonneg d
  have := C_k3C_nonneg hd ε
  unfold C_u1; positivity

private lemma la_le_g' {L Bbuf g : ℕ} (hL : 1 ≤ L) {ω : ℝ} (hω : 0 ≤ ω) :
    la L (lamK ω g Bbuf) ≤ g := by
  by_cases hlam : 1 ≤ lamK ω g Bbuf
  · have hspec := (Probe2Layout.la_spec hL hlam).1
    unfold lamK at hspec
    have h1 : (1 - ω) * (g : ℝ) ≤ (g : ℝ) := by nlinarith only [hω, Nat.cast_nonneg (α := ℝ) g]
    have h2 : (la L (lamK ω g Bbuf) : ℝ) ≤ (g : ℝ) := by
      unfold lamK; linarith only [hspec, h1, Nat.cast_nonneg (α := ℝ) Bbuf]
    exact_mod_cast h2
  · have hzero : ⌊(lamK ω g Bbuf - 1) / (L : ℝ)⌋₊ = 0 :=
      Nat.floor_eq_zero.mpr (by
        have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
        exact (div_lt_one hL0).mpr (by linarith only [hlam, hL0]))
    unfold la; rw [hzero, mul_zero]; exact Nat.zero_le g

private lemma abs_trD_le_two {n : ℕ} (hd : 2 ≤ n + 1) (σu : Bool) (σ : Pos n → Bool) (z : Pos n) :
    |trD σu σ z| ≤ 2 := by
  unfold trD sp betaC
  have hlam : 0 < lamc (n + 1) := lamc_pos hd
  have hβ0 : 0 ≤ lamc (n + 1) / (1 + lamc (n + 1)) := by positivity
  have hβ1 : lamc (n + 1) / (1 + lamc (n + 1)) ≤ 1 := by rw [div_le_one (by linarith only [hlam])]; linarith only [hlam]
  have hbv : ∀ b : Bool, 0 ≤ SC.Proj.bv b ∧ SC.Proj.bv b ≤ 1 := fun b => by cases b <;> simp [SC.Proj.bv]
  have hprod0 : 0 ≤ ∏ i : Fin (n + 1), (1 - SC.Proj.bv (σ (z ++ [i]))) :=
    prod_nonneg fun i _ => by linarith only [(hbv (σ (z ++ [i]))).2]
  have hprod1 : ∏ i : Fin (n + 1), (1 - SC.Proj.bv (σ (z ++ [i]))) ≤ 1 :=
    prod_le_one₀ (fun i _ => by linarith only [(hbv (σ (z ++ [i]))).2])
      (fun i _ => by linarith only [(hbv (σ (z ++ [i]))).1])
  have hterm0 : 0 ≤ lamc (n + 1) / (1 + lamc (n + 1)) * (1 - SC.Proj.bv (parS σu σ z)) *
      ∏ i : Fin (n + 1), (1 - SC.Proj.bv (σ (z ++ [i]))) :=
    mul_nonneg (mul_nonneg hβ0 (by linarith only [(hbv (parS σu σ z)).2])) hprod0
  have hterm1 : lamc (n + 1) / (1 + lamc (n + 1)) * (1 - SC.Proj.bv (parS σu σ z)) *
      ∏ i : Fin (n + 1), (1 - SC.Proj.bv (σ (z ++ [i]))) ≤ 1 := by
    have h1 : lamc (n + 1) / (1 + lamc (n + 1)) * (1 - SC.Proj.bv (parS σu σ z)) ≤ 1 := by
      nlinarith only [hβ0, hβ1, (hbv (parS σu σ z)).1, (hbv (parS σu σ z)).2]
    nlinarith only [h1, hprod0, hprod1, hβ0, (hbv (parS σu σ z)).2]
  rw [abs_le]
  constructor <;> linarith only [(hbv (σ z)).1, (hbv (σ z)).2, hterm0, hterm1]

private lemma z4_u1 {n : ℕ} {V : Type} (hd : 2 ≤ n+1) (ε : ℝ) (h : 0 < ε)
    (D₁ D₂ : D8.SlotD V (n+1)) (st₁ st₂ : Pos n → Bool) (σu : Bool)
    (σ₁ σ₂ : Pos n → Bool) (z : Pos n) (reach : ℕ) (Δ : ℝ)
    (ω : ℝ) (hω : 0 ≤ ω) (Bbuf : ℕ) (g₀ : Option ℕ)
    (hg : ∀ g, g₀ = some g → g ≤ reach)
    (hs : ∀ U : Finset (Pos n), (∀ y ∈ U, y.length ≤ reach) →
      ∑ y ∈ U, |tv (promAt (D8.T0D D₁) st₁) σ₁ y - tv (promAt (D8.T0D D₂) st₂) σ₂ y| ≤ Δ)
    (hag : ∀ y : Pos n, y.length ≤ reach → σ₁ y = σ₂ y)
    (hchain : ∀ l ≤ reach, SC.Phi.K4.chainPath D₁.J l = SC.Phi.K4.chainPath D₂.J l) :
    let Lblk := D0.len (n+1) (D0.small hd ε)
    let bblk := ConcreteCA1.L.bblkT (n+1) (D0.small hd ε)
    z.length + Lblk ≤ reach →
    reach + Lblk + bblk + 5 ≤ (D8.T0D D₁).mn →
    reach + Lblk + bblk + 5 ≤ (D8.T0D D₂).mn →
    ‖z4KOrig Lblk bblk Bbuf ω g₀ (D8.T0D D₁) D₁.J st₁ σu σ₁ z -
      z4KOrig Lblk bblk Bbuf ω g₀ (D8.T0D D₂) D₂.J st₂ σu σ₂ z‖ ≤
      3 * C_k3C hd ε * dpow n ((1 - epsZ8 hd ε / 2) * z.length) * Δ := by
  classical
  intro Lblk bblk hz hmn₁ hmn₂
  have hL1 : 1 ≤ Lblk := le_trans (by decide : 1 ≤ 8) (le_max_left 8 _)
  have hreg (D : D8.SlotD V (n+1)) (hmn : reach + Lblk + bblk + 5 ≤ (D8.T0D D).mn)
      (k : ℕ) (hk : k ≤ z.length / Lblk) :
      isRegOf Lblk bblk (D8.T0D D) (fun _ => false) (z.take (k*Lblk)) = true := by
    have hkl := (Nat.le_div_iff_mul_le (by omega : 0 < Lblk)).mp hk
    apply isRegOf_false_of_le_mn hL1
    · rw [List.length_take, min_eq_left hkl]
      exact dvd_mul_left _ _
    · rw [List.length_take, min_eq_left hkl]; omega
  have hm (D : D8.SlotD V (n+1)) (st : Pos n → Bool)
      (hmn : reach + Lblk + bblk + 5 ≤ (D8.T0D D).mn) :
      reach + bblk + 1 ≤ (promAt (D8.T0D D) st).mn := by
    refine le_trans ?_ (promAt_mn_ge _ _)
    omega
  have hk (ov : Option (Pos n × ℝ)) := k3_shell_u1 hd ε h
    (promAt (D8.T0D D₁) st₁) (promAt (D8.T0D D₂) st₂)
    (isRegOf Lblk bblk (D8.T0D D₁) (fun _ => false))
    (isRegOf Lblk bblk (D8.T0D D₂) (fun _ => false))
    σu σ₁ σ₂ z reach Δ hs (hm D₁ st₁ hmn₁) (hm D₂ st₂ hmn₂) hag ov hz
    (hreg D₁ hmn₁) (hreg D₂ hmn₂)
  cases g₀ with
  | none =>
    simp only [z4KOrig, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hk none (fun a pa he => by cases he)
  | some g =>
    have hla_le : la Lblk (lamK ω g Bbuf) ≤ g := la_le_g' hL1 hω
    have hg' := hg g rfl
    have hcase_eq : ∀ (D0 : D8.SlotD V (n + 1)), reach + Lblk + bblk + 5 ≤ (D8.T0D D0).mn →
        SC.Phi.K4.k4case2 Lblk bblk Bbuf ω g (D8.T0D D0) D0.J (fun _ => False) =
          if la Lblk (lamK ω g Bbuf) = 0 then .a else .c := by
      intro D0 hmn0
      unfold SC.Phi.K4.k4case2
      dsimp only
      by_cases hl0 : la Lblk (lamK ω g Bbuf) = 0
      · rw [if_pos hl0, if_pos hl0]
      · rw [if_neg hl0, if_neg hl0]
        have hnot_b : ¬ ((∃ k ≤ la Lblk (lamK ω g Bbuf) / Lblk, SC.Phi.K4.notRegAt Lblk bblk (D8.T0D D0) D0.J k) ∨
            (∃ j ≤ la Lblk (lamK ω g Bbuf), SC.Phi.K4.exitsAt (D8.T0D D0) D0.J j)) := by
          rintro (⟨k, hk, hnr⟩ | ⟨j, hj, hex⟩)
          · have hkl : k * Lblk ≤ la Lblk (lamK ω g Bbuf) :=
              (Nat.le_div_iff_mul_le (by omega : 0 < Lblk)).mp hk
            obtain ⟨s, hs, hsmn⟩ := sub_some_of_lt_mn (D8.T0D D0) (SC.Phi.K4.chainPath D0.J (k * Lblk))
              (by simp [SC.Phi.K4.chainPath]; omega)
            unfold SC.Phi.K4.notRegAt at hnr
            rw [hs] at hnr
            simp only [SC.Phi.K4.chainPath, List.length_map, List.length_range] at hsmn
            omega
          · obtain ⟨s, hs, hsmn⟩ := sub_some_of_lt_mn (D8.T0D D0) (SC.Phi.K4.chainPath D0.J j)
              (by simp [SC.Phi.K4.chainPath]; omega)
            unfold SC.Phi.K4.exitsAt at hex
            rw [hs] at hex
            rcases hex with hleaf | hnone
            · obtain rfl := Option.some.inj hleaf
              simp [PTree.mn_leaf, SC.Phi.K4.chainPath] at hsmn; omega
            · cases hnone
        rw [if_neg hnot_b, if_neg (by simp)]
    simp only [z4KOrig, k4C, hcase_eq D₁ hmn₁, hcase_eq D₂ hmn₂,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    by_cases hl0 : la Lblk (lamK ω g Bbuf) = 0
    · simp only [if_pos hl0, sub_self, abs_zero]
      have hΔ : 0 ≤ Δ := by simpa using hs ∅ (by simp)
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (C_k3C_nonneg hd ε))
        (dpow_nonneg _ _)) hΔ
    · have ha : k4a Lblk Bbuf ω g D₁.J = k4a Lblk Bbuf ω g D₂.J :=
        hchain _ (hla_le.trans hg')
      simp only [if_neg hl0, ← ha]
      apply hk (some (k4a Lblk Bbuf ω g D₁.J, pN n))
      intro a pa he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
      let m := ⌊(lamK ω g Bbuf - 1) / (Lblk : ℝ)⌋₊
      have hm' : la Lblk (lamK ω g Bbuf) = m * Lblk := Nat.mul_comm _ _
      have hp : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr fun he => hl0 (by rw [hm', he, zero_mul])
      exact ⟨rfl, D₁.J, m, hp, hm' ▸ hla_le.trans hg', by unfold k4a; rw [hm']⟩


private lemma u1_single {α : Type} (s t : Finset α) (F G : α → ℂ) (B : ℝ)
    (h : s = t) (hB : 0 ≤ B)
    (hu : ∀ x ∈ s, ∀ y ∈ s, x = y)
    (hb : ∀ x ∈ s, ‖F x - G x‖ ≤ B) : ‖s.sum F - t.sum G‖ ≤ B := by
  classical
  subst t
  by_cases hs : s = ∅
  · simp [hs, hB]
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hs
  have he : s = {x} := by
    ext y
    rw [mem_singleton]
    exact ⟨fun hy => hu y hy x hx, fun he => he.symm ▸ hx⟩
  simpa only [he, sum_singleton] using hb x hx

set_option maxHeartbeats 2400000 in
private lemma u1_diff_bound_succ {n m : ℕ} (hd : 2 ≤ n + 1) (Q : Quadrature (n + 1) m)
    (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc (n + 1)) (ht : 1 ≤ x.t)
    (w : Word (n + 1) x.t) (hw : (x.P.bareRun w).isSome)
    {η : D6.Sample (plan hd Q ε h) p x} (hgood : SampleGood hd Q ε h p x η)
    (I : IRec2 (n + 1)) (r_row : RowD)
    (hch : r_row.ch = .phys ∨ r_row.ch = .aux ∨ r_row.ch = .mat)
    (i : D6.Index (n + 1) x.t) (a : D6.Label (n + 1))
    (hphys : D6.physical x w i = some a) (hwgt : D6.weight x w i (some a) ≠ 1)
    (g r : ℕ)
    (hlegs : ∀ leg ∈ r_row.legs, leg.length - 2 ≤ g)
    (halt : ∀ h0 pos, r_row.alt = some (h0, pos) → h0 ≤ g)
    (hr : SCStops.Ng (plan hd Q ε h).M (D4.firstLevel (plan hd Q ε h)) g ≤ r) :
    let L₀ := plan hd Q ε h
    let draw := D6.observed x L₀ p η
    let T := D6.cut x w i (some a)
    let rp := D6.actual x w L₀ draw.status
    ‖unitAtDepth L₀ p x w η I r_row i r none - unitAtDepth L₀ p x w η I r_row i (r + 1) none‖ ≤
      C_u1 hd ε h * dpow n ((1 - epsZ8 hd ε / 2) * ((D4.mainLeg r_row).length - 2 : ℕ)) *
        ∑ wy ∈ T.S.filter (fun wy => wy.length ≤ g + L₀.block.Dc),
          |∑ k : Fin 3, SCLevels.rowS x.P.GS (bbOf x.P w) { rp.F with y := fun _ => wy } r (i, k)
            (ConcreteD.bv draw.redraw)| := by
  classical
  dsimp only
  let L₀ := plan hd Q ε h
  let K₀ := D6.Grid L₀ p x
  let draw := D6.observed x L₀ p η
  let D_r := D8.slot x w i r
  let D_r1 := D8.slot x w i (r + 1)
  let T := D6.cut x w i (some a)
  let rp := D6.actual x w L₀ draw.status
  let pad := L₀.block.Dc
  let Δ := ∑ wy ∈ T.S.filter (fun wy => wy.length ≤ g + pad),
    |∑ k : Fin 3, SCLevels.rowS x.P.GS (bbOf x.P w) { rp.F with y := fun _ => wy } r (i, k)
      (ConcreteD.bv draw.redraw)|
  have hΔ0 : 0 ≤ Δ := sum_nonneg fun _ _ => abs_nonneg _
  let Lblk := K₀.Lblk
  let bblk := K₀.bblk
  let Bbuf := K₀.Bbuf
  let ω := K₀.omegaK4
  let D := g + pad + Lblk + bblk + 4
  have hLblk_le_pad : Lblk ≤ pad := by
    have hBlast : L₀.block.Blast = 4 * (L₀.block.Lblk + L₀.block.bblk + 1) := rfl
    have hDc : L₀.block.Dc = L₀.block.Blast + 1 := rfl
    have hLeq : Lblk = L₀.block.Lblk := rfl
    dsimp only [pad]; omega
  have h4D : 4 * D + 1 ≤ r := by
    have h1 := four_mul_deep_le_Ng hd Q ε h (g := g) (pad := pad) le_rfl
    dsimp only at h1
    have hDeq : D = g + pad + L₀.block.Lblk + L₀.block.bblk + 4 := by
      have hL : Lblk = L₀.block.Lblk := rfl
      have hb : bblk = L₀.block.bblk := rfl
      dsimp only [D]; rw [hL, hb]
    rw [hDeq]; exact h1.trans hr
  obtain ⟨u, _, _, _, hcut, _, hbal, _⟩ := physical_cut_adm hd x ht w hw i a hphys hwgt
  rcases truncCut_eq_or_deep hcut hbal h4D with heq | ⟨hmn_r_lay, hmn_r1_lay⟩
  · -- Case 1: `truncCut T r = truncCut T (r + 1)` ⇒ `D_r = D_r1` ⇒ diff = 0!
    have hDeq : D_r = D_r1 := slot_eq_of_truncCut_eq x w i a hphys heq
    have hAt : unitAtDepth L₀ p x w η I r_row i r none = unitAtDepth L₀ p x w η I r_row i (r + 1) none := by
      have hs : D8.slot x w i r = D8.slot x w i (r+1) := hDeq
      rcases hch with hc | hc | hc <;> simp only [unitAtDepth, hc, hs]
    rw [hAt, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg (C_u1_nonneg hd ε h) (dpow_nonneg _ _)) hΔ0
  · -- Case 2: Both `T0D D_r` and `T0D D_r1` have `mn ≥ D + 1`!
    have hDc_r : D_r.c = truncCut T r := slot_c_eq x w i a hphys r
    have hDc_r1 : D_r1.c = truncCut T (r + 1) := slot_c_eq x w i a hphys (r + 1)
    have hr1 : 1 ≤ r := by omega
    have hcut_r : IsCut x.P.GS (n + 1) u (some (D6.vertex x w a.1)) D_r.c := by
      rw [hDc_r]
      exact P7.altAgy.truncCut_isCut hcut hr1
    have hmn_r : D + 1 ≤ (D8.T0D D_r).mn := by unfold D8.T0D; rw [hDc_r]; exact hmn_r_lay
    have hmn_r1 : D + 1 ≤ (D8.T0D D_r1).mn := by unfold D8.T0D; rw [hDc_r1]; exact hmn_r1_lay
    have hDr : D + 1 ≤ r := by omega
    have hL1 : 1 ≤ Lblk := le_trans (by decide : 1 ≤ 8) (le_max_left 8 _)
    have hω0 : 0 ≤ ω := le_min (by norm_num) (div_nonneg (D0.early_pos hd h).le (by
      have := ConcreteCA1.L.log_pos_of_two_le hd; positivity))
    -- `mainLeg` length bound `≤ g`
    have hmain_le : (D4.mainLeg r_row).length - 2 ≤ g := by
      unfold D4.mainLeg
      cases hl : r_row.legs with
      | nil => simp
      | cons leg rest => exact hlegs leg (by simp [hl])
    let y₀ := P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)
    let pmFn := D6.promote x w draw.status (some a)
    let pm : D8.Dart x → Bool := fun e => pmFn e.1 e.2
    have hpm_eq : D8.status L₀ p x w y₀ i = pm := by
      funext e; unfold D8.status; simp only [y₀, P7.Matrix.env, hphys]; rfl
    let pins_r := D8.terminals x K₀ D_r none
    let pins_r1 := D8.terminals x K₀ D_r1 none
    let st_r := D8.marks x D_r pins_r pm
    let st_r1 := D8.marks x D_r1 pins_r1 pm
    let T₁ : PTree n := promAt (D8.T0D D_r) st_r
    let T₂ : PTree n := promAt (D8.T0D D_r1) st_r1
    let σ₁ : Pos n → Bool := D8.sigTD D_r draw.spin
    let σ₂ : Pos n → Bool := D8.sigTD D_r1 draw.spin
    have hDu_eq : D_r.u = D_r1.u :=
      (slot_u_eq x w i a hphys r).trans (slot_u_eq x w i a hphys (r + 1)).symm
    let σu : Bool := decide (D_r.u ∈ draw.spin)
    have hσu_eq : decide (D_r1.u ∈ draw.spin) = σu := by rw [← hDu_eq]
    have hσ_agree : ∀ q : Pos n, q.length ≤ D → σ₁ q = σ₂ q := fun q hq =>
      slot_sigTD_agree x w i a hphys draw.spin (by omega)
    -- Rewrite both `unitAtDepth` sums onto the common filter of `z` matching `mainLeg`
    let Out : D8.SlotD x.V (n+1) → Pos (n + 1 - 1) → ℂ := fun D z =>
      D8.endpoint x w r_row fun g0 =>
        unitOutput L₀ p x η r_row D (D8.terminals x K₀ D none) z pm
          (D8.heat x K₀ D none (D8.terminals x K₀ D none) draw.spin g0 z)
    let Sites (D : D8.SlotD x.V (n+1)) :=
      (nodes (D8.T0D D)).filter fun z => D8.arm x D z = some (D4.mainLeg r_row)
    have hU_eq (d0 : ℕ) : unitAtDepth L₀ p x w η I r_row i d0 none =
        (Sites (D8.slot x w i d0)).sum (Out (D8.slot x w i d0)) := by
      unfold Sites Out
      rw [Finset.sum_filter, ← hpm_eq]
      rcases hch with hc | hc | hc <;> simp only [unitAtDepth, hc, D8.layout] <;> rfl
    rw [hU_eq r, hU_eq (r + 1)]
    let Sr := Sites D_r
    let Sr1 := Sites D_r1
    have hSr_eq : Sr = Sr1 := by
      ext z; simp only [Sr, Sr1, Sites, mem_filter]
      constructor
      · rintro ⟨_, harm⟩
        have hzl : z.length ≤ g := by have := arm_length_eq x D_r z _ harm; omega
        have hag : D8.arm x D_r z = D8.arm x D_r1 z := slot_arm_agree x w i a hphys (by omega)
        exact ⟨mem_nodes_of_lt_mn (D8.T0D D_r1) z (by omega), hag ▸ harm⟩
      · rintro ⟨_, harm⟩
        have hzl : z.length ≤ g := by have := arm_length_eq x D_r1 z _ harm; omega
        have hag : D8.arm x D_r z = D8.arm x D_r1 z := slot_arm_agree x w i a hphys (by omega)
        exact ⟨mem_nodes_of_lt_mn (D8.T0D D_r) z (by omega), hag.symm ▸ harm⟩
    refine u1_single Sr Sr1 (Out D_r) (Out D_r1)
      (C_u1 hd ε h * dpow n ((1 - epsZ8 hd ε / 2) * ((D4.mainLeg r_row).length - 2 : ℕ)) * Δ)
      hSr_eq (mul_nonneg (mul_nonneg (C_u1_nonneg hd ε h) (dpow_nonneg _ _)) hΔ0)
      (fun y hy z hz => arm_unique_of_isCut x D_r u hcut_r (D4.mainLeg r_row)
        (mem_filter.mp hy).1 (mem_filter.mp hz).1 (mem_filter.mp hy).2 (mem_filter.mp hz).2) ?_
    · intro z hz_mem
      have harm_z : D8.arm x D_r z = some (D4.mainLeg r_row) := (mem_filter.mp hz_mem).2
      have hz_len_eq : z.length = (D4.mainLeg r_row).length - 2 := by
        have := arm_length_eq x D_r z _ harm_z; omega
      have hzl : z.length ≤ g := by omega
      -- Helper: bound `‖unitOutput_r (heat_r g0) - unitOutput_{r+1} (heat_{r+1} g0)‖` for `g0 = none` or `some h0` (`h0 ≤ g`)
      have hterm_g0 : ∀ (g0 : Option ℕ), (∀ h0, g0 = some h0 → h0 ≤ g) →
          ‖unitOutput L₀ p x η r_row D_r pins_r z pm (D8.heat x K₀ D_r none pins_r draw.spin g0 z) -
            unitOutput L₀ p x η r_row D_r1 pins_r1 z pm (D8.heat x K₀ D_r1 none pins_r1 draw.spin g0 z)‖ ≤
          outputConst (n + 1) * 2 * (3 * C_k3C hd ε) * dpow n ((1 - epsZ8 hd ε / 2) * z.length) * Δ := by
        intro g0 hg0
        have hzv_eq : D8.zVD D_r z = D8.zVD D_r1 z := slot_zVD_agree x w i a hphys (by omega)
        refine (u1_output_le hd Q ε h p x η r_row D_r D_r1 z pm
          (D8.heat x K₀ D_r none pins_r draw.spin g0 z)
          (D8.heat x K₀ D_r1 none pins_r1 draw.spin g0 z) hmn_r hmn_r1 (by omega)
          (fun leg hleg => (hlegs leg hleg).trans (by omega)) hzv_eq).trans ?_
        have hmarks_r : D8.marks x D_r (pins_r ∪ pins_r) (fun e => if e.2 = D8.zVD D_r z then false else pm e) = st_r := by
          exact marks_pmz_eq_pm_of_deep hd Q ε h p x ht w hw i a hphys hwgt hr1 hmn_r (by omega) pm
        have hmarks_r1 : D8.marks x D_r1 (pins_r1 ∪ pins_r1) (fun e => if e.2 = D8.zVD D_r1 z then false else pm e) = st_r1 := by
          exact marks_pmz_eq_pm_of_deep hd Q ε h p x ht w hw i a hphys hwgt (by omega) hmn_r1 (by omega) pm
        have htrD_eq := u1_tr_eq σu σ₁ σ₂ z (by omega : z.length + 1 ≤ D) hσ_agree
        have hheat_eq : D8.heat x K₀ D_r none pins_r draw.spin g0 z pm -
            D8.heat x K₀ D_r1 none pins_r1 draw.spin g0 z pm =
            (z4KOrig Lblk bblk Bbuf ω g0 (D8.T0D D_r) D_r.J st_r σu σ₁ z -
              z4KOrig Lblk bblk Bbuf ω g0 (D8.T0D D_r1) D_r1.J st_r1 σu σ₂ z) * (trD σu σ₁ z : ℂ) := by
          let st₁ := D8.marks x D_r (pins_r ∪ pins_r) (fun e => if e.2 = D8.zVD D_r z then false else pm e)
          let st₂ := D8.marks x D_r1 (pins_r1 ∪ pins_r1) (fun e => if e.2 = D8.zVD D_r1 z then false else pm e)
          let σu' := decide (D_r1.u ∈ draw.spin)
          change z4KOrig Lblk bblk Bbuf ω g0 (D8.T0D D_r) D_r.J st₁ σu σ₁ z * (trD σu σ₁ z : ℂ) -
            z4KOrig Lblk bblk Bbuf ω g0 (D8.T0D D_r1) D_r1.J st₂ σu' σ₂ z * (trD σu' σ₂ z : ℂ) = _
          have h1 : st₁ = st_r := hmarks_r
          have h2 : st₂ = st_r1 := hmarks_r1
          have h3 : σu' = σu := hσu_eq
          rw [h1, h2, h3, htrD_eq, sub_mul]
        rw [hheat_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have htr_le : |trD σu σ₁ z| ≤ 2 := abs_trD_le_two hd σu σ₁ z
        have hz4K_le : ‖z4KOrig Lblk bblk Bbuf ω g0 (D8.T0D D_r) D_r.J st_r σu σ₁ z -
            z4KOrig Lblk bblk Bbuf ω g0 (D8.T0D D_r1) D_r1.J st_r1 σu σ₂ z‖ ≤
            3 * C_k3C hd ε * dpow n ((1 - epsZ8 hd ε / 2) * z.length) * Δ :=
          z4_u1 hd ε h D_r D_r1 st_r st_r1 σu σ₁ σ₂ z (g + pad) Δ ω hω0 Bbuf g0
            (fun k hk => (hg0 k hk).trans (Nat.le_add_right _ _))
            (sum_tv_diff_le_dtSum hd Q ε h p x ht w hw hgood i a hphys hwgt hr1 hDr
              (by omega : g + pad + 1 ≤ D) hmn_r hmn_r1)
            (fun q hq => hσ_agree q (by omega))
            (fun l hl => slot_chainPath_agree x w i a hphys (by omega))
            (by exact Nat.add_le_add hzl hLblk_le_pad) hmn_r hmn_r1
        calc outputConst (n + 1) * (‖z4KOrig Lblk bblk Bbuf ω g0 (D8.T0D D_r) D_r.J st_r σu σ₁ z -
              z4KOrig Lblk bblk Bbuf ω g0 (D8.T0D D_r1) D_r1.J st_r1 σu σ₂ z‖ * |trD σu σ₁ z|)
            ≤ outputConst (n + 1) * ((3 * C_k3C hd ε * dpow n ((1 - epsZ8 hd ε / 2) * z.length) * Δ) * 2) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hz4K_le htr_le (abs_nonneg _)
                  (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (C_k3C_nonneg hd ε))
                    (dpow_nonneg _ _)) hΔ0))
                (outputConst_nonneg (n + 1))
          _ = outputConst (n + 1) * 2 * (3 * C_k3C hd ε) * dpow n ((1 - epsZ8 hd ε / 2) * z.length) * Δ := by ring
      rw [← hz_len_eq]
      refine (u1_endpoint x w r_row _ _ g halt _ hterm_g0).trans (le_of_eq ?_)
      unfold C_u1
      ring

/-- Retain the full projection decay before comparing it with the common continuation rate. -/
theorem u1_diff_bound_sharp {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m)
    (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d) (ht : 1 ≤ x.t)
    (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    {η : D6.Sample (plan hd Q ε h) p x} (hgood : SampleGood hd Q ε h p x η)
    (I : IRec2 d) (r_row : RowD)
    (hch : r_row.ch = .phys ∨ r_row.ch = .aux ∨ r_row.ch = .mat)
    (i : D6.Index d x.t) (a : D6.Label d)
    (hphys : D6.physical x w i = some a) (hwgt : D6.weight x w i (some a) ≠ 1)
    (g r : ℕ)
    (hlegs : ∀ leg ∈ r_row.legs, leg.length - 2 ≤ g)
    (halt : ∀ h0 pos, r_row.alt = some (h0, pos) → h0 ≤ g)
    (hr : SCStops.Ng (plan hd Q ε h).M (D4.firstLevel (plan hd Q ε h)) g ≤ r) :
    let L₀ := plan hd Q ε h
    let draw := D6.observed x L₀ p η
    let T := D6.cut x w i (some a)
    let rp := D6.actual x w L₀ draw.status
    ‖unitAtDepth L₀ p x w η I r_row i r none - unitAtDepth L₀ p x w η I r_row i (r + 1) none‖ ≤
      C_u1 hd ε h * dpow (d - 1) ((1 - epsZ8 hd ε / 2) * ((D4.mainLeg r_row).length - 2 : ℕ)) *
        ∑ wy ∈ T.S.filter (fun wy => wy.length ≤ g + L₀.block.Dc),
          |∑ k : Fin 3, SCLevels.rowS x.P.GS (bbOf x.P w) { rp.F with y := fun _ => wy } r (i, k)
            (ConcreteD.bv draw.redraw)| := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  exact u1_diff_bound_succ hd Q ε h p x ht w hw hgood I r_row hch i a hphys hwgt g r hlegs halt hr

/-- **Main `(U1)` Theorem** for arbitrary `d ≥ 2`: on `SampleGood`, for every physical non-`stat`
row `i` with terminal channel `.phys`/`.aux`/`.mat` and truncation depth
`r ≥ SCStops.Ng (plan hd Q ε h).M (D4.firstLevel (plan hd Q ε h)) g`,
`‖unitAtDepth ... r none - unitAtDepth ... (r + 1) none‖ ≤ C_u1 * thetaR2 ^ (mainLeg.length - 2) * Δ_obs(g + Dc)`. -/
theorem u1_diff_bound {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m)
    (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d) (ht : 1 ≤ x.t)
    (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    {η : D6.Sample (plan hd Q ε h) p x} (hgood : SampleGood hd Q ε h p x η)
    (I : IRec2 d) (r_row : RowD)
    (hch : r_row.ch = .phys ∨ r_row.ch = .aux ∨ r_row.ch = .mat)
    (i : D6.Index d x.t) (a : D6.Label d)
    (hphys : D6.physical x w i = some a) (hwgt : D6.weight x w i (some a) ≠ 1)
    (g r : ℕ)
    (hlegs : ∀ leg ∈ r_row.legs, leg.length - 2 ≤ g)
    (halt : ∀ h0 pos, r_row.alt = some (h0, pos) → h0 ≤ g)
    (hr : SCStops.Ng (plan hd Q ε h).M (D4.firstLevel (plan hd Q ε h)) g ≤ r) :
    let L₀ := plan hd Q ε h
    let draw := D6.observed x L₀ p η
    let T := D6.cut x w i (some a)
    let rp := D6.actual x w L₀ draw.status
    ‖unitAtDepth L₀ p x w η I r_row i r none - unitAtDepth L₀ p x w η I r_row i (r + 1) none‖ ≤
      C_u1 hd ε h * thetaR2 hd ε ^ ((D4.mainLeg r_row).length - 2) *
        ∑ wy ∈ T.S.filter (fun wy => wy.length ≤ g + L₀.block.Dc),
          |∑ k : Fin 3, SCLevels.rowS x.P.GS (bbOf x.P w) { rp.F with y := fun _ => wy } r (i, k)
            (ConcreteD.bv draw.redraw)| := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  refine (u1_diff_bound_sharp hd Q ε h p x ht w hw hgood I r_row hch i a
    hphys hwgt g r hlegs halt hr).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (dpow_epsZ8_le_thetaR2_pow hd ε h _) (C_u1_nonneg hd ε h))
    (sum_nonneg fun _ _ => abs_nonneg _)

end U1Main

end CritFPTAS.CA1V2J.P16.altAgy
end
