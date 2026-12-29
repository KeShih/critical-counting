import CritFPTAS.CA1V2_P25_alt_agy_RowsZ4Inspects

/-!
# CA-1 v2, P25 (`altAgy`). Complete reduction of `Budget.Rows` to `VariationBumpBounds`

Combines:
- `RowsBase` (`base`, `allowance_eq`, `bumpDerivMax`),
- `RowsBefore` (`fore_before_norm_le`, `stop_before_norm_le`, `short_before_norm_le`),
- `RowsZ4Disk` / `RowsZ4Change` (`changeDiskBound`, `taylorCoef_change_norm_le`),
- `RowsZ4Inspects` (`inspectSlope`, `inspectBase`, `change_inspects`),
and recorded-part structural accounting (`D4.frames`, `D4.routes`, `D4.group`, `D5.header`,
`D5.window`, `P5.pad_cost`) to prove `Budget.Rows hd Q ε h p x` from the single hypothesis
`VariationBumpBounds hd Q ε h`:
  `bumpDerivMax ≤ base hd ε h ∧ P25.fourierBound (plan hd Q ε h) ≤ base hd ε h`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P25.altAgy.RowsZ4Bounds

open Finset AH ReadoutAsm CA2 SC.Phi SC.Words SC.Proj SCShort
open CritFPTAS.CA1V2J.P25.altAgy.RowsBase
open CritFPTAS.CA1V2J.P25.altAgy.RowsBefore
open CritFPTAS.CA1V2J.P25.altAgy.RowsZ4Disk
open CritFPTAS.CA1V2J.P25.altAgy.RowsZ4Change
open CritFPTAS.CA1V2J.P25.altAgy.RowsZ4Inspects

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

/-! ## 1. `VariationBumpBounds` and numerical budget absorptions -/

section Numerical

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => plan hd Q ε h
local notation "A" => base hd ε h

/-- The two `someContDiffBumpBase ℝ`-dependent inequalities for `D8.output` and `D8.density`.
At Revision 5, both are installed in `D0.variation` / `RowsBase.fees` via `D0.bumpCost`
and proved unconditionally by `variationBumpBounds`. -/
def VariationBumpBounds (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) : Prop :=
  bumpDerivMax ≤ base hd ε h ∧ P25.fourierBound (plan hd Q ε h) ≤ base hd ε h

/-- Unconditional proof of `VariationBumpBounds` at Revision 5: `D0.bumpCost` is installed in
`D0.variation` / `RowsBase.fees`, while `bumpDerivMax = D0.bumpDeriv` and
`P25.fourierBound (plan hd Q ε h) = D0.fourierSup` definitionally. -/
theorem variationBumpBounds : VariationBumpBounds hd Q ε h := by
  have h1 : 0 ≤ D0.bumpDeriv :=
    add_nonneg (Real.sSup_nonneg (by rintro _ ⟨s, _, rfl⟩; exact abs_nonneg _))
      (Real.sSup_nonneg (by rintro _ ⟨s, _, rfl⟩; exact abs_nonneg _))
  have h2 : 0 ≤ D0.fourierSup := Real.iSup_nonneg fun _ => norm_nonneg _
  have h3 : |D0.bumpCost| = D0.bumpDeriv + D0.fourierSup := abs_of_nonneg (add_nonneg h1 h2)
  have hcost : |D0.bumpCost| ≤ base hd ε h := by
    have henv := D0.envelope_pos hd ε h
    have hfee : |D0.bumpCost| ≤ fees hd ε h := by
      unfold fees
      linarith [henv, abs_nonneg (D0.fibrePrice hd ε), abs_nonneg (D0.staticPrice hd ε),
        abs_nonneg (D0.layout hd ε).BZ12, abs_nonneg (D0.layout hd ε).CZ12,
        abs_nonneg (D0.tube hd ε h)⁻¹,
        (Real.exp_pos |SC.Z12.z12Ceps (D0.small hd ε) (D0.layout hd ε).CZ12|).le]
    exact (hfee.trans (le_abs_self _)).trans (le_add_of_nonneg_left (by positivity))
  have hb_eq : bumpDerivMax = D0.bumpDeriv := rfl
  have hf_eq : P25.fourierBound (plan hd Q ε h) = D0.fourierSup := rfl
  exact ⟨by rw [hb_eq]; linarith, by rw [hf_eq]; linarith⟩

private lemma d_add_two_le_base : (d : ℝ) + 2 ≤ A := by
  have h1 := base_ge hd ε h
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  linarith

private lemma d_le_base : (d : ℝ) ≤ A := by linarith [d_add_two_le_base hd ε h]

private lemma one_div_small_le_base : 1 / D0.small hd ε ≤ A := by
  have hres : 1 / D0.small hd ε ≤ D0.reserve hd ε h := by
    have hp : (1 : ℝ) ≤ ((d : ℝ) + 2) ^ D0.padding hd ε :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) d])
    have hs := D0.small_pos hd h
    have h1 : 1 / D0.small hd ε ≤ 1 + |D0.proj5 hd ε| + |(D0.proj6 hd ε h).choose| +
        |(D0.layout hd ε).BZ12| + |(D0.words hd ε).choose| +
        |D0.coeff3 hd (D0.small hd ε)| + 1 / D0.small hd ε := by
      linarith [abs_nonneg (D0.proj5 hd ε), abs_nonneg (D0.proj6 hd ε h).choose,
        abs_nonneg (D0.layout hd ε).BZ12, abs_nonneg (D0.words hd ε).choose,
        abs_nonneg (D0.coeff3 hd (D0.small hd ε))]
    exact h1.trans (le_mul_of_one_le_right (by positivity) hp)
  have henv : D0.reserve hd ε h ≤ D0.envelope hd ε h := by
    unfold D0.envelope
    have ht : 0 ≤ D0.tieCount hd ε := by unfold D0.tieCount; positivity
    linarith [abs_nonneg (SCAn.A20.a20C (D0.layout hd ε).ε0),
      abs_nonneg (D0.u7 hd ε h).choose_spec.choose_spec.choose,
      abs_nonneg (D0.u7 hd ε h).choose_spec.choose_spec.choose_spec.choose,
      abs_nonneg (D0.stageUnit d)]
  have hfee : D0.envelope hd ε h ≤ fees hd ε h := by
    unfold fees
    linarith [abs_nonneg (D0.fibrePrice hd ε), abs_nonneg (D0.staticPrice hd ε),
      abs_nonneg (D0.layout hd ε).BZ12, abs_nonneg (D0.layout hd ε).CZ12,
      abs_nonneg (D0.tube hd ε h)⁻¹, abs_nonneg D0.bumpCost,
      (Real.exp_pos |SC.Z12.z12Ceps (D0.small hd ε) (D0.layout hd ε).CZ12|).le]
  exact ((hres.trans henv).trans (hfee.trans (le_abs_self _))).trans
    (le_add_of_nonneg_left (by positivity))

attribute [local irreducible] RowsBase.base D0.tube D0.variation D0.disc D0.envelope

/-- Unconditional explicit bound on `Real.exp |z12Ceps|`: `≤ base ^ 15`. -/
lemma exp_z12Ceps_le :
    Real.exp |SC.Z12.z12Ceps (D0.small hd ε) (D0.layout hd ε).CZ12| ≤ A ^ 15 := by
  have hs := D0.small_pos hd h
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hA1 : (1 : ℝ) ≤ A := one_le_base hd ε h
  have hA18 : (18 : ℝ) ≤ A := eighteen_le_base hd ε h
  have hdA : (d : ℝ) + 2 ≤ A := d_add_two_le_base hd ε h
  have hCeq : (D0.layout hd ε).CZ12 =
      Real.log (((d + 2) ^ 2 : ℕ) + 1) + Real.log (2 + 1) + ((2 : ℕ) + 1) * Real.log (d + 2) := by
    change RD4L.Ccode d (ConcreteCA1.L.codeAT d) (ConcreteCA1.L.codeR0T d) (ConcreteCA1.L.codeRho0T d) = _
    unfold RD4L.Ccode ConcreteCA1.L.codeAT ConcreteCA1.L.codeR0T ConcreteCA1.L.codeRho0T
    push_cast; ring
  have hCnn : 0 ≤ (D0.layout hd ε).CZ12 := by
    rw [hCeq]
    have h1 : (1 : ℝ) ≤ (((d + 2) ^ 2 : ℕ) : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) ((d + 2) ^ 2)]
    have h2 : (1 : ℝ) ≤ (2 : ℝ) + 1 := by norm_num
    have h3 : (1 : ℝ) ≤ (d : ℝ) + 2 := by linarith
    exact add_nonneg (add_nonneg (Real.log_nonneg h1) (Real.log_nonneg h2))
      (mul_nonneg (by positivity) (Real.log_nonneg h3))
  have hz_nn : 0 ≤ SC.Z12.z12Ceps (D0.small hd ε) (D0.layout hd ε).CZ12 := by
    unfold SC.Z12.z12Ceps SC.Z12.z12B
    have h1 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ Real.log (1 + 32 / D0.small hd ε) :=
      Real.log_nonneg (by linarith [div_pos (by norm_num : (0 : ℝ) < 32) hs])
    linarith
  rw [abs_of_nonneg hz_nn]
  have hexp_C : Real.exp (D0.layout hd ε).CZ12 =
      ((((d + 2) ^ 2 : ℕ) : ℝ) + 1) * 3 * ((d : ℝ) + 2) ^ 3 := by
    rw [hCeq, Real.exp_add, Real.exp_add,
      Real.exp_log (by positivity : (0 : ℝ) < (((d + 2) ^ 2 : ℕ) : ℝ) + 1),
      Real.exp_log (by norm_num : (0 : ℝ) < 2 + 1),
      show ((2 : ℕ) + 1 : ℝ) * Real.log ((d : ℝ) + 2) = ((3 : ℕ) : ℝ) * Real.log ((d : ℝ) + 2) by norm_num,
      Real.exp_nat_mul, Real.exp_log (by linarith : (0 : ℝ) < (d : ℝ) + 2)]
    norm_num
  have hval : Real.exp (SC.Z12.z12Ceps (D0.small hd ε) (D0.layout hd ε).CZ12) =
      (Real.exp (D0.layout hd ε).CZ12) ^ 2 * 4 * (1 + 32 / D0.small hd ε) * Real.exp 1 := by
    unfold SC.Z12.z12Ceps SC.Z12.z12B
    rw [show (D0.layout hd ε).CZ12 + Real.log 4 + Real.log (1 + 32 / D0.small hd ε) +
          (D0.layout hd ε).CZ12 + 1 =
        (2 : ℕ) * (D0.layout hd ε).CZ12 + Real.log 4 + Real.log (1 + 32 / D0.small hd ε) + 1 by
        push_cast; ring,
      Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 4),
      Real.exp_log (by positivity : (0 : ℝ) < 1 + 32 / D0.small hd ε)]
  rw [hval, hexp_C]
  have hsq : (((d + 2) ^ 2 : ℕ) : ℝ) + 1 ≤ A ^ 2 := by
    push_cast
    have h4 : 4 * ((d : ℝ) + 2) ≤ A := by linarith [base_ge hd ε h]
    have hsq4 := pow_le_pow_left₀ (by positivity) h4 2
    nlinarith only [hsq4, hd2]
  have h1s : 1 + 32 / D0.small hd ε ≤ A ^ 3 := by
    have hinv := one_div_small_le_base hd ε h
    have h32 : 32 / D0.small hd ε = 32 * (1 / D0.small hd ε) := by ring
    have hA2 : (33 : ℝ) ≤ A ^ 2 := (by norm_num : (33:ℝ) ≤ 18 ^ 2).trans (pow_le_pow_left₀ (by norm_num) hA18 2)
    rw [h32]
    calc 1 + 32 * (1 / D0.small hd ε) ≤ A + 32 * A := by linarith
      _ = 33 * A := by ring
      _ ≤ A ^ 2 * A := mul_le_mul_of_nonneg_right hA2 (by linarith)
      _ = A ^ 3 := by ring
  have h36e : (3 : ℝ) ^ 2 * 4 * Real.exp 1 ≤ A ^ 2 := by
    have he3 : Real.exp 1 ≤ 3 := (Real.exp_one_lt_d9.trans (by norm_num)).le
    linarith only [he3, pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 18) hA18 2]
  have hpow6 : ((d : ℝ) + 2) ^ 6 ≤ A ^ 6 := pow_le_pow_left₀ (by linarith) hdA 6
  have hpow4 : ((((d + 2) ^ 2 : ℕ) : ℝ) + 1) ^ 2 ≤ A ^ 4 := by
    calc _ ≤ (A ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hsq 2
      _ = A ^ 4 := by ring
  have hcomb : ((((d + 2) ^ 2 : ℕ) : ℝ) + 1) ^ 2 * ((d : ℝ) + 2) ^ 6 ≤ A ^ 10 := by
    calc _ ≤ A ^ 4 * A ^ 6 := mul_le_mul hpow4 hpow6 (by positivity) (by positivity)
      _ = A ^ 10 := by ring
  calc (((((d + 2) ^ 2 : ℕ) : ℝ) + 1) * 3 * ((d : ℝ) + 2) ^ 3) ^ 2 * 4 *
        (1 + 32 / D0.small hd ε) * Real.exp 1
      = ((((d + 2) ^ 2 : ℕ) : ℝ) + 1) ^ 2 * ((d : ℝ) + 2) ^ 6 *
        ((3 : ℝ) ^ 2 * 4 * Real.exp 1) * (1 + 32 / D0.small hd ε) := by ring
    _ ≤ A ^ 10 * A ^ 2 * A ^ 3 :=
        mul_le_mul (mul_le_mul hcomb h36e (by positivity) (by positivity)) h1s (by positivity) (by positivity)
    _ = A ^ 15 := by ring

lemma bitPrice_le (hb : VariationBumpBounds hd Q ε h) :
    P25.Masks.bitPrice L₀ ≤ A ^ 17 := by
  have hA1 : (1 : ℝ) ≤ A := one_le_base hd ε h
  have hA18 : (18 : ℝ) ≤ A := eighteen_le_base hd ε h
  have hexp := exp_z12Ceps_le hd ε h
  have hf : 1 + P25.fourierBound L₀ ≤ 2 * A := by linarith [hb.2]
  unfold P25.Masks.bitPrice
  calc 2 * (2 * (Real.exp |SC.Z12.z12Ceps (D0.small hd ε) (D0.layout hd ε).CZ12| *
        (1 + P25.fourierBound L₀)))
      ≤ 2 * (2 * (A ^ 15 * (2 * A))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by norm_num)
        exact mul_le_mul hexp hf (by linarith [P25.fourier_nonneg hd Q ε h]) (by positivity)
    _ = 8 * A ^ 16 := by ring
    _ ≤ A * A ^ 16 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = A ^ 17 := by ring

lemma inv_diskRad_le :
    1 / diskRad d (D0.layout hd ε).Lblk ≤ A ^ (d + 2 * (D0.layout hd ε).Lblk + 5) := by
  set L := (D0.layout hd ε).Lblk
  have hA18 : (18 : ℝ) ≤ A := eighteen_le_base hd ε h
  have hdA : (d : ℝ) ≤ A := d_le_base hd ε h
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hval : 1 / diskRad d L = 12000 * (d : ℝ) * (6 : ℝ) ^ d * (16 * (d : ℝ)) ^ L := by
    unfold diskRad diskDelta
    have hne : 2000 * (d : ℝ) * (6 : ℝ) ^ d * (16 * (d : ℝ)) ^ L ≠ 0 := by positivity
    field_simp [hne]; ring
  rw [hval]
  have h12k : (12000 : ℝ) ≤ A ^ 4 :=
    (by norm_num : (12000 : ℝ) ≤ 18 ^ 4).trans (pow_le_pow_left₀ (by norm_num) hA18 4)
  have h6d : (6 : ℝ) ^ d ≤ A ^ d := pow_le_pow_left₀ (by norm_num) (by linarith) d
  have h16d : (16 * (d : ℝ)) ^ L ≤ A ^ (2 * L) := by
    have h1 : 16 * (d : ℝ) ≤ A ^ 2 := by
      rw [sq]
      exact mul_le_mul ((by norm_num : (16 : ℝ) ≤ 18).trans hA18) hdA (Nat.cast_nonneg _) ((by norm_num : (0 : ℝ) ≤ 18).trans hA18)
    calc (16 * (d : ℝ)) ^ L ≤ (A ^ 2) ^ L := pow_le_pow_left₀ (by positivity) h1 L
      _ = A ^ (2 * L) := by rw [← pow_mul]
  calc 12000 * (d : ℝ) * (6 : ℝ) ^ d * (16 * (d : ℝ)) ^ L
      ≤ A ^ 4 * A * A ^ d * A ^ (2 * L) :=
        mul_le_mul (mul_le_mul (mul_le_mul h12k hdA (by positivity) (by positivity)) h6d
          (by positivity) (by positivity)) h16d (by positivity) (by positivity)
    _ = A ^ (d + 2 * L + 5) := by rw [← pow_succ, ← pow_add, ← pow_add]; congr 1; omega

lemma Lblk_le_Blast : (D0.layout hd ε).Lblk ≤ (D0.layout hd ε).Blast := by
  rw [Blast_eq]; omega

lemma contour_div4_mega :
    let K := D0.layout hd ε
    256 * ((L₀).site + K.Bbuf + 5) * (d + 2) ^ 2 * d ^ (2 * K.Blast + 2) ≤ D0.contour hd ε / 4 := by
  dsimp only
  let K := D0.layout hd ε
  have hpad : (L₀).site + K.Bbuf + 4 = D0.padding hd ε := rfl
  have hlen : (L₀).site + K.Bbuf + 5 ≤ D0.lengthPrice hd ε + 1 := by
    unfold D0.lengthPrice; omega
  have hCaux : 3 * (d + 2) * d ^ (K.Blast + 1) ≤ K.Caux := by
    have htag : ((3 * (d + 2) * d ^ (K.Blast + 1) : ℕ) : ℝ) ≤ D0.tagPrice d (D0.small hd ε) := by
      unfold D0.tagPrice
      change ((3 * (d + 2) * d ^ (D0.disp d (D0.small hd ε)) : ℕ) : ℝ) ≤ _
      push_cast
      exact le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) (D0.roles d)])
    have hceil : 3 * (d + 2) * d ^ (K.Blast + 1) ≤ ⌈D0.tagPrice d (D0.small hd ε)⌉₊ :=
      Nat.cast_le (α := ℝ) |>.mp (htag.trans (Nat.le_ceil _))
    change _ ≤ D0.auxPrice d (D0.small hd ε)
    unfold D0.auxPrice; omega
  have hplates : ((L₀).site + K.Bbuf + 5) * (3 * (d + 2) * d ^ (K.Blast + 1)) ≤
      (D0.lengthPrice hd ε + 1) * (K.Caux + 1) :=
    Nat.mul_le_mul hlen (hCaux.trans (Nat.le_succ _))
  have hDstar : d ^ (3 * K.Blast + 3) = K.Dstar d := rfl
  have hrad_ge : 4 ≤ D0.radius hd ε + 1 := by
    unfold D0.radius
    have hm : 2 ≤ D0.margin hd ε + 1 := by unfold D0.margin; omega
    have hs : 1 ≤ D0.slope hd ε + 1 := Nat.succ_le_succ (Nat.zero_le _)
    calc 4 = 2 * 2 * 1 := by norm_num
      _ ≤ 2 * (D0.margin hd ε + 1) * (D0.slope hd ε + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 hm) hs
      _ ≤ _ := Nat.le_succ _
  have hroles_ge : 4 * (d + 2) ≤ D0.roles d + 1 := by unfold D0.roles; omega
  have hsteps : 16 * (d + 2) ^ 2 * d ^ (3 * K.Blast + 3) ≤
      (D0.radius hd ε + 1) * ((d + 2) * (D0.roles d + 1) * K.Dstar d + 1) := by
    rw [hDstar]
    have h1 : 4 * (d + 2) ^ 2 * K.Dstar d ≤ (d + 2) * (D0.roles d + 1) * K.Dstar d := by
      calc 4 * (d + 2) ^ 2 * K.Dstar d = (d + 2) * (4 * (d + 2)) * K.Dstar d := by ring
        _ ≤ (d + 2) * (D0.roles d + 1) * K.Dstar d :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hroles_ge)
    calc 16 * (d + 2) ^ 2 * K.Dstar d = 4 * (4 * (d + 2) ^ 2 * K.Dstar d) := by ring
      _ ≤ (D0.radius hd ε + 1) * ((d + 2) * (D0.roles d + 1) * K.Dstar d + 1) :=
          Nat.mul_le_mul hrad_ge (h1.trans (Nat.le_succ _))
  have hN : D0.contour hd ε =
      8 * (2 * ((D0.radius hd ε + 1) * ((d + 2) * (D0.roles d + 1) * K.Dstar d + 1)) + 1) *
        (2 * ((D0.lengthPrice hd ε + 1) * (K.Caux + 1)) + 1) + 1 := rfl
  have hdiv : 2 * (2 * ((D0.radius hd ε + 1) * ((d + 2) * (D0.roles d + 1) * K.Dstar d + 1)) + 1) *
      (2 * ((D0.lengthPrice hd ε + 1) * (K.Caux + 1)) + 1) ≤ D0.contour hd ε / 4 := by
    rw [hN]
    set X := 2 * ((D0.radius hd ε + 1) * ((d + 2) * (D0.roles d + 1) * K.Dstar d + 1)) + 1
    set Y := 2 * ((D0.lengthPrice hd ε + 1) * (K.Caux + 1)) + 1
    have h4 : 8 * X * Y + 1 = 4 * (2 * X * Y) + 1 := by ring
    rw [h4]; omega
  have hd_pow : d ^ (2 * K.Blast + 2) ≤ d ^ (K.Blast + 1) * d ^ (3 * K.Blast + 3) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : 1 ≤ d + 2 := by omega
  calc 256 * ((L₀).site + K.Bbuf + 5) * (d + 2) ^ 2 * d ^ (2 * K.Blast + 2)
      ≤ 384 * ((L₀).site + K.Bbuf + 5) * (d + 2) ^ 3 * (d ^ (K.Blast + 1) * d ^ (3 * K.Blast + 3)) := by
        have hc : 256 * ((L₀).site + K.Bbuf + 5) * (d + 2) ^ 2 ≤
            384 * ((L₀).site + K.Bbuf + 5) * (d + 2) ^ 3 := by
          have : (d + 2) ^ 2 ≤ (d + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
          have h2 : 256 * ((L₀).site + K.Bbuf + 5) ≤ 384 * ((L₀).site + K.Bbuf + 5) :=
            Nat.mul_le_mul_right _ (by decide)
          exact Nat.mul_le_mul h2 this
        exact Nat.mul_le_mul hc hd_pow
    _ = 2 * (2 * (16 * (d + 2) ^ 2 * d ^ (3 * K.Blast + 3))) *
        (2 * (((L₀).site + K.Bbuf + 5) * (3 * (d + 2) * d ^ (K.Blast + 1)))) := by ring
    _ ≤ 2 * (2 * ((D0.radius hd ε + 1) * ((d + 2) * (D0.roles d + 1) * K.Dstar d + 1)) + 1) *
        (2 * ((D0.lengthPrice hd ε + 1) * (K.Caux + 1)) + 1) := by
        apply Nat.mul_le_mul
        · apply Nat.mul_le_mul_left
          exact (Nat.mul_le_mul_left 2 hsteps).trans (Nat.le_succ _)
        · exact (Nat.mul_le_mul_left 2 hplates).trans (Nat.le_succ _)
    _ ≤ D0.contour hd ε / 4 := hdiv

/-- Per-order geometric factor `bitPrice ^ inspectSlope * (1 / diskRad) * D0.disc ≤ 1 / 2`. -/
lemma disc_absorbs_z4 (p : Par) (hb : VariationBumpBounds hd Q ε h) :
    P25.Masks.bitPrice L₀ ^ inspectSlope d (D0.layout hd ε).Lblk *
      (1 / diskRad d (D0.layout hd ε).Lblk) * D0.disc hd ε h p.B ≤ 1 / 2 := by
  set K := D0.layout hd ε
  have hA1 : (1 : ℝ) ≤ A := one_le_base hd ε h
  have hApos : 0 < A := base_pos hd ε h
  have hbp := bitPrice_le hd Q ε h hb
  have hbp_nn : 0 ≤ P25.Masks.bitPrice L₀ := (P25.Masks.bitPrice_pos L₀ (P25.fourier_nonneg hd Q ε h)).le
  have hrad_inv := inv_diskRad_le hd ε h
  have hdisc_le : D0.disc hd ε h p.B ≤ 1 / (16 * A ^ D0.contour hd ε) := by
    have h1 : D0.disc hd ε h p.B ≤ D0.attenuation hd ε h p.B := by
      unfold D0.disc
      exact min_le_left _ _
    have h2 : 16 * A ^ D0.contour hd ε ≤ 16 * ((p.B : ℝ) + 1) * D0.variation hd ε h := by
      have hv : A ^ D0.contour hd ε ≤ D0.variation hd ε h := by
        rw [variation_eq]; exact le_add_of_nonneg_left zero_le_one
      have hB1 : (1 : ℝ) ≤ (p.B : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) p.B]
      calc 16 * A ^ D0.contour hd ε = 16 * 1 * A ^ D0.contour hd ε := by ring
        _ ≤ 16 * ((p.B : ℝ) + 1) * D0.variation hd ε h :=
            mul_le_mul (mul_le_mul_of_nonneg_left hB1 (by norm_num)) hv (by positivity) (by positivity)
    exact h1.trans (one_div_le_one_div_of_le (by positivity) h2)
  have hexp_le : 17 * inspectSlope d K.Lblk + (d + 2 * K.Lblk + 5) ≤ D0.contour hd ε := by
    have hLB := Lblk_le_Blast hd ε
    have hpowL : d ^ K.Lblk ≤ d ^ K.Blast := Nat.pow_le_pow_right (by omega) hLB
    have hL_le_pow : K.Lblk ≤ d ^ K.Blast :=
      hLB.trans (Nat.lt_pow_self (by omega : 1 < d)).le
    have h1_le_pow : 1 ≤ d ^ K.Blast := Nat.one_le_pow _ _ (by omega)
    have hpow_le2 : d ^ K.Blast ≤ d ^ (2 * K.Blast + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hmega := contour_div4_mega hd Q ε h
    have h4 : 4 * (D0.contour hd ε / 4) ≤ D0.contour hd ε := Nat.mul_div_le _ _
    have h4d : 4 + d ≤ 2 * (d + 2) := by omega
    have hslope : inspectSlope d K.Lblk ≤ 4 * (d + 2) * d ^ K.Blast + 2 := by
      unfold inspectSlope
      have : (4 + d) * (2 * d ^ K.Lblk) ≤ 4 * (d + 2) * d ^ K.Blast := by
        calc (4 + d) * (2 * d ^ K.Lblk) = 2 * (4 + d) * d ^ K.Lblk := by ring
          _ ≤ 2 * (2 * (d + 2)) * d ^ K.Blast :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 2 h4d) hpowL
          _ = 4 * (d + 2) * d ^ K.Blast := by ring
      omega
    have htot : 17 * inspectSlope d K.Lblk + (d + 2 * K.Lblk + 5) ≤
        256 * (d + 2) ^ 2 * d ^ (2 * K.Blast + 2) := by
      have h1 : 17 * inspectSlope d K.Lblk ≤ 68 * (d + 2) * d ^ K.Blast + 34 := by
        calc 17 * inspectSlope d K.Lblk ≤ 17 * (4 * (d + 2) * d ^ K.Blast + 2) :=
              Nat.mul_le_mul_left 17 hslope
          _ = 68 * (d + 2) * d ^ K.Blast + 34 := by ring
      have h2 : d + 2 * K.Lblk + 5 + 34 ≤ 40 * (d + 2) * d ^ K.Blast := by
        have : d + 39 ≤ 38 * (d + 2) := by omega
        calc d + 2 * K.Lblk + 5 + 34 = (d + 39) + 2 * K.Lblk := by omega
          _ ≤ 38 * (d + 2) * 1 + 2 * 1 * d ^ K.Blast := by omega
          _ ≤ 38 * (d + 2) * d ^ K.Blast + 2 * (d + 2) * d ^ K.Blast :=
              Nat.add_le_add (Nat.mul_le_mul_left _ h1_le_pow)
                (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (by omega)))
          _ = 40 * (d + 2) * d ^ K.Blast := by ring
      have h3 : 108 * (d + 2) * d ^ K.Blast ≤ 256 * (d + 2) ^ 2 * d ^ (2 * K.Blast + 2) := by
        have hc : 108 * (d + 2) ≤ 256 * (d + 2) ^ 2 := by
          calc 108 * (d + 2) ≤ 256 * (d + 2) := Nat.mul_le_mul_right _ (by decide)
            _ ≤ 256 * (d + 2) ^ 2 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
        exact Nat.mul_le_mul hc hpow_le2
      have hring : 68 * (d + 2) * d ^ K.Blast + 40 * (d + 2) * d ^ K.Blast =
          108 * (d + 2) * d ^ K.Blast := by ring
      omega
    have h5 : 256 * (d + 2) ^ 2 * d ^ (2 * K.Blast + 2) ≤ D0.contour hd ε / 4 := by
      refine le_trans ?_ hmega
      have : 1 ≤ (L₀).site + K.Bbuf + 5 := by omega
      calc 256 * (d + 2) ^ 2 * d ^ (2 * K.Blast + 2)
          = 256 * 1 * (d + 2) ^ 2 * d ^ (2 * K.Blast + 2) := by ring
        _ ≤ 256 * ((L₀).site + K.Bbuf + 5) * (d + 2) ^ 2 * d ^ (2 * K.Blast + 2) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this))
    omega
  calc P25.Masks.bitPrice L₀ ^ inspectSlope d K.Lblk * (1 / diskRad d K.Lblk) * D0.disc hd ε h p.B
      ≤ (A ^ 17) ^ inspectSlope d K.Lblk * A ^ (d + 2 * K.Lblk + 5) *
        (1 / (16 * A ^ D0.contour hd ε)) := by
        refine mul_le_mul (mul_le_mul (pow_le_pow_left₀ hbp_nn hbp _) hrad_inv
          (div_nonneg zero_le_one (diskRad_pos hd K.Lblk).le)
          (pow_nonneg (pow_nonneg hApos.le _) _)) hdisc_le (D0.disc_pos hd ε h p.B).le
          (mul_nonneg (pow_nonneg (pow_nonneg hApos.le _) _) (pow_nonneg hApos.le _))
    _ = A ^ (17 * inspectSlope d K.Lblk + (d + 2 * K.Lblk + 5)) / (16 * A ^ D0.contour hd ε) := by
        rw [← pow_mul, ← pow_add, mul_one_div]
    _ ≤ A ^ D0.contour hd ε / (16 * A ^ D0.contour hd ε) :=
        div_le_div_of_nonneg_right (pow_le_pow_right₀ hA1 hexp_le)
          (mul_nonneg (by norm_num) (pow_nonneg hApos.le _))
    _ = 1 / 16 := by field_simp [pow_ne_zero _ hApos.ne']
    _ ≤ 1 / 2 := by norm_num

lemma projCCplx_le_base_pow :
    let K := D0.layout hd ε
    projCCplx d K.Lblk K.Blast ≤ A ^ (5 * (d + 2) * d ^ K.Blast) := by
  dsimp only
  set L := (D0.layout hd ε).Lblk
  set B := (D0.layout hd ε).Blast
  have hLB : L ≤ B := Lblk_le_Blast hd ε
  have hA1 : (1 : ℝ) ≤ A := one_le_base hd ε h
  have hA18 : (18 : ℝ) ≤ A := eighteen_le_base hd ε h
  have hdA : (d : ℝ) ≤ A := d_le_base hd ε h
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have h1 : 2 * (1 + 2 * (d : ℝ) ^ B) ≤ A ^ (B + 1) := by
    have hdB : (1 : ℝ) ≤ (d : ℝ) ^ B := one_le_pow₀ hd1
    have h6 : 2 * (1 + 2 * (d : ℝ) ^ B) ≤ 6 * (d : ℝ) ^ B := by linarith
    calc 2 * (1 + 2 * (d : ℝ) ^ B) ≤ 6 * (d : ℝ) ^ B := h6
      _ ≤ A * A ^ B := mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) hdA B)
          (by positivity) (by linarith)
      _ = A ^ (B + 1) := by rw [pow_succ']
  have h2 : (5 * (d : ℝ)) ^ (2 * d ^ B) ≤ A ^ (4 * d ^ B) := by
    have h5d : 5 * (d : ℝ) ≤ A ^ 2 := by
      rw [sq]
      exact mul_le_mul ((by norm_num : (5 : ℝ) ≤ 18).trans hA18) hdA (Nat.cast_nonneg _) ((by norm_num : (0 : ℝ) ≤ 18).trans hA18)
    calc (5 * (d : ℝ)) ^ (2 * d ^ B) ≤ (A ^ 2) ^ (2 * d ^ B) :=
          pow_le_pow_left₀ (by positivity) h5d _
      _ = A ^ (4 * d ^ B) := by rw [← pow_mul]; congr 1; ring
  have h3 : 3 + (d : ℝ) ^ L * (400 * (10 : ℝ) ^ d) ^ L * 3 ≤ A ^ ((d + 4) * L + 1) := by
    have h400 : (400 : ℝ) ≤ A ^ 3 :=
      (by norm_num : (400 : ℝ) ≤ 18 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hA18 3)
    have h10d : (10 : ℝ) ^ d ≤ A ^ d := pow_le_pow_left₀ (by norm_num) (by linarith) d
    have hbase : (d : ℝ) * (400 * (10 : ℝ) ^ d) ≤ A ^ (d + 4) := by
      calc (d : ℝ) * (400 * (10 : ℝ) ^ d) ≤ A * (A ^ 3 * A ^ d) :=
            mul_le_mul hdA (mul_le_mul h400 h10d (by positivity) (by positivity))
              (by positivity) (by linarith)
        _ = A ^ (d + 4) := by rw [← pow_add, ← pow_succ']; congr 1; omega
    have hpow : (d : ℝ) ^ L * (400 * (10 : ℝ) ^ d) ^ L ≤ A ^ ((d + 4) * L) := by
      rw [← mul_pow]
      calc ((d : ℝ) * (400 * (10 : ℝ) ^ d)) ^ L ≤ (A ^ (d + 4)) ^ L :=
            pow_le_pow_left₀ (by positivity) hbase L
        _ = A ^ ((d + 4) * L) := by rw [← pow_mul]
    have hge1 : (1 : ℝ) ≤ (d : ℝ) ^ L * (400 * (10 : ℝ) ^ d) ^ L := by
      have : (1 : ℝ) ≤ 400 * (10 : ℝ) ^ d := by
        have : (1 : ℝ) ≤ (10 : ℝ) ^ d := one_le_pow₀ (by norm_num)
        linarith
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd1) (one_le_pow₀ this)
    calc 3 + (d : ℝ) ^ L * (400 * (10 : ℝ) ^ d) ^ L * 3
        ≤ 6 * ((d : ℝ) ^ L * (400 * (10 : ℝ) ^ d) ^ L) := by linarith
      _ ≤ A * A ^ ((d + 4) * L) :=
          mul_le_mul (by linarith) hpow (by positivity) (by linarith)
      _ = A ^ ((d + 4) * L + 1) := by rw [pow_succ']
  have hexp : (B + 1) + 4 * d ^ B + ((d + 4) * L + 1) ≤ 5 * (d + 2) * d ^ B := by
    have hBp : B ≤ d ^ B := (Nat.lt_pow_self (by omega : 1 < d)).le
    have hLp : L ≤ d ^ B := hLB.trans hBp
    have h1p : 1 ≤ d ^ B := Nat.one_le_pow _ _ (by omega)
    have ha : B + 2 ≤ (d + 2) * d ^ B := by
      calc B + 2 ≤ 3 * d ^ B := by omega
        _ ≤ (d + 2) * d ^ B := Nat.mul_le_mul_right _ (by omega)
    have hb' : 4 * d ^ B ≤ 2 * (d + 2) * d ^ B :=
      Nat.mul_le_mul_right _ (by omega)
    have hc : (d + 4) * L ≤ 2 * (d + 2) * d ^ B :=
      Nat.mul_le_mul (by omega) hLp
    have hsum : (B + 2) + 4 * d ^ B + (d + 4) * L ≤
        (d + 2) * d ^ B + 2 * (d + 2) * d ^ B + 2 * (d + 2) * d ^ B :=
      Nat.add_le_add (Nat.add_le_add ha hb') hc
    have hring : (d + 2) * d ^ B + 2 * (d + 2) * d ^ B + 2 * (d + 2) * d ^ B =
        5 * (d + 2) * d ^ B := by ring
    omega
  unfold projCCplx
  calc 2 * ((1 + 2 * (d : ℝ) ^ B) * (5 * (d : ℝ)) ^ (2 * d ^ B) *
        (3 + (d : ℝ) ^ L * (400 * (10 : ℝ) ^ d) ^ L * 3))
      = 2 * (1 + 2 * (d : ℝ) ^ B) * (5 * (d : ℝ)) ^ (2 * d ^ B) *
        (3 + (d : ℝ) ^ L * (400 * (10 : ℝ) ^ d) ^ L * 3) := by ring
    _ ≤ A ^ (B + 1) * A ^ (4 * d ^ B) * A ^ ((d + 4) * L + 1) :=
        mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by positivity) (by positivity)
    _ = A ^ ((B + 1) + 4 * d ^ B + ((d + 4) * L + 1)) := by rw [← pow_add, ← pow_add]
    _ ≤ A ^ (5 * (d + 2) * d ^ B) := pow_le_pow_right₀ hA1 hexp

/-- Exponent of `base hd ε h` covering both `D8.before` and `2 * changeDiskBound` for row `r`. -/
def diskExp (hd : 2 ≤ d) (ε : ℝ) (I : IRec2 d) (r : RowD) : ℕ :=
  match r.ch with
  | .fore => 1
  | .stop => 2 + (d + 3) * D5.stopGap I.base r.pos
  | _ => 2 * d + 7 + 5 * (d + 2) * d ^ (D0.layout hd ε).Blast + (d + 3) * (D4.mainLeg r).length

private lemma pow400_10_le_base (k : ℕ) :
    (400 * (10 : ℝ) ^ d) ^ k ≤ A ^ ((d + 3) * k) := by
  have hA18 : (18 : ℝ) ≤ A := eighteen_le_base hd ε h
  have h400 : (400 : ℝ) ≤ A ^ 3 :=
    (by norm_num : (400 : ℝ) ≤ 18 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hA18 3)
  have h10d : (10 : ℝ) ^ d ≤ A ^ d := pow_le_pow_left₀ (by norm_num) (by linarith) d
  have hbase : 400 * (10 : ℝ) ^ d ≤ A ^ (d + 3) := by
    calc 400 * (10 : ℝ) ^ d ≤ A ^ 3 * A ^ d := mul_le_mul h400 h10d (by positivity) (by positivity)
      _ = A ^ (d + 3) := by rw [← pow_add, add_comm]
  calc (400 * (10 : ℝ) ^ d) ^ k ≤ (A ^ (d + 3)) ^ k := pow_le_pow_left₀ (by positivity) hbase k
    _ = A ^ ((d + 3) * k) := by rw [← pow_mul]

private lemma short_prefactor_le (hb : VariationBumpBounds hd Q ε h) (r : RowD) :
    8 * (if r.ch = .mat then 136 * max bumpDerivMax 144 else 51 : ℝ) * 16 ^ (2 * (d + 1)) *
      projCCplx d (D0.layout hd ε).Lblk (D0.layout hd ε).Blast *
      (400 * (10 : ℝ) ^ d) ^ (D4.mainLeg r).length ≤
    A ^ (2 * d + 7 + 5 * (d + 2) * d ^ (D0.layout hd ε).Blast + (d + 3) * (D4.mainLeg r).length) := by
  have hA1 : (1 : ℝ) ≤ A := one_le_base hd ε h
  have hA18 : (18 : ℝ) ≤ A := eighteen_le_base hd ε h
  have hcoeff : 8 * (if r.ch = .mat then 136 * max bumpDerivMax 144 else 51 : ℝ) ≤ A ^ 5 := by
    split_ifs
    · have hmax : max bumpDerivMax 144 ≤ A ^ 2 :=
        max_le (hb.1.trans (by
          rw [sq]
          exact le_mul_of_one_le_left (zero_le_one.trans hA1) hA1))
          ((by norm_num : (144 : ℝ) ≤ 18 ^ 2).trans (pow_le_pow_left₀ (by norm_num) hA18 2))
      have h136 : (136 : ℝ) ≤ A ^ 2 := (by norm_num : (136:ℝ) ≤ 18 ^ 2).trans (pow_le_pow_left₀ (by norm_num) hA18 2)
      calc 8 * (136 * max bumpDerivMax 144) ≤ A * (A ^ 2 * A ^ 2) :=
            mul_le_mul (by linarith) (mul_le_mul h136 hmax (by positivity) (by positivity))
              (by positivity) (by linarith)
        _ = A ^ 5 := by ring
    · have h5 : (408 : ℝ) ≤ 18 ^ 5 := by norm_num
      exact (by norm_num : (8 * 51 : ℝ) ≤ 408).trans (h5.trans (pow_le_pow_left₀ (by norm_num) hA18 5))
  have h16 : (16 : ℝ) ^ (2 * (d + 1)) ≤ A ^ (2 * d + 2) := by
    rw [show 2 * (d + 1) = 2 * d + 2 by omega]
    exact pow_le_pow_left₀ (by norm_num) (by linarith) _
  have hproj := projCCplx_le_base_pow hd ε h
  have hleg := pow400_10_le_base hd ε h (D4.mainLeg r).length
  calc 8 * (if r.ch = .mat then 136 * max bumpDerivMax 144 else 51 : ℝ) * 16 ^ (2 * (d + 1)) *
        projCCplx d (D0.layout hd ε).Lblk (D0.layout hd ε).Blast *
        (400 * (10 : ℝ) ^ d) ^ (D4.mainLeg r).length
      ≤ A ^ 5 * A ^ (2 * d + 2) * A ^ (5 * (d + 2) * d ^ (D0.layout hd ε).Blast) *
        A ^ ((d + 3) * (D4.mainLeg r).length) :=
        mul_le_mul (mul_le_mul (mul_le_mul hcoeff h16 (by positivity) (by positivity)) hproj
          (projCCplx_nonneg _ _ _) (by positivity)) hleg (by positivity) (by positivity)
    _ = A ^ (2 * d + 7 + 5 * (d + 2) * d ^ (D0.layout hd ε).Blast + (d + 3) * (D4.mainLeg r).length) := by
        rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega

lemma changeDiskBound_mul2_le (x : Instc d) (a : D8.Request x)
    (hb : VariationBumpBounds hd Q ε h) :
    changeDiskBound hd ε x a * 2 ≤ A ^ diskExp hd ε a.recd a.inc.1 := by
  have hA18 : (18 : ℝ) ≤ A := eighteen_le_base hd ε h
  unfold changeDiskBound diskExp
  cases hch : a.inc.1.ch with
  | fore => simp only [pow_one]; linarith
  | stop =>
    have hge1 : (1 : ℝ) ≤ (400 * (10 : ℝ) ^ d) ^ (D5.stopGap a.recd.base a.inc.1.pos) :=
      one_le_pow₀ (by have : (1 : ℝ) ≤ (10 : ℝ) ^ d := one_le_pow₀ (by norm_num); linarith)
    have h20 : (20 : ℝ) ≤ A ^ 2 := (by norm_num : (20:ℝ) ≤ 18 ^ 2).trans (pow_le_pow_left₀ (by norm_num) hA18 2)
    calc (8 + 2 * (400 * (10 : ℝ) ^ d) ^ D5.stopGap a.recd.base a.inc.1.pos) * 2
        ≤ 20 * (400 * (10 : ℝ) ^ d) ^ D5.stopGap a.recd.base a.inc.1.pos := by linarith
      _ ≤ A ^ 2 * A ^ ((d + 3) * D5.stopGap a.recd.base a.inc.1.pos) :=
          mul_le_mul h20 (pow400_10_le_base hd ε h _) (by positivity) (by positivity)
      _ = A ^ (2 + (d + 3) * D5.stopGap a.recd.base a.inc.1.pos) := by rw [← pow_add]
  | phys | aux | mat =>
    have hpref := short_prefactor_le hd Q ε h hb a.inc.1
    simp only [hch] at hpref ⊢
    refine (le_of_eq ?_).trans hpref
    ring

lemma before_le_base_pow (p : Par) (x : Instc d) (w : Word d x.t) (hw : x.P.live w)
    (η : Ω L₀ p x) (I : IRec2 d) (r : RowD) (ht : r.term ≠ .z4) (i : D6.Index d x.t)
    (hb : VariationBumpBounds hd Q ε h) :
    ‖D8.before L₀ p x w η I r i‖ ≤ A ^ diskExp hd ε I r := by
  have hA18 : (18 : ℝ) ≤ A := eighteen_le_base hd ε h
  unfold diskExp
  cases hch : r.ch with
  | fore =>
    exact (fore_before_norm_le hd Q ε h p x w η I r hch i).trans (by simp only [pow_one]; linarith)
  | stop =>
    have h1 := stop_before_norm_le hd Q ε h p x w η I r hch i
    have hle : (25 * (5 : ℝ) ^ d) ^ D5.stopGap I.base r.pos ≤
        (400 * (10 : ℝ) ^ d) ^ D5.stopGap I.base r.pos :=
      pow_le_pow_left₀ (by positivity)
        (mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) d)
          (by positivity) (by norm_num)) _
    have hge1 : (1 : ℝ) ≤ (400 * (10 : ℝ) ^ d) ^ D5.stopGap I.base r.pos :=
      one_le_pow₀ (by have : (1 : ℝ) ≤ (10 : ℝ) ^ d := one_le_pow₀ (by norm_num); linarith)
    have h12 : (12 : ℝ) ≤ A ^ 2 := (by norm_num : (12:ℝ) ≤ 18 ^ 2).trans (pow_le_pow_left₀ (by norm_num) hA18 2)
    calc ‖D8.before L₀ p x w η I r i‖
        ≤ 4 * (2 + (25 * (5 : ℝ) ^ d) ^ D5.stopGap I.base r.pos) := h1
      _ ≤ 12 * (400 * (10 : ℝ) ^ d) ^ D5.stopGap I.base r.pos := by linarith
      _ ≤ A ^ 2 * A ^ ((d + 3) * D5.stopGap I.base r.pos) :=
          mul_le_mul h12 (pow400_10_le_base hd ε h _) (by positivity) (by positivity)
      _ = A ^ (2 + (d + 3) * D5.stopGap I.base r.pos) := by rw [← pow_add]
  | phys | aux | mat =>
    have h1 := short_before_norm_le hd Q ε h p x w hw η I r (by simp [hch]) ht i
    have hle_p := projC_le_projCCplx d (D0.layout hd ε).Lblk (D0.layout hd ε).Blast
    have hle_leg : (25 * (5 : ℝ) ^ d) ^ (D4.mainLeg r).length ≤
        (400 * (10 : ℝ) ^ d) ^ (D4.mainLeg r).length :=
      pow_le_pow_left₀ (by positivity)
        (mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) d)
          (by positivity) (by norm_num)) _
    have hcoeff : 0 ≤ (if r.ch = .mat then 136 * max bumpDerivMax 144 else 51 : ℝ) := by
      split_ifs <;> positivity
    have h2 : ‖D8.before L₀ p x w η I r i‖ ≤
        8 * (if r.ch = .mat then 136 * max bumpDerivMax 144 else 51 : ℝ) * 16 ^ (2 * (d + 1)) *
          projCCplx d (D0.layout hd ε).Lblk (D0.layout hd ε).Blast *
          (400 * (10 : ℝ) ^ d) ^ (D4.mainLeg r).length :=
      h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hle_p (by positivity)) hle_leg
        (by positivity) (mul_nonneg (by positivity) (projCCplx_nonneg _ _ _)))
    have hpref := short_prefactor_le hd Q ε h hb r
    exact h2.trans (by simpa only [hch] using hpref)

end Numerical

/-! ## 2. Leg lengths from `D4.routes`, `GoodRow`, and `D5.header`/`D5.window` lengths -/

section RowLengths

open ConcreteC (vEnc vDec)

private lemma mem_legEdges_iff {l : List ℕ} {e : Sym2 ℕ} :
    e ∈ legEdges l ↔ ∃ (i : ℕ) (h1 : i + 1 < l.length),
      e = Sym2.mk (l[i]'(by omega)) (l[i + 1]'h1) := by
  induction l with
  | nil => simp [legEdges]
  | cons a t ih =>
    cases t with
    | nil => simp [legEdges]
    | cons b t' =>
      simp only [legEdges, List.tail_cons, List.zip_cons_cons, List.map_cons, List.mem_cons]
      constructor
      · rintro (rfl | h)
        · exact ⟨0, by simp, rfl⟩
        · obtain ⟨i, hi, he⟩ := ih.mp h
          exact ⟨i + 1, by simp at hi ⊢; omega, he⟩
      · rintro ⟨i, hi, rfl⟩
        cases i with
        | zero => exact Or.inl rfl
        | succ i' =>
          exact Or.inr (ih.mpr ⟨i', by simp at hi ⊢; omega, rfl⟩)

private lemma legEdges_nodup_of_nodup {l : List ℕ} (hnd : l.Nodup) : (legEdges l).Nodup := by
  induction l with
  | nil => simp [legEdges]
  | cons a t ih =>
    cases t with
    | nil => simp [legEdges]
    | cons b t' =>
      simp only [legEdges, List.tail_cons, List.zip_cons_cons, List.map_cons, List.nodup_cons]
      have hnd_cons := List.nodup_cons.mp hnd
      refine ⟨?_, ih hnd_cons.2⟩
      intro hmem
      obtain ⟨i, hi, he⟩ := mem_legEdges_iff.mp hmem
      have ha_ne : a ∉ b :: t' := hnd_cons.1
      have hsym : a ∈ (s((b :: t')[i]'(by omega), (b :: t')[i + 1]'hi) : Sym2 ℕ) := by
        rw [← he]; exact Sym2.mem_mk_left a b
      rw [Sym2.mem_iff] at hsym
      rcases hsym with h1 | h1
      · exact ha_ne (h1 ▸ List.getElem_mem _)
      · exact ha_ne (h1 ▸ List.getElem_mem _)

private lemma legEdges_length (l : List ℕ) : (legEdges l).length = l.length - 1 := by
  cases l with
  | nil => simp [legEdges]
  | cons a t => simp [legEdges]

private lemma legEdges_tail_subset (l : List ℕ) : ∀ e ∈ legEdges l.tail, e ∈ legEdges l := by
  cases l with
  | nil => simp [legEdges]
  | cons a t =>
    cases t with
    | nil => simp [legEdges]
    | cons b t' =>
      intro e he; simp [legEdges] at he ⊢; exact Or.inr he

private lemma legEdges_dropLast_subset (l : List ℕ) :
    ∀ e ∈ legEdges l.dropLast, e ∈ legEdges l := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := mem_legEdges_iff.mp he
  have hdl : l.dropLast.length = l.length - 1 := List.length_dropLast
  have hi' : i + 1 < l.length := by omega
  refine mem_legEdges_iff.mpr ⟨i, hi', ?_⟩
  rw [List.getElem_dropLast, List.getElem_dropLast]

private lemma length_le_legEdges_card_add_three {vs : List ℕ} (hnd : vs.tail.dropLast.Nodup) :
    vs.length ≤ (legEdges vs).toFinset.card + 3 := by
  have h1 : vs.tail.dropLast.length - 1 = (legEdges vs.tail.dropLast).toFinset.card := by
    rw [List.toFinset_card_of_nodup (legEdges_nodup_of_nodup hnd), legEdges_length]
  have hsub : (legEdges vs.tail.dropLast).toFinset ⊆ (legEdges vs).toFinset := by
    intro e he
    rw [List.mem_toFinset] at he ⊢
    exact legEdges_tail_subset vs e (legEdges_dropLast_subset vs.tail e he)
  have hcard := card_le_card hsub
  have hlen : vs.tail.dropLast.length = vs.length - 2 := by
    rw [List.length_dropLast, List.length_tail]; omega
  omega

private lemma tail_append_nodup {α : Type*} {pre : List α} {z : α}
    (hpre : pre.tail.Nodup) (hz : z ∉ pre.tail) : (pre ++ [z]).tail.Nodup := by
  cases pre with
  | nil => simp
  | cons a t =>
    simp only [List.cons_append, List.tail_cons] at hpre hz ⊢
    exact List.nodup_append.mpr ⟨hpre, List.nodup_singleton z, fun x hx y hy hxy =>
      hz (by rw [List.mem_singleton.mp hy] at hxy; rwa [← hxy])⟩

private lemma routes_tail_dropLast_nodup {d : ℕ} (x : Instc d) (pin : Bool) :
    ∀ (fuel : ℕ) (pre : List x.V) (z : x.V), pre.tail.Nodup → z ∉ pre.tail →
      ∀ p ∈ D4.routes x pin fuel pre z, p.tail.dropLast.Nodup
  | 0, pre, z, hpre, hz, p, hp => by
      simp only [D4.routes, List.mem_singleton] at hp
      subst hp
      exact (tail_append_nodup hpre hz).sublist (List.dropLast_sublist _)
  | n + 1, pre, z, hpre, hz, p, hp => by
      have hpath : (pre ++ [z]).tail.Nodup := tail_append_nodup hpre hz
      simp only [D4.routes, List.mem_cons, List.mem_flatMap] at hp
      rcases hp with rfl | ⟨y, _, hy⟩
      · exact hpath.sublist (List.dropLast_sublist _)
      · split_ifs at hy with hym hpin
        · simp only [List.mem_singleton] at hy
          subst hy
          have hne : pre ++ [z] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
          have htail : ((pre ++ [z]) ++ [y]).tail.dropLast = (pre ++ [z]).tail := by
            cases hq : pre ++ [z] with
            | nil => exact absurd hq hne
            | cons a t => simp
          rw [htail]; exact hpath
        · simp at hy
        · have hy' : y ∉ (pre ++ [z]).tail := fun h => hym (List.mem_of_mem_tail h)
          exact routes_tail_dropLast_nodup x pin n (pre ++ [z]) y hpath hy' p hy

private lemma arms_leg_len_le {d : ℕ} (x : Instc d) (w : Word d x.t) (i : ℕ) (s : Fin d)
    (pin : Bool) {p : List x.V} (hp : p ∈ D4.arms x w i s pin) :
    (p.map vEnc).length ≤ (legEdges (p.map vEnc)).toFinset.card + 3 := by
  unfold D4.arms at hp
  cases hs : D4.slotRoot x w i s with
  | none => simp [hs] at hp
  | some y =>
    simp only [hs] at hp
    have hnd : p.tail.dropLast.Nodup :=
      routes_tail_dropLast_nodup x pin (Fintype.card x.V) [SCB25.bareVtx x.P w i] y (by simp) (by simp) p hp
    have hnd_enc : (p.map vEnc).tail.dropLast.Nodup := by
      have heq : (p.map vEnc).tail.dropLast = p.tail.dropLast.map vEnc := by
        rw [← List.map_tail, ← List.map_dropLast]
      rw [heq]
      exact hnd.map (fun u v huv => by
        have := congrArg (vDec x.P) huv; simpa [ConcreteC.vDec_vEnc] using this)
    exact length_le_legEdges_card_add_three hnd_enc

/-- Structural properties carried by every row of a recorded frame (preserved by `D4.arrows`). -/
def GoodRow {d : ℕ} (q : D4.Inc d) : Prop :=
  q.1.legs.length ≤ 2 ∧
  q.1.traj = legsEdgeCount q.1 ∧
  (∀ vs ∈ q.1.legs, vs.length ≤ q.1.kappa + 3) ∧
  q.1.slot.getD d ≤ d ∧
  (q.1.term ≠ .z4 → q.1.rho = 0) ∧
  (q.1.ch = .stop → q.2.nm = none ∧ q.1.legs = [] ∧ q.1.alt = none)

private lemma inputs_good {d : ℕ} (x : Instc d) (w : Word d x.t) (i : ℕ) (s : Fin d) (z : x.V)
    {e : x.V × x.V} {u : List (List ℕ)} (h : (e, u) ∈ D4.inputs x w i s z) :
    u.length ≤ 1 ∧ ∀ vs ∈ u, vs.length ≤ (legEdges vs).toFinset.card + 3 := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨a, _, ha⟩ := List.mem_map.mp h
    cases ha; exact ⟨Nat.zero_le 1, fun _ h => by cases h⟩
  · obtain ⟨path, hpath, hfm⟩ := List.mem_filterMap.mp h
    cases hrev : path.reverse with
    | nil => simp [hrev] at hfm
    | cons v rest =>
      cases rest with
      | nil => simp [hrev] at hfm
      | cons a rest' =>
        simp only [hrev] at hfm
        by_cases hnear : (v, a) ∈ SC.Cover.incTags x.P.GS z
        · simp [hnear] at hfm
        · simp only [if_neg hnear, Option.some.injEq, Prod.mk.injEq] at hfm
          obtain ⟨_, rfl⟩ := hfm
          exact ⟨le_rfl, fun vs hvs => by
            rw [List.mem_singleton.mp hvs]; exact arms_leg_len_le x w i s true hpath⟩

private lemma outputs_good {d : ℕ} (x : Instc d) (w : Word d x.t) (i : ℕ) (s : Fin d)
    {r : RowD} (hr : r ∈ D4.outputs x w i s) :
    r.legs.length ≤ 2 ∧ (∀ vs ∈ r.legs, vs.length ≤ (legEdges vs).toFinset.card + 3) ∧
    r.slot = some s.val ∧ r.pos = i ∧ r.ch ≠ .stop ∧ r.rho = 0 := by
  obtain ⟨path, hpath, ha⟩ := List.mem_flatMap.mp hr
  have hmain := arms_leg_len_le x w i s false hpath
  rcases List.mem_cons.mp ha with rfl | ha
  · refine ⟨by simp, fun vs hvs => ?_, rfl, rfl, by simp [D4.vacant], rfl⟩
    rw [List.mem_singleton.mp hvs]; exact hmain
  obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp ha
  rcases List.mem_cons.mp hu with rfl | hu
  · refine ⟨by simp, fun vs hvs => ?_, rfl, rfl, by simp, rfl⟩
    rw [List.mem_singleton.mp hvs]; exact hmain
  obtain ⟨⟨e, test⟩, htest, he⟩ := List.mem_filterMap.mp hu
  dsimp only at he
  by_cases hqe : u = e
  · simp [hqe] at he
  · simp only [if_neg hqe, Option.some.injEq] at he
    subst he
    obtain ⟨hlen, htest_le⟩ := inputs_good x w i s _ htest
    refine ⟨by simp; omega, fun vs hvs => ?_, rfl, rfl, by simp, rfl⟩
    rcases List.mem_cons.mp hvs with rfl | hvs
    · exact hmain
    · exact htest_le vs hvs

private lemma alternatives_keep {N : ℕ} {dir : Bool} {r q : RowD}
    (h : q ∈ D4.alternatives N dir r) :
    q.legs = r.legs ∧ q.slot = r.slot ∧ q.pos = r.pos ∧ q.ch = r.ch ∧ q.rho = r.rho := by
  rcases List.mem_cons.mp h with rfl | h
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  split_ifs at h
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · cases h

private lemma terms_good {d : ℕ} (L : Plan d) (x : Instc d) (w : Word d x.t) (s : Fin d)
    (dir : Bool) (gap : ℕ) {raw q : RowD} (h : q ∈ D4.terms L x w s dir gap raw) :
    q.legs = raw.legs ∧ q.slot = raw.slot ∧ q.pos = raw.pos ∧ q.ch = raw.ch ∧
    q.alt = raw.alt ∧ q.traj = legsEdgeCount q ∧ (q.term ≠ .z4 → q.rho = raw.rho) := by
  rcases List.mem_cons.mp h with rfl | h
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  rcases List.mem_append.mp h with h | h
  · cases hch : raw.ch <;> simp only [hch] at h
    · rcases List.mem_append.mp h with h | h
      · split_ifs at h
        · cases h
        · rw [List.mem_singleton.mp h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
      · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun hne => absurd rfl hne⟩

private lemma legEdges_card_le_legsEdgeCount {r : RowD} {vs : List ℕ} (hvs : vs ∈ r.legs) :
    (legEdges vs).toFinset.card ≤ legsEdgeCount r := by
  unfold legsEdgeCount
  refine card_le_card fun e he => ?_
  rw [List.mem_toFinset] at he ⊢
  exact List.mem_flatMap.mpr ⟨vs, hvs, he⟩

lemma atSlot_good {d : ℕ} (L : Plan d) (x : Instc d) (w : Word d x.t) (wd i : ℕ)
    (name : Option (TieName d)) (s : Fin d) {q : D4.Inc d}
    (hq : q ∈ D4.atSlot L x w wd i name s) :
    GoodRow q ∧ q.1.pos = i ∧ q.1.ch ≠ .stop ∧ q.2.nm = name := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  obtain ⟨v, hv, hv'⟩ := List.mem_flatMap.mp hr
  obtain ⟨u, hu, hu'⟩ := List.mem_flatMap.mp hv
  obtain ⟨hlegs, hslot, hpos, hch, _, htraj, hrho⟩ := terms_good L x w s _ 0 hv'
  obtain ⟨hl2, hs2, hp2, hc2, hrho2⟩ := alternatives_keep hu'
  have hu_props : u.legs.length ≤ 2 ∧ (∀ vs ∈ u.legs, vs.length ≤ (legEdges vs).toFinset.card + 3) ∧
      u.slot = some s.val ∧ u.pos = i ∧ u.ch ≠ .stop ∧ u.rho = 0 := by
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ⟨by simp [D4.vacant], fun _ h => (by simp [D4.vacant] at h), rfl, rfl,
        by simp [D4.vacant], rfl⟩
    · exact outputs_good x w i s hu
  have hrho_v : v.rho = 0 := hrho2.trans hu_props.2.2.2.2.2
  refine ⟨⟨?_, htraj, fun vs hvs => ?_, ?_, fun hne => (hrho hne).trans hrho_v,
      fun hst => absurd (hch.trans hc2 ▸ hst) hu_props.2.2.2.2.1⟩,
    hpos.trans (hp2.trans hu_props.2.2.2.1), fun hst => hu_props.2.2.2.2.1 ((hch.trans hc2).symm.trans hst), rfl⟩
  · change r.legs.length ≤ 2; rw [hlegs, hl2]; exact hu_props.1
  · have hvs' : vs ∈ u.legs := by rw [← hl2, ← hlegs]; exact hvs
    have h1 := hu_props.2.1 vs hvs'
    have h2 : (legEdges vs).toFinset.card ≤ legsEdgeCount r := legEdges_card_le_legsEdgeCount hvs
    have h3 : r.traj ≤ r.kappa := by unfold RowD.kappa; omega
    change vs.length ≤ r.kappa + 3; omega
  · change r.slot.getD d ≤ d; rw [hslot, hs2, hu_props.2.2.1]; exact s.isLt.le

lemma stopped_good {d : ℕ} (L : Plan d) (x : Instc d) (w : Word d x.t) (ij : D4.Span)
    {q : D4.Inc d} (hq : q ∈ D4.stopped L x w ij) :
    GoodRow q ∧ q.1.pos = ij.1 ∧ q.1.ch = .stop ∧ q.2.nm = none := by
  unfold D4.stopped at hq
  dsimp only at hq
  split_ifs at hq with hi
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    obtain ⟨hlegs, hslot, hpos, hch, halt, htraj, hrho⟩ := terms_good L x w _ true _ hr
    refine ⟨⟨?_, htraj, ?_, ?_, fun hne => hrho hne, fun _ => ⟨rfl, hlegs, halt⟩⟩, hpos, hch, rfl⟩
    · change r.legs.length ≤ 2; rw [hlegs]; simp [D4.vacant]
    · intro vs hvs; change vs ∈ r.legs at hvs; rw [hlegs] at hvs; cases hvs
    · change r.slot.getD d ≤ d; rw [hslot]; exact (AH.N.RD8S.slotL _).isLt.le
  · cases hq

lemma arrows_preserve {d : ℕ} (x : Instc d) (w : Word d x.t)
    (ds : List (D4.Declaration x.V)) (rs : List (D4.Inc d)) {q r : D4.Inc d}
    (hr : r ∈ D4.arrows x w ds rs q) :
    r.1.pos = q.1.pos ∧ r.1.ch = q.1.ch ∧ r.1.term = q.1.term ∧ r.1.alt = q.1.alt ∧
    r.1.traj = q.1.traj ∧ r.1.rho = q.1.rho ∧ r.1.qry = q.1.qry ∧ r.1.slot = q.1.slot ∧
    r.1.site = q.1.site ∧ r.1.legs = q.1.legs ∧ r.1.phase = q.1.phase ∧
    r.1.matIO = q.1.matIO ∧ r.2.nm = q.2.nm ∧ r.1.kappa = q.1.kappa := by
  unfold D4.arrows at hr
  split_ifs at hr
  · obtain ⟨a, _, ha⟩ := List.mem_filterMap.mp hr
    unfold D4.matchInput at ha
    obtain ⟨⟨b, e⟩, _, ha⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨⟨u, c⟩, _, ha⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨z, _, ha⟩ := Option.bind_eq_some_iff.mp ha
    cases ha
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · cases htag : D4.tagOf x q.1 with
    | none => simp [htag] at hr
    | some a =>
      simp only [htag] at hr
      obtain ⟨D, _, ha⟩ := List.mem_filterMap.mp hr
      unfold D4.land at ha
      obtain ⟨z, _, ha⟩ := Option.bind_eq_some_iff.mp ha
      obtain ⟨⟨f, n⟩, _, ha⟩ := Option.bind_eq_some_iff.mp ha
      cases ha
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [List.mem_singleton.mp hr]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### `D5.header` and `D5.window` bit-length bounds -/

private lemma tally_length (n : ℕ) : (D5.tally n).length = n + 1 := by
  simp [D5.tally]

private lemma fields_length (ns : List ℕ) : (D5.fields ns).length = ns.sum + ns.length := by
  induction ns with
  | nil => simp [D5.fields]
  | cons a t ih => simp only [D5.fields, List.flatMap_cons, List.length_append, tally_length,
      List.sum_cons, List.length_cons]; unfold D5.fields at ih; omega

lemma vector_length (ns : List ℕ) : (D5.vector ns).length = 2 * ns.length + ns.sum + 1 := by
  simp only [D5.vector, List.length_append, tally_length, fields_length]; omega

private lemma port_le {d : ℕ} (x : Instc d) (u v : x.V) : D5.port x u v ≤ d + 1 := by
  unfold D5.port
  refine List.idxOf_le_length.trans ?_
  rw [Finset.length_toList, SimpleGraph.card_neighborFinset_eq_degree]
  exact x.P.GS_degree_le u

private lemma walk_length_le {d : ℕ} (x : Instc d) (vs : List x.V) :
    (D5.walk x vs).length ≤ (d + 3) * vs.length + 1 := by
  unfold D5.walk
  rw [vector_length]
  have hlen : (vs.zipWith (D5.port x) vs.tail).length ≤ vs.length := by
    rw [List.length_zipWith]; exact min_le_left _ _
  have hsum : (vs.zipWith (D5.port x) vs.tail).sum ≤ (d + 1) * vs.length := by
    have hmem : ∀ a ∈ vs.zipWith (D5.port x) vs.tail, a ≤ d + 1 := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      rw [List.getElem_zipWith]
      exact port_le x _ _
    calc (vs.zipWith (D5.port x) vs.tail).sum
        ≤ (vs.zipWith (D5.port x) vs.tail).length * (d + 1) := List.sum_le_card_nsmul _ _ hmem
      _ ≤ vs.length * (d + 1) := Nat.mul_le_mul_right _ hlen
      _ = (d + 1) * vs.length := Nat.mul_comm _ _
  have : 2 * (vs.zipWith (D5.port x) vs.tail).length + (vs.zipWith (D5.port x) vs.tail).sum + 1 ≤
      2 * vs.length + (d + 1) * vs.length + 1 := by omega
  calc _ ≤ 2 * vs.length + (d + 1) * vs.length + 1 := this
    _ = (d + 3) * vs.length + 1 := by ring

private lemma incidence_length_le {d : ℕ} (x : Instc d) (z : x.V) (e : ℕ) :
    (D5.incidence x z e).length ≤ d + 3 := by
  unfold D5.incidence
  rcases D4.undart x e with ⟨u, v⟩
  dsimp only
  have h1 := port_le x z u
  have h2 := port_le x z v
  split_ifs <;> simp only [List.length_cons, tally_length] <;> omega

private lemma output_length_le {d : ℕ} (x : Instc d) {q : D4.Inc d} (hg : GoodRow q) :
    (D5.output x q.1).length ≤ (2 * d + 6) * q.1.kappa + 8 * d + 29 := by
  unfold D5.output
  simp only [List.length_append, tally_length, List.length_flatMap]
  have hlegs_sum : (q.1.legs.map fun vs => (D5.walk x (vs.map (vDec x.P))).length).sum ≤
      2 * ((d + 3) * (q.1.kappa + 3) + 1) := by
    have hmem : ∀ n ∈ q.1.legs.map (fun vs => (D5.walk x (vs.map (vDec x.P))).length),
        n ≤ (d + 3) * (q.1.kappa + 3) + 1 := by
      intro n hn
      obtain ⟨vs, hvs, rfl⟩ := List.mem_map.mp hn
      refine (walk_length_le x _).trans ?_
      rw [List.length_map]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (hg.2.2.1 vs hvs)) 1
    calc _ ≤ (q.1.legs.map fun vs => (D5.walk x (vs.map (vDec x.P))).length).length *
            ((d + 3) * (q.1.kappa + 3) + 1) := List.sum_le_card_nsmul _ _ hmem
      _ = q.1.legs.length * ((d + 3) * (q.1.kappa + 3) + 1) := by rw [List.length_map]
      _ ≤ 2 * ((d + 3) * (q.1.kappa + 3) + 1) := Nat.mul_le_mul_right _ hg.1
  have hsuf : (match q.1.matIO with
      | some (a, b) => D5.incidence x (vDec x.P (q.1.site.getD 0)) a ++
          if q.1.legs.length = 1 then D5.incidence x (vDec x.P (q.1.site.getD 0)) b else []
      | none => q.1.phase.toList.flatMap (D5.incidence x (vDec x.P (q.1.site.getD 0)))).length ≤
      2 * (d + 3) := by
    cases q.1.matIO with
    | some ab =>
      simp only [List.length_append]
      split_ifs
      · linarith [incidence_length_le x (vDec x.P (q.1.site.getD 0)) ab.1,
          incidence_length_le x (vDec x.P (q.1.site.getD 0)) ab.2]
      · simp only [List.length_nil, add_zero]
        linarith [incidence_length_le x (vDec x.P (q.1.site.getD 0)) ab.1]
    | none =>
      cases q.1.phase with
      | none => simp
      | some ph =>
        simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        linarith [incidence_length_le x (vDec x.P (q.1.site.getD 0)) ph]
  have hlen_le : q.1.legs.length + 1 ≤ 3 := by have := hg.1; omega
  calc (q.1.legs.length + 1) +
        (q.1.legs.map fun vs => (D5.walk x (vs.map (vDec x.P))).length).sum +
        (match q.1.matIO with
        | some (a, b) => D5.incidence x (vDec x.P (q.1.site.getD 0)) a ++
            if q.1.legs.length = 1 then D5.incidence x (vDec x.P (q.1.site.getD 0)) b else []
        | none => q.1.phase.toList.flatMap (D5.incidence x (vDec x.P (q.1.site.getD 0)))).length
      ≤ 3 + 2 * ((d + 3) * (q.1.kappa + 3) + 1) + 2 * (d + 3) :=
        Nat.add_le_add (Nat.add_le_add hlen_le hlegs_sum) hsuf
    _ = (2 * d + 6) * q.1.kappa + 8 * d + 29 := by ring

private lemma rho_le_kappa {q : D4.Inc d} (hg : GoodRow q) : q.1.rho ≤ q.1.kappa := by
  by_cases hz : q.1.term = .z4
  · unfold RowD.kappa; rw [hz]; dsimp only; omega
  · rw [hg.2.2.2.2.1 hz]; exact Nat.zero_le _

lemma alt_le_kappa (r : RowD) : (r.alt.map Prod.fst).getD 0 ≤ r.kappa := by
  unfold RowD.kappa
  cases r.alt with
  | none => simp
  | some p => simp only [Option.map_some, Option.getD_some]; omega

lemma header_length_le {d : ℕ} (x : Instc d) (I : IRec2 d) {q : D4.Inc d} (hg : GoodRow q) :
    (D5.header x I q).length ≤
      (2 * d + 8) * q.1.kappa + 9 * d + 46 +
      (D5.extents I.base q.1).1 + (D5.extents I.base q.1).2 +
      (if q.1.ch = .stop then D5.stopGap I.base q.1.pos else 0) +
      (D5.vector (D5.own I q)).length := by
  unfold D5.header
  dsimp only
  simp only [List.length_append, fields_length, List.sum_cons, List.sum_nil, List.length_cons,
    List.length_nil]
  have hrole : (q.2.nm.map fun n => D4.roleNo n.role).getD 0 ≤ 3 := by
    cases q.2.nm with
    | none => simp
    | some n => simp only [Option.map_some, Option.getD_some]; cases n.role <;> decide
  have hch : D5.channel q.1.ch ≤ 4 := by cases q.1.ch <;> decide
  have hslot : q.1.slot.getD d ≤ d := hg.2.2.2.1
  have hrho : q.1.rho ≤ q.1.kappa := rho_le_kappa hg
  have hout := output_length_le x hg
  have hkap : (2 * d + 6) * q.1.kappa + 2 * q.1.kappa = (2 * d + 8) * q.1.kappa := by ring
  cases ha : q.1.alt with
  | none =>
    simp only [List.length_cons, List.length_nil]
    omega
  | some p =>
    simp only [List.length_append, List.length_cons, List.length_nil, tally_length]
    have := alt_le_kappa q.1; rw [ha] at this
    simp only [Option.map_some, Option.getD_some] at this
    omega

private lemma bbSeg_length {V : Type*} (v : ℕ → V) (i o : ℕ) :
    (SCShort.bbSeg v i o).length = (if i ≤ o then o - i + 1 else i - o + 1) := by
  unfold SCShort.bbSeg
  split_ifs <;> simp

lemma window_length_le {d : ℕ} (L : Plan d) (x : Instc d) (w : Word d x.t)
    (I : IRec2 d) {q : D4.Inc d} (hg : GoodRow q) (hpos : q.1.pos ≤ x.t) :
    (D5.window L x w I.base q.1).length ≤
      (d + 3) * ((D5.extents I.base q.1).1 + (D5.extents I.base q.1).2 +
        4 * q.1.kappa + 2 * L.block.Bbuf + 12) + 4 := by
  set ex := D5.extents I.base q.1
  set rad := 2 * (1 + q.1.rho) + L.block.Bbuf + 2
  set a := q.1.pos - max (ex.1 + 1) rad
  set b := min x.t (q.1.pos + max (ex.2 + 1) rad)
  have hwin : (D5.window L x w I.base q.1).length =
      2 + (D5.walk x (SCShort.bbSeg (SCB25.bareVtx x.P w) q.1.pos a)).length +
        (D5.walk x (SCShort.bbSeg (SCB25.bareVtx x.P w) q.1.pos b)).length := by
    unfold D5.window
    simp only [List.length_append, List.length_cons, List.length_nil]
    rfl
  rw [hwin]
  have ha_le : a ≤ q.1.pos := Nat.sub_le _ _
  have hba_len : (SCShort.bbSeg (SCB25.bareVtx x.P w) q.1.pos a).length ≤ ex.1 + rad + 2 := by
    rw [bbSeg_length]
    split_ifs <;> omega
  have hb_ge : q.1.pos ≤ b := le_min hpos (Nat.le_add_right _ _)
  have hb_le : b ≤ q.1.pos + max (ex.2 + 1) rad := min_le_right _ _
  have hbb_len : (SCShort.bbSeg (SCB25.bareVtx x.P w) q.1.pos b).length ≤ ex.2 + rad + 2 := by
    rw [bbSeg_length, if_pos hb_ge]; omega
  have hwa := (walk_length_le x _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hba_len) 1)
  have hwb := (walk_length_le x _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hbb_len) 1)
  have hrho : q.1.rho ≤ q.1.kappa := rho_le_kappa hg
  have hrad : rad ≤ 2 * q.1.kappa + L.block.Bbuf + 4 := by dsimp only [rad]; omega
  have hsum : (ex.1 + rad + 2) + (ex.2 + rad + 2) ≤ ex.1 + ex.2 + 4 * q.1.kappa + 2 * L.block.Bbuf + 12 := by
    omega
  have hmul : (d + 3) * (ex.1 + rad + 2) + (d + 3) * (ex.2 + rad + 2) ≤
      (d + 3) * (ex.1 + ex.2 + 4 * q.1.kappa + 2 * L.block.Bbuf + 12) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hsum
  omega

end RowLengths


end CritFPTAS.CA1V2J.P25.altAgy.RowsZ4Bounds
end
