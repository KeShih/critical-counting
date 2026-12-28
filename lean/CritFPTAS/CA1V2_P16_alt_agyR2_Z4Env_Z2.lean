import CritFPTAS.CA1V2_D0Layout
import CritFPTAS.GeomG2Final
import CritFPTAS.SCLevelsFinal
import CritFPTAS.SCCutsPreFinal
import CritFPTAS.SCShortFinal

/-!
# CA-1 v2, P16 (`altAgyR2`). Explicit `(G2)` and `(Z2)` bounds at concrete `D0` parameters

Replays the public nodes `GeomG2.N.{row_max, col, first_simple, first_loop, row_good}`,
`SCLevels.{lv_n5, lv_n6}`, `SCCutsPre.p4`, and `SCShort.{cancel_join, witness_cap}` to expose
the EXACT quantitative parameters of `(G2)` and `(Z2)` that `GeomG2.g2` and `SCShort.z2_bounds`
existentially hide:

* `δ₀ = GeomG2.delta0 Cm` (`= SCGeom.gammaG1 Cm / 100`), matching `D0.deltaZ1 ≤ delta0 Cm`;
* `κ = SCGeom.gammaG1 Cm / 128 * Real.log d`, matching `decRate * log d + 2 * aZ2 * Cp < κ`.

This yields **`z2_explicit_at_D0`**: at the exact `D0` parameters `(δ = D0.deltaZ1, lam = decRate,
a = aZ2, Cm = D0.CmT, Cp = D0.CpT, Cdisp = D0.Cdisp, Blast = 4*(Lblk+bblk+2))`, an explicit
constant `C_Z2 ≥ 0` and explicit vector `bstar : ℕ → ℝ` satisfying:
1. `∑ i ∈ range (N + 1), bstar i ^ 2 ≤ C_Z2 * SCLevels.zN5 G d (SCLevels.bbList v N)`,
2. `∀ i ≤ N, exp (aZ2 * (1 + rho i)) * z1W ... [] ≤ bstar i`,
3. `∑ i ∈ range (N + 1), exp (aZ2 * (1 + rho i)) * z1W ... [] ≤ C_Z2 * Ostar.card`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgyR2

open Finset AH CA2 SC.Phi SC.Proj SCShort GeomG2
open Probe2Layout Probe2Layout.PTree

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

/-! ## The two rates fixed by the layout -/
section LayoutRates
variable {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)

/-- Decay rate `dec = D0.beta / (4 log d)` independent of `Q`. -/
def decRate : ℝ := D0.beta hd ε / (4 * Real.log d)

/-- `(Z2)` exponential cap rate `a = log d / (400000 * Cp)`. -/
def aZ2 : ℝ := Real.log d / (400000 * (D0.cap hd ε : ℝ))

/-- `(Z8)` growth rate `η = a / 4`. -/
def etaZ8 : ℝ := aZ2 hd ε / 4

/-- `(Z8)` shortening-rate parameter `ε = min (dec / 2) (η / (6 log d))`
(matches `SCShortN_z8_slot.lean:94`). -/
def epsZ8 : ℝ := min (decRate hd ε / 2) (etaZ8 hd ε / (6 * Real.log d))

include h in
lemma decRate_pos : 0 < decRate hd ε := by
  have hlog := ConcreteCA1.L.log_pos_of_two_le hd
  have hb := D0.beta_pos hd h
  unfold decRate; positivity

lemma aZ2_pos : 0 < aZ2 hd ε := by
  have hlog := ConcreteCA1.L.log_pos_of_two_le hd
  have hcp : (0 : ℝ) < (D0.cap hd ε : ℝ) := by
    have := D0.cap_ge hd ε; exact_mod_cast (by omega : 0 < D0.cap hd ε)
  unfold aZ2; positivity

include h in
lemma beta_le_tiny_log : D0.beta hd ε ≤ Real.log d / (10 ^ 12 : ℝ) := by
  have hlog := ConcreteCA1.L.log_pos_of_two_le hd
  have he := D0.early_pos hd h
  have hbeta : D0.beta hd ε ≤ D0.gain hd ε / 64 := min_le_right _ _
  have hdelta_pos : 0 < ConcreteCA1.L.deltaT d (D0.early hd ε) :=
    (ConcreteCA1.L.paramOK_T hd he).1
  have hdelta_le : ConcreteCA1.L.deltaT d (D0.early hd ε) ≤ ConcreteCA1.L.gammaT / 100 :=
    min_le_right _ _
  have hinv : (38800 : ℝ) ≤ 1 / ConcreteCA1.L.deltaT d (D0.early hd ε) := by
    rw [le_div_iff₀ hdelta_pos]
    have hg : ConcreteCA1.L.gammaT / 100 = (1 : ℝ) / 38800 := by
      unfold ConcreteCA1.L.gammaT ConcreteCA1.L.CmT; norm_num
    linarith
  have hslope : (38800 : ℝ) ≤ (D0.slope hd ε : ℝ) := by
    have hc : 1 / ConcreteCA1.L.deltaT d (D0.early hd ε) ≤ (D0.slope hd ε : ℝ) :=
      Nat.le_ceil _
    linarith
  have hslope_pos : (0 : ℝ) < (D0.slope hd ε : ℝ) := by linarith
  have hgain_le : D0.gain hd ε / 64 ≤ Real.log d / (10 ^ 12 : ℝ) := by
    unfold D0.gain SCGeom.kappaGeo SCGeom.c1G7 ConcreteCA1.L.gammaT ConcreteCA1.L.CmT
    have hnum : (1 / (4 * (97 : ℝ))) * ((1 / (4 * (97 : ℝ))) ^ 2 / 256) / (6 * (D0.slope hd ε : ℝ)) ≤
        (1 / (4 * (97 : ℝ))) * ((1 / (4 * (97 : ℝ))) ^ 2 / 256) / (6 * 38800) := by
      gcongr
    have hconst : (1 / (4 * (97 : ℝ))) * ((1 / (4 * (97 : ℝ))) ^ 2 / 256) / (6 * 38800) / 64 ≤
        1 / (10 ^ 12 : ℝ) := by norm_num
    calc (1 / (4 * (97 : ℝ))) * ((1 / (4 * (97 : ℝ))) ^ 2 / 256) / (6 * (D0.slope hd ε : ℝ)) *
            Real.log d / 64
        ≤ (1 / (4 * (97 : ℝ))) * ((1 / (4 * (97 : ℝ))) ^ 2 / 256) / (6 * 38800) *
            Real.log d / 64 := by
          have : 0 ≤ Real.log d / 64 := by positivity
          calc _ = (1 / (4 * (97 : ℝ))) * ((1 / (4 * (97 : ℝ))) ^ 2 / 256) /
                  (6 * (D0.slope hd ε : ℝ)) * (Real.log d / 64) := by ring
            _ ≤ (1 / (4 * (97 : ℝ))) * ((1 / (4 * (97 : ℝ))) ^ 2 / 256) /
                  (6 * 38800) * (Real.log d / 64) := mul_le_mul_of_nonneg_right hnum this
            _ = _ := by ring
      _ = ((1 / (4 * (97 : ℝ))) * ((1 / (4 * (97 : ℝ))) ^ 2 / 256) / (6 * 38800) / 64) *
            Real.log d := by ring
      _ ≤ (1 / (10 ^ 12 : ℝ)) * Real.log d := mul_le_mul_of_nonneg_right hconst hlog.le
      _ = Real.log d / (10 ^ 12 : ℝ) := by ring
  exact hbeta.trans hgain_le

lemma deltaZ1_le_delta0 :
    (D0.layout hd ε).deltaZ1 ≤ GeomG2.delta0 ConcreteCA1.L.CmT := by
  change ConcreteCA1.L.deltaT d (D0.early hd ε) ≤ SCGeom.gammaG1 ConcreteCA1.L.CmT / 100
  exact (min_le_right _ _).trans_eq rfl

include h in
lemma dec_add_two_aZ2_lt_kappaG2 :
    decRate hd ε * Real.log d + 2 * aZ2 hd ε * (D0.cap hd ε : ℝ) <
      SCGeom.gammaG1 ConcreteCA1.L.CmT / 128 * Real.log d := by
  have hlog := ConcreteCA1.L.log_pos_of_two_le hd
  have hcp0 : (0 : ℝ) < (D0.cap hd ε : ℝ) := by
    have := D0.cap_ge hd ε; exact_mod_cast (by omega : 0 < D0.cap hd ε)
  have h1 : decRate hd ε * Real.log d = D0.beta hd ε / 4 := by
    unfold decRate; field_simp [hlog.ne']
  have h2 : 2 * aZ2 hd ε * (D0.cap hd ε : ℝ) = Real.log d / 200000 := by
    unfold aZ2; field_simp [hcp0.ne']; ring
  have h3 := beta_le_tiny_log hd ε h
  have hg : SCGeom.gammaG1 ConcreteCA1.L.CmT / 128 = 1 / 49664 := by
    unfold SCGeom.gammaG1 ConcreteCA1.L.CmT; norm_num
  rw [h1, h2, hg]
  nlinarith

include h in
lemma dec_add_two_aZ2_lt_gamma_sub_delta :
    decRate hd ε * Real.log d + 2 * aZ2 hd ε * (D0.cap hd ε : ℝ) <
      (SCGeom.gammaG1 ConcreteCA1.L.CmT - (D0.layout hd ε).deltaZ1) * Real.log d := by
  have hlog := ConcreteCA1.L.log_pos_of_two_le hd
  have hlt := dec_add_two_aZ2_lt_kappaG2 hd ε h
  have hδ := deltaZ1_le_delta0 hd ε
  have hγ : SCGeom.gammaG1 ConcreteCA1.L.CmT / 128 ≤
      SCGeom.gammaG1 ConcreteCA1.L.CmT - (D0.layout hd ε).deltaZ1 := by
    have hγ0 : 0 < SCGeom.gammaG1 ConcreteCA1.L.CmT := by
      unfold SCGeom.gammaG1 ConcreteCA1.L.CmT; norm_num
    have hδ' : (D0.layout hd ε).deltaZ1 ≤ SCGeom.gammaG1 ConcreteCA1.L.CmT / 100 := hδ
    linarith
  exact hlt.trans_le (mul_le_mul_of_nonneg_right hγ hlog.le)

end LayoutRates

/-! ## 1. Explicit `(G2)` with exposed `δ₀ = GeomG2.delta0 Cm` and `κ = gammaG1 Cm / 128 * log d` -/

section ExplicitG2

private lemma rpow_mono' {x : ℝ} (hx : 1 ≤ x) {a b : ℝ} (h : a ≤ b) : x ^ a ≤ x ^ b :=
  Real.rpow_le_rpow_of_exponent_le hx h

private lemma aG2_ge' {Cm : ℕ} (hCm : 1 ≤ Cm) (r : ℕ) :
    SCGeom.gammaG1 Cm / 16 * r - 1 ≤ (aG2 Cm r : ℝ) := by
  unfold aG2 SCGeom.gammaG1
  have hC : (0 : ℝ) < Cm := by exact_mod_cast hCm
  have hlt : r < 64 * Cm * (r / (64 * Cm) + 1) := by
    have := Nat.lt_div_mul_add (a := r) (show 0 < 64 * Cm by omega)
    nlinarith
  have hlt' : (r : ℝ) < 64 * Cm * ((r / (64 * Cm) : ℕ) + 1) := by exact_mod_cast hlt
  rw [show 1 / (4 * (Cm : ℝ)) / 16 * r = r / (64 * Cm) by field_simp; ring]
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  linarith

private lemma sq_row_le' {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (v : ℕ → V) (N : ℕ) (geo : V → V → List V)
    {Cm : ℕ} (hCm : 1 ≤ Cm) (Cdisp C0 : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hδγ : δ ≤ SCGeom.gammaG1 Cm / 100) (hZ : 0 ≤ zG G d v N)
    {Cr Cc C5 Cg Cf K K7 : ℝ} (hCr : 0 ≤ Cr) (hCc : 0 ≤ Cc) (hC5 : 0 ≤ C5) (hCg : 0 ≤ Cg)
    (hCf : 0 ≤ Cf) (hK : 0 ≤ K) (hK7 : 0 ≤ K7) (r : ℕ)
    (hrow : ∀ i, rowK G v N d Cm Cdisp C0 geo δ i r ≤ Cr * (d : ℝ) ^ (δ * r))
    (hcol : ∀ o ∈ range (N + 1), ∑ i ∈ range (N + 1), witMassK G v N d Cm Cdisp C0 geo δ i o r ≤
      Cc * (d : ℝ) ^ (-((SCGeom.gammaG1 Cm - δ) * r)))
    (hcard : ((SCLevels.capCntP G v N (4 * aG2 Cm r) : ℕ) : ℝ) ≤
      C5 * (1 + ((4 * aG2 Cm r : ℕ) : ℝ)) ^ 6 * (d : ℝ) ^ (2 * (4 * aG2 Cm r) + 1) * zG G d v N)
    (hgood : ∀ i, ∑ o ∈ range (N + 1) \ badT G v N (4 * aG2 Cm r),
      witMassK G v N d Cm Cdisp C0 geo δ i o r ≤
        Cg * (1 + (r : ℝ)) * (d : ℝ) ^ (δ * r) * ((d : ℝ)⁻¹) ^ aG2 Cm r)
    (hfirst : ∑ i ∈ range (N + 1), ∑ o ∈ range (N + 1), witMassK G v N d Cm Cdisp C0 geo δ i o r ≤
      Cf * (1 + (r : ℝ)) ^ 6 * (d : ℝ) ^ (δ * r) * zG G d v N)
    (hpK : (1 + (r : ℝ)) ^ 6 ≤ K * (d : ℝ) ^ (SCGeom.gammaG1 Cm / 8 * r))
    (hpK7 : (1 + (r : ℝ)) ^ 7 ≤ K7 * (d : ℝ) ^ (SCGeom.gammaG1 Cm / 100 * r)) :
    ∑ i ∈ range (N + 1), rowK G v N d Cm Cdisp C0 geo δ i r ^ 2 ≤
      (2 * (Cr * Cc * (C5 * K * d)) + 2 * (Cg * Cf * K7 * d)) *
        (d : ℝ) ^ (-(SCGeom.gammaG1 Cm / 32 * r)) * zG G d v N := by
  have hγ := SCGeom.gammaG1_pos_le hCm
  set γ := SCGeom.gammaG1 Cm
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hd0 : (0 : ℝ) < d := by linarith
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  set m := 4 * aG2 Cm r
  let B : ℕ → ℝ := fun i => ∑ o ∈ badT G v N m, witMassK G v N d Cm Cdisp C0 geo δ i o r
  let Gd : ℕ → ℝ := fun i => ∑ o ∈ range (N + 1) \ badT G v N m, witMassK G v N d Cm Cdisp C0 geo δ i o r
  have hsplit : ∀ i, rowK G v N d Cm Cdisp C0 geo δ i r = Gd i + B i := fun i =>
    (sum_sdiff (badT_subset G v N m)).symm
  have hB0 : ∀ i, 0 ≤ B i := fun i => sum_nonneg fun o _ => witMassK_nonneg G v N d Cm Cdisp C0 geo δ i o r
  have hG0 : ∀ i, 0 ≤ Gd i := fun i => sum_nonneg fun o _ => witMassK_nonneg G v N d Cm Cdisp C0 geo δ i o r
  have hdr : 0 ≤ (d : ℝ) ^ (δ * r) := Real.rpow_nonneg hd0.le _
  have hc32 : (d : ℝ) ^ (-(γ / 4 * r)) ≤ (d : ℝ) ^ (-(γ / 32 * r)) :=
    rpow_mono' hd1 (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith [hγ.1]) hr0))
  have hBle : ∀ i, B i ≤ Cr * (d : ℝ) ^ (δ * r) := fun i => by
    have h := hrow i; rw [hsplit i] at h; linarith [hG0 i]
  have hBsum : ∑ i ∈ range (N + 1), B i ≤
      ((badT G v N m).card : ℝ) * (Cc * (d : ℝ) ^ (-((γ - δ) * r))) := by
    calc ∑ i ∈ range (N + 1), B i
        = ∑ o ∈ badT G v N m, ∑ i ∈ range (N + 1), witMassK G v N d Cm Cdisp C0 geo δ i o r := by
            dsimp only [B]; rw [sum_comm]
      _ ≤ ∑ _o ∈ badT G v N m, Cc * (d : ℝ) ^ (-((γ - δ) * r)) :=
            sum_le_sum fun o ho => hcol o (badT_subset G v N m ho)
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hBsq : ∑ i ∈ range (N + 1), B i ^ 2 ≤
      Cr * (d : ℝ) ^ (δ * r) * (((badT G v N m).card : ℝ) * (Cc * (d : ℝ) ^ (-((γ - δ) * r)))) := by
    calc ∑ i ∈ range (N + 1), B i ^ 2
        ≤ ∑ i ∈ range (N + 1), Cr * (d : ℝ) ^ (δ * r) * B i :=
          sum_le_sum fun i _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (hBle i) (hB0 i)
      _ = Cr * (d : ℝ) ^ (δ * r) * ∑ i ∈ range (N + 1), B i := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hBsum (mul_nonneg hCr hdr)
  have hmr : (m : ℝ) ≤ γ / 4 * r := four_aG2_le hCm r
  have hmr' : (m : ℝ) ≤ r := by
    have h1 : γ / 4 * (r : ℝ) ≤ 1 * r := mul_le_mul_of_nonneg_right (by linarith [hγ.2]) hr0
    linarith
  have hpoly : (1 + (m : ℝ)) ^ 6 ≤ K * (d : ℝ) ^ (γ / 8 * r) :=
    (pow_le_pow_left₀ (by positivity) (by linarith) 6).trans hpK
  have hdm : (d : ℝ) ^ (2 * m + 1) ≤ (d : ℝ) * (d : ℝ) ^ (γ / 2 * r) := by
    rw [pow_succ, mul_comm, ← Real.rpow_natCast]
    refine mul_le_mul_of_nonneg_left (rpow_mono' hd1 ?_) hd0.le
    push_cast; linarith
  have hcardB : ((badT G v N m).card : ℝ) ≤
      C5 * (K * (d : ℝ) ^ (γ / 8 * r)) * ((d : ℝ) * (d : ℝ) ^ (γ / 2 * r)) * zG G d v N := by
    rw [card_badT]
    refine hcard.trans (mul_le_mul_of_nonneg_right ?_ hZ)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hpoly hC5) hdm (by positivity) (by positivity)
  have hexpB : (d : ℝ) ^ (δ * r) * (d : ℝ) ^ (γ / 8 * r) * (d : ℝ) ^ (γ / 2 * r) *
      (d : ℝ) ^ (-((γ - δ) * r)) ≤ (d : ℝ) ^ (-(γ / 32 * r)) := by
    rw [← Real.rpow_add hd0, ← Real.rpow_add hd0, ← Real.rpow_add hd0]
    refine le_trans (rpow_mono' hd1 ?_) hc32
    have he : δ * r + γ / 8 * r + γ / 2 * r + -((γ - δ) * r) = (2 * δ - 3 * γ / 8) * r := by ring
    have hco : (2 * δ - 3 * γ / 8) * r ≤ -(γ / 4) * r :=
      mul_le_mul_of_nonneg_right (by linarith [hγ.1]) hr0
    rw [he]; linarith
  have hbad : ∑ i ∈ range (N + 1), B i ^ 2 ≤
      Cr * Cc * (C5 * K * d) * (d : ℝ) ^ (-(γ / 32 * r)) * zG G d v N := by
    refine hBsq.trans ?_
    have hdg : 0 ≤ (d : ℝ) ^ (-((γ - δ) * r)) := Real.rpow_nonneg hd0.le _
    calc _ ≤ Cr * (d : ℝ) ^ (δ * r) * ((C5 * (K * (d : ℝ) ^ (γ / 8 * r)) *
            ((d : ℝ) * (d : ℝ) ^ (γ / 2 * r)) * zG G d v N) * (Cc * (d : ℝ) ^ (-((γ - δ) * r)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcardB (mul_nonneg hCc hdg)) (mul_nonneg hCr hdr)
      _ = Cr * Cc * (C5 * K * d) * zG G d v N * ((d : ℝ) ^ (δ * r) *
            (d : ℝ) ^ (γ / 8 * r) * (d : ℝ) ^ (γ / 2 * r) * (d : ℝ) ^ (-((γ - δ) * r))) := by ring
      _ ≤ Cr * Cc * (C5 * K * d) * zG G d v N * (d : ℝ) ^ (-(γ / 32 * r)) :=
          mul_le_mul_of_nonneg_left hexpB (by positivity)
      _ = _ := by ring
  have hGsum : ∑ i ∈ range (N + 1), Gd i ≤ Cf * (1 + (r : ℝ)) ^ 6 * (d : ℝ) ^ (δ * r) * zG G d v N := by
    refine le_trans (sum_le_sum fun i _ => ?_) hfirst
    have h := hsplit i; unfold rowK at h; rw [h]; linarith [hB0 i]
  have hda : ((d : ℝ)⁻¹) ^ aG2 Cm r ≤ (d : ℝ) * (d : ℝ) ^ (-(γ / 16 * r)) := by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hd0.le]
    calc (d : ℝ) ^ (-((aG2 Cm r : ℕ) : ℝ)) ≤ (d : ℝ) ^ (1 + -(γ / 16 * r)) :=
          rpow_mono' hd1 (by linarith [aG2_ge' hCm r])
      _ = _ := by rw [Real.rpow_add hd0, Real.rpow_one]
  have hexpG : (1 + (r : ℝ)) * (d : ℝ) ^ (δ * r) * ((d : ℝ)⁻¹) ^ aG2 Cm r *
      ((1 + (r : ℝ)) ^ 6 * (d : ℝ) ^ (δ * r)) ≤ K7 * d * (d : ℝ) ^ (-(γ / 32 * r)) := by
    have h7 : (1 + (r : ℝ)) * (1 + (r : ℝ)) ^ 6 = (1 + (r : ℝ)) ^ 7 := by ring
    calc _ = (1 + (r : ℝ)) ^ 7 * ((d : ℝ) ^ (δ * r) * (d : ℝ) ^ (δ * r) * ((d : ℝ)⁻¹) ^ aG2 Cm r) := by
            rw [← h7]; ring
      _ ≤ (K7 * (d : ℝ) ^ (γ / 100 * r)) * ((d : ℝ) ^ (δ * r) * (d : ℝ) ^ (δ * r) *
            ((d : ℝ) * (d : ℝ) ^ (-(γ / 16 * r)))) :=
            mul_le_mul hpK7 (mul_le_mul_of_nonneg_left hda (by positivity)) (by positivity) (by positivity)
      _ = K7 * d * ((d : ℝ) ^ (γ / 100 * r) * (d : ℝ) ^ (δ * r) * (d : ℝ) ^ (δ * r) *
            (d : ℝ) ^ (-(γ / 16 * r))) := by ring
      _ ≤ K7 * d * (d : ℝ) ^ (-(γ / 32 * r)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← Real.rpow_add hd0, ← Real.rpow_add hd0, ← Real.rpow_add hd0]
            refine rpow_mono' hd1 ?_
            have he : γ / 100 * r + δ * r + δ * r + -(γ / 16 * r) = (γ / 100 + 2 * δ - γ / 16) * r := by ring
            have hco : (γ / 100 + 2 * δ - γ / 16) * r ≤ -(γ / 32) * r :=
              mul_le_mul_of_nonneg_right (by linarith [hγ.1]) hr0
            rw [he]; linarith
  have hgd : ∑ i ∈ range (N + 1), Gd i ^ 2 ≤ Cg * Cf * K7 * d * (d : ℝ) ^ (-(γ / 32 * r)) * zG G d v N := by
    have hmax : 0 ≤ Cg * (1 + (r : ℝ)) * (d : ℝ) ^ (δ * r) * ((d : ℝ)⁻¹) ^ aG2 Cm r := by positivity
    calc ∑ i ∈ range (N + 1), Gd i ^ 2
        ≤ ∑ i ∈ range (N + 1), Cg * (1 + (r : ℝ)) * (d : ℝ) ^ (δ * r) * ((d : ℝ)⁻¹) ^ aG2 Cm r * Gd i :=
          sum_le_sum fun i _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (hgood i) (hG0 i)
      _ = Cg * (1 + (r : ℝ)) * (d : ℝ) ^ (δ * r) * ((d : ℝ)⁻¹) ^ aG2 Cm r * ∑ i ∈ range (N + 1), Gd i := by
          rw [mul_sum]
      _ ≤ Cg * (1 + (r : ℝ)) * (d : ℝ) ^ (δ * r) * ((d : ℝ)⁻¹) ^ aG2 Cm r *
            (Cf * (1 + (r : ℝ)) ^ 6 * (d : ℝ) ^ (δ * r) * zG G d v N) :=
          mul_le_mul_of_nonneg_left hGsum hmax
      _ = Cg * Cf * zG G d v N * ((1 + (r : ℝ)) * (d : ℝ) ^ (δ * r) * ((d : ℝ)⁻¹) ^ aG2 Cm r *
            ((1 + (r : ℝ)) ^ 6 * (d : ℝ) ^ (δ * r))) := by ring
      _ ≤ Cg * Cf * zG G d v N * (K7 * d * (d : ℝ) ^ (-(γ / 32 * r))) :=
          mul_le_mul_of_nonneg_left hexpG (by positivity)
      _ = _ := by ring
  calc ∑ i ∈ range (N + 1), rowK G v N d Cm Cdisp C0 geo δ i r ^ 2
      = ∑ i ∈ range (N + 1), (Gd i + B i) ^ 2 := sum_congr rfl fun i _ => by rw [hsplit i]
    _ ≤ ∑ i ∈ range (N + 1), (2 * Gd i ^ 2 + 2 * B i ^ 2) :=
        sum_le_sum fun i _ => by nlinarith [sq_nonneg (Gd i - B i)]
    _ = 2 * ∑ i ∈ range (N + 1), Gd i ^ 2 + 2 * ∑ i ∈ range (N + 1), B i ^ 2 := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ 2 * (Cg * Cf * K7 * d * (d : ℝ) ^ (-(γ / 32 * r)) * zG G d v N) +
          2 * (Cr * Cc * (C5 * K * d) * (d : ℝ) ^ (-(γ / 32 * r)) * zG G d v N) :=
        add_le_add (mul_le_mul_of_nonneg_left hgd (by norm_num))
          (mul_le_mul_of_nonneg_left hbad (by norm_num))
    _ = _ := by ring

/-- **Explicit `(G2)`** exposing exact `δ₀ = GeomG2.delta0 Cm` and
`κ = SCGeom.gammaG1 Cm / 128 * Real.log d` (discharging `LVN5Stmt` and `LVN6Stmt` unconditionally). -/
theorem g2_explicit {d : ℕ} (hd : 2 ≤ d) (Cm Cdisp C0 : ℕ) (hCm : 1 ≤ Cm)
    {δ : ℝ} (hδ : 0 < δ) (hδ0 : δ ≤ GeomG2.delta0 Cm) :
    let κ : ℝ := SCGeom.gammaG1 Cm / 128 * Real.log d
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ u, G.degree u ≤ d + 1) → ∀ (v : ℕ → V) (N : ℕ), SCLevels.IsBackbone G v N →
        ∀ (geo : V → V → List V), IsGeoMap G geo →
        (∀ (r : ℕ), 1 ≤ r → ∀ o ∈ range (N + 1),
          ∑ i ∈ range (N + 1), witMassK G v N d Cm Cdisp C0 geo δ i o r ≤
            C * (d : ℝ) ^ (-((SCGeom.gammaG1 Cm - δ) * (r : ℝ)))) ∧
        (∀ Rmax : ℕ,
          ∑ i ∈ range (N + 1),
            (∑ r ∈ Icc 1 Rmax, Real.exp (κ * (r : ℝ)) *
              ∑ o ∈ range (N + 1), witMassK G v N d Cm Cdisp C0 geo δ i o r) ^ 2 ≤
            C * SCLevels.zN5 G d (SCLevels.bbList v N)) := by
  dsimp only
  have hγ := SCGeom.gammaG1_pos_le hCm
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hd0 : (0 : ℝ) < d := by linarith
  have hδ1 : δ ≤ 1 := by unfold GeomG2.delta0 at hδ0; linarith [hγ.2]
  have hN5 : SCLevels.LVN5Stmt d := SCLevels.lv_n5 hd (SCCutsPre.p4 hd)
  have hN6 : SCLevels.LVN6Stmt d := SCLevels.lv_n6 hd
  obtain ⟨Cr, hCr, hrow⟩ := GeomG2.N.row_max hd Cm Cdisp C0
  obtain ⟨Cc, hCc, hcol⟩ := GeomG2.N.col hd hCm Cdisp C0 hN6
  obtain ⟨Cs, hCs, hS⟩ := GeomG2.N.first_simple hd Cm Cdisp C0
  obtain ⟨Cl, hCl, hL⟩ := GeomG2.N.first_loop hd Cm Cdisp C0
  obtain ⟨Cg, hCg, hgood⟩ := GeomG2.N.row_good hd hCm Cdisp C0 δ hδ hδ0
  obtain ⟨C5, hC5, hN5'⟩ := hN5
  obtain ⟨K, hK, hKabs⟩ := SCGeom.poly_absorb hd1 (η := SCGeom.gammaG1 Cm / 8) (by linarith [hγ.1]) 6
  obtain ⟨K7, hK7, hK7abs⟩ := SCGeom.poly_absorb hd1 (η := SCGeom.gammaG1 Cm / 100) (by linarith [hγ.1]) 7
  set c : ℝ := SCGeom.gammaG1 Cm / 32
  set Ct : ℝ := 2 * (Cr * Cc * (C5 * K * d)) + 2 * (Cg * (Cs + Cl) * K7 * d)
  have hCt : 0 ≤ Ct := by positivity
  set κ : ℝ := SCGeom.gammaG1 Cm / 128 * Real.log d
  have hlog : 0 < Real.log d := Real.log_pos hd1
  have hκ : 0 < κ := mul_pos (div_pos hγ.1 (by norm_num)) hlog
  set q : ℝ := Real.exp (-κ)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by rw [show (1 : ℝ) = Real.exp 0 from Real.exp_zero.symm]; exact Real.exp_lt_exp.mpr (by linarith)
  have h1mq : 0 < 1 - q := by linarith
  set C : ℝ := max Cc (Ct / (1 - q) ^ 2)
  have hCcC : Cc ≤ C := le_max_left _ _
  have hCtC : Ct / (1 - q) ^ 2 ≤ C := le_max_right _ _
  refine ⟨C, le_trans hCc hCcC, fun V _ _ G _ hdeg v N hbb geo hgeo => ⟨?_, ?_⟩⟩
  · intro r hr o ho
    exact (hcol V G hdeg v N hbb geo hgeo δ hδ r hr o ho).trans
      (mul_le_mul_of_nonneg_right hCcC (Real.rpow_nonneg hd0.le _))
  · intro Rmax
    have hZ := zG_nonneg G hd hdeg v N
    have hfirst : ∀ r : ℕ, 1 ≤ r →
        ∑ i ∈ range (N + 1), ∑ o ∈ range (N + 1), witMassK G v N d Cm Cdisp C0 geo δ i o r ≤
          (Cs + Cl) * (1 + (r : ℝ)) ^ 6 * (d : ℝ) ^ (δ * r) * zG G d v N := fun r hr => by
      have hsplit : ∑ i ∈ range (N + 1), ∑ o ∈ range (N + 1), witMassK G v N d Cm Cdisp C0 geo δ i o r =
          ∑ i ∈ range (N + 1), ∑ o ∈ range (N + 1), witMassS G v N d Cm Cdisp C0 geo δ i o r +
          ∑ i ∈ range (N + 1), ∑ o ∈ range (N + 1), witMassL G v N d Cm Cdisp C0 geo δ i o r := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun i _ => by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun o _ => witMassK_split G v N d Cm Cdisp C0 geo δ i o r
      rw [hsplit]
      have h1 := hS V G hdeg v N hbb geo hgeo δ hδ hδ1 r hr
      have h2 := hL V G hdeg v N hbb geo hgeo δ hδ hδ1 r hr
      linarith
    let ρ : ℕ → ℝ := fun r => Real.exp (κ * r) * Real.sqrt (Ct * zG G d v N) *
      Real.exp (-(c * Real.log d * r / 2))
    have hρ0 : ∀ r ∈ Icc 1 Rmax, 0 ≤ ρ r := fun r _ => by dsimp [ρ]; positivity
    have hu : ∀ r ∈ Icc 1 Rmax, ∑ i : Fin (N + 1),
        (Real.exp (κ * r) * rowK G v N d Cm Cdisp C0 geo δ i r) ^ 2 ≤ ρ r ^ 2 := fun r hr => by
      have hr1 : 1 ≤ r := (mem_Icc.mp hr).1
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      have hper := sq_row_le' G hd v N geo hCm Cdisp C0 hδ hδ0 hZ hCr hCc hC5 hCg
        (add_nonneg hCs hCl) hK.le hK7.le r
        (fun i => hrow V G hdeg v N hbb geo hgeo δ hδ i r)
        (fun o ho => hcol V G hdeg v N hbb geo hgeo δ hδ r hr1 o ho)
        (hN5' V G hdeg v N hbb (4 * aG2 Cm r)).2
        (fun i => hgood V G hdeg v N hbb geo hgeo i r)
        (hfirst r hr1) (hKabs r hr0) (hK7abs r hr0)
      rw [sum_range (fun i => rowK G v N d Cm Cdisp C0 geo δ i r ^ 2)] at hper
      have e1 : Real.exp (-(c * Real.log d * r / 2)) ^ 2 = Real.exp (-(c * Real.log d * r)) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have e2 : (d : ℝ) ^ (-(c * r)) = Real.exp (-(c * Real.log d * r)) := by
        rw [Real.rpow_def_of_pos hd0]; congr 1; ring
      have hsq : ρ r ^ 2 = Real.exp (κ * r) ^ 2 * (Ct * (d : ℝ) ^ (-(c * r)) * zG G d v N) := by
        dsimp only [ρ]; rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hCt hZ), e1, e2]; ring
      rw [hsq]
      calc ∑ i : Fin (N + 1), (Real.exp (κ * r) * rowK G v N d Cm Cdisp C0 geo δ i r) ^ 2
          = Real.exp (κ * r) ^ 2 * ∑ i : Fin (N + 1), rowK G v N d Cm Cdisp C0 geo δ i r ^ 2 := by
            rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hper (by positivity)
    have hmink := SCGen.minkowski_sum (N := Fin (N + 1)) (Icc 1 Rmax)
      (fun r i => Real.exp (κ * r) * rowK G v N d Cm Cdisp C0 geo δ i r) ρ hρ0 hu
    have hρq : ∀ r : ℕ, ρ r = Real.sqrt (Ct * zG G d v N) * q ^ r := fun r => by
      dsimp only [ρ, q]
      rw [← Real.exp_nat_mul, mul_comm (Real.exp (κ * r)), mul_assoc, ← Real.exp_add]
      congr 2; unfold c κ; ring
    have hgeom : ∑ r ∈ Icc 1 Rmax, q ^ r ≤ 1 / (1 - q) := by
      calc ∑ r ∈ Icc 1 Rmax, q ^ r
          ≤ ∑ r ∈ range (Rmax + 1), q ^ r :=
            sum_le_sum_of_subset_of_nonneg (fun r hr => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hr).2))
              (fun _ _ _ => by positivity)
        _ = (1 - q ^ (Rmax + 1)) / (1 - q) := by
            rw [geom_sum_eq hq1.ne (Rmax + 1), div_eq_div_iff (by linarith) h1mq.ne']; ring
        _ ≤ 1 / (1 - q) := div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0.le (Rmax + 1)]) h1mq.le
    have hsumρ : ∑ r ∈ Icc 1 Rmax, ρ r ≤ Real.sqrt (Ct * zG G d v N) * (1 / (1 - q)) := by
      simp_rw [hρq]; rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hgeom (Real.sqrt_nonneg _)
    have hfin : ∑ i ∈ range (N + 1),
        (∑ r ∈ Icc 1 Rmax, Real.exp (κ * r) *
          ∑ o ∈ range (N + 1), witMassK G v N d Cm Cdisp C0 geo δ i o r) ^ 2 =
        ∑ i : Fin (N + 1), (∑ r ∈ Icc 1 Rmax,
          Real.exp (κ * r) * rowK G v N d Cm Cdisp C0 geo δ i r) ^ 2 := by
      rw [sum_range (fun i => (∑ r ∈ Icc 1 Rmax, Real.exp (κ * r) *
        ∑ o ∈ range (N + 1), witMassK G v N d Cm Cdisp C0 geo δ i o r) ^ 2)]
      rfl
    rw [hfin]
    calc _ ≤ (∑ r ∈ Icc 1 Rmax, ρ r) ^ 2 := hmink
      _ ≤ (Real.sqrt (Ct * zG G d v N) * (1 / (1 - q))) ^ 2 := pow_le_pow_left₀ (sum_nonneg hρ0) hsumρ 2
      _ = Ct / (1 - q) ^ 2 * zG G d v N := by rw [mul_pow, Real.sq_sqrt (mul_nonneg hCt hZ)]; field_simp
      _ ≤ C * SCLevels.zN5 G d (SCLevels.bbList v N) := mul_le_mul_of_nonneg_right hCtC hZ

end ExplicitG2

/-! ## 2. Explicit `(Z2)` row `L²` and column `L¹` bounds -/

section ExplicitZ2

private lemma armOf_eq_some_len {V : Type} {n : ℕ} {x : V} {lab : Pos n → Option V}
    {w : Pos n} {A : List V} (hA : armOf x lab w = some A) :
    A.length = w.length + 2 ∧
      ∀ k : ℕ, k ≤ w.length → A[k + 1]? = lab (w.take k) := by
  -- Use `armOf` directly via `mapM`
  unfold armOf at hA
  dsimp only at hA
  cases hm : ((List.range (w.length + 1)).map (fun k => lab (w.take k))).mapM id with
  | none => simp [hm] at hA
  | some vs =>
    simp only [hm, Option.some.injEq] at hA
    subst hA
    have hmapM : ∀ (l : List (Option V)) (ys : List V), l.mapM id = some ys →
        ys.length = l.length ∧ ∀ k, (hk : k < ys.length) → l[k]? = some (some ys[k]) := by
      intro l; induction l with
      | nil => intro ys h; simp at h; subst h; exact ⟨rfl, fun k hk => by simp at hk⟩
      | cons a l ih =>
        intro ys h
        rw [List.mapM_cons] at h
        cases a with
        | none => simp at h
        | some v =>
          obtain ⟨v', h1, h2⟩ := Option.bind_eq_some_iff.mp h
          simp only [Option.pure_def] at h2
          obtain ⟨vs', h3, h4⟩ := Option.bind_eq_some_iff.mp h2
          simp only [id_eq, Option.some.injEq] at h1 h4
          subst h1; subst h4
          obtain ⟨hlen, hget⟩ := ih vs' h3
          refine ⟨by simp [hlen], fun k hk => ?_⟩
          cases k with
          | zero => simp
          | succ k' =>
            have hk' : k' < vs'.length := by simp at hk; omega
            simpa using hget k' hk'
    obtain ⟨hlen, hget⟩ := hmapM _ vs hm
    simp only [List.length_map, List.length_range] at hlen
    refine ⟨by simp [hlen], fun k hk => ?_⟩
    have h1 := hget k (by omega)
    simp only [List.getElem?_cons_succ]
    have h2 : (((List.range (w.length + 1)).map (fun k => lab (w.take k)))[k]?) = some (lab (w.take k)) := by
      rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_map, List.getElem_range]
    rw [h2, Option.some.injEq] at h1
    rw [List.getElem?_eq_getElem (by omega), h1]

private lemma armOf_inj_allPos {V : Type} {n : ℕ} {T : PTree n} {x : V} {lab : Pos n → Option V}
    (hinj : ∀ γ ∈ nodes T, ∀ (i j : Fin (n + 1)) (u : V),
      lab (γ ++ [i]) = some u → lab (γ ++ [j]) = some u → i = j)
    {p q : Pos n} (hp : p ∈ allPos T) (_hq : q ∈ allPos T) {A : List V}
    (hAp : armOf x lab p = some A) (hAq : armOf x lab q = some A) : p = q := by
  obtain ⟨hlenp, hgetp⟩ := armOf_eq_some_len hAp
  obtain ⟨hlenq, hgetq⟩ := armOf_eq_some_len hAq
  have hlen : p.length = q.length := by omega
  have hall_pre : ∀ (t : PTree n) (r : Pos n) (k : ℕ), r ∈ allPos t → k < r.length → r.take k ∈ nodes t := by
    intro t; induction t with
    | leaf =>
      intro r k hr hk
      simp only [allPos, nodes, leaves, Finset.empty_union, Finset.mem_singleton] at hr
      subst hr; simp at hk
    | node c ih =>
      intro r k hr hk
      cases k with
      | zero => simp [nodes]
      | succ k' =>
        cases r with
        | nil => simp at hk
        | cons i r' =>
          have hr' : r' ∈ allPos (c i) := by
            simp only [allPos, nodes, leaves, Finset.mem_union, Finset.mem_insert, reduceCtorEq,
              false_or, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
              List.cons.injEq] at hr ⊢
            rcases hr with ⟨j, w, hw, rfl, rfl⟩ | ⟨j, w, hw, rfl, rfl⟩
            · exact Or.inl hw
            · exact Or.inr hw
          have hsub := ih i r' k' hr' (by simp at hk; omega)
          simp only [List.take_succ_cons, nodes, Finset.mem_insert, reduceCtorEq, false_or,
            Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, List.cons.injEq]
          exact ⟨i, r'.take k', hsub, rfl, rfl⟩
  have htake : ∀ k ≤ p.length, p.take k = q.take k := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hkp : k < p.length := by omega
      have hkq : k < q.length := by omega
      have hpk : p.take (k + 1) = p.take k ++ [p[k]'hkp] := List.take_succ_eq_append_getElem hkp
      have hqk : q.take (k + 1) = q.take k ++ [q[k]'hkq] := List.take_succ_eq_append_getElem hkq
      have hnode : p.take k ∈ nodes T := hall_pre T p k hp hkp
      have hlp : lab (p.take k ++ [p[k]'hkp]) = A[k + 1 + 1]? := by
        rw [← hpk]; exact (hgetp (k + 1) hk).symm
      have hlq : lab (p.take k ++ [q[k]'hkq]) = A[k + 1 + 1]? := by
        rw [hprev, ← hqk]; exact (hgetq (k + 1) (by omega)).symm
      have hA_some : A[k + 1 + 1]? = some (A[k + 1 + 1]'(by omega)) := List.getElem?_eq_getElem (by omega)
      rw [hA_some] at hlp hlq
      rw [hpk, hqk, hprev, hinj (p.take k) hnode (p[k]'hkp) (q[k]'hkq) (A[k + 1 + 1]'(by omega)) hlp hlq]
  have hfin := htake p.length le_rfl
  rwa [List.take_length, hlen, List.take_length] at hfin

private lemma mem_witArms_of_nonNat {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : ℕ → V} {geo : V → V → List V}
    {δ : ℝ} {C0 i o r : ℕ} {A : List V}
    (hlen : A.length = r + 1) (hnn : IsNonNatArm G v geo δ C0 i o A) :
    A ∈ witArms G v geo δ C0 i o r := by
  classical
  have ⟨_, hwalk, hnodup, hhead, _, _, u, _, hlast, _, _, _⟩ := hnn
  unfold witArms
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u,
    Finset.mem_filter.mpr ⟨Walks.mem_pl.mpr ⟨hhead, hlast, hnodup, hwalk.2⟩, hlen, hnn⟩⟩)

/-- **Explicit `(Z2)` theorem** with exposed `δ ≤ min (GeomG2.delta0 Cm) 1` and
`lam * log d + 2 * a * Cp < SCGeom.gammaG1 Cm / 128 * log d` (zero hidden `∃ δ₀, ∃ κ`). -/
theorem z2_explicit {n Cm Cp Cdisp Blast : ℕ} (hn : 2 ≤ n + 1) (hCm : 1 ≤ Cm) (hCp : 1 ≤ Cp)
    {δ lam a : ℝ} (hδ0 : 0 < δ) (hδle : δ ≤ GeomG2.delta0 Cm)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (ha0 : 0 < a)
    (hκ_lt : lam * Real.log ((n + 1 : ℕ) : ℝ) + 2 * a * (Cp : ℝ) <
      SCGeom.gammaG1 Cm / 128 * Real.log ((n + 1 : ℕ) : ℝ))
    (hγ_lt : lam * Real.log ((n + 1 : ℕ) : ℝ) + 2 * a * (Cp : ℝ) <
      (SCGeom.gammaG1 Cm - δ) * Real.log ((n + 1 : ℕ) : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ u, G.degree u ≤ n + 1 + 1) → ∀ (v : ℕ → V) (N : ℕ), SCLevels.IsBackbone G v N →
        ∀ (geo : V → V → List V), IsGeoMap G geo →
        ∃ bstar : ℕ → ℝ,
          (∀ i, 0 ≤ bstar i) ∧
          (∑ i ∈ range (N + 1), bstar i ^ 2 ≤ C * SCLevels.zN5 G (n + 1) (SCLevels.bbList v N)) ∧
          ∀ (Ostar : Finset ℕ) (mult : ℕ → ℕ),
            Ostar ⊆ range (N + 1) → MultOK Ostar mult →
            ∀ (T0 : ℕ → PTree n) (Rlab : ∀ i, Realize G (v i) (T0 i)) (rho : ℕ → ℕ),
              (∀ i ≤ N, ∀ γ ∈ nodes (T0 i), ∀ (a₁ a₂ : Fin (n + 1)) (u : V),
                (Rlab i).lab (γ ++ [a₁]) = some u → (Rlab i).lab (γ ++ [a₂]) = some u → a₁ = a₂) →
              (∀ i ≤ N, (rho i : ℕ∞) ≤ SC.Phi.Geo3.capFi G v Cp N i) →
              (∀ i ≤ N, ∀ w ∈ allPos (T0 i),
                ((w.length + 1 - Cdisp : ℕ) : ℕ∞) ≤ SC.Phi.Geo3.capHi G v Cm i) →
              (∀ i ≤ N, ∀ w ∈ allPos (T0 i), w.length ≤ rho i) →
              (∀ i ≤ N,
                Real.exp (a * ((1 + rho i : ℕ) : ℝ)) *
                  z1W (n + 1) Blast lam (T0 i) Ostar mult (IsWitness G v geo δ i (Rlab i)) [] ≤
                  bstar i) ∧
              (∑ i ∈ range (N + 1),
                Real.exp (a * ((1 + rho i : ℕ) : ℝ)) *
                  z1W (n + 1) Blast lam (T0 i) Ostar mult (IsWitness G v geo δ i (Rlab i)) [] ≤
                C * (Ostar.card : ℝ)) := by
  classical
  have hW : WitnessCapStmt := SCShort.witness_cap SCShort.cancel_join
  have hγ := SCGeom.gammaG1_pos_le hCm
  have hδ1 : δ ≤ 1 := by unfold GeomG2.delta0 at hδle; linarith [hγ.2]
  obtain ⟨C_G2, hC_G2_nn, hG2_all⟩ := g2_explicit hn Cm Cdisp 0 hCm hδ0 hδle
  set d : ℝ := ((n + 1 : ℕ) : ℝ)
  have hd_ge2 : (2 : ℝ) ≤ d := by dsimp [d]; exact_mod_cast hn
  have hd_pos : 0 < d := by linarith
  have hd_ge1 : (1 : ℝ) ≤ d := by linarith
  set κ : ℝ := SCGeom.gammaG1 Cm / 128 * Real.log d
  set M0 : ℝ := 2 * d ^ (3 * Blast + 3) * d ^ (1 - lam) * Real.exp (a * (1 + 2 * (Cp : ℝ)))
  have hM0_nn : 0 ≤ M0 := by positivity
  set β : ℝ := lam * Real.log d + 2 * a * (Cp : ℝ)
  set gap : ℝ := (SCGeom.gammaG1 Cm - δ) * Real.log d - β
  have hgap_pos : 0 < gap := by dsimp [gap, β]; linarith
  set q : ℝ := Real.exp (-gap)
  have hq0 : 0 < q := Real.exp_pos _
  have hq_lt1 : q < 1 := by
    rw [show (1 : ℝ) = Real.exp 0 from Real.exp_zero.symm]; exact Real.exp_lt_exp.mpr (by linarith)
  have h1mq_pos : 0 < 1 - q := by linarith
  set K0 : ℝ := 2 * d ^ (3 * Blast + 4) * Real.exp (a * (1 + 2 * (Cp : ℝ)))
  have hK0_nn : 0 ≤ K0 := by positivity
  set C1 : ℝ := M0 ^ 2 * C_G2
  set C2 : ℝ := K0 * C_G2 / (1 - q)
  refine ⟨max C1 C2, le_trans (by positivity : 0 ≤ C1) (le_max_left _ _), ?_⟩
  intro V _ _ G _ hdeg v N hbb geo hgeo
  obtain ⟨hG2_col, hG2_sq⟩ := hG2_all V G hdeg v N hbb geo hgeo
  set Rmax : ℕ := Fintype.card V
  let bstar : ℕ → ℝ := fun i =>
    M0 * ∑ r ∈ Icc 1 Rmax, Real.exp (κ * (r : ℝ)) *
      ∑ o ∈ range (N + 1), witMassK G v N (n + 1) Cm Cdisp 0 geo δ i o r
  have hb0 : ∀ i, 0 ≤ bstar i := fun i =>
    mul_nonneg hM0_nn (sum_nonneg fun r _ => mul_nonneg (Real.exp_nonneg _)
      (sum_nonneg fun o _ => witMassK_nonneg G v N (n + 1) Cm Cdisp 0 geo δ i o r))
  have hbsq : ∑ i ∈ range (N + 1), bstar i ^ 2 ≤ max C1 C2 * SCLevels.zN5 G (n + 1) (SCLevels.bbList v N) := by
    have hZ0 : 0 ≤ SCLevels.zN5 G (n + 1) (SCLevels.bbList v N) := zG_nonneg G hn hdeg v N
    calc ∑ i ∈ range (N + 1), bstar i ^ 2
        = M0 ^ 2 * ∑ i ∈ range (N + 1),
            (∑ r ∈ Icc 1 Rmax, Real.exp (κ * (r : ℝ)) *
              ∑ o ∈ range (N + 1), witMassK G v N (n + 1) Cm Cdisp 0 geo δ i o r) ^ 2 := by
          rw [Finset.mul_sum]; exact sum_congr rfl fun i _ => by dsimp [bstar]; ring
      _ ≤ M0 ^ 2 * (C_G2 * SCLevels.zN5 G (n + 1) (SCLevels.bbList v N)) :=
          mul_le_mul_of_nonneg_left (hG2_sq Rmax) (sq_nonneg M0)
      _ = C1 * SCLevels.zN5 G (n + 1) (SCLevels.bbList v N) := by dsimp [C1]; ring
      _ ≤ max C1 C2 * SCLevels.zN5 G (n + 1) (SCLevels.bbList v N) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hZ0
  refine ⟨bstar, hb0, hbsq, ?_⟩
  intro Ostar mult hOs hmult T0 Rlab rho hinj hFi hHi _
  -- Shared per-`(i, o)` witness-mass reduction
  have hper_io : ∀ i ≤ N, ∀ o ∈ Ostar,
      Real.exp (a * ((1 + rho i : ℕ) : ℝ)) *
        (d ^ (3 * Blast + 3) * ∑ w ∈ allPos (T0 i),
          if IsWitness G v geo δ i (Rlab i) w o then
            (mult o : ℝ) * d ^ (-(1 - lam) * (w.length : ℝ))
          else 0) ≤
      M0 * ∑ r ∈ Icc 1 Rmax, Real.exp (β * (r : ℝ)) *
        witMassK G v N (n + 1) Cm Cdisp 0 geo δ i o r := by
    intro i hi o ho
    have ho_le : o ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hOs ho))
    have hmult_le : (mult o : ℝ) ≤ 2 := by exact_mod_cast (hmult o ho).2
    set Wset := (allPos (T0 i)).filter (fun w => IsWitness G v geo δ i (Rlab i) w o)
    have hw_term :
        Real.exp (a * ((1 + rho i : ℕ) : ℝ)) *
          (d ^ (3 * Blast + 3) * ∑ w ∈ allPos (T0 i),
            if IsWitness G v geo δ i (Rlab i) w o then
              (mult o : ℝ) * d ^ (-(1 - lam) * (w.length : ℝ))
            else 0) ≤
        M0 * ∑ w ∈ Wset, Real.exp (β * ((w.length + 1 : ℕ) : ℝ)) * (d⁻¹) ^ (w.length + 1) := by
      rw [← Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine sum_le_sum fun w hw => ?_
      have hwit := (Finset.mem_filter.mp hw).2
      obtain ⟨_, A, hA, hnn⟩ := hwit
      set r := w.length + 1
      have hAlen : A.length = r + 1 := (armOf_eq_some_len hA).1
      have hcap := (hW G v N hbb geo hgeo δ 0 i o r A hδ0 hδ1 hi ho_le (Nat.succ_pos _) hAlen hnn).2 Cp hCp
      have hrho_le : rho i ≤ Cp * (2 * r + 2) := Nat.cast_le.mp ((hFi i hi).trans (by simpa using hcap))
      have hexp_rho : Real.exp (a * ((1 + rho i : ℕ) : ℝ)) ≤
          Real.exp (a * (1 + 2 * (Cp : ℝ))) * Real.exp (2 * a * (Cp : ℝ) * (r : ℝ)) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        have h1 : ((1 + rho i : ℕ) : ℝ) ≤ 1 + (Cp : ℝ) * (2 * (r : ℝ) + 2) := by
          exact_mod_cast (show 1 + rho i ≤ 1 + Cp * (2 * r + 2) by omega)
        nlinarith
      have hd_pow : d ^ (-(1 - lam) * (w.length : ℝ)) =
          d ^ (1 - lam) * Real.exp (lam * Real.log d * (r : ℝ)) * (d⁻¹) ^ r := by
        have h1 : (d⁻¹) ^ r = d ^ (-(r : ℝ)) := by
          rw [inv_pow, ← Real.rpow_natCast d r, ← Real.rpow_neg hd_pos.le]
        have h2 : Real.exp (lam * Real.log d * (r : ℝ)) = d ^ (lam * (r : ℝ)) := by
          rw [Real.rpow_def_of_pos hd_pos]; congr 1; ring
        rw [h1, h2, ← Real.rpow_add hd_pos, ← Real.rpow_add hd_pos]
        congr 1; have : (r : ℝ) = (w.length : ℝ) + 1 := by dsimp [r]; push_cast; ring
        rw [this]; ring
      calc Real.exp (a * ((1 + rho i : ℕ) : ℝ)) *
            (d ^ (3 * Blast + 3) * ((mult o : ℝ) * d ^ (-(1 - lam) * (w.length : ℝ))))
          ≤ (Real.exp (a * (1 + 2 * (Cp : ℝ))) * Real.exp (2 * a * (Cp : ℝ) * (r : ℝ))) *
            (d ^ (3 * Blast + 3) * (2 * d ^ (-(1 - lam) * (w.length : ℝ)))) :=
            mul_le_mul hexp_rho (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hmult_le (by positivity)) (by positivity))
              (by positivity) (by positivity)
        _ = M0 * (Real.exp (lam * Real.log d * (r : ℝ)) * Real.exp (2 * a * (Cp : ℝ) * (r : ℝ))) *
              (d⁻¹) ^ r := by rw [hd_pow]; dsimp [M0]; ring
        _ = M0 * (Real.exp (β * (r : ℝ)) * (d⁻¹) ^ r) := by
            rw [← Real.exp_add]; dsimp [β]; ring_nf
    refine hw_term.trans (mul_le_mul_of_nonneg_left ?_ hM0_nn)
    have hmaps : ∀ w ∈ Wset, w.length + 1 ∈ Icc 1 Rmax := fun w hw => by
      obtain ⟨_, A, hA, hnn⟩ := (Finset.mem_filter.mp hw).2
      have hAlen := (armOf_eq_some_len hA).1
      have hle_card : A.length ≤ Fintype.card V := hnn.2.2.1.length_le_card
      exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, by omega⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine sum_le_sum fun r hr => ?_
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    set Fr := Wset.filter (fun w => w.length + 1 = r)
    have hconst : ∑ w ∈ Fr, Real.exp (β * ((w.length + 1 : ℕ) : ℝ)) * (d⁻¹) ^ (w.length + 1) =
        (Fr.card : ℝ) * (Real.exp (β * (r : ℝ)) * (d⁻¹) ^ r) := by
      calc ∑ w ∈ Fr, Real.exp (β * ((w.length + 1 : ℕ) : ℝ)) * (d⁻¹) ^ (w.length + 1)
          = ∑ _w ∈ Fr, (Real.exp (β * (r : ℝ)) * (d⁻¹) ^ r) :=
            sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
        _ = (Fr.card : ℝ) * (Real.exp (β * (r : ℝ)) * (d⁻¹) ^ r) := by rw [sum_const, nsmul_eq_mul]
    rw [hconst]
    rcases Fr.eq_empty_or_nonempty with hempty | ⟨w0, hw0⟩
    · rw [hempty, card_empty, Nat.cast_zero, zero_mul]
      exact mul_nonneg (Real.exp_nonneg _) (witMassK_nonneg G v N (n + 1) Cm Cdisp 0 geo δ i o r)
    · have hw0_all : w0 ∈ allPos (T0 i) := (mem_filter.mp (mem_filter.mp hw0).1).1
      have hw0_len : w0.length + 1 = r := (mem_filter.mp hw0).2
      have hcapHi : ((r - Cdisp : ℕ) : ℕ∞) ≤ SC.Phi.Geo3.capHi G v Cm i := by
        rw [← hw0_len]; exact hHi i hi w0 hw0_all
      have hmass_eq : witMassK G v N (n + 1) Cm Cdisp 0 geo δ i o r =
          (d⁻¹) ^ r * ((witArms G v geo δ 0 i o r).card : ℝ) := by
        unfold witMassK; rw [if_pos ⟨hi, ho_le, hr1, hcapHi⟩]
      have hcard_le : Fr.card ≤ (witArms G v geo δ 0 i o r).card := by
        refine Finset.card_le_card_of_injOn (fun w => (armOf (v i) (Rlab i).lab w).getD []) ?_ ?_
        · intro w hw
          have hw_len := (mem_filter.mp hw).2
          obtain ⟨_, A, hA, hnn⟩ := (mem_filter.mp (mem_filter.mp hw).1).2
          simpa [hA] using mem_witArms_of_nonNat (by have := (armOf_eq_some_len hA).1; omega) hnn
        · intro w₁ hw₁ w₂ hw₂ heq
          have h1 := (mem_filter.mp (mem_filter.mp hw₁).1)
          have h2 := (mem_filter.mp (mem_filter.mp hw₂).1)
          obtain ⟨_, A₁, hA₁, _⟩ := h1.2
          obtain ⟨_, A₂, hA₂, _⟩ := h2.2
          simp only [hA₁, hA₂, Option.getD_some] at heq; subst heq
          exact armOf_inj_allPos (hinj i hi) h1.1 h2.1 hA₁ hA₂
      rw [hmass_eq]
      calc (Fr.card : ℝ) * (Real.exp (β * (r : ℝ)) * (d⁻¹) ^ r)
          ≤ ((witArms G v geo δ 0 i o r).card : ℝ) * (Real.exp (β * (r : ℝ)) * (d⁻¹) ^ r) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
        _ = Real.exp (β * (r : ℝ)) * ((d⁻¹) ^ r * ((witArms G v geo δ 0 i o r).card : ℝ)) := by ring
  have hrow_all : ∀ i ≤ N,
      Real.exp (a * ((1 + rho i : ℕ) : ℝ)) *
        z1W (n + 1) Blast lam (T0 i) Ostar mult (IsWitness G v geo δ i (Rlab i)) [] ≤
      M0 * ∑ o ∈ Ostar, ∑ r ∈ Icc 1 Rmax, Real.exp (β * (r : ℝ)) *
        witMassK G v N (n + 1) Cm Cdisp 0 geo δ i o r := fun i hi => by
    have hsub_nil : subPos (T0 i) [] = allPos (T0 i) := by ext q; simp [subPos]
    unfold z1W; rw [hsub_nil]; simp only [List.length_nil, Nat.sub_zero]
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact sum_le_sum fun o ho => hper_io i hi o ho
  constructor
  · intro i hi
    refine (hrow_all i hi).trans ?_
    dsimp only [bstar]
    refine mul_le_mul_of_nonneg_left ?_ hM0_nn
    rw [Finset.sum_comm]
    refine sum_le_sum fun r _ => ?_
    calc ∑ o ∈ Ostar, Real.exp (β * (r : ℝ)) * witMassK G v N (n + 1) Cm Cdisp 0 geo δ i o r
        ≤ ∑ o ∈ Ostar, Real.exp (κ * (r : ℝ)) * witMassK G v N (n + 1) Cm Cdisp 0 geo δ i o r :=
          sum_le_sum fun o _ => mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκ_lt.le (Nat.cast_nonneg r)))
            (witMassK_nonneg G v N (n + 1) Cm Cdisp 0 geo δ i o r)
      _ = Real.exp (κ * (r : ℝ)) * ∑ o ∈ Ostar, witMassK G v N (n + 1) Cm Cdisp 0 geo δ i o r :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ Real.exp (κ * (r : ℝ)) * ∑ o ∈ range (N + 1), witMassK G v N (n + 1) Cm Cdisp 0 geo δ i o r :=
          mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hOs
            (fun _ _ _ => witMassK_nonneg G v N (n + 1) Cm Cdisp 0 geo δ i _ r)) (Real.exp_nonneg _)
  · have hM0_le_K0 : M0 ≤ K0 := by
      dsimp only [M0, K0]
      have hd1 : d ^ (1 - lam) ≤ d := by
        calc d ^ (1 - lam) ≤ d ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hd_ge1 (by linarith)
          _ = d := Real.rpow_one d
      have hpow : d ^ (3 * Blast + 4) = d ^ (3 * Blast + 3) * d := by rw [pow_succ]
      rw [hpow]
      have h1 : 2 * d ^ (3 * Blast + 3) * d ^ (1 - lam) ≤ 2 * (d ^ (3 * Blast + 3) * d) := by
        have := mul_le_mul_of_nonneg_left hd1 (show 0 ≤ 2 * d ^ (3 * Blast + 3) by positivity)
        linarith
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
    have hgeom : ∑ r ∈ Icc 1 Rmax, q ^ r ≤ 1 / (1 - q) := by
      calc ∑ r ∈ Icc 1 Rmax, q ^ r
          ≤ ∑ r ∈ range (Rmax + 1), q ^ r :=
            sum_le_sum_of_subset_of_nonneg (fun r hr => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hr).2))
              (fun _ _ _ => by positivity)
        _ = (1 - q ^ (Rmax + 1)) / (1 - q) := by
            rw [geom_sum_eq hq_lt1.ne (Rmax + 1), div_eq_div_iff (by linarith) h1mq_pos.ne']; ring
        _ ≤ 1 / (1 - q) := div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0.le (Rmax + 1)]) h1mq_pos.le
    calc ∑ i ∈ range (N + 1), Real.exp (a * ((1 + rho i : ℕ) : ℝ)) *
          z1W (n + 1) Blast lam (T0 i) Ostar mult (IsWitness G v geo δ i (Rlab i)) []
        ≤ ∑ i ∈ range (N + 1), M0 * ∑ o ∈ Ostar, ∑ r ∈ Icc 1 Rmax,
            Real.exp (β * (r : ℝ)) * witMassK G v N (n + 1) Cm Cdisp 0 geo δ i o r :=
          sum_le_sum fun i hi => hrow_all i (Nat.lt_succ_iff.mp (mem_range.mp hi))
      _ = M0 * ∑ o ∈ Ostar, ∑ r ∈ Icc 1 Rmax, Real.exp (β * (r : ℝ)) *
            ∑ i ∈ range (N + 1), witMassK G v N (n + 1) Cm Cdisp 0 geo δ i o r := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1; refine sum_congr rfl fun o _ => ?_
          rw [Finset.sum_comm]; exact sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
      _ ≤ K0 * ∑ o ∈ Ostar, ∑ r ∈ Icc 1 Rmax, C_G2 * q ^ r := by
          refine (mul_le_mul_of_nonneg_right hM0_le_K0 (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
            mul_nonneg (Real.exp_nonneg _) (sum_nonneg fun _ _ =>
              witMassK_nonneg G v N (n + 1) Cm Cdisp 0 geo δ _ _ _))).trans ?_
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun o ho => sum_le_sum fun r hr => ?_) hK0_nn
          have hcol := hG2_col r (mem_Icc.mp hr).1 o (hOs ho)
          calc Real.exp (β * (r : ℝ)) *
                ∑ i ∈ range (N + 1), witMassK G v N (n + 1) Cm Cdisp 0 geo δ i o r
              ≤ Real.exp (β * (r : ℝ)) * (C_G2 * d ^ (-((SCGeom.gammaG1 Cm - δ) * (r : ℝ)))) :=
                mul_le_mul_of_nonneg_left hcol (Real.exp_nonneg _)
            _ = C_G2 * (Real.exp (β * (r : ℝ)) *
                  Real.exp (Real.log d * -((SCGeom.gammaG1 Cm - δ) * (r : ℝ)))) := by
                rw [Real.rpow_def_of_pos hd_pos]; ring
            _ = C_G2 * q ^ r := by
                rw [← Real.exp_add]; dsimp only [q]; rw [← Real.exp_nat_mul]; congr 2; dsimp [gap]; ring
      _ ≤ K0 * ∑ _o ∈ Ostar, (C_G2 * (1 / (1 - q))) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => by
            rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hgeom hC_G2_nn) hK0_nn
      _ = C2 * (Ostar.card : ℝ) := by rw [sum_const, nsmul_eq_mul]; dsimp [C2]; ring
      _ ≤ max C1 C2 * (Ostar.card : ℝ) := mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)

/-- **Specialization of `z2_explicit` at exact `D0` parameters**:
`δ = (D0.layout hd ε).deltaZ1`, `lam = decRate hd ε`, `a = aZ2 hd ε`, `Cm = ConcreteCA1.L.CmT`,
`Cp = D0.cap hd ε`, `Blast = 4 * (Lblk + bblk + 2)`, for any displacement `Cdisp : ℕ`. -/
theorem z2_explicit_at_D0 {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε) (Cdisp : ℕ) :
    let Lblk := D0.len d (D0.small hd ε)
    let bblk := ConcreteCA1.L.bblkT d (D0.small hd ε)
    let Blast := 4 * (Lblk + bblk + 2)
    let Cm := ConcreteCA1.L.CmT
    let Cp := D0.cap hd ε
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ u, G.degree u ≤ d + 1) → ∀ (v : ℕ → V) (N : ℕ), SCLevels.IsBackbone G v N →
        ∀ (geo : V → V → List V), IsGeoMap G geo →
        ∃ bstar : ℕ → ℝ,
          (∀ i, 0 ≤ bstar i) ∧
          (∑ i ∈ range (N + 1), bstar i ^ 2 ≤ C * SCLevels.zN5 G d (SCLevels.bbList v N)) ∧
          ∀ (Ostar : Finset ℕ) (mult : ℕ → ℕ),
            Ostar ⊆ range (N + 1) → MultOK Ostar mult →
            ∀ (T0 : ℕ → PTree (d - 1)) (Rlab : ∀ i, Realize G (v i) (T0 i)) (rho : ℕ → ℕ),
              (∀ i ≤ N, ∀ γ ∈ nodes (T0 i), ∀ (a₁ a₂ : Fin (d - 1 + 1)) (u : V),
                (Rlab i).lab (γ ++ [a₁]) = some u → (Rlab i).lab (γ ++ [a₂]) = some u → a₁ = a₂) →
              (∀ i ≤ N, (rho i : ℕ∞) ≤ SC.Phi.Geo3.capFi G v Cp N i) →
              (∀ i ≤ N, ∀ w ∈ allPos (T0 i),
                ((w.length + 1 - Cdisp : ℕ) : ℕ∞) ≤ SC.Phi.Geo3.capHi G v Cm i) →
              (∀ i ≤ N, ∀ w ∈ allPos (T0 i), w.length ≤ rho i) →
              (∀ i ≤ N,
                Real.exp (aZ2 hd ε * ((1 + rho i : ℕ) : ℝ)) *
                  z1W d Blast (decRate hd ε) (T0 i) Ostar mult
                    (IsWitness G v geo (D0.layout hd ε).deltaZ1 i (Rlab i)) [] ≤
                  bstar i) ∧
              (∑ i ∈ range (N + 1),
                Real.exp (aZ2 hd ε * ((1 + rho i : ℕ) : ℝ)) *
                  z1W d Blast (decRate hd ε) (T0 i) Ostar mult
                    (IsWitness G v geo (D0.layout hd ε).deltaZ1 i (Rlab i)) [] ≤
                C * (Ostar.card : ℝ)) := by
  dsimp only
  have hcast : d - 1 + 1 = d := by omega
  have hCm : 1 ≤ ConcreteCA1.L.CmT := by unfold ConcreteCA1.L.CmT; omega
  have hCp : 1 ≤ D0.cap hd ε := by have := D0.cap_ge hd ε; omega
  have hδ0 : 0 < (D0.layout hd ε).deltaZ1 := by
    change 0 < ConcreteCA1.L.deltaT d (D0.early hd ε)
    unfold ConcreteCA1.L.deltaT ConcreteCA1.L.omegaT ConcreteCA1.L.gammaT
    have hγ := (SCGeom.gammaG1_pos_le hCm).1
    have he := D0.early_pos hd h
    have hlog := ConcreteCA1.L.log_pos_of_two_le hd
    exact lt_min (div_pos (lt_min (by norm_num) (div_pos he (by positivity))) (by positivity))
      (div_pos (div_pos one_pos (mul_pos (by norm_num) (by exact_mod_cast hCm))) (by norm_num))
  have hlam1 : decRate hd ε < 1 := by
    have hb := beta_le_tiny_log hd ε h
    have hlog := ConcreteCA1.L.log_pos_of_two_le hd
    unfold decRate; rw [div_lt_one (by positivity)]; linarith
  have hz2 := z2_explicit (n := d - 1) (Cm := ConcreteCA1.L.CmT)
    (Cp := D0.cap hd ε) (Cdisp := Cdisp)
    (Blast := 4 * (D0.len d (D0.small hd ε) + ConcreteCA1.L.bblkT d (D0.small hd ε) + 2))
    (by omega) hCm hCp hδ0 (deltaZ1_le_delta0 hd ε) (decRate_pos hd ε h) hlam1 (aZ2_pos hd ε)
    (by rw [hcast]; exact dec_add_two_aZ2_lt_kappaG2 hd ε h)
    (by rw [hcast]; exact dec_add_two_aZ2_lt_gamma_sub_delta hd ε h)
  simpa only [hcast] using hz2

end ExplicitZ2

end CritFPTAS.CA1V2J.P16.altAgyR2
end
