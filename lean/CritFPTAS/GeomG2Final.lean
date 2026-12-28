import CritFPTAS.GeomG2Defs
import CritFPTAS.GeomG2N_row_max
import CritFPTAS.GeomG2N_col
import CritFPTAS.GeomG2N_first_simple
import CritFPTAS.GeomG2N_first_loop
import CritFPTAS.GeomG2N_row_good

/-!
# GEOM-G2: final assembly (`GeomG2Final`)

Line GEOM-G2 (T12, `reports/COMPOSITION-PLAN.md`); design log `formalization/reports/COMP-T12.md`.
Restates all five frozen nodes of `GeomG2Nodes.lean` verbatim in `CritFPTAS.GeomG2.N`, proved from
`GeomG2N_*`, and restates `GeomG2.g2` (`GeomG2.lean`, consumer `SCShortDefs.lean:615`) with its
frozen proof. Never imports `GeomG2Nodes` or `GeomG2`.

Remaining interface hypotheses (`LOCAL_WORKFLOW.md` §2.6): `hN5 : SCLevels.LVN5Stmt d`,
`hN6 : SCLevels.LVN6Stmt d` (`SCLevelsStmts.lean:125,213`, frozen sha256 `870c8118…`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.GeomG2.N

open Finset
open CritFPTAS.SCShort CritFPTAS.GeomG2

/-- **[row_max]** Row sums of the witness mass are `≤ C d^{δr}` (`geometry.md:25`). -/
theorem row_max {d : ℕ} (hd : 2 ≤ d) (Cm Cdisp C0 : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ u, G.degree u ≤ d + 1) → ∀ (v : ℕ → V) (N : ℕ), SCLevels.IsBackbone G v N →
        ∀ (geo : V → V → List V), IsGeoMap G geo → ∀ (δ : ℝ), 0 < δ → ∀ (i r : ℕ),
          rowK G v N d Cm Cdisp C0 geo δ i r ≤ C * (d : ℝ) ^ (δ * r) := by
  exact row_max_proof hd Cm Cdisp C0

/-- **[col]** Column sums `≤ C d^{−(γ−δ)r}`, from (G1) via LV-N6 on a ball of radius `δr+C₀`
(`geometry.md:25`). -/
theorem col {d : ℕ} (hd : 2 ≤ d) {Cm : ℕ} (hCm : 1 ≤ Cm) (Cdisp C0 : ℕ)
    (hN6 : SCLevels.LVN6Stmt d) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ u, G.degree u ≤ d + 1) → ∀ (v : ℕ → V) (N : ℕ), SCLevels.IsBackbone G v N →
        ∀ (geo : V → V → List V), IsGeoMap G geo → ∀ (δ : ℝ), 0 < δ →
        ∀ (r : ℕ), 1 ≤ r → ∀ o ∈ range (N + 1),
          ∑ i ∈ range (N + 1), witMassK G v N d Cm Cdisp C0 geo δ i o r ≤
            C * (d : ℝ) ^ (-((SCGeom.gammaG1 Cm - δ) * r)) := by
  exact col_proof hd hCm Cdisp C0 hN6

/-- **[first_simple]** Witnesses with a simple reduced walk, charged to (N1) (`geometry.md:25`). -/
theorem first_simple {d : ℕ} (hd : 2 ≤ d) (Cm Cdisp C0 : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ u, G.degree u ≤ d + 1) → ∀ (v : ℕ → V) (N : ℕ), SCLevels.IsBackbone G v N →
        ∀ (geo : V → V → List V), IsGeoMap G geo → ∀ (δ : ℝ), 0 < δ → δ ≤ 1 →
        ∀ (r : ℕ), 1 ≤ r →
          ∑ i ∈ range (N + 1), ∑ o ∈ range (N + 1), witMassS G v N d Cm Cdisp C0 geo δ i o r ≤
            C * (1 + (r : ℝ)) ^ 6 * (d : ℝ) ^ (δ * r) * zG G d v N := by
  exact first_simple_proof hd Cm Cdisp C0

/-- **[first_loop]** Witnesses with a nonsimple reduced walk, charged to stem-and-cycle masses and
`V₀` (`geometry.md:25`). -/
theorem first_loop {d : ℕ} (hd : 2 ≤ d) (Cm Cdisp C0 : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ u, G.degree u ≤ d + 1) → ∀ (v : ℕ → V) (N : ℕ), SCLevels.IsBackbone G v N →
        ∀ (geo : V → V → List V), IsGeoMap G geo → ∀ (δ : ℝ), 0 < δ → δ ≤ 1 →
        ∀ (r : ℕ), 1 ≤ r →
          ∑ i ∈ range (N + 1), ∑ o ∈ range (N + 1), witMassL G v N d Cm Cdisp C0 geo δ i o r ≤
            C * (1 + (r : ℝ)) ^ 6 * (d : ℝ) ^ (δ * r) * zG G d v N := by
  exact first_loop_proof hd Cm Cdisp C0

/-- **[row_good]** Row sums over the good targets (`a_o^+ > 4a`) are `≤ C(1+r) d^{δr} d^{−a}`,
`a = aG2 C₋ r` (`geometry.md:27`). -/
theorem row_good {d : ℕ} (hd : 2 ≤ d) {Cm : ℕ} (hCm : 1 ≤ Cm) (Cdisp C0 : ℕ) :
    ∀ δ : ℝ, 0 < δ → δ ≤ delta0 Cm → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ u, G.degree u ≤ d + 1) → ∀ (v : ℕ → V) (N : ℕ), SCLevels.IsBackbone G v N →
        ∀ (geo : V → V → List V), IsGeoMap G geo → ∀ (i r : ℕ),
          ∑ o ∈ range (N + 1) \ badT G v N (4 * aG2 Cm r),
              witMassK G v N d Cm Cdisp C0 geo δ i o r ≤
            C * (1 + (r : ℝ)) * (d : ℝ) ^ (δ * r) * ((d : ℝ)⁻¹) ^ aG2 Cm r := by
  exact row_good_proof hd hCm Cdisp C0

end CritFPTAS.GeomG2.N

namespace CritFPTAS.GeomG2

open Finset
open CritFPTAS.SCShort

/-- Real powers of `x ≥ 1` are monotone in the exponent. -/
private theorem rpow_mono {x : ℝ} (hx : 1 ≤ x) {a b : ℝ} (h : a ≤ b) : x ^ a ≤ x ^ b :=
  Real.rpow_le_rpow_of_exponent_le hx h

/-- `a = ⌊r/(64C₋)⌋ ≥ γr/16 − 1`. -/
private theorem aG2_ge {Cm : ℕ} (hCm : 1 ≤ Cm) (r : ℕ) :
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

/-- **Per-length squared row sums** (`geometry.md:27`): from the bounds of the nodes at one `r`. -/
private theorem sq_row_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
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
  set γ := SCGeom.gammaG1 Cm with hγdef
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hd0 : (0 : ℝ) < d := by linarith
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  obtain ⟨m, hm⟩ : ∃ m, m = 4 * aG2 Cm r := ⟨_, rfl⟩
  rw [← hm] at hcard hgood
  obtain ⟨B, hB⟩ : ∃ B : ℕ → ℝ, B = fun i =>
      ∑ o ∈ badT G v N m, witMassK G v N d Cm Cdisp C0 geo δ i o r := ⟨_, rfl⟩
  obtain ⟨Gd, hGd⟩ : ∃ Gd : ℕ → ℝ, Gd = fun i =>
      ∑ o ∈ range (N + 1) \ badT G v N m, witMassK G v N d Cm Cdisp C0 geo δ i o r := ⟨_, rfl⟩
  have hsplit : ∀ i, rowK G v N d Cm Cdisp C0 geo δ i r = Gd i + B i := fun i => by
    rw [hB, hGd]
    exact (sum_sdiff (badT_subset G v N m)).symm
  have hB0 : ∀ i, 0 ≤ B i := fun i => by
    rw [hB]
    exact sum_nonneg fun o _ => witMassK_nonneg G v N d Cm Cdisp C0 geo δ i o r
  have hG0 : ∀ i, 0 ≤ Gd i := fun i => by
    rw [hGd]
    exact sum_nonneg fun o _ => witMassK_nonneg G v N d Cm Cdisp C0 geo δ i o r
  have hdr : 0 ≤ (d : ℝ) ^ (δ * r) := Real.rpow_nonneg hd0.le _
  have hc32 : (d : ℝ) ^ (-(γ / 4 * r)) ≤ (d : ℝ) ^ (-(γ / 32 * r)) := by
    refine rpow_mono hd1 (neg_le_neg ?_)
    exact mul_le_mul_of_nonneg_right (by linarith [hγ.1]) hr0
  -- bad part
  have hBle : ∀ i, B i ≤ Cr * (d : ℝ) ^ (δ * r) := fun i => by
    have h := hrow i
    rw [hsplit i] at h
    linarith [hG0 i]
  have hBsum : ∑ i ∈ range (N + 1), B i ≤
      ((badT G v N m).card : ℝ) * (Cc * (d : ℝ) ^ (-((γ - δ) * r))) := by
    calc ∑ i ∈ range (N + 1), B i
        = ∑ o ∈ badT G v N m, ∑ i ∈ range (N + 1),
            witMassK G v N d Cm Cdisp C0 geo δ i o r := by rw [hB, sum_comm]
      _ ≤ ∑ _o ∈ badT G v N m, Cc * (d : ℝ) ^ (-((γ - δ) * r)) :=
          sum_le_sum fun o ho => hcol o (badT_subset G v N m ho)
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hBsq : ∑ i ∈ range (N + 1), B i ^ 2 ≤
      Cr * (d : ℝ) ^ (δ * r) * (((badT G v N m).card : ℝ) *
        (Cc * (d : ℝ) ^ (-((γ - δ) * r)))) := by
    calc ∑ i ∈ range (N + 1), B i ^ 2
        ≤ ∑ i ∈ range (N + 1), Cr * (d : ℝ) ^ (δ * r) * B i :=
          sum_le_sum fun i _ => by
            rw [sq]; exact mul_le_mul_of_nonneg_right (hBle i) (hB0 i)
      _ = Cr * (d : ℝ) ^ (δ * r) * ∑ i ∈ range (N + 1), B i := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hBsum (mul_nonneg hCr hdr)
  have hmr : (m : ℝ) ≤ γ / 4 * r := by rw [hm]; exact four_aG2_le hCm r
  have hmr' : (m : ℝ) ≤ r := by
    have h1 : γ / 4 * (r : ℝ) ≤ 1 * r := mul_le_mul_of_nonneg_right (by linarith [hγ.2]) hr0
    linarith
  have hpoly : (1 + (m : ℝ)) ^ 6 ≤ K * (d : ℝ) ^ (γ / 8 * r) :=
    (pow_le_pow_left₀ (by positivity) (by linarith) 6).trans hpK
  have hdm : (d : ℝ) ^ (2 * m + 1) ≤ (d : ℝ) * (d : ℝ) ^ (γ / 2 * r) := by
    rw [pow_succ, mul_comm, ← Real.rpow_natCast]
    refine mul_le_mul_of_nonneg_left (rpow_mono hd1 ?_) hd0.le
    push_cast
    have h2 : γ / 2 * (r : ℝ) = 2 * (γ / 4 * r) := by ring
    rw [h2]
    linarith
  have hcardB : ((badT G v N m).card : ℝ) ≤
      C5 * (K * (d : ℝ) ^ (γ / 8 * r)) * ((d : ℝ) * (d : ℝ) ^ (γ / 2 * r)) * zG G d v N := by
    rw [card_badT]
    refine hcard.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hZ
    exact mul_le_mul (mul_le_mul_of_nonneg_left hpoly hC5) hdm (by positivity) (by positivity)
  have hexpB : (d : ℝ) ^ (δ * r) * (d : ℝ) ^ (γ / 8 * r) * (d : ℝ) ^ (γ / 2 * r) *
      (d : ℝ) ^ (-((γ - δ) * r)) ≤ (d : ℝ) ^ (-(γ / 32 * r)) := by
    rw [← Real.rpow_add hd0, ← Real.rpow_add hd0, ← Real.rpow_add hd0]
    refine le_trans (rpow_mono hd1 ?_) hc32
    have he : δ * r + γ / 8 * r + γ / 2 * r + -((γ - δ) * r) = (2 * δ - 3 * γ / 8) * r := by ring
    have hco : 2 * δ - 3 * γ / 8 ≤ -(γ / 4) := by linarith [hγ.1]
    have := mul_le_mul_of_nonneg_right hco hr0
    rw [he]
    linarith
  have hbad : ∑ i ∈ range (N + 1), B i ^ 2 ≤
      Cr * Cc * (C5 * K * d) * (d : ℝ) ^ (-(γ / 32 * r)) * zG G d v N := by
    refine hBsq.trans ?_
    have hdg : 0 ≤ (d : ℝ) ^ (-((γ - δ) * r)) := Real.rpow_nonneg hd0.le _
    calc Cr * (d : ℝ) ^ (δ * r) * (((badT G v N m).card : ℝ) *
          (Cc * (d : ℝ) ^ (-((γ - δ) * r))))
        ≤ Cr * (d : ℝ) ^ (δ * r) * ((C5 * (K * (d : ℝ) ^ (γ / 8 * r)) *
            ((d : ℝ) * (d : ℝ) ^ (γ / 2 * r)) * zG G d v N) *
            (Cc * (d : ℝ) ^ (-((γ - δ) * r)))) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCr hdr)
          exact mul_le_mul_of_nonneg_right hcardB (mul_nonneg hCc hdg)
      _ = Cr * Cc * (C5 * K * d) * zG G d v N * ((d : ℝ) ^ (δ * r) *
            (d : ℝ) ^ (γ / 8 * r) * (d : ℝ) ^ (γ / 2 * r) * (d : ℝ) ^ (-((γ - δ) * r))) := by
          ring
      _ ≤ Cr * Cc * (C5 * K * d) * zG G d v N * (d : ℝ) ^ (-(γ / 32 * r)) :=
          mul_le_mul_of_nonneg_left hexpB (by positivity)
      _ = _ := by ring
  -- good part
  have hGle : ∀ i, Gd i ≤ Cg * (1 + (r : ℝ)) * (d : ℝ) ^ (δ * r) * ((d : ℝ)⁻¹) ^ aG2 Cm r :=
    fun i => by rw [hGd]; exact hgood i
  have hGsum : ∑ i ∈ range (N + 1), Gd i ≤ Cf * (1 + (r : ℝ)) ^ 6 * (d : ℝ) ^ (δ * r) * zG G d v N := by
    refine le_trans (sum_le_sum fun i _ => ?_) hfirst
    have h := hsplit i
    unfold rowK at h
    rw [h]
    linarith [hB0 i]
  have hda : ((d : ℝ)⁻¹) ^ aG2 Cm r ≤ (d : ℝ) * (d : ℝ) ^ (-(γ / 16 * r)) := by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hd0.le]
    calc (d : ℝ) ^ (-((aG2 Cm r : ℕ) : ℝ)) ≤ (d : ℝ) ^ (1 + -(γ / 16 * r)) :=
          rpow_mono hd1 (by linarith [aG2_ge hCm r])
      _ = _ := by rw [Real.rpow_add hd0, Real.rpow_one]
  have hexpG : (1 + (r : ℝ)) * (d : ℝ) ^ (δ * r) * ((d : ℝ)⁻¹) ^ aG2 Cm r *
      ((1 + (r : ℝ)) ^ 6 * (d : ℝ) ^ (δ * r)) ≤ K7 * d * (d : ℝ) ^ (-(γ / 32 * r)) := by
    have h7 : (1 + (r : ℝ)) * (1 + (r : ℝ)) ^ 6 = (1 + (r : ℝ)) ^ 7 := by ring
    calc (1 + (r : ℝ)) * (d : ℝ) ^ (δ * r) * ((d : ℝ)⁻¹) ^ aG2 Cm r *
          ((1 + (r : ℝ)) ^ 6 * (d : ℝ) ^ (δ * r))
        = (1 + (r : ℝ)) ^ 7 * ((d : ℝ) ^ (δ * r) * (d : ℝ) ^ (δ * r) *
            ((d : ℝ)⁻¹) ^ aG2 Cm r) := by rw [← h7]; ring
      _ ≤ (K7 * (d : ℝ) ^ (γ / 100 * r)) * ((d : ℝ) ^ (δ * r) * (d : ℝ) ^ (δ * r) *
            ((d : ℝ) * (d : ℝ) ^ (-(γ / 16 * r)))) := by
          refine mul_le_mul hpK7 ?_ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hda (by positivity)
      _ = K7 * d * ((d : ℝ) ^ (γ / 100 * r) * (d : ℝ) ^ (δ * r) * (d : ℝ) ^ (δ * r) *
            (d : ℝ) ^ (-(γ / 16 * r))) := by ring
      _ ≤ K7 * d * (d : ℝ) ^ (-(γ / 32 * r)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← Real.rpow_add hd0, ← Real.rpow_add hd0, ← Real.rpow_add hd0]
          refine rpow_mono hd1 ?_
          have he : γ / 100 * r + δ * r + δ * r + -(γ / 16 * r) =
              (γ / 100 + 2 * δ - γ / 16) * r := by ring
          have hco : γ / 100 + 2 * δ - γ / 16 ≤ -(γ / 32) := by linarith [hγ.1]
          have := mul_le_mul_of_nonneg_right hco hr0
          rw [he]
          linarith
  have hgd : ∑ i ∈ range (N + 1), Gd i ^ 2 ≤ Cg * Cf * K7 * d * (d : ℝ) ^ (-(γ / 32 * r)) *
      zG G d v N := by
    have hmax : 0 ≤ Cg * (1 + (r : ℝ)) * (d : ℝ) ^ (δ * r) * ((d : ℝ)⁻¹) ^ aG2 Cm r := by
      positivity
    calc ∑ i ∈ range (N + 1), Gd i ^ 2
        ≤ ∑ i ∈ range (N + 1),
            Cg * (1 + (r : ℝ)) * (d : ℝ) ^ (δ * r) * ((d : ℝ)⁻¹) ^ aG2 Cm r * Gd i :=
          sum_le_sum fun i _ => by
            rw [sq]; exact mul_le_mul_of_nonneg_right (hGle i) (hG0 i)
      _ = Cg * (1 + (r : ℝ)) * (d : ℝ) ^ (δ * r) * ((d : ℝ)⁻¹) ^ aG2 Cm r *
            ∑ i ∈ range (N + 1), Gd i := by rw [mul_sum]
      _ ≤ Cg * (1 + (r : ℝ)) * (d : ℝ) ^ (δ * r) * ((d : ℝ)⁻¹) ^ aG2 Cm r *
            (Cf * (1 + (r : ℝ)) ^ 6 * (d : ℝ) ^ (δ * r) * zG G d v N) :=
          mul_le_mul_of_nonneg_left hGsum hmax
      _ = Cg * Cf * zG G d v N * ((1 + (r : ℝ)) * (d : ℝ) ^ (δ * r) *
            ((d : ℝ)⁻¹) ^ aG2 Cm r * ((1 + (r : ℝ)) ^ 6 * (d : ℝ) ^ (δ * r))) := by ring
      _ ≤ Cg * Cf * zG G d v N * (K7 * d * (d : ℝ) ^ (-(γ / 32 * r))) :=
          mul_le_mul_of_nonneg_left hexpG (by positivity)
      _ = _ := by ring
  have hsq2 : ∀ i, (Gd i + B i) ^ 2 ≤ 2 * Gd i ^ 2 + 2 * B i ^ 2 := fun i => by
    nlinarith [sq_nonneg (Gd i - B i)]
  calc ∑ i ∈ range (N + 1), rowK G v N d Cm Cdisp C0 geo δ i r ^ 2
      = ∑ i ∈ range (N + 1), (Gd i + B i) ^ 2 := sum_congr rfl fun i _ => by rw [hsplit i]
    _ ≤ ∑ i ∈ range (N + 1), (2 * Gd i ^ 2 + 2 * B i ^ 2) := sum_le_sum fun i _ => hsq2 i
    _ = 2 * ∑ i ∈ range (N + 1), Gd i ^ 2 + 2 * ∑ i ∈ range (N + 1), B i ^ 2 := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ 2 * (Cg * Cf * K7 * d * (d : ℝ) ^ (-(γ / 32 * r)) * zG G d v N) +
          2 * (Cr * Cc * (C5 * K * d) * (d : ℝ) ^ (-(γ / 32 * r)) * zG G d v N) :=
        add_le_add (mul_le_mul_of_nonneg_left hgd (by norm_num))
          (mul_le_mul_of_nonneg_left hbad (by norm_num))
    _ = _ := by ring

/-- **(G2)** (`proof/geometry.md:15–22`), producer of `SCShort.G2Iface` (`SCShortDefs.lean:615`). -/
theorem g2 {d : ℕ} (hd : 2 ≤ d) (Cm Cdisp C0 : ℕ) (hCm : 1 ≤ Cm)
    (hN5 : SCLevels.LVN5Stmt d) (hN6 : SCLevels.LVN6Stmt d) :
    SCShort.G2Iface d Cm Cdisp C0 := by
  have hγ := SCGeom.gammaG1_pos_le hCm
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hd1' : (1 : ℝ) ≤ d := hd1.le
  have hd0 : (0 : ℝ) < d := by linarith
  refine ⟨delta0 Cm, delta0_pos hCm, fun δ hδ hδ0 => ?_⟩
  have hδγ : δ ≤ SCGeom.gammaG1 Cm / 100 := hδ0
  have hδ1 : δ ≤ 1 := by linarith [hγ.2]
  obtain ⟨Cr, hCr, hrow⟩ := N.row_max hd Cm Cdisp C0
  obtain ⟨Cc, hCc, hcol⟩ := N.col hd hCm Cdisp C0 hN6
  obtain ⟨Cs, hCs, hS⟩ := N.first_simple hd Cm Cdisp C0
  obtain ⟨Cl, hCl, hL⟩ := N.first_loop hd Cm Cdisp C0
  obtain ⟨Cg, hCg, hgood⟩ := N.row_good hd hCm Cdisp C0 δ hδ hδ0
  obtain ⟨C5, hC5, hN5'⟩ := hN5
  obtain ⟨K, hK, hKabs⟩ := SCGeom.poly_absorb hd1 (η := SCGeom.gammaG1 Cm / 8)
    (by linarith [hγ.1]) 6
  obtain ⟨K7, hK7, hK7abs⟩ := SCGeom.poly_absorb hd1 (η := SCGeom.gammaG1 Cm / 100)
    (by linarith [hγ.1]) 7
  -- the per-length rate and constant of the squared row sums
  set c : ℝ := SCGeom.gammaG1 Cm / 32 with hcdef
  have hc0 : 0 < c := by rw [hcdef]; linarith [hγ.1]
  set Ct : ℝ := 2 * (Cr * Cc * (C5 * K * d)) + 2 * (Cg * (Cs + Cl) * K7 * d) with hCtdef
  have hCt : 0 ≤ Ct := by positivity
  -- Minkowski data
  set κ : ℝ := c * Real.log d / 4 with hκdef
  have hlog : 0 < Real.log d := Real.log_pos hd1
  have hκ : 0 < κ := by positivity
  set q : ℝ := Real.exp (-κ) with hqdef
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by
    rw [hqdef, ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  set C : ℝ := max (max (Cs + Cl) 6) (max Cc (Ct / (1 - q) ^ 2)) with hCdef
  have hC6 : (6 : ℝ) ≤ C := le_max_of_le_left (le_max_right _ _)
  have hCsl : Cs + Cl ≤ C := le_max_of_le_left (le_max_left _ _)
  have hCcC : Cc ≤ C := le_max_of_le_right (le_max_left _ _)
  have hCtC : Ct / (1 - q) ^ 2 ≤ C := le_max_of_le_right (le_max_right _ _)
  -- the first bound, for every graph
  have hfirst : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ u, G.degree u ≤ d + 1) → ∀ (v : ℕ → V) (N : ℕ), SCLevels.IsBackbone G v N →
      ∀ (geo : V → V → List V), IsGeoMap G geo → ∀ r : ℕ, 1 ≤ r →
        ∑ i ∈ range (N + 1), ∑ o ∈ range (N + 1), witMassK G v N d Cm Cdisp C0 geo δ i o r ≤
          (Cs + Cl) * (1 + (r : ℝ)) ^ 6 * (d : ℝ) ^ (δ * r) * zG G d v N := by
    intro V _ _ G _ hdeg v N hbb geo hgeo r hr
    have hsplit : ∑ i ∈ range (N + 1), ∑ o ∈ range (N + 1),
          witMassK G v N d Cm Cdisp C0 geo δ i o r =
        ∑ i ∈ range (N + 1), ∑ o ∈ range (N + 1), witMassS G v N d Cm Cdisp C0 geo δ i o r +
          ∑ i ∈ range (N + 1), ∑ o ∈ range (N + 1), witMassL G v N d Cm Cdisp C0 geo δ i o r := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib]
      exact sum_congr rfl fun o _ => witMassK_split G v N d Cm Cdisp C0 geo δ i o r
    rw [hsplit]
    have h1 := hS V G hdeg v N hbb geo hgeo δ hδ hδ1 r hr
    have h2 := hL V G hdeg v N hbb geo hgeo δ hδ hδ1 r hr
    calc _ ≤ Cs * (1 + (r : ℝ)) ^ 6 * (d : ℝ) ^ (δ * r) * zG G d v N +
            Cl * (1 + (r : ℝ)) ^ 6 * (d : ℝ) ^ (δ * r) * zG G d v N := add_le_add h1 h2
      _ = _ := by ring
  refine ⟨κ, C, hκ, by linarith, fun V _ _ G _ hdeg v N hbb geo hgeo => ⟨?_, ?_, ?_⟩⟩
  · -- first bound
    intro r hr
    have hZ := zG_nonneg G hd hdeg v N
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hpow : (1 + (r : ℝ)) ^ 6 ≤ (1 + (r : ℝ)) ^ C := by
      rw [← Real.rpow_natCast]
      exact rpow_mono (by linarith) (by exact_mod_cast hC6)
    have hdr : 0 ≤ (d : ℝ) ^ (δ * r) := Real.rpow_nonneg hd0.le _
    calc _ ≤ (Cs + Cl) * (1 + (r : ℝ)) ^ 6 * (d : ℝ) ^ (δ * r) * zG G d v N :=
          hfirst V G hdeg v N hbb geo hgeo r hr
      _ = (Cs + Cl) * (1 + (r : ℝ)) ^ 6 * ((d : ℝ) ^ (δ * r) * zG G d v N) := by ring
      _ ≤ C * (1 + (r : ℝ)) ^ C * ((d : ℝ) ^ (δ * r) * zG G d v N) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul hCsl hpow (by positivity) (by linarith))
            (mul_nonneg hdr hZ)
      _ = C * (1 + (r : ℝ)) ^ C * (d : ℝ) ^ (δ * r) *
            SCLevels.zN5 G d (SCLevels.bbList v N) := by ring
  · -- second bound
    intro r hr o ho
    refine (hcol V G hdeg v N hbb geo hgeo δ hδ r hr o ho).trans ?_
    exact mul_le_mul_of_nonneg_right hCcC (Real.rpow_nonneg hd0.le _)
  · -- third bound
    intro Rmax
    have hZ := zG_nonneg G hd hdeg v N
    have hper : ∀ r : ℕ, 1 ≤ r →
        ∑ i ∈ range (N + 1), rowK G v N d Cm Cdisp C0 geo δ i r ^ 2 ≤
          Ct * (d : ℝ) ^ (-(c * r)) * zG G d v N := by
      intro r hr
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      have hcard := (hN5' V G hdeg v N hbb (4 * aG2 Cm r)).2
      have := sq_row_le G hd v N geo hCm Cdisp C0 hδ hδγ hZ hCr hCc hC5 hCg
        (add_nonneg hCs hCl) hK.le hK7.le r
        (fun i => hrow V G hdeg v N hbb geo hgeo δ hδ i r)
        (fun o ho => hcol V G hdeg v N hbb geo hgeo δ hδ r hr o ho)
        hcard
        (fun i => hgood V G hdeg v N hbb geo hgeo i r)
        (hfirst V G hdeg v N hbb geo hgeo r hr)
        (hKabs r hr0) (hK7abs r hr0)
      exact this
    -- Minkowski over the lengths `r`
    obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℕ → ℝ, ρ = fun r : ℕ => Real.exp (κ * r) *
        Real.sqrt (Ct * zG G d v N) * Real.exp (-(c * Real.log d * r / 2)) := ⟨_, rfl⟩
    have hρ0 : ∀ r ∈ Icc 1 Rmax, 0 ≤ ρ r := fun r _ => by rw [hρdef]; positivity
    have hu : ∀ r ∈ Icc 1 Rmax, ∑ i : Fin (N + 1),
        (Real.exp (κ * r) * rowK G v N d Cm Cdisp C0 geo δ i r) ^ 2 ≤ ρ r ^ 2 := by
      intro r hr
      have hr1 : 1 ≤ r := (mem_Icc.mp hr).1
      have h := hper r hr1
      rw [sum_range (fun i => rowK G v N d Cm Cdisp C0 geo δ i r ^ 2)] at h
      have e1 : Real.exp (-(c * Real.log d * r / 2)) ^ 2 = Real.exp (-(c * Real.log d * r)) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have e2 : (d : ℝ) ^ (-(c * r)) = Real.exp (-(c * Real.log d * r)) := by
        rw [Real.rpow_def_of_pos hd0]; congr 1; ring
      have hsq : ρ r ^ 2 = Real.exp (κ * r) ^ 2 * (Ct * (d : ℝ) ^ (-(c * r)) * zG G d v N) := by
        rw [hρdef]
        simp only
        rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hCt hZ), e1, e2]
        ring
      rw [hsq]
      calc ∑ i : Fin (N + 1), (Real.exp (κ * r) * rowK G v N d Cm Cdisp C0 geo δ i r) ^ 2
          = Real.exp (κ * r) ^ 2 * ∑ i : Fin (N + 1), rowK G v N d Cm Cdisp C0 geo δ i r ^ 2 := by
            rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
    have hmink := SCGen.minkowski_sum (N := Fin (N + 1)) (Icc 1 Rmax)
      (fun r i => Real.exp (κ * r) * rowK G v N d Cm Cdisp C0 geo δ i r) ρ hρ0 hu
    have hρq : ∀ r : ℕ, ρ r = Real.sqrt (Ct * zG G d v N) * q ^ r := fun r => by
      rw [hρdef, hqdef]
      simp only
      rw [← Real.exp_nat_mul, mul_comm (Real.exp (κ * r)), mul_assoc, ← Real.exp_add]
      congr 2
      rw [hκdef]
      ring
    have h1mq : 0 < 1 - q := by linarith
    have hgeom : ∑ r ∈ Icc 1 Rmax, q ^ r ≤ 1 / (1 - q) := by
      calc ∑ r ∈ Icc 1 Rmax, q ^ r
          ≤ ∑ r ∈ range (Rmax + 1), q ^ r :=
            sum_le_sum_of_subset_of_nonneg
              (fun r hr => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hr).2))
              (fun r _ _ => by positivity)
        _ = (1 - q ^ (Rmax + 1)) / (1 - q) := by
            rw [geom_sum_eq hq1.ne (Rmax + 1)]
            rw [div_eq_div_iff (by linarith) h1mq.ne']
            ring
        _ ≤ 1 / (1 - q) := by
            refine div_le_div_of_nonneg_right ?_ h1mq.le
            have : 0 ≤ q ^ (Rmax + 1) := by positivity
            linarith
    have hsumρ : ∑ r ∈ Icc 1 Rmax, ρ r ≤ Real.sqrt (Ct * zG G d v N) * (1 / (1 - q)) := by
      simp_rw [hρq]
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hgeom (Real.sqrt_nonneg _)
    have hsumρ0 : 0 ≤ ∑ r ∈ Icc 1 Rmax, ρ r := sum_nonneg hρ0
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
      _ ≤ (Real.sqrt (Ct * zG G d v N) * (1 / (1 - q))) ^ 2 :=
          pow_le_pow_left₀ hsumρ0 hsumρ 2
      _ = Ct / (1 - q) ^ 2 * zG G d v N := by
          rw [mul_pow, Real.sq_sqrt (mul_nonneg hCt hZ)]
          field_simp
      _ ≤ C * SCLevels.zN5 G d (SCLevels.bbList v N) :=
          mul_le_mul_of_nonneg_right hCtC hZ

end CritFPTAS.GeomG2
