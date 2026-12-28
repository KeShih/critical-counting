import CritFPTAS.SCClkSibMajN_bad_ll_reg

/-!
# BAD-L helper (private split of `bad_ll`): "the remaining case"

pathpairs.tex "A failed test", last case: "The remaining case has a failed test only on the side with
a small starting row, and a large starting row on the other. For each pair take Cauchy–Schwarz over
time, endpoint and observations. … On the small side the integrated squared row is bounded by its
maximum entry times its row sum inside the integral … Thus the same estimates (armbad) and (armmax),
both with main scale `w`, give a bound … `C_J w^{D_3} w^{-J}`." Here the Cauchy–Schwarz step is the
pointwise `XY ≤ (θX² + Y²/θ)/2` (`badllN_amgm`), and the small side over the scales beyond `Q` is
`≤ 2^{-Q} K Φ` (`badll_IX_le`). AI work, not human-reviewed.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace CritFPTAS
namespace SCClkSib
namespace SM

open Finset SimpleGraph SCClkRows SCClkRows.NP

section r1

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {T : Finset V} {b : V → ℝ} {α δ : ℝ} {d j : ℕ}

/-- The aggregated arm `X(k,r,z) = Σ_σ c^{|σ|} Σ_m f(k,r,σ,m,z)`. -/
def badllAgg (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (b : V → ℝ) (α δ : ℝ)
    (d j : ℕ) (f : ℕ → List (Finset V) → List (ℕ × ℕ) → ℕ → V → ℝ) (k : ℕ)
    (r : List (Finset V)) (z : V) : ℝ :=
  ∑ σ ∈ rdnLSel (rdnLF δ j α) k, ((rdM G T b δ j).ε * rdCA d) ^ σ.length *
    ∑ m ∈ range (Fintype.card V + 1), f k r σ m z

/-- The integrated squared aggregated arm `Σ_k Σ_r ε P(r) Σ_z X²`. -/
def badllI2 (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (b : V → ℝ) (α δ : ℝ)
    (d j : ℕ) (f : ℕ → List (Finset V) → List (ℕ × ℕ) → ℕ → V → ℝ) : ℝ :=
  ∑ k ∈ range (j + 1), ∑ r ∈ (rdM G T b δ j).recs k,
    (rdM G T b δ j).recordProb r * (rdM G T b δ j).ε * ∑ z, badllAgg G T b α δ d j f k r z ^ 2

theorem badllN_eq_agg (f₁ f₂ : ℕ → List (Finset V) → List (ℕ × ℕ) → ℕ → V → ℝ) :
    badllN G T b α δ d j (fun k r σ₁ m₁ σ₂ m₂ z => f₁ k r σ₁ m₁ z * f₂ k r σ₂ m₂ z) =
      ∑ k ∈ range (j + 1), ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
        ((rdM G T b δ j).ε * (rdCR d ^ 2 *
          ∑ z, badllAgg G T b α δ d j f₁ k r z * badllAgg G T b α δ d j f₂ k r z)) := by
  unfold badllN badllAgg
  refine sum_congr rfl fun k _ => sum_congr rfl fun r _ => ?_
  congr 3
  set c := (rdM G T b δ j).ε * rdCA d
  set S := rdnLSel (rdnLF δ j α) k
  set R := range (Fintype.card V + 1)
  have hab : ∀ (a b' : ℝ) (F₁ F₂ : ℕ → ℝ), (a * ∑ m₁ ∈ R, F₁ m₁) * (b' * ∑ m₂ ∈ R, F₂ m₂) =
      ∑ m₁ ∈ R, ∑ m₂ ∈ R, a * b' * (F₁ m₁ * F₂ m₂) := by
    intro a b' F₁ F₂
    rw [mul_mul_mul_comm, sum_mul_sum, mul_sum]
    exact sum_congr rfl fun _ _ => by rw [mul_sum]
  symm
  calc ∑ z, (∑ σ₁ ∈ S, c ^ σ₁.length * ∑ m₁ ∈ R, f₁ k r σ₁ m₁ z) *
        (∑ σ₂ ∈ S, c ^ σ₂.length * ∑ m₂ ∈ R, f₂ k r σ₂ m₂ z)
      = ∑ z, ∑ σ₁ ∈ S, ∑ σ₂ ∈ S, ∑ m₁ ∈ R, ∑ m₂ ∈ R,
          c ^ σ₁.length * c ^ σ₂.length * (f₁ k r σ₁ m₁ z * f₂ k r σ₂ m₂ z) := by
        refine sum_congr rfl fun z _ => ?_
        rw [sum_mul_sum]
        exact sum_congr rfl fun σ₁ _ => sum_congr rfl fun σ₂ _ => hab _ _ _ _
    _ = ∑ σ₁ ∈ S, ∑ σ₂ ∈ S, ∑ m₁ ∈ R, ∑ m₂ ∈ R, ∑ z,
          c ^ σ₁.length * c ^ σ₂.length * (f₁ k r σ₁ m₁ z * f₂ k r σ₂ m₂ z) := by
        rw [sum_comm]
        refine sum_congr rfl fun σ₁ _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun σ₂ _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun m₁ _ => ?_
        rw [sum_comm]
    _ = _ := by
        refine sum_congr rfl fun σ₁ _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun m₁ _ => sum_congr rfl fun σ₂ _ => sum_congr rfl fun m₂ _ => ?_
        rw [mul_sum]

/-- **Cauchy–Schwarz over time, endpoint and observations, as AM–GM**:
`N(f₁f₂) ≤ (C_R²/2)(θ I(f₁) + I(f₂)/θ)`. -/
theorem badllN_amgm (hb : ∀ v, 0 ≤ b v) (hδ : 0 ≤ δ) {θ : ℝ} (hθ : 0 < θ)
    (f₁ f₂ : ℕ → List (Finset V) → List (ℕ × ℕ) → ℕ → V → ℝ) :
    badllN G T b α δ d j (fun k r σ₁ m₁ σ₂ m₂ z => f₁ k r σ₁ m₁ z * f₂ k r σ₂ m₂ z) ≤
      rdCR d ^ 2 / 2 * (θ * badllI2 G T b α δ d j f₁ + badllI2 G T b α δ d j f₂ / θ) := by
  have hM : (rdM G T b δ j).Valid := rdM_valid hb hδ j
  have hε : 0 ≤ (rdM G T b δ j).ε := (rd_eps_facts hδ j).2.1
  rw [badllN_eq_agg]
  unfold badllI2
  rw [mul_add, mul_sum, mul_sum, div_eq_mul_inv (∑ k ∈ range (j + 1), _), sum_mul, mul_sum,
    ← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [mul_sum, mul_sum, sum_mul, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun r _ => ?_
  have hP := SCClock.ClockData.recordProb_nonneg hM r
  have hz : ∀ z, badllAgg G T b α δ d j f₁ k r z * badllAgg G T b α δ d j f₂ k r z ≤
      (θ * badllAgg G T b α δ d j f₁ k r z ^ 2 + badllAgg G T b α δ d j f₂ k r z ^ 2 / θ) / 2 := by
    intro z
    set x := badllAgg G T b α δ d j f₁ k r z
    set y := badllAgg G T b α δ d j f₂ k r z
    have key : (θ * x ^ 2 + y ^ 2 / θ) / 2 - x * y = (θ * x - y) ^ 2 / (2 * θ) := by
      field_simp; ring
    nlinarith [div_nonneg (sq_nonneg (θ * x - y)) (by positivity : (0 : ℝ) ≤ 2 * θ)]
  have hsum := sum_le_sum fun z (_ : z ∈ univ) => hz z
  rw [← sum_div, sum_add_distrib, ← mul_sum, ← sum_div] at hsum
  calc (rdM G T b δ j).recordProb r * ((rdM G T b δ j).ε * (rdCR d ^ 2 *
        ∑ z, badllAgg G T b α δ d j f₁ k r z * badllAgg G T b α δ d j f₂ k r z))
      ≤ (rdM G T b δ j).recordProb r * ((rdM G T b δ j).ε * (rdCR d ^ 2 *
        ((θ * ∑ z, badllAgg G T b α δ d j f₁ k r z ^ 2 +
          (∑ z, badllAgg G T b α δ d j f₂ k r z ^ 2) / θ) / 2))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsum (sq_nonneg _)) hε) hP
    _ = _ := by field_simp

theorem badll_perm4 {κ ρ ι : Type*} (K : Finset κ) (R : κ → Finset ρ) (Z : Finset ι)
    (S : Finset ℕ) (w : κ → ρ → ℝ) (A : ℝ) (a : ℕ → ℝ) (h : ℕ → κ → ρ → ι → ℝ) :
    ∑ k ∈ K, ∑ r ∈ R k, w k r * ∑ z ∈ Z, A * ∑ q ∈ S, a q * h q k r z =
      A * ∑ q ∈ S, a q * ∑ k ∈ K, ∑ r ∈ R k, w k r * ∑ z ∈ Z, h q k r z := by
  simp only [mul_sum]
  calc ∑ k ∈ K, ∑ r ∈ R k, ∑ z ∈ Z, ∑ q ∈ S, w k r * (A * (a q * h q k r z))
      = ∑ k ∈ K, ∑ r ∈ R k, ∑ q ∈ S, ∑ z ∈ Z, w k r * (A * (a q * h q k r z)) :=
        sum_congr rfl fun k _ => sum_congr rfl fun r _ => sum_comm
    _ = ∑ k ∈ K, ∑ q ∈ S, ∑ r ∈ R k, ∑ z ∈ Z, w k r * (A * (a q * h q k r z)) :=
        sum_congr rfl fun k _ => sum_comm
    _ = ∑ q ∈ S, ∑ k ∈ K, ∑ r ∈ R k, ∑ z ∈ Z, w k r * (A * (a q * h q k r z)) := sum_comm
    _ = _ := sum_congr rfl fun q _ => sum_congr rfl fun k _ => sum_congr rfl fun r _ =>
        sum_congr rfl fun z _ => by ring

/-- Weighted Cauchy–Schwarz over the dyadic scales beyond `Q`. -/
theorem badll_cs_scales (N Q : ℕ) (x : ℕ → ℝ) :
    (∑ q ∈ (range N).filter (fun q => Q < q), x q) ^ 2 ≤
      (2 * ((1 : ℝ) / 2) ^ Q) * ∑ q ∈ (range N).filter (fun q => Q < q), (2 : ℝ) ^ q * x q ^ 2 := by
  set s := (range N).filter (fun q => Q < q)
  have h2 : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : ∀ q : ℕ, 0 < Real.sqrt 2 ^ q := fun q => pow_pos (by positivity) q
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun q => (Real.sqrt 2 ^ q)⁻¹)
    (fun q => Real.sqrt 2 ^ q * x q)
  have e1 : ∀ q, (Real.sqrt 2 ^ q)⁻¹ * (Real.sqrt 2 ^ q * x q) = x q := fun q => by
    field_simp [(hpos q).ne']
  have e2 : ∀ q : ℕ, ((Real.sqrt 2 ^ q)⁻¹) ^ 2 = ((1 : ℝ) / 2) ^ q := fun q => by
    rw [inv_pow, ← pow_mul, mul_comm, pow_mul, hs2, one_div, inv_pow]
  have e3 : ∀ q : ℕ, (Real.sqrt 2 ^ q * x q) ^ 2 = (2 : ℝ) ^ q * x q ^ 2 := fun q => by
    rw [mul_pow, ← pow_mul, mul_comm q 2, pow_mul, hs2]
  simp only [e1, e2, e3] at h
  refine h.trans (mul_le_mul_of_nonneg_right (badll_geom_sum Q N)
    (sum_nonneg fun q _ => by positivity))

theorem badll_agg_blocks (f : ℕ → List (Finset V) → List (ℕ × ℕ) → ℕ → V → ℝ) (k : ℕ)
    (r : List (Finset V)) (z : V) :
    badllAgg G T b α δ d j f k r z = ∑ q ∈ range (Fintype.card V + 1),
      ∑ σ ∈ rdnLSel (rdnLF δ j α) k, ((rdM G T b δ j).ε * rdCA d) ^ σ.length *
        ∑ m ∈ badllBlk (Fintype.card V) q, f k r σ m z := by
  unfold badllAgg
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [badll_sum_blocks, mul_sum]

/-- **The small side of the remaining case** over the scales beyond `Q` (expected row sum (armbad)
times the maximum entry (armmax) on small rows, `J ≥ p + 2`): `I ≤ 8·4^p 2^{-Q} P_b Ψ P_m √C_J`. -/
theorem badll_IX_le (hb : ∀ v, 0 ≤ b v) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {F : ℕ → List (Finset V) → List (ℕ × ℕ) → ℕ → V → ℝ} (hF : ∀ k r σ m z, 0 ≤ F k r σ m z)
    {Cb cb Cm c' Ψ CJ J Pb Pm : ℝ} {D₁ p : ℕ} (hCb : 0 ≤ Cb) (hCm : 0 ≤ Cm) (hcb : 0 < cb)
    (hc' : 0 < c') (hΨ : 0 ≤ Ψ) (hCJ : 0 ≤ CJ) (hJ : (p : ℝ) + 2 ≤ J)
    (hPb : ∀ k ∈ range (j + 1), ∑ σ ∈ rdnLSel (rdnLF δ j α) k,
      ((rdM G T b δ j).ε * rdCA d) ^ σ.length * (Cb ^ (σ.length + 1) * badllPi σ ^ (D₁ + p)) ≤ Pb)
    (hPm : ∀ k ∈ range (j + 1), ∑ σ ∈ rdnLSel (rdnLF δ j α) k,
      ((rdM G T b δ j).ε * rdCA d) ^ σ.length * Cm ^ (σ.length + 1) ≤ Pm)
    (HB : ∀ k ∈ range (j + 1), ∀ σ ∈ rdnLSel (rdnLF δ j α) k, ∀ q : ℕ,
      ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
        ∑ z, ∑ m ∈ badllBlk (Fintype.card V) q, F k r σ m z ≤
      Cb ^ (σ.length + 1) * badllPi σ ^ (D₁ + p) *
        ((2 * (2 : ℝ) ^ q + 2) ^ p * Real.exp (-(cb * SCClock.gridT (epsJ δ (j + 1)) k *
          (2 : ℝ) ^ q))) * Ψ)
    (HM : ∀ k ∈ range (j + 1), ∀ σ ∈ rdnLSel (rdnLF δ j α) k, ∀ q : ℕ,
      ∀ r ∈ (rdM G T b δ j).recs k, ∀ z,
        ∑ m ∈ badllBlk (Fintype.card V) q, F k r σ m z ≤
          Cm ^ (σ.length + 1) * (Real.sqrt CJ * Real.exp (-(c' * SCClock.gridT (epsJ δ (j + 1)) k *
            (2 : ℝ) ^ q)) * ((2 : ℝ) ^ q) ^ (-J)))
    (Q : ℕ) :
    badllI2 G T b α δ d j (fun k r σ m z => if Q < Nat.log 2 m then F k r σ m z else 0) ≤
      2 * ((1 : ℝ) / 2) ^ Q * ((Pm * Real.sqrt CJ) * (Pb * Ψ) * (4 ^ p * 2)) := by
  have hM : (rdM G T b δ j).Valid := rdM_valid hb hδ0.le j
  have hε : 0 ≤ (rdM G T b δ j).ε := (rd_eps_facts hδ0.le j).2.1
  have hc : 0 ≤ (rdM G T b δ j).ε * rdCA d := mul_nonneg hε (by linarith [one_le_rdCA d])
  set N := Fintype.card V
  set c := (rdM G T b δ j).ε * rdCA d
  set S := (range (N + 1)).filter (fun q => Q < q)
  set Xq : ℕ → ℕ → List (Finset V) → V → ℝ := fun q k r z =>
    ∑ σ ∈ rdnLSel (rdnLF δ j α) k, c ^ σ.length * ∑ m ∈ badllBlk N q, F k r σ m z
  have hXq0 : ∀ q k r z, 0 ≤ Xq q k r z := fun q k r z =>
    sum_nonneg fun σ _ => mul_nonneg (by positivity) (sum_nonneg fun m _ => hF _ _ _ _ _)
  -- the aggregated arm is the sum of the blocks beyond `Q`
  have hagg : ∀ k r z, badllAgg G T b α δ d j
      (fun k r σ m z => if Q < Nat.log 2 m then F k r σ m z else 0) k r z = ∑ q ∈ S, Xq q k r z := by
    intro k r z
    rw [badll_agg_blocks, sum_filter]
    refine sum_congr rfl fun q _ => ?_
    split_ifs with hq
    · refine sum_congr rfl fun σ _ => ?_
      congr 1
      exact sum_congr rfl fun m hm => by rw [if_pos (by rw [(badll_mem_blk.mp hm).2]; exact hq)]
    · refine sum_eq_zero fun σ _ => ?_
      rw [sum_eq_zero fun m hm => by rw [if_neg (by rw [(badll_mem_blk.mp hm).2]; exact hq)],
        mul_zero]
  -- per block: `Σ ε P Σ_z X_q² ≤ M_q B_q`
  set Mq : ℕ → ℝ := fun q => Pm * (Real.sqrt CJ * ((2 : ℝ) ^ q) ^ (-J))
  set Bq : ℕ → ℝ := fun q => Pb * ((2 * (2 : ℝ) ^ q + 2) ^ p * Ψ)
  have hMq : ∀ q, ∀ k ∈ range (j + 1), ∀ r ∈ (rdM G T b δ j).recs k, ∀ z, Xq q k r z ≤ Mq q := by
    intro q k hk r hr z
    have hexp : ∀ σ : List (ℕ × ℕ), Cm ^ (σ.length + 1) * (Real.sqrt CJ * Real.exp (-(c' *
        SCClock.gridT (epsJ δ (j + 1)) k * (2 : ℝ) ^ q)) * ((2 : ℝ) ^ q) ^ (-J)) ≤
        Cm ^ (σ.length + 1) * (Real.sqrt CJ * ((2 : ℝ) ^ q) ^ (-J)) := by
      intro σ
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have he : Real.exp (-(c' * SCClock.gridT (epsJ δ (j + 1)) k * (2 : ℝ) ^ q)) ≤ 1 := by
        rw [Real.exp_le_one_iff, neg_nonpos]
        exact mul_nonneg (mul_nonneg hc'.le (rd_gridT_nonneg hδ0.le j k)) (by positivity)
      have h0 : 0 ≤ ((2 : ℝ) ^ q) ^ (-J) := Real.rpow_nonneg (by positivity) _
      nlinarith [Real.sqrt_nonneg CJ, mul_nonneg (Real.sqrt_nonneg CJ) h0]
    calc Xq q k r z ≤ ∑ σ ∈ rdnLSel (rdnLF δ j α) k, c ^ σ.length *
          (Cm ^ (σ.length + 1) * (Real.sqrt CJ * ((2 : ℝ) ^ q) ^ (-J))) :=
          sum_le_sum fun σ hσ => mul_le_mul_of_nonneg_left
            ((HM k hk σ hσ q r hr z).trans (hexp σ)) (by positivity)
      _ = (∑ σ ∈ rdnLSel (rdnLF δ j α) k, c ^ σ.length * Cm ^ (σ.length + 1)) *
          (Real.sqrt CJ * ((2 : ℝ) ^ q) ^ (-J)) := by
          rw [sum_mul]; exact sum_congr rfl fun σ _ => by ring
      _ ≤ Mq q := mul_le_mul_of_nonneg_right (hPm k hk)
          (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (by positivity) _))
  have hBq : ∀ q, ∀ k ∈ range (j + 1), ∑ r ∈ (rdM G T b δ j).recs k,
      (rdM G T b δ j).recordProb r * ∑ z, Xq q k r z ≤ Bq q := by
    intro q k hk
    have hexp : ∀ σ : List (ℕ × ℕ), Cb ^ (σ.length + 1) * badllPi σ ^ (D₁ + p) *
        ((2 * (2 : ℝ) ^ q + 2) ^ p * Real.exp (-(cb * SCClock.gridT (epsJ δ (j + 1)) k *
          (2 : ℝ) ^ q))) * Ψ ≤
        Cb ^ (σ.length + 1) * badllPi σ ^ (D₁ + p) * ((2 * (2 : ℝ) ^ q + 2) ^ p * Ψ) := by
      intro σ
      have he : Real.exp (-(cb * SCClock.gridT (epsJ δ (j + 1)) k * (2 : ℝ) ^ q)) ≤ 1 := by
        rw [Real.exp_le_one_iff, neg_nonpos]
        exact mul_nonneg (mul_nonneg hcb.le (rd_gridT_nonneg hδ0.le j k)) (by positivity)
      have h0 : 0 ≤ Cb ^ (σ.length + 1) * badllPi σ ^ (D₁ + p) :=
        mul_nonneg (by positivity) (pow_nonneg (badllPi_nonneg σ) _)
      have h1 : (0 : ℝ) ≤ (2 * (2 : ℝ) ^ q + 2) ^ p := by positivity
      nlinarith [mul_nonneg h0 h1, mul_nonneg (mul_nonneg h0 h1) hΨ]
    calc ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r * ∑ z, Xq q k r z
        = ∑ σ ∈ rdnLSel (rdnLF δ j α) k, c ^ σ.length * ∑ r ∈ (rdM G T b δ j).recs k,
            (rdM G T b δ j).recordProb r * ∑ z, ∑ m ∈ badllBlk N q, F k r σ m z := by
          calc ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r * ∑ z, Xq q k r z
              = ∑ r ∈ (rdM G T b δ j).recs k, ∑ σ ∈ rdnLSel (rdnLF δ j α) k, c ^ σ.length *
                  ((rdM G T b δ j).recordProb r * ∑ z, ∑ m ∈ badllBlk N q, F k r σ m z) := by
                refine sum_congr rfl fun r _ => ?_
                simp only [Xq]
                rw [sum_comm, mul_sum]
                refine sum_congr rfl fun σ _ => ?_
                rw [← mul_sum]; ring
            _ = _ := by
                rw [sum_comm]; exact sum_congr rfl fun σ _ => by rw [mul_sum]
      _ ≤ ∑ σ ∈ rdnLSel (rdnLF δ j α) k, c ^ σ.length *
            (Cb ^ (σ.length + 1) * badllPi σ ^ (D₁ + p) * ((2 * (2 : ℝ) ^ q + 2) ^ p * Ψ)) :=
          sum_le_sum fun σ hσ => mul_le_mul_of_nonneg_left
            ((HB k hk σ hσ q).trans (hexp σ)) (by positivity)
      _ = (∑ σ ∈ rdnLSel (rdnLF δ j α) k, c ^ σ.length *
            (Cb ^ (σ.length + 1) * badllPi σ ^ (D₁ + p))) * ((2 * (2 : ℝ) ^ q + 2) ^ p * Ψ) := by
          rw [sum_mul]; exact sum_congr rfl fun σ _ => by ring
      _ ≤ Bq q := mul_le_mul_of_nonneg_right (hPb k hk) (by positivity)
  have hKe : ((j : ℝ) + 1) * (rdM G T b δ j).ε ≤ 1 := by
    have := rdM_Keps (G := G) (T := T) (b := b) hδ0.le j
    push_cast at this; linarith
  have hMq0 : ∀ q, 0 ≤ Mq q := fun q => by
    have h0 : (0 : ℝ) ≤ ∑ σ ∈ rdnLSel (rdnLF δ j α) 0, c ^ σ.length * Cm ^ (σ.length + 1) :=
      sum_nonneg fun σ _ => by positivity
    have := (h0.trans (hPm 0 (by simp)))
    exact mul_nonneg this (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (by positivity) _))
  have hblock : ∀ q, ∑ k ∈ range (j + 1), ∑ r ∈ (rdM G T b δ j).recs k,
      (rdM G T b δ j).recordProb r * (rdM G T b δ j).ε * ∑ z, Xq q k r z ^ 2 ≤ Mq q * Bq q := by
    intro q
    calc ∑ k ∈ range (j + 1), ∑ r ∈ (rdM G T b δ j).recs k,
          (rdM G T b δ j).recordProb r * (rdM G T b δ j).ε * ∑ z, Xq q k r z ^ 2
        ≤ ∑ k ∈ range (j + 1), (rdM G T b δ j).ε * (Mq q * Bq q) := by
          refine sum_le_sum fun k hk => ?_
          calc ∑ r ∈ (rdM G T b δ j).recs k,
                (rdM G T b δ j).recordProb r * (rdM G T b δ j).ε * ∑ z, Xq q k r z ^ 2
              ≤ ∑ r ∈ (rdM G T b δ j).recs k,
                (rdM G T b δ j).recordProb r * (rdM G T b δ j).ε * ∑ z, Mq q * Xq q k r z := by
                refine sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => ?_)
                  (mul_nonneg (SCClock.ClockData.recordProb_nonneg hM r) hε)
                rw [sq]
                exact mul_le_mul_of_nonneg_right (hMq q k hk r hr z) (hXq0 q k r z)
            _ = (rdM G T b δ j).ε * Mq q * ∑ r ∈ (rdM G T b δ j).recs k,
                (rdM G T b δ j).recordProb r * ∑ z, Xq q k r z := by
                rw [mul_sum]; exact sum_congr rfl fun r _ => by rw [← mul_sum]; ring
            _ ≤ (rdM G T b δ j).ε * Mq q * Bq q :=
                mul_le_mul_of_nonneg_left (hBq q k hk) (mul_nonneg hε (hMq0 q))
            _ = _ := by ring
      _ = ((j : ℝ) + 1) * (rdM G T b δ j).ε * (Mq q * Bq q) := by
          rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ 1 * (Mq q * Bq q) := by
          refine mul_le_mul_of_nonneg_right hKe (mul_nonneg (hMq0 q) ?_)
          have h0 : (0 : ℝ) ≤ ∑ σ ∈ rdnLSel (rdnLF δ j α) 0, c ^ σ.length *
              (Cb ^ (σ.length + 1) * badllPi σ ^ (D₁ + p)) :=
            sum_nonneg fun σ _ => mul_nonneg (by positivity)
              (mul_nonneg (by positivity) (pow_nonneg (badllPi_nonneg σ) _))
          exact mul_nonneg (h0.trans (hPb 0 (by simp))) (by positivity)
      _ = Mq q * Bq q := one_mul _
  -- weighted Cauchy–Schwarz over the scales, then the block bounds
  unfold badllI2
  simp only [hagg]
  have hpt : ∀ k r z, (∑ q ∈ S, Xq q k r z) ^ 2 ≤
      (2 * ((1 : ℝ) / 2) ^ Q) * ∑ q ∈ S, (2 : ℝ) ^ q * Xq q k r z ^ 2 :=
    fun k r z => badll_cs_scales (N + 1) Q (fun q => Xq q k r z)
  calc ∑ k ∈ range (j + 1), ∑ r ∈ (rdM G T b δ j).recs k,
        (rdM G T b δ j).recordProb r * (rdM G T b δ j).ε * ∑ z, (∑ q ∈ S, Xq q k r z) ^ 2
      ≤ ∑ k ∈ range (j + 1), ∑ r ∈ (rdM G T b δ j).recs k,
        (rdM G T b δ j).recordProb r * (rdM G T b δ j).ε *
          ∑ z, (2 * ((1 : ℝ) / 2) ^ Q) * ∑ q ∈ S, (2 : ℝ) ^ q * Xq q k r z ^ 2 :=
        sum_le_sum fun k _ => sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
          (sum_le_sum fun z _ => hpt k r z)
          (mul_nonneg (SCClock.ClockData.recordProb_nonneg hM r) hε)
    _ = (2 * ((1 : ℝ) / 2) ^ Q) * ∑ q ∈ S, (2 : ℝ) ^ q * ∑ k ∈ range (j + 1),
          ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r * (rdM G T b δ j).ε *
            ∑ z, Xq q k r z ^ 2 := by
        exact badll_perm4 _ _ _ _ _ _ _ _
    _ ≤ (2 * ((1 : ℝ) / 2) ^ Q) * ∑ q ∈ S, (2 : ℝ) ^ q * (Mq q * Bq q) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun q _ =>
          mul_le_mul_of_nonneg_left (hblock q) (by positivity)) (by positivity)
    _ ≤ (2 * ((1 : ℝ) / 2) ^ Q) * ((Pm * Real.sqrt CJ) * (Pb * Ψ) * (4 ^ p * 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hPm0 : 0 ≤ Pm := (sum_nonneg fun σ _ => by positivity).trans (hPm 0 (by simp))
        have hPb0 : 0 ≤ Pb := (sum_nonneg fun σ _ => mul_nonneg (by positivity)
          (mul_nonneg (by positivity) (pow_nonneg (badllPi_nonneg σ) _))).trans (hPb 0 (by simp))
        have hterm : ∀ q ∈ S, (2 : ℝ) ^ q * (Mq q * Bq q) ≤
            (Pm * Real.sqrt CJ) * (Pb * Ψ) * (4 ^ p * ((1 : ℝ) / 2) ^ q) := by
          intro q _
          simp only [Mq, Bq]
          have h2q : (1 : ℝ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
          have hb2 : (2 * (2 : ℝ) ^ q + 2) ^ p ≤ 4 ^ p * ((2 : ℝ) ^ q) ^ p :=
            by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) p
          have hJ' : ((2 : ℝ) ^ q) ^ (-J) ≤ ((2 : ℝ) ^ q) ^ (-((p : ℝ) + 2)) :=
            Real.rpow_le_rpow_of_exponent_le h2q (by linarith)
          have hJ'' : ((2 : ℝ) ^ q) ^ (-((p : ℝ) + 2)) = (((2 : ℝ) ^ q) ^ (p + 2))⁻¹ := by
            have e : ((2 : ℝ) ^ q) ^ (((p + 2 : ℕ) : ℝ)) = ((2 : ℝ) ^ q) ^ (p + 2) :=
              Real.rpow_natCast _ _
            rw [Real.rpow_neg (by positivity), show ((p : ℝ) + 2) = ((p + 2 : ℕ) : ℝ) by push_cast; ring,
              e]
          have hpos : (0 : ℝ) < 2 ^ q := by positivity
          have hhalf : ((1 : ℝ) / 2) ^ q = ((2 : ℝ) ^ q)⁻¹ := by rw [div_pow, one_pow, one_div]
          have hX0 : 0 ≤ ((2 : ℝ) ^ q) ^ (-J) := Real.rpow_nonneg hpos.le _
          calc (2 : ℝ) ^ q * (Pm * (Real.sqrt CJ * ((2 : ℝ) ^ q) ^ (-J)) *
                (Pb * ((2 * (2 : ℝ) ^ q + 2) ^ p * Ψ)))
              = (Pm * Real.sqrt CJ) * (Pb * Ψ) * ((2 : ℝ) ^ q * ((2 : ℝ) ^ q) ^ (-J) *
                  (2 * (2 : ℝ) ^ q + 2) ^ p) := by ring
            _ ≤ (Pm * Real.sqrt CJ) * (Pb * Ψ) * ((2 : ℝ) ^ q * (((2 : ℝ) ^ q) ^ (p + 2))⁻¹ *
                  (4 ^ p * ((2 : ℝ) ^ q) ^ p)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                rw [← hJ'']
                exact mul_le_mul (mul_le_mul_of_nonneg_left hJ' hpos.le) hb2 (by positivity)
                  (mul_nonneg hpos.le (Real.rpow_nonneg hpos.le _))
            _ = (Pm * Real.sqrt CJ) * (Pb * Ψ) * (4 ^ p * ((1 : ℝ) / 2) ^ q) := by
                rw [hhalf, pow_add]; field_simp
        calc ∑ q ∈ S, (2 : ℝ) ^ q * (Mq q * Bq q)
            ≤ ∑ q ∈ S, (Pm * Real.sqrt CJ) * (Pb * Ψ) * (4 ^ p * ((1 : ℝ) / 2) ^ q) :=
              sum_le_sum hterm
          _ = (Pm * Real.sqrt CJ) * (Pb * Ψ) * (4 ^ p * ∑ q ∈ S, ((1 : ℝ) / 2) ^ q) := by
              rw [mul_sum, mul_sum]
          _ ≤ (Pm * Real.sqrt CJ) * (Pb * Ψ) * (4 ^ p * 2) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
                (by positivity)
              refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
                (fun q _ _ => by positivity)).trans (badll_geom_full _)

end r1

end SM
end SCClkSib
end CritFPTAS
