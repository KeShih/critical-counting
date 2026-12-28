import CritFPTAS.SCStopsN_u7_dom
import Mathlib.Algebra.Order.Chebyshev

/-!
# scstops node `m3_sum` (proved)

Frozen statement: `SCStopsNodes.lean`, `CritFPTAS.SCStops.Sys.m3_sum`; proved here as
`CritFPTAS.SCStops.N.m3_sum` with the verbatim type. Source `stops.md:91`, A5-VERDICT §2
("`W² ≤ C(B² + J² + Σ_r e^{κ″r}(|A|² + |E|)) + C(b*)²`, using `|E| ≤ 1` and `2δ_W + ε ≤ κ″`"),
`ties.md:52`. Proof: Cauchy–Schwarz over a key (multiplicity `K_mult`), `wcs_exp` in `r`,
`|E| ≤ 1`, `e^{-ε′h} ≤ e^{ε′C_pad}e^{-ε′m}` (`m ≤ h + C_pad`) and `e^{-ε′h} ≤ e^{-δ′h}` (`δ′ ≤ ε′`).
`CM3 = 1 + K_mult(9K_W²(1 + 2cKap²)e^{ε′C_pad} + 3(C_b² + 1))`.

Repair 2026-12-25 (P7): `SpanLe` carries the window padding `Cpad`; the statement gains `Cpad` and
the constant the factor `e^{ε′C_pad}` (re-proved here; verbatim type of the repaired frozen node).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCStops.N

open Finset Real
open CritFPTAS.Probe3LEVELS (ind ind_nonneg ind_le_one)

theorem sum_keys {ι P K : Type} [Fintype ι] [Fintype P] [Fintype K] [DecidableEq P]
    [DecidableEq K] (piv : ι → P) (win : ι → K) (f : ι → ℝ) :
    ∑ p, ∑ k, ∑ i ∈ univ.filter (fun i => piv i = p ∧ win i = k), f i = ∑ i, f i := by
  simp only [sum_filter]
  rw [sum_comm]
  calc ∑ k, ∑ p, ∑ i, (if piv i = p ∧ win i = k then f i else 0)
      = ∑ k, ∑ i, ∑ p, (if piv i = p ∧ win i = k then f i else 0) :=
        sum_congr rfl fun k _ => sum_comm
    _ = ∑ i, ∑ k, ∑ p, (if piv i = p ∧ win i = k then f i else 0) := sum_comm
    _ = ∑ i, f i := by
        refine sum_congr rfl fun i _ => ?_
        simp [ite_and]

theorem sq3 (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

/-- The price inequality `W² ≤ 9K_W²(1+2c)(B² + J² + A) + 3(C_b² + 1)(b*² + x²)` given
`S² ≤ c·2A` (A5-VERDICT §2). -/
theorem price_sq_le (Kw Cb a b s bs x cq A : ℝ) (hs : 0 ≤ s) (hcq : 0 ≤ cq) (hA : 0 ≤ A)
    (hs2 : s ^ 2 ≤ cq * (2 * A)) :
    (Kw * (|a| + |b| + s) + Cb * |bs| + |x|) ^ 2 ≤
      9 * Kw ^ 2 * (1 + 2 * cq) * (a ^ 2 + b ^ 2 + A) + 3 * (Cb ^ 2 + 1) * (bs ^ 2 + x ^ 2) := by
  have h1 := sq3 (Kw * (|a| + |b| + s)) (Cb * |bs|) |x|
  have h2 : (|a| + |b| + s) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + s ^ 2) := by
    have := sq3 |a| |b| s; rwa [sq_abs, sq_abs] at this
  have hca := mul_nonneg hcq (sq_nonneg a)
  have hcb := mul_nonneg hcq (sq_nonneg b)
  have h3 : a ^ 2 + b ^ 2 + s ^ 2 ≤ (1 + 2 * cq) * (a ^ 2 + b ^ 2 + A) := by
    have e : (1 + 2 * cq) * (a ^ 2 + b ^ 2 + A) =
        a ^ 2 + b ^ 2 + A + 2 * (cq * a ^ 2) + 2 * (cq * b ^ 2) + cq * (2 * A) := by ring
    rw [e]; linarith
  have h4 : (Kw * (|a| + |b| + s)) ^ 2 ≤ Kw ^ 2 * (3 * ((1 + 2 * cq) * (a ^ 2 + b ^ 2 + A))) := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left (h2.trans (by linarith)) (sq_nonneg _)
  have h5 : (Cb * |bs|) ^ 2 = Cb ^ 2 * bs ^ 2 := by rw [mul_pow, sq_abs]
  have h6 : |x| ^ 2 = x ^ 2 := sq_abs x
  rw [h5, h6] at h1
  have e2 : 9 * Kw ^ 2 * (1 + 2 * cq) * (a ^ 2 + b ^ 2 + A) + 3 * (Cb ^ 2 + 1) * (bs ^ 2 + x ^ 2)
      = 3 * (Kw ^ 2 * (3 * ((1 + 2 * cq) * (a ^ 2 + b ^ 2 + A)))) + 3 * (Cb ^ 2 * bs ^ 2) +
        3 * x ^ 2 + (3 * (Cb ^ 2 * x ^ 2) + 3 * bs ^ 2) := by ring
  rw [e2]
  have h7 : 0 ≤ 3 * (Cb ^ 2 * x ^ 2) + 3 * bs ^ 2 := by positivity
  linarith

variable {Ω ι Λ Y Ex P K : Type} [Fintype Ω]

theorem En_abs_le_one (X : Sys Ω ι Λ Y Ex P K) (hT : X.TrUnit) (i : ι) (r : ℕ) (σ : Ω) :
    |X.En i r σ| ≤ 1 := by
  unfold Sys.En Sys.dtr
  split_ifs
  · simp
  · have h1 := hT i r σ
    have h2 := hT i (r + 1) σ
    rw [abs_neg, abs_mul, abs_of_nonneg (ind_nonneg _)]
    have hd : |X.tr i r σ - X.tr i (r + 1) σ| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    calc ind _ * |X.tr i r σ - X.tr i (r + 1) σ| ≤ 1 * 1 :=
          mul_le_mul (ind_le_one _) hd (abs_nonneg _) (by norm_num)
      _ = 1 := by norm_num

theorem m3_sum (Kw Cb δW δ' ε' κ'' : ℝ) (Kmult Cpad : ℕ) (hKw : 0 ≤ Kw) (hδW : 0 ≤ δW)
    (hδκ : 2 * δW < κ'') (hδ' : δ' ≤ ε') (hε' : 0 ≤ ε') :
    ∃ CM3 : ℝ, 0 ≤ CM3 ∧
      ∀ {Ω ι Λ Y Ex P K : Type} [Fintype Ω] [Fintype ι] [Fintype Λ] [Fintype Ex] [Fintype P]
        [Fintype K] [DecidableEq P] [DecidableEq K] (X : Sys Ω ι Λ Y Ex P K) (d CB M Nst : ℕ)
        (β κ κ₁ κU Z Yb : ℝ),
        0 ≤ Z → 0 ≤ Yb → X.TrUnit → X.SpanLe Cpad → X.MultBd Kmult →
        ∀ σ, Z + ∑ p, ∑ k, Real.exp (-(ε' * X.spanK k)) * X.Wfam d Kw Cb δW p k σ ^ 2 ≤
          CM3 * X.EU d CB M Nst β κ κ₁ κU δ' ε' κ'' Z Yb σ := by
  set cq := cKap δW κ'' ^ 2 with hcq
  have hcq0 : 0 ≤ cq := sq_nonneg _
  set C1 := 9 * Kw ^ 2 * (1 + 2 * cq) with hC1
  set C2 := 3 * (Cb ^ 2 + 1) with hC2
  have hC10 : 0 ≤ C1 := by positivity
  have hC20 : 0 ≤ C2 := by positivity
  set C1E := C1 * Real.exp (ε' * (Cpad : ℝ)) with hC1E
  have hC1E0 : 0 ≤ C1E := by positivity
  refine ⟨1 + Kmult * (C1E + C2), by positivity, ?_⟩
  intro Ω ι Λ Y Ex P K _ _ _ _ _ _ _ _ X d CB M Nst β κ κ₁ κU Z Yb hZ hY hT hS hmult σ
  -- abbreviations
  set w : ι → ℝ := fun i => Real.exp (-(ε' * X.spanK (X.win i))) with hw
  set v : ι → ℝ := fun i => Real.exp (-(δ' * X.spanK (X.win i))) with hv
  set u : ι → ℝ := fun i => Real.exp (-(ε' * X.mW i)) with hu
  set Rw : ι → ℝ := fun i => X.Bn d i σ ^ 2 + X.Jn d i σ ^ 2 +
    ∑ r ∈ range (X.R i), Real.exp (κ'' * r) * (X.An i r σ ^ 2 + |X.En i r σ|) with hRw
  set Dt : ι → ℝ := fun i => X.dsc CB M Nst β κ κ₁ i σ ^ 2 + ∑ g ∈ X.gaps i, X.Tsq κU i g σ +
    X.bstar i ^ 2 + X.extra i ^ 2 with hDt
  have hRw0 : ∀ i, 0 ≤ Rw i := fun i => add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (sum_nonneg fun r _ => mul_nonneg (Real.exp_pos _).le (add_nonneg (sq_nonneg _) (abs_nonneg _)))
  have hDt0 : ∀ i, 0 ≤ Dt i := fun i => add_nonneg (add_nonneg (add_nonneg (sq_nonneg _)
    (sum_nonneg fun g _ => Tsq_nonneg X κU i g σ)) (sq_nonneg _)) (sq_nonneg _)
  -- Step 2: the price squared
  have hW2 : ∀ i, X.Wpr d Kw Cb δW i σ ^ 2 ≤ C1 * Rw i + C2 * (X.bstar i ^ 2 + X.extra i ^ 2) := by
    intro i
    set S := ∑ r ∈ range (X.R i), Real.exp (δW * r) * (|X.An i r σ| + |X.En i r σ|) with hSdef
    have hS0 : 0 ≤ S := sum_nonneg fun r _ => mul_nonneg (Real.exp_pos _).le
      (add_nonneg (abs_nonneg _) (abs_nonneg _))
    have hw := wcs_exp (range (X.R i)) (fun r => |X.An i r σ| + |X.En i r σ|)
      (fun r => add_nonneg (abs_nonneg _) (abs_nonneg _)) hδκ
    set T := ∑ r ∈ range (X.R i), Real.exp (κ'' * r) * (|X.An i r σ| + |X.En i r σ|) ^ 2
    have hT0 : 0 ≤ T := sum_nonneg fun r _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    have hS2 : S ^ 2 ≤ cq * T := by
      have h1 : S ≤ cKap δW κ'' * Real.sqrt T := hw
      have h2 : S ^ 2 ≤ (cKap δW κ'' * Real.sqrt T) ^ 2 := pow_le_pow_left₀ hS0 h1 2
      rw [mul_pow, Real.sq_sqrt hT0] at h2; exact h2
    set A := ∑ r ∈ range (X.R i), Real.exp (κ'' * r) * (X.An i r σ ^ 2 + |X.En i r σ|) with hAdef
    have hA0 : 0 ≤ A := sum_nonneg fun r _ => mul_nonneg (Real.exp_pos _).le
      (add_nonneg (sq_nonneg _) (abs_nonneg _))
    have hTle : T ≤ 2 * A := by
      rw [hAdef, mul_sum]
      refine sum_le_sum fun r _ => ?_
      have hE1 := En_abs_le_one X hT i r σ
      have hE0 := abs_nonneg (X.En i r σ)
      have hsq : (|X.An i r σ| + |X.En i r σ|) ^ 2 ≤ 2 * (X.An i r σ ^ 2 + |X.En i r σ|) := by
        have h1 : |X.En i r σ| ^ 2 ≤ |X.En i r σ| := by nlinarith
        have h2 := sq3 |X.An i r σ| |X.En i r σ| 0
        have hA : |X.An i r σ| ^ 2 = X.An i r σ ^ 2 := sq_abs _
        nlinarith [sq_nonneg (|X.An i r σ| - |X.En i r σ|)]
      have := mul_le_mul_of_nonneg_left hsq (Real.exp_pos (κ'' * r)).le
      linarith
    have hs2 : S ^ 2 ≤ cq * (2 * A) := hS2.trans (mul_le_mul_of_nonneg_left hTle hcq0)
    have key := price_sq_le Kw Cb (X.Bn d i σ) (X.Jn d i σ) S (X.bstar i) (X.extra i) cq A hS0
      hcq0 hA0 hs2
    have hWdef : X.Wpr d Kw Cb δW i σ =
        Kw * (|X.Bn d i σ| + |X.Jn d i σ| + S) + Cb * |X.bstar i| + |X.extra i| := rfl
    have hRwdef : Rw i = X.Bn d i σ ^ 2 + X.Jn d i σ ^ 2 + A := rfl
    rw [hWdef, hRwdef, hC1, hC2]
    linarith
  -- Step 1: a key
  have hkey : ∀ p k, Real.exp (-(ε' * X.spanK k)) * X.Wfam d Kw Cb δW p k σ ^ 2 ≤
      Kmult * ∑ i ∈ univ.filter (fun i => X.piv i = p ∧ X.win i = k),
        w i * X.Wpr d Kw Cb δW i σ ^ 2 := by
    intro p k
    set F := univ.filter (fun i => X.piv i = p ∧ X.win i = k) with hF
    have hcs : X.Wfam d Kw Cb δW p k σ ^ 2 ≤ (F.card : ℝ) * ∑ i ∈ F, X.Wpr d Kw Cb δW i σ ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have hcard : (F.card : ℝ) ≤ Kmult := by exact_mod_cast hmult p k
    have hs0 : 0 ≤ ∑ i ∈ F, X.Wpr d Kw Cb δW i σ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have e : ∑ i ∈ F, w i * X.Wpr d Kw Cb δW i σ ^ 2 =
        Real.exp (-(ε' * X.spanK k)) * ∑ i ∈ F, X.Wpr d Kw Cb δW i σ ^ 2 := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have : X.win i = k := (mem_filter.1 hi).2.2
      rw [hw]; simp only [this]
    rw [e]
    have hE := (Real.exp_pos (-(ε' * X.spanK k))).le
    calc Real.exp (-(ε' * X.spanK k)) * X.Wfam d Kw Cb δW p k σ ^ 2
        ≤ Real.exp (-(ε' * X.spanK k)) * ((F.card : ℝ) * ∑ i ∈ F, X.Wpr d Kw Cb δW i σ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs hE
      _ ≤ Real.exp (-(ε' * X.spanK k)) * ((Kmult : ℝ) * ∑ i ∈ F, X.Wpr d Kw Cb δW i σ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hs0) hE
      _ = _ := by ring
  have hstep1 : ∑ p, ∑ k, Real.exp (-(ε' * X.spanK k)) * X.Wfam d Kw Cb δW p k σ ^ 2 ≤
      Kmult * ∑ i, w i * X.Wpr d Kw Cb δW i σ ^ 2 := by
    calc ∑ p, ∑ k, Real.exp (-(ε' * X.spanK k)) * X.Wfam d Kw Cb δW p k σ ^ 2
        ≤ ∑ p, ∑ k, (Kmult : ℝ) * ∑ i ∈ univ.filter (fun i => X.piv i = p ∧ X.win i = k),
            w i * X.Wpr d Kw Cb δW i σ ^ 2 := sum_le_sum fun p _ => sum_le_sum fun k _ => hkey p k
      _ = Kmult * ∑ i, w i * X.Wpr d Kw Cb δW i σ ^ 2 := by
          simp only [← mul_sum]; rw [sum_keys X.piv X.win]
  -- Step 3: the weights
  have hwu : ∀ i, w i ≤ Real.exp (ε' * (Cpad : ℝ)) * u i := fun i => by
    show Real.exp (-(ε' * X.spanK (X.win i))) ≤
      Real.exp (ε' * (Cpad : ℝ)) * Real.exp (-(ε' * X.mW i))
    rw [← Real.exp_add, Real.exp_le_exp]
    have : (X.mW i : ℝ) ≤ X.spanK (X.win i) + Cpad := by exact_mod_cast hS i
    have h2 := mul_le_mul_of_nonneg_left this hε'
    rw [mul_add] at h2
    linarith
  have hwv : ∀ i, w i ≤ v i := fun i => by
    show Real.exp (-(ε' * X.spanK (X.win i))) ≤ Real.exp (-(δ' * X.spanK (X.win i)))
    rw [Real.exp_le_exp, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right hδ' (Nat.cast_nonneg _)
  have hstep3 : ∑ i, w i * X.Wpr d Kw Cb δW i σ ^ 2 ≤
      C1E * X.n17score d ε' κ'' σ + C2 * ∑ i, v i * Dt i := by
    have hn : X.n17score d ε' κ'' σ = ∑ i, u i * Rw i := rfl
    rw [hn, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have hw0 : 0 ≤ w i := (Real.exp_pos _).le
    have hv0 : 0 ≤ v i := (Real.exp_pos _).le
    have h1 := mul_le_mul_of_nonneg_left (hW2 i) hw0
    have h2 : w i * (C1 * Rw i) ≤ C1E * (u i * Rw i) := by
      calc w i * (C1 * Rw i) = C1 * (w i * Rw i) := by ring
        _ ≤ C1 * ((Real.exp (ε' * (Cpad : ℝ)) * u i) * Rw i) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hwu i) (hRw0 i)) hC10
        _ = C1E * (u i * Rw i) := by rw [hC1E]; ring
    have hT0 : 0 ≤ ∑ g ∈ X.gaps i, X.Tsq κU i g σ := sum_nonneg fun g _ => Tsq_nonneg X κU i g σ
    have hbx : X.bstar i ^ 2 + X.extra i ^ 2 ≤ Dt i := by
      have hDtdef : Dt i = X.dsc CB M Nst β κ κ₁ i σ ^ 2 + ∑ g ∈ X.gaps i, X.Tsq κU i g σ +
          X.bstar i ^ 2 + X.extra i ^ 2 := rfl
      rw [hDtdef]; nlinarith [sq_nonneg (X.dsc CB M Nst β κ κ₁ i σ)]
    have h3 : w i * (C2 * (X.bstar i ^ 2 + X.extra i ^ 2)) ≤ C2 * (v i * Dt i) := by
      calc w i * (C2 * (X.bstar i ^ 2 + X.extra i ^ 2))
          = C2 * (w i * (X.bstar i ^ 2 + X.extra i ^ 2)) := by ring
        _ ≤ C2 * (v i * Dt i) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (hwv i) hbx
              (add_nonneg (sq_nonneg _) (sq_nonneg _)) hv0) hC20
    have e : w i * (C1 * Rw i + C2 * (X.bstar i ^ 2 + X.extra i ^ 2)) =
        w i * (C1 * Rw i) + w i * (C2 * (X.bstar i ^ 2 + X.extra i ^ 2)) := by ring
    rw [e] at h1
    linarith
  -- Step 5
  have hn0 := n17score_nonneg X d ε' κ'' σ
  have hv0 : 0 ≤ ∑ i, v i * Dt i := sum_nonneg fun i _ => mul_nonneg (Real.exp_pos _).le (hDt0 i)
  have hEU : X.EU d CB M Nst β κ κ₁ κU δ' ε' κ'' Z Yb σ =
      Z + Yb + ∑ i, v i * Dt i + X.n17score d ε' κ'' σ := rfl
  rw [hEU]
  have hK0 : (0 : ℝ) ≤ Kmult := Nat.cast_nonneg _
  set N := X.n17score d ε' κ'' σ
  set V := ∑ i, v i * Dt i
  set KC := (Kmult : ℝ) * (C1E + C2) with hKC
  have hKC0 : 0 ≤ KC := by positivity
  have h6 := mul_le_mul_of_nonneg_left hstep3 hK0
  have h5 : (Kmult : ℝ) * (C1E * N + C2 * V) ≤ KC * (V + N) := by
    have e : KC * (V + N) =
        (Kmult : ℝ) * (C1E * N + C2 * V) + (Kmult : ℝ) * (C1E * V + C2 * N) := by
      rw [hKC]; ring
    rw [e]
    have : 0 ≤ (Kmult : ℝ) * (C1E * V + C2 * N) := by positivity
    linarith
  have e : (1 + KC) * (Z + Yb + V + N) = Z + KC * (V + N) + (Yb + V + N + KC * (Z + Yb)) := by
    ring
  rw [e]
  have : 0 ≤ Yb + V + N + KC * (Z + Yb) := by positivity
  linarith

end CritFPTAS.SCStops.N
