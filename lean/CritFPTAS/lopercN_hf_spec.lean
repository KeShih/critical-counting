import CritFPTAS.LOPercLemmas

/-!
# loperc node A13 `hf_spec` (the value search)

Frozen statement: `LOPercNodes.lean:196` (`CritFPTAS.LOPerc.hf_spec`, v1, sha256 `d8536ef4…`);
design report `formalization/reports/LOPERC-design.md` §3–§4, review P6.  `may_assume`: A4
`reg_trace_bound`, A4′ `reg_frob_bound`, A5 `valR_le_B`, A6 `reg_inner_ball`, A8 `sepQ_none_feas`,
A11 `relaxQ_isSome`, A13a `valR_nonneg` — each taken as an explicit hypothesis whose type is the
frozen statement verbatim (universally quantified over its explicit arguments, same `V`, `d`).

Source: learner.md §5.3 step 1, "*Correctness.* By Lemma 6, `Ω_{θ'} ⊇ B(H^λ, ρ)` whenever
`θ' ≤ (1−λ)OPT_ε − θ²c²ρ`. Hence the found value satisfies `Val_f ≥ (1−λ)OPT_ε − θ²c²ρ − η₀²/64`";
bisection "which needs no monotonicity" (old `bisect_spec`).

## Proof

`P := prmOf o t η₀`, `H^λ := (1−λ)H* + λ H^s`, `θ₀ := (1−λ)Val(H*) − θ²c²ρ`.

* **Ball** (`hfS_relax_some`): for every rational `θ'` with `θ' ≤ θ₀` or `θ' ≤ 0`, the relaxation
  from `H^s` certifies (`relaxQ … isSome`): A11 with `c₀ = H^λ`; the ball `B(H^λ, ρ) ⊆ Ω_{θ'}` is A6
  (applied to `Δ = Y − H^λ`, `frobSq Δ = ‖toE Y − toE H^λ‖²`) followed by `regFeas_mono` (if
  `θ' ≤ θ₀`) or A13a (if `θ' ≤ 0`, review P6); the start distance `‖H^s − H^λ‖ = (1−λ)‖H^s − H*‖ ≤
  ‖H^s‖ + ‖H*‖ ≤ (t+1)N + 9(t+1)mc² ≤ R` from A4′ and A4 at `ε = 0` (`hfS_dist_le`); the grid and
  the budget from the definitions of `Ng`, `K` (`Nat.le_ceil`).
* **Bisection**: `bisect_spec` with `lo = 0`, `hi = Hb`, `n = nb` (`Hb ≤ 2^(clog₂ Hb)`); `bisTest 0`
  holds by the ball at `θ' = 0`.  At the found index `k`, `relaxQ_sep_none` and A8 give
  `RegFeas ε (kδb) H_f`.  If `k + 1 = Hb` then `kδb = ⌈B/δb⌉δb ≥ B ≥ Val(H*)` (A5); otherwise
  `bisTest (k+1) = false` forces `(k+1)δb > θ₀` (ball), so `Val(H_f) ≥ θ₀ − δb ≥ Val(H*) − λB −
  θ²c²ρ − δb ≥ Val(H*) − 3η²/64` (`λB = η²/64` by `prm_lam`, `θ²c²ρ ≤ c²λε/2 ≤ λB`, `δb = η²/64`).

Helpers carry the prefix `hfS_` (no clash with other node files in `CritFPTAS.LOPerc.N`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.LOPerc.N

open Matrix
open CritFPTAS.KLA
open CritFPTAS.LOPerc
open scoped RealInnerProductSpace
open CriticalCounting.Walks.HardCore.Arith (bisect bisect_spec)

variable {V : Type} [DecidableEq V] {d : ℕ}

/-! ## 1. Parameter identities (definitional) and signs -/

section Prm

theorem hfS_c (o : ObjRepT V d) (t : ℕ) (η₀ : ℚ) : (prmOf o t η₀).c = ((cO o : ℕ) : ℚ) := rfl

theorem hfS_θ (o : ObjRepT V d) (t : ℕ) (η₀ : ℚ) :
    (prmOf o t η₀).θ = 1 + 1 / ((t : ℚ) + 1) := rfl

theorem hfS_σ (o : ObjRepT V d) (t : ℕ) (η₀ : ℚ) :
    (prmOf o t η₀).σ =
      (prmOf o t η₀).η / (24 * (prmOf o t η₀).c * ((t : ℚ) + 1) * ((o.r : ℚ) + 1)) := rfl

theorem hfS_ε (o : ObjRepT V d) (t : ℕ) (η₀ : ℚ) :
    (prmOf o t η₀).ε = (prmOf o t η₀).σ * (prmOf o t η₀).σ := rfl

theorem hfS_B (o : ObjRepT V d) (t : ℕ) (η₀ : ℚ) :
    (prmOf o t η₀).B =
      18 * ((prmOf o t η₀).c * (prmOf o t η₀).c * ((prmOf o t η₀).c * (prmOf o t η₀).c)) := rfl

theorem hfS_lam (o : ObjRepT V d) (t : ℕ) (η₀ : ℚ) :
    (prmOf o t η₀).lam = (prmOf o t η₀).η * (prmOf o t η₀).η / (64 * (prmOf o t η₀).B) := rfl

theorem hfS_ρ (o : ObjRepT V d) (t : ℕ) (η₀ : ℚ) :
    (prmOf o t η₀).ρ = (prmOf o t η₀).lam * (prmOf o t η₀).ε /
      (2 * (1 + (prmOf o t η₀).θ * (prmOf o t η₀).θ)) := rfl

theorem hfS_R (o : ObjRepT V d) (t : ℕ) (η₀ : ℚ) :
    (prmOf o t η₀).R = 20 * ((t : ℚ) + 1) * ((o.ent.length : ℚ) + 1) * ((o.r : ℚ) + 1) *
      ((prmOf o t η₀).c * (prmOf o t η₀).c) := rfl

theorem hfS_ζ (o : ObjRepT V d) (t : ℕ) (η₀ : ℚ) :
    (prmOf o t η₀).ζ = (prmOf o t η₀).ρ * (prmOf o t η₀).ρ / (16 * (prmOf o t η₀).R) := rfl

theorem hfS_Ng (o : ObjRepT V d) (t : ℕ) (η₀ : ℚ) :
    (prmOf o t η₀).Ng =
      ⌈((t : ℚ) * ((nH o : ℕ) : ℚ) * ((nH o : ℕ) : ℚ) + 1) / (prmOf o t η₀).ζ⌉₊ := rfl

theorem hfS_K (o : ObjRepT V d) (t : ℕ) (η₀ : ℚ) :
    (prmOf o t η₀).K = ⌈4 * ((prmOf o t η₀).R * (prmOf o t η₀).R) /
      ((prmOf o t η₀).ρ * (prmOf o t η₀).ρ)⌉₊ := rfl

theorem hfS_δb (o : ObjRepT V d) (t : ℕ) (η₀ : ℚ) :
    (prmOf o t η₀).δb = (prmOf o t η₀).η * (prmOf o t η₀).η / 64 := rfl

theorem hfS_Hb (o : ObjRepT V d) (t : ℕ) (η₀ : ℚ) :
    (prmOf o t η₀).Hb = ⌈(prmOf o t η₀).B / (prmOf o t η₀).δb⌉₊ + 1 := rfl

theorem hfS_nb (o : ObjRepT V d) (t : ℕ) (η₀ : ℚ) :
    (prmOf o t η₀).nb = Nat.clog 2 (prmOf o t η₀).Hb := rfl

theorem hfS_one_le_c (o : ObjRepT V d) (t : ℕ) (η₀ : ℚ) : (1 : ℚ) ≤ (prmOf o t η₀).c := by
  rw [hfS_c]; exact_mod_cast one_le_cO o

/-- The sign facts of the parameters used by the value search. -/
theorem hfS_prm_signs (o : ObjRepT V d) (t : ℕ) {η₀ : ℚ} (hη : 0 < η₀) :
    0 < (prmOf o t η₀).ε ∧ (prmOf o t η₀).ε ≤ 1 ∧ 0 < (prmOf o t η₀).B ∧
      0 < (prmOf o t η₀).lam ∧ 0 < (prmOf o t η₀).ρ ∧ (prmOf o t η₀).ρ ≤ (prmOf o t η₀).R ∧
      0 < (prmOf o t η₀).ζ ∧ 0 < (prmOf o t η₀).δb := by
  obtain ⟨hη0, -, hη1⟩ := prm_eta o t hη
  obtain ⟨-, hlam1, -, -⟩ := prm_lam o t hη
  have hc1 := hfS_one_le_c o t η₀
  set c := (prmOf o t η₀).c
  set η := (prmOf o t η₀).η
  have ht : (0 : ℚ) ≤ (t : ℚ) := Nat.cast_nonneg _
  have hr : (0 : ℚ) ≤ (o.r : ℚ) := Nat.cast_nonneg _
  have hm : (0 : ℚ) ≤ (o.ent.length : ℚ) := Nat.cast_nonneg _
  have hD : (1 : ℚ) ≤ 24 * c * ((t : ℚ) + 1) * ((o.r : ℚ) + 1) := by
    have h1 : (1 : ℚ) ≤ c * ((t : ℚ) + 1) := by nlinarith
    have h2 : (1 : ℚ) ≤ c * ((t : ℚ) + 1) * ((o.r : ℚ) + 1) := by nlinarith
    nlinarith
  have hσpos : 0 < (prmOf o t η₀).σ := by
    rw [hfS_σ]; exact div_pos hη0 (by linarith)
  have hσ1 : (prmOf o t η₀).σ ≤ 1 := by
    rw [hfS_σ, div_le_one (by linarith)]; linarith
  have hεpos : 0 < (prmOf o t η₀).ε := by rw [hfS_ε]; positivity
  have hε1 : (prmOf o t η₀).ε ≤ 1 := by
    rw [hfS_ε]; nlinarith
  have hBpos : 0 < (prmOf o t η₀).B := by rw [hfS_B]; positivity
  have hlampos : 0 < (prmOf o t η₀).lam := by rw [hfS_lam]; positivity
  have hθpos : 0 < (prmOf o t η₀).θ := by rw [hfS_θ]; positivity
  have hρpos : 0 < (prmOf o t η₀).ρ := by rw [hfS_ρ]; positivity
  have hR20 : (20 : ℚ) ≤ (prmOf o t η₀).R := by
    rw [hfS_R]
    have h1 : (1 : ℚ) ≤ ((t : ℚ) + 1) * ((o.ent.length : ℚ) + 1) := by nlinarith
    have h2 : (1 : ℚ) ≤ ((t : ℚ) + 1) * ((o.ent.length : ℚ) + 1) * ((o.r : ℚ) + 1) := by nlinarith
    have h3 : (1 : ℚ) ≤ c * c := by nlinarith
    have h4 : (1 : ℚ) ≤ ((t : ℚ) + 1) * ((o.ent.length : ℚ) + 1) * ((o.r : ℚ) + 1) * (c * c) := by
      nlinarith
    nlinarith
  have hρ1 : (prmOf o t η₀).ρ ≤ 1 := by
    rw [hfS_ρ, div_le_one (by positivity)]
    have : (prmOf o t η₀).lam * (prmOf o t η₀).ε ≤ 1 := by nlinarith
    nlinarith [mul_self_nonneg (prmOf o t η₀).θ]
  refine ⟨hεpos, hε1, hBpos, hlampos, hρpos, by linarith, ?_, ?_⟩
  · rw [hfS_ζ]; exact div_pos (by positivity) (by linarith)
  · rw [hfS_δb]; positivity

end Prm

/-! ## 2. The Frobenius space -/

section Frob

/-- `‖toE X‖² = Σ X²`. -/
theorem hfS_normSq_toE {o : ObjRepT V d} {t : ℕ} (X : PtR o t) :
    ‖toE X‖ ^ 2 = ∑ j, ∑ a, ∑ b, X j a b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [toE, PiLp.inner_apply, Fintype.sum_prod_type, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => (sq _).symm

/-- `frobSq X = Σ X²`. -/
theorem hfS_frobSq_eq {o : ObjRepT V d} {t : ℕ} (X : PtR o t) :
    frobSq X = ∑ j, ∑ a, ∑ b, X j a b ^ 2 := by
  simp only [frobSq, frob, sq]

/-- `toE` is additive. -/
theorem hfS_toE_sub {o : ObjRepT V d} {t : ℕ} (X Y : PtR o t) :
    toE X - toE Y = toE (fun j a b => X j a b - Y j a b) := by
  ext x
  simp [toE]

/-- `toE` is homogeneous. -/
theorem hfS_toE_smul {o : ObjRepT V d} {t : ℕ} (r : ℝ) (X : PtR o t) :
    r • toE X = toE (fun j a b => r * X j a b) := by
  ext x
  simp [toE]

/-- A norm bound from a bound on the squared norm. -/
theorem hfS_norm_le_of_sq {o : ObjRepT V d} {t : ℕ} (X : PtR o t) {B : ℝ} (hB : 0 ≤ B)
    (h : ∑ j, ∑ a, ∑ b, X j a b ^ 2 ≤ B ^ 2) : ‖toE X‖ ≤ B := by
  rw [← hfS_normSq_toE] at h
  exact (sq_le_sq₀ (norm_nonneg _) hB).1 h

end Frob

/-! ## 3. Bounds on the two endpoints of the start distance -/

section Bounds

/-- **The trace of `G_j` of a point with QPSD layers is nonnegative.** -/
theorem hfS_gR_trace_nonneg (o : ObjRepT V d) (t : ℕ) (H : PtR o t) (hH : ∀ j, QPSD (H j))
    (k : ℕ) : 0 ≤ (gR o t H k).trace := by
  cases k with
  | zero =>
    show 0 ≤ ∑ p, ((o.f p : ℚ) : ℝ) * ((o.f p : ℚ) : ℝ)
    exact Finset.sum_nonneg fun p _ => mul_self_nonneg _
  | succ j =>
    by_cases h : j < t
    · have hG : gR o t H (j + 1) =
          fun p p' => ∑ a, vmatR o j p a * ∑ b, H ⟨j, h⟩ a b * vmatR o j p' b := by
        show (if h : j < t then _ else 0) = _
        exact dif_pos h
      rw [hG]
      refine Finset.sum_nonneg fun p _ => ?_
      exact hH ⟨j, h⟩ (vmatR o j p)
    · have hG : gR o t H (j + 1) = 0 := by
        show (if h : j < t then _ else 0) = _
        exact dif_neg h
      rw [hG]
      simp

/-- The endpoint scale bounds the upper square-root bracket of `‖f‖²` (copied from the A5 node
file, helper `valB_sqrtHi_f_le`). -/
theorem hfS_sqrtHi_f_le (o : ObjRepT V d) :
    sqrtHi (∑ p, o.f p * o.f p) 1 ≤ ((cO o : ℕ) : ℚ) := by
  unfold cO
  refine le_trans ?_ (Nat.le_ceil _)
  unfold maxQ
  split_ifs with h1 h2 <;> linarith

/-- The endpoint scale bounds the upper square-root bracket of `‖e‖²` (copied from the A5 node
file, helper `valB_sqrtHi_e_le`). -/
theorem hfS_sqrtHi_e_le (o : ObjRepT V d) :
    sqrtHi (∑ p, o.e p * o.e p) 1 ≤ ((cO o : ℕ) : ℚ) := by
  unfold cO
  refine le_trans ?_ (Nat.le_ceil _)
  unfold maxQ
  split_ifs with h1 h2 <;> linarith

/-- `‖g‖² ≤ n²` from `sqrtHi(‖g‖², 1) ≤ n` (`sqrt_bracket`; copied from the A5 node file, helper
`valB_sum_sq_le`). -/
theorem hfS_sum_sq_le {r : ℕ} (g : Fin r → ℚ) (n : ℕ)
    (h : sqrtHi (∑ p, g p * g p) 1 ≤ (n : ℚ)) : ∑ p, ((g p : ℚ) : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
  have hx : 0 ≤ ∑ p, g p * g p := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  obtain ⟨h0, -, -, hd⟩ := sqrt_bracket hx one_pos
  have hpos : 0 ≤ sqrtHi (∑ p, g p * g p) 1 := by linarith
  have hsq := (sqrt_bracket_sq hx one_pos).2
  have hq : ∑ p, g p * g p ≤ (n : ℚ) ^ 2 := hsq.trans (pow_le_pow_left₀ hpos h 2)
  have hR : ((∑ p, g p * g p : ℚ) : ℝ) ≤ (((n : ℚ) ^ 2 : ℚ) : ℝ) := by exact_mod_cast hq
  push_cast at hR
  simpa [sq] using hR

/-- **`‖H^s‖ ≤ (t+1)N`** for `0 ≤ ε ≤ 2`. -/
theorem hfS_norm_hs_le (o : ObjRepT V d) (t : ℕ) {ε : ℚ} (h0 : 0 ≤ ε) (h1 : ε ≤ 2) :
    ‖toE (ptR (hsPt o t ε))‖ ≤ ((t : ℝ) + 1) * ((nH o : ℕ) : ℝ) := by
  apply hfS_norm_le_of_sq _ (by positivity)
  have hent : ∀ j a b, (ptR (hsPt o t ε) j a b) ^ 2 ≤ 1 := by
    intro j a b
    simp only [ptR, hsPt]
    split_ifs
    · have h0' : (0 : ℝ) ≤ ((ε / 2 : ℚ) : ℝ) := by exact_mod_cast (by linarith : (0 : ℚ) ≤ ε / 2)
      have h1' : ((ε / 2 : ℚ) : ℝ) ≤ 1 := by exact_mod_cast (by linarith : ε / 2 ≤ (1 : ℚ))
      nlinarith
    · simp
  calc ∑ j, ∑ a, ∑ b, (ptR (hsPt o t ε) j a b) ^ 2
      ≤ ∑ _j : Fin t, ∑ _a : Fin (nH o), ∑ _b : Fin (nH o), (1 : ℝ) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun a _ =>
          Finset.sum_le_sum fun b _ => hent j a b
    _ = (t : ℝ) * ((nH o : ℕ) : ℝ) * ((nH o : ℕ) : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        ring
    _ ≤ (((t : ℝ) + 1) * ((nH o : ℕ) : ℝ)) ^ 2 := by
        have hN : (0 : ℝ) ≤ ((nH o : ℕ) : ℝ) := Nat.cast_nonneg _
        have ht : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg _
        nlinarith [mul_nonneg ht (mul_nonneg hN hN)]

/-- **`‖H*‖ ≤ 9(t+1)mc²`** from the Frobenius bound A4′ and the trace bound A4 at `ε = 0`
(both as hypotheses on the given point), `c² ≥ ‖f‖²`. -/
theorem hfS_norm_Hst_le (o : ObjRepT V d) (t : ℕ) (Hst : PtR o t) (hH : ∀ j, QPSD (Hst j))
    {c : ℝ} (htr : ∀ j : ℕ, j ≤ t → (gR o t Hst j).trace ≤ 9 * c ^ 2)
    (hfr : ∀ j : Fin t, ∑ a, ∑ b, Hst j a b ^ 2 ≤
      ((o.ent.length : ℝ) * ((gR o t Hst j).trace + 0 * o.r)) ^ 2) :
    ‖toE Hst‖ ≤ 9 * ((t : ℝ) + 1) * (o.ent.length : ℝ) * c ^ 2 := by
  have hm : (0 : ℝ) ≤ (o.ent.length : ℝ) := Nat.cast_nonneg _
  have hc2 : (0 : ℝ) ≤ c ^ 2 := sq_nonneg _
  apply hfS_norm_le_of_sq _ (by positivity)
  have hj : ∀ j : Fin t, ∑ a, ∑ b, Hst j a b ^ 2 ≤ (9 * (o.ent.length : ℝ) * c ^ 2) ^ 2 := by
    intro j
    refine (hfr j).trans ?_
    have h0 := hfS_gR_trace_nonneg o t Hst hH j
    have h1 := htr j j.isLt.le
    rw [zero_mul, add_zero]
    apply pow_le_pow_left₀ (mul_nonneg hm h0)
    nlinarith
  calc ∑ j, ∑ a, ∑ b, Hst j a b ^ 2 ≤ ∑ _j : Fin t, (9 * (o.ent.length : ℝ) * c ^ 2) ^ 2 :=
        Finset.sum_le_sum fun j _ => hj j
    _ = (t : ℝ) * (9 * (o.ent.length : ℝ) * c ^ 2) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (9 * ((t : ℝ) + 1) * (o.ent.length : ℝ) * c ^ 2) ^ 2 := by
        have ht : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg _
        have hX : 0 ≤ (9 * (o.ent.length : ℝ) * c ^ 2) ^ 2 := sq_nonneg _
        have e : (9 * ((t : ℝ) + 1) * (o.ent.length : ℝ) * c ^ 2) ^ 2 =
            ((t : ℝ) + 1) ^ 2 * (9 * (o.ent.length : ℝ) * c ^ 2) ^ 2 := by ring
        rw [e]
        nlinarith

/-- **The start distance** `‖H^s − H^λ‖ = (1−λ)‖H^s − H*‖ ≤ ‖H^s‖ + ‖H*‖ ≤ R` (learner.md Lemma 7:
"`‖x_0 − c₀‖ ≤ R`"; `R = 20(t+1)(m+1)(r+1)c²`). -/
theorem hfS_dist_le (o : ObjRepT V d) (t : ℕ) {η₀ : ℚ} (hη : 0 < η₀) (Hst : PtR o t)
    (hHst : ‖toE Hst‖ ≤ 9 * ((t : ℝ) + 1) * (o.ent.length : ℝ) * ((cO o : ℕ) : ℝ) ^ 2) :
    ‖toE (ptR (hsPt o t (prmOf o t η₀).ε)) -
      toE (fun j a b => (1 - ((prmOf o t η₀).lam : ℝ)) * Hst j a b +
        ((prmOf o t η₀).lam : ℝ) * ptR (hsPt o t (prmOf o t η₀).ε) j a b)‖ ≤
      ((prmOf o t η₀).R : ℝ) := by
  obtain ⟨hεpos, hε1, -, hlampos, -, -, -, -⟩ := hfS_prm_signs o t hη
  have hlam1 := (prm_lam o t hη).2.1
  have hl0 : (0 : ℝ) ≤ ((prmOf o t η₀).lam : ℝ) := by exact_mod_cast hlampos.le
  have hl1 : ((prmOf o t η₀).lam : ℝ) ≤ 1 := by exact_mod_cast hlam1
  have e : toE (ptR (hsPt o t (prmOf o t η₀).ε)) -
      toE (fun j a b => (1 - ((prmOf o t η₀).lam : ℝ)) * Hst j a b +
        ((prmOf o t η₀).lam : ℝ) * ptR (hsPt o t (prmOf o t η₀).ε) j a b) =
      (1 - ((prmOf o t η₀).lam : ℝ)) • (toE (ptR (hsPt o t (prmOf o t η₀).ε)) - toE Hst) := by
    ext x
    simp only [toE, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have hn := norm_sub_le (toE (ptR (hsPt o t (prmOf o t η₀).ε))) (toE Hst)
  have hhs := hfS_norm_hs_le o t (ε := (prmOf o t η₀).ε) hεpos.le (by linarith)
  have hR : ((prmOf o t η₀).R : ℝ) = 20 * ((t : ℝ) + 1) * ((o.ent.length : ℝ) + 1) *
      ((o.r : ℝ) + 1) * (((cO o : ℕ) : ℝ) * ((cO o : ℕ) : ℝ)) := by
    rw [hfS_R, hfS_c]; push_cast; ring
  have hN : ((nH o : ℕ) : ℝ) = (o.ent.length : ℝ) * (o.r : ℝ) := by
    simp only [nH, Nat.cast_mul]
  rw [hN] at hhs
  rw [hR]
  have hc1 : (1 : ℝ) ≤ ((cO o : ℕ) : ℝ) := by exact_mod_cast one_le_cO o
  set c : ℝ := ((cO o : ℕ) : ℝ)
  set m : ℝ := (o.ent.length : ℝ)
  set r : ℝ := (o.r : ℝ)
  set T : ℝ := (t : ℝ) + 1
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hT : 1 ≤ T := by have : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg _; linarith
  have hcc : 1 ≤ c * c := by nlinarith
  have hP : 0 ≤ T * (m + 1) * (r + 1) := by positivity
  have hA : T * (m * r) ≤ T * (m + 1) * (r + 1) * (c * c) := by
    have h1 : m * r ≤ (m + 1) * (r + 1) := by nlinarith
    have h2 : (m + 1) * (r + 1) ≤ (m + 1) * (r + 1) * (c * c) :=
      le_mul_of_one_le_right (by positivity) hcc
    have h3 : T * (m * r) ≤ T * ((m + 1) * (r + 1) * (c * c)) :=
      mul_le_mul_of_nonneg_left (h1.trans h2) (by linarith)
    linarith [h3, show T * ((m + 1) * (r + 1) * (c * c)) = T * (m + 1) * (r + 1) * (c * c) by ring]
  have hB : 9 * T * m * c ^ 2 ≤ 9 * (T * (m + 1) * (r + 1) * (c * c)) := by
    have h1 : m ≤ (m + 1) * (r + 1) := by nlinarith
    have h2 : T * m * (c * c) ≤ T * ((m + 1) * (r + 1)) * (c * c) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left h1 (by linarith)
    nlinarith [h2]
  have hX : 0 ≤ T * (m + 1) * (r + 1) * (c * c) := by positivity
  have hnorm0 : 0 ≤ ‖toE (ptR (hsPt o t (prmOf o t η₀).ε)) - toE Hst‖ := norm_nonneg _
  calc (1 - ((prmOf o t η₀).lam : ℝ)) * ‖toE (ptR (hsPt o t (prmOf o t η₀).ε)) - toE Hst‖
      ≤ 1 * ‖toE (ptR (hsPt o t (prmOf o t η₀).ε)) - toE Hst‖ :=
        mul_le_mul_of_nonneg_right (by linarith) hnorm0
    _ ≤ T * (m * r) + 9 * T * m * c ^ 2 := by linarith
    _ ≤ 20 * T * (m + 1) * (r + 1) * (c * c) := by nlinarith

/-- **The loss budget of the value search** (learner.md §5.3 step 1: `Val_f ≥ (1−λ)OPT_ε − θ²c²ρ −
η₀²/64`; here `λV* ≤ λB = η²/64`, `θ²c²ρ ≤ c²λε/2 ≤ λB`, `δb = η²/64`), as pure real arithmetic:
`u = θ²`, `ρ·2(1+u) = λε`. -/
theorem hfS_budget {V Vf lam B c u ε ρ δ k η2 : ℝ} (hlam0 : 0 ≤ lam) (hVB : V ≤ B)
    (hlamB : lam * B = η2 / 64) (hB : B = 18 * (c * c * (c * c))) (hc : 1 ≤ c) (hu : 0 ≤ u)
    (hρ0 : 0 ≤ ρ) (hρ : ρ * (2 * (1 + u)) = lam * ε) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hδ : δ = η2 / 64) (hlt : (1 - lam) * V - u * c ^ 2 * ρ < (k + 1) * δ) (hval : k * δ ≤ Vf) :
    V - 3 * η2 / 64 ≤ Vf := by
  have hb1 : u * ρ ≤ lam * ε / 2 := by nlinarith
  have hb2 : c ^ 2 * (u * ρ) ≤ c ^ 2 * (lam * ε / 2) := mul_le_mul_of_nonneg_left hb1 (sq_nonneg c)
  have hb3 : c ^ 2 * (lam * ε / 2) ≤ c ^ 2 * lam := by
    have : lam * ε / 2 ≤ lam := by nlinarith
    exact mul_le_mul_of_nonneg_left this (sq_nonneg c)
  have hb4 : c ^ 2 * lam ≤ lam * B := by
    rw [hB]
    have h1 : c ^ 2 ≤ 18 * (c * c * (c * c)) := by
      have hc2 : 1 ≤ c ^ 2 := by nlinarith
      have h3 : c ^ 2 ≤ c ^ 2 * c ^ 2 := le_mul_of_one_le_right (by positivity) hc2
      have e2 : c * c * (c * c) = c ^ 2 * c ^ 2 := by ring
      rw [e2]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 hlam0]
  have hb5 : lam * V ≤ lam * B := mul_le_mul_of_nonneg_left hVB hlam0
  have e : u * c ^ 2 * ρ = c ^ 2 * (u * ρ) := by ring
  rw [e] at hlt
  nlinarith

end Bounds

/-! ## 4. The value search -/

section Main

/-- **[PROVED] A13** (the implication `A4 ∧ A4′ ∧ A5 ∧ A6 ∧ A8 ∧ A11 ∧ A13a ⇒ A13`).  After the
seven hypotheses, the statement is verbatim `LOPercNodes.lean:196`; each hypothesis is verbatim
the frozen statement of the node it names (`LOPercNodes.lean:94, 103, 110, 119, 146, 174, 261`),
universally quantified over its explicit arguments at the same `V`, `d`. -/
theorem hf_spec_proof
    (H_reg_trace_bound : ∀ (o : ObjRepT V d) (hnd : (o.ent.map Prod.fst).Nodup) (t : ℕ)
      (hccp : o.LayerCCP t) {ε θ' : ℝ} (hε : 0 ≤ ε) (H : PtR o t) (hF : RegFeas o t ε θ' H)
      (j : ℕ) (hj : j ≤ t),
      (gR o t H j).trace ≤
        (1 + 1 / ((t : ℝ) + 1)) ^ (2 * j) * (∑ p, ((o.f p : ℚ) : ℝ) ^ 2 + j * ε * o.r))
    (H_reg_frob_bound : ∀ (o : ObjRepT V d) (t : ℕ) {ε θ' : ℝ} (hε : 0 ≤ ε) (H : PtR o t)
      (hsym : SymPt H) (hF : RegFeas o t ε θ' H) (j : Fin t),
      ∑ a, ∑ b, H j a b ^ 2 ≤ ((o.ent.length : ℝ) * ((gR o t H j).trace + ε * o.r)) ^ 2)
    (H_valR_le_B : ∀ (o : ObjRepT V d) (hnd : (o.ent.map Prod.fst).Nodup) (t : ℕ)
      (hccp : o.LayerCCP t) {η₀ : ℚ} (hη : 0 < η₀) (H : PtR o t)
      (hF : RegFeas o t (prmOf o t η₀).ε 0 H), valR o t H ≤ (prmOf o t η₀).B)
    (H_reg_inner_ball : ∀ (o : ObjRepT V d) (hnd : (o.ent.map Prod.fst).Nodup) (t : ℕ)
      (hccp : o.LayerCCP t) {εq : ℚ} (hε : 0 < εq) {lam c : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1)
      (hc : ∑ p, ((o.e p : ℚ) : ℝ) ^ 2 ≤ c ^ 2) (Hst : PtR o t) (hst : RegFeas o t εq 0 Hst)
      (Δ : PtR o t)
      (hΔ : frobSq Δ ≤ (lam * εq / (2 * (1 + (1 + 1 / ((t : ℝ) + 1)) ^ 2))) ^ 2),
      RegFeas o t εq ((1 - lam) * valR o t Hst -
          (1 + 1 / ((t : ℝ) + 1)) ^ 2 * c ^ 2 * (lam * εq / (2 * (1 + (1 + 1 / ((t : ℝ) + 1)) ^ 2))))
        (fun j a b => (1 - lam) * Hst j a b + lam * ptR (hsPt o t εq) j a b + Δ j a b))
    (H_sepQ_none_feas : ∀ (o : ObjRepT V d) (t : ℕ) (ε θ' : ℚ) (H : Pt o t)
      (h : sepQ o t ε θ' H = none), RegFeas o t ε θ' (ptR H))
    (H_relaxQ_isSome : ∀ (o : ObjRepT V d) (t : ℕ) (ε θ' ρ : ℚ) (Ng K : ℕ) (H0 : Pt o t)
      (c₀ : PtR o t) {R : ℝ} (hρ : 0 < ρ) (hρR : (ρ : ℝ) ≤ R) (hNg1 : 1 ≤ Ng)
      (hNg : ((t * nH o * nH o + 1 : ℕ) : ℝ) / Ng ≤ (ρ : ℝ) ^ 2 / (16 * R))
      (hK : 4 * R ^ 2 / (ρ : ℝ) ^ 2 ≤ K)
      (hball : ∀ Y : PtR o t, ‖toE Y - toE c₀‖ ≤ ρ → RegFeas o t ε θ' Y)
      (h0 : ‖toE (ptR H0) - toE c₀‖ ≤ R),
      (relaxQ o t ε θ' ρ Ng K H0).isSome)
    (H_valR_nonneg : ∀ (o : ObjRepT V d) (t : ℕ) (H : PtR o t) (hH : ∀ j, QPSD (H j)),
      0 ≤ valR o t H)
    (o : ObjRepT V d) (hnd : (o.ent.map Prod.fst).Nodup) (t : ℕ)
    (hccp : o.LayerCCP t) {η₀ : ℚ} (hη : 0 < η₀) (Hst : PtR o t) (hsym : SymPt Hst)
    (hst : RegFeas o t 0 0 Hst) :
    RegFeas o t (prmOf o t η₀).ε 0 (ptR (hfPt o t (prmOf o t η₀))) ∧
      valR o t Hst - 3 * ((prmOf o t η₀).η : ℝ) ^ 2 / 64 ≤
        valR o t (ptR (hfPt o t (prmOf o t η₀))) := by
  obtain ⟨hεpos, hε1, hBpos, hlampos, hρpos, hρR, hζpos, hδpos⟩ := hfS_prm_signs o t hη
  obtain ⟨-, hlam1, -, hlamB⟩ := prm_lam o t hη
  have hεR0 : (0 : ℝ) ≤ ((prmOf o t η₀).ε : ℝ) := by exact_mod_cast hεpos.le
  have hstε : RegFeas o t (prmOf o t η₀).ε 0 Hst := regFeas_mono hεR0 le_rfl hst
  have hlamR0 : (0 : ℝ) < ((prmOf o t η₀).lam : ℝ) := by exact_mod_cast hlampos
  have hlamR1 : ((prmOf o t η₀).lam : ℝ) ≤ 1 := by exact_mod_cast hlam1
  have hce : ∑ p, ((o.e p : ℚ) : ℝ) ^ 2 ≤ ((cO o : ℕ) : ℝ) ^ 2 :=
    hfS_sum_sq_le o.e (cO o) (hfS_sqrtHi_e_le o)
  -- the radius `ρ` in the form of A6
  have hρdef : (((prmOf o t η₀).ρ : ℚ) : ℝ) = ((prmOf o t η₀).lam : ℝ) * ((prmOf o t η₀).ε : ℝ) /
      (2 * (1 + (1 + 1 / ((t : ℝ) + 1)) ^ 2)) := by
    rw [hfS_ρ, hfS_θ]; push_cast; ring
  -- the centre `H^λ` and the threshold `θ₀`
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : PtR o t, c₀ = fun j a b => (1 - ((prmOf o t η₀).lam : ℝ)) * Hst j a b +
      ((prmOf o t η₀).lam : ℝ) * ptR (hsPt o t (prmOf o t η₀).ε) j a b := ⟨_, rfl⟩
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀ : ℝ, θ₀ = (1 - ((prmOf o t η₀).lam : ℝ)) * valR o t Hst -
      (1 + 1 / ((t : ℝ) + 1)) ^ 2 * ((cO o : ℕ) : ℝ) ^ 2 * (((prmOf o t η₀).lam : ℝ) *
        ((prmOf o t η₀).ε : ℝ) / (2 * (1 + (1 + 1 / ((t : ℝ) + 1)) ^ 2))) := ⟨_, rfl⟩
  -- the start distance (A4′ and A4 at `ε = 0`)
  have htr : ∀ j : ℕ, j ≤ t → (gR o t Hst j).trace ≤ 9 * ((cO o : ℕ) : ℝ) ^ 2 := by
    intro j hj
    have h := H_reg_trace_bound o hnd t hccp (ε := 0) (θ' := 0) le_rfl Hst hst j hj
    have hf := hfS_sum_sq_le o.f (cO o) (hfS_sqrtHi_f_le o)
    have hf0 : 0 ≤ ∑ p, ((o.f p : ℚ) : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hθ1 : (1 : ℝ) ≤ 1 + 1 / ((t : ℝ) + 1) := by
      have : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
      linarith
    have hθj : (1 + 1 / ((t : ℝ) + 1)) ^ j ≤ 3 :=
      (pow_le_pow_right₀ hθ1 hj).trans (theta_pow_le_three t)
    have hθj0 : (0 : ℝ) ≤ (1 + 1 / ((t : ℝ) + 1)) ^ j := by positivity
    have hθ : (1 + 1 / ((t : ℝ) + 1)) ^ (2 * j) ≤ 9 := by
      rw [pow_mul']
      nlinarith
    simp only [mul_zero, zero_mul, add_zero] at h
    calc (gR o t Hst j).trace ≤ (1 + 1 / ((t : ℝ) + 1)) ^ (2 * j) * ∑ p, ((o.f p : ℚ) : ℝ) ^ 2 := h
      _ ≤ 9 * ((cO o : ℕ) : ℝ) ^ 2 := mul_le_mul hθ hf hf0 (by norm_num)
  have hHst := hfS_norm_Hst_le o t Hst hst.1 htr
    (fun j => H_reg_frob_bound o t (ε := 0) (θ' := 0) le_rfl Hst hsym hst j)
  have hdist : ‖toE (ptR (hsPt o t (prmOf o t η₀).ε)) - toE c₀‖ ≤ ((prmOf o t η₀).R : ℝ) := by
    rw [hc₀]; exact hfS_dist_le o t hη Hst hHst
  -- the grid and the budget
  have hNg1 : 1 ≤ (prmOf o t η₀).Ng := by
    rw [hfS_Ng]
    exact Nat.ceil_pos.2 (div_pos (by positivity) hζpos)
  have hNg : ((t * nH o * nH o + 1 : ℕ) : ℝ) / ((prmOf o t η₀).Ng : ℝ) ≤
      (((prmOf o t η₀).ρ : ℚ) : ℝ) ^ 2 / (16 * (((prmOf o t η₀).R : ℚ) : ℝ)) := by
    have hNpos : (0 : ℚ) < ((prmOf o t η₀).Ng : ℚ) := by exact_mod_cast hNg1
    have hle : ((t : ℚ) * ((nH o : ℕ) : ℚ) * ((nH o : ℕ) : ℚ) + 1) / (prmOf o t η₀).ζ ≤
        ((prmOf o t η₀).Ng : ℚ) := by
      rw [hfS_Ng]; exact Nat.le_ceil _
    rw [div_le_iff₀ hζpos] at hle
    have hq : ((t * nH o * nH o + 1 : ℕ) : ℚ) / ((prmOf o t η₀).Ng : ℚ) ≤
        (prmOf o t η₀).ρ ^ 2 / (16 * (prmOf o t η₀).R) := by
      rw [div_le_iff₀ hNpos, sq, ← hfS_ζ]
      push_cast at hle ⊢
      linarith
    have hR := (Rat.cast_le (K := ℝ)).2 hq
    push_cast at hR ⊢
    exact hR
  have hK : 4 * (((prmOf o t η₀).R : ℚ) : ℝ) ^ 2 / (((prmOf o t η₀).ρ : ℚ) : ℝ) ^ 2 ≤
      ((prmOf o t η₀).K : ℝ) := by
    have hq : 4 * (prmOf o t η₀).R ^ 2 / (prmOf o t η₀).ρ ^ 2 ≤ ((prmOf o t η₀).K : ℚ) := by
      rw [hfS_K, sq, sq]; exact Nat.le_ceil _
    exact_mod_cast hq
  -- **the ball**: thresholds `≤ θ₀` (A6) or `≤ 0` (A13a) are certified (A11)
  have hball : ∀ θ' : ℚ, ((θ' : ℝ) ≤ θ₀ ∨ θ' ≤ 0) →
      (relaxQ o t (prmOf o t η₀).ε θ' (prmOf o t η₀).ρ (prmOf o t η₀).Ng (prmOf o t η₀).K
        (hsPt o t (prmOf o t η₀).ε)).isSome := by
    intro θ' hθ'
    refine H_relaxQ_isSome o t _ θ' _ _ _ _ c₀ (R := ((prmOf o t η₀).R : ℝ)) hρpos
      (by exact_mod_cast hρR) hNg1 hNg hK ?_ hdist
    intro Y hY
    obtain ⟨Δ, hΔdef⟩ : ∃ Δ : PtR o t, Δ = fun j a b => Y j a b - c₀ j a b := ⟨_, rfl⟩
    have hΔ : frobSq Δ ≤ (((prmOf o t η₀).lam : ℝ) *
        ((prmOf o t η₀).ε : ℝ) / (2 * (1 + (1 + 1 / ((t : ℝ) + 1)) ^ 2))) ^ 2 := by
      have h1 : toE Y - toE c₀ = toE Δ := by rw [hΔdef]; exact hfS_toE_sub Y c₀
      rw [hfS_frobSq_eq, ← hfS_normSq_toE, ← h1, ← hρdef]
      exact pow_le_pow_left₀ (norm_nonneg _) hY 2
    have hF := H_reg_inner_ball o hnd t hccp hεpos hlamR0 hlamR1 hce Hst hstε Δ hΔ
    have hfun : (fun j a b => (1 - ((prmOf o t η₀).lam : ℝ)) * Hst j a b +
        ((prmOf o t η₀).lam : ℝ) * ptR (hsPt o t (prmOf o t η₀).ε) j a b + Δ j a b) = Y := by
      funext j a b; simp only [hΔdef, hc₀]; ring
    rw [hfun, ← hθ₀] at hF
    refine ⟨hF.1, hF.2.1, ?_⟩
    rcases hθ' with h | h
    · exact h.trans hF.2.2
    · exact (show (θ' : ℝ) ≤ 0 by exact_mod_cast h).trans (H_valR_nonneg o t Y hF.1)
  -- **the bisection** (`bisect_spec` at `lo = 0`, `hi = Hb`, `n = nb`)
  have hHbpos : 0 < (prmOf o t η₀).Hb := by rw [hfS_Hb]; exact Nat.succ_pos _
  have hHblen : (prmOf o t η₀).Hb - 0 ≤ 2 ^ (prmOf o t η₀).nb := by
    rw [Nat.sub_zero, hfS_nb]; exact Nat.le_pow_clog (by norm_num) _
  have hb0 : bisTest o t (prmOf o t η₀) 0 = true := by
    unfold bisTest
    exact hball _ (Or.inr (by simp))
  obtain ⟨hk, hk1, -⟩ := bisect_spec (bisTest o t (prmOf o t η₀)) (prmOf o t η₀).Hb
    (prmOf o t η₀).nb 0 (prmOf o t η₀).Hb hb0 (Or.inl rfl) hHbpos le_rfl hHblen
  have hkdef : bisIdx o t (prmOf o t η₀) =
      bisect (bisTest o t (prmOf o t η₀)) (prmOf o t η₀).nb 0 (prmOf o t η₀).Hb := rfl
  generalize bisect (bisTest o t (prmOf o t η₀)) (prmOf o t η₀).nb 0 (prmOf o t η₀).Hb = k
    at hk hk1 hkdef
  unfold bisTest at hk
  obtain ⟨Hf, hHf⟩ := Option.isSome_iff_exists.1 hk
  have hfeq : hfPt o t (prmOf o t η₀) = Hf := by
    unfold hfPt; rw [hkdef, hHf]
  rw [hfeq]
  -- the found point is feasible at its threshold (`relaxQ_sep_none`, A8)
  have hF := H_sepQ_none_feas o t _ _ Hf (relaxQ_sep_none o t _ _ _ _ _ _ _ hHf)
  have hkδ0 : (0 : ℝ) ≤ (((k : ℚ) * (prmOf o t η₀).δb : ℚ) : ℝ) := by
    exact_mod_cast mul_nonneg (Nat.cast_nonneg k) hδpos.le
  refine ⟨regFeas_mono le_rfl hkδ0 hF, ?_⟩
  have hval : (((k : ℚ) * (prmOf o t η₀).δb : ℚ) : ℝ) ≤ valR o t (ptR Hf) := hF.2.2
  have hVB := H_valR_le_B o hnd t hccp hη Hst hstε
  have hη2 : (0 : ℝ) ≤ 3 * ((prmOf o t η₀).η : ℝ) ^ 2 / 64 := by positivity
  rcases hk1 with hk1 | hk1
  · -- `k + 1 = Hb`: `kδb = ⌈B/δb⌉δb ≥ B ≥ Val(H*)` (A5)
    have hk' : k = ⌈(prmOf o t η₀).B / (prmOf o t η₀).δb⌉₊ := by rw [hfS_Hb] at hk1; omega
    have hq : (prmOf o t η₀).B ≤ (k : ℚ) * (prmOf o t η₀).δb := by
      rw [hk', ← div_le_iff₀ hδpos]; exact Nat.le_ceil _
    have hr : ((prmOf o t η₀).B : ℝ) ≤ (((k : ℚ) * (prmOf o t η₀).δb : ℚ) : ℝ) := by
      exact_mod_cast hq
    linarith
  · -- `bisTest (k+1) = false`: the threshold `(k+1)δb` lies above `θ₀` (the ball)
    have hlt : θ₀ < ((((k + 1 : ℕ) : ℚ) * (prmOf o t η₀).δb : ℚ) : ℝ) := by
      by_contra hcon
      push Not at hcon
      have h1 := hball _ (Or.inl hcon)
      unfold bisTest at hk1
      rw [h1] at hk1
      exact Bool.noConfusion hk1
    rw [hθ₀] at hlt
    have hBR : ((prmOf o t η₀).B : ℝ) =
        18 * (((cO o : ℕ) : ℝ) * ((cO o : ℕ) : ℝ) * (((cO o : ℕ) : ℝ) * ((cO o : ℕ) : ℝ))) := by
      rw [hfS_B, hfS_c]; push_cast; ring
    have hlamBR : ((prmOf o t η₀).lam : ℝ) * ((prmOf o t η₀).B : ℝ) =
        ((prmOf o t η₀).η : ℝ) ^ 2 / 64 := by exact_mod_cast hlamB
    have hδR : (((prmOf o t η₀).δb : ℚ) : ℝ) = ((prmOf o t η₀).η : ℝ) ^ 2 / 64 := by
      rw [hfS_δb]; push_cast; ring
    have hc1 : (1 : ℝ) ≤ ((cO o : ℕ) : ℝ) := by exact_mod_cast one_le_cO o
    have hρmul : ((prmOf o t η₀).lam : ℝ) * ((prmOf o t η₀).ε : ℝ) /
        (2 * (1 + (1 + 1 / ((t : ℝ) + 1)) ^ 2)) * (2 * (1 + (1 + 1 / ((t : ℝ) + 1)) ^ 2)) =
        ((prmOf o t η₀).lam : ℝ) * ((prmOf o t η₀).ε : ℝ) :=
      div_mul_cancel₀ _ (by positivity)
    have hρ0 : (0 : ℝ) ≤ ((prmOf o t η₀).lam : ℝ) * ((prmOf o t η₀).ε : ℝ) /
        (2 * (1 + (1 + 1 / ((t : ℝ) + 1)) ^ 2)) := by positivity
    have hε1R : ((prmOf o t η₀).ε : ℝ) ≤ 1 := by exact_mod_cast hε1
    push_cast at hlt hval
    exact hfS_budget hlamR0.le hVB hlamBR hBR hc1 (sq_nonneg _) hρ0 hρmul hεR0 hε1R hδR hlt hval

/-- The node under its frozen name (alias of `hf_spec_proof`). -/
theorem hf_spec
    (H_reg_trace_bound : ∀ (o : ObjRepT V d) (hnd : (o.ent.map Prod.fst).Nodup) (t : ℕ)
      (hccp : o.LayerCCP t) {ε θ' : ℝ} (hε : 0 ≤ ε) (H : PtR o t) (hF : RegFeas o t ε θ' H)
      (j : ℕ) (hj : j ≤ t),
      (gR o t H j).trace ≤
        (1 + 1 / ((t : ℝ) + 1)) ^ (2 * j) * (∑ p, ((o.f p : ℚ) : ℝ) ^ 2 + j * ε * o.r))
    (H_reg_frob_bound : ∀ (o : ObjRepT V d) (t : ℕ) {ε θ' : ℝ} (hε : 0 ≤ ε) (H : PtR o t)
      (hsym : SymPt H) (hF : RegFeas o t ε θ' H) (j : Fin t),
      ∑ a, ∑ b, H j a b ^ 2 ≤ ((o.ent.length : ℝ) * ((gR o t H j).trace + ε * o.r)) ^ 2)
    (H_valR_le_B : ∀ (o : ObjRepT V d) (hnd : (o.ent.map Prod.fst).Nodup) (t : ℕ)
      (hccp : o.LayerCCP t) {η₀ : ℚ} (hη : 0 < η₀) (H : PtR o t)
      (hF : RegFeas o t (prmOf o t η₀).ε 0 H), valR o t H ≤ (prmOf o t η₀).B)
    (H_reg_inner_ball : ∀ (o : ObjRepT V d) (hnd : (o.ent.map Prod.fst).Nodup) (t : ℕ)
      (hccp : o.LayerCCP t) {εq : ℚ} (hε : 0 < εq) {lam c : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1)
      (hc : ∑ p, ((o.e p : ℚ) : ℝ) ^ 2 ≤ c ^ 2) (Hst : PtR o t) (hst : RegFeas o t εq 0 Hst)
      (Δ : PtR o t)
      (hΔ : frobSq Δ ≤ (lam * εq / (2 * (1 + (1 + 1 / ((t : ℝ) + 1)) ^ 2))) ^ 2),
      RegFeas o t εq ((1 - lam) * valR o t Hst -
          (1 + 1 / ((t : ℝ) + 1)) ^ 2 * c ^ 2 * (lam * εq / (2 * (1 + (1 + 1 / ((t : ℝ) + 1)) ^ 2))))
        (fun j a b => (1 - lam) * Hst j a b + lam * ptR (hsPt o t εq) j a b + Δ j a b))
    (H_sepQ_none_feas : ∀ (o : ObjRepT V d) (t : ℕ) (ε θ' : ℚ) (H : Pt o t)
      (h : sepQ o t ε θ' H = none), RegFeas o t ε θ' (ptR H))
    (H_relaxQ_isSome : ∀ (o : ObjRepT V d) (t : ℕ) (ε θ' ρ : ℚ) (Ng K : ℕ) (H0 : Pt o t)
      (c₀ : PtR o t) {R : ℝ} (hρ : 0 < ρ) (hρR : (ρ : ℝ) ≤ R) (hNg1 : 1 ≤ Ng)
      (hNg : ((t * nH o * nH o + 1 : ℕ) : ℝ) / Ng ≤ (ρ : ℝ) ^ 2 / (16 * R))
      (hK : 4 * R ^ 2 / (ρ : ℝ) ^ 2 ≤ K)
      (hball : ∀ Y : PtR o t, ‖toE Y - toE c₀‖ ≤ ρ → RegFeas o t ε θ' Y)
      (h0 : ‖toE (ptR H0) - toE c₀‖ ≤ R),
      (relaxQ o t ε θ' ρ Ng K H0).isSome)
    (H_valR_nonneg : ∀ (o : ObjRepT V d) (t : ℕ) (H : PtR o t) (hH : ∀ j, QPSD (H j)),
      0 ≤ valR o t H)
    (o : ObjRepT V d) (hnd : (o.ent.map Prod.fst).Nodup) (t : ℕ)
    (hccp : o.LayerCCP t) {η₀ : ℚ} (hη : 0 < η₀) (Hst : PtR o t) (hsym : SymPt Hst)
    (hst : RegFeas o t 0 0 Hst) :
    RegFeas o t (prmOf o t η₀).ε 0 (ptR (hfPt o t (prmOf o t η₀))) ∧
      valR o t Hst - 3 * ((prmOf o t η₀).η : ℝ) ^ 2 / 64 ≤
        valR o t (ptR (hfPt o t (prmOf o t η₀))) :=
  hf_spec_proof H_reg_trace_bound H_reg_frob_bound H_valR_le_B H_reg_inner_ball H_sepQ_none_feas
    H_relaxQ_isSome H_valR_nonneg o hnd t hccp hη Hst hsym hst

end Main

end CritFPTAS.LOPerc.N
