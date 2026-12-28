import CritFPTAS.SCPositiveBasic

/-!
# SC-POSITIVE node `[F3-CORE]` from its level-2 inputs (sorry-free)

Design report: `formalization/reports/SCPOSITIVE-design.md` §4–§5. Proves
`f3_core_proof : PosUStmt d → PosF4Stmt d → PosQueryStmt d → PosF5Stmt d → PosCycleStmt d →
PosF3CoreStmt d`, i.e. the bounded case of (F3) from (F1), (F4), the vertex query, (F5) and the cycle
estimate. Source (positive.md §2): "Cauchy–Schwarz with (F1) gives
`M² ≤ C(b^⊤U^τb)(M+b^⊤U^τb+‖τ‖_2√M)`, `M ≤ C(b^⊤U^τb+‖τ‖_2²)`. At a vertex query the last update has
bounded derivatives, so the spin mean changes by at most `C(b(v)+Σ_{y∼v}f(y))`. Pairing with `b`
costs `CM` by (F5) and Cauchy–Schwarz on differences across edges."

Steps (all proved here): (1) the query bound and `u_{v→y} ≤ f(y)` (`extDart_le_fPos`);
(2) **pairing** `Σ_v b(v)(b(v)+Σ_{y∼v}f(y)) ≤ C M` (AM–GM on edge differences, `Σb² ≤ M`, (F5));
(3) **M-bound** `M ≤ C(b^⊤U^τb + ‖τ‖²)`: `M = b·f = φ^⊤M_τ f` with `φ = U^τb`, AM–GM in the
`M_τ`-form (the source's Cauchy–Schwarz), `f^⊤M_τ f ≤ C posQ(f)` ((F1)), (F5), the cycle estimate and
`Στf² ≤ ‖τ‖₂‖f²‖₂`.

Reused: `SCGen.energyP0_eq`, `SCGen.sum_nbr_swap`, Mathlib `Real.sum_mul_le_sqrt_mul_sqrt`,
`Real.sqrt_le_sqrt`, `Real.sqrt_mul`, `Real.sq_sqrt`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCPositive

open Finset Walks Matrix

section aux

variable {V : Type} [Fintype V] [DecidableEq V]

lemma dot_mulVec_eq₂ (A : Matrix V V ℝ) (f g : V → ℝ) :
    dotProduct f (A *ᵥ g) = ∑ x, ∑ y, f x * A x y * g y := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

lemma dot_mulVec_symm (A : Matrix V V ℝ) (hsym : ∀ x y, A x y = A y x) (f g : V → ℝ) :
    dotProduct f (A *ᵥ g) = dotProduct g (A *ᵥ f) := by
  rw [dot_mulVec_eq₂, dot_mulVec_eq₂, Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by rw [hsym]; ring

/-- AM–GM in a positive semidefinite symmetric form (the source's Cauchy–Schwarz):
`φ^⊤Mf ≤ (a/2) φ^⊤Mφ + (1/(2a)) f^⊤Mf`. -/
lemma form_amgm (A : Matrix V V ℝ) (hsym : ∀ x y, A x y = A y x)
    (hpsd : ∀ g, 0 ≤ dotProduct g (A *ᵥ g)) (φ f : V → ℝ) {a : ℝ} (ha : 0 < a) :
    dotProduct φ (A *ᵥ f) ≤ a / 2 * dotProduct φ (A *ᵥ φ) + 1 / (2 * a) * dotProduct f (A *ᵥ f) := by
  have h0 := hpsd (a • φ - f)
  have e : dotProduct (a • φ - f) (A *ᵥ (a • φ - f)) =
      a ^ 2 * dotProduct φ (A *ᵥ φ) - 2 * a * dotProduct φ (A *ᵥ f) + dotProduct f (A *ᵥ f) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, dot_mulVec_symm A hsym f φ]
    ring
  rw [e] at h0
  have : 2 * a * dotProduct φ (A *ᵥ f) ≤ a ^ 2 * dotProduct φ (A *ᵥ φ) + dotProduct f (A *ᵥ f) := by
    linarith
  have h2a : 0 < 2 * a := by linarith
  calc dotProduct φ (A *ᵥ f) = (2 * a * dotProduct φ (A *ᵥ f)) / (2 * a) := by field_simp
    _ ≤ (a ^ 2 * dotProduct φ (A *ᵥ φ) + dotProduct f (A *ᵥ f)) / (2 * a) :=
        div_le_div_of_nonneg_right this h2a.le
    _ = a / 2 * dotProduct φ (A *ᵥ φ) + 1 / (2 * a) * dotProduct f (A *ᵥ f) := by
        field_simp

end aux

section pairing

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- **Pairing** (positive.md §2: "Pairing with `b` costs `CM` by (F5) and Cauchy–Schwarz on
differences across edges"), in AM–GM form: for `0 ≤ b ≤ f`,
`Σ_v b_v(b_v + Σ_{y∼v} f_y) ≤ (1 + 3(d+1)/2) Σ b f + (d+1) 𝓔(f)`. -/
lemma pairing_le (hdeg : ∀ v, G.degree v ≤ d + 1) (b f : V → ℝ) (hb0 : ∀ x, 0 ≤ b x)
    (hbf : ∀ x, b x ≤ f x) :
    ∑ v, b v * (b v + ∑ y ∈ G.neighborFinset v, f y) ≤
      (1 + 3 / 2 * ((d : ℝ) + 1)) * ∑ v, b v * f v + ((d : ℝ) + 1) * SCGen.energyP0 G d f := by
  have hf0 : ∀ x, 0 ≤ f x := fun x => (hb0 x).trans (hbf x)
  have hpt : ∀ v, ∀ y ∈ G.neighborFinset v,
      b v * f y ≤ b v * f v + (b v ^ 2 + (f y - f v) ^ 2) / 2 := by
    intro v y _
    nlinarith [sq_nonneg (b v - (f y - f v)), hb0 v]
  have hD : ∑ v, ∑ y ∈ G.neighborFinset v, (f y - f v) ^ 2 =
      2 * ((d : ℝ) + 1) * SCGen.energyP0 G d f := by
    rw [SCGen.energyP0_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have : (2 : ℝ) * ((d : ℝ) + 1) ≠ 0 := by positivity
    field_simp; ring
  have hrow : ∀ v, b v * ∑ y ∈ G.neighborFinset v, f y ≤
      ((d : ℝ) + 1) * (b v * f v + b v ^ 2 / 2) +
        (∑ y ∈ G.neighborFinset v, (f y - f v) ^ 2) / 2 := by
    intro v
    have hdegv : (G.degree v : ℝ) ≤ d + 1 := by exact_mod_cast hdeg v
    have hnn : 0 ≤ b v * f v + b v ^ 2 / 2 := by
      have := mul_nonneg (hb0 v) (hf0 v); positivity
    have e : ∑ y ∈ G.neighborFinset v, (b v * f v + (b v ^ 2 + (f y - f v) ^ 2) / 2) =
        (G.degree v : ℝ) * (b v * f v + b v ^ 2 / 2) +
          (∑ y ∈ G.neighborFinset v, (f y - f v) ^ 2) / 2 := by
      rw [Finset.sum_div, ← SimpleGraph.card_neighborFinset_eq_degree, ← nsmul_eq_mul,
        ← Finset.sum_const, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [Finset.mul_sum]
    calc ∑ y ∈ G.neighborFinset v, b v * f y
        ≤ ∑ y ∈ G.neighborFinset v, (b v * f v + (b v ^ 2 + (f y - f v) ^ 2) / 2) :=
          Finset.sum_le_sum (hpt v)
      _ = (G.degree v : ℝ) * (b v * f v + b v ^ 2 / 2) +
            (∑ y ∈ G.neighborFinset v, (f y - f v) ^ 2) / 2 := e
      _ ≤ ((d : ℝ) + 1) * (b v * f v + b v ^ 2 / 2) +
            (∑ y ∈ G.neighborFinset v, (f y - f v) ^ 2) / 2 := by
          nlinarith [mul_le_mul_of_nonneg_right hdegv hnn]
  have hb2 : ∑ x, b x ^ 2 ≤ ∑ x, b x * f x := Finset.sum_le_sum fun x _ => by
    rw [sq]; exact mul_le_mul_of_nonneg_left (hbf x) (hb0 x)
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hrow v
  have e2 : ∑ v, (((d : ℝ) + 1) * (b v * f v + b v ^ 2 / 2) +
      (∑ y ∈ G.neighborFinset v, (f y - f v) ^ 2) / 2) =
      ((d : ℝ) + 1) * (∑ v, b v * f v + (∑ v, b v ^ 2) / 2) +
        (∑ v, ∑ y ∈ G.neighborFinset v, (f y - f v) ^ 2) / 2 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_div,
      Finset.sum_div]
  rw [e2, hD] at hsum
  have e3 : ∑ v, b v * (b v + ∑ y ∈ G.neighborFinset v, f y) =
      ∑ v, b v ^ 2 + ∑ v, b v * ∑ y ∈ G.neighborFinset v, f y := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => by ring
  rw [e3]
  have hd1 : (0 : ℝ) ≤ (d : ℝ) + 1 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hb2 hd1]

end pairing

/-- **The M-bound, scalar part** (positive.md §2: "`M² ≤ C(b^⊤U^τb)(M+b^⊤U^τb+‖τ‖_2√M)`,
`M ≤ C(b^⊤U^τb+‖τ‖_2²)`"), in the AM–GM form used here. -/
lemma mbound_scalar {M A F t C1 C5 C6 C7 a : ℝ} (hM0 : 0 ≤ M) (hA0 : 0 ≤ A) (ht0 : 0 ≤ t)
    (hC1 : 0 ≤ C1) (hC5 : 0 ≤ C5) (hC6 : 0 ≤ C6) (hC7 : 0 ≤ C7) (ha : a = 2 * C1 * C5 + 1)
    (h1 : M ≤ a / 2 * A + 1 / (2 * a) * F)
    (h2 : F ≤ C1 * (C5 * M + C6 * A + C7 * (t * Real.sqrt M))) :
    M ≤ ((a + C1 * C6 / a) + 2 * (C1 * C7 / (2 * a)) ^ 2) * (A + t ^ 2) := by
  have ha0 : 0 < a := by rw [ha]; positivity
  set α := C1 * C7 / (2 * a) with hα
  have hα0 : 0 ≤ α := by positivity
  have hsqM : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM0
  have hαt : α * (t * Real.sqrt M) ≤ α ^ 2 * t ^ 2 + M / 4 := by
    nlinarith [sq_nonneg (α * t - Real.sqrt M / 2)]
  have hk : C1 * C5 / (2 * a) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity), ha]; nlinarith [mul_nonneg hC1 hC5]
  have hF : 1 / (2 * a) * F ≤ C1 * C5 / (2 * a) * M + (C1 * C6 / a) / 2 * A +
      α * (t * Real.sqrt M) := by
    have := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 / (2 * a) by positivity)
    calc 1 / (2 * a) * F ≤ 1 / (2 * a) * (C1 * (C5 * M + C6 * A + C7 * (t * Real.sqrt M))) := this
      _ = C1 * C5 / (2 * a) * M + (C1 * C6 / a) / 2 * A + α * (t * Real.sqrt M) := by
          rw [hα]; field_simp
  have hkM := mul_le_mul_of_nonneg_right hk hM0
  have h3 : M ≤ a / 2 * A + 1 / 4 * M + (C1 * C6 / a) / 2 * A + (α ^ 2 * t ^ 2 + M / 4) := by
    linarith
  have h4 : M ≤ (a + C1 * C6 / a) * A + 2 * α ^ 2 * t ^ 2 := by linarith
  have hco : 0 ≤ a + C1 * C6 / a := by positivity
  calc M ≤ (a + C1 * C6 / a) * A + 2 * α ^ 2 * t ^ 2 := h4
    _ ≤ ((a + C1 * C6 / a) + 2 * α ^ 2) * (A + t ^ 2) := by
        nlinarith [mul_nonneg hco (sq_nonneg t),
          mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg α)) hA0]

/-- **[F3-CORE] from its level-2 inputs** (positive.md §2, quoted in the module docstring).
`may_assume`: POS-U (`PosUStmt`), [F4], [QUERY], [F5], [CYCLE]. -/
theorem f3_core_proof {d : ℕ} (hd : 2 ≤ d) (h_U : PosUStmt d) (h_F4 : PosF4Stmt d)
    (h_Q : PosQueryStmt d) (h_F5 : PosF5Stmt d) (h_C : PosCycleStmt d) : PosF3CoreStmt d := by
  obtain ⟨q, c, C₄, hq1, hq2, hc, hC₄, hF4⟩ :=
    h_F4 (pbarPos d) (pbarPos_nonneg hd) (pbarPos_lt_one hd)
  obtain ⟨CQ, hCQ, HQ⟩ := h_Q q c C₄ hq1 hq2 hc hC₄ hF4
  obtain ⟨C5, hC5, H5⟩ := h_F5 q c C₄ hq1 hq2 hc hC₄
  obtain ⟨C6, hC6, H6⟩ := h_C q c C₄ hq1 hq2 hc hC₄
  obtain ⟨C1, hC1, H1⟩ := h_U
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 2 * C1 * C5 + 1 := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; nlinarith
  obtain ⟨C7, hC7⟩ : ∃ C7 : ℝ, C7 = C6 + Real.sqrt C5 := ⟨_, rfl⟩
  have hC70 : 0 ≤ C7 := by rw [hC7]; positivity
  obtain ⟨CP, hCP⟩ : ∃ CP : ℝ, CP = (1 + 3 / 2 * ((d : ℝ) + 1)) + ((d : ℝ) + 1) * C5 := ⟨_, rfl⟩
  have hCP0 : 0 ≤ CP := by rw [hCP]; positivity
  obtain ⟨CM, hCM⟩ : ∃ CM : ℝ, CM = (a + C1 * C6 / a) + 2 * (C1 * C7 / (2 * a)) ^ 2 := ⟨_, rfl⟩
  have hCM0 : 0 ≤ CM := by rw [hCM]; have : 0 ≤ C1 * C6 / a := by positivity
                           positivity
  refine ⟨CQ * CP * CM, by positivity, fun V _ _ G _ hdeg lam hlam τ hτ h hh => ?_⟩
  obtain ⟨b, hbdef⟩ : ∃ b : V → ℝ, b = fun x => |h x| := ⟨_, rfl⟩
  have hb : ∀ x, 0 ≤ b x ∧ b x ≤ 1 := fun x => by rw [hbdef]; exact ⟨abs_nonneg _, hh x⟩
  have hhb : ∀ x, |h x| ≤ b x ∧ b x ≤ 1 := fun x => by rw [hbdef]; exact ⟨le_rfl, hh x⟩
  have hb0 : ∀ x, 0 ≤ b x := fun x => (hb x).1
  have hbf : ∀ x, b x ≤ fPos G d q c C₄ b x := fun x => b_le_fPos G d q c C₄ b x
  have hf0 : ∀ x, 0 ≤ fPos G d q c C₄ b x := fun x => (hb0 x).trans (hbf x)
  have hMdef : mPos G d q c C₄ b = ∑ v, b v * fPos G d q c C₄ b v := rfl
  have hM0 : 0 ≤ mPos G d q c C₄ b := Finset.sum_nonneg fun x _ => mul_nonneg (hb0 x) (hf0 x)
  -- (F5)
  have hF5 := H5 V G hdeg b hb
  have hmf0 : 0 ≤ ∑ v, SCGen.degDefect G d v * fPos G d q c C₄ b v ^ 2 :=
    Finset.sum_nonneg fun v _ => mul_nonneg (degDefect_nonneg G d hdeg v) (sq_nonneg _)
  have hf40 : 0 ≤ ∑ v, fPos G d q c C₄ b v ^ 4 := Finset.sum_nonneg fun v _ => by positivity
  have hEf0 := energyP0_nonneg G d (fPos G d q c C₄ b)
  have hEf : SCGen.energyP0 G d (fPos G d q c C₄ b) ≤ C5 * mPos G d q c C₄ b := by linarith
  -- (1) the query
  have hstep1 : ∑ v, h v * (hcMean G (tiltAct lam h) v - hcMean G lam v) ≤
      CQ * ∑ v, b v * (b v + ∑ y ∈ G.neighborFinset v, fPos G d q c C₄ b y) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    have hq := HQ V G hdeg lam hlam h b hhb v
    have hsum : ∑ y ∈ G.neighborFinset v, extDart G d q c C₄ b v y ≤
        ∑ y ∈ G.neighborFinset v, fPos G d q c C₄ b y :=
      Finset.sum_le_sum fun y hy =>
        extDart_le_fPos G d q c C₄ hb0 ((SimpleGraph.mem_neighborFinset _ _ _).1 hy)
    have hbv : |h v| = b v := by rw [hbdef]
    calc h v * (hcMean G (tiltAct lam h) v - hcMean G lam v)
        ≤ |h v * (hcMean G (tiltAct lam h) v - hcMean G lam v)| := le_abs_self _
      _ = b v * |hcMean G (tiltAct lam h) v - hcMean G lam v| := by rw [abs_mul, hbv]
      _ ≤ b v * (CQ * (b v + ∑ y ∈ G.neighborFinset v, extDart G d q c C₄ b v y)) :=
          mul_le_mul_of_nonneg_left hq (hb0 v)
      _ ≤ b v * (CQ * (b v + ∑ y ∈ G.neighborFinset v, fPos G d q c C₄ b y)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hCQ) (hb0 v)
          linarith
      _ = CQ * (b v * (b v + ∑ y ∈ G.neighborFinset v, fPos G d q c C₄ b y)) := by ring
  -- (2) pairing
  have hstep2 : ∑ v, b v * (b v + ∑ y ∈ G.neighborFinset v, fPos G d q c C₄ b y) ≤
      CP * mPos G d q c C₄ b := by
    have hp := pairing_le G d hdeg b (fPos G d q c C₄ b) hb0 hbf
    rw [← hMdef] at hp
    rw [hCP]
    nlinarith [mul_le_mul_of_nonneg_left hEf (show (0 : ℝ) ≤ (d : ℝ) + 1 by positivity)]
  -- (3) the M-bound
  obtain ⟨-, hU, -, -, hinv, -, hform⟩ := H1 V G hdeg τ hτ
  have hτ0 : ∀ x, 0 ≤ τ x := fun x => (hτ x).1
  have hpsd : ∀ g, 0 ≤ dotProduct g (posM G d τ *ᵥ g) := by
    intro g
    have h1 := (hform g).1
    have h0 := posQ_nonneg G d hdeg hτ0 g
    by_contra hneg; push Not at hneg
    have : C1 * dotProduct g (posM G d τ *ᵥ g) < 0 := mul_neg_of_pos_of_neg (by linarith) hneg
    linarith
  obtain ⟨φ, hφ⟩ : ∃ φ : V → ℝ, φ = posU G d τ *ᵥ b := ⟨_, rfl⟩
  have hMφ : posM G d τ *ᵥ φ = b := by rw [hφ, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  have hMeq : mPos G d q c C₄ b = dotProduct φ (posM G d τ *ᵥ fPos G d q c C₄ b) := by
    rw [dot_mulVec_symm _ (posM_symm G d τ), hMφ, hMdef, dotProduct]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ∑ x, ∑ y, b x * posU G d τ x y * b y := ⟨_, rfl⟩
  have hφφ : dotProduct φ (posM G d τ *ᵥ φ) = A := by
    rw [hMφ, dotProduct_comm, hφ, dot_mulVec_eq₂, hA]
  have hA0 : 0 ≤ A := by
    rw [hA]; exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (mul_nonneg (hb0 x) (hU x y).1) (hb0 y)
  have hamgm := form_amgm (posM G d τ) (posM_symm G d τ) hpsd φ (fPos G d q c C₄ b) ha0
  rw [← hMeq, hφφ] at hamgm
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = Real.sqrt (∑ x, τ x ^ 2) := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; exact Real.sqrt_nonneg _
  have hcyc := H6 V G hdeg τ hτ b hb
  rw [← ht, ← hA] at hcyc
  have hsplit : posQ G d τ (fPos G d q c C₄ b) = SCGen.energyP0 G d (fPos G d q c C₄ b) +
      ∑ v, SCGen.degDefect G d v * fPos G d q c C₄ b v ^ 2 +
      ∑ x, SCPos0.posE' G d x * fPos G d q c C₄ b x ^ 2 +
      ∑ x, τ x * fPos G d q c C₄ b x ^ 2 := by
    unfold posQ
    rw [add_assoc, add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hτf : ∑ x, τ x * fPos G d q c C₄ b x ^ 2 ≤
      t * (Real.sqrt C5 * Real.sqrt (mPos G d q c C₄ b)) := by
    have h1 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ τ (fun x => fPos G d q c C₄ b x ^ 2)
    have h2 : Real.sqrt (∑ x, (fPos G d q c C₄ b x ^ 2) ^ 2) ≤
        Real.sqrt C5 * Real.sqrt (mPos G d q c C₄ b) := by
      rw [← Real.sqrt_mul hC5]
      refine Real.sqrt_le_sqrt ?_
      have : ∑ x, (fPos G d q c C₄ b x ^ 2) ^ 2 = ∑ x, fPos G d q c C₄ b x ^ 4 :=
        Finset.sum_congr rfl fun x _ => by ring
      rw [this]; linarith
    rw [ht]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
  have hfMf : dotProduct (fPos G d q c C₄ b) (posM G d τ *ᵥ fPos G d q c C₄ b) ≤
      C1 * (C5 * mPos G d q c C₄ b + C6 * A + C7 * (t * Real.sqrt (mPos G d q c C₄ b))) := by
    refine (hform _).2.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    rw [hsplit]
    have hsM : 0 ≤ Real.sqrt (mPos G d q c C₄ b) := Real.sqrt_nonneg _
    have : C6 * (A + t * Real.sqrt (mPos G d q c C₄ b)) +
        t * (Real.sqrt C5 * Real.sqrt (mPos G d q c C₄ b)) =
        C6 * A + C7 * (t * Real.sqrt (mPos G d q c C₄ b)) := by rw [hC7]; ring
    nlinarith
  have hstep3 := mbound_scalar hM0 hA0 ht0 (by linarith) hC5 hC6 hC70 ha hamgm hfMf
  rw [← hCM] at hstep3
  have htt : t ^ 2 = ∑ x, τ x ^ 2 := by
    rw [ht]; exact Real.sq_sqrt (Finset.sum_nonneg fun x _ => sq_nonneg _)
  rw [htt] at hstep3
  -- (4) combine
  have hAh : A = ∑ x, ∑ y, |h x| * posU G d τ x y * |h y| := by rw [hA, hbdef]
  calc ∑ v, h v * (hcMean G (tiltAct lam h) v - hcMean G lam v)
      ≤ CQ * ∑ v, b v * (b v + ∑ y ∈ G.neighborFinset v, fPos G d q c C₄ b y) := hstep1
    _ ≤ CQ * (CP * mPos G d q c C₄ b) := mul_le_mul_of_nonneg_left hstep2 hCQ
    _ ≤ CQ * (CP * (CM * (A + ∑ x, τ x ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep3 hCP0) hCQ
    _ = CQ * CP * CM * (∑ x, τ x ^ 2 + ∑ x, ∑ y, |h x| * posU G d τ x y * |h y|) := by
        rw [hAh]; ring

end CritFPTAS.SCPositive
