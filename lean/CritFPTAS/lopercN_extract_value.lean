import CritFPTAS.LOPercLemmas
import CritFPTAS.LOPercN_reg_noise_drop

/-!
# loperc node A17 `extract_value` (the value of the extracted product)

Frozen statement: `LOPercNodes.lean:246` (`CritFPTAS.LOPerc.extract_value`, v1, unchanged from v0;
skeleton sha256 `d8536ef4…`); design report `formalization/reports/LOPERC-design.md` §3–§4, §13.

`may_assume` (§13): A4 `reg_trace_bound`, A5 `valR_le_B`, A13a `valR_nonneg`, A14 `mix_slack`,
A15 `extract_contr`, A16 `reg_noise_drop` [PROVED, imported], A17a `zvec_yvec_gram`, A17b
`facQ_bracket`, A17c `mEnt_apply`.  Used here: A5, A13a, A14, A15, A17a, A17b, A17c, each taken as
an explicit hypothesis `H_<node>` whose type is the node's frozen statement copied verbatim from
`LOPercNodes.lean`, universally quantified over its explicit arguments at the same `V`, `d`; A16 is
the proved `CritFPTAS.LOPerc.N.reg_noise_drop` (imported).  A4 is not used.

Source: learner.md Lemma 9, "The genuine chain of `(u, M, v)` has `valT ≥ (√((1−τ)Val(H°)) −
c t θ^t √(ε r))/(1+τ)`"; with the review's case split for `w = 0` built in by the absolute bracket
`v = w / sqrtHi(‖w‖², τa)`.  Losses `η/16` (pivot brackets `τ`), `η/16` (readout `τa`), `η/8`
(noise, A16).

## Proof

* **Key space** `E = EuclideanSpace ℝ (Fin W)`, `W = wdt o t`, operators `M κ = ratOp (mat κ)` of
  the output product.  Admissibility (`outRepAt_admissible`, proved) gives `‖M κ‖ ≤ 1` and
  `‖v‖ ≤ 1`.  With distinct keys the first entry of key `κ_i` is entry `i` (`List.find?`,
  `ObjRepT.entry_inj`), and A15 + `certEnt_A_of_contr` give `mat κ_i = mEnt i` (`xv_mat_key`).
* **Chains.** `Z_j(q) = ratVec (zvec 0 F j q)`, noise `n_j(q) = ratVec (zvec σ F j q − zvec 0 F j q)`
  (a single coordinate `σ`, `xv_noise_sq`, so `Σ_q ‖n_j(q)‖² = σ² r`).  `Z_0 = f ⊗ u` (A17a (iv));
  `Z_{j+1} = Λ_j(M)(Z_j + n_j)` from A17a (v), A17c (`M_{κ_i} Ẑ_j(q) = Y_{j,(i,q)}` for entries of
  time `j`, cores `0` otherwise) and the reindexing `a = (i, q)` (`finProdFinEquiv`).
* **A16** with `s = σ√r`, then Cauchy–Schwarz (`xv_valT_ge`):
  `valT ≥ ⟨v, Σ_p e_p Z_t(p)⟩ − c·tθ^tσ√r`, `‖e‖ ≤ c = c(o)` (`xv_sum_sq_le_cO`).
* **Readout.** `Σ_p e_p Z_t(p) = ratVec w`, `⟨v, w⟩ = ‖w‖²/N_w ≥ ‖w‖ − τa` (`sqrt_bracket`).
* **Pivot brackets.** `‖w‖² = Σ_k (Σ_a F_{t−1}[k,a] (V_{t−1}ᵀe)_a)² ≥ (1−τ)·Val(H°)` (A17a (ii),
  (v), A17b; at `t = 0`, `‖w‖² = (e·f)² = Val` by A17a (i)), `xv_wsq`.  Then
  `√((1−τ)V) ≥ √V − √(τV) ≥ √V − η/16` since `V ≤ B` (A5 on `H°`, feasible by A14 + A13a) and
  `τB ≤ η²/256`.
* **Noise.** `c·t·θ^t·σ√r ≤ 3c(t+1)(r+1)σ = η/8` (`theta_pow_le_three`).

No hypothesis beyond the frozen statement and the `may_assume` nodes; no source input.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.LOPerc.N

open Matrix
open CritFPTAS.KLA
open scoped RealInnerProductSpace
open CriticalCounting.Ising.Cost

/-! ## 1. Rational vectors in `EuclideanSpace` -/

section RatVec

variable {r : ℕ}

theorem xv_ratVec_apply (x : Fin r → ℚ) (α : Fin r) : (ratVec x) α = ((x α : ℚ) : ℝ) := rfl

theorem xv_ratVec_sub (x y : Fin r → ℚ) : ratVec x - ratVec y = ratVec (x - y) := by
  refine PiLp.ext fun α => ?_
  simp only [PiLp.sub_apply, xv_ratVec_apply, Pi.sub_apply, Rat.cast_sub]

theorem xv_ratVec_smul (a : ℚ) (x : Fin r → ℚ) :
    ratVec (fun α => a * x α) = ((a : ℚ) : ℝ) • ratVec x := by
  refine PiLp.ext fun α => ?_
  simp only [PiLp.smul_apply, xv_ratVec_apply, smul_eq_mul, Rat.cast_mul]

theorem xv_ratVec_sum_smul {ι : Type*} [Fintype ι] (c : ι → ℚ) (y : ι → Fin r → ℚ) :
    ratVec (fun α => ∑ a, c a * y a α) = ∑ a, ((c a : ℚ) : ℝ) • ratVec (y a) := by
  refine PiLp.ext fun α => ?_
  rw [xv_ratVec_apply]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, xv_ratVec_apply, smul_eq_mul]
  push_cast
  rfl

theorem xv_ratOp_ratVec (A : Matrix (Fin r) (Fin r) ℚ) (x : Fin r → ℚ) :
    ratOp A (ratVec x) = ratVec (fun α => ∑ β, A α β * x β) := by
  refine PiLp.ext fun α => ?_
  rw [xv_ratVec_apply]
  simp [ratOp, ratVec, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

theorem xv_norm_sq_ratVec (x : Fin r → ℚ) : ‖ratVec x‖ ^ 2 = ((∑ α, x α * x α : ℚ) : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_ratVec]

theorem xv_divNat {m n : ℕ} (i : Fin m) (q : Fin n) : (finProdFinEquiv (i, q)).divNat = i := by
  have := congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i, q))
  rwa [finProdFinEquiv_symm_apply] at this

theorem xv_modNat {m n : ℕ} (i : Fin m) (q : Fin n) : (finProdFinEquiv (i, q)).modNat = q := by
  have := congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i, q))
  rwa [finProdFinEquiv_symm_apply] at this

end RatVec

/-! ## 2. Finite-sum algebra -/

/-- `‖Σ_a x_a y_a‖² = Σ_{a,b} x_a x_b ⟨y_a, y_b⟩` in coordinates. -/
theorem xv_gram_comb {ι W : Type*} [Fintype ι] [Fintype W] (x : ι → ℚ) (y : ι → W → ℚ) :
    ∑ α, (∑ a, x a * y a α) * (∑ b, x b * y b α) =
      ∑ a, ∑ b, x a * x b * ∑ α, y a α * y b α := by
  calc ∑ α, (∑ a, x a * y a α) * (∑ b, x b * y b α)
      = ∑ α, ∑ a, ∑ b, x a * x b * (y a α * y b α) := by
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring
    _ = ∑ a, ∑ α, ∑ b, x a * x b * (y a α * y b α) := Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ α, x a * x b * (y a α * y b α) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ b, x a * x b * ∑ α, y a α * y b α := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]

/-- `Σ_k (Σ_a F_{ka} x_a)² = Σ_{a,b} x_a x_b (FᵀF)_{ab}`. -/
theorem xv_sq_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (x : ι → ℚ) (F : κ → ι → ℚ) :
    ∑ k, (∑ a, F k a * x a) ^ 2 = ∑ a, ∑ b, x a * x b * ∑ k, F k a * F k b := by
  rw [← xv_gram_comb x (fun a k => F k a)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sq]
  congr 1 <;> exact Finset.sum_congr rfl fun a _ => mul_comm _ _

/-! ## 3. The abstract assembly (A16 + Cauchy–Schwarz) -/

section Obj

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- **The value of the genuine chain against a perturbed chain**: if `Z` follows the layer maps
with noise of ℓ²-size `≤ s` per layer (the hypotheses of A16), then
`valT ≥ ⟨v, Σ_p e_p Z_t(p)⟩ − c·tθ^t s` for `‖v‖ ≤ 1` and `‖e‖ ≤ c`. -/
theorem xv_valT_ge (o : ObjRepT V d) (t : ℕ) (hccp : o.LayerCCP t) {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (M : TKey V d → E →L[ℝ] E)
    (hM : ∀ κ, ‖M κ‖ ≤ 1) (u v : E) (hv : ‖v‖ ≤ 1) (Z n : ℕ → Fin o.r → E)
    (h0 : ∀ q, Z 0 q = ((o.f q : ℚ) : ℝ) • u)
    (hstep : ∀ j < t, Z (j + 1) = o.layerApply j M (fun q => Z j q + n j q)) {s : ℝ}
    (hs : 0 ≤ s) (hn : ∀ j < t, ∑ q, ‖n j q‖ ^ 2 ≤ s ^ 2) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∑ p, ((o.e p : ℚ) : ℝ) ^ 2 ≤ c ^ 2) :
    ⟪v, ∑ p, ((o.e p : ℚ) : ℝ) • Z t p⟫ - c * (t * (1 + 1 / ((t : ℝ) + 1)) ^ t * s) ≤
      o.valT t M u v := by
  have hdrop := reg_noise_drop o t hccp M hM u Z n h0 hstep hs hn
  have hval : o.valT t M u v =
      ⟪v, ∑ p, ((o.e p : ℚ) : ℝ) • agg o.cores o.fR (o.keyOps M) u t p⟫ := rfl
  have hsplit : ∑ p, ((o.e p : ℚ) : ℝ) • Z t p =
      ∑ p, ((o.e p : ℚ) : ℝ) • agg o.cores o.fR (o.keyOps M) u t p +
        ∑ p, ((o.e p : ℚ) : ℝ) • (Z t p - agg o.cores o.fR (o.keyOps M) u t p) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [smul_sub]
    abel
  rw [hsplit, inner_add_right, ← hval]
  set D : Fin o.r → E := fun p => Z t p - agg o.cores o.fR (o.keyOps M) u t p with hD
  have h1 : ⟪v, ∑ p, ((o.e p : ℚ) : ℝ) • D p⟫ ≤ ‖∑ p, ((o.e p : ℚ) : ℝ) • D p‖ := by
    calc ⟪v, ∑ p, ((o.e p : ℚ) : ℝ) • D p⟫ ≤ ‖v‖ * ‖∑ p, ((o.e p : ℚ) : ℝ) • D p‖ :=
          real_inner_le_norm _ _
      _ ≤ 1 * ‖∑ p, ((o.e p : ℚ) : ℝ) • D p‖ := mul_le_mul_of_nonneg_right hv (norm_nonneg _)
      _ = _ := one_mul _
  have h2 : ‖∑ p, ((o.e p : ℚ) : ℝ) • D p‖ ≤ ∑ p, |((o.e p : ℚ) : ℝ)| * ‖D p‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [norm_smul, Real.norm_eq_abs]
  have h3 : ∑ p, |((o.e p : ℚ) : ℝ)| * ‖D p‖ ≤
      √(∑ p, |((o.e p : ℚ) : ℝ)| ^ 2) * √(∑ p, ‖D p‖ ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have h4 : √(∑ p, |((o.e p : ℚ) : ℝ)| ^ 2) ≤ c := by
    rw [Real.sqrt_le_left hc0]
    simpa only [sq_abs] using hc
  have h5 : 0 ≤ √(∑ p, ‖D p‖ ^ 2) := Real.sqrt_nonneg _
  have h6 : √(∑ p, ‖D p‖ ^ 2) ≤ t * (1 + 1 / ((t : ℝ) + 1)) ^ t * s := hdrop
  have h7 : √(∑ p, |((o.e p : ℚ) : ℝ)| ^ 2) * √(∑ p, ‖D p‖ ^ 2) ≤
      c * (t * (1 + 1 / ((t : ℝ) + 1)) ^ t * s) :=
    mul_le_mul h4 h6 h5 hc0
  linarith

/-! ## 4. Concrete facts about the extraction -/

/-- `‖e‖² ≤ c(o)²` (`c(o) ≥ sqrtHi(‖e‖², 1) ≥ ‖e‖`). -/
theorem xv_sum_sq_le_cO (o : ObjRepT V d) :
    ∑ p, ((o.e p : ℚ) : ℝ) ^ 2 ≤ ((cO o : ℕ) : ℝ) ^ 2 := by
  have h : sqrtHi (∑ p, o.e p * o.e p) 1 ≤ ((cO o : ℕ) : ℚ) := by
    unfold cO
    refine le_trans ?_ (Nat.le_ceil _)
    unfold maxQ
    split_ifs with h1 h2 <;> linarith
  have hx : 0 ≤ ∑ p, o.e p * o.e p := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  obtain ⟨h0, -, -, hd⟩ := sqrt_bracket hx one_pos
  have hpos : 0 ≤ sqrtHi (∑ p, o.e p * o.e p) 1 := by linarith
  have hsq := (sqrt_bracket_sq hx one_pos).2
  have hq : ∑ p, o.e p * o.e p ≤ ((cO o : ℕ) : ℚ) ^ 2 := hsq.trans (pow_le_pow_left₀ hpos h 2)
  have hR : ((∑ p, o.e p * o.e p : ℚ) : ℝ) ≤ ((((cO o : ℕ) : ℚ) ^ 2 : ℚ) : ℝ) := by
    exact_mod_cast hq
  push_cast at hR
  simpa [sq] using hR

/-- The parameter arithmetic of `mkPrm` on plain rationals. -/
theorem xv_prm_arith {η c t r σ B lam τ : ℚ} (hη0 : 0 < η) (hη1 : η ≤ 1) (hc1 : 1 ≤ c)
    (ht : 0 ≤ t) (hr : 0 ≤ r) (hσ : σ = η / (24 * c * (t + 1) * (r + 1)))
    (hB : B = 18 * (c * c * (c * c))) (hl : lam = η * η / (64 * B))
    (hτ : τ = lam * (σ * σ) / 2 * (η * η) / (512 * B * (9 * (c * c + 1) + 1))) :
    0 < σ ∧ 0 < τ ∧ τ ≤ 1 ∧ τ * B ≤ η ^ 2 / 256 ∧ c * ((t + 1) * ((r + 1) * σ)) = η / 24 ∧
      0 ≤ lam * (σ * σ) / 2 := by
  have hD : (24 : ℚ) ≤ 24 * c * (t + 1) * (r + 1) := by
    have h1 : (1 : ℚ) ≤ c * (t + 1) := by nlinarith
    have h2 : (1 : ℚ) ≤ c * (t + 1) * (r + 1) := by nlinarith
    nlinarith
  have hσpos : 0 < σ := by rw [hσ]; exact div_pos hη0 (by linarith)
  have hσle : σ ≤ 1 := by
    rw [hσ, div_le_one (by linarith)]; linarith
  have hεpos : 0 < σ * σ := by positivity
  have hεle : σ * σ ≤ 1 := by nlinarith
  have hc4 : 1 ≤ c * c * (c * c) := by
    have h2 : 1 ≤ c * c := by nlinarith
    nlinarith
  have hBpos : 0 < B := by rw [hB]; positivity
  have hB18 : 18 ≤ B := by rw [hB]; linarith
  have hlpos : 0 < lam := by rw [hl]; positivity
  have hl1 : lam ≤ 1 := by
    rw [hl, div_le_one (by positivity)]; nlinarith
  have hG : (1 : ℚ) ≤ 9 * (c * c + 1) + 1 := by nlinarith
  have hηη : η * η ≤ 1 := by nlinarith
  have hηη0 : 0 ≤ η * η := mul_self_nonneg _
  have hle : lam * (σ * σ) ≤ 1 := by nlinarith
  have hL : lam * (σ * σ) / 2 * (η * η) ≤ η * η / 2 := by nlinarith
  refine ⟨hσpos, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hτ]; positivity
  · rw [hτ, div_le_one (by positivity)]
    have h1 : (1 : ℚ) ≤ 512 * B * (9 * (c * c + 1) + 1) := by nlinarith
    linarith
  · rw [hτ, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : lam * (σ * σ) / 2 * (η * η) * B * 256 ≤ η * η / 2 * B * 256 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL hBpos.le) (by norm_num)
    have h2 : η * η / 2 * B * 256 ≤ η ^ 2 * (512 * B * (9 * (c * c + 1) + 1)) := by
      have h3 : 0 ≤ η * η * B := mul_nonneg hηη0 hBpos.le
      nlinarith
    linarith
  · have hc0 : c ≠ 0 := ne_of_gt (by linarith)
    have ht1 : t + 1 ≠ 0 := ne_of_gt (by linarith)
    have hr1 : r + 1 ≠ 0 := ne_of_gt (by linarith)
    rw [hσ]
    field_simp
  · positivity

/-- The parameter facts used here (all from the definition `mkPrm`, via `xv_prm_arith`). -/
theorem xv_prm (o : ObjRepT V d) (t : ℕ) {η₀ : ℚ} (hη : 0 < η₀) :
    0 < (prmOf o t η₀).σ ∧ 0 < (prmOf o t η₀).τ ∧ (prmOf o t η₀).τ ≤ 1 ∧
      (prmOf o t η₀).τ * (prmOf o t η₀).B ≤ (prmOf o t η₀).η ^ 2 / 256 ∧
      (prmOf o t η₀).τa = (prmOf o t η₀).η / 16 ∧
      ((cO o : ℕ) : ℚ) * (((t : ℚ) + 1) * (((o.r : ℚ) + 1) * (prmOf o t η₀).σ)) =
        (prmOf o t η₀).η / 24 ∧
      0 ≤ (prmOf o t η₀).lam * (prmOf o t η₀).ε / 2 := by
  obtain ⟨hη0, -, hη1⟩ := prm_eta o t hη
  have hc1 : (1 : ℚ) ≤ ((cO o : ℕ) : ℚ) := by exact_mod_cast one_le_cO o
  have hσ : (prmOf o t η₀).σ = (prmOf o t η₀).η /
      (24 * ((cO o : ℕ) : ℚ) * ((t : ℚ) + 1) * ((o.r : ℚ) + 1)) := rfl
  have hε : (prmOf o t η₀).ε = (prmOf o t η₀).σ * (prmOf o t η₀).σ := rfl
  have hB : (prmOf o t η₀).B =
      18 * (((cO o : ℕ) : ℚ) * ((cO o : ℕ) : ℚ) * (((cO o : ℕ) : ℚ) * ((cO o : ℕ) : ℚ))) := rfl
  have hl : (prmOf o t η₀).lam =
      (prmOf o t η₀).η * (prmOf o t η₀).η / (64 * (prmOf o t η₀).B) := rfl
  have hτ : (prmOf o t η₀).τ = (prmOf o t η₀).lam * ((prmOf o t η₀).σ * (prmOf o t η₀).σ) / 2 *
      ((prmOf o t η₀).η * (prmOf o t η₀).η) /
      (512 * (prmOf o t η₀).B * (9 * (((cO o : ℕ) : ℚ) * ((cO o : ℕ) : ℚ) + 1) + 1)) := rfl
  have hτa : (prmOf o t η₀).τa = (prmOf o t η₀).η / 16 := rfl
  rw [hε]
  generalize (prmOf o t η₀).τ = τ at hτ ⊢
  generalize (prmOf o t η₀).lam = lam at hl hτ ⊢
  generalize (prmOf o t η₀).B = B at hB hl hτ ⊢
  generalize (prmOf o t η₀).σ = σ at hσ hτ ⊢
  generalize (prmOf o t η₀).τa = τa at hτa ⊢
  generalize (prmOf o t η₀).η = η at hη0 hη1 hσ hl hτ hτa ⊢
  generalize ((cO o : ℕ) : ℚ) = c at hc1 hσ hB hτ ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    xv_prm_arith hη0 hη1 hc1 (Nat.cast_nonneg t) (Nat.cast_nonneg o.r) hσ hB hl hτ
  exact ⟨h1, h2, h3, h4, hτa, h5, h6⟩

/-- **The first entry of a key is the entry itself** (distinct keys), and a contractive extracted
matrix survives certification: `mat κ_i = mEnt i`. -/
theorem xv_mat_key (o : ObjRepT V d) (hnd : (o.ent.map Prod.fst).Nodup) (t : ℕ) (P : LPrm)
    (Hf : Pt o t) (i : Fin o.ent.length) (hA : IsContrQ (mEnt o t P.σ (facs o t P Hf) i)) :
    (outRepAt o t P Hf).mat (o.ent.get i).1 = mEnt o t P.σ (facs o t P Hf) i := by
  have hent : (outRepAt o t P Hf).ent = (List.finRange o.ent.length).map
      (fun i => certEnt (o.ent.get i).1 (mEnt o t P.σ (facs o t P Hf) i)) := rfl
  have hfind : (outRepAt o t P Hf).ent.find? (fun e => decide (e.key = (o.ent.get i).1)) =
      some (certEnt (o.ent.get i).1 (mEnt o t P.σ (facs o t P Hf) i)) := by
    rw [hent]
    cases h : ((List.finRange o.ent.length).map
        (fun i => certEnt (o.ent.get i).1 (mEnt o t P.σ (facs o t P Hf) i))).find?
          (fun e => decide (e.key = (o.ent.get i).1)) with
    | none =>
      exfalso
      have hmem : certEnt (o.ent.get i).1 (mEnt o t P.σ (facs o t P Hf) i) ∈
          (List.finRange o.ent.length).map
            (fun i => certEnt (o.ent.get i).1 (mEnt o t P.σ (facs o t P Hf) i)) :=
        List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩
      have := List.find?_eq_none.1 h _ hmem
      simp at this
    | some e =>
      have hmem := List.mem_of_find?_eq_some h
      have hp := List.find?_some h
      obtain ⟨i', -, rfl⟩ := List.mem_map.1 hmem
      simp only [certEnt_key, decide_eq_true_eq] at hp
      have := ObjRepT.entry_inj o hnd hp
      subst this
      exact h
  unfold CPRepT.mat
  rw [hfind]
  exact certEnt_A_of_contr _ hA

/-- The noise of one aggregate is a single coordinate `s` (block `j`, offset `N + q`). -/
theorem xv_zvec_sub (o : ObjRepT V d) (t : ℕ) (s : ℚ)
    (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ) (j : Fin (t + 1)) (q : Fin o.r)
    (α : Fin (wdt o t)) :
    zvec o t s F j q α - zvec o t 0 F j q α =
      if α = finProdFinEquiv (j, finSumFinEquiv (Sum.inr (Fin.castSucc q))) then s else 0 := by
  obtain ⟨⟨b, k⟩, rfl⟩ := finProdFinEquiv.surjective α
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective k
  simp only [zvec, Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  by_cases hb : b = j
  · subst hb
    cases x with
    | inl k => simp
    | inr q' =>
      by_cases hq : (q' : ℕ) = q
      · have : q' = Fin.castSucc q := Fin.ext (by simp [hq])
        subst this
        simp
      · have : q' ≠ Fin.castSucc q := fun h => hq (by simp [h])
        simp [hq, this]
  · simp [hb]

/-- `‖n_j(q)‖² = s²`. -/
theorem xv_noise_sq (o : ObjRepT V d) (t : ℕ) (s : ℚ)
    (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ) (j : Fin (t + 1)) (q : Fin o.r) :
    ‖ratVec (zvec o t s F j q) - ratVec (zvec o t 0 F j q)‖ ^ 2 = ((s : ℚ) : ℝ) ^ 2 := by
  rw [xv_ratVec_sub, xv_norm_sq_ratVec]
  have e : ∀ α, (zvec o t s F j q - zvec o t 0 F j q) α * (zvec o t s F j q - zvec o t 0 F j q) α =
      if α = finProdFinEquiv (j, finSumFinEquiv (Sum.inr (Fin.castSucc q))) then s * s else 0 := by
    intro α
    rw [Pi.sub_apply, xv_zvec_sub]
    split_ifs <;> simp
  simp only [e, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  push_cast
  ring

/-- **`Val(H)` at `t+1` layers is the quadratic form of `H_t` at `V_tᵀe`.** -/
theorem xv_valR_succ (o : ObjRepT V d) (t' : ℕ) (H : PtR o (t' + 1)) :
    valR o (t' + 1) H = ((vmatR o t')ᵀ *ᵥ (fun p => ((o.e p : ℚ) : ℝ))) ⬝ᵥ
      (H (Fin.last t') *ᵥ ((vmatR o t')ᵀ *ᵥ (fun p => ((o.e p : ℚ) : ℝ)))) := by
  have hG : gR o (t' + 1) H (t' + 1) = vmatR o t' * H (Fin.last t') * (vmatR o t')ᵀ := by
    show (if h : t' < t' + 1 then _ else 0) = _
    refine (dif_pos (by omega : t' < t' + 1)).trans ?_
    ext p p'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul,
      mul_assoc]
    exact Finset.sum_comm
  have hv : valR o (t' + 1) H = (fun p => ((o.e p : ℚ) : ℝ)) ⬝ᵥ
      (gR o (t' + 1) H (t' + 1) *ᵥ (fun p => ((o.e p : ℚ) : ℝ))) := rfl
  rw [hv, hG, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]

/-- **The pivot-bracket loss** (learner.md Lemma 9: "`H̃_j := F_j^T F_j` satisfies
`(1−τ)H°_j ⪯ H̃_j`"): `‖w‖² ≥ (1−τ)·Val(H°)`. -/
theorem xv_wsq
    (H_zvec_yvec_gram : ∀ (o : ObjRepT V d) (t : ℕ) (s : ℚ)
      (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ),
      (∀ (j j' : Fin (t + 1)) (q q' : Fin o.r),
        ∑ α, zvec o t s F j q α * zvec o t s F j' q' α =
          if j = j' then
            (∑ k, zcoord o t F j k q * zcoord o t F j k q') + (if q = q' then s * s else 0) +
              (if (j : ℕ) = 0 then o.f q * o.f q' else 0)
          else 0) ∧
      (∀ (j j' : Fin t) (a b : Fin (nH o)),
        ∑ α, yvec o t F j a α * yvec o t F j' b α =
          if j = j' then ∑ k, F j k a * F j k b else 0) ∧
      (∀ (j : Fin t) (a : Fin (nH o)) (j' : Fin (t + 1)) (q : Fin o.r),
        ∑ α, yvec o t F j a α * zvec o t s F j' q α =
          if (j : ℕ) + 1 = j' then ∑ k, F j k a * zcoord o t F j' k q else 0) ∧
      (∀ q : Fin o.r, zvec o t 0 F 0 q = fun α => o.f q * uvec o t α) ∧
      (∀ (j : Fin t) (p : Fin o.r),
        zvec o t 0 F j.succ p = fun α => ∑ a, vmat o j p a * yvec o t F j a α))
    (H_facQ_bracket : ∀ {n : ℕ} {τ : ℚ} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
      (H : Matrix (Fin n) (Fin n) ℚ) (hH : QPSD (H.map (fun q : ℚ => (q : ℝ)))) (x : Fin n → ℝ),
      (1 - (τ : ℝ)) * (x ⬝ᵥ (H.map (fun q : ℚ => (q : ℝ)) *ᵥ x)) ≤
          ∑ k, (∑ a, (facQ τ H k a : ℝ) * x a) ^ 2 ∧
        ∑ k, (∑ a, (facQ τ H k a : ℝ) * x a) ^ 2 ≤ x ⬝ᵥ (H.map (fun q : ℚ => (q : ℝ)) *ᵥ x))
    (o : ObjRepT V d) (t : ℕ) {τ : ℚ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (Ho : Pt o t)
    (hQ : ∀ j, QPSD (ptR Ho j)) :
    (1 - (τ : ℝ)) * valR o t (ptR Ho) ≤
      ((∑ α, wvec o t (fun j => facQ τ (Ho j)) α * wvec o t (fun j => facQ τ (Ho j)) α : ℚ) :
        ℝ) := by
  rcases t with _ | t'
  · obtain ⟨hi, -⟩ := H_zvec_yvec_gram o 0 0 (fun j => facQ τ (Ho j))
    have hz : ∀ p p', ∑ α, zvec o 0 0 (fun j => facQ τ (Ho j)) (Fin.last 0) p α *
        zvec o 0 0 (fun j => facQ τ (Ho j)) (Fin.last 0) p' α = o.f p * o.f p' := by
      intro p p'
      rw [hi]
      simp [zcoord]
    have hX : ∑ α, wvec o 0 (fun j => facQ τ (Ho j)) α * wvec o 0 (fun j => facQ τ (Ho j)) α =
        ∑ p, ∑ p', o.e p * o.e p' * (o.f p * o.f p') := by
      unfold wvec
      rw [xv_gram_comb]
      simp only [hz]
    have hV : valR o 0 (ptR Ho) = ((∑ p, ∑ p', o.e p * o.e p' * (o.f p * o.f p') : ℚ) : ℝ) := by
      simp only [valR, gR]
      push_cast
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p' _ => ?_
      ring
    have hX0 : 0 ≤ ∑ α, wvec o 0 (fun j => facQ τ (Ho j)) α * wvec o 0 (fun j => facQ τ (Ho j)) α :=
      Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hXR : (0 : ℝ) ≤ ((∑ α, wvec o 0 (fun j => facQ τ (Ho j)) α *
        wvec o 0 (fun j => facQ τ (Ho j)) α : ℚ) : ℝ) := by exact_mod_cast hX0
    have hτR : (0 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ.le
    rw [hV, ← hX]
    nlinarith
  · obtain ⟨-, hii, -, -, hv⟩ := H_zvec_yvec_gram o (t' + 1) 0 (fun j => facQ τ (Ho j))
    have hw : ∀ α, wvec o (t' + 1) (fun j => facQ τ (Ho j)) α =
        ∑ a, (∑ p, o.e p * vmat o t' p a) *
          yvec o (t' + 1) (fun j => facQ τ (Ho j)) (Fin.last t') a α := by
      intro α
      unfold wvec
      rw [← Fin.succ_last]
      simp only [hv (Fin.last t'), Fin.val_last, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ => ?_
      ring
    have hX : ∑ α, wvec o (t' + 1) (fun j => facQ τ (Ho j)) α *
          wvec o (t' + 1) (fun j => facQ τ (Ho j)) α =
        ∑ k, (∑ a, facQ τ (Ho (Fin.last t')) k a * (∑ p, o.e p * vmat o t' p a)) ^ 2 := by
      simp only [hw]
      refine (xv_gram_comb _ _).trans (Eq.trans ?_ (xv_sq_sum (κ := Fin (nH o))
        (ι := Fin (nH o)) (fun a => ∑ p, o.e p * vmat o t' p a)
        (fun k a => facQ τ (Ho (Fin.last t')) k a)).symm)
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hii, if_pos rfl]
    have hcast : ((∑ k, (∑ a, facQ τ (Ho (Fin.last t')) k a *
          (∑ p, o.e p * vmat o t' p a)) ^ 2 : ℚ) : ℝ) =
        ∑ k, (∑ a, ((facQ τ (Ho (Fin.last t')) k a : ℚ) : ℝ) *
          ((∑ p, o.e p * vmat o t' p a : ℚ) : ℝ)) ^ 2 := by
      rw [Rat.cast_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Rat.cast_pow, Rat.cast_sum]
      congr 1
      exact Finset.sum_congr rfl fun a _ => Rat.cast_mul _ _
    have hxR : (vmatR o t')ᵀ *ᵥ (fun p => ((o.e p : ℚ) : ℝ)) =
        fun a => ((∑ p, o.e p * vmat o t' p a : ℚ) : ℝ) := by
      funext a
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, vmatR]
      push_cast
      exact Finset.sum_congr rfl fun p _ => mul_comm _ _
    have hfb := (H_facQ_bracket hτ hτ1 (Ho (Fin.last t')) (hQ (Fin.last t'))
      (fun a => ((∑ p, o.e p * vmat o t' p a : ℚ) : ℝ))).1
    rw [xv_valR_succ, hxR, hX, hcast]
    exact hfb

/-! ## 5. The assembly at a general parameter record -/

/-- **A17 at a general parameter record `P`**, from the parameter facts it uses. -/
theorem xv_main
    (H_zvec_yvec_gram : ∀ (o : ObjRepT V d) (t : ℕ) (s : ℚ)
      (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ),
      (∀ (j j' : Fin (t + 1)) (q q' : Fin o.r),
        ∑ α, zvec o t s F j q α * zvec o t s F j' q' α =
          if j = j' then
            (∑ k, zcoord o t F j k q * zcoord o t F j k q') + (if q = q' then s * s else 0) +
              (if (j : ℕ) = 0 then o.f q * o.f q' else 0)
          else 0) ∧
      (∀ (j j' : Fin t) (a b : Fin (nH o)),
        ∑ α, yvec o t F j a α * yvec o t F j' b α =
          if j = j' then ∑ k, F j k a * F j k b else 0) ∧
      (∀ (j : Fin t) (a : Fin (nH o)) (j' : Fin (t + 1)) (q : Fin o.r),
        ∑ α, yvec o t F j a α * zvec o t s F j' q α =
          if (j : ℕ) + 1 = j' then ∑ k, F j k a * zcoord o t F j' k q else 0) ∧
      (∀ q : Fin o.r, zvec o t 0 F 0 q = fun α => o.f q * uvec o t α) ∧
      (∀ (j : Fin t) (p : Fin o.r),
        zvec o t 0 F j.succ p = fun α => ∑ a, vmat o j p a * yvec o t F j a α))
    (H_mEnt_apply : ∀ (o : ObjRepT V d) (t : ℕ) {σ : ℚ} (hσ : σ ≠ 0)
      (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ) (i : Fin o.ent.length) (j : Fin (t + 1))
      (q : Fin o.r) (α : Fin (wdt o t)),
      ∑ β, mEnt o t σ F i α β * zvec o t σ F j q β =
        if h : (o.ent.get i).1.1 < t then
          (if (o.ent.get i).1.1 = (j : ℕ) then
            yvec o t F ⟨(o.ent.get i).1.1, h⟩ (finProdFinEquiv (i, q)) α else 0)
        else 0)
    (H_facQ_bracket : ∀ {n : ℕ} {τ : ℚ} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
      (H : Matrix (Fin n) (Fin n) ℚ) (hH : QPSD (H.map (fun q : ℚ => (q : ℝ)))) (x : Fin n → ℝ),
      (1 - (τ : ℝ)) * (x ⬝ᵥ (H.map (fun q : ℚ => (q : ℝ)) *ᵥ x)) ≤
          ∑ k, (∑ a, (facQ τ H k a : ℝ) * x a) ^ 2 ∧
        ∑ k, (∑ a, (facQ τ H k a : ℝ) * x a) ^ 2 ≤ x ⬝ᵥ (H.map (fun q : ℚ => (q : ℝ)) *ᵥ x))
    (o : ObjRepT V d) (hnd : (o.ent.map Prod.fst).Nodup) (t : ℕ) (hccp : o.LayerCCP t)
    (P : LPrm) (Hf : Pt o t) (hσ : 0 < P.σ) (hτ : 0 < P.τ) (hτ1 : P.τ ≤ 1) (hη : 0 < P.η)
    (hτB : P.τ * P.B ≤ P.η ^ 2 / 256) (hτa : P.τa = P.η / 16)
    (hcσ : ((cO o : ℕ) : ℚ) * (((t : ℚ) + 1) * (((o.r : ℚ) + 1) * P.σ)) = P.η / 24)
    (hQo : ∀ j, QPSD (ptR (hoPt o t P Hf) j))
    (hVB : valR o t (ptR (hoPt o t P Hf)) ≤ P.B) (hV0 : 0 ≤ valR o t (ptR (hoPt o t P Hf)))
    (hcontr : ∀ i, IsContrQ (mEnt o t P.σ (facs o t P Hf) i)) :
    Real.sqrt (valR o t (ptR (hoPt o t P Hf))) - (P.η : ℝ) / 4 ≤
      o.valT t (outRepAt o t P Hf).ops (ratVec (outRepAt o t P Hf).u)
        (ratVec (outRepAt o t P Hf).v) := by
  have hτa0 : 0 < P.τa := by rw [hτa]; positivity
  have hadm : (outRepAt o t P Hf).Admissible := outRepAt_admissible o t P hτa0 Hf
  obtain ⟨-, hii, -, hiv, hv⟩ := H_zvec_yvec_gram o t 0 (facs o t P Hf)
  -- the key-space data on `E = EuclideanSpace ℝ (Fin W)`
  let M : TKey V d → EuclideanSpace ℝ (Fin (wdt o t)) →L[ℝ] EuclideanSpace ℝ (Fin (wdt o t)) :=
    fun κ => ratOp ((outRepAt o t P Hf).mat κ)
  have hM : ∀ κ, ‖M κ‖ ≤ 1 := fun κ => (CPRepT.isContrQ_mat hadm κ).norm_le
  let w : Fin (wdt o t) → ℚ := wvec o t (facs o t P Hf)
  let X : ℚ := ∑ α, w α * w α
  let nw : ℚ := sqrtHi X P.τa
  let vq : Fin (wdt o t) → ℚ := fun α => w α / nw
  have hvn : ‖ratVec vq‖ ≤ 1 := norm_ratVec_le_one hadm.2.1
  -- the chains `Z_j` and the noise `n_j`
  let Zf : ℕ → Fin o.r → EuclideanSpace ℝ (Fin (wdt o t)) := fun j q =>
    if h : j < t + 1 then ratVec (zvec o t 0 (facs o t P Hf) ⟨j, h⟩ q) else 0
  let nf : ℕ → Fin o.r → EuclideanSpace ℝ (Fin (wdt o t)) := fun j q =>
    if h : j < t + 1 then ratVec (zvec o t P.σ (facs o t P Hf) ⟨j, h⟩ q) -
      ratVec (zvec o t 0 (facs o t P Hf) ⟨j, h⟩ q) else 0
  have hZn : ∀ (j : ℕ) (h : j < t + 1) (q : Fin o.r),
      Zf j q + nf j q = ratVec (zvec o t P.σ (facs o t P Hf) ⟨j, h⟩ q) := by
    intro j h q
    have e1 : Zf j q = ratVec (zvec o t 0 (facs o t P Hf) ⟨j, h⟩ q) := dif_pos h
    have e2 : nf j q = ratVec (zvec o t P.σ (facs o t P Hf) ⟨j, h⟩ q) -
        ratVec (zvec o t 0 (facs o t P Hf) ⟨j, h⟩ q) := dif_pos h
    rw [e1, e2]
    abel
  have h0 : ∀ q, Zf 0 q = ((o.f q : ℚ) : ℝ) • ratVec (uvec o t) := by
    intro q
    have e1 : Zf 0 q = ratVec (zvec o t 0 (facs o t P Hf) ⟨0, Nat.succ_pos t⟩ q) :=
      dif_pos (Nat.succ_pos t)
    have e0 : (⟨0, Nat.succ_pos t⟩ : Fin (t + 1)) = 0 := Fin.ext (by simp)
    rw [e1, e0, hiv q, xv_ratVec_smul]
  -- reindexing a sum over `Fin N` by `(i, q)`
  have hre : ∀ g : Fin (nH o) → EuclideanSpace ℝ (Fin (wdt o t)),
      ∑ a, g a = ∑ i, ∑ q, g (finProdFinEquiv (i, q)) := fun g =>
    (Equiv.sum_comp finProdFinEquiv g).symm.trans (Fintype.sum_prod_type _)
  have hstep : ∀ j < t, Zf (j + 1) = o.layerApply j M (fun q => Zf j q + nf j q) := by
    intro j hj
    funext p
    have e1 : Zf (j + 1) p =
        ratVec (zvec o t 0 (facs o t P Hf) (⟨j, hj⟩ : Fin t).succ p) := dif_pos (by omega)
    rw [e1, hv ⟨j, hj⟩ p, xv_ratVec_sum_smul, hre]
    simp only [ObjRepT.layerApply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun q _ => ?_
    rw [hZn j (by omega) q]
    have hvm : vmat o ((⟨j, hj⟩ : Fin t) : ℕ) p (finProdFinEquiv (i, q)) = coreQ o j i p q := by
      show coreQ o j (finProdFinEquiv (i, q)).divNat p (finProdFinEquiv (i, q)).modNat = _
      rw [xv_divNat, xv_modNat]
    rw [hvm]
    by_cases hti : (o.ent.get i).1.1 = j
    · have hcj : o.cores j i p q = (((o.ent.get i).2 p q : ℚ) : ℝ) := by
        simp only [ObjRepT.cores, if_pos hti, Matrix.map_apply]
      have hcq : coreQ o j i p q = (o.ent.get i).2 p q := by simp only [coreQ, if_pos hti]
      have hti' : (o.ent.get i).1.1 < t := hti ▸ hj
      have hMi : M (o.ent.get i).1 = ratOp (mEnt o t P.σ (facs o t P Hf) i) := by
        show ratOp ((outRepAt o t P Hf).mat (o.ent.get i).1) = _
        rw [xv_mat_key o hnd t P Hf i (hcontr i)]
        rfl
      rw [hcq, hcj, hMi, xv_ratOp_ratVec]
      congr 2
      funext α
      rw [H_mEnt_apply o t (ne_of_gt hσ) (facs o t P Hf) i ⟨j, by omega⟩ q α]
      split_ifs
      exact congrArg (fun jj : Fin t => yvec o t (facs o t P Hf) jj (finProdFinEquiv (i, q)) α)
        (Fin.ext hti.symm)
    · have hcj : o.cores j i p q = 0 := by
        simp only [ObjRepT.cores, if_neg hti, Matrix.zero_apply]
      have hcq : coreQ o j i p q = 0 := by simp only [coreQ, if_neg hti]
      rw [hcq, hcj]
      simp
  -- the noise is `σ` on one coordinate per aggregate
  have hσR : (0 : ℝ) ≤ (P.σ : ℝ) := by exact_mod_cast hσ.le
  have hn : ∀ j < t, ∑ q, ‖nf j q‖ ^ 2 ≤ ((P.σ : ℝ) * √(o.r : ℝ)) ^ 2 := by
    intro j hj
    have e : ∀ q, ‖nf j q‖ ^ 2 = ((P.σ : ℚ) : ℝ) ^ 2 := by
      intro q
      have e2 : nf j q = ratVec (zvec o t P.σ (facs o t P Hf) ⟨j, by omega⟩ q) -
          ratVec (zvec o t 0 (facs o t P Hf) ⟨j, by omega⟩ q) := dif_pos (by omega)
      rw [e2, xv_noise_sq]
    rw [Finset.sum_congr rfl fun q _ => e q, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact le_of_eq (mul_comm _ _)
  have key := xv_valT_ge o t hccp M hM (ratVec (uvec o t)) (ratVec vq) hvn Zf nf h0 hstep
    (mul_nonneg hσR (Real.sqrt_nonneg _)) hn (Nat.cast_nonneg (cO o)) (xv_sum_sq_le_cO o)
  -- the readout
  have hZt : ∀ p, Zf t p = ratVec (zvec o t 0 (facs o t P Hf) (Fin.last t) p) := fun p =>
    dif_pos (Nat.lt_succ_self t)
  have hw : ∑ p, ((o.e p : ℚ) : ℝ) • Zf t p = ratVec w := by
    have e : ratVec w = ∑ p, ((o.e p : ℚ) : ℝ) •
        ratVec (zvec o t 0 (facs o t P Hf) (Fin.last t) p) := xv_ratVec_sum_smul _ _
    rw [e]
    exact Finset.sum_congr rfl fun p _ => by rw [hZt p]
  have hinner : ⟪ratVec vq, ∑ p, ((o.e p : ℚ) : ℝ) • Zf t p⟫ = ((X / nw : ℚ) : ℝ) := by
    rw [hw, inner_ratVec]
    congr 1
    show ∑ α, w α / nw * w α = X / nw
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun α _ => by ring
  -- `‖w‖²/N_w ≥ ‖w‖ − τa`
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  obtain ⟨hlo0, hlo, hhi, hdiff⟩ := sqrt_bracket hX0 hτa0
  have hnw : nw = sqrtLo X P.τa + P.τa := by
    show sqrtHi X P.τa = _
    linarith
  have hnwle : ((nw : ℚ) : ℝ) ≤ √((X : ℚ) : ℝ) + (P.τa : ℝ) := by
    rw [hnw, Rat.cast_add]
    linarith
  have hnwpos : (0 : ℝ) < ((nw : ℚ) : ℝ) := by
    have : (0 : ℚ) < nw := by rw [hnw]; linarith
    exact_mod_cast this
  have hXR0 : (0 : ℝ) ≤ ((X : ℚ) : ℝ) := by exact_mod_cast hX0
  have hlow : √((X : ℚ) : ℝ) - (P.τa : ℝ) ≤ ((X / nw : ℚ) : ℝ) := by
    rw [Rat.cast_div, le_div_iff₀ hnwpos]
    have hsq : √((X : ℚ) : ℝ) ^ 2 = ((X : ℚ) : ℝ) := Real.sq_sqrt hXR0
    by_cases hcase : √((X : ℚ) : ℝ) - (P.τa : ℝ) ≤ 0
    · nlinarith
    · rw [not_le] at hcase
      nlinarith [mul_le_mul_of_nonneg_left hnwle hcase.le, sq_nonneg (P.τa : ℝ)]
  -- the pivot brackets: `‖w‖² ≥ (1−τ)Val(H°)`, and `√((1−τ)V) ≥ √V − η/16`
  have hwsq : (1 - (P.τ : ℝ)) * valR o t (ptR (hoPt o t P Hf)) ≤ ((X : ℚ) : ℝ) :=
    xv_wsq H_zvec_yvec_gram H_facQ_bracket o t hτ hτ1 (hoPt o t P Hf) hQo
  have hτR : (0 : ℝ) < (P.τ : ℝ) := by exact_mod_cast hτ
  have hτR1 : (P.τ : ℝ) ≤ 1 := by exact_mod_cast hτ1
  have hηR : (0 : ℝ) < (P.η : ℝ) := by exact_mod_cast hη
  have hA0 : 0 ≤ (1 - (P.τ : ℝ)) * valR o t (ptR (hoPt o t P Hf)) :=
    mul_nonneg (by linarith) hV0
  have hB0 : 0 ≤ (P.τ : ℝ) * valR o t (ptR (hoPt o t P Hf)) := mul_nonneg hτR.le hV0
  have hs1 : √((1 - (P.τ : ℝ)) * valR o t (ptR (hoPt o t P Hf))) ≤ √((X : ℚ) : ℝ) :=
    Real.sqrt_le_sqrt hwsq
  have hs2 : √(valR o t (ptR (hoPt o t P Hf))) ≤
      √((1 - (P.τ : ℝ)) * valR o t (ptR (hoPt o t P Hf))) +
        √((P.τ : ℝ) * valR o t (ptR (hoPt o t P Hf))) := by
    rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt hA0, Real.sq_sqrt hB0]
    have := mul_nonneg (Real.sqrt_nonneg ((1 - (P.τ : ℝ)) * valR o t (ptR (hoPt o t P Hf))))
      (Real.sqrt_nonneg ((P.τ : ℝ) * valR o t (ptR (hoPt o t P Hf))))
    nlinarith
  have hs3 : √((P.τ : ℝ) * valR o t (ptR (hoPt o t P Hf))) ≤ (P.η : ℝ) / 16 := by
    rw [Real.sqrt_le_left (by positivity)]
    have h1 : (P.τ : ℝ) * valR o t (ptR (hoPt o t P Hf)) ≤ (P.τ : ℝ) * (P.B : ℝ) :=
      mul_le_mul_of_nonneg_left hVB hτR.le
    have h2 : ((P.τ * P.B : ℚ) : ℝ) ≤ ((P.η ^ 2 / 256 : ℚ) : ℝ) := by exact_mod_cast hτB
    push_cast at h2
    nlinarith
  -- the noise term: `c·t·θ^t·σ√r ≤ η/8`
  have hnoise : ((cO o : ℕ) : ℝ) * ((t : ℝ) * (1 + 1 / ((t : ℝ) + 1)) ^ t *
      ((P.σ : ℝ) * √(o.r : ℝ))) ≤ (P.η : ℝ) / 8 := by
    have hθ := theta_pow_le_three t
    have hθ0 : 0 ≤ (1 + 1 / ((t : ℝ) + 1)) ^ t := by positivity
    have hr : √(o.r : ℝ) ≤ (o.r : ℝ) + 1 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    have hcR : (0 : ℝ) ≤ ((cO o : ℕ) : ℝ) := Nat.cast_nonneg _
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg _
    have hA : (t : ℝ) * (1 + 1 / ((t : ℝ) + 1)) ^ t ≤ ((t : ℝ) + 1) * 3 := by
      nlinarith [mul_le_mul_of_nonneg_left hθ ht0]
    have hB : (P.σ : ℝ) * √(o.r : ℝ) ≤ (P.σ : ℝ) * ((o.r : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hr hσR
    have hAB : (t : ℝ) * (1 + 1 / ((t : ℝ) + 1)) ^ t * ((P.σ : ℝ) * √(o.r : ℝ)) ≤
        ((t : ℝ) + 1) * 3 * ((P.σ : ℝ) * ((o.r : ℝ) + 1)) :=
      mul_le_mul hA hB (mul_nonneg hσR (Real.sqrt_nonneg _)) (by positivity)
    have hcs : ((cO o : ℕ) : ℝ) * (((t : ℝ) + 1) * (((o.r : ℝ) + 1) * (P.σ : ℝ))) =
        (P.η : ℝ) / 24 := by
      have := congrArg (fun q : ℚ => (q : ℝ)) hcσ
      push_cast at this
      exact this
    calc ((cO o : ℕ) : ℝ) * ((t : ℝ) * (1 + 1 / ((t : ℝ) + 1)) ^ t * ((P.σ : ℝ) * √(o.r : ℝ)))
        ≤ ((cO o : ℕ) : ℝ) * (((t : ℝ) + 1) * 3 * ((P.σ : ℝ) * ((o.r : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hAB hcR
      _ = 3 * (((cO o : ℕ) : ℝ) * (((t : ℝ) + 1) * (((o.r : ℝ) + 1) * (P.σ : ℝ)))) := by ring
      _ = (P.η : ℝ) / 8 := by rw [hcs]; ring
  have hτaR : (P.τa : ℝ) = (P.η : ℝ) / 16 := by rw [hτa]; push_cast; ring
  have hfin : Real.sqrt (valR o t (ptR (hoPt o t P Hf))) - (P.η : ℝ) / 4 ≤
      o.valT t M (ratVec (uvec o t)) (ratVec vq) := by
    rw [hinner] at key
    linarith
  exact hfin

/-! ## 6. The node -/

/-- **[PROVED] A17 `extract_value`** as the implication from the `may_assume` nodes A5, A13a, A14,
A15, A17a, A17b, A17c (each hypothesis verbatim the frozen statement in `LOPercNodes.lean`;
A16 is the proved `reg_noise_drop`).  Conclusion verbatim `LOPercNodes.lean:246`. -/
theorem extract_value_proof
    (H_valR_le_B : ∀ (o : ObjRepT V d) (hnd : (o.ent.map Prod.fst).Nodup) (t : ℕ)
      (hccp : o.LayerCCP t) {η₀ : ℚ} (hη : 0 < η₀) (H : PtR o t)
      (hF : RegFeas o t (prmOf o t η₀).ε 0 H), valR o t H ≤ (prmOf o t η₀).B)
    (H_valR_nonneg : ∀ (o : ObjRepT V d) (t : ℕ) (H : PtR o t) (hH : ∀ j, QPSD (H j)),
      0 ≤ valR o t H)
    (H_mix_slack : ∀ (o : ObjRepT V d) (t : ℕ) {η₀ : ℚ} (hη : 0 < η₀) (Hf : Pt o t)
      (hF : RegFeas o t (prmOf o t η₀).ε 0 (ptR Hf)),
      (∀ j x, ((prmOf o t η₀).lam * (prmOf o t η₀).ε / 2 : ℚ) * (x ⬝ᵥ x) ≤
          x ⬝ᵥ (ptR (hoPt o t (prmOf o t η₀) Hf) j *ᵥ x)) ∧
        (∀ j i x, ((prmOf o t η₀).lam * (prmOf o t η₀).ε / 2 : ℚ) * (x ⬝ᵥ x) ≤
          x ⬝ᵥ (sR o t (prmOf o t η₀).ε (ptR (hoPt o t (prmOf o t η₀) Hf)) j i *ᵥ x)) ∧
        (1 - ((prmOf o t η₀).lam : ℝ)) * valR o t (ptR Hf) ≤
          valR o t (ptR (hoPt o t (prmOf o t η₀) Hf)))
    (H_extract_contr : ∀ (o : ObjRepT V d) (hnd : (o.ent.map Prod.fst).Nodup) (t : ℕ)
      (hccp : o.LayerCCP t) {η₀ : ℚ} (hη : 0 < η₀) (Hf : Pt o t)
      (hF : RegFeas o t (prmOf o t η₀).ε 0 (ptR Hf)) (i : Fin o.ent.length),
      IsContrQ (mEnt o t (prmOf o t η₀).σ (facs o t (prmOf o t η₀) Hf) i))
    (H_facQ_bracket : ∀ {n : ℕ} {τ : ℚ} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
      (H : Matrix (Fin n) (Fin n) ℚ) (hH : QPSD (H.map (fun q : ℚ => (q : ℝ)))) (x : Fin n → ℝ),
      (1 - (τ : ℝ)) * (x ⬝ᵥ (H.map (fun q : ℚ => (q : ℝ)) *ᵥ x)) ≤
          ∑ k, (∑ a, (facQ τ H k a : ℝ) * x a) ^ 2 ∧
        ∑ k, (∑ a, (facQ τ H k a : ℝ) * x a) ^ 2 ≤ x ⬝ᵥ (H.map (fun q : ℚ => (q : ℝ)) *ᵥ x))
    (H_zvec_yvec_gram : ∀ (o : ObjRepT V d) (t : ℕ) (s : ℚ)
      (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ),
      (∀ (j j' : Fin (t + 1)) (q q' : Fin o.r),
        ∑ α, zvec o t s F j q α * zvec o t s F j' q' α =
          if j = j' then
            (∑ k, zcoord o t F j k q * zcoord o t F j k q') + (if q = q' then s * s else 0) +
              (if (j : ℕ) = 0 then o.f q * o.f q' else 0)
          else 0) ∧
      (∀ (j j' : Fin t) (a b : Fin (nH o)),
        ∑ α, yvec o t F j a α * yvec o t F j' b α =
          if j = j' then ∑ k, F j k a * F j k b else 0) ∧
      (∀ (j : Fin t) (a : Fin (nH o)) (j' : Fin (t + 1)) (q : Fin o.r),
        ∑ α, yvec o t F j a α * zvec o t s F j' q α =
          if (j : ℕ) + 1 = j' then ∑ k, F j k a * zcoord o t F j' k q else 0) ∧
      (∀ q : Fin o.r, zvec o t 0 F 0 q = fun α => o.f q * uvec o t α) ∧
      (∀ (j : Fin t) (p : Fin o.r),
        zvec o t 0 F j.succ p = fun α => ∑ a, vmat o j p a * yvec o t F j a α))
    (H_mEnt_apply : ∀ (o : ObjRepT V d) (t : ℕ) {σ : ℚ} (hσ : σ ≠ 0)
      (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ) (i : Fin o.ent.length) (j : Fin (t + 1))
      (q : Fin o.r) (α : Fin (wdt o t)),
      ∑ β, mEnt o t σ F i α β * zvec o t σ F j q β =
        if h : (o.ent.get i).1.1 < t then
          (if (o.ent.get i).1.1 = (j : ℕ) then
            yvec o t F ⟨(o.ent.get i).1.1, h⟩ (finProdFinEquiv (i, q)) α else 0)
        else 0)
    (o : ObjRepT V d) (hnd : (o.ent.map Prod.fst).Nodup) (t : ℕ)
    (hccp : o.LayerCCP t) {η₀ : ℚ} (hη : 0 < η₀) (Hf : Pt o t)
    (hF : RegFeas o t (prmOf o t η₀).ε 0 (ptR Hf)) :
    Real.sqrt (valR o t (ptR (hoPt o t (prmOf o t η₀) Hf))) - ((prmOf o t η₀).η : ℝ) / 4 ≤
      o.valT t (outRepAt o t (prmOf o t η₀) Hf).ops (ratVec (outRepAt o t (prmOf o t η₀) Hf).u)
        (ratVec (outRepAt o t (prmOf o t η₀) Hf).v) := by
  obtain ⟨hσ, hτ, hτ1, hτB, hτa, hcσ, hslack⟩ := xv_prm o t hη
  obtain ⟨hη0, -, -⟩ := prm_eta o t hη
  obtain ⟨hm1, hm2, -⟩ := H_mix_slack o t hη Hf hF
  have hdot : ∀ {n : ℕ} (x : Fin n → ℝ), 0 ≤ x ⬝ᵥ x := fun x =>
    Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have hsl : (0 : ℝ) ≤ (((prmOf o t η₀).lam * (prmOf o t η₀).ε / 2 : ℚ) : ℝ) := by
    exact_mod_cast hslack
  have hQo : ∀ j, QPSD (ptR (hoPt o t (prmOf o t η₀) Hf) j) := fun j x => by
    have h1 := hm1 j x
    have h2 := mul_nonneg hsl (hdot x)
    linarith
  have hQs : ∀ j i, QPSD (sR o t (prmOf o t η₀).ε (ptR (hoPt o t (prmOf o t η₀) Hf)) j i) :=
    fun j i x => by
      have h1 := hm2 j i x
      have h2 := mul_nonneg hsl (hdot x)
      linarith
  have hV0 : 0 ≤ valR o t (ptR (hoPt o t (prmOf o t η₀) Hf)) := H_valR_nonneg o t _ hQo
  have hVB : valR o t (ptR (hoPt o t (prmOf o t η₀) Hf)) ≤ (prmOf o t η₀).B :=
    H_valR_le_B o hnd t hccp hη _ ⟨hQo, hQs, hV0⟩
  exact xv_main H_zvec_yvec_gram H_mEnt_apply H_facQ_bracket o hnd t hccp (prmOf o t η₀) Hf hσ
    hτ hτ1 hη0 hτB hτa hcσ hQo hVB hV0 (fun i => H_extract_contr o hnd t hccp hη Hf hF i)

/-- **[PROVED] A17** under the frozen name (same statement as `extract_value_proof`). -/
theorem extract_value
    (H_valR_le_B : ∀ (o : ObjRepT V d) (hnd : (o.ent.map Prod.fst).Nodup) (t : ℕ)
      (hccp : o.LayerCCP t) {η₀ : ℚ} (hη : 0 < η₀) (H : PtR o t)
      (hF : RegFeas o t (prmOf o t η₀).ε 0 H), valR o t H ≤ (prmOf o t η₀).B)
    (H_valR_nonneg : ∀ (o : ObjRepT V d) (t : ℕ) (H : PtR o t) (hH : ∀ j, QPSD (H j)),
      0 ≤ valR o t H)
    (H_mix_slack : ∀ (o : ObjRepT V d) (t : ℕ) {η₀ : ℚ} (hη : 0 < η₀) (Hf : Pt o t)
      (hF : RegFeas o t (prmOf o t η₀).ε 0 (ptR Hf)),
      (∀ j x, ((prmOf o t η₀).lam * (prmOf o t η₀).ε / 2 : ℚ) * (x ⬝ᵥ x) ≤
          x ⬝ᵥ (ptR (hoPt o t (prmOf o t η₀) Hf) j *ᵥ x)) ∧
        (∀ j i x, ((prmOf o t η₀).lam * (prmOf o t η₀).ε / 2 : ℚ) * (x ⬝ᵥ x) ≤
          x ⬝ᵥ (sR o t (prmOf o t η₀).ε (ptR (hoPt o t (prmOf o t η₀) Hf)) j i *ᵥ x)) ∧
        (1 - ((prmOf o t η₀).lam : ℝ)) * valR o t (ptR Hf) ≤
          valR o t (ptR (hoPt o t (prmOf o t η₀) Hf)))
    (H_extract_contr : ∀ (o : ObjRepT V d) (hnd : (o.ent.map Prod.fst).Nodup) (t : ℕ)
      (hccp : o.LayerCCP t) {η₀ : ℚ} (hη : 0 < η₀) (Hf : Pt o t)
      (hF : RegFeas o t (prmOf o t η₀).ε 0 (ptR Hf)) (i : Fin o.ent.length),
      IsContrQ (mEnt o t (prmOf o t η₀).σ (facs o t (prmOf o t η₀) Hf) i))
    (H_facQ_bracket : ∀ {n : ℕ} {τ : ℚ} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
      (H : Matrix (Fin n) (Fin n) ℚ) (hH : QPSD (H.map (fun q : ℚ => (q : ℝ)))) (x : Fin n → ℝ),
      (1 - (τ : ℝ)) * (x ⬝ᵥ (H.map (fun q : ℚ => (q : ℝ)) *ᵥ x)) ≤
          ∑ k, (∑ a, (facQ τ H k a : ℝ) * x a) ^ 2 ∧
        ∑ k, (∑ a, (facQ τ H k a : ℝ) * x a) ^ 2 ≤ x ⬝ᵥ (H.map (fun q : ℚ => (q : ℝ)) *ᵥ x))
    (H_zvec_yvec_gram : ∀ (o : ObjRepT V d) (t : ℕ) (s : ℚ)
      (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ),
      (∀ (j j' : Fin (t + 1)) (q q' : Fin o.r),
        ∑ α, zvec o t s F j q α * zvec o t s F j' q' α =
          if j = j' then
            (∑ k, zcoord o t F j k q * zcoord o t F j k q') + (if q = q' then s * s else 0) +
              (if (j : ℕ) = 0 then o.f q * o.f q' else 0)
          else 0) ∧
      (∀ (j j' : Fin t) (a b : Fin (nH o)),
        ∑ α, yvec o t F j a α * yvec o t F j' b α =
          if j = j' then ∑ k, F j k a * F j k b else 0) ∧
      (∀ (j : Fin t) (a : Fin (nH o)) (j' : Fin (t + 1)) (q : Fin o.r),
        ∑ α, yvec o t F j a α * zvec o t s F j' q α =
          if (j : ℕ) + 1 = j' then ∑ k, F j k a * zcoord o t F j' k q else 0) ∧
      (∀ q : Fin o.r, zvec o t 0 F 0 q = fun α => o.f q * uvec o t α) ∧
      (∀ (j : Fin t) (p : Fin o.r),
        zvec o t 0 F j.succ p = fun α => ∑ a, vmat o j p a * yvec o t F j a α))
    (H_mEnt_apply : ∀ (o : ObjRepT V d) (t : ℕ) {σ : ℚ} (hσ : σ ≠ 0)
      (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ) (i : Fin o.ent.length) (j : Fin (t + 1))
      (q : Fin o.r) (α : Fin (wdt o t)),
      ∑ β, mEnt o t σ F i α β * zvec o t σ F j q β =
        if h : (o.ent.get i).1.1 < t then
          (if (o.ent.get i).1.1 = (j : ℕ) then
            yvec o t F ⟨(o.ent.get i).1.1, h⟩ (finProdFinEquiv (i, q)) α else 0)
        else 0)
    (o : ObjRepT V d) (hnd : (o.ent.map Prod.fst).Nodup) (t : ℕ)
    (hccp : o.LayerCCP t) {η₀ : ℚ} (hη : 0 < η₀) (Hf : Pt o t)
    (hF : RegFeas o t (prmOf o t η₀).ε 0 (ptR Hf)) :
    Real.sqrt (valR o t (ptR (hoPt o t (prmOf o t η₀) Hf))) - ((prmOf o t η₀).η : ℝ) / 4 ≤
      o.valT t (outRepAt o t (prmOf o t η₀) Hf).ops (ratVec (outRepAt o t (prmOf o t η₀) Hf).u)
        (ratVec (outRepAt o t (prmOf o t η₀) Hf).v) :=
  extract_value_proof H_valR_le_B H_valR_nonneg H_mix_slack H_extract_contr H_facQ_bracket
    H_zvec_yvec_gram H_mEnt_apply o hnd t hccp hη Hf hF

end Obj

end CritFPTAS.LOPerc.N
