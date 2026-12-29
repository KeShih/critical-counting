import CritFPTAS.AHM1Gen
import CritFPTAS.AHReadTable

/-!
# APPROXHYP M1, node V8T = V-ASM: the proof of `v_asm_at` (round 2; not frozen; everything proved)

Design: `formalization/reports/APPROXHYP-design.md` §2.6 (V-ASM), §6.7 (the five-step plan),
§6.7.2 (handoff), §6.7.3 (this round).  Sources: `proof/pivots.md:104–123`,
`proof/interpolation.md:24–29`, `reports/V4-interpolation.md` F2.

`v_asm_core` is `AHV8.v_asm_at` with `δ = cZ/4`, with its hypotheses (I2), (V9) (through
`AHVasm.mask_step`) and (V6) at the window `R` written out, and with the conclusion `V8StmtAt R`
written out (`coefFn` and `degBox` expanded; `vaDegBox` is `degBox` verbatim).  `AHV8` cannot be
imported here (it imports this file), so the frozen definitions are restated by their bodies; the
proof of `v_asm_at` in `AHV8` is the one-line application, which Lean accepts up to unfolding.

The proof instantiates `AHM1Gen.asm_abstract` on the live augmented space
`Ω = Word d t × (Fin t → Fin m)` with the weights `augMu` (`AHVasm`), the mask `M = maskV`, the
scalar `u = c_* U` and the coefficients `cc ω a b e = [ζ^a x^b w^e] 𝒞_R(w, ρ)`, on a box `N` that
contains all total degrees and the degree bound `⌊C_d L⌋`:
* (I2) at the prover's damping: `norm_evalC2_Hpoly_antitone` and `va_evalC2_Hpoly_eq` (from `v3_id`:
  `H(x,w) = c_* U 𝒞(1,x,w)`, by `MvPolynomial.comp_aeval_apply`);
* the (V6) envelope: on a live path with `M_T = 1`, `𝒴 ≤ T` (`biasCharge_le_maskSum`), and
  `U e^{C_δ(1+R_t)} ≤ e^{C_δ}` (`va_dampU_env`: `dampU_bounds`, `bareClose_mono`, `bexp ≥ 2|C_δ|`);
  so `|c_* U 𝒞| ≤ G = c_* e^{C_δ} e^{δT} Φ e^{δZ}`;
* `‖G‖²_{L²} ≤ B₃²` by `Φ² e^{2δZ} ≤ 1 + Φ^16 + e^{cZ Z}` (`va_young16`, with `4δ = cZ`; this
  elementary inequality replaces the Hölder step of the handoff) and the two (V6) moments;
* the constants: `asm_consts`.
Then `UA = c_* U Σ_{abe} cc` on live paths (`va_UA_eq_box`, from `Hpoly_eval_one_one`), so on live
histories `UA − Σ γ coefFn = (1 − M_T) UA + Ψ^let(F)` with `F` the masked augmented error;
`mask_step` bounds the first term by `s/4`, conditional Jensen (`levelNormSq_condAvg_le`) and
`asm_abstract` bound the second by `3s/4`.
-/

open Finset MvPolynomial

namespace CritFPTAS.AH

section Damp

variable {V : Type*} [DecidableEq V] {d : ℕ}

open Classical in
/-- `cumSum` is monotone in the summand. -/
theorem va_cumSum_le_cumSum (live : LiveP d) {a b : Fn d} (hab : ∀ t w, a t w ≤ b t w) :
    ∀ (t : ℕ) (w : Word d t), cumSum live a t w ≤ cumSum live b t w
  | 0, _ => le_rfl
  | t + 1, w => by
    simp only [cumSum]
    refine add_le_add (va_cumSum_le_cumSum live hab t _) ?_
    split_ifs
    · exact hab _ _
    · exact le_rfl

/-- The damping charge `R_t` is monotone in the flag radius (`bareClose_mono`). -/
theorem va_dampCharge_mono (P : DirectedProblem V d) {Dp : V → ℝ} {rf rb : ℕ} (h : rf ≤ rb)
    (t : ℕ) (w : Word d t) : P.dampCharge Dp rf t w ≤ P.dampCharge Dp rb t w := by
  unfold DirectedProblem.dampCharge
  refine va_cumSum_le_cumSum _ (fun t w => ?_) t w
  refine add_le_add le_rfl ?_
  unfold DirectedProblem.bareCloseInd
  by_cases h1 : P.bareClose (rf + 1) w
  · rw [if_pos h1, if_pos (bareClose_mono P (by omega) h1)]
  · rw [if_neg h1]
    split_ifs <;> norm_num

/-- **`U` absorbs the (V6) envelope** (`pivots.md:57`, "`R_t` includes sufficiently large fixed
short-failure flags"; `interpolation.md:5`): on a live path, with flag radius `r_f ≤ rb` and
`bexp ≥ 2|C_δ|`, `U · e^{C_δ(1 + R_t)} ≤ e^{C_δ}` (`dampU_bounds`: `U ≤ e^{-bexp R_t/2}`). -/
theorem va_dampU_env (P : DirectedProblem V d) {Dp : V → ℝ} (hDp : ∀ v, 0 ≤ Dp v ∧ Dp v ≤ 1)
    {rf rb bexp : ℕ} (hr : rf ≤ rb) {Cδ : ℝ} (hb : 2 * |Cδ| ≤ (bexp : ℝ)) {t : ℕ} (w : Word d t)
    (hw : P.live w) :
    P.dampU Dp rb bexp t w * Real.exp (Cδ * (1 + P.dampCharge Dp rf t w)) ≤ Real.exp Cδ := by
  obtain ⟨-, hU⟩ := P.dampU_bounds Dp hDp rb bexp w hw
  have hR := va_dampCharge_mono P (Dp := Dp) hr t w
  have hR0 : 0 ≤ P.dampCharge Dp rf t w :=
    sdl_cumSum_nonneg _ _ (P.sdl_charge_nonneg Dp (fun v => (hDp v).1) rf) t w
  set Rf := P.dampCharge Dp rf t w
  set Rb := P.dampCharge Dp rb t w
  have h1 : Cδ * Rf ≤ |Cδ| * Rf := mul_le_mul_of_nonneg_right (le_abs_self _) hR0
  have h2 : |Cδ| * Rf ≤ |Cδ| * Rb := mul_le_mul_of_nonneg_left hR (abs_nonneg _)
  have h3 : |Cδ| * Rb ≤ ((bexp : ℝ) / 2) * Rb :=
    mul_le_mul_of_nonneg_right (by linarith) (hR0.trans hR)
  calc P.dampU Dp rb bexp t w * Real.exp (Cδ * (1 + Rf))
      ≤ Real.exp (-(bexp : ℝ) * Rb / 2) * Real.exp (Cδ * (1 + Rf)) :=
        mul_le_mul_of_nonneg_right hU (Real.exp_pos _).le
    _ = Real.exp (-(bexp : ℝ) * Rb / 2 + Cδ * (1 + Rf)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp Cδ := by
        apply Real.exp_le_exp.2
        have e : -(bexp : ℝ) * Rb / 2 + Cδ * (1 + Rf) = Cδ + Cδ * Rf - ((bexp : ℝ) / 2) * Rb := by
          ring
        rw [e]
        linarith

end Damp

/-- `Φ² e^{2a} ≤ 1 + Φ^16 + e^{4a}` (AM–GM twice; with `a = δZ`, `4δ = cZ` this is
the moment step of V-ASM, in place of Hölder `(8, 8/7)`). -/
theorem va_young16 {Φ a : ℝ} :
    Φ ^ 2 * Real.exp (2 * a) ≤ 1 + Φ ^ 16 + Real.exp (4 * a) := by
  have e4 : Real.exp (4 * a) = Real.exp (2 * a) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h1 : 2 * (Φ ^ 2 * Real.exp (2 * a)) ≤ Φ ^ 4 + Real.exp (4 * a) := by
    rw [e4]
    nlinarith [sq_nonneg (Φ ^ 2 - Real.exp (2 * a))]
  have h2 : Φ ^ 4 ≤ 1 + Φ ^ 16 := by
    have hp : 0 ≤ Φ ^ 4 := by positivity
    have e : Φ ^ 16 = (Φ ^ 4) ^ 4 := by ring
    rw [e]
    nlinarith [sq_nonneg ((Φ ^ 4) ^ 2 - 1 / 2), sq_nonneg (Φ ^ 4 - 1 / 2)]
  have h3 : 0 ≤ Φ ^ 2 * Real.exp (2 * a) := by positivity
  have h4 : 0 ≤ Real.exp (4 * a) := (Real.exp_pos _).le
  linarith

section Ident

variable {V : Type*} [DecidableEq V] {d m : ℕ}

/-- Complex evaluation at real points is the real evaluation (a copy of `AHV8.evalC2_ofReal`,
which cannot be imported here). -/
theorem va_evalC2_ofReal (x y : ℝ) (p : MvPolynomial (Fin 2) ℝ) :
    evalC2 (x : ℂ) (y : ℂ) p = ((MvPolynomial.eval ![x, y] p : ℝ) : ℂ) := by
  unfold evalC2
  rw [aeval_eq_eval₂Hom, coe_eval₂Hom]
  have h := eval₂_comp_left (Complex.ofRealHom) (RingHom.id ℝ) ![x, y] p
  simp only [RingHom.comp_id] at h
  have e1 : ((MvPolynomial.eval ![x, y] p : ℝ) : ℂ) =
      Complex.ofRealHom (eval₂ (RingHom.id ℝ) ![x, y] p) := rfl
  have e2 : (![(x : ℂ), (y : ℂ)] : Fin 2 → ℂ) = Complex.ofRealHom ∘ ![x, y] := by
    funext i; fin_cases i <;> rfl
  rw [e1, h, e2]
  rfl

/-- **(V3) evaluated** (`v3_id`): `H(x,w) = c_* U 𝒞(1,x,w)` at every complex point. -/
theorem va_evalC2_Hpoly_eq (P : DirectedProblem V d) (hd : 2 ≤ d) (Qd : Quadrature d m) (R : ℕ)
    (Dp : V → ℝ) (rb bexp : ℕ) {t : ℕ} (w : Word d t) (ρ : Fin t → Fin m) (x y : ℂ) :
    evalC2 x y (Hpoly P Qd Dp rb bexp t w ρ) =
      ((cstar d * P.dampU Dp rb bexp t w : ℝ) : ℂ) * evalC3 1 x y (Cpoly P Qd R t w ρ) := by
  rw [← v3_id P hd Qd R Dp rb bexp w ρ]
  unfold evalC2 evalC3
  rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.comp_aeval_apply]
  have hf : (fun i => (aeval ![x, y]) (![(1 : MvPolynomial (Fin 2) ℝ), X 0, X 1] i)) =
      ![(1 : ℂ), x, y] := by
    funext i
    fin_cases i <;> simp
  rw [hf]
  simp

/-- The box evaluation of the coefficients of `p` is the evaluation of `p`. -/
theorem vaCev_coeff_eq (p : MvPolynomial (Fin 3) ℝ) {N : ℕ} (hN : p.totalDegree ≤ N) (ζ x y : ℂ) :
    vaCev (fun a b e => AddMonoidAlgebra.coeff p (monoIdx (a, b, e))) N ζ x y = evalC3 ζ x y p :=
  (evalC3_eq_box p hN ζ x y).symm

/-- **`UA = c_* U Σ_{abe} [ζ^a x^b w^e]𝒞`** on live paths, for every priority draw
(`Hpoly_eval_one_one` and `va_evalC2_Hpoly_eq` at `x = w = 1`). -/
theorem va_UA_eq_box (P : DirectedProblem V d) (hd : 2 ≤ d) (Qd : Quadrature d m) (R : ℕ)
    (Dp : V → ℝ) (rb bexp : ℕ) {t : ℕ} (w : Word d t) (hw : P.live w) (ρ : Fin t → Fin m)
    {N : ℕ} (hN : (Cpoly P Qd R t w ρ).totalDegree ≤ N) :
    (P.toTree hd).exactA (P.dampStep Dp rb bexp) t w =
      cstar d * P.dampU Dp rb bexp t w * ∑ a ∈ range (N + 1), ∑ b ∈ range (N + 1),
        ∑ e ∈ range (N + 1), AddMonoidAlgebra.coeff (Cpoly P Qd R t w ρ) (monoIdx (a, b, e)) := by
  have h1 := va_evalC2_ofReal 1 1 (Hpoly P Qd Dp rb bexp t w ρ)
  have h3 : (![1, 1] : Fin 2 → ℝ) = fun _ => 1 := by funext i; fin_cases i <;> rfl
  rw [h3, Hpoly_eval_one_one P hd Qd Dp rb bexp w hw ρ] at h1
  push_cast at h1
  rw [va_evalC2_Hpoly_eq P hd Qd R, ← vaCev_coeff_eq _ hN] at h1
  unfold vaCev at h1
  simp only [one_pow, mul_one] at h1
  apply Complex.ofReal_injective
  rw [← h1]
  push_cast
  rfl

end Ident

/-- `degBox` of `AHV8`, restated verbatim (`AHV8` imports this file). -/
def vaDegBox (K : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((range (K + 1)) ×ˢ (range (K + 1)) ×ˢ (range (K + 1))).filter
    (fun α => α.1 + α.2.1 + α.2.2 ≤ K)

theorem mem_vaDegBox_of {K Kz Kx E : ℕ} {α : ℕ × ℕ × ℕ} (ha : α.1 ≤ Kz) (hb : α.2.1 ≤ Kx)
    (he : α.2.2 ≤ E) (hK : Kz + Kx + E ≤ K) : α ∈ vaDegBox K := by
  simp only [vaDegBox, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

theorem card_vaDegBox_le (K : ℕ) : ((vaDegBox K).card : ℝ) ≤ ((K : ℝ) + 1) ^ 3 := by
  have h : (vaDegBox K).card ≤ (K + 1) ^ 3 := by
    unfold vaDegBox
    refine (Finset.card_filter_le _ _).trans (le_of_eq ?_)
    rw [Finset.card_product, Finset.card_product, Finset.card_range]
    ring
  exact_mod_cast h

/-- A sum over `vaDegBox K` of a function supported there is the sum over the box `N ≥ K`. -/
theorem sum_vaDegBox_eq {K N : ℕ} (hKN : K ≤ N) (γ f : ℕ × ℕ × ℕ → ℝ)
    (hγ : ∀ α, γ α ≠ 0 → α ∈ vaDegBox K) :
    ∑ α ∈ vaDegBox K, γ α * f α =
      ∑ a ∈ range (N + 1), ∑ b ∈ range (N + 1), ∑ e ∈ range (N + 1), γ (a, b, e) * f (a, b, e) := by
  have hsub : vaDegBox K ⊆ range (N + 1) ×ˢ range (N + 1) ×ˢ range (N + 1) := by
    intro α hα
    simp only [vaDegBox, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hα ⊢
    omega
  rw [Finset.sum_subset hsub (fun α _ hα => by
    by_cases h0 : γ α = 0
    · rw [h0, zero_mul]
    · exact absurd (hγ α h0) hα)]
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_product]

/-- `(2n+2)^C ≤ e^{|C| L}` (as in `AHVasm.mask_step`). -/
theorem va_rpow_le_exp_scaleL {n : ℕ} {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) (C : ℝ) :
    (2 * (n : ℝ) + 2) ^ C ≤ Real.exp (|C| * scaleL n s) := by
  have hn2 : (1 : ℝ) ≤ 2 * (n : ℝ) + 2 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hratio : 2 * (n : ℝ) + 2 ≤ (2 * (n : ℝ) + 2) / s := by rw [le_div_iff₀ hs0]; nlinarith
  have hexpL : Real.exp (scaleL n s) = (2 * (n : ℝ) + 2) / s := by
    unfold scaleL; exact Real.exp_log (by positivity)
  calc (2 * (n : ℝ) + 2) ^ C ≤ (2 * (n : ℝ) + 2) ^ |C| :=
        Real.rpow_le_rpow_of_exponent_le hn2 (le_abs_self C)
    _ ≤ ((2 * (n : ℝ) + 2) / s) ^ |C| := Real.rpow_le_rpow (by linarith) hratio (abs_nonneg C)
    _ = Real.exp (|C| * scaleL n s) := by rw [← hexpL, ← Real.exp_mul, mul_comm]

theorem va_cstar_pos {d : ℕ} (hd : 2 ≤ d) : 0 < cstar d := by
  unfold cstar
  have h : (4 : ℝ) ≤ (d : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have h1 : ((d : ℝ) ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  exact inv_pos.2 (by linarith)

section Steps

variable {V : Type*} [Fintype V] [DecidableEq V] {d m : ℕ}

omit [Fintype V] in
/-- **(I2) in the box form at the prover's damping**: an (I2)-type bound on `H` at the damping
`(rb₂, bexp₂)` gives the same bound on `c_* U 𝒞(1,x,w)` (box form) at every larger damping
(`norm_evalC2_Hpoly_antitone`, `va_evalC2_Hpoly_eq`, `augLiveSum_eq`). -/
theorem asm_I2_box (P : DirectedProblem V d) (hd : 2 ≤ d) (Qd : Quadrature d m) (R : ℕ)
    {Dp : V → ℝ} (hDp : ∀ v, 0 ≤ Dp v ∧ Dp v ≤ 2) {rb2 bexp2 rb bexp : ℕ} (hrb : rb2 ≤ rb)
    (hb : bexp2 ≤ bexp) {t N : ℕ}
    (hN : ∀ ω : Word d t × (Fin t → Fin m), (Cpoly P Qd R t ω.1 ω.2).totalDegree ≤ N)
    (x y : ℂ) {B : ℝ}
    (h : augLiveSum P Qd (fun t w ρ => ‖evalC2 x y (Hpoly P Qd Dp rb2 bexp2 t w ρ)‖ ^ 2) t ≤ B) :
    ∑ ω : Word d t × (Fin t → Fin m), augMu P Qd t ω *
      ‖((cstar d * P.dampU Dp rb bexp t ω.1 : ℝ) : ℂ) *
        vaCev (fun a b e => AddMonoidAlgebra.coeff (Cpoly P Qd R t ω.1 ω.2) (monoIdx (a, b, e))) N 1 x y‖ ^ 2 ≤ B := by
  rw [augLiveSum_eq] at h
  refine le_trans (Finset.sum_le_sum fun ω _ => ?_) h
  refine mul_le_mul_of_nonneg_left ?_ (augMu_nonneg P Qd t ω)
  rw [vaCev_coeff_eq _ (hN ω), ← va_evalC2_Hpoly_eq P hd Qd R]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (norm_evalC2_Hpoly_antitone P Qd hDp hrb hb ω.1 ω.2 x y) 2

/-- **The (V6) envelope on the mask** (`pivots.md:50–57, 115–123`): on a live path with
`M_T = 1`, `|c_* U 𝒞| ≤ c_* e^{C_δ} e^{δT} Φ e^{δZ}` (`𝒴 ≤ T` by `biasCharge_le_maskSum`;
`U e^{C_δ(1+R_t)} ≤ e^{C_δ}` by `va_dampU_env`). -/
theorem asm_env (P : DirectedProblem V d) (hd : 2 ≤ d) (Qd : Quadrature d m) (R : ℕ)
    {Dp : V → ℝ} (hDp : ∀ v, 0 ≤ Dp v ∧ Dp v ≤ 1) {rf rb bexp n : ℕ} (hrf : rf ≤ rb)
    {Cδ δ T τ : ℝ} (hbC : 2 * |Cδ| ≤ (bexp : ℝ)) (hδ : 0 ≤ δ) {t N : ℕ}
    (hN : ∀ ω : Word d t × (Fin t → Fin m), (Cpoly P Qd R t ω.1 ω.2).totalDegree ≤ N)
    (Φ Z : AugFn d m) (hΦ : ∀ w ρ, 0 ≤ Φ t w ρ)
    (hbd : ∀ (w : Word d t) (ρ : Fin t → Fin m), P.live w →
      ∀ ζ x y : ℂ, (∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ ‖ζ - (r : ℂ)‖ < τ) → ‖x‖ < τ → ‖y‖ < τ →
        ‖evalC3 ζ x y (Cpoly P Qd R t w ρ)‖ ≤
          Φ t w ρ * Real.exp (δ * (Z t w ρ + biasCharge P t w) + Cδ * (1 + P.dampCharge Dp rf t w)))
    (ω : Word d t × (Fin t → Fin m)) (hμ : augMu P Qd t ω ≠ 0) (hM : maskV P n T t ω.1 ≠ 0)
    (ζ x y : ℂ) (hζ : ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ ‖ζ - (r : ℂ)‖ < τ) (hx : ‖x‖ < τ) (hy : ‖y‖ < τ) :
    ‖((cstar d * P.dampU Dp rb bexp t ω.1 : ℝ) : ℂ) *
        vaCev (fun a b e => AddMonoidAlgebra.coeff (Cpoly P Qd R t ω.1 ω.2) (monoIdx (a, b, e))) N ζ x y‖ ≤
      cstar d * Real.exp Cδ * Real.exp (δ * T) * (Φ t ω.1 ω.2 * Real.exp (δ * Z t ω.1 ω.2)) := by
  have hcs : 0 < cstar d := va_cstar_pos hd
  have hDp2 : ∀ v, 0 ≤ Dp v ∧ Dp v ≤ 2 := fun v => ⟨(hDp v).1, by linarith [(hDp v).2]⟩
  have hU0 : 0 ≤ P.dampU Dp rb bexp t ω.1 := (dampU_antitone P hDp2 le_rfl le_rfl t ω.1).1
  have hlive : P.live ω.1 := by
    by_contra hl
    apply hμ
    unfold augMu
    rw [if_neg hl]
  have hY : biasCharge P t ω.1 ≤ T := by
    have h1 := biasCharge_le_maskSum P n t ω.1
    have h2 : (maskSum P (vertexCost P) n t ω.1 : ℝ) / ((n : ℝ) + 1) ≤ T := by
      by_contra h
      apply hM
      unfold maskV maskT
      rw [if_neg h]
    linarith
  rw [vaCev_coeff_eq _ (hN ω), norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg hcs.le hU0)]
  have hb := hbd ω.1 ω.2 hlive ζ x y hζ hx hy
  have henv := va_dampU_env P hDp hrf hbC ω.1 hlive
  have hΦ0 := hΦ ω.1 ω.2
  obtain ⟨Rf, hRf⟩ : ∃ Rf : ℝ, Rf = P.dampCharge Dp rf t ω.1 := ⟨_, rfl⟩
  rw [← hRf] at hb henv
  calc cstar d * P.dampU Dp rb bexp t ω.1 * ‖evalC3 ζ x y (Cpoly P Qd R t ω.1 ω.2)‖
      ≤ cstar d * P.dampU Dp rb bexp t ω.1 * (Φ t ω.1 ω.2 *
          Real.exp (δ * (Z t ω.1 ω.2 + biasCharge P t ω.1) + Cδ * (1 + Rf))) :=
        mul_le_mul_of_nonneg_left hb (mul_nonneg hcs.le hU0)
    _ = cstar d * Φ t ω.1 ω.2 * Real.exp (δ * Z t ω.1 ω.2) *
          Real.exp (δ * biasCharge P t ω.1) *
            (P.dampU Dp rb bexp t ω.1 * Real.exp (Cδ * (1 + Rf))) := by
        rw [Real.exp_add, mul_add, Real.exp_add]
        ring
    _ ≤ cstar d * Φ t ω.1 ω.2 * Real.exp (δ * Z t ω.1 ω.2) * Real.exp (δ * T) *
          Real.exp Cδ := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (by positivity)) henv
          (by positivity) (by positivity)
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hY hδ)
    _ = _ := by ring

omit [Fintype V] in
/-- **The moment step** (`pivots.md:57` with (R5)): with `4δ = cZ`,
`‖k Φ e^{δZ}‖²_{L²(μ_t)} ≤ (k (1 + X + Y))²` when `E Φ^16 ≤ X` and `E e^{cZ Z} ≤ Y`
(`va_young16`, `sum_augMu_le_one`). -/
theorem asm_moment (P : DirectedProblem V d) (hd : 2 ≤ d) (Qd : Quadrature d m) (t : ℕ)
    (Φ Z : AugFn d m) {δ cZ X Y k : ℝ} (hδ : 4 * δ = cZ)
    (hX : augLiveSum P Qd (fun t w ρ => Φ t w ρ ^ 16) t ≤ X)
    (hY : augLiveSum P Qd (fun t w ρ => Real.exp (cZ * Z t w ρ)) t ≤ Y) (hX0 : 0 ≤ X)
    (hY0 : 0 ≤ Y) :
    ∑ ω : Word d t × (Fin t → Fin m), augMu P Qd t ω *
      (k * (Φ t ω.1 ω.2 * Real.exp (δ * Z t ω.1 ω.2))) ^ 2 ≤ (k * (1 + X + Y)) ^ 2 := by
  have hpt : ∀ ω : Word d t × (Fin t → Fin m),
      augMu P Qd t ω * (k * (Φ t ω.1 ω.2 * Real.exp (δ * Z t ω.1 ω.2))) ^ 2 ≤
        k ^ 2 * (augMu P Qd t ω * 1 + augMu P Qd t ω * Φ t ω.1 ω.2 ^ 16 +
          augMu P Qd t ω * Real.exp (cZ * Z t ω.1 ω.2)) := by
    intro ω
    have hy := va_young16 (Φ := Φ t ω.1 ω.2) (a := δ * Z t ω.1 ω.2)
    have e1 : (k * (Φ t ω.1 ω.2 * Real.exp (δ * Z t ω.1 ω.2))) ^ 2 =
        k ^ 2 * (Φ t ω.1 ω.2 ^ 2 * Real.exp (2 * (δ * Z t ω.1 ω.2))) := by
      rw [show 2 * (δ * Z t ω.1 ω.2) = δ * Z t ω.1 ω.2 + δ * Z t ω.1 ω.2 by ring, Real.exp_add]
      ring
    have e2 : Real.exp (4 * (δ * Z t ω.1 ω.2)) = Real.exp (cZ * Z t ω.1 ω.2) := by
      rw [← hδ]
      ring_nf
    rw [e2] at hy
    rw [e1]
    have hμ0 := augMu_nonneg P Qd t ω
    have h1 : augMu P Qd t ω * (Φ t ω.1 ω.2 ^ 2 * Real.exp (2 * (δ * Z t ω.1 ω.2))) ≤
        augMu P Qd t ω * (1 + Φ t ω.1 ω.2 ^ 16 + Real.exp (cZ * Z t ω.1 ω.2)) :=
      mul_le_mul_of_nonneg_left hy hμ0
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg k)
    calc augMu P Qd t ω * (k ^ 2 * (Φ t ω.1 ω.2 ^ 2 * Real.exp (2 * (δ * Z t ω.1 ω.2))))
        = k ^ 2 * (augMu P Qd t ω * (Φ t ω.1 ω.2 ^ 2 * Real.exp (2 * (δ * Z t ω.1 ω.2)))) := by
          ring
      _ ≤ _ := h2
      _ = _ := by ring
  refine le_trans (Finset.sum_le_sum fun ω _ => hpt ω) ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have s1 : ∑ ω : Word d t × (Fin t → Fin m), augMu P Qd t ω * 1 ≤ 1 := by
    simp only [mul_one]; exact sum_augMu_le_one P hd Qd t
  have s2 : ∑ ω : Word d t × (Fin t → Fin m), augMu P Qd t ω * Φ t ω.1 ω.2 ^ 16 ≤ X := by
    rw [← augLiveSum_eq P Qd (fun t w ρ => Φ t w ρ ^ 16) t]
    exact hX
  have s3 : ∑ ω : Word d t × (Fin t → Fin m), augMu P Qd t ω * Real.exp (cZ * Z t ω.1 ω.2) ≤
      Y := by
    rw [← augLiveSum_eq P Qd (fun t w ρ => Real.exp (cZ * Z t w ρ)) t]
    exact hY
  have hXY : 1 ≤ 1 + X + Y := by linarith
  calc k ^ 2 * (∑ ω : Word d t × (Fin t → Fin m), augMu P Qd t ω * 1 +
        ∑ ω : Word d t × (Fin t → Fin m), augMu P Qd t ω * Φ t ω.1 ω.2 ^ 16 +
        ∑ ω : Word d t × (Fin t → Fin m), augMu P Qd t ω * Real.exp (cZ * Z t ω.1 ω.2))
      ≤ k ^ 2 * (1 + X + Y) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg k)
    _ ≤ k ^ 2 * (1 + X + Y) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg k)
    _ = (k * (1 + X + Y)) ^ 2 := by ring

/-- **Conditional Jensen and the mask** (`pivots.md:111, 115, 144`): on live histories
`UA − Σ_α γ_α coefFn_α = (1 − M_T) UA + Ψ^let(F)`, `F = M_T c_* U Σ_{abe} (1 − γ_{abe}) cc_{abe}`
(by `va_UA_eq_box`, `postW_sum`); so the (V8) error is at most `s/4 + 3s/4`. -/
theorem asm_final (P : DirectedProblem V d) (hd : 2 ≤ d) (Qd : Quadrature d m) (R : ℕ)
    (Dp : V → ℝ) (rb bexp n t : ℕ) (T s : ℝ) (hs : 0 ≤ s) {K N : ℕ} (hKN : K ≤ N)
    (hN : ∀ ω : Word d t × (Fin t → Fin m), (Cpoly P Qd R t ω.1 ω.2).totalDegree ≤ N)
    (γ : ℕ × ℕ × ℕ → ℝ) (hγ : ∀ α, γ α ≠ 0 → α ∈ vaDegBox K)
    (hm : (P.toTree hd).levelNormSq (fun tt w => (1 - maskV P n T tt w) *
      (P.toTree hd).exactA (P.dampStep Dp rb bexp) tt w) t ≤ (s / 4) ^ 2)
    (hA : Real.sqrt (∑ ω : Word d t × (Fin t → Fin m), augMu P Qd t ω *
      (maskV P n T t ω.1 * (cstar d * P.dampU Dp rb bexp t ω.1) *
        ∑ a ∈ range (N + 1), ∑ b ∈ range (N + 1), ∑ e ∈ range (N + 1),
          (1 - γ (a, b, e)) * AddMonoidAlgebra.coeff (Cpoly P Qd R t ω.1 ω.2) (monoIdx (a, b, e))) ^ 2) ≤
      3 * s / 4) :
    (P.toTree hd).levelNormSq (fun tt w =>
        (P.toTree hd).exactA (P.dampStep Dp rb bexp) tt w -
          ∑ α ∈ vaDegBox K, γ α * (maskV P n T tt w * cstar d * P.dampU Dp rb bexp tt w *
            condAvg Qd (fun t w ρ => AddMonoidAlgebra.coeff (Cpoly P Qd R t w ρ) (monoIdx α)) tt w)) t ≤ s ^ 2 := by
  obtain ⟨F, hF⟩ : ∃ F : AugFn d m, ∀ tt w ρ, F tt w ρ = maskV P n T tt w *
      (cstar d * P.dampU Dp rb bexp tt w) *
        ∑ a ∈ range (N + 1), ∑ b ∈ range (N + 1), ∑ e ∈ range (N + 1),
          (1 - γ (a, b, e)) * AddMonoidAlgebra.coeff (Cpoly P Qd R tt w ρ) (monoIdx (a, b, e)) :=
    ⟨_, fun _ _ _ => rfl⟩
  have hA' : Real.sqrt (augLiveSum P Qd (fun tt w ρ => F tt w ρ ^ 2) t) ≤ 3 * s / 4 := by
    rw [augLiveSum_eq]
    simp only [hF]
    exact hA
  have hcond : ∀ w : Word d t, P.live w →
      (P.toTree hd).exactA (P.dampStep Dp rb bexp) t w -
        ∑ α ∈ vaDegBox K, γ α * (maskV P n T t w * cstar d * P.dampU Dp rb bexp t w *
          condAvg Qd (fun t w ρ => AddMonoidAlgebra.coeff (Cpoly P Qd R t w ρ) (monoIdx α)) t w) =
      (1 - maskV P n T t w) * (P.toTree hd).exactA (P.dampStep Dp rb bexp) t w +
        condAvg Qd F t w := by
    intro w hw
    obtain ⟨UA, hUA⟩ : ∃ UA : ℝ, UA = (P.toTree hd).exactA (P.dampStep Dp rb bexp) t w :=
      ⟨_, rfl⟩
    obtain ⟨Mw, hMw⟩ : ∃ Mw : ℝ, Mw = maskV P n T t w := ⟨_, rfl⟩
    obtain ⟨Uw, hUw⟩ : ∃ Uw : ℝ, Uw = P.dampU Dp rb bexp t w := ⟨_, rfl⟩
    rw [← hUA, ← hMw, ← hUw]
    have hS : ∀ ρ : Fin t → Fin m,
        ∑ a ∈ range (N + 1), ∑ b ∈ range (N + 1), ∑ e ∈ range (N + 1),
          γ (a, b, e) * AddMonoidAlgebra.coeff (Cpoly P Qd R t w ρ) (monoIdx (a, b, e)) =
        ∑ α ∈ vaDegBox K, γ α * AddMonoidAlgebra.coeff (Cpoly P Qd R t w ρ) (monoIdx α) := fun ρ =>
      (sum_vaDegBox_eq hKN γ (fun α => AddMonoidAlgebra.coeff (Cpoly P Qd R t w ρ) (monoIdx α)) hγ).symm
    have hFρ : ∀ ρ : Fin t → Fin m, F t w ρ =
        Mw * UA - Mw * (cstar d * Uw) *
          ∑ α ∈ vaDegBox K, γ α * AddMonoidAlgebra.coeff (Cpoly P Qd R t w ρ) (monoIdx α) := by
      intro ρ
      rw [hF, ← hMw, ← hUw, ← hS ρ, hUA, hUw, va_UA_eq_box P hd Qd R Dp rb bexp w hw ρ (hN (w, ρ))]
      simp only [sub_mul, one_mul, Finset.sum_sub_distrib]
      ring
    have e1 : ∑ ρ : Fin t → Fin m, postW Qd w ρ * (Mw * UA) = Mw * UA := by
      rw [← Finset.sum_mul, postW_sum Qd hd w, one_mul]
    have e2 : ∑ ρ : Fin t → Fin m, postW Qd w ρ * (Mw * (cstar d * Uw) *
        ∑ α ∈ vaDegBox K, γ α * AddMonoidAlgebra.coeff (Cpoly P Qd R t w ρ) (monoIdx α)) =
        ∑ α ∈ vaDegBox K, γ α * (Mw * cstar d * Uw *
          ∑ ρ : Fin t → Fin m, postW Qd w ρ * AddMonoidAlgebra.coeff (Cpoly P Qd R t w ρ) (monoIdx α)) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun ρ _ => by ring
    unfold condAvg
    simp_rw [hFρ, mul_sub]
    rw [Finset.sum_sub_distrib, e1, e2]
    ring
  have hcongr : (P.toTree hd).levelNormSq (fun tt w =>
      (P.toTree hd).exactA (P.dampStep Dp rb bexp) tt w -
        ∑ α ∈ vaDegBox K, γ α * (maskV P n T tt w * cstar d * P.dampU Dp rb bexp tt w *
          condAvg Qd (fun t w ρ => AddMonoidAlgebra.coeff (Cpoly P Qd R t w ρ) (monoIdx α)) tt w)) t =
      (P.toTree hd).levelNormSq ((fun tt w => (1 - maskV P n T tt w) *
        (P.toTree hd).exactA (P.dampStep Dp rb bexp) tt w) + condAvg Qd F) t := by
    unfold DeletionTree.levelNormSq
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hl : (P.toTree hd).live w
    · rw [if_pos hl, if_pos hl]
      congr 2
      exact hcond w hl
    · rw [if_neg hl, if_neg hl]
  rw [hcongr]
  have hsum := levelNorm_add_le (P.toTree hd) (fun tt w => (1 - maskV P n T tt w) *
    (P.toTree hd).exactA (P.dampStep Dp rb bexp) tt w) (condAvg Qd F) t
  have hm' : Real.sqrt ((P.toTree hd).levelNormSq (fun tt w => (1 - maskV P n T tt w) *
      (P.toTree hd).exactA (P.dampStep Dp rb bexp) tt w) t) ≤ s / 4 := by
    rw [Real.sqrt_le_left (by positivity)]
    exact hm
  have hj : Real.sqrt ((P.toTree hd).levelNormSq (condAvg Qd F) t) ≤ 3 * s / 4 :=
    (Real.sqrt_le_sqrt (levelNormSq_condAvg_le P hd Qd F t)).trans hA'
  have htot : Real.sqrt ((P.toTree hd).levelNormSq ((fun tt w => (1 - maskV P n T tt w) *
      (P.toTree hd).exactA (P.dampStep Dp rb bexp) tt w) + condAvg Qd F) t) ≤ s := by
    linarith
  rw [Real.sqrt_le_left hs] at htot
  exact htot

end Steps

/-- `B₃ ≤ e^{A₃ L}` for the (V6) envelope constant. -/
theorem asm_B3 {d n : ℕ} (hd : 2 ≤ d) {L Cδ δ CT CΦ CZ : ℝ} (hL1 : 1 ≤ L)
    (hpow : ∀ C : ℝ, (2 * (n : ℝ) + 2) ^ C ≤ Real.exp (|C| * L)) :
    cstar d * Real.exp Cδ * Real.exp (δ * (CT * L)) *
        (1 + (2 * (n : ℝ) + 2) ^ CΦ + (2 * (n : ℝ) + 2) ^ CZ) ≤
      Real.exp ((|Real.log (cstar d)| + |Cδ| + δ * CT + 2 + |CΦ| + |CZ|) * L) := by
  have hcs : 0 < cstar d := va_cstar_pos hd
  have hc1 : cstar d ≤ Real.exp (|Real.log (cstar d)| * L) := by
    calc cstar d = Real.exp (Real.log (cstar d)) := (Real.exp_log hcs).symm
      _ ≤ _ := Real.exp_le_exp.2 ((le_abs_self _).trans
          (le_mul_of_one_le_right (abs_nonneg _) hL1))
  have hc2 : Real.exp Cδ ≤ Real.exp (|Cδ| * L) :=
    Real.exp_le_exp.2 ((le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hL1))
  have hL0 : 0 ≤ L := by linarith
  have hXb : (2 * (n : ℝ) + 2) ^ CΦ ≤ Real.exp ((|CΦ| + |CZ|) * L) :=
    (hpow CΦ).trans (Real.exp_le_exp.2 (by nlinarith [abs_nonneg CZ]))
  have hYb : (2 * (n : ℝ) + 2) ^ CZ ≤ Real.exp ((|CΦ| + |CZ|) * L) :=
    (hpow CZ).trans (Real.exp_le_exp.2 (by nlinarith [abs_nonneg CΦ]))
  have h1b : (1 : ℝ) ≤ Real.exp ((|CΦ| + |CZ|) * L) := Real.one_le_exp (by positivity)
  have hsum : 1 + (2 * (n : ℝ) + 2) ^ CΦ + (2 * (n : ℝ) + 2) ^ CZ ≤
      Real.exp (2 * L) * Real.exp ((|CΦ| + |CZ|) * L) := by
    have h4 := va_four_le_exp hL1
    nlinarith [Real.exp_pos ((|CΦ| + |CZ|) * L)]
  have hX0 : 0 ≤ (2 * (n : ℝ) + 2) ^ CΦ := Real.rpow_nonneg (by positivity) _
  have hY0 : 0 ≤ (2 * (n : ℝ) + 2) ^ CZ := Real.rpow_nonneg (by positivity) _
  calc cstar d * Real.exp Cδ * Real.exp (δ * (CT * L)) *
        (1 + (2 * (n : ℝ) + 2) ^ CΦ + (2 * (n : ℝ) + 2) ^ CZ)
      ≤ Real.exp (|Real.log (cstar d)| * L) * Real.exp (|Cδ| * L) * Real.exp (δ * (CT * L)) *
          (Real.exp (2 * L) * Real.exp ((|CΦ| + |CZ|) * L)) :=
        mul_le_mul (mul_le_mul (mul_le_mul hc1 hc2 (by positivity) (by positivity)) le_rfl
          (by positivity) (by positivity)) hsum (by positivity) (by positivity)
    _ = _ := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring

/-- The weight sum: `Σ_{degBox K} |γ| ≤ (K+1)³ ≤ e^{3 C_d L}` when `|γ| ≤ 1` and `K ≤ C_d L`. -/
theorem asm_gauge {K : ℕ} {Cd L : ℝ} (hCd : 0 ≤ Cd) (hL0 : 0 ≤ L) (hK : (K : ℝ) ≤ Cd * L)
    (γ : ℕ × ℕ × ℕ → ℝ) (hγ1 : ∀ α, |γ α| ≤ 1) :
    ∑ α ∈ vaDegBox K, |γ α| ≤ Real.exp (3 * Cd * L) := by
  calc ∑ α ∈ vaDegBox K, |γ α| ≤ ∑ _α ∈ vaDegBox K, (1 : ℝ) := Finset.sum_le_sum fun α _ => hγ1 α
    _ = ((vaDegBox K).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ((K : ℝ) + 1) ^ 3 := card_vaDegBox_le K
    _ ≤ (Cd * L + 1) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    _ ≤ Real.exp (Cd * L) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (Cd * L)]) 3
    _ = Real.exp (3 * Cd * L) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring

/-- The weights `λ^ζ_a λ^x_b 1[e ≤ E]` lie in `[0, 1]`. -/
theorem va_abs_lam_le {lamz lamx : ℕ → ℕ → ℝ} (hlz : ∀ K j, 0 ≤ lamz K j ∧ lamz K j ≤ 1)
    (hlx : ∀ K j, 0 ≤ lamx K j ∧ lamx K j ≤ 1) (Kz Kx E a b e : ℕ) :
    |lamz Kz a * lamx Kx b * (if e ≤ E then 1 else 0)| ≤ 1 := by
  have hz0 := (hlz Kz a).1
  have hz1 := (hlz Kz a).2
  have hx0 := (hlx Kx b).1
  have hx1 := (hlx Kx b).2
  split_ifs
  · rw [mul_one, abs_of_nonneg (mul_nonneg hz0 hx0)]
    nlinarith
  · rw [mul_zero, abs_zero]
    norm_num

/-- **V-ASM (V8T), the proof of `AHV8.v_asm_at`** at `δ = cZ/4`, with the hypotheses and the
conclusion written out (see the module docstring). -/
theorem v_asm_core (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) (c C₂ : ℝ) (rb2 bexp2 : ℕ)
    (hc : 0 < c)
    (hI : ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ) (n : ℕ),
      P.S.card ≤ n → P.DampSandwich (fun v => (Dp v : ℝ)) n → ∀ t : ℕ,
        (∀ x y : ℂ, x ∈ InterpLog.tube c → ‖y‖ ≤ c →
          augLiveSum P Qd (fun t w ρ =>
              ‖evalC2 x y (Hpoly P Qd (fun v => (Dp v : ℝ)) rb2 bexp2 t w ρ)‖ ^ 2) t ≤
            ((2 * (n : ℝ) + 2) ^ C₂) ^ 2) ∧
        (∀ y : ℂ, ‖y‖ ≤ 1 + c →
          augLiveSum P Qd (fun t w ρ =>
              ‖evalC2 1 y (Hpoly P Qd (fun v => (Dp v : ℝ)) rb2 bexp2 t w ρ)‖ ^ 2) t ≤
            ((2 * (n : ℝ) + 2) ^ C₂) ^ 2))
    (rbm bexpm : ℕ) (CT : ℝ) (hCT : 0 ≤ CT)
    (hmask : ∀ rb bexp : ℕ, rbm ≤ rb → bexpm ≤ bexp →
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ)
        (n t : ℕ) (s : ℝ), 0 < s → s < 1 / 2 → P.S.card ≤ n →
        P.DampSandwich (fun v => (Dp v : ℝ)) n →
        (P.toTree hd).levelNormSq (fun tt w => (1 - maskV P n (CT * scaleL n s) tt w) *
          (P.toTree hd).exactA (P.dampStep (fun v => (Dp v : ℝ)) rb bexp) tt w) t ≤
          (s / 4) ^ 2)
    (cZ CZ : ℝ) (hcZ : 0 < cZ) (R : ℕ) (τ Cδ CΦ : ℝ) (rf : ℕ) (hτ : 0 < τ)
    (h6 : ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ) (n : ℕ),
      P.S.card ≤ n → P.DampSandwich (fun v => (Dp v : ℝ)) n →
      ∃ Φ Z : AugFn d m, (∀ t w ρ, 0 ≤ Φ t w ρ ∧ 0 ≤ Z t w ρ) ∧
        (∀ t : ℕ, augLiveSum P Qd (fun t w ρ => Φ t w ρ ^ 16) t ≤ (2 * (n : ℝ) + 2) ^ CΦ) ∧
        (∀ t : ℕ, augLiveSum P Qd (fun t w ρ => Real.exp (cZ * Z t w ρ)) t ≤
          (2 * (n : ℝ) + 2) ^ CZ) ∧
        ∀ (t : ℕ) (w : Word d t) (ρ : Fin t → Fin m), P.live w →
          ∀ ζ x y : ℂ, (∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ ‖ζ - (r : ℂ)‖ < τ) → ‖x‖ < τ → ‖y‖ < τ →
            ‖evalC3 ζ x y (Cpoly P Qd R t w ρ)‖ ≤
              Φ t w ρ * Real.exp (cZ / 4 * (Z t w ρ + biasCharge P t w) +
                Cδ * (1 + P.dampCharge (fun v => (Dp v : ℝ)) rf t w))) :
    ∃ rb₀ : ℕ, ∀ rb : ℕ, rb₀ ≤ rb → ∃ bexp₀ : ℕ, ∀ bexp : ℕ, bexp₀ ≤ bexp →
      ∃ (CT Cd Cγ : ℝ), 0 ≤ CT ∧ 0 ≤ Cd ∧ 0 ≤ Cγ ∧
        ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ)
          (n t : ℕ) (s : ℝ), 0 < s → s < 1 / 2 → P.S.card ≤ n →
          P.DampSandwich (fun v => (Dp v : ℝ)) n →
          ∃ γ : ℕ × ℕ × ℕ → ℝ,
            (∑ α ∈ vaDegBox ⌊Cd * scaleL n s⌋₊, |γ α| ≤ gaugeExp Cγ n s) ∧
            (P.toTree hd).levelNormSq (fun tt w =>
                (P.toTree hd).exactA (P.dampStep (fun v => (Dp v : ℝ)) rb bexp) tt w -
                  ∑ α ∈ vaDegBox ⌊Cd * scaleL n s⌋₊,
                    γ α * (maskV P n (CT * scaleL n s) tt w * cstar d *
                      P.dampU (fun v => (Dp v : ℝ)) rb bexp tt w *
                      condAvg Qd (fun t w ρ => AddMonoidAlgebra.coeff (Cpoly P Qd R t w ρ) (monoIdx α)) tt w)) t
              ≤ s ^ 2 := by
  obtain ⟨K₀x, K₀z, lamx, lamz, hK₀x, hK₀z, hlx, hlx0, hlz, hlz0, habs⟩ := asm_abstract c τ hc hτ
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = cZ / 4 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ4 : 4 * δ = cZ := by rw [hδ]; ring
  rw [← hδ] at h6
  obtain ⟨A₃, hA₃⟩ : ∃ A₃ : ℝ, A₃ = |Real.log (cstar d)| + |Cδ| + δ * CT + 2 + |CΦ| + |CZ| :=
    ⟨_, rfl⟩
  have hA₃0 : 0 ≤ A₃ := by rw [hA₃]; positivity
  obtain ⟨Cd, hCd, hcon⟩ := asm_consts c τ K₀x K₀z C₂ A₃ hc hτ hK₀x hK₀z hA₃0
  refine ⟨max rb2 (max rbm rf), fun rb hrb => ⟨max bexp2 (max bexpm ⌈2 * |Cδ|⌉₊),
    fun bexp hbexp => ⟨CT, Cd, 3 * Cd, hCT, hCd, by positivity, ?_⟩⟩⟩
  have hrb2 : rb2 ≤ rb := le_trans (le_max_left _ _) hrb
  have hrbm : rbm ≤ rb := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hrb
  have hrf : rf ≤ rb := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hrb
  have hb2 : bexp2 ≤ bexp := le_trans (le_max_left _ _) hbexp
  have hbm : bexpm ≤ bexp := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hbexp
  have hbC : 2 * |Cδ| ≤ (bexp : ℝ) := by
    have h1 : ⌈2 * |Cδ|⌉₊ ≤ bexp :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hbexp
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  intro V _ _ P Dp n t s hs0 hs1 hn hD
  have hDp1 : ∀ v, 0 ≤ (Dp v : ℝ) ∧ (Dp v : ℝ) ≤ 1 := fun v => P.sdl_sandwich_bounds hD v
  have hDp2 : ∀ v, 0 ≤ (Dp v : ℝ) ∧ (Dp v : ℝ) ≤ 2 :=
    fun v => ⟨(hDp1 v).1, by linarith [(hDp1 v).2]⟩
  -- the scale `L`, the mask threshold `T`
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = scaleL n s := ⟨_, rfl⟩
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = CT * L := ⟨_, rfl⟩
  have hm : (P.toTree hd).levelNormSq (fun tt w => (1 - maskV P n T tt w) *
      (P.toTree hd).exactA (P.dampStep (fun v => (Dp v : ℝ)) rb bexp) tt w) t ≤ (s / 4) ^ 2 := by
    rw [hTdef, hLdef]
    exact hmask rb bexp hrbm hbm V P Dp n t s hs0 hs1 hn hD
  rw [← hLdef, ← hTdef]
  have hL1 : 1 ≤ L := hLdef ▸ one_le_scaleL hs0 hs1  -- `AHReadTable.one_le_scaleL` (reused)
  have hL0 : 0 ≤ L := by linarith
  have hLs : Real.exp (-L) ≤ s / 2 := hLdef ▸ exp_neg_scaleL_le hs0
  have hpow : ∀ C : ℝ, (2 * (n : ℝ) + 2) ^ C ≤ Real.exp (|C| * L) :=
    fun C => hLdef ▸ va_rpow_le_exp_scaleL hs0 hs1 C
  -- the (V6) data of this problem
  obtain ⟨Φ, Z, hΦZ, hΦ16, hZm, hbd⟩ := h6 V P Dp n hn hD
  obtain ⟨k, hkdef⟩ : ∃ k : ℝ, k = cstar d * Real.exp Cδ * Real.exp (δ * T) := ⟨_, rfl⟩
  have hk0 : 0 ≤ k := by rw [hkdef]; have := va_cstar_pos hd; positivity
  have hX0 : 0 ≤ (2 * (n : ℝ) + 2) ^ CΦ := Real.rpow_nonneg (by positivity) _
  have hY0 : 0 ≤ (2 * (n : ℝ) + 2) ^ CZ := Real.rpow_nonneg (by positivity) _
  have hB₁0 : 0 ≤ (2 * (n : ℝ) + 2) ^ C₂ := Real.rpow_nonneg (by positivity) _
  have hB₃0 : 0 ≤ k * (1 + (2 * (n : ℝ) + 2) ^ CΦ + (2 * (n : ℝ) + 2) ^ CZ) := by positivity
  have hB₃ : k * (1 + (2 * (n : ℝ) + 2) ^ CΦ + (2 * (n : ℝ) + 2) ^ CZ) ≤
      Real.exp (A₃ * L) := by
    rw [hkdef, hTdef, hA₃]
    exact asm_B3 hd hL1 hpow
  -- the orders
  obtain ⟨E, Kx, Kz, hK, h1, h2, h3⟩ := hcon L s ((2 * (n : ℝ) + 2) ^ C₂)
    (k * (1 + (2 * (n : ℝ) + 2) ^ CΦ + (2 * (n : ℝ) + 2) ^ CZ)) hL1 hs0 hLs hB₁0 (hpow C₂) hB₃0 hB₃
  obtain ⟨K, hKdef⟩ : ∃ K : ℕ, K = ⌊Cd * L⌋₊ := ⟨_, rfl⟩
  rw [← hKdef]
  rw [← hKdef] at hK
  have hKL : (K : ℝ) ≤ Cd * L := by rw [hKdef]; exact Nat.floor_le (by positivity)
  -- the weights
  obtain ⟨γ, hγ⟩ : ∃ γ : ℕ × ℕ × ℕ → ℝ,
      ∀ α, γ α = lamz Kz α.1 * lamx Kx α.2.1 * (if α.2.2 ≤ E then 1 else 0) :=
    ⟨_, fun _ => rfl⟩
  have hγsupp : ∀ α, γ α ≠ 0 → α ∈ vaDegBox K := by
    intro α hα
    have ha : α.1 ≤ Kz := by
      by_contra h
      apply hα
      rw [hγ, hlz0 Kz α.1 (not_le.1 h)]
      ring
    have hb : α.2.1 ≤ Kx := by
      by_contra h
      apply hα
      rw [hγ, hlx0 Kx α.2.1 (not_le.1 h)]
      ring
    have he : α.2.2 ≤ E := by
      by_contra h
      apply hα
      rw [hγ, if_neg h]
      ring
    exact mem_vaDegBox_of ha hb he hK
  refine ⟨γ, ?_, ?_⟩
  · have hg := asm_gauge hCd hL0 hKL γ (fun α => by rw [hγ]; exact va_abs_lam_le hlz hlx _ _ _ _ _ _)
    unfold gaugeExp
    rw [← hLdef]
    exact hg
  -- the box `N`
  obtain ⟨N, hKN, hN⟩ : ∃ N : ℕ, K ≤ N ∧
      ∀ ω : Word d t × (Fin t → Fin m), (Cpoly P Qd R t ω.1 ω.2).totalDegree ≤ N :=
    ⟨max K (Finset.univ.sup fun ω : Word d t × (Fin t → Fin m) =>
      (Cpoly P Qd R t ω.1 ω.2).totalDegree), le_max_left _ _,
      fun ω => le_trans (Finset.le_sup (f := fun ω : Word d t × (Fin t → Fin m) =>
        (Cpoly P Qd R t ω.1 ω.2).totalDegree) (Finset.mem_univ ω)) (le_max_right _ _)⟩
  -- the abstract bound
  have key := habs (augMu P Qd t) (fun ω => maskV P n T t ω.1)
    (fun ω => cstar d * P.dampU (fun v => (Dp v : ℝ)) rb bexp t ω.1)
    (fun ω => k * (Φ t ω.1 ω.2 * Real.exp (δ * Z t ω.1 ω.2)))
    (fun ω a b e => AddMonoidAlgebra.coeff (Cpoly P Qd R t ω.1 ω.2) (monoIdx (a, b, e))) N
    ((2 * (n : ℝ) + 2) ^ C₂) (k * (1 + (2 * (n : ℝ) + 2) ^ CΦ + (2 * (n : ℝ) + 2) ^ CZ)) (s / 4)
    (s / (4 * ((E : ℝ) + 1))) (s / (4 * ((E : ℝ) + 1) * ((Kx : ℝ) + 1))) E Kx Kz
    (augMu_nonneg P Qd t) (fun ω => maskV_mem P n T t ω.1) hB₁0 hB₃0 (by positivity)
    (by positivity)
    (fun x hx y hy => asm_I2_box P hd Qd R hDp2 hrb2 hb2 hN x y
      ((hI V P Dp n hn hD t).1 x y hx hy))
    (fun y hy => asm_I2_box P hd Qd R hDp2 hrb2 hb2 hN 1 y ((hI V P Dp n hn hD t).2 y hy))
    (fun ω hμ hM ζ x y hζ hx hy => by
      have := asm_env P hd Qd R hDp1 hrf hbC hδ0.le (T := T) hN Φ Z (fun w ρ => (hΦZ t w ρ).1)
        (hbd t) ω hμ hM ζ x y hζ hx hy
      rw [hkdef]
      exact this)
    (asm_moment P hd Qd t Φ Z hδ4 (hΦ16 t) (hZm t) hX0 hY0) (h1 N) h2 h3
  beta_reduce at key
  refine asm_final P hd Qd R _ rb bexp n t T s hs0.le hKN hN γ hγsupp hm ?_
  simp only [hγ]
  refine key.trans (le_of_eq ?_)
  field_simp
  ring

end CritFPTAS.AH
