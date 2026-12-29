import CritFPTAS.AHPivotIds
import CritFPTAS.InterpLog
import CritFPTAS.AHM1Asm

/-!
# APPROXHYP M1, node V8T = V-ASM: (V8) at the window of (V6), FORMAL-COND on (I2), (V6), (V9)

Design: `formalization/reports/APPROXHYP-design.md` §1.2 S1, §2.6 (V8T, V-ASM, I2, V6, V9), §4.2 item
18, §5 item 2; `reports/V4-interpolation.md` §2 (quantifiers), F2 (assembly), §4 (constant order).
Log: §6.7.

## The three analytic inputs (named hypotheses, never stronger than the source)

* **(I2)** `proof/interpolation.md:24–29`: "**Transfer claim.** For suitable fixed damping and fixed
  `c>0` we have `sup_{dist(x,[0,1])≤c, |w|≤c} ‖H(x,w)‖₂ + sup_{|w|≤1+c} ‖H(1,w)‖₂ ≤ (2n+2)^C` (I2). One
  may use the restriction to live histories in both terms. … There is no static occupation charge in
  (I2)."  Formal: `I2Hyp`.  The norm is the augmented live norm `‖·‖_{2,live,π}` (`augLiveSum`, the
  restriction the source allows; V4 §2: "The norm is over the augmented bare law; live histories are
  a sub-event of it"), each supremum bounded separately (implied by the bound on their sum), for every
  rational `D⁺` in the sandwich (`scale.md:257`, "Choose rational `D⁺`").
* **(V6)** `proof/pivots.md:50–57`: "At any prescribed small fixed `δ>0` we can choose `R`, the omission
  radius `m`, and then `τ>0`, such that `sup_{dist(ζ,[0,1])<τ, |x|,|w|<τ} |𝒞(ζ,x,w)| ≤
  Φ exp(δ(Z+𝒴)+C_δ(1+R_t))` (V6). Here `Z,Φ` are as in (R5), with `Z` independent of `δ`, and `R_t`
  includes sufficiently large fixed short-failure flags."  With `proof/chain.md:90–92` ((R5)):
  "`E_bare Φ^16 ≤ (2n+2)^C, Φ ≥ 1`", and `proof/interpolation.md:4` / `static.md:9`: a charge `Z ≥ 0` has
  "a fixed positive exponential moment bounded by `(2n+2)^C`".  Formal: `V6At d Qd cZ CZ δ R` (at one
  `δ` and one window `R`) and `V6Hyp := ∃ cZ CZ, 0 < cZ ∧ ∀ δ > 0, ∃ R, V6At …`.  `Φ, Z` are
  existential per problem (any functions of the augmented path with the stated moments; the source's
  `Φ, Z` are instances); the moment constants `cZ, CZ` of `Z` are fixed before `δ` ("`Z` independent
  of `δ`"); the window `R` is chosen after `δ` (the polynomial `𝒞 = Cpoly … R` depends on it);
  `R_t` is the damping charge `dampCharge D⁺ r_f` with flag radius `r_f` chosen after `δ`; the bound
  is required on live paths, the moments over the live augmented law (both weaker than the source's
  bare statements).
* **(V9)** `proof/pivots.md:111–113`: "This assertion uses the weighted bias estimate
  `E_live(UA)² e^{c𝒴} ≤ (2n+2)^C` (V9)", `proof/static.md:3` ("We prove (V9) … The probability in this
  result is weighted by the rescaled partition ratio").  Formal: `V9Hyp`, at a fixed damping, per
  level `t`, live histories with their masses.

There is no bundled `V8Inputs` (statement review §6.7.1, P3): the window `R` of (V8) is the one
that (V6) produces, so the inputs enter `v_asm_at` window by window.

Damping: (I2) and (V9) are stated at one fixed damping `(rb, bexp)`, as the source ("for suitable
fixed damping").  Both left sides are antitone in the damping (`AHULocal.dampU_antitone`: `U` is
nonnegative and decreases in the radius and the exponent), so they hold at every larger damping —
the quantifier `∃ rb₀ ∀ rb ≥ rb₀ ∃ bexp₀ ∀ bexp ≥ bexp₀` of `ApproxHypT` (design §4.2 item 18).

## The conclusion (V8), node V8T

`proof/pivots.md:106–111`: "The rescaled ratio in the algorithm has error at most `s` in the original
live `L²` norm from a linear combination of `M_T c_* U [ζ^a x^b w^e] 𝒞(ζ,x,w)`, `a+b+e ≤ C_d L_s` (V8),
after conditional averaging of the auxiliary priorities given the actual letters. The sum of the
absolute coefficients of this combination is at most `exp(C_d L_s)`. The empty path uses the scalar
one."  Formal: `V8StmtAt d hd Qd R` (at the window `R` produced by (V6); `pivots.md:12`, "The
integer `R` is a large fixed constant"), with the
coefficient functions `coefFn` (the conditional average `condAvg` of the `(a,b,e)` coefficient of
`Cpoly`, times `M_T c_* U`), the constants in the order of V4 F2 ("δ, then R, m, ε, τ, then (b,r) of
U, then C_T, then C_d"): the window `R` first, then the damping, then `C_T, C_d` and the weight-sum
constant, all before the graph.  V4 F2 sharpens the weights to `γ ∈ [0,1]` with `Σ|γ| = O(L³)`; the
statement keeps the source's `Σ|γ| ≤ e^{O(L)}`.

## Main statements (frozen)

* `v_asm_at` — **the V8T ledger node** (V-ASM, window-preserving form): given (I2), (V9) and the
  charge constants `cZ > 0, CZ`, some `δ > 0` is such that (V6) at `δ` with any window `R` gives (V8)
  at the same `R`.  Proof route (V4 F2): `mask_loss` (proved, `AHBias`), the w-disk, x-tube and
  ζ-tube interpolations (`InterpLog`, `AHCutoff`) with `Hpoly_eval_one_one` and `v3_id`, the (V6)
  bound on the mask with Hölder (`δ = cZ/4`), conditional Jensen (`levelNormSq_condAvg_le`, proved).
  The window is kept explicit so that M1 can pair it with `CoefRead` at the same window (§6.7).
  **Proved** (round 2, §6.7.3): `AHM1Asm.v_asm_core` at `δ = cZ/4` (the Hölder step is replaced by the
  elementary `Φ² e^{2δZ} ≤ 1 + Φ^16 + e^{cZ Z}`); this file imports `AHM1Asm` for it.
  The unpaired corollary `V8Inputs → ∃ R, V8StmtAt R` of the state phase was removed (review §6.7.1,
  P3): at `R = 0` the polynomial `𝒞` does not depend on `ζ`, so `∃ R, V8StmtAt R` already follows
  from (I2) and (V9), and its (V6) hypothesis was idle.
* Non-vacuity of the interface (proved, modulo `Hpoly_eval_one_one` for the second):
  `coefFn_origin` (the `(0,0,0)` coefficient function is the nonzero `M_T c_* U`), `i2_UA_bound`
  ((I2) contains the uniform polynomial `L²` bound on `UA`, i.e. it is a genuine moment claim,
  consistent with `scale.md (12)`).  Helper (proved): `evalC2_ofReal`.
-/

namespace CritFPTAS.AH

open Finset MvPolynomial

section Hyp

variable {m : ℕ}

/-- **(I2)** (`interpolation.md:24–29`): for suitable fixed damping and fixed `c > 0`, in every
directed problem on at most `n` vertices, for every rational `D⁺` in the sandwich and every level
`t`, `‖H(x,w)‖_{2,live,π} ≤ (2n+2)^C` for `dist(x,[0,1]) ≤ c, |w| ≤ c`, and `‖H(1,w)‖_{2,live,π} ≤
(2n+2)^C` for `|w| ≤ 1+c` (squared norms below). -/
def I2Hyp (d : ℕ) (Qd : Quadrature d m) : Prop :=
  ∃ (c C : ℝ) (rb bexp : ℕ), 0 < c ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ) (n : ℕ),
      P.S.card ≤ n → P.DampSandwich (fun v => (Dp v : ℝ)) n → ∀ t : ℕ,
        (∀ x y : ℂ, x ∈ InterpLog.tube c → ‖y‖ ≤ c →
          augLiveSum P Qd (fun t w ρ =>
              ‖evalC2 x y (Hpoly P Qd (fun v => (Dp v : ℝ)) rb bexp t w ρ)‖ ^ 2) t ≤
            ((2 * (n : ℝ) + 2) ^ C) ^ 2) ∧
        (∀ y : ℂ, ‖y‖ ≤ 1 + c →
          augLiveSum P Qd (fun t w ρ =>
              ‖evalC2 1 y (Hpoly P Qd (fun v => (Dp v : ℝ)) rb bexp t w ρ)‖ ^ 2) t ≤
            ((2 * (n : ℝ) + 2) ^ C) ^ 2)

/-- **(V6) at one `δ` and window `R`** (`pivots.md:50–57` with (R5), `chain.md:90–92`), given the
rate `cZ` and constant `CZ` of the charge `Z`: there are a tube radius `τ > 0`, constants `C_δ, C_Φ`
and a flag radius `r_f` with: in every problem, for every rational `D⁺` in the sandwich, some
nonnegative augmented functions `Φ, Z` have `E_live,π Φ^16 ≤ (2n+2)^{C_Φ}`,
`E_live,π e^{cZ Z} ≤ (2n+2)^{CZ}` at every level, and on every live path and priority draw
`|𝒞_R(ζ,x,w)| ≤ Φ exp(δ(Z + 𝒴) + C_δ(1 + R_t))` for `dist(ζ,[0,1]) < τ`, `|x|, |w| < τ`. -/
def V6At (d : ℕ) (Qd : Quadrature d m) (cZ CZ δ : ℝ) (R : ℕ) : Prop :=
  ∃ (τ Cδ CΦ : ℝ) (rf : ℕ), 0 < τ ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ) (n : ℕ),
      P.S.card ≤ n → P.DampSandwich (fun v => (Dp v : ℝ)) n →
      ∃ Φ Z : AugFn d m, (∀ t w ρ, 0 ≤ Φ t w ρ ∧ 0 ≤ Z t w ρ) ∧
        (∀ t : ℕ, augLiveSum P Qd (fun t w ρ => Φ t w ρ ^ 16) t ≤ (2 * (n : ℝ) + 2) ^ CΦ) ∧
        (∀ t : ℕ, augLiveSum P Qd (fun t w ρ => Real.exp (cZ * Z t w ρ)) t ≤
          (2 * (n : ℝ) + 2) ^ CZ) ∧
        ∀ (t : ℕ) (w : Word d t) (ρ : Fin t → Fin m), P.live w →
          ∀ ζ x y : ℂ, (∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ ‖ζ - (r : ℂ)‖ < τ) → ‖x‖ < τ → ‖y‖ < τ →
            ‖evalC3 ζ x y (Cpoly P Qd R t w ρ)‖ ≤
              Φ t w ρ * Real.exp (δ * (Z t w ρ + biasCharge P t w) +
                Cδ * (1 + P.dampCharge (fun v => (Dp v : ℝ)) rf t w))

/-- **(V6)** (`pivots.md:50–57`): there are a rate `cZ > 0` and a constant `CZ` of the charge `Z`
(independent of `δ`) such that for every `δ > 0` some window `R` satisfies `V6At`. -/
def V6Hyp (d : ℕ) (Qd : Quadrature d m) : Prop :=
  ∃ (cZ CZ : ℝ), 0 < cZ ∧ ∀ δ : ℝ, 0 < δ → ∃ R : ℕ, V6At d Qd cZ CZ δ R

open Classical in
/-- **(V9)** (`pivots.md:113`, `static.md`): for suitable fixed damping and fixed `c > 0`, in every
problem, for every rational `D⁺` in the sandwich and every level `t`,
`E_live (UA)² e^{c𝒴} = Σ_{w live} (d!d)^{-t} (UA)² e^{c𝒴} ≤ (2n+2)^C`. -/
def V9Hyp (d : ℕ) (hd : 2 ≤ d) : Prop :=
  ∃ (c C : ℝ) (rb bexp : ℕ), 0 < c ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ) (n : ℕ),
      P.S.card ≤ n → P.DampSandwich (fun v => (Dp v : ℝ)) n → ∀ t : ℕ,
        ∑ w : Word d t, (if P.live w then mass d t *
            ((P.toTree hd).exactA (P.dampStep (fun v => (Dp v : ℝ)) rb bexp) t w) ^ 2 *
              Real.exp (c * biasCharge P t w) else 0) ≤ (2 * (n : ℝ) + 2) ^ C

end Hyp

section Coef

variable {V : Type*} [Fintype V] [DecidableEq V] {d m : ℕ}

/-- **The coefficient functions of (V8)** (`pivots.md:108–111`): on the letter space,
`M_T c_* U · E[[ζ^a x^b w^e] 𝒞 | letters]` (`M_T` and `U` are functions of the letters). -/
noncomputable def coefFn (P : DirectedProblem V d) (Qd : Quadrature d m) (R : ℕ) (Dp : V → ℝ)
    (rb bexp n : ℕ) (T : ℝ) (α : ℕ × ℕ × ℕ) : Fn d :=
  fun t w => maskV P n T t w * cstar d * P.dampU Dp rb bexp t w *
    condAvg Qd (fun t w ρ => AddMonoidAlgebra.coeff (Cpoly P Qd R t w ρ) (monoIdx α)) t w

end Coef

/-- The exponents `(a, b, e)` with `a + b + e ≤ K`. -/
def degBox (K : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((range (K + 1)) ×ˢ (range (K + 1)) ×ˢ (range (K + 1))).filter
    (fun α => α.1 + α.2.1 + α.2.2 ≤ K)

/-- **(V8) at the window `R`, node V8T** (`pivots.md:104–111`; quantifiers of V4 §2 and F2): for
every large damping radius and then every large damping exponent there are `C_T, C_d, C_γ ≥ 0`
(before the graph) such that in every problem on at most `n` vertices, for every rational `D⁺` in
the sandwich, every level `t` and every `s ∈ (0,1/2)`, with `L = scaleL n s` and `T = C_T L`, some
real weights `γ` on the exponents `a + b + e ≤ ⌊C_d L⌋` have `Σ|γ| ≤ e^{C_γ L}` and
`‖UA − Σ γ_{abe} M_T c_* U E[[ζ^a x^b w^e]𝒞_R | letters]‖_{L²(μ_t)} ≤ s`. -/
def V8StmtAt (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) (R : ℕ) : Prop :=
  ∃ rb₀ : ℕ, ∀ rb : ℕ, rb₀ ≤ rb → ∃ bexp₀ : ℕ, ∀ bexp : ℕ, bexp₀ ≤ bexp →
    ∃ (CT Cd Cγ : ℝ), 0 ≤ CT ∧ 0 ≤ Cd ∧ 0 ≤ Cγ ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ)
        (n t : ℕ) (s : ℝ), 0 < s → s < 1 / 2 → P.S.card ≤ n →
        P.DampSandwich (fun v => (Dp v : ℝ)) n →
        ∃ γ : ℕ × ℕ × ℕ → ℝ,
          (∑ α ∈ degBox ⌊Cd * scaleL n s⌋₊, |γ α| ≤ gaugeExp Cγ n s) ∧
          (P.toTree hd).levelNormSq (fun tt w =>
              (P.toTree hd).exactA (P.dampStep (fun v => (Dp v : ℝ)) rb bexp) tt w -
                ∑ α ∈ degBox ⌊Cd * scaleL n s⌋₊,
                  γ α * coefFn P Qd R (fun v => (Dp v : ℝ)) rb bexp n (CT * scaleL n s) α tt w) t
            ≤ s ^ 2

/-- **V8T = V-ASM: (V8) is FORMAL-COND on (I2), (V6), (V9)** (`pivots.md:115–123`; V4 F2: mask, w-disk,
x-tube, ζ-tube, conditional Jensen; constants in the order δ → R, τ → damping → C_T → C_d).
Given (I2), (V9) and the rate `cZ > 0` and constant `CZ` of the charge `Z`, there is a `δ > 0` (V4
F2: `δ` small relative to the fixed path charge rate; `δ = cZ/4` suffices by Hölder) such that (V6)
at `δ` with **any** window `R` gives (V8) at that same window `R`. -/
theorem v_asm_at (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) (hI2 : I2Hyp d Qd)
    (hV9 : V9Hyp d hd) (cZ CZ : ℝ) (hcZ : 0 < cZ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ R : ℕ, V6At d Qd cZ CZ δ R → V8StmtAt d hd Qd R := by
  -- proof: `AHM1Asm.v_asm_core` at `δ = cZ/4` (round 2, design §6.7.3)
  refine ⟨cZ / 4, by positivity, fun R hR => ?_⟩
  obtain ⟨c, C, rb2, bexp2, hc, hI⟩ := hI2
  obtain ⟨rbm, bexpm, CT, hCT, hmask⟩ := mask_step hd hV9
  obtain ⟨τ, Cδ, CΦ, rf, hτ, h6⟩ := hR
  exact v_asm_core d hd Qd c C rb2 bexp2 hc hI rbm bexpm CT hCT hmask cZ CZ hcZ R τ Cδ CΦ rf hτ h6

section NonVac

variable {V : Type*} [Fintype V] [DecidableEq V] {d m : ℕ}

/-- **Non-vacuity of the coefficient family**: for a window `R ≥ 1`, at `t ≥ 1` on live paths the
`(0,0,0)` coefficient function is `M_T c_* U` (by `Cpoly_eval_zero`, "at the origin it is one", and
`postW_sum`), which is not identically zero.  So `CoefRead` cannot be met by `f = 0`. -/
theorem coefFn_origin (hd : 2 ≤ d) (P : DirectedProblem V d) (Qd : Quadrature d m) {R : ℕ}
    (hR : 1 ≤ R) (Dp : V → ℝ) (rb bexp n : ℕ) (T : ℝ) {t : ℕ} (ht : 1 ≤ t) (w : Word d t)
    (hw : P.live w) :
    coefFn P Qd R Dp rb bexp n T (0, 0, 0) t w =
      maskV P n T t w * cstar d * P.dampU Dp rb bexp t w := by
  obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hw
  obtain ⟨bs, hbs, -⟩ := P.live_bare w st hst
  have hbw : (P.bareRun w).isSome := by simp [hbs]
  have h0 : monoIdx (0, 0, 0) = 0 := by simp [monoIdx]
  have h1 : ∀ ρ, AddMonoidAlgebra.coeff (Cpoly P Qd R t w ρ) (monoIdx (0, 0, 0)) = 1 := fun ρ => by
    have := Cpoly_eval_zero P hd Qd hR ht w hbw ρ
    rw [MvPolynomial.eval_zero] at this
    rw [h0, ← this, MvPolynomial.constantCoeff_eq]
  unfold coefFn condAvg
  simp_rw [h1, mul_one]
  rw [postW_sum Qd hd w, mul_one]

/-- Complex evaluation at real points is the real evaluation (helper). -/
theorem evalC2_ofReal (x y : ℝ) (p : MvPolynomial (Fin 2) ℝ) :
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

/-- **Non-vacuity of (I2)**: (I2) contains, at `x = w = 1` and by `Hpoly_eval_one_one`, the uniform
polynomial bound `‖UA‖²_{L²(μ_t)} ≤ (2n+2)^{2C}` at its damping (a genuine moment claim, the
`L²` case of `scale.md (12)`); so (I2) is not satisfiable by a trivial witness. -/
theorem i2_UA_bound (hd : 2 ≤ d) (Qd : Quadrature d m) (h : I2Hyp d Qd) :
    ∃ (C : ℝ) (rb bexp : ℕ),
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ) (n : ℕ),
        P.S.card ≤ n → P.DampSandwich (fun v => (Dp v : ℝ)) n → ∀ t : ℕ,
          (P.toTree hd).levelNormSq
              ((P.toTree hd).exactA (P.dampStep (fun v => (Dp v : ℝ)) rb bexp)) t ≤
            ((2 * (n : ℝ) + 2) ^ C) ^ 2 := by
  classical
  obtain ⟨c, C, rb, bexp, hc, hI⟩ := h
  refine ⟨C, rb, bexp, fun V _ _ P Dp n hn hD t => ?_⟩
  have h2 := (hI V P Dp n hn hD t).2 1 (by simp; linarith)
  refine le_trans (le_of_eq ?_) h2
  unfold augLiveSum DeletionTree.levelNormSq
  refine Finset.sum_congr rfl fun w _ => ?_
  have hlive : (P.toTree hd).live w ↔ P.live w := Iff.rfl
  by_cases hl : P.live w
  · rw [if_pos (hlive.2 hl), if_pos hl]
    have e : ∀ ρ : Fin t → Fin m,
        ‖evalC2 1 1 (Hpoly P Qd (fun v => (Dp v : ℝ)) rb bexp t w ρ)‖ ^ 2 =
          (P.toTree hd).exactA (P.dampStep (fun v => (Dp v : ℝ)) rb bexp) t w ^ 2 := by
      intro ρ
      have h1 := evalC2_ofReal 1 1 (Hpoly P Qd (fun v => (Dp v : ℝ)) rb bexp t w ρ)
      push_cast at h1
      rw [h1, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have h3 : (![1, 1] : Fin 2 → ℝ) = fun _ => 1 := by funext i; fin_cases i <;> rfl
      rw [h3, Hpoly_eval_one_one P hd Qd _ rb bexp w hl ρ]
    simp_rw [e]
    rw [← Finset.sum_mul, postW_sum Qd hd w, one_mul]
  · rw [if_neg (fun h' => hl (hlive.1 h')), if_neg hl]

end NonVac

end CritFPTAS.AH
