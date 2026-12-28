import CritFPTAS.ScaleLemma2
import CritFPTAS.ScaleTaylor

/-!
# HYP-M specification, part 6: scale.md Theorem 3 (6), §6 (11)–(12), and the node HYP-M

Sources: `proof/scale.md` lines 144–277 (§§5–6), `paper/parts/balance.tex` §§"sec:balancepotential",
"sec:scalemoments", `paper/parts/products.tex` Proposition `prop:balance` and Lemma `lem:two`,
`proof/algorithm.md` §3. Reviews: V1 §3 "§5", "§6"; S-2 §3.5.

Order of constants (V1 §3 "§5", S-2 §3.5(d)): `d → ρ → α, β (f₀) → K → δ₀ → τ → s (p₁) →
p₀ < p₂ < p₁, ε' → [Lemma 2 accuracy] → R → M (B = 4M+20) → N → ξ`. The quantifier order of
`scale_potential` encodes exactly this: `α β K δ₀ p₁` are chosen before `ε'`, and `R M N ξ` after.

## The final node

`HYPM d hd` packages
1. a **local table** `tab` of radius `r ≥ N` (a finite map `BallView d r → Letter d → ℚ`) with
   `Cb⁻¹ ≤ tab ≤ Cb`, inducing the factor `b = P.tableFactor tab` on every directed problem, equal
   to `1` on failed moves (by construction) and on far rows (`J_N = 0`);
2. Theorem 3 (6): `E max_{t<T} [(DA)^{p₀} + (A^∨/D)^{p₀}] ≤ C` from the root of every directed
   problem, for some `p₀ > 2`;
3. §6: for every window `r_b ≥ N` and every sufficiently large damping exponent `b`, the damping
   `U` built from any `D⁺` sandwiching the cycle sums satisfies (12), the exponential moment of the
   charge `R_t` and of `max U^{-a}`, and the level moments `E_{μ_t}(D/U)^a ≤ C`
   (products.tex eq:balanceU), all with constants depending only on `d` (and the window/exponent).

`hypm_momentBound` derives from `HYPM` exactly the hypothesis `MomentBound` of
`conditional_counting` (Main.lean), for the local factor `b = tableFactor tab`.

**Why locality is part of the node.** `MomentBound` alone is satisfied, unconditionally, by the
non-local ideal factor `idealFactor` (`IdealStability.ideal_moment`). HYP-M is non-trivial only
because the factor must be computable by the algorithm, i.e. local.
-/

namespace CritFPTAS

open Finset DeletionTree

/-! ## Helpers -/

theorem liveMaxFrom_nonneg {d : ℕ} (live : LiveP d) (t0 : ℕ) (F : Fn d) :
    ∀ (t : ℕ) (w : Word d t), 0 ≤ liveMaxFrom live t0 F t w
  | 0, w => by
    simp only [liveMaxFrom]
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  | t + 1, w => by
    simp only [liveMaxFrom]
    split_ifs
    · exact le_trans (liveMaxFrom_nonneg live t0 F t _) (le_max_left _ _)
    · exact liveMaxFrom_nonneg live t0 F t _

theorem le_liveMax {d : ℕ} (live : LiveP d) (F : Fn d) :
    ∀ (t : ℕ) (w : Word d t), live t w → F t w ≤ liveMax live F t w
  | 0, w, h => by
    show F 0 w ≤ liveMaxFrom live 0 F 0 w
    rw [liveMaxFrom, if_pos ⟨rfl, h⟩]
    exact le_max_right _ _
  | t + 1, w, h => by
    show F (t + 1) w ≤ liveMaxFrom live 0 F (t + 1) w
    rw [liveMaxFrom, if_pos ⟨Nat.zero_le _, h⟩]
    exact le_max_right _ _

theorem Dw_pos {d : ℕ} (b : Factor d) (hb : ∀ t w ℓ, 0 < b t w ℓ) :
    ∀ (t : ℕ) (w : Word d t), 0 < Dw b t w
  | 0, w => by simp [Dw]
  | t + 1, w => by
    simp only [Dw]
    exact mul_pos (Dw_pos b hb t _) (hb _ _ _)

namespace DeletionTree

variable {d N : ℕ} (T : DeletionTree d N)

theorem live_tail {t : ℕ} (w : Word d (t + 1)) (hw : T.live w) : T.live (Fin.tail w) :=
  T.live_of_ext (Fin.tail w) (w 0) (by rwa [show ext (Fin.tail w) (w 0) = w from Fin.cons_self_tail w])

theorem Aw_nonneg (hd : 2 ≤ d) : ∀ (t : ℕ) (w : Word d t), T.live w → 0 ≤ T.Aw t w
  | 0, w, _ => by simp [Aw]
  | t + 1, w, hw => by
    have hw' := T.live_tail w hw
    have hq := qd_pos hd
    simp only [Aw]
    refine mul_nonneg (mul_nonneg (Aw_nonneg hd t _ hw') (div_nonneg (T.z_pos _ hw').le hq.le)) ?_
    exact Finset.prod_nonneg fun j _ => div_nonneg (T.zc_pos _ _ _).le hq.le

theorem W_nonneg (hd : 2 ≤ d) (b : Factor d) (hb : ∀ t w ℓ, 0 < b t w ℓ) :
    ∀ (t : ℕ) (w : Word d t), 0 ≤ T.W b t w
  | 0, w => by simp [W]
  | t + 1, w => by
    simp only [W]
    exact div_nonneg (mul_nonneg (W_nonneg hd b hb t _) (T.istab_Bw_pos hd _ _ _).le) (hb _ _ _).le

end DeletionTree


namespace DeletionTree

variable {d N : ℕ} (T : DeletionTree d N)

/-! ## Row-level inputs of §5 -/

/-- `|log x| ≤ |log a| + |log b|` for `0 < a ≤ x ≤ b`. -/
theorem sm_abs_log_le {a b x : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) :
    |Real.log x| ≤ |Real.log a| + |Real.log b| := by
  have hx : 0 < x := lt_of_lt_of_le ha hax
  have h1 := Real.log_le_log ha hax
  have h2 := Real.log_le_log hx hxb
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (Real.log a), abs_nonneg (Real.log b)]
  · linarith [le_abs_self (Real.log b), abs_nonneg (Real.log a)]

/-- **C-BOUNDED.** The telescoping corrections are bounded on live vertices (occupancies are
bounded away from `0` and `1` at criticality). -/
theorem c_bounded (hd : 2 ≤ d) : ∃ C : ℝ, ∀ (N : ℕ) (T : DeletionTree d N) (t : ℕ) (w : Word d t),
    T.live w → |T.cPlus w| ≤ C ∧ |T.cMinus w| ≤ C := by
  have hl := lamc_pos hd
  have hq := qd_pos hd
  have hdp : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set c0 : ℝ := lamc d * (1 / (1 + lamc d)) ^ d / (1 + lamc d) with hc0
  have hc0p : 0 < c0 := by positivity
  set A : ℝ := |Real.log ((d : ℝ) * c0)| + |Real.log ((d : ℝ) * (lamc d / (1 + lamc d)))|
  set B : ℝ := |Real.log (1 / (1 + lamc d) / qd d)| + |Real.log (1 / qd d)|
  refine ⟨A / 4 + B / 2, fun N T t w hw => ?_⟩
  have hocc1 := s1_occ_ge hd T w hw
  have hocc2 : T.occ w ≤ lamc d / (1 + lamc d) := T.one_sub_z_le hd w hw
  have hz1 := T.am_z_ge hd w hw
  have hz2 := T.z_le_one w hw
  have hA : |Real.log ((d : ℝ) * T.occ w)| ≤ A :=
    sm_abs_log_le (by positivity) (mul_le_mul_of_nonneg_left hocc1 hdp.le)
      (mul_le_mul_of_nonneg_left hocc2 hdp.le)
  have hB : |T.xv w| ≤ B :=
    sm_abs_log_le (by positivity) (div_le_div_of_nonneg_right hz1 hq.le)
      (div_le_div_of_nonneg_right hz2 hq.le)
  unfold cPlus cMinus
  constructor
  · calc |Real.log ((d : ℝ) * T.occ w) / 4 + T.xv w / 2|
        ≤ |Real.log ((d : ℝ) * T.occ w) / 4| + |T.xv w / 2| := abs_add_le _ _
      _ = |Real.log ((d : ℝ) * T.occ w)| / 4 + |T.xv w| / 2 := by
          rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4),
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ A / 4 + B / 2 := by linarith
  · calc |Real.log ((d : ℝ) * T.occ w) / 4 - T.xv w / 2|
        ≤ |Real.log ((d : ℝ) * T.occ w) / 4| + |T.xv w / 2| := abs_sub _ _
      _ = |Real.log ((d : ℝ) * T.occ w)| / 4 + |T.xv w| / 2 := by
          rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4),
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ A / 4 + B / 2 := by linarith

/-- **TELESCOPE** (scale.md line 252, balance.tex after eq:Zscale): along a live history,
`DA = exp(Σ (U^+ + log b)) · e^{c_+(x_0) - c_+(x_t)}` and
`A^∨/D = exp(Σ (U^- - log b)) · e^{c_-(x_0) - c_-(x_t)}`. -/
theorem telescope (hd : 2 ≤ d) (b : Factor d) (hb : ∀ t w ℓ, 0 < b t w ℓ) {t : ℕ} (w : Word d t)
    (hw : T.live w) :
    T.exactA b t w = Real.exp (moveSum (fun t w ℓ => T.Uplus w ℓ + Real.log (b t w ℓ)) t w) *
        Real.exp (T.cPlus (hroot d) - T.cPlus w) ∧
      T.W b t w = Real.exp (moveSum (fun t w ℓ => T.Uminus w ℓ - Real.log (b t w ℓ)) t w) *
        Real.exp (T.cMinus (hroot d) - T.cMinus w) := by
  induction t with
  | zero =>
    have hw0 : w = hroot d := Subsingleton.elim _ _
    subst hw0
    simp [exactA, Dw, Aw, W, moveSum]
  | succ t ih =>
    have hwt := T.live_tail w hw
    obtain ⟨ihA, ihW⟩ := ih (Fin.tail w) hwt
    have hext : ext (Fin.tail w) (w 0) = w := Fin.cons_self_tail w
    have haS := T.istab_aStep_pos hd (Fin.tail w) hwt (w 0).1 (w 0).2
    have hBw := T.istab_Bw_pos hd (Fin.tail w) (w 0).1 (w 0).2
    have hbt := hb t (Fin.tail w) (w 0)
    constructor
    · have e1 : T.exactA b (t + 1) w = T.exactA b t (Fin.tail w) *
          (b t (Fin.tail w) (w 0) * T.aStep (Fin.tail w) (w 0).1 (w 0).2) := by
        simp only [exactA, Dw, Aw, aStep]; ring
      rw [e1, ihA]
      simp only [moveSum, Uplus, hext, Real.exp_add, Real.exp_sub, Real.exp_log haS,
        Real.exp_log hbt]
      field_simp
    · have e2 : T.W b (t + 1) w = T.W b t (Fin.tail w) *
          (T.Bw (Fin.tail w) (w 0).1 (w 0).2 / b t (Fin.tail w) (w 0)) := by
        simp only [W]; ring
      rw [e2, ihW]
      simp only [moveSum, Uminus, hext, Real.exp_add, Real.exp_sub, Real.exp_log hBw,
        Real.exp_log hbt]
      field_simp

open Classical in
/-- The single-step multiplier `Z = exp(p₁(U^± ± log b))` on live moves, `0` on failed moves
(scale.md line 160, balance.tex eq:Zscale; `plus = true` is the primal sign). -/
noncomputable def Zmul (plus : Bool) (p1 : ℝ) (b : Factor d) : Factor d := fun t w ℓ =>
  if T.live (ext w ℓ) then
    Real.exp (p1 * (if plus then T.Uplus w ℓ + Real.log (b t w ℓ)
      else T.Uminus w ℓ - Real.log (b t w ℓ)))
  else 0

/-- **TAYLOR** (scale.md (9), balance.tex eq:Zmean, eq:Zslot), at near-critical rows with all
children live and `b = 1`: for `2 ≤ p₁ ≤ 2 + τ`, with `σ = ±1`,
`E Z ≤ 1 + σ p₁ g - c m² + C v`, `|E Z - 1| ≤ C(|g| + m² + v)`, and
`Z = 1 + σ p₁ (i - (d-1)/2) m + R_i` with `‖R‖₂ ≤ C(√v + m²)` (0-based position `i`). -/
theorem taylor_far (hd : 2 ≤ d) : ∃ τ c C δ₁ : ℝ, 0 < τ ∧ 0 < c ∧ 0 < δ₁ ∧
    ∀ p1 : ℝ, 2 ≤ p1 → p1 ≤ 2 + τ → ∀ (N : ℕ) (T : DeletionTree d N) (t : ℕ) (w : Word d t),
      T.live w → (∀ ℓ, T.live (ext w ℓ)) → (∀ π j, |T.xc w π j| ≤ δ₁) →
      ∀ plus : Bool,
        let σ : ℝ := if plus then 1 else -1
        let Z := fun ℓ => T.Zmul plus p1 (fun _ _ _ => 1) t w ℓ
        avgL Z ≤ 1 + σ * p1 * T.gSib w - c * T.mv w ^ 2 + C * T.vDev w ∧
        |avgL Z - 1| ≤ C * (|T.gSib w| + T.mv w ^ 2 + T.vDev w) ∧
        avgL (fun ℓ => (Z ℓ - 1 - σ * p1 * (((ℓ.2 : ℕ) : ℝ) - ((d : ℝ) - 1) / 2) * T.mv w) ^ 2) ≤
          (C * (Real.sqrt (T.vDev w) + T.mv w ^ 2)) ^ 2 := by
  have hD : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨δ₀, C, hδ₀, hC, hab⟩ := tf_abstract hd (400 * (d : ℝ) ^ 6) (by positivity)
  have hδc : 0 < 1 / (16 * (d : ℝ) ^ 2) := by positivity
  refine ⟨1 / 2, 1 / 16, C, min δ₀ (1 / (16 * (d : ℝ) ^ 2)), by norm_num, by norm_num,
    lt_min hδ₀ hδc, ?_⟩
  intro p1 hp1 hp2 N T t w hw hall hsmall plus
  have hδ1pos : 0 < min δ₀ (1 / (16 * (d : ℝ) ^ 2)) := lt_min hδ₀ hδc
  have hrow := T.tf_row hd w hw hδ1pos (min_le_right _ _) hsmall
  have hσ : |(if plus then (1 : ℝ) else -1)| = 1 := by cases plus <;> simp
  have hZ : ∀ ℓ, T.Zmul plus p1 (fun _ _ _ => 1) t w ℓ =
      Real.exp (p1 * ((if plus then (1 : ℝ) else -1) * tfIota d ℓ * T.mv w +
        tfW (T.xc w) (T.mv w) plus ℓ)) := by
    intro ℓ
    unfold DeletionTree.Zmul
    rw [if_pos (hall ℓ)]
    cases plus
    · simp only [Bool.false_eq_true, if_false, Real.log_one, sub_zero,
        T.tf_Uminus hd w hw ℓ (hall ℓ)]
      ring_nf
    · simp only [if_true, Real.log_one, add_zero, T.tf_Uplus hd w hw ℓ (hall ℓ)]
      ring_nf
  obtain ⟨h1, h2, h3⟩ := hab (min δ₀ (1 / (16 * (d : ℝ) ^ 2))) hδ1pos (min_le_left _ _) p1 hp1
    (by linarith) (if plus then 1 else -1) (T.mv w) (T.gSib w) (T.vDev w)
    (tfW (T.xc w) (T.mv w) plus) hσ (hrow.m_le hd) (am_avgL_nonneg fun ℓ => sq_nonneg _)
    (hrow.W_mean hd plus) (hrow.W_sq hd plus) (hrow.W_iota hd plus) (hrow.W_sup hd plus)
  simp only [hZ]
  exact ⟨h1, h2, h3⟩

open Classical in
/-- The positive part of the one-step drift excess of `Z · Q`:
`e'(w) = (E_ℓ[Z Q(child) 1_live] - Q(w))_+`, so that `E[Z Q_i] ≤ Q + e'` (scale.md (7)). -/
noncomputable def potDefect (Zm : Factor d) (Q : Fn d) : Fn d := fun t w =>
  max 0 (avgL (fun ℓ => if T.live (ext w ℓ) then Zm t w ℓ * Q (t + 1) (ext w ℓ) else 0) - Q t w)

end DeletionTree

/-! ## The potential argument (scale.md (7)–(10)) -/

namespace DirectedProblem

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- The potential `Q = F(h) - K φ_{δ₀}(x)` (scale.md line 165). -/
noncomputable def Qpot (hd : 2 ≤ d) (R M : ℕ) (α β K δ₀ : ℝ) : Fn d := fun t w =>
  Fpot α β (P.hPot hd R M t w) - K * phiTr d δ₀ ((P.toTree hd).xv w)

open Classical in
/-- The one-step drift excess `E_ℓ[Z Q(child) 1_live] - Q` (its positive part is `potDefect`). -/
noncomputable def driftExc (hd : 2 ≤ d) (plus : Bool) (p1 : ℝ) (b : Factor d) (R M : ℕ)
    (α β K δ₀ : ℝ) : Fn d := fun t w =>
  avgL (fun ℓ => if P.live (ext w ℓ) then
      (P.toTree hd).Zmul plus p1 b t w ℓ * P.Qpot hd R M α β K δ₀ (t + 1) (ext w ℓ) else 0) -
    P.Qpot hd R M α β K δ₀ t w

theorem potDefect_eq (hd : 2 ≤ d) (plus : Bool) (p1 : ℝ) (b : Factor d) (R M : ℕ)
    (α β K δ₀ : ℝ) (t : ℕ) (w : Word d t) :
    (P.toTree hd).potDefect ((P.toTree hd).Zmul plus p1 b) (P.Qpot hd R M α β K δ₀) t w =
      max 0 (P.driftExc hd plus p1 b R M α β K δ₀ t w) := rfl

end DirectedProblem

/-! ### Row inequalities of scale.md §5 (the content of `scale_potential`)

`pot_rows` packages, for constants fixed in the order of scale.md (`ρ < α`, `β`, `K`, `δ₀`, `s`),
the three row-level estimates:
* **Q-bounds**: `f₀/2 ≤ Q ≤ 1` on live rows (`φ ≤ Cδ₀` on the attainable range);
* **the ideal multiplier on nonfar rows**: `E[w^{1+s} Q_i] ≤ Q + Cc·J_R/√(M+1)` (close rows: the
  augmented-law Jensen with the exact quadratic remainder, `|w - l| ≤ ζ_M`, the `φ`-drift with the
  Lipschitz bound and `E(w-1)² ≤ C D`, `E(x_i-x)² ≤ C D`; rows with `J_R = 0`: `E h_i = h + H`,
  `Var w ≤ C v`, the strict `φ`-drift `c v` absorbing the covariance, `R ≥ Rφ` so that `φ = u²`;
  the exponent refinement `|E b(w) Q_i| ≤ s(C D + C E w(h_i-h)²)`, `b(w) = w^{1+s} - w`);
* **far rows** (scale.md (10)): `E[Z Q_i] - Q ≤ Cf((2|g| - ρH)_+ + δ E_h)` when every child log
  vacancy is at most `δ ≤ δf` in absolute value (`taylor_far`, the centred index paired with
  `F(h_i)` costs `C E_h`, the `φ`-part of (10), and `(p₁ + CKδ₀)ρ/2 ≤ α`).
-/

/-- Children of a far row have small log vacancies (`near_fixed_point`). -/
theorem pot_far_x {d : ℕ} (hd : 2 ≤ d) : ∃ Cx : ℝ, 0 ≤ Cx ∧ ∀ (N : ℕ) (T : DeletionTree d N)
    (Nf t : ℕ) (w : Word d t), T.live w → T.FullR (Nf + 1) w → ∀ π j,
      |T.xc w π j| ≤ Cx / Real.sqrt (Nf + 1) := by
  obtain ⟨C, hC⟩ := near_fixed_point hd
  have hl := lamc_pos hd
  have hq := qd_pos hd
  have hq1 := qd_lt_one hd
  set c₀ : ℝ := 1 / (1 + lamc d) with hc₀
  have hc₀p : 0 < c₀ := by positivity
  refine ⟨|C| / min c₀ (qd d), by positivity, ?_⟩
  intro N T Nf t w hw hF π j
  have hF' := hF (π, j)
  obtain ⟨hl', hFc⟩ := hF'
  have hz := hC N T _ _ hl' Nf hFc
  have hzc : T.zc w π j = T.z (ext w (π, j)) := by unfold zc; rw [if_pos hl']
  have hz0 : c₀ ≤ T.z (ext w (π, j)) := T.am_z_ge hd _ hl'
  have hm : 0 < min c₀ (qd d) := lt_min hc₀p hq
  unfold xc
  rw [hzc, Real.log_div (by linarith) hq.ne']
  -- |log a - log b| ≤ |a - b| / min a b
  have half : ∀ a b : ℝ, 0 < a → a ≤ b → Real.log b - Real.log a ≤ (b - a) / a := by
    intro a b ha hab
    have hb : 0 < b := lt_of_lt_of_le ha hab
    have h1 := Real.log_le_sub_one_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne'] at h1
    have h2 : b / a - 1 = (b - a) / a := by field_simp
    linarith
  have key : ∀ a b : ℝ, 0 < a → 0 < b → |Real.log a - Real.log b| ≤ |a - b| / min a b := by
    intro a b ha hb
    rcases le_total a b with hab | hab
    · have h1 : |Real.log a - Real.log b| = Real.log b - Real.log a := by
        rw [abs_sub_comm]; exact abs_of_nonneg (by linarith [Real.log_le_log ha hab])
      have h2 : |a - b| = b - a := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
      rw [min_eq_left hab, h1, h2]; exact half a b ha hab
    · have h1 : |Real.log a - Real.log b| = Real.log a - Real.log b :=
        abs_of_nonneg (by linarith [Real.log_le_log hb hab])
      have h2 : |a - b| = a - b := abs_of_nonneg (by linarith)
      rw [min_eq_right hab, h1, h2]; exact half b a hb hab
  refine le_trans (key _ _ (by linarith) hq) ?_
  have hmin : min c₀ (qd d) ≤ min (T.z (ext w (π, j))) (qd d) := min_le_min hz0 le_rfl
  have hsq : 0 < Real.sqrt ((Nf : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  calc |T.z (ext w (π, j)) - qd d| / min (T.z (ext w (π, j))) (qd d)
      ≤ |T.z (ext w (π, j)) - qd d| / min c₀ (qd d) :=
        div_le_div_of_nonneg_left (abs_nonneg _) hm hmin
    _ ≤ (|C| / Real.sqrt ((Nf : ℝ) + 1)) / min c₀ (qd d) := by
        apply div_le_div_of_nonneg_right _ hm.le
        exact le_trans hz (div_le_div_of_nonneg_right (le_abs_self C) hsq.le)
    _ = |C| / min c₀ (qd d) / Real.sqrt ((Nf : ℝ) + 1) := by ring

/-! ### Proof of the row inequalities (`pot_rows`) -/

section PotScalar

variable {d : ℕ}

theorem pr_gS_lip (hd : 2 ≤ d) (a b : ℝ) : |s1gS d a - s1gS d b| ≤ d * |a - b| := by
  have hdp := s1_dpos hd
  have hq := qd_pos hd
  have key : ∀ a b : ℝ, a ≤ b → s1gS d b - s1gS d a ≤ d * (b - a) := by
    intro a b hab
    unfold s1gS
    have h1 := s1_gS_arg_pos hd a
    have h2 := s1_gS_arg_pos hd b
    rw [← Real.log_div h2.ne' h1.ne']
    have hle : (qd d + Real.exp (d * b) / d) / (qd d + Real.exp (d * a) / d) ≤
        Real.exp (d * (b - a)) := by
      rw [div_le_iff₀ h1]
      have he1 : 1 ≤ Real.exp (d * (b - a)) := Real.one_le_exp (by nlinarith)
      have he2 : Real.exp (d * (b - a)) * (Real.exp (d * a) / d) = Real.exp (d * b) / d := by
        rw [mul_div_assoc', ← Real.exp_add]; ring_nf
      nlinarith
    calc Real.log ((qd d + Real.exp (d * b) / d) / (qd d + Real.exp (d * a) / d))
        ≤ Real.log (Real.exp (d * (b - a))) := Real.log_le_log (div_pos h2 h1) hle
      _ = d * (b - a) := Real.log_exp _
  rcases le_total a b with hab | hab
  · have h0 := s1_gS_mono hd hab
    rw [abs_sub_comm, abs_of_nonneg (by linarith), abs_sub_comm, abs_of_nonneg (by linarith)]
    exact key a b hab
  · have h0 := s1_gS_mono hd hab
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    exact key b a hab

theorem pr_u_lip (hd : 2 ≤ d) (a b : ℝ) : |uScal d a - uScal d b| ≤ d * |a - b| := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  rw [s1_uScal_eq_max hd, s1_uScal_eq_max hd]
  have hg := pr_gS_lip hd a b
  have h1 : |(-a) - (-b)| ≤ d * |a - b| := by
    rw [show (-a) - (-b) = -(a - b) by ring, abs_neg]; nlinarith [abs_nonneg (a - b)]
  calc |max (-a) (s1gS d a) - max (-b) (s1gS d b)|
      ≤ max |(-a) - (-b)| |s1gS d a - s1gS d b| := abs_max_sub_max_le_max _ _ _ _
    _ ≤ d * |a - b| := max_le h1 hg

theorem pr_Psi_lip {δ r r' : ℝ} (hδ : 0 ≤ δ) (hr : 0 ≤ r) (hr' : 0 ≤ r') :
    |s1Psi δ r - s1Psi δ r'| ≤ 2 * δ * |r - r'| := by
  have key : ∀ a b : ℝ, 0 ≤ a → a ≤ b → 0 ≤ s1Psi δ b - s1Psi δ a ∧
      s1Psi δ b - s1Psi δ a ≤ 2 * δ * (b - a) := by
    intro a b ha hab
    unfold s1Psi
    set A := max (δ - a) 0
    set B := max (δ - b) 0
    have hA0 : 0 ≤ A := le_max_right _ _
    have hB0 : 0 ≤ B := le_max_right _ _
    have hBA : B ≤ A := max_le_max (by linarith) le_rfl
    have hAB : A - B ≤ b - a := by
      have : A ≤ B + (b - a) := max_le (by linarith [le_max_left (δ - b) 0]) (by linarith)
      linarith
    have hAd : A ≤ δ := max_le (by linarith) hδ
    constructor
    · nlinarith
    · nlinarith
  rcases le_total r r' with h | h
  · obtain ⟨h1, h2⟩ := key r r' hr h
    rw [abs_sub_comm, abs_of_nonneg h1, abs_sub_comm, abs_of_nonneg (by linarith)]; exact h2
  · obtain ⟨h1, h2⟩ := key r' r hr' h
    rw [abs_of_nonneg h1, abs_of_nonneg (by linarith)]; exact h2

theorem pr_phi_lip (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 ≤ δ) (a b : ℝ) :
    |phiTr d δ a - phiTr d δ b| ≤ 2 * δ * d * |a - b| := by
  rw [s1_phiTr_eq, s1_phiTr_eq]
  calc |s1Psi δ (uScal d a) - s1Psi δ (uScal d b)| ≤ 2 * δ * |uScal d a - uScal d b| :=
        pr_Psi_lip hδ (s1_uScal_nonneg hd a) (s1_uScal_nonneg hd b)
    _ ≤ 2 * δ * (d * |a - b|) := mul_le_mul_of_nonneg_left (pr_u_lip hd a b) (by positivity)
    _ = 2 * δ * d * |a - b| := by ring

theorem pr_phi_nonneg (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ) : 0 ≤ phiTr d δ x := by
  have hu := s1_uScal_nonneg hd x
  unfold phiTr
  split_ifs with h
  · positivity
  · push Not at h; nlinarith

theorem pr_phi_zero {δ : ℝ} (hδ : 0 ≤ δ) : phiTr d δ 0 = 0 := by
  unfold phiTr uScal; simp [hδ]

theorem pr_phi_le (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ) : phiTr d δ x ≤ 2 * δ * d * |x| := by
  have h := pr_phi_lip hd hδ x 0
  rw [pr_phi_zero hδ, sub_zero, sub_zero] at h
  exact le_trans (le_abs_self _) h

theorem pr_fScal_le (hd : 2 ≤ d) (m : ℝ) : |fScal d m| ≤ d * |m| := by
  have h := pr_gS_lip hd m 0
  rw [s1_gS_zero hd, sub_zero, sub_zero] at h
  rw [s1_fScal_eq, abs_neg]; exact h

theorem pr_exp_sub_le (a b : ℝ) : Real.exp b - Real.exp a ≤ Real.exp b * (b - a) := by
  have h := Real.add_one_le_exp (a - b)
  have : Real.exp b * Real.exp (a - b) = Real.exp a := by rw [← Real.exp_add]; ring_nf
  nlinarith [Real.exp_pos b]

end PotScalar


section PotRow

variable {d : ℕ}

theorem pr_log_lip {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |Real.log a - Real.log b| ≤ |a - b| / min a b := by
  have half : ∀ a b : ℝ, 0 < a → a ≤ b → Real.log b - Real.log a ≤ (b - a) / a := by
    intro a b ha hab
    have hb : 0 < b := lt_of_lt_of_le ha hab
    have h1 := Real.log_le_sub_one_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne'] at h1
    have h2 : b / a - 1 = (b - a) / a := by field_simp
    linarith
  rcases le_total a b with hab | hab
  · have h1 : |Real.log a - Real.log b| = Real.log b - Real.log a := by
      rw [abs_sub_comm]; exact abs_of_nonneg (by linarith [Real.log_le_log ha hab])
    have h2 : |a - b| = b - a := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
    rw [min_eq_left hab, h1, h2]; exact half a b ha hab
  · have h1 : |Real.log a - Real.log b| = Real.log a - Real.log b :=
      abs_of_nonneg (by linarith [Real.log_le_log hb hab])
    have h2 : |a - b| = a - b := abs_of_nonneg (by linarith)
    rw [min_eq_right hab, h1, h2]; exact half b a hb hab

/-- `E_ℓ x_ℓ = m`. -/
theorem pr_avg_xc (hd : 2 ≤ d) {N : ℕ} (T : DeletionTree d N) {t : ℕ} (w : Word d t)
    (hw : T.live w) : avgL (fun ℓ : Letter d => T.xc w ℓ.1 ℓ.2) = T.mv w := by
  rw [am_avgL_eq]
  have hπ : ∀ π : Equiv.Perm (Fin d), ∑ i, T.xc w π i = (d : ℝ) * T.mv w := by
    intro π
    have h := T.mv_eq hd w hw π
    have hdp := s1_dpos hd
    field_simp at h ⊢; linarith
  simp only [hπ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  have hc := am_card_pos hd
  push_cast at hc ⊢
  field_simp

theorem pr_Ew_le (hd : 2 ≤ d) {N : ℕ} (T : DeletionTree d N) {t : ℕ} (w : Word d t)
    (hw : T.live w) : avgL (T.angW w) ≤ 1 := by
  have h1 := am_avgL_sq_le_one hd N T t w hw
  have h3 := am_var_eq hd (T.angW w)
  have h4 : 0 ≤ avgL (fun ℓ => (T.angW w ℓ - avgL (T.angW w)) ^ 2) :=
    am_avgL_nonneg fun ℓ => sq_nonneg _
  nlinarith

theorem pr_sum_avg_le {f g : Letter d → ℝ} {K : ℝ}
    (h : ∀ π : Equiv.Perm (Fin d), ∑ i, f (π, i) ≤ K * ∑ i, g (π, i)) : avgL f ≤ K * avgL g := by
  rw [am_avgL_eq, am_avgL_eq]
  have hc : (0 : ℝ) ≤ (((d.factorial * d : ℕ) : ℝ))⁻¹ := by positivity
  calc (((d.factorial * d : ℕ) : ℝ))⁻¹ * ∑ π, ∑ i, f (π, i)
      ≤ (((d.factorial * d : ℕ) : ℝ))⁻¹ * ∑ π, K * ∑ i, g (π, i) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π _ => h π) hc
    _ = K * ((((d.factorial * d : ℕ) : ℝ))⁻¹ * ∑ π, ∑ i, g (π, i)) := by
        rw [← Finset.mul_sum]; ring

/-- `E(w-1)² ≤ Ka (1 - E w)`. -/
theorem pr_dev (hd : 2 ≤ d) : ∃ Ka : ℝ, 0 ≤ Ka ∧ ∀ (N : ℕ) (T : DeletionTree d N) (t : ℕ)
    (w : Word d t), T.live w →
      avgL (fun ℓ => (T.angW w ℓ - 1) ^ 2) ≤ Ka * (1 - avgL (T.angW w)) := by
  obtain ⟨κ, K, hκ, hK, hrow⟩ := am_row_local hd
  refine ⟨2 * K, by positivity, fun N T t w hw => ?_⟩
  have h1 : avgL (fun ℓ => (T.angW w ℓ - 1) ^ 2) ≤ K * avgL (fun ℓ => 1 - T.angW w ℓ ^ 2) :=
    pr_sum_avg_le fun π => (hrow N T t w hw π).2
  have h2 : avgL (fun ℓ => 1 - T.angW w ℓ ^ 2) = 1 - avgL (fun ℓ => T.angW w ℓ ^ 2) := by
    rw [am_avgL_sub, am_avgL_const hd]
  have h3 : avgL (fun ℓ => (T.angW w ℓ - 1) ^ 2) =
      avgL (fun ℓ => T.angW w ℓ ^ 2) - 2 * avgL (T.angW w) + 1 := by
    have e : (fun ℓ => (T.angW w ℓ - 1) ^ 2) =
        fun ℓ => (T.angW w ℓ ^ 2 + (-2) * T.angW w ℓ) + 1 := by funext ℓ; ring
    rw [e, am_avgL_add, am_avgL_add, am_avgL_smul, am_avgL_const hd]; ring
  have h4 : 0 ≤ avgL (fun ℓ => (T.angW w ℓ - 1) ^ 2) := am_avgL_nonneg fun ℓ => sq_nonneg _
  rw [h2] at h1
  nlinarith

/-- Uniform bound on log vacancies. -/
theorem pr_xbound (hd : 2 ≤ d) : ∃ xb : ℝ, 0 ≤ xb ∧ ∀ (N : ℕ) (T : DeletionTree d N) (t : ℕ)
    (w : Word d t), (∀ π j, |T.xc w π j| ≤ xb) ∧ (T.live w → |T.xv w| ≤ xb) := by
  have hl := lamc_pos hd
  have hq := qd_pos hd
  set A := |Real.log (1 / (1 + lamc d) / qd d)| + |Real.log (1 / qd d)| with hA
  refine ⟨A, by positivity, fun N T t w => ⟨fun π j => ?_, fun hw => ?_⟩⟩
  · exact sm_abs_log_le (by positivity) (div_le_div_of_nonneg_right (T.am_zc_ge hd w π j) hq.le)
      (div_le_div_of_nonneg_right (T.zc_le_one w π j) hq.le)
  · exact sm_abs_log_le (by positivity) (div_le_div_of_nonneg_right (T.am_z_ge hd w hw) hq.le)
      (div_le_div_of_nonneg_right (T.z_le_one w hw) hq.le)

/-- `E(x_ℓ - x)² ≤ Cx (1 - E w)`. -/
theorem pr_x_dev (hd : 2 ≤ d) : ∃ Cx : ℝ, 0 ≤ Cx ∧ ∀ (N : ℕ) (T : DeletionTree d N) (t : ℕ)
    (w : Word d t), T.live w →
      avgL (fun ℓ => (T.xc w ℓ.1 ℓ.2 - T.xv w) ^ 2) ≤ Cx * (1 - avgL (T.angW w)) := by
  obtain ⟨κ, K, hκ, hK, hrow⟩ := am_row_local hd
  have hl := lamc_pos hd
  have hq := qd_pos hd
  have hdp := s1_dpos hd
  set c₀ : ℝ := min (1 / (1 + lamc d)) (qd d) with hc₀
  have hc₀p : 0 < c₀ := lt_min (by positivity) hq
  set L : ℝ := 1 / c₀ with hL
  refine ⟨(2 + 2 * (d : ℝ) ^ 2) * (2 * L ^ 2 / κ), by positivity, fun N T t w hw => ?_⟩
  -- each child: |x_ℓ| ≤ L |p_ℓ - 1/d|
  have hxl : ∀ π i, T.xc w π i ^ 2 ≤ L ^ 2 * ((1 - T.zc w π i) - 1 / d) ^ 2 := by
    intro π i
    have hz0 : 1 / (1 + lamc d) ≤ T.zc w π i := T.am_zc_ge hd w π i
    have hzp : 0 < T.zc w π i := T.zc_pos w π i
    have h := pr_log_lip hzp hq
    have hmin : c₀ ≤ min (T.zc w π i) (qd d) := min_le_min hz0 le_rfl
    have e1 : T.xc w π i = Real.log (T.zc w π i) - Real.log (qd d) := by
      unfold xc; rw [Real.log_div hzp.ne' hq.ne']
    have e2 : |T.zc w π i - qd d| = |(1 - T.zc w π i) - 1 / d| := by
      rw [← abs_neg]; congr 1; unfold qd; field_simp; ring
    have h' : |T.xc w π i| ≤ L * |(1 - T.zc w π i) - 1 / d| := by
      rw [e1, ← e2, hL]
      refine le_trans h ?_
      rw [div_eq_mul_inv, one_div, mul_comm]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hc₀p hmin) (abs_nonneg _)
    have := mul_self_le_mul_self (abs_nonneg _) h'
    rw [← sq, ← sq, sq_abs, mul_pow, sq_abs] at this
    exact this
  -- E x² ≤ (2L²/κ)(1 - E w)
  have hEx2 : avgL (fun ℓ => T.xc w ℓ.1 ℓ.2 ^ 2) ≤ (2 * L ^ 2 / κ) * (1 - avgL (T.angW w)) := by
    have h1 : avgL (fun ℓ => T.xc w ℓ.1 ℓ.2 ^ 2) ≤
        (L ^ 2 / κ) * avgL (fun ℓ => 1 - T.angW w ℓ ^ 2) := by
      refine pr_sum_avg_le fun π => ?_
      have hr := (hrow N T t w hw π).1
      calc ∑ i, T.xc w π i ^ 2 ≤ ∑ i, L ^ 2 * ((1 - T.zc w π i) - 1 / d) ^ 2 :=
            Finset.sum_le_sum fun i _ => hxl π i
        _ = L ^ 2 / κ * (κ * ∑ i, ((1 - T.zc w π i) - 1 / d) ^ 2) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            field_simp
        _ ≤ L ^ 2 / κ * ∑ i, (1 - T.angW w (π, i) ^ 2) :=
            mul_le_mul_of_nonneg_left hr (by positivity)
    have h2 : avgL (fun ℓ => 1 - T.angW w ℓ ^ 2) ≤ 2 * (1 - avgL (T.angW w)) := by
      rw [am_avgL_sub, am_avgL_const hd]
      have h3 : 0 ≤ avgL (fun ℓ => (T.angW w ℓ - 1) ^ 2) := am_avgL_nonneg fun ℓ => sq_nonneg _
      have e : (fun ℓ => (T.angW w ℓ - 1) ^ 2) =
          fun ℓ => (T.angW w ℓ ^ 2 + (-2) * T.angW w ℓ) + 1 := by funext ℓ; ring
      rw [e, am_avgL_add, am_avgL_add, am_avgL_smul, am_avgL_const hd] at h3
      linarith
    calc avgL (fun ℓ => T.xc w ℓ.1 ℓ.2 ^ 2) ≤ (L ^ 2 / κ) * avgL (fun ℓ => 1 - T.angW w ℓ ^ 2) := h1
      _ ≤ (L ^ 2 / κ) * (2 * (1 - avgL (T.angW w))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (2 * L ^ 2 / κ) * (1 - avgL (T.angW w)) := by ring
  -- parent: |x| ≤ d |m|, m² ≤ E x²
  have hm2 : T.mv w ^ 2 ≤ avgL (fun ℓ => T.xc w ℓ.1 ℓ.2 ^ 2) := by
    have h1 := am_var_eq hd (fun ℓ : Letter d => T.xc w ℓ.1 ℓ.2)
    have h2 : 0 ≤ avgL (fun ℓ : Letter d => (T.xc w ℓ.1 ℓ.2 -
        avgL (fun ℓ : Letter d => T.xc w ℓ.1 ℓ.2)) ^ 2) := am_avgL_nonneg fun ℓ => sq_nonneg _
    rw [pr_avg_xc hd T w hw] at h1 h2
    linarith
  have hx2 : T.xv w ^ 2 ≤ (d : ℝ) ^ 2 * T.mv w ^ 2 := by
    rw [s1_xv_eq hd T w hw]
    have h := pr_fScal_le hd (T.mv w)
    have := mul_self_le_mul_self (abs_nonneg _) h
    rw [← sq, ← sq, sq_abs, mul_pow, sq_abs] at this
    exact this
  have hsplit : avgL (fun ℓ => (T.xc w ℓ.1 ℓ.2 - T.xv w) ^ 2) ≤
      2 * avgL (fun ℓ => T.xc w ℓ.1 ℓ.2 ^ 2) + 2 * T.xv w ^ 2 := by
    have : ∀ ℓ : Letter d, (T.xc w ℓ.1 ℓ.2 - T.xv w) ^ 2 ≤
        2 * T.xc w ℓ.1 ℓ.2 ^ 2 + 2 * T.xv w ^ 2 := fun ℓ => by
      nlinarith [sq_nonneg (T.xc w ℓ.1 ℓ.2 + T.xv w)]
    refine le_trans (am_avgL_mono this) (le_of_eq ?_)
    rw [am_avgL_add, am_avgL_smul, am_avgL_const hd]
  have hD : 0 ≤ 1 - avgL (T.angW w) := by linarith [pr_Ew_le hd T w hw]
  nlinarith

end PotRow





section PotAbstract

variable {d : ℕ}

theorem pa_avgL_mul_const (f : Letter d → ℝ) (c : ℝ) :
    avgL (fun ℓ => f ℓ * c) = avgL f * c := by
  unfold avgL; rw [← Finset.sum_mul]; ring

/-- (AL1) Jensen with the exact quadratic remainder on the augmented law (close rows). -/
theorem pa_jensen (l hc : Letter d → ℝ) {h H aold α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hh0 : 0 ≤ h) (hH : 0 ≤ H) (ha0 : 0 ≤ aold) (haa : aold ≤ 1 - avgL l)
    (hid : avgL (fun ℓ => l ℓ * hc ℓ) = h + H - aold) :
    avgL (fun ℓ => l ℓ * Fpot α β (hc ℓ)) ≤ Fpot α β h - α * H - (1 - α - β) * (1 - avgL l) -
      β * avgL (fun ℓ => l ℓ * (hc ℓ - h) ^ 2) := by
  have e1 : avgL (fun ℓ => l ℓ * Fpot α β (hc ℓ)) =
      avgL l - α * avgL (fun ℓ => l ℓ * hc ℓ) - β * avgL (fun ℓ => l ℓ * hc ℓ ^ 2) := by
    unfold Fpot
    have e : (fun ℓ => l ℓ * (1 - α * hc ℓ - β * hc ℓ ^ 2)) =
        fun ℓ => (l ℓ + (-α) * (l ℓ * hc ℓ)) + (-β) * (l ℓ * hc ℓ ^ 2) := by funext ℓ; ring
    rw [e, am_avgL_add, am_avgL_add, am_avgL_smul, am_avgL_smul]; ring
  have e2 : avgL (fun ℓ => l ℓ * (hc ℓ - h) ^ 2) =
      avgL (fun ℓ => l ℓ * hc ℓ ^ 2) - 2 * h * avgL (fun ℓ => l ℓ * hc ℓ) + h ^ 2 * avgL l := by
    have e : (fun ℓ => l ℓ * (hc ℓ - h) ^ 2) =
        fun ℓ => (l ℓ * hc ℓ ^ 2 + (-2 * h) * (l ℓ * hc ℓ)) + h ^ 2 * l ℓ := by funext ℓ; ring
    rw [e, am_avgL_add, am_avgL_add, am_avgL_smul, am_avgL_smul]; ring
  rw [e1]
  rw [hid] at e2 ⊢
  unfold Fpot
  have hp1 : 0 ≤ (1 - avgL l - aold) * (α + β + β * h ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have hp2 : 0 ≤ aold * (β * (1 - h) ^ 2) := mul_nonneg ha0 (by positivity)
  have hp3 : 0 ≤ β * h * H := by positivity
  nlinarith

/-- (AL3) The `φ`-part with a nonnegative drift: `E[w φ(x_i)] ≥ E φ(x_i) - φ(x) + φ(x) - Cδ₀D`. -/
theorem pa_phi_part (w φc : Letter d → ℝ) {φx D Ka Cx Lφ xb : ℝ} (hd : 2 ≤ d)
    (hD : D = 1 - avgL w) (hLφ : 0 < Lφ) (hφx : φx ≤ xb)
    (hKa : avgL (fun ℓ => (w ℓ - 1) ^ 2) ≤ Ka * D)
    (hCx : avgL (fun ℓ => (φc ℓ - φx) ^ 2) ≤ Lφ ^ 2 * (Cx * D)) (hD0 : 0 ≤ D) :
    avgL φc - Lφ * (Ka + Cx) * D - xb * D ≤ avgL (fun ℓ => w ℓ * φc ℓ) := by
  have e : avgL (fun ℓ => w ℓ * φc ℓ) = avgL φc + avgL (fun ℓ => (w ℓ - 1) * (φc ℓ - φx)) - D * φx := by
    have e0 : (fun ℓ => w ℓ * φc ℓ) = fun ℓ => (φc ℓ + (w ℓ - 1) * (φc ℓ - φx)) + φx * w ℓ + (-φx) := by
      funext ℓ; ring
    rw [e0, am_avgL_add, am_avgL_add, am_avgL_add, am_avgL_smul, am_avgL_const hd, hD]; ring
  rw [e]
  have hpos := hLφ
  · have hsc : avgL (fun ℓ => (w ℓ - 1) * (φc ℓ - φx)) ≥
        -(Lφ * avgL (fun ℓ => (w ℓ - 1) ^ 2) + avgL (fun ℓ => (φc ℓ - φx) ^ 2) / Lφ) / 2 := by
      have : ∀ ℓ, -((Lφ * (w ℓ - 1) ^ 2 + (φc ℓ - φx) ^ 2 / Lφ) / 2) ≤ (w ℓ - 1) * (φc ℓ - φx) :=
        fun ℓ => by
          have h1 : 0 ≤ (Lφ * (w ℓ - 1) + (φc ℓ - φx)) ^ 2 / Lφ := by positivity
          have h2 : (Lφ * (w ℓ - 1) + (φc ℓ - φx)) ^ 2 / Lφ =
              Lφ * (w ℓ - 1) ^ 2 + 2 * ((w ℓ - 1) * (φc ℓ - φx)) + (φc ℓ - φx) ^ 2 / Lφ := by
            field_simp; ring
          linarith
      have h2 := am_avgL_mono this
      have e3 : avgL (fun ℓ => -((Lφ * (w ℓ - 1) ^ 2 + (φc ℓ - φx) ^ 2 / Lφ) / 2)) =
          -(Lφ * avgL (fun ℓ => (w ℓ - 1) ^ 2) + avgL (fun ℓ => (φc ℓ - φx) ^ 2) / Lφ) / 2 := by
        have e4 : (fun ℓ => -((Lφ * (w ℓ - 1) ^ 2 + (φc ℓ - φx) ^ 2 / Lφ) / 2)) =
            fun ℓ => (-Lφ / 2) * (w ℓ - 1) ^ 2 + (-1 / (2 * Lφ)) * (φc ℓ - φx) ^ 2 := by
          funext ℓ; field_simp; ring
        rw [e4, am_avgL_add, am_avgL_smul, am_avgL_smul]; field_simp; ring
      linarith
    have h4 : avgL (fun ℓ => (φc ℓ - φx) ^ 2) / Lφ ≤ Lφ * (Cx * D) := by
      rw [div_le_iff₀ hpos]; nlinarith
    have h5 : Lφ * avgL (fun ℓ => (w ℓ - 1) ^ 2) ≤ Lφ * (Ka * D) :=
      mul_le_mul_of_nonneg_left hKa hLφ.le
    have hKaD : 0 ≤ Ka * D := le_trans (am_avgL_nonneg fun ℓ => sq_nonneg _) hKa
    have hCxD : 0 ≤ Cx * D := by
      have h0 : 0 ≤ Lφ ^ 2 * (Cx * D) := le_trans (am_avgL_nonneg fun ℓ => sq_nonneg _) hCx
      exact nonneg_of_mul_nonneg_right (by rwa [mul_comm] at h0) (by positivity)
    have hX : 0 ≤ Lφ * (Ka * D) + Lφ * (Cx * D) :=
      add_nonneg (mul_nonneg hLφ.le hKaD) (mul_nonneg hLφ.le hCxD)
    have hDφ : D * φx ≤ xb * D := by nlinarith
    have hgoal : Lφ * (Ka + Cx) * D = Lφ * (Ka * D) + Lφ * (Cx * D) := by ring
    linarith

/-- AM-GM on letters: `E[fg] ≤ (η/2) E f² + (1/(2η)) E g²`. -/
theorem pa_amgm (f g : Letter d → ℝ) {η : ℝ} (hη : 0 < η) :
    avgL (fun ℓ => f ℓ * g ℓ) ≤ η / 2 * avgL (fun ℓ => f ℓ ^ 2) + 1 / (2 * η) * avgL (fun ℓ => g ℓ ^ 2) := by
  have : ∀ ℓ, f ℓ * g ℓ ≤ η / 2 * f ℓ ^ 2 + 1 / (2 * η) * g ℓ ^ 2 := fun ℓ => by
    have h1 : 0 ≤ (η * f ℓ - g ℓ) ^ 2 / (2 * η) := by positivity
    have h2 : (η * f ℓ - g ℓ) ^ 2 / (2 * η) = η / 2 * f ℓ ^ 2 - f ℓ * g ℓ + 1 / (2 * η) * g ℓ ^ 2 := by
      field_simp; ring
    linarith
  refine le_trans (am_avgL_mono this) (le_of_eq ?_)
  rw [am_avgL_add, am_avgL_smul, am_avgL_smul]

theorem pa_F_lip {α β a b : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) : (Fpot α β a - Fpot α β b) ^ 2 ≤ (α + 2 * β) ^ 2 * (a - b) ^ 2 := by
  unfold Fpot
  have e : 1 - α * a - β * a ^ 2 - (1 - α * b - β * b ^ 2) = -(α + β * (a + b)) * (a - b) := by ring
  rw [e, mul_pow, neg_sq]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply pow_le_pow_left₀ (by positivity)
  nlinarith

theorem pa_F_ge {α β a : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    1 - α - β ≤ Fpot α β a ∧ Fpot α β a ≤ 1 := by
  unfold Fpot
  have h1 : α * a ≤ α := mul_le_of_le_one_right hα ha1
  have h2 : a ^ 2 ≤ 1 := by nlinarith
  have h3 : β * a ^ 2 ≤ β := mul_le_of_le_one_right hβ h2
  constructor <;> nlinarith [mul_nonneg hα ha0, mul_nonneg hβ (sq_nonneg a)]

/-- (AL4) The exponent refinement through Bernoulli's inequality `w^s ≤ 1 + s(w-1)`. -/
theorem pa_refine (w Qc : Letter d → ℝ) {Q D s Ka : ℝ} (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hw0 : ∀ ℓ, 0 ≤ w ℓ) (hwd : ∀ ℓ, w ℓ ≤ d) (hQc : ∀ ℓ, 0 < w ℓ → 0 ≤ Qc ℓ) (hQ0 : 0 ≤ Q)
    (hQ1 : Q ≤ 1) (hD : D = 1 - avgL w) (hD0 : 0 ≤ D)
    (hKa : avgL (fun ℓ => (w ℓ - 1) ^ 2) ≤ Ka * D) :
    avgL (fun ℓ => w ℓ ^ (1 + s) * Qc ℓ) ≤ avgL (fun ℓ => w ℓ * Qc ℓ) +
      s * (Ka * D + ((d : ℝ) * (Ka * D) + avgL (fun ℓ => w ℓ * (Qc ℓ - Q) ^ 2)) / 2) := by
  have hpt : ∀ ℓ, w ℓ ^ (1 + s) * Qc ℓ ≤ w ℓ * Qc ℓ + s * (w ℓ * (w ℓ - 1) * Qc ℓ) := by
    intro ℓ
    rcases eq_or_lt_of_le (hw0 ℓ) with h0 | hpos
    · rw [← h0, Real.zero_rpow (by linarith)]; simp
    · have hb := rpow_one_add_le_one_add_mul_self (s := w ℓ - 1) (by linarith [hw0 ℓ]) hs0 hs1
      rw [show 1 + (w ℓ - 1) = w ℓ by ring] at hb
      rw [Real.rpow_add hpos, Real.rpow_one]
      have hq := hQc ℓ hpos
      have : w ℓ * w ℓ ^ s * Qc ℓ ≤ w ℓ * (1 + s * (w ℓ - 1)) * Qc ℓ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hpos.le) hq
      nlinarith
  refine le_trans (am_avgL_mono hpt) ?_
  rw [am_avgL_add, am_avgL_smul]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hs0)
  have hsplit : avgL (fun ℓ => w ℓ * (w ℓ - 1) * Qc ℓ) = Q * avgL (fun ℓ => w ℓ * (w ℓ - 1)) +
      avgL (fun ℓ => w ℓ * (w ℓ - 1) * (Qc ℓ - Q)) := by
    rw [← am_avgL_smul, ← am_avgL_add]; congr 1; funext ℓ; ring
  have hww : avgL (fun ℓ => w ℓ * (w ℓ - 1)) = avgL (fun ℓ => (w ℓ - 1) ^ 2) - D := by
    have e : (fun ℓ => w ℓ * (w ℓ - 1)) = fun ℓ => (w ℓ - 1) ^ 2 + (w ℓ + (-1)) := by
      funext ℓ; ring
    rw [e, am_avgL_add, am_avgL_add, am_avgL_const hd, hD]; ring
  have hKaD : 0 ≤ Ka * D := le_trans (am_avgL_nonneg fun ℓ => sq_nonneg _) hKa
  have h1 : Q * avgL (fun ℓ => w ℓ * (w ℓ - 1)) ≤ Ka * D := by
    rw [hww]
    rcases le_or_gt 0 (avgL (fun ℓ => (w ℓ - 1) ^ 2) - D) with hX | hX
    · have : Q * (avgL (fun ℓ => (w ℓ - 1) ^ 2) - D) ≤ 1 * (avgL (fun ℓ => (w ℓ - 1) ^ 2) - D) :=
        mul_le_mul_of_nonneg_right hQ1 hX
      linarith
    · have : Q * (avgL (fun ℓ => (w ℓ - 1) ^ 2) - D) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hQ0 hX.le
      linarith
  have h2 : avgL (fun ℓ => w ℓ * (w ℓ - 1) * (Qc ℓ - Q)) ≤
      ((d : ℝ) * avgL (fun ℓ => (w ℓ - 1) ^ 2) + avgL (fun ℓ => w ℓ * (Qc ℓ - Q) ^ 2)) / 2 := by
    have : ∀ ℓ, w ℓ * (w ℓ - 1) * (Qc ℓ - Q) ≤
        ((d : ℝ) * (w ℓ - 1) ^ 2 + w ℓ * (Qc ℓ - Q) ^ 2) / 2 := fun ℓ => by
      have h0 : (w ℓ - 1) * (Qc ℓ - Q) ≤ ((w ℓ - 1) ^ 2 + (Qc ℓ - Q) ^ 2) / 2 := by
        nlinarith [sq_nonneg (w ℓ - 1 - (Qc ℓ - Q))]
      have h1 := mul_le_mul_of_nonneg_left h0 (hw0 ℓ)
      have h2 : w ℓ * (w ℓ - 1) ^ 2 ≤ d * (w ℓ - 1) ^ 2 :=
        mul_le_mul_of_nonneg_right (hwd ℓ) (sq_nonneg _)
      have e1 : w ℓ * (w ℓ - 1) * (Qc ℓ - Q) = w ℓ * ((w ℓ - 1) * (Qc ℓ - Q)) := by ring
      have e2 : w ℓ * (((w ℓ - 1) ^ 2 + (Qc ℓ - Q) ^ 2) / 2) =
          (w ℓ * (w ℓ - 1) ^ 2 + w ℓ * (Qc ℓ - Q) ^ 2) / 2 := by ring
      rw [e1]; rw [e2] at h1; linarith
    refine le_trans (am_avgL_mono this) (le_of_eq ?_)
    have e : (fun ℓ => ((d : ℝ) * (w ℓ - 1) ^ 2 + w ℓ * (Qc ℓ - Q) ^ 2) / 2) =
        fun ℓ => (1 / 2 : ℝ) * ((d : ℝ) * (w ℓ - 1) ^ 2 + w ℓ * (Qc ℓ - Q) ^ 2) := by
      funext ℓ; ring
    rw [e, am_avgL_smul, am_avgL_add, am_avgL_smul]; ring
  have h3 : (d : ℝ) * avgL (fun ℓ => (w ℓ - 1) ^ 2) ≤ (d : ℝ) * (Ka * D) :=
    mul_le_mul_of_nonneg_left hKa (by positivity)
  rw [hsplit]
  linarith

/-- The deviation of `Q` along a move. -/
theorem pa_Qdev (w hc xc : Letter d → ℝ) {h x α β K Lφ : ℝ} (φ : ℝ → ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαβ : α + 2 * β ≤ 3) (hw0 : ∀ ℓ, 0 ≤ w ℓ) (hwd : ∀ ℓ, w ℓ ≤ d) (hc0 : ∀ ℓ, 0 ≤ hc ℓ)
    (hc1 : ∀ ℓ, hc ℓ ≤ 1) (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (hφ : ∀ a b, |φ a - φ b| ≤ Lφ * |a - b|) :
    avgL (fun ℓ => w ℓ * ((Fpot α β (hc ℓ) - K * φ (xc ℓ)) - (Fpot α β h - K * φ x)) ^ 2) ≤
      18 * avgL (fun ℓ => w ℓ * (hc ℓ - h) ^ 2) +
        2 * K ^ 2 * Lφ ^ 2 * d * avgL (fun ℓ => (xc ℓ - x) ^ 2) := by
  have hpt : ∀ ℓ, w ℓ * ((Fpot α β (hc ℓ) - K * φ (xc ℓ)) - (Fpot α β h - K * φ x)) ^ 2 ≤
      18 * (w ℓ * (hc ℓ - h) ^ 2) + 2 * K ^ 2 * Lφ ^ 2 * d * (xc ℓ - x) ^ 2 := by
    intro ℓ
    have hF := pa_F_lip hα hβ (hc0 ℓ) (hc1 ℓ) hh0 hh1
    have h9 : (α + 2 * β) ^ 2 ≤ 9 := by nlinarith
    have hF9 : (Fpot α β (hc ℓ) - Fpot α β h) ^ 2 ≤ 9 * (hc ℓ - h) ^ 2 :=
      le_trans hF (mul_le_mul_of_nonneg_right h9 (sq_nonneg _))
    have hφ2 : (φ (xc ℓ) - φ x) ^ 2 ≤ Lφ ^ 2 * (xc ℓ - x) ^ 2 := by
      have := mul_self_le_mul_self (abs_nonneg _) (hφ (xc ℓ) x)
      rw [← sq, ← sq, sq_abs, mul_pow, sq_abs] at this; exact this
    have hsq : ((Fpot α β (hc ℓ) - K * φ (xc ℓ)) - (Fpot α β h - K * φ x)) ^ 2 ≤
        2 * (Fpot α β (hc ℓ) - Fpot α β h) ^ 2 + 2 * K ^ 2 * (φ (xc ℓ) - φ x) ^ 2 := by
      nlinarith [sq_nonneg ((Fpot α β (hc ℓ) - Fpot α β h) + K * (φ (xc ℓ) - φ x))]
    have h1 := mul_le_mul_of_nonneg_left hsq (hw0 ℓ)
    have h2 : w ℓ * (2 * K ^ 2 * (φ (xc ℓ) - φ x) ^ 2) ≤ d * (2 * K ^ 2 * (Lφ ^ 2 * (xc ℓ - x) ^ 2)) :=
      mul_le_mul (hwd ℓ) (mul_le_mul_of_nonneg_left hφ2 (by positivity)) (by positivity)
        (by positivity)
    have h3 : w ℓ * (2 * (Fpot α β (hc ℓ) - Fpot α β h) ^ 2) ≤ w ℓ * (2 * (9 * (hc ℓ - h) ^ 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) (hw0 ℓ)
    nlinarith
  refine le_trans (am_avgL_mono hpt) (le_of_eq ?_)
  rw [am_avgL_add, am_avgL_smul, am_avgL_smul]

/-- (AL2) Close rows: `E[w F(h_i)] ≤ F(h) - f₀ D - β E[w (h_i-h)²] + 3ζ`. -/
theorem pa_close_F (w l hc : Letter d → ℝ) {h H aold α β ζ : ℝ} (hd : 2 ≤ d) (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hαβ : α + β < 1) (hζ : 0 ≤ ζ)
    (hwl : ∀ ℓ, |w ℓ - l ℓ| ≤ ζ) (hc0 : ∀ ℓ, 0 ≤ hc ℓ) (hc1 : ∀ ℓ, hc ℓ ≤ 1) (hh0 : 0 ≤ h)
    (hh1 : h ≤ 1) (hH : 0 ≤ H) (ha0 : 0 ≤ aold) (haa : aold ≤ 1 - avgL l)
    (hid : avgL (fun ℓ => l ℓ * hc ℓ) = h + H - aold) :
    avgL (fun ℓ => w ℓ * Fpot α β (hc ℓ)) ≤ Fpot α β h - (1 - α - β) * (1 - avgL w) -
      β * avgL (fun ℓ => w ℓ * (hc ℓ - h) ^ 2) + 3 * ζ := by
  have hJ := pa_jensen l hc hα hβ hh0 hH ha0 haa hid
  have hF : ∀ ℓ, 1 - α - β ≤ Fpot α β (hc ℓ) ∧ Fpot α β (hc ℓ) ≤ 1 :=
    fun ℓ => pa_F_ge hα hβ (hc0 ℓ) (hc1 ℓ)
  have h1 : avgL (fun ℓ => w ℓ * Fpot α β (hc ℓ)) ≤ avgL (fun ℓ => l ℓ * Fpot α β (hc ℓ)) + ζ := by
    have : ∀ ℓ, w ℓ * Fpot α β (hc ℓ) ≤ l ℓ * Fpot α β (hc ℓ) + ζ := fun ℓ => by
      have h0 := (abs_le.1 (hwl ℓ)).2
      have hF0 : 0 ≤ Fpot α β (hc ℓ) := le_trans (by linarith) (hF ℓ).1
      nlinarith [(hF ℓ).2]
    refine le_trans (am_avgL_mono this) (le_of_eq ?_)
    rw [am_avgL_add, am_avgL_const hd]
  have h2 : avgL l ≤ avgL w + ζ := by
    have : ∀ ℓ, l ℓ ≤ w ℓ + ζ := fun ℓ => by linarith [(abs_le.1 (hwl ℓ)).1]
    refine le_trans (am_avgL_mono this) (le_of_eq ?_)
    rw [am_avgL_add, am_avgL_const hd]
  have h3 : avgL (fun ℓ => w ℓ * (hc ℓ - h) ^ 2) ≤ avgL (fun ℓ => l ℓ * (hc ℓ - h) ^ 2) + ζ := by
    have : ∀ ℓ, w ℓ * (hc ℓ - h) ^ 2 ≤ l ℓ * (hc ℓ - h) ^ 2 + ζ := fun ℓ => by
      have h0 := (abs_le.1 (hwl ℓ)).2
      have hsq : (hc ℓ - h) ^ 2 ≤ 1 := by nlinarith [hc0 ℓ, hc1 ℓ]
      nlinarith [sq_nonneg (hc ℓ - h)]
    refine le_trans (am_avgL_mono this) (le_of_eq ?_)
    rw [am_avgL_add, am_avgL_const hd]
  have hαH : 0 ≤ α * H := mul_nonneg hα hH
  nlinarith

/-- (AL5) Rows with all children live and `l = 1`: covariance of `w` with `F(h_i)`. -/
theorem pa_full_F (w hc : Letter d → ℝ) {h H α β v Cv : ℝ} (hd : 2 ≤ d) (hα : 0 ≤ α)
    (hβ : 0 < β) (hαβ : α + β < 1) (hc0 : ∀ ℓ, 0 ≤ hc ℓ) (hc1 : ∀ ℓ, hc ℓ ≤ 1) (hh0 : 0 ≤ h)
    (hh1 : h ≤ 1) (hH : 0 ≤ H) (hid : avgL hc = h + H) (hD0 : 0 ≤ 1 - avgL w)
    (hvar : avgL (fun ℓ => w ℓ ^ 2) - avgL w ^ 2 ≤ Cv * v) :
    avgL (fun ℓ => w ℓ * Fpot α β (hc ℓ)) ≤ Fpot α β h - β / 2 * avgL (fun ℓ => (hc ℓ - h) ^ 2) -
      (1 - α - β) * (1 - avgL w) + 9 / (2 * β) * (Cv * v) := by
  have hF : ∀ ℓ, 1 - α - β ≤ Fpot α β (hc ℓ) ∧ Fpot α β (hc ℓ) ≤ 1 :=
    fun ℓ => pa_F_ge hα hβ.le (hc0 ℓ) (hc1 ℓ)
  set Ew := avgL w with hEw
  set EF := avgL (fun ℓ => Fpot α β (hc ℓ)) with hEF
  have hEF0 : 1 - α - β ≤ EF := by
    have := am_avgL_mono (fun ℓ => (hF ℓ).1)
    rwa [am_avgL_const hd] at this
  -- E F(h_i) = F(h) - αH - 2βhH - β B_h
  have hEFeq : EF = Fpot α β h - α * H - 2 * β * h * H - β * avgL (fun ℓ => (hc ℓ - h) ^ 2) := by
    rw [hEF]; unfold Fpot
    have e1 : (fun ℓ => 1 - α * hc ℓ - β * hc ℓ ^ 2) =
        fun ℓ => (1 + (-α) * hc ℓ) + (-β) * ((hc ℓ - h) ^ 2 + (2 * h) * hc ℓ + (-h ^ 2)) := by
      funext ℓ; ring
    rw [e1, am_avgL_add, am_avgL_add, am_avgL_smul, am_avgL_smul, am_avgL_const hd,
      am_avgL_add, am_avgL_add, am_avgL_smul, am_avgL_const hd, hid]; ring
  -- decomposition
  have hdec : avgL (fun ℓ => w ℓ * Fpot α β (hc ℓ)) =
      Ew * EF + avgL (fun ℓ => (w ℓ - Ew) * (Fpot α β (hc ℓ) - Fpot α β h)) := by
    have e : (fun ℓ => w ℓ * Fpot α β (hc ℓ)) = fun ℓ => (Ew * Fpot α β (hc ℓ) +
        (w ℓ - Ew) * (Fpot α β (hc ℓ) - Fpot α β h)) + Fpot α β h * w ℓ + (-(Fpot α β h * Ew)) := by
      funext ℓ; ring
    rw [e, am_avgL_add, am_avgL_add, am_avgL_add, am_avgL_smul, am_avgL_smul, am_avgL_const hd]
    ring
  have hcross := pa_amgm (fun ℓ => w ℓ - Ew) (fun ℓ => Fpot α β (hc ℓ) - Fpot α β h)
    (η := 9 / β) (by positivity)
  have hvar' : avgL (fun ℓ => (w ℓ - Ew) ^ 2) = avgL (fun ℓ => w ℓ ^ 2) - Ew ^ 2 := am_var_eq hd w
  have hFF : avgL (fun ℓ => (Fpot α β (hc ℓ) - Fpot α β h) ^ 2) ≤
      9 * avgL (fun ℓ => (hc ℓ - h) ^ 2) := by
    have : ∀ ℓ, (Fpot α β (hc ℓ) - Fpot α β h) ^ 2 ≤ 9 * (hc ℓ - h) ^ 2 := fun ℓ => by
      have h1 := pa_F_lip hα hβ.le (hc0 ℓ) (hc1 ℓ) hh0 hh1
      have h9 : (α + 2 * β) ^ 2 ≤ 9 := by nlinarith
      exact le_trans h1 (mul_le_mul_of_nonneg_right h9 (sq_nonneg _))
    refine le_trans (am_avgL_mono this) (le_of_eq (am_avgL_smul _ _))
  rw [hdec]
  have hEwF : Ew * EF ≤ EF - (1 - α - β) * (1 - Ew) := by nlinarith
  have hc1' : 9 / β / 2 * (avgL (fun ℓ => w ℓ ^ 2) - Ew ^ 2) ≤ 9 / (2 * β) * (Cv * v) := by
    rw [show 9 / β / 2 = 9 / (2 * β) by ring]
    exact mul_le_mul_of_nonneg_left hvar (by positivity)
  have hc2 : 1 / (2 * (9 / β)) * avgL (fun ℓ => (Fpot α β (hc ℓ) - Fpot α β h) ^ 2) ≤
      β / 2 * avgL (fun ℓ => (hc ℓ - h) ^ 2) := by
    have := mul_le_mul_of_nonneg_left hFF (show 0 ≤ 1 / (2 * (9 / β)) by positivity)
    rw [show 1 / (2 * (9 / β)) * (9 * avgL (fun ℓ => (hc ℓ - h) ^ 2)) =
      β / 2 * avgL (fun ℓ => (hc ℓ - h) ^ 2) by field_simp] at this
    exact this
  rw [hvar'] at hcross
  have hhH : 0 ≤ 2 * β * h * H := by positivity
  have hαH : 0 ≤ α * H := mul_nonneg hα hH
  linarith

/-- The ideal-multiplier inequality from an `F`-bound and a `φ`-drift bound (common to the close
rows and to the rows with `J_R = 0`). -/
theorem pa_ideal_core (w hc xc : Letter d → ℝ) {h x α β K δ₀ s Ka Cx xb γ E₁ E₂ : ℝ}
    (hd : 2 ≤ d) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ2 : α + 2 * β ≤ 3) (hK0 : 0 ≤ K) (hδ₀ : 0 < δ₀)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hw0 : ∀ ℓ, 0 ≤ w ℓ) (hwd : ∀ ℓ, w ℓ ≤ d)
    (hc0 : ∀ ℓ, 0 ≤ hc ℓ) (hc1 : ∀ ℓ, hc ℓ ≤ 1) (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (hQc : ∀ ℓ, 0 < w ℓ → 0 ≤ Fpot α β (hc ℓ) - K * phiTr d δ₀ (xc ℓ))
    (hQ0 : 0 ≤ Fpot α β h - K * phiTr d δ₀ x) (hQ1 : Fpot α β h - K * phiTr d δ₀ x ≤ 1)
    (hD0 : 0 ≤ 1 - avgL w) (hKa : avgL (fun ℓ => (w ℓ - 1) ^ 2) ≤ Ka * (1 - avgL w))
    (hCx : avgL (fun ℓ => (xc ℓ - x) ^ 2) ≤ Cx * (1 - avgL w)) (hxb : |x| ≤ xb)
    (hF : avgL (fun ℓ => w ℓ * Fpot α β (hc ℓ)) ≤ Fpot α β h - (1 - α - β) * (1 - avgL w) -
      γ * avgL (fun ℓ => w ℓ * (hc ℓ - h) ^ 2) + E₁)
    (hφ : phiTr d δ₀ x + E₂ ≤ avgL (fun ℓ => phiTr d δ₀ (xc ℓ))) :
    avgL (fun ℓ => w ℓ ^ (1 + s) * (Fpot α β (hc ℓ) - K * phiTr d δ₀ (xc ℓ))) ≤
      (Fpot α β h - K * phiTr d δ₀ x) + E₁ - K * E₂ -
        (1 - α - β - 2 * K * δ₀ * d * (Ka + Cx + xb) -
          s * (Ka + d * Ka / 2 + 4 * K ^ 2 * δ₀ ^ 2 * d ^ 3 * Cx)) * (1 - avgL w) -
        (γ - 9 * s) * avgL (fun ℓ => w ℓ * (hc ℓ - h) ^ 2) := by
  set D := 1 - avgL w with hD
  set Wh := avgL (fun ℓ => w ℓ * (hc ℓ - h) ^ 2) with hWh
  have hdp : (0 : ℝ) < d := s1_dpos hd
  set Lφ : ℝ := 2 * δ₀ * d with hLφ
  have hLφ0 : 0 < Lφ := by positivity
  have hlip : ∀ a b, |phiTr d δ₀ a - phiTr d δ₀ b| ≤ Lφ * |a - b| := pr_phi_lip hd hδ₀.le
  -- φ part
  have hCxφ : avgL (fun ℓ => (phiTr d δ₀ (xc ℓ) - phiTr d δ₀ x) ^ 2) ≤ Lφ ^ 2 * (Cx * D) := by
    have : ∀ ℓ, (phiTr d δ₀ (xc ℓ) - phiTr d δ₀ x) ^ 2 ≤ Lφ ^ 2 * (xc ℓ - x) ^ 2 := fun ℓ => by
      have := mul_self_le_mul_self (abs_nonneg _) (hlip (xc ℓ) x)
      rw [← sq, ← sq, sq_abs, mul_pow, sq_abs] at this; exact this
    refine le_trans (am_avgL_mono this) ?_
    rw [am_avgL_smul]; exact mul_le_mul_of_nonneg_left hCx (by positivity)
  have hφx : phiTr d δ₀ x ≤ Lφ * xb := by
    have := pr_phi_le hd hδ₀.le x
    calc phiTr d δ₀ x ≤ 2 * δ₀ * d * |x| := this
      _ ≤ Lφ * xb := mul_le_mul_of_nonneg_left hxb (by positivity)
  have hP := pa_phi_part w (fun ℓ => phiTr d δ₀ (xc ℓ)) (φx := phiTr d δ₀ x) (D := D) (Ka := Ka)
    (Cx := Cx) (Lφ := Lφ) (xb := Lφ * xb) hd hD hLφ0 hφx hKa hCxφ hD0
  -- refinement
  have hR := pa_refine w (fun ℓ => Fpot α β (hc ℓ) - K * phiTr d δ₀ (xc ℓ))
    (Q := Fpot α β h - K * phiTr d δ₀ x) (D := D) (s := s) (Ka := Ka) hd hs0 hs1 hw0 hwd hQc hQ0
    hQ1 hD hD0 hKa
  have hQd := pa_Qdev w hc xc (h := h) (x := x) (α := α) (β := β) (K := K) (Lφ := Lφ)
    (phiTr d δ₀) hα hβ hαβ2 hw0 hwd hc0 hc1 hh0 hh1 hlip
  -- E[w Q_i] split
  have hsplitQ : avgL (fun ℓ => w ℓ * (Fpot α β (hc ℓ) - K * phiTr d δ₀ (xc ℓ))) =
      avgL (fun ℓ => w ℓ * Fpot α β (hc ℓ)) - K * avgL (fun ℓ => w ℓ * phiTr d δ₀ (xc ℓ)) := by
    rw [← am_avgL_smul, ← am_avgL_sub]; congr 1; funext ℓ; ring
  have hKaD : 0 ≤ Ka * D := le_trans (am_avgL_nonneg fun ℓ => sq_nonneg _) hKa
  have hCxD : 0 ≤ Cx * D := le_trans (am_avgL_nonneg fun ℓ => sq_nonneg _) hCx
  have hQd' : avgL (fun ℓ => w ℓ * ((Fpot α β (hc ℓ) - K * phiTr d δ₀ (xc ℓ)) -
      (Fpot α β h - K * phiTr d δ₀ x)) ^ 2) ≤ 18 * Wh + 2 * K ^ 2 * Lφ ^ 2 * d * (Cx * D) :=
    le_trans hQd (add_le_add le_rfl (mul_le_mul_of_nonneg_left hCx (by positivity)))
  have hKφ : K * (avgL (fun ℓ => phiTr d δ₀ (xc ℓ)) - Lφ * (Ka + Cx) * D - Lφ * xb * D) ≤
      K * avgL (fun ℓ => w ℓ * phiTr d δ₀ (xc ℓ)) := mul_le_mul_of_nonneg_left hP hK0
  have hKφ2 : K * (phiTr d δ₀ x + E₂) ≤ K * avgL (fun ℓ => phiTr d δ₀ (xc ℓ)) :=
    mul_le_mul_of_nonneg_left hφ hK0
  have hsR : s * (Ka * D + ((d : ℝ) * (Ka * D) + avgL (fun ℓ => w ℓ *
      ((Fpot α β (hc ℓ) - K * phiTr d δ₀ (xc ℓ)) - (Fpot α β h - K * phiTr d δ₀ x)) ^ 2)) / 2) ≤
      s * (Ka * D + ((d : ℝ) * (Ka * D) + (18 * Wh + 2 * K ^ 2 * Lφ ^ 2 * d * (Cx * D))) / 2) := by
    apply mul_le_mul_of_nonneg_left _ hs0; linarith
  rw [hsplitQ] at hR
  have hLφsq : Lφ ^ 2 = 4 * δ₀ ^ 2 * d ^ 2 := by rw [hLφ]; ring
  rw [hLφsq] at hsR
  nlinarith

/-- `Var(w) ≤ Cv · v` on rows with all children live (`w` is Lipschitz in the child log vacancy). -/
theorem pr_var_w (hd : 2 ≤ d) : ∃ Cv : ℝ, 0 ≤ Cv ∧ ∀ (N : ℕ) (T : DeletionTree d N) (t : ℕ)
    (w : Word d t), T.live w → (∀ ℓ, T.live (ext w ℓ)) →
      avgL (fun ℓ => T.angW w ℓ ^ 2) - avgL (T.angW w) ^ 2 ≤ Cv * T.vDev w := by
  have hl := lamc_pos hd
  have hq := qd_pos hd
  have hdp := s1_dpos hd
  set cp : ℝ := lamc d * (1 / (1 + lamc d)) ^ d / (1 + lamc d) with hcp
  have hcp0 : 0 < cp := by positivity
  refine ⟨(d : ℝ) ^ 2 / cp, by positivity, fun N T t w hw hall => ?_⟩
  obtain ⟨hm1, hm2⟩ := s1_mv_range hd T w
  set m := T.mv w with hm
  set c : ℝ := (d : ℝ) * Real.sqrt (T.occ w) * Real.sqrt (1 - qd d * Real.exp m) with hc
  refine le_trans (am_var_le hd (T.angW w) c) ?_
  unfold DeletionTree.vDev
  rw [← am_avgL_smul]
  refine am_avgL_mono fun ℓ => ?_
  obtain ⟨π, i⟩ := ℓ
  have hlive := hall (π, i)
  have hzc : T.zc w π i = T.z (ext w (π, i)) := by unfold zc; rw [if_pos hlive]
  have hocc : cp ≤ 1 - T.zc w π i := by
    rw [hzc]; exact s1_occ_ge hd T _ hlive
  have hzc0 : 0 < T.zc w π i := T.zc_pos w π i
  have hzc1 : T.zc w π i ≤ 1 := T.zc_le_one w π i
  have hx : qd d * Real.exp (T.xc w π i) = T.zc w π i := by
    unfold xc; rw [Real.exp_log (div_pos hzc0 hq)]; field_simp
  -- |e^a q - e^b q| ≤ |a - b| when both are ≤ 1
  have hexp : |T.zc w π i - qd d * Real.exp m| ≤ |T.xc w π i - m| := by
    rw [← hx]
    rcases le_total (T.xc w π i) m with hab | hab
    · have h1 := pr_exp_sub_le (T.xc w π i) m
      have h2 : Real.exp (T.xc w π i) ≤ Real.exp m := Real.exp_le_exp.2 hab
      rw [abs_sub_comm, abs_of_nonneg (by nlinarith), abs_sub_comm, abs_of_nonneg (by linarith)]
      nlinarith
    · have h1 := pr_exp_sub_le m (T.xc w π i)
      have h2 : Real.exp m ≤ Real.exp (T.xc w π i) := Real.exp_le_exp.2 hab
      rw [abs_of_nonneg (by nlinarith), abs_of_nonneg (by linarith)]
      rw [hx]; nlinarith
  -- |√a - √b| ≤ |a - b| / √a
  have hsq : |Real.sqrt (1 - T.zc w π i) - Real.sqrt (1 - qd d * Real.exp m)| ≤
      |T.xc w π i - m| / Real.sqrt cp := by
    have ha : 0 < Real.sqrt (1 - T.zc w π i) := Real.sqrt_pos.2 (by linarith)
    have hb : 0 ≤ Real.sqrt (1 - qd d * Real.exp m) := Real.sqrt_nonneg _
    have hsa := Real.sq_sqrt (show 0 ≤ 1 - T.zc w π i by linarith)
    have hsb := Real.sq_sqrt (show 0 ≤ 1 - qd d * Real.exp m by linarith)
    have hcpa : Real.sqrt cp ≤ Real.sqrt (1 - T.zc w π i) := Real.sqrt_le_sqrt hocc
    have hcp' : 0 < Real.sqrt cp := Real.sqrt_pos.2 hcp0
    have key : |Real.sqrt (1 - T.zc w π i) - Real.sqrt (1 - qd d * Real.exp m)| *
        (Real.sqrt (1 - T.zc w π i) + Real.sqrt (1 - qd d * Real.exp m)) =
        |T.zc w π i - qd d * Real.exp m| := by
      rw [← abs_of_nonneg (show 0 ≤ Real.sqrt (1 - T.zc w π i) + Real.sqrt (1 - qd d * Real.exp m)
        by positivity), ← abs_mul, abs_sub_comm (T.zc w π i)]
      congr 1; nlinarith
    rw [le_div_iff₀ hcp']
    calc |Real.sqrt (1 - T.zc w π i) - Real.sqrt (1 - qd d * Real.exp m)| * Real.sqrt cp
        ≤ |Real.sqrt (1 - T.zc w π i) - Real.sqrt (1 - qd d * Real.exp m)| *
            (Real.sqrt (1 - T.zc w π i) + Real.sqrt (1 - qd d * Real.exp m)) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = |T.zc w π i - qd d * Real.exp m| := key
      _ ≤ |T.xc w π i - m| := hexp
  have hocc1 : Real.sqrt (T.occ w) ≤ 1 := by
    rw [Real.sqrt_le_one]; unfold DeletionTree.occ; linarith [T.z_pos w hw]
  have hocc0 : 0 ≤ Real.sqrt (T.occ w) := Real.sqrt_nonneg _
  rw [T.am_angW_eq w hw π i]
  have hdiff : |(d : ℝ) * Real.sqrt (T.occ w) * Real.sqrt (1 - T.zc w π i) - c| ≤
      (d : ℝ) * (|T.xc w π i - m| / Real.sqrt cp) := by
    rw [hc, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    calc (d : ℝ) * Real.sqrt (T.occ w) *
          |Real.sqrt (1 - T.zc w π i) - Real.sqrt (1 - qd d * Real.exp m)|
        ≤ (d : ℝ) * 1 * (|T.xc w π i - m| / Real.sqrt cp) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hocc1 hdp.le) hsq (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have := mul_self_le_mul_self (abs_nonneg _) hdiff
  rw [← sq, ← sq, sq_abs, mul_pow, div_pow, sq_abs, Real.sq_sqrt hcp0.le] at this
  calc ((d : ℝ) * Real.sqrt (T.occ w) * Real.sqrt (1 - T.zc w π i) - c) ^ 2
      ≤ (d : ℝ) ^ 2 * ((T.xc w π i - m) ^ 2 / cp) := this
    _ = (d : ℝ) ^ 2 / cp * (T.xc w (π, i).1 (π, i).2 - m) ^ 2 := by ring

/-- The `φ`-drift averaged over letters (`phi_drift`). -/
theorem pr_phi_avg (hd : 2 ≤ d) : ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) (T : DeletionTree d N) (t : ℕ)
    (w : Word d t), T.live w → ∀ δ : ℝ, 0 < δ →
      phiTr d δ (T.xv w) ≤ avgL (fun ℓ => phiTr d δ (T.xc w ℓ.1 ℓ.2)) ∧
      ((∀ π j, uScal d (T.xc w π j) ≤ δ) → uScal d (T.xv w) ≤ δ →
        phiTr d δ (T.xv w) + c * T.vDev w ≤ avgL (fun ℓ => phiTr d δ (T.xc w ℓ.1 ℓ.2))) := by
  obtain ⟨c, hc, hdrift⟩ := phi_drift hd
  have hdp := s1_dpos hd
  refine ⟨c, hc, fun N T t w hw δ hδ => ⟨?_, fun hj hx => ?_⟩⟩
  · have h := pr_sum_avg_le (f := fun _ => phiTr d δ (T.xv w))
      (g := fun ℓ => phiTr d δ (T.xc w ℓ.1 ℓ.2)) (K := 1) fun π => by
        have h1 := (hdrift N T t w hw π δ hδ).1
        have e : 1 / (d : ℝ) * ∑ j, phiTr d δ (T.xc w π j) = (∑ j, phiTr d δ (T.xc w π j)) / d := by
          ring
        rw [e, le_div_iff₀ hdp] at h1
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_mul]
        linarith
    rwa [am_avgL_const hd, one_mul] at h
  · have h := pr_sum_avg_le (f := fun ℓ => phiTr d δ (T.xv w) + c * (T.xc w ℓ.1 ℓ.2 - T.mv w) ^ 2)
      (g := fun ℓ => phiTr d δ (T.xc w ℓ.1 ℓ.2)) (K := 1) fun π => by
        have h2 := (hdrift N T t w hw π δ hδ).2 (hj π) hx
        have e1 : c * (1 / (d : ℝ) * ∑ j, (T.xc w π j - T.mv w) ^ 2) =
            (c * ∑ j, (T.xc w π j - T.mv w) ^ 2) / d := by ring
        have e2 : 1 / (d : ℝ) * ∑ j, phiTr d δ (T.xc w π j) - phiTr d δ (T.xv w) =
            ((∑ j, phiTr d δ (T.xc w π j)) - d * phiTr d δ (T.xv w)) / d := by field_simp
        rw [e1, e2, div_le_div_iff_of_pos_right hdp] at h2
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, one_mul, ← Finset.mul_sum]
        linarith
    rw [am_avgL_add, am_avgL_const hd, am_avgL_smul, one_mul] at h
    unfold DeletionTree.vDev; exact h

/-- The centred position is uncorrelated with any function of the selected slot. -/
theorem pa_index_zero (hd : 2 ≤ d) (G : Fin d → ℝ) :
    avgL (fun ℓ : Letter d => (((ℓ.2 : ℕ) : ℝ) - ((d : ℝ) - 1) / 2) * G (ℓ.1 ℓ.2)) = 0 := by
  rw [am_avgL_eq]
  have hinv : ∀ i i' : Fin d, ∑ π : Equiv.Perm (Fin d), G (π i) = ∑ π : Equiv.Perm (Fin d), G (π i') := by
    intro i i'
    exact Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i i')) _ _ (fun π => by
      simp [Equiv.Perm.mul_apply])
  rw [Finset.sum_comm]
  have e : ∀ i : Fin d, ∑ π : Equiv.Perm (Fin d), (((i : ℕ) : ℝ) - ((d : ℝ) - 1) / 2) * G (π i) =
      (((i : ℕ) : ℝ) - ((d : ℝ) - 1) / 2) * ∑ π : Equiv.Perm (Fin d), G (π ⟨0, by omega⟩) := by
    intro i; rw [← Finset.mul_sum, hinv i ⟨0, by omega⟩]
  simp only [e]
  rw [← Finset.sum_mul]
  have hs : ∑ i : Fin d, (((i : ℕ) : ℝ) - ((d : ℝ) - 1) / 2) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2 := Finset.sum_range_id_mul_two d
    rw [Fin.sum_univ_eq_sum_range (fun i => ((i : ℕ) : ℝ)) d]
    have h3 : (∑ i ∈ Finset.range d, ((i : ℕ) : ℝ)) * 2 = (d : ℝ) * ((d : ℝ) - 1) := by
      have := congrArg (fun n : ℕ => (n : ℝ)) h2
      simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat] at this
      rw [this, Nat.cast_sub (by omega : 1 ≤ d)]; push_cast; ring
    linarith
  rw [hs]; ring

/-- The centred-index pairing costs `C E_h` (`E[ι | slot] = 0`). -/
theorem pa_index_bound (hd : 2 ≤ d) (hc : Letter d → ℝ) (r spread : Fin d → ℝ) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β < 1) (hc0 : ∀ ℓ, 0 ≤ hc ℓ) (hc1 : ∀ ℓ, hc ℓ ≤ 1)
    (hr0 : ∀ j, 0 ≤ r j) (hr1 : ∀ j, r j ≤ 1)
    (hsp : ∀ ℓ : Letter d, |hc ℓ - r (ℓ.1 ℓ.2)| ≤ spread (ℓ.1 ℓ.2)) (c : ℝ) :
    |avgL (fun ℓ : Letter d => (((ℓ.2 : ℕ) : ℝ) - ((d : ℝ) - 1) / 2) * (Fpot α β (hc ℓ) - c))| ≤
      ((d : ℝ) - 1) / 2 * 3 * ((1 / (d : ℝ)) * ∑ j, spread j) := by
  set ι : Letter d → ℝ := fun ℓ => ((ℓ.2 : ℕ) : ℝ) - ((d : ℝ) - 1) / 2 with hι
  have hι0 : avgL (fun ℓ => ι ℓ * (Fpot α β (hc ℓ) - c)) =
      avgL (fun ℓ => ι ℓ * (Fpot α β (hc ℓ) - Fpot α β (r (ℓ.1 ℓ.2)))) := by
    have h1 := pa_index_zero hd (fun j => Fpot α β (r j) - c)
    have e : (fun ℓ => ι ℓ * (Fpot α β (hc ℓ) - c)) = fun ℓ =>
        ι ℓ * (Fpot α β (hc ℓ) - Fpot α β (r (ℓ.1 ℓ.2))) + ι ℓ * (Fpot α β (r (ℓ.1 ℓ.2)) - c) := by
      funext ℓ; ring
    rw [e, am_avgL_add]; simp only [hι] at h1 ⊢; rw [h1, add_zero]
  show |avgL (fun ℓ => ι ℓ * (Fpot α β (hc ℓ) - c))| ≤ _
  rw [hι0]
  have hpt : ∀ ℓ, |ι ℓ * (Fpot α β (hc ℓ) - Fpot α β (r (ℓ.1 ℓ.2)))| ≤
      ((d : ℝ) - 1) / 2 * (3 * spread (ℓ.1 ℓ.2)) := by
    intro ℓ
    have hιl : |ι ℓ| ≤ ((d : ℝ) - 1) / 2 := by
      simp only [hι]
      have h2 : ((ℓ.2 : ℕ) : ℝ) ≤ (d : ℝ) - 1 := by
        have : (ℓ.2 : ℕ) + 1 ≤ d := ℓ.2.2
        have : ((ℓ.2 : ℕ) : ℝ) + 1 ≤ d := by exact_mod_cast this
        linarith
      have h3 : (0 : ℝ) ≤ ((ℓ.2 : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [abs_le]; constructor <;> linarith
    have hFl : |Fpot α β (hc ℓ) - Fpot α β (r (ℓ.1 ℓ.2))| ≤ 3 * spread (ℓ.1 ℓ.2) := by
      have h1 := pa_F_lip hα hβ (hc0 ℓ) (hc1 ℓ) (hr0 (ℓ.1 ℓ.2)) (hr1 (ℓ.1 ℓ.2))
      have h9 : (α + 2 * β) ^ 2 ≤ 3 ^ 2 := by nlinarith
      have h2 : (Fpot α β (hc ℓ) - Fpot α β (r (ℓ.1 ℓ.2))) ^ 2 ≤ (3 * |hc ℓ - r (ℓ.1 ℓ.2)|) ^ 2 := by
        rw [mul_pow, sq_abs]; exact le_trans h1 (mul_le_mul_of_nonneg_right h9 (sq_nonneg _))
      have h3 : |Fpot α β (hc ℓ) - Fpot α β (r (ℓ.1 ℓ.2))| ≤ 3 * |hc ℓ - r (ℓ.1 ℓ.2)| :=
        (sq_le_sq₀ (abs_nonneg _) (by positivity)).1 (by rw [sq_abs]; exact h2)
      linarith [hsp ℓ]
    rw [abs_mul]
    have hd1 : (0 : ℝ) ≤ ((d : ℝ) - 1) / 2 := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
      linarith
    exact mul_le_mul hιl hFl (abs_nonneg _) hd1
  have habs : |avgL (fun ℓ => ι ℓ * (Fpot α β (hc ℓ) - Fpot α β (r (ℓ.1 ℓ.2))))| ≤
      avgL (fun ℓ => |ι ℓ * (Fpot α β (hc ℓ) - Fpot α β (r (ℓ.1 ℓ.2)))|) := by
    unfold avgL
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
  refine le_trans habs (le_trans (am_avgL_mono hpt) (le_of_eq ?_))
  rw [am_avgL_smul, show (fun ℓ : Letter d => 3 * spread (ℓ.1 ℓ.2)) =
    fun ℓ : Letter d => (fun j => 3 * spread j) (ℓ.1 ℓ.2) from rfl,
    DirectedProblem.ab_avgL_slot hd (fun j => 3 * spread j), ← Finset.mul_sum]
  ring

/-- The remainder pairing on far rows. -/
theorem pa_rem_bound (Rr hc : Letter d → ℝ) {h v m CT α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (hαβ : α + β < 1) (hv : 0 ≤ v) (hc0 : ∀ ℓ, 0 ≤ hc ℓ) (hc1 : ∀ ℓ, hc ℓ ≤ 1) (hh0 : 0 ≤ h)
    (hh1 : h ≤ 1) (hR : avgL (fun ℓ => Rr ℓ ^ 2) ≤ (CT * (Real.sqrt v + m ^ 2)) ^ 2) :
    avgL (fun ℓ => Rr ℓ * (Fpot α β (hc ℓ) - Fpot α β h)) ≤
      9 / β * CT ^ 2 * (v + m ^ 4) + β / 2 * avgL (fun ℓ => (hc ℓ - h) ^ 2) := by
  have h1 := pa_amgm Rr (fun ℓ => Fpot α β (hc ℓ) - Fpot α β h) (η := 9 / β) (by positivity)
  have hR2 : avgL (fun ℓ => Rr ℓ ^ 2) ≤ 2 * CT ^ 2 * (v + m ^ 4) := by
    refine le_trans hR ?_
    have hsv := Real.sq_sqrt hv
    have hq : (Real.sqrt v + m ^ 2) ^ 2 ≤ 2 * (v + m ^ 4) := by
      have := sq_nonneg (Real.sqrt v - m ^ 2)
      have e : (Real.sqrt v + m ^ 2) ^ 2 = 2 * (Real.sqrt v ^ 2 + (m ^ 2) ^ 2) -
          (Real.sqrt v - m ^ 2) ^ 2 := by ring
      rw [e, hsv, ← pow_mul]; norm_num; linarith
    rw [mul_pow]
    have := mul_le_mul_of_nonneg_left hq (sq_nonneg CT)
    linarith
  have hX2 : avgL (fun ℓ => (Fpot α β (hc ℓ) - Fpot α β h) ^ 2) ≤
      9 * avgL (fun ℓ => (hc ℓ - h) ^ 2) := by
    have : ∀ ℓ, (Fpot α β (hc ℓ) - Fpot α β h) ^ 2 ≤ 9 * (hc ℓ - h) ^ 2 := fun ℓ => by
      have h1 := pa_F_lip hα hβ.le (hc0 ℓ) (hc1 ℓ) hh0 hh1
      have h9 : (α + 2 * β) ^ 2 ≤ 9 := by nlinarith
      exact le_trans h1 (mul_le_mul_of_nonneg_right h9 (sq_nonneg _))
    exact le_trans (am_avgL_mono this) (le_of_eq (am_avgL_smul _ _))
  have h2 : 9 / β / 2 * avgL (fun ℓ => Rr ℓ ^ 2) ≤ 9 / β * CT ^ 2 * (v + m ^ 4) := by
    have := mul_le_mul_of_nonneg_left hR2 (show 0 ≤ 9 / β / 2 by positivity)
    have e : 9 / β / 2 * (2 * CT ^ 2 * (v + m ^ 4)) = 9 / β * CT ^ 2 * (v + m ^ 4) := by ring
    linarith only [this, e]
  have h3 : 1 / (2 * (9 / β)) * avgL (fun ℓ => (Fpot α β (hc ℓ) - Fpot α β h) ^ 2) ≤
      β / 2 * avgL (fun ℓ => (hc ℓ - h) ^ 2) := by
    have := mul_le_mul_of_nonneg_left hX2 (show 0 ≤ 1 / (2 * (9 / β)) by positivity)
    rwa [show 1 / (2 * (9 / β)) * (9 * avgL (fun ℓ => (hc ℓ - h) ^ 2)) =
      β / 2 * avgL (fun ℓ => (hc ℓ - h) ^ 2) by field_simp] at this
  linarith only [h1, h2, h3]

/-- (10), the `F`-part on far rows. -/
theorem pa_far_F (hd : 2 ≤ d) (Z hc : Letter d → ℝ) (r spread : Fin d → ℝ)
    {h H m g v σ p1 cT CT α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hαβ : α + β < 1)
    (hσ : |σ| = 1) (hp1 : 0 ≤ p1) (hCT : 0 ≤ CT) (hcT : 0 ≤ cT) (hv : 0 ≤ v)
    (hZ1 : avgL Z ≤ 1 + σ * p1 * g - cT * m ^ 2 + CT * v)
    (hZ3 : avgL (fun ℓ => (Z ℓ - 1 - σ * p1 * (((ℓ.2 : ℕ) : ℝ) - ((d : ℝ) - 1) / 2) * m) ^ 2) ≤
      (CT * (Real.sqrt v + m ^ 2)) ^ 2)
    (hc0 : ∀ ℓ, 0 ≤ hc ℓ) (hc1 : ∀ ℓ, hc ℓ ≤ 1) (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hH : 0 ≤ H)
    (hid : avgL hc = h + H) (hr0 : ∀ j, 0 ≤ r j) (hr1 : ∀ j, r j ≤ 1)
    (hsp : ∀ ℓ : Letter d, |hc ℓ - r (ℓ.1 ℓ.2)| ≤ spread (ℓ.1 ℓ.2)) :
    avgL (fun ℓ => Z ℓ * Fpot α β (hc ℓ)) ≤ Fpot α β h - α * H + p1 * |g| + CT * v -
      cT * (1 - α - β) * m ^ 2 + p1 * |m| * (((d : ℝ) - 1) / 2 * 3 * ((1 / (d : ℝ)) * ∑ j, spread j)) +
      9 / β * CT ^ 2 * (v + m ^ 4) := by
  set ι : Letter d → ℝ := fun ℓ => ((ℓ.2 : ℕ) : ℝ) - ((d : ℝ) - 1) / 2 with hι
  set Fh := Fpot α β h with hFh
  have hFr := pa_F_ge hα hβ.le hh0 hh1
  have hEF : avgL (fun ℓ => Fpot α β (hc ℓ)) ≤ Fh - α * H - β * avgL (fun ℓ => (hc ℓ - h) ^ 2) := by
    have : avgL (fun ℓ => Fpot α β (hc ℓ)) =
        Fh - α * H - 2 * β * h * H - β * avgL (fun ℓ => (hc ℓ - h) ^ 2) := by
      rw [hFh]; unfold Fpot
      have e1 : (fun ℓ => 1 - α * hc ℓ - β * hc ℓ ^ 2) =
          fun ℓ => (1 + (-α) * hc ℓ) + (-β) * ((hc ℓ - h) ^ 2 + (2 * h) * hc ℓ + (-h ^ 2)) := by
        funext ℓ; ring
      rw [e1, am_avgL_add, am_avgL_add, am_avgL_smul, am_avgL_smul, am_avgL_const hd,
        am_avgL_add, am_avgL_add, am_avgL_smul, am_avgL_const hd, hid]; ring
    have h2 : 0 ≤ 2 * β * h * H := by positivity
    linarith only [this, h2]
  set Rr : Letter d → ℝ := fun ℓ => Z ℓ - 1 - σ * p1 * ι ℓ * m with hRr
  have hdec : avgL (fun ℓ => Z ℓ * Fpot α β (hc ℓ)) = avgL (fun ℓ => Fpot α β (hc ℓ)) +
      (avgL Z - 1) * Fh + σ * p1 * m * avgL (fun ℓ => ι ℓ * (Fpot α β (hc ℓ) - Fh)) +
      avgL (fun ℓ => Rr ℓ * (Fpot α β (hc ℓ) - Fh)) := by
    have e : (fun ℓ => Z ℓ * Fpot α β (hc ℓ)) = fun ℓ => ((Fpot α β (hc ℓ) + Fh * Z ℓ + (-Fh)) +
        (σ * p1 * m) * (ι ℓ * (Fpot α β (hc ℓ) - Fh))) + Rr ℓ * (Fpot α β (hc ℓ) - Fh) := by
      funext ℓ; simp only [hRr]; ring
    rw [e, am_avgL_add, am_avgL_add, am_avgL_add, am_avgL_add, am_avgL_smul, am_avgL_smul,
      am_avgL_const hd]; ring
  have hT1 : (avgL Z - 1) * Fh ≤ p1 * |g| + CT * v - cT * (1 - α - β) * m ^ 2 := by
    have hF0 : 0 ≤ Fh := le_trans (by linarith) hFr.1
    have h1 : (avgL Z - 1) * Fh ≤ (σ * p1 * g - cT * m ^ 2 + CT * v) * Fh :=
      mul_le_mul_of_nonneg_right (by linarith) hF0
    have hsg : σ * p1 * g ≤ p1 * |g| := by
      calc σ * p1 * g ≤ |σ * p1 * g| := le_abs_self _
        _ = p1 * |g| := by rw [abs_mul, abs_mul, hσ, abs_of_nonneg hp1, one_mul]
    have hpg : 0 ≤ p1 * |g| := by positivity
    have h2 : σ * p1 * g * Fh ≤ p1 * |g| := by
      rcases le_total 0 (σ * p1 * g) with hs | hs
      · have := mul_le_mul_of_nonneg_left hFr.2 hs; linarith
      · have := mul_nonpos_of_nonpos_of_nonneg hs hF0; linarith
    have h3 : CT * v * Fh ≤ CT * v := by
      have := mul_le_mul_of_nonneg_left hFr.2 (mul_nonneg hCT hv); linarith
    have h4 : cT * (1 - α - β) * m ^ 2 ≤ cT * m ^ 2 * Fh := by
      have := mul_le_mul_of_nonneg_left hFr.1 (mul_nonneg hcT (sq_nonneg m)); linarith
    have e : (σ * p1 * g - cT * m ^ 2 + CT * v) * Fh = σ * p1 * g * Fh - cT * m ^ 2 * Fh +
        CT * v * Fh := by ring
    linarith only [h1, h2, h3, h4, e]
  have hιb := pa_index_bound hd hc r spread hα hβ.le hαβ hc0 hc1 hr0 hr1 hsp Fh
  have hIb : σ * p1 * m * avgL (fun ℓ => ι ℓ * (Fpot α β (hc ℓ) - Fh)) ≤
      p1 * |m| * (((d : ℝ) - 1) / 2 * 3 * ((1 / (d : ℝ)) * ∑ j, spread j)) := by
    calc σ * p1 * m * avgL (fun ℓ => ι ℓ * (Fpot α β (hc ℓ) - Fh))
        ≤ |σ * p1 * m * avgL (fun ℓ => ι ℓ * (Fpot α β (hc ℓ) - Fh))| := le_abs_self _
      _ = p1 * |m| * |avgL (fun ℓ => ι ℓ * (Fpot α β (hc ℓ) - Fh))| := by
          rw [abs_mul, abs_mul, abs_mul, hσ, abs_of_nonneg hp1, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hιb (by positivity)
  have hRb := pa_rem_bound Rr hc (h := h) (v := v) (m := m) (CT := CT) hα hβ hαβ hv hc0 hc1 hh0 hh1
    (by simp only [hRr, hι]; exact hZ3)
  have hB0 : 0 ≤ avgL (fun ℓ => (hc ℓ - h) ^ 2) := am_avgL_nonneg fun ℓ => sq_nonneg _
  have hβB : 0 ≤ β * avgL (fun ℓ => (hc ℓ - h) ^ 2) := mul_nonneg hβ.le hB0
  rw [hdec]
  linarith only [hEF, hT1, hIb, hRb, hβB]

/-- The `φ`-part of (10) on far rows. -/
theorem pa_far_phi (hd : 2 ≤ d) (Z xc : Letter d → ℝ) {x m g v σ p1 CT δ₀ cφ : ℝ}
    (hδ₀ : 0 < δ₀) (hσ : |σ| = 1) (hp1 : 0 ≤ p1) (hp13 : p1 ≤ 3) (hCT : 0 ≤ CT) (hm1 : |m| ≤ 1)
    (hv : v = avgL (fun ℓ => (xc ℓ - m) ^ 2))
    (hZ2 : |avgL Z - 1| ≤ CT * (|g| + m ^ 2 + v))
    (hZ3 : avgL (fun ℓ => (Z ℓ - 1 - σ * p1 * (((ℓ.2 : ℕ) : ℝ) - ((d : ℝ) - 1) / 2) * m) ^ 2) ≤
      (CT * (Real.sqrt v + m ^ 2)) ^ 2)
    (hφs : phiTr d δ₀ x + cφ * v ≤ avgL (fun ℓ => phiTr d δ₀ (xc ℓ))) :
    phiTr d δ₀ x + cφ * v - 2 * δ₀ * d * CT * (|g| + m ^ 2 + v) -
      δ₀ * d * (18 * (d : ℝ) ^ 2 + 4 * CT ^ 2 + 1) * (m ^ 2 + v) ≤
      avgL (fun ℓ => Z ℓ * phiTr d δ₀ (xc ℓ)) := by
  have hdp := s1_dpos hd
  have hv0 : 0 ≤ v := by rw [hv]; exact am_avgL_nonneg fun ℓ => sq_nonneg _
  set φm := phiTr d δ₀ m with hφm
  have hφm0 : 0 ≤ φm := pr_phi_nonneg hd hδ₀.le m
  have hφm1 : φm ≤ 2 * δ₀ * d := by
    have := pr_phi_le hd hδ₀.le m
    have h2 : 2 * δ₀ * d * |m| ≤ 2 * δ₀ * d * 1 := mul_le_mul_of_nonneg_left hm1 (by positivity)
    linarith
  have hdec : avgL (fun ℓ => Z ℓ * phiTr d δ₀ (xc ℓ)) = avgL (fun ℓ => phiTr d δ₀ (xc ℓ)) +
      (avgL Z - 1) * φm + avgL (fun ℓ => (Z ℓ - 1) * (phiTr d δ₀ (xc ℓ) - φm)) := by
    have e : (fun ℓ => Z ℓ * phiTr d δ₀ (xc ℓ)) = fun ℓ => (phiTr d δ₀ (xc ℓ) + φm * Z ℓ + (-φm)) +
        (Z ℓ - 1) * (phiTr d δ₀ (xc ℓ) - φm) := by funext ℓ; ring
    rw [e, am_avgL_add, am_avgL_add, am_avgL_add, am_avgL_smul, am_avgL_const hd]; ring
  have h1 : -(CT * (|g| + m ^ 2 + v)) * (2 * δ₀ * d) ≤ (avgL Z - 1) * φm := by
    have hA := neg_abs_le (avgL Z - 1)
    have hB : -(CT * (|g| + m ^ 2 + v)) ≤ avgL Z - 1 := by linarith
    have hC : 0 ≤ CT * (|g| + m ^ 2 + v) := by positivity
    nlinarith
  -- E(Z-1)² ≤ C₅ (m² + v)
  set ι : Letter d → ℝ := fun ℓ => ((ℓ.2 : ℕ) : ℝ) - ((d : ℝ) - 1) / 2 with hι
  have hιl : ∀ ℓ, ι ℓ ^ 2 ≤ (d : ℝ) ^ 2 := by
    intro ℓ
    simp only [hι]
    have h2 : ((ℓ.2 : ℕ) : ℝ) ≤ (d : ℝ) - 1 := by
      have : (ℓ.2 : ℕ) + 1 ≤ d := ℓ.2.2
      have : ((ℓ.2 : ℕ) : ℝ) + 1 ≤ d := by exact_mod_cast this
      linarith
    have h3 : (0 : ℝ) ≤ ((ℓ.2 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hZ1sq : avgL (fun ℓ => (Z ℓ - 1) ^ 2) ≤ (18 * (d : ℝ) ^ 2 + 4 * CT ^ 2) * (m ^ 2 + v) := by
    have hpt : ∀ ℓ, (Z ℓ - 1) ^ 2 ≤ 2 * (9 * (d : ℝ) ^ 2 * m ^ 2) +
        2 * (Z ℓ - 1 - σ * p1 * ι ℓ * m) ^ 2 := by
      intro ℓ
      have hσ2 : σ ^ 2 = 1 := by rw [← sq_abs, hσ]; norm_num
      have ha : (σ * p1 * ι ℓ * m) ^ 2 ≤ 9 * (d : ℝ) ^ 2 * m ^ 2 := by
        have e : (σ * p1 * ι ℓ * m) ^ 2 = σ ^ 2 * p1 ^ 2 * ι ℓ ^ 2 * m ^ 2 := by ring
        rw [e, hσ2, one_mul]
        have hp9 : p1 ^ 2 ≤ 9 := by nlinarith
        have := mul_le_mul hp9 (hιl ℓ) (sq_nonneg _) (by norm_num)
        nlinarith [sq_nonneg m]
      nlinarith [sq_nonneg (σ * p1 * ι ℓ * m + (Z ℓ - 1 - σ * p1 * ι ℓ * m)),
        sq_nonneg (σ * p1 * ι ℓ * m - (Z ℓ - 1 - σ * p1 * ι ℓ * m))]
    have hR2 : avgL (fun ℓ => (Z ℓ - 1 - σ * p1 * ι ℓ * m) ^ 2) ≤ 2 * CT ^ 2 * (v + m ^ 2) := by
      refine le_trans hZ3 ?_
      have hsv := Real.sq_sqrt hv0
      have hm4 : m ^ 4 ≤ m ^ 2 := by
        have : m ^ 2 ≤ 1 := by nlinarith [abs_nonneg m, sq_abs m]
        nlinarith [sq_nonneg m]
      have hq : (Real.sqrt v + m ^ 2) ^ 2 ≤ 2 * (v + m ^ 2) := by
        have := sq_nonneg (Real.sqrt v - m ^ 2)
        have e : (Real.sqrt v + m ^ 2) ^ 2 = 2 * (Real.sqrt v ^ 2 + (m ^ 2) ^ 2) -
            (Real.sqrt v - m ^ 2) ^ 2 := by ring
        rw [e, hsv, ← pow_mul]; norm_num; linarith
      rw [mul_pow]
      have := mul_le_mul_of_nonneg_left hq (sq_nonneg CT)
      linarith
    refine le_trans (am_avgL_mono hpt) ?_
    have e : avgL (fun ℓ => 2 * (9 * (d : ℝ) ^ 2 * m ^ 2) + 2 * (Z ℓ - 1 - σ * p1 * ι ℓ * m) ^ 2) =
        2 * (9 * (d : ℝ) ^ 2 * m ^ 2) + 2 * avgL (fun ℓ => (Z ℓ - 1 - σ * p1 * ι ℓ * m) ^ 2) := by
      rw [am_avgL_add, am_avgL_const hd, am_avgL_smul]
    rw [e]
    have hdv : 0 ≤ 18 * (d : ℝ) ^ 2 * v := by positivity
    have e2 : (18 * (d : ℝ) ^ 2 + 4 * CT ^ 2) * (m ^ 2 + v) =
        18 * (d : ℝ) ^ 2 * m ^ 2 + 18 * (d : ℝ) ^ 2 * v + 4 * CT ^ 2 * (v + m ^ 2) := by ring
    linarith only [hR2, hdv, e2]
  -- the pairing
  have h2 := pa_amgm (fun ℓ => Z ℓ - 1) (fun ℓ => -(phiTr d δ₀ (xc ℓ) - φm))
    (η := 2 * δ₀ * d) (by positivity)
  have hφ2 : avgL (fun ℓ => (-(phiTr d δ₀ (xc ℓ) - φm)) ^ 2) ≤ (2 * δ₀ * d) ^ 2 * v := by
    rw [hv, ← am_avgL_smul]
    refine am_avgL_mono fun ℓ => ?_
    have := mul_self_le_mul_self (abs_nonneg _) (pr_phi_lip hd hδ₀.le (xc ℓ) m)
    rw [← sq, ← sq, sq_abs, mul_pow, sq_abs] at this
    rw [neg_sq]; exact this
  have hneg : avgL (fun ℓ => (Z ℓ - 1) * -(phiTr d δ₀ (xc ℓ) - φm)) =
      -avgL (fun ℓ => (Z ℓ - 1) * (phiTr d δ₀ (xc ℓ) - φm)) := by
    have := am_avgL_smul (-1) (fun ℓ => (Z ℓ - 1) * (phiTr d δ₀ (xc ℓ) - φm))
    rw [neg_one_mul] at this; rw [← this]; congr 1; funext ℓ; ring
  rw [hneg] at h2
  have h3 : 2 * δ₀ * d / 2 * avgL (fun ℓ => (Z ℓ - 1) ^ 2) ≤
      δ₀ * d * ((18 * (d : ℝ) ^ 2 + 4 * CT ^ 2) * (m ^ 2 + v)) := by
    have := mul_le_mul_of_nonneg_left hZ1sq (show (0 : ℝ) ≤ δ₀ * d by positivity)
    linarith [show 2 * δ₀ * d / 2 * avgL (fun ℓ => (Z ℓ - 1) ^ 2) =
      δ₀ * d * avgL (fun ℓ => (Z ℓ - 1) ^ 2) by ring]
  have h4 : 1 / (2 * (2 * δ₀ * d)) * avgL (fun ℓ => (-(phiTr d δ₀ (xc ℓ) - φm)) ^ 2) ≤
      δ₀ * d * v := by
    have := mul_le_mul_of_nonneg_left hφ2 (show 0 ≤ 1 / (2 * (2 * δ₀ * d)) by positivity)
    rwa [show 1 / (2 * (2 * δ₀ * d)) * ((2 * δ₀ * d) ^ 2 * v) = δ₀ * d * v by field_simp] at this
  rw [hdec]
  have hm2 : 0 ≤ m ^ 2 := sq_nonneg m
  have h5 : δ₀ * d * v ≤ δ₀ * d * (m ^ 2 + v) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e1 : δ₀ * d * (18 * (d : ℝ) ^ 2 + 4 * CT ^ 2 + 1) * (m ^ 2 + v) =
      δ₀ * d * ((18 * (d : ℝ) ^ 2 + 4 * CT ^ 2) * (m ^ 2 + v)) + δ₀ * d * (m ^ 2 + v) := by ring
  have e2 : -(CT * (|g| + m ^ 2 + v)) * (2 * δ₀ * d) = -(2 * δ₀ * d * CT * (|g| + m ^ 2 + v)) := by
    ring
  linarith only [hφs, h1, h2, h3, h4, h5, e1, e2]

end PotAbstract




section PotTree

theorem pr_xv_ext {d : ℕ} (hd : 2 ≤ d) {V : Type*} [DecidableEq V] (P : DirectedProblem V d)
    {t : ℕ} (w : Word d t) (ℓ : Letter d) :
    (P.toTree hd).xv (ext w ℓ) = (P.toTree hd).xc w ℓ.1 ℓ.2 := by
  classical
  unfold DeletionTree.xv DeletionTree.xc DeletionTree.zc
  by_cases hl : (P.toTree hd).live (ext w ℓ)
  · rw [if_pos hl]
  · rw [if_neg hl]
    have : (P.toTree hd).z (ext w ℓ) = 1 := by
      show P.zw (lamc d) (ext w ℓ) = 1
      have hnone : P.run (ext w ℓ) = none := P.en_run_none _ hl
      simp [DirectedProblem.zw, hnone]
    rw [this]

theorem pr_hPot_mem {d : ℕ} (hd : 2 ≤ d) {V : Type*} [DecidableEq V] (P : DirectedProblem V d)
    (R M : ℕ) {t : ℕ} (w : Word d t) : 0 ≤ P.hPot hd R M t w ∧ P.hPot hd R M t w ≤ 1 :=
  ⟨P.ab_absProb_nonneg hd R M _ _ _ _, P.ab_absProb_le_one hd R M _ _ _ _⟩

/-- `f₀/2 ≤ Q ≤ 1` on live rows when `2Kδ₀ d xb ≤ f₀/2`. -/
theorem pr_Q_bounds {d : ℕ} (hd : 2 ≤ d) {α β K δ₀ xb : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hK : 0 ≤ K) (hδ₀ : 0 ≤ δ₀) (hsmall : K * (2 * δ₀ * d * xb) ≤ (1 - α - β) / 2)
    {V : Type*} [DecidableEq V] (P : DirectedProblem V d) (R M : ℕ) {t : ℕ} (w : Word d t)
    (hx : |(P.toTree hd).xv w| ≤ xb) :
    (1 - α - β) / 2 ≤ P.Qpot hd R M α β K δ₀ t w ∧ P.Qpot hd R M α β K δ₀ t w ≤ 1 := by
  obtain ⟨h0, h1⟩ := pr_hPot_mem hd P R M w
  have hF := pa_F_ge hα hβ h0 h1
  have hφ0 := pr_phi_nonneg hd hδ₀ ((P.toTree hd).xv w)
  have hφ1 : phiTr d δ₀ ((P.toTree hd).xv w) ≤ 2 * δ₀ * d * xb :=
    le_trans (pr_phi_le hd hδ₀ _) (mul_le_mul_of_nonneg_left hx (by positivity))
  unfold DirectedProblem.Qpot
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hφ1 hK]
  · nlinarith [mul_nonneg hK hφ0]

theorem pr_angW_le {d : ℕ} (hd : 2 ≤ d) {V : Type*} [DecidableEq V] (P : DirectedProblem V d)
    {t : ℕ} (w : Word d t) (ℓ : Letter d) : (P.toTree hd).angW w ℓ ≤ d := by
  classical
  have hdp := s1_dpos hd
  unfold DeletionTree.angW
  split_ifs with hl
  · have h1 : (P.toTree hd).occ w ≤ 1 := by
      show 1 - P.zw (lamc d) w ≤ 1; linarith [P.zw_pos (lamc_pos hd).le w]
    have h2 : (P.toTree hd).occ (ext w ℓ) ≤ 1 := by
      show 1 - P.zw (lamc d) (ext w ℓ) ≤ 1; linarith [P.zw_pos (lamc_pos hd).le (ext w ℓ)]
    have h3 : 0 ≤ (P.toTree hd).occ w := by
      show 0 ≤ 1 - P.zw (lamc d) w; linarith [P.zw_le_one (lamc_pos hd).le w]
    have h4 : 0 ≤ (P.toTree hd).occ (ext w ℓ) := by
      show 0 ≤ 1 - P.zw (lamc d) (ext w ℓ); linarith [P.zw_le_one (lamc_pos hd).le (ext w ℓ)]
    have : Real.sqrt ((P.toTree hd).occ w * (P.toTree hd).occ (ext w ℓ)) ≤ 1 := by
      rw [Real.sqrt_le_one]; nlinarith
    nlinarith
  · exact hdp.le

/-- Ideal multiplier, rows with `J_R = 0`. -/
theorem pr_ideal_full {d : ℕ} (hd : 2 ≤ d) {Ka Cx xb Cv cφ Cnf α β K δ₀ s : ℝ} {R M : ℕ}
    (hKa : ∀ (N : ℕ) (T : DeletionTree d N) (t : ℕ) (w : Word d t), T.live w →
      avgL (fun ℓ => (T.angW w ℓ - 1) ^ 2) ≤ Ka * (1 - avgL (T.angW w)))
    (hCx : ∀ (N : ℕ) (T : DeletionTree d N) (t : ℕ) (w : Word d t), T.live w →
      avgL (fun ℓ => (T.xc w ℓ.1 ℓ.2 - T.xv w) ^ 2) ≤ Cx * (1 - avgL (T.angW w)))
    (hxb : ∀ (N : ℕ) (T : DeletionTree d N) (t : ℕ) (w : Word d t),
      (∀ π j, |T.xc w π j| ≤ xb) ∧ (T.live w → |T.xv w| ≤ xb))
    (hφd : ∀ (N : ℕ) (T : DeletionTree d N) (t : ℕ) (w : Word d t), T.live w → ∀ δ : ℝ, 0 < δ →
      phiTr d δ (T.xv w) ≤ avgL (fun ℓ => phiTr d δ (T.xc w ℓ.1 ℓ.2)) ∧
      ((∀ π j, uScal d (T.xc w π j) ≤ δ) → uScal d (T.xv w) ≤ δ →
        phiTr d δ (T.xv w) + cφ * T.vDev w ≤ avgL (fun ℓ => phiTr d δ (T.xc w ℓ.1 ℓ.2))))
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1) (hK : 0 ≤ K) (hδ₀ : 0 < δ₀) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (hQsm : K * (2 * δ₀ * d * xb) ≤ (1 - α - β) / 2)
    (hsm : 2 * K * δ₀ * d * (Ka + Cx + xb) + s * (Ka + d * Ka / 2 + 4 * K ^ 2 * δ₀ ^ 2 * d ^ 3 * Cx) ≤
      1 - α - β) (hsβ : 9 * s * d ≤ β / 2)
    {V : Type} [DecidableEq V] (P : DirectedProblem V d) {t : ℕ} (w : Word d t) (hw : P.live w)
    (hCv : ∀ (N : ℕ) (T : DeletionTree d N) (t : ℕ) (w : Word d t), T.live w →
      (∀ ℓ, T.live (ext w ℓ)) → avgL (fun ℓ => T.angW w ℓ ^ 2) - avgL (T.angW w) ^ 2 ≤ Cv * T.vDev w)
    (hCnf : ∀ (N : ℕ) (T : DeletionTree d N) (Nf t : ℕ) (w : Word d t), T.live w →
      T.FullR (Nf + 1) w → ∀ π j, |T.xc w π j| ≤ Cnf / Real.sqrt (Nf + 1))
    (hKc : 9 * Cv ≤ 2 * β * K * cφ) (hR1 : 1 ≤ R)
    (hRφ : (d : ℝ) ^ 2 * Cnf ≤ δ₀ * Real.sqrt R) (hF : (P.toTree hd).FullR R w) :
    avgL (fun ℓ => (P.toTree hd).angW w ℓ ^ (1 + s) * P.Qpot hd R M α β K δ₀ (t + 1) (ext w ℓ)) ≤
      P.Qpot hd R M α β K δ₀ t w := by
  classical
  set T := P.toTree hd with hT
  have hdp := s1_dpos hd
  have hw' : T.live w := hw
  set wf : Letter d → ℝ := fun ℓ => T.angW w ℓ with hwf
  set hc : Letter d → ℝ := fun ℓ => P.hPot hd R M (t + 1) (ext w ℓ) with hhc
  set xcf : Letter d → ℝ := fun ℓ => T.xc w ℓ.1 ℓ.2 with hxcf
  have hQchild : ∀ ℓ, P.Qpot hd R M α β K δ₀ (t + 1) (ext w ℓ) =
      Fpot α β (hc ℓ) - K * phiTr d δ₀ (xcf ℓ) := by
    intro ℓ; unfold DirectedProblem.Qpot; rw [pr_xv_ext hd P w ℓ]
  have hQw : P.Qpot hd R M α β K δ₀ t w =
      Fpot α β (P.hPot hd R M t w) - K * phiTr d δ₀ (T.xv w) := rfl
  have hLHS : avgL (fun ℓ => T.angW w ℓ ^ (1 + s) * P.Qpot hd R M α β K δ₀ (t + 1) (ext w ℓ)) =
      avgL (fun ℓ => wf ℓ ^ (1 + s) * (Fpot α β (hc ℓ) - K * phiTr d δ₀ (xcf ℓ))) := by
    congr 1; funext ℓ; rw [hQchild]
  rw [hLHS, hQw]
  have hw0 : ∀ ℓ, 0 ≤ wf ℓ := fun ℓ => T.am_angW_nonneg w ℓ
  have hwd : ∀ ℓ, wf ℓ ≤ d := fun ℓ => pr_angW_le hd P w ℓ
  have hc0 : ∀ ℓ, 0 ≤ hc ℓ := fun ℓ => (pr_hPot_mem hd P R M _).1
  have hc1 : ∀ ℓ, hc ℓ ≤ 1 := fun ℓ => (pr_hPot_mem hd P R M _).2
  have hh0 := (pr_hPot_mem hd P R M w).1
  have hh1 := (pr_hPot_mem hd P R M w).2
  have hQc : ∀ ℓ, 0 < wf ℓ → 0 ≤ Fpot α β (hc ℓ) - K * phiTr d δ₀ (xcf ℓ) := by
    intro ℓ hpos
    have hl : P.live (ext w ℓ) := by
      by_contra hl
      have : T.angW w ℓ = 0 := by
        unfold DeletionTree.angW; rw [if_neg (show ¬ T.live (ext w ℓ) from hl)]
      simp only [hwf] at hpos; linarith
    have hb := pr_Q_bounds hd hα.le hβ.le hK hδ₀.le hQsm P R M (ext w ℓ) ((hxb _ T _ _).2 hl)
    rw [hQchild] at hb
    linarith [hb.1]
  have hQb := pr_Q_bounds hd hα.le hβ.le hK hδ₀.le hQsm P R M w ((hxb _ T t w).2 hw')
  rw [hQw] at hQb
  have hD0 : 0 ≤ 1 - avgL wf := by linarith [pr_Ew_le hd T w hw']
  have hKa' := hKa _ T t w hw'
  have hCx' := hCx _ T t w hw'
  have hxb' := (hxb _ T t w).2 hw'
  obtain ⟨hid, ha0, haa, -, hH0, -⟩ := P.absorption_identity hd R M w hw
  have hαβ2 : α + 2 * β ≤ 3 := by linarith
  have hbr : 0 ≤ 1 - α - β - 2 * K * δ₀ * d * (Ka + Cx + xb) -
      s * (Ka + d * Ka / 2 + 4 * K ^ 2 * δ₀ ^ 2 * d ^ 3 * Cx) := by linarith
  have hWh : 0 ≤ avgL (fun ℓ => wf ℓ * (hc ℓ - P.hPot hd R M t w) ^ 2) :=
    am_avgL_nonneg fun ℓ => mul_nonneg (hw0 ℓ) (sq_nonneg _)
  have hall : ∀ ℓ, T.live (ext w ℓ) := by
    obtain ⟨R', rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
    intro ℓ; exact (hF ℓ).1
  have hl1 : ∀ ℓ, T.lW R M w ℓ = 1 := fun ℓ => by unfold DeletionTree.lW; rw [if_pos hF]
  have hab0 : P.absorb hd R M t w = 0 := by
    unfold DirectedProblem.absorb
    rw [show (T.lW R M w) = fun _ => (1 : ℝ) from funext hl1, am_avgL_const hd]; ring
  have hao : P.aOld hd R M t w = 0 := le_antisymm (hab0 ▸ haa) ha0
  have hid' : avgL hc = P.hPot hd R M t w + P.HPot hd R M t w := by
    rw [← sub_zero (P.hPot hd R M t w + P.HPot hd R M t w), ← hao, ← hid]
    congr 1; funext ℓ; rw [hl1, one_mul]
  have hFb := pa_full_F wf hc (v := T.vDev w) (Cv := Cv) hd hα.le hβ hαβ hc0 hc1 hh0 hh1 hH0 hid'
    hD0 (hCv _ T t w hw' hall)
  -- `Wh ≤ d B_h`
  have hWB : avgL (fun ℓ => wf ℓ * (hc ℓ - P.hPot hd R M t w) ^ 2) ≤
      d * avgL (fun ℓ => (hc ℓ - P.hPot hd R M t w) ^ 2) := by
    rw [← am_avgL_smul]
    exact am_avgL_mono fun ℓ => mul_le_mul_of_nonneg_right (hwd ℓ) (sq_nonneg _)
  have hFb' : avgL (fun ℓ => wf ℓ * Fpot α β (hc ℓ)) ≤ Fpot α β (P.hPot hd R M t w) -
      (1 - α - β) * (1 - avgL wf) - β / (2 * d) * avgL (fun ℓ => wf ℓ * (hc ℓ - P.hPot hd R M t w) ^ 2) +
      9 / (2 * β) * (Cv * T.vDev w) := by
    have : β / (2 * d) * avgL (fun ℓ => wf ℓ * (hc ℓ - P.hPot hd R M t w) ^ 2) ≤
        β / 2 * avgL (fun ℓ => (hc ℓ - P.hPot hd R M t w) ^ 2) := by
      calc β / (2 * d) * avgL (fun ℓ => wf ℓ * (hc ℓ - P.hPot hd R M t w) ^ 2)
          ≤ β / (2 * d) * (d * avgL (fun ℓ => (hc ℓ - P.hPot hd R M t w) ^ 2)) :=
            mul_le_mul_of_nonneg_left hWB (by positivity)
        _ = β / 2 * avgL (fun ℓ => (hc ℓ - P.hPot hd R M t w) ^ 2) := by field_simp
    linarith
  -- the strict φ-drift
  have hxc : ∀ π j, |T.xc w π j| ≤ Cnf / Real.sqrt R := by
    intro π j
    have hF' : T.FullR (R - 1 + 1) w := by rw [show R - 1 + 1 = R by omega]; exact hF
    have := hCnf _ T (R - 1) t w hw' hF' π j
    rwa [show ((R - 1 : ℕ) : ℝ) + 1 = R by rw [Nat.cast_sub hR1]; push_cast; ring] at this
  have hsqR : 0 < Real.sqrt (R : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hR1)
  have hsmallx : (d : ℝ) * (Cnf / Real.sqrt R) ≤ δ₀ / d := by
    rw [mul_div_assoc', div_le_div_iff₀ hsqR hdp]
    have e : (d : ℝ) * Cnf * d = (d : ℝ) ^ 2 * Cnf := by ring
    linarith only [hRφ, e]
  have hux : ∀ π j, uScal d (T.xc w π j) ≤ δ₀ := by
    intro π j
    refine le_trans (s1_uScal_le hd _) (le_trans (mul_le_mul_of_nonneg_left (hxc π j) hdp.le)
      (le_trans hsmallx (div_le_self hδ₀.le (by exact_mod_cast (by omega : 1 ≤ d)))))
  have hm : |T.mv w| ≤ Cnf / Real.sqrt R := by
    unfold DeletionTree.mv
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / d)]
    calc 1 / (d : ℝ) * |∑ j, T.xc w 1 j| ≤ 1 / (d : ℝ) * ∑ j : Fin d, Cnf / Real.sqrt R :=
          mul_le_mul_of_nonneg_left (le_trans (Finset.abs_sum_le_sum_abs _ _)
            (Finset.sum_le_sum fun j _ => hxc 1 j)) (by positivity)
      _ = Cnf / Real.sqrt R := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  have hux0 : uScal d (T.xv w) ≤ δ₀ := by
    rw [s1_xv_eq hd T w hw']
    have h1 := pr_fScal_le hd (T.mv w)
    refine le_trans (s1_uScal_le hd _) ?_
    calc (d : ℝ) * |fScal d (T.mv w)| ≤ d * (d * |T.mv w|) := mul_le_mul_of_nonneg_left h1 hdp.le
      _ ≤ d * (d * (Cnf / Real.sqrt R)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm hdp.le) hdp.le
      _ ≤ d * (δ₀ / d) := mul_le_mul_of_nonneg_left hsmallx hdp.le
      _ = δ₀ := by field_simp
  have hφ2 := (hφd _ T t w hw' δ₀ hδ₀).2 hux hux0
  have hcore := pa_ideal_core wf hc xcf (h := P.hPot hd R M t w) (x := T.xv w) (α := α) (β := β)
    (K := K) (δ₀ := δ₀) (s := s) (Ka := Ka) (Cx := Cx) (xb := xb) (γ := β / (2 * d))
    (E₁ := 9 / (2 * β) * (Cv * T.vDev w)) (E₂ := cφ * T.vDev w) hd hα.le hβ.le hαβ2 hK hδ₀ hs0
    hs1 hw0 hwd hc0 hc1 hh0 hh1 hQc (by linarith [hQb.1]) hQb.2 hD0 hKa' hCx' hxb' hFb' hφ2
  have hv0 : 0 ≤ T.vDev w := am_avgL_nonneg fun ℓ => sq_nonneg _
  have hE : 9 / (2 * β) * (Cv * T.vDev w) - K * (cφ * T.vDev w) ≤ 0 := by
    have h1 : 9 / (2 * β) * Cv ≤ K * cφ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith only [hKc]
    have h2 := mul_le_mul_of_nonneg_right h1 hv0
    have e : 9 / (2 * β) * (Cv * T.vDev w) - K * (cφ * T.vDev w) =
        9 / (2 * β) * Cv * T.vDev w - K * cφ * T.vDev w := by ring
    linarith only [h2, e]
  have hγ : 0 ≤ β / (2 * d) - 9 * s := by
    rw [sub_nonneg, le_div_iff₀ (by positivity)]; linarith only [hsβ]
  have hX := mul_nonneg hbr hD0
  have hY := mul_nonneg hγ hWh
  linarith only [hcore, hE, hX, hY]

/-- Ideal multiplier, close rows. -/
theorem pr_ideal_close {d : ℕ} (hd : 2 ≤ d) {Ka Cx xb cφ α β K δ₀ s : ℝ} {R M : ℕ}
    (hKa : ∀ (N : ℕ) (T : DeletionTree d N) (t : ℕ) (w : Word d t), T.live w →
      avgL (fun ℓ => (T.angW w ℓ - 1) ^ 2) ≤ Ka * (1 - avgL (T.angW w)))
    (hCx : ∀ (N : ℕ) (T : DeletionTree d N) (t : ℕ) (w : Word d t), T.live w →
      avgL (fun ℓ => (T.xc w ℓ.1 ℓ.2 - T.xv w) ^ 2) ≤ Cx * (1 - avgL (T.angW w)))
    (hxb : ∀ (N : ℕ) (T : DeletionTree d N) (t : ℕ) (w : Word d t),
      (∀ π j, |T.xc w π j| ≤ xb) ∧ (T.live w → |T.xv w| ≤ xb))
    (hφd : ∀ (N : ℕ) (T : DeletionTree d N) (t : ℕ) (w : Word d t), T.live w → ∀ δ : ℝ, 0 < δ →
      phiTr d δ (T.xv w) ≤ avgL (fun ℓ => phiTr d δ (T.xc w ℓ.1 ℓ.2)) ∧
      ((∀ π j, uScal d (T.xc w π j) ≤ δ) → uScal d (T.xv w) ≤ δ →
        phiTr d δ (T.xv w) + cφ * T.vDev w ≤ avgL (fun ℓ => phiTr d δ (T.xc w ℓ.1 ℓ.2))))
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1) (hK : 0 ≤ K) (hδ₀ : 0 < δ₀) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (hQsm : K * (2 * δ₀ * d * xb) ≤ (1 - α - β) / 2)
    (hsm : 2 * K * δ₀ * d * (Ka + Cx + xb) + s * (Ka + d * Ka / 2 + 4 * K ^ 2 * δ₀ ^ 2 * d ^ 3 * Cx) ≤
      1 - α - β) (hsβ : 9 * s * d ≤ β / 2)
    {V : Type} [DecidableEq V] (P : DirectedProblem V d) {t : ℕ} (w : Word d t) (hw : P.live w)
    {Cζ : ℝ} (hCζ : ∀ (R M N : ℕ) (T : DeletionTree d N) (t : ℕ) (w : Word d t), T.live w →
      T.Close R w → ∀ ℓ, |T.lW R M w ℓ - T.angW w ℓ| ≤ Cζ / Real.sqrt (M + 1))
    (hF : ¬ (P.toTree hd).FullR R w) :
    avgL (fun ℓ => (P.toTree hd).angW w ℓ ^ (1 + s) * P.Qpot hd R M α β K δ₀ (t + 1) (ext w ℓ)) ≤
      P.Qpot hd R M α β K δ₀ t w + 3 * |Cζ| / Real.sqrt (M + 1) := by
  classical
  set T := P.toTree hd with hT
  have hdp := s1_dpos hd
  have hw' : T.live w := hw
  set wf : Letter d → ℝ := fun ℓ => T.angW w ℓ with hwf
  set hc : Letter d → ℝ := fun ℓ => P.hPot hd R M (t + 1) (ext w ℓ) with hhc
  set xcf : Letter d → ℝ := fun ℓ => T.xc w ℓ.1 ℓ.2 with hxcf
  have hQchild : ∀ ℓ, P.Qpot hd R M α β K δ₀ (t + 1) (ext w ℓ) =
      Fpot α β (hc ℓ) - K * phiTr d δ₀ (xcf ℓ) := by
    intro ℓ; unfold DirectedProblem.Qpot; rw [pr_xv_ext hd P w ℓ]
  have hQw : P.Qpot hd R M α β K δ₀ t w =
      Fpot α β (P.hPot hd R M t w) - K * phiTr d δ₀ (T.xv w) := rfl
  have hLHS : avgL (fun ℓ => T.angW w ℓ ^ (1 + s) * P.Qpot hd R M α β K δ₀ (t + 1) (ext w ℓ)) =
      avgL (fun ℓ => wf ℓ ^ (1 + s) * (Fpot α β (hc ℓ) - K * phiTr d δ₀ (xcf ℓ))) := by
    congr 1; funext ℓ; rw [hQchild]
  rw [hLHS, hQw]
  have hw0 : ∀ ℓ, 0 ≤ wf ℓ := fun ℓ => T.am_angW_nonneg w ℓ
  have hwd : ∀ ℓ, wf ℓ ≤ d := fun ℓ => pr_angW_le hd P w ℓ
  have hc0 : ∀ ℓ, 0 ≤ hc ℓ := fun ℓ => (pr_hPot_mem hd P R M _).1
  have hc1 : ∀ ℓ, hc ℓ ≤ 1 := fun ℓ => (pr_hPot_mem hd P R M _).2
  have hh0 := (pr_hPot_mem hd P R M w).1
  have hh1 := (pr_hPot_mem hd P R M w).2
  have hQc : ∀ ℓ, 0 < wf ℓ → 0 ≤ Fpot α β (hc ℓ) - K * phiTr d δ₀ (xcf ℓ) := by
    intro ℓ hpos
    have hl : P.live (ext w ℓ) := by
      by_contra hl
      have : T.angW w ℓ = 0 := by
        unfold DeletionTree.angW; rw [if_neg (show ¬ T.live (ext w ℓ) from hl)]
      simp only [hwf] at hpos; linarith
    have hb := pr_Q_bounds hd hα.le hβ.le hK hδ₀.le hQsm P R M (ext w ℓ) ((hxb _ T _ _).2 hl)
    rw [hQchild] at hb
    linarith [hb.1]
  have hQb := pr_Q_bounds hd hα.le hβ.le hK hδ₀.le hQsm P R M w ((hxb _ T t w).2 hw')
  rw [hQw] at hQb
  have hD0 : 0 ≤ 1 - avgL wf := by linarith [pr_Ew_le hd T w hw']
  have hKa' := hKa _ T t w hw'
  have hCx' := hCx _ T t w hw'
  have hxb' := (hxb _ T t w).2 hw'
  obtain ⟨hid, ha0, haa, -, hH0, -⟩ := P.absorption_identity hd R M w hw
  have hαβ2 : α + 2 * β ≤ 3 := by linarith
  have hbr : 0 ≤ 1 - α - β - 2 * K * δ₀ * d * (Ka + Cx + xb) -
      s * (Ka + d * Ka / 2 + 4 * K ^ 2 * δ₀ ^ 2 * d ^ 3 * Cx) := by linarith
  have hWh : 0 ≤ avgL (fun ℓ => wf ℓ * (hc ℓ - P.hPot hd R M t w) ^ 2) :=
    am_avgL_nonneg fun ℓ => mul_nonneg (hw0 ℓ) (sq_nonneg _)
  have hsqM : 0 < Real.sqrt ((M : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have hφ1 := (hφd _ T t w hw' δ₀ hδ₀).1
  set ζ : ℝ := |Cζ| / Real.sqrt ((M : ℝ) + 1) with hζ
  have hζ0 : 0 ≤ ζ := by positivity
  have hwl : ∀ ℓ, |wf ℓ - T.lW R M w ℓ| ≤ ζ := by
    intro ℓ
    have := hCζ R M _ T t w hw' hF ℓ
    rw [abs_sub_comm]
    exact le_trans this (div_le_div_of_nonneg_right (le_abs_self _) hsqM.le)
  have hFb := pa_close_F wf (T.lW R M w) hc (h := P.hPot hd R M t w) (H := P.HPot hd R M t w)
    (aold := P.aOld hd R M t w) hd hα.le hβ.le hαβ hζ0 hwl hc0 hc1 hh0 hh1 hH0 ha0
    (by unfold DirectedProblem.absorb at haa; exact haa) hid
  have hcore := pa_ideal_core wf hc xcf (h := P.hPot hd R M t w) (x := T.xv w) (α := α) (β := β)
    (K := K) (δ₀ := δ₀) (s := s) (Ka := Ka) (Cx := Cx) (xb := xb) (γ := β)
    (E₁ := 3 * ζ) (E₂ := 0) hd hα.le hβ.le hαβ2 hK hδ₀ hs0 hs1 hw0 hwd hc0 hc1 hh0 hh1 hQc
    (by linarith [hQb.1]) hQb.2 hD0 hKa' hCx' hxb' hFb (by rw [add_zero]; exact hφ1)
  have hγ : 0 ≤ β - 9 * s := by
    have : 9 * s ≤ 9 * s * d := le_mul_of_one_le_right (by positivity)
      (by exact_mod_cast (by omega : 1 ≤ d))
    linarith
  have h3 : 3 * |Cζ| / Real.sqrt ((M : ℝ) + 1) = 3 * ζ := by rw [hζ]; ring
  rw [h3]
  have hX := mul_nonneg hbr hD0
  have hY := mul_nonneg hγ hWh
  linarith only [hcore, hX, hY]


/-- **The ideal multiplier on nonfar rows** (both kinds), with explicit smallness conditions. -/
theorem pr_ideal {d : ℕ} (hd : 2 ≤ d) : ∃ (Ka Cx xb Cv cφ Cζ Cnf : ℝ), 0 ≤ Ka ∧ 0 ≤ Cx ∧ 0 ≤ xb ∧
    0 ≤ Cv ∧ 0 < cφ ∧ 0 ≤ Cnf ∧ ∀ (α β K δ₀ s : ℝ) (R M : ℕ), 0 < α → 0 < β → α + β < 1 →
      0 ≤ K → 0 < δ₀ → 0 ≤ s → s ≤ 1 → K * (2 * δ₀ * d * xb) ≤ (1 - α - β) / 2 →
      2 * K * δ₀ * d * (Ka + Cx + xb) + s * (Ka + d * Ka / 2 + 4 * K ^ 2 * δ₀ ^ 2 * d ^ 3 * Cx) ≤
        1 - α - β →
      9 * s * d ≤ β / 2 → 9 * Cv ≤ 2 * β * K * cφ → 1 ≤ R → (d : ℝ) ^ 2 * Cnf ≤ δ₀ * Real.sqrt R →
      ∀ (V : Type) [DecidableEq V] (P : DirectedProblem V d) (t : ℕ) (w : Word d t), P.live w →
        avgL (fun ℓ => (P.toTree hd).angW w ℓ ^ (1 + s) * P.Qpot hd R M α β K δ₀ (t + 1) (ext w ℓ)) ≤
          P.Qpot hd R M α β K δ₀ t w + (3 * |Cζ|) * (P.toTree hd).closeInd R t w / Real.sqrt (M + 1) := by
  obtain ⟨Ka, hKa0, hKa⟩ := pr_dev hd
  obtain ⟨Cx, hCx0, hCx⟩ := pr_x_dev hd
  obtain ⟨xb, hxb0, hxb⟩ := pr_xbound hd
  obtain ⟨Cv, hCv0, hCv⟩ := pr_var_w hd
  obtain ⟨cφ, hcφ, hφd⟩ := pr_phi_avg hd
  obtain ⟨Cζ, hCζ⟩ := lW_close hd
  obtain ⟨Cnf, hCnf0, hCnf⟩ := pot_far_x hd
  refine ⟨Ka, Cx, xb, Cv, cφ, Cζ, Cnf, hKa0, hCx0, hxb0, hCv0, hcφ, hCnf0, ?_⟩
  intro α β K δ₀ s R M hα hβ hαβ hK hδ₀ hs0 hs1 hQsm hsm hsβ hKc hR1 hRφ V _ P t w hw
  classical
  by_cases hF : (P.toTree hd).FullR R w
  · have hci : (P.toTree hd).closeInd R t w = 0 := by
      unfold DeletionTree.closeInd DeletionTree.Close; rw [if_neg (not_not.2 hF)]
    rw [hci, mul_zero, zero_div, add_zero]
    exact pr_ideal_full hd hKa hCx hxb hφd hα hβ hαβ hK hδ₀ hs0 hs1 hQsm hsm hsβ P w hw hCv hCnf hKc hR1 hRφ hF
  · have hci : (P.toTree hd).closeInd R t w = 1 := by
      unfold DeletionTree.closeInd DeletionTree.Close; rw [if_pos hF]
    rw [hci, mul_one]
    exact pr_ideal_close hd hKa hCx hxb hφd hα hβ hαβ hK hδ₀ hs0 hs1 hQsm hsm hsβ P w hw hCζ hF

/-- Small children log vacancies force `|m| ≤ δ` and `u ≤ δ₀` on the row. -/
theorem pr_far_small {d N : ℕ} (hd : 2 ≤ d) (T : DeletionTree d N) {t : ℕ} (w : Word d t)
    (hw : T.live w) {δ δ₀ : ℝ} (hδ0 : 0 ≤ δ) (hδd : (d : ℝ) ^ 2 * δ ≤ δ₀)
    (hx : ∀ π j, |T.xc w π j| ≤ δ) :
    |T.mv w| ≤ δ ∧ (∀ π j, uScal d (T.xc w π j) ≤ δ₀) ∧ uScal d (T.xv w) ≤ δ₀ := by
  have hdp := s1_dpos hd
  have hm_le : |T.mv w| ≤ δ := by
    unfold DeletionTree.mv
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / d)]
    calc 1 / (d : ℝ) * |∑ j, T.xc w 1 j| ≤ 1 / (d : ℝ) * ∑ j : Fin d, δ :=
          mul_le_mul_of_nonneg_left (le_trans (Finset.abs_sum_le_sum_abs _ _)
            (Finset.sum_le_sum fun j _ => hx 1 j)) (by positivity)
      _ = δ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hdδ : (d : ℝ) * δ ≤ δ₀ := by
    have h1 : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right h1 hδ0; linarith
  refine ⟨hm_le, fun π j => le_trans (s1_uScal_le hd _)
    (le_trans (mul_le_mul_of_nonneg_left (hx π j) hdp.le) hdδ), ?_⟩
  rw [s1_xv_eq hd T w hw]
  refine le_trans (s1_uScal_le hd _) ?_
  calc (d : ℝ) * |fScal d (T.mv w)| ≤ d * (d * |T.mv w|) :=
        mul_le_mul_of_nonneg_left (pr_fScal_le hd _) hdp.le
    _ ≤ d * (d * δ) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm_le hdp.le) hdp.le
    _ = (d : ℝ) ^ 2 * δ := by ring
    _ ≤ δ₀ := hδd

/-- Final algebra of the far-row estimate. -/
theorem pa_far_combine {d : ℕ} (hd : 2 ≤ d) {A Bφ Fh φx H g m v E3 p1 K δ₀ C β cT α cφ ρ δ s : ℝ}
    (hFp : A ≤ Fh - α * H + p1 * |g| + |C| * v - cT * (1 - α - β) * m ^ 2 + p1 * |m| * E3 +
      9 / β * |C| ^ 2 * (v + m ^ 4))
    (hFφ : φx + cφ * v - 2 * δ₀ * d * |C| * (|g| + m ^ 2 + v) -
      δ₀ * d * (18 * (d : ℝ) ^ 2 + 4 * |C| ^ 2 + 1) * (m ^ 2 + v) ≤ Bφ)
    (hK : 0 ≤ K) (hδ₀ : 0 < δ₀) (hm_le : |m| ≤ δ) (hE30 : 0 ≤ E3) (hv0 : 0 ≤ v) (hH0 : 0 ≤ H)
    (_hcT : 0 ≤ cT) (hβ : 0 < β)
    (hf3 : 9 / β * C ^ 2 * δ ^ 2 + 2 * K * δ₀ * d * |C| +
      K * δ₀ * d * (18 * (d : ℝ) ^ 2 + 4 * C ^ 2 + 1) ≤ cT * (1 - α - β))
    (hf4 : |C| + 9 / β * C ^ 2 + 2 * K * δ₀ * d * |C| +
      K * δ₀ * d * (18 * (d : ℝ) ^ 2 + 4 * C ^ 2 + 1) ≤ K * cφ)
    (hf5 : (2 + 2 * s + 2 * K * δ₀ * d * |C|) * ρ ≤ 2 * α) (_hρ : 0 ≤ ρ) (hs0 : 0 ≤ s)
    (hp1 : p1 = 2 + 2 * s) :
    A - K * Bφ - (Fh - K * φx) ≤ (2 + 2 * s + 2 * K * δ₀ * d * |C|) / 2 *
        max 0 (2 * |g| - ρ * H) + (2 + 2 * s) * E3 * δ := by
  have hdp := s1_dpos hd
  have hsq : |C| ^ 2 = C ^ 2 := sq_abs C
  rw [hsq] at hFp hFφ
  set Cg : ℝ := 2 + 2 * s + 2 * K * δ₀ * d * |C| with hCg
  have hp10 : 0 ≤ p1 := by rw [hp1]; linarith
  have hmE : p1 * |m| * E3 ≤ p1 * δ * E3 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_le hp10) hE30
  have hm2δ : m ^ 2 ≤ δ ^ 2 := by
    have := mul_self_le_mul_self (abs_nonneg m) hm_le
    rw [← sq, ← sq, sq_abs] at this; exact this
  have hm4 : m ^ 4 ≤ δ ^ 2 * m ^ 2 := by
    have := mul_le_mul_of_nonneg_right hm2δ (sq_nonneg m)
    linarith [show m ^ 4 = m ^ 2 * m ^ 2 by ring]
  have hKφ := mul_le_mul_of_nonneg_left hFφ hK
  have hm2c : (9 / β * C ^ 2 * δ ^ 2 + 2 * K * δ₀ * d * |C| +
      K * δ₀ * d * (18 * (d : ℝ) ^ 2 + 4 * C ^ 2 + 1) - cT * (1 - α - β)) * m ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg m)
  have hvc : (|C| + 9 / β * C ^ 2 + 2 * K * δ₀ * d * |C| +
      K * δ₀ * d * (18 * (d : ℝ) ^ 2 + 4 * C ^ 2 + 1) - K * cφ) * v ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hv0
  have hm4' : 9 / β * C ^ 2 * m ^ 4 ≤ 9 / β * C ^ 2 * δ ^ 2 * m ^ 2 := by
    have := mul_le_mul_of_nonneg_left hm4 (show 0 ≤ 9 / β * C ^ 2 by positivity)
    linarith [show 9 / β * C ^ 2 * (δ ^ 2 * m ^ 2) = 9 / β * C ^ 2 * δ ^ 2 * m ^ 2 by ring]
  set e := max 0 (2 * |g| - ρ * H) with he
  have hge : 2 * |g| ≤ ρ * H + e := by
    have := le_max_right 0 (2 * |g| - ρ * H); linarith
  have hCg0 : 0 ≤ Cg := by rw [hCg]; positivity
  have hgCg : Cg * |g| ≤ Cg / 2 * (ρ * H + e) := by
    have := mul_le_mul_of_nonneg_left hge hCg0; linarith
  have hαH : Cg / 2 * (ρ * H) ≤ α * H := by
    have := mul_le_mul_of_nonneg_right hf5 hH0
    linarith [show Cg / 2 * (ρ * H) = Cg * ρ * H / 2 by ring]
  have hexpand : K * (φx + cφ * v - 2 * δ₀ * d * |C| * (|g| + m ^ 2 + v) -
      δ₀ * d * (18 * (d : ℝ) ^ 2 + 4 * C ^ 2 + 1) * (m ^ 2 + v)) =
      K * φx + K * cφ * v - 2 * K * δ₀ * d * |C| * |g| -
        (2 * K * δ₀ * d * |C| + K * δ₀ * d * (18 * (d : ℝ) ^ 2 + 4 * C ^ 2 + 1)) * m ^ 2 -
        (2 * K * δ₀ * d * |C| + K * δ₀ * d * (18 * (d : ℝ) ^ 2 + 4 * C ^ 2 + 1)) * v := by ring
  rw [hexpand] at hKφ
  have hCgp : Cg = p1 + 2 * K * δ₀ * d * |C| := by rw [hCg, hp1]
  have hp1E : (2 + 2 * s) * E3 * δ = p1 * δ * E3 := by rw [hp1]; ring
  have hCgg : Cg * |g| = p1 * |g| + 2 * K * δ₀ * d * |C| * |g| := by rw [hCgp]; ring
  rw [hp1E]
  linarith only [hFp, hKφ, hmE, hm2c, hvc, hm4', hgCg, hαH, hCgg]

/-- **Far rows** (scale.md (10) with Lemma 2's error and `E_h`). -/
theorem pr_far_row {d : ℕ} (hd : 2 ≤ d) {α β K δ₀ s ρ δ τ cT C δ₁ cφ : ℝ} {R M Nf : ℕ} {ξ : ℝ}
    (htay : ∀ p1 : ℝ, 2 ≤ p1 → p1 ≤ 2 + τ → ∀ (N : ℕ) (T : DeletionTree d N) (t : ℕ) (w : Word d t),
      T.live w → (∀ ℓ, T.live (ext w ℓ)) → (∀ π j, |T.xc w π j| ≤ δ₁) →
      ∀ plus : Bool,
        let σ : ℝ := if plus then 1 else -1
        let Z := fun ℓ => T.Zmul plus p1 (fun _ _ _ => 1) t w ℓ
        avgL Z ≤ 1 + σ * p1 * T.gSib w - cT * T.mv w ^ 2 + C * T.vDev w ∧
        |avgL Z - 1| ≤ C * (|T.gSib w| + T.mv w ^ 2 + T.vDev w) ∧
        avgL (fun ℓ => (Z ℓ - 1 - σ * p1 * (((ℓ.2 : ℕ) : ℝ) - ((d : ℝ) - 1) / 2) * T.mv w) ^ 2) ≤
          (C * (Real.sqrt (T.vDev w) + T.mv w ^ 2)) ^ 2)
    (hφd : ∀ (N : ℕ) (T : DeletionTree d N) (t : ℕ) (w : Word d t), T.live w → ∀ δ : ℝ, 0 < δ →
      phiTr d δ (T.xv w) ≤ avgL (fun ℓ => phiTr d δ (T.xc w ℓ.1 ℓ.2)) ∧
      ((∀ π j, uScal d (T.xc w π j) ≤ δ) → uScal d (T.xv w) ≤ δ →
        phiTr d δ (T.xv w) + cφ * T.vDev w ≤ avgL (fun ℓ => phiTr d δ (T.xc w ℓ.1 ℓ.2))))
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1) (hK : 0 ≤ K) (hδ₀ : 0 < δ₀) (hs0 : 0 ≤ s)
    (hsτ : 2 * s ≤ τ) (hs12 : s ≤ 1 / 2) (hcT : 0 < cT) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hδδ₁ : δ ≤ δ₁)
    (hδd : (d : ℝ) ^ 2 * δ ≤ δ₀)
    (hf3 : 9 / β * C ^ 2 * δ ^ 2 + 2 * K * δ₀ * d * |C| +
      K * δ₀ * d * (18 * (d : ℝ) ^ 2 + 4 * C ^ 2 + 1) ≤ cT * (1 - α - β))
    (hf4 : |C| + 9 / β * C ^ 2 + 2 * K * δ₀ * d * |C| +
      K * δ₀ * d * (18 * (d : ℝ) ^ 2 + 4 * C ^ 2 + 1) ≤ K * cφ)
    (hf5 : (2 + 2 * s + 2 * K * δ₀ * d * |C|) * ρ ≤ 2 * α) (hρ : 0 ≤ ρ)
    {V : Type} [DecidableEq V] (P : DirectedProblem V d) (b : Factor d)
    (hbs : (P.toTree hd).BalanceSpec Nf ξ b) (plus : Bool) {t : ℕ} (w : Word d t) (hw : P.live w)
    (hF : (P.toTree hd).FullR Nf w) (hRN : R ≤ Nf) (hR1 : 1 ≤ R)
    (hx : ∀ π j, |(P.toTree hd).xc w π j| ≤ δ) :
    P.driftExc hd plus (2 + 2 * s) b R M α β K δ₀ t w ≤
      (2 + 2 * s + 2 * K * δ₀ * d * |C|) / 2 *
          max 0 (2 * |(P.toTree hd).gSib w| - ρ * P.HPot hd R M t w) +
        (2 + 2 * s) * (((d : ℝ) - 1) / 2 * 3) * δ * P.ehSpread hd R M t w := by
  classical
  set T := P.toTree hd with hT
  set p1 : ℝ := 2 + 2 * s with hp1
  have hdp := s1_dpos hd
  have hw' : T.live w := hw
  have hall : ∀ ℓ, T.live (ext w ℓ) := by
    have h1 := P.loc_fullR_mono hd 1 Nf (by omega) w hF
    intro ℓ; exact (h1 ℓ).1
  have hFR : T.FullR R w := P.loc_fullR_mono hd R Nf hRN w hF
  -- l = 1, no absorption, E h_i = h + H
  have hl1 : ∀ ℓ, T.lW R M w ℓ = 1 := fun ℓ => by unfold DeletionTree.lW; rw [if_pos hFR]
  obtain ⟨hid, ha0, haa, hh0', hH0, -⟩ := P.absorption_identity hd R M w hw
  have hab0 : P.absorb hd R M t w = 0 := by
    unfold DirectedProblem.absorb
    rw [show (T.lW R M w) = fun _ => (1 : ℝ) from funext hl1, am_avgL_const hd]; ring
  have hao : P.aOld hd R M t w = 0 := le_antisymm (hab0 ▸ haa) ha0
  set hc : Letter d → ℝ := fun ℓ => P.hPot hd R M (t + 1) (ext w ℓ) with hhc
  have hid' : avgL hc = P.hPot hd R M t w + P.HPot hd R M t w := by
    rw [← sub_zero (P.hPot hd R M t w + P.HPot hd R M t w), ← hao, ← hid]
    congr 1; funext ℓ; rw [hl1, one_mul]
  -- the multiplier is the Taylor one
  set Z : Letter d → ℝ := fun ℓ => T.Zmul plus p1 (fun _ _ _ => 1) t w ℓ with hZdef
  have hZeq : ∀ ℓ, T.Zmul plus p1 b t w ℓ = Z ℓ := by
    intro ℓ
    have hb1 : b t w ℓ = 1 := (hbs.2 t w ℓ hw').2.1 (hall ℓ) hF
    simp only [hZdef]; unfold DeletionTree.Zmul; rw [if_pos (hall ℓ), if_pos (hall ℓ), hb1]
  set xcf : Letter d → ℝ := fun ℓ => T.xc w ℓ.1 ℓ.2 with hxcf
  have hQchild : ∀ ℓ, P.Qpot hd R M α β K δ₀ (t + 1) (ext w ℓ) =
      Fpot α β (hc ℓ) - K * phiTr d δ₀ (xcf ℓ) := by
    intro ℓ; unfold DirectedProblem.Qpot; rw [pr_xv_ext hd P w ℓ]
  have hdrift : P.driftExc hd plus p1 b R M α β K δ₀ t w =
      avgL (fun ℓ => Z ℓ * Fpot α β (hc ℓ)) - K * avgL (fun ℓ => Z ℓ * phiTr d δ₀ (xcf ℓ)) -
        (Fpot α β (P.hPot hd R M t w) - K * phiTr d δ₀ (T.xv w)) := by
    show avgL (fun ℓ => if P.live (ext w ℓ) then T.Zmul plus p1 b t w ℓ *
      P.Qpot hd R M α β K δ₀ (t + 1) (ext w ℓ) else 0) - P.Qpot hd R M α β K δ₀ t w = _
    have e : (fun ℓ => if P.live (ext w ℓ) then T.Zmul plus p1 b t w ℓ *
        P.Qpot hd R M α β K δ₀ (t + 1) (ext w ℓ) else 0) =
        fun ℓ => Z ℓ * Fpot α β (hc ℓ) + (-K) * (Z ℓ * phiTr d δ₀ (xcf ℓ)) := by
      funext ℓ; rw [if_pos (show P.live (ext w ℓ) from hall ℓ), hZeq, hQchild]; ring
    rw [e, am_avgL_add, am_avgL_smul]
    show _ = _ - (Fpot α β (P.hPot hd R M t w) - K * phiTr d δ₀ (T.xv w))
    rw [show P.Qpot hd R M α β K δ₀ t w = Fpot α β (P.hPot hd R M t w) - K * phiTr d δ₀ (T.xv w)
      from rfl]; ring
  rw [hdrift]
  -- Taylor
  have hp1a : 2 ≤ p1 := by linarith
  have hp1b : p1 ≤ 2 + τ := by linarith
  obtain ⟨hZ1, hZ2, hZ3⟩ := htay p1 hp1a hp1b _ T t w hw' hall (fun π j => le_trans (hx π j) hδδ₁) plus
  set σ : ℝ := if plus then 1 else -1 with hσdef
  have hσ : |σ| = 1 := by rw [hσdef]; split_ifs <;> simp
  set g := T.gSib w with hg
  set m := T.mv w with hm
  set v := T.vDev w with hv
  have hv0 : 0 ≤ v := am_avgL_nonneg fun ℓ => sq_nonneg _
  have hZ1' : avgL Z ≤ 1 + σ * p1 * g - cT * m ^ 2 + |C| * v := by
    have := mul_le_mul_of_nonneg_right (le_abs_self C) hv0; linarith
  have hZ2' : |avgL Z - 1| ≤ |C| * (|g| + m ^ 2 + v) := by
    have h0 : 0 ≤ |g| + m ^ 2 + v := by positivity
    exact le_trans hZ2 (mul_le_mul_of_nonneg_right (le_abs_self C) h0)
  have hZ3' : avgL (fun ℓ => (Z ℓ - 1 - σ * p1 * (((ℓ.2 : ℕ) : ℝ) - ((d : ℝ) - 1) / 2) * m) ^ 2) ≤
      (|C| * (Real.sqrt v + m ^ 2)) ^ 2 := by
    rw [mul_pow, sq_abs, ← mul_pow]; exact hZ3
  -- spreads
  set sp : Fin d → ℝ := fun j =>
    (DirectedProblem.selLetters j).sup' (DirectedProblem.selLetters_nonempty j) hc -
      (DirectedProblem.selLetters j).inf' (DirectedProblem.selLetters_nonempty j) hc with hsp
  set rr : Fin d → ℝ := fun j =>
    (DirectedProblem.selLetters j).inf' (DirectedProblem.selLetters_nonempty j) hc with hrr
  have hc0 : ∀ ℓ, 0 ≤ hc ℓ := fun ℓ => (pr_hPot_mem hd P R M _).1
  have hc1 : ∀ ℓ, hc ℓ ≤ 1 := fun ℓ => (pr_hPot_mem hd P R M _).2
  have hmem : ∀ ℓ : Letter d, ℓ ∈ DirectedProblem.selLetters (ℓ.1 ℓ.2) := fun ℓ => by
    simp [DirectedProblem.selLetters]
  have hr0 : ∀ j, 0 ≤ rr j := fun j => by
    simp only [hrr]; exact Finset.le_inf' _ _ fun ℓ _ => hc0 ℓ
  have hr1 : ∀ j, rr j ≤ 1 := fun j => by
    simp only [hrr]
    obtain ⟨ℓ, hℓ⟩ := DirectedProblem.selLetters_nonempty j
    exact le_trans (Finset.inf'_le _ hℓ) (hc1 ℓ)
  have hspb : ∀ ℓ : Letter d, |hc ℓ - rr (ℓ.1 ℓ.2)| ≤ sp (ℓ.1 ℓ.2) := by
    intro ℓ
    have h1 : rr (ℓ.1 ℓ.2) ≤ hc ℓ := Finset.inf'_le _ (hmem ℓ)
    have h2 : hc ℓ ≤ (DirectedProblem.selLetters (ℓ.1 ℓ.2)).sup'
        (DirectedProblem.selLetters_nonempty (ℓ.1 ℓ.2)) hc := Finset.le_sup' _ (hmem ℓ)
    rw [abs_of_nonneg (by linarith)]; simp only [hsp]; linarith
  have hEh : P.ehSpread hd R M t w = (1 / (d : ℝ)) * ∑ j, sp j := rfl
  have hhb := pr_hPot_mem hd P R M w
  have hFp := pa_far_F hd Z hc rr sp (h := P.hPot hd R M t w) (H := P.HPot hd R M t w) (m := m)
    (g := g) (v := v) (σ := σ) (p1 := p1) (cT := cT) (CT := |C|) hα.le hβ hαβ hσ (by linarith)
    (abs_nonneg C) hcT.le hv0 hZ1' hZ3' hc0 hc1 hhb.1 hhb.2 hH0 hid' hr0 hr1 hspb
  -- strict φ-drift
  obtain ⟨hm_le, hux, hux0⟩ := pr_far_small hd T w hw' hδ0 hδd hx
  have hφs := (hφd _ T t w hw' δ₀ hδ₀).2 hux hux0
  have hFφ := pa_far_phi hd Z xcf (x := T.xv w) (m := m) (g := g) (v := v) (σ := σ) (p1 := p1)
    (CT := |C|) (cφ := cφ) hδ₀ hσ (by linarith) (by linarith) (abs_nonneg C)
    (le_trans hm_le hδ1) rfl hZ2' hZ3' hφs
  -- combine
  rw [hEh]
  have hE30 : 0 ≤ ((d : ℝ) - 1) / 2 * 3 * ((1 / (d : ℝ)) * ∑ j, sp j) := by
    have : 0 ≤ ∑ j, sp j := Finset.sum_nonneg fun j _ => by
      simp only [hsp]; obtain ⟨ℓ, hℓ⟩ := DirectedProblem.selLetters_nonempty j
      exact sub_nonneg.2 (le_trans (Finset.inf'_le _ hℓ) (Finset.le_sup' _ hℓ))
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    have : (0 : ℝ) ≤ ((d : ℝ) - 1) / 2 := by linarith
    positivity
  have hc := pa_far_combine hd hFp hFφ hK hδ₀ hm_le hE30 hv0 hH0 hcT.le hβ hf3 hf4 hf5 hρ hs0 hp1
  refine le_trans hc (le_of_eq ?_)
  rw [hp1]; ring

/-- `a * (b / (a' + 1)) ≤ b` style choice helper: if `0 ≤ a ≤ a'`, `0 ≤ b` and `0 ≤ x ≤ b / (a' + 1)`
then `a * x ≤ b`. -/
theorem pr_choice {a a' b x : ℝ} (ha : 0 ≤ a) (haa : a ≤ a') (hb : 0 ≤ b) (_hx0 : 0 ≤ x)
    (hx : x ≤ b / (a' + 1)) : a * x ≤ b := by
  have ha1 : 0 < a' + 1 := by linarith
  have h1 : a * x ≤ a * (b / (a' + 1)) := mul_le_mul_of_nonneg_left hx ha
  have h2 : a * (b / (a' + 1)) ≤ b := by
    rw [mul_div_assoc', div_le_iff₀ ha1]; nlinarith
  linarith

/-- A threshold for a monotone linear condition `a y ≤ b`. -/
theorem pc_thr {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    0 < b / (a + 1) ∧ ∀ y, 0 ≤ y → y ≤ b / (a + 1) → a * y ≤ b :=
  ⟨by positivity, fun y hy0 hy => pr_choice ha le_rfl hb.le hy0 hy⟩

theorem pc_rho : ∃ ρ α β : ℝ, (1 + Real.sqrt 3) / 3 < ρ ∧ ρ < 1 ∧ 0 ≤ ρ ∧ ρ < α ∧ α < 1 ∧
    0 < α ∧ 0 < β ∧ α + β < 1 := by
  have hs3 : Real.sqrt 3 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs30 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  refine ⟨((1 + Real.sqrt 3) / 3 + 1) / 2, (((1 + Real.sqrt 3) / 3 + 1) / 2 + 1) / 2,
    (1 - (((1 + Real.sqrt 3) / 3 + 1) / 2 + 1) / 2) / 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first | positivity | linarith

theorem pc_K {Cv cφ cφ' C β : ℝ} (hβ : 0 < β) (hcφ : 0 < cφ) (hcφ' : 0 < cφ') (hCv : 0 ≤ Cv) :
    ∃ K : ℝ, 0 < K ∧ 9 * Cv ≤ 2 * β * K * cφ ∧ |C| + 9 / β * C ^ 2 ≤ K * cφ' / 2 := by
  refine ⟨9 * Cv / (2 * β * cφ) + 2 * (|C| + 9 / β * C ^ 2) / cφ' + 1, by positivity, ?_, ?_⟩
  · have h1 : 9 * Cv / (2 * β * cφ) * (2 * β * cφ) = 9 * Cv := by field_simp
    have h2 : 0 ≤ (2 * (|C| + 9 / β * C ^ 2) / cφ' + 1) * (2 * β * cφ) := by positivity
    nlinarith
  · have h1 : 2 * (|C| + 9 / β * C ^ 2) / cφ' * (cφ' / 2) = |C| + 9 / β * C ^ 2 := by field_simp
    have h2 : 0 ≤ (9 * Cv / (2 * β * cφ) + 1) * (cφ' / 2) := by positivity
    nlinarith

theorem pc_delta {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ a₅ b₅ : ℝ} (h1 : 0 ≤ a₁) (h1' : 0 < b₁) (h2 : 0 ≤ a₂)
    (h2' : 0 < b₂) (h3 : 0 ≤ a₃) (h3' : 0 < b₃) (h4 : 0 ≤ a₄) (h4' : 0 < b₄) (h5 : 0 ≤ a₅)
    (h5' : 0 < b₅) : ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ a₁ * x ≤ b₁ ∧ a₂ * x ≤ b₂ ∧ a₃ * x ≤ b₃ ∧
      a₄ * x ≤ b₄ ∧ a₅ * x ≤ b₅ := by
  obtain ⟨p1, q1⟩ := pc_thr h1 h1'
  obtain ⟨p2, q2⟩ := pc_thr h2 h2'
  obtain ⟨p3, q3⟩ := pc_thr h3 h3'
  obtain ⟨p4, q4⟩ := pc_thr h4 h4'
  obtain ⟨p5, q5⟩ := pc_thr h5 h5'
  set x := min (min (b₁ / (a₁ + 1)) (b₂ / (a₂ + 1))) (min (min (b₃ / (a₃ + 1)) (b₄ / (a₄ + 1)))
    (min (b₅ / (a₅ + 1)) 1)) with hx
  have hx0 : 0 < x := lt_min (lt_min p1 p2) (lt_min (lt_min p3 p4) (lt_min p5 one_pos))
  refine ⟨x, hx0, le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)),
    q1 x hx0.le (le_trans (min_le_left _ _) (min_le_left _ _)),
    q2 x hx0.le (le_trans (min_le_left _ _) (min_le_right _ _)),
    q3 x hx0.le (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))),
    q4 x hx0.le (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))),
    q5 x hx0.le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))⟩

theorem pc_s {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ} (h1 : 0 ≤ a₁) (h1' : 0 < b₁) (h2 : 0 ≤ a₂)
    (h2' : 0 < b₂) (h3 : 0 ≤ a₃) (h3' : 0 < b₃) (h4 : 0 ≤ a₄) (h4' : 0 < b₄) :
    ∃ x : ℝ, 0 < x ∧ x ≤ 1 / 4 ∧ a₁ * x ≤ b₁ ∧ a₂ * x ≤ b₂ ∧ a₃ * x ≤ b₃ ∧ a₄ * x ≤ b₄ := by
  obtain ⟨x, hx0, hx1, q1, q2, q3, q4, q5⟩ := pc_delta h1 h1' h2 h2' h3 h3' h4 h4'
    (show (0 : ℝ) ≤ 4 by norm_num) (show (0 : ℝ) < 1 by norm_num)
  exact ⟨x, hx0, by linarith, q1, q2, q3, q4⟩

/-- The far-row multiplier bound in the `Cf` form. -/
theorem pc_far_form {A B e eh δ X : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (he : 0 ≤ e) (hδeh : 0 ≤ δ * eh)
    (h : X ≤ A * e + B * δ * eh) : X ≤ (A + B) * (e + δ * eh) := by
  have e1 : B * δ * eh = B * (δ * eh) := by ring
  rw [e1] at h
  nlinarith [mul_nonneg hA hδeh, mul_nonneg hB he]

/-- The scalar conditions of the far-row estimate. -/
theorem pc_far_conds {d : ℕ} {K δ₀ s ρ α β C cT cφ' Y δ δa : ℝ} (hβ : 0 < β) (hK : 0 ≤ K)
    (hδ₀ : 0 ≤ δ₀) (hcT : 0 ≤ cT) (hf₀ : 0 < 1 - α - β) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hs0 : 0 ≤ s) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (hδa : δ ≤ δa) (hδad : δa = cT * (1 - α - β) * β / (18 * C ^ 2 + 1))
    (hY : Y = 2 * d * |C| + d * (18 * (d : ℝ) ^ 2 + 4 * C ^ 2 + 1))
    (hF3a : K * Y * δ₀ ≤ cT * (1 - α - β) / 2) (hF4a : Y * δ₀ ≤ cφ' / 2)
    (hF5a : 2 * K * d * |C| * δ₀ ≤ α - ρ) (hKc' : |C| + 9 / β * C ^ 2 ≤ K * cφ' / 2)
    (hsα : 2 * s ≤ α - ρ) :
    (9 / β * C ^ 2 * δ ^ 2 + 2 * K * δ₀ * d * |C| +
        K * δ₀ * d * (18 * (d : ℝ) ^ 2 + 4 * C ^ 2 + 1) ≤ cT * (1 - α - β)) ∧
    (|C| + 9 / β * C ^ 2 + 2 * K * δ₀ * d * |C| +
        K * δ₀ * d * (18 * (d : ℝ) ^ 2 + 4 * C ^ 2 + 1) ≤ K * cφ') ∧
    ((2 + 2 * s + 2 * K * δ₀ * d * |C|) * ρ ≤ 2 * α) := by
  have hYe : 2 * K * δ₀ * d * |C| + K * δ₀ * d * (18 * (d : ℝ) ^ 2 + 4 * C ^ 2 + 1) =
      K * Y * δ₀ := by rw [hY]; ring
  refine ⟨?_, ?_, ?_⟩
  · have hδ2 : δ ^ 2 ≤ δa := by
      have : δ ^ 2 ≤ δ := by nlinarith
      linarith
    have h2 : 9 / β * C ^ 2 * δ ^ 2 ≤ 9 / β * C ^ 2 * δa :=
      mul_le_mul_of_nonneg_left hδ2 (by positivity)
    have h3 : 9 / β * C ^ 2 * δa ≤ cT * (1 - α - β) / 2 := by
      rw [hδad]
      have e : 9 / β * C ^ 2 * (cT * (1 - α - β) * β / (18 * C ^ 2 + 1)) =
          cT * (1 - α - β) * (9 * C ^ 2 / (18 * C ^ 2 + 1)) := by field_simp
      rw [e]
      have h4 : 9 * C ^ 2 / (18 * C ^ 2 + 1) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      have := mul_le_mul_of_nonneg_left h4 (show 0 ≤ cT * (1 - α - β) by positivity)
      linarith
    linarith
  · have := mul_le_mul_of_nonneg_left hF4a hK
    have e : K * (Y * δ₀) = K * Y * δ₀ := by ring
    linarith
  · have hC : 2 * K * δ₀ * d * |C| ≤ α - ρ := by
      linarith [show 2 * K * d * |C| * δ₀ = 2 * K * δ₀ * d * |C| by ring]
    have h1 : 2 * s * ρ ≤ α - ρ := by
      have := mul_le_mul_of_nonneg_left hρ1.le (show 0 ≤ 2 * s by positivity); linarith
    have hCn : 0 ≤ 2 * K * δ₀ * d * |C| := by positivity
    have h2 : 2 * K * δ₀ * d * |C| * ρ ≤ 2 * K * δ₀ * d * |C| := by
      have := mul_le_mul_of_nonneg_left hρ1.le hCn; linarith
    have e : (2 + 2 * s + 2 * K * δ₀ * d * |C|) * ρ = 2 * ρ + 2 * s * ρ + 2 * K * δ₀ * d * |C| * ρ := by
      ring
    linarith

/-- **SCALE-POT rows**, proof. -/
theorem pot_rows_core {d : ℕ} (hd : 2 ≤ d) : ∃ (α β K δ₀ s ρ δf Cc Cf : ℝ) (Rφ : ℕ),
    0 < α ∧ 0 < β ∧ α + β < 1 ∧ 0 < K ∧ 0 < δ₀ ∧ 0 < s ∧ s ≤ 1 / 4 ∧
    (1 + Real.sqrt 3) / 3 < ρ ∧ ρ < 1 ∧ 0 < δf ∧ 0 ≤ Cc ∧ 0 ≤ Cf ∧
    (∀ (V : Type) [DecidableEq V] (P : DirectedProblem V d) (R M t : ℕ) (w : Word d t), P.live w →
      (1 - α - β) / 2 ≤ P.Qpot hd R M α β K δ₀ t w ∧ P.Qpot hd R M α β K δ₀ t w ≤ 1) ∧
    (∀ R M : ℕ, Rφ ≤ R → ∀ (V : Type) [DecidableEq V] (P : DirectedProblem V d) (t : ℕ)
      (w : Word d t), P.live w →
        avgL (fun ℓ => (P.toTree hd).angW w ℓ ^ (1 + s) * P.Qpot hd R M α β K δ₀ (t + 1) (ext w ℓ)) ≤
          P.Qpot hd R M α β K δ₀ t w + Cc * (P.toTree hd).closeInd R t w / Real.sqrt (M + 1)) ∧
    (∀ (R M Nf : ℕ) (ξ δ : ℝ), Rφ ≤ R → R ≤ Nf → 0 ≤ δ → δ ≤ δf →
      ∀ (V : Type) [DecidableEq V] (P : DirectedProblem V d) (b : Factor d),
        (P.toTree hd).BalanceSpec Nf ξ b → ∀ (plus : Bool) (t : ℕ) (w : Word d t), P.live w →
          (P.toTree hd).FullR Nf w → (∀ π j, |(P.toTree hd).xc w π j| ≤ δ) →
          P.driftExc hd plus (2 + 2 * s) b R M α β K δ₀ t w ≤
            Cf * (max 0 (2 * |(P.toTree hd).gSib w| - ρ * P.HPot hd R M t w) +
              δ * P.ehSpread hd R M t w)) := by
  obtain ⟨Ka, Cx, xb, Cv, cφ, Cζ, Cnf, hKa0, hCx0, hxb0, hCv0, hcφ, hCnf0, hideal⟩ := pr_ideal hd
  obtain ⟨xb', hxb'0, hxb'⟩ := pr_xbound hd
  obtain ⟨cφ', hcφ', hφd'⟩ := pr_phi_avg hd
  obtain ⟨τ, cT, C, δ₁, hτ, hcT, hδ₁, htay⟩ := taylor_far hd
  have hdp := s1_dpos hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  obtain ⟨ρ, α, β, hρ1, hρ2, hρ0, hαρ, hα1, hα0, hβ0, hαβ⟩ := pc_rho
  have hf₀0 : 0 < 1 - α - β := by linarith
  obtain ⟨K, hK0, hKc, hKc'⟩ := pc_K (C := C) hβ0 hcφ hcφ' hCv0
  set Y : ℝ := 2 * d * |C| + d * (18 * (d : ℝ) ^ 2 + 4 * C ^ 2 + 1) with hY
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  obtain ⟨δ₀, hδ₀0, hδ₀1, hQa, hS1a, hF3a, hF4a, hF5a⟩ := pc_delta
    (a₁ := K * (2 * d * (xb + xb'))) (b₁ := (1 - α - β) / 2)
    (a₂ := 2 * K * d * (Ka + Cx + xb)) (b₂ := (1 - α - β) / 2)
    (a₃ := K * Y) (b₃ := cT * (1 - α - β) / 2) (a₄ := Y) (b₄ := cφ' / 2)
    (a₅ := 2 * K * d * |C|) (b₅ := α - ρ) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) hY0 (by positivity) (by positivity)
    (by linarith)
  have hxx : K * (2 * δ₀ * d * xb) + K * (2 * δ₀ * d * xb') = K * (2 * d * (xb + xb')) * δ₀ := by ring
  have hq1 : 0 ≤ K * (2 * δ₀ * d * xb) := by positivity
  have hq2 : 0 ≤ K * (2 * δ₀ * d * xb') := by positivity
  have hQ1 : K * (2 * δ₀ * d * xb) ≤ (1 - α - β) / 2 := by linarith
  have hQ2 : K * (2 * δ₀ * d * xb') ≤ (1 - α - β) / 2 := by linarith
  set Bs : ℝ := Ka + d * Ka / 2 + 4 * K ^ 2 * δ₀ ^ 2 * d ^ 3 * Cx with hBs
  have hBs0 : 0 ≤ Bs := by rw [hBs]; positivity
  obtain ⟨s, hs0, hs14, hsτ, hsα, hsB, hsβ'⟩ := pc_s (a₁ := 2) (b₁ := τ) (a₂ := 2) (b₂ := α - ρ)
    (a₃ := Bs) (b₃ := (1 - α - β) / 2) (a₄ := 18 * d) (b₄ := β) (by norm_num) hτ (by norm_num)
    (by linarith) hBs0 (by positivity) (by positivity) hβ0
  have hsβ : 9 * s * d ≤ β / 2 := by linarith [show 18 * (d : ℝ) * s = 2 * (9 * s * d) by ring]
  set δa : ℝ := cT * (1 - α - β) * β / (18 * C ^ 2 + 1) with hδa
  have hδa0 : 0 < δa := by rw [hδa]; positivity
  set δf : ℝ := min (min δ₁ 1) (min (δ₀ / (d : ℝ) ^ 2) δa) with hδf
  have hδf0 : 0 < δf := lt_min (lt_min hδ₁ one_pos) (lt_min (by positivity) hδa0)
  obtain ⟨Rφ₀, hRφ₀⟩ : ∃ n : ℕ, ((d : ℝ) ^ 2 * Cnf / δ₀) ^ 2 ≤ n := exists_nat_ge _
  set Rφ : ℕ := max Rφ₀ 1 with hRφ
  set Af : ℝ := (2 + 2 * s + 2 * K * δ₀ * d * |C|) / 2 with hAf
  set Bf : ℝ := (2 + 2 * s) * (((d : ℝ) - 1) / 2 * 3) with hBf
  have hAf0 : 0 ≤ Af := by rw [hAf]; positivity
  have hBf0 : 0 ≤ Bf := by
    have : (0 : ℝ) ≤ ((d : ℝ) - 1) / 2 * 3 := by linarith
    rw [hBf]; positivity
  refine ⟨α, β, K, δ₀, s, ρ, δf, 3 * |Cζ|, Af + Bf, Rφ, hα0, hβ0, hαβ, hK0, hδ₀0, hs0, hs14, hρ1,
    hρ2, hδf0, by positivity, by linarith, ?_, ?_, ?_⟩
  · intro V _ P R M t w hw
    exact pr_Q_bounds hd hα0.le hβ0.le hK0.le hδ₀0.le hQ2 P R M w ((hxb' _ _ t w).2 hw)
  · intro R M hR V _ P t w hw
    have hR1 : 1 ≤ R := le_trans (le_max_right _ _) hR
    have hRφ' : (d : ℝ) ^ 2 * Cnf ≤ δ₀ * Real.sqrt R := by
      have hRR : ((d : ℝ) ^ 2 * Cnf / δ₀) ^ 2 ≤ R := by
        have : (Rφ₀ : ℝ) ≤ R := by exact_mod_cast le_trans (le_max_left _ _) hR
        linarith
      have := Real.le_sqrt_of_sq_le hRR
      rw [div_le_iff₀ hδ₀0] at this; linarith
    have hsm : 2 * K * δ₀ * d * (Ka + Cx + xb) + s * (Ka + d * Ka / 2 + 4 * K ^ 2 * δ₀ ^ 2 * d ^ 3 * Cx) ≤
        1 - α - β := by
      have e1 : s * (Ka + d * Ka / 2 + 4 * K ^ 2 * δ₀ ^ 2 * d ^ 3 * Cx) = Bs * s := by rw [hBs]; ring
      have e2 : 2 * K * δ₀ * d * (Ka + Cx + xb) = 2 * K * d * (Ka + Cx + xb) * δ₀ := by ring
      rw [e1, e2]; linarith
    exact hideal α β K δ₀ s R M hα0 hβ0 hαβ hK0.le hδ₀0 hs0.le (by linarith) hQ1 hsm hsβ hKc hR1
      hRφ' V P t w hw
  · intro R M Nf ξ δ hR hRN hδ0 hδδf V _ P b hbs plus t w hw hF hx
    have hR1 : 1 ≤ R := le_trans (le_max_right _ _) hR
    have hδ1 : δ ≤ 1 := le_trans hδδf (le_trans (min_le_left _ _) (min_le_right _ _))
    have hδδ₁ : δ ≤ δ₁ := le_trans hδδf (le_trans (min_le_left _ _) (min_le_left _ _))
    have hδd' : δ ≤ δ₀ / (d : ℝ) ^ 2 := le_trans hδδf (le_trans (min_le_right _ _) (min_le_left _ _))
    have hδa' : δ ≤ δa := le_trans hδδf (le_trans (min_le_right _ _) (min_le_right _ _))
    have hδd : (d : ℝ) ^ 2 * δ ≤ δ₀ := by
      rw [le_div_iff₀ (by positivity)] at hδd'; linarith
    obtain ⟨hf3, hf4, hf5⟩ := pc_far_conds (d := d) hβ0 hK0.le hδ₀0.le hcT.le hf₀0 hρ0 hρ2 hs0.le hδ0 hδ1
      hδa' hδa hY hF3a hF4a hF5a hKc' hsα
    have h := pr_far_row hd (M := M) htay hφd' hα0 hβ0 hαβ hK0.le hδ₀0 hs0.le (by linarith)
      (by linarith) hcT hδ0 hδ1 hδδ₁ hδd hf3 hf4 hf5 hρ0 P b hbs plus w hw hF hRN hR1 hx
    have heh0 : 0 ≤ P.ehSpread hd R M t w := by
      unfold DirectedProblem.ehSpread
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j₀ _ => sub_nonneg.2 ?_)
      obtain ⟨ℓ, hℓ⟩ := DirectedProblem.selLetters_nonempty j₀
      exact le_trans (Finset.inf'_le (fun ℓ => P.hPot hd R M (t + 1) (ext w ℓ)) hℓ)
        (Finset.le_sup' (fun ℓ => P.hPot hd R M (t + 1) (ext w ℓ)) hℓ)
    exact pc_far_form hAf0 hBf0 (le_max_left _ _) (mul_nonneg hδ0 heh0) h

end PotTree

/-- **SCALE-POT rows** (scale.md lines 160–246). -/
theorem pot_rows {d : ℕ} (hd : 2 ≤ d) : ∃ (α β K δ₀ s ρ δf Cc Cf : ℝ) (Rφ : ℕ),
    0 < α ∧ 0 < β ∧ α + β < 1 ∧ 0 < K ∧ 0 < δ₀ ∧ 0 < s ∧ s ≤ 1 / 4 ∧
    (1 + Real.sqrt 3) / 3 < ρ ∧ ρ < 1 ∧ 0 < δf ∧ 0 ≤ Cc ∧ 0 ≤ Cf ∧
    (∀ (V : Type) [DecidableEq V] (P : DirectedProblem V d) (R M t : ℕ) (w : Word d t), P.live w →
      (1 - α - β) / 2 ≤ P.Qpot hd R M α β K δ₀ t w ∧ P.Qpot hd R M α β K δ₀ t w ≤ 1) ∧
    (∀ R M : ℕ, Rφ ≤ R → ∀ (V : Type) [DecidableEq V] (P : DirectedProblem V d) (t : ℕ)
      (w : Word d t), P.live w →
        avgL (fun ℓ => (P.toTree hd).angW w ℓ ^ (1 + s) * P.Qpot hd R M α β K δ₀ (t + 1) (ext w ℓ)) ≤
          P.Qpot hd R M α β K δ₀ t w + Cc * (P.toTree hd).closeInd R t w / Real.sqrt (M + 1)) ∧
    (∀ (R M Nf : ℕ) (ξ δ : ℝ), Rφ ≤ R → R ≤ Nf → 0 ≤ δ → δ ≤ δf →
      ∀ (V : Type) [DecidableEq V] (P : DirectedProblem V d) (b : Factor d),
        (P.toTree hd).BalanceSpec Nf ξ b → ∀ (plus : Bool) (t : ℕ) (w : Word d t), P.live w →
          (P.toTree hd).FullR Nf w → (∀ π j, |(P.toTree hd).xc w π j| ≤ δ) →
          P.driftExc hd plus (2 + 2 * s) b R M α β K δ₀ t w ≤
            Cf * (max 0 (2 * |(P.toTree hd).gSib w| - ρ * P.HPot hd R M t w) +
              δ * P.ehSpread hd R M t w)) :=
  pot_rows_core hd

/-- Arithmetic of the nonfar row bound. -/
theorem pot_arith_nonfar {A B Q X e c : ℝ} (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1) (hX : 0 ≤ X)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (he1 : 1 ≤ e) (he : e ≤ 1 + 2 * c) (hA : A ≤ e * B)
    (hB : B ≤ Q + X) : A - Q ≤ 2 * c * 1 + 3 * X := by
  have h1 : e * B ≤ e * (Q + X) := mul_le_mul_of_nonneg_left hB (by linarith)
  have h2 : (e - 1) * Q ≤ 2 * c := by nlinarith
  have h3 : e * X ≤ 3 * X := mul_le_mul_of_nonneg_right (by linarith) hX
  nlinarith

/-- Arithmetic of the far row bound. -/
theorem pot_arith_far {D a b c Y Cf δ : ℝ} (hY : 0 ≤ Y) (h : D ≤ Cf * (a + δ * b)) :
    D ≤ c * 0 + Y + Cf * a + Cf * δ * b := by
  nlinarith

open Classical in
/-- On nonfar rows the multiplier is the ideal one, `Z = w^{p₁/2} e^{±p₁η}` with `|η| ≤ ξ`. -/
theorem pot_nonfar_Z {d : ℕ} (hd : 2 ≤ d) {V : Type*} [DecidableEq V] (P : DirectedProblem V d)
    {Nf : ℕ} {ξ : ℝ} {b : Factor d} (hbs : (P.toTree hd).BalanceSpec Nf ξ b) (plus : Bool)
    {p1 : ℝ} (hp1 : 0 < p1) {t : ℕ} (w : Word d t) (hw : P.live w)
    (hfar : ¬ (P.toTree hd).FullR Nf w) (Qc : Letter d → ℝ)
    (hQc : ∀ ℓ, P.live (ext w ℓ) → 0 ≤ Qc ℓ) :
    avgL (fun ℓ => if P.live (ext w ℓ) then (P.toTree hd).Zmul plus p1 b t w ℓ * Qc ℓ else 0) ≤
      Real.exp (p1 * ξ) * avgL (fun ℓ => (P.toTree hd).angW w ℓ ^ (p1 / 2) * Qc ℓ) := by
  classical
  set T := P.toTree hd with hT
  rw [← am_avgL_smul]
  refine am_avgL_mono fun ℓ => ?_
  by_cases hl : P.live (ext w ℓ)
  · rw [if_pos hl]
    have hl' : T.live (ext w ℓ) := hl
    have hw' : T.live w := hw
    have hη := (hbs.2 t w ℓ hw').2.2 hl' hfar
    have hsum := T.Uplus_add_Uminus hd w hw' ℓ hl'
    have hpos : 0 < T.angW w ℓ := by
      have ho : 0 < T.occ w := by unfold DeletionTree.occ; linarith [T.z_lt_one hd w hw']
      have hoc : 0 < T.occ (ext w ℓ) := by unfold DeletionTree.occ; linarith [T.z_lt_one hd _ hl']
      unfold DeletionTree.angW; rw [if_pos hl']; positivity
    have hrp : T.angW w ℓ ^ (p1 / 2) = Real.exp (Real.log (T.angW w ℓ) * (p1 / 2)) :=
      Real.rpow_def_of_pos hpos _
    have hZ : T.Zmul plus p1 b t w ℓ ≤ Real.exp (p1 * ξ) * T.angW w ℓ ^ (p1 / 2) := by
      unfold DeletionTree.Zmul
      rw [if_pos hl', hrp, ← Real.exp_add]
      apply Real.exp_le_exp.2
      unfold DeletionTree.idealLog at hη
      rw [abs_le] at hη
      cases plus
      · simp only [Bool.false_eq_true, if_false]
        nlinarith [hη.1, hη.2]
      · simp only [if_true]
        nlinarith [hη.1, hη.2]
    calc T.Zmul plus p1 b t w ℓ * Qc ℓ ≤ Real.exp (p1 * ξ) * T.angW w ℓ ^ (p1 / 2) * Qc ℓ :=
          mul_le_mul_of_nonneg_right hZ (hQc ℓ hl)
      _ = _ := by ring
  · rw [if_neg hl]
    have h0 : T.angW w ℓ = 0 := by
      unfold DeletionTree.angW; rw [if_neg (show ¬ T.live (ext w ℓ) from hl)]
    rw [h0, Real.zero_rpow (by positivity), zero_mul, mul_zero]

/-- The pointwise row bound behind `scale_potential`: on nonfar rows the drift excess is at most
`2p₁ξ + 3 Cc J_R/√(M+1)`, on far rows at most `Cf((2|g| - ρH)_+ + δ E_h)`. -/
theorem pot_pointwise {d : ℕ} (hd : 2 ≤ d) {α β K δ₀ s ρ δf Cc Cf Cx : ℝ} {Rφ : ℕ}
    (hαβ : α + β < 1) (hs : 0 < s) (hCc : 0 ≤ Cc) (hCf : 0 ≤ Cf)
    (hQ : ∀ (V : Type) [DecidableEq V] (P : DirectedProblem V d) (R M t : ℕ) (w : Word d t), P.live w →
      (1 - α - β) / 2 ≤ P.Qpot hd R M α β K δ₀ t w ∧ P.Qpot hd R M α β K δ₀ t w ≤ 1)
    (hideal : ∀ R M : ℕ, Rφ ≤ R → ∀ (V : Type) [DecidableEq V] (P : DirectedProblem V d) (t : ℕ)
      (w : Word d t), P.live w →
        avgL (fun ℓ => (P.toTree hd).angW w ℓ ^ (1 + s) * P.Qpot hd R M α β K δ₀ (t + 1) (ext w ℓ)) ≤
          P.Qpot hd R M α β K δ₀ t w + Cc * (P.toTree hd).closeInd R t w / Real.sqrt (M + 1))
    (hfar : ∀ (R M Nf : ℕ) (ξ δ : ℝ), Rφ ≤ R → R ≤ Nf → 0 ≤ δ → δ ≤ δf →
      ∀ (V : Type) [DecidableEq V] (P : DirectedProblem V d) (b : Factor d),
        (P.toTree hd).BalanceSpec Nf ξ b → ∀ (plus : Bool) (t : ℕ) (w : Word d t), P.live w →
          (P.toTree hd).FullR Nf w → (∀ π j, |(P.toTree hd).xc w π j| ≤ δ) →
          P.driftExc hd plus (2 + 2 * s) b R M α β K δ₀ t w ≤
            Cf * (max 0 (2 * |(P.toTree hd).gSib w| - ρ * P.HPot hd R M t w) +
              δ * P.ehSpread hd R M t w))
    (hCx : ∀ (N : ℕ) (T : DeletionTree d N) (Nf t : ℕ) (w : Word d t), T.live w →
      T.FullR (Nf + 1) w → ∀ π j, |T.xc w π j| ≤ Cx / Real.sqrt (Nf + 1))
    {R M Nf : ℕ} (hRφ : Rφ ≤ R) (hRN : R + 1 ≤ Nf) {δ : ℝ} (hδdef : δ = Cx / Real.sqrt (((Nf - 1 : ℕ) : ℝ) + 1))
    (hδ0 : 0 ≤ δ) (hδf' : δ ≤ δf) {ξ : ℝ} (hξ : 0 < ξ) (hpξ : (2 + 2 * s) * ξ ≤ 1)
    (V : Type) [DecidableEq V] (P : DirectedProblem V d) (b : Factor d)
    (hbs : (P.toTree hd).BalanceSpec Nf ξ b) (plus : Bool) (t : ℕ) (w : Word d t) (hw : P.liveP t w) :
    (P.toTree hd).potDefect ((P.toTree hd).Zmul plus (2 + 2 * s) b) (P.Qpot hd R M α β K δ₀) t w ≤
      (2 * (2 + 2 * s) * ξ) * (P.toTree hd).closeInd Nf t w +
        (3 * Cc / Real.sqrt ((M : ℝ) + 1)) * (P.toTree hd).closeInd R t w +
        Cf * (P.toTree hd).onFull Nf (fun t w => max 0 (2 * |(P.toTree hd).gSib w| -
          ρ * P.HPot hd R M t w)) t w +
        (Cf * δ) * (P.toTree hd).onFull Nf (P.ehSpread hd R M) t w := by
  classical
  set p1 : ℝ := 2 + 2 * s with hp1
  have hp1pos : 0 < p1 := by linarith
  have hNf1 : Nf - 1 + 1 = Nf := by omega
  set T := P.toTree hd with hT
  set e : Fn d := fun t w => max 0 (2 * |T.gSib w| - ρ * P.HPot hd R M t w) with he
  have hexp : Real.exp (p1 * ξ) ≤ 1 + 2 * (p1 * ξ) := by
    have hx0 : 0 ≤ p1 * ξ := by positivity
    have h := Real.abs_exp_sub_one_sub_id_le (x := p1 * ξ) (by rw [abs_of_nonneg hx0]; exact hpξ)
    have h' := (abs_le.1 h).2
    nlinarith
  have hw' : P.live w := hw
  have hcl0 : 0 ≤ T.closeInd Nf t w := by unfold DeletionTree.closeInd; split_ifs <;> norm_num
  have hcr0 : 0 ≤ T.closeInd R t w := by unfold DeletionTree.closeInd; split_ifs <;> norm_num
  have he0 : ∀ t w, 0 ≤ e t w := fun t w => le_max_left _ _
  have heh0 : ∀ t (w : Word d t), 0 ≤ P.ehSpread hd R M t w := by
    intro t w
    unfold DirectedProblem.ehSpread
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j₀ _ => sub_nonneg.2 ?_)
    obtain ⟨ℓ, hℓ⟩ := DirectedProblem.selLetters_nonempty j₀
    exact le_trans (Finset.inf'_le (fun ℓ => P.hPot hd R M (t + 1) (ext w ℓ)) hℓ)
      (Finset.le_sup' (fun ℓ => P.hPot hd R M (t + 1) (ext w ℓ)) hℓ)
  have hof0 : 0 ≤ T.onFull Nf e t w := by unfold DeletionTree.onFull; split_ifs <;> simp [he0]
  have hoh0 : 0 ≤ T.onFull Nf (P.ehSpread hd R M) t w := by
    unfold DeletionTree.onFull; split_ifs <;> simp [heh0]
  rw [P.potDefect_eq hd plus p1 b R M α β K δ₀ t w]
  refine max_le (by positivity) ?_
  by_cases hF : T.FullR Nf w
  · -- far row
    have hx : ∀ π j, |T.xc w π j| ≤ δ := by
      intro π j
      have hF' : T.FullR (Nf - 1 + 1) w := by rw [hNf1]; exact hF
      rw [hδdef]; exact hCx _ T (Nf - 1) t w hw' hF' π j
    have h := hfar R M Nf ξ δ hRφ (by omega) hδ0 hδf' V P b hbs plus t w hw' hF hx
    have hc : T.closeInd Nf t w = 0 := by
      unfold DeletionTree.closeInd DeletionTree.Close; rw [if_neg (not_not.2 hF)]
    have ho1 : T.onFull Nf e t w = e t w := by unfold DeletionTree.onFull; rw [if_pos hF]
    have ho2 : T.onFull Nf (P.ehSpread hd R M) t w = P.ehSpread hd R M t w := by
      unfold DeletionTree.onFull; rw [if_pos hF]
    rw [hc, ho1, ho2]
    exact pot_arith_far (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hCc)
      (Real.sqrt_nonneg _)) hcr0) h
  · -- nonfar row
    have hc : T.closeInd Nf t w = 1 := by
      unfold DeletionTree.closeInd DeletionTree.Close; rw [if_pos hF]
    have hQw := hQ V P R M t w hw'
    have hZ := pot_nonfar_Z hd P hbs plus hp1pos w hw' hF
      (fun ℓ => P.Qpot hd R M α β K δ₀ (t + 1) (ext w ℓ))
      (fun ℓ hl => le_trans (by linarith) (hQ V P R M (t + 1) (ext w ℓ) hl).1)
    have hI := hideal R M hRφ V P t w hw'
    have hp2 : p1 / 2 = 1 + s := by rw [hp1]; ring
    rw [hp2] at hZ
    have hE1 : 1 ≤ Real.exp (p1 * ξ) := Real.one_le_exp (by positivity)
    have hJ : Cc * T.closeInd R t w / Real.sqrt ((M : ℝ) + 1) =
        (Cc / Real.sqrt ((M : ℝ) + 1)) * T.closeInd R t w := by ring
    rw [hJ] at hI
    have hcc0 : 0 ≤ (Cc / Real.sqrt ((M : ℝ) + 1)) * T.closeInd R t w :=
      mul_nonneg (div_nonneg hCc (Real.sqrt_nonneg _)) hcr0
    have hdef : P.driftExc hd plus p1 b R M α β K δ₀ t w =
        avgL (fun ℓ => if P.live (ext w ℓ) then T.Zmul plus p1 b t w ℓ *
          P.Qpot hd R M α β K δ₀ (t + 1) (ext w ℓ) else 0) - P.Qpot hd R M α β K δ₀ t w := rfl
    rw [hdef, hc]
    have h3 : (3 * Cc / Real.sqrt ((M : ℝ) + 1)) * T.closeInd R t w =
        3 * ((Cc / Real.sqrt ((M : ℝ) + 1)) * T.closeInd R t w) := by ring
    rw [h3]
    have hf0 : (0 : ℝ) ≤ (1 - α - β) / 2 := div_nonneg (by linarith only [hαβ]) (by norm_num)
    have hfin := pot_arith_nonfar (le_trans hf0 hQw.1) hQw.2 hcc0 (by positivity) hpξ hE1 hexp hZ hI
    have hof : 0 ≤ Cf * T.onFull Nf e t w + Cf * δ * T.onFull Nf (P.ehSpread hd R M) t w :=
      add_nonneg (mul_nonneg hCf hof0) (mul_nonneg (mul_nonneg hCf hδ0) hoh0)
    linarith only [hfin, hof]

/-- **SCALE-POT** (scale.md (7), with (8)–(10) and the exponent refinement, lines 160–246;
balance.tex Lemma `lem:balanceQ`). There are `α, β, K, δ₀` and an exponent `p₁ > 2`, fixed
first, such that for every `ε' > 0` one can choose `R, M, N` and then all sufficiently small `ξ`
so that, for every step factor implementing the prescription (`BalanceSpec N ξ`) on any directed
problem, `f₀/2 ≤ Q ≤ 1` on live rows (`f₀ = 1 - α - β`) and, for both signs, the drift excess `e'`
of `Z·Q` has expected remaining sum at most `ε'` from every prefix. -/
theorem scale_potential {d : ℕ} (hd : 2 ≤ d) :
    ∃ α β K δ₀ p1 : ℝ, 0 < α ∧ 0 < β ∧ α + β < 1 ∧ 0 < K ∧ 0 < δ₀ ∧ 2 < p1 ∧
      ∀ ε' : ℝ, 0 < ε' → ∃ R M Nf : ℕ, ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ ξ₀ →
        ∀ (V : Type) [DecidableEq V] (P : DirectedProblem V d) (b : Factor d),
          (P.toTree hd).BalanceSpec Nf ξ b →
          (∀ t (w : Word d t), P.live w →
            (1 - α - β) / 2 ≤ P.Qpot hd R M α β K δ₀ t w ∧ P.Qpot hd R M α β K δ₀ t w ≤ 1) ∧
          ∀ plus : Bool, UnifRem P.liveP
            ((P.toTree hd).potDefect ((P.toTree hd).Zmul plus p1 b) (P.Qpot hd R M α β K δ₀)) ε' := by
  classical
  obtain ⟨α, β, K, δ₀, s, ρ, δf, Cc, Cf, Rφ, hα, hβ, hαβ, hK, hδ₀, hs, hs4, hρ1, hρ2, hδf, hCc,
    hCf, hQ, hideal, hfar⟩ := pot_rows hd
  obtain ⟨Cx, hCx0, hCx⟩ := pot_far_x hd
  have hdp : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  refine ⟨α, β, K, δ₀, 2 + 2 * s, hα, hβ, hαβ, hK, hδ₀, by linarith, fun ε' hε' => ?_⟩
  set p1 : ℝ := 2 + 2 * s with hp1
  have hp1pos : 0 < p1 := by linarith
  -- Lemma 2 and the choice of `R`
  obtain ⟨R₀, hR₀⟩ := scale_lemma2 hd ρ hρ1 hρ2 (ε' / (4 * (Cf + 1))) (by positivity)
  set R : ℕ := max R₀ Rφ with hR
  obtain ⟨M₀, hM₀⟩ := hR₀ R (le_max_left _ _)
  obtain ⟨M₁, hM₁⟩ := eh_sum hd R
  set CR : ℝ := (R : ℝ) * ((d.factorial * d : ℕ) : ℝ) ^ R with hCR
  have hCR0 : 0 ≤ CR := by positivity
  -- `M`: the close-row error `3 Cc CR / √(M+1) ≤ ε'/4`
  obtain ⟨Mζ, hMζ⟩ : ∃ Mζ : ℕ, (12 * Cc * CR / ε') ^ 2 ≤ Mζ := exists_nat_ge _
  set M : ℕ := max M₀ (max M₁ Mζ) with hM
  have hMζ' : 3 * Cc * CR / Real.sqrt ((M : ℝ) + 1) ≤ ε' / 4 := by
    have hsq : 0 < Real.sqrt ((M : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have hMM : (Mζ : ℝ) ≤ M := by exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _)
    have h1 : 12 * Cc * CR / ε' ≤ Real.sqrt ((M : ℝ) + 1) :=
      Real.le_sqrt_of_sq_le (by linarith)
    rw [div_le_iff₀ hε'] at h1
    rw [div_le_iff₀ hsq]
    nlinarith
  obtain ⟨N₀, hN₀⟩ := hM₀ M (le_max_left _ _)
  obtain ⟨Ceh, N₁, hN₁⟩ := hM₁ M (le_trans (le_max_left _ _) (le_max_right _ _))
  -- `Nf`: far children have `|x| ≤ δ = Cx/√Nf`, with `δ ≤ δf` and `Cf δ Ceh ≤ ε'/4`
  obtain ⟨Nδ, hNδ⟩ : ∃ Nδ : ℕ, (Cx / δf) ^ 2 + (4 * Cf * Cx * (|Ceh| + 1) / ε') ^ 2 ≤ Nδ :=
    exists_nat_ge _
  set Nf : ℕ := max (max N₀ N₁) (max Nδ (R + 1)) + 1 with hNf
  set δ : ℝ := Cx / Real.sqrt (((Nf - 1 : ℕ) : ℝ) + 1) with hδ
  have hNf1 : Nf - 1 + 1 = Nf := by omega
  have hδ0 : 0 ≤ δ := by positivity
  have hsqN : (Nδ : ℝ) ≤ ((Nf - 1 : ℕ) : ℝ) + 1 := by
    have : Nδ ≤ Nf - 1 := by omega
    have : (Nδ : ℝ) ≤ ((Nf - 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hsqpos : 0 < Real.sqrt (((Nf - 1 : ℕ) : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have hδf' : δ ≤ δf := by
    rw [hδ, div_le_iff₀ hsqpos]
    have h1 : Cx / δf ≤ Real.sqrt (((Nf - 1 : ℕ) : ℝ) + 1) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith [sq_nonneg (4 * Cf * Cx * (|Ceh| + 1) / ε')]
    rw [div_le_iff₀ hδf] at h1; linarith
  have hδeh : Cf * δ * Ceh ≤ ε' / 4 := by
    have h1 : 4 * Cf * Cx * (|Ceh| + 1) / ε' ≤ Real.sqrt (((Nf - 1 : ℕ) : ℝ) + 1) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith [sq_nonneg (Cx / δf)]
    rw [div_le_iff₀ hε'] at h1
    have h2 : Cf * δ * (|Ceh| + 1) ≤ ε' / 4 := by
      rw [hδ, mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ hsqpos]
      nlinarith
    have h3 : Cf * δ * Ceh ≤ Cf * δ * (|Ceh| + 1) :=
      mul_le_mul_of_nonneg_left (by linarith [le_abs_self Ceh]) (by positivity)
    linarith
  set CN : ℝ := (Nf : ℝ) * ((d.factorial * d : ℕ) : ℝ) ^ Nf with hCN
  have hCN0 : 0 ≤ CN := by positivity
  set ξ₀ : ℝ := min (1 / p1) (ε' / (8 * p1 * (CN + 1))) with hξ₀
  have hξ₀0 : 0 < ξ₀ := lt_min (by positivity) (by positivity)
  refine ⟨R, M, Nf, ξ₀, hξ₀0, fun ξ hξ hξξ V _ P b hbs => ⟨fun t w hw => hQ V P R M t w hw,
    fun plus => ?_⟩⟩
  have hpξ : p1 * ξ ≤ 1 := by
    have := le_trans hξξ (min_le_left _ _)
    rw [le_div_iff₀ hp1pos] at this; linarith
  set T := P.toTree hd with hT
  set e : Fn d := fun t w => max 0 (2 * |T.gSib w| - ρ * P.HPot hd R M t w) with he
  have hpt : ∀ t (w : Word d t), P.liveP t w →
      T.potDefect (T.Zmul plus p1 b) (P.Qpot hd R M α β K δ₀) t w ≤
        (2 * p1 * ξ) * T.closeInd Nf t w + (3 * Cc / Real.sqrt ((M : ℝ) + 1)) * T.closeInd R t w +
          Cf * T.onFull Nf e t w + (Cf * δ) * T.onFull Nf (P.ehSpread hd R M) t w :=
    fun t w hw => pot_pointwise hd hαβ hs hCc hCf hQ hideal hfar hCx (le_max_right _ _)
      (by omega) hδ hδ0 hδf' hξ hpξ V P b hbs plus t w hw
  -- remaining sums
  intro k t0 w0
  have hsum := s1_remSum_mono P.liveP 0 (fun t _ w hw => hpt t w hw) k t0 w0 (Nat.zero_le _)
  refine le_trans hsum ?_
  rw [s1_remSum_add, s1_remSum_add, s1_remSum_add, s1_remSum_smul, s1_remSum_smul,
    s1_remSum_smul, s1_remSum_smul]
  have b1 : remSum P.liveP (T.closeInd Nf) k t0 w0 ≤ CN := close_sum_le hd Nf P.S.card T k t0 w0
  have b2 : remSum P.liveP (T.closeInd R) k t0 w0 ≤ CR := close_sum_le hd R P.S.card T k t0 w0
  have b3 : remSum P.liveP (T.onFull Nf e) k t0 w0 ≤ ε' / (4 * (Cf + 1)) :=
    hN₀ Nf (by omega) V P k t0 w0
  have b4 : remSum P.liveP (T.onFull Nf (P.ehSpread hd R M)) k t0 w0 ≤ Ceh :=
    hN₁ Nf (by omega) V P k t0 w0
  have n1 : 0 ≤ remSum P.liveP (T.closeInd Nf) k t0 w0 :=
    s1_remSum_nonneg _ (fun t w _ => by unfold DeletionTree.closeInd; split_ifs <;> norm_num) _ _ _
  have n2 : 0 ≤ remSum P.liveP (T.closeInd R) k t0 w0 :=
    s1_remSum_nonneg _ (fun t w _ => by unfold DeletionTree.closeInd; split_ifs <;> norm_num) _ _ _
  have t1 : 2 * p1 * ξ * remSum P.liveP (T.closeInd Nf) k t0 w0 ≤ ε' / 4 := by
    have hξ' : ξ ≤ ε' / (8 * p1 * (CN + 1)) := le_trans hξξ (min_le_right _ _)
    have hpos : 0 < 8 * p1 * (CN + 1) := by positivity
    rw [le_div_iff₀ hpos] at hξ'
    have h1 : 2 * p1 * ξ * remSum P.liveP (T.closeInd Nf) k t0 w0 ≤ 2 * p1 * ξ * (CN + 1) :=
      mul_le_mul_of_nonneg_left (by linarith only [b1]) (by positivity)
    have h2 : 2 * p1 * ξ * (CN + 1) = ξ * (8 * p1 * (CN + 1)) / 4 := by ring
    linarith only [h1, h2, hξ']
  have t2 : 3 * Cc / Real.sqrt ((M : ℝ) + 1) * remSum P.liveP (T.closeInd R) k t0 w0 ≤ ε' / 4 := by
    have h1 : 3 * Cc / Real.sqrt ((M : ℝ) + 1) * remSum P.liveP (T.closeInd R) k t0 w0 ≤
        3 * Cc / Real.sqrt ((M : ℝ) + 1) * CR :=
      mul_le_mul_of_nonneg_left b2 (div_nonneg (mul_nonneg (by norm_num) hCc) (Real.sqrt_nonneg _))
    have h2 : 3 * Cc / Real.sqrt ((M : ℝ) + 1) * CR = 3 * Cc * CR / Real.sqrt ((M : ℝ) + 1) :=
      div_mul_eq_mul_div _ _ _
    linarith only [h1, h2, hMζ']
  have t3 : Cf * remSum P.liveP (T.onFull Nf e) k t0 w0 ≤ ε' / 4 := by
    have h1 := mul_le_mul_of_nonneg_left b3 hCf
    have h2 : Cf * (ε' / (4 * (Cf + 1))) = ε' / 4 * (Cf / (Cf + 1)) := by
      field_simp
    have h3 : Cf / (Cf + 1) ≤ 1 := by rw [div_le_one (by linarith only [hCf])]; linarith only
    have h4 : ε' / 4 * (Cf / (Cf + 1)) ≤ ε' / 4 * 1 :=
      mul_le_mul_of_nonneg_left h3 (by linarith only [hε'])
    linarith only [h1, h2, h4]
  have t4 : Cf * δ * remSum P.liveP (T.onFull Nf (P.ehSpread hd R M)) k t0 w0 ≤ ε' / 4 :=
    le_trans (mul_le_mul_of_nonneg_left b4 (mul_nonneg hCf hδ0)) hδeh
  linarith only [t1, t2, t3, t4]

/-! ## The supermartingale argument (helpers for `scale_supermartingale`) -/

theorem sm_Dw_nonneg {d : ℕ} (b : Factor d) (hb : ∀ t w ℓ, 0 ≤ b t w ℓ) :
    ∀ (t : ℕ) (w : Word d t), 0 ≤ Dw b t w
  | 0, w => by simp [Dw]
  | t + 1, w => by
    simp only [Dw]
    exact mul_nonneg (sm_Dw_nonneg b hb t _) (hb _ _ _)

theorem sm_Dw_ext {d : ℕ} (b : Factor d) {t : ℕ} (w : Word d t) (ℓ : Letter d) :
    Dw b (t + 1) (ext w ℓ) = Dw b t w * b t w ℓ := by
  simp only [Dw, ext, Fin.tail_cons, Fin.cons_zero]

open Classical in
theorem sm_liveMax_ext {d : ℕ} (live : LiveP d) (F : Fn d) {t : ℕ} (w : Word d t) (ℓ : Letter d) :
    liveMax live F (t + 1) (ext w ℓ) =
      if live (t + 1) (ext w ℓ) then max (liveMax live F t w) (F (t + 1) (ext w ℓ))
      else liveMax live F t w := by
  show liveMaxFrom live 0 F (t + 1) (ext w ℓ) = _
  simp only [liveMaxFrom, ext, Fin.tail_cons, Nat.zero_le, true_and]
  rfl

theorem sm_liveMax_mono {d : ℕ} (live : LiveP d) (F : Fn d) (t : ℕ) (w : Word d (t + 1)) :
    liveMax live F t (Fin.tail w) ≤ liveMax live F (t + 1) w := by
  show liveMaxFrom live 0 F t (Fin.tail w) ≤ liveMaxFrom live 0 F (t + 1) w
  simp only [liveMaxFrom]
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

/-- A running maximum is dominated by any nonnegative, prefix-monotone majorant. -/
theorem sm_liveMax_le {d : ℕ} (live : LiveP d) (F G : Fn d) (hG0 : ∀ t w, 0 ≤ G t w)
    (hGm : ∀ (t : ℕ) (w : Word d (t + 1)), G t (Fin.tail w) ≤ G (t + 1) w)
    (hFG : ∀ t w, live t w → F t w ≤ G t w) :
    ∀ (t : ℕ) (w : Word d t), liveMax live F t w ≤ G t w
  | 0, w => by
    show liveMaxFrom live 0 F 0 w ≤ G 0 w
    simp only [liveMaxFrom]
    split_ifs with h
    · exact max_le (hG0 0 w) (hFG 0 w h.2)
    · exact hG0 0 w
  | t + 1, w => by
    show liveMaxFrom live 0 F (t + 1) w ≤ G (t + 1) w
    have ih : liveMaxFrom live 0 F t (Fin.tail w) ≤ G t (Fin.tail w) :=
      sm_liveMax_le live F G hG0 hGm hFG t (Fin.tail w)
    simp only [liveMaxFrom]
    split_ifs with h
    · exact max_le (le_trans ih (hGm t w)) (hFG (t + 1) w h.2)
    · exact le_trans ih (hGm t w)

open Classical in
theorem sm_cumSum_mono {d : ℕ} (live : LiveP d) (e : Fn d) (he : ∀ t w, 0 ≤ e t w) (t : ℕ)
    (w : Word d (t + 1)) : cumSum live e t (Fin.tail w) ≤ cumSum live e (t + 1) w := by
  simp only [cumSum]
  split_ifs
  · linarith [he t (Fin.tail w)]
  · simp

/-- `(max y m)^r + C m (max y m)^{r-1} ≤ y^r + C m y^{r-1}` for `C = r/(1-r)` (weighted AM–GM). -/
theorem sm_scalar {y m r : ℝ} (hy : 0 < y) (hm : 0 ≤ m) (hr0 : 0 < r) (hr1 : r < 1) :
    (max y m) ^ r + r / (1 - r) * m * (max y m) ^ (r - 1) ≤
      y ^ r + r / (1 - r) * m * y ^ (r - 1) := by
  rcases le_or_gt m y with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h.le]
    have hm0 : 0 < m := lt_trans hy h
    have h1r : 0 < 1 - r := by linarith
    have hamgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 - r) (w₂ := r) (p₁ := y)
      (p₂ := m) h1r.le hr0.le hy.le hm (by ring)
    have e1 : y ^ (1 - r) * y ^ (r - 1) = 1 := by
      rw [← Real.rpow_add hy]; simp
    have e2 : y * y ^ (r - 1) = y ^ r := by
      rw [Real.rpow_sub_one hy.ne']; field_simp
    have e3 : m * m ^ (r - 1) = m ^ r := by
      rw [Real.rpow_sub_one hm0.ne']; field_simp
    have hyr : 0 < y ^ (r - 1) := Real.rpow_pos_of_pos hy _
    have key : m ^ r ≤ (1 - r) * y ^ r + r * m * y ^ (r - 1) := by
      have := mul_le_mul_of_nonneg_right hamgm hyr.le
      calc m ^ r = y ^ (1 - r) * m ^ r * y ^ (r - 1) := by
            rw [mul_comm (y ^ (1 - r)), mul_assoc, e1, mul_one]
        _ ≤ ((1 - r) * y + r * m) * y ^ (r - 1) := this
        _ = (1 - r) * (y * y ^ (r - 1)) + r * m * y ^ (r - 1) := by ring
        _ = (1 - r) * y ^ r + r * m * y ^ (r - 1) := by rw [e2]
    rw [mul_assoc (r / (1 - r)) m, e3]
    have hL : m ^ r + r / (1 - r) * m ^ r = m ^ r / (1 - r) := by field_simp; ring
    rw [hL, div_le_iff₀ h1r]
    calc m ^ r ≤ (1 - r) * y ^ r + r * m * y ^ (r - 1) := key
      _ = (y ^ r + r / (1 - r) * m * y ^ (r - 1)) * (1 - r) := by field_simp

namespace DeletionTree

variable {d N : ℕ} (T : DeletionTree d N)

open Classical in
/-- The discounted product `M = Q Π e^{-κ Σ e}` on live histories, `0` elsewhere. -/
noncomputable def smM (Zm : Factor d) (Q e : Fn d) (κ : ℝ) : Fn d := fun t w =>
  if T.live w then Q t w * Dw Zm t w * Real.exp (-κ * cumSum T.liveP e t w) else 0

/-- Its running maximum, floored at `1`. -/
noncomputable def smY (Zm : Factor d) (Q e : Fn d) (κ : ℝ) : Fn d := fun t w =>
  max 1 (liveMax T.liveP (T.smM Zm Q e κ) t w)

/-- The Burkholder-type function `Y^r + (r/(1-r)) M Y^{r-1}`. -/
noncomputable def smPhi (Zm : Factor d) (Q e : Fn d) (κ r : ℝ) : Fn d := fun t w =>
  T.smY Zm Q e κ t w ^ r + r / (1 - r) * T.smM Zm Q e κ t w * T.smY Zm Q e κ t w ^ (r - 1)

theorem smM_nonneg {Zm : Factor d} {Q e : Fn d} {κ : ℝ} (hZ : ∀ t w ℓ, 0 ≤ Zm t w ℓ)
    (hQ : ∀ t (w : Word d t), T.live w → 0 ≤ Q t w) (t : ℕ) (w : Word d t) :
    0 ≤ T.smM Zm Q e κ t w := by
  unfold smM
  split_ifs with hw
  · exact mul_nonneg (mul_nonneg (hQ t w hw) (sm_Dw_nonneg Zm hZ t w)) (Real.exp_pos _).le
  · exact le_rfl

open Classical in
theorem smM_super {Zm : Factor d} {Q e : Fn d} {κ : ℝ} (hZ : ∀ t w ℓ, 0 ≤ Zm t w ℓ)
    (hκ : 0 ≤ κ) (hQκ : ∀ t (w : Word d t), T.live w → 1 ≤ κ * Q t w) (he : ∀ t w, 0 ≤ e t w)
    (hsup : ∀ t (w : Word d t), T.live w →
      avgL (fun ℓ => if T.live (ext w ℓ) then Zm t w ℓ * Q (t + 1) (ext w ℓ) else 0) ≤
        Q t w + e t w)
    (t : ℕ) (w : Word d t) :
    avgL (fun ℓ => T.smM Zm Q e κ (t + 1) (ext w ℓ)) ≤ T.smM Zm Q e κ t w := by
  classical
  by_cases hw : T.live w
  · have hw' : T.liveP t w := hw
    set K := Dw Zm t w * Real.exp (-κ * cumSum T.liveP e t w) * Real.exp (-κ * e t w) with hK
    have e1 : ∀ ℓ, T.smM Zm Q e κ (t + 1) (ext w ℓ) =
        K * (if T.live (ext w ℓ) then Zm t w ℓ * Q (t + 1) (ext w ℓ) else 0) := by
      intro ℓ
      unfold smM
      split_ifs with h
      · rw [sm_Dw_ext, cumSum_ext, if_pos hw', hK,
          show -κ * (cumSum T.liveP e t w + e t w) = -κ * cumSum T.liveP e t w + -κ * e t w by ring,
          Real.exp_add]
        ring
      · simp
    simp only [e1]
    rw [am_avgL_smul]
    have hK0 : 0 ≤ K := by
      rw [hK]
      exact mul_nonneg (mul_nonneg (sm_Dw_nonneg Zm hZ t w) (Real.exp_pos _).le)
        (Real.exp_pos _).le
    have hQw : 0 ≤ Q t w := by
      have := hQκ t w hw
      by_contra hneg
      push Not at hneg
      nlinarith
    have h1 : Q t w + e t w ≤ Q t w * Real.exp (κ * e t w) := by
      have hexp := Real.add_one_le_exp (κ * e t w)
      have := hQκ t w hw
      have he0 := he t w
      nlinarith [mul_le_mul_of_nonneg_left hexp hQw]
    calc K * avgL (fun ℓ => if T.live (ext w ℓ) then Zm t w ℓ * Q (t + 1) (ext w ℓ) else 0)
        ≤ K * (Q t w + e t w) := mul_le_mul_of_nonneg_left (hsup t w hw) hK0
      _ ≤ K * (Q t w * Real.exp (κ * e t w)) := mul_le_mul_of_nonneg_left h1 hK0
      _ = T.smM Zm Q e κ t w := by
          unfold smM
          rw [if_pos hw, hK]
          have hee : Real.exp (-κ * e t w) * Real.exp (κ * e t w) = 1 := by
            rw [← Real.exp_add]; simp
          linear_combination (Q t w * Dw Zm t w * Real.exp (-κ * cumSum T.liveP e t w)) * hee
  · have e0 : ∀ ℓ, T.smM Zm Q e κ (t + 1) (ext w ℓ) = 0 := fun ℓ => by
      unfold smM; rw [if_neg (fun h => hw (T.live_of_ext w ℓ h))]
    simp only [e0]
    unfold smM
    rw [if_neg hw]
    unfold avgL
    simp

theorem smY_ext (Zm : Factor d) (Q e : Fn d) (κ : ℝ) {t : ℕ} (w : Word d t) (ℓ : Letter d) :
    T.smY Zm Q e κ (t + 1) (ext w ℓ) = max (T.smY Zm Q e κ t w) (T.smM Zm Q e κ (t + 1) (ext w ℓ)) := by
  classical
  unfold smY
  rw [sm_liveMax_ext]
  split_ifs with h
  · rw [max_assoc]
  · have h0 : T.smM Zm Q e κ (t + 1) (ext w ℓ) = 0 := by
      unfold smM; rw [if_neg (show ¬ T.live (ext w ℓ) from h)]
    rw [h0]
    exact (max_eq_left (le_trans zero_le_one (le_max_left _ _))).symm

open Classical in
theorem smPhi_step (hd : 2 ≤ d) {Zm : Factor d} {Q e : Fn d} {κ r : ℝ} (hZ : ∀ t w ℓ, 0 ≤ Zm t w ℓ)
    (hκ : 0 ≤ κ) (hQκ : ∀ t (w : Word d t), T.live w → 1 ≤ κ * Q t w) (he : ∀ t w, 0 ≤ e t w)
    (hsup : ∀ t (w : Word d t), T.live w →
      avgL (fun ℓ => if T.live (ext w ℓ) then Zm t w ℓ * Q (t + 1) (ext w ℓ) else 0) ≤
        Q t w + e t w)
    (hr0 : 0 < r) (hr1 : r < 1) (t : ℕ) (w : Word d t) :
    avgL (fun ℓ => T.smPhi Zm Q e κ r (t + 1) (ext w ℓ)) ≤ T.smPhi Zm Q e κ r t w := by
  have hQ0 : ∀ t (w : Word d t), T.live w → 0 ≤ Q t w := by
    intro t w hw
    have := hQκ t w hw
    by_contra hneg; push Not at hneg; nlinarith
  set y := T.smY Zm Q e κ t w with hy
  have hy1 : 1 ≤ y := le_max_left _ _
  have hy0 : 0 < y := by linarith
  have hpt : ∀ ℓ, T.smPhi Zm Q e κ r (t + 1) (ext w ℓ) ≤
      y ^ r + r / (1 - r) * y ^ (r - 1) * T.smM Zm Q e κ (t + 1) (ext w ℓ) := by
    intro ℓ
    unfold smPhi
    rw [T.smY_ext, ← hy]
    have := sm_scalar hy0 (T.smM_nonneg (e := e) (κ := κ) hZ hQ0 (t + 1) (ext w ℓ)) hr0 hr1
    linarith
  refine le_trans (am_avgL_mono hpt) ?_
  rw [am_avgL_add, am_avgL_const hd, am_avgL_smul]
  have hC0 : 0 ≤ r / (1 - r) * y ^ (r - 1) :=
    mul_nonneg (div_nonneg hr0.le (by linarith)) (Real.rpow_pos_of_pos hy0 _).le
  have := mul_le_mul_of_nonneg_left (T.smM_super hZ hκ hQκ he hsup t w) hC0
  unfold smPhi
  rw [← hy]
  linarith

end DeletionTree

open Classical in
/-- **SUPER** (scale.md lines 248–252, balance.tex §"sec:scalemoments"; abstract). If
`E[Z Q_i] ≤ Q + e'` with `f₀/2 ≤ Q ≤ 1`, `e' ≥ 0` of remaining sum `≤ ε'` from every prefix and
`2 p₂ ε' ≤ f₀ (p₁ - p₂)/2`, then the product `Π_t = ∏_{s<t} Z_s` satisfies
`E max_{t<T} Π_t^{p₀/p₁} ≤ C(f₀, p₀, p₁, p₂)` (supermartingale `Q Π e^{-2Σe'/f₀}`, ordered moments,
Hölder at `p₁/p₂`, first live crossing of a level). -/
theorem scale_supermartingale {d : ℕ} (hd : 2 ≤ d) {f₀ p₀ p₁ p₂ ε' : ℝ} (hf₀ : 0 < f₀)
    (hp₀ : 0 < p₀) (h02 : p₀ < p₂) (h21 : p₂ < p₁) (hε' : 0 ≤ ε')
    (hsmall : 2 * p₂ * ε' ≤ f₀ * (p₁ - p₂) / 2) :
    ∃ C : ℝ, ∀ (N : ℕ) (T : DeletionTree d N) (Zm : Factor d) (Q e : Fn d),
      (∀ t w ℓ, 0 ≤ Zm t w ℓ) →
      (∀ t (w : Word d t), T.live w → f₀ / 2 ≤ Q t w ∧ Q t w ≤ 1) →
      (∀ t w, 0 ≤ e t w) →
      (∀ t (w : Word d t), T.live w →
        avgL (fun ℓ => if T.live (ext w ℓ) then Zm t w ℓ * Q (t + 1) (ext w ℓ) else 0) ≤
          Q t w + e t w) →
      UnifRem T.liveP e ε' →
      ∀ n : ℕ, nomE (liveMax T.liveP (fun t w => Dw Zm t w ^ (p₀ / p₁))) n ≤ C := by
  have hp₂ : 0 < p₂ := lt_trans hp₀ h02
  have hp₁ : 0 < p₁ := lt_trans hp₂ h21
  have hsub : 0 < p₁ - p₂ := by linarith
  set κ : ℝ := 2 / f₀ with hκ
  have hκ0 : 0 < κ := by positivity
  set s : ℝ := p₀ / p₁ with hs
  set r : ℝ := p₀ / p₂ with hr
  set a : ℝ := p₁ / p₂ with ha
  set b : ℝ := p₁ / (p₁ - p₂) with hb
  have hs0 : 0 ≤ s := by positivity
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by rw [hr, div_lt_one hp₂]; exact h02
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := by positivity
  have hab : a.HolderConjugate b := by
    rw [Real.holderConjugate_iff]
    refine ⟨by rw [ha, one_lt_div hp₂]; exact h21, ?_⟩
    rw [ha, hb]; field_simp; ring
  have hsa : s * a = r := by rw [hs, ha, hr]; field_simp
  set θ : ℝ := s * κ * b with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθε : θ * ε' ≤ 1 / 2 := by
    have e : θ * ε' = 2 * p₀ * ε' / (f₀ * (p₁ - p₂)) := by
      rw [hθ, hs, hκ, hb]; field_simp
    rw [e, div_le_iff₀ (by positivity)]
    nlinarith
  have hθε1 : θ * ε' < 1 := by linarith
  set Cr : ℝ := r / (1 - r) with hCr
  have hCr0 : 0 ≤ Cr := div_nonneg hr0.le (by linarith)
  have h1θ : 0 < 1 - θ * ε' := by linarith
  refine ⟨κ ^ s * ((1 + Cr) / a + (1 / (1 - θ * ε')) / b), ?_⟩
  intro N T Zm Q e hZ hQ he hsup hrem n
  have hQκ : ∀ t (w : Word d t), T.live w → 1 ≤ κ * Q t w := by
    intro t w hw
    have := (hQ t w hw).1
    rw [hκ, div_mul_eq_mul_div, le_div_iff₀ hf₀]
    linarith
  have hQ0 : ∀ t (w : Word d t), T.live w → 0 ≤ Q t w := fun t w hw =>
    le_trans (by positivity) (hQ t w hw).1
  -- the Burkholder bound `E Y^r ≤ 1 + Cr`
  have hΦ : ∀ (k t : ℕ) (w : Word d t),
      condE (T.smPhi Zm Q e κ r) k t w ≤ T.smPhi Zm Q e κ r t w := by
    intro k t w
    have h := s1_condE_le (fun _ _ => False) (fun _ _ _ h => h) (T.smPhi Zm Q e κ r)
      (fun _ _ => 0) 0 (fun _ _ _ h => h.elim)
      (fun t _ w _ => by
        have := T.smPhi_step hd hZ hκ0.le hQκ he hsup hr0 hr1 t w
        linarith) k t w (Nat.zero_le _)
    have h0 : remSum (fun _ _ => False) (fun _ _ => (0 : ℝ)) k t w = 0 := by
      cases k <;> simp [remSum]
    linarith
  have hPhi0 : T.smPhi Zm Q e κ r 0 (hroot d) ≤ 1 + Cr := by
    have hM0 : T.smM Zm Q e κ 0 (hroot d) ≤ 1 := by
      unfold DeletionTree.smM
      rw [if_pos T.live_root]
      simp only [Dw, mul_one]
      have : cumSum T.liveP e 0 (hroot d) = 0 := rfl
      rw [this, mul_zero, Real.exp_zero, mul_one]
      exact (hQ 0 _ T.live_root).2
    have hY0 : T.smY Zm Q e κ 0 (hroot d) = 1 := by
      unfold DeletionTree.smY
      apply max_eq_left
      show liveMaxFrom T.liveP 0 (T.smM Zm Q e κ) 0 (hroot d) ≤ 1
      simp only [liveMaxFrom]
      split_ifs
      · exact max_le zero_le_one hM0
      · exact zero_le_one
    unfold DeletionTree.smPhi
    rw [hY0, Real.one_rpow, Real.one_rpow, mul_one]
    nlinarith
  have hYr : nomE (fun t w => T.smY Zm Q e κ t w ^ r) n ≤ 1 + Cr := by
    have h1 : nomE (fun t w => T.smY Zm Q e κ t w ^ r) n ≤ nomE (T.smPhi Zm Q e κ r) n := by
      unfold nomE
      refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (by unfold mass; positivity)
      unfold DeletionTree.smPhi
      have hy0 : 0 < T.smY Zm Q e κ n w := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have := mul_nonneg (mul_nonneg hCr0 (T.smM_nonneg (e := e) (κ := κ) hZ hQ0 n w))
        (Real.rpow_pos_of_pos hy0 (r - 1)).le
      linarith
    rw [nomE_eq_condE (T.smPhi Zm Q e κ r)] at h1
    linarith [hΦ n 0 (hroot d)]
  -- the exponential moment of the accumulated errors
  have hexp : nomE (fun t w => Real.exp (θ * cumSum T.liveP e t w)) n ≤ 1 / (1 - θ * ε') :=
    ordered_moments T.liveP (fun t w ℓ h => T.live_of_ext w ℓ h) e he hrem hθ0 hθε1 n
  -- pointwise domination of the running maximum
  have hpt : ∀ w : Word d n, liveMax T.liveP (fun t w => Dw Zm t w ^ s) n w ≤
      κ ^ s * (T.smY Zm Q e κ n w ^ r / a + Real.exp (θ * cumSum T.liveP e n w) / b) := by
    intro w
    have hG := sm_liveMax_le T.liveP (fun t w => Dw Zm t w ^ s)
      (fun t w => κ ^ s * (T.smY Zm Q e κ t w ^ s * Real.exp (s * κ * cumSum T.liveP e t w)))
      (fun t w => by
        have hy0 : 0 < T.smY Zm Q e κ t w := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        exact mul_nonneg (Real.rpow_nonneg hκ0.le _)
          (mul_nonneg (Real.rpow_nonneg hy0.le _) (Real.exp_pos _).le))
      (fun t w => by
        have hYm : T.smY Zm Q e κ t (Fin.tail w) ≤ T.smY Zm Q e κ (t + 1) w :=
          max_le_max le_rfl (sm_liveMax_mono _ _ t w)
        have hy0 : 0 < T.smY Zm Q e κ t (Fin.tail w) :=
          lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        have hc := sm_cumSum_mono T.liveP e he t w
        have h1 := Real.rpow_le_rpow hy0.le hYm hs0
        have h2 : Real.exp (s * κ * cumSum T.liveP e t (Fin.tail w)) ≤
            Real.exp (s * κ * cumSum T.liveP e (t + 1) w) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hc (mul_nonneg hs0 hκ0.le))
        have hY1 : 0 ≤ T.smY Zm Q e κ (t + 1) w := le_trans zero_le_one (le_max_left _ _)
        have := mul_le_mul h1 h2 (Real.exp_pos _).le (Real.rpow_nonneg hY1 _)
        exact mul_le_mul_of_nonneg_left this (Real.rpow_nonneg hκ0.le _))
      (fun t w hw => by
        have hw' : T.live w := hw
        have hy0 : 0 < T.smY Zm Q e κ t w := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        have hPi0 := sm_Dw_nonneg Zm hZ t w
        have hMle : T.smM Zm Q e κ t w ≤ T.smY Zm Q e κ t w :=
          le_trans (le_liveMax T.liveP _ t w hw) (le_max_right _ _)
        have hMeq : T.smM Zm Q e κ t w * Real.exp (κ * cumSum T.liveP e t w) =
            Q t w * Dw Zm t w := by
          unfold DeletionTree.smM
          rw [if_pos hw', mul_assoc, ← Real.exp_add]
          simp
        have hPi : Dw Zm t w ≤ κ * T.smY Zm Q e κ t w * Real.exp (κ * cumSum T.liveP e t w) := by
          calc Dw Zm t w ≤ κ * Q t w * Dw Zm t w := by
                have := hQκ t w hw'
                nlinarith
            _ = κ * (T.smM Zm Q e κ t w * Real.exp (κ * cumSum T.liveP e t w)) := by
                rw [hMeq]; ring
            _ ≤ κ * (T.smY Zm Q e κ t w * Real.exp (κ * cumSum T.liveP e t w)) := by
                gcongr
            _ = _ := by ring
        calc Dw Zm t w ^ s ≤ (κ * T.smY Zm Q e κ t w * Real.exp (κ * cumSum T.liveP e t w)) ^ s :=
              Real.rpow_le_rpow hPi0 hPi hs0
          _ = κ ^ s * (T.smY Zm Q e κ t w ^ s * Real.exp (s * κ * cumSum T.liveP e t w)) := by
              rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le,
                Real.mul_rpow hκ0.le hy0.le, ← Real.exp_mul]
              ring_nf) n w
    refine le_trans hG (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hy0 : 0 < T.smY Zm Q e κ n w := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hyg := Real.young_inequality_of_nonneg (Real.rpow_pos_of_pos hy0 s).le
      (Real.exp_pos (s * κ * cumSum T.liveP e n w)).le hab
    rw [← Real.rpow_mul hy0.le, hsa, ← Real.exp_mul] at hyg
    have e2 : s * κ * cumSum T.liveP e n w * b = θ * cumSum T.liveP e n w := by rw [hθ]; ring
    rw [e2] at hyg
    exact hyg
  calc nomE (liveMax T.liveP (fun t w => Dw Zm t w ^ s)) n
      ≤ ∑ w : Word d n, mass d n *
          (κ ^ s * (T.smY Zm Q e κ n w ^ r / a + Real.exp (θ * cumSum T.liveP e n w) / b)) :=
        Finset.sum_le_sum fun w _ =>
          mul_le_mul_of_nonneg_left (hpt w) (by unfold mass; positivity)
    _ = κ ^ s * (nomE (fun t w => T.smY Zm Q e κ t w ^ r) n / a +
          nomE (fun t w => Real.exp (θ * cumSum T.liveP e t w)) n / b) := by
        unfold nomE
        rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        ring
    _ ≤ κ ^ s * ((1 + Cr) / a + (1 / (1 - θ * ε')) / b) := by
        gcongr

/-! ## Theorem 3 -/

namespace DeletionTree

variable {d N : ℕ} (T : DeletionTree d N)

/-- Along a live history the product of the multipliers `Z` is the exponential of `p₁` times the
corrected log-increments. -/
theorem st_Dw_Zmul (plus : Bool) (p1 : ℝ) (b : Factor d) : ∀ (t : ℕ) (w : Word d t), T.live w →
    Dw (T.Zmul plus p1 b) t w = Real.exp (p1 * moveSum (fun t w ℓ =>
      if plus then T.Uplus w ℓ + Real.log (b t w ℓ) else T.Uminus w ℓ - Real.log (b t w ℓ)) t w)
  | 0, _, _ => by simp [Dw, moveSum]
  | t + 1, w, hw => by
    have hwt := T.live_tail w hw
    have hext : ext (Fin.tail w) (w 0) = w := Fin.cons_self_tail w
    have hZ : T.Zmul plus p1 b t (Fin.tail w) (w 0) = Real.exp (p1 *
        (if plus then T.Uplus (Fin.tail w) (w 0) + Real.log (b t (Fin.tail w) (w 0))
          else T.Uminus (Fin.tail w) (w 0) - Real.log (b t (Fin.tail w) (w 0)))) := by
      unfold Zmul; rw [hext, if_pos hw]
    simp only [Dw, moveSum]
    rw [st_Dw_Zmul plus p1 b t (Fin.tail w) hwt, hZ, ← Real.exp_add, mul_add]

/-- On live histories, `(DA)^{p₀}` and `(A^∨/D)^{p₀}` are bounded by `e^{2p₀C}` times the
`p₀/p₁`-th power of the products of `Z` (telescoping, bounded corrections). -/
theorem st_moment_le (hd : 2 ≤ d) (b : Factor d) (hb : ∀ t w ℓ, 0 < b t w ℓ) {Cc p₀ p1 : ℝ}
    (hCc : ∀ (t : ℕ) (w : Word d t), T.live w → |T.cPlus w| ≤ Cc ∧ |T.cMinus w| ≤ Cc)
    (hp₀ : 0 < p₀) (hp1 : 0 < p1) {t : ℕ} (w : Word d t) (hw : T.live w) :
    T.exactA b t w ^ p₀ ≤ Real.exp (2 * p₀ * Cc) * Dw (T.Zmul true p1 b) t w ^ (p₀ / p1) ∧
      T.W b t w ^ p₀ ≤ Real.exp (2 * p₀ * Cc) * Dw (T.Zmul false p1 b) t w ^ (p₀ / p1) := by
  obtain ⟨hA, hW⟩ := T.telescope hd b hb w hw
  have h0 := hCc 0 (hroot d) T.live_root
  have ht := hCc t w hw
  have key : ∀ (S c : ℝ), |c| ≤ 2 * Cc →
      (Real.exp S * Real.exp c) ^ p₀ ≤ Real.exp (2 * p₀ * Cc) * Real.exp (p1 * S) ^ (p₀ / p1) := by
    intro S c hc
    rw [Real.mul_rpow (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_mul, ← Real.exp_mul,
      ← Real.exp_mul, mul_comm (Real.exp _) (Real.exp _)]
    have e : p1 * S * (p₀ / p1) = S * p₀ := by field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    apply Real.exp_le_exp.2
    have := (abs_le.1 hc).2
    nlinarith
  constructor
  · rw [hA, T.st_Dw_Zmul true p1 b t w hw]
    simp only [if_true]
    exact key _ _ (by
      calc |T.cPlus (hroot d) - T.cPlus w| ≤ |T.cPlus (hroot d)| + |T.cPlus w| := abs_sub _ _
        _ ≤ 2 * Cc := by linarith [h0.1, ht.1])
  · rw [hW, T.st_Dw_Zmul false p1 b t w hw]
    simp only [Bool.false_eq_true, if_false]
    exact key _ _ (by
      calc |T.cMinus (hroot d) - T.cMinus w| ≤ |T.cMinus (hroot d)| + |T.cMinus w| := abs_sub _ _
        _ ≤ 2 * Cc := by linarith [h0.2, ht.2])

end DeletionTree

theorem st_nomE_mono {d : ℕ} {F G : Fn d} (n : ℕ) (h : ∀ w : Word d n, F n w ≤ G n w) :
    nomE F n ≤ nomE G n := by
  unfold nomE
  exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h w) (by unfold mass; positivity)

theorem st_nomE_add_smul {d : ℕ} (F G : Fn d) (K : ℝ) (n : ℕ) :
    nomE (fun t w => K * F t w + K * G t w) n = K * (nomE F n + nomE G n) := by
  unfold nomE
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun w _ => by ring


/-- `E max_{t<T} [(DA)^{p₀} + (A^∨/D)^{p₀}] ≤ C` from the root (every level `n`; the maximum is
over the live prefixes, which is all that the live measures `μ_t` see). -/
def MomentMax {d N : ℕ} (T : DeletionTree d N) (b : Factor d) (p₀ C : ℝ) : Prop :=
  ∀ n : ℕ, nomE (liveMax T.liveP (fun t w => T.exactA b t w ^ p₀ + T.W b t w ^ p₀)) n ≤ C

/-- The factor is `1` on far rows (`J_N = 0`). -/
def FarOne {d : ℕ} (hd : 2 ≤ d) {V : Type*} [DecidableEq V] (P : DirectedProblem V d) (Nf : ℕ)
    (b : Factor d) : Prop :=
  ∀ t (w : Word d t) ℓ, P.live w → (P.toTree hd).FullR Nf w → b t w ℓ = 1

/-- **SCALE-THM3** (scale.md Theorem 3, (6); products.tex Proposition `prop:balance`, eq:balance).
There are a local table of radius `r ≥ N` with factors and reciprocals bounded by `Cb`, equal to
one on far rows, and `p₀ > 2`, such that (6) holds on every directed problem. -/
theorem scale_thm3 {d : ℕ} (hd : 2 ≤ d) :
    ∃ (r Nf : ℕ) (tab : LocalTable d r) (Cb p₀ C : ℝ), Nf ≤ r ∧ 1 ≤ Cb ∧ 2 < p₀ ∧
      TableBounded tab Cb ∧
      ∀ (V : Type) [DecidableEq V] (P : DirectedProblem V d),
        FarOne hd P Nf (P.tableFactor tab) ∧ MomentMax (P.toTree hd) (P.tableFactor tab) p₀ C := by
  obtain ⟨α, β, K, δ₀, p1, hα, hβ, hαβ, hK, hδ₀, hp1, hpot⟩ := scale_potential hd
  set f₀ : ℝ := 1 - α - β with hf₀
  have hf₀0 : 0 < f₀ := by rw [hf₀]; linarith
  set p₀ : ℝ := 2 + (p1 - 2) / 3 with hp₀
  set p₂ : ℝ := 2 + 2 * (p1 - 2) / 3 with hp₂
  have h0 : 2 < p₀ := by rw [hp₀]; linarith
  have h02 : p₀ < p₂ := by rw [hp₀, hp₂]; linarith
  have h21 : p₂ < p1 := by rw [hp₂]; linarith
  have hp₂0 : 0 < p₂ := by linarith
  set ε' : ℝ := f₀ * (p1 - p₂) / (4 * p₂) with hε'
  have hε'0 : 0 < ε' := by rw [hε']; apply div_pos; nlinarith; positivity
  have hsmall : 2 * p₂ * ε' ≤ f₀ * (p1 - p₂) / 2 := by
    rw [hε']; field_simp; ring_nf; exact le_refl _
  obtain ⟨Csm, hsm⟩ := scale_supermartingale hd hf₀0 (by linarith) h02 h21 hε'0.le hsmall
  obtain ⟨R, M, Nf, ξ₀, hξ₀, hRMN⟩ := hpot ε' hε'0
  obtain ⟨Cb, hCb, hbtab⟩ := scale_btab hd
  set ξ : ℝ := min ξ₀ 1 with hξ
  have hξ0 : 0 < ξ := lt_min hξ₀ one_pos
  obtain ⟨r, tab, hNr, htab, hspec⟩ := hbtab Nf ξ hξ0 (min_le_right _ _)
  obtain ⟨Cc, hCc⟩ := c_bounded hd
  refine ⟨r, Nf, tab, Cb, p₀, Real.exp (2 * p₀ * Cc) * (Csm + Csm), hNr, hCb, h0, htab,
    fun V _ P => ?_⟩
  have hBS := hspec V P
  have hbpos : ∀ t w ℓ, 0 < P.tableFactor tab t w ℓ := hBS.1
  obtain ⟨hQ, hdef⟩ := hRMN ξ hξ0 (min_le_left _ _) V P (P.tableFactor tab) hBS
  set T := P.toTree hd with hT
  set b := P.tableFactor tab with hbdef
  refine ⟨fun t w ℓ hw hfar => ?_, fun n => ?_⟩
  · by_cases hl : T.live (ext w ℓ)
    · exact (hBS.2 t w ℓ hw).2.1 hl hfar
    · exact (hBS.2 t w ℓ hw).1 hl
  · have hsign : ∀ plus : Bool, nomE (liveMax T.liveP
        (fun t w => Dw (T.Zmul plus p1 b) t w ^ (p₀ / p1))) n ≤ Csm := by
      intro plus
      refine hsm P.S.card T (T.Zmul plus p1 b) (P.Qpot hd R M α β K δ₀)
        (T.potDefect (T.Zmul plus p1 b) (P.Qpot hd R M α β K δ₀)) ?_ ?_ ?_ ?_ (hdef plus) n
      · intro t w ℓ
        classical
        show 0 ≤ T.Zmul plus p1 b t w ℓ
        unfold DeletionTree.Zmul
        by_cases h : T.live (ext w ℓ)
        · rw [if_pos h]; exact (Real.exp_pos _).le
        · rw [if_neg h]
      · intro t w hw
        exact hQ t w hw
      · intro t w
        exact le_max_left _ _
      · intro t w _
        have key : ∀ x y : ℝ, x ≤ y + max 0 (x - y) := fun x y => by
          linarith [le_max_right (0 : ℝ) (x - y)]
        unfold DeletionTree.potDefect
        exact key _ _
    have hE : 0 ≤ Real.exp (2 * p₀ * Cc) := (Real.exp_pos _).le
    have hpt : ∀ w : Word d n, liveMax T.liveP (fun t w => T.exactA b t w ^ p₀ + T.W b t w ^ p₀) n w ≤
        Real.exp (2 * p₀ * Cc) * liveMax T.liveP (fun t w => Dw (T.Zmul true p1 b) t w ^ (p₀ / p1)) n w +
        Real.exp (2 * p₀ * Cc) * liveMax T.liveP (fun t w => Dw (T.Zmul false p1 b) t w ^ (p₀ / p1)) n w := by
      intro w
      refine le_trans (s1_lmf_add _ _ _ _ n w) (add_le_add ?_ ?_)
      · rw [← s1_lmf_smul _ _ _ hE]
        exact s1_lmf_mono _ _ (fun t _ w hw => (T.st_moment_le hd b hbpos (fun t w hw => hCc _ T t w hw)
          (by linarith) (by linarith) w hw).1) n w
      · rw [← s1_lmf_smul _ _ _ hE]
        exact s1_lmf_mono _ _ (fun t _ w hw => (T.st_moment_le hd b hbpos (fun t w hw => hCc _ T t w hw)
          (by linarith) (by linarith) w hw).2) n w
    show nomE (liveMax T.liveP (fun t w => T.exactA b t w ^ p₀ + T.W b t w ^ p₀)) n ≤ _
    refine le_trans (st_nomE_mono (G := fun t w => Real.exp (2 * p₀ * Cc) *
      liveMax T.liveP (fun t w => Dw (T.Zmul true p1 b) t w ^ (p₀ / p1)) t w +
        Real.exp (2 * p₀ * Cc) * liveMax T.liveP (fun t w => Dw (T.Zmul false p1 b) t w ^ (p₀ / p1)) t w)
      n hpt) ?_
    rw [st_nomE_add_smul]
    exact mul_le_mul_of_nonneg_left (add_le_add (hsign true) (hsign false)) hE

/-! ## §6: the order-independent damping -/

open Classical in
/-- The conclusions of scale.md §6 for one damping `U` (window `rb + 1`, exponent `bexp`, cycle
bounds `Dp`): (12), the exponential moments `E e^{a R_T} + E max U^{-a}`, and the level moments
`E_{μ_t} (D/U)^a` (products.tex eq:balanceU). -/
def DampedMoments {d : ℕ} (hd : 2 ≤ d) {V : Type*} [DecidableEq V] (P : DirectedProblem V d)
    (b : Factor d) (Dp : V → ℝ) (rb bexp : ℕ) (p₀ a C : ℝ) : Prop :=
  (∀ n : ℕ, nomE (liveMax P.liveP (fun t w =>
      (P.dampU Dp rb bexp t w * (P.toTree hd).Aw t w) ^ p₀ +
      (P.dampU Dp rb bexp t w * (P.toTree hd).Avee t w) ^ p₀)) n ≤ C) ∧
  (∀ n : ℕ, nomE (liveMax P.liveP (fun t w =>
      Real.exp (a * P.dampCharge Dp rb t w) + P.dampU Dp rb bexp t w ^ (-a))) n ≤ C) ∧
  (∀ t : ℕ, ∑ w : Word d t,
      (if P.live w then mass d t * (Dw b t w / P.dampU Dp rb bexp t w) ^ a else 0) ≤ C)


/-! ## The node HYP-M -/

/-- **HYP-M**: the critical moment bound with a local rational rule, in the form consumed by
`conditional_counting` (via `hypm_momentBound`) and by the `U → DA` conversion of algorithm.md §3
(per-level `p₀ > 2` moments of `DA`, `D/U` moments, `|log b| ≤ log Cb · J_N`). -/
def HYPM (d : ℕ) (hd : 2 ≤ d) : Prop :=
  ∃ (r Nf : ℕ) (tab : LocalTable d r) (Cb p₀ C : ℝ), Nf ≤ r ∧ 1 ≤ Cb ∧ 2 < p₀ ∧
    TableBounded tab Cb ∧
    (∀ (V : Type) [DecidableEq V] (P : DirectedProblem V d),
      FarOne hd P Nf (P.tableFactor tab) ∧ MomentMax (P.toTree hd) (P.tableFactor tab) p₀ C) ∧
    ∀ rb : ℕ, Nf ≤ rb → ∃ bexp₀ : ℕ, ∀ bexp : ℕ, bexp₀ ≤ bexp → ∃ a C' : ℝ, 0 < a ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ) (Dp : V → ℝ),
        P.S.card ≤ n → P.DampSandwich Dp n →
          DampedMoments hd P (P.tableFactor tab) Dp rb bexp p₀ a C'


/-- `x² ≤ 1 + x^p` for `x ≥ 0`, `p ≥ 2`. -/
theorem sq_le_one_add_rpow {x p : ℝ} (hx : 0 ≤ x) (hp : 2 ≤ p) : x ^ 2 ≤ 1 + x ^ p := by
  rcases le_or_gt x 1 with h1 | h1
  · have : x ^ 2 ≤ 1 := by nlinarith
    linarith [Real.rpow_nonneg hx p]
  · have h2 : x ^ (2 : ℝ) ≤ x ^ p := Real.rpow_le_rpow_of_exponent_le h1.le hp
    rw [Real.rpow_two] at h2
    linarith

/-- **HYPM ⇒ MomentBound.** The hypothesis of `conditional_counting` (Main.lean) holds for the local
factor `b = tableFactor tab` of every directed problem, with one constant `K` depending only on
`d`. -/
theorem hypm_momentBound {d : ℕ} (hd : 2 ≤ d) (h : HYPM d hd) :
    ∃ (r : ℕ) (tab : LocalTable d r) (K : ℝ), 1 ≤ K ∧
      ∀ (V : Type) [DecidableEq V] (P : DirectedProblem V d),
        MomentBound (P.toTree hd) K (P.tableFactor tab) := by
  classical
  obtain ⟨r, Nf, tab, Cb, p₀, C, -, hCb, hp₀, htab, hthm, -⟩ := h
  have hK1 : 1 ≤ max Cb (1 + |C|) := le_trans hCb (le_max_left _ _)
  refine ⟨r, tab, max Cb (1 + |C|), hK1, ?_⟩
  intro V _ P
  set K := max Cb (1 + |C|) with hKdef
  have hKpos : 0 < K := by linarith
  have hinv1 : K⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hK1
  have hb : ∀ t w ℓ, K⁻¹ ≤ P.tableFactor tab t w ℓ := by
    intro t w ℓ
    unfold DirectedProblem.tableFactor
    split
    · split_ifs
      · exact le_trans (inv_anti₀ (by linarith) (le_max_left _ _)) (htab _ _).1
      · exact hinv1
    · exact hinv1
  refine ⟨hb, ?_⟩
  intro t _
  have hbpos : ∀ t w ℓ, 0 < P.tableFactor tab t w ℓ :=
    fun t w ℓ => lt_of_lt_of_le (inv_pos.2 hKpos) (hb t w ℓ)
  set T := P.toTree hd with hTdef
  set F : Fn d := fun t w => T.exactA (P.tableFactor tab) t w ^ p₀ + T.W (P.tableFactor tab) t w ^ p₀
    with hFdef
  have hmom : nomE (liveMax T.liveP F) t ≤ C := (hthm V P).2 t
  have hpt : ∀ w : Word d t,
      (if T.live w then mass d t * (T.W (P.tableFactor tab) t w) ^ 2 else 0) ≤
        (if T.live w then mass d t * 1 else 0) + mass d t * liveMax T.liveP F t w := by
    intro w
    have hm : 0 ≤ mass d t := by unfold mass; positivity
    have hL := liveMaxFrom_nonneg T.liveP 0 F t w
    by_cases hw : T.live w
    · rw [if_pos hw, if_pos hw]
      have hW0 := T.W_nonneg hd _ hbpos t w
      have hA0 : 0 ≤ T.exactA (P.tableFactor tab) t w :=
        mul_nonneg (Dw_pos _ hbpos t w).le (T.Aw_nonneg hd t w hw)
      have hFle : T.W (P.tableFactor tab) t w ^ p₀ ≤ liveMax T.liveP F t w := by
        refine le_trans ?_ (le_liveMax T.liveP F t w hw)
        simp only [hFdef]
        linarith [Real.rpow_nonneg hA0 p₀]
      have hsq := sq_le_one_add_rpow hW0 hp₀.le
      nlinarith [mul_le_mul_of_nonneg_left hsq hm, mul_le_mul_of_nonneg_left hFle hm]
    · rw [if_neg hw, if_neg hw]
      positivity
  have hlive := T.am_live_mass hd t
  have hsum := Finset.sum_le_sum fun w (_ : w ∈ (Finset.univ : Finset (Word d t))) => hpt w
  rw [Finset.sum_add_distrib] at hsum
  have hK2 : 1 + C ≤ K ^ 2 := by
    have h1 : 1 + |C| ≤ K := le_max_right _ _
    have h2 : C ≤ |C| := le_abs_self C
    nlinarith
  calc T.levelNormSq (T.W (P.tableFactor tab)) t
      = ∑ w : Word d t, (if T.live w then mass d t * (T.W (P.tableFactor tab) t w) ^ 2 else 0) := rfl
    _ ≤ _ := hsum
    _ ≤ 1 + C := by
        have : ∑ w : Word d t, mass d t * liveMax T.liveP F t w = nomE (liveMax T.liveP F) t := rfl
        linarith
    _ ≤ K ^ 2 := hK2

end CritFPTAS

namespace CritFPTAS

/-- **Counting from HYP-M.** With HYP-M, the conditional counting theorem needs only the fitting
hypothesis, for the one local factor `tableFactor tab` (the same table on every directed problem). -/
theorem counting_of_hypm {d : ℕ} (hd : 2 ≤ d) (h : HYPM d hd) :
    ∃ (r : ℕ) (tab : LocalTable d r) (K C : ℝ), 1 ≤ K ∧ 0 ≤ C ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
        (hdeg : ∀ v, (nbl v).length ≤ d + 1) (zhat : Finset V → V → ℝ) {s ε : ℝ},
        0 ≤ s → 0 < ε → ε ≤ 1 →
        (∀ (T : Finset V) (u : V) (hu : u ∈ T) (hdir : (T.filter (G.Adj u)).card ≤ d),
          ∃ a v : Fn d, a 0 (hroot d) = 1 ∧
            LevelApprox ((DirectedProblem.ofLists G nbl hnbl hnodup hdeg T u hu hdir).toTree hd)
              ((DirectedProblem.ofLists G nbl hnbl hnodup hdeg T u hu hdir).tableFactor tab) a v s ∧
            v 0 (hroot d) = zhat T u) →
        lamc d * (d + 1) * Fintype.card V * (C * K * Fintype.card V * s) ≤ ε / 2 →
        |zEst (lamc d) nbl zhat Finset.univ Finset.univ.toList / Z G (lamc d) Finset.univ - 1| ≤ ε := by
  obtain ⟨r, tab, K, hK, hMB⟩ := hypm_momentBound hd h
  obtain ⟨C, hC, hcount⟩ := conditional_counting hd hK
  refine ⟨r, tab, K, C, hK, hC, ?_⟩
  intro V _ _ G _ nbl hnbl hnodup hdeg zhat s ε hs hε hε1 hfit hsmall
  refine hcount G nbl hnbl hnodup hdeg zhat hs hε hε1 ?_ hsmall
  intro T u hu hdir
  obtain ⟨a, v, ha, hA, hv⟩ := hfit T u hu hdir
  exact ⟨_, a, v, hMB V _, ha, hA, hv⟩

end CritFPTAS
