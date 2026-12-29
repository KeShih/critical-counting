import CritFPTAS.SCPositiveStmts
import CritFPTAS.WalksT2SubDefs

/-!
# SC-POSITIVE: proved helpers (sorry-free)

Design report: `formalization/reports/SCPOSITIVE-design.md`. Elementary facts on the objects of
`SCPositiveDefs` used by the target assemblies (`SCPositive.lean`) and by the node provers:

* kernel: `posS_nonneg`, `posS_le`, `posS_symm`, `wtW_mono`, `posUl_nonneg`, `posUl_le_zero`,
  `posUl_zero_len`, `summable_posUl_of_zero`, `posU_nonneg`, `posU_le_zero`, `one_le_posU_diag`,
  `posM_symm`, `posU_mul_posM`, `posU_symm_of_inv`;
* forms: `energyP0_nonneg`, `degDefect_nonneg` (= upstream `SCTransport.degDefect_nonneg`),
  `sum_tau_sq_le_posQ`;
* graphs: `subG_eq_exG` (`subG G J = Walks.exG G Jᶜ`), `extDart_congr_graph` (round 1);
* laws: `hcMu_nonneg`, `hcMu_sum_one`, `hcMean_nonneg`, `hcMean_le_one`, `abs_centSpin_le`,
  `tilt_hcMu_linStat` (the tilt of `hcMu G λ` by `e^{h^⊤(σ−E_μσ)}` is `hcMu G (λ e^{h})`),
  `logMGF_le_expect_tilt` (Gibbs: `log E_μ e^F ≤ E_{ν_F} F`).

Reused (exact names): `SCPos0.posR_nonneg`, `SCPos0.posR_le`, `SCPos0.posA`, `SCGen.nbw`,
`SCGen.wtW`, `SCGen.wtW_nonneg`, `SCGen.energyP0_eq`, `SCGen.degDefect`, `SCPos0.posE'_nonneg`,
`SCProb.hcMu_prob`, `SCProb.kl_tilt_eq`, `SCProb.kl_nonneg_of_le`, `SCProb.tilt`, `SCProb.hcWeight`;
Mathlib `Summable.of_nonneg_of_le`, `Summable.tsum_le_tsum`, `Summable.le_tsum`, `tsum_nonneg`,
`Matrix.mul_eq_one_comm`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCPositive

open Finset Walks Matrix

section kernel

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

lemma posS_nonneg (τ : V → ℝ) (x y : V) : 0 ≤ posS G d τ x y :=
  mul_nonneg (SCPos0.posR_nonneg G d x y) (Real.exp_pos _).le

lemma posS_symm (τ : V → ℝ) (x y : V) : posS G d τ x y = posS G d τ y x := by
  unfold posS SCPos0.posR
  rw [mul_comm (SCPos0.posA G d x), add_comm (τ x)]

/-- `s_{xy} ≤ r_{xy} ≤ 1/d` for `τ ≥ 0`. -/
lemma posS_le {τ : V → ℝ} (hτ : ∀ x, 0 ≤ τ x) (x y : V) : posS G d τ x y ≤ (d : ℝ)⁻¹ := by
  unfold posS
  have h1 : Real.exp (-(τ x + τ y) / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]; have := hτ x; have := hτ y; linarith
  calc SCPos0.posR G d x y * Real.exp (-(τ x + τ y) / 2) ≤ SCPos0.posR G d x y * 1 :=
        mul_le_mul_of_nonneg_left h1 (SCPos0.posR_nonneg G d x y)
    _ = SCPos0.posR G d x y := mul_one _
    _ ≤ (d : ℝ)⁻¹ := SCPos0.posR_le G d x y

/-- Monotonicity of `s` in `τ`: `s^τ ≤ s^0` for `τ ≥ 0`. -/
lemma posS_le_zero {τ : V → ℝ} (hτ : ∀ x, 0 ≤ τ x) (x y : V) :
    posS G d τ x y ≤ posS G d 0 x y := by
  unfold posS
  refine mul_le_mul_of_nonneg_left ?_ (SCPos0.posR_nonneg G d x y)
  rw [Real.exp_le_exp]
  simp only [Pi.zero_apply, add_zero, neg_zero, zero_div]
  have := hτ x; have := hτ y; linarith

end kernel

/-- `wtW` is monotone in nonnegative edge weights. -/
lemma wtW_mono {V : Type*} [Fintype V] [DecidableEq V] {s s' : V → V → ℝ} (h0 : ∀ x y, 0 ≤ s x y) (h : ∀ x y, s x y ≤ s' x y) :
    ∀ w : List V, SCGen.wtW s w ≤ SCGen.wtW s' w
  | [] => le_rfl
  | [_] => le_rfl
  | a :: b :: l => by
      simp only [SCGen.wtW]
      have ih := wtW_mono h0 h (b :: l)
      exact mul_le_mul (h a b) ih (SCGen.wtW_nonneg s h0 _) ((h0 a b).trans (h a b))

section kernel2

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

lemma posUl_nonneg (τ : V → ℝ) (l : ℕ) (x y : V) : 0 ≤ posUl G d τ l x y :=
  Finset.sum_nonneg fun w _ => SCGen.wtW_nonneg _ (posS_nonneg G d τ) w

lemma posUl_le_zero {τ : V → ℝ} (hτ : ∀ x, 0 ≤ τ x) (l : ℕ) (x y : V) :
    posUl G d τ l x y ≤ posUl G d 0 l x y :=
  Finset.sum_le_sum fun w _ => wtW_mono (posS_nonneg G d τ) (posS_le_zero G d hτ) w

/-- The zero-length term: `U^τ_0 = I` ("including zero-length walks"). -/
lemma posUl_zero_len (τ : V → ℝ) (x y : V) : posUl G d τ 0 x y = if x = y then 1 else 0 := by
  unfold posUl
  have hset : (SCGen.nbw G 0).filter (fun w => w.head? = some x ∧ w.getLast? = some y) =
      if x = y then {[x]} else ∅ := by
    ext w
    simp only [SCGen.nbw, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨⟨f, rfl⟩, -⟩, hx, hy⟩
      have hf : List.ofFn f = [f 0] := by simp
      rw [hf] at hx hy ⊢
      simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hx hy
      subst hx; subst hy
      simp
    · intro hw
      split_ifs at hw with hxy
      · rw [Finset.mem_singleton] at hw
        subst hw; subst hxy
        refine ⟨⟨⟨fun _ => x, by simp⟩, ?_⟩, by simp, by simp⟩
        simp [CritFPTAS.IntersectionBound.IsNBW]
      · simp at hw
  rw [hset]
  split_ifs <;> simp [SCGen.wtW]

/-- Summability at `τ ≥ 0` follows from summability at `τ = 0` (domination). -/
lemma summable_posUl_of_zero {τ : V → ℝ} (hτ : ∀ x, 0 ≤ τ x) {x y : V}
    (h0 : Summable (fun l : ℕ => posUl G d 0 l x y)) : Summable (fun l : ℕ => posUl G d τ l x y) :=
  Summable.of_nonneg_of_le (fun l => posUl_nonneg G d τ l x y)
    (fun l => posUl_le_zero G d hτ l x y) h0

lemma posU_nonneg (τ : V → ℝ) (x y : V) : 0 ≤ posU G d τ x y :=
  tsum_nonneg fun l => posUl_nonneg G d τ l x y

lemma posU_le_zero {τ : V → ℝ} (hτ : ∀ x, 0 ≤ τ x) {x y : V}
    (h0 : Summable (fun l : ℕ => posUl G d 0 l x y)) : posU G d τ x y ≤ posU G d 0 x y :=
  (summable_posUl_of_zero G d hτ h0).tsum_le_tsum (fun l => posUl_le_zero G d hτ l x y) h0

/-- `U^τ(x,x) ≥ 1` (the zero-length walk). -/
lemma one_le_posU_diag (τ : V → ℝ) {x : V} (hs : Summable (fun l : ℕ => posUl G d τ l x x)) :
    1 ≤ posU G d τ x x := by
  have := hs.le_tsum 0 (fun l _ => posUl_nonneg G d τ l x x)
  rw [posUl_zero_len, if_pos rfl] at this
  exact this

lemma posM_symm (τ : V → ℝ) (x y : V) : posM G d τ x y = posM G d τ y x := by
  unfold posM
  by_cases hxy : x = y
  · subst hxy; rfl
  · rw [if_neg hxy, if_neg (Ne.symm hxy)]
    by_cases ha : G.Adj x y
    · rw [if_pos ha, if_pos ha.symm, posS_symm]
    · rw [if_neg ha, if_neg (fun h => ha h.symm)]

lemma posM_transpose (τ : V → ℝ) : (posM G d τ)ᵀ = posM G d τ := by
  ext x y; rw [Matrix.transpose_apply, posM_symm]

/-- `MU = 1 ⇒ UM = 1` (square matrices). -/
lemma posU_mul_posM {τ : V → ℝ} (h : posM G d τ * posU G d τ = 1) : posU G d τ * posM G d τ = 1 :=
  mul_eq_one_comm.1 h

/-- `MU = 1` with `M` symmetric gives `U` symmetric. -/
lemma posU_symm_of_inv {τ : V → ℝ} (h : posM G d τ * posU G d τ = 1) (x y : V) :
    posU G d τ x y = posU G d τ y x := by
  have h2 := posU_mul_posM G d h
  have hT : (posU G d τ)ᵀ = posU G d τ := by
    calc (posU G d τ)ᵀ = (posU G d τ)ᵀ * (posM G d τ * posU G d τ) := by rw [h, Matrix.mul_one]
      _ = ((posU G d τ)ᵀ * (posM G d τ)ᵀ) * posU G d τ := by rw [posM_transpose, Matrix.mul_assoc]
      _ = (posM G d τ * posU G d τ)ᵀ * posU G d τ := by rw [Matrix.transpose_mul]
      _ = posU G d τ := by rw [h, Matrix.transpose_one, Matrix.one_mul]
  have := congrFun (congrFun hT y) x
  simpa [Matrix.transpose_apply] using this

end kernel2

section forms

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

lemma energyP0_nonneg (f : V → ℝ) : 0 ≤ SCGen.energyP0 G d f := by
  rw [SCGen.energyP0_eq]
  exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    div_nonneg (sq_nonneg _) (by positivity)

/-- `0 ≤ m(x)`. Round 1 (statement review, REUSE): now the upstream
`SCTransport.degDefect_nonneg` (`SCTransportN_res`), kept under this name for the callers. -/
lemma degDefect_nonneg (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V) : 0 ≤ SCGen.degDefect G d x :=
  SCTransport.degDefect_nonneg (G := G) (d := d) hdeg x

/-- `Σ τ f² ≤ posQ` (all other terms of the form are nonnegative). -/
lemma sum_tau_sq_le_posQ (hdeg : ∀ v, G.degree v ≤ d + 1) {τ : V → ℝ} (f : V → ℝ) :
    ∑ x, τ x * f x ^ 2 ≤ posQ G d τ f := by
  unfold posQ
  have hE := energyP0_nonneg G d f
  have : ∑ x, τ x * f x ^ 2 ≤
      ∑ x, (SCGen.degDefect G d x + SCPos0.posE' G d x + τ x) * f x ^ 2 :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
      (by linarith [degDefect_nonneg G d hdeg x, SCPos0.posE'_nonneg G d x]) (sq_nonneg _)
  linarith

lemma posQ_nonneg (hdeg : ∀ v, G.degree v ≤ d + 1) {τ : V → ℝ} (hτ : ∀ x, 0 ≤ τ x) (f : V → ℝ) :
    0 ≤ posQ G d τ f :=
  le_trans (Finset.sum_nonneg fun x _ => mul_nonneg (hτ x) (sq_nonneg _))
    (sum_tau_sq_le_posQ G d hdeg f)

end forms

section laws

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma hcMu_nonneg {lam : V → ℝ} (hlam : ∀ x, 0 ≤ lam x) (σ : V → Bool) :
    0 ≤ SCProb.hcMu G lam σ := (SCProb.hcMu_prob G lam hlam).1 σ

lemma hcMu_sum_one {lam : V → ℝ} (hlam : ∀ x, 0 ≤ lam x) : ∑ σ, SCProb.hcMu G lam σ = 1 :=
  (SCProb.hcMu_prob G lam hlam).2

lemma spinR_nonneg (σ : V → Bool) (x : V) : 0 ≤ spinR σ x := by
  unfold spinR; split_ifs <;> norm_num

lemma spinR_le_one (σ : V → Bool) (x : V) : spinR σ x ≤ 1 := by
  unfold spinR; split_ifs <;> norm_num

lemma hcMean_nonneg {lam : V → ℝ} (hlam : ∀ x, 0 ≤ lam x) (x : V) : 0 ≤ hcMean G lam x :=
  Finset.sum_nonneg fun σ _ => mul_nonneg (hcMu_nonneg G hlam σ) (spinR_nonneg σ x)

lemma hcMean_le_one {lam : V → ℝ} (hlam : ∀ x, 0 ≤ lam x) (x : V) : hcMean G lam x ≤ 1 := by
  unfold hcMean expect
  calc ∑ σ, SCProb.hcMu G lam σ * spinR σ x ≤ ∑ σ, SCProb.hcMu G lam σ * 1 :=
        Finset.sum_le_sum fun σ _ =>
          mul_le_mul_of_nonneg_left (spinR_le_one σ x) (hcMu_nonneg G hlam σ)
    _ = 1 := by simp [hcMu_sum_one G hlam]

lemma abs_centSpin_le {lam : V → ℝ} (hlam : ∀ x, 0 ≤ lam x) (σ : V → Bool) (x : V) :
    |centSpin G lam σ x| ≤ 1 := by
  unfold centSpin
  rw [abs_le]
  have := hcMean_nonneg G hlam x; have := hcMean_le_one G hlam x
  have := spinR_nonneg σ x; have := spinR_le_one σ x
  constructor <;> linarith

/-- `hcWeight` under the activity tilt: `w_{λe^h}(σ) = w_λ(σ) e^{Σ_x h_x σ_x}`. -/
lemma hcWeight_tiltAct (lam h : V → ℝ) (σ : V → Bool) :
    SCProb.hcWeight G (tiltAct lam h) σ =
      SCProb.hcWeight G lam σ * Real.exp (∑ x, h x * spinR σ x) := by
  unfold SCProb.hcWeight tiltAct
  have hsum : ∑ x, h x * spinR σ x = ∑ x ∈ SCProb.occSet σ, h x := by
    unfold spinR SCProb.occSet
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  split_ifs with hI
  · rw [Finset.prod_mul_distrib, hsum, Real.exp_sum]
  · simp

/-- **TILT** the tilt of `μ = hcMu G λ` by `e^{F}`, `F = h^⊤(σ − E_μσ)`, is `hcMu G (λe^h)`
(positive.md §2: "tilt by `th`"; the tilted law is again hard-core with activities `λe^{th}`). -/
lemma tilt_hcMu_linStat {lam : V → ℝ} (hlam : ∀ x, 0 ≤ lam x) (h : V → ℝ) :
    SCProb.tilt (SCProb.hcMu G lam) (linStat G lam h) = SCProb.hcMu G (tiltAct lam h) := by
  funext σ
  set c := ∑ x, h x * hcMean G lam x with hc
  have hF : ∀ τ : V → Bool, linStat G lam h τ = ∑ x, h x * spinR τ x - c := by
    intro τ; unfold linStat centSpin
    rw [hc, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hZ : 0 < ∑ τ, SCProb.hcWeight G lam τ := by
    have h1 := hcMu_sum_one G hlam
    unfold SCProb.hcMu at h1
    rw [← Finset.sum_div] at h1
    by_contra hn
    push Not at hn
    rcases hn.lt_or_eq with hlt | heq
    · have : (∑ τ, SCProb.hcWeight G lam τ) / (∑ τ, SCProb.hcWeight G lam τ) ≤ 0 := by
        have hnum : 0 ≤ ∑ τ, SCProb.hcWeight G lam τ := by
          exact Finset.sum_nonneg fun τ _ => by
            unfold SCProb.hcWeight; split_ifs
            · exact Finset.prod_nonneg fun x _ => hlam x
            · exact le_rfl
        linarith
      linarith
    · rw [heq] at h1; simp at h1
  have hW : ∀ τ, SCProb.hcWeight G (tiltAct lam h) τ =
      SCProb.hcWeight G lam τ * Real.exp (∑ x, h x * spinR τ x) := hcWeight_tiltAct G lam h
  unfold SCProb.tilt SCProb.hcMu
  simp only [hF, Real.exp_sub, hW]
  have hZ' : (∑ τ, SCProb.hcWeight G lam τ) ≠ 0 := hZ.ne'
  have hec : Real.exp c ≠ 0 := (Real.exp_pos c).ne'
  have hden : ∑ ω', SCProb.hcWeight G lam ω' / (∑ τ, SCProb.hcWeight G lam τ) *
      (Real.exp (∑ x, h x * spinR ω' x) / Real.exp c) =
      (∑ τ, SCProb.hcWeight G lam τ * Real.exp (∑ x, h x * spinR τ x)) /
        ((∑ τ, SCProb.hcWeight G lam τ) * Real.exp c) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun τ _ => ?_
    field_simp
  rw [hden]
  have hpos : 0 < ∑ τ, SCProb.hcWeight G lam τ * Real.exp (∑ x, h x * spinR τ x) ∨
      ∑ τ, SCProb.hcWeight G lam τ * Real.exp (∑ x, h x * spinR τ x) = 0 := by
    rcases (le_or_gt (∑ τ, SCProb.hcWeight G lam τ * Real.exp (∑ x, h x * spinR τ x)) 0) with
      hle | hgt
    · right
      refine le_antisymm hle (Finset.sum_nonneg fun τ _ => mul_nonneg ?_ (Real.exp_pos _).le)
      unfold SCProb.hcWeight; split_ifs
      · exact Finset.prod_nonneg fun x _ => hlam x
      · exact le_rfl
    · left; exact hgt
  rcases hpos with hp | hp
  · field_simp
  · rw [hp]; simp

/-- **Gibbs** (positive.md §2, replacing "Integrating the slope in `t`" by convexity of the log
moment, equivalently `KL(ν_F‖μ) ≥ 0`): `log E_μ e^F ≤ E_{ν_F} F` for a probability `μ`. -/
lemma logMGF_le_expect_tilt (μ F : (V → Bool) → ℝ) (hμ : ∀ σ, 0 ≤ μ σ) (hμ1 : ∑ σ, μ σ = 1) :
    logMGF μ F ≤ expect (SCProb.tilt μ F) F := by
  have hZ : 0 < ∑ σ, μ σ * Real.exp (F σ) := by
    obtain ⟨σ, hσ⟩ : ∃ σ, 0 < μ σ := by
      by_contra hcon; push Not at hcon
      have : ∑ σ, μ σ = 0 := Finset.sum_eq_zero fun σ _ => le_antisymm (hcon σ) (hμ σ)
      linarith
    exact lt_of_lt_of_le (mul_pos hσ (Real.exp_pos _))
      (Finset.single_le_sum (fun σ _ => mul_nonneg (hμ σ) (Real.exp_pos _).le) (Finset.mem_univ σ))
  have heq := SCProb.kl_tilt_eq μ F hμ hZ
  have hnn : 0 ≤ SCProb.kl (SCProb.tilt μ F) μ := by
    refine SCProb.kl_nonneg_of_le _ μ (fun σ => div_nonneg (mul_nonneg (hμ σ) (Real.exp_pos _).le)
      hZ.le) hμ (fun σ h => by simp [SCProb.tilt, h]) ?_
    rw [hμ1]; simp only [SCProb.tilt]; rw [← Finset.sum_div, div_self hZ.ne']
  unfold logMGF expect
  linarith

end laws


section recursion

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

lemma cubInv_nonneg (c y : ℝ) : 0 ≤ cubInv c y :=
  Real.sSup_nonneg fun _ hz => hz.1

lemma extUN_nonneg (q c C₄ : ℝ) (b : V → ℝ) : ∀ (n : ℕ) (l : List V),
    0 ≤ extUN G d q c C₄ b n l
  | 0, _ => by simp [extUN]
  | _ + 1, [] => by simp [extUN]
  | _ + 1, _ :: _ => by simp only [extUN]; exact cubInv_nonneg _ _

lemma extU_nonneg (q c C₄ : ℝ) (b : V → ℝ) (l : List V) : 0 ≤ extU G d q c C₄ b l :=
  extUN_nonneg G d q c C₄ b _ l

lemma extDart_nonneg (q c C₄ : ℝ) (b : V → ℝ) (x v : V) : 0 ≤ extDart G d q c C₄ b x v :=
  extU_nonneg G d q c C₄ b _

/-- `u_{x→v} ≤ max_{a : head(a) = v} u_a ≤ f(v)` (for `b ≥ 0`). -/
lemma extDart_le_fPos (q c C₄ : ℝ) {b : V → ℝ} (hb : ∀ x, 0 ≤ b x) {x v : V} (hxv : G.Adj x v) :
    extDart G d q c C₄ b x v ≤ fPos G d q c C₄ b v := by
  have h := (SCGen.max_attain G (extDart G d q c C₄ b)
    (fun x y _ => extDart_nonneg G d q c C₄ b x y) (SCGen.inMax G) (Or.inl rfl) v).2.1 x hxv
  unfold fPos; linarith [hb v]

lemma inMax_extDart_nonneg (q c C₄ : ℝ) (b : V → ℝ) (v : V) :
    0 ≤ SCGen.inMax G (extDart G d q c C₄ b) v :=
  (SCGen.max_attain G (extDart G d q c C₄ b)
    (fun x y _ => extDart_nonneg G d q c C₄ b x y) (SCGen.inMax G) (Or.inl rfl) v).1

lemma b_le_fPos (q c C₄ : ℝ) (b : V → ℝ) (v : V) : b v ≤ fPos G d q c C₄ b v := by
  unfold fPos; linarith [inMax_extDart_nonneg G d q c C₄ b v]

/-- Round 1 (statement review, REUSE): the subgraph `subG G J` is the root's exterior graph
`Walks.exG G Jᶜ` (WALKS-15, `WalksT2SubDefs`), so the `Walks` lemmas on `exG` apply to the
graphs of `aBound`/`aInt`. -/
lemma subG_eq_exG (J : Finset V) : subG G J = Walks.exG G Jᶜ := by
  ext x y
  simp [subG, Walks.exG]

/-- The extension values depend on the graph only (any two `DecidableRel` instances agree); with
`subG_eq_exG` this moves `extDart (subG G J)` to `extDart (Walks.exG G Jᶜ)`. -/
lemma extDart_congr_graph {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (h : G₁ = G₂) (q c C₄ : ℝ) (b : V → ℝ) (x v : V) :
    extDart G₁ d q c C₄ b x v = extDart G₂ d q c C₄ b x v := by
  subst h
  congr

end recursion

lemma pbarPos_nonneg {d : ℕ} (hd : 2 ≤ d) : 0 ≤ pbarPos d := by
  unfold pbarPos
  have := lamc_pos hd
  positivity

lemma pbarPos_lt_one {d : ℕ} (hd : 2 ≤ d) : pbarPos d < 1 := by
  unfold pbarPos
  have h0 : 0 ≤ Real.exp 1 * lamc d := by have := lamc_pos hd; positivity
  rw [div_lt_one (by linarith)]; linarith

end CritFPTAS.SCPositive
