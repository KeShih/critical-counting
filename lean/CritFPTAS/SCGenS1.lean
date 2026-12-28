import CritFPTAS.SCProbDV
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# SCGEN: Lemma S1 (pathwise hard-pin Jensen plus entropy)

Obligation `sngen`, generic shared node **S1-LEMMA** (`reports/simplify/phase0/CORRECTED-DAG.md`
§2.5: "Lemma S1: pathwise hard-pin Jensen plus entropy (G5)", input DV; consumers SC-INTERP and
SC-STATIC, SC35-14/15). Design log: `reports/SCGEN-design.md`.

## Source (quoted)

`reports/simplify/spincore/G5-interp-v6-static-scores.md` §4.1:
"**Setting.** Fix a bare slot path and the exceptional choices. Let F(u) = E_{G−P}∏_{i∈Y}ℓ_{u_i}(σ_i)
on the ordinary sites Y. F is multiaffine in u ∈ [0,1]^Y, and F > 0.
**Lemma S1.** For h ≥ 1 and τ > 0 with u ± τ ∈ [0,1]^Y, writing z(u) = ∇log F(u):
F(u)^h · exp((h−1)τ²‖z(u)‖²/2) ≤ E_ε F(u+τε)^h ≤ E_{M′~⊗Bern(u)} F(M′)^h."
Left inequality = `proof/interpolation.md:105–108` ("For L=F(u+τε)/F(u) one has E L=1, E Lε_i=τz_i(u)
by multiaffinity. By Jensen and the sum of the one-coordinate relative entropies,
log E L^h ≥ (h−1)E L log L ≥ (h−1)τ²‖z(u)‖²/2"). Right inequality: "Multiaffinity gives
F(v) = E_{M′~Bern(v)}F(M′). Jensen for t ↦ t^h (h ≥ 1) gives F(v)^h ≤ E F(M′)^h. Averaging over
v = u+τε and using E ε = 0 with independence gives M′ ~ ⊗Bern(u)."

## Generic form

A multiaffine `F` on `[0,1]^n` is the multilinear extension `mlExt g` of its vertex values
`g = F|_{{0,1}^n}` (`mlExt_eq_of_prodAffine` for the source's form `E ∏ ℓ_{u_i}(σ_i)` with labels
affine in `u_i`).  The score is `z_i = ∂_i log F = (F(u_i:=1) − F(u_i:=0))/F(u)` (`F` is affine in
`u_i`, `mlExt_update`).  Hard pins `M′ ~ ⊗Bern(u)` have law `bernW u`.

No constants (exact inequality).  The only hypotheses are the source's: `h ≥ 1`, `τ > 0`,
`u ± τ ∈ [0,1]^n`, `g ≥ 0` (labels at hard pins are nonnegative), `F > 0` on the perturbed points.

Reused (SCPROB DV, `CritFPTAS.SCProb`): `renyi_ge` (Jensen/convexity of `h ↦ log E L^h`),
`kl_rademacher` (product KL superadditivity + Bernoulli bound `KL ≥ m²/2`), `sgn`.
Mathlib: `Real.rpow_arith_mean_le_arith_mean_rpow` (Jensen for `t^h`), `Fintype.prod_sum`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCGen

open Finset Real CritFPTAS.SCProb

variable {n : ℕ}

/-- Product Bernoulli weight of the vertex `x ∈ {0,1}^n` under `⊗Bern(v)`:
`∏_i (v_i if x_i else 1 − v_i)`. -/
def bernW (v : Fin n → ℝ) (x : Fin n → Bool) : ℝ := ∏ i, if x i then v i else 1 - v i

/-- Multilinear (multiaffine) extension of vertex values `g`: `F(v) = E_{M ~ ⊗Bern(v)} g(M)`. -/
def mlExt (g : (Fin n → Bool) → ℝ) (v : Fin n → ℝ) : ℝ := ∑ x, g x * bernW v x

/-- The score `z_i(u) = ∂_i log F(u)`: since `F = mlExt g` is affine in `u_i`,
`∂_i F(u) = F(u_i := 1) − F(u_i := 0)` (see `mlExt_update`). -/
def mlScore (g : (Fin n → Bool) → ℝ) (u : Fin n → ℝ) (i : Fin n) : ℝ :=
  (mlExt g (Function.update u i 1) - mlExt g (Function.update u i 0)) / mlExt g u

/-- The sign perturbation `u + τ ε`, `ε ∈ {±1}^n` encoded by `Bool` (`sgn true = 1`). -/
def sgnShift (u : Fin n → ℝ) (τ : ℝ) (ε : Fin n → Bool) : Fin n → ℝ :=
  fun i => u i + τ * sgn (ε i)

/-- Uniform average over `ε ∈ {±1}^n`: `E_ε φ(ε) = Σ_ε 2^{-n} φ(ε)`. -/
def avgSgn (φ : (Fin n → Bool) → ℝ) : ℝ := ∑ ε, (2 : ℝ)⁻¹ ^ n * φ ε

/-! ## Nodes -/

/-- **S1-AVGPROD** (product structure of the uniform sign law). -/
theorem avgSgn_prod (f : Fin n → Bool → ℝ) :
    avgSgn (fun ε => ∏ i, f i (ε i)) = ∏ i, (f i true + f i false) / 2 := by
  unfold avgSgn
  have h2 : (2 : ℝ)⁻¹ ^ n = ∏ _i : Fin n, (2 : ℝ)⁻¹ := by
    rw [prod_const, card_univ, Fintype.card_fin]
  simp_rw [h2, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (b : Bool) => (2 : ℝ)⁻¹ * f i b)]
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]; ring

/-- **S1-BERN** "Averaging over v = u+τε and using E ε = 0 with independence gives M′ ~ ⊗Bern(u)":
`E_ε bernW(u+τε) x = bernW u x`. -/
theorem avgSgn_bernW (u : Fin n → ℝ) (τ : ℝ) (x : Fin n → Bool) :
    avgSgn (fun ε => bernW (sgnShift u τ ε) x) = bernW u x := by
  have h := avgSgn_prod (fun i (b : Bool) =>
    if x i then u i + τ * sgn b else 1 - (u i + τ * sgn b))
  simp only [bernW, sgnShift]
  rw [h]
  refine prod_congr rfl fun i _ => ?_
  by_cases hx : x i <;> simp [hx, sgn] <;> ring

/-- Splitting the Bernoulli weight at a coordinate. -/
theorem bernW_update (u : Fin n → ℝ) (i : Fin n) (t : ℝ) (x : Fin n → Bool) :
    bernW (Function.update u i t) x =
      (if x i then t else 1 - t) * ∏ j ∈ univ.erase i, (if x j then u j else 1 - u j) := by
  unfold bernW
  rw [← mul_prod_erase univ _ (mem_univ i)]
  congr 1
  · simp
  · refine prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (ne_of_mem_erase hj)]

/-- The Bernoulli weights sum to one. -/
theorem sum_bernW (v : Fin n → ℝ) : ∑ x, bernW v x = 1 := by
  unfold bernW
  rw [← Fintype.prod_sum (fun i (b : Bool) => if b then v i else 1 - v i)]
  simp [Fintype.sum_bool]

/-- The Bernoulli weights are nonnegative on `[0,1]^n`. -/
theorem bernW_nonneg {v : Fin n → ℝ} (hv0 : ∀ i, 0 ≤ v i) (hv1 : ∀ i, v i ≤ 1)
    (x : Fin n → Bool) : 0 ≤ bernW v x := by
  unfold bernW
  refine prod_nonneg fun i _ => ?_
  split_ifs
  · exact hv0 i
  · linarith [hv1 i]

/-- **S1-AFFINE** (`F` is affine in each coordinate, so `mlScore` is `∂_i log F`):
`F(u_i := t) = (1 − t) F(u_i := 0) + t F(u_i := 1)`. -/
theorem mlExt_update (g : (Fin n → Bool) → ℝ) (u : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    mlExt g (Function.update u i t) =
      (1 - t) * mlExt g (Function.update u i 0) + t * mlExt g (Function.update u i 1) := by
  unfold mlExt
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [bernW_update, bernW_update, bernW_update]
  by_cases hx : x i <;> simp [hx] <;> ring

/-- **S1-MEAN** "E L = 1 … by multiaffinity": `E_ε F(u+τε) = F(u)`. -/
theorem avgSgn_mlExt (g : (Fin n → Bool) → ℝ) (u : Fin n → ℝ) (τ : ℝ) :
    avgSgn (fun ε => mlExt g (sgnShift u τ ε)) = mlExt g u := by
  have e : avgSgn (fun ε => mlExt g (sgnShift u τ ε)) =
      ∑ x, g x * avgSgn (fun ε => bernW (sgnShift u τ ε) x) := by
    unfold avgSgn mlExt
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun ε _ => by ring
  rw [e]
  unfold mlExt
  exact sum_congr rfl fun x _ => by rw [avgSgn_bernW]

/-- **S1-COV** "E Lε_i = τz_i(u) by multiaffinity": `E_ε F(u+τε) ε_i = τ (F(u_i:=1) − F(u_i:=0))`. -/
theorem avgSgn_mlExt_sgn (g : (Fin n → Bool) → ℝ) (u : Fin n → ℝ) (τ : ℝ) (i : Fin n) :
    avgSgn (fun ε => mlExt g (sgnShift u τ ε) * sgn (ε i)) =
      τ * (mlExt g (Function.update u i 1) - mlExt g (Function.update u i 0)) := by
  have key : ∀ x, avgSgn (fun ε => bernW (sgnShift u τ ε) x * sgn (ε i)) =
      τ * (bernW (Function.update u i 1) x - bernW (Function.update u i 0) x) := by
    intro x
    have h := avgSgn_prod (fun j (b : Bool) =>
      (if x j then u j + τ * sgn b else 1 - (u j + τ * sgn b)) * (if j = i then sgn b else 1))
    have e : (fun ε : Fin n → Bool => bernW (sgnShift u τ ε) x * sgn (ε i)) = fun ε =>
        ∏ j, (if x j then u j + τ * sgn (ε j) else 1 - (u j + τ * sgn (ε j))) *
          (if j = i then sgn (ε j) else 1) := by
      funext ε
      rw [prod_mul_distrib]
      congr 1
      simp [Finset.prod_ite_eq']
    rw [e, h, bernW_update, bernW_update, ← mul_prod_erase univ _ (mem_univ i)]
    have hrest : ∏ j ∈ univ.erase i,
        ((if x j then u j + τ * sgn true else 1 - (u j + τ * sgn true)) *
            (if j = i then sgn true else 1) +
          (if x j then u j + τ * sgn false else 1 - (u j + τ * sgn false)) *
            (if j = i then sgn false else 1)) / 2 =
        ∏ j ∈ univ.erase i, (if x j then u j else 1 - u j) := by
      refine prod_congr rfl fun j hj => ?_
      rw [if_neg (ne_of_mem_erase hj), if_neg (ne_of_mem_erase hj)]
      by_cases hx : x j <;> simp [hx, sgn] <;> ring
    rw [hrest]
    rcases Bool.eq_false_or_eq_true (x i) with hx | hx <;>
      simp only [hx, sgn, ↓reduceIte, Bool.false_eq_true] <;> ring
  have e2 : avgSgn (fun ε => mlExt g (sgnShift u τ ε) * sgn (ε i)) =
      ∑ x, g x * avgSgn (fun ε => bernW (sgnShift u τ ε) x * sgn (ε i)) := by
    unfold avgSgn mlExt
    simp_rw [sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun ε _ => by ring
  rw [e2]
  simp_rw [key]
  unfold mlExt
  rw [mul_sub, mul_sum, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by ring

/-- **S1-JENSEN** "Jensen for t ↦ t^h (h ≥ 1) gives F(v)^h ≤ E F(M′)^h" (`v ∈ [0,1]^n`, `g ≥ 0`). -/
theorem mlExt_rpow_le (g : (Fin n → Bool) → ℝ) (hg : ∀ x, 0 ≤ g x) (v : Fin n → ℝ)
    (hv0 : ∀ i, 0 ≤ v i) (hv1 : ∀ i, v i ≤ 1) {h : ℝ} (hh : 1 ≤ h) :
    mlExt g v ^ h ≤ ∑ x, bernW v x * g x ^ h := by
  have hw := bernW_nonneg hv0 hv1
  have e : mlExt g v = ∑ x, bernW v x * g x := sum_congr rfl fun x _ => mul_comm _ _
  rw [e]
  exact Real.rpow_arith_mean_le_arith_mean_rpow univ (bernW v) g (fun x _ => hw x)
    (sum_bernW v) (fun x _ => hg x) hh

/-- **S1-LEFT** (`interpolation.md:105–108`): `F(u)^h exp((h−1)τ²‖z(u)‖²/2) ≤ E_ε F(u+τε)^h`. -/
theorem s1_left (g : (Fin n → Bool) → ℝ) (u : Fin n → ℝ) {τ h : ℝ}
    (hpos : ∀ ε, 0 < mlExt g (sgnShift u τ ε)) (hh : 1 ≤ h) :
    mlExt g u ^ h * Real.exp ((h - 1) * τ ^ 2 * (∑ i, mlScore g u i ^ 2) / 2) ≤
      avgSgn (fun ε => mlExt g (sgnShift u τ ε) ^ h) := by
  have hmean := avgSgn_mlExt g u τ
  have hF0 : 0 < mlExt g u := by
    rw [← hmean]
    unfold avgSgn
    exact sum_pos (fun ε _ => mul_pos (by positivity) (hpos ε)) univ_nonempty
  set F0 := mlExt g u with hF0def
  set L : (Fin n → Bool) → ℝ := fun ε => mlExt g (sgnShift u τ ε) / F0 with hLdef
  have hL0 : ∀ ε, 0 ≤ L ε := fun ε => div_nonneg (hpos ε).le hF0.le
  have hLpos : ∀ ε, 0 < L ε := fun ε => div_pos (hpos ε) hF0
  have hL1 : ∑ ε, (2 : ℝ)⁻¹ ^ n * L ε = 1 := by
    unfold avgSgn at hmean
    have : ∑ ε, (2 : ℝ)⁻¹ ^ n * L ε = (∑ ε, (2 : ℝ)⁻¹ ^ n * mlExt g (sgnShift u τ ε)) / F0 := by
      rw [sum_div]; exact sum_congr rfl fun ε _ => by simp only [hLdef]; ring
    rw [this, hmean, div_self hF0.ne']
  have hR := renyi_ge (fun _ => (2 : ℝ)⁻¹ ^ n) L (fun _ => by positivity) hL0 hL1 hh
  have hK := kl_rademacher L hL0 hL1
  have hm : ∀ i, ∑ x, (2 : ℝ)⁻¹ ^ n * L x * sgn (x i) = τ * mlScore g u i := by
    intro i
    have h1 := avgSgn_mlExt_sgn g u τ i
    unfold avgSgn at h1
    unfold mlScore
    rw [← hF0def, mul_div_assoc', ← h1, sum_div]
    exact sum_congr rfl fun x _ => by simp only [hLdef]; ring
  simp_rw [hm] at hK
  have hsum : (h - 1) * τ ^ 2 * (∑ i, mlScore g u i ^ 2) / 2 ≤
      Real.log (∑ ε, (2 : ℝ)⁻¹ ^ n * L ε ^ h) := by
    have e : ∑ i, (τ * mlScore g u i) ^ 2 / 2 = τ ^ 2 * (∑ i, mlScore g u i ^ 2) / 2 := by
      rw [mul_sum, sum_div]; exact sum_congr rfl fun i _ => by ring
    rw [e] at hK
    have hh1 : 0 ≤ h - 1 := by linarith
    calc (h - 1) * τ ^ 2 * (∑ i, mlScore g u i ^ 2) / 2
        = (h - 1) * (τ ^ 2 * (∑ i, mlScore g u i ^ 2) / 2) := by ring
      _ ≤ (h - 1) * ∑ x, (2 : ℝ)⁻¹ ^ n * (L x * Real.log (L x)) :=
          mul_le_mul_of_nonneg_left hK hh1
      _ ≤ _ := hR
  have hpos2 : 0 < ∑ ε, (2 : ℝ)⁻¹ ^ n * L ε ^ h :=
    sum_pos (fun ε _ => mul_pos (by positivity) (Real.rpow_pos_of_pos (hLpos ε) h)) univ_nonempty
  have hexp := (Real.exp_le_exp.2 hsum).trans_eq (Real.exp_log hpos2)
  have hLh : ∑ ε, (2 : ℝ)⁻¹ ^ n * L ε ^ h =
      avgSgn (fun ε => mlExt g (sgnShift u τ ε) ^ h) / F0 ^ h := by
    unfold avgSgn
    rw [sum_div]
    refine sum_congr rfl fun ε _ => ?_
    simp only [hLdef]
    rw [Real.div_rpow (hpos ε).le hF0.le]
    ring
  rw [hLh, le_div_iff₀ (Real.rpow_pos_of_pos hF0 h)] at hexp
  linarith

/-- **S1-RIGHT**: `E_ε F(u+τε)^h ≤ E_{M′~⊗Bern(u)} g(M′)^h` (`u ± τ ∈ [0,1]^n`, `g ≥ 0`, `h ≥ 1`). -/
theorem s1_right (g : (Fin n → Bool) → ℝ) (hg : ∀ x, 0 ≤ g x) (u : Fin n → ℝ) {τ h : ℝ}
    (hτ : 0 ≤ τ) (hlo : ∀ i, 0 ≤ u i - τ) (hhi : ∀ i, u i + τ ≤ 1) (hh : 1 ≤ h) :
    avgSgn (fun ε => mlExt g (sgnShift u τ ε) ^ h) ≤ ∑ x, bernW u x * g x ^ h := by
  have hv : ∀ ε i, 0 ≤ sgnShift u τ ε i ∧ sgnShift u τ ε i ≤ 1 := by
    intro ε i
    unfold sgnShift sgn
    split_ifs <;> constructor <;> linarith [hlo i, hhi i]
  calc avgSgn (fun ε => mlExt g (sgnShift u τ ε) ^ h)
      ≤ avgSgn (fun ε => ∑ x, bernW (sgnShift u τ ε) x * g x ^ h) := by
        unfold avgSgn
        exact sum_le_sum fun ε _ => mul_le_mul_of_nonneg_left
          (mlExt_rpow_le g hg _ (fun i => (hv ε i).1) (fun i => (hv ε i).2) hh) (by positivity)
    _ = ∑ x, bernW u x * g x ^ h := by
        unfold avgSgn
        simp_rw [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [← avgSgn_bernW u τ x]
        unfold avgSgn
        rw [sum_mul]
        exact sum_congr rfl fun ε _ => by ring

/-- **S1-MULTIAFF** "F is multiaffine in u": the source's `F(u) = E ∏_{i} ℓ_{u_i}(σ_i)` with labels
affine in `u_i` (`ℓ_a(σ) = 1 + a X(σ)`, `interpolation.md:17`) is the multilinear extension of
its vertex values.  Stated for a finite configuration space `Ω` with weights `w` and labels
`ℓ_{a}(σ)_i = α_i(σ) + a β_i(σ)`. -/
theorem mlExt_eq_of_prodAffine {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (α β : Fin n → Ω → ℝ)
    (v : Fin n → ℝ) :
    (∑ σ, w σ * ∏ i, (α i σ + v i * β i σ)) =
      mlExt (fun x => ∑ σ, w σ * ∏ i, (α i σ + (if x i then 1 else 0) * β i σ)) v := by
  unfold mlExt bernW
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  simp_rw [mul_assoc, ← mul_sum]
  congr 1
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (b : Bool) =>
    (α i σ + (if b then 1 else 0) * β i σ) * (if b then v i else 1 - v i))]
  refine prod_congr rfl fun i _ => ?_
  simp [Fintype.sum_bool]; ring

/-! ## Target -/

/-- **Lemma S1** (`G5-interp-v6-static-scores.md` §4.1, quoted in the module docstring):
for `h ≥ 1`, `τ > 0` with `u ± τ ∈ [0,1]^n`, nonnegative vertex values `g` and `F = mlExt g > 0`
at the perturbed points,
`F(u)^h · exp((h−1)τ²‖z(u)‖²/2) ≤ E_ε F(u+τε)^h ≤ E_{M′~⊗Bern(u)} F(M′)^h`. -/
theorem lemmaS1 (g : (Fin n → Bool) → ℝ) (hg : ∀ x, 0 ≤ g x) (u : Fin n → ℝ) {τ h : ℝ}
    (hτ : 0 < τ) (hlo : ∀ i, 0 ≤ u i - τ) (hhi : ∀ i, u i + τ ≤ 1)
    (hpos : ∀ ε, 0 < mlExt g (sgnShift u τ ε)) (hh : 1 ≤ h) :
    mlExt g u ^ h * Real.exp ((h - 1) * τ ^ 2 * (∑ i, mlScore g u i ^ 2) / 2) ≤
        avgSgn (fun ε => mlExt g (sgnShift u τ ε) ^ h) ∧
      avgSgn (fun ε => mlExt g (sgnShift u τ ε) ^ h) ≤ ∑ x, bernW u x * g x ^ h :=
  ⟨s1_left g u hpos hh, s1_right g hg u hτ.le hlo hhi hh⟩

end CritFPTAS.SCGen
