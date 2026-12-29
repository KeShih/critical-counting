import CritFPTAS.CritSSM
import CritFPTAS.Main
import CritFPTAS.ScaleAlgebra

/-!
# HYP-M specification, part 1: path functionals and row quantities

Sources: `proof/scale.md` lines 5–41 (§§1–2), `proof/angles.md` §§1–4,
`paper/parts/balance.tex` §§"correction", "localweight", `paper/parts/green.tex` eq. `eq:ordered`.
Design report: `formalization/reports/HYPM-design.md`.

This file fixes the vocabulary used by every node of the HYP-M DAG.

## Expectations "from any starting prefix"

All probabilistic statements of scale.md hold "uniformly from any starting prefix". We never
re-root a history. Instead the functionals below are **value functions** evaluated at an arbitrary
history `w` of length `t`, defined by recursion on the remaining horizon `k`:

* `condE F k t w = E[F(P_{t+k}) | P_t = w]` under the nominal law (independent uniform letters,
  no renormalization: dead words keep their nominal mass);
* `remSum live e k t w = E[Σ_{t ≤ s < t+k, P_s live} e(P_s) | P_t = w]`, the expected remaining sum
  (the current row included, as in green.tex eq:ordered);
* `liveMaxFrom live t0 F t w = max(0, max{F(P_s) : t0 ≤ s ≤ t, P_s live})` for the prefixes `P_s`
  of `w`; with `condE` this is `E[max_{t0 ≤ s ≤ min(T-1, t0+k)} F | P_{t0} = w0]`;
* `pairMaxFrom` is the same over pairs `t0 ≤ s ≤ t` (two-endpoint suprema of products).

"`sup_{prefixes} E Σ_future e ≤ ε`" is `∀ k t w, remSum live e k t w ≤ ε`; a bound "from the root"
is the case `t = 0`, `w = hroot d`, and `condE F n 0 (hroot d) = Σ_{|w|=n} mass·F(w)`.

## Row quantities (scale.md §1)

At a live history `w` with order `π`: `x = log(z/q)`, child log vacancies `x_j = log(z_j/q)`
(`z_j = 1` at a failed slot), `m = d⁻¹Σ_j x_j` (order independent, `mv_eq`), the primal and adjoint
single-step logarithms `S_i = log aStep`, `T_i = log Bw`, the corrections `c_±`, the corrected
increments `U^±` and the ideal log scale `(U^- - U^+)/2`.

## Truncated local derivatives (scale.md §2, line 34; balance.tex §"localweight")

Convention fixed here (it repairs the underspecification P8 noted by V1/S-2): the child vacancies
are computed by the exact recursion truncated `M` levels below the children, with boundary value
`q` (occupancy `1/d`) on live leaves and vacancy `1` on failures; **below the chosen first order
the identity order (static slot names) is used**; the parent is computed exactly from the truncated
children with the chosen order `π`. On rows with no failure possible within `R` moves the weight is
`1`.
-/

namespace CritFPTAS

open Finset

/-- A prefix-closed liveness predicate on histories (live deletion walk, or the bare walk of §6). -/
abbrev LiveP (d : ℕ) := (t : ℕ) → Word d t → Prop

section Generic

variable {d : ℕ}

/-- Nominal conditional expectation `E[F(P_{t+k}) | P_t = w]` (uniform independent letters). -/
noncomputable def condE (F : Fn d) : ℕ → ∀ t : ℕ, Word d t → ℝ
  | 0, t, w => F t w
  | k + 1, t, w => DeletionTree.avgL (fun ℓ => condE F k (t + 1) (ext w ℓ))

open Classical in
/-- Expected sum of `e` over the live rows among the next `k` rows, starting with the current row
`w` itself (conditional on `P_t = w`). -/
noncomputable def remSum (live : LiveP d) (e : Fn d) : ℕ → ∀ t : ℕ, Word d t → ℝ
  | 0, _, _ => 0
  | k + 1, t, w =>
    if live t w then e t w + DeletionTree.avgL (fun ℓ => remSum live e k (t + 1) (ext w ℓ)) else 0

open Classical in
/-- `Σ_{s < t, P_s live} a(P_s)` along the strict prefixes of a history. -/
noncomputable def cumSum (live : LiveP d) (a : Fn d) : Fn d
  | 0, _ => 0
  | t + 1, w => cumSum live a t (Fin.tail w) + if live t (Fin.tail w) then a t (Fin.tail w) else 0

/-- `Σ_{s < t} f(P_s, ℓ_s)` over the moves of a history (additive analogue of `Dw`). -/
noncomputable def moveSum (f : Factor d) : Fn d
  | 0, _ => 0
  | t + 1, w => moveSum f t (Fin.tail w) + f t (Fin.tail w) (w 0)

open Classical in
/-- `max(0, max{F(P_s) : t0 ≤ s ≤ t, P_s live})` over the prefixes `P_s` of a history of length `t`. -/
noncomputable def liveMaxFrom (live : LiveP d) (t0 : ℕ) (F : Fn d) : Fn d
  | 0, w => if t0 = 0 ∧ live 0 w then max 0 (F 0 w) else 0
  | t + 1, w =>
    if t0 ≤ t + 1 ∧ live (t + 1) w then max (liveMaxFrom live t0 F t (Fin.tail w)) (F (t + 1) w)
    else liveMaxFrom live t0 F t (Fin.tail w)

/-- Running maximum over all live prefixes. -/
noncomputable abbrev liveMax (live : LiveP d) (F : Fn d) : Fn d := liveMaxFrom live 0 F

/-- `∏_{s ≤ k < t} g(P_k, ℓ_k)` along a history of length `t` (empty product `1` if `s ≥ t`). -/
noncomputable def stepProd (g : Factor d) : ∀ t : ℕ, Word d t → ℕ → ℝ
  | 0, _, _ => 1
  | t + 1, w, s => if s ≤ t then stepProd g t (Fin.tail w) s * g t (Fin.tail w) (w 0) else 1

/-- `max(0, max_{t0 ≤ s ≤ t} f(t, w, s))`. -/
noncomputable def endMaxFrom (t0 : ℕ) (f : ∀ t : ℕ, Word d t → ℕ → ℝ) : Fn d := fun t w =>
  (Finset.range (t + 1)).sup' ⟨0, by simp⟩ (fun s => if t0 ≤ s then max 0 (f t w s) else 0)

/-- Two-endpoint running maximum `max(0, max{f(t, P_t, s) : t0 ≤ s ≤ t, P_t live})`. -/
noncomputable def pairMaxFrom (live : LiveP d) (t0 : ℕ) (f : ∀ t : ℕ, Word d t → ℕ → ℝ) : Fn d :=
  liveMaxFrom live t0 (endMaxFrom t0 f)

/-- Expectation at level `n` under the nominal law, from the root. -/
noncomputable def nomE (F : Fn d) (n : ℕ) : ℝ := ∑ w : Word d n, mass d n * F n w

/-- "`sup` over starting prefixes of the expected remaining sum of `e` is at most `B`". -/
def UnifRem (live : LiveP d) (e : Fn d) (B : ℝ) : Prop := ∀ k t (w : Word d t), remSum live e k t w ≤ B

/-- Conditional variance over the next letter of a step factor, `E_ℓ g² - (E_ℓ g)²`. -/
noncomputable def rowVar (g : Factor d) : Fn d := fun t w =>
  DeletionTree.avgL (fun ℓ => g t w ℓ ^ 2) - DeletionTree.avgL (g t w) ^ 2

/-- Every extension of length `≤ R` is live (generic form of `DeletionTree.FullR`). -/
def AllLive (live : LiveP d) : ℕ → ∀ t : ℕ, Word d t → Prop
  | 0, _, _ => True
  | R + 1, t, w => ∀ ℓ : Letter d, live (t + 1) (ext w ℓ) ∧ AllLive live R (t + 1) (ext w ℓ)

/-- Additive identity: products of exponentials are exponentials of move sums. -/
theorem Dw_exp_eq (f : Factor d) : ∀ (t : ℕ) (w : Word d t),
    Dw (fun t w ℓ => Real.exp (f t w ℓ)) t w = Real.exp (moveSum f t w)
  | 0, w => by simp [Dw, moveSum]
  | t + 1, w => by
    simp only [Dw, moveSum]
    rw [Dw_exp_eq f t (Fin.tail w), Real.exp_add]

/-- Reindex words of length `t+1` as (word of length `t`, newest letter). -/
theorem om_sum_ext {t : ℕ} (g : Word d (t + 1) → ℝ) :
    ∑ w : Word d t, ∑ ℓ : Letter d, g (ext w ℓ) = ∑ u : Word d (t + 1), g u := by
  rw [← (Fin.consEquiv (fun _ : Fin (t + 1) => Letter d)).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  rfl

/-- `nomE` at level `t + k` is the level-`t` average of the `k`-step conditional expectations. -/
theorem nomE_condE (F : Fn d) : ∀ (k t : ℕ),
    nomE F (t + k) = ∑ u : Word d t, mass d t * condE F k t u
  | 0, t => rfl
  | k + 1, t => by
    rw [show t + (k + 1) = (t + 1) + k by omega, nomE_condE F k (t + 1)]
    simp only [condE]
    rw [← om_sum_ext]
    refine Finset.sum_congr rfl fun u _ => ?_
    unfold DeletionTree.avgL
    simp only [mass, pow_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    ring

/-- `nomE` is the conditional expectation from the root. -/
theorem nomE_eq_condE (F : Fn d) (n : ℕ) : nomE F n = condE F n 0 (hroot d) := by
  have h := nomE_condE F n 0
  rw [Nat.zero_add] at h
  rw [h, Fintype.sum_unique]
  simp only [mass, pow_zero, one_mul]
  exact congrArg _ (Subsingleton.elim _ _)

theorem om_avgL_affine (α β : ℝ) (f : Letter d → ℝ) :
    DeletionTree.avgL (fun ℓ => α + β * f ℓ) =
      α * DeletionTree.avgL (fun _ : Letter d => (1 : ℝ)) + β * DeletionTree.avgL f := by
  unfold DeletionTree.avgL
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
  ring

theorem om_avgL_one_le : DeletionTree.avgL (fun _ : Letter d => (1 : ℝ)) ≤ 1 := by
  unfold DeletionTree.avgL
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rcases eq_or_ne (Fintype.card (Letter d) : ℝ) 0 with h | h
  · rw [h, mul_zero]; norm_num
  · have hc : (Fintype.card (Letter d) : ℝ) = ((d.factorial * d : ℕ) : ℝ) := by
      simp [Fintype.card_prod, Fintype.card_perm]
    rw [hc] at h ⊢
    rw [inv_mul_cancel₀ h]

theorem om_avgL_one_nonneg : 0 ≤ DeletionTree.avgL (fun _ : Letter d => (1 : ℝ)) := by
  unfold DeletionTree.avgL
  positivity

theorem om_avgL_mono {f g : Letter d → ℝ} (h : ∀ ℓ, f ℓ ≤ g ℓ) :
    DeletionTree.avgL f ≤ DeletionTree.avgL g := by
  unfold DeletionTree.avgL
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ => h ℓ) (by positivity)

theorem om_remSum_nonneg (live : LiveP d) (a : Fn d) (ha : ∀ t w, 0 ≤ a t w) :
    ∀ (k t : ℕ) (w : Word d t), 0 ≤ remSum live a k t w
  | 0, _, _ => le_rfl
  | k + 1, t, w => by
    simp only [remSum]
    split_ifs
    · refine add_nonneg (ha t w) ?_
      unfold DeletionTree.avgL
      exact mul_nonneg (by positivity)
        (Finset.sum_nonneg fun ℓ _ => om_remSum_nonneg live a ha k (t + 1) (ext w ℓ))
    · exact le_rfl

theorem om_remSum_dead (live : LiveP d) (a : Fn d) : ∀ (k t : ℕ) (w : Word d t), ¬ live t w → remSum live a k t w = 0
  | 0, _, _, _ => rfl
  | k + 1, t, w, h => by simp only [remSum, if_neg h]

open Classical in
theorem cumSum_ext (live : LiveP d) (a : Fn d) {t : ℕ} (w : Word d t) (ℓ : Letter d) :
    cumSum live a (t + 1) (ext w ℓ) = cumSum live a t w + if live t w then a t w else 0 := by
  simp only [cumSum, ext, Fin.tail_cons]

/-- `e^x (1 + y/(1-c)) ≤ 1 + (x+y)/(1-c)` for `x, y ≥ 0`, `x + y ≤ c < 1`. -/
theorem om_scalar {x y c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ c) (hc : c < 1) :
    Real.exp x * (1 + y / (1 - c)) ≤ 1 + (x + y) / (1 - c) := by
  have ha : 0 < 1 - c := by linarith
  have h1x : 0 < 1 - x := by linarith
  have hE : Real.exp x * (1 - x) ≤ 1 := by
    have h := Real.add_one_le_exp (-x)
    have hpos := Real.exp_pos x
    calc Real.exp x * (1 - x) ≤ Real.exp x * Real.exp (-x) := by
          exact mul_le_mul_of_nonneg_left (by linarith) hpos.le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hE' : Real.exp x ≤ 1 / (1 - x) := by rw [le_div_iff₀ h1x]; exact hE
  have key : (1 - c + y) / (1 - x) ≤ 1 - c + x + y := by
    rw [div_le_iff₀ h1x]; nlinarith
  calc Real.exp x * (1 + y / (1 - c)) = Real.exp x * (1 - c + y) / (1 - c) := by
        field_simp
    _ ≤ (1 / (1 - x)) * (1 - c + y) / (1 - c) := by
        apply div_le_div_of_nonneg_right _ ha.le
        exact mul_le_mul_of_nonneg_right hE' (by linarith)
    _ ≤ (1 - c + x + y) / (1 - c) := by
        apply div_le_div_of_nonneg_right _ ha.le
        rw [one_div_mul_eq_div]; exact key
    _ = 1 + (x + y) / (1 - c) := by field_simp; ring

open Classical in
/-- The inductive form of the ordered moment bound. -/
theorem om_bound (live : LiveP d) (hlive : ∀ t w ℓ, live (t + 1) (ext w ℓ) → live t w)
    (a : Fn d) (ha : ∀ t w, 0 ≤ a t w) {M θ : ℝ} (hM : ∀ k t w, remSum live a k t w ≤ M)
    (hθ : 0 ≤ θ) (hθM : θ * M < 1) : ∀ (k t : ℕ) (w : Word d t),
    condE (fun t w => Real.exp (θ * cumSum live a t w)) k t w ≤
      Real.exp (θ * cumSum live a t w) * (1 + θ * remSum live a k t w / (1 - θ * M))
  | 0, t, w => by simp [condE, remSum]
  | k + 1, t, w => by
    have hc : 0 < 1 - θ * M := by linarith
    simp only [condE]
    have hpt : ∀ ℓ : Letter d,
        condE (fun t w => Real.exp (θ * cumSum live a t w)) k (t + 1) (ext w ℓ) ≤
          Real.exp (θ * cumSum live a t w) * Real.exp (θ * (if live t w then a t w else 0)) +
            Real.exp (θ * cumSum live a t w) * Real.exp (θ * (if live t w then a t w else 0)) *
              (θ / (1 - θ * M)) * remSum live a k (t + 1) (ext w ℓ) := by
      intro ℓ
      refine le_trans (om_bound live hlive a ha hM hθ hθM k (t + 1) (ext w ℓ)) (le_of_eq ?_)
      rw [cumSum_ext, mul_add θ, Real.exp_add]
      ring
    refine le_trans (om_avgL_mono hpt) ?_
    rw [om_avgL_affine]
    set K := Real.exp (θ * cumSum live a t w) with hK
    have hK0 : 0 < K := Real.exp_pos _
    set ρ := DeletionTree.avgL (fun ℓ => remSum live a k (t + 1) (ext w ℓ)) with hρ
    have hρ0 : 0 ≤ ρ := by
      unfold DeletionTree.avgL at hρ
      rw [hρ]
      exact mul_nonneg (by positivity)
        (Finset.sum_nonneg fun ℓ _ => om_remSum_nonneg live a ha k (t + 1) (ext w ℓ))
    have h1 := om_avgL_one_le (d := d)
    have h0 := om_avgL_one_nonneg (d := d)
    by_cases hw : live t w
    · simp only [if_pos hw]
      have hr : remSum live a (k + 1) t w = a t w + ρ := by simp only [remSum, if_pos hw]; rfl
      have hrM := hM (k + 1) t w
      rw [hr] at hrM ⊢
      have hsc := om_scalar (x := θ * a t w) (y := θ * ρ) (c := θ * M)
        (mul_nonneg hθ (ha t w)) (mul_nonneg hθ hρ0) (by nlinarith) (by linarith)
      have hE0 : 0 < Real.exp (θ * a t w) := Real.exp_pos _
      calc K * Real.exp (θ * a t w) * DeletionTree.avgL (fun _ => (1 : ℝ)) +
            K * Real.exp (θ * a t w) * (θ / (1 - θ * M)) * ρ
          ≤ K * Real.exp (θ * a t w) * 1 + K * Real.exp (θ * a t w) * (θ / (1 - θ * M)) * ρ := by
            gcongr
        _ = K * (Real.exp (θ * a t w) * (1 + θ * ρ / (1 - θ * M))) := by ring
        _ ≤ K * (1 + (θ * a t w + θ * ρ) / (1 - θ * M)) :=
            mul_le_mul_of_nonneg_left hsc hK0.le
        _ = K * (1 + θ * (a t w + ρ) / (1 - θ * M)) := by ring
    · simp only [if_neg hw, mul_zero, Real.exp_zero, mul_one]
      have hdead : ∀ ℓ, remSum live a k (t + 1) (ext w ℓ) = 0 :=
        fun ℓ => om_remSum_dead live a k (t + 1) (ext w ℓ) (fun h => hw (hlive t w ℓ h))
      have hρ' : ρ = 0 := by
        rw [hρ]; simp only [hdead]; unfold DeletionTree.avgL; simp
      rw [hρ', om_remSum_dead live a (k + 1) t w hw]
      simp only [mul_zero, zero_div, add_zero, mul_one]
      exact mul_le_of_le_one_right hK0.le h1

/-- **ORDERED** (green.tex eq:ordered, "ordered moment argument"). If nonnegative charges have
expected remaining sum at most `M` from every prefix, then `E exp(θ Σ a) ≤ 1/(1 - θM)` for
`0 ≤ θM < 1`. -/
theorem ordered_moments (live : LiveP d) (hlive : ∀ t w ℓ, live (t + 1) (ext w ℓ) → live t w)
    (a : Fn d) (ha : ∀ t w, 0 ≤ a t w) {M θ : ℝ} (hM : ∀ k t w, remSum live a k t w ≤ M)
    (hθ : 0 ≤ θ) (hθM : θ * M < 1) (n : ℕ) :
    nomE (fun t w => Real.exp (θ * cumSum live a t w)) n ≤ 1 / (1 - θ * M) := by
  have hc : 0 < 1 - θ * M := by linarith
  rw [nomE_eq_condE]
  refine le_trans (om_bound live hlive a ha hM hθ hθM n 0 (hroot d)) ?_
  have h0 : cumSum live a 0 (hroot d) = 0 := rfl
  rw [h0, mul_zero, Real.exp_zero, one_mul]
  have hr := hM n 0 (hroot d)
  have hr' : θ * remSum live a n 0 (hroot d) ≤ θ * M := mul_le_mul_of_nonneg_left hr hθ
  calc 1 + θ * remSum live a n 0 (hroot d) / (1 - θ * M) ≤ 1 + θ * M / (1 - θ * M) :=
        by linarith [div_le_div_of_nonneg_right hr' hc.le]
    _ = 1 / (1 - θ * M) := by field_simp; ring

end Generic

/-! ## Scalar functions (angles.md §4, scale.md §§2, 5) -/

/-- `f(m) = -log(q + e^{dm}/d)`, the parent log vacancy of a row whose children all have log
vacancy `m` (angles.md line 120). -/
noncomputable def fScal (d : ℕ) (m : ℝ) : ℝ := -Real.log (qd d + Real.exp (d * m) / d)

/-- `u(x) = -x` for `x ≤ 0` and `-f(x)` for `x > 0` (angles.md line 124). -/
noncomputable def uScal (d : ℕ) (x : ℝ) : ℝ := if x ≤ 0 then -x else -fScal d x

/-- The truncated square `φ_δ` of `u` (balance.tex eq:phitruncate): `u²` while `u ≤ δ`,
continued by the tangent line. -/
noncomputable def phiTr (d : ℕ) (δ x : ℝ) : ℝ :=
  if uScal d x ≤ δ then uScal d x ^ 2 else 2 * δ * uScal d x - δ ^ 2

/-- `F(h) = 1 - αh - βh²` (scale.md line 163). -/
noncomputable def Fpot (α β h : ℝ) : ℝ := 1 - α * h - β * h ^ 2

theorem fScal_zero {d : ℕ} (hd : 2 ≤ d) : fScal d 0 = 0 := by
  have hd0 : (d : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  simp only [fScal, mul_zero, Real.exp_zero, qd]
  rw [show ((d : ℝ) - 1) / d + 1 / d = 1 by field_simp; ring, Real.log_one, neg_zero]

namespace DeletionTree

variable {d N : ℕ} (T : DeletionTree d N)

/-- The live predicate of the tree as a `LiveP`. -/
def liveP : LiveP d := fun _ w => T.live w

/-- The angular weights `w = d√(p p_i)` (`0` at failure) as step factors. -/
noncomputable def wFac : Factor d := fun _ w ℓ => T.angW w ℓ

/-! ### scale.md §1: log vacancies and the corrected increments -/

/-- Log vacancy `x = log(z/q)` of the current vertex. -/
noncomputable def xv {t : ℕ} (w : Word d t) : ℝ := Real.log (T.z w / qd d)

/-- Log vacancy of the child in position `j` of `π` (`log(1/q)` at a failed slot). -/
noncomputable def xc {t : ℕ} (w : Word d t) (π : Equiv.Perm (Fin d)) (j : Fin d) : ℝ :=
  Real.log (T.zc w π j / qd d)

/-- `m = d⁻¹ Σ_j x_j`, computed in the identity order (order independent by `mv_eq`). -/
noncomputable def mv {t : ℕ} (w : Word d t) : ℝ := (1 / (d : ℝ)) * ∑ j, T.xc w 1 j

/-- `g` of scale.md (1): `2g = 2 E Σ_{j<i} x_j - (d-1) m`, the expectation over the uniform order
and the uniform selected position. -/
noncomputable def gSib {t : ℕ} (w : Word d t) : ℝ :=
  avgL (fun ℓ => ∑ j ∈ univ.filter (fun j => j < ℓ.2), T.xc w ℓ.1 j) - ((d : ℝ) - 1) * T.mv w / 2

/-- `v = E (x_i - m)²`, the order-and-position average of the squared deviation of the selected
child (scale.md line 185). -/
noncomputable def vDev {t : ℕ} (w : Word d t) : ℝ :=
  avgL (fun ℓ => (T.xc w ℓ.1 ℓ.2 - T.mv w) ^ 2)

/-- `c_+(x) = ¼ log(dp) + x/2` at the current vertex, `p = 1 - z` (scale.md line 153). -/
noncomputable def cPlus {t : ℕ} (w : Word d t) : ℝ :=
  Real.log ((d : ℝ) * T.occ w) / 4 + T.xv w / 2

/-- `c_-(x) = ¼ log(dp) - x/2`. -/
noncomputable def cMinus {t : ℕ} (w : Word d t) : ℝ :=
  Real.log ((d : ℝ) * T.occ w) / 4 - T.xv w / 2

/-- `U_i^+ = S_i + c_+(x_i) - c_+(x)` with `S_i = log(A_i/A) = log aStep` (scale.md line 155). -/
noncomputable def Uplus {t : ℕ} (w : Word d t) (ℓ : Letter d) : ℝ :=
  Real.log (T.aStep w ℓ.1 ℓ.2) + T.cPlus (ext w ℓ) - T.cPlus w

/-- `U_i^- = T_i + c_-(x_i) - c_-(x)` with `T_i = log(A^∨_i/A^∨) = log Bw` (scale.md line 156). -/
noncomputable def Uminus {t : ℕ} (w : Word d t) (ℓ : Letter d) : ℝ :=
  Real.log (T.Bw w ℓ.1 ℓ.2) + T.cMinus (ext w ℓ) - T.cMinus w

/-- The ideal log scale `(U_i^- - U_i^+)/2` prescribed on nonfar rows (scale.md line 158). -/
noncomputable def idealLog {t : ℕ} (w : Word d t) (ℓ : Letter d) : ℝ :=
  (T.Uminus w ℓ - T.Uplus w ℓ) / 2

/-! ### Close and far rows -/

/-- `J_R = 1`: a failure is possible within the next `R` moves (scale.md line 32). -/
def Close (R : ℕ) {t : ℕ} (w : Word d t) : Prop := ¬ T.FullR R w

open Classical in
/-- `J_R` as a real indicator. -/
noncomputable def closeInd (R : ℕ) : Fn d := fun _ w => if T.Close R w then 1 else 0

open Classical in
/-- Restriction of a row function to the rows with no failure possible within `R` moves
(`J_R = 0`; with `R = N` these are the far rows of scale.md line 71). -/
noncomputable def onFull (R : ℕ) (e : Fn d) : Fn d := fun t w => if T.FullR R w then e t w else 0

/-! ### scale.md §2: truncated recursion and local derivative weights -/

open Classical in
/-- Vacancy computed by the exact recursion truncated `M` levels below `w`, identity order,
boundary vacancy `q` on live leaves and `1` on failures. -/
noncomputable def zTrunc : ℕ → ∀ {t : ℕ}, Word d t → ℝ
  | 0, _, _ => qd d
  | M + 1, _, w =>
    1 / (1 + lamc d * ∏ j : Fin d,
      (if T.live (ext w (1, j)) then zTrunc M (ext w (1, j)) else 1))

open Classical in
/-- Truncated vacancy of the child in position `j` of `π` (`1` at a failed slot). -/
noncomputable def zcT (M : ℕ) {t : ℕ} (w : Word d t) (π : Equiv.Perm (Fin d)) (j : Fin d) : ℝ :=
  if T.live (ext w (π, j)) then T.zTrunc M (ext w (π, j)) else 1

/-- The parent vacancy computed exactly from the truncated children in the order `π`. -/
noncomputable def zParT (M : ℕ) {t : ℕ} (w : Word d t) (π : Equiv.Perm (Fin d)) : ℝ :=
  1 / (1 + lamc d * ∏ j, T.zcT M w π j)

open Classical in
/-- The surrogate weight `l_i` of scale.md line 34: `1` when no failure is possible within `R`
moves; otherwise `d √(p^{(M)} p_i^{(M)})` from the truncated recursion, `0` at a failed child. -/
noncomputable def lW (R M : ℕ) {t : ℕ} (w : Word d t) (ℓ : Letter d) : ℝ :=
  if T.FullR R w then 1
  else if T.live (ext w ℓ) then
    (d : ℝ) * Real.sqrt ((1 - T.zParT M w ℓ.1) * (1 - T.zcT M w ℓ.1 ℓ.2))
  else 0

/-- The surrogate weights as step factors (`L_{s,t} = stepProd (lFac R M) t w s`). -/
noncomputable def lFac (R M : ℕ) : Factor d := fun _ w ℓ => T.lW R M w ℓ

/-! ### Locality on trees: rows whose liveness structure agrees to depth `r` (LOC-AGREE)

`Agree T T' r w w'` (`CritSSM`) says that the extensions of `w` in `T` and of `w'` in `T'` of length
`≤ r` are live simultaneously. The rules of scale.md only read this structure in a bounded depth. -/

/-- `J_R` reads depth `R`. -/
theorem fullR_agree {N' : ℕ} (T' : DeletionTree d N') {R r : ℕ} (hRr : R ≤ r) {t t' : ℕ}
    (w : Word d t) (w' : Word d t') (hA : Agree T T' r w w') : T.FullR R w ↔ T'.FullR R w' := by
  induction R generalizing r t t' with
  | zero => exact ⟨fun _ => trivial, fun _ => trivial⟩
  | succ R ih =>
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    have hA' : ∀ ℓ : Letter d, (T.live (ext w ℓ) ↔ T'.live (ext w' ℓ)) ∧
        (T.live (ext w ℓ) → Agree T T' r' (ext w ℓ) (ext w' ℓ)) := hA
    show (∀ ℓ : Letter d, T.live (ext w ℓ) ∧ T.FullR R (ext w ℓ)) ↔
      (∀ ℓ : Letter d, T'.live (ext w' ℓ) ∧ T'.FullR R (ext w' ℓ))
    constructor
    · intro h ℓ
      obtain ⟨hl, hF⟩ := h ℓ
      obtain ⟨hiff, hrec⟩ := hA' ℓ
      exact ⟨hiff.1 hl, (ih (by omega) _ _ (hrec hl)).1 hF⟩
    · intro h ℓ
      obtain ⟨hl', hF'⟩ := h ℓ
      obtain ⟨hiff, hrec⟩ := hA' ℓ
      have hl := hiff.2 hl'
      exact ⟨hl, (ih (by omega) _ _ (hrec hl)).2 hF'⟩

/-- The truncated recursion reads depth `M`. -/
theorem zTrunc_agree {N' : ℕ} (T' : DeletionTree d N') {M r : ℕ} (hMr : M ≤ r) {t t' : ℕ}
    (w : Word d t) (w' : Word d t') (hA : Agree T T' r w w') : T.zTrunc M w = T'.zTrunc M w' := by
  classical
  induction M generalizing r t t' with
  | zero => simp [zTrunc]
  | succ M ih =>
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    have hA' : ∀ ℓ : Letter d, (T.live (ext w ℓ) ↔ T'.live (ext w' ℓ)) ∧
        (T.live (ext w ℓ) → Agree T T' r' (ext w ℓ) (ext w' ℓ)) := hA
    simp only [zTrunc]
    congr 3
    refine Finset.prod_congr rfl fun j _ => ?_
    obtain ⟨hiff, hrec⟩ := hA' (1, j)
    by_cases hl : T.live (ext w (1, j))
    · rw [if_pos hl, if_pos (hiff.1 hl)]
      exact ih (by omega) _ _ (hrec hl)
    · rw [if_neg hl, if_neg (fun h => hl (hiff.2 h))]

/-- The surrogate weight reads depth `max R (M + 1)`. -/
theorem lW_agree {N' : ℕ} (T' : DeletionTree d N') {R M r : ℕ} (hRr : R ≤ r) (hMr : M + 1 ≤ r)
    {t t' : ℕ} (w : Word d t) (w' : Word d t') (hA : Agree T T' r w w') (ℓ : Letter d) :
    T.lW R M w ℓ = T'.lW R M w' ℓ := by
  classical
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have hA' : ∀ ℓ : Letter d, (T.live (ext w ℓ) ↔ T'.live (ext w' ℓ)) ∧
      (T.live (ext w ℓ) → Agree T T' r' (ext w ℓ) (ext w' ℓ)) := hA
  have hzc : ∀ π j, T.zcT M w π j = T'.zcT M w' π j := by
    intro π j
    obtain ⟨hiff, hrec⟩ := hA' (π, j)
    unfold zcT
    by_cases hl : T.live (ext w (π, j))
    · rw [if_pos hl, if_pos (hiff.1 hl)]
      exact T.zTrunc_agree T' (by omega) _ _ (hrec hl)
    · rw [if_neg hl, if_neg (fun h => hl (hiff.2 h))]
  have hpar : ∀ π, T.zParT M w π = T'.zParT M w' π := by
    intro π
    unfold zParT
    rw [Finset.prod_congr rfl fun j _ => hzc π j]
  have hF := T.fullR_agree T' hRr w w' hA
  unfold lW
  by_cases hf : T.FullR R w
  · rw [if_pos hf, if_pos (hF.1 hf)]
  · rw [if_neg hf, if_neg (fun h => hf (hF.2 h))]
    obtain ⟨hiff, -⟩ := hA' ℓ
    by_cases hl : T.live (ext w ℓ)
    · rw [if_pos hl, if_pos (hiff.1 hl), hpar, hzc]
    · rw [if_neg hl, if_neg (fun h => hl (hiff.2 h))]

/-! ### Easy identities -/

/-- `m` does not depend on the order (the product of the child vacancies is a joint vacancy). -/
theorem mv_eq (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (hw : T.live w) (π : Equiv.Perm (Fin d)) :
    (1 / (d : ℝ)) * ∑ j, T.xc w π j = T.mv w := by
  have hq := qd_pos hd
  have key : ∀ σ : Equiv.Perm (Fin d),
      ∑ j, T.xc w σ j = Real.log (((d : ℝ) * qd d) * (1 / T.z w - 1)) := by
    intro σ
    have hrec : 1 / T.z w = 1 + 1 / ((d : ℝ) * qd d) * ∏ j : Fin d, T.zc w σ j / qd d :=
      T.recurrence w hw σ
    have hd0 : (0 : ℝ) < d := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have hprod : ∏ j : Fin d, T.zc w σ j / qd d = ((d : ℝ) * qd d) * (1 / T.z w - 1) := by
      rw [hrec]; field_simp; ring
    rw [← hprod, Real.log_prod]
    · rfl
    · intro j _
      exact (div_pos (T.zc_pos w σ j) hq).ne'
  unfold mv
  rw [key π, key 1]

/-- At a live history the vacancy is `< 1` (so the occupancy is positive). -/
theorem z_lt_one (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (hw : T.live w) : T.z w < 1 := by
  have hq := qd_pos hd
  have hd0 : (0 : ℝ) < d := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hrec : 1 / T.z w = 1 + 1 / ((d : ℝ) * qd d) * ∏ j : Fin d, T.zc w 1 j / qd d :=
    T.recurrence w hw 1
  have hP : 0 < 1 / ((d : ℝ) * qd d) * ∏ j : Fin d, T.zc w 1 j / qd d :=
    mul_pos (by positivity) (Finset.prod_pos fun j _ => div_pos (T.zc_pos w 1 j) hq)
  have hz := T.z_pos w hw
  have h1 : 1 < 1 / T.z w := by rw [hrec]; linarith
  rw [lt_div_iff₀ hz] at h1
  linarith

/-- `U^+ + U^- = log w_i` on live moves (scale.md line 158, balance.tex eq:correctedsum). -/
theorem Uplus_add_Uminus (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (hw : T.live w) (ℓ : Letter d)
    (hℓ : T.live (ext w ℓ)) :
    T.Uplus w ℓ + T.Uminus w ℓ = Real.log (T.angW w ℓ) := by
  have ho : 0 < T.occ w := by unfold occ; linarith [T.z_lt_one hd w hw]
  have hoc : 0 < T.occ (ext w ℓ) := by unfold occ; linarith [T.z_lt_one hd _ hℓ]
  have hd0 : (0 : ℝ) < d := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have haS := T.istab_aStep_pos hd w hw ℓ.1 ℓ.2
  have hBw := T.istab_Bw_pos hd w ℓ.1 ℓ.2
  have hprod : T.aStep w ℓ.1 ℓ.2 * T.Bw w ℓ.1 ℓ.2 = (d : ℝ) * T.occ w :=
    T.aStep_mul_Bw hd w hw ℓ.1 ℓ.2
  have hlog : Real.log (T.aStep w ℓ.1 ℓ.2) + Real.log (T.Bw w ℓ.1 ℓ.2) =
      Real.log (d : ℝ) + Real.log (T.occ w) := by
    rw [← Real.log_mul haS.ne' hBw.ne', hprod, Real.log_mul hd0.ne' ho.ne']
  have hang : T.angW w ℓ = (d : ℝ) * Real.sqrt (T.occ w * T.occ (ext w ℓ)) := by
    unfold angW; rw [if_pos hℓ]
  rw [hang, Real.log_mul hd0.ne' (Real.sqrt_pos.2 (mul_pos ho hoc)).ne', Real.log_sqrt
    (mul_pos ho hoc).le, Real.log_mul ho.ne' hoc.ne']
  unfold Uplus Uminus cPlus cMinus
  rw [Real.log_mul hd0.ne' ho.ne', Real.log_mul hd0.ne' hoc.ne']
  linarith [hlog]

end DeletionTree

end CritFPTAS
