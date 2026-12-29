import CritFPTAS.AHVasm
import CriticalCounting.Walks.Prop31.Transport.Hilb
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# APPROXHYP M1, node V-ASM: the generic analytic core (round 2; not frozen; everything proved)

Design: `formalization/reports/APPROXHYP-design.md` §6.7 (the five-step plan of `v_asm_at`),
§6.7.2 (handoff), §6.7.3 (this round).  Sources: `proof/pivots.md:104–123` ((V8) and its proof),
`proof/interpolation.md:24–29` ((I2)), `reports/V4-interpolation.md` F2 (the assembly).

This file contains the parts of the proof of `AHV8.v_asm_at` that do not mention the hard-core
objects: a finite weighted space `Ω` with weights `μ ≥ 0`, a `{0,1}` mask `M`, a scalar `u` and a
coefficient array `cc ω a b e` of a polynomial `𝒞_ω(ζ,x,w) = Σ cc ω a b e ζ^a x^b w^e` on the box
`a, b, e ≤ N` (`vaCev`), with `H_ω(x,w) = u_ω 𝒞_ω(1,x,w)`.

* the weighted `L²` seminorm `(Σ μ |f|²)^{1/2}` of a complex function is the previous project's
  `CriticalCounting.Walks.Prop31.Transport.nrm` (reused, with `nrm_add_le`, `nrm_dg_le`,
  `nsq_smul`); `vaWn_*` are the finite-sum, mask and `if` bridges.
* `vaCev`, `vaCev_eq` — the box evaluation and its regrouping `Σ_e w^e Σ_b x^b Σ_a cc ζ^a`.
* `va_cauchy2` — the pathwise two-variable Cauchy estimate (twice `AHCutoff.norm_poly_coeff_le` with
  values in `ℂ`).
* `asm_abstract` — **the w-disk, x-tube and ζ-tube steps and their assembly** (V4 F2 items 2–4):
  from the two (I2) bounds on `H` and the pathwise (V6) envelope `G` of `u 𝒞` on the mask, the
  masked error of the weights `γ_{abe} = λ^ζ_{K_ζ,a} λ^x_{K_x,b} 1[e ≤ E]` is at most
  `ξ₁ + (E+1) ξ₂ + (E+1)(K_x+1) ξ₃` in `L²(μ)`, under the three order conditions of the
  interpolation lemma (`AHVasm.wl2_interpolation`, i.e. `InterpLog.log_subst_interpolation`).
* `asm_consts` — the choice `E, K_x, K_ζ = O(L)` meeting the three conditions with
  `ξ₁ = s/4`, `ξ₂ = s/(4(E+1))`, `ξ₃ = s/(4(E+1)(K_x+1))`, and `E + K_x + K_ζ ≤ ⌊C_d L⌋`.
-/

open Finset

namespace CritFPTAS.AH

open CriticalCounting.Walks.Prop31 (Transport.nrm)

section WN

/-! The weighted `L²` seminorm on the augmented space is the previous project's complex weighted `ℓ²`
carrier `CriticalCounting.Walks.Prop31.Transport.nrm` (`nrm w u = √(Σ_x w_x ‖u_x‖²)`, weights `≥ 0`;
REUSE-MAP row "M1 `v_asm_at`"), with `Transport.nrm_add_le` (Minkowski), `Transport.nrm_dg_le`
(diagonal multipliers: the mask) and `Transport.nsq_smul`.  Only the finite-sum and `if` forms below
are new (bridges). -/

open CriticalCounting.Walks.Prop31

variable {Ω : Type} [Fintype Ω]

theorem vaWn_nonneg (μ : Ω → ℝ) (f : Ω → ℂ) : 0 ≤ Transport.nrm μ f := Transport.nrm_nonneg f

theorem vaWn_add_le {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (f g : Ω → ℂ) :
    Transport.nrm μ (fun ω => f ω + g ω) ≤ Transport.nrm μ f + Transport.nrm μ g :=
  Transport.nrm_add_le hμ f g

theorem vaWn_sum_le {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {ι : Type*} (s : Finset ι)
    (f : ι → Ω → ℂ) :
    Transport.nrm μ (fun ω => ∑ i ∈ s, f i ω) ≤ ∑ i ∈ s, Transport.nrm μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Transport.nrm, Transport.nsq]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (vaWn_add_le hμ (f a) (fun ω => ∑ i ∈ s, f i ω)).trans (add_le_add le_rfl ih)

theorem vaWn_le_of_sq {μ : Ω → ℝ} (f : Ω → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∑ ω, μ ω * ‖f ω‖ ^ 2 ≤ B ^ 2) : Transport.nrm μ f ≤ B := by
  unfold Transport.nrm Transport.nsq
  rw [Real.sqrt_le_left hB]
  exact h

/-- Multiplying by a function of modulus at most one does not increase the norm
(`Transport.nrm_dg_le`). -/
theorem vaWn_mul_le {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (M : Ω → ℝ) (hM : ∀ ω, |M ω| ≤ 1)
    (f : Ω → ℂ) : Transport.nrm μ (fun ω => (M ω : ℂ) * f ω) ≤ Transport.nrm μ f := by
  have h := Transport.nrm_dg_le hμ hM f
  rw [one_pow, one_mul] at h
  exact Real.sqrt_le_sqrt h

theorem vaWn_const_mul {μ : Ω → ℝ} (a : ℂ) (f : Ω → ℂ) :
    Transport.nrm μ (fun ω => a * f ω) = ‖a‖ * Transport.nrm μ f := by
  have h := Transport.nsq_smul (w := μ) a f
  unfold Transport.nrm
  rw [show (fun ω => a * f ω) = a • f from rfl, h, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]

theorem vaWn_ite {μ : Ω → ℝ} (p : Prop) [Decidable p] (f : Ω → ℂ) :
    Transport.nrm μ (fun ω => if p then f ω else 0) = if p then Transport.nrm μ f else 0 := by
  split_ifs
  · rfl
  · simp [Transport.nrm, Transport.nsq]

/-- The real version: `√(Σ μ F²) = ‖F‖`. -/
theorem sqrt_wsum_eq_vaWn (μ : Ω → ℝ) (F : Ω → ℝ) :
    Real.sqrt (∑ ω, μ ω * F ω ^ 2) = Transport.nrm μ (fun ω => (F ω : ℂ)) := by
  unfold Transport.nrm Transport.nsq
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

end WN

section Box

/-- **Box evaluation** `Σ_{a,b,e ≤ N} cc a b e ζ^a x^b w^e` (the form of `AHVasm.evalC3_eq_box`). -/
noncomputable def vaCev (cc : ℕ → ℕ → ℕ → ℝ) (N : ℕ) (ζ x y : ℂ) : ℂ :=
  ∑ a ∈ range (N + 1), ∑ b ∈ range (N + 1), ∑ e ∈ range (N + 1),
    ((cc a b e : ℝ) : ℂ) * ζ ^ a * x ^ b * y ^ e

/-- Regrouping of the box evaluation by powers of `w`, then of `x`. -/
theorem vaCev_eq (cc : ℕ → ℕ → ℕ → ℝ) (N : ℕ) (ζ x y : ℂ) :
    vaCev cc N ζ x y = ∑ e ∈ range (N + 1), y ^ e *
      ∑ b ∈ range (N + 1), x ^ b * ∑ a ∈ range (N + 1), ((cc a b e : ℝ) : ℂ) * ζ ^ a := by
  unfold vaCev
  calc ∑ a ∈ range (N + 1), ∑ b ∈ range (N + 1), ∑ e ∈ range (N + 1),
        ((cc a b e : ℝ) : ℂ) * ζ ^ a * x ^ b * y ^ e
      = ∑ a ∈ range (N + 1), ∑ e ∈ range (N + 1), ∑ b ∈ range (N + 1),
        ((cc a b e : ℝ) : ℂ) * ζ ^ a * x ^ b * y ^ e :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ e ∈ range (N + 1), ∑ a ∈ range (N + 1), ∑ b ∈ range (N + 1),
        ((cc a b e : ℝ) : ℂ) * ζ ^ a * x ^ b * y ^ e := Finset.sum_comm
    _ = ∑ e ∈ range (N + 1), ∑ b ∈ range (N + 1), ∑ a ∈ range (N + 1),
        ((cc a b e : ℝ) : ℂ) * ζ ^ a * x ^ b * y ^ e :=
        Finset.sum_congr rfl fun e _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        ring

/-- `u · vaCev` regrouped, with the scalar inside. -/
theorem mul_vaCev_eq (u : ℂ) (cc : ℕ → ℕ → ℕ → ℝ) (N : ℕ) (ζ x y : ℂ) :
    u * vaCev cc N ζ x y = ∑ e ∈ range (N + 1), y ^ e *
      (u * ∑ b ∈ range (N + 1), x ^ b * ∑ a ∈ range (N + 1), ((cc a b e : ℝ) : ℂ) * ζ ^ a) := by
  rw [vaCev_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => by ring

/-- **Pathwise two-variable Cauchy estimate**: if `|Σ_e y^e Σ_b x^b P_{be}| ≤ G` on the torus
`|x| = |y| = r`, then `|P_{be}| ≤ G / r^e / r^b` (`AHCutoff.norm_poly_coeff_le` twice, in `ℂ`). -/
theorem va_cauchy2 (N : ℕ) (Pc : ℕ → ℕ → ℂ) {r G : ℝ} (hr : 0 < r)
    (h : ∀ x y : ℂ, ‖x‖ = r → ‖y‖ = r →
      ‖∑ e ∈ range (N + 1), y ^ e * ∑ b ∈ range (N + 1), x ^ b * Pc b e‖ ≤ G)
    {b e : ℕ} (hb : b ≤ N) (he : e ≤ N) : ‖Pc b e‖ ≤ G / r ^ e / r ^ b := by
  have h1 : ∀ x : ℂ, ‖x‖ = r → ‖∑ b ∈ range (N + 1), x ^ b * Pc b e‖ ≤ G / r ^ e := by
    intro x hx
    exact norm_poly_coeff_le (E := ℂ) N (fun e => ∑ b ∈ range (N + 1), x ^ b * Pc b e) hr
      (fun y hy => by simpa only [smul_eq_mul] using h x y hx hy) e he
  exact norm_poly_coeff_le (E := ℂ) N (fun b => Pc b e) hr
    (fun x hx => by simpa only [smul_eq_mul] using h1 x hx) b hb

/-- `Σ_{e ≤ N} 1[e ≤ E] x ≤ (E+1) x`. -/
theorem va_sum_ite_le_mul (N E : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ e ∈ range (N + 1), (if e ≤ E then x else 0) ≤ ((E : ℝ) + 1) * x := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hx
  have hsub : (range (N + 1)).filter (fun e => e ≤ E) ⊆ range (E + 1) := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_range] at he ⊢
    omega
  have := Finset.card_le_card hsub
  rw [Finset.card_range] at this
  exact_mod_cast this

end Box

section Abstract

/-- **V-ASM steps 2–4 and their assembly, on an abstract weighted space** (V4 F2 items 2–4;
`pivots.md:115–123`).  The interpolation weights `λ^x` (radius `c`) and `λ^ζ` (radius `τ/2`) are
those of `AHVasm.wl2_interpolation`.  Given
* (I2) for `H_ω(x,w) = u_ω 𝒞_ω(1,x,w)`: `‖H(x,w)‖_{L²(μ)} ≤ B₁` on `x ∈ tube c, |w| ≤ c` and
  `‖H(1,w)‖_{L²(μ)} ≤ B₁` on `|w| ≤ 1 + c`;
* the pathwise (V6) envelope `|u_ω 𝒞_ω(ζ,x,w)| ≤ G_ω` where `μ_ω M_ω ≠ 0`, for
  `dist(ζ,[0,1]) < τ, |x|, |w| < τ`, with `‖G‖_{L²(μ)} ≤ B₃`;
* the w-disk tail `Σ_{E < e ≤ N} B₁ (1+c)^{-e} ≤ ξ₁` and the two order conditions,
the masked error `M u Σ_{abe}(1 − γ_{abe}) cc_{abe}`, `γ_{abe} = λ^ζ_{K_ζ,a} λ^x_{K_x,b} 1[e ≤ E]`,
has `L²(μ)` norm at most `ξ₁ + (E+1)ξ₂ + (E+1)(K_x+1)ξ₃`. -/
theorem asm_abstract (c τ : ℝ) (hc : 0 < c) (hτ : 0 < τ) :
    ∃ (K₀x K₀z : ℝ) (lamx lamz : ℕ → ℕ → ℝ), 0 < K₀x ∧ 0 < K₀z ∧
      (∀ K j, 0 ≤ lamx K j ∧ lamx K j ≤ 1) ∧ (∀ K j, K < j → lamx K j = 0) ∧
      (∀ K j, 0 ≤ lamz K j ∧ lamz K j ≤ 1) ∧ (∀ K j, K < j → lamz K j = 0) ∧
      ∀ {Ω : Type} [Fintype Ω] (μ M u G : Ω → ℝ) (cc : Ω → ℕ → ℕ → ℕ → ℝ) (N : ℕ)
        (B₁ B₃ ξ₁ ξ₂ ξ₃ : ℝ) (E Kx Kz : ℕ),
        (∀ ω, 0 ≤ μ ω) → (∀ ω, M ω = 0 ∨ M ω = 1) → 0 ≤ B₁ → 0 ≤ B₃ → 0 < ξ₂ → 0 < ξ₃ →
        (∀ x ∈ InterpLog.tube c, ∀ y : ℂ, ‖y‖ ≤ c →
          ∑ ω, μ ω * ‖(u ω : ℂ) * vaCev (cc ω) N 1 x y‖ ^ 2 ≤ B₁ ^ 2) →
        (∀ y : ℂ, ‖y‖ ≤ 1 + c → ∑ ω, μ ω * ‖(u ω : ℂ) * vaCev (cc ω) N 1 1 y‖ ^ 2 ≤ B₁ ^ 2) →
        (∀ ω, μ ω ≠ 0 → M ω ≠ 0 → ∀ ζ x y : ℂ, (∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ ‖ζ - (r : ℂ)‖ < τ) →
          ‖x‖ < τ → ‖y‖ < τ → ‖(u ω : ℂ) * vaCev (cc ω) N ζ x y‖ ≤ G ω) →
        ∑ ω, μ ω * G ω ^ 2 ≤ B₃ ^ 2 →
        ∑ e ∈ range (N + 1), (if E < e then B₁ / (1 + c) ^ e else 0) ≤ ξ₁ →
        (∀ e ≤ E, K₀x * (1 + Real.log (max 1 (B₁ / c ^ e / ξ₂))) ≤ Kx) →
        (∀ b ≤ Kx, ∀ e ≤ E, K₀z * (1 + Real.log (max 1 (B₃ * (2 / τ) ^ (b + e) / ξ₃))) ≤ Kz) →
        Real.sqrt (∑ ω, μ ω * (M ω * u ω * ∑ a ∈ range (N + 1), ∑ b ∈ range (N + 1),
            ∑ e ∈ range (N + 1), (1 - lamz Kz a * lamx Kx b * (if e ≤ E then 1 else 0)) *
              cc ω a b e) ^ 2) ≤
          ξ₁ + ((E : ℝ) + 1) * ξ₂ + ((E : ℝ) + 1) * ((Kx : ℝ) + 1) * ξ₃ := by
  obtain ⟨K₀x, lamx, hK₀x, hlx, hlx0, hintx⟩ := wl2_interpolation c hc
  obtain ⟨K₀z, lamz, hK₀z, hlz, hlz0, hintz⟩ := wl2_interpolation (τ / 2) (by positivity)
  refine ⟨K₀x, K₀z, lamx, lamz, hK₀x, hK₀z, hlx, hlx0, hlz, hlz0, ?_⟩
  intro Ω _ μ M u G cc N B₁ B₃ ξ₁ ξ₂ ξ₃ E Kx Kz hμ hM hB₁ hB₃ hξ₂ hξ₃ hIa hIb hV6 hG h1 h2 h3
  -- `P ω b e = Σ_a cc ω a b e` (the coefficient of `x^b w^e` of `𝒞(1,·,·)`)
  set Pc : Ω → ℕ → ℕ → ℂ := fun ω b e => ∑ a ∈ range (N + 1), ((cc ω a b e : ℝ) : ℂ) with hPc
  -- the three error terms
  set T1 : Ω → ℂ := fun ω => ∑ e ∈ range (N + 1),
    (if E < e then (u ω : ℂ) * ∑ b ∈ range (N + 1), Pc ω b e else 0) with hT1
  set T2 : Ω → ℂ := fun ω => ∑ e ∈ range (N + 1), (if e ≤ E then
    (∑ b ∈ range (N + 1), (u ω : ℂ) * Pc ω b e - ∑ b ∈ range (N + 1), (lamx Kx b : ℂ) * ((u ω : ℂ) * Pc ω b e))
      else 0) with hT2
  set D3 : Ω → ℕ → ℕ → ℂ := fun ω b e =>
    ∑ a ∈ range (N + 1), ((M ω * u ω * cc ω a b e : ℝ) : ℂ) -
      ∑ a ∈ range (N + 1), (lamz Kz a : ℂ) * ((M ω * u ω * cc ω a b e : ℝ) : ℂ) with hD3
  set T3 : Ω → ℂ := fun ω => ∑ e ∈ range (N + 1), (if e ≤ E then
    ∑ b ∈ range (N + 1), (lamx Kx b : ℂ) * D3 ω b e else 0) with hT3
  -- the identity
  have hid : ∀ ω, (((M ω * u ω * ∑ a ∈ range (N + 1), ∑ b ∈ range (N + 1), ∑ e ∈ range (N + 1),
      (1 - lamz Kz a * lamx Kx b * (if e ≤ E then 1 else 0)) * cc ω a b e) : ℝ) : ℂ) =
      (M ω : ℂ) * (T1 ω + T2 ω) + T3 ω := by
    intro ω
    -- both sides as `Σ_e Σ_b Σ_a`
    have hL : (((M ω * u ω * ∑ a ∈ range (N + 1), ∑ b ∈ range (N + 1), ∑ e ∈ range (N + 1),
        (1 - lamz Kz a * lamx Kx b * (if e ≤ E then 1 else 0)) * cc ω a b e) : ℝ) : ℂ) =
        ∑ e ∈ range (N + 1), ∑ b ∈ range (N + 1), ∑ a ∈ range (N + 1), ((M ω * u ω *
          ((1 - lamz Kz a * lamx Kx b * (if e ≤ E then 1 else 0)) * cc ω a b e) : ℝ) : ℂ) := by
      rw [Finset.mul_sum, Complex.ofReal_sum]
      calc _ = ∑ a ∈ range (N + 1), ∑ b ∈ range (N + 1), ∑ e ∈ range (N + 1), ((M ω * u ω *
            ((1 - lamz Kz a * lamx Kx b * (if e ≤ E then 1 else 0)) * cc ω a b e) : ℝ) : ℂ) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum, Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum, Complex.ofReal_sum]
        _ = ∑ a ∈ range (N + 1), ∑ e ∈ range (N + 1), ∑ b ∈ range (N + 1), ((M ω * u ω *
            ((1 - lamz Kz a * lamx Kx b * (if e ≤ E then 1 else 0)) * cc ω a b e) : ℝ) : ℂ) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ e ∈ range (N + 1), ∑ a ∈ range (N + 1), ∑ b ∈ range (N + 1), ((M ω * u ω *
            ((1 - lamz Kz a * lamx Kx b * (if e ≤ E then 1 else 0)) * cc ω a b e) : ℝ) : ℂ) :=
            Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun e _ => Finset.sum_comm
    rw [hL]
    simp only [hT1, hT2, hT3, hD3, hPc]
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : e ≤ E
    · have hne : ¬ E < e := by omega
      simp only [if_pos he, if_neg hne, zero_add]
      push_cast
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      try simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    · have hlt : E < e := by omega
      simp only [if_neg he, if_pos hlt, add_zero]
      push_cast
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
  -- reduce to `Transport.nrm`
  rw [sqrt_wsum_eq_vaWn]
  have hfun : (fun ω => (((M ω * u ω * ∑ a ∈ range (N + 1), ∑ b ∈ range (N + 1), ∑ e ∈ range (N + 1),
      (1 - lamz Kz a * lamx Kx b * (if e ≤ E then 1 else 0)) * cc ω a b e) : ℝ) : ℂ)) =
      fun ω => (M ω : ℂ) * (T1 ω + T2 ω) + T3 ω := funext hid
  rw [hfun]
  have hMabs : ∀ ω, |M ω| ≤ 1 := fun ω => by rcases hM ω with h | h <;> rw [h] <;> norm_num
  -- the w-disk: `‖[w^e] H(1,·)‖ ≤ B₁ (1+c)^{-e}`
  have hg : ∀ e ∈ range (N + 1), Transport.nrm μ (fun ω => (u ω : ℂ) * ∑ b ∈ range (N + 1), Pc ω b e) ≤ B₁ / (1 + c) ^ e := by
    intro e he
    have he' : e ≤ N := by rw [Finset.mem_range] at he; omega
    refine vaWn_le_of_sq _ (by positivity) ?_
    refine wl2_coeff_le hμ N (fun ω e => (u ω : ℂ) * ∑ b ∈ range (N + 1), Pc ω b e) (by linarith) hB₁ ?_ e he'
    intro z hz
    have hrw : ∀ ω, ∑ j ∈ range (N + 1), z ^ j * ((u ω : ℂ) * ∑ b ∈ range (N + 1), Pc ω b j) =
        (u ω : ℂ) * vaCev (cc ω) N 1 1 z := by
      intro ω
      rw [mul_vaCev_eq]
      simp only [one_pow, one_mul, mul_one, hPc]
    simp only [hrw]
    exact hIb z hz.le
  have hT1b : Transport.nrm μ T1 ≤ ξ₁ := by
    refine le_trans (vaWn_sum_le hμ (range (N + 1)) _) (le_trans ?_ h1)
    refine Finset.sum_le_sum fun e he => ?_
    rw [vaWn_ite]
    split_ifs
    · exact hg e he
    · exact le_rfl
  -- the x-tube
  have hx : ∀ e ∈ range (N + 1), e ≤ E → Transport.nrm μ (fun ω => ∑ b ∈ range (N + 1), (u ω : ℂ) * Pc ω b e -
      ∑ b ∈ range (N + 1), (lamx Kx b : ℂ) * ((u ω : ℂ) * Pc ω b e)) ≤ ξ₂ := by
    intro e he heE
    have he' : e ≤ N := by rw [Finset.mem_range] at he; omega
    refine vaWn_le_of_sq _ hξ₂.le ?_
    refine hintx μ hμ N (fun ω b => (u ω : ℂ) * Pc ω b e) (B₁ / c ^ e) ξ₂ (by positivity) hξ₂ ?_
      Kx (h2 e heE)
    intro x hxt
    have hcoef := wl2_coeff_le hμ N (fun ω e => (u ω : ℂ) * ∑ b ∈ range (N + 1), x ^ b * Pc ω b e)
      hc hB₁ ?_ e he'
    · have hrw2 : ∀ ω, ∑ j ∈ range (N + 1), x ^ j * ((u ω : ℂ) * Pc ω j e) =
          (u ω : ℂ) * ∑ b ∈ range (N + 1), x ^ b * Pc ω b e := by
        intro ω
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
      simp only [hrw2]
      exact hcoef
    · intro z hz
      have hrw : ∀ ω, ∑ j ∈ range (N + 1), z ^ j * ((u ω : ℂ) * ∑ b ∈ range (N + 1), x ^ b * Pc ω b j) =
          (u ω : ℂ) * vaCev (cc ω) N 1 x z := by
        intro ω
        rw [mul_vaCev_eq]
        simp only [one_pow, mul_one, hPc]
      simp only [hrw]
      exact hIa x hxt z hz.le
  have hT2b : Transport.nrm μ T2 ≤ ((E : ℝ) + 1) * ξ₂ := by
    refine le_trans (vaWn_sum_le hμ (range (N + 1)) _) (le_trans ?_ (va_sum_ite_le_mul N E hξ₂.le))
    refine Finset.sum_le_sum fun e he => ?_
    rw [vaWn_ite]
    split_ifs with heE
    · exact hx e he heE
    · exact le_rfl
  -- the ζ-tube
  have hz : ∀ b ∈ range (N + 1), ∀ e ∈ range (N + 1), b ≤ Kx → e ≤ E → Transport.nrm μ (fun ω => D3 ω b e) ≤ ξ₃ := by
    intro b hb e he hbK heE
    have hb' : b ≤ N := by rw [Finset.mem_range] at hb; omega
    have he' : e ≤ N := by rw [Finset.mem_range] at he; omega
    refine vaWn_le_of_sq _ hξ₃.le ?_
    have hτ2 : 0 < τ / 2 := by positivity
    refine hintz μ hμ N (fun ω a => ((M ω * u ω * cc ω a b e : ℝ) : ℂ)) (B₃ * (2 / τ) ^ (b + e))
      ξ₃ (by positivity) hξ₃ ?_ Kz (h3 b hbK e heE)
    intro ζ hζ
    -- pathwise bound
    have hpath : ∀ ω, μ ω * ‖∑ a ∈ range (N + 1), ζ ^ a * ((M ω * u ω * cc ω a b e : ℝ) : ℂ)‖ ^ 2 ≤
        μ ω * (G ω * (2 / τ) ^ (b + e)) ^ 2 := by
      intro ω
      by_cases hμ0 : μ ω = 0
      · rw [hμ0, zero_mul, zero_mul]
      rcases hM ω with hM0 | hM1
      · simp only [hM0, zero_mul, Complex.ofReal_zero, mul_zero, Finset.sum_const_zero, norm_zero]
        rw [zero_pow two_ne_zero, mul_zero]
        exact mul_nonneg (hμ ω) (sq_nonneg _)
      refine mul_le_mul_of_nonneg_left ?_ (hμ ω)
      have hc2 := va_cauchy2 N (fun b e => (u ω : ℂ) * ∑ a ∈ range (N + 1), ((cc ω a b e : ℝ) : ℂ) * ζ ^ a)
        hτ2 (G := G ω) ?_ hb' he'
      · have e1 : ∑ a ∈ range (N + 1), ζ ^ a * ((M ω * u ω * cc ω a b e : ℝ) : ℂ) =
            (u ω : ℂ) * ∑ a ∈ range (N + 1), ((cc ω a b e : ℝ) : ℂ) * ζ ^ a := by
          rw [hM1, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          push_cast
          ring
        rw [e1]
        have e2 : G ω / (τ / 2) ^ e / (τ / 2) ^ b = G ω * (2 / τ) ^ (b + e) := by
          rw [div_div, ← pow_add, div_eq_mul_inv, ← inv_pow, inv_div, add_comm e b]
        rw [e2] at hc2
        exact pow_le_pow_left₀ (norm_nonneg _) hc2 2
      · intro x y hx hy
        obtain ⟨r0, hr0, hr1, hζr⟩ := hζ
        have hle := hV6 ω hμ0 (by rw [hM1]; norm_num) ζ x y ⟨r0, hr0, hr1, by linarith⟩
          (by rw [hx]; linarith) (by rw [hy]; linarith)
        refine le_trans (le_of_eq ?_) hle
        rw [mul_vaCev_eq]
        refine congrArg norm (Finset.sum_congr rfl fun e _ => ?_)
        congr 1
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
    refine le_trans (Finset.sum_le_sum fun ω _ => hpath ω) ?_
    have e3 : ∑ ω, μ ω * (G ω * (2 / τ) ^ (b + e)) ^ 2 =
        ((2 / τ) ^ (b + e)) ^ 2 * ∑ ω, μ ω * G ω ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => by ring
    rw [e3, mul_pow, mul_comm (B₃ ^ 2)]
    exact mul_le_mul_of_nonneg_left hG (sq_nonneg _)
  have hT3b : Transport.nrm μ T3 ≤ ((E : ℝ) + 1) * ((Kx : ℝ) + 1) * ξ₃ := by
    have hin : ∀ e ∈ range (N + 1), e ≤ E →
        Transport.nrm μ (fun ω => ∑ b ∈ range (N + 1), (lamx Kx b : ℂ) * D3 ω b e) ≤ ((Kx : ℝ) + 1) * ξ₃ := by
      intro e he heE
      refine le_trans (vaWn_sum_le hμ (range (N + 1)) _) (le_trans ?_ (va_sum_ite_le_mul N Kx hξ₃.le))
      refine Finset.sum_le_sum fun b hb => ?_
      rw [vaWn_const_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hlx Kx b).1]
      split_ifs with hbK
      · calc lamx Kx b * Transport.nrm μ (fun ω => D3 ω b e) ≤ 1 * ξ₃ :=
              mul_le_mul (hlx Kx b).2 (hz b hb e he hbK heE) (vaWn_nonneg _ _) zero_le_one
          _ = ξ₃ := one_mul _
      · rw [hlx0 Kx b (by omega), zero_mul]
    refine le_trans (vaWn_sum_le hμ (range (N + 1)) _) ?_
    calc ∑ e ∈ range (N + 1), Transport.nrm μ (fun ω => if e ≤ E then ∑ b ∈ range (N + 1), (lamx Kx b : ℂ) * D3 ω b e else 0)
        ≤ ∑ e ∈ range (N + 1), (if e ≤ E then ((Kx : ℝ) + 1) * ξ₃ else 0) := by
          refine Finset.sum_le_sum fun e he => ?_
          rw [vaWn_ite]
          split_ifs with heE
          · exact hin e he heE
          · exact le_rfl
      _ ≤ ((E : ℝ) + 1) * (((Kx : ℝ) + 1) * ξ₃) := va_sum_ite_le_mul N E (by positivity)
      _ = _ := by ring
  -- assembly
  calc Transport.nrm μ (fun ω => (M ω : ℂ) * (T1 ω + T2 ω) + T3 ω)
      ≤ Transport.nrm μ (fun ω => (M ω : ℂ) * (T1 ω + T2 ω)) + Transport.nrm μ T3 := vaWn_add_le hμ _ _
    _ ≤ Transport.nrm μ (fun ω => T1 ω + T2 ω) + Transport.nrm μ T3 := by
        gcongr
        exact vaWn_mul_le hμ M hMabs _
    _ ≤ Transport.nrm μ T1 + Transport.nrm μ T2 + Transport.nrm μ T3 := by
        gcongr
        exact vaWn_add_le hμ _ _
    _ ≤ _ := by linarith

end Abstract

section Consts

/-- `log (max 1 X) ≤ A` when `X ≤ e^A` and `A ≥ 0`. -/
theorem va_log_max_le {X A : ℝ} (hA : 0 ≤ A) (hX : X ≤ Real.exp A) : Real.log (max 1 X) ≤ A := by
  have h1 : max 1 X ≤ Real.exp A := max_le (Real.one_le_exp hA) hX
  calc Real.log (max 1 X) ≤ Real.log (Real.exp A) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) h1
    _ = A := Real.log_exp A

/-- `x^k ≤ e^{K |log x|}` for `x > 0` and `k ≤ K`. -/
theorem va_pow_le_exp_abs_log {x : ℝ} (hx : 0 < x) {k : ℕ} {K : ℝ} (hk : (k : ℝ) ≤ K) :
    x ^ k ≤ Real.exp (K * |Real.log x|) := by
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hx]
  apply Real.exp_le_exp.2
  calc Real.log x * k ≤ |Real.log x| * k :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg k)
    _ ≤ |Real.log x| * K := mul_le_mul_of_nonneg_left hk (abs_nonneg _)
    _ = K * |Real.log x| := mul_comm _ _

/-- `k + 1 ≤ e^K` for `k ≤ K`. -/
theorem va_succ_le_exp {k : ℕ} {K : ℝ} (hk : (k : ℝ) ≤ K) : (k : ℝ) + 1 ≤ Real.exp K :=
  (Real.add_one_le_exp (k : ℝ)).trans (Real.exp_le_exp.2 hk)

/-- `4 ≤ e^{2L}` for `L ≥ 1`. -/
theorem va_four_le_exp {L : ℝ} (hL : 1 ≤ L) : (4 : ℝ) ≤ Real.exp (2 * L) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  calc (4 : ℝ) = 2 * 2 := by norm_num
    _ ≤ Real.exp 1 * Real.exp 1 := mul_le_mul h2 h2 (by norm_num) (by positivity)
    _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
    _ ≤ Real.exp (2 * L) := Real.exp_le_exp.2 (by linarith)

/-- The w-disk tail: `Σ_{E < e ≤ N} B (1+c)^{-e} ≤ B (1+c)^{-E} / c`. -/
theorem va_geom_tail_le {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B) (N E : ℕ) :
    ∑ e ∈ range (N + 1), (if E < e then B / (1 + c) ^ e else 0) ≤ B / (1 + c) ^ E / c := by
  have hc1 : (0 : ℝ) < 1 + c := by linarith
  set q : ℝ := (1 + c)⁻¹ with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  rw [← Finset.sum_filter]
  have hfilt : (range (N + 1)).filter (fun e => E < e) = Finset.Ico (E + 1) (N + 1) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hfilt]
  have e1 : ∀ e : ℕ, B / (1 + c) ^ e = B * q ^ e := fun e => by rw [hq, inv_pow, div_eq_mul_inv]
  simp_rw [e1]
  rw [← Finset.mul_sum]
  have hqpos : 0 < q := by positivity
  calc B * ∑ i ∈ Finset.Ico (E + 1) (N + 1), q ^ i ≤ B * (q ^ (E + 1) / (1 - q)) :=
        mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hq0 hq1) hB
    _ = B * q ^ E / c := by
        have h1q : 1 - q = c * q := by
          rw [hq]
          field_simp
          ring
        rw [h1q, pow_succ]
        field_simp

/-- **The orders `E, K_x, K_ζ = O(L)`** (V4 F2: "δ, then R, m, ε, τ, then (b,r) of U, then C_T, then
C_d"): given the interpolation constants, the rate `C₁` of `B₁ ≤ e^{|C₁| L}` and the rate `A₃` of
`B₃ ≤ e^{A₃ L}`, one `C_d` works for every `L ≥ 1` and `s` with `e^{-L} ≤ s/2`: the w-disk tail is
at most `s/4`, the two order conditions of `asm_abstract` hold with `ξ₂ = s/(4(E+1))`,
`ξ₃ = s/(4(E+1)(K_x+1))`, and `K_ζ + K_x + E ≤ ⌊C_d L⌋`. -/
theorem asm_consts (c τ K₀x K₀z C₁ A₃ : ℝ) (hc : 0 < c) (hτ : 0 < τ) (hK₀x : 0 < K₀x)
    (hK₀z : 0 < K₀z) (hA₃ : 0 ≤ A₃) :
    ∃ Cd : ℝ, 0 ≤ Cd ∧ ∀ (L s B₁ B₃ : ℝ), 1 ≤ L → 0 < s → Real.exp (-L) ≤ s / 2 →
      0 ≤ B₁ → B₁ ≤ Real.exp (|C₁| * L) → 0 ≤ B₃ → B₃ ≤ Real.exp (A₃ * L) →
      ∃ E Kx Kz : ℕ, Kz + Kx + E ≤ ⌊Cd * L⌋₊ ∧
        (∀ N : ℕ, ∑ e ∈ range (N + 1), (if E < e then B₁ / (1 + c) ^ e else 0) ≤ s / 4) ∧
        (∀ e ≤ E, K₀x * (1 + Real.log (max 1 (B₁ / c ^ e / (s / (4 * ((E : ℝ) + 1)))))) ≤ Kx) ∧
        (∀ b ≤ Kx, ∀ e ≤ E, K₀z * (1 + Real.log (max 1 (B₃ * (2 / τ) ^ (b + e) /
          (s / (4 * ((E : ℝ) + 1) * ((Kx : ℝ) + 1)))))) ≤ Kz) := by
  have hlc : 0 < Real.log (1 + c) := Real.log_pos (by linarith)
  have hc0 : c ≠ 0 := hc.ne'
  obtain ⟨CE, hCE⟩ : ∃ CE : ℝ, CE = (|Real.log (2 / c)| + |C₁| + 1) / Real.log (1 + c) :=
    ⟨_, rfl⟩
  have hCE0 : 0 ≤ CE := by rw [hCE]; positivity
  have hCEl : CE * Real.log (1 + c) = |Real.log (2 / c)| + |C₁| + 1 := by
    rw [hCE]; field_simp
  obtain ⟨Ax, hAx⟩ : ∃ Ax : ℝ, Ax = |C₁| + (CE + 1) * (|Real.log c| + 1) + 3 := ⟨_, rfl⟩
  have hAx0 : 0 ≤ Ax := by rw [hAx]; positivity
  obtain ⟨CKx, hCKx⟩ : ∃ CKx : ℝ, CKx = K₀x * (1 + Ax) + 1 := ⟨_, rfl⟩
  have hCKx0 : 0 ≤ CKx := by rw [hCKx]; positivity
  obtain ⟨Az, hAz⟩ : ∃ Az : ℝ, Az = A₃ + (CKx + CE + 1) * (|Real.log (2 / τ)| + 1) + 3 :=
    ⟨_, rfl⟩
  have hAz0 : 0 ≤ Az := by rw [hAz]; positivity
  obtain ⟨CKz, hCKz⟩ : ∃ CKz : ℝ, CKz = K₀z * (1 + Az) + 1 := ⟨_, rfl⟩
  have hCKz0 : 0 ≤ CKz := by rw [hCKz]; positivity
  refine ⟨CKz + CKx + CE + 1, by positivity, ?_⟩
  intro L s B₁ B₃ hL hs hLs hB₁0 hB₁ hB₃0 hB₃
  have hL0 : 0 ≤ L := by linarith
  have hs0 : s ≠ 0 := hs.ne'
  have hsinv : s⁻¹ ≤ Real.exp L := by
    rw [inv_le_comm₀ hs (Real.exp_pos L), ← Real.exp_neg]
    linarith
  -- the three orders
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = ⌈CE * L⌉₊ := ⟨_, rfl⟩
  have hE1 : (E : ℝ) ≤ (CE + 1) * L := by
    have h := Nat.ceil_lt_add_one (mul_nonneg hCE0 hL0)
    rw [← hE] at h
    have : (CE + 1) * L = CE * L + L := by ring
    linarith
  have hE2 : CE * L ≤ E := by rw [hE]; exact Nat.le_ceil _
  obtain ⟨Kx, hKx⟩ : ∃ Kx : ℕ, Kx = ⌈K₀x * (1 + Ax * L)⌉₊ := ⟨_, rfl⟩
  have hKx1 : (Kx : ℝ) ≤ CKx * L := by
    have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ K₀x * (1 + Ax * L))
    rw [← hKx] at h
    have h1 : K₀x ≤ K₀x * L := le_mul_of_one_le_right hK₀x.le hL
    have e1 : K₀x * (1 + Ax * L) = K₀x + K₀x * Ax * L := by ring
    have e2 : CKx * L = K₀x * L + K₀x * Ax * L + L := by rw [hCKx]; ring
    linarith
  have hKx2 : K₀x * (1 + Ax * L) ≤ Kx := by rw [hKx]; exact Nat.le_ceil _
  obtain ⟨Kz, hKz⟩ : ∃ Kz : ℕ, Kz = ⌈K₀z * (1 + Az * L)⌉₊ := ⟨_, rfl⟩
  have hKz1 : (Kz : ℝ) ≤ CKz * L := by
    have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ K₀z * (1 + Az * L))
    rw [← hKz] at h
    have h1 : K₀z ≤ K₀z * L := le_mul_of_one_le_right hK₀z.le hL
    have e1 : K₀z * (1 + Az * L) = K₀z + K₀z * Az * L := by ring
    have e2 : CKz * L = K₀z * L + K₀z * Az * L + L := by rw [hCKz]; ring
    linarith
  have hKz2 : K₀z * (1 + Az * L) ≤ Kz := by rw [hKz]; exact Nat.le_ceil _
  refine ⟨E, Kx, Kz, ?_, ?_, ?_, ?_⟩
  · apply Nat.le_floor
    push_cast
    have : (CKz + CKx + CE + 1) * L = CKz * L + CKx * L + (CE + 1) * L := by ring
    linarith
  · intro N
    refine (va_geom_tail_le hc hB₁0 N E).trans ?_
    have hpow : (2 / c) * Real.exp ((|C₁| + 1) * L) ≤ (1 + c) ^ E := by
      have hpE : Real.exp ((E : ℝ) * Real.log (1 + c)) = (1 + c) ^ E := by
        rw [← Real.log_pow, Real.exp_log (by positivity)]
      rw [← hpE, ← Real.exp_log (by positivity : (0 : ℝ) < 2 / c), ← Real.exp_add]
      apply Real.exp_le_exp.2
      have h1 : Real.log (2 / c) ≤ |Real.log (2 / c)| * L :=
        (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hL)
      have h2 : CE * L * Real.log (1 + c) ≤ (E : ℝ) * Real.log (1 + c) :=
        mul_le_mul_of_nonneg_right hE2 hlc.le
      have h3 : CE * L * Real.log (1 + c) = |Real.log (2 / c)| * L + |C₁| * L + L := by
        rw [mul_right_comm, hCEl]; ring
      have h4 : (|C₁| + 1) * L = |C₁| * L + L := by ring
      linarith
    have hsL : 1 ≤ s / 2 * Real.exp L := by
      have h1 : Real.exp (-L) * Real.exp L = 1 := by rw [← Real.exp_add]; simp
      have := mul_le_mul_of_nonneg_right hLs (Real.exp_pos L).le
      rw [h1] at this
      exact this
    rw [div_div, div_le_iff₀ (by positivity)]
    calc B₁ ≤ Real.exp (|C₁| * L) := hB₁
      _ ≤ s / 2 * Real.exp L * Real.exp (|C₁| * L) :=
          le_mul_of_one_le_left (Real.exp_pos _).le hsL
      _ = s / 4 * (c * ((2 / c) * Real.exp ((|C₁| + 1) * L))) := by
          have : Real.exp ((|C₁| + 1) * L) = Real.exp L * Real.exp (|C₁| * L) := by
            rw [← Real.exp_add]; ring_nf
          rw [this]
          field_simp
          ring
      _ ≤ s / 4 * ((1 + c) ^ E * c) := by
          rw [mul_comm ((1 + c) ^ E) c]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hc.le) (by positivity)
  · intro e he
    refine le_trans ?_ hKx2
    refine mul_le_mul_of_nonneg_left ?_ hK₀x.le
    have heE : (e : ℝ) ≤ (CE + 1) * L := (Nat.cast_le.2 he).trans hE1
    have hX : B₁ / c ^ e / (s / (4 * ((E : ℝ) + 1))) ≤ Real.exp (Ax * L) := by
      have e1 : B₁ / c ^ e / (s / (4 * ((E : ℝ) + 1))) =
          B₁ * c⁻¹ ^ e * (4 * ((E : ℝ) + 1)) * s⁻¹ := by
        rw [inv_pow]
        field_simp
      rw [e1]
      have hc2 : c⁻¹ ^ e ≤ Real.exp ((CE + 1) * L * |Real.log c⁻¹|) :=
        va_pow_le_exp_abs_log (by positivity) heE
      have hE' : (E : ℝ) + 1 ≤ Real.exp ((CE + 1) * L) := va_succ_le_exp hE1
      calc B₁ * c⁻¹ ^ e * (4 * ((E : ℝ) + 1)) * s⁻¹
          ≤ Real.exp (|C₁| * L) * Real.exp ((CE + 1) * L * |Real.log c⁻¹|) *
              (Real.exp (2 * L) * Real.exp ((CE + 1) * L)) * Real.exp L :=
            mul_le_mul (mul_le_mul (mul_le_mul hB₁ hc2 (by positivity) (by positivity))
              (mul_le_mul (va_four_le_exp hL) hE' (by positivity) (by positivity))
              (by positivity) (by positivity)) hsinv (by positivity) (by positivity)
        _ = Real.exp (Ax * L) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
            congr 1
            rw [Real.log_inv, abs_neg, hAx]
            ring
    have := va_log_max_le (mul_nonneg hAx0 hL0) hX
    linarith
  · intro b hb e he
    refine le_trans ?_ hKz2
    refine mul_le_mul_of_nonneg_left ?_ hK₀z.le
    have hbe : ((b + e : ℕ) : ℝ) ≤ (CKx + CE + 1) * L := by
      push_cast
      have h1 : (b : ℝ) ≤ Kx := Nat.cast_le.2 hb
      have h2 : (e : ℝ) ≤ E := Nat.cast_le.2 he
      have : (CKx + CE + 1) * L = CKx * L + (CE + 1) * L := by ring
      linarith
    have hY : B₃ * (2 / τ) ^ (b + e) / (s / (4 * ((E : ℝ) + 1) * ((Kx : ℝ) + 1))) ≤
        Real.exp (Az * L) := by
      have e1 : B₃ * (2 / τ) ^ (b + e) / (s / (4 * ((E : ℝ) + 1) * ((Kx : ℝ) + 1))) =
          B₃ * (2 / τ) ^ (b + e) * (4 * ((E : ℝ) + 1) * ((Kx : ℝ) + 1)) * s⁻¹ := by
        field_simp
      rw [e1]
      have hτ2 : (2 / τ) ^ (b + e) ≤ Real.exp ((CKx + CE + 1) * L * |Real.log (2 / τ)|) :=
        va_pow_le_exp_abs_log (by positivity) hbe
      have hE' : (E : ℝ) + 1 ≤ Real.exp ((CE + 1) * L) := va_succ_le_exp hE1
      have hK' : (Kx : ℝ) + 1 ≤ Real.exp (CKx * L) := va_succ_le_exp hKx1
      calc B₃ * (2 / τ) ^ (b + e) * (4 * ((E : ℝ) + 1) * ((Kx : ℝ) + 1)) * s⁻¹
          ≤ Real.exp (A₃ * L) * Real.exp ((CKx + CE + 1) * L * |Real.log (2 / τ)|) *
              (Real.exp (2 * L) * Real.exp ((CE + 1) * L) * Real.exp (CKx * L)) * Real.exp L :=
            mul_le_mul (mul_le_mul (mul_le_mul hB₃ hτ2 (by positivity) (by positivity))
              (mul_le_mul (mul_le_mul (va_four_le_exp hL) hE' (by positivity) (by positivity)) hK'
                (by positivity) (by positivity))
              (by positivity) (by positivity)) hsinv (by positivity) (by positivity)
        _ = Real.exp (Az * L) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
            congr 1
            rw [hAz]
            ring
    have := va_log_max_le (mul_nonneg hAz0 hL0) hY
    linarith

end Consts

end CritFPTAS.AH
