import CritFPTAS.AHProduct
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# APPROXHYP node R8 (FCOEF): coefficient extraction by finite Fourier averages on circles

Design: `formalization/reports/APPROXHYP-design.md` §1.4 F9, §2.3 R8, §1.2 S4.

Sources:

* `proof/readout.md:7`: "Keep the three original variables on circles of a sufficiently small
  common radius `t₀ > 0`. Keep the additive cost variable on the unit circle."
* `proof/readout.md:116`: "All coefficient operations in `u, z` can be finite Fourier averages on
  the above circles before any approximation of products. Each local polynomial may be restricted to
  its relevant nonnegative degrees. The degree of the finite product is at most polynomial in
  `n, e^H` … This permits errors `exp(-D₀L)` … at these circle points. This order of operations
  does not perform coefficient extraction on nonanalytic functions."
* V3 §3.6: "Averaging over `N`-th roots of unity with `N >` degree gives the coefficient exactly.
  The number of points is a hidden-mixture parameter and does **not** enter the gauge; only
  `t₀^{-|k|} = e^{O(L)}` … do."

## Definitions

* `circPt N k = e^{2πik/N}`; `gridPt r k = (r_i e^{2πi k_i/N})_i`, the points of the product of the
  circles of radii `|r_i|` (a grid of `N^m` points; `r_i ∈ ℂ` so that any phase is allowed).
* `fourierCoef N r β F = N^{-m} ∑_k (∏_i z_{k,i}^{-β_i}) F(z_k)` with `z_k = gridPt r k`: the
  complex weights `r^{-β} e^{-2πi⟨k,β⟩/N}/N^m` of the design (§2.3 R8).

## Statements (frozen)

* `fourierCoef_poly` — exactness: for an `E`-valued polynomial of degree `≤ D` in each of `m`
  variables and `N > D`, `fourierCoef` returns its `β`-coefficient (`E` any complex vector space:
  values on histories, path functions, …).
* `fourierCoef_weight` — gauge bookkeeping: the total absolute weight is `∏_i |r_i|^{-β_i}`,
  independent of `N` (V3 §3.6: the number of points does not enter the gauge).
* `inPathGauge_fourierCoef` — the coefficient of a family of complex path functions of path gauge
  `G` at every grid point has path gauge `G ∏_i |r_i|^{-β_i}` (R3/`InPathGauge.re` then gives the
  real part, `AHProduct`).

Reused: `AH.InPathGauge` and its closure (`AHProduct.lean`).
-/

namespace CritFPTAS.AH

open Finset

/-- The `N`-th root of unity `e^{2πik/N}`. -/
noncomputable def circPt (N k : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * k / N)

/-- The grid point `(r_i e^{2πi k_i/N})_i` on the product of circles of radii `|r_i|`. -/
noncomputable def gridPt {m N : ℕ} (r : Fin m → ℂ) (k : Fin m → Fin N) : Fin m → ℂ :=
  fun i => r i * circPt N (k i)

/-- **Finite Fourier coefficient** (`proof/readout.md:116`): `N^{-m} ∑_k z_k^{-β} F(z_k)` over the
grid points `z_k = gridPt r k`. -/
noncomputable def fourierCoef {E : Type*} [AddCommGroup E] [Module ℂ E] {m : ℕ} (N : ℕ)
    (r : Fin m → ℂ) (β : Fin m → ℕ) (F : (Fin m → ℂ) → E) : E :=
  ((N : ℂ) ^ m)⁻¹ • ∑ k : Fin m → Fin N, (∏ i, (gridPt r k i)⁻¹ ^ β i) • F (gridPt r k)

/-! ### Helpers (proved, not frozen) -/

theorem circPt_eq_pow {N : ℕ} (hN : N ≠ 0) (j : ℕ) :
    circPt N j = Complex.exp (2 * Real.pi * Complex.I / N) ^ j := by
  rw [circPt, ← Complex.exp_nat_mul]
  congr 1
  field_simp

theorem norm_circPt (N j : ℕ) : ‖circPt N j‖ = 1 := by
  rw [circPt]
  have e : (2 * Real.pi * Complex.I * j / N : ℂ) = ((2 * Real.pi * j / N : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e, Complex.norm_exp_ofReal_mul_I]

/-- **Orthogonality on one circle**: for `r ≠ 0` and `a, b < N`,
`∑_j (r ω^j)^{-b} (r ω^j)^a = N · 1{a = b}`. -/
theorem sum_circ_inv_pow_mul_pow {N : ℕ} (r : ℂ) (hr : r ≠ 0) {a b : ℕ} (ha : a < N) (hb : b < N) :
    ∑ j : Fin N, (r * circPt N j)⁻¹ ^ b * (r * circPt N j) ^ a = if a = b then (N : ℂ) else 0 := by
  have hN0 : N ≠ 0 := by omega
  set ω := Complex.exp (2 * Real.pi * Complex.I / N) with hω
  have hprim : IsPrimitiveRoot ω N := Complex.isPrimitiveRoot_exp N hN0
  have hω0 : ω ≠ 0 := hprim.ne_zero hN0
  set n : ℤ := (a : ℤ) - b with hn
  have hterm : ∀ j : ℕ, (r * circPt N j)⁻¹ ^ b * (r * circPt N j) ^ a = r ^ n * (ω ^ n) ^ j := by
    intro j
    have hz : r * circPt N j ≠ 0 := by
      rw [circPt_eq_pow hN0]; exact mul_ne_zero hr (pow_ne_zero _ hω0)
    rw [inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hz, circPt_eq_pow hN0,
      mul_zpow, ← zpow_natCast ω j, ← zpow_mul, ← zpow_natCast (ω ^ n) j, ← zpow_mul, hn]
    congr 1
    · ring_nf
    · ring_nf
  rw [Fin.sum_univ_eq_sum_range (fun j => (r * circPt N j)⁻¹ ^ b * (r * circPt N j) ^ a) N]
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  by_cases hab : a = b
  · rw [if_pos hab]
    have hn0 : n = 0 := by rw [hn, hab]; ring
    simp [hn0]
  · rw [if_neg hab]
    have hne : ω ^ n ≠ 1 := by
      rw [Ne, hprim.zpow_eq_one_iff_dvd]
      intro hdvd
      have : n = 0 := by
        rcases hdvd with ⟨c, hc⟩
        have h1 : |n| < N := by rw [hn, abs_lt]; constructor <;> omega
        rw [hc] at h1
        rcases eq_or_ne c 0 with h0 | h0
        · rw [hc, h0, mul_zero]
        · exfalso
          rw [abs_mul] at h1
          have : (1 : ℤ) ≤ |c| := Int.one_le_abs h0
          have hN' : (0 : ℤ) ≤ |(N : ℤ)| := abs_nonneg _
          rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ N)] at h1
          nlinarith
      exact hab (by omega)
    have h1 : (ω ^ n) ^ N = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hprim.pow_eq_one,
        one_zpow]
    rw [geom_sum_eq hne, h1, sub_self, zero_div, mul_zero]

/-- **R8: exact coefficient extraction** (`proof/readout.md:116`; V3 §3.6, "Averaging over `N`-th
roots of unity with `N >` degree gives the coefficient exactly"): for nonzero radii `r_i` and
`N > D`, the finite Fourier coefficient of the polynomial `∑_α z^α c_α` (degree `≤ D` in each
variable, coefficients in any complex vector space) at the multi-index `β` is `c_β`. -/
theorem fourierCoef_poly {E : Type*} [AddCommGroup E] [Module ℂ E] {m D N : ℕ} (hN : D < N)
    (r : Fin m → ℂ) (hr : ∀ i, r i ≠ 0) (c : (Fin m → Fin (D + 1)) → E) (β : Fin m → Fin (D + 1)) :
    fourierCoef N r (fun i => (β i : ℕ))
        (fun z => ∑ α : Fin m → Fin (D + 1), (∏ i, z i ^ (α i : ℕ)) • c α) = c β := by
  classical
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have key : ∀ α : Fin m → Fin (D + 1),
      ∑ k : Fin m → Fin N, (∏ i, (gridPt r k i)⁻¹ ^ (β i : ℕ)) * ∏ i, gridPt r k i ^ (α i : ℕ) =
        if α = β then (N : ℂ) ^ m else 0 := by
    intro α
    simp_rw [← Finset.prod_mul_distrib]
    simp only [gridPt]
    rw [← Fintype.prod_sum (fun i (j : Fin N) =>
      (r i * circPt N j)⁻¹ ^ (β i : ℕ) * (r i * circPt N j) ^ (α i : ℕ))]
    have e : ∀ i, ∑ j : Fin N, (r i * circPt N j)⁻¹ ^ (β i : ℕ) * (r i * circPt N j) ^ (α i : ℕ) =
        if α i = β i then (N : ℂ) else 0 := by
      intro i
      rw [sum_circ_inv_pow_mul_pow (r i) (hr i) (by omega) (by omega)]
      simp only [Fin.val_inj]
    simp_rw [e]
    by_cases hab : α = β
    · rw [if_pos hab]
      simp [hab]
    · rw [if_neg hab]
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hab
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  have e2 : ∀ α : Fin m → Fin (D + 1), ∑ k : Fin m → Fin N, (((N : ℂ) ^ m)⁻¹ *
      ((∏ i, (gridPt r k i)⁻¹ ^ (β i : ℕ)) * ∏ i, gridPt r k i ^ (α i : ℕ))) •
        c α = if α = β then c α else 0 := by
    intro α
    rw [← Finset.sum_smul, ← Finset.mul_sum, key α]
    split_ifs
    · rw [inv_mul_cancel₀ (pow_ne_zero _ hN0), one_smul]
    · rw [mul_zero, zero_smul]
  unfold fourierCoef
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [e2]
  rw [Finset.sum_ite_eq' Finset.univ β]
  simp

/-- **R8: the weights of the extraction** (V3 §3.6, "only `t₀^{-|k|} = e^{O(L)}` … do"): for
`N ≥ 1`, the absolute weights of `fourierCoef` sum to `∏_i |r_i|^{-β_i}`, independently of `N`. -/
theorem fourierCoef_weight {m N : ℕ} (hN : 0 < N) (r : Fin m → ℂ) (β : Fin m → ℕ) :
    ‖((N : ℂ) ^ m)⁻¹‖ * ∑ k : Fin m → Fin N, ‖∏ i, (gridPt r k i)⁻¹ ^ β i‖ =
      ∏ i, ‖r i‖⁻¹ ^ β i := by
  have hterm : ∀ k : Fin m → Fin N, ‖∏ i, (gridPt r k i)⁻¹ ^ β i‖ = ∏ i, ‖r i‖⁻¹ ^ β i := by
    intro k
    rw [norm_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [norm_pow, norm_inv, gridPt, norm_mul, norm_circPt, mul_one]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, norm_inv, norm_pow, Complex.norm_natCast, ← mul_assoc]
  have hN0 : (N : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by exact_mod_cast hN.ne')
  push_cast
  rw [inv_mul_cancel₀ hN0, one_mul]

/-- **R8: gauge bookkeeping on paths** (design §2.3 R8 with R3): if a family of complex path
functions has path gauge `G` at every grid point, its finite Fourier coefficient at `β` has path
gauge `G ∏_i |r_i|^{-β_i}` (the coefficient is a complex mixture of these path functions). -/
theorem inPathGauge_fourierCoef {V : Type*} [DecidableEq V] {d : ℕ} {P : DirectedProblem V d}
    {𝔗 : PublicTable V d} {m N : ℕ} (hN : 0 < N) (r : Fin m → ℂ) (β : Fin m → ℕ) {G : ℝ}
    (X : (Fin m → ℂ) → PathFn V d 𝔗.k ℂ)
    (hX : ∀ k : Fin m → Fin N, InPathGauge ℂ P 𝔗 G (X (gridPt r k))) :
    InPathGauge ℂ P 𝔗 (G * ∏ i, ‖r i‖⁻¹ ^ β i)
      (fun t w D => fourierCoef N r β (fun z => X z t w D)) := by
  classical
  set a : (Fin m → Fin N) → ℂ := fun k => ((N : ℂ) ^ m)⁻¹ * ∏ i, (gridPt r k i)⁻¹ ^ β i with ha
  have hsum : ∀ s : Finset (Fin m → Fin N), InPathGauge ℂ P 𝔗 ((∑ k ∈ s, ‖a k‖) * G)
      (fun t w D => ∑ k ∈ s, a k * X (gridPt r k) t w D) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using inPathGauge_zero (𝕜 := ℂ) P 𝔗
    | insert k s hk ih =>
      have h1 := (hX k).smul (a k)
      have h2 := h1.add ih
      refine (h2.congr fun t w D => ?_).mono (le_of_eq ?_)
      · rw [Finset.sum_insert hk]
      · rw [Finset.sum_insert hk, add_mul]
  have h := hsum Finset.univ
  have hw : (∑ k, ‖a k‖) = ∏ i, ‖r i‖⁻¹ ^ β i := by
    rw [← fourierCoef_weight hN r β, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ha, norm_mul]
  rw [hw, mul_comm] at h
  refine h.congr fun t w D => ?_
  unfold fourierCoef
  rw [smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_eq_mul, ha, mul_assoc]

end CritFPTAS.AH
