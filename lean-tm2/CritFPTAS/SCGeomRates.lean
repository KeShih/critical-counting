import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Exponential

/-!
# Probe 2, track LAYOUT, part 3: the rate `c₁` of (G7) is a function of `γ` only (`Probe2LAYOUTRates`)

**SC-GEOMETRY port (obligation `scgeom`, 2026-12-23).** Verbatim port of the probe-2 module
`Probe2LAYOUTRates.lean` (sha256 `c151c24c4ac86183370af8d61d08e3da17a8c2f94602811eeb0ebd57f21bc774`), proofs unchanged; namespace
`CritFPTAS.Probe2Layout` → `CritFPTAS.SCGeom`. This is the frozen lemma **C1G7** of the CORRECTED-DAG
SC-GEOMETRY row (`G3Steps`, `G7Steps`, `g3_rate`, `g7_rate`, `c1G7_order`; PROBE3-SYNTHESIS §2.6: reuse
`g7_rate` at `c₁ = γ²/256`, the (G3) rate internal). Design log: `formalization/reports/SCGEOM-design.md`.

Probe round 2, track LAYOUT, item (2).  Report: `reports/simplify/probe2/LAYOUT-lean.md`.  Outside
the root; imports Mathlib only.

**Status: FORMAL-COND.**  The hypotheses are the case bounds of the source proof, one field each,
stated with the exponents the source writes.  The constants `C` may depend on all later constants
`θ : Θ`, an arbitrary parameter type: the contact radius `D₀ = D0 θ`, the block sizes and the (G1)
displacement (`∀ θ, ∃ C`).  `D0 θ` also enters the largeness condition `a > D₀+1`:

`G3Steps D0 d γ Q` (`geometry.md:44`, the second bound of (G3)); `Q θ r s` is the normalized
left side `(Σ_i(Σ_j P_ij)² + Σ_j(Σ_i P_ij)²)/Z` at leg lengths `r ≥ s`:
* `rowcol` — "The column sums are at most `C d^{−γr}` by (G1), the row sums at most
  `C d^{−γs}`", times the first bound `C(1+r+s)^C Z` (`geometry.md:38`); valid for every `s ≤ r`
  ("These estimates times the first bound suffice if `s ≥ a`").
* `small` — "For `s<a`, take `a>D₀+1`": the bad receivers ("at most `C(1+r)^C d^{6a} Z` …
  this number times `C d^{−γr}`"), the good receivers ("the remaining row sum is at most
  `C(1+a)d^{−a}`"), and the column part, "multiplied by the first bound".

`G7Steps d γ Q F` (`geometry.md:79`, with (G6) `geometry.md:69–71`); `F θ k A B` is
`Σ_i f(i)²/Z` for a cycle with `k` vertices, attachment length `A` and remaining length `B`:
* `retain` — "Retain just the outgoing pair of `R` … or the pair testing the longer of the two
  legs … Sum all other vertices at bounded cost following the cycle.  The second bound of (G3)
  gives a gain exponential in `A`, since the longer leg has length at least `A/2`": any (G3) bound
  at a rate `c < 1` with constant `C₃` gives `F ≤ C^k (1+C₃) d^{−cA/2}`.  Loops are covered by
  "`f(i) ≤ C d^{−A}`, to be multiplied by its total bound", whose rate is `1 > c/2`;
* `cs` — "A second estimate is (G6) by Cauchy–Schwarz at fixed pivot":
  `F ≤ C^k (1+A+B)^p d^{−γB/2}`;
* `nonneg`.

## Results

* `poly_absorb`: `(1+x)^p ≤ K·d^{ηx}` ("absorb polynomials").
* **`g3_rate`**: `G3Steps` ⇒ `∀ c ∈ (0, γ²/32), ∀ θ, ∃ C, Q θ r s ≤ C d^{−c·max(r,s)}`.  The
  rate depends on `γ` only; `D₀` enters only `C` (the largeness threshold
  `r₀ = 32(D₀+2)/γ` becomes the prefactor `d^{c r₀}`).  The binding case is `s ≥ a`, because `γ ≤ 1`.
* **`g7_rate`**: `G3Steps ∧ G7Steps` ⇒ `∀ c₁ ∈ (0, γ²/128), ∀ θ, ∃ C,
  F θ k A B ≤ C^k d^{−c₁(A+B)}` (`k ≥ 1`).  This is the quantifier order
  `∃ c₁ ∀ (D₀, blocks) ∃ C` of PARAMS-SC row `B.c1G7`.  Uniformity obligation U-20 holds for (G3)/(G7).
* `c1G7_order`: the frozen choice `c₁ = γ²/256` (B), and A's `γ²/512`, are fixed from `γ` alone
  before `D₀`.
-/

namespace CritFPTAS.SCGeom

open Real

/-! ## 0. Exponential absorbs polynomials -/

/-- **`(1+x)^p ≤ K·d^{ηx}`** for `d > 1`, `η > 0`, `x ≥ 0` ("absorb polynomials",
`geometry.md:44`), with `K = p!·e^t/t^p`, `t = η log d`. -/
theorem poly_absorb {d η : ℝ} (hd : 1 < d) (hη : 0 < η) (p : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 0 ≤ x → (1 + x) ^ p ≤ K * d ^ (η * x) := by
  have hd0 : 0 < d := by linarith
  set t := η * Real.log d with ht
  have ht0 : 0 < t := mul_pos hη (Real.log_pos hd)
  refine ⟨(p.factorial : ℝ) * Real.exp t / t ^ p, by positivity, fun x hx => ?_⟩
  have h1 := Real.pow_div_factorial_le_exp (x := t * (1 + x)) (by positivity) p
  have hf : (0 : ℝ) < p.factorial := by exact_mod_cast Nat.factorial_pos p
  rw [div_le_iff₀ hf, mul_pow] at h1
  have hexp : Real.exp (t * (1 + x)) = Real.exp t * d ^ (η * x) := by
    rw [Real.rpow_def_of_pos hd0, ← Real.exp_add]
    congr 1
    rw [ht]; ring
  rw [hexp] at h1
  have htp : 0 < t ^ p := pow_pos ht0 p
  rw [div_mul_eq_mul_div, le_div_iff₀ htp]
  nlinarith [h1]

/-! ## 1. The second bound of (G3) (`geometry.md:44`) -/

/-- **`a = ⌊γr/32⌋`** (`geometry.md:44`). -/
noncomputable def aG3 (γ : ℝ) (r : ℕ) : ℕ := ⌊γ * r / 32⌋₊

/-- **The case bounds of the second bound of (G3)** (named steps; see the module docstring). -/
structure G3Steps {Θ : Type*} (D0 : Θ → ℕ) (d γ : ℝ) (Q : Θ → ℕ → ℕ → ℝ) : Prop where
  /-- `geometry.md:44` "The column sums are at most `C d^{−γr}` by (G1), the row sums at most
  `C d^{−γs}`", times the first bound (`geometry.md:38`). -/
  rowcol : ∀ θ : Θ, ∃ C : ℝ, 0 ≤ C ∧ ∃ p : ℕ, ∀ r s : ℕ, s ≤ r →
    Q θ r s ≤ C * (1 + r) ^ p * (d ^ (-(γ * s)) + d ^ (-(γ * r)))
  /-- `geometry.md:44` "For `s<a`, take `a>D₀+1`": bad receivers `C(1+r)^C d^{6a}` times
  `C d^{−γr}`; good receivers, row sum `C(1+a)d^{−a}`; columns `C d^{−γr}`; times the first
  bound. -/
  small : ∀ θ : Θ, ∃ C : ℝ, 0 ≤ C ∧ ∃ p : ℕ, ∀ r s : ℕ, s ≤ r → s < aG3 γ r →
    D0 θ + 1 < aG3 γ r → Q θ r s ≤ C * (1 + r) ^ p * (d ^ ((6 * aG3 γ r : ℝ) - γ * r) +
      (1 + aG3 γ r) * d ^ (-(aG3 γ r : ℝ)) + d ^ (-(γ * r)))

section
variable {d γ : ℝ}

private lemma rp_le {d x y : ℝ} (hd : 1 < d) (h : x ≤ y) : d ^ x ≤ d ^ y :=
  Real.rpow_le_rpow_of_exponent_le hd.le h

private lemma rp_pos {d : ℝ} (hd : 1 < d) (x : ℝ) : 0 < d ^ x :=
  Real.rpow_pos_of_pos (by linarith) x

private lemma rp_mul {d : ℝ} (hd : 1 < d) (x y : ℝ) : d ^ x * d ^ y = d ^ (x + y) :=
  (Real.rpow_add (by linarith) x y).symm

/-- Case `s ≥ a` of the second bound of (G3): rate `e = γ²/32` from the row sums. -/
private lemma g3_caseA {d γ c e C₁ K₁ q : ℝ} {p₁ r s : ℕ} (hd : 1 < d) (hγ : 0 < γ)
    (hγ1 : γ ≤ 1) (he : e = γ ^ 2 / 32) (hC₁ : 0 ≤ C₁)
    (hpoly : (1 + (r : ℝ)) ^ p₁ ≤ K₁ * d ^ ((e - c) * r))
    (hA : (aG3 γ r : ℝ) ≤ s) (ha2 : γ * r / 32 < (aG3 γ r : ℝ) + 1)
    (hq : q ≤ C₁ * (1 + r) ^ p₁ * (d ^ (-(γ * s)) + d ^ (-(γ * r)))) :
    q ≤ C₁ * K₁ * (d ^ γ + 1) * d ^ (-(c * r)) := by
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hrow : d ^ (-(γ * s)) ≤ d ^ γ * d ^ (-(e * r)) := by
    rw [rp_mul hd]
    apply rp_le hd
    have h1 : γ * (aG3 γ r : ℝ) ≤ γ * s := mul_le_mul_of_nonneg_left hA hγ.le
    have h2 : γ * (γ * r / 32) < γ * ((aG3 γ r : ℝ) + 1) := mul_lt_mul_of_pos_left ha2 hγ
    have h3 : e * r = γ * (γ * r / 32) := by rw [he]; ring
    linarith
  have hcol : d ^ (-(γ * r)) ≤ d ^ (-(e * r)) := by
    apply rp_le hd
    have : e ≤ γ := by rw [he]; nlinarith
    have := mul_le_mul_of_nonneg_right this hr
    linarith
  have hpos : 0 ≤ d ^ (-(e * r)) := (rp_pos hd _).le
  have hdg : 0 ≤ d ^ γ := (rp_pos hd _).le
  have hsum : d ^ (-(γ * s)) + d ^ (-(γ * r)) ≤ (d ^ γ + 1) * d ^ (-(e * r)) := by
    have : (d ^ γ + 1) * d ^ (-(e * r)) = d ^ γ * d ^ (-(e * r)) + d ^ (-(e * r)) := by ring
    linarith
  have hp1 : 0 ≤ (1 + (r : ℝ)) ^ p₁ := by positivity
  have hK : 0 ≤ K₁ * d ^ ((e - c) * r) := le_trans hp1 hpoly
  calc q ≤ C₁ * (1 + r) ^ p₁ * (d ^ (-(γ * s)) + d ^ (-(γ * r))) := hq
    _ ≤ C₁ * (K₁ * d ^ ((e - c) * r)) * ((d ^ γ + 1) * d ^ (-(e * r))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpoly hC₁) hsum
          (add_nonneg (rp_pos hd _).le (rp_pos hd _).le) (mul_nonneg hC₁ hK)
    _ = C₁ * K₁ * (d ^ γ + 1) * (d ^ ((e - c) * r) * d ^ (-(e * r))) := by ring
    _ = C₁ * K₁ * (d ^ γ + 1) * d ^ (-(c * r)) := by rw [rp_mul hd]; congr 2; ring

/-- Case `s < a`, `a > D₀+1`: rates `(26/32)γ` (bad receivers), `γ/32` (good receivers), `γ`. -/
private lemma g3_caseB {d γ c e C₂ K₂ q : ℝ} {p₂ r : ℕ} {a : ℕ} (hd : 1 < d) (hγ : 0 < γ)
    (hγ1 : γ ≤ 1) (he : e = γ ^ 2 / 32) (hC₂ : 0 ≤ C₂)
    (hpoly : (1 + (r : ℝ)) ^ (p₂ + 1) ≤ K₂ * d ^ ((e - c) * r))
    (ha1 : (a : ℝ) ≤ γ * r / 32) (ha2 : γ * r / 32 < (a : ℝ) + 1)
    (hq : q ≤ C₂ * (1 + r) ^ p₂ * (d ^ ((6 * a : ℝ) - γ * r) + (1 + a) * d ^ (-(a : ℝ)) +
      d ^ (-(γ * r)))) :
    q ≤ C₂ * K₂ * (2 + d) * d ^ (-(c * r)) := by
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hgr : 0 ≤ γ * r := mul_nonneg hγ.le hr
  have her : e * r ≤ γ * r / 32 := by
    have : e ≤ γ / 32 := by rw [he]; nlinarith
    have := mul_le_mul_of_nonneg_right this hr
    linarith
  have hbad : d ^ ((6 * a : ℝ) - γ * r) ≤ d ^ (-(e * r)) := rp_le hd (by linarith)
  have h1a : 1 + (a : ℝ) ≤ 1 + r := by
    have : γ * r / 32 ≤ r := by nlinarith
    linarith
  have h2a : d ^ (-(a : ℝ)) ≤ d * d ^ (-(e * r)) := by
    have e1 : d * d ^ (-(e * r)) = d ^ (1 + -(e * r)) := by rw [← rp_mul hd, Real.rpow_one]
    rw [e1]
    exact rp_le hd (by linarith)
  have hgood : (1 + (a : ℝ)) * d ^ (-(a : ℝ)) ≤ (1 + r) * (d * d ^ (-(e * r))) :=
    mul_le_mul h1a h2a (rp_pos hd _).le (by positivity)
  have hcol : d ^ (-(γ * r)) ≤ d ^ (-(e * r)) := rp_le hd (by linarith)
  have hpos : 0 ≤ d ^ (-(e * r)) := (rp_pos hd _).le
  have hd0 : 0 ≤ d := by linarith
  have hsum : d ^ ((6 * a : ℝ) - γ * r) + (1 + a) * d ^ (-(a : ℝ)) + d ^ (-(γ * r)) ≤
      (1 + r) * ((2 + d) * d ^ (-(e * r))) := by
    have h3 : (1 + (r : ℝ)) * (d * d ^ (-(e * r))) + 2 * d ^ (-(e * r)) ≤
        (1 + r) * ((2 + d) * d ^ (-(e * r))) := by
      have : (2 : ℝ) * d ^ (-(e * r)) ≤ (1 + r) * (2 * d ^ (-(e * r))) := by
        have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ 1 + r)
          (by positivity : (0 : ℝ) ≤ 2 * d ^ (-(e * r)))
        linarith
      nlinarith
    linarith
  have hp2 : 0 ≤ (1 + (r : ℝ)) ^ p₂ := by positivity
  have hK : 0 ≤ K₂ * d ^ ((e - c) * r) := le_trans (by positivity) hpoly
  calc q ≤ C₂ * (1 + r) ^ p₂ * (d ^ ((6 * a : ℝ) - γ * r) + (1 + a) * d ^ (-(a : ℝ)) +
        d ^ (-(γ * r))) := hq
    _ ≤ C₂ * (1 + r) ^ p₂ * ((1 + r) * ((2 + d) * d ^ (-(e * r)))) :=
        mul_le_mul_of_nonneg_left hsum (mul_nonneg hC₂ hp2)
    _ = C₂ * (1 + r) ^ (p₂ + 1) * ((2 + d) * d ^ (-(e * r))) := by ring
    _ ≤ C₂ * (K₂ * d ^ ((e - c) * r)) * ((2 + d) * d ^ (-(e * r))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly hC₂)
          (mul_nonneg (by linarith) hpos)
    _ = C₂ * K₂ * (2 + d) * (d ^ ((e - c) * r) * d ^ (-(e * r))) := by ring
    _ = C₂ * K₂ * (2 + d) * d ^ (-(c * r)) := by rw [rp_mul hd]; congr 2; ring

/-- Case `a ≤ D₀+1`: `r ≤ r₀ = 32(D₀+2)/γ`, absorbed in the prefactor `d^{c r₀}`. -/
private lemma g3_caseC {d γ c C₁ q r₀ : ℝ} {p₁ r s : ℕ} (hd : 1 < d) (hγ : 0 < γ) (hc : 0 < c)
    (hC₁ : 0 ≤ C₁) (hrr : (r : ℝ) ≤ r₀)
    (hq : q ≤ C₁ * (1 + r) ^ p₁ * (d ^ (-(γ * s)) + d ^ (-(γ * r)))) :
    q ≤ 2 * C₁ * (1 + r₀) ^ p₁ * d ^ (c * r₀) * d ^ (-(c * r)) := by
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hs1 : d ^ (-(γ * s)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hd.le (neg_nonpos.2 (mul_nonneg hγ.le hs))
  have hr1 : d ^ (-(γ * r)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hd.le (neg_nonpos.2 (mul_nonneg hγ.le hr))
  have hpow : (1 + (r : ℝ)) ^ p₁ ≤ (1 + r₀) ^ p₁ :=
    pow_le_pow_left₀ (by positivity) (by linarith) p₁
  have hpre : (1 : ℝ) ≤ d ^ (c * r₀) * d ^ (-(c * r)) := by
    rw [rp_mul hd]
    have : c * r ≤ c * r₀ := mul_le_mul_of_nonneg_left hrr hc.le
    exact Real.one_le_rpow hd.le (by linarith)
  have hr0 : (0 : ℝ) ≤ r₀ := le_trans hr hrr
  have hsum : d ^ (-(γ * s)) + d ^ (-(γ * r)) ≤ 2 := by linarith
  have hpos : 0 ≤ d ^ (-(γ * s)) + d ^ (-(γ * r)) :=
    add_nonneg (rp_pos hd _).le (rp_pos hd _).le
  have hA : 0 ≤ C₁ * (1 + r₀) ^ p₁ * 2 := by positivity
  calc q ≤ C₁ * (1 + r) ^ p₁ * (d ^ (-(γ * s)) + d ^ (-(γ * r))) := hq
    _ ≤ C₁ * (1 + r₀) ^ p₁ * 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow hC₁) hsum hpos (by positivity)
    _ ≤ C₁ * (1 + r₀) ^ p₁ * 2 * (d ^ (c * r₀) * d ^ (-(c * r))) :=
        le_mul_of_one_le_right hA hpre
    _ = 2 * C₁ * (1 + r₀) ^ p₁ * d ^ (c * r₀) * d ^ (-(c * r)) := by ring

/-- **The rate of the second bound of (G3) depends on `γ` only** (A §3.1, B §5.1):
for every `c < γ²/32` and every value `θ` of the later constants (contact radius `D₀ = D0 θ`,
blocks, displacement) there is a constant `C = C(θ)` with `Q θ r s ≤ C d^{−cr}` for all `r ≥ s`. -/
theorem g3_rate (hd : 1 < d) (hγ : 0 < γ) (hγ1 : γ ≤ 1) {Θ : Type*} {D0 : Θ → ℕ}
    {Q : Θ → ℕ → ℕ → ℝ} (h : G3Steps D0 d γ Q) :
    ∀ c : ℝ, 0 < c → c < γ ^ 2 / 32 → ∀ θ : Θ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ r s : ℕ, s ≤ r → Q θ r s ≤ C * d ^ (-(c * r)) := by
  intro c hc hce θ
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = γ ^ 2 / 32 := ⟨_, rfl⟩
  have hη : 0 < e - c := by rw [he]; linarith
  obtain ⟨C₁, hC₁, p₁, h1⟩ := h.rowcol θ
  obtain ⟨C₂, hC₂, p₂, h2⟩ := h.small θ
  obtain ⟨K₁, hK₁, hK1⟩ := poly_absorb hd hη p₁
  obtain ⟨K₂, hK₂, hK2⟩ := poly_absorb hd hη (p₂ + 1)
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℝ, r₀ = 32 * (D0 θ + 2) / γ := ⟨_, rfl⟩
  have hr₀0 : 0 ≤ r₀ := by rw [hr₀]; positivity
  have hd0 : (0 : ℝ) ≤ d := by linarith
  have hCA : 0 ≤ C₁ * K₁ * (d ^ γ + 1) := by have := rp_pos hd γ; positivity
  have hCB : 0 ≤ C₂ * K₂ * (2 + d) := by positivity
  have hCC : 0 ≤ 2 * C₁ * (1 + r₀) ^ p₁ * d ^ (c * r₀) := by
    have := rp_pos hd (c * r₀); positivity
  refine ⟨C₁ * K₁ * (d ^ γ + 1) + C₂ * K₂ * (2 + d) + 2 * C₁ * (1 + r₀) ^ p₁ * d ^ (c * r₀),
    by positivity, fun r s hsr => ?_⟩
  have hdr : 0 ≤ d ^ (-(c * r)) := (rp_pos hd _).le
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have ha0 : 0 ≤ γ * r / 32 := by positivity
  have ha1 : (aG3 γ r : ℝ) ≤ γ * r / 32 := Nat.floor_le ha0
  have ha2 : γ * r / 32 < (aG3 γ r : ℝ) + 1 := Nat.lt_floor_add_one _
  by_cases hA : aG3 γ r ≤ s
  · have := g3_caseA hd hγ hγ1 he hC₁ (hK1 r hr) (by exact_mod_cast hA) ha2 (h1 r s hsr)
    nlinarith
  · replace hA := not_le.1 hA
    by_cases hB : D0 θ + 1 < aG3 γ r
    · have := g3_caseB hd hγ hγ1 he hC₂ (hK2 r hr) ha1 ha2 (h2 r s hsr hA hB)
      nlinarith
    · replace hB := not_lt.1 hB
      have hrr : (r : ℝ) ≤ r₀ := by
        have h3 : (aG3 γ r : ℝ) ≤ D0 θ + 1 := by exact_mod_cast hB
        rw [hr₀, le_div_iff₀ hγ]
        linarith
      have := g3_caseC hd hγ hc hC₁ hrr (h1 r s hsr)
      nlinarith

end

/-! ## 2. The rate of (G7) (`geometry.md:75–79`) -/

/-- **The steps of the proof of (G7)** (named; see the module docstring). -/
structure G7Steps {Θ : Type*} (d γ : ℝ) (Q : Θ → ℕ → ℕ → ℝ) (F : Θ → ℕ → ℕ → ℕ → ℝ) :
    Prop where
  nonneg : ∀ (θ : Θ) (k A B : ℕ), 0 ≤ F θ k A B
  /-- `geometry.md:79` "Retain just the outgoing pair of `R` … The second bound of (G3) gives a
  gain exponential in `A`, since the longer leg has length at least `A/2`."  For a loop the source
  uses instead "`f(i) ≤ C d^{−A}`, to be multiplied by its total bound", a rate `1 > c/2`; the
  factor `1 + C₃` (rather than `C₃`) and the premise `c < 1` make this one step cover loops too,
  so it is implied by the source for every cycle type. -/
  retain : ∀ (c : ℝ) (θ : Θ) (C₃ : ℝ), 0 < c → c < 1 → 0 ≤ C₃ →
    (∀ r s : ℕ, s ≤ r → Q θ r s ≤ C₃ * d ^ (-(c * r))) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k A B : ℕ, F θ k A B ≤ C ^ k * (1 + C₃) * d ^ (-(c * A / 2))
  /-- `geometry.md:79` "A second estimate is (G6) by Cauchy–Schwarz at fixed pivot", with (G6)
  `‖F‖²_{L²} ≤ C^k(1+A+B)^C d^{−γB/2} Z` (`geometry.md:69–71`). -/
  cs : ∀ θ : Θ, ∃ C : ℝ, 0 ≤ C ∧ ∃ p : ℕ, ∀ k A B : ℕ,
    F θ k A B ≤ C ^ k * (1 + A + B) ^ p * d ^ (-(γ * B / 2))

/-- **(G7) holds at every rate `c₁ < γ²/128`, uniformly in the later constants** (A §3.1, B §5.2):
`∀ c₁ ∈ (0, γ²/128), ∀ θ, ∃ C > 0, ∀ k ≥ 1, ∀ A B, F θ k A B ≤ C^k d^{−c₁(A+B)}`.  The proof
takes the geometric mean of the two estimates ("Taking geometric means proves (G7)"). -/
theorem g7_rate {d γ : ℝ} (hd : 1 < d) (hγ : 0 < γ) (hγ1 : γ ≤ 1) {Θ : Type*} {D0 : Θ → ℕ}
    {Q : Θ → ℕ → ℕ → ℝ} {F : Θ → ℕ → ℕ → ℕ → ℝ} (h3 : G3Steps D0 d γ Q) (h7 : G7Steps d γ Q F) :
    ∀ c₁ : ℝ, 0 < c₁ → c₁ < γ ^ 2 / 128 → ∀ θ : Θ, ∃ C : ℝ, 0 < C ∧
      ∀ k A B : ℕ, 1 ≤ k → F θ k A B ≤ C ^ k * d ^ (-(c₁ * (A + B))) := by
  intro c₁ hc₁ hc₁e θ
  set c := (4 * c₁ + γ ^ 2 / 32) / 2 with hc
  have hc0 : 0 < c := by positivity
  have hcg : c < γ ^ 2 / 32 := by rw [hc]; linarith
  have hc4 : 4 * c₁ < c := by rw [hc]; linarith
  have hcγ : c ≤ γ := by nlinarith
  obtain ⟨C₃, hC₃, hG3⟩ := g3_rate hd hγ hγ1 h3 c hc0 hcg θ
  have hc1' : c < 1 := by nlinarith
  obtain ⟨C, hC, hE1⟩ := h7.retain c θ C₃ hc0 hc1' hC₃ hG3
  obtain ⟨C', hC', p, hE2⟩ := h7.cs θ
  set η := c / 2 - 2 * c₁ with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  obtain ⟨K, hK, hKp⟩ := poly_absorb hd hη0 p
  set M := max 1 ((1 + C₃) * K) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  set Cf := (C * C' + 1) * M with hCf
  have hCf1 : 1 ≤ Cf := by
    have : 1 ≤ C * C' + 1 := by nlinarith [mul_nonneg hC hC']
    nlinarith
  refine ⟨Cf, by linarith, fun k A B hk => ?_⟩
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hF0 := h7.nonneg θ k A B
  set X := C ^ k * (1 + C₃) * d ^ (-(c * A / 2))
  set Y := C' ^ k * (1 + A + B) ^ p * d ^ (-(γ * B / 2))
  set Dc := d ^ (-(c₁ * (A + B)))
  have hDc : 0 < Dc := rp_pos hd _
  have hX0 : 0 ≤ X := by have := rp_pos hd (-(c * A / 2)); positivity
  have hFX : F θ k A B ≤ X := hE1 k A B
  have hFY : F θ k A B ≤ Y := hE2 k A B
  -- `F² ≤ XY`
  have hF2 : F θ k A B * F θ k A B ≤ X * Y := mul_le_mul hFX hFY hF0 hX0
  -- `XY ≤ (CC')^k · C₃K · Dc²`
  have hpoly := hKp ((A : ℝ) + B) (by positivity)
  have hexp : d ^ (-(c * A / 2)) * d ^ (-(γ * B / 2)) * d ^ (η * (A + B)) ≤ Dc * Dc := by
    rw [rp_mul hd, rp_mul hd, rp_mul hd]
    apply rp_le hd
    rw [hη]
    nlinarith
  have hXY : X * Y ≤ (C * C') ^ k * ((1 + C₃) * K) * (Dc * Dc) := by
    have e1 : X * Y = (C * C') ^ k * (1 + C₃) * (1 + A + B) ^ p *
        (d ^ (-(c * A / 2)) * d ^ (-(γ * B / 2))) := by
      simp only [X, Y, mul_pow]; ring
    rw [e1]
    have hpos1 : 0 ≤ (C * C') ^ k * (1 + C₃) := by positivity
    have hpos2 : 0 ≤ d ^ (-(c * A / 2)) * d ^ (-(γ * B / 2)) := by
      have := rp_pos hd (-(c * A / 2)); have := rp_pos hd (-(γ * B / 2)); positivity
    have hpoly' : (1 + (A : ℝ) + B) ^ p ≤ K * d ^ (η * (A + B)) := by
      have : (1 + (A : ℝ) + B) = 1 + ((A : ℝ) + B) := by ring
      rw [this]; exact hpoly
    calc (C * C') ^ k * (1 + C₃) * (1 + A + B) ^ p * (d ^ (-(c * A / 2)) * d ^ (-(γ * B / 2)))
        ≤ (C * C') ^ k * (1 + C₃) * (K * d ^ (η * (A + B))) *
            (d ^ (-(c * A / 2)) * d ^ (-(γ * B / 2))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly' hpos1) hpos2
      _ = (C * C') ^ k * ((1 + C₃) * K) *
            (d ^ (-(c * A / 2)) * d ^ (-(γ * B / 2)) * d ^ (η * (A + B))) := by ring
      _ ≤ (C * C') ^ k * ((1 + C₃) * K) * (Dc * Dc) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
  -- `(CC')^k · C₃K ≤ Cf^k ≤ (Cf^k)²`
  have hck : (C * C') ^ k * ((1 + C₃) * K) ≤ Cf ^ k := by
    have h1 : (C * C') ^ k ≤ (C * C' + 1) ^ k :=
      pow_le_pow_left₀ (by positivity) (by linarith) k
    have h2 : (1 + C₃) * K ≤ M := le_max_right _ _
    have h3 : M ≤ M ^ k := by
      calc M = M ^ 1 := (pow_one M).symm
        _ ≤ M ^ k := pow_le_pow_right₀ hM1 hk
    rw [hCf, mul_pow (C * C' + 1) M k]
    exact mul_le_mul h1 (le_trans h2 h3) (by positivity) (by positivity)
  have hCfk : 1 ≤ Cf ^ k := one_le_pow₀ hCf1
  have hsq : F θ k A B ^ 2 ≤ (Cf ^ k * Dc) ^ 2 := by
    have : (C * C') ^ k * ((1 + C₃) * K) * (Dc * Dc) ≤ (Cf ^ k * Dc) ^ 2 := by
      have hD2 : 0 ≤ Dc * Dc := by positivity
      calc (C * C') ^ k * ((1 + C₃) * K) * (Dc * Dc) ≤ Cf ^ k * (Dc * Dc) :=
            mul_le_mul_of_nonneg_right hck hD2
        _ ≤ Cf ^ k * Cf ^ k * (Dc * Dc) := by
            apply mul_le_mul_of_nonneg_right _ hD2
            nlinarith
        _ = (Cf ^ k * Dc) ^ 2 := by ring
    nlinarith
  exact (pow_le_pow_iff_left₀ hF0 (by positivity) (by norm_num)).1 hsq

/-- **`c₁` of (G7) is fixed from `γ` alone, before `D₀` and the blocks** (PARAMS-SC row `B.c1G7`;
B's frozen choice `c₁ = γ²/256`, A's `γ²/512`): `∃ c₁ > 0` (explicitly `γ²/256`), `∀ θ, ∃ C`, (G7) at
rate `c₁`. -/
theorem c1G7_order {d γ : ℝ} (hd : 1 < d) (hγ : 0 < γ) (hγ1 : γ ≤ 1) {Θ : Type*} {D0 : Θ → ℕ}
    {Q : Θ → ℕ → ℕ → ℝ} {F : Θ → ℕ → ℕ → ℕ → ℝ} (h3 : G3Steps D0 d γ Q) (h7 : G7Steps d γ Q F) :
    ∃ c₁ : ℝ, c₁ = γ ^ 2 / 256 ∧ 0 < c₁ ∧ ∀ θ : Θ, ∃ C : ℝ, 0 < C ∧
      ∀ k A B : ℕ, 1 ≤ k → F θ k A B ≤ C ^ k * d ^ (-(c₁ * (A + B))) :=
  ⟨γ ^ 2 / 256, rfl, by positivity,
    g7_rate hd hγ hγ1 h3 h7 _ (by positivity) (by nlinarith [sq_nonneg γ, pow_pos hγ 2])⟩

/-- A's explicit choice `c₁ = γ²/512` is also admissible (`c₁ < c_G3/4` with `c_G3 = γ²/64`). -/
theorem c1G7_A_admissible {γ : ℝ} (hγ : 0 < γ) : 0 < γ ^ 2 / 512 ∧ γ ^ 2 / 512 < γ ^ 2 / 128 := by
  have := pow_pos hγ 2
  constructor <;> linarith

/-! ## 3. Non-vacuity of the hypotheses -/

/-- **The (G3)/(G7) step hypotheses are jointly satisfiable by non-zero data**: `Q θ r s = d^{−γr}`
(a pure column term, positive) and `F θ k A B = d^{−γB/2}` at `A = 0`, `0` otherwise (positive at
`A = 0`).  So `g7_rate` is not vacuous, and its conclusion is consistent with `F θ k 0 B > 0`. -/
theorem g3g7_nonvacuous {d γ : ℝ} (hd : 1 < d) (hγ : 0 < γ) :
    G3Steps (fun _ : Unit => 0) d γ (fun (_ : Unit) (r _ : ℕ) => d ^ (-(γ * r))) ∧
    G7Steps d γ (fun (_ : Unit) (r _ : ℕ) => d ^ (-(γ * r)))
      (fun (_ : Unit) (_ A B : ℕ) => if A = 0 then d ^ (-(γ * B / 2)) else 0) ∧
    (∀ B : ℕ, 0 < (if (0 : ℕ) = 0 then d ^ (-(γ * B / 2)) else 0)) := by
  have hp : ∀ x : ℝ, 0 < d ^ x := rp_pos hd
  refine ⟨⟨fun _ => ⟨1, zero_le_one, 0, fun r s _ => ?_⟩, fun _ => ⟨1, zero_le_one, 0,
    fun r s _ _ _ => ?_⟩⟩, ⟨fun _ k A B => ?_, fun c _ C₃ _ _ hC₃ hQ => ⟨1, zero_le_one,
    fun k A B => ?_⟩, fun _ => ⟨1, zero_le_one, 0, fun k A B => ?_⟩⟩, fun B => by simp [hp]⟩
  · have := hp (-(γ * s)); rw [pow_zero, one_mul, one_mul]; linarith
  · have h1 := hp ((6 * aG3 γ r : ℝ) - γ * r)
    have h3 : 0 ≤ (1 + (aG3 γ r : ℝ)) * d ^ (-(aG3 γ r : ℝ)) := by
      have := hp (-(aG3 γ r : ℝ)); positivity
    rw [pow_zero, one_mul, one_mul]; linarith
  · split_ifs <;> [exact (hp _).le; exact le_rfl]
  · -- `C₃ ≥ 1` from `r = s = 0`
    have h0 := hQ 0 0 le_rfl
    simp only [Nat.cast_zero, mul_zero, neg_zero, Real.rpow_zero, mul_one] at h0
    split_ifs with hA
    · subst hA
      simp only [Nat.cast_zero, mul_zero, zero_div, neg_zero, Real.rpow_zero, one_pow, one_mul,
        mul_one]
      have : d ^ (-(γ * B / 2)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hd.le (by have : (0 : ℝ) ≤ B := Nat.cast_nonneg B
                                                       nlinarith)
      linarith
    · have := hp (-(c * A / 2)); simp only [one_pow, one_mul]; positivity
  · split_ifs
    · simp
    · simp only [one_pow, one_mul, pow_zero]; exact (hp _).le

end CritFPTAS.SCGeom
