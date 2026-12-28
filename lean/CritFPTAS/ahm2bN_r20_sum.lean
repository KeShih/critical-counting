import CritFPTAS.AHSchedule
import CritFPTAS.AHCutoff

/-!
# ahm2b node `r20_sum` (R20): the static coefficient sum (R20)

Frozen statement: `AHRDNodes.lean:134` (`CritFPTAS.AH.r20_sum`, unchanged since v0); design report
`formalization/reports/AHM2-design.md` §10, §11.3–§11.4.  `may_assume`: none.

Source (`proof/readout.md:52–57`, V3 M4): "Fix `ϑ` strictly between `max(θ,d^{-1})` and `d^{-1/2}`.
For sufficiently small losses in (R18), small `ξ` and then small `t₀`, summing the absolute bounds
after dividing by `p_m`, before the reverse trial, gives `C t₀ ϑ^m W_{s,m}` (P) … Multiply by
`ϑ^{-m}` and sum geometric series in `k,l,G`, using `m ≤ G+l+Ck` and the strict inequalities in the
choice of `ϑ`. The factor `m(1−ξ)^{2−2m}` fits the slack."

## Proof (real analysis only)

Let `μ := max θ (1/d)`, `ϑ_* := (μ + ϑ)/2` and `ε₀ = ξ₀ := (ϑ − μ)/16` (they depend only on
`θ, ϑ, d`).  For `ε ≤ ε₀`, `ξ ≤ ξ₀` put `E := e^ε`, `ϑ₁ := ϑ_* e^{−ε}(1−ξ)²`; then
`μ E < ϑ₁ ≤ 1` (from `e^{−ε} ≥ 1 − ε`, `(1−ξ)(1−ε) ≥ 1 − 2ε₀`) and `E ϑ₁ = ϑ_*(1−ξ)²`.  With
`A := Cε ϑ₁^{−Clen}`, `a := A t₀`, `b := θE/ϑ₁ < 1`, `c := E/(dϑ₁) < 1`, every term is
`= E^m a^k b^l c^G ϑ₁^{G+l+Clen·k} ≤ (Eϑ₁)^m a^k b^l c^G` (LENGTH `m ≤ G+l+Clen·k`, `ϑ₁ ≤ 1`).  The
sum over `S` is bounded by the sum over the box `S.fst × S.l × S.G` (`r20_sum_box`), i.e. by
`(Eϑ₁)^m · (a/(1−a)) · (1−b)^{−1} · (1−c)^{−1}` (geometric sums; `k ≥ 1` gives the factor `a`),
and `a/(1−a) ≤ 2a` for `t₀ ≤ t₂₀ := (2A+1)^{−1}`.  Finally
`(ϑ_*(1−ξ)²)^m / p_m ≤ 2 ϑ^m / (ξ²(1−q))` with `q := ϑ_*/ϑ < 1` (`r20_sum_pm_bound`), using
`p_m = ξ²(1−ξ)^{2m−2}/(2m)` and `m q^m (1−q) ≤ 1` (`r20_sum_nat_mul_pow_le`).  Hence
`C₂₀ := 4A / ((1−b)(1−c) ξ² (1−q))`.

Reused: `CritFPTAS.AH.pm` (AHSchedule), `CritFPTAS.AH.sum_pow_le_of_ge` (AHCutoff; geometric sums over
an arbitrary finset, so the hint's `AHRevTable.geom_sum_le_inv_one_sub` over `range` is not needed); Mathlib
`geom_sum_mul_neg`, `pow_le_pow_of_le_one`, `pow_le_one₀`, `pow_le_pow_left₀`, `Real.add_one_le_exp`,
`Real.exp_nat_mul`, `Real.exp_add`, `Real.exp_le_one_iff`, `Finset.sum_le_sum_of_subset_of_nonneg`,
`Finset.sum_product`, `Finset.sum_mul_sum`, `div_le_div_of_nonneg_right`, `div_le_div_iff₀`.

Exports (namespace `CritFPTAS.AH.N`): `r20_sum` (the frozen statement verbatim), `r20_sum_proof` (same
type; the name requested by the prover task), helpers `r20_sum_nat_mul_pow_le`, `r20_sum_box`,
`r20_sum_term`, `r20_sum_pm_bound`, `r20_sum_loss`, `r20_sum_core`.
-/

namespace CritFPTAS.AH.N

open Finset

/-- `m q^m (1 − q) ≤ 1` for `0 ≤ q ≤ 1`: `m q^m ≤ ∑_{i<m} q^i` and `(∑_{i<m} q^i)(1−q) = 1 − q^m`. -/
theorem r20_sum_nat_mul_pow_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) :
    (n : ℝ) * q ^ n * (1 - q) ≤ 1 := by
  have h1 : (n : ℝ) * q ^ n ≤ ∑ i ∈ range n, q ^ i := by
    have : ∑ _i ∈ range n, q ^ n ≤ ∑ i ∈ range n, q ^ i :=
      Finset.sum_le_sum fun i hi => pow_le_pow_of_le_one hq0 hq1 (Finset.mem_range.1 hi).le
    simpa using this
  have h3 : 0 ≤ 1 - q := by linarith
  calc (n : ℝ) * q ^ n * (1 - q) ≤ (∑ i ∈ range n, q ^ i) * (1 - q) :=
        mul_le_mul_of_nonneg_right h1 h3
    _ = 1 - q ^ n := geom_sum_mul_neg q n
    _ ≤ 1 := by linarith [pow_nonneg hq0 n]

/-- The sum over a finite set of triples of a product function is at most the product of the
three coordinate sums over the coordinate images (the box containing the set). -/
theorem r20_sum_box (S : Finset (ℕ × ℕ × ℕ)) (f g h : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k)
    (hg : ∀ k, 0 ≤ g k) (hh : ∀ k, 0 ≤ h k) :
    ∑ x ∈ S, f x.1 * g x.2.1 * h x.2.2 ≤
      (∑ k ∈ S.image Prod.fst, f k) * (∑ l ∈ S.image (fun x => x.2.1), g l) *
        (∑ G ∈ S.image (fun x => x.2.2), h G) := by
  have hsub : S ⊆ S.image Prod.fst ×ˢ (S.image (fun x => x.2.1) ×ˢ S.image (fun x => x.2.2)) := by
    intro x hx
    simp only [Finset.mem_product, Finset.mem_image]
    exact ⟨⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩
  calc ∑ x ∈ S, f x.1 * g x.2.1 * h x.2.2
      ≤ ∑ x ∈ S.image Prod.fst ×ˢ (S.image (fun x => x.2.1) ×ˢ S.image (fun x => x.2.2)),
          f x.1 * g x.2.1 * h x.2.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => by
          have := hf x.1; have := hg x.2.1; have := hh x.2.2; positivity
    _ = _ := by
        rw [Finset.sum_product, Finset.sum_mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum]

/-- The pointwise bound: under `Cε = A ϑ₁^{Clen}`, `θE = bϑ₁`, `E/d = cϑ₁`, `ϑ₁ ∈ (0,1]` and
LENGTH `m ≤ G + l + Clen·k`, the (R18) term is at most `(Eϑ₁)^m (A t₀)^k b^l c^G`. -/
theorem r20_sum_term {E ε ϑ₁ θ Cε t₀ A b c : ℝ} (d mm k l G Clen : ℕ) (hE : Real.exp ε = E)
    (hϑ₁ : 0 < ϑ₁) (hϑ₁1 : ϑ₁ ≤ 1) (hA : Cε = A * ϑ₁ ^ Clen) (hb : θ * E = b * ϑ₁)
    (hc : E / d = c * ϑ₁) (ha0 : 0 ≤ A * t₀) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (hE0 : 0 ≤ E)
    (hlen : mm ≤ G + l + Clen * k) :
    (Cε * t₀) ^ k * Real.exp (ε * ((mm : ℝ) + l + G)) * θ ^ l * ((d : ℝ) ^ G)⁻¹ ≤
      (E * ϑ₁) ^ mm * ((A * t₀) ^ k * b ^ l * c ^ G) := by
  have hexp : Real.exp (ε * ((mm : ℝ) + l + G)) = E ^ mm * E ^ l * E ^ G := by
    rw [show ε * ((mm : ℝ) + l + G) = mm * ε + l * ε + G * ε by ring, Real.exp_add, Real.exp_add,
      Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_nat_mul, hE]
  have h1 : θ ^ l * E ^ l = b ^ l * ϑ₁ ^ l := by rw [← mul_pow, hb, mul_pow]
  have h2 : E ^ G * ((d : ℝ) ^ G)⁻¹ = c ^ G * ϑ₁ ^ G := by
    rw [← inv_pow, ← mul_pow, ← div_eq_mul_inv, hc, mul_pow]
  have heq : (Cε * t₀) ^ k * Real.exp (ε * ((mm : ℝ) + l + G)) * θ ^ l * ((d : ℝ) ^ G)⁻¹ =
      E ^ mm * ((A * t₀) ^ k * b ^ l * c ^ G) * ϑ₁ ^ (G + l + Clen * k) := by
    rw [hexp, hA]
    calc (A * ϑ₁ ^ Clen * t₀) ^ k * (E ^ mm * E ^ l * E ^ G) * θ ^ l * ((d : ℝ) ^ G)⁻¹
        = E ^ mm * (A * t₀) ^ k * (θ ^ l * E ^ l) * (E ^ G * ((d : ℝ) ^ G)⁻¹) *
            (ϑ₁ ^ Clen) ^ k := by ring
      _ = _ := by rw [h1, h2, pow_add, pow_add, pow_mul]; ring
  rw [heq]
  have hX : 0 ≤ E ^ mm * ((A * t₀) ^ k * b ^ l * c ^ G) := by positivity
  calc E ^ mm * ((A * t₀) ^ k * b ^ l * c ^ G) * ϑ₁ ^ (G + l + Clen * k)
      ≤ E ^ mm * ((A * t₀) ^ k * b ^ l * c ^ G) * ϑ₁ ^ mm :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hϑ₁.le hϑ₁1 hlen) hX
    _ = (E * ϑ₁) ^ mm * ((A * t₀) ^ k * b ^ l * c ^ G) := by rw [mul_pow]; ring

/-- The schedule factor: `(ϑ_*(1−ξ)²)^m / p_m ≤ 2 ϑ^m / (ξ²(1−q))` whenever
`m ϑ_*^m (1−q) ≤ ϑ^m` (`p_m = ξ²(1−ξ)^{2m−2}/(2m)`, R16). -/
theorem r20_sum_pm_bound {ξ ϑs ϑ q : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) (hq1 : q < 1) {mm : ℕ}
    (hmm : 1 ≤ mm) (hϑs0 : 0 ≤ ϑs) (hkey : (mm : ℝ) * ϑs ^ mm * (1 - q) ≤ ϑ ^ mm) :
    (ϑs * (1 - ξ) ^ 2) ^ mm / pm ξ mm ≤ 2 * ϑ ^ mm / (ξ ^ 2 * (1 - q)) := by
  obtain ⟨n, rfl⟩ : ∃ n, mm = n + 1 := ⟨mm - 1, by omega⟩
  have h2 : 2 * (n + 1) - 2 = 2 * n := by omega
  unfold pm
  rw [h2]
  have hP0 : 0 < (1 - ξ) ^ (2 * n) := pow_pos (by linarith) _
  have hm0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hq0 : 0 < 1 - q := by linarith
  have hexpand : (ϑs * (1 - ξ) ^ 2) ^ (n + 1) = ϑs ^ (n + 1) * (1 - ξ) ^ (2 * n) * (1 - ξ) ^ 2 := by
    have h22 : 2 * (n + 1) = 2 * n + 2 := by ring
    rw [mul_pow, ← pow_mul, h22, pow_add]
    ring
  have hϑ0 : 0 ≤ ϑ ^ (n + 1) :=
    le_trans (by have := pow_nonneg hϑs0 (n + 1); positivity) hkey
  have hξ2 : (1 - ξ) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  rw [hexpand, div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc ϑs ^ (n + 1) * (1 - ξ) ^ (2 * n) * (1 - ξ) ^ 2 * (2 * ((n + 1 : ℕ) : ℝ)) * (ξ ^ 2 * (1 - q))
      = (2 * ξ ^ 2 * (1 - ξ) ^ (2 * n) * (1 - ξ) ^ 2) *
          (((n + 1 : ℕ) : ℝ) * ϑs ^ (n + 1) * (1 - q)) := by ring
    _ ≤ (2 * ξ ^ 2 * (1 - ξ) ^ (2 * n) * (1 - ξ) ^ 2) * ϑ ^ (n + 1) :=
        mul_le_mul_of_nonneg_left hkey (by positivity)
    _ ≤ (2 * ξ ^ 2 * (1 - ξ) ^ (2 * n)) * ϑ ^ (n + 1) := by
        apply mul_le_mul_of_nonneg_right _ hϑ0
        exact mul_le_of_le_one_right (by positivity) hξ2
    _ = 2 * ϑ ^ (n + 1) * (ξ ^ 2 * (1 - ξ) ^ (2 * n)) := by ring

/-- The choice of the losses: if `ϑ_* − μ = 8η`, `0 < η < 1/16`, `ε, ξ ∈ (0, η]`, `ϑ_* ≤ 1` and
`u ≥ 1 − ε` (`u = e^{−ε}`), then `μ < ϑ_* (u(1−ξ))²`. -/
theorem r20_sum_loss {μ ϑs η ε ξ u : ℝ} (hη : ϑs - μ = 8 * η) (hη0 : 0 < η) (hη1 : η < 1 / 16)
    (hε : 0 < ε) (hεη : ε ≤ η) (hξ : 0 < ξ) (hξη : ξ ≤ η) (hϑs1 : ϑs ≤ 1) (hϑs0 : 0 ≤ ϑs)
    (hu : 1 - ε ≤ u) : μ < ϑs * (u * (1 - ξ)) ^ 2 := by
  have h1ξ : 0 ≤ 1 - ξ := by linarith
  have hv : (1 - ε) * (1 - ξ) ≤ u * (1 - ξ) := mul_le_mul_of_nonneg_right hu h1ξ
  have hεξ : 0 ≤ ε * ξ := by positivity
  have h1 : 1 - 2 * η ≤ u * (1 - ξ) := by nlinarith
  have h1' : 0 ≤ 1 - 2 * η := by linarith
  have h2 : (1 - 2 * η) ^ 2 ≤ (u * (1 - ξ)) ^ 2 := pow_le_pow_left₀ h1' h1 2
  have h3 : 1 - 4 * η ≤ (u * (1 - ξ)) ^ 2 := by nlinarith
  have h4 : ϑs * (1 - 4 * η) ≤ ϑs * (u * (1 - ξ)) ^ 2 := mul_le_mul_of_nonneg_left h3 hϑs0
  have h5 : ϑs * (4 * η) ≤ 4 * η := by nlinarith
  linarith

/-- The estimate after the choice of all constants (the core of R20, on abstract reals): with
`E = e^ε`, `Eϑ₁ = ϑ_*(1−ξ)²`, `Cε = Aϑ₁^{Clen}`, `θE = bϑ₁`, `E/d = cϑ₁`, `b, c ∈ [0,1)`,
`ϑ₁ ∈ (0,1]`, `ξ ∈ (0,1)` and `m ϑ_*^m (1−q) ≤ ϑ^m` for all `m`, the R20 sum divided by `p_m` is
`≤ C₂₀ t₀ ϑ^m` with `C₂₀ = 4A((1−b)(1−c))^{−1}/(ξ²(1−q))`, for `t₀ ≤ (2A+1)^{−1}`. -/
theorem r20_sum_core {E ε ϑ₁ ϑs ϑ q ξ A b c Cε θ : ℝ} (d Clen : ℕ) (hE : Real.exp ε = E)
    (hE0 : 0 < E) (hϑ₁0 : 0 < ϑ₁) (hϑ₁1 : ϑ₁ ≤ 1) (hEϑ₁ : E * ϑ₁ = ϑs * (1 - ξ) ^ 2)
    (hAeq : Cε = A * ϑ₁ ^ Clen) (hA0 : 0 ≤ A) (hbeq : θ * E = b * ϑ₁) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (hceq : E / d = c * ϑ₁) (hc0 : 0 ≤ c) (hc1 : c < 1) (hξ : 0 < ξ) (hξ1 : ξ < 1) (hq1 : q < 1)
    (hϑs0 : 0 ≤ ϑs) (hmq : ∀ mm : ℕ, (mm : ℝ) * ϑs ^ mm * (1 - q) ≤ ϑ ^ mm)
    (t₀ : ℝ) (ht₀ : 0 < t₀) (ht₀' : t₀ ≤ (2 * A + 1)⁻¹) (mm : ℕ) (hmm : 1 ≤ mm)
    (S : Finset (ℕ × ℕ × ℕ))
    (hS : ∀ x ∈ S, 1 ≤ x.1 ∧ x.2.2 ≤ mm ∧ mm ≤ x.2.2 + x.2.1 + Clen * x.1) :
    (∑ x ∈ S, (Cε * t₀) ^ x.1 * Real.exp (ε * ((mm : ℝ) + x.2.1 + x.2.2)) * θ ^ x.2.1 *
      ((d : ℝ) ^ x.2.2)⁻¹) / pm ξ mm ≤
      4 * A * ((1 - b) * (1 - c))⁻¹ / (ξ ^ 2 * (1 - q)) * t₀ * ϑ ^ mm := by
  have h1ξ : 0 < 1 - ξ := by linarith
  -- the `k`-factor
  have ha0 : 0 ≤ A * t₀ := mul_nonneg hA0 ht₀.le
  have ha_half : A * t₀ ≤ 1 / 2 := by
    calc A * t₀ ≤ A * (2 * A + 1)⁻¹ := mul_le_mul_of_nonneg_left ht₀' hA0
      _ ≤ 1 / 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        linarith
  have hgk : ∑ k ∈ S.image Prod.fst, (A * t₀) ^ k ≤ 2 * (A * t₀) := by
    have h := sum_pow_le_of_ge ha0 (by linarith) (s := S.image Prod.fst) (m := 1) (fun k hk => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hk
      exact (hS x hx).1)
    refine le_trans h ?_
    rw [pow_one, div_le_iff₀ (by linarith)]
    have := mul_nonneg ha0 (by linarith : (0 : ℝ) ≤ 1 - 2 * (A * t₀))
    linarith
  have hgl : ∑ l ∈ S.image (fun x => x.2.1), b ^ l ≤ 1 / (1 - b) := by
    have h := sum_pow_le_of_ge hb0 hb1 (s := S.image (fun x => x.2.1)) (m := 0)
      (fun k _ => Nat.zero_le k)
    rwa [pow_zero] at h
  have hgG : ∑ G ∈ S.image (fun x => x.2.2), c ^ G ≤ 1 / (1 - c) := by
    have h := sum_pow_le_of_ge hc0 hc1 (s := S.image (fun x => x.2.2)) (m := 0)
      (fun k _ => Nat.zero_le k)
    rwa [pow_zero] at h
  -- the sum over `S`
  have hb' : 0 < 1 - b := by linarith
  have hc' : 0 < 1 - c := by linarith
  have hW0 : 0 ≤ 2 * (A * t₀) * ((1 - b) * (1 - c))⁻¹ := by positivity
  have hEϑ0 : 0 ≤ (E * ϑ₁) ^ mm := by positivity
  have hsum : ∑ x ∈ S, (Cε * t₀) ^ x.1 * Real.exp (ε * ((mm : ℝ) + x.2.1 + x.2.2)) *
      θ ^ x.2.1 * ((d : ℝ) ^ x.2.2)⁻¹ ≤
        (E * ϑ₁) ^ mm * (2 * (A * t₀) * ((1 - b) * (1 - c))⁻¹) := by
    have hs1 : 0 ≤ ∑ k ∈ S.image Prod.fst, (A * t₀) ^ k :=
      Finset.sum_nonneg fun k _ => pow_nonneg ha0 k
    have hs2 : 0 ≤ ∑ l ∈ S.image (fun x => x.2.1), b ^ l :=
      Finset.sum_nonneg fun k _ => pow_nonneg hb0 k
    have hs3 : 0 ≤ ∑ G ∈ S.image (fun x => x.2.2), c ^ G :=
      Finset.sum_nonneg fun k _ => pow_nonneg hc0 k
    have hbox := r20_sum_box S (fun k => (A * t₀) ^ k) (fun k => b ^ k) (fun k => c ^ k)
      (fun k => pow_nonneg ha0 k) (fun k => pow_nonneg hb0 k) (fun k => pow_nonneg hc0 k)
    have hprod : (∑ k ∈ S.image Prod.fst, (A * t₀) ^ k) *
        (∑ l ∈ S.image (fun x => x.2.1), b ^ l) * (∑ G ∈ S.image (fun x => x.2.2), c ^ G) ≤
          (2 * (A * t₀)) * (1 / (1 - b)) * (1 / (1 - c)) :=
      mul_le_mul (mul_le_mul hgk hgl hs2 (by positivity)) hgG hs3
        (mul_nonneg (by positivity) (le_trans hs2 hgl))
    calc ∑ x ∈ S, (Cε * t₀) ^ x.1 * Real.exp (ε * ((mm : ℝ) + x.2.1 + x.2.2)) *
          θ ^ x.2.1 * ((d : ℝ) ^ x.2.2)⁻¹
        ≤ ∑ x ∈ S, (E * ϑ₁) ^ mm * ((A * t₀) ^ x.1 * b ^ x.2.1 * c ^ x.2.2) :=
          Finset.sum_le_sum fun x hx => r20_sum_term d mm x.1 x.2.1 x.2.2 Clen hE hϑ₁0 hϑ₁1
            hAeq hbeq hceq ha0 hb0 hc0 hE0.le (hS x hx).2.2
      _ = (E * ϑ₁) ^ mm * ∑ x ∈ S, (A * t₀) ^ x.1 * b ^ x.2.1 * c ^ x.2.2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (E * ϑ₁) ^ mm * ((2 * (A * t₀)) * (1 / (1 - b)) * (1 / (1 - c))) :=
          mul_le_mul_of_nonneg_left (le_trans hbox hprod) hEϑ0
      _ = (E * ϑ₁) ^ mm * (2 * (A * t₀) * ((1 - b) * (1 - c))⁻¹) := by rw [mul_inv]; ring
  -- the schedule factor
  have hpm0 : 0 < pm ξ mm := by
    unfold pm
    have : (1 : ℝ) ≤ mm := by exact_mod_cast hmm
    exact div_pos (mul_pos (pow_pos hξ 2) (pow_pos h1ξ _)) (by linarith)
  have hpmb := r20_sum_pm_bound hξ hξ1 hq1 hmm hϑs0 (hmq mm)
  rw [← hEϑ₁] at hpmb
  calc (∑ x ∈ S, (Cε * t₀) ^ x.1 * Real.exp (ε * ((mm : ℝ) + x.2.1 + x.2.2)) * θ ^ x.2.1 *
          ((d : ℝ) ^ x.2.2)⁻¹) / pm ξ mm
      ≤ ((E * ϑ₁) ^ mm * (2 * (A * t₀) * ((1 - b) * (1 - c))⁻¹)) / pm ξ mm :=
        div_le_div_of_nonneg_right hsum hpm0.le
    _ = ((E * ϑ₁) ^ mm / pm ξ mm) * (2 * (A * t₀) * ((1 - b) * (1 - c))⁻¹) := by ring
    _ ≤ (2 * ϑ ^ mm / (ξ ^ 2 * (1 - q))) * (2 * (A * t₀) * ((1 - b) * (1 - c))⁻¹) :=
        mul_le_mul_of_nonneg_right hpmb hW0
    _ = 4 * A * ((1 - b) * (1 - c))⁻¹ / (ξ ^ 2 * (1 - q)) * t₀ * ϑ ^ mm := by ring

/-- **(R20)** — the frozen statement `CritFPTAS.AH.r20_sum` (`AHRDNodes.lean:134`), verbatim. -/
theorem r20_sum {d : ℕ} (hd : 2 ≤ d) {θ ϑ : ℝ} (hθ : 0 < θ) (hϑ : max θ (1 / (d : ℝ)) < ϑ)
    (hϑ1 : ϑ < 1) :
    ∃ ε₀ ξ₀ : ℝ, 0 < ε₀ ∧ 0 < ξ₀ ∧ ξ₀ < 1 ∧
      ∀ ε ξ Cε : ℝ, 0 < ε → ε ≤ ε₀ → 0 < ξ → ξ ≤ ξ₀ → 0 ≤ Cε → ∀ Clen : ℕ,
        ∃ C₂₀ t₂₀ : ℝ, 0 ≤ C₂₀ ∧ 0 < t₂₀ ∧ ∀ t₀ : ℝ, 0 < t₀ → t₀ ≤ t₂₀ → ∀ mm : ℕ, 1 ≤ mm →
          ∀ S : Finset (ℕ × ℕ × ℕ),
            (∀ x ∈ S, 1 ≤ x.1 ∧ x.2.2 ≤ mm ∧ mm ≤ x.2.2 + x.2.1 + Clen * x.1) →
            (∑ x ∈ S, (Cε * t₀) ^ x.1 * Real.exp (ε * ((mm : ℝ) + x.2.1 + x.2.2)) * θ ^ x.2.1 *
              ((d : ℝ) ^ x.2.2)⁻¹) / pm ξ mm ≤ C₂₀ * t₀ * ϑ ^ mm := by
  -- constants depending only on `θ, ϑ, d`: `μ = max θ (1/d)`, `ϑ_* = (μ+ϑ)/2`, `η = (ϑ−μ)/16`
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = max θ (1 / (d : ℝ)) := ⟨_, rfl⟩
  rw [← hμ] at hϑ
  have hμθ : θ ≤ μ := hμ ▸ le_max_left _ _
  have hμd : 1 / (d : ℝ) ≤ μ := hμ ▸ le_max_right _ _
  have hμ0 : 0 < μ := lt_of_lt_of_le hθ hμθ
  obtain ⟨ϑs, hϑs⟩ : ∃ ϑs : ℝ, ϑs = (μ + ϑ) / 2 := ⟨_, rfl⟩
  have hϑs0 : 0 < ϑs := by rw [hϑs]; linarith
  have hϑsϑ : ϑs < ϑ := by rw [hϑs]; linarith
  have hϑs1 : ϑs ≤ 1 := by linarith
  have hϑ0 : 0 < ϑ := by linarith
  refine ⟨(ϑ - μ) / 16, (ϑ - μ) / 16, by linarith, by linarith, by linarith, ?_⟩
  intro ε ξ Cε hε hεη hξ hξη hCε Clen
  -- the constants depending on the losses
  have hE0 : 0 < Real.exp ε := Real.exp_pos ε
  have hu0 : 0 < Real.exp (-ε) := Real.exp_pos _
  have huE : Real.exp ε * Real.exp (-ε) = 1 := by rw [← Real.exp_add]; simp
  have hu1 : Real.exp (-ε) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hu_ge : 1 - ε ≤ Real.exp (-ε) := by have := Real.add_one_le_exp (-ε); linarith
  have hξ1 : ξ < 1 := by linarith
  have h1ξ : 0 < 1 - ξ := by linarith
  obtain ⟨ϑ₁, hϑ₁⟩ : ∃ ϑ₁ : ℝ, ϑ₁ = ϑs * Real.exp (-ε) * (1 - ξ) ^ 2 := ⟨_, rfl⟩
  have hϑ₁0 : 0 < ϑ₁ := by rw [hϑ₁]; have := pow_pos h1ξ 2; positivity
  have hϑ₁1 : ϑ₁ ≤ 1 := by
    rw [hϑ₁]
    have h1 : (1 - ξ) ^ 2 ≤ 1 := pow_le_one₀ h1ξ.le (by linarith)
    have h2 : ϑs * Real.exp (-ε) ≤ 1 * 1 := mul_le_mul hϑs1 hu1 hu0.le zero_le_one
    calc ϑs * Real.exp (-ε) * (1 - ξ) ^ 2 ≤ (1 * 1) * 1 :=
          mul_le_mul h2 h1 (pow_nonneg h1ξ.le 2) (by norm_num)
      _ = 1 := by norm_num
  have hEϑ₁ : Real.exp ε * ϑ₁ = ϑs * (1 - ξ) ^ 2 := by
    rw [hϑ₁]
    calc Real.exp ε * (ϑs * Real.exp (-ε) * (1 - ξ) ^ 2) =
          ϑs * (Real.exp ε * Real.exp (-ε)) * (1 - ξ) ^ 2 := by ring
      _ = ϑs * (1 - ξ) ^ 2 := by rw [huE, mul_one]
  have hkey : μ * Real.exp ε < ϑ₁ := by
    have h3 : μ < ϑs * (Real.exp (-ε) * (1 - ξ)) ^ 2 :=
      r20_sum_loss (η := (ϑ - μ) / 16) (by rw [hϑs]; ring) (by linarith) (by linarith) hε hεη hξ
        hξη hϑs1 hϑs0.le hu_ge
    have : μ * Real.exp ε * Real.exp (-ε) < ϑ₁ * Real.exp (-ε) := by
      calc μ * Real.exp ε * Real.exp (-ε) = μ := by rw [mul_assoc, huE, mul_one]
        _ < ϑs * (Real.exp (-ε) * (1 - ξ)) ^ 2 := h3
        _ = ϑ₁ * Real.exp (-ε) := by rw [hϑ₁]; ring
    exact lt_of_mul_lt_mul_right this hu0.le
  have hb1 : θ * Real.exp ε / ϑ₁ < 1 := by
    rw [div_lt_one hϑ₁0]
    calc θ * Real.exp ε ≤ μ * Real.exp ε := mul_le_mul_of_nonneg_right hμθ hE0.le
      _ < ϑ₁ := hkey
  have hc1 : Real.exp ε / (d * ϑ₁) < 1 := by
    rw [div_lt_one (by positivity)]
    have h1 : Real.exp ε / d ≤ μ * Real.exp ε := by
      rw [div_eq_mul_inv, mul_comm, ← one_div]
      exact mul_le_mul_of_nonneg_right hμd hE0.le
    have h' : Real.exp ε / d < ϑ₁ := lt_of_le_of_lt h1 hkey
    rw [div_lt_iff₀ hd0] at h'
    linarith
  have hbeq : θ * Real.exp ε = θ * Real.exp ε / ϑ₁ * ϑ₁ := (div_mul_cancel₀ _ hϑ₁0.ne').symm
  have hceq : Real.exp ε / d = Real.exp ε / (d * ϑ₁) * ϑ₁ := by
    field_simp
  have hAeq : Cε = Cε / ϑ₁ ^ Clen * ϑ₁ ^ Clen := (div_mul_cancel₀ _ (pow_pos hϑ₁0 Clen).ne').symm
  have hq1 : ϑs / ϑ < 1 := by rw [div_lt_one hϑ0]; exact hϑsϑ
  have hmq : ∀ mm : ℕ, (mm : ℝ) * ϑs ^ mm * (1 - ϑs / ϑ) ≤ ϑ ^ mm := by
    intro mm
    obtain ⟨q, hq⟩ : ∃ q : ℝ, q = ϑs / ϑ := ⟨_, rfl⟩
    have hϑsq : ϑs = q * ϑ := by rw [hq, div_mul_cancel₀ _ hϑ0.ne']
    have h := r20_sum_nat_mul_pow_le (q := q) (by rw [hq]; positivity) (by rw [hq]; exact hq1.le) mm
    rw [← hq]
    calc (mm : ℝ) * ϑs ^ mm * (1 - q) = ((mm : ℝ) * q ^ mm * (1 - q)) * ϑ ^ mm := by
          rw [hϑsq, mul_pow]; ring
      _ ≤ 1 * ϑ ^ mm := mul_le_mul_of_nonneg_right h (pow_nonneg hϑ0.le _)
      _ = ϑ ^ mm := one_mul _
  have hA0 : 0 ≤ Cε / ϑ₁ ^ Clen := by positivity
  have hb0 : 0 ≤ θ * Real.exp ε / ϑ₁ := by positivity
  have hc0 : 0 ≤ Real.exp ε / (d * ϑ₁) := by positivity
  have hb' : 0 < 1 - θ * Real.exp ε / ϑ₁ := by linarith
  have hc' : 0 < 1 - Real.exp ε / (d * ϑ₁) := by linarith
  have hq' : 0 < 1 - ϑs / ϑ := by linarith
  refine ⟨4 * (Cε / ϑ₁ ^ Clen) * ((1 - θ * Real.exp ε / ϑ₁) * (1 - Real.exp ε / (d * ϑ₁)))⁻¹ /
      (ξ ^ 2 * (1 - ϑs / ϑ)), (2 * (Cε / ϑ₁ ^ Clen) + 1)⁻¹, by positivity, by positivity, ?_⟩
  intro t₀ ht₀ ht₀' mm hmm S hS
  exact r20_sum_core d Clen rfl hE0 hϑ₁0 hϑ₁1 hEϑ₁ hAeq hA0 hbeq hb0 hb1 hceq hc0 hc1 hξ hξ1 hq1
    hϑs0.le hmq t₀ ht₀ ht₀' mm hmm S hS

/-- The node theorem under the name requested by the coordinator's task (`r20_sum_proof`); its type
is verbatim the frozen statement `CritFPTAS.AH.r20_sum`. -/
theorem r20_sum_proof {d : ℕ} (hd : 2 ≤ d) {θ ϑ : ℝ} (hθ : 0 < θ) (hϑ : max θ (1 / (d : ℝ)) < ϑ)
    (hϑ1 : ϑ < 1) :
    ∃ ε₀ ξ₀ : ℝ, 0 < ε₀ ∧ 0 < ξ₀ ∧ ξ₀ < 1 ∧
      ∀ ε ξ Cε : ℝ, 0 < ε → ε ≤ ε₀ → 0 < ξ → ξ ≤ ξ₀ → 0 ≤ Cε → ∀ Clen : ℕ,
        ∃ C₂₀ t₂₀ : ℝ, 0 ≤ C₂₀ ∧ 0 < t₂₀ ∧ ∀ t₀ : ℝ, 0 < t₀ → t₀ ≤ t₂₀ → ∀ mm : ℕ, 1 ≤ mm →
          ∀ S : Finset (ℕ × ℕ × ℕ),
            (∀ x ∈ S, 1 ≤ x.1 ∧ x.2.2 ≤ mm ∧ mm ≤ x.2.2 + x.2.1 + Clen * x.1) →
            (∑ x ∈ S, (Cε * t₀) ^ x.1 * Real.exp (ε * ((mm : ℝ) + x.2.1 + x.2.2)) * θ ^ x.2.1 *
              ((d : ℝ) ^ x.2.2)⁻¹) / pm ξ mm ≤ C₂₀ * t₀ * ϑ ^ mm :=
  r20_sum hd hθ hϑ hϑ1

end CritFPTAS.AH.N
