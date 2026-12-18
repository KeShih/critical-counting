import CriticalCounting.Walks.HardCore.Accept

/-!
# Walks/HardCore/CompleteRidge: the ridge fit (3.4) is nonexpanding around any reference

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.3,
"Why a small trial succeeds":

> The fitted-value map in (3.4) is linear and nonexpanding in empirical `L²`. Testing the normal
> equations by `c` gives `‖Ŷ_t‖²_{2,ν_t} + 2^{-2h}‖c‖²_2 = ⟨r_t, Ŷ_t⟩_{ν_t}`. Fitting `p⁰_t` itself
> incurs error at most `τ` by comparison with its own coefficients.

## Formalization

The ridge objective (3.4) at depth `t` on a sample given as a weight function `ν` on words, with
responses `r`: `ridgeW h ν r c = ∑_w ν(w) (linCyl c w − r w)² + 2^{-2h} ‖c‖²_2`, over coefficient
vectors of order `≤ h`; `IsRidgeMin h ν r c`: `c` has order `≤ h` and minimises it among those.

* `ridge_compare` (**nonexpansion around a reference**): for any reference `c⁰` of order `≤ h`,
  `‖Ŷ − p⁰‖_ν ≤ ‖r − p⁰‖_ν + 2^{-h} ‖c⁰‖_2`, where `Ŷ = linCyl c`, `p⁰ = linCyl c⁰`.  This is the
  combination of the paper's two statements (nonexpansion of the linear fitted-value map applied
  to `r − p⁰`, and the error `≤ 2^{-h}‖c⁰‖₂` of fitting `p⁰` itself), proved directly from the
  first-order condition of the minimum in the direction `c⁰ − c`.
* `ridge_l1_le`: comparison with zero, `‖c‖₁ ≤ √#{order ≤ h} · 2^h · r̄` for `|r| ≤ r̄` on the
  sample and `ν(1) ≤ 1`; `ridge_l1_le_A`: `‖c‖₁ ≤ A_h` for `r̄ = 3`, `t ≤ |V| + 1`.
* `l1_le_l2sq`: `‖c⁰‖_2 ≤ ‖c⁰‖₁`.

## Deviations

* The sample is a nonnegative weight function on histories (as in `Moments.lean`); a weighted
  list of histories with one response per history gives such a function.
* Minimality is required only among coefficient vectors of order `≤ h` (the paper's feature
  vector `Φ_t` consists of the cylinders of order `≤ h`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.HardCore

open Finset Real CriticalCounting

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (s : HState V d)

/-- The ridge objective (3.4) on a weighted sample `ν` with responses `r`. -/
def ridgeW {t : ℕ} (h : ℕ) (ν r : Word d t → ℝ) (c : Pat V d t → ℝ) : ℝ :=
  ∑ w, ν w * (linCyl P s c w - r w) ^ 2 + (2⁻¹ : ℝ) ^ (2 * h) * l2sq c

/-- `c` is an exact minimiser of (3.4) among coefficient vectors of order `≤ h`. -/
def IsRidgeMin {t : ℕ} (h : ℕ) (ν r : Word d t → ℝ) (c : Pat V d t → ℝ) : Prop :=
  OrderLE h c ∧ ∀ c', OrderLE h c' → ridgeW P s h ν r c ≤ ridgeW P s h ν r c'

lemma linCyl_add_smul {t : ℕ} (c e : Pat V d t → ℝ) (ε : ℝ) (w : Word d t) :
    linCyl P s (fun x => c x + ε * e x) w = linCyl P s c w + ε * linCyl P s e w := by
  unfold linCyl
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => by ring

lemma linCyl_sub {t : ℕ} (c e : Pat V d t → ℝ) (w : Word d t) :
    linCyl P s (fun x => c x - e x) w = linCyl P s c w - linCyl P s e w := by
  unfold linCyl
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by ring

lemma OrderLE.add_smul {t h : ℕ} {c e : Pat V d t → ℝ} (hc : OrderLE h c) (he : OrderLE h e)
    (ε : ℝ) : OrderLE h (fun x => c x + ε * e x) := fun x hx => by simp [hc x hx, he x hx]

lemma OrderLE.sub {t h : ℕ} {c e : Pat V d t → ℝ} (hc : OrderLE h c) (he : OrderLE h e) :
    OrderLE h (fun x => c x - e x) := fun x hx => by simp [hc x hx, he x hx]

/-- The first-order condition: if `c` minimises (3.4) and `c⁰` has order `≤ h`, then
`∑ ν (Ŷ − r)(p⁰ − Ŷ) + ρ ⟨c, c⁰ − c⟩ ≥ 0`. -/
lemma ridge_first_order {t h : ℕ} {ν r : Word d t → ℝ} (hν : ∀ w, 0 ≤ ν w)
    {c : Pat V d t → ℝ} (hc : IsRidgeMin P s h ν r c) {c0 : Pat V d t → ℝ} (hc0 : OrderLE h c0) :
    0 ≤ ∑ w, ν w * ((linCyl P s c w - r w) * (linCyl P s c0 w - linCyl P s c w))
      + (2⁻¹ : ℝ) ^ (2 * h) * ∑ x, c x * (c0 x - c x) := by
  set ρ : ℝ := (2⁻¹ : ℝ) ^ (2 * h) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  set e : Pat V d t → ℝ := fun x => c0 x - c x with he
  have heo : OrderLE h e := hc0.sub hc.1
  set Gr := ∑ w, ν w * ((linCyl P s c w - r w) * (linCyl P s c0 w - linCyl P s c w))
    + ρ * ∑ x, c x * (c0 x - c x) with hGr
  set Q := ∑ w, ν w * (linCyl P s e w) ^ 2 + ρ * ∑ x, e x ^ 2 with hQ
  have hQ0 : 0 ≤ Q := add_nonneg (sum_nonneg fun w _ => mul_nonneg (hν w) (sq_nonneg _))
    (mul_nonneg hρ0 (sum_nonneg fun x _ => sq_nonneg _))
  have hexp : ∀ ε : ℝ, ridgeW P s h ν r (fun x => c x + ε * e x)
      = ridgeW P s h ν r c + 2 * ε * Gr + ε ^ 2 * Q := by
    intro ε
    unfold ridgeW l2sq
    simp_rw [linCyl_add_smul]
    have hle : ∀ w, linCyl P s e w = linCyl P s c0 w - linCyl P s c w := fun w =>
      linCyl_sub P s c0 c w
    have e1 : ∀ w, ν w * (linCyl P s c w + ε * linCyl P s e w - r w) ^ 2
        = ν w * (linCyl P s c w - r w) ^ 2
          + 2 * ε * (ν w * ((linCyl P s c w - r w) * (linCyl P s c0 w - linCyl P s c w)))
          + ε ^ 2 * (ν w * (linCyl P s e w) ^ 2) := fun w => by rw [hle]; ring
    have e2 : ∀ x, (c x + ε * e x) ^ 2
        = c x ^ 2 + 2 * ε * (c x * (c0 x - c x)) + ε ^ 2 * e x ^ 2 := fun x => by
      simp only [he]; ring
    simp_rw [e1, e2, sum_add_distrib, ← mul_sum]
    rw [hGr, hQ]
    ring
  by_contra hneg
  push Not at hneg
  set ε : ℝ := -Gr / (Q + 1) with hε
  have hε0 : 0 < ε := div_pos (by linarith) (by linarith)
  have hmin := hc.2 _ (hc.1.add_smul heo ε)
  rw [hexp ε] at hmin
  have h1 : 2 * ε * Gr + ε ^ 2 * Q < 0 := by
    have : ε * (Q + 1) = -Gr := by rw [hε]; field_simp
    nlinarith [mul_pos hε0 hε0]
  linarith

/-- **Nonexpansion of the ridge fit around a reference** (§3.3): for the exact minimiser `c` of
(3.4) and any `c⁰` of order `≤ h`,
`‖Ŷ − p⁰‖_{2,ν} ≤ ‖r − p⁰‖_{2,ν} + 2^{-h} ‖c⁰‖_2`. -/
theorem ridge_compare {t h : ℕ} {ν r : Word d t → ℝ} (hν : ∀ w, 0 ≤ ν w)
    {c : Pat V d t → ℝ} (hc : IsRidgeMin P s h ν r c) {c0 : Pat V d t → ℝ} (hc0 : OrderLE h c0) :
    l2 ν (fun w => linCyl P s c w - linCyl P s c0 w)
      ≤ l2 ν (fun w => r w - linCyl P s c0 w) + (2⁻¹ : ℝ) ^ h * √(l2sq c0) := by
  have hG := ridge_first_order P s hν hc hc0
  set ρ : ℝ := (2⁻¹ : ℝ) ^ (2 * h)
  set D : Word d t → ℝ := fun w => linCyl P s c w - linCyl P s c0 w with hD
  set a := l2 ν (fun w => r w - linCyl P s c0 w)
  set b := l2 ν D
  set δ : Pat V d t → ℝ := fun x => c x - c0 x
  -- the first-order condition in the variables `D`, `δ`
  have key : b ^ 2 + ρ * ∑ x, δ x ^ 2
      ≤ ∑ w, ν w * ((r w - linCyl P s c0 w) * D w) - ρ * ∑ x, c0 x * δ x := by
    rw [show b ^ 2 = ∑ w, ν w * D w ^ 2 from l2_sq hν D]
    have e1 : ∀ w, ν w * ((linCyl P s c w - r w) * (linCyl P s c0 w - linCyl P s c w))
        = -(ν w * D w ^ 2) + ν w * ((r w - linCyl P s c0 w) * D w) := fun w => by
      simp only [hD]; ring
    have e2 : ∀ x, c x * (c0 x - c x) = -(δ x ^ 2) - c0 x * δ x := fun x => by ring
    simp_rw [e1, e2, sum_add_distrib, sum_sub_distrib, sum_neg_distrib] at hG
    linarith
  have hcs1 : ∑ w, ν w * ((r w - linCyl P s c0 w) * D w) ≤ a * b :=
    sum_mul_le_l2_mul_l2 hν _ _
  have hcs2 : -(∑ x, c0 x * δ x) ≤ √(l2sq c0) * √(∑ x, δ x ^ 2) := by
    have := Real.sum_mul_le_sqrt_mul_sqrt univ (fun x => -c0 x) δ
    simp only [neg_mul, sum_neg_distrib, neg_sq] at this
    exact this
  have hρ0 : 0 < ρ := by positivity
  set q := √ρ * √(∑ x, δ x ^ 2)
  set k := √ρ * √(l2sq c0)
  have hq2 : q ^ 2 = ρ * ∑ x, δ x ^ 2 := by
    rw [mul_pow, sq_sqrt hρ0.le, sq_sqrt (sum_nonneg fun x _ => sq_nonneg _)]
  have hkq : -(ρ * ∑ x, c0 x * δ x) ≤ k * q := by
    have : k * q = ρ * (√(l2sq c0) * √(∑ x, δ x ^ 2)) := by
      rw [show k * q = (√ρ * √ρ) * (√(l2sq c0) * √(∑ x, δ x ^ 2)) by ring, mul_self_sqrt hρ0.le]
    rw [this]; nlinarith
  have ha : 0 ≤ a := l2_nonneg _ _
  have hb : 0 ≤ b := l2_nonneg _ _
  have hq : 0 ≤ q := by positivity
  have hk : 0 ≤ k := by positivity
  have hmain : b ^ 2 + q ^ 2 ≤ a * b + k * q := by rw [hq2]; linarith
  have hbk : b ≤ a + k := by
    by_contra hlt
    push Not at hlt
    have hb0 : 0 < b := lt_of_le_of_lt (add_nonneg ha hk) hlt
    rcases le_total q b with hqb | hqb
    · nlinarith [mul_le_mul_of_nonneg_left hqb hk, mul_pos (sub_pos.mpr hlt) hb0]
    · have hqk : 0 < q - k := by linarith
      nlinarith [mul_pos hqk (lt_of_lt_of_le hb0 hqb), mul_nonneg (by linarith : (0:ℝ) ≤ b - a) hb]
  have hk' : k = (2⁻¹ : ℝ) ^ h * √(l2sq c0) := by
    show √ρ * √(l2sq c0) = _
    rw [show ρ = ((2⁻¹ : ℝ) ^ h) ^ 2 by rw [← pow_mul, mul_comm], sqrt_sq (by positivity)]
  rw [← hk']
  exact hbk

/-- `‖c‖₂ ≤ ‖c‖₁`. -/
lemma sqrt_l2sq_le_l1 {ι : Type*} [Fintype ι] (α : ι → ℝ) : √(l2sq α) ≤ l1 α := by
  rw [sqrt_le_left (l1_nonneg α)]
  unfold l2sq l1
  calc ∑ c, α c ^ 2 = ∑ c, |α c| ^ 2 := sum_congr rfl fun c _ => (sq_abs _).symm
    _ ≤ (∑ c, |α c|) ^ 2 := by
        rw [sq, sum_mul_sum]
        have : ∑ c, |α c| ^ 2 = ∑ c, |α c| * |α c| := sum_congr rfl fun c _ => sq _
        rw [this]
        exact sum_le_sum fun c _ => single_le_sum (f := fun j => |α c| * |α j|)
          (fun j _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mem_univ c)

/-- **Comparison with zero**: `‖c‖₁ ≤ √#{order ≤ h} · 2^h · r̄` when `|r| ≤ r̄` on the sample and
`ν(1) ≤ 1`. -/
theorem ridge_l1_le {t h : ℕ} {ν r : Word d t → ℝ} (hν : ∀ w, 0 ≤ ν w) (hν1 : ∑ w, ν w ≤ 1)
    {rb : ℝ} (hrb : 0 ≤ rb) (hr : ∀ w, ν w ≠ 0 → |r w| ≤ rb)
    {c : Pat V d t → ℝ} (hc : IsRidgeMin P s h ν r c) :
    l1 c ≤ √(#{c : Pat V d t | order c ≤ h} : ℝ) * (2 ^ h * rb) := by
  have h0 := hc.2 0 (fun _ _ => rfl)
  have hz : ridgeW P s h ν r 0 = ∑ w, ν w * r w ^ 2 := by
    simp [ridgeW, linCyl, l2sq]
  rw [hz] at h0
  have hr2 : ∑ w, ν w * r w ^ 2 ≤ rb ^ 2 := by
    calc ∑ w, ν w * r w ^ 2 ≤ ∑ w, ν w * rb ^ 2 := sum_le_sum fun w _ => by
          by_cases hw : ν w = 0
          · simp [hw]
          · apply mul_le_mul_of_nonneg_left _ (hν w)
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hr w hw) 2
      _ = (∑ w, ν w) * rb ^ 2 := by rw [sum_mul]
      _ ≤ 1 * rb ^ 2 := mul_le_mul_of_nonneg_right hν1 (sq_nonneg _)
      _ = rb ^ 2 := one_mul _
  have hfit : 0 ≤ ∑ w, ν w * (linCyl P s c w - r w) ^ 2 :=
    sum_nonneg fun w _ => mul_nonneg (hν w) (sq_nonneg _)
  have hpen : (2⁻¹ : ℝ) ^ (2 * h) * l2sq c ≤ rb ^ 2 := by unfold ridgeW at h0; linarith
  have h22 : (2 : ℝ) ^ (2 * h) * (2⁻¹ : ℝ) ^ (2 * h) = 1 := by rw [← mul_pow]; norm_num
  have hl2 : l2sq c ≤ (2 ^ h * rb) ^ 2 := by
    calc l2sq c = (2 : ℝ) ^ (2 * h) * ((2⁻¹ : ℝ) ^ (2 * h) * l2sq c) := by
          rw [← mul_assoc, h22, one_mul]
      _ ≤ (2 : ℝ) ^ (2 * h) * rb ^ 2 := mul_le_mul_of_nonneg_left hpen (by positivity)
      _ = (2 ^ h * rb) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm h 2]
  refine (l1_le_sqrt_card_mul_l2 c hc.1).trans (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _))
  calc √(l2sq c) ≤ √((2 ^ h * rb) ^ 2) := sqrt_le_sqrt hl2
    _ = 2 ^ h * rb := sqrt_sq (by positivity)

/-- The paper's form `‖c‖₁ ≤ A_h` for responses `|r| ≤ 3` at depths `t ≤ |V| + 1`. -/
theorem ridge_l1_le_A {t h : ℕ} (ht : t ≤ Fintype.card V + 1) {ν r : Word d t → ℝ}
    (hν : ∀ w, 0 ≤ ν w) (hν1 : ∑ w, ν w ≤ 1) (hr : ∀ w, ν w ≠ 0 → |r w| ≤ 3)
    {c : Pat V d t → ℝ} (hc : IsRidgeMin P s h ν r c) :
    l1 c ≤ Acoef d (Fintype.card V) h := by
  refine (ridge_l1_le P s hν hν1 (by norm_num) hr hc).trans ?_
  have := sqrt_card_mul_le_Acoef (V := V) (d := d) ht h
  have h3 : √(#{c : Pat V d t | order c ≤ h} : ℝ) * (2 ^ h * 3)
      = 3 * (√(#{c : Pat V d t | order c ≤ h} : ℝ) * 2 ^ h) := by ring
  rw [h3]
  unfold Acoef at this ⊢
  have hN : √(#{c : Pat V d t | order c ≤ h} : ℝ)
      ≤ (((d + 1) * (Fintype.card V + 2)) ^ (2 * h + 2) : ℕ) :=
    (sqrt_natCast_le _).trans (by exact_mod_cast card_pat_le_D ht h)
  have : √(#{c : Pat V d t | order c ≤ h} : ℝ) * 2 ^ h
      ≤ (((d + 1) * (Fintype.card V + 2)) ^ (2 * h + 2) : ℕ) * 2 ^ h :=
    mul_le_mul_of_nonneg_right hN (by positivity)
  nlinarith

end CriticalCounting.Walks.HardCore
