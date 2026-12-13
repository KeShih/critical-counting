import CriticalCounting.HardCore.Product.Composite

/-!
# The order of `κ`: `kappaStep = O(δ^{1/4})` under the paper's parameter choices

Paper, §2: "Use the same law at precision `L′ = C′[L + (h + 1) log(n + 2)]` for a finer projection
`w_f`" (so the fine precision pays the sup norm of `v_f`: `B δ′ ≤ δ`), "Gram matching compares
its true and empirical `L²` norms within `e^{CS−AS/2} ≤ δ` by taking `A` large enough" (so the
Gram error times the squared coefficient norms is `≤ δ`), the `ν_t, μ_t` are subprobabilities, and
"This proves `‖p_t − F(C(q))‖_{2,ν_t} ≤ C δ^{1/4}`."

* `kappaStep_le`: if `0 ≤ δ ≤ 1`, `B ≥ 1`, `B′ ≥ 0`, `δ′ ≥ 0`, `B √d δ′ ≤ δ`,
  `(B + B′)² √εG ≤ δ` and `m, M ≤ 1`, then
  `kappaStep d m M δ δ′ B B′ εG ≤ kappaConst d · δ^{1/4}` (written `√(√δ)`), with the explicit
  constant `kappaConst d` depending on `d` only.
* `nonlin_of_inputs_order`: the field `nonlin` of `RegressionRun` with `κ = kappaConst d · δ^{1/4}`.

So the explicit `κ` of `nonlin_of_inputs` has the paper's order `C_d δ^{1/4}`.

## Deviations

* The parameter relations are stated as hypotheses in the form used (`B √d δ′ ≤ δ` rather than
  through `L′`); `δ^{1/4}` is written `√(√δ)`.
-/

noncomputable section

namespace CriticalCounting.Product

open CriticalCounting.Nonlinear

/-- `A₁ = 12 + ((8d)^d + 2)(√d + 2)`: `slotErr ≤ A₁ δ`. -/
def slotConst (d : ℕ) : ℝ := 12 + ((8 * (d : ℝ)) ^ d + 2) * (Real.sqrt d + 2)

/-- `A₃ = 6 + 5√d + (5 + 2√d)(2 + √d)`: the pulled clipping bound is `≤ A₃ δ`. -/
def clipConstPull (d : ℕ) : ℝ :=
  6 + 5 * Real.sqrt d + (5 + 2 * Real.sqrt d) * (2 + Real.sqrt d)

/-- The constant of `κ ≤ C_d δ^{1/4}`. -/
def kappaConst (d : ℕ) : ℝ :=
  Real.sqrt (2 * nonlinConst d * (slotConst d
    + Real.sqrt (clipConstPull d) * ((8 * (d : ℝ)) ^ d + 2))) + Real.sqrt 32

lemma nonlinConst_nonneg {d : ℕ} (hd : 2 ≤ d) : 0 ≤ nonlinConst d := by
  have hη := etaD_pos hd
  unfold nonlinConst
  have h1 : 0 ≤ ((2 * Real.pi) ^ d)⁻¹ := by positivity
  have h2 : 0 ≤ (8 + Real.pi) := by positivity
  have h3 : 0 ≤ (4 + 4 * etaD d) ^ d := by positivity
  have h4 : 0 ≤ ∑ i ∈ Finset.range d, (8 * (d : ℝ)) ^ (i + 1) :=
    Finset.sum_nonneg fun i _ => by positivity
  positivity

/-- Elementary consequences of the parameter relations. -/
lemma param_facts {B B' e s δ δ' : ℝ} (hB : 1 ≤ B) (hB' : 0 ≤ B') (he0 : 0 ≤ e) (hs1 : 1 ≤ s)
    (hδ' : 0 ≤ δ') (hfine : B * s * δ' ≤ δ) (hgram : (B + B') ^ 2 * e ≤ δ) :
    B * e ≤ δ ∧ B * B' * e ≤ δ ∧ (B + B') * e ≤ δ ∧ s * δ' ≤ δ ∧ B * δ' ≤ δ ∧ δ' ≤ δ := by
  have hB0 : 0 ≤ B := by linarith
  have hexp : (B + B') ^ 2 = B * B + 2 * (B * B') + B' * B' := by ring
  have hBB := mul_nonneg hB0 hB'
  have hB'B' := mul_nonneg hB' hB'
  have hBsq : B ≤ B * B := le_mul_of_one_le_left hB0 hB
  have hB'2 : B' ≤ B * B' := le_mul_of_one_le_left hB' hB
  have hsq : B + B' ≤ (B + B') ^ 2 := by linarith
  have hBB2 : B ≤ (B + B') ^ 2 := by linarith
  have hBB'2 : B * B' ≤ (B + B') ^ 2 := by linarith
  have h1 := mul_le_mul_of_nonneg_right hBB2 he0
  have h2 := mul_le_mul_of_nonneg_right hBB'2 he0
  have h3 := mul_le_mul_of_nonneg_right hsq he0
  have hsδ'0 : 0 ≤ s * δ' := mul_nonneg (by linarith) hδ'
  have h4 : s * δ' ≤ B * (s * δ') := le_mul_of_one_le_left hsδ'0 hB
  have h5 : B * δ' ≤ B * δ' * s := le_mul_of_one_le_right (mul_nonneg hB0 hδ') hs1
  have h6 : δ' ≤ s * δ' := le_mul_of_one_le_left hδ' hs1
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem kappaStep_le {d : ℕ} (hd : 2 ≤ d) {m M δ δ' B B' εG : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hδ' : 0 ≤ δ') (hB : 1 ≤ B) (hB' : 0 ≤ B')
    (hfine : B * Real.sqrt d * δ' ≤ δ) (hgram : (B + B') ^ 2 * Real.sqrt εG ≤ δ)
    (hm1 : m ≤ 1) (hM1 : M ≤ 1) :
    kappaStep d m M δ δ' B B' εG ≤ kappaConst d * Real.sqrt (Real.sqrt δ) := by
  have he0 : 0 ≤ Real.sqrt εG := Real.sqrt_nonneg _
  have hs1 : 1 ≤ Real.sqrt d := by
    rw [Real.one_le_sqrt]; exact_mod_cast (by omega : 1 ≤ d)
  obtain ⟨hBe, hBBe, hSe, hsδ', hBδ', hδ'δ⟩ := param_facts hB hB' he0 hs1 hδ' hfine hgram
  set s := Real.sqrt d with hs
  set e := Real.sqrt εG with he
  set R : ℝ := (8 * (d : ℝ)) ^ d with hR
  have hR0 : 0 ≤ R := by positivity
  have hB0 : 0 ≤ B := by linarith
  have hs0 : 0 ≤ s := by linarith
  have hsm : Real.sqrt m ≤ 1 := Real.sqrt_le_one.mpr hm1
  have hsM : Real.sqrt M ≤ 1 := Real.sqrt_le_one.mpr hM1
  have hsM0 := Real.sqrt_nonneg M
  have hBe0 : 0 ≤ B * e := mul_nonneg hB0 he0
  have hBBe0 : 0 ≤ B * B' * e := mul_nonneg (mul_nonneg hB0 hB') he0
  have hSe0 : 0 ≤ (B + B') * e := mul_nonneg (by linarith) he0
  have hsδ'0 : 0 ≤ s * δ' := mul_nonneg hs0 hδ'
  have hsδ0 : 0 ≤ s * δ := mul_nonneg hs0 hδ0
  have hBsδ'0 : 0 ≤ B * (s * δ') := mul_nonneg hB0 hsδ'0
  have hBδ'0 : 0 ≤ B * δ' := mul_nonneg hB0 hδ'
  have hRM : R * Real.sqrt M ≤ R := mul_le_of_le_one_right hR0 hsM
  have hRM0 : 0 ≤ R * Real.sqrt M := mul_nonneg hR0 hsM0
  have hfine' : B * (s * δ') ≤ δ := by rw [← mul_assoc]; exact hfine
  -- the slot error
  have hslot : slotErr d m M δ δ' B B' εG ≤ slotConst d * δ := by
    unfold slotErr slotConst
    rw [← hs, ← he, ← hR]
    have hT1 : B * (s * δ') + 5 * δ + δ + (B * (3 + B') + B) * e ≤ 12 * δ := by
      have : (B * (3 + B') + B) * e = 4 * (B * e) + B * B' * e := by ring
      linarith
    have hT1' : 0 ≤ B * (s * δ') + 5 * δ + δ + (B * (3 + B') + B) * e := by
      have : (B * (3 + B') + B) * e = 4 * (B * e) + B * B' * e := by ring
      linarith
    have hT2 : R * Real.sqrt M + δ + B * e ≤ R + 2 := by linarith
    have hT3 : s * δ' + s * δ + (B + B') * e ≤ (s + 2) * δ := by linarith
    have hT3' : 0 ≤ s * δ' + s * δ + (B + B') * e := by linarith
    have h1 := mul_le_mul hsm hT1 hT1' zero_le_one
    have h2 := mul_le_mul hT2 hT3 hT3' (by linarith)
    have e3 : (12 + (R + 2) * (s + 2)) * δ = 1 * (12 * δ) + (R + 2) * ((s + 2) * δ) := by ring
    rw [e3]
    linarith
  -- the clipping bounds
  have hclip : clipBound m M δ δ' B B' εG ≤ 32 * δ := by
    unfold clipBound
    rw [← he]
    have hT : 2 * B * δ' + 5 * δ + (2 * B * B' + 2 * B) * e ≤ 11 * δ := by
      have : (2 * B * B' + 2 * B) * e = 2 * (B * B' * e) + 2 * (B * e) := by ring
      have : 2 * B * δ' = 2 * (B * δ') := by ring
      linarith
    have hT0 : 0 ≤ 2 * B * δ' + 5 * δ + (2 * B * B' + 2 * B) * e := by
      have : (2 * B * B' + 2 * B) * e = 2 * (B * B' * e) + 2 * (B * e) := by ring
      have : 2 * B * δ' = 2 * (B * δ') := by ring
      linarith
    have h1 := mul_le_mul hsm hT hT0 zero_le_one
    have h2 : (3 * Real.sqrt M + 2 * δ + 2 * B * e) * (δ' + δ + (B + B') * e) ≤ 7 * (3 * δ) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
    linarith
  have hclipq : clipBound m M (s * δ) (s * δ') B B' εG ≤ clipConstPull d * δ := by
    unfold clipBound clipConstPull
    rw [← he, ← hs]
    have hT : 2 * B * (s * δ') + 5 * (s * δ) + (2 * B * B' + 2 * B) * e ≤ (6 + 5 * s) * δ := by
      have : (2 * B * B' + 2 * B) * e = 2 * (B * B' * e) + 2 * (B * e) := by ring
      have : 2 * B * (s * δ') = 2 * (B * (s * δ')) := by ring
      have : (6 + 5 * s) * δ = 6 * δ + 5 * (s * δ) := by ring
      linarith
    have hT0 : 0 ≤ 2 * B * (s * δ') + 5 * (s * δ) + (2 * B * B' + 2 * B) * e := by
      have : (2 * B * B' + 2 * B) * e = 2 * (B * B' * e) + 2 * (B * e) := by ring
      have : 2 * B * (s * δ') = 2 * (B * (s * δ')) := by ring
      linarith
    have h1 := mul_le_mul hsm hT hT0 zero_le_one
    have hU : 3 * Real.sqrt M + 2 * (s * δ) + 2 * B * e ≤ 5 + 2 * s := by
      have : s * δ ≤ s * 1 := mul_le_mul_of_nonneg_left hδ1 hs0
      have : 2 * B * e = 2 * (B * e) := by ring
      linarith
    have hW : s * δ' + s * δ + (B + B') * e ≤ (2 + s) * δ := by
      have : (2 + s) * δ = 2 * δ + s * δ := by ring
      linarith
    have h2 := mul_le_mul hU hW (by linarith) (by linarith)
    have e3 : (6 + 5 * s + (5 + 2 * s) * (2 + s)) * δ
        = 1 * ((6 + 5 * s) * δ) + (5 + 2 * s) * ((2 + s) * δ) := by ring
    rw [e3]
    linarith
  have hV : readoutBound d M δ B εG ≤ R + 2 := by
    unfold readoutBound; rw [← he, ← hR]; linarith
  have hV0 : 0 ≤ readoutBound d M δ B εG := by
    unfold readoutBound; rw [← he, ← hR]; linarith
  -- `δ ≤ √δ ≤ √√δ`
  have hr := Real.sqrt_nonneg δ
  have hr1 : Real.sqrt δ ≤ 1 := Real.sqrt_le_one.mpr hδ1
  have hδr : δ ≤ Real.sqrt δ := by
    have h := Real.mul_self_sqrt hδ0
    have : Real.sqrt δ * Real.sqrt δ ≤ Real.sqrt δ * 1 := mul_le_mul_of_nonneg_left hr1 hr
    linarith
  have hrr : Real.sqrt δ ≤ Real.sqrt (Real.sqrt δ) := by
    have h := Real.mul_self_sqrt hr
    have h0 := Real.sqrt_nonneg (Real.sqrt δ)
    have h1 : Real.sqrt (Real.sqrt δ) ≤ 1 := Real.sqrt_le_one.mpr hr1
    have : Real.sqrt (Real.sqrt δ) * Real.sqrt (Real.sqrt δ) ≤ Real.sqrt (Real.sqrt δ) * 1 :=
      mul_le_mul_of_nonneg_left h1 h0
    linarith
  have hC := nonlinConst_nonneg hd
  have hA3 : 0 ≤ clipConstPull d := by
    unfold clipConstPull; rw [← hs]; nlinarith
  have hA1 : 0 ≤ slotConst d := by
    unfold slotConst; rw [← hs, ← hR]; nlinarith
  -- the first summand
  have hin : slotErr d m M δ δ' B B' εG
      + Real.sqrt (clipBound m M (s * δ) (s * δ') B B' εG) * readoutBound d M δ B εG
      ≤ (slotConst d + Real.sqrt (clipConstPull d) * (R + 2)) * Real.sqrt δ := by
    have h1 : Real.sqrt (clipBound m M (s * δ) (s * δ') B B' εG)
        ≤ Real.sqrt (clipConstPull d) * Real.sqrt δ := by
      rw [← Real.sqrt_mul hA3]; exact Real.sqrt_le_sqrt hclipq
    have h2 : Real.sqrt (clipBound m M (s * δ) (s * δ') B B' εG) * readoutBound d M δ B εG
        ≤ Real.sqrt (clipConstPull d) * Real.sqrt δ * (R + 2) :=
      mul_le_mul h1 hV hV0 (mul_nonneg (Real.sqrt_nonneg _) hr)
    have h3 : slotConst d * δ ≤ slotConst d * Real.sqrt δ := mul_le_mul_of_nonneg_left hδr hA1
    have e3 : (slotConst d + Real.sqrt (clipConstPull d) * (R + 2)) * Real.sqrt δ
        = slotConst d * Real.sqrt δ + Real.sqrt (clipConstPull d) * Real.sqrt δ * (R + 2) := by
      ring
    rw [e3]
    linarith
  have h2C : 0 ≤ 2 * nonlinConst d := by linarith
  have hK0 : 0 ≤ 2 * nonlinConst d * (slotConst d + Real.sqrt (clipConstPull d) * (R + 2)) :=
    mul_nonneg h2C (by have := Real.sqrt_nonneg (clipConstPull d); nlinarith)
  have hfirst : Real.sqrt (2 * (nonlinConst d * (slotErr d m M δ δ' B B' εG
      + Real.sqrt (clipBound m M (s * δ) (s * δ') B B' εG) * readoutBound d M δ B εG)))
      ≤ Real.sqrt (2 * nonlinConst d * (slotConst d
          + Real.sqrt (clipConstPull d) * (R + 2))) * Real.sqrt (Real.sqrt δ) := by
    rw [← Real.sqrt_mul hK0]
    apply Real.sqrt_le_sqrt
    have h := mul_le_mul_of_nonneg_left hin h2C
    have e3 : 2 * (nonlinConst d * (slotErr d m M δ δ' B B' εG
        + Real.sqrt (clipBound m M (s * δ) (s * δ') B B' εG) * readoutBound d M δ B εG))
        = 2 * nonlinConst d * (slotErr d m M δ δ' B B' εG
        + Real.sqrt (clipBound m M (s * δ) (s * δ') B B' εG) * readoutBound d M δ B εG) := by
      ring
    rw [e3]
    refine h.trans (le_of_eq ?_)
    ring
  have hsecond : Real.sqrt (clipBound m M δ δ' B B' εG)
      ≤ Real.sqrt 32 * Real.sqrt (Real.sqrt δ) := by
    calc Real.sqrt (clipBound m M δ δ' B B' εG) ≤ Real.sqrt (32 * δ) := Real.sqrt_le_sqrt hclip
      _ = Real.sqrt 32 * Real.sqrt δ := Real.sqrt_mul (by norm_num) _
      _ ≤ Real.sqrt 32 * Real.sqrt (Real.sqrt δ) :=
          mul_le_mul_of_nonneg_left hrr (Real.sqrt_nonneg _)
  unfold kappaStep kappaConst
  rw [← hs, ← hR, add_mul]
  exact add_le_add hfirst hsecond

/-- **The field `nonlin` of `RegressionRun` with `κ = C_d δ^{1/4}`** under the paper's parameter
relations (fine precision pays the coarse coefficient norm, Gram tolerance pays the squared
coefficient norms, masses at most one).  The hypothesis `m ≤ 1` on the empirical mass is a
normalisation: Gram matching of the literal `1` gives only `ν(Ω) ≤ μ(Ω) + εG`, and the paper's
`ν_t = Σ_b ν_{t,b}` is a sum of subprobabilities; a larger mass bound changes only the constant
`kappaConst`. -/
theorem nonlin_of_inputs_order {Ω ι : Type*} [Fintype Ω] [Fintype ι] {d : ℕ} (hd : 2 ≤ d)
    (H : ℕ) (μ ν : ℕ → Ω → ℝ) (hμ : ∀ t ω, 0 ≤ μ t ω) (hν : ∀ t ω, 0 ≤ ν t ω)
    (pull : Ω → Fin d → Option Ω) (φ : ℕ → ι → Ω → ℝ) (cF : ℕ → ι → ℝ) {δ δ' B B' εG m M : ℝ}
    (inputs : ∀ t < H, StepInputs d (μ t) (μ (t + 1)) (ν t) pull (φ t) (φ (t + 1)) (cF t)
      (cF (t + 1)) δ δ' B B' εG m M)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hδ' : 0 ≤ δ') (hB : 1 ≤ B) (hB' : 0 ≤ B')
    (hfine : B * Real.sqrt d * δ' ≤ δ) (hgram : (B + B') ^ 2 * Real.sqrt εG ≤ δ)
    (hm1 : m ≤ 1) (hM1 : M ≤ 1) :
    ∀ t < H, wnorm (ν t) (fun ω => response d pull (fit (φ (t + 1)) (cF (t + 1))) ω
      - fit (φ t) (cF t) ω) ≤ kappaConst d * Real.sqrt (Real.sqrt δ) :=
  fun t ht => (nonlin_of_inputs hd H μ ν hμ hν pull φ cF inputs t ht).trans
    (kappaStep_le hd hδ0 hδ1 hδ' hB hB' hfine hgram hm1 hM1)

end CriticalCounting.Product
