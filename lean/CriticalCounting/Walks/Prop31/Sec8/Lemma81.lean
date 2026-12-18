import CriticalCounting.Walks.Prop31.Sec8.Sharing

/-!
# Sec8/Lemma81: Lemma 8.1 ("Ordered deletions"), abstract form (B3 S8.11, S8.12, S8.27)

Lane L8. Paper (§8, tex 631–643):

> **Lemma 8.1 (Ordered deletions).** Take a simple word `(X_j)` with `b(N_all) ≤ S` satisfying
> Lemma 5.2 for the inverse polynomial chosen below. … Write `U_j` for the lifted change of its
> angle on also deleting `z_j ∈ N_j`. Let `h_j` be the Green entry from `y` to `z_j` after the fixed
> deletions at this index, before adding `z_j` and ignoring `U`. A blocked endpoint gives zero.
> Under (eq:trial) within the prior range described above,
> `Σ_j ‖U_j u‖²/(h_j+δ) ≼ ‖u‖²`. (eq:sharing)
> We may retain any subset of indices with their original earlier emissions.

`lemma81` proves (eq:sharing) for any retained index set `𝒥` in the abstract Setting-C form, with
the constant `P_8 = 1 + 2(2+2β)² (32 C_2/c_2) a^{-1} δ^{2σ_1-1} P_F`; `lemma81_L` specializes
`δ = e^{-L²}`, `σ_1 = 1/2 - 2/(L²+8)` (so `δ^{2σ_1-1} ≤ e⁴`, the paper's "since `δ^{-4/P_1} ≤ e⁴`").
`lemma81_individual` is the individual bound S8.12 (no partition needed).

The hypotheses are listed in `Sharing.lean`'s docstring and in `STATUS.md`: the S8.21+S8.23 row
hypotheses of the second factor (`hR2`) and the stage sum S8.26 (`hFs`) are §8-internal steps
that are **not** proved in this lane (carried as explicit hypotheses); `hp` (S8.13(a,d)),
`hPc` (cutoff, I-51(b)) are concrete probability bounds supplied at assembly.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real

namespace CriticalCounting.Walks.Prop31.Sec8

open Transport

variable {d : ℕ} {ι : Type} [Fintype ι] {w : ι → ℝ}

/-- **Lemma 8.1 (eq:sharing), abstract form.** -/
theorem lemma81 (hd : 2 ≤ d) (hw : ∀ x, 0 ≤ w x) (Λ : LiftSys ι w) (s : Bool)
    {κ : Type*} (J : Finset κ) (P : κ → CmpData d ι) (H : ∀ j, CmpHyp (P j))
    -- chord comparison (cross-lane: Trial, (eq:J), analytic observation; Lemma 7.1 imported)
    {β γJ Cp γ : ℝ} (hβ : 0 ≤ β)
    (h1 : ∀ j, TrialSub Λ (P j).Y1 β) (h2 : ∀ j, TrialSub Λ (P j).Y2 β)
    (hJ : ∀ j, TrialSub Λ (P j).J γJ)
    (hAO : ∀ j p, (P j).stop p = false → PertHyp w Cp γ (chordR hw Λ s (P j) p))
    (hγ0 : 0 ≤ γ) (hγ : (2 * (2 * (d : ℝ) + 1)) ^ 2 * (d * β ^ 2 + γJ ^ 2) ≤ γ ^ 2)
    (n : ℕ) (hsmall : T71Small n (max (CCh d) Cp) (cCh d) γ)
    -- S8.19 factorization of the chord coefficient
    (Kst Q Qd : κ → Word d → Fin d → ι → ℝ) (hfac : ∀ j y i, (P j).Kch y i = Kst j y i * Q j y i)
    -- classification of the stops
    (tgt ct : κ → Word d → ℝ) (htgt : ∀ j y, tgt j y = 0 ∨ tgt j y = 1)
    (hct : ∀ j y, ct j y = 0 ∨ ct j y = 1)
    (hclass : ∀ j y, tgt j y = 0 → nzStop (P j) y = 1 → ct j y = 1)
    -- S8.21 + S8.23 (second-factor rows, tilted by the target event): OPEN, hypothesis
    {σ1 C2 c2 γ2 : ℝ} (hσ : 0 < σ1) (hσ1 : σ1 ≤ 1 / 2) (B2 : κ → Word d → ι → ℝ)
    (D2 : κ → Word d → Seminorm ℂ (ι → ℂ))
    (hR2 : ∀ j ∈ J, RHyp w C2 c2 γ2 (P j).stop
      (secRow Λ s (Q j) (Qd j) (fun y i => tilt (P j).stop (tgt j) [] n y i ^ σ1) (B2 j) (D2 j))
      [] n)
    (hC2 : 1 ≤ C2) (hc2 : 0 < c2) (hc21 : c2 ≤ 1) (hγ2 : 0 ≤ γ2) (hsm2 : T71Small n C2 c2 γ2)
    -- S8.26 (sum of first-product squares at target stops): OPEN, hypothesis
    {PF : ℝ} (u : ι → ℂ)
    (hFs : ∑ j ∈ J, tE (P j).stop (fun y => tgt j y * nsq w (fwdProc Λ s (Kst j) [] u y)) [] n
      ≤ PF * nsq w u)
    -- S8.13 (target probability ≤ h_j/a) and cutoff mass
    (h : κ → ℝ) (hh : ∀ j ∈ J, 0 ≤ h j) {a δ εc : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hδ : 0 < δ)
    (hp : ∀ j ∈ J, tE (P j).stop (tgt j) [] n ≤ h j / a)
    (hPc : ∀ j ∈ J, tE (P j).stop (ct j) [] n ≤ εc)
    (hcut : (J.card : ℝ) * (2 * (2 + 2 * β) ^ 2 * CprCh d Cp * εc) ≤ δ) :
    ∑ j ∈ J, nsq w (Zc Λ s (P j) u []) / (h j + δ) ≤
      (1 + 2 * (2 + 2 * β) ^ 2 * (32 * C2 / c2) * a⁻¹ * δ ^ (2 * σ1 - 1) * PF) * nsq w u := by
  have hN := nsq_nonneg hw u
  have hCc : 0 ≤ CprCh d Cp := by
    unfold CprCh
    have := cCh_pos hd; have := (one_le_CCh hd).trans (le_max_left (CCh d) Cp)
    positivity
  have hK0 : 0 ≤ 2 * (2 + 2 * β) ^ 2 := by positivity
  have hC2' : 0 ≤ 32 * C2 / c2 := by have : 0 < C2 := by linarith
                                     positivity
  have hcond : ∀ j, condP (P j).stop (tgt j) [] n [] = tE (P j).stop (tgt j) [] n := by
    intro j; simp [condP]
  refine sharing_arith J (nsq w u) hN (fun j => nsq w (Zc Λ s (P j) u []))
    (fun j => tE (P j).stop (fun y => tgt j y * nsq w (fwdProc Λ s (Kst j) [] u y)) [] n)
    (fun j => tE (P j).stop (tgt j) [] n) h (fun j => tE (P j).stop (ct j) [] n)
    hK0 hC2' hCc ha ha1 hδ hσ hσ1 ?_ ?_ hFs ?_ hp hh hPc ?_ hcut
  · intro j hj
    have hsec : ∀ w0 : ι → ℂ, tE (P j).stop (fun y => tgt j y * nsq w (fwdProc Λ (!s) (Q j) [] w0 y))
        [] n ≤ (tE (P j).stop (tgt j) [] n ^ (2 * σ1) * (32 * C2 / c2)) * nsq w w0 := by
      intro w0
      have := second_event hd hw Λ s (P j).stop (htgt j) (Q j) (Qd j) (B2 j) (D2 j) hσ [] n
        (hR2 j hj) hC2 hc2 hc21 hγ2 hsm2 w0
      rwa [hcond] at this
    have hS2 : 0 ≤ tE (P j).stop (tgt j) [] n ^ (2 * σ1) * (32 * C2 / c2) :=
      mul_nonneg (Real.rpow_nonneg (tE_nonneg' _ (fun y => by
        rcases htgt j y with h0 | h0 <;> rw [h0] <;> norm_num) _ _) _) hC2'
    have hU := unroll_bound hd hw Λ s (H j) hβ (h1 j) (h2 j) (hJ j) (hAO j) hγ0 hγ n hsmall
      (hfac j) (tgt j) (ct j) (htgt j) (hct j) (hclass j) [] hS2 hsec u
    refine hU.trans (le_of_eq ?_)
    ring
  · intro j _
    exact tE_nonneg' _ (fun y => mul_nonneg (by rcases htgt j y with h0 | h0 <;> rw [h0] <;>
      norm_num) (nsq_nonneg hw _)) _ _
  · intro j _
    exact tE_nonneg' _ (fun y => by rcases htgt j y with h0 | h0 <;> rw [h0] <;> norm_num) _ _
  · intro j _
    exact tE_nonneg' _ (fun y => by rcases hct j y with h0 | h0 <;> rw [h0] <;> norm_num) _ _

/-- **Lemma 8.1 with the paper's parameters** `δ = e^{-L²}`, `σ_1 = 1/2 - 2/(L²+8)`:
`Σ_j ‖U_j u‖²/(h_j+δ) ≤ (1 + 2(2+2β)² (32C_2/c_2) a^{-1} e⁴ P_F) ‖u‖²`. -/
theorem lemma81_L (hd : 2 ≤ d) (hw : ∀ x, 0 ≤ w x) (Λ : LiftSys ι w) (s : Bool)
    {κ : Type*} (J : Finset κ) (P : κ → CmpData d ι) (H : ∀ j, CmpHyp (P j))
    {β γJ Cp γ : ℝ} (hβ : 0 ≤ β)
    (h1 : ∀ j, TrialSub Λ (P j).Y1 β) (h2 : ∀ j, TrialSub Λ (P j).Y2 β)
    (hJ : ∀ j, TrialSub Λ (P j).J γJ)
    (hAO : ∀ j p, (P j).stop p = false → PertHyp w Cp γ (chordR hw Λ s (P j) p))
    (hγ0 : 0 ≤ γ) (hγ : (2 * (2 * (d : ℝ) + 1)) ^ 2 * (d * β ^ 2 + γJ ^ 2) ≤ γ ^ 2)
    (n : ℕ) (hsmall : T71Small n (max (CCh d) Cp) (cCh d) γ)
    (Kst Q Qd : κ → Word d → Fin d → ι → ℝ) (hfac : ∀ j y i, (P j).Kch y i = Kst j y i * Q j y i)
    (tgt ct : κ → Word d → ℝ) (htgt : ∀ j y, tgt j y = 0 ∨ tgt j y = 1)
    (hct : ∀ j y, ct j y = 0 ∨ ct j y = 1)
    (hclass : ∀ j y, tgt j y = 0 → nzStop (P j) y = 1 → ct j y = 1)
    (L : ℝ) {C2 c2 γ2 : ℝ} (B2 : κ → Word d → ι → ℝ) (D2 : κ → Word d → Seminorm ℂ (ι → ℂ))
    (hR2 : ∀ j ∈ J, RHyp w C2 c2 γ2 (P j).stop
      (secRow Λ s (Q j) (Qd j)
        (fun y i => tilt (P j).stop (tgt j) [] n y i ^ (1 / 2 - 2 / (L ^ 2 + 8))) (B2 j) (D2 j))
      [] n)
    (hC2 : 1 ≤ C2) (hc2 : 0 < c2) (hc21 : c2 ≤ 1) (hγ2 : 0 ≤ γ2) (hsm2 : T71Small n C2 c2 γ2)
    {PF : ℝ} (hPF : 0 ≤ PF) (u : ι → ℂ)
    (hFs : ∑ j ∈ J, tE (P j).stop (fun y => tgt j y * nsq w (fwdProc Λ s (Kst j) [] u y)) [] n
      ≤ PF * nsq w u)
    (h : κ → ℝ) (hh : ∀ j ∈ J, 0 ≤ h j) {a εc : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hp : ∀ j ∈ J, tE (P j).stop (tgt j) [] n ≤ h j / a)
    (hPc : ∀ j ∈ J, tE (P j).stop (ct j) [] n ≤ εc)
    (hcut : (J.card : ℝ) * (2 * (2 + 2 * β) ^ 2 * CprCh d Cp * εc) ≤ Real.exp (-L ^ 2))
    (hL : 8 < L ^ 2) :
    ∑ j ∈ J, nsq w (Zc Λ s (P j) u []) / (h j + Real.exp (-L ^ 2)) ≤
      (1 + 2 * (2 + 2 * β) ^ 2 * (32 * C2 / c2) * a⁻¹ * Real.exp 4 * PF) * nsq w u := by
  have hσ : 0 < 1 / 2 - 2 / (L ^ 2 + 8) := by
    have : 2 / (L ^ 2 + 8) < 1 / 2 := by rw [div_lt_iff₀ (by positivity)]; linarith
    linarith
  have hσ1 : 1 / 2 - 2 / (L ^ 2 + 8) ≤ 1 / 2 := by
    have : 0 ≤ 2 / (L ^ 2 + 8) := by positivity
    linarith
  have h0 := lemma81 hd hw Λ s J P H hβ h1 h2 hJ hAO hγ0 hγ n hsmall Kst Q Qd hfac tgt ct htgt hct
    hclass hσ hσ1 B2 D2 hR2 hC2 hc2 hc21 hγ2 hsm2 u hFs h hh ha ha1 (Real.exp_pos _) hp hPc hcut
  refine h0.trans (mul_le_mul_of_nonneg_right ?_ (nsq_nonneg hw u))
  have hX : 0 ≤ 2 * (2 + 2 * β) ^ 2 * (32 * C2 / c2) * a⁻¹ := by
    have : 0 < C2 := by linarith
    have := inv_nonneg.mpr ha.le
    positivity
  have := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (delta_pow_le L) hX) hPF
  linarith

/-- **S8.12 (individual bound)** for one target, rooted at `[]`:
`‖U_j u‖² ≤ C'_ch (2+2β)² ‖u‖² · P(nonzero stop)`. -/
theorem lemma81_individual (hd : 2 ≤ d) (hw : ∀ x, 0 ≤ w x) (Λ : LiftSys ι w) (s : Bool)
    {P : CmpData d ι} (H : CmpHyp P) {β γJ Cp γ : ℝ} (hβ : 0 ≤ β)
    (h1 : TrialSub Λ P.Y1 β) (h2 : TrialSub Λ P.Y2 β) (hJ : TrialSub Λ P.J γJ)
    (hAO : ∀ p, P.stop p = false → PertHyp w Cp γ (chordR hw Λ s P p))
    (hγ0 : 0 ≤ γ) (hγ : (2 * (2 * (d : ℝ) + 1)) ^ 2 * (d * β ^ 2 + γJ ^ 2) ≤ γ ^ 2)
    (n : ℕ) (hsmall : T71Small n (max (CCh d) Cp) (cCh d) γ) (u : ι → ℂ) :
    nsq w ((Λ.Lr s (P.Y2 []) - Λ.Lr s (P.Y1 [])) u) ≤
      CprCh d Cp * (2 + 2 * β) ^ 2 * nsq w u * tE P.stop (nzStop P) [] n := by
  have := individual_bound hd hw Λ s H hβ h1 h2 hJ hAO hγ0 hγ n hsmall u []
  simpa [Zc] using this

end CriticalCounting.Walks.Prop31.Sec8
