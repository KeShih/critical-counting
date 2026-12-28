import CritFPTAS.SCSparseEmitDefs

/-!
# SPARSE-EMIT node [PROD-COV-BOUND] `prod_cov_bound` (PROVED)

Proves `ProdCovBoundStmt` (`SCSparseEmitDefs.lean`, `proof/sparse.md:257`, `proof/pivots.md:85–88`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCSparseEmit
namespace N

open Finset AH

private lemma statChainExp_add (d t : ℕ) (f g : (Fin t → Bool) → ℝ) :
    statChainExp d t (fun I => f I + g I) = statChainExp d t f + statChainExp d t g := by
  unfold statChainExp
  simp only [mul_add, Finset.sum_add_distrib]

private lemma statChainExp_sub (d t : ℕ) (f g : (Fin t → Bool) → ℝ) :
    statChainExp d t (fun I => f I - g I) = statChainExp d t f - statChainExp d t g := by
  unfold statChainExp
  simp only [mul_sub, Finset.sum_sub_distrib]

private lemma abs_prodChainExp_le {d : ℕ} (hd : 2 ≤ d) {t R : ℕ} {β : Type} [Fintype β]
    {ν : Fin (t + R) → β → ℝ} (hν : IsProbFamily ν)
    {f : (Fin t → Bool) × (Fin (t + R) → β) → ℝ} {B : ℝ} (hf : ∀ p, |f p| ≤ B) :
    |prodChainExp d t R ν f| ≤ B := by
  rw [prodChainExp_eq_sum_prodWeight]
  calc |∑ p, prodWeight d t R ν p * f p|
      ≤ ∑ p, |prodWeight d t R ν p * f p| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ p, prodWeight d t R ν p * |f p| :=
        Finset.sum_congr rfl fun p _ => by
          rw [abs_mul, abs_of_nonneg (prodWeight_nonneg hd t R hν p)]
    _ ≤ ∑ p, prodWeight d t R ν p * B :=
        Finset.sum_le_sum fun p _ =>
          mul_le_mul_of_nonneg_left (hf p) (prodWeight_nonneg hd t R hν p)
    _ = (∑ p, prodWeight d t R ν p) * B := (Finset.sum_mul _ _ _).symm
    _ = B := by rw [sum_prodWeight hd t R hν, one_mul]

private lemma abs_indepLaw_exp_le {n : ℕ} {β : Type} [Fintype β] {ν : Fin n → β → ℝ}
    (hν : IsProbFamily ν) {f : (Fin n → β) → ℝ} {B : ℝ} (hf : ∀ ξ, |f ξ| ≤ B) :
    |∑ ξ : Fin n → β, indepLaw ν ξ * f ξ| ≤ B := by
  calc |∑ ξ, indepLaw ν ξ * f ξ|
      ≤ ∑ ξ, |indepLaw ν ξ * f ξ| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ ξ, indepLaw ν ξ * |f ξ| :=
        Finset.sum_congr rfl fun ξ _ => by
          rw [abs_mul, abs_of_nonneg (indepLaw_nonneg hν ξ)]
    _ ≤ ∑ ξ, indepLaw ν ξ * B :=
        Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left (hf ξ) (indepLaw_nonneg hν ξ)
    _ = (∑ ξ, indepLaw ν ξ) * B := (Finset.sum_mul _ _ _).symm
    _ = B := by rw [sum_indepLaw hν, one_mul]

private lemma indepLaw_factor_split {n : ℕ} {β : Type} [Fintype β] {ν : Fin n → β → ℝ}
    (p : Fin n → Prop) [DecidablePred p]
    (F₁ : ({q : Fin n // p q} → β) → ℝ) (G₁ : ({q : Fin n // ¬ p q} → β) → ℝ) :
    ∑ ξ : Fin n → β, indepLaw ν ξ * (F₁ (fun q => ξ q.1) * G₁ (fun q => ξ q.1)) =
      (∑ ξ₁ : {q : Fin n // p q} → β, (∏ q : {q : Fin n // p q}, ν q.1 (ξ₁ q)) * F₁ ξ₁) *
      (∑ ξ₂ : {q : Fin n // ¬ p q} → β, (∏ q : {q : Fin n // ¬ p q}, ν q.1 (ξ₂ q)) * G₁ ξ₂) := by
  let e := Equiv.piEquivPiSubtypeProd p (fun _ => β)
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hterm : ∀ (ξ₁ : {q : Fin n // p q} → β) (ξ₂ : {q : Fin n // ¬ p q} → β),
      indepLaw ν (e.symm (ξ₁, ξ₂)) *
          (F₁ (fun q => e.symm (ξ₁, ξ₂) q.1) * G₁ (fun q => e.symm (ξ₁, ξ₂) q.1)) =
        ((∏ q : {q : Fin n // p q}, ν q.1 (ξ₁ q)) * F₁ ξ₁) *
        ((∏ q : {q : Fin n // ¬ p q}, ν q.1 (ξ₂ q)) * G₁ ξ₂) := by
    intro ξ₁ ξ₂
    have hF : (fun q : {q : Fin n // p q} => e.symm (ξ₁, ξ₂) q.1) = ξ₁ := by
      funext q; simp [e, q.2]
    have hG : (fun q : {q : Fin n // ¬ p q} => e.symm (ξ₁, ξ₂) q.1) = ξ₂ := by
      funext q; simp [e, q.2]
    have hlaw : indepLaw ν (e.symm (ξ₁, ξ₂)) =
        (∏ q : {q : Fin n // p q}, ν q.1 (ξ₁ q)) *
        (∏ q : {q : Fin n // ¬ p q}, ν q.1 (ξ₂ q)) := by
      unfold indepLaw
      rw [← Fintype.prod_subtype_mul_prod_subtype p]
      congr 1
      · exact Finset.prod_congr rfl fun q _ => by simp [e, q.2]
      · exact Finset.prod_congr rfl fun q _ => by simp [e, q.2]
    rw [hF, hG, hlaw]
    ring
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]

private lemma indepLaw_factor_prob {n : ℕ} {β : Type} [Fintype β] {ν : Fin n → β → ℝ}
    (hν : IsProbFamily ν) (p : Fin n → Prop) [DecidablePred p]
    (F₁ : ({q : Fin n // p q} → β) → ℝ) (G₁ : ({q : Fin n // ¬ p q} → β) → ℝ) :
    ∑ ξ : Fin n → β, indepLaw ν ξ * (F₁ (fun q => ξ q.1) * G₁ (fun q => ξ q.1)) =
      (∑ ξ : Fin n → β, indepLaw ν ξ * F₁ (fun q => ξ q.1)) *
      (∑ ξ : Fin n → β, indepLaw ν ξ * G₁ (fun q => ξ q.1)) := by
  have h1 : ∑ ξ₁ : {q : Fin n // p q} → β, (∏ q : {q : Fin n // p q}, ν q.1 (ξ₁ q)) = 1 := by
    rw [← Fintype.prod_sum (fun (q : {q : Fin n // p q}) (x : β) => ν q.1 x)]
    exact Finset.prod_eq_one fun q _ => hν.2 q.1
  have h2 : ∑ ξ₂ : {q : Fin n // ¬ p q} → β, (∏ q : {q : Fin n // ¬ p q}, ν q.1 (ξ₂ q)) = 1 := by
    rw [← Fintype.prod_sum (fun (q : {q : Fin n // ¬ p q}) (x : β) => ν q.1 x)]
    exact Finset.prod_eq_one fun q _ => hν.2 q.1
  have hF := indepLaw_factor_split (ν := ν) p F₁ (fun _ => 1)
  have hG := indepLaw_factor_split (ν := ν) p (fun _ => 1) G₁
  simp only [mul_one, one_mul, h1, h2] at hF hG
  rw [hF, hG]
  exact indepLaw_factor_split p F₁ G₁

private lemma statChainExp_bool_cov {d : ℕ} (hd : 2 ≤ d) (hCov : StatCovExactStmt d)
    {t : ℕ} (l₁ l₂ : Fin t) (h₁ h₂ : Bool → ℝ) :
    statChainExp d t (fun I => h₁ (I l₁) * h₂ (I l₂)) -
      statChainExp d t (fun I => h₁ (I l₁)) * statChainExp d t (fun I => h₂ (I l₂)) =
      (h₁ true - h₁ false) * (h₂ true - h₂ false) *
        (AH.p0 d * (1 - AH.p0 d) * (-(AH.pd d)) ^ natDist l₁.1 l₂.1) := by
  set Δ₁ : ℝ := h₁ true - h₁ false
  set Δ₂ : ℝ := h₂ true - h₂ false
  set c₁ : ℝ := h₁ false + Δ₁ * AH.p0 d
  set c₂ : ℝ := h₂ false + Δ₂ * AH.p0 d
  have hh₁ : ∀ b : Bool, h₁ b = c₁ + Δ₁ * (AH.b2r b - AH.p0 d) := by
    intro b; cases b <;> simp only [AH.b2r, Bool.false_eq_true, ↓reduceIte, c₁, Δ₁] <;> ring
  have hh₂ : ∀ b : Bool, h₂ b = c₂ + Δ₂ * (AH.b2r b - AH.p0 d) := by
    intro b; cases b <;> simp only [AH.b2r, Bool.false_eq_true, ↓reduceIte, c₂, Δ₂] <;> ring
  have hE₁ : statChainExp d t (fun I => AH.b2r (I l₁) - AH.p0 d) = 0 := by
    rw [statChainExp_sub, (hCov t l₁ l₂).1, statChainExp_const hd, sub_self]
  have hE₂ : statChainExp d t (fun I => AH.b2r (I l₂) - AH.p0 d) = 0 := by
    rw [statChainExp_sub, (hCov t l₂ l₁).1, statChainExp_const hd, sub_self]
  have hM₁ : statChainExp d t (fun I => h₁ (I l₁)) = c₁ := by
    simp_rw [hh₁]
    rw [statChainExp_add, statChainExp_const hd, statChainExp_mul_const, hE₁]
    ring
  have hM₂ : statChainExp d t (fun I => h₂ (I l₂)) = c₂ := by
    simp_rw [hh₂]
    rw [statChainExp_add, statChainExp_const hd, statChainExp_mul_const, hE₂]
    ring
  have hprod : (fun I : Fin t → Bool => h₁ (I l₁) * h₂ (I l₂)) =
      fun I => (c₁ * c₂ + c₁ * Δ₂ * (AH.b2r (I l₂) - AH.p0 d)) +
        (c₂ * Δ₁ * (AH.b2r (I l₁) - AH.p0 d) +
          Δ₁ * Δ₂ * ((AH.b2r (I l₁) - AH.p0 d) * (AH.b2r (I l₂) - AH.p0 d))) := by
    funext I; rw [hh₁, hh₂]; ring
  rw [hprod, statChainExp_add, statChainExp_add, statChainExp_add,
    statChainExp_const hd, statChainExp_mul_const, statChainExp_mul_const,
    statChainExp_mul_const, hE₁, hE₂, (hCov t l₁ l₂).2, hM₁, hM₂]
  ring

section Degree

variable {d : ℕ} (hd : 2 ≤ d)
include hd

/-- Geometric covariance decay at rate `qMix R` for window emissions of `(I, ξ)` (`proof/sparse.md:257`, `proof/pivots.md:85–88`). -/
theorem prod_cov_bound_proof (hCov : StatCovExactStmt d) : ProdCovBoundStmt d := by
  intro t R β _ ν hν l₁ l₂ g₁ g₂ M₁ M₂ hM₁ hM₂ hg₁ hg₂
  dsimp only
  set X₁ : (Fin t → Bool) × (Fin (t + R) → β) → ℝ := fun p => g₁ (p.1 l₁) (winSlice p.2 l₁)
  set X₂ : (Fin t → Bool) × (Fin (t + R) → β) → ℝ := fun p => g₂ (p.1 l₂) (winSlice p.2 l₂)
  by_cases hdist : natDist l₁.1 l₂.1 < R
  · have hX₁ : |prodChainExp d t R ν X₁| ≤ M₁ :=
      abs_prodChainExp_le hd hν fun p => hg₁ (p.1 l₁) (winSlice p.2 l₁)
    have hX₂ : |prodChainExp d t R ν X₂| ≤ M₂ :=
      abs_prodChainExp_le hd hν fun p => hg₂ (p.1 l₂) (winSlice p.2 l₂)
    have hX₁₂ : |prodChainExp d t R ν (fun p => X₁ p * X₂ p)| ≤ M₁ * M₂ :=
      abs_prodChainExp_le hd hν fun p => by
        rw [abs_mul]
        exact mul_le_mul (hg₁ _ _) (hg₂ _ _) (abs_nonneg _) hM₁
    have hcov2 : |prodChainExp d t R ν (fun p => X₁ p * X₂ p) -
        prodChainExp d t R ν X₁ * prodChainExp d t R ν X₂| ≤ 2 * M₁ * M₂ := by
      have htri := abs_sub (prodChainExp d t R ν (fun p => X₁ p * X₂ p))
        (prodChainExp d t R ν X₁ * prodChainExp d t R ν X₂)
      have hmul : |prodChainExp d t R ν X₁ * prodChainExp d t R ν X₂| ≤ M₁ * M₂ := by
        rw [abs_mul]
        exact mul_le_mul hX₁ hX₂ (abs_nonneg _) hM₁
      linarith
    have hq1 : 1 ≤ 2 * (qMix R) ^ natDist l₁.1 l₂.1 :=
      one_le_two_mul_qMix_pow (le_of_lt hdist)
    have hq0 : 0 ≤ (qMix R) ^ natDist l₁.1 l₂.1 := pow_nonneg (qMix_nonneg R) _
    nlinarith [mul_nonneg hM₁ hM₂]
  · push Not at hdist
    let p : Fin (t + R) → Prop := fun q => l₁.1 ≤ q.1 ∧ q.1 < l₁.1 + R
    let h₁ : Bool → ℝ := fun b => ∑ ξ : Fin (t + R) → β, indepLaw ν ξ * g₁ b (winSlice ξ l₁)
    let h₂ : Bool → ℝ := fun b => ∑ ξ : Fin (t + R) → β, indepLaw ν ξ * g₂ b (winSlice ξ l₂)
    have hfac : ∀ I : Fin t → Bool,
        ∑ ξ : Fin (t + R) → β, indepLaw ν ξ * (X₁ (I, ξ) * X₂ (I, ξ)) = h₁ (I l₁) * h₂ (I l₂) := by
      intro I
      let F₁ : ({q : Fin (t + R) // p q} → β) → ℝ :=
        fun ξ₁ => g₁ (I l₁) (fun r => ξ₁ ⟨⟨l₁.1 + r.1, by omega⟩, by dsimp [p]; omega⟩)
      let G₁ : ({q : Fin (t + R) // ¬ p q} → β) → ℝ :=
        fun ξ₂ => g₂ (I l₂) (fun r => ξ₂ ⟨⟨l₂.1 + r.1, by omega⟩, by
          dsimp [p]; unfold natDist at hdist; omega⟩)
      have hF₁ : ∀ ξ : Fin (t + R) → β, X₁ (I, ξ) = F₁ (fun q => ξ q.1) := fun _ => rfl
      have hG₁ : ∀ ξ : Fin (t + R) → β, X₂ (I, ξ) = G₁ (fun q => ξ q.1) := fun _ => rfl
      simp_rw [hF₁, hG₁]
      exact indepLaw_factor_prob hν p F₁ G₁
    have hE12 : prodChainExp d t R ν (fun p => X₁ p * X₂ p) =
        statChainExp d t (fun I => h₁ (I l₁) * h₂ (I l₂)) := by
      unfold prodChainExp statChainExp
      exact Finset.sum_congr rfl fun I _ => by rw [hfac I]
    have hE1 : prodChainExp d t R ν X₁ = statChainExp d t (fun I => h₁ (I l₁)) := rfl
    have hE2 : prodChainExp d t R ν X₂ = statChainExp d t (fun I => h₂ (I l₂)) := rfl
    rw [hE12, hE1, hE2, statChainExp_bool_cov hd hCov l₁ l₂ h₁ h₂]
    have hh₁ : ∀ b, |h₁ b| ≤ M₁ := fun b =>
      abs_indepLaw_exp_le hν fun ξ => hg₁ b (winSlice ξ l₁)
    have hh₂ : ∀ b, |h₂ b| ≤ M₂ := fun b =>
      abs_indepLaw_exp_le hν fun ξ => hg₂ b (winSlice ξ l₂)
    have hΔ₁ : |h₁ true - h₁ false| ≤ 2 * M₁ := by
      linarith [abs_sub (h₁ true) (h₁ false), hh₁ true, hh₁ false]
    have hΔ₂ : |h₂ true - h₂ false| ≤ 2 * M₂ := by
      linarith [abs_sub (h₂ true) (h₂ false), hh₂ true, hh₂ false]
    have hp0_pos : 0 < AH.p0 d := AH.p0_pos d
    have hp0_le : AH.p0 d ≤ 1 / 2 := p0_le_half hd
    have hvar_nn : 0 ≤ AH.p0 d * (1 - AH.p0 d) := mul_nonneg hp0_pos.le (by linarith)
    have hvar_le : AH.p0 d * (1 - AH.p0 d) ≤ 1 / 4 := by
      nlinarith [sq_nonneg (AH.p0 d - 1 / 2)]
    have hpd_nn : 0 ≤ AH.pd d := by unfold AH.pd; positivity
    have hpow : (AH.pd d) ^ natDist l₁.1 l₂.1 ≤ (qMix R) ^ natDist l₁.1 l₂.1 :=
      pow_le_pow_left₀ hpd_nn (pd_le_qMix hd R) _
    have hq0 : 0 ≤ (qMix R) ^ natDist l₁.1 l₂.1 := pow_nonneg (qMix_nonneg R) _
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hvar_nn, abs_pow, abs_neg,
      abs_of_nonneg hpd_nn]
    have hΔ12 : |h₁ true - h₁ false| * |h₂ true - h₂ false| ≤ 4 * M₁ * M₂ := by
      calc |h₁ true - h₁ false| * |h₂ true - h₂ false|
          ≤ (2 * M₁) * (2 * M₂) := mul_le_mul hΔ₁ hΔ₂ (abs_nonneg _) (by linarith)
        _ = 4 * M₁ * M₂ := by ring
    have hcoef : |h₁ true - h₁ false| * |h₂ true - h₂ false| * (AH.p0 d * (1 - AH.p0 d)) ≤
        M₁ * M₂ := by
      calc |h₁ true - h₁ false| * |h₂ true - h₂ false| * (AH.p0 d * (1 - AH.p0 d))
          ≤ (4 * M₁ * M₂) * (1 / 4) :=
            mul_le_mul hΔ12 hvar_le hvar_nn (by nlinarith)
        _ = M₁ * M₂ := by ring
    calc |h₁ true - h₁ false| * |h₂ true - h₂ false| *
          (AH.p0 d * (1 - AH.p0 d) * AH.pd d ^ natDist l₁.1 l₂.1)
        = (|h₁ true - h₁ false| * |h₂ true - h₂ false| * (AH.p0 d * (1 - AH.p0 d))) *
            AH.pd d ^ natDist l₁.1 l₂.1 := by ring
      _ ≤ (M₁ * M₂) * (qMix R) ^ natDist l₁.1 l₂.1 :=
          mul_le_mul hcoef hpow (pow_nonneg hpd_nn _) (mul_nonneg hM₁ hM₂)
      _ ≤ 8 * M₁ * M₂ * (qMix R) ^ natDist l₁.1 l₂.1 := by
          nlinarith [mul_nonneg (mul_nonneg hM₁ hM₂) hq0]

end Degree

end N
end SCSparseEmit
end CritFPTAS
