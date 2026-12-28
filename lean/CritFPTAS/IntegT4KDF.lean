import CritFPTAS.IntegT4KDB

/-!
# Satisfiability of `ContactIntSpecT`, KD part 5: the node KD (round 2)

Design: `formalization/reports/I4-design.md` (§3 KD; R2).

**`a5_term_decomp_proof`** has exactly the statement of the node KD (`a5_term_decomp`,
`IntegT4Nodes.lean`).  For each input the joint terms are `termOf` (`IntegT4KD`), indexed by
`TIdx x t` and enumerated by `Fintype.equivFin`.

* identity: `a5C_eq_terms` (`IntegT4KD`);
* well-formedness, `hU = t`, joint table constants, sizes and table bounds: from the shape lemma
  `termOf_shape` (every term is a `kTerm` of a mixture component with a scale `γ·κ·coef`,
  `|γ| ≤ 2`, `|κ| ≤ Kmax`) and `IntegT4KDB`;
* `∑ |σ| ≤ 2·Kmax·(6 + 4|Letter d|)·(ρ + 1)` — the radius enters only through the mixture
  gauges ("dividing out their radii first");
* `m ≤ (6 + 4|Letter d|)(size x + 1)`.
-/

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 256

namespace CritFPTAS

namespace I4

open Finset
open scoped RealInnerProductSpace
open CriticalCounting.Ising.Cost (sizeQ sizeQ_pos sizeQ_mul_le)

variable {d : ℕ}

/-! ## Scale constants -/

section Scales

variable {V : Type} [DecidableEq V] {rt : ℕ} (tab : LocalTable d rt)

/-- A bit bound for the level scales `gamA`, `gamB`. -/
def SGam (d : ℕ) : ℕ := sizeQ (-2 / (d.factorial : ℚ)) + 1

/-- A bit bound for the factors `Kmax`, `Q0`. -/
def SKap : ℕ :=
  sizeQ (Kmax tab) + (sizeQ (Q0 d true true) + sizeQ (Q0 d true false) +
    sizeQ (Q0 d false true) + sizeQ (Q0 d false false))

theorem abs_two_div_fact_le : |(-2 / (d.factorial : ℚ))| ≤ 2 := by
  have h1 : (1 : ℚ) ≤ d.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero d)
  rw [abs_div, abs_neg, abs_two, abs_of_pos (by linarith), div_le_iff₀ (by linarith)]
  linarith

theorem abs_gamA_le (P : DirectedProblem V d) (cmp : Bool) (t : ℕ) : |gamA P cmp t| ≤ 2 := by
  unfold gamA
  split_ifs
  · exact abs_two_div_fact_le
  · simp

theorem abs_gamB_le (P : DirectedProblem V d) (t : ℕ) : |gamB P t| ≤ 2 := by
  unfold gamB
  split_ifs
  · exact abs_two_div_fact_le
  · simp

theorem sizeQ_gamA_le (P : DirectedProblem V d) (cmp : Bool) (t : ℕ) :
    sizeQ (gamA P cmp t) ≤ SGam d := by
  unfold gamA SGam
  split_ifs
  · omega
  · rw [sizeQ_zero']; omega

theorem sizeQ_gamB_le (P : DirectedProblem V d) (t : ℕ) : sizeQ (gamB P t) ≤ SGam d := by
  unfold gamB SGam
  split_ifs
  · omega
  · rw [sizeQ_zero']; omega

theorem QB_le_Kmax (hd : 1 ≤ d) : QB tab ≤ Kmax tab := by
  unfold Kmax
  have hL : 1 ≤ LDq d := by
    unfold LDq
    have : 1 ≤ d.factorial * d := Nat.mul_pos (Nat.factorial_pos d) (by omega)
    exact_mod_cast this
  have := QB_nonneg tab
  nlinarith

theorem abs_Q0_le (hd : 1 ≤ d) (cmp c : Bool) : |Q0 d cmp c| ≤ Kmax tab :=
  (abs_Qq_dead_le tab none c none cmp).trans (QB_le_Kmax tab hd)

theorem abs_Kmax_le (hd : 1 ≤ d) : |Kmax tab| ≤ Kmax tab :=
  (abs_of_pos (Kmax_pos tab hd)).le

theorem sizeQ_Q0_le (cmp c : Bool) : sizeQ (Q0 d cmp c) ≤ SKap tab := by
  unfold SKap
  cases cmp <;> cases c <;> omega

theorem sizeQ_Kmax_le : sizeQ (Kmax tab) ≤ SKap tab := by unfold SKap; omega

end Scales

/-! ## The shape of the joint terms -/

section Shape

variable {V : Type} [Fintype V] [DecidableEq V] {rt : ℕ} (tab : LocalTable d rt)

/-- **Every joint term is a scheduled term of a mixture component**, with a scale
`γ · κ · coef`, `|γ| ≤ 2`, `|κ| ≤ Kmax`, a contractive coefficient of bounded bits, and horizon
`t` or `t + 1`. -/
theorem termOf_shape (hd : 2 ≤ d) (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d)
    {Lv : ℕ} (x : LPair V d Lv) (t : ℕ) (cmp : Bool) (ℓ₀ : Letter d) (i : TIdx x t) :
    ∃ (s' sm h s₀ : ℕ) (c : Bool) (j : Fin (KMix x c sm).len) (ℓs : Letter d) (useStep : Bool)
      (spec : BallView d rt × (Letter d → Bool) → Letter d → ℚ) (γ κ : ℚ),
      termOf tab P tabs x t cmp ℓ₀ i = kTerm tab P tabs t (tabs s') h ((KMix x c sm).comp j) s₀
        ℓs useStep spec (γ * κ * (KMix x c sm).coef j) ∧
      t ≤ h ∧ h ≤ t + 1 ∧ (∀ key ℓ, |spec key ℓ| ≤ 1) ∧
      (∀ key ℓ, sizeQ (spec key ℓ) ≤ SB tab + 1) ∧
      |γ| ≤ 2 ∧ sizeQ γ ≤ SGam d ∧ |κ| ≤ Kmax tab ∧ sizeQ κ ≤ SKap tab := by
  have hd1 : 1 ≤ d := by omega
  rcases i with ⟨c, j⟩ | ⟨c, j⟩ | ⟨ℓ, c, j⟩ | ⟨c, j⟩ | ⟨ℓ, c, j⟩
  · refine ⟨t, t, t, t, c, j, ℓ₀, false, fun _ _ => 0, gamA P cmp t, Q0 d cmp c, rfl, le_rfl,
      by omega, fun _ _ => by simp, fun _ _ => by rw [sizeQ_zero']; omega, abs_gamA_le P cmp t,
      sizeQ_gamA_le P cmp t, abs_Q0_le tab hd1 cmp c, sizeQ_Q0_le tab cmp c⟩
  · refine ⟨t, t, t + 1, t, c, j, ℓ₀, false, specA1 tab cmp c, gamA P cmp t, Kmax tab, rfl,
      by omega, le_rfl, fun key ℓ' => abs_specA1_le tab hd1 cmp c key ℓ', fun key ℓ' => ?_,
      abs_gamA_le P cmp t, sizeQ_gamA_le P cmp t, abs_Kmax_le tab hd1, sizeQ_Kmax_le tab⟩
    have := sizeQ_le_SB tab (cmp, c, ℓ₀, key, ℓ')
    dsimp only at this
    omega
  · refine ⟨t + 1, t + 1, t + 1, t, c, j, ℓ, true, specA2 tab cmp ℓ c, gamA P cmp t, Kmax tab,
      rfl, by omega, le_rfl, fun key ℓ' => abs_specA2_le tab hd1 cmp ℓ c key ℓ',
      fun key ℓ' => ?_, abs_gamA_le P cmp t, sizeQ_gamA_le P cmp t, abs_Kmax_le tab hd1,
      sizeQ_Kmax_le tab⟩
    have := sizeQ_le_SB tab (cmp, c, ℓ, key, ℓ')
    dsimp only at this
    omega
  · refine ⟨t - 1, t - 1, t, t - 1, c, j, ℓ₀, false, specB0 tab cmp c, gamB P t, Kmax tab, rfl,
      le_rfl, by omega, fun key ℓ' => abs_specB0_le tab hd1 cmp c key ℓ', fun key ℓ' => ?_,
      abs_gamB_le P t, sizeQ_gamB_le P t, abs_Kmax_le tab hd1, sizeQ_Kmax_le tab⟩
    have := sizeQ_le_SB tab (cmp, c, ℓ₀, key, ℓ')
    dsimp only at this
    omega
  · refine ⟨t - 1 + 1, t - 1 + 1, t, t - 1, c, j, ℓ, true, specB1 tab cmp ℓ c, gamB P t,
      Kmax tab, rfl, le_rfl, by omega, fun key ℓ' => abs_specB1_le tab hd1 cmp ℓ c key ℓ',
      fun key ℓ' => ?_, abs_gamB_le P t, sizeQ_gamB_le P t, abs_Kmax_le tab hd1,
      sizeQ_Kmax_le tab⟩
    have := sizeQ_le_SB tab (cmp, c, ℓ, key, ℓ')
    dsimp only at this
    omega

/-- The size of a scheduled term. -/
theorem kTerm_size_le (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d) (t : ℕ)
    (𝔗K : PublicTable V d) (h : ℕ) (cp : CPRepT V d) (s₀ : ℕ) (ℓs : Letter d) (useStep : Bool)
    (spec : BallView d rt × (Letter d → Bool) → Letter d → ℚ) (σ : ℚ) :
    (kTerm tab P tabs t 𝔗K h cp s₀ ℓs useStep spec σ).size ≤
      2 * cp.size + SB tab + 3 + h + (tabs t).k + sizeQ σ := by
  show cp.r + (cp.size + SB tab + 3) + h + (tabs t).k +
    ∑ i, (sizeQ (cp.u i) + sizeQ (cp.v i)) + sizeQ σ ≤ _
  have : cp.r + ∑ i, (sizeQ (cp.u i) + sizeQ (cp.v i)) ≤ cp.size := by
    unfold CPRepT.size; omega
  omega

end Shape

/-! ## Sums over the terms -/

section Sums

variable {V : Type} [DecidableEq V] {rt : ℕ} (tab : LocalTable d rt)

theorem sum_sigma_abs_le (m : Bool → MixRepT V d) (f : (c : Bool) → Fin (m c).len → ℚ)
    {Kc ρ : ℚ} (hK : 0 ≤ Kc) (hf : ∀ c j, |f c j| ≤ Kc * |(m c).coef j|)
    (hg : ∀ c, (m c).gauge ≤ ρ + 1) :
    ∑ p : Σ c, Fin (m c).len, |f p.1 p.2| ≤ Kc * (2 * (ρ + 1)) := by
  rw [Fintype.sum_sigma]
  calc ∑ c, ∑ j, |f c j| ≤ ∑ c : Bool, ∑ j, Kc * |(m c).coef j| :=
        Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun j _ => hf c j
    _ = ∑ c : Bool, Kc * (m c).gauge := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← Finset.mul_sum]; rfl
    _ ≤ ∑ _c : Bool, Kc * (ρ + 1) :=
        Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hg c) hK
    _ = Kc * (2 * (ρ + 1)) := by simp [Fintype.sum_bool]; ring

theorem abs_scale_le {γ κ q K : ℚ} (hγ : |γ| ≤ 2) (hκ : |κ| ≤ K) :
    |γ * κ * q| ≤ 2 * K * |q| := by
  rw [abs_mul, abs_mul]
  have := abs_nonneg κ
  have := abs_nonneg q
  have := abs_nonneg γ
  have : |γ| * |κ| ≤ 2 * K := mul_le_mul hγ hκ (abs_nonneg _) (by norm_num)
  exact mul_le_mul_of_nonneg_right this (abs_nonneg _)

variable [Fintype V]

/-- **The total scale of the joint terms is linear in the radius.** -/
theorem sum_abs_sigma_le (hd : 2 ≤ d) (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d)
    {Lv : ℕ} (x : LPair V d Lv) (t : ℕ) (cmp : Bool) (ℓ₀ : Letter d) {ρ : ℕ}
    (hg : ∀ t' : Fin Lv, (x.1 t').gauge ≤ ρ ∧ (x.2 t').gauge ≤ ρ) :
    ∑ i : TIdx x t, |(termOf tab P tabs x t cmp ℓ₀ i).σ| ≤
      2 * Kmax tab * (6 + 4 * (Fintype.card (Letter d) : ℚ)) * ((ρ : ℚ) + 1) := by
  have hd1 : 1 ≤ d := by omega
  have hK : 0 ≤ 2 * Kmax tab := by have := Kmax_pos tab hd1; linarith
  have hgl : ∀ s c, (KMix x c s).gauge ≤ (ρ : ℚ) + 1 := fun s c => KMix_gauge_le hg c s
  have hA0 := sum_sigma_abs_le (fun c => KMix x c t)
    (fun c j => gamA P cmp t * Q0 d cmp c * (KMix x c t).coef j) hK
    (fun c j => abs_scale_le (abs_gamA_le P cmp t) (abs_Q0_le tab hd1 cmp c)) (hgl t)
  have hA1 := sum_sigma_abs_le (fun c => KMix x c t)
    (fun c j => gamA P cmp t * Kmax tab * (KMix x c t).coef j) hK
    (fun c j => abs_scale_le (abs_gamA_le P cmp t) (abs_Kmax_le tab hd1)) (hgl t)
  have hA2 : ∀ ℓ : Letter d, _ := fun ℓ => sum_sigma_abs_le (fun c => KMix x c (t + 1))
    (fun c j => gamA P cmp t * Kmax tab * (KMix x c (t + 1)).coef j) hK
    (fun c j => abs_scale_le (abs_gamA_le P cmp t) (abs_Kmax_le tab hd1)) (hgl (t + 1))
  have hB0 := sum_sigma_abs_le (fun c => KMix x c (t - 1))
    (fun c j => gamB P t * Kmax tab * (KMix x c (t - 1)).coef j) hK
    (fun c j => abs_scale_le (abs_gamB_le P t) (abs_Kmax_le tab hd1)) (hgl (t - 1))
  have hB1 : ∀ ℓ : Letter d, _ := fun ℓ => sum_sigma_abs_le (fun c => KMix x c (t - 1 + 1))
    (fun c j => gamB P t * Kmax tab * (KMix x c (t - 1 + 1)).coef j) hK
    (fun c j => abs_scale_le (abs_gamB_le P t) (abs_Kmax_le tab hd1)) (hgl (t - 1 + 1))
  simp only [Fintype.sum_sum_type]
  have e2 : ∑ q : Letter d × (Σ c, Fin (KMix x c (t + 1)).len),
      |(termOf tab P tabs x t cmp ℓ₀ (.inr (.inr (.inl q)))).σ| ≤
      (Fintype.card (Letter d) : ℚ) * (2 * Kmax tab * (2 * ((ρ : ℚ) + 1))) := by
    rw [Fintype.sum_prod_type]
    calc _ ≤ ∑ _ℓ : Letter d, 2 * Kmax tab * (2 * ((ρ : ℚ) + 1)) :=
          Finset.sum_le_sum fun ℓ _ => hA2 ℓ
      _ = _ := by simp
  have e4 : ∑ q : Letter d × (Σ c, Fin (KMix x c (t - 1 + 1)).len),
      |(termOf tab P tabs x t cmp ℓ₀ (.inr (.inr (.inr (.inr q))))).σ| ≤
      (Fintype.card (Letter d) : ℚ) * (2 * Kmax tab * (2 * ((ρ : ℚ) + 1))) := by
    rw [Fintype.sum_prod_type]
    calc _ ≤ ∑ _ℓ : Letter d, 2 * Kmax tab * (2 * ((ρ : ℚ) + 1)) :=
          Finset.sum_le_sum fun ℓ _ => hB1 ℓ
      _ = _ := by simp
  have e0 : ∑ p : Σ c, Fin (KMix x c t).len,
      |(termOf tab P tabs x t cmp ℓ₀ (.inl p)).σ| ≤ 2 * Kmax tab * (2 * ((ρ : ℚ) + 1)) := hA0
  have e1 : ∑ p : Σ c, Fin (KMix x c t).len,
      |(termOf tab P tabs x t cmp ℓ₀ (.inr (.inl p))).σ| ≤ 2 * Kmax tab * (2 * ((ρ : ℚ) + 1)) :=
    hA1
  have e3 : ∑ p : Σ c, Fin (KMix x c (t - 1)).len,
      |(termOf tab P tabs x t cmp ℓ₀ (.inr (.inr (.inr (.inl p))))).σ| ≤
      2 * Kmax tab * (2 * ((ρ : ℚ) + 1)) := hB0
  have hρ : (0 : ℚ) ≤ ρ := Nat.cast_nonneg ρ
  nlinarith

/-- **The number of joint terms.** -/
theorem card_TIdx_le {Lv : ℕ} (x : LPair V d Lv) (t : ℕ) :
    Fintype.card (TIdx x t) ≤
      (6 + 4 * Fintype.card (Letter d)) * (x.1.size + x.2.size + 1) := by
  have hl : ∀ s, ∑ c : Bool, (KMix x c s).len ≤ 2 * (x.1.size + x.2.size + 1) := by
    intro s
    rw [Fintype.sum_bool]
    have := KMix_len_le x true s
    have := KMix_len_le x false s
    omega
  have cs : ∀ s, Fintype.card (Σ c : Bool, Fin (KMix x c s).len) = ∑ c, (KMix x c s).len := by
    intro s; rw [Fintype.card_sigma]; simp only [Fintype.card_fin]
  have cp : ∀ s, Fintype.card (Letter d × Σ c : Bool, Fin (KMix x c s).len) =
      Fintype.card (Letter d) * ∑ c, (KMix x c s).len := by
    intro s; rw [Fintype.card_prod, cs]
  simp only [Fintype.card_sum]
  simp only [cs, cp]
  have h0 := hl t
  have h1 := hl (t + 1)
  have h2 := hl (t - 1)
  have h3 := hl (t - 1 + 1)
  have h4 := Nat.mul_le_mul_left (Fintype.card (Letter d)) h1
  have h5 := Nat.mul_le_mul_left (Fintype.card (Letter d)) h3
  nlinarith

end Sums

/-! ## The node KD -/

section Final

theorem pow_bound_lin {Y c : ℕ} (hY : 2 ≤ Y) {A : ℕ} (hA : A ≤ c * Y) : A ≤ Y ^ (c + 1) := by
  have hc : c ≤ Y ^ c := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hY c)
  calc A ≤ c * Y := hA
    _ ≤ Y ^ c * Y := Nat.mul_le_mul_right _ hc
    _ = Y ^ (c + 1) := by ring

/-- **Node KD (proved)**: the statement of `a5_term_decomp` (`IntegT4Nodes.lean`), verbatim. -/
theorem a5_term_decomp_proof (hd : 2 ≤ d) {rt : ℕ} (tab : LocalTable d rt) (a CJ : ℝ) (k₀ : ℕ)
    (ha : 0 < a) (hCJ : 0 ≤ CJ) :
    ∃ (a' CJ' : ℝ) (k₀' C₁ : ℕ), 0 < a' ∧ 0 ≤ CJ' ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
      (tabs : ℕ → PublicTable V d) (Lv : ℕ) (x : LPair V d Lv) (t ρ : ℕ) (cmp : Bool),
      (∀ t', TabConst a CJ k₀ (tabs t')) → x.1.Adm → x.2.Adm →
      (∀ t' : Fin Lv, (x.1 t').gauge ≤ ρ ∧ (x.2 t').gauge ≤ ρ) →
      ∃ (m : ℕ) (τ : Fin m → JTerm V d),
        (∀ i, (τ i).Contr ∧ (τ i).hU = t ∧ TabConst a' CJ' k₀' (τ i).tab) ∧
        (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
            (u v : E) (M : TKey V d → E →L[ℝ] E), UnitData u v M →
          a5C hd P (P.tableFactor tab) (evalPairL P tabs x) cmp
              (slice t (readFn P (tabs t) u v M)) = ∑ i, (τ i).val P M u v) ∧
        ∑ i, |((τ i).σ : ℝ)| ≤ (ρ : ℝ) * C₁ + C₁ ∧
        m ≤ (Fintype.card V + x.1.size + x.2.size + 2) ^ C₁ ∧
        (∀ i, (τ i).size ≤ (x.1.size + x.2.size + t + 2) ^ C₁) ∧
        ∀ K Ns mm B : ℕ, (∀ t', TabBound (tabs t') K Ns mm B) → ∀ i,
          ∃ K' Ns' mm' B' : ℕ, TabBound (τ i).tab K' Ns' mm' B' ∧
            tabW d K' Ns' mm' B' ≤ (tabW d K Ns mm B + 2) ^ C₁ := by
  have hd1 : 1 ≤ d := by omega
  set NL := Fintype.card (Letter d) with hNL
  set Cσ : ℕ := ⌈2 * Kmax tab * (6 + 4 * (NL : ℚ))⌉₊ with hCσ
  set CL : ℕ := 6 + 4 * NL with hCL
  set Cc : ℕ := 28 + SB tab + k₀ + SGam d + SKap tab with hCc
  set CW : ℕ := (4 * k₀ + 2) + 1 + qEff d ^ ((2 * k₀ + 1) * (d + 2) ^ (rt + 2)) with hCW
  set C₁ : ℕ := Cσ + (CL + 1) + (Cc + 4) + CW with hC₁
  refine ⟨a, CJ + (CJ + CBc d a (rt + 2)), k₀ + (k₀ + 1), C₁, ha,
    by have := CBc_nonneg d a (rt + 2); positivity, ?_⟩
  intro V _ _ P tabs Lv x t ρ cmp htc h1 h2 hg
  set ℓ₀ : Letter d := (1, ⟨0, by omega⟩) with hℓ₀
  set e := Fintype.equivFin (TIdx x t) with he
  refine ⟨Fintype.card (TIdx x t), fun i => termOf tab P tabs x t cmp ℓ₀ (e.symm i), ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro i
    obtain ⟨s', sm, h, s₀, c, j, ℓs, useStep, spec, γ, κ, heq, hh1, hh2, hs, hsb, -, -, -, -⟩ :=
      termOf_shape tab hd P tabs x t cmp ℓ₀ (e.symm i)
    show (termOf tab P tabs x t cmp ℓ₀ (e.symm i)).Contr ∧
      (termOf tab P tabs x t cmp ℓ₀ (e.symm i)).hU = t ∧
      TabConst a (CJ + (CJ + CBc d a (rt + 2))) (k₀ + (k₀ + 1))
        (termOf tab P tabs x t cmp ℓ₀ (e.symm i)).tab
    rw [heq]
    exact ⟨kTerm_contr tab P tabs t (tabs s') h (KMix_adm h1 h2 c sm j) s₀ ℓs useStep hs hsb _
      hh1 hh2, rfl, tabConst_joint P (rt + 2) ha (htc t) (htc s') s₀ ℓs⟩
  · intro E _ _ _ u v M _
    rw [a5C_eq_terms tab hd P tabs x t cmp ℓ₀ u v M]
    exact (e.symm.sum_comp (fun i => (termOf tab P tabs x t cmp ℓ₀ i).val P M u v)).symm
  · have hsum := sum_abs_sigma_le tab hd P tabs x t cmp ℓ₀ hg
    have hc : ∑ i : Fin (Fintype.card (TIdx x t)),
        |((termOf tab P tabs x t cmp ℓ₀ (e.symm i)).σ : ℝ)| =
        ((∑ i : TIdx x t, |(termOf tab P tabs x t cmp ℓ₀ i).σ| : ℚ) : ℝ) := by
      rw [e.symm.sum_comp (fun i => |((termOf tab P tabs x t cmp ℓ₀ i).σ : ℝ)|)]
      push_cast [Rat.cast_abs]
      rfl
    rw [hc]
    have hCσ' : 2 * Kmax tab * (6 + 4 * (NL : ℚ)) ≤ Cσ := Nat.le_ceil _
    have hρ : (0 : ℚ) ≤ ρ := Nat.cast_nonneg ρ
    have hle : (Cσ : ℚ) ≤ (C₁ : ℚ) := by exact_mod_cast (by omega : Cσ ≤ C₁)
    have h' : ∑ i : TIdx x t, |(termOf tab P tabs x t cmp ℓ₀ i).σ| ≤
        (ρ : ℚ) * (C₁ : ℚ) + (C₁ : ℚ) := by
      have hK0 : 0 ≤ 2 * Kmax tab * (6 + 4 * (NL : ℚ)) := by
        have := Kmax_pos tab hd1; positivity
      calc _ ≤ 2 * Kmax tab * (6 + 4 * (NL : ℚ)) * ((ρ : ℚ) + 1) := hsum
        _ ≤ (C₁ : ℚ) * ((ρ : ℚ) + 1) :=
            mul_le_mul_of_nonneg_right (hCσ'.trans hle) (by linarith)
        _ = (ρ : ℚ) * (C₁ : ℚ) + (C₁ : ℚ) := by ring
    exact_mod_cast h'
  · set Y := Fintype.card V + x.1.size + x.2.size + 2 with hY
    have hY2 : 2 ≤ Y := by omega
    have hcard := card_TIdx_le x t
    have h1' : Fintype.card (TIdx x t) ≤ CL * Y :=
      hcard.trans (Nat.mul_le_mul_left _ (by omega))
    exact (pow_bound_lin hY2 h1').trans (Nat.pow_le_pow_right (by omega) (by omega))
  · intro i
    obtain ⟨s', sm, h, s₀, c, j, ℓs, useStep, spec, γ, κ, heq, hh1, hh2, -, -, -, hγs, -, hκs⟩ :=
      termOf_shape tab hd P tabs x t cmp ℓ₀ (e.symm i)
    show (termOf tab P tabs x t cmp ℓ₀ (e.symm i)).size ≤ _
    rw [heq]
    set Y := x.1.size + x.2.size + t + 2 with hY
    have hY2 : 2 ≤ Y := by omega
    have hsz := kTerm_size_le tab P tabs t (tabs s') h ((KMix x c sm).comp j) s₀ ℓs useStep spec
      (γ * κ * (KMix x c sm).coef j)
    have hcp := (comp_size_le_mix (KMix x c sm) j).trans (KMix_size_le x c sm)
    have hq := (sizeQ_coef_le_mix (KMix x c sm) j).trans (KMix_size_le x c sm)
    have hσ : sizeQ (γ * κ * (KMix x c sm).coef j) ≤
        sizeQ γ + sizeQ κ + sizeQ ((KMix x c sm).coef j) := by
      have := sizeQ_mul_le (γ * κ) ((KMix x c sm).coef j)
      have := sizeQ_mul_le γ κ
      omega
    have hk : (tabs t).k ≤ k₀ := (htc t).1
    have hA : (kTerm tab P tabs t (tabs s') h ((KMix x c sm).comp j) s₀ ℓs useStep spec
        (γ * κ * (KMix x c sm).coef j)).size ≤ (Cc + 3) * Y := by
      have : 2 * ((KMix x c sm).comp j).size + SB tab + 3 + h + (tabs t).k +
          sizeQ (γ * κ * (KMix x c sm).coef j) ≤ 3 * (x.1.size + x.2.size) + t + Cc := by
        rw [hCc]; omega
      have h3 : 3 * (x.1.size + x.2.size) + t + Cc ≤ (Cc + 3) * Y := by rw [hY]; nlinarith
      omega
    exact (pow_bound_lin hY2 hA).trans (Nat.pow_le_pow_right (by omega) (by omega))
  · intro K Ns mm B hTB i
    obtain ⟨s', sm, h, s₀, c, j, ℓs, useStep, spec, γ, κ, heq, -⟩ :=
      termOf_shape tab hd P tabs x t cmp ℓ₀ (e.symm i)
    show ∃ K' Ns' mm' B' : ℕ, TabBound (termOf tab P tabs x t cmp ℓ₀ (e.symm i)).tab K' Ns' mm' B' ∧
      tabW d K' Ns' mm' B' ≤ (tabW d K Ns mm B + 2) ^ C₁
    rw [heq]
    obtain ⟨K', Ns', mm', B', hb, hw⟩ := tabBound_joint P (rt + 2) P.root ℓ₀ (htc t).1
      (htc s').1 (hTB t) (hTB s') s₀ ℓs
    exact ⟨K', Ns', mm', B', hb, hw.trans (Nat.pow_le_pow_right (by omega) (by omega))⟩

end Final

end I4

end CritFPTAS
