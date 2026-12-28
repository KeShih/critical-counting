import CritFPTAS.IntegT4MPS

/-!
# Satisfiability of `ContactIntSpecT`: the MPS objective is bounded by one (round 1)

Design: `formalization/reports/I4-design.md` (R1.7).  integration.md §4 / design report §4.8:
"By Cauchy–Schwarz in `L²(μ)`, each `|C_{j,κ}[k',k]| ≤ 1`", so rounding (RND) needs only
polynomially many bits.

* `card_word_mass`, `card_mass_succ`, `sum_dartMass_le`, `sum_letters_dart` — mass identities.
* `pad_sq_le`, `sum_dm_abs_pad_le` — the padded families have `L²(μ_δ)` norm `≤ 1`.
* `sum_law_prod` — `∑_T ∏ law = 1`.
* `abs_coreC_le` — every core entry has absolute value `≤ 1` (Cauchy–Schwarz over `(ℓ, p)`).
* **`mpsObj_bounded`** — `(mpsObj …).Bounded 1`.
-/

set_option linter.unusedSectionVars false

open Finset
open scoped RealInnerProductSpace

namespace CritFPTAS.I4

variable {d : ℕ} {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
  (𝔗 : PublicTable V d)

theorem card_word_mass (hd : 1 ≤ d) (t : ℕ) :
    (Fintype.card (Word d t) : ℝ) * mass d t = 1 := by
  have h0 : ((d.factorial * d : ℕ) : ℝ) ≠ 0 := by
    have : 0 < d.factorial * d := Nat.mul_pos (Nat.factorial_pos d) hd
    exact_mod_cast this.ne'
  rw [Fintype.card_fun, Fintype.card_fin, card_letter_eq, mass]
  push_cast
  rw [← mul_pow, mul_inv_cancel₀ (by exact_mod_cast h0), one_pow]

theorem dartMass_le_mass {t : ℕ} (δ : Option V × V) (p : Word d t) : dartMass P δ p ≤ mass d t := by
  unfold dartMass; split_ifs
  · exact le_rfl
  · unfold mass; positivity

theorem sum_dartMass_le (hd : 1 ≤ d) {t : ℕ} (δ : Option V × V) :
    ∑ p : Word d t, dartMass P δ p ≤ 1 := by
  calc ∑ p : Word d t, dartMass P δ p ≤ ∑ _p : Word d t, mass d t :=
        Finset.sum_le_sum fun p _ => dartMass_le_mass P δ p
    _ = 1 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_word_mass hd]

variable (F : ProjFam V d) (Mx : ℕ)

theorem pad_sq_le (hF : ∀ j δ, WOrtho P δ (F.φ j δ)) {j : ℕ} (δ : Option V × V) (k : Fin Mx) :
    ∑ p : Word d j, dartMass P δ p * padΦ F Mx j δ k p ^ 2 ≤ 1 := by
  unfold padΦ
  split_ifs with hk
  · have := hF j δ ⟨k.val, hk⟩ ⟨k.val, hk⟩
    simp only [if_true] at this
    rw [← this]
    exact le_of_eq (Finset.sum_congr rfl fun p _ => by ring)
  · simp

theorem sum_dm_abs_pad_le (hd : 1 ≤ d) (hF : ∀ j δ, WOrtho P δ (F.φ j δ)) {j : ℕ}
    (δ : Option V × V) (k : Fin Mx) :
    ∑ p : Word d j, dartMass P δ p * |padΦ F Mx j δ k p| ≤ 1 := by
  have hμ : ∀ p : Word d j, 0 ≤ dartMass P δ p := dartMass_nonneg P δ
  calc ∑ p : Word d j, dartMass P δ p * |padΦ F Mx j δ k p|
      = ∑ p, Real.sqrt (dartMass P δ p) * (Real.sqrt (dartMass P δ p) * |padΦ F Mx j δ k p|) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← mul_assoc, Real.mul_self_sqrt (hμ p)]
    _ ≤ Real.sqrt (∑ p, Real.sqrt (dartMass P δ p) ^ 2) *
        Real.sqrt (∑ p, (Real.sqrt (dartMass P δ p) * |padΦ F Mx j δ k p|) ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ 1 * 1 := by
        refine mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) zero_le_one
        · rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
          refine Real.sqrt_le_sqrt ?_
          simp only [Real.sq_sqrt (hμ _)]
          exact sum_dartMass_le P hd δ
        · rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
          refine Real.sqrt_le_sqrt ?_
          simp only [mul_pow, Real.sq_sqrt (hμ _), sq_abs]
          exact pad_sq_le P F Mx hF δ k
    _ = 1 := one_mul 1

theorem sum_law_prod (t : ℕ) (pr : Option V) (c : V) (ℓ : Letter d) :
    ∑ T ∈ Fintype.piFinset (fun i => 𝔗.supp i t pr c ℓ), ∏ i, (𝔗.law i t pr c ℓ (T i) : ℝ) = 1 := by
  rw [← Finset.prod_univ_sum (fun i => 𝔗.supp i t pr c ℓ)
    (fun i T => (𝔗.law i t pr c ℓ T : ℝ))]
  refine Finset.prod_eq_one fun i _ => ?_
  have := 𝔗.law_sum i t pr c ℓ
  exact_mod_cast this

theorem law_prod_nonneg {t : ℕ} {pr : Option V} {c : V} {ℓ : Letter d} (T : Fin 𝔗.k → List V) :
    0 ≤ ∏ i, (𝔗.law i t pr c ℓ (T i) : ℝ) :=
  Finset.prod_nonneg fun i _ => by exact_mod_cast 𝔗.law_nonneg i t pr c ℓ (T i)

open Classical in
theorem abs_coreC_le_aux (h t : ℕ) (κ : TKey V d) (ω' : Om V Mx) (δ : Option V × V)
    (k : Fin Mx) :
    |coreC P 𝔗 F Mx h t κ ω' (some (δ, k))| ≤
      ∑ ℓ : Letter d, ∑ p : Word d t, if I14.endDart P p = some δ then
        |outC P F Mx h t ω' (Fin.cons ℓ p)| * |padΦ F Mx t δ k p| else 0 := by
  unfold coreC
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  by_cases hp : I14.endDart P p = some δ
  · rw [if_pos hp]
    calc ∑ T ∈ Fintype.piFinset (fun i => 𝔗.supp i t δ.1 δ.2 ℓ),
          |if I14.endDart P p = some δ ∧ κ = keyOf t δ ℓ (P.report p T) then
            outC P F Mx h t ω' (Fin.cons ℓ p) * (∏ i, (𝔗.law i t δ.1 δ.2 ℓ (T i) : ℝ)) *
              padΦ F Mx t δ k p else 0|
        ≤ ∑ T ∈ Fintype.piFinset (fun i => 𝔗.supp i t δ.1 δ.2 ℓ),
          |outC P F Mx h t ω' (Fin.cons ℓ p)| * |padΦ F Mx t δ k p| *
            (∏ i, (𝔗.law i t δ.1 δ.2 ℓ (T i) : ℝ)) := by
          refine Finset.sum_le_sum fun T _ => ?_
          have hL := law_prod_nonneg 𝔗 (t := t) (pr := δ.1) (c := δ.2) (ℓ := ℓ) T
          split_ifs
          · rw [abs_mul, abs_mul, abs_of_nonneg hL]; ring_nf; exact le_rfl
          · rw [abs_zero]; positivity
      _ = |outC P F Mx h t ω' (Fin.cons ℓ p)| * |padΦ F Mx t δ k p| := by
          rw [← Finset.mul_sum, sum_law_prod, mul_one]
  · rw [if_neg hp]
    refine le_of_eq (Finset.sum_eq_zero fun T _ => ?_)
    rw [if_neg (fun h => hp h.1), abs_zero]

theorem card_mass_succ (hd : 1 ≤ d) (t : ℕ) :
    (Fintype.card (Letter d) : ℝ) * mass d (t + 1) = mass d t := by
  have h0 : ((d.factorial * d : ℕ) : ℝ) ≠ 0 := by
    have : 0 < d.factorial * d := Nat.mul_pos (Nat.factorial_pos d) hd
    exact_mod_cast this.ne'
  have h1 : mass d 1 = ((d.factorial * d : ℕ) : ℝ)⁻¹ := by simp [mass]
  rw [card_letter_eq, I14.mass_add, h1]
  field_simp

open Classical in
/-- `∑_ℓ ∑_p 1{dart p = δ} mass(t+1) g(p) = ∑_p dartMass δ p g(p)`. -/
theorem sum_letters_dart (hd : 1 ≤ d) {t : ℕ} (δ : Option V × V) (g : Word d t → ℝ) :
    ∑ _ℓ : Letter d, ∑ p : Word d t, (if I14.endDart P p = some δ then mass d (t + 1) * g p else 0)
      = ∑ p : Word d t, dartMass P δ p * g p := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold dartMass
  split_ifs
  · rw [← mul_assoc, card_mass_succ hd]
  · simp

open Classical in
/-- **The cores are bounded by one** (Cauchy–Schwarz in `L²(μ)`). -/
theorem abs_coreC_le (hd : 1 ≤ d) (hF : ∀ j δ, WOrtho P δ (F.φ j δ)) (h t : ℕ) (κ : TKey V d)
    (ω' ω : Om V Mx) : |coreC P 𝔗 F Mx h t κ ω' ω| ≤ 1 := by
  cases ω with
  | none => simp [coreC]
  | some x =>
    obtain ⟨δ, k⟩ := x
    refine (abs_coreC_le_aux P 𝔗 F Mx h t κ ω' δ k).trans ?_
    cases ω' with
    | none =>
      calc ∑ ℓ : Letter d, ∑ p : Word d t, (if I14.endDart P p = some δ then
            |outC P F Mx h t none (Fin.cons ℓ p)| * |padΦ F Mx t δ k p| else 0)
          ≤ ∑ _ℓ : Letter d, ∑ p : Word d t, (if I14.endDart P p = some δ then
            mass d (t + 1) * |padΦ F Mx t δ k p| else 0) := by
            refine Finset.sum_le_sum fun ℓ _ => Finset.sum_le_sum fun p _ => ?_
            split_ifs
            · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              simp only [outC]
              have hm : 0 ≤ mass d (t + 1) := by unfold mass; positivity
              split_ifs <;> simp [abs_of_nonneg hm, hm]
            · exact le_rfl
        _ = ∑ p : Word d t, dartMass P δ p * |padΦ F Mx t δ k p| := sum_letters_dart P hd δ _
        _ ≤ 1 := sum_dm_abs_pad_le P F Mx hd hF δ k
    | some y =>
      obtain ⟨δ', k'⟩ := y
      by_cases hth : t + 1 < h
      · have hout : ∀ w : Word d (t + 1), |outC P F Mx h t (some (δ', k')) w| =
            dartMass P δ' w * |padΦ F Mx (t + 1) δ' k' w| := by
          intro w
          simp only [outC, if_pos hth, abs_mul, abs_of_nonneg (dartMass_nonneg P δ' w)]
        simp only [hout]
        set a : Letter d × Word d t → ℝ := fun x => Real.sqrt (dartMass P δ' (Fin.cons x.1 x.2)) *
          |padΦ F Mx (t + 1) δ' k' (Fin.cons x.1 x.2)| with ha
        set b : Letter d × Word d t → ℝ := fun x => Real.sqrt (dartMass P δ' (Fin.cons x.1 x.2)) *
          (if I14.endDart P x.2 = some δ then |padΦ F Mx t δ k x.2| else 0) with hb
        have hμ := fun w : Word d (t + 1) => dartMass_nonneg P δ' w
        have hab : ∀ ℓ p, (if I14.endDart P p = some δ then
            dartMass P δ' (Fin.cons ℓ p) * |padΦ F Mx (t + 1) δ' k' (Fin.cons ℓ p)| *
              |padΦ F Mx t δ k p| else 0) = a (ℓ, p) * b (ℓ, p) := by
          intro ℓ p
          simp only [ha, hb]
          split_ifs
          · rw [show Real.sqrt (dartMass P δ' (Fin.cons ℓ p)) * |padΦ F Mx (t + 1) δ' k' (Fin.cons ℓ p)| *
                (Real.sqrt (dartMass P δ' (Fin.cons ℓ p)) * |padΦ F Mx t δ k p|) =
                (Real.sqrt (dartMass P δ' (Fin.cons ℓ p)) * Real.sqrt (dartMass P δ' (Fin.cons ℓ p))) *
                  |padΦ F Mx (t + 1) δ' k' (Fin.cons ℓ p)| * |padΦ F Mx t δ k p| by ring,
              Real.mul_self_sqrt (hμ _)]
          · simp
        simp only [hab]
        rw [← Fintype.sum_prod_type' (f := fun ℓ p => a (ℓ, p) * b (ℓ, p))]
        refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
        have hA : ∑ x, a x ^ 2 ≤ 1 := by
          simp only [ha, mul_pow, Real.sq_sqrt (hμ _), sq_abs]
          rw [Fintype.sum_prod_type' (f := fun ℓ p => dartMass P δ' (Fin.cons ℓ p) *
            padΦ F Mx (t + 1) δ' k' (Fin.cons ℓ p) ^ 2)]
          calc _ = ∑ w : Word d (t + 1), dartMass P δ' w * padΦ F Mx (t + 1) δ' k' w ^ 2 :=
                (I14.sum_word_succ t (fun w => dartMass P δ' w * padΦ F Mx (t + 1) δ' k' w ^ 2)).symm
            _ ≤ 1 := pad_sq_le P F Mx hF δ' k'
        have hB : ∑ x, b x ^ 2 ≤ 1 := by
          simp only [hb, mul_pow, Real.sq_sqrt (hμ _)]
          rw [Fintype.sum_prod_type' (f := fun ℓ p => dartMass P δ' (Fin.cons ℓ p) *
            (if I14.endDart P p = some δ then |padΦ F Mx t δ k p| else 0) ^ 2)]
          calc ∑ ℓ : Letter d, ∑ p : Word d t, dartMass P δ' (Fin.cons ℓ p) *
                (if I14.endDart P p = some δ then |padΦ F Mx t δ k p| else 0) ^ 2
              ≤ ∑ _ℓ : Letter d, ∑ p : Word d t, (if I14.endDart P p = some δ then
                mass d (t + 1) * padΦ F Mx t δ k p ^ 2 else 0) := by
                refine Finset.sum_le_sum fun ℓ _ => Finset.sum_le_sum fun p _ => ?_
                split_ifs
                · rw [sq_abs]
                  exact mul_le_mul_of_nonneg_right (dartMass_le_mass P δ' _) (sq_nonneg _)
                · simp
            _ = ∑ p : Word d t, dartMass P δ p * padΦ F Mx t δ k p ^ 2 :=
                sum_letters_dart P hd δ _
            _ ≤ 1 := pad_sq_le P F Mx hF δ k
        calc Real.sqrt (∑ x, a x ^ 2) * Real.sqrt (∑ x, b x ^ 2) ≤ Real.sqrt 1 * Real.sqrt 1 :=
              mul_le_mul (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB) (Real.sqrt_nonneg _)
                (Real.sqrt_nonneg _)
          _ = 1 := by simp
      · have hout : ∀ w : Word d (t + 1), outC P F Mx h t (some (δ', k')) w = 0 := by
          intro w; simp only [outC, if_neg hth]
        simp [hout]

open Classical in
/-- **The objective of the projected chain has entries bounded by one.** -/
theorem mpsObj_bounded (hd : 1 ≤ d) (hF : ∀ j δ, WOrtho P δ (F.φ j δ)) (h : ℕ) :
    (mpsObj P 𝔗 F Mx h).Bounded 1 := by
  refine ⟨fun e he i j => ?_, fun i => ?_, fun i => ?_⟩
  · rw [mpsObj_ent] at he
    obtain ⟨x, -, hx⟩ := List.mem_map.1 he
    subst hx
    exact abs_coreC_le P 𝔗 F Mx hd hF h x.1 x.2 _ _
  · show |initF P F Mx h ((Fintype.equivFin (Om V Mx)).symm i)| ≤ 1
    generalize (Fintype.equivFin (Om V Mx)).symm i = ω
    cases ω with
    | none =>
      simp only [initF]
      split_ifs
      · have h1 : ∑ p : Word d 0, (if P.live p then mass d 0 else 0) ≤ 1 := by
          calc ∑ p : Word d 0, (if P.live p then mass d 0 else 0) ≤ ∑ _p : Word d 0, mass d 0 :=
                Finset.sum_le_sum fun p _ => by
                  split_ifs
                  · exact le_rfl
                  · unfold mass; positivity
            _ = 1 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_word_mass hd]
        have h0 : 0 ≤ ∑ p : Word d 0, (if P.live p then mass d 0 else 0) :=
          Finset.sum_nonneg fun p _ => by split_ifs <;> simp [mass]
        rw [abs_of_nonneg h0]; exact h1
      · simp
    | some x =>
      obtain ⟨δ, k⟩ := x
      simp only [initF]
      split_ifs
      · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_))
          (sum_dm_abs_pad_le P F Mx hd hF δ k)
        rw [abs_mul, abs_of_nonneg (dartMass_nonneg P δ p)]
      · simp
  · show |finE Mx ((Fintype.equivFin (Om V Mx)).symm i)| ≤ 1
    generalize (Fintype.equivFin (Om V Mx)).symm i = ω
    cases ω <;> simp [finE]

end CritFPTAS.I4
