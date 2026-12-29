import CritFPTAS.IntegT4Sub

/-!
# Satisfiability of `ContactIntSpecT`: CHAIN — the projected chain (proved, round 1)

Design: `formalization/reports/I4-design.md` (§3 CHAIN, R1.6).  integration.md §4: "Insert
`U_jU_j^*` at interior cuts, starting from the input side. At each insertion the earlier factors
are contractions, and the exact remaining adjoint yields `b(P)`. By (I14), (I17) the change at one
dart is at most `ε+√(3δ)((n+2)/ε)^{C_θ}`."

* `split_gen` — the splitting identity of `I14.split_identity` for **any** process that evolves by
  table steps from cut `s` on (`proc_eq_sufProd`).
* `ProjFam`, `cutProj` — a family of functions per cut and dart, and the projection at a cut (each
  live prefix is projected with the family of its own end dart; dead prefixes go to `0`).
* `pchain F M u s` — the chain with projections at the cuts `j < s` (cut `0` included);
  `pchain … 0 = tableAgg` (`pchain_zero_eq_tableAgg`).
* `cut_err` — SUB at every dart of a cut gives `|⟨b, X − Π X⟩_μ| ≤ ε √#darts ‖X‖_μ`.
* `pchain_contr` — the chain has live norm `≤ 1` (`cutProj_contr`, `stepF_contr`).
* **`chain_err`** — `|liveInt − V_proj| ≤ h ε √#darts`, where
  `V_proj = ∑_{|w|=h} μ_h(w) 1{live} ⟨v, pchain F M u h h w⟩` (projections at all cuts
  `0, …, h−1`), for every family satisfying SUB at accuracy `ε` (telescoping over `s`, each step
  by `split_gen` and `cut_err`).
-/

set_option linter.unusedSectionVars false

open Finset
open scoped RealInnerProductSpace

namespace CritFPTAS.I4

variable {d : ℕ} {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
  (𝔗 : PublicTable V d)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A process that evolves by table steps from cut `s` on is the continuation of its cut-`s`
value. -/
theorem proc_eq_sufProd (M : TableMats V d 𝔗.k E) (D : (t : ℕ) → Word d t → E) (s : ℕ)
    (hD : ∀ t, s ≤ t → ∀ w : Word d (t + 1),
      D (t + 1) w = tableStep P 𝔗 M (Fin.tail w) (w 0) (D t (Fin.tail w))) :
    ∀ (m : ℕ) (w : Word d (s + m)), D (s + m) w = I14.sufProd P 𝔗 M w (D s (I14.prefixW w))
  | 0, _ => rfl
  | m + 1, w => by
    have h1 : D (s + m + 1) w = tableStep P 𝔗 M (Fin.tail w) (w 0) (D (s + m) (Fin.tail w)) :=
      hD (s + m) (by omega) w
    refine h1.trans ?_
    rw [proc_eq_sufProd M D s hD m (Fin.tail w)]
    rfl

variable [CompleteSpace E]

open Classical in
/-- **The splitting identity for any process evolving by table steps from cut `s`.** -/
theorem split_gen (M : TableMats V d 𝔗.k E) (v : E) (D : (t : ℕ) → Word d t → E) (s : ℕ)
    (hD : ∀ t, s ≤ t → ∀ w : Word d (t + 1),
      D (t + 1) w = tableStep P 𝔗 M (Fin.tail w) (w 0) (D t (Fin.tail w))) (m : ℕ) :
    ∑ w : Word d (s + m), (if P.live w then mass d (s + m) else 0) * ⟪v, D (s + m) w⟫ =
      ∑ p : Word d s, (if P.live p then mass d s else 0) *
        ⟪I14.contVec P 𝔗 M v s m p, D s p⟫ := by
  rw [I14.sum_joinW, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold I14.contVec
  rw [sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [inner_smul_left, ContinuousLinearMap.adjoint_inner_left, proc_eq_sufProd P 𝔗 M D s hD,
    I14.prefixW_joinW, RCLike.conj_to_real]
  by_cases hq : P.live (I14.joinW q p)
  · have hp := I14.live_of_live_joinW P q p hq
    rw [if_pos hq, if_pos hq, if_pos hp, I14.mass_add]
    ring
  · rw [if_neg hq, if_neg hq]
    ring

omit [CompleteSpace E] in
/-- The orthogonal projection does not increase the weighted norm. -/
theorem wP_norm_le {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → ℝ) (hμ : ∀ p, 0 ≤ μ p) {m : ℕ}
    (φ : Fin m → ι → ℝ) (hφ : ∀ k l, ∑ p, μ p * φ k p * φ l p = if k = l then 1 else 0)
    (f : ι → E) : ∑ p, μ p * ‖wP μ φ f p‖ ^ 2 ≤ ∑ p, μ p * ‖f p‖ ^ 2 := by
  have h1 : ∑ p, μ p * ‖f p - wP μ φ f p‖ ^ 2 = ∑ p, μ p * ‖f p‖ ^ 2 -
      2 * ∑ p, μ p * ⟪f p, wP μ φ f p⟫ + ∑ p, μ p * ‖wP μ φ f p‖ ^ 2 := by
    simp only [norm_sub_sq_real, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.mul_sum]
    congr 1; congr 1
    exact Finset.sum_congr rfl fun p _ => by ring
  have h2 : 0 ≤ ∑ p, μ p * ‖f p - wP μ φ f p‖ ^ 2 :=
    Finset.sum_nonneg fun p _ => mul_nonneg (hμ p) (sq_nonneg _)
  rw [sum_inner_wP, sum_norm_wP_sq μ φ hφ] at h1
  rw [sum_norm_wP_sq μ φ hφ]
  simp only [real_inner_self_eq_norm_sq] at h1
  linarith

/-- **A projection family**: per cut `j` and end dart `δ`, finitely many functions on the prefixes
of length `j`. -/
structure ProjFam (V : Type) (d : ℕ) where
  /-- the number of functions -/
  m : ℕ → (Option V × V) → ℕ
  /-- the functions -/
  φ : (j : ℕ) → (δ : Option V × V) → Fin (m j δ) → Word d j → ℝ

omit [CompleteSpace E] in
/-- **The projection at cut `j`**: on each live prefix, the projection of its own end dart; `0` on
dead prefixes. -/
noncomputable def cutProj (F : ProjFam V d) (j : ℕ) (X : Word d j → E) : Word d j → E :=
  fun p => match I14.endDart P p with
    | some δ => wProj P δ (F.φ j δ) X p
    | none => 0

omit [CompleteSpace E] in
/-- **The projected chain** with projections at the cuts `j < s`. -/
noncomputable def pchain (F : ProjFam V d) (M : TableMats V d 𝔗.k E) (u : E) (s : ℕ) :
    (t : ℕ) → Word d t → E
  | 0 => if 0 < s then cutProj P F 0 (fun _ => u) else fun _ => u
  | t + 1 => if t + 1 < s then
      cutProj P F (t + 1) (fun w => tableStep P 𝔗 M (Fin.tail w) (w 0) (pchain F M u s t (Fin.tail w)))
    else fun w => tableStep P 𝔗 M (Fin.tail w) (w 0) (pchain F M u s t (Fin.tail w))

section PChain

omit [CompleteSpace E]

variable (F : ProjFam V d) (M : TableMats V d 𝔗.k E) (u : E)

theorem pchain_zero_eq_tableAgg : ∀ t, pchain P 𝔗 F M u 0 t = tableAgg P 𝔗 u M t
  | 0 => by funext w; simp [pchain, tableAgg]
  | t + 1 => by
    funext w
    simp only [pchain, Nat.not_lt_zero, if_false, tableAgg]
    rw [pchain_zero_eq_tableAgg t]

theorem pchain_succ_of_lt (s : ℕ) : ∀ t, t < s → pchain P 𝔗 F M u (s + 1) t = pchain P 𝔗 F M u s t
  | 0, h => by simp [pchain, h]
  | t + 1, h => by
    have ih := pchain_succ_of_lt s t (by omega)
    simp only [pchain, h, show t + 1 < s + 1 by omega, if_true]
    rw [ih]

/-- One unprojected step. -/
noncomputable def stepF {t : ℕ} (X : Word d t → E) : Word d (t + 1) → E :=
  fun w => tableStep P 𝔗 M (Fin.tail w) (w 0) (X (Fin.tail w))

theorem pchain_succ_self (s : ℕ) :
    pchain P 𝔗 F M u (s + 1) s = cutProj P F s (pchain P 𝔗 F M u s s) := by
  cases s with
  | zero => simp [pchain]
  | succ t =>
    have e := pchain_succ_of_lt P 𝔗 F M u (t + 1) t (by omega)
    simp only [pchain, show t + 1 < t + 1 + 1 by omega, lt_irrefl, if_true, if_false]
    rw [e]

theorem pchain_step_of_le (s t : ℕ) (h : s ≤ t + 1) :
    pchain P 𝔗 F M u s (t + 1) = stepF P 𝔗 M (pchain P 𝔗 F M u s t) := by
  simp only [pchain, show ¬ (t + 1 < s) by omega, if_false]
  rfl

end PChain

section Darts

omit [CompleteSpace E]

open Classical in
/-- The live mass is the sum of the dart masses. -/
theorem liveMass_eq_sum_dartMass {j : ℕ} (p : Word d j) :
    (if P.live p then mass d j else 0) = ∑ δ, dartMass P δ p := by
  unfold dartMass
  cases hp : I14.endDart P p with
  | none =>
    have : ¬ P.live p := by
      unfold DirectedProblem.live
      unfold I14.endDart at hp
      cases hr : P.run p with
      | none => simp
      | some st => simp [hr] at hp
    rw [if_neg this]
    simp
  | some δ₀ =>
    rw [if_pos (I14.live_of_endDart P hp)]
    simp only [Option.some.injEq]
    rw [Finset.sum_ite_eq]
    simp

theorem dartMass_mul_cutProj (F : ProjFam V d) {j : ℕ} (δ : Option V × V) (X : Word d j → E)
    (p : Word d j) (g : E → ℝ) :
    dartMass P δ p * g (cutProj P F j X p) = dartMass P δ p * g (wProj P δ (F.φ j δ) X p) := by
  unfold dartMass
  split_ifs with h
  · simp only [cutProj, h]
  · simp

open Classical in
/-- **The error of one cut**: SUB at every dart of the cut gives
`|⟨b, X − Π X⟩_μ| ≤ ε √#darts ‖X‖_μ`. -/
theorem cut_err (F : ProjFam V d) {j : ℕ} (b X : Word d j → E) {ε : ℝ} (hε : 0 ≤ ε)
    (hsub : ∀ δ, |∑ p, dartMass P δ p * ⟪b p, X p - wProj P δ (F.φ j δ) X p⟫| ≤
      ε * Real.sqrt (∑ p, dartMass P δ p * ‖X p‖ ^ 2)) :
    |∑ p, (if P.live p then mass d j else 0) * ⟪b p, X p - cutProj P F j X p⟫| ≤
      ε * Real.sqrt (Fintype.card (Option V × V)) *
        Real.sqrt (∑ p, (if P.live p then mass d j else 0) * ‖X p‖ ^ 2) := by
  have e1 : ∑ p, (if P.live p then mass d j else 0) * ⟪b p, X p - cutProj P F j X p⟫ =
      ∑ δ, ∑ p, dartMass P δ p * ⟪b p, X p - wProj P δ (F.φ j δ) X p⟫ := by
    simp only [liveMass_eq_sum_dartMass P, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun p _ => ?_
    exact dartMass_mul_cutProj P F δ X p (fun y => ⟪b p, X p - y⟫)
  have e2 : ∑ p, (if P.live p then mass d j else 0) * ‖X p‖ ^ 2 =
      ∑ δ, ∑ p, dartMass P δ p * ‖X p‖ ^ 2 := by
    simp only [liveMass_eq_sum_dartMass P, Finset.sum_mul]
    exact Finset.sum_comm
  rw [e1, e2]
  have ha : ∀ δ, 0 ≤ ∑ p, dartMass P δ p * ‖X p‖ ^ 2 := fun δ =>
    Finset.sum_nonneg fun p _ => mul_nonneg (dartMass_nonneg P δ p) (sq_nonneg _)
  calc |∑ δ, ∑ p, dartMass P δ p * ⟪b p, X p - wProj P δ (F.φ j δ) X p⟫|
      ≤ ∑ δ, |∑ p, dartMass P δ p * ⟪b p, X p - wProj P δ (F.φ j δ) X p⟫| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ δ, ε * Real.sqrt (∑ p, dartMass P δ p * ‖X p‖ ^ 2) := Finset.sum_le_sum fun δ _ => hsub δ
    _ = ε * ∑ δ, 1 * Real.sqrt (∑ p, dartMass P δ p * ‖X p‖ ^ 2) := by
        rw [Finset.mul_sum]; simp
    _ ≤ ε * (Real.sqrt (∑ _δ : Option V × V, (1 : ℝ) ^ 2) *
          Real.sqrt (∑ δ, Real.sqrt (∑ p, dartMass P δ p * ‖X p‖ ^ 2) ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) hε
    _ = _ := by
        simp only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
          Real.sq_sqrt (ha _)]
        ring

theorem card_letter_eq : Fintype.card (Letter d) = d.factorial * d := by
  simp [Letter, Fintype.card_prod, Fintype.card_perm]

open Classical in
/-- The projection at a cut does not increase the live norm. -/
theorem cutProj_contr (F : ProjFam V d) (hF : ∀ j δ, WOrtho P δ (F.φ j δ)) {j : ℕ}
    (X : Word d j → E) :
    ∑ p, (if P.live p then mass d j else 0) * ‖cutProj P F j X p‖ ^ 2 ≤
      ∑ p, (if P.live p then mass d j else 0) * ‖X p‖ ^ 2 := by
  simp only [liveMass_eq_sum_dartMass P, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun p δ => dartMass P δ p * ‖X p‖ ^ 2)]
  refine Finset.sum_le_sum fun δ _ => ?_
  have e : ∀ p, dartMass P δ p * ‖cutProj P F j X p‖ ^ 2 =
      dartMass P δ p * ‖wProj P δ (F.φ j δ) X p‖ ^ 2 := fun p =>
    dartMass_mul_cutProj P F δ X p (fun y => ‖y‖ ^ 2)
  simp only [e]
  exact wP_norm_le (dartMass P δ) (dartMass_nonneg P δ) (F.φ j δ) (hF j δ) X

open Classical in
/-- One table step does not increase the live norm. -/
theorem stepF_contr (hd : 1 ≤ d) (M : TableMats V d 𝔗.k E) (hM : ∀ t p c ℓ o, ‖M t p c ℓ o‖ ≤ 1) {t : ℕ}
    (X : Word d t → E) :
    ∑ w, (if P.live w then mass d (t + 1) else 0) * ‖stepF P 𝔗 M X w‖ ^ 2 ≤
      ∑ p, (if P.live p then mass d t else 0) * ‖X p‖ ^ 2 := by
  rw [I14.sum_word_succ]
  have hm : 0 ≤ mass d (t + 1) := by unfold mass; positivity
  calc ∑ ℓ : Letter d, ∑ p : Word d t, (if P.live (Fin.cons ℓ p : Word d (t + 1)) then
          mass d (t + 1) else 0) * ‖stepF P 𝔗 M X (Fin.cons ℓ p)‖ ^ 2
      ≤ ∑ _ℓ : Letter d, ∑ p : Word d t, (if P.live p then mass d (t + 1) else 0) * ‖X p‖ ^ 2 := by
        refine Finset.sum_le_sum fun ℓ _ => Finset.sum_le_sum fun p _ => ?_
        have hst : ‖stepF P 𝔗 M X (Fin.cons ℓ p)‖ ≤ ‖X p‖ := by
          unfold stepF
          simp only [Fin.tail_cons, Fin.cons_zero]
          calc ‖tableStep P 𝔗 M p ℓ (X p)‖ ≤ 1 * ‖X p‖ :=
                (tableStep P 𝔗 M p ℓ).le_of_opNorm_le (tableStep_norm_le P 𝔗 hM p ℓ) _
            _ = ‖X p‖ := one_mul _
        have hsq : ‖stepF P 𝔗 M X (Fin.cons ℓ p)‖ ^ 2 ≤ ‖X p‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hst 2
        by_cases hl : P.live (Fin.cons ℓ p : Word d (t + 1))
        · have hp : P.live p := P.live_of_ext p ℓ hl
          rw [if_pos hl, if_pos hp]
          exact mul_le_mul_of_nonneg_left hsq hm
        · rw [if_neg hl, zero_mul]
          split_ifs
          · exact mul_nonneg hm (sq_nonneg _)
          · simp
    _ = ∑ p : Word d t, (if P.live p then mass d t else 0) * ‖X p‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        have hmass : (Fintype.card (Letter d) : ℝ) * mass d (t + 1) = mass d t := by
          have h0 : ((d.factorial * d : ℕ) : ℝ) ≠ 0 := by
            have : 0 < d.factorial * d := Nat.mul_pos (Nat.factorial_pos d) hd
            exact_mod_cast this.ne'
          have h1 : mass d 1 = ((d.factorial * d : ℕ) : ℝ)⁻¹ := by simp [mass]
          rw [card_letter_eq, I14.mass_add, h1]
          field_simp
        split_ifs
        · rw [← mul_assoc, hmass]
        · simp

end Darts

section ChainErr

open Classical

variable (F : ProjFam V d) (M : TableMats V d 𝔗.k E)

omit [CompleteSpace E] in
theorem pchain_contr (hd : 1 ≤ d) (hF : ∀ j δ, WOrtho P δ (F.φ j δ))
    (hM : ∀ t p c ℓ o, ‖M t p c ℓ o‖ ≤ 1) {u : E} (hu : ‖u‖ ≤ 1) (s : ℕ) :
    ∀ t, ∑ p : Word d t, (if P.live p then mass d t else 0) * ‖pchain P 𝔗 F M u s t p‖ ^ 2 ≤ 1
  | 0 => by
    have hbase : ∑ p : Word d 0, (if P.live p then mass d 0 else 0) * ‖u‖ ^ 2 ≤ 1 := by
      rw [Fintype.sum_unique]
      have hu2 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
      have hm0 : mass d 0 = 1 := by simp [mass]
      split_ifs
      · rw [hm0, one_mul]; exact hu2
      · simp
    simp only [pchain]
    split_ifs
    · exact (cutProj_contr P F hF (fun _ => u)).trans hbase
    · exact hbase
  | t + 1 => by
    have ih := pchain_contr hd hF hM hu s t
    have hstep := (stepF_contr P 𝔗 hd M hM (pchain P 𝔗 F M u s t)).trans ih
    simp only [pchain]
    split_ifs
    · exact (cutProj_contr P F hF _).trans hstep
    · exact hstep

/-- **The error of one cut of the chain** (horizon `s + m`). -/
theorem pchain_diff (hd : 1 ≤ d) (hF : ∀ j δ, WOrtho P δ (F.φ j δ))
    (hM : ∀ t p c ℓ o, ‖M t p c ℓ o‖ ≤ 1) {u v : E} (hu : ‖u‖ ≤ 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hsub : ∀ j δ mm (X : Word d j → E),
      |∑ p, dartMass P δ p * ⟪I14.contVec P 𝔗 M v j mm p, X p - wProj P δ (F.φ j δ) X p⟫| ≤
        ε * Real.sqrt (∑ p, dartMass P δ p * ‖X p‖ ^ 2)) (s m : ℕ) :
    |∑ w : Word d (s + m), (if P.live w then mass d (s + m) else 0) *
        ⟪v, pchain P 𝔗 F M u s (s + m) w⟫ -
      ∑ w : Word d (s + m), (if P.live w then mass d (s + m) else 0) *
        ⟪v, pchain P 𝔗 F M u (s + 1) (s + m) w⟫| ≤
      ε * Real.sqrt (Fintype.card (Option V × V)) := by
  set D : (t : ℕ) → Word d t → E := fun t w => pchain P 𝔗 F M u s t w -
    pchain P 𝔗 F M u (s + 1) t w with hD
  have hDstep : ∀ t, s ≤ t → ∀ w : Word d (t + 1),
      D (t + 1) w = tableStep P 𝔗 M (Fin.tail w) (w 0) (D t (Fin.tail w)) := by
    intro t ht w
    simp only [hD]
    rw [pchain_step_of_le P 𝔗 F M u s t (by omega),
      pchain_step_of_le P 𝔗 F M u (s + 1) t (by omega)]
    simp only [stepF, map_sub]
  have e1 : ∑ w : Word d (s + m), (if P.live w then mass d (s + m) else 0) *
        ⟪v, pchain P 𝔗 F M u s (s + m) w⟫ -
      ∑ w : Word d (s + m), (if P.live w then mass d (s + m) else 0) *
        ⟪v, pchain P 𝔗 F M u (s + 1) (s + m) w⟫ =
      ∑ w : Word d (s + m), (if P.live w then mass d (s + m) else 0) * ⟪v, D (s + m) w⟫ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [hD, inner_sub_right, mul_sub]
  rw [e1, split_gen P 𝔗 M v D s hDstep m]
  have hDs : ∀ p, D s p = pchain P 𝔗 F M u s s p - cutProj P F s (pchain P 𝔗 F M u s s) p := by
    intro p
    simp only [hD, pchain_succ_self]
  simp only [hDs]
  refine (cut_err P F _ _ hε fun δ => hsub s δ m _).trans ?_
  have hc := pchain_contr P 𝔗 F M hd hF hM hu s s
  have : Real.sqrt (∑ p : Word d s, (if P.live p then mass d s else 0) *
      ‖pchain P 𝔗 F M u s s p‖ ^ 2) ≤ 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hc
  calc ε * Real.sqrt (Fintype.card (Option V × V)) * Real.sqrt _ ≤
        ε * Real.sqrt (Fintype.card (Option V × V)) * 1 :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := mul_one _

/-- **CHAIN: the projected chain approximates the live integral**:
`|liveInt − V_proj| ≤ h ε √#darts`. -/
theorem chain_err (hd : 1 ≤ d) (hF : ∀ j δ, WOrtho P δ (F.φ j δ))
    (hM : ∀ t p c ℓ o, ‖M t p c ℓ o‖ ≤ 1) {u v : E} (hu : ‖u‖ ≤ 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hsub : ∀ j δ mm (X : Word d j → E),
      |∑ p, dartMass P δ p * ⟪I14.contVec P 𝔗 M v j mm p, X p - wProj P δ (F.φ j δ) X p⟫| ≤
        ε * Real.sqrt (∑ p, dartMass P δ p * ‖X p‖ ^ 2)) (h : ℕ) :
    |∑ w : Word d h, (if P.live w then mass d h else 0) * ⟪v, tableAgg P 𝔗 u M h w⟫ -
      ∑ w : Word d h, (if P.live w then mass d h else 0) * ⟪v, pchain P 𝔗 F M u h h w⟫| ≤
      h * (ε * Real.sqrt (Fintype.card (Option V × V))) := by
  set H : ℕ → ℝ := fun s => ∑ w : Word d h, (if P.live w then mass d h else 0) *
    ⟪v, pchain P 𝔗 F M u s h w⟫ with hH
  have h0 : ∑ w : Word d h, (if P.live w then mass d h else 0) * ⟪v, tableAgg P 𝔗 u M h w⟫ =
      H 0 := by simp only [hH, pchain_zero_eq_tableAgg]
  rw [h0, show ∑ w : Word d h, (if P.live w then mass d h else 0) *
      ⟪v, pchain P 𝔗 F M u h h w⟫ = H h from rfl, ← Finset.sum_range_sub' H h]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ s ∈ Finset.range h, |H s - H (s + 1)| ≤
        ∑ _s ∈ Finset.range h, ε * Real.sqrt (Fintype.card (Option V × V)) :=
        Finset.sum_le_sum fun s hs => by
          have hs' : s ≤ h := (Finset.mem_range.1 hs).le
          have := pchain_diff P 𝔗 F M hd hF hM hu hε hsub s (h - s)
          rwa [Nat.add_sub_cancel' hs'] at this
    _ = h * (ε * Real.sqrt (Fintype.card (Option V × V))) := by simp

end ChainErr

end CritFPTAS.I4
