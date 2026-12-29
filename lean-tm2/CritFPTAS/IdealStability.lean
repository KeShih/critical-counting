import CritFPTAS.Stability
import CritFPTAS.AngularContraction

/-!
# Unconditional critical stability in the ideal gauge

Source: `proof/algorithm.md` §3, `proof/scale.md` §§1, 5, `proof/angles.md` Lemma 1, and reviewer
V1's remark that with the ideal (non-local) balancing the moment bound follows from angles.md alone.

On a deletion tree, the primal step factor is `a_i = (z/q) ∏_{j<i} z_j/q` and the adjoint one is
`B_i = ∏_{j≥i} z_j/q`; by (A1) their product is `a_i B_i = d (1 - z) = d·occ` (`aStep_mul_Bw`). With
the ideal balancing `b_i = √(B_i / a_i)` the adjoint weight `W = A^∨/D` has `W² = ∏ d·occ` along the
history, which telescopes into the angular product `∏ d√(occ_k occ_{k+1})`. The critical angular
contraction `E_i w_i² ≤ 1` (`angular_contraction`) then bounds every level norm of `W` by
`d λ_c/(1+λ_c)` (`ideal_moment`), and the stability lemma becomes unconditional (`ideal_stability`).

This does **not** discharge HYP-M for the algorithm: the algorithm must know the step factors, and
the ideal ones depend on vacancies. The local rational factors of `proof/scale.md` Theorem 3 are what
the algorithm uses; their moment bound remains a hypothesis of `conditional_counting`.
-/

namespace CritFPTAS

namespace DeletionTree

variable {d N : ℕ} (T : DeletionTree d N)

/-- The primal step factor `a_i = (z/q) ∏_{j<i} z_j/q`. -/
noncomputable def aStep {t : ℕ} (w : Word d t) (π : Equiv.Perm (Fin d)) (i : Fin d) : ℝ :=
  (T.z w / qd d) * ∏ j ∈ Finset.univ.filter (fun j => j < i), T.zc w π j / qd d

open Classical in
/-- The ideal (non-local) balancing factor `b_i = √(B_i / a_i)` on live histories, `1` elsewhere. -/
noncomputable def idealFactor : Factor d := fun _ w ℓ =>
  if T.live w then Real.sqrt (T.Bw w ℓ.1 ℓ.2 / T.aStep w ℓ.1 ℓ.2) else 1

theorem istab_Bw_pos (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (π : Equiv.Perm (Fin d)) (i : Fin d) :
    0 < T.Bw w π i := by
  unfold Bw
  exact Finset.prod_pos fun j _ => div_pos (T.zc_pos w π j) (qd_pos hd)

theorem istab_aStep_pos (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (hw : T.live w)
    (π : Equiv.Perm (Fin d)) (i : Fin d) : 0 < T.aStep w π i := by
  unfold aStep
  exact mul_pos (div_pos (T.z_pos w hw) (qd_pos hd))
    (Finset.prod_pos fun j _ => div_pos (T.zc_pos w π j) (qd_pos hd))

theorem idealFactor_pos (hd : 2 ≤ d) : ∀ t (w : Word d t) ℓ, 0 < T.idealFactor t w ℓ := by
  intro t w ℓ
  unfold idealFactor
  split_ifs with hw
  · exact Real.sqrt_pos.mpr
      (div_pos (T.istab_Bw_pos hd w ℓ.1 ℓ.2) (T.istab_aStep_pos hd w hw ℓ.1 ℓ.2))
  · exact one_pos

/-- (A1) in product form: `a_i B_i = d (1 - z)` at a live history. -/
theorem aStep_mul_Bw (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (hw : T.live w)
    (π : Equiv.Perm (Fin d)) (i : Fin d) :
    T.aStep w π i * T.Bw w π i = d * (1 - T.z w) := by
  have hq := (qd_pos hd).ne'
  have hz := (T.z_pos w hw).ne'
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdne : (d : ℝ) ≠ 0 := by positivity
  have key : 1 / T.z w = 1 + 1 / ((d : ℝ) * qd d) * ∏ j : Fin d, T.zc w π j / qd d :=
    T.recurrence w hw π
  have hsplit : (∏ j ∈ Finset.univ.filter (fun j => j < i), T.zc w π j / qd d) * T.Bw w π i =
      ∏ j : Fin d, T.zc w π j / qd d := by
    unfold Bw
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => j < i)]
    congr 1
    apply Finset.prod_congr
    · ext j
      simp [not_lt]
    · intros
      rfl
  set P := ∏ j : Fin d, T.zc w π j / qd d with hP
  set z := T.z w
  have key2 : z / qd d * P = (d : ℝ) * (1 - z) := by
    field_simp at key
    field_simp
    linear_combination -key
  unfold aStep
  rw [mul_assoc, hsplit, key2]

/-- (A1) in activity form: `1/z = 1 + λ_c ∏_j z_j`. -/
theorem istab_rec (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (hw : T.live w)
    (π : Equiv.Perm (Fin d)) :
    1 / T.z w = 1 + lamc d * ∏ j, T.zc w π j := by
  have key : 1 / T.z w = 1 + 1 / ((d : ℝ) * qd d) * ∏ j : Fin d, T.zc w π j / qd d :=
    T.recurrence w hw π
  rw [key, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    lamc_eq hd]
  have hq := (qd_pos hd).ne'
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdne : (d : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- Occupancy in activity form: `1 - z = λ_c ∏ z_j / (1 + λ_c ∏ z_j)`. -/
theorem istab_occ (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (hw : T.live w)
    (π : Equiv.Perm (Fin d)) :
    1 - T.z w = lamc d * (∏ j, T.zc w π j) / (1 + lamc d * ∏ j, T.zc w π j) := by
  have h := T.istab_rec hd w hw π
  have hz := (T.z_pos w hw).ne'
  have hP : 0 < ∏ j, T.zc w π j := Finset.prod_pos fun j _ => T.zc_pos w π j
  have hl := lamc_pos hd
  have hden : (1 + lamc d * ∏ j, T.zc w π j) ≠ 0 := by positivity
  have hz' : T.z w = 1 / (1 + lamc d * ∏ j, T.zc w π j) := by
    rw [← h, one_div_one_div]
  rw [hz']
  field_simp
  ring

/-- Vacancies are at least `1/(1+λ_c)` on live histories, so occupancies are at most
`λ_c/(1+λ_c)`. -/
theorem one_sub_z_le (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (hw : T.live w) :
    1 - T.z w ≤ lamc d / (1 + lamc d) := by
  rw [T.istab_occ hd w hw 1]
  have hP : 0 < ∏ j, T.zc w 1 j := Finset.prod_pos fun j _ => T.zc_pos w 1 j
  have hP1 : ∏ j, T.zc w 1 j ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ => (T.zc_pos w 1 j).le) (fun j _ => T.zc_le_one w 1 j)
  have hl := lamc_pos hd
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hP1 hl.le]

/-- Square root of the occupancy `√(1 - z)`. -/
noncomputable def istabS {t : ℕ} (w : Word d t) : ℝ := Real.sqrt (1 - T.z w)

theorem istabS_sq {t : ℕ} (w : Word d t) (hw : T.live w) : T.istabS w ^ 2 = 1 - T.z w :=
  Real.sq_sqrt (by linarith [T.z_le_one w hw])

theorem istabS_nonneg {t : ℕ} (w : Word d t) : 0 ≤ T.istabS w := Real.sqrt_nonneg _

/-- One step of the adjoint weight in the ideal gauge: `W(wℓ)² = W(w)² · d(1 - z(w))`. -/
theorem istab_W_step (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (hw : T.live w) (ℓ : Letter d) :
    (T.W T.idealFactor (t + 1) (ext w ℓ)) ^ 2 =
      (T.W T.idealFactor t w) ^ 2 * (d * (1 - T.z w)) := by
  rw [T.stab_W_ext]
  have hB := T.istab_Bw_pos hd w ℓ.1 ℓ.2
  have ha := T.istab_aStep_pos hd w hw ℓ.1 ℓ.2
  have hprod := T.aStep_mul_Bw hd w hw ℓ.1 ℓ.2
  have hf : T.idealFactor t w ℓ = Real.sqrt (T.Bw w ℓ.1 ℓ.2 / T.aStep w ℓ.1 ℓ.2) := by
    simp only [idealFactor, if_pos hw]
  rw [hf, div_pow, mul_pow, Real.sq_sqrt (div_nonneg hB.le ha.le), ← hprod]
  field_simp

open Classical in
/-- The local angular step: for each order, `∑_i [child live] √(occ) √(occ_i) ≤ 1`
(Cauchy–Schwarz and the critical angular contraction). -/
theorem istab_local (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (hw : T.live w)
    (π : Equiv.Perm (Fin d)) :
    ∑ i : Fin d, (if T.live (ext w (π, i)) then T.istabS w * T.istabS (ext w (π, i)) else 0)
      ≤ 1 := by
  set p : Fin d → ℝ := fun i => 1 - T.zc w π i with hp
  have hp0 : ∀ i, 0 ≤ p i := fun i => by simp only [hp]; linarith [T.zc_le_one w π i]
  have hp1 : ∀ i, p i < 1 := fun i => by simp only [hp]; linarith [T.zc_pos w π i]
  have hterm : ∀ i, (if T.live (ext w (π, i)) then T.istabS w * T.istabS (ext w (π, i)) else 0)
      ≤ T.istabS w * Real.sqrt (p i) := by
    intro i
    split_ifs with hl
    · have hzc : T.zc w π i = T.z (ext w (π, i)) := by simp [zc, hl]
      simp only [istabS, hp, hzc, le_refl]
    · exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hcs : (∑ i, Real.sqrt (p i)) ^ 2 ≤ d * ∑ i, p i := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => Real.sqrt (p i))
    simpa [Real.sq_sqrt (hp0 _)] using this
  have hocc : 1 - T.z w = lamc d / ((∏ i, (1 - p i)⁻¹) + lamc d) := by
    have h1 : ∏ i, (1 - p i)⁻¹ = (∏ i, T.zc w π i)⁻¹ := by
      simp only [hp, sub_sub_cancel, Finset.prod_inv_distrib]
    rw [h1, T.istab_occ hd w hw π]
    have hP : 0 < ∏ j, T.zc w π j := Finset.prod_pos fun j _ => T.zc_pos w π j
    have hl := lamc_pos hd
    field_simp
  have hang := angular_contraction_le hd p hp0 hp1 (lamc_pos hd).le le_rfl
  have hocc0 : 0 ≤ 1 - T.z w := by linarith [T.z_le_one w hw]
  set X := T.istabS w * ∑ i, Real.sqrt (p i) with hX
  have hX0 : 0 ≤ X :=
    mul_nonneg (T.istabS_nonneg w) (Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _)
  have hX2 : X ^ 2 ≤ 1 := by
    calc X ^ 2 = (1 - T.z w) * (∑ i, Real.sqrt (p i)) ^ 2 := by
          rw [hX, mul_pow, T.istabS_sq w hw]
      _ ≤ (1 - T.z w) * (d * ∑ i, p i) := by gcongr
      _ = d * (lamc d / ((∏ i, (1 - p i)⁻¹) + lamc d)) * ∑ i, p i := by rw [← hocc]; ring
      _ ≤ 1 := hang
  calc ∑ i : Fin d, (if T.live (ext w (π, i)) then T.istabS w * T.istabS (ext w (π, i)) else 0)
      ≤ ∑ i, T.istabS w * Real.sqrt (p i) := Finset.sum_le_sum fun i _ => hterm i
    _ = X := by rw [hX, Finset.mul_sum]
    _ ≤ 1 := by nlinarith

open Classical in
/-- Summed over all letters: `∑_ℓ [child live] √(occ) √(occ_ℓ) ≤ d!`. -/
theorem istab_local_sum (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (hw : T.live w) :
    ∑ ℓ : Letter d, (if T.live (ext w ℓ) then T.istabS w * T.istabS (ext w ℓ) else 0)
      ≤ (d.factorial : ℝ) := by
  rw [Fintype.sum_prod_type]
  calc ∑ π : Equiv.Perm (Fin d), ∑ i : Fin d,
        (if T.live (ext w (π, i)) then T.istabS w * T.istabS (ext w (π, i)) else 0)
      ≤ ∑ _π : Equiv.Perm (Fin d), (1 : ℝ) :=
        Finset.sum_le_sum fun π _ => T.istab_local hd w hw π
    _ = (d.factorial : ℝ) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_perm]

open Classical in
/-- The angular potential `∑_{|u|=k} μ_k W(u)² √(occ u)` never exceeds `√(occ ∅)`. -/
theorem istab_F_sum (hd : 2 ≤ d) : ∀ k : ℕ,
    ∑ u : Word d k, (if T.live u then
        mass d k * ((T.W T.idealFactor k u) ^ 2 * T.istabS u) else 0)
      ≤ T.istabS (hroot d) := by
  intro k
  induction k with
  | zero =>
    rw [Fintype.sum_unique]
    have h : (default : Word d 0) = hroot d := Subsingleton.elim _ _
    rw [h]
    split_ifs
    · simp [mass, W]
    · exact T.istabS_nonneg _
  | succ k ih =>
    have hre := stab_sum_ext (d := d) (t := k) (fun u => if T.live u then
        mass d (k + 1) * ((T.W T.idealFactor (k + 1) u) ^ 2 * T.istabS u) else 0)
    rw [← hre]
    refine le_trans (Finset.sum_le_sum fun u _ => ?_) ih
    by_cases hu : T.live u
    · rw [if_pos hu]
      have hc : (0 : ℝ) < ((d.factorial * d : ℕ) : ℝ) := by
        have : 0 < d.factorial * d := Nat.mul_pos (Nat.factorial_pos d) (by omega)
        exact_mod_cast this
      have hm := stab_mass_nonneg (d := d) k
      have heq : ∑ ℓ : Letter d, (if T.live (ext u ℓ) then mass d (k + 1) *
            ((T.W T.idealFactor (k + 1) (ext u ℓ)) ^ 2 * T.istabS (ext u ℓ)) else 0) =
          mass d k * ((T.W T.idealFactor k u) ^ 2 * T.istabS u) *
            ((((d.factorial * d : ℕ) : ℝ))⁻¹ * d) *
            ∑ ℓ : Letter d, (if T.live (ext u ℓ) then T.istabS u * T.istabS (ext u ℓ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        split_ifs with hl
        · rw [T.istab_W_step hd u hu ℓ, stab_mass_succ, ← T.istabS_sq u hu]
          ring
        · simp
      rw [heq]
      have hF : 0 ≤ mass d k * ((T.W T.idealFactor k u) ^ 2 * T.istabS u) *
          ((((d.factorial * d : ℕ) : ℝ))⁻¹ * d) := by
        have := T.istabS_nonneg u
        positivity
      calc _ ≤ mass d k * ((T.W T.idealFactor k u) ^ 2 * T.istabS u) *
            ((((d.factorial * d : ℕ) : ℝ))⁻¹ * d) * (d.factorial : ℝ) :=
            mul_le_mul_of_nonneg_left (T.istab_local_sum hd u hu) hF
        _ = mass d k * ((T.W T.idealFactor k u) ^ 2 * T.istabS u) := by
            have hc' : (((d.factorial * d : ℕ) : ℝ)) = (d.factorial : ℝ) * d := by push_cast; ring
            rw [hc'] at hc ⊢
            field_simp
    · rw [if_neg hu]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro ℓ _
      rw [if_neg (fun h => hu (T.live_of_ext u ℓ h))]

/-- **The moment hypothesis in the ideal gauge**: every level norm of `A^∨/D` is at most
`d λ_c/(1+λ_c)`. -/
theorem ideal_moment (hd : 2 ≤ d) (t : ℕ) :
    T.levelNormSq (T.W T.idealFactor) t ≤ d * lamc d / (1 + lamc d) := by
  classical
  have hl := lamc_pos hd
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set M := lamc d / (1 + lamc d) with hM
  have hM0 : 0 ≤ M := by positivity
  have hS : ∀ {k : ℕ} (u : Word d k), T.live u → T.istabS u ≤ Real.sqrt M :=
    fun u hu => Real.sqrt_le_sqrt (T.one_sub_z_le hd u hu)
  cases t with
  | zero =>
    -- `(d-1) λ_c = q^{-d} ≥ 1`
    have hq := qd_pos hd
    have hq1 := qd_lt_one hd
    have hpow := lamc_mul_qd_pow hd
    have hqd : qd d ^ d ≤ 1 := pow_le_one₀ hq.le hq1.le
    have hqd0 : 0 < qd d ^ d := by positivity
    have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    have hkey : ((d : ℝ) - 1) * lamc d * qd d ^ d = 1 := by
      rw [mul_assoc, hpow]; field_simp
    have hge : 1 ≤ ((d : ℝ) - 1) * lamc d := by
      nlinarith [mul_le_mul_of_nonneg_left hqd (by positivity : (0 : ℝ) ≤ ((d : ℝ) - 1) * lamc d)]
    have h1 : 1 ≤ d * lamc d / (1 + lamc d) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    unfold levelNormSq
    rw [Fintype.sum_unique]
    refine le_trans ?_ h1
    split_ifs
    · simp [mass, W]
    · norm_num
  | succ k =>
    unfold levelNormSq
    have hre := stab_sum_ext (d := d) (t := k) (fun u => if T.live u then
        mass d (k + 1) * (T.W T.idealFactor (k + 1) u) ^ 2 else 0)
    rw [← hre]
    have hc : (0 : ℝ) < ((d.factorial * d : ℕ) : ℝ) := by
      have : 0 < d.factorial * d := Nat.mul_pos (Nat.factorial_pos d) (by omega)
      exact_mod_cast this
    calc ∑ u : Word d k, ∑ ℓ : Letter d, (if T.live (ext u ℓ) then
          mass d (k + 1) * (T.W T.idealFactor (k + 1) (ext u ℓ)) ^ 2 else 0)
        ≤ ∑ u : Word d k, (d : ℝ) * Real.sqrt M * (if T.live u then
            mass d k * ((T.W T.idealFactor k u) ^ 2 * T.istabS u) else 0) := by
          refine Finset.sum_le_sum fun u _ => ?_
          by_cases hu : T.live u
          · rw [if_pos hu]
            have hm := stab_mass_nonneg (d := d) k
            have hm1 := stab_mass_nonneg (d := d) (k + 1)
            have hs0 := T.istabS_nonneg u
            have hterm : ∀ ℓ : Letter d, (if T.live (ext u ℓ) then
                mass d (k + 1) * (T.W T.idealFactor (k + 1) (ext u ℓ)) ^ 2 else 0) ≤
                mass d (k + 1) * ((T.W T.idealFactor k u) ^ 2 * (d * T.istabS u ^ 2)) := by
              intro ℓ
              split_ifs with hl
              · rw [T.istab_W_step hd u hu ℓ, T.istabS_sq u hu]
              · positivity
            calc _ ≤ ∑ _ℓ : Letter d,
                    mass d (k + 1) * ((T.W T.idealFactor k u) ^ 2 * (d * T.istabS u ^ 2)) :=
                  Finset.sum_le_sum fun ℓ _ => hterm ℓ
              _ = (d : ℝ) * T.istabS u *
                    (mass d k * ((T.W T.idealFactor k u) ^ 2 * T.istabS u)) := by
                  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, stab_mass_succ]
                  have hcard : (Fintype.card (Letter d) : ℝ) = ((d.factorial * d : ℕ) : ℝ) := by
                    simp [Fintype.card_prod, Fintype.card_perm]
                  rw [hcard]
                  field_simp
              _ ≤ (d : ℝ) * Real.sqrt M *
                    (mass d k * ((T.W T.idealFactor k u) ^ 2 * T.istabS u)) := by
                  have : 0 ≤ mass d k * ((T.W T.idealFactor k u) ^ 2 * T.istabS u) := by
                    positivity
                  gcongr
                  exact hS u hu
          · rw [if_neg hu, mul_zero]
            apply le_of_eq
            apply Finset.sum_eq_zero
            intro ℓ _
            rw [if_neg (fun h => hu (T.live_of_ext u ℓ h))]
      _ = (d : ℝ) * Real.sqrt M * ∑ u : Word d k, (if T.live u then
            mass d k * ((T.W T.idealFactor k u) ^ 2 * T.istabS u) else 0) := by
          rw [Finset.mul_sum]
      _ ≤ (d : ℝ) * Real.sqrt M * T.istabS (hroot d) := by
          gcongr
          exact T.istab_F_sum hd k
      _ ≤ (d : ℝ) * Real.sqrt M * Real.sqrt M := by
          gcongr
          exact hS _ T.live_root
      _ = d * lamc d / (1 + lamc d) := by
          rw [mul_assoc, Real.mul_self_sqrt hM0, hM]
          ring

/-- **Unconditional stability at criticality, ideal gauge.** For every pair of real predictions
`(a, v)` with `a(∅) = 1`, `|v(∅) - z(∅)| ≤ q^{-d} √(d+1) √(dλ_c/(1+λ_c)) √N ‖R(a,v)‖`, where the
residuals use the ideal step factors. -/
theorem ideal_stability (hd : 2 ≤ d) (a v : Fn d) (ha : a 0 (hroot d) = 1) :
    |v 0 (hroot d) - T.z (hroot d)| ≤
      (qd d)⁻¹ ^ d * Real.sqrt (d + 1) * Real.sqrt (d * lamc d / (1 + lamc d)) * Real.sqrt N *
        Real.sqrt (T.loss T.idealFactor a v) := by
  have hl := lamc_pos hd
  have hnn : 0 ≤ (d : ℝ) * lamc d / (1 + lamc d) := by positivity
  exact T.stability hd T.idealFactor (T.idealFactor_pos hd) a v ha (Real.sqrt_nonneg _)
    (fun t _ => by rw [Real.sq_sqrt hnn]; exact T.ideal_moment hd t)

end DeletionTree

end CritFPTAS
