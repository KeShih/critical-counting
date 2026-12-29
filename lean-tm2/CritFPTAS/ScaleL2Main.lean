import CritFPTAS.ScaleL2Late
import CritFPTAS.ScaleL2Alg

/-!
# Lemma 2 (round 6): assembly of scale.md Lemma 2

`l2_row_main`: at a far live row,
`2|g| ≤ ρ H + (1+η)(√(1-q)/q) · (1/d) Σ_k c_k (1/d!) Σ_σ E(σ,k)` with `E` the `W → L` and late
errors (from `l2_row_log`, `wl_pointwise`, `l2_split`, `l2_endpt`, `l2_indep`, `l2_short`,
`l2_hlow` and `l2_alg`); `l2_main`: the statement of `scale_lemma2` (constants in the order
`ρ, ε → η → R → M → B = 2(R+M+1)+4 → Nf`).
-/

namespace CritFPTAS

open Finset DeletionTree

namespace DirectedProblem

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

theorem l2_far_slot (hd : 2 ≤ d) {Nf : ℕ} (hN : 1 ≤ Nf) {t : ℕ} (w : Word d t) (st : WalkState V)
    (hst : P.run w = some st) (hfar : (P.toTree hd).FullR Nf w) (s : Fin d) :
    ∃ z, P.slots st.cur st.pred s = some z := by
  obtain ⟨N', rfl⟩ : ∃ N', Nf = N' + 1 := ⟨Nf - 1, by omega⟩
  have hl : P.live (ext w (firstLetter hd s)) := (hfar (firstLetter hd s)).1
  obtain ⟨st', h'⟩ := (P.en_live_iff _).1 hl
  rw [P.run_ext, hst] at h'
  obtain ⟨u, hu, -, -⟩ := P.step_eq_some h'
  rw [en_firstLetter_sel] at hu
  exact ⟨u, hu⟩

theorem l2_first_later (hd : 2 ≤ d) {a b : Fin d} (hb : b ≠ a) :
    (firstLetter hd a).2 < (firstLetter hd a).1.symm b := by
  simp only [firstLetter, Equiv.symm_swap]
  set o : Fin d := ⟨0, by omega⟩
  have hne : Equiv.swap o a b ≠ o := by
    intro h
    apply hb
    have h2 := congrArg (Equiv.swap o a) h
    rwa [Equiv.swap_apply_self, Equiv.swap_apply_left] at h2
  rw [Fin.lt_def]
  have : (Equiv.swap o a b : ℕ) ≠ 0 := fun h => hne (Fin.ext h)
  show 0 < (Equiv.swap o a b : ℕ)
  omega

theorem cleanL_nonneg (hd : 2 ≤ d) (R M B : ℕ) {t : ℕ} (w : Word d t) (ℓ : Letter d) (b : Fin d) :
    0 ≤ P.cleanL hd R M B (fun _ _ => 1) w ℓ b := by
  unfold cleanL
  split
  · exact le_rfl
  · split
    · exact le_rfl
    · exact P.preW_nonneg (P.lFac_nonneg hd R M) _ _
        (fun _ _ _ => P.atW_nonneg (P.lFac_nonneg hd R M) _ (fun _ _ => zero_le_one) _ _ _) _ _ _

/-- The error of the row inequality at `(σ, k)`: `W → L` plus late arrivals, for the target slot
`σ(k+1)` of the child selecting `σ(k)`. -/
noncomputable def l2E (hd : 2 ≤ d) (R M B : ℕ) {t : ℕ} (w : Word d t) (σ : Equiv.Perm (Fin d))
    (k : ℕ) : ℝ :=
  if h : k + 1 < d then
    P.errWL hd R M w (σ, ⟨k, by omega⟩) (σ ⟨k + 1, h⟩) +
      P.lateL B ((P.toTree hd).lFac R M) w (σ, ⟨k, by omega⟩) (σ ⟨k + 1, h⟩)
  else 0

/-- **The row inequality of Lemma 2.** -/
theorem l2_row_main (hd : 2 ≤ d) {ρ η : ℝ} (hρ : 0 ≤ ρ) (hη : 0 < η)
    (hK : (1 + η) * (Real.sqrt (1 - qd d) / qd d) * ((1 + η) * Real.sqrt (l2pe d)) ≤
      3 * ρ * (1 - qd d * l2r d))
    (R M B Nf : ℕ) (hR : 1 ≤ R) (hB : 2 * (R + M + 1) + 4 ≤ B) (hN : 2 * B + 4 ≤ Nf / 3)
    {t : ℕ} (w : Word d t) (st : WalkState V) (hst : P.run w = some st)
    (hfar : (P.toTree hd).FullR Nf w)
    (hrow : 2 * |(P.toTree hd).gSib w| ≤ (1 + η) * (Real.sqrt (1 - qd d) / qd d) *
      ((1 / (d : ℝ)) * ∑ k ∈ range (d - 1), ((k : ℝ) + 1) * ((d : ℝ) - 1 - k) *
        ((1 / (d.factorial : ℝ)) * ∑ σ : Equiv.Perm (Fin d), P.awV hd w σ k)))
    (hend : ∀ (ℓ : Letter d) (b : Fin d), b ≠ ℓ.1 ℓ.2 →
      P.cleanL hd R M B (P.sqrtOccF hd) w ℓ b ≤
        (1 + η) * Real.sqrt (l2pe d) * P.cleanL hd R M B (fun _ _ => 1) w ℓ b)
    (hsplit : ∀ (ℓ : Letter d) (b : Fin d), b ≠ ℓ.1 ℓ.2 → ∀ z : V,
      P.slots st.cur st.pred b = some z →
      P.arrWeight hd ((P.toTree hd).lFac R M) z P.S.card (t + 1) (ext w ℓ) ≤
        P.cleanL hd R M B (P.sqrtOccF hd) w ℓ b + P.lateL B ((P.toTree hd).lFac R M) w ℓ b)
    (hindep : ∀ (ℓ₁ ℓ₂ : Letter d) (b : Fin d), ℓ₁.1 ℓ₁.2 = ℓ₂.1 ℓ₂.2 → b ≠ ℓ₁.1 ℓ₁.2 →
      ℓ₁.2 < ℓ₁.1.symm b → ℓ₂.2 < ℓ₂.1.symm b →
      P.cleanL hd R M B (fun _ _ => 1) w ℓ₁ b = P.cleanL hd R M B (fun _ _ => 1) w ℓ₂ b)
    (hshort : ∀ (ℓ₁ ℓ₂ : Letter d) (b : Fin d), ℓ₁.1 ℓ₁.2 = ℓ₂.1 ℓ₂.2 → b ≠ ℓ₁.1 ℓ₁.2 →
      ℓ₁.2 < ℓ₁.1.symm b → ℓ₂.1.symm b < ℓ₂.2 →
      P.cleanE hd R M B (fun _ _ => 1) w ℓ₂ b = (d : ℝ) * P.cleanL hd R M B (fun _ _ => 1) w ℓ₁ b)
    (hhlow : (1 - qd d * l2r d) * avgL (fun ℓ : Letter d => ∑ b : Fin d,
      (if b = ℓ.1 ℓ.2 then 0 else if ℓ.2 < ℓ.1.symm b then P.cleanL hd R M B (fun _ _ => 1) w ℓ b
        else P.cleanE hd R M B (fun _ _ => 1) w ℓ b)) ≤ P.HPot hd R M t w) :
    2 * |(P.toTree hd).gSib w| ≤ ρ * P.HPot hd R M t w +
      (1 + η) * (Real.sqrt (1 - qd d) / qd d) *
        ((1 / (d : ℝ)) * ∑ k ∈ range (d - 1), ((k : ℝ) + 1) * ((d : ℝ) - 1 - k) *
          ((1 / (d.factorial : ℝ)) * ∑ σ : Equiv.Perm (Fin d), P.l2E hd R M B w σ k)) := by
  classical
  have hN1 : 1 ≤ Nf := by omega
  set Cv : Fin d → Fin d → ℝ := fun a b => P.cleanL hd R M B (fun _ _ => 1) w (firstLetter hd a) b
    with hCv
  have hCv0 : ∀ a b, 0 ≤ Cv a b := fun a b => P.cleanL_nonneg hd R M B w _ b
  have hsel : ∀ a : Fin d, (firstLetter hd a).1 (firstLetter hd a).2 = a := en_firstLetter_sel hd
  -- clean values through `Cv`
  have hL : ∀ (ℓ : Letter d) (b : Fin d), b ≠ ℓ.1 ℓ.2 → ℓ.2 < ℓ.1.symm b →
      P.cleanL hd R M B (fun _ _ => 1) w ℓ b = Cv (ℓ.1 ℓ.2) b := by
    intro ℓ b hb hlat
    exact hindep ℓ (firstLetter hd (ℓ.1 ℓ.2)) b (hsel _).symm hb hlat
      (l2_first_later hd hb)
  have hE : ∀ (ℓ : Letter d) (b : Fin d), b ≠ ℓ.1 ℓ.2 → ¬ ℓ.2 < ℓ.1.symm b →
      P.cleanE hd R M B (fun _ _ => 1) w ℓ b = (d : ℝ) * Cv (ℓ.1 ℓ.2) b := by
    intro ℓ b hb hlat
    have hne : ℓ.1.symm b ≠ ℓ.2 := by
      intro h; apply hb; rw [← h, Equiv.apply_symm_apply]
    have hear : ℓ.1.symm b < ℓ.2 := lt_of_le_of_ne (not_lt.1 hlat) hne
    exact hshort (firstLetter hd (ℓ.1 ℓ.2)) ℓ b (hsel _) (by rw [hsel]; exact hb)
      (l2_first_later hd hb) hear
  -- the arrival bound
  have hA : ∀ (σ : Equiv.Perm (Fin d)) (k : ℕ) (h : k + 1 < d),
      P.awV hd w σ k ≤ (1 + η) * Real.sqrt (l2pe d) * Cv (σ ⟨k, by omega⟩) (σ ⟨k + 1, h⟩) +
        P.l2E hd R M B w σ k := by
    intro σ k h
    set i : Fin d := ⟨k, by omega⟩ with hi
    set j : Fin d := ⟨k + 1, h⟩ with hj
    have hij : σ j ≠ σ i := fun h' => by
      have := σ.injective h'; rw [hi, hj, Fin.ext_iff] at this; simp at this
    obtain ⟨z, hz⟩ := P.l2_far_slot hd hN1 w st hst hfar (σ j)
    have htgt : P.tgt w (σ j) = some z := by unfold tgt; rw [hst]; exact hz
    have hAW : P.awV hd w σ k = P.arrWeight hd (P.toTree hd).wFac z P.S.card (t + 1) (ext w (σ, i)) := by
      unfold awV; rw [dif_pos h]; rw [← hj, htgt]
    have h1 := P.wl_pointwise hd R M w (σ, i) (σ j) htgt
    have h2 := hsplit (σ, i) (σ j) hij z hz
    have h3 := hend (σ, i) (σ j) hij
    have hlat : (σ, i).2 < (σ, i).1.symm (σ j) := by
      simp only [Equiv.symm_apply_apply]; rw [hi, hj, Fin.lt_def]; simp
    have h4 := hL (σ, i) (σ j) hij hlat
    simp only at h4
    have hE' : P.l2E hd R M B w σ k = P.errWL hd R M w (σ, i) (σ j) +
        P.lateL B ((P.toTree hd).lFac R M) w (σ, i) (σ j) := by
      unfold l2E; rw [dif_pos h]
    rw [hAW, hE']
    rw [h4] at h3
    linarith
  -- the absorption bound in terms of `Cv`
  have hH : (1 - qd d * l2r d) * avgL (fun ℓ : Letter d => ∑ b : Fin d, (if b = ℓ.1 ℓ.2 then 0 else
      if ℓ.2 < ℓ.1.symm b then Cv (ℓ.1 ℓ.2) b else (d : ℝ) * Cv (ℓ.1 ℓ.2) b)) ≤ P.HPot hd R M t w := by
    refine le_trans (le_of_eq ?_) hhlow
    congr 2; funext ℓ
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : b = ℓ.1 ℓ.2
    · simp [hb]
    · rw [if_neg hb, if_neg hb]
      by_cases hlat : ℓ.2 < ℓ.1.symm b
      · rw [if_pos hlat, if_pos hlat, hL ℓ b hb hlat]
      · rw [if_neg hlat, if_neg hlat, hE ℓ b hb hlat]
  have hq := l2_const hd
  have hK₁ : 0 ≤ (1 + η) * (Real.sqrt (1 - qd d) / qd d) := by
    have := qd_pos hd; positivity
  exact l2_alg hd Cv hCv0 (fun σ k => P.awV hd w σ k) (fun σ k => P.l2E hd R M B w σ k)
    (2 * |(P.toTree hd).gSib w|) (P.HPot hd R M t w) ((1 + η) * (Real.sqrt (1 - qd d) / qd d))
    ((1 + η) * Real.sqrt (l2pe d)) ρ (1 - qd d * l2r d) hrow hA hH (by linarith) hK₁ hρ

/-- The error of the row inequality is dominated by the row errors `errRowWL + lateRow`. -/
theorem l2E_sum_le (hd : 2 ≤ d) (R M B : ℕ) {t : ℕ} (w : Word d t) :
    (1 / (d : ℝ)) * ∑ k ∈ range (d - 1), ((k : ℝ) + 1) * ((d : ℝ) - 1 - k) *
      ((1 / (d.factorial : ℝ)) * ∑ σ : Equiv.Perm (Fin d), P.l2E hd R M B w σ k) ≤
      (d : ℝ) ^ 3 * (P.errRowWL hd R M t w + P.lateRow hd R M B t w) := by
  classical
  have hdp : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hfac : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  set e' : Letter d → ℝ := fun ℓ => ∑ b : Fin d, (P.errWL hd R M w ℓ b +
    (if b = ℓ.1 ℓ.2 then 0 else P.lateL B ((P.toTree hd).lFac R M) w ℓ b)) with he'
  have he'0 : ∀ ℓ, 0 ≤ e' ℓ := fun ℓ => Finset.sum_nonneg fun b _ => by
    refine add_nonneg (P.errWL_nonneg hd R M w ℓ b) ?_
    split_ifs
    · exact le_rfl
    · exact P.lateL_nonneg (P.lFac_nonneg hd R M) B w ℓ b
  have havg : avgL e' = P.errRowWL hd R M t w + P.lateRow hd R M B t w := by
    unfold errRowWL lateRow
    rw [← am_avgL_add]
    congr 1; funext ℓ
    exact Finset.sum_add_distrib
  set X := P.errRowWL hd R M t w + P.lateRow hd R M B t w with hX
  have hX0 : 0 ≤ X := add_nonneg (P.errRowWL_nonneg hd R M t w) (P.lateRow_nonneg hd R M B t w)
  have hEle : ∀ σ k, P.l2E hd R M B w σ k ≤ (if h : k < d then e' (σ, ⟨k, h⟩) else 0) := by
    intro σ k
    unfold l2E
    split_ifs with h h'
    · have hij : σ ⟨k + 1, h⟩ ≠ (σ, (⟨k, h'⟩ : Fin d)).1 (σ, (⟨k, h'⟩ : Fin d)).2 := by
        intro h''; have := σ.injective h''; rw [Fin.ext_iff] at this; simp at this
      have := Finset.single_le_sum (f := fun b => P.errWL hd R M w (σ, ⟨k, h'⟩) b +
        (if b = (σ, (⟨k, h'⟩ : Fin d)).1 (σ, (⟨k, h'⟩ : Fin d)).2 then 0 else
          P.lateL B ((P.toTree hd).lFac R M) w (σ, ⟨k, h'⟩) b))
        (fun b _ => by
          refine add_nonneg (P.errWL_nonneg hd R M w _ b) ?_
          split_ifs
          · exact le_rfl
          · exact P.lateL_nonneg (P.lFac_nonneg hd R M) B w _ b) (Finset.mem_univ (σ ⟨k + 1, h⟩))
      simp only [if_neg hij] at this
      exact this
    · omega
    · exact he'0 _
    · exact le_rfl
  have hk : ∀ k ∈ range (d - 1), (1 / (d.factorial : ℝ)) * ∑ σ : Equiv.Perm (Fin d),
      P.l2E hd R M B w σ k ≤ (d : ℝ) * X := by
    intro k hk
    have hk' : k < d := by rw [Finset.mem_range] at hk; omega
    calc (1 / (d.factorial : ℝ)) * ∑ σ : Equiv.Perm (Fin d), P.l2E hd R M B w σ k
        ≤ (1 / (d.factorial : ℝ)) * ∑ σ : Equiv.Perm (Fin d), ∑ i : Fin d, e' (σ, i) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => ?_) (by positivity)
          refine le_trans (hEle σ k) ?_
          rw [dif_pos hk']
          exact Finset.single_le_sum (f := fun i => e' (σ, i)) (fun i _ => he'0 _)
            (Finset.mem_univ _)
      _ = (d : ℝ) * avgL e' := by
          rw [am_avgL_eq]
          push_cast
          field_simp
      _ = (d : ℝ) * X := by rw [havg]
  have hck : ∀ k ∈ range (d - 1), 0 ≤ ((k : ℝ) + 1) * ((d : ℝ) - 1 - k) := by
    intro k hk
    have hk' : k + 1 < d := by rw [Finset.mem_range] at hk; omega
    have : (k : ℝ) + 1 < d := by exact_mod_cast hk'
    exact mul_nonneg (by positivity) (by linarith)
  calc (1 / (d : ℝ)) * ∑ k ∈ range (d - 1), ((k : ℝ) + 1) * ((d : ℝ) - 1 - k) *
        ((1 / (d.factorial : ℝ)) * ∑ σ : Equiv.Perm (Fin d), P.l2E hd R M B w σ k)
      ≤ (1 / (d : ℝ)) * ∑ k ∈ range (d - 1), ((k : ℝ) + 1) * ((d : ℝ) - 1 - k) * ((d : ℝ) * X) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk' => ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (hk k hk') (hck k hk')
    _ = ((d : ℝ) - 1) * d * (d + 1) / 6 * X := by
        rw [← Finset.sum_mul, sibling_coeff_sum]
        field_simp
    _ ≤ (d : ℝ) ^ 3 * X := by
        apply mul_le_mul_of_nonneg_right _ hX0
        have e : ((d : ℝ) - 1) * d * (d + 1) = (d : ℝ) ^ 3 - d := by ring
        have h3 : (0 : ℝ) ≤ (d : ℝ) ^ 3 := by positivity
        rw [e]
        linarith

end DirectedProblem

/-- **SCALE-LEM2, proof** (statement of `scale_lemma2`). -/
theorem l2_main {d : ℕ} (hd : 2 ≤ d) : ∀ ρ : ℝ, (1 + Real.sqrt 3) / 3 < ρ → ρ < 1 →
    ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∃ N₀ : ℕ,
      ∀ Nf : ℕ, N₀ ≤ Nf → ∀ (V : Type) [DecidableEq V] (P : DirectedProblem V d),
        UnifRem P.liveP ((P.toTree hd).onFull Nf
          (fun t w => max 0 (2 * |(P.toTree hd).gSib w| - ρ * P.HPot hd R M t w))) ε := by
  classical
  intro ρ hρ1 hρ2 ε hε
  have hdp : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hq := qd_pos hd
  obtain ⟨hconst, hc0⟩ := l2_const hd
  set c0 : ℝ := (1 + Real.sqrt 3) / 3 with hc0def
  have hc0pos : 0 < c0 := by positivity
  set η : ℝ := min 1 ((ρ / c0 - 1) / 3) with hηdef
  have hρc : 1 < ρ / c0 := by rw [lt_div_iff₀ hc0pos]; linarith
  have hη : 0 < η := lt_min one_pos (by linarith)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : η ≤ (ρ / c0 - 1) / 3 := min_le_right _ _
  have hηsq : (1 + η) * (1 + η) * c0 ≤ ρ := by
    have h1 : (1 + η) * (1 + η) ≤ ρ / c0 := by nlinarith
    calc (1 + η) * (1 + η) * c0 ≤ ρ / c0 * c0 := mul_le_mul_of_nonneg_right h1 hc0pos.le
      _ = ρ := by field_simp
  have hρ0 : 0 ≤ ρ := by linarith
  have hK : (1 + η) * (Real.sqrt (1 - qd d) / qd d) * ((1 + η) * Real.sqrt (l2pe d)) ≤
      3 * ρ * (1 - qd d * l2r d) := by
    have h1 : (1 + η) * (Real.sqrt (1 - qd d) / qd d) * ((1 + η) * Real.sqrt (l2pe d)) =
        (1 + η) * (1 + η) * (Real.sqrt (1 - qd d) / qd d * Real.sqrt (l2pe d)) := by ring
    rw [h1]
    calc (1 + η) * (1 + η) * (Real.sqrt (1 - qd d) / qd d * Real.sqrt (l2pe d))
        ≤ (1 + η) * (1 + η) * ((1 - qd d * l2r d) * (1 + Real.sqrt 3)) :=
          mul_le_mul_of_nonneg_left hconst (by positivity)
      _ = 3 * ((1 + η) * (1 + η) * c0) * (1 - qd d * l2r d) := by rw [hc0def]; ring
      _ ≤ 3 * ρ * (1 - qd d * l2r d) := by nlinarith
  set K₁ : ℝ := (1 + η) * (Real.sqrt (1 - qd d) / qd d) with hK₁def
  have hK₁ : 0 ≤ K₁ := by positivity
  set Cerr : ℝ := K₁ * (d : ℝ) ^ 3 + 1 with hCerr
  have hCerr0 : 0 < Cerr := by positivity
  have hKC : (d : ℝ) * ((d.factorial * d : ℕ) : ℝ) > 0 := by
    have := am_card_pos hd; positivity
  -- `W → L`
  obtain ⟨R₀, hR₀⟩ := DirectedProblem.l2_wl_sum hd (ε / (2 * Cerr) / ((d : ℝ) * ((d.factorial * d : ℕ) : ℝ)))
    (by positivity)
  refine ⟨max R₀ 1, fun R hR => ?_⟩
  have hR1 : 1 ≤ R := le_trans (le_max_right _ _) hR
  obtain ⟨M₀, hM₀⟩ := hR₀ R (le_trans (le_max_left _ _) hR)
  obtain ⟨M₁, hM₁⟩ := l2_late_sum hd (ε / (2 * Cerr)) (by positivity) R
  obtain ⟨B₀, hB₀⟩ := DirectedProblem.l2_endpt hd η hη
  refine ⟨max M₀ (max M₁ B₀), fun M hM => ?_⟩
  have hMM₀ : M₀ ≤ M := le_trans (le_max_left _ _) hM
  have hMM₁ : M₁ ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM
  have hMB₀ : B₀ ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM
  set B : ℕ := 2 * (R + M + 1) + 4 with hBdef
  have hBB₀ : B₀ ≤ B := by omega
  obtain ⟨N₀, hN₀⟩ := hM₁ M hMM₁ B (by omega)
  obtain ⟨N₁, hN₁⟩ := DirectedProblem.l2_row_log hd η hη
  refine ⟨max N₀ (max N₁ (3 * (2 * B + 4))), fun Nf hNf V _ P => ?_⟩
  have hNN₀ : N₀ ≤ Nf := le_trans (le_max_left _ _) hNf
  have hNN₁ : N₁ ≤ Nf := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hNf
  have hN3 : 2 * B + 4 ≤ Nf / 3 := by
    have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hNf; omega
  -- pointwise bound
  have hpt : ∀ t (w : Word d t), P.liveP t w →
      (P.toTree hd).onFull Nf
        (fun t w => max 0 (2 * |(P.toTree hd).gSib w| - ρ * P.HPot hd R M t w)) t w ≤
        Cerr * (P.errRowWL hd R M t w + (P.toTree hd).onFull Nf (P.lateRow hd R M B) t w) := by
    intro t w hw
    have hX0 := P.errRowWL_nonneg hd R M t w
    unfold DeletionTree.onFull
    split_ifs with hfar
    · obtain ⟨st, hst⟩ := (P.en_live_iff w).1 hw
      have hmain := P.l2_row_main hd hρ0 hη hK R M B Nf hR1 (le_refl _) hN3 w st hst hfar
        (hN₁ Nf hNN₁ V P t w hw hfar)
        (fun ℓ b hb => hB₀ B hBB₀ R M Nf hN3 P w st hst hfar ℓ b hb)
        (fun ℓ b hb z hz => DirectedProblem.l2_split hd R M B Nf (by omega) hN3 P w st hst hfar ℓ b hb hz)
        (fun ℓ₁ ℓ₂ b ha hb h₁ h₂ => DirectedProblem.l2_indep hd R M B Nf hR1 (le_refl _) hN3 P w st hst
          hfar ℓ₁ ℓ₂ b ha hb h₁ h₂)
        (fun ℓ₁ ℓ₂ b ha hb h₁ h₂ => DirectedProblem.l2_short hd R M B Nf hR1 (le_refl _) hN3 P w st hst
          hfar ℓ₁ ℓ₂ b ha hb h₁ h₂)
        (DirectedProblem.l2_hlow hd R M B Nf hR1 (le_refl _) hN3 P w st hst hfar)
      have hsum := P.l2E_sum_le hd R M B w
      have hY0 := P.lateRow_nonneg hd R M B t w
      have h1 : 2 * |(P.toTree hd).gSib w| - ρ * P.HPot hd R M t w ≤
          K₁ * ((d : ℝ) ^ 3 * (P.errRowWL hd R M t w + P.lateRow hd R M B t w)) := by
        have := mul_le_mul_of_nonneg_left hsum hK₁
        linarith
      have h2 : K₁ * ((d : ℝ) ^ 3 * (P.errRowWL hd R M t w + P.lateRow hd R M B t w)) ≤
          Cerr * (P.errRowWL hd R M t w + P.lateRow hd R M B t w) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      exact max_le (by positivity) (le_trans h1 h2)
    · positivity
  intro k t0 w0
  have h1 := s1_remSum_mono P.liveP (Y := (P.toTree hd).onFull Nf
      (fun t w => max 0 (2 * |(P.toTree hd).gSib w| - ρ * P.HPot hd R M t w)))
    (Y' := fun t w => Cerr * (P.errRowWL hd R M t w + (P.toTree hd).onFull Nf (P.lateRow hd R M B) t w))
    0 (fun t _ w hw => hpt t w hw) k t0 w0 (Nat.zero_le _)
  rw [s1_remSum_smul, s1_remSum_add] at h1
  have h2 := hM₀ M hMM₀ V P k t0 w0
  have h3 := hN₀ Nf hNN₀ V P k t0 w0
  have e2 : (d : ℝ) * ((d.factorial * d : ℕ) : ℝ) *
      (ε / (2 * Cerr) / ((d : ℝ) * ((d.factorial * d : ℕ) : ℝ))) = ε / (2 * Cerr) := by
    field_simp
  rw [e2] at h2
  calc remSum P.liveP ((P.toTree hd).onFull Nf
        (fun t w => max 0 (2 * |(P.toTree hd).gSib w| - ρ * P.HPot hd R M t w))) k t0 w0
      ≤ Cerr * (remSum P.liveP (P.errRowWL hd R M) k t0 w0 +
          remSum P.liveP ((P.toTree hd).onFull Nf (P.lateRow hd R M B)) k t0 w0) := h1
    _ ≤ Cerr * (ε / (2 * Cerr) + ε / (2 * Cerr)) := by gcongr
    _ = ε := by field_simp; ring

end CritFPTAS
