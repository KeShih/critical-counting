import CritFPTAS.ScaleL2Geo

/-!
# Lemma 2 (round 6): the unclean arrivals have small remaining sum (L2-UNCLEAN, analysis)

Source: `proof/scale.md` §4 lines 112–114: "Inserting the L weights still gives a quantity tending
to zero. Force one extra step from z back to v, identifying the launch, and apply Hölder with the
bounded 3/2 moment of the two-endpoint supremum of L."

Instead of Hölder we use the pointwise split `a ≤ λ + a^{3/2}/√λ` of the accumulated product
(`l2_split_scalar`), propagated through the value functions (`lateW_split`, `preW_split`):
* the `λ`-part is the nominal probability of a late arrival, `O(1/(n-B))` times the first-entry
  probability (`l2_late_geo`), summed over launches by `entry_sum`;
* the `L^{3/2}`-part is bounded, by the forced step back to the launch vertex, by `d!d` times the
  labelled-failure value `failW (L^{3/2})`, summed over launches by `en_remSum_yW_le` and bounded by
  the `3/2` moment of `scale_lemma1_moments`.
-/

namespace CritFPTAS

open Finset DeletionTree

namespace DirectedProblem

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-! ## The scalar split -/

theorem l2_rpow32 {a : ℝ} (ha : 0 ≤ a) : a ^ (3 / 2 : ℝ) = a * Real.sqrt a := by
  rcases ha.lt_or_eq with ha | rfl
  · rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ha, Real.rpow_one,
      Real.sqrt_eq_rpow]
  · simp

theorem l2_split_scalar {a lam : ℝ} (ha : 0 ≤ a) (hl : 0 < lam) :
    a ≤ lam + a ^ (3 / 2 : ℝ) / Real.sqrt lam := by
  rw [l2_rpow32 ha]
  have hs := Real.sqrt_pos.2 hl
  rcases le_total a lam with h | h
  · have : 0 ≤ a * Real.sqrt a / Real.sqrt lam := by positivity
    linarith
  · have h1 : Real.sqrt lam ≤ Real.sqrt a := Real.sqrt_le_sqrt h
    have h2 : a ≤ a * Real.sqrt a / Real.sqrt lam := by
      rw [le_div_iff₀ hs]; exact mul_le_mul_of_nonneg_left h1 ha
    linarith

/-- The weight `g^{3/2}`. -/
noncomputable def pow32 (g : Factor d) : Factor d := fun t w ℓ => g t w ℓ ^ (3 / 2 : ℝ)

theorem stepProd_pow32 {g : Factor d} (hg : ∀ t w ℓ, 0 ≤ g t w ℓ) :
    ∀ (t : ℕ) (w : Word d t) (s : ℕ), stepProd (pow32 g) t w s = stepProd g t w s ^ (3 / 2 : ℝ)
  | 0, _, _ => by simp [stepProd]
  | t + 1, w, s => by
    simp only [stepProd]
    split_ifs
    · rw [stepProd_pow32 hg t (Fin.tail w) s, pow32,
        Real.mul_rpow (s1_stepProd_nonneg hg _ _ _) (hg _ _ _)]
    · simp

theorem pow32_nonneg {g : Factor d} (hg : ∀ t w ℓ, 0 ≤ g t w ℓ) : ∀ t w ℓ, 0 ≤ pow32 g t w ℓ :=
  fun t w ℓ => Real.rpow_nonneg (hg t w ℓ) _

/-! ## Propagating the split through the value functions -/

theorem lateW_split {g : Factor d} (hg : ∀ t w ℓ, 0 ≤ g t w ℓ) (z : V) {lam : ℝ} (hl : 0 < lam) :
    ∀ (k e t' : ℕ) (w' : Word d t') (a : ℝ), 0 ≤ a →
      a * P.lateW g z (fun _ _ => 1) e k t' w' ≤
        lam * P.lateW (fun _ _ _ => 1) z (fun _ _ => 1) e k t' w' +
          a ^ (3 / 2 : ℝ) * P.lateW (pow32 g) z (fun _ _ => 1) e k t' w' / Real.sqrt lam
  | 0, e, t', w', a, ha => by simp [lateW]
  | k + 1, e, t', w', a, ha => by
    simp only [lateW]
    cases P.run w' with
    | none => simp
    | some st =>
      simp only
      split_ifs with hz he
      · simpa using l2_split_scalar ha hl
      · simp
      · have hs := Real.sqrt_pos.2 hl
        rw [← am_avgL_smul, ← am_avgL_smul, ← am_avgL_smul, div_eq_mul_inv, mul_comm _ (Real.sqrt lam)⁻¹,
          ← am_avgL_smul, ← am_avgL_add]
        refine am_avgL_mono fun ℓ => ?_
        have ih := lateW_split hg z hl k (e - 1) (t' + 1) (ext w' ℓ) (a * g t' w' ℓ)
          (mul_nonneg ha (hg _ _ _))
        rw [Real.mul_rpow ha (hg _ _ _)] at ih
        unfold pow32
        calc a * (g t' w' ℓ * P.lateW g z (fun _ _ => 1) (e - 1) k (t' + 1) (ext w' ℓ))
            = a * g t' w' ℓ * P.lateW g z (fun _ _ => 1) (e - 1) k (t' + 1) (ext w' ℓ) := by ring
          _ ≤ _ := ih
          _ = _ := by unfold pow32; ring

theorem preW_split {g : Factor d} (hg : ∀ t w ℓ, 0 ≤ g t w ℓ) (Mk : Set V) (E₀ E₁ E₃ : ℕ → Fn d)
    {lam : ℝ} (hl : 0 < lam)
    (hE : ∀ (k t' : ℕ) (w' : Word d t') (a : ℝ), 0 ≤ a →
      a * E₀ k t' w' ≤ lam * E₁ k t' w' + a ^ (3 / 2 : ℝ) * E₃ k t' w' / Real.sqrt lam) :
    ∀ (k t' : ℕ) (w' : Word d t') (a : ℝ), 0 ≤ a →
      a * P.preW g Mk E₀ k t' w' ≤
        lam * P.preW (fun _ _ _ => 1) Mk E₁ k t' w' +
          a ^ (3 / 2 : ℝ) * P.preW (pow32 g) Mk E₃ k t' w' / Real.sqrt lam
  | 0, t', w', a, ha => by simp [preW]
  | k + 1, t', w', a, ha => by
    classical
    simp only [preW]
    cases P.run w' with
    | none => simp
    | some st =>
      simp only
      split_ifs with hin
      · exact hE (k + 1) t' w' a ha
      · rw [← am_avgL_smul, ← am_avgL_smul, ← am_avgL_smul, div_eq_mul_inv,
          mul_comm _ (Real.sqrt lam)⁻¹, ← am_avgL_smul, ← am_avgL_add]
        refine am_avgL_mono fun ℓ => ?_
        have ih := preW_split hg Mk E₀ E₁ E₃ hl hE k (t' + 1) (ext w' ℓ) (a * g t' w' ℓ)
          (mul_nonneg ha (hg _ _ _))
        rw [Real.mul_rpow ha (hg _ _ _)] at ih
        calc a * (g t' w' ℓ * P.preW g Mk E₀ k (t' + 1) (ext w' ℓ))
            = a * g t' w' ℓ * P.preW g Mk E₀ k (t' + 1) (ext w' ℓ) := by ring
          _ ≤ _ := ih
          _ = _ := by unfold pow32; ring

/-! ## The forced step for late arrivals -/

theorem lateW_le_failW (hd : 2 ≤ d) {g : Factor d} (hg : ∀ t w ℓ, 0 ≤ g t w ℓ) {v z : V} {t : ℕ} :
    ∀ (k e t' : ℕ) (w' : Word d t') (st' : WalkState V), P.FInv v z t w' st' →
      P.lateW g z (fun _ _ => 1) e k t' w' ≤ ((d.factorial * d : ℕ) : ℝ) * P.failW g t k t' w'
  | 0, _, _, _, _, _ => by simp [lateW, failW]
  | k + 1, e, t', w', st', h => by
    classical
    have hK := l2_card_pos hd
    have hw' : P.live w' := (P.en_live_iff w').2 ⟨st', h.run⟩
    have hnn : ∀ ℓ, 0 ≤ (if P.live (ext w' ℓ) then g t' w' ℓ * P.failW g t k (t' + 1) (ext w' ℓ)
        else if P.FailLab w' ℓ t then (1 : ℝ) else 0) := by
      intro ℓ; split_ifs
      · exact mul_nonneg (hg _ _ _) (P.en_failW_nonneg hg _ _ _ _)
      · exact zero_le_one
      · exact le_rfl
    rw [en_failW_succ, if_pos hw']
    simp only [lateW, h.run]
    split_ifs with hz he
    · obtain ⟨ℓ₀, hd₀, hf₀⟩ := P.finv_forced hd h hz
      have h1 := en_avgL_ge_single hnn ℓ₀
      rw [if_neg hd₀, if_pos hf₀, mul_one] at h1
      calc (1 : ℝ) = ((d.factorial * d : ℕ) : ℝ) * (((d.factorial * d : ℕ) : ℝ))⁻¹ := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 hK.le
    · exact mul_nonneg hK.le (am_avgL_nonneg hnn)
    · rw [← am_avgL_smul]
      refine am_avgL_mono fun ℓ => ?_
      by_cases hl : P.live (ext w' ℓ)
      · rw [if_pos hl]
        obtain ⟨st'', hst''⟩ := (P.en_live_iff _).1 hl
        have hstep : P.step st' ℓ = some st'' := by rw [P.run_ext, h.run] at hst''; exact hst''
        have ih := lateW_le_failW hd hg k (e - 1) (t' + 1) (ext w' ℓ) st'' (P.finv_step h ℓ hstep)
        calc g t' w' ℓ * P.lateW g z (fun _ _ => 1) (e - 1) k (t' + 1) (ext w' ℓ)
            ≤ g t' w' ℓ * (((d.factorial * d : ℕ) : ℝ) * P.failW g t k (t' + 1) (ext w' ℓ)) :=
              mul_le_mul_of_nonneg_left ih (hg _ _ _)
          _ = _ := by ring
      · have h0 : P.lateW g z (fun _ _ => 1) (e - 1) k (t' + 1) (ext w' ℓ) = 0 := by
          cases k with
          | zero => rfl
          | succ k => simp only [lateW, P.l2_run_none _ hl]
        rw [h0, mul_zero, if_neg hl]
        exact mul_nonneg hK.le (by split_ifs <;> norm_num)

theorem preW_late_le_failW (hd : 2 ≤ d) {g : Factor d} (hg : ∀ t w ℓ, 0 ≤ g t w ℓ) (Mk : Set V)
    (e : ℕ) {v z : V} {t : ℕ} :
    ∀ (k t' : ℕ) (w' : Word d t') (st' : WalkState V), P.FInv v z t w' st' →
      P.preW g Mk (fun k => P.lateW g z (fun _ _ => 1) e k) k t' w' ≤
        ((d.factorial * d : ℕ) : ℝ) * P.failW g t k t' w'
  | 0, _, _, _, _ => by simp [preW, failW]
  | k + 1, t', w', st', h => by
    classical
    have hK := l2_card_pos hd
    have hw' : P.live w' := (P.en_live_iff w').2 ⟨st', h.run⟩
    simp only [preW, h.run]
    split_ifs with hin
    · exact P.lateW_le_failW hd hg (k + 1) e t' w' st' h
    · rw [en_failW_succ, if_pos hw', ← am_avgL_smul]
      refine am_avgL_mono fun ℓ => ?_
      by_cases hl : P.live (ext w' ℓ)
      · rw [if_pos hl]
        obtain ⟨st'', hst''⟩ := (P.en_live_iff _).1 hl
        have hstep : P.step st' ℓ = some st'' := by rw [P.run_ext, h.run] at hst''; exact hst''
        have ih := preW_late_le_failW hd hg Mk e k (t' + 1) (ext w' ℓ) st'' (P.finv_step h ℓ hstep)
        calc g t' w' ℓ * P.preW g Mk (fun k => P.lateW g z (fun _ _ => 1) e k) k (t' + 1) (ext w' ℓ)
            ≤ g t' w' ℓ * (((d.factorial * d : ℕ) : ℝ) * P.failW g t k (t' + 1) (ext w' ℓ)) :=
              mul_le_mul_of_nonneg_left ih (hg _ _ _)
          _ = _ := by ring
      · have h0 : P.preW g Mk (fun k => P.lateW g z (fun _ _ => 1) e k) k (t' + 1) (ext w' ℓ) = 0 := by
          cases k with
          | zero => rfl
          | succ k => simp only [preW, P.l2_run_none _ hl]
        rw [h0, mul_zero, if_neg hl]
        exact mul_nonneg hK.le (by split_ifs <;> norm_num)

/-! ## At the launch -/

theorem lateL_split (hd : 2 ≤ d) {g : Factor d} (hg : ∀ t w ℓ, 0 ≤ g t w ℓ) (B : ℕ) {lam : ℝ}
    (hl : 0 < lam) {t : ℕ} (w : Word d t) (ℓ : Letter d) (b : Fin d) :
    P.lateL B g w ℓ b ≤ lam * P.lateL B (fun _ _ _ => 1) w ℓ b +
      P.lateL B (pow32 g) w ℓ b / Real.sqrt lam := by
  unfold lateL
  cases P.run w with
  | none => simp
  | some st =>
    simp only
    cases P.slots st.cur st.pred b with
    | none => simp
    | some z =>
      simp only
      have h := P.preW_split hg (P.inner st (ℓ.1 ℓ.2) B)
        (fun k => P.lateW g z (fun _ _ => 1) (B + 1) k)
        (fun k => P.lateW (fun _ _ _ => 1) z (fun _ _ => 1) (B + 1) k)
        (fun k => P.lateW (pow32 g) z (fun _ _ => 1) (B + 1) k) hl
        (fun k t' w' a ha => P.lateW_split hg z hl k (B + 1) t' w' a ha)
        P.S.card (t + 1) (ext w ℓ) 1 zero_le_one
      simpa using h

theorem lateL_le_failW (hd : 2 ≤ d) {g : Factor d} (hg : ∀ t w ℓ, 0 ≤ g t w ℓ) (B : ℕ) {t : ℕ}
    (w : Word d t) (hw : P.live w) (ℓ : Letter d) (b : Fin d) (hb : b ≠ ℓ.1 ℓ.2) :
    P.lateL B g w ℓ b ≤ ((d.factorial * d : ℕ) : ℝ) * P.failW g t P.S.card (t + 1) (ext w ℓ) := by
  have hK := l2_card_pos hd
  obtain ⟨st, hst⟩ := (P.en_live_iff w).1 hw
  unfold lateL
  rw [hst]
  simp only
  cases hz : P.slots st.cur st.pred b with
  | none => exact mul_nonneg hK.le (P.en_failW_nonneg hg _ _ _ _)
  | some z =>
    simp only
    by_cases hl : P.live (ext w ℓ)
    · obtain ⟨st₁, hst₁⟩ := (P.en_live_iff _).1 hl
      have hstep : P.step st ℓ = some st₁ := by rw [P.run_ext, hst] at hst₁; exact hst₁
      have hzu : st₁.cur ≠ z := by
        obtain ⟨u, hu, -, rfl⟩ := P.step_eq_some hstep
        intro huz
        simp only at huz
        subst huz
        exact hb (P.slot_inj _ _ _ _ _ hz hu)
      exact P.preW_late_le_failW hd hg _ (B + 1) P.S.card (t + 1) (ext w ℓ) st₁
        (P.finv_launch w st hst ℓ st₁ hstep hz hzu)
    · have h0 : P.preW g (P.inner st (ℓ.1 ℓ.2) B) (fun k => P.lateW g z (fun _ _ => 1) (B + 1) k)
          P.S.card (t + 1) (ext w ℓ) = 0 := by
        cases P.S.card with
        | zero => rfl
        | succ k => simp only [preW, P.l2_run_none _ hl]
      rw [h0]
      exact mul_nonneg hK.le (P.en_failW_nonneg hg _ _ _ _)

theorem lateW_nonneg {g : Factor d} (hg : ∀ t w ℓ, 0 ≤ g t w ℓ) (z : V) :
    ∀ (k e t' : ℕ) (w' : Word d t'), 0 ≤ P.lateW g z (fun _ _ => 1) e k t' w'
  | 0, _, _, _ => le_rfl
  | k + 1, e, t', w' => by
    simp only [lateW]
    split
    · exact le_rfl
    · split_ifs
      · exact zero_le_one
      · exact le_rfl
      · exact am_avgL_nonneg fun ℓ => mul_nonneg (hg _ _ _) (lateW_nonneg hg z k _ _ _)

theorem lateL_nonneg {g : Factor d} (hg : ∀ t w ℓ, 0 ≤ g t w ℓ) (B : ℕ) {t : ℕ} (w : Word d t)
    (ℓ : Letter d) (b : Fin d) : 0 ≤ P.lateL B g w ℓ b := by
  unfold lateL
  split
  · exact le_rfl
  · split
    · exact le_rfl
    · exact P.preW_nonneg hg _ _ (fun k t w => P.lateW_nonneg hg _ k _ t w) _ _ _

/-- The late row value: the late arrivals of all letters and all target slots. -/
noncomputable def lateRow (hd : 2 ≤ d) (R M B : ℕ) : Fn d := fun t w =>
  avgL (fun ℓ => ∑ b : Fin d, if b = ℓ.1 ℓ.2 then 0 else P.lateL B ((P.toTree hd).lFac R M) w ℓ b)

theorem lateRow_nonneg (hd : 2 ≤ d) (R M B t : ℕ) (w : Word d t) : 0 ≤ P.lateRow hd R M B t w :=
  am_avgL_nonneg fun ℓ => Finset.sum_nonneg fun b _ => by
    split_ifs
    · exact le_rfl
    · exact P.lateL_nonneg (P.lFac_nonneg hd R M) B w ℓ b

end DirectedProblem

/-- **L2-UNCLEAN.** For every `ε > 0` and `R`, for `M` large, for every `B ≥ 1` and all
sufficiently large far scales, the late arrivals have remaining sum `≤ ε` over far launches. -/
theorem l2_late_sum {d : ℕ} (hd : 2 ≤ d) : ∀ ε : ℝ, 0 < ε → ∀ R : ℕ, ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M →
    ∀ B : ℕ, 1 ≤ B → ∃ N₀ : ℕ, ∀ Nf : ℕ, N₀ ≤ Nf → ∀ (V : Type) [DecidableEq V]
      (P : DirectedProblem V d), UnifRem P.liveP ((P.toTree hd).onFull Nf (P.lateRow hd R M B)) ε := by
  classical
  intro ε hε R
  obtain ⟨C₃, hC₃⟩ := scale_lemma1_moments hd (3 / 2) (by norm_num) (by norm_num)
  obtain ⟨Cg, hCg0, hCg⟩ := DirectedProblem.l2_late_geo hd
  obtain ⟨M₁, hM₁⟩ := hC₃ R
  refine ⟨M₁, fun M hM B hB => ?_⟩
  set K : ℝ := ((d.factorial * d : ℕ) : ℝ) with hKdef
  have hK : 0 < K := am_card_pos hd
  have hdp : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set C3 : ℝ := max C₃ 0 with hC3
  have hC30 : 0 ≤ C3 := le_max_right _ _
  set lam : ℝ := (2 * d * K * (C3 + 1) / ε) ^ 2 with hlam
  have hlam0 : 0 < lam := by positivity
  have hslam : Real.sqrt lam = 2 * d * K * (C3 + 1) / ε := by
    rw [hlam, Real.sqrt_sq (by positivity)]
  obtain ⟨CB, NB, hCB⟩ := entry_sum hd B
  set CB' : ℝ := max CB 0 with hCB'
  obtain ⟨Lmin, hLmin⟩ := exists_nat_gt (2 * lam * d * Cg * CB' / ε)
  refine ⟨max NB (3 * (2 * B + 4 + Lmin + 1)), fun Nf hNf V _ P => ?_⟩
  have hNB : NB ≤ Nf := le_trans (le_max_left _ _) hNf
  have hN3 : 2 * B + 4 + Lmin + 1 ≤ Nf / 3 := by
    have := le_trans (le_max_right _ _) hNf; omega
  have hN : 2 * B + 4 ≤ Nf / 3 := by omega
  set L : ℕ := Nf / 3 - B - 1 with hL
  have hLpos : (Lmin : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast (by omega : Lmin + 1 ≤ L)
  have hL0 : (0 : ℝ) < L := by linarith [(Nat.cast_nonneg Lmin : (0 : ℝ) ≤ Lmin)]
  set c₁ : ℝ := lam * d * (Cg / (L : ℝ)) with hc₁
  set c₂ : ℝ := d * K / Real.sqrt lam with hc₂
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hc₂0 : 0 ≤ c₂ := by positivity
  set g := (P.toTree hd).lFac R M with hg
  have hg0 : ∀ t w ℓ, 0 ≤ g t w ℓ := P.lFac_nonneg hd R M
  have hg3 : ∀ t w ℓ, 0 ≤ DirectedProblem.pow32 g t w ℓ := DirectedProblem.pow32_nonneg hg0
  -- pointwise bound
  have hpt : ∀ t (w : Word d t), P.liveP t w →
      (P.toTree hd).onFull Nf (P.lateRow hd R M B) t w ≤
        c₁ * (P.toTree hd).onFull Nf (P.entryProb B) t w + c₂ * P.yW (DirectedProblem.pow32 g) t w := by
    intro t w hw
    have hyW := P.en_yW_nonneg hg3 t w
    unfold DeletionTree.onFull
    split_ifs with hfar
    · obtain ⟨st, hst⟩ := (P.en_live_iff w).1 hw
      have hb := P.en_ball hd Nf w st hst hfar
      have hent : P.entryProb B t w = avgL (fun ℓ => P.hitProb (P.inner st (ℓ.1 ℓ.2) B) P.S.card
          (t + 1) (ext w ℓ)) := by
        simp only [DirectedProblem.entryProb, hst]
        congr 1; funext ℓ
        rw [P.en_markedSet_eq hb _ (by omega)]
      rw [hent]
      unfold DirectedProblem.lateRow DirectedProblem.yW
      rw [← am_avgL_smul, ← am_avgL_smul, ← am_avgL_add]
      refine am_avgL_mono fun ℓ => ?_
      have hhit : 0 ≤ P.hitProb (P.inner st (ℓ.1 ℓ.2) B) P.S.card (t + 1) (ext w ℓ) := by
        rw [P.en_hitProb_eq]
        have : ∀ (k t' : ℕ) (w' : Word d t'), 0 ≤ P.hitW (fun _ _ _ => (1 : ℝ)) (P.inner st (ℓ.1 ℓ.2) B) k t' w' := by
          intro k
          induction k with
          | zero => intro _ _; exact le_rfl
          | succ k ih =>
            intro t' w'
            simp only [DirectedProblem.hitW]
            split
            · exact le_rfl
            · split_ifs
              · exact zero_le_one
              · exact am_avgL_nonneg fun ℓ' => mul_nonneg zero_le_one (ih _ _)
        exact this _ _ _
      have hfw := P.en_failW_nonneg hg3 t P.S.card (t + 1) (ext w ℓ)
      have hterm : ∀ b : Fin d, (if b = ℓ.1 ℓ.2 then 0 else P.lateL B g w ℓ b) ≤
          lam * (Cg / (L : ℝ) * P.hitProb (P.inner st (ℓ.1 ℓ.2) B) P.S.card (t + 1) (ext w ℓ)) +
            K * P.failW (DirectedProblem.pow32 g) t P.S.card (t + 1) (ext w ℓ) / Real.sqrt lam := by
        intro b
        split_ifs with hba
        · positivity
        · have h1 := P.lateL_split hd hg0 B hlam0 w ℓ b
          have h2 := hCg B Nf hB hN P w st hst hfar ℓ b hba
          have h3 := P.lateL_le_failW hd hg3 B w hw ℓ b hba
          have hs := Real.sqrt_pos.2 hlam0
          calc P.lateL B g w ℓ b ≤ lam * P.lateL B (fun _ _ _ => 1) w ℓ b +
                P.lateL B (DirectedProblem.pow32 g) w ℓ b / Real.sqrt lam := h1
            _ ≤ _ := by
                gcongr
      calc ∑ b : Fin d, (if b = ℓ.1 ℓ.2 then 0 else P.lateL B g w ℓ b)
          ≤ ∑ _b : Fin d, (lam * (Cg / (L : ℝ) * P.hitProb (P.inner st (ℓ.1 ℓ.2) B) P.S.card (t + 1)
              (ext w ℓ)) + K * P.failW (DirectedProblem.pow32 g) t P.S.card (t + 1) (ext w ℓ) /
                Real.sqrt lam) := Finset.sum_le_sum fun b _ => hterm b
        _ = c₁ * P.hitProb (P.inner st (ℓ.1 ℓ.2) B) P.S.card (t + 1) (ext w ℓ) +
              c₂ * P.failW (DirectedProblem.pow32 g) t P.S.card (t + 1) (ext w ℓ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc₁, hc₂]
            ring
    · have := P.lateRow_nonneg hd R M B t w
      exact add_nonneg (mul_nonneg hc₁0 le_rfl) (mul_nonneg hc₂0 hyW)
  intro k t0 w0
  by_cases hw0 : P.live w0
  · have h1 := s1_remSum_mono P.liveP (Y := (P.toTree hd).onFull Nf (P.lateRow hd R M B))
      (Y' := fun t w => c₁ * (P.toTree hd).onFull Nf (P.entryProb B) t w +
        c₂ * P.yW (DirectedProblem.pow32 g) t w) 0 (fun t _ w hw => hpt t w hw) k t0 w0 (Nat.zero_le _)
    rw [s1_remSum_add, s1_remSum_smul, s1_remSum_smul] at h1
    have h2 : remSum P.liveP ((P.toTree hd).onFull Nf (P.entryProb B)) k t0 w0 ≤ CB' :=
      le_trans (hCB Nf hNB V P k t0 w0) (le_max_left _ _)
    have h3 := P.en_remSum_yW_le hd hg3 k t0 w0
    have h4 : condE (pairMaxFrom P.liveP t0 (fun t w s => stepProd (DirectedProblem.pow32 g) t w s))
        (k + P.S.card + 1) t0 w0 ≤ C3 := by
      have e : (fun t (w : Word d t) s => stepProd (DirectedProblem.pow32 g) t w s) =
          fun t w s => stepProd g t w s ^ (3 / 2 : ℝ) := by
        funext t w s; exact DirectedProblem.stepProd_pow32 hg0 t w s
      rw [e]
      exact le_trans ((hM₁ M hM P.S.card (P.toTree hd) t0 w0 hw0 _).2) (le_max_left _ _)
    have hs := Real.sqrt_pos.2 hlam0
    have hc1 : c₁ * CB' ≤ ε / 2 := by
      rw [hc₁]
      have hLm : 2 * lam * d * Cg * CB' / ε < (L : ℝ) := by linarith
      rw [div_lt_iff₀ hε] at hLm
      rw [show lam * d * (Cg / (L : ℝ)) * CB' = (lam * d * Cg * CB') / L by ring,
        div_le_iff₀ hL0]
      nlinarith [le_max_right CB 0]
    have hc2 : c₂ * C3 ≤ ε / 2 := by
      rw [hc₂, hslam]
      rw [show (d : ℝ) * K / (2 * d * K * (C3 + 1) / ε) * C3 = ε / 2 * (C3 / (C3 + 1)) by
        field_simp]
      have : C3 / (C3 + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      nlinarith
    calc remSum P.liveP ((P.toTree hd).onFull Nf (P.lateRow hd R M B)) k t0 w0
        ≤ c₁ * remSum P.liveP ((P.toTree hd).onFull Nf (P.entryProb B)) k t0 w0 +
            c₂ * remSum P.liveP (P.yW (DirectedProblem.pow32 g)) k t0 w0 := h1
      _ ≤ c₁ * CB' + c₂ * C3 := by
          gcongr
          exact le_trans h3 h4
      _ ≤ ε := by linarith
  · rw [om_remSum_dead P.liveP _ k t0 w0 hw0]
    exact hε.le

end CritFPTAS
