import CritFPTAS.SCObsDefsPlan
import CritFPTAS.SCClockEst

/-!
# SC-OBS (obligation `scobs`): node `lr_means` (node file)

Round-1 parallel proving plan (report `formalization/reports/SCOBS-design.md` §11, §12.lr_means).
Frozen statement: `SCObsSubNodes.lean:49` (`CritFPTAS.SCObs.lr_means : LrMeansStmt`), proposition
`LrMeansStmt` in `SCObsDefsPlan.lean:191` (sha256 `7e78f42d…f9e0`). May assume: none.

Source (observations.md §3): "For a fixed `h` the conditional exponential moment in `L_t(h)` is a
martingale … For the remaining jump increments use `p_z(t,0)L_t^+(h)=p_z(t,h)V_t`."

Proof (one step of the clock experiment `clockOf H lam D ε`, seen through the tilt `h`):
* **Tilt lemma** `lr_means_postE_tilt`: for an independent announced set `A`,
  `E_{A,k}[g · e^{⟨h,X⟩}] = E^{b'}_{V−N[A]}[g(A ∪ ·)] · E_{A,k}[e^{⟨h,X⟩}]` where `b' = actK k · e^h`
  is the tilted posterior activity (`postE_eq_hcE`; on `J ⊆ V − N[A]`,
  `e^{⟨h,X(A∪J)⟩} = e^{⟨h,X(A)⟩} ∏_{v∈J} e^{h_v}`). Hence `tiltMean = (1 or p^{b'}_{V−N[A]}(i)) − p_i`
  (`lr_means_tiltMean_eq`), and `b' = actObs lam D (gridT ε k) h` (`actK_eq_exp`).
* (1) `actObs (t_{k+1}) = disc (actObs t_k) D ε` (`lr_means_act_succ`: `t_{k+1} = t_k − log(1−ε)`),
  then DISC0 `hcE_disc_sub_le` and `sum_hcOcc_le_card`.
* `lr_means_avail_eq`: `(clockOf H lam D ε).avail S = availU H S` holds only propositionally (the
  two `Finset.filter` predicates carry different `Decidable` instances: `availU` is elaborated with
  `Fintype V` in scope), so it is used by `rw`, never by `rfl`.
* (2) `avail (S ∪ {z}) = delN (avail S) z` (`avail_insert`); at equal `k` the jump of the tilted mean
  is exactly `inflObs`; the remaining discount is DISC0 on `delN (avail S) z`.
* (3) `transProb S k N · postE (S∪N) (k+1) f = Σ_I postLaw S k I · stepW I S N · f I`
  (`lr_means_trans_postE`, from `postLaw_step`), `stepW I S {z} ≤ ε σ_z(I)`, and the tilt lemma with
  `g = σ_z`.
* (4) `postE_mix`.
* (5) the same identity, `e^{⟨h,X⟩} ∈ [e^{−Σ|h|}, e^{Σ|h|}]` (`p ∈ [0,1]`), `announce_two_le`,
  `unannOcc_le_card`.

Reused (root): `SCClock.ClockData.postE_eq_hcE`, `postLaw_step`, `postE_mix`, `announce_two_le`,
`unannOcc_le_card`, `sum_postLaw`, `postLaw_nonneg`, `stepW_nonneg`, `actK_nonneg`, `actK_eq_exp`,
`mem_avail`, `avail_insert`, `union_mem_indep`, `disjoint_of_mem_avail`, `SCClock.hcE_disc_sub_le`,
`sum_hcOcc_le_card`, `hcOcc_of_notMem`, `hcE_const`, `Zw_pos`, `mem_indepSets`, `gridT`.

Main theorem `CritFPTAS.SCObs.N.lr_means : LrMeansStmt` (§11.2 convention); `N.lr_means_proof` is
the same theorem under the name requested by the prover task.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCObs.N

open Finset SimpleGraph SCClock

/-! ### Elementary helpers -/

section general

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem lr_means_occ_union {A J : Finset V} (hd : Disjoint J A) (i : V) :
    occ i (A ∪ J) = occ i A + occ i J := by
  unfold occ
  by_cases hA : i ∈ A
  · have hJ : i ∉ J := fun hJ => disjoint_left.mp hd hJ hA
    simp [hA, hJ]
  · by_cases hJ : i ∈ J <;> simp [hA, hJ]

theorem lr_means_sum_occ (h : V → ℝ) (J : Finset V) :
    ∑ i, h i * occ i J = ∑ i ∈ J, h i := by
  unfold occ
  simp only [mul_ite, mul_one, mul_zero]
  rw [sum_ite_mem, univ_inter]

/-- On a configuration `A ∪ J` with `J` disjoint from `A`, the tilt factor splits. -/
theorem lr_means_E_union {A J : Finset V} (hd : Disjoint J A) (p h : V → ℝ) :
    Real.exp (∑ i, h i * (occ i (A ∪ J) - p i)) =
      Real.exp (∑ i, h i * (occ i A - p i)) * ∏ v ∈ J, Real.exp (h v) := by
  rw [← Real.exp_sum, ← Real.exp_add, ← lr_means_sum_occ h J, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [lr_means_occ_union hd]
  ring

/-- `e^{⟨h,X⟩} ∈ [e^{−Σ|h|}, e^{Σ|h|}]` when `p ∈ [0,1]`. -/
theorem lr_means_E_bounds {p : V → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (h : V → ℝ)
    (I : Finset V) :
    Real.exp (-∑ i, |h i|) ≤ Real.exp (∑ i, h i * (occ i I - p i)) ∧
      Real.exp (∑ i, h i * (occ i I - p i)) ≤ Real.exp (∑ i, |h i|) := by
  have hb : ∀ i, |h i * (occ i I - p i)| ≤ |h i| := by
    intro i
    rw [abs_mul]
    have h1 : |occ i I - p i| ≤ 1 := by
      have := hp i
      unfold occ
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    exact mul_le_of_le_one_right (abs_nonneg _) h1
  have h1 : |∑ i, h i * (occ i I - p i)| ≤ ∑ i, |h i| :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hb i)
  have h2 := abs_le.mp h1
  exact ⟨Real.exp_le_exp.mpr h2.1, Real.exp_le_exp.mpr h2.2⟩

theorem lr_means_occ01 (i : V) (J : Finset V) : 0 ≤ occ i J ∧ occ i J ≤ 1 := by
  unfold occ; split_ifs <;> norm_num

theorem lr_means_hcOcc_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] {b : V → ℝ}
    (hb : ∀ v, 0 ≤ b v) (T : Finset V) (z : V) : 0 ≤ hcOcc G b T z := by
  unfold hcOcc hcE
  exact div_nonneg (sum_nonneg fun J _ => mul_nonneg (prod_nonneg fun v _ => hb v)
    (lr_means_occ01 z J).1) (Zw_pos (G := G) hb T).le

theorem lr_means_hcE_sub_const (G : SimpleGraph V) [DecidableRel G.Adj] {b : V → ℝ}
    (hb : ∀ v, 0 ≤ b v) (T : Finset V) (f : Finset V → ℝ) (c : ℝ) :
    hcE G b T (fun J => f J - c) = hcE G b T f - c := by
  have hZ := (Zw_pos (G := G) hb T).ne'
  unfold hcE
  have e : (∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * (f J - c)) =
      (∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * f J) - c * Zw G b T := by
    unfold Zw
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun J _ => by ring
  rw [e, sub_div, mul_div_assoc, div_self hZ, mul_one]

/-- DISC0 for an occupancy, with the crude bound `Σ_{z∈D} p_z ≤ |T| ≤ |V|`. -/
theorem lr_means_disc_occ (G : SimpleGraph V) [DecidableRel G.Adj] {b : V → ℝ}
    (hb : ∀ v, 0 ≤ b v) (T D : Finset V) (i : V) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hεn : 2 * (Fintype.card V : ℝ) * ε ≤ 1) :
    |hcOcc G (disc b D ε) T i - hcOcc G b T i| ≤ 2 * ε * Fintype.card V := by
  have hc : (T.card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ T
  have hεT : 2 * (T.card : ℝ) * ε ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by linarith) hε0).trans hεn
  have h2ε : 0 ≤ 2 * ε := by linarith
  calc |hcOcc G (disc b D ε) T i - hcOcc G b T i| ≤ 2 * ε * ∑ z ∈ D, hcOcc G b T z :=
        hcE_disc_sub_le (G := G) hb T D (occ i) (lr_means_occ01 i) hε0 hεT
    _ ≤ 2 * ε * T.card := mul_le_mul_of_nonneg_left (sum_hcOcc_le_card (G := G) hb T D) h2ε
    _ ≤ 2 * ε * Fintype.card V := mul_le_mul_of_nonneg_left hc h2ε

end general

/-! ### The tilt lemma for a general clock experiment -/

section clock

variable {V : Type*} [Fintype V] [DecidableEq V] {M : ClockData V}

/-- The one-step identity `transProb A k N · E_{A∪N,k+1}[f] = Σ_I π_{A,k}(I) P(N | I, A) f(I)`
(from the proof of `ClockData.postE_mix`). -/
theorem lr_means_trans_postE (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S)
    (k : ℕ) (N : Finset V) (f : Finset V → ℝ) :
    M.transProb A k N * M.postE (A ∪ N) (k + 1) f =
      ∑ I ∈ indepSets M.G M.S, M.postLaw A k I * M.stepW I A N * f I := by
  unfold ClockData.postE
  rw [mul_sum]
  refine sum_congr rfl fun I _ => ?_
  rw [ClockData.postLaw_step hM hA k I N]
  ring

/-- A single announcement at `z` has conditional probability at most `ε σ_z`. -/
theorem lr_means_stepW_single_le (hM : M.Valid) (I A : Finset V) (z : V) :
    M.stepW I A {z} ≤ M.ε * occ z I := by
  unfold ClockData.stepW
  split_ifs with hN
  · have hzI : z ∈ I := (mem_inter.mp (mem_sdiff.mp (hN (mem_singleton_self z))).1).1
    rw [card_singleton, pow_one, show occ z I = 1 by simp [occ, hzI], mul_one]
    exact mul_le_of_le_one_right hM.eps_nonneg
      (pow_le_one₀ (by linarith [hM.eps_le_one]) (by linarith [hM.eps_nonneg]))
  · exact mul_nonneg hM.eps_nonneg (lr_means_occ01 z I).1

/-- An already announced site is not announced again. -/
theorem lr_means_stepW_single_zero (I A : Finset V) {z : V} (hz : z ∈ A) :
    M.stepW I A {z} = 0 := by
  unfold ClockData.stepW
  rw [if_neg]
  intro hN
  exact (mem_sdiff.mp (hN (mem_singleton_self z))).2 hz

/-- Raw form of the tilt: `E_{A,k}[g e^{⟨h,X⟩}] = e^{⟨h,X(A)⟩} Σ_J ∏_J b' · g(A∪J) / Z(actK k)`. -/
theorem lr_means_postE_tilt_raw (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S)
    (k : ℕ) (p h : V → ℝ) (g : Finset V → ℝ) :
    M.postE A k (fun I => g I * Real.exp (∑ i, h i * (occ i I - p i))) =
      Real.exp (∑ i, h i * (occ i A - p i)) *
        (∑ J ∈ indepSets M.G (M.avail A), (∏ v ∈ J, M.actK k v * Real.exp (h v)) * g (A ∪ J)) /
          Zw M.G (M.actK k) (M.avail A) := by
  rw [ClockData.postE_eq_hcE hM hA]
  unfold hcE
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun J hJ => ?_
  show (∏ v ∈ J, M.actK k v) * (g (A ∪ J) * Real.exp (∑ i, h i * (occ i (A ∪ J) - p i))) = _
  rw [lr_means_E_union (ClockData.disjoint_of_mem_avail hJ), prod_mul_distrib]
  ring

theorem lr_means_tiltMom_eq (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S)
    (k : ℕ) (p h : V → ℝ) :
    tiltMom M p h A k = Real.exp (∑ i, h i * (occ i A - p i)) *
      Zw M.G (fun v => M.actK k v * Real.exp (h v)) (M.avail A) /
        Zw M.G (M.actK k) (M.avail A) := by
  have e := lr_means_postE_tilt_raw hM hA k p h (fun _ => 1)
  simp only [one_mul, mul_one] at e
  unfold tiltMom
  rw [e]
  rfl

theorem lr_means_tilt_nonneg (hM : M.Valid) (k : ℕ) (h : V → ℝ) :
    ∀ v, 0 ≤ M.actK k v * Real.exp (h v) := fun v =>
  mul_nonneg (ClockData.actK_nonneg hM k v) (Real.exp_pos _).le

theorem lr_means_tiltMom_pos (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S)
    (k : ℕ) (p h : V → ℝ) : 0 < tiltMom M p h A k := by
  rw [lr_means_tiltMom_eq hM hA]
  exact div_pos (mul_pos (Real.exp_pos _) (Zw_pos (G := M.G) (lr_means_tilt_nonneg hM k h) _))
    (Zw_pos (G := M.G) (ClockData.actK_nonneg hM k) _)

/-- **Tilt lemma.** The posterior reweighted by `e^{⟨h,X⟩}` is the hard-core law on `V − N[A]` at
the tilted activities `actK k · e^h`. -/
theorem lr_means_postE_tilt (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S)
    (k : ℕ) (p h : V → ℝ) (g : Finset V → ℝ) :
    M.postE A k (fun I => g I * Real.exp (∑ i, h i * (occ i I - p i))) =
      hcE M.G (fun v => M.actK k v * Real.exp (h v)) (M.avail A) (fun J => g (A ∪ J)) *
        tiltMom M p h A k := by
  have h1 := (Zw_pos (G := M.G) (lr_means_tilt_nonneg hM k h) (M.avail A)).ne'
  have h2 := (Zw_pos (G := M.G) (ClockData.actK_nonneg hM k) (M.avail A)).ne'
  rw [lr_means_postE_tilt_raw hM hA, lr_means_tiltMom_eq hM hA]
  unfold hcE
  field_simp

theorem lr_means_tiltMean_eq (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S)
    (k : ℕ) (p h : V → ℝ) (i : V) :
    tiltMean M p h A k i =
      (if i ∈ A then 1 else hcOcc M.G (fun v => M.actK k v * Real.exp (h v)) (M.avail A) i) -
        p i := by
  have hb := lr_means_tilt_nonneg hM k h
  have key : M.postE A k (fun I => (occ i I - p i) * Real.exp (∑ j, h j * (occ j I - p j))) =
      hcE M.G (fun v => M.actK k v * Real.exp (h v)) (M.avail A) (fun J => occ i (A ∪ J) - p i) *
        tiltMom M p h A k :=
    lr_means_postE_tilt hM hA k p h (fun I => occ i I - p i)
  unfold tiltMean
  rw [key, mul_div_assoc, div_self (lr_means_tiltMom_pos hM hA k p h).ne', mul_one,
    lr_means_hcE_sub_const M.G hb (M.avail A) (fun J => occ i (A ∪ J)) (p i)]
  congr 1
  by_cases hi : i ∈ A
  · rw [if_pos hi]
    have : (fun J => occ i (A ∪ J)) = fun _ => (1 : ℝ) := funext fun J => by simp [occ, hi]
    rw [this, hcE_const hb]
  · rw [if_neg hi]
    have : (fun J => occ i (A ∪ J)) = occ i := funext fun J => by simp [occ, hi]
    rw [this]
    rfl

end clock

/-! ### The clock experiment `clockOf H lam D ε` -/

section clockOf

variable {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- The tilted posterior activities are `actObs lam D t_k h` (`t_k = gridT ε k`). -/
theorem lr_means_act_eq (lam : V → ℝ) (D : Finset V) {ε : ℝ} (hε1 : ε < 1) (k : ℕ)
    (h : V → ℝ) :
    (fun v => (clockOf H lam D ε).actK k v * Real.exp (h v)) = actObs lam D (gridT ε k) h := by
  funext v
  rw [ClockData.actK_eq_exp (M := clockOf H lam D ε) hε1]
  show (if v ∈ D then lam v * Real.exp (-(gridT ε k)) else lam v) * Real.exp (h v) =
    lam v * Real.exp (h v - if v ∈ D then gridT ε k else 0)
  split_ifs
  · rw [sub_eq_add_neg, Real.exp_add]; ring
  · rw [sub_zero]

/-- One step discounts the tilted activities on `D` by `1 − ε`. -/
theorem lr_means_act_succ (lam : V → ℝ) (D : Finset V) {ε : ℝ} (hε1 : ε < 1) (k : ℕ)
    (h : V → ℝ) :
    actObs lam D (gridT ε (k + 1)) h = disc (actObs lam D (gridT ε k) h) D ε := by
  have hl : gridT ε (k + 1) = gridT ε k - Real.log (1 - ε) := by
    unfold gridT; push_cast; ring
  funext v
  by_cases hv : v ∈ D
  · simp only [actObs, disc, if_pos hv]
    rw [hl, show h v - (gridT ε k - Real.log (1 - ε)) = (h v - gridT ε k) + Real.log (1 - ε) by
      ring, Real.exp_add, Real.exp_log (by linarith)]
    ring
  · simp only [actObs, disc, if_neg hv]

/-- The available set of the clock experiment is `availU` (the two `Finset.filter` decidability
instances differ, so this is propositional). -/
theorem lr_means_avail_eq (lam : V → ℝ) (D : Finset V) (ε : ℝ) (S : Finset V) :
    (clockOf H lam D ε).avail S = availU H S := by
  ext u; simp [ClockData.mem_avail, availU, clockOf]

theorem lr_means_actObs_nonneg {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) (D : Finset V) (t : ℝ)
    (h : V → ℝ) : ∀ v, 0 ≤ actObs lam D t h v := fun v =>
  mul_nonneg (hlam v) (Real.exp_pos _).le

theorem lr_means_tiltMean_clock {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) (D : Finset V) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (p h : V → ℝ) {S : Finset V} (hS : S ∈ indepSets H univ)
    (k : ℕ) (i : V) :
    tiltMean (clockOf H lam D ε) p h S k i =
      (if i ∈ S then 1 else hcOcc H (actObs lam D (gridT ε k) h) (availU H S) i) - p i := by
  have hM : (clockOf H lam D ε).Valid := ⟨hlam, hε0, hε1.le⟩
  have e := lr_means_tiltMean_eq hM hS k p h i
  rw [lr_means_act_eq H lam D hε1 k h, lr_means_avail_eq H lam D ε S] at e
  exact e

theorem lr_means_postE_occ_clock {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) (D : Finset V) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (p h : V → ℝ) {S : Finset V} (hS : S ∈ indepSets H univ)
    (k : ℕ) {z : V} (hzS : z ∉ S) :
    (clockOf H lam D ε).postE S k (fun I => occ z I * Real.exp (∑ i, h i * (occ i I - p i))) =
      hcOcc H (actObs lam D (gridT ε k) h) (availU H S) z * tiltMom (clockOf H lam D ε) p h S k := by
  have hM : (clockOf H lam D ε).Valid := ⟨hlam, hε0, hε1.le⟩
  have e := lr_means_postE_tilt hM hS k p h (occ z)
  have hf : (fun J => occ z (S ∪ J)) = occ z := funext fun J => by simp [occ, hzS]
  rw [hf, lr_means_act_eq H lam D hε1 k h, lr_means_avail_eq H lam D ε S] at e
  exact e

end clockOf

/-! ### The node theorem -/

/-- **lr_means** (frozen `SCObsSubNodes.lean:49`, proposition `SCObsDefsPlan.lean:191`). -/
theorem lr_means : LrMeansStmt := by
  intro V _ _ H _ lam D ε p h S k hlam hp hε0 hε1 hεn hS
  have hM : (clockOf H lam D ε).Valid := ⟨hlam, hε0, hε1.le⟩
  have hb := lr_means_actObs_nonneg hlam D (gridT ε k) h
  have h2ε : 0 ≤ 2 * ε * (Fintype.card V : ℝ) :=
    mul_nonneg (by linarith) (Nat.cast_nonneg _)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  -- (1) no announcement: DISC0 on `V − N[S]`
  · intro i
    rw [lr_means_tiltMean_clock H hlam D hε0 hε1 p h hS (k + 1) i,
      lr_means_tiltMean_clock H hlam D hε0 hε1 p h hS k i, lr_means_act_succ lam D hε1 k h]
    by_cases hi : i ∈ S
    · rw [if_pos hi, if_pos hi, sub_self, abs_zero]
      exact h2ε
    · rw [if_neg hi, if_neg hi]
      have e : hcOcc H (disc (actObs lam D (gridT ε k) h) D ε) (availU H S) i - p i -
          (hcOcc H (actObs lam D (gridT ε k) h) (availU H S) i - p i) =
          hcOcc H (disc (actObs lam D (gridT ε k) h) D ε) (availU H S) i -
            hcOcc H (actObs lam D (gridT ε k) h) (availU H S) i := by ring
      rw [e]
      exact lr_means_disc_occ H hb (availU H S) D i hε0 hεn
  -- (2) one announcement at an available `z`: the jump is `inflObs`, plus DISC0
  · intro z _ hz i
    have hzS : z ∉ S := (mem_filter.mp hz).2.1
    have hz' : z ∈ (clockOf H lam D ε).avail S := by
      rw [lr_means_avail_eq H lam D ε S]; exact hz
    have hz1 : ({z} : Finset V) ∈
        indepSets (clockOf H lam D ε).G ((clockOf H lam D ε).avail S) := by
      rw [mem_indepSets]
      refine ⟨singleton_subset_iff.mpr hz', fun x hx y hy => ?_⟩
      rw [mem_singleton] at hx hy
      subst hx; subst hy; exact SimpleGraph.irrefl _
    have hS' : S ∪ {z} ∈ indepSets H univ :=
      ClockData.union_mem_indep (M := clockOf H lam D ε) hS hz1
    have hav : availU H (S ∪ {z}) = delN H (availU H S) z := by
      rw [union_singleton, ← lr_means_avail_eq H lam D ε, ← lr_means_avail_eq H lam D ε]
      exact ClockData.avail_insert (M := clockOf H lam D ε) S z
    rw [lr_means_tiltMean_clock H hlam D hε0 hε1 p h hS' (k + 1) i,
      lr_means_tiltMean_clock H hlam D hε0 hε1 p h hS k i, lr_means_act_succ lam D hε1 k h,
      hav]
    unfold inflObs
    rw [if_pos hz]
    set b := actObs lam D (gridT ε k) h with hbdef
    set T := availU H S with hT
    set T' := delN H T z with hT'
    by_cases hiz : i = z
    · have hiS : i ∉ S := hiz ▸ hzS
      rw [if_pos (show i ∈ S ∪ {z} by simp [hiz]), if_neg hiS, if_pos hiz]
      have e : (1 : ℝ) - p i - (hcOcc H b T i - p i) - (1 - hcOcc H b T i) = 0 := by ring
      rw [e, abs_zero]
      exact h2ε
    · by_cases hiS : i ∈ S
      · have hiT : i ∉ T := fun hiT => (mem_filter.mp hiT).2.1 hiS
        have hiT' : i ∉ T' := fun hiT' =>
          hiT (mem_of_mem_erase (mem_filter.mp hiT').1)
        rw [if_pos (mem_union_left _ hiS), if_pos hiS, if_neg hiz,
          hcOcc_of_notMem (G := H) b hiT, hcOcc_of_notMem (G := H) b hiT']
        have e : (1 : ℝ) - p i - (1 - p i) - (0 - 0) = 0 := by ring
        rw [e, abs_zero]
        exact h2ε
      · have hiSz : i ∉ S ∪ {z} := by
          rw [mem_union, mem_singleton]; exact fun h' => h'.elim hiS hiz
        rw [if_neg hiSz, if_neg hiS, if_neg hiz]
        have e : hcOcc H (disc b D ε) T' i - p i - (hcOcc H b T i - p i) -
            (hcOcc H b T' i - hcOcc H b T i) = hcOcc H (disc b D ε) T' i - hcOcc H b T' i := by
          ring
        rw [e]
        exact lr_means_disc_occ H hb T' D i hε0 hεn
  -- (3) the tilted transition to `{z}` is at most `ε p_z(t_k, h)`
  · intro z
    by_cases hzS : z ∈ S
    · have h0 : (clockOf H lam D ε).transProb S k {z} = 0 := by
        unfold ClockData.transProb
        refine sum_eq_zero fun I _ => ?_
        rw [lr_means_stepW_single_zero I S hzS, mul_zero]
      rw [h0, zero_mul]
      exact mul_nonneg (mul_nonneg hε0 (lr_means_hcOcc_nonneg H hb _ z))
        (lr_means_tiltMom_pos hM hS k p h).le
    · have hst : ∀ I, (clockOf H lam D ε).stepW I S {z} ≤ ε * occ z I := fun I =>
        lr_means_stepW_single_le hM I S z
      calc (clockOf H lam D ε).transProb S k {z} *
            tiltMom (clockOf H lam D ε) p h (S ∪ {z}) (k + 1)
          = ∑ I ∈ indepSets H univ, (clockOf H lam D ε).postLaw S k I *
              (clockOf H lam D ε).stepW I S {z} *
                Real.exp (∑ i, h i * (occ i I - p i)) :=
            lr_means_trans_postE hM hS k {z} (fun I => Real.exp (∑ i, h i * (occ i I - p i)))
        _ ≤ ∑ I ∈ indepSets H univ, (clockOf H lam D ε).postLaw S k I * (ε * occ z I) *
              Real.exp (∑ i, h i * (occ i I - p i)) := by
            refine sum_le_sum fun I _ => ?_
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hst I) (ClockData.postLaw_nonneg hM S k I))
              (Real.exp_pos _).le
        _ = ε * (clockOf H lam D ε).postE S k
              (fun I => occ z I * Real.exp (∑ i, h i * (occ i I - p i))) := by
            unfold ClockData.postE
            rw [mul_sum]
            exact sum_congr rfl fun I _ => by ring
        _ = ε * hcOcc H (actObs lam D (gridT ε k) h) (availU H S) z *
              tiltMom (clockOf H lam D ε) p h S k := by
            rw [lr_means_postE_occ_clock H hlam D hε0 hε1 p h hS k hzS]
            ring
  -- (4) the martingale identity
  · exact (ClockData.postE_mix hM hS k (fun I => Real.exp (∑ i, h i * (occ i I - p i)))).symm
  -- (5) two or more announcements
  · have hE := fun I => lr_means_E_bounds hp h I
    have hSc : (clockOf H lam D ε).S.card = Fintype.card V := card_univ
    have htwo : ∑ N ∈ D.powerset, (if 2 ≤ N.card then (clockOf H lam D ε).transProb S k N
        else 0) ≤ ε ^ 2 * (Fintype.card V : ℝ) * (clockOf H lam D ε).unannOcc S k := by
      have := ClockData.announce_two_le hM hS k
      rw [hSc] at this
      exact this
    have hun : (clockOf H lam D ε).unannOcc S k ≤ Fintype.card V := by
      have := ClockData.unannOcc_le_card hM hS k
      rw [hSc] at this
      exact this
    have hterm : ∀ N, (clockOf H lam D ε).transProb S k N *
        tiltMom (clockOf H lam D ε) p h (S ∪ N) (k + 1) ≤
          Real.exp (∑ i, |h i|) * (clockOf H lam D ε).transProb S k N := by
      intro N
      unfold tiltMom
      rw [lr_means_trans_postE hM hS k N]
      unfold ClockData.transProb
      rw [mul_sum]
      refine sum_le_sum fun I _ => ?_
      have h0 := mul_nonneg (ClockData.postLaw_nonneg hM S k I) (ClockData.stepW_nonneg hM I S N)
      calc (clockOf H lam D ε).postLaw S k I * (clockOf H lam D ε).stepW I S N *
            Real.exp (∑ i, h i * (occ i I - p i))
          ≤ (clockOf H lam D ε).postLaw S k I * (clockOf H lam D ε).stepW I S N *
            Real.exp (∑ i, |h i|) := mul_le_mul_of_nonneg_left (hE I).2 h0
        _ = Real.exp (∑ i, |h i|) *
            ((clockOf H lam D ε).postLaw S k I * (clockOf H lam D ε).stepW I S N) := by ring
    have hmom : Real.exp (-∑ i, |h i|) ≤ tiltMom (clockOf H lam D ε) p h S k := by
      unfold tiltMom ClockData.postE
      calc Real.exp (-∑ i, |h i|)
          = ∑ I ∈ indepSets (clockOf H lam D ε).G (clockOf H lam D ε).S,
              (clockOf H lam D ε).postLaw S k I * Real.exp (-∑ i, |h i|) := by
            rw [← sum_mul, ClockData.sum_postLaw hM hS k, one_mul]
        _ ≤ _ := sum_le_sum fun I _ =>
            mul_le_mul_of_nonneg_left (hE I).1 (ClockData.postLaw_nonneg hM S k I)
    set s := ∑ i, |h i| with hs
    have hc0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
    calc ∑ N ∈ D.powerset, (if 2 ≤ N.card then (clockOf H lam D ε).transProb S k N *
            tiltMom (clockOf H lam D ε) p h (S ∪ N) (k + 1) else 0)
        ≤ ∑ N ∈ D.powerset, (if 2 ≤ N.card then
            Real.exp s * (clockOf H lam D ε).transProb S k N else 0) := by
          refine sum_le_sum fun N _ => ?_
          by_cases h2 : 2 ≤ N.card
          · rw [if_pos h2, if_pos h2]; exact hterm N
          · rw [if_neg h2, if_neg h2]
      _ = Real.exp s * ∑ N ∈ D.powerset,
            (if 2 ≤ N.card then (clockOf H lam D ε).transProb S k N else 0) := by
          rw [mul_sum]
          refine sum_congr rfl fun N _ => ?_
          by_cases h2 : 2 ≤ N.card
          · rw [if_pos h2, if_pos h2]
          · rw [if_neg h2, if_neg h2, mul_zero]
      _ ≤ Real.exp s * (ε ^ 2 * (Fintype.card V : ℝ) * (Fintype.card V : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          exact htwo.trans (mul_le_mul_of_nonneg_left hun (by positivity))
      _ = ε ^ 2 * (Fintype.card V : ℝ) ^ 2 * (Real.exp (2 * s) * Real.exp (-s)) := by
          rw [← Real.exp_add, show 2 * s + -s = s by ring]
          ring
      _ ≤ ε ^ 2 * (Fintype.card V : ℝ) ^ 2 *
            (Real.exp (2 * s) * tiltMom (clockOf H lam D ε) p h S k) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hmom (Real.exp_pos _).le
      _ = ε ^ 2 * (Fintype.card V : ℝ) ^ 2 * Real.exp (2 * s) *
            tiltMom (clockOf H lam D ε) p h S k := by ring

/-- The node theorem under the name requested by the prover task (same type as `N.lr_means`). -/
theorem lr_means_proof : LrMeansStmt := lr_means

end CritFPTAS.SCObs.N
