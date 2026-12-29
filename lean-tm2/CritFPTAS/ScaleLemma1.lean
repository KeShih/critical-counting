import CritFPTAS.ScaleDefs
import Mathlib.Analysis.Convex.Mul

/-!
# HYP-M specification, part 2: scale.md Lemma 1 (the one-sided comparison (2))

Sources: `proof/scale.md` lines 30–54 (§2), `proof/angles.md` §§1–2, 4,
`paper/parts/balance.tex` Lemma `lem:onesided`. Reviews: V1 §3 "§2 Lemma 1", S-2 §3.2.

All statements are on an arbitrary `DeletionTree` (no graph is needed: `J_R`, the truncated
recursion and the angular weights only use the tree structure and the recurrence (A1)).
"Uniformly from any starting prefix" is expressed with `remSum`/`condE` at an arbitrary live
history (see `ScaleDefs`).

How (2) is used downstream (checked against scale.md lines 83, 110, 112 and balance.tex
Lemmas `lem:entry`, `lem:strict`):
* Lemma 2, "replace W by L": the error over future far launches is at most `C_d` times
  `E max_{s ≤ t ≤ T} (W_{s,t} - L_{s,t})_+` **from the current prefix** (one forced step back to `v`
  identifies the launch uniquely). Hence (2) is stated with `pairMaxFrom` from any prefix.
* Lemma 2 (unclean arrivals) and §3 (`E_h` summability) use the **3/2 moment** of the two-endpoint
  supremum of `L`, from any prefix: `scale_lemma1_moments`.
-/

namespace CritFPTAS

open Finset

namespace DeletionTree

variable {d N : ℕ} (T : DeletionTree d N)

end DeletionTree

open DeletionTree

/-! ## Toolkit: value functions on the word tree

General facts about `condE`, `remSum`, `liveMaxFrom`, `endMaxFrom` used throughout the HYP-M chain,
including a Doob-type maximal inequality (`s1_doob`) and Kolmogorov's inequality for martingales
built from step increments (`s1_kolmogorov`). Names carry the prefix `s1_`. -/

section Toolkit

open Classical

variable {d : ℕ}

theorem s1_ext_tail {t : ℕ} (w : Word d t) (ℓ : Letter d) : Fin.tail (ext w ℓ) = w := by
  simp [ext]

theorem s1_ext_zero {t : ℕ} (w : Word d t) (ℓ : Letter d) : (ext w ℓ) 0 = ℓ := by
  simp [ext]

theorem s1_ext_self {t : ℕ} (w : Word d (t + 1)) : ext (Fin.tail w) (w 0) = w :=
  Fin.cons_self_tail w

theorem s1_avgL_zero : avgL (fun _ : Letter d => (0 : ℝ)) = 0 := by
  unfold avgL; simp

/-! ### `condE` -/

theorem s1_condE_add (F G : Fn d) : ∀ (k t : ℕ) (w : Word d t),
    condE (fun t w => F t w + G t w) k t w = condE F k t w + condE G k t w
  | 0, t, w => rfl
  | k + 1, t, w => by
    simp only [condE]
    rw [← am_avgL_add]
    congr 1; funext ℓ; exact s1_condE_add F G k _ _

theorem s1_condE_smul (c : ℝ) (F : Fn d) : ∀ (k t : ℕ) (w : Word d t),
    condE (fun t w => c * F t w) k t w = c * condE F k t w
  | 0, t, w => rfl
  | k + 1, t, w => by
    simp only [condE]
    rw [← am_avgL_smul]
    congr 1; funext ℓ; exact s1_condE_smul c F k _ _

theorem s1_condE_zero : ∀ (k t : ℕ) (w : Word d t), condE (fun _ _ => (0 : ℝ)) k t w = 0
  | 0, t, w => rfl
  | k + 1, t, w => by
    simp only [condE]
    have : (fun ℓ => condE (fun _ _ => (0 : ℝ)) k (t + 1) (ext w ℓ)) = fun _ => (0 : ℝ) := by
      funext ℓ; exact s1_condE_zero k _ _
    rw [this, s1_avgL_zero]

theorem s1_condE_const (hd : 2 ≤ d) (c : ℝ) : ∀ (k t : ℕ) (w : Word d t),
    condE (fun _ _ => c) k t w = c
  | 0, t, w => rfl
  | k + 1, t, w => by
    simp only [condE]
    have : (fun ℓ => condE (fun _ _ => c) k (t + 1) (ext w ℓ)) = fun _ => c := by
      funext ℓ; exact s1_condE_const hd c k _ _
    rw [this, am_avgL_const hd]

theorem s1_condE_mono {F G : Fn d} (t0 : ℕ) (h : ∀ t, t0 ≤ t → ∀ w : Word d t, F t w ≤ G t w) :
    ∀ (k t : ℕ) (w : Word d t), t0 ≤ t → condE F k t w ≤ condE G k t w
  | 0, t, w, ht => h t ht w
  | k + 1, t, w, ht => by
    simp only [condE]
    exact am_avgL_mono fun ℓ => s1_condE_mono t0 h k _ _ (by omega)

theorem s1_condE_sum {ι : Type*} (s : Finset ι) (F : ι → Fn d) (k t : ℕ) (w : Word d t) :
    condE (fun t w => ∑ i ∈ s, F i t w) k t w = ∑ i ∈ s, condE (F i) k t w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using s1_condE_zero k t w
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have e : (fun t w => ∑ i ∈ insert a s, F i t w) = fun t w => F a t w + ∑ i ∈ s, F i t w := by
      funext t w; rw [Finset.sum_insert ha]
    rw [e, s1_condE_add, ih]

/-- Submartingale lower bound. -/
theorem s1_condE_ge (Φ : Fn d) (t0 : ℕ)
    (h : ∀ t, t0 ≤ t → ∀ w : Word d t, Φ t w ≤ avgL (fun ℓ => Φ (t + 1) (ext w ℓ))) :
    ∀ (k t : ℕ) (w : Word d t), t0 ≤ t → Φ t w ≤ condE Φ k t w
  | 0, t, w, _ => le_rfl
  | k + 1, t, w, ht => by
    simp only [condE]
    exact le_trans (h t ht w) (am_avgL_mono fun ℓ => s1_condE_ge Φ t0 h k _ _ (by omega))

/-! ### `remSum` -/

theorem s1_remSum_dead (live : LiveP d) (Y : Fn d) {t : ℕ} (w : Word d t) (hw : ¬ live t w) :
    ∀ k, remSum live Y k t w = 0
  | 0 => rfl
  | k + 1 => by simp only [remSum, if_neg hw]

theorem s1_remSum_mono (live : LiveP d) {Y Y' : Fn d} (t0 : ℕ)
    (h : ∀ t, t0 ≤ t → ∀ w : Word d t, live t w → Y t w ≤ Y' t w) :
    ∀ (k t : ℕ) (w : Word d t), t0 ≤ t → remSum live Y k t w ≤ remSum live Y' k t w
  | 0, t, w, _ => le_rfl
  | k + 1, t, w, ht => by
    simp only [remSum]
    split_ifs with hw
    · exact add_le_add (h t ht w hw)
        (am_avgL_mono fun ℓ => s1_remSum_mono live t0 h k _ _ (by omega))
    · exact le_rfl

theorem s1_remSum_smul (live : LiveP d) (c : ℝ) (Y : Fn d) : ∀ (k t : ℕ) (w : Word d t),
    remSum live (fun t w => c * Y t w) k t w = c * remSum live Y k t w
  | 0, t, w => by simp [remSum]
  | k + 1, t, w => by
    simp only [remSum]
    split_ifs
    · rw [mul_add, ← am_avgL_smul]
      congr 2; funext ℓ; exact s1_remSum_smul live c Y k _ _
    · simp

theorem s1_remSum_add (live : LiveP d) (Y Y' : Fn d) : ∀ (k t : ℕ) (w : Word d t),
    remSum live (fun t w => Y t w + Y' t w) k t w = remSum live Y k t w + remSum live Y' k t w
  | 0, t, w => by simp [remSum]
  | k + 1, t, w => by
    simp only [remSum]
    split_ifs
    · have e : (fun ℓ => remSum live (fun t w => Y t w + Y' t w) k (t + 1) (ext w ℓ)) =
          fun ℓ => remSum live Y k (t + 1) (ext w ℓ) + remSum live Y' k (t + 1) (ext w ℓ) := by
        funext ℓ; exact s1_remSum_add live Y Y' k _ _
      rw [e, am_avgL_add]; ring
    · simp

theorem s1_remSum_nonneg (live : LiveP d) {Y : Fn d} (h : ∀ t (w : Word d t), live t w → 0 ≤ Y t w) :
    ∀ (k t : ℕ) (w : Word d t), 0 ≤ remSum live Y k t w
  | 0, t, w => le_rfl
  | k + 1, t, w => by
    simp only [remSum]
    split_ifs with hw
    · exact add_nonneg (h t w hw) (am_avgL_nonneg fun ℓ => s1_remSum_nonneg live h k _ _)
    · exact le_rfl

/-- **Supermartingale with drift**: `condE Φ ≤ Φ + remSum Y` if `E Φ(child) ≤ Φ + Y` at live rows
and `E Φ(child) ≤ Φ` at dead rows (for `t ≥ t0`). -/
theorem s1_condE_le (live : LiveP d) (hclosed : ∀ t (w : Word d t) ℓ, live (t + 1) (ext w ℓ) → live t w)
    (Φ Y : Fn d) (t0 : ℕ)
    (hl : ∀ t, t0 ≤ t → ∀ w : Word d t, live t w →
      avgL (fun ℓ => Φ (t + 1) (ext w ℓ)) ≤ Φ t w + Y t w)
    (hdd : ∀ t, t0 ≤ t → ∀ w : Word d t, ¬ live t w →
      avgL (fun ℓ => Φ (t + 1) (ext w ℓ)) ≤ Φ t w) :
    ∀ (k t : ℕ) (w : Word d t), t0 ≤ t → condE Φ k t w ≤ Φ t w + remSum live Y k t w
  | 0, t, w, _ => by simp [condE, remSum]
  | k + 1, t, w, ht => by
    have ih : ∀ ℓ, condE Φ k (t + 1) (ext w ℓ) ≤
        Φ (t + 1) (ext w ℓ) + remSum live Y k (t + 1) (ext w ℓ) :=
      fun ℓ => s1_condE_le live hclosed Φ Y t0 hl hdd k _ _ (by omega)
    simp only [condE, remSum]
    by_cases hw : live t w
    · rw [if_pos hw]
      have h1 := am_avgL_mono ih
      rw [am_avgL_add] at h1
      linarith [hl t ht w hw]
    · rw [if_neg hw]
      have h0 : ∀ ℓ, remSum live Y k (t + 1) (ext w ℓ) = 0 :=
        fun ℓ => s1_remSum_dead live Y _ (fun h => hw (hclosed t w ℓ h)) k
      have h1 := am_avgL_mono ih
      simp only [h0, add_zero] at h1
      linarith [hdd t ht w hw]

/-- **Potential bound for a remaining sum**: if `Φ + Y ≤ E Φ(child)` at live rows and
`Φ ≤ E Φ(child)` at dead rows (for `t ≥ t0`), then `remSum Y ≤ condE Φ - Φ`. -/
theorem s1_remSum_le (live : LiveP d) (hclosed : ∀ t (w : Word d t) ℓ, live (t + 1) (ext w ℓ) → live t w)
    (Φ Y : Fn d) (t0 : ℕ)
    (hl : ∀ t, t0 ≤ t → ∀ w : Word d t, live t w →
      Φ t w + Y t w ≤ avgL (fun ℓ => Φ (t + 1) (ext w ℓ)))
    (hdd : ∀ t, t0 ≤ t → ∀ w : Word d t, ¬ live t w →
      Φ t w ≤ avgL (fun ℓ => Φ (t + 1) (ext w ℓ))) :
    ∀ (k t : ℕ) (w : Word d t), t0 ≤ t → remSum live Y k t w ≤ condE Φ k t w - Φ t w
  | 0, t, w, _ => by simp [condE, remSum]
  | k + 1, t, w, ht => by
    have ih : ∀ ℓ, remSum live Y k (t + 1) (ext w ℓ) ≤
        condE Φ k (t + 1) (ext w ℓ) - Φ (t + 1) (ext w ℓ) :=
      fun ℓ => s1_remSum_le live hclosed Φ Y t0 hl hdd k _ _ (by omega)
    simp only [condE, remSum]
    by_cases hw : live t w
    · rw [if_pos hw]
      have h1 := am_avgL_mono ih
      rw [am_avgL_sub] at h1
      linarith [hl t ht w hw]
    · rw [if_neg hw]
      have h0 : ∀ ℓ, remSum live Y k (t + 1) (ext w ℓ) = 0 :=
        fun ℓ => s1_remSum_dead live Y _ (fun h => hw (hclosed t w ℓ h)) k
      have h1 := am_avgL_mono ih
      simp only [h0] at h1
      rw [am_avgL_sub, s1_avgL_zero] at h1
      linarith [hdd t ht w hw]

/-! ### `liveMaxFrom` and `endMaxFrom` -/

theorem s1_lmf_succ (live : LiveP d) (t0 : ℕ) (F : Fn d) {t : ℕ} (w : Word d t) (ℓ : Letter d) :
    liveMaxFrom live t0 F (t + 1) (ext w ℓ) =
      if t0 ≤ t + 1 ∧ live (t + 1) (ext w ℓ) then max (liveMaxFrom live t0 F t w) (F (t + 1) (ext w ℓ))
      else liveMaxFrom live t0 F t w := by
  simp only [liveMaxFrom, s1_ext_tail]

theorem s1_lmf_nonneg (live : LiveP d) (t0 : ℕ) (F : Fn d) :
    ∀ (t : ℕ) (w : Word d t), 0 ≤ liveMaxFrom live t0 F t w
  | 0, w => by
    simp only [liveMaxFrom]
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  | t + 1, w => by
    simp only [liveMaxFrom]
    split_ifs
    · exact le_trans (s1_lmf_nonneg live t0 F t _) (le_max_left _ _)
    · exact s1_lmf_nonneg live t0 F t _

theorem s1_lmf_lt (live : LiveP d) (t0 : ℕ) (F : Fn d) :
    ∀ (t : ℕ) (w : Word d t), t < t0 → liveMaxFrom live t0 F t w = 0
  | 0, w, h => by
    simp only [liveMaxFrom]
    rw [if_neg (fun h' => by omega)]
  | t + 1, w, h => by
    simp only [liveMaxFrom]
    rw [if_neg (fun h' => by omega)]
    exact s1_lmf_lt live t0 F t _ (by omega)

theorem s1_lmf_mono (live : LiveP d) (t0 : ℕ) {F G : Fn d}
    (h : ∀ t, t0 ≤ t → ∀ w : Word d t, live t w → F t w ≤ G t w) :
    ∀ (t : ℕ) (w : Word d t), liveMaxFrom live t0 F t w ≤ liveMaxFrom live t0 G t w
  | 0, w => by
    simp only [liveMaxFrom]
    split_ifs with hc
    · exact max_le_max le_rfl (h 0 (by omega) w hc.2)
    · exact le_rfl
  | t + 1, w => by
    simp only [liveMaxFrom]
    split_ifs with hc
    · exact max_le_max (s1_lmf_mono live t0 h t _) (h (t + 1) hc.1 w hc.2)
    · exact s1_lmf_mono live t0 h t _

theorem s1_lmf_add (live : LiveP d) (t0 : ℕ) (F G : Fn d) :
    ∀ (t : ℕ) (w : Word d t), liveMaxFrom live t0 (fun t w => F t w + G t w) t w ≤
      liveMaxFrom live t0 F t w + liveMaxFrom live t0 G t w
  | 0, w => by
    simp only [liveMaxFrom]
    split_ifs
    · exact max_le (by positivity) (by linarith [le_max_right 0 (F 0 w), le_max_right 0 (G 0 w)])
    · simp
  | t + 1, w => by
    simp only [liveMaxFrom]
    have ih := s1_lmf_add live t0 F G t (Fin.tail w)
    have h1 := s1_lmf_nonneg live t0 F t (Fin.tail w)
    have h2 := s1_lmf_nonneg live t0 G t (Fin.tail w)
    split_ifs
    · refine max_le ?_ ?_
      · linarith [le_max_left (liveMaxFrom live t0 F t (Fin.tail w)) (F (t + 1) w),
          le_max_left (liveMaxFrom live t0 G t (Fin.tail w)) (G (t + 1) w)]
      · linarith [le_max_right (liveMaxFrom live t0 F t (Fin.tail w)) (F (t + 1) w),
          le_max_right (liveMaxFrom live t0 G t (Fin.tail w)) (G (t + 1) w)]
    · exact ih

theorem s1_lmf_smul (live : LiveP d) (t0 : ℕ) (F : Fn d) {c : ℝ} (hc : 0 ≤ c) :
    ∀ (t : ℕ) (w : Word d t), liveMaxFrom live t0 (fun t w => c * F t w) t w =
      c * liveMaxFrom live t0 F t w
  | 0, w => by
    simp only [liveMaxFrom]
    split_ifs
    · rw [mul_max_of_nonneg _ _ hc, mul_zero]
    · simp
  | t + 1, w => by
    simp only [liveMaxFrom]
    split_ifs
    · rw [mul_max_of_nonneg _ _ hc, s1_lmf_smul live t0 F hc t]
    · exact s1_lmf_smul live t0 F hc t _

/-- A running maximum of a nonnegative function that is nondecreasing along extensions is
dominated by its current value. -/
theorem s1_lmf_le_self (live : LiveP d) (t0 : ℕ) {F : Fn d}
    (hmono : ∀ t (w : Word d t) ℓ, F t w ≤ F (t + 1) (ext w ℓ)) (hnn : ∀ t (w : Word d t), 0 ≤ F t w) :
    ∀ (t : ℕ) (w : Word d t), liveMaxFrom live t0 F t w ≤ F t w
  | 0, w => by
    simp only [liveMaxFrom]
    split_ifs
    · exact max_le (hnn 0 w) le_rfl
    · exact hnn 0 w
  | t + 1, w => by
    have hm : F t (Fin.tail w) ≤ F (t + 1) w := by
      have := hmono t (Fin.tail w) (w 0); rwa [s1_ext_self] at this
    have ih := s1_lmf_le_self live t0 hmono hnn t (Fin.tail w)
    simp only [liveMaxFrom]
    split_ifs
    · exact max_le (le_trans ih hm) le_rfl
    · exact le_trans ih hm

theorem s1_le_lmf (live : LiveP d) (t0 : ℕ) (F : Fn d) {t : ℕ} (w : Word d t) (ht : t0 ≤ t)
    (hl : live t w) : F t w ≤ liveMaxFrom live t0 F t w := by
  cases t with
  | zero =>
    simp only [liveMaxFrom]
    rw [if_pos ⟨by omega, hl⟩]
    exact le_max_right _ _
  | succ t =>
    simp only [liveMaxFrom]
    rw [if_pos ⟨ht, hl⟩]
    exact le_max_right _ _

theorem s1_lmf_le_succ (live : LiveP d) (t0 : ℕ) (F : Fn d) {t : ℕ} (w : Word d t) (ℓ : Letter d) :
    liveMaxFrom live t0 F t w ≤ liveMaxFrom live t0 F (t + 1) (ext w ℓ) := by
  rw [s1_lmf_succ]
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

/-- The running maximum at the starting time. -/
theorem s1_lmf_start (live : LiveP d) (t0 : ℕ) (F : Fn d) (w : Word d t0) :
    liveMaxFrom live t0 F t0 w ≤ max 0 (F t0 w) := by
  cases t0 with
  | zero =>
    simp only [liveMaxFrom]
    split_ifs
    · exact le_rfl
    · exact le_max_left _ _
  | succ t =>
    simp only [liveMaxFrom]
    rw [s1_lmf_lt live (t + 1) F t _ (by omega)]
    split_ifs
    · exact max_le_max le_rfl le_rfl
    · exact le_max_left _ _

theorem s1_emf_nonneg (t0 : ℕ) (f : ∀ t : ℕ, Word d t → ℕ → ℝ) (t : ℕ) (w : Word d t) :
    0 ≤ endMaxFrom t0 f t w := by
  unfold endMaxFrom
  refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_range.2 (Nat.succ_pos t) : 0 ∈ range (t + 1)))
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

theorem s1_emf_le (t0 : ℕ) (f : ∀ t : ℕ, Word d t → ℕ → ℝ) {t : ℕ} (w : Word d t) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ s, t0 ≤ s → s ≤ t → f t w s ≤ B) : endMaxFrom t0 f t w ≤ B := by
  unfold endMaxFrom
  refine Finset.sup'_le _ _ fun s hs => ?_
  have hs' := Finset.mem_range.1 hs
  split_ifs with h0
  · exact max_le hB (h s h0 (by omega))
  · exact hB

theorem s1_le_emf (t0 : ℕ) (f : ∀ t : ℕ, Word d t → ℕ → ℝ) {t : ℕ} (w : Word d t) {s : ℕ}
    (hs : t0 ≤ s) (hst : s ≤ t) : f t w s ≤ endMaxFrom t0 f t w := by
  unfold endMaxFrom
  refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_range.2 (by omega : s < t + 1)))
  rw [if_pos hs]
  exact le_max_right _ _

/-! ### Products and sums along a history -/

theorem s1_stepProd_succ (g : Factor d) {t : ℕ} (w : Word d t) (ℓ : Letter d) (s : ℕ) :
    stepProd g (t + 1) (ext w ℓ) s = if s ≤ t then stepProd g t w s * g t w ℓ else 1 := by
  simp only [stepProd, s1_ext_tail, s1_ext_zero]

theorem s1_stepProd_self (g : Factor d) : ∀ (t : ℕ) (w : Word d t), stepProd g t w t = 1
  | 0, w => rfl
  | t + 1, w => by simp [stepProd]

theorem s1_stepProd_nonneg {g : Factor d} (hg : ∀ t w ℓ, 0 ≤ g t w ℓ) :
    ∀ (t : ℕ) (w : Word d t) (s : ℕ), 0 ≤ stepProd g t w s
  | 0, w, s => by simp [stepProd]
  | t + 1, w, s => by
    simp only [stepProd]
    split_ifs
    · exact mul_nonneg (s1_stepProd_nonneg hg t _ s) (hg _ _ _)
    · exact zero_le_one

/-- The process `Σ_{t0 ≤ j < t, P_j live} ξ(P_j, ℓ_j)` (martingale when `E_ℓ ξ = 0`). -/
noncomputable def s1Mart (live : LiveP d) (t0 : ℕ) (ξ : Factor d) : Fn d
  | 0, _ => 0
  | t + 1, w => s1Mart live t0 ξ t (Fin.tail w) +
      if t0 ≤ t ∧ live t (Fin.tail w) then ξ t (Fin.tail w) (w 0) else 0

theorem s1Mart_succ (live : LiveP d) (t0 : ℕ) (ξ : Factor d) {t : ℕ} (w : Word d t) (ℓ : Letter d) :
    s1Mart live t0 ξ (t + 1) (ext w ℓ) =
      s1Mart live t0 ξ t w + if t0 ≤ t ∧ live t w then ξ t w ℓ else 0 := by
  simp only [s1Mart, s1_ext_tail, s1_ext_zero]

theorem s1Mart_le (live : LiveP d) (t0 : ℕ) (ξ : Factor d) :
    ∀ (t : ℕ) (w : Word d t), t ≤ t0 → s1Mart live t0 ξ t w = 0
  | 0, w, _ => rfl
  | t + 1, w, h => by
    simp only [s1Mart]
    rw [s1Mart_le live t0 ξ t _ (by omega), if_neg (fun h' => by omega), add_zero]

/-- `condE` of an accumulated sum of row charges is at most the remaining sum. -/
theorem s1_condE_Mart_le (live : LiveP d)
    (hclosed : ∀ t (w : Word d t) ℓ, live (t + 1) (ext w ℓ) → live t w) (hd : 2 ≤ d)
    (t0 : ℕ) (a : Fn d) (k : ℕ) (w0 : Word d t0) :
    condE (s1Mart live t0 (fun t w _ => a t w)) k t0 w0 ≤ remSum live a k t0 w0 := by
  have h := s1_condE_le live hclosed (s1Mart live t0 (fun t w _ => a t w)) a t0
    (fun t ht w hw => by
      simp only [s1Mart_succ, if_pos (And.intro ht hw)]
      rw [am_avgL_const hd])
    (fun t ht w hw => by
      simp only [s1Mart_succ, if_neg (fun h : t0 ≤ t ∧ live t w => hw h.2), add_zero]
      rw [am_avgL_const hd]) k t0 w0 le_rfl
  rwa [s1Mart_le live t0 _ t0 w0 le_rfl, zero_add] at h

/-! ### Maximal inequalities -/

/-- **Doob's maximal inequality** (weak form) for a nonnegative submartingale on the word tree:
`λ · P(max_{t0 ≤ u ≤ t0+k} X_u ≥ λ | P_{t0} = w) ≤ E[X_{t0+k} | P_{t0} = w]`. -/
theorem s1_doob (hd : 2 ≤ d) (X : Fn d) (t0 : ℕ) (hX : ∀ t (w : Word d t), 0 ≤ X t w)
    (hsub : ∀ t, t0 ≤ t → ∀ w : Word d t, X t w ≤ avgL (fun ℓ => X (t + 1) (ext w ℓ)))
    {lam : ℝ} (_hlam : 0 < lam) (k : ℕ) (w : Word d t0) :
    lam * condE (fun t w => if lam ≤ liveMaxFrom (fun _ _ => True) t0 X t w then 1 else 0) k t0 w ≤
      condE X k t0 w := by
  set RM := liveMaxFrom (fun _ _ => True) t0 X with hRM
  set I : Fn d := fun t w => if lam ≤ RM t w then 1 else 0 with hI
  set H : Fn d := fun t w => I t w * X t w + (-lam) * I t w with hH
  have hRMs : ∀ t (w : Word d t) ℓ, t0 ≤ t →
      RM (t + 1) (ext w ℓ) = max (RM t w) (X (t + 1) (ext w ℓ)) := by
    intro t w ℓ ht
    simp only [hRM]
    rw [s1_lmf_succ, if_pos ⟨by omega, trivial⟩]
  have hsubH : ∀ t, t0 ≤ t → ∀ w : Word d t, H t w ≤ avgL (fun ℓ => H (t + 1) (ext w ℓ)) := by
    intro t ht w
    by_cases hc : lam ≤ RM t w
    · have hI1 : ∀ ℓ, I (t + 1) (ext w ℓ) = 1 := by
        intro ℓ
        simp only [hI]
        rw [if_pos (le_trans hc (by rw [hRMs t w ℓ ht]; exact le_max_left _ _))]
      have e : (fun ℓ => H (t + 1) (ext w ℓ)) = fun ℓ => X (t + 1) (ext w ℓ) + (-lam) := by
        funext ℓ; simp only [hH, hI1]; ring
      have hIw : I t w = 1 := by simp only [hI]; rw [if_pos hc]
      rw [e, am_avgL_add, am_avgL_const hd]
      have := hsub t ht w
      simp only [hH, hIw]
      linarith
    · have hIw : I t w = 0 := by simp only [hI]; rw [if_neg hc]
      have hpos : ∀ ℓ, 0 ≤ H (t + 1) (ext w ℓ) := by
        intro ℓ
        simp only [hH, hI]
        split_ifs with hc'
        · rw [hRMs t w ℓ ht] at hc'
          have : lam ≤ X (t + 1) (ext w ℓ) := by
            rcases le_max_iff.1 hc' with h | h
            · exact absurd h hc
            · exact h
          linarith
        · simp
      simp only [hH, hIw]
      have := am_avgL_nonneg hpos
      simp only [hH] at this
      linarith
  have hge := s1_condE_ge H t0 hsubH k t0 w le_rfl
  have hH0 : 0 ≤ H t0 w := by
    have hst := s1_lmf_start (fun _ _ => True) t0 X w
    rw [max_eq_right (hX t0 w)] at hst
    simp only [hH, hI]
    split_ifs with hc
    · have : lam ≤ X t0 w := le_trans hc hst
      linarith
    · simp
  have hlin : condE H k t0 w = condE (fun t w => I t w * X t w) k t0 w + (-lam) * condE I k t0 w := by
    rw [s1_condE_add, s1_condE_smul]
  have hIX : condE (fun t w => I t w * X t w) k t0 w ≤ condE X k t0 w := by
    refine s1_condE_mono t0 (fun t _ w => ?_) k t0 w le_rfl
    simp only [hI]
    split_ifs
    · simp
    · simp [hX t w]
  have : lam * condE I k t0 w ≤ condE X k t0 w := by linarith
  exact this

/-- **Kolmogorov's inequality** for the martingale `M = s1Mart live t0 ξ` (increments with zero
conditional mean at live rows): `ε² P(max_{t0≤u≤t0+k} M_u² ≥ ε²) ≤ E Σ E_ℓ ξ²`. -/
theorem s1_kolmogorov (hd : 2 ≤ d) (live : LiveP d)
    (hclosed : ∀ t (w : Word d t) ℓ, live (t + 1) (ext w ℓ) → live t w) (ξ : Factor d) (t0 : ℕ)
    (hξ : ∀ t, t0 ≤ t → ∀ w : Word d t, live t w → avgL (ξ t w) = 0) {ε : ℝ} (hε : 0 < ε)
    (k : ℕ) (w0 : Word d t0) :
    ε ^ 2 * condE (fun t w => if ε ^ 2 ≤ liveMaxFrom (fun _ _ => True) t0
        (fun t w => s1Mart live t0 ξ t w ^ 2) t w then 1 else 0) k t0 w0 ≤
      remSum live (fun t w => avgL (fun ℓ => ξ t w ℓ ^ 2)) k t0 w0 := by
  set M := s1Mart live t0 ξ with hMdef
  have hstep : ∀ t, t0 ≤ t → ∀ w : Word d t, live t w →
      avgL (fun ℓ => M (t + 1) (ext w ℓ) ^ 2) = M t w ^ 2 + avgL (fun ℓ => ξ t w ℓ ^ 2) := by
    intro t ht w hw
    have e : (fun ℓ => M (t + 1) (ext w ℓ) ^ 2) =
        fun ℓ => (M t w ^ 2 + (2 * M t w) * ξ t w ℓ) + ξ t w ℓ ^ 2 := by
      funext ℓ; simp only [hMdef, s1Mart_succ, if_pos (And.intro ht hw)]; ring
    rw [e, am_avgL_add, am_avgL_add, am_avgL_const hd, am_avgL_smul, hξ t ht w hw]
    ring
  have hdead : ∀ t, t0 ≤ t → ∀ w : Word d t, ¬ live t w →
      avgL (fun ℓ => M (t + 1) (ext w ℓ) ^ 2) = M t w ^ 2 := by
    intro t _ w hw
    have e : (fun ℓ => M (t + 1) (ext w ℓ) ^ 2) = fun _ => M t w ^ 2 := by
      funext ℓ; simp only [hMdef, s1Mart_succ, if_neg (fun h : t0 ≤ t ∧ live t w => hw h.2), add_zero]
    rw [e, am_avgL_const hd]
  have hsq : ∀ t (w : Word d t), live t w → 0 ≤ avgL (fun ℓ => ξ t w ℓ ^ 2) :=
    fun t w _ => am_avgL_nonneg fun ℓ => sq_nonneg _
  have hdoob := s1_doob hd (fun t w => M t w ^ 2) t0 (fun t w => sq_nonneg _)
    (fun t ht w => by
      by_cases hw : live t w
      · rw [hstep t ht w hw]; linarith [hsq t w hw]
      · rw [hdead t ht w hw]) (by positivity : 0 < ε ^ 2) k w0
  have hup := s1_condE_le live hclosed (fun t w => M t w ^ 2)
    (fun t w => avgL (fun ℓ => ξ t w ℓ ^ 2)) t0
    (fun t ht w hw => by rw [hstep t ht w hw])
    (fun t ht w hw => by rw [hdead t ht w hw]) k t0 w0 le_rfl
  have h0 : M t0 w0 = 0 := s1Mart_le live t0 ξ t0 w0 le_rfl
  simp only [h0] at hup
  linarith

theorem s1_lmf_le_const (live : LiveP d) (t0 : ℕ) {F : Fn d} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t, t0 ≤ t → ∀ w : Word d t, live t w → F t w ≤ c) :
    ∀ (t : ℕ) (w : Word d t), liveMaxFrom live t0 F t w ≤ c
  | 0, w => by
    simp only [liveMaxFrom]
    split_ifs with hcd
    · exact max_le hc (h 0 (by omega) w hcd.2)
    · exact hc
  | t + 1, w => by
    simp only [liveMaxFrom]
    split_ifs with hcd
    · exact max_le (s1_lmf_le_const live t0 hc h t _) (h (t + 1) hcd.1 w hcd.2)
    · exact s1_lmf_le_const live t0 hc h t _

theorem s1_lmf_sum {ι : Type*} (live : LiveP d) (t0 : ℕ) (s : Finset ι) (F : ι → Fn d) (t : ℕ)
    (w : Word d t) : liveMaxFrom live t0 (fun t w => ∑ i ∈ s, F i t w) t w ≤
      ∑ i ∈ s, liveMaxFrom live t0 (F i) t w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact s1_lmf_le_const live t0 le_rfl (fun _ _ _ _ => le_rfl) t w
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have e : (fun t w => ∑ i ∈ insert a s, F i t w) = fun t w => F a t w + ∑ i ∈ s, F i t w := by
      funext t w; rw [Finset.sum_insert ha]
    rw [e]
    exact le_trans (s1_lmf_add live t0 _ _ t w) (add_le_add le_rfl ih)

theorem s1_lmf_mono_le (live : LiveP d) (t0 n : ℕ) {F G : Fn d}
    (h : ∀ t, t0 ≤ t → t ≤ n → ∀ w : Word d t, live t w → F t w ≤ G t w) :
    ∀ (t : ℕ) (w : Word d t), t ≤ n → liveMaxFrom live t0 F t w ≤ liveMaxFrom live t0 G t w
  | 0, w, hn => by
    simp only [liveMaxFrom]
    split_ifs with hc
    · exact max_le_max le_rfl (h 0 (by omega) hn w hc.2)
    · exact le_rfl
  | t + 1, w, hn => by
    simp only [liveMaxFrom]
    split_ifs with hc
    · exact max_le_max (s1_lmf_mono_le live t0 n h t _ (by omega)) (h (t + 1) hc.1 hn w hc.2)
    · exact s1_lmf_mono_le live t0 n h t _ (by omega)

/-- Monotonicity of `condE` needing the comparison only at the final time. -/
theorem s1_condE_mono_at {F G : Fn d} : ∀ (k t : ℕ) (w : Word d t),
    (∀ t', t' = t + k → ∀ w' : Word d t', F t' w' ≤ G t' w') → condE F k t w ≤ condE G k t w
  | 0, t, w, h => h t rfl w
  | k + 1, t, w, h => by
    simp only [condE]
    exact am_avgL_mono fun ℓ => s1_condE_mono_at k (t + 1) _ (fun t' ht' w' => h t' (by omega) w')

end Toolkit

/-! ### Inputs about the truncated recursion -/

/-- **L1-TRUNC-RANGE.** Truncated vacancies lie in the attainable range `[1/(1+λ_c), 1]`. -/
theorem zTrunc_mem (hd : 2 ≤ d) : ∀ (N : ℕ) (T : DeletionTree d N) (M t : ℕ) (w : Word d t),
    1 / (1 + lamc d) ≤ T.zTrunc M w ∧ T.zTrunc M w ≤ 1 := by
  classical
  intro N T M
  have hl := lamc_pos hd
  have hq := qd_pos hd
  have hq1 := qd_lt_one hd
  induction M with
  | zero =>
    intro t w
    simp only [DeletionTree.zTrunc]
    refine ⟨?_, hq1.le⟩
    rw [← fixed_point hd]
    apply one_div_le_one_div_of_le (by positivity)
    have : qd d ^ d ≤ 1 := pow_le_one₀ hq.le hq1.le
    nlinarith
  | succ M ih =>
    intro t w
    simp only [DeletionTree.zTrunc]
    have hc : ∀ j : Fin d, 0 ≤ (if T.live (ext w (1, j)) then T.zTrunc M (ext w (1, j)) else 1) ∧
        (if T.live (ext w (1, j)) then T.zTrunc M (ext w (1, j)) else 1) ≤ 1 := by
      intro j
      split_ifs
      · obtain ⟨h1, h2⟩ := ih _ (ext w (1, j))
        exact ⟨le_trans (by positivity) h1, h2⟩
      · exact ⟨zero_le_one, le_rfl⟩
    have hP0 := Finset.prod_nonneg fun j (_ : j ∈ (Finset.univ : Finset (Fin d))) => (hc j).1
    have hP1 := Finset.prod_le_one₀ (fun j (_ : j ∈ (Finset.univ : Finset (Fin d))) => (hc j).1)
      (fun j _ => (hc j).2)
    constructor
    · apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    · rw [div_le_one (by positivity)]
      nlinarith

/-- **L1-TRUNC-SSM** (critical SSM for the truncation; same proof as `crit_ssm`, comparing the
identity-order recursion with boundary `q` at depth `M` to the exact values). -/
theorem s1_trunc_ang (hd : 2 ≤ d) {c : ℝ}
    (hmod : ∀ y y' : Fin d → ℝ, (∀ i, 0 ≤ y i) → (∀ i, y i ≤ am_A0 d) → (∀ i, 0 ≤ y' i) →
      (∀ i, y' i ≤ am_A0 d) → ∀ b : ℝ, b ≤ am_A0 d → (∀ i, |y i - y' i| ≤ b) →
        |am_F y - am_F y'| ≤ b * (1 - c * b ^ 2))
    (hseq : ∀ R, 0 ≤ cs_seq c (am_A0 d) R ∧ cs_seq c (am_A0 d) R ≤ am_A0 d) :
    ∀ (M N : ℕ) (T : DeletionTree d N) (t : ℕ) (w : Word d t), T.live w →
      |am_ang (T.zTrunc M w) - am_ang (T.z w)| ≤ cs_seq c (am_A0 d) M := by
  classical
  have hl := lamc_pos hd
  intro M
  induction M with
  | zero =>
    intro N T t w hw
    have hm := zTrunc_mem hd N T 0 t w
    have h1 := am_ang_nonneg (T.zTrunc 0 w)
    have h2 := am_ang_le hd hm.1
    have h3 := am_ang_nonneg (T.z w)
    have h4 := am_ang_le hd (T.am_z_ge hd w hw)
    show _ ≤ am_A0 d
    rw [abs_le]; constructor <;> linarith
  | succ M ih =>
    intro N T t w hw
    show _ ≤ cs_seq c (am_A0 d) M * (1 - c * cs_seq c (am_A0 d) M ^ 2)
    set cT : Fin d → ℝ := fun j =>
      if T.live (ext w (1, j)) then T.zTrunc M (ext w (1, j)) else 1 with hcT
    have hcT0 : ∀ j, 1 / (1 + lamc d) ≤ cT j ∧ cT j ≤ 1 := by
      intro j
      simp only [hcT]
      split_ifs
      · exact zTrunc_mem hd N T M _ _
      · exact ⟨by rw [div_le_one (by positivity)]; linarith, le_rfl⟩
    have hpos : ∀ j, 0 < cT j := fun j => lt_of_lt_of_le (by positivity) (hcT0 j).1
    have hrec : 1 / T.zTrunc (M + 1) w = 1 + lamc d * ∏ j, cT j := by
      simp only [DeletionTree.zTrunc, hcT, one_div_one_div]
    rw [← am_F_ang hd cT hpos (fun j => (hcT0 j).2) hrec, DeletionTree.cs_row hd T w hw]
    obtain ⟨h0, hAb⟩ := hseq M
    apply hmod _ _ (fun i => am_ang_nonneg _) (fun i => am_ang_le hd (hcT0 i).1)
      (fun i => am_ang_nonneg _) (fun i => am_ang_le hd (T.am_zc_ge hd w 1 i)) _ hAb
    intro j
    simp only [hcT, DeletionTree.zc]
    by_cases hlj : T.live (ext w (1, j))
    · rw [if_pos hlj, if_pos hlj]
      exact ih N T _ _ hlj
    · rw [if_neg hlj, if_neg hlj, sub_self, abs_zero]
      exact h0

theorem zTrunc_ssm (hd : 2 ≤ d) : ∃ C : ℝ, ∀ (N : ℕ) (T : DeletionTree d N) (t : ℕ) (w : Word d t),
    T.live w → ∀ M : ℕ, |T.zTrunc M w - T.z w| ≤ C / Real.sqrt (M + 1) := by
  obtain ⟨c, hc, hcA, hmod⟩ := cs_modulus hd
  have hA := cs_A0_pos hd
  have hseq : ∀ R, 0 ≤ cs_seq c (am_A0 d) R ∧ cs_seq c (am_A0 d) R ≤ am_A0 d :=
    fun R => ⟨(cs_seq_bounds hc hA hcA R).1, (cs_seq_bounds hc hA hcA R).2.1⟩
  refine ⟨2 * Real.sqrt (max (am_A0 d ^ 2) (1 / (2 * c))), ?_⟩
  intro N T t w hw M
  have hang := s1_trunc_ang hd hmod hseq M N T t w hw
  have hrate := cs_seq_rate hc hA hcA M
  have hm := zTrunc_mem hd N T M t w
  have hl := lamc_pos hd
  have e1 := cs_v_eq (lt_of_lt_of_le (by positivity) hm.1) hm.2
  have e2 := cs_v_eq (T.z_pos w hw) (T.z_le_one w hw)
  have hlip := cs_tanh_sq_lip (am_ang (T.z w)) (am_ang (T.zTrunc M w))
  rw [abs_sub_comm (am_ang (T.z w))] at hlip
  calc |T.zTrunc M w - T.z w|
      = |Real.tanh (am_ang (T.z w)) ^ 2 - Real.tanh (am_ang (T.zTrunc M w)) ^ 2| := by
        congr 1; linarith
    _ ≤ 2 * |am_ang (T.zTrunc M w) - am_ang (T.z w)| := hlip
    _ ≤ 2 * (Real.sqrt (max (am_A0 d ^ 2) (1 / (2 * c))) / Real.sqrt (M + 1)) := by
        linarith
    _ = 2 * Real.sqrt (max (am_A0 d ^ 2) (1 / (2 * c))) / Real.sqrt (M + 1) := by ring

/-- Row facts for any weights of the form `d·τ·t_i` with an exact parent (`am_local`):
`E_ℓ l² ≤ 1` and `1 - E_ℓ l ≤ C₁ (1 - E_ℓ l²)`. -/
theorem s1_row_facts (hd : 2 ≤ d) : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ l : Letter d → ℝ,
    (∀ π : Equiv.Perm (Fin d), ∃ (τ : ℝ) (tt : Fin d → ℝ), 0 ≤ τ ∧ (∀ i, 0 ≤ tt i) ∧
      (∀ i, tt i ^ 2 ≤ lamc d / (1 + lamc d)) ∧ τ ^ 2 = parentOcc (lamc d) (fun i => tt i ^ 2) ∧
      ∀ i, l (π, i) = (d : ℝ) * τ * tt i) →
    avgL (fun ℓ => l ℓ ^ 2) ≤ 1 ∧ 1 - avgL l ≤ C₁ * (1 - avgL (fun ℓ => l ℓ ^ 2)) := by
  obtain ⟨κ, K, hκ, hK, hloc⟩ := am_local hd
  refine ⟨(1 + K) / 2, by positivity, ?_⟩
  intro l hl
  have hπ : ∀ π : Equiv.Perm (Fin d), 0 ≤ ∑ i, (1 - l (π, i) ^ 2) ∧
      ∑ i, (1 - l (π, i)) ≤ (1 + K) / 2 * ∑ i, (1 - l (π, i) ^ 2) := by
    intro π
    obtain ⟨τ, tt, hτ, htt, htb, hτP, hlv⟩ := hl π
    obtain ⟨h1, h2⟩ := hloc τ tt hτ htt htb hτP
    have e1 : ∑ i, (1 - ((d : ℝ) * τ * tt i) ^ 2) = ∑ i, (1 - l (π, i) ^ 2) :=
      Finset.sum_congr rfl fun i _ => by rw [hlv i]
    have e2 : ∑ i, ((d : ℝ) * τ * tt i - 1) ^ 2 = ∑ i, (l (π, i) - 1) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [hlv i]
    rw [e1] at h1
    rw [e1, e2] at h2
    have hQ : 0 ≤ κ * ∑ i, (tt i ^ 2 - 1 / d) ^ 2 :=
      mul_nonneg hκ.le (Finset.sum_nonneg fun i _ => sq_nonneg _)
    refine ⟨le_trans hQ h1, ?_⟩
    have e : ∑ i, (1 - l (π, i)) = (∑ i, (1 - l (π, i) ^ 2) + ∑ i, (l (π, i) - 1) ^ 2) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]; nlinarith
  have hc := am_card_pos hd
  have e1 : 1 - avgL l = avgL (fun ℓ => 1 - l ℓ) := by
    have := am_avgL_sub (fun _ : Letter d => (1 : ℝ)) l
    rw [am_avgL_const hd] at this; rw [this]
  have e2 : 1 - avgL (fun ℓ => l ℓ ^ 2) = avgL (fun ℓ => 1 - l ℓ ^ 2) := by
    have := am_avgL_sub (fun _ : Letter d => (1 : ℝ)) (fun ℓ => l ℓ ^ 2)
    rw [am_avgL_const hd] at this; rw [this]
  have hsum0 : 0 ≤ ∑ π, ∑ i, (1 - l (π, i) ^ 2) := Finset.sum_nonneg fun π _ => (hπ π).1
  have hsum : ∑ π, ∑ i, (1 - l (π, i)) ≤ (1 + K) / 2 * ∑ π, ∑ i, (1 - l (π, i) ^ 2) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun π _ => (hπ π).2
  have hA : 0 ≤ avgL (fun ℓ => 1 - l ℓ ^ 2) := by
    rw [am_avgL_eq]; exact mul_nonneg (inv_nonneg.2 hc.le) hsum0
  refine ⟨by linarith, ?_⟩
  rw [e1, e2, am_avgL_eq, am_avgL_eq]
  calc ((d.factorial * d : ℕ) : ℝ)⁻¹ * ∑ π, ∑ i, (1 - l (π, i))
      ≤ ((d.factorial * d : ℕ) : ℝ)⁻¹ * ((1 + K) / 2 * ∑ π, ∑ i, (1 - l (π, i) ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hc.le)
    _ = (1 + K) / 2 * (((d.factorial * d : ℕ) : ℝ)⁻¹ * ∑ π, ∑ i, (1 - l (π, i) ^ 2)) := by ring

/-- Range of the truncated children. -/
theorem s1_zcT_mem (hd : 2 ≤ d) {N : ℕ} (T : DeletionTree d N) (M : ℕ) {t : ℕ} (w : Word d t)
    (π : Equiv.Perm (Fin d)) (j : Fin d) :
    1 / (1 + lamc d) ≤ T.zcT M w π j ∧ T.zcT M w π j ≤ 1 := by
  classical
  have hl := lamc_pos hd
  unfold DeletionTree.zcT
  split_ifs
  · exact zTrunc_mem hd N T M _ _
  · exact ⟨by rw [div_le_one (by positivity)]; linarith, le_rfl⟩

/-- On rows with `J_R = 1` the surrogate weight is `d √(1-z_par^T) √(1-z_i^T)` (also `0` at a
failed child, where `z_i^T = 1`). -/
theorem s1_lW_close_eq (hd : 2 ≤ d) {N : ℕ} (T : DeletionTree d N) (R M : ℕ) {t : ℕ}
    (w : Word d t) (hF : ¬ T.FullR R w) (π : Equiv.Perm (Fin d)) (i : Fin d) :
    T.lW R M w (π, i) =
      (d : ℝ) * Real.sqrt (1 - T.zParT M w π) * Real.sqrt (1 - T.zcT M w π i) := by
  classical
  unfold DeletionTree.lW
  rw [if_neg hF]
  split_ifs with hl
  · rw [Real.sqrt_mul' _ (by linarith [(s1_zcT_mem hd T M w π i).2])]
    ring
  · have : T.zcT M w π i = 1 := by unfold DeletionTree.zcT; rw [if_neg hl]
    rw [this, sub_self, Real.sqrt_zero, mul_zero]

/-- **L1-LW-ROW.** Row facts for the surrogate weights: `l ≥ 0`, `l = 0` on failed moves,
`E_ℓ l² ≤ 1` (the truncated parent is computed exactly from the truncated children, so
`angular_contraction` applies for every order), and the mean-deficit inequality
`1 - E_ℓ l ≤ C₁ (1 - E_ℓ l²)` (as in `angular_mean_deficit`, for each order). `R ≥ 1` is needed:
for `R = 0` every row has `J_0 = 0` and `l ≡ 1`, also on failed moves. -/
theorem lW_row (hd : 2 ≤ d) : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (R M N : ℕ), 1 ≤ R → ∀ (T : DeletionTree d N)
    (t : ℕ) (w : Word d t), T.live w →
      (∀ ℓ, 0 ≤ T.lW R M w ℓ) ∧ (∀ ℓ, ¬ T.live (ext w ℓ) → T.lW R M w ℓ = 0) ∧
      avgL (fun ℓ => T.lW R M w ℓ ^ 2) ≤ 1 ∧
      1 - avgL (T.lW R M w) ≤ C₁ * (1 - avgL (fun ℓ => T.lW R M w ℓ ^ 2)) := by
  classical
  obtain ⟨C₁, hC₁, hrow⟩ := s1_row_facts hd
  refine ⟨C₁, hC₁, ?_⟩
  intro R M N hR T t w hw
  have hl := lamc_pos hd
  by_cases hF : T.FullR R w
  · have h1 : ∀ ℓ, T.lW R M w ℓ = 1 := fun ℓ => by unfold DeletionTree.lW; rw [if_pos hF]
    have hlive : ∀ ℓ, T.live (ext w ℓ) := by
      obtain ⟨R', rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
      intro ℓ; exact (hF ℓ).1
    refine ⟨fun ℓ => by rw [h1]; exact zero_le_one, fun ℓ hl' => absurd (hlive ℓ) hl', ?_, ?_⟩
    · simp only [h1, one_pow]; rw [am_avgL_const hd]
    · have e : T.lW R M w = fun _ => 1 := funext h1
      rw [e]; simp only [one_pow]; rw [am_avgL_const hd]; simp
  · have hform := s1_lW_close_eq hd T R M w hF
    have hzc := s1_zcT_mem hd T M w
    refine ⟨fun ℓ => by rw [show ℓ = (ℓ.1, ℓ.2) from rfl, hform]; positivity, ?_, ?_⟩
    · intro ℓ hl'
      unfold DeletionTree.lW
      rw [if_neg hF, if_neg hl']
    · apply hrow
      intro π
      have hP : 0 < ∏ j, T.zcT M w π j :=
        Finset.prod_pos fun j _ => lt_of_lt_of_le (by positivity) (hzc π j).1
      have hpar : 1 - T.zParT M w π = parentOcc (lamc d)
          (fun i => Real.sqrt (1 - T.zcT M w π i) ^ 2) := by
        have e : (fun i => Real.sqrt (1 - T.zcT M w π i) ^ 2) = fun i => 1 - T.zcT M w π i :=
          funext fun i => Real.sq_sqrt (by linarith [(hzc π i).2])
        rw [e]
        unfold parentOcc DeletionTree.zParT
        simp only [sub_sub_cancel]
        rw [Finset.prod_inv_distrib]
        have hP' := hP.ne'
        have h2 : 0 < 1 + lamc d * ∏ j, T.zcT M w π j := by positivity
        field_simp
        ring
      refine ⟨Real.sqrt (1 - T.zParT M w π), fun i => Real.sqrt (1 - T.zcT M w π i),
        Real.sqrt_nonneg _, fun i => Real.sqrt_nonneg _, fun i => ?_, ?_, fun i => ?_⟩
      · rw [Real.sq_sqrt (by linarith [(hzc π i).2])]
        have h1 := (hzc π i).1
        have : 1 - 1 / (1 + lamc d) = lamc d / (1 + lamc d) := by field_simp; ring
        linarith
      · rw [Real.sq_sqrt]
        · exact hpar
        · have : T.zParT M w π ≤ 1 := by
            unfold DeletionTree.zParT
            rw [div_le_one (by positivity)]
            nlinarith [hP.le]
          linarith
      · rw [hform]

/-- `|∏ x - ∏ y| ≤ Σ |x - y|` for factors in `[0, 1]`. -/
theorem s1_prod_sub_le {ι : Type*} (s : Finset ι) (x y : ι → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) : |∏ i ∈ s, x i - ∏ i ∈ s, y i| ≤ ∑ i ∈ s, |x i - y i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have hP0 : 0 ≤ ∏ i ∈ s, x i := Finset.prod_nonneg fun i _ => (hx i).1
    have hP1 : ∏ i ∈ s, x i ≤ 1 := Finset.prod_le_one₀ (fun i _ => (hx i).1) fun i _ => (hx i).2
    have e : x a * ∏ i ∈ s, x i - y a * ∏ i ∈ s, y i =
        (x a - y a) * ∏ i ∈ s, x i + y a * (∏ i ∈ s, x i - ∏ i ∈ s, y i) := by ring
    rw [e]
    calc |(x a - y a) * ∏ i ∈ s, x i + y a * (∏ i ∈ s, x i - ∏ i ∈ s, y i)|
        ≤ |x a - y a| * |∏ i ∈ s, x i| + |y a| * |∏ i ∈ s, x i - ∏ i ∈ s, y i| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ |x a - y a| * 1 + 1 * ∑ i ∈ s, |x i - y i| := by
          rw [abs_of_nonneg hP0, abs_of_nonneg (hy a).1]
          gcongr
          · exact (hy a).2
      _ = _ := by ring

/-- `|√a - √b| ≤ |a - b| / √b` for `a ≥ 0`, `b > 0`. -/
theorem s1_sqrt_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    |Real.sqrt a - Real.sqrt b| ≤ |a - b| / Real.sqrt b := by
  have hsb := Real.sqrt_pos.2 hb
  rw [le_div_iff₀ hsb]
  have e : a - b = (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) := by
    have h1 := Real.sq_sqrt ha
    have h2 := Real.sq_sqrt hb.le
    nlinarith
  rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt a + Real.sqrt b)]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg a]) (abs_nonneg _)

/-- A lower bound for occupancies at live vertices. -/
theorem s1_occ_ge (hd : 2 ≤ d) {N : ℕ} (T : DeletionTree d N) {t : ℕ} (w : Word d t)
    (hw : T.live w) : lamc d * (1 / (1 + lamc d)) ^ d / (1 + lamc d) ≤ T.occ w := by
  have hl := lamc_pos hd
  have hrec := T.istab_rec hd w hw 1
  have hz := T.z_pos w hw
  set P := ∏ j, T.zc w 1 j with hPdef
  have hP1 : P ≤ 1 := Finset.prod_le_one₀ (fun j _ => (T.zc_pos w 1 j).le) fun j _ => T.zc_le_one w 1 j
  have hPm : (1 / (1 + lamc d)) ^ d ≤ P := by
    rw [← Fin.prod_const]
    exact Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ => T.am_zc_ge hd w 1 j
  have hz' : T.z w = 1 / (1 + lamc d * P) := by
    rw [← hrec]; field_simp
  have hm0 : 0 ≤ (1 / (1 + lamc d)) ^ d := by positivity
  have hm1 : (1 / (1 + lamc d)) ^ d ≤ 1 :=
    pow_le_one₀ (by positivity) (by rw [div_le_one (by positivity)]; linarith)
  have hP0 : 0 ≤ P := le_trans hm0 hPm
  unfold DeletionTree.occ
  rw [hz']
  have hden : 0 < 1 + lamc d * P := by positivity
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 1 + lamc d)]
  have : 1 - 1 / (1 + lamc d * P) = lamc d * P / (1 + lamc d * P) := by field_simp; ring
  rw [this, div_mul_eq_mul_div, le_div_iff₀ hden]
  nlinarith [mul_nonneg hl.le (sub_nonneg.2 hPm),
    mul_nonneg (mul_nonneg (mul_nonneg hl.le hl.le) hP0) (sub_nonneg.2 hm1)]

/-- **L1-LW-CLOSE** (`|l_i - w_i| ≤ ζ_M` on close rows, scale.md line 34), with the explicit rate
`ζ_M = C/√(M+1)` from `zTrunc_ssm` and Lipschitz continuity of `d√(pp_i)` on the attainable range. -/
theorem lW_close (hd : 2 ≤ d) : ∃ C : ℝ, ∀ (R M N : ℕ) (T : DeletionTree d N) (t : ℕ)
    (w : Word d t), T.live w → T.Close R w → ∀ ℓ,
      |T.lW R M w ℓ - T.angW w ℓ| ≤ C / Real.sqrt (M + 1) := by
  classical
  obtain ⟨Cs, hCs⟩ := zTrunc_ssm hd
  have hl := lamc_pos hd
  set pm := lamc d * (1 / (1 + lamc d)) ^ d / (1 + lamc d) with hpm
  have hpm0 : 0 < pm := by positivity
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  refine ⟨(d : ℝ) * (lamc d * d * |Cs| + |Cs|) / Real.sqrt pm, ?_⟩
  intro R M N T t w hw hC ℓ
  obtain ⟨π, i⟩ := ℓ
  have hF : ¬ T.FullR R w := hC
  rw [s1_lW_close_eq hd T R M w hF, T.am_angW_eq w hw π i]
  have hM : 0 < Real.sqrt ((M : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have hzc := s1_zcT_mem hd T M w π
  -- children differences
  have hchild : ∀ j, |T.zc w π j - T.zcT M w π j| ≤ |Cs| / Real.sqrt (M + 1) := by
    intro j
    unfold DeletionTree.zc DeletionTree.zcT
    split_ifs with hlj
    · rw [abs_sub_comm]
      exact le_trans (hCs N T _ _ hlj M) (div_le_div_of_nonneg_right (le_abs_self Cs) hM.le)
    · simp only [sub_self, abs_zero]; positivity
  by_cases hli : T.live (ext w (π, i))
  · -- parent difference
    have hz : T.z w = 1 / (1 + lamc d * ∏ j, T.zc w π j) := by
      rw [← T.istab_rec hd w hw π]; field_simp [(T.z_pos w hw).ne']
    have hPa : 0 ≤ ∏ j, T.zc w π j := Finset.prod_nonneg fun j _ => (T.zc_pos w π j).le
    have hPb : 0 ≤ ∏ j, T.zcT M w π j :=
      Finset.prod_nonneg fun j _ => le_trans (by positivity) (hzc j).1
    have hprod := s1_prod_sub_le Finset.univ (fun j => T.zc w π j) (fun j => T.zcT M w π j)
      (fun j => ⟨(T.zc_pos w π j).le, T.zc_le_one w π j⟩)
      (fun j => ⟨le_trans (by positivity) (hzc j).1, (hzc j).2⟩)
    have hsumj : ∑ j, |T.zc w π j - T.zcT M w π j| ≤ d * (|Cs| / Real.sqrt (M + 1)) := by
      calc ∑ j, |T.zc w π j - T.zcT M w π j| ≤ ∑ _j : Fin d, |Cs| / Real.sqrt (M + 1) :=
            Finset.sum_le_sum fun j _ => hchild j
        _ = d * (|Cs| / Real.sqrt (M + 1)) := by simp
    have hpar : |(1 - T.zParT M w π) - T.occ w| ≤ lamc d * (d * (|Cs| / Real.sqrt (M + 1))) := by
      unfold DeletionTree.occ DeletionTree.zParT
      rw [hz]
      have h1 : 0 < 1 + lamc d * ∏ j, T.zc w π j := by positivity
      have h2 : 0 < 1 + lamc d * ∏ j, T.zcT M w π j := by positivity
      have e : (1 - 1 / (1 + lamc d * ∏ j, T.zcT M w π j)) - (1 - 1 / (1 + lamc d * ∏ j, T.zc w π j)) =
          lamc d * ((∏ j, T.zcT M w π j) - ∏ j, T.zc w π j) /
            ((1 + lamc d * ∏ j, T.zc w π j) * (1 + lamc d * ∏ j, T.zcT M w π j)) := by
        field_simp; ring
      rw [e, abs_div, abs_mul, abs_of_pos hl, abs_of_pos (mul_pos h1 h2), abs_sub_comm]
      rw [div_le_iff₀ (mul_pos h1 h2)]
      have h3 : 1 ≤ (1 + lamc d * ∏ j, T.zc w π j) * (1 + lamc d * ∏ j, T.zcT M w π j) := by
        nlinarith [mul_nonneg hl.le hPa, mul_nonneg hl.le hPb]
      have h4 := mul_le_mul_of_nonneg_left (le_trans hprod hsumj) hl.le
      nlinarith [abs_nonneg ((∏ j, T.zc w π j) - ∏ j, T.zcT M w π j),
        mul_nonneg hl.le (abs_nonneg ((∏ j, T.zc w π j) - ∏ j, T.zcT M w π j))]
    have hocc := s1_occ_ge hd T w hw
    have hoccc : pm ≤ 1 - T.zc w π i := by
      have := s1_occ_ge hd T _ hli
      unfold DeletionTree.occ at this
      unfold DeletionTree.zc; rw [if_pos hli]; exact this
    have ha0 : 0 ≤ 1 - T.zParT M w π := by
      have : T.zParT M w π ≤ 1 := by
        unfold DeletionTree.zParT
        rw [div_le_one (by positivity)]; nlinarith [hPb]
      linarith
    have hb0 : 0 ≤ 1 - T.zcT M w π i := by linarith [(hzc i).2]
    have hsa := s1_sqrt_sub_le ha0 (lt_of_lt_of_le hpm0 hocc)
    have hsb := s1_sqrt_sub_le hb0 (lt_of_lt_of_le hpm0 hoccc)
    have hspm : Real.sqrt pm ≤ Real.sqrt (T.occ w) := Real.sqrt_le_sqrt hocc
    have hspm' : Real.sqrt pm ≤ Real.sqrt (1 - T.zc w π i) := Real.sqrt_le_sqrt hoccc
    have hsq0 := Real.sqrt_pos.2 hpm0
    have hb1 : Real.sqrt (1 - T.zcT M w π i) ≤ 1 := by
      rw [Real.sqrt_le_one]; linarith [(hzc i).1, show (0:ℝ) < 1 / (1 + lamc d) by positivity]
    have ha1 : Real.sqrt (T.occ w) ≤ 1 := by
      rw [Real.sqrt_le_one]; unfold DeletionTree.occ; linarith [T.z_pos w hw]
    have hA : |Real.sqrt (1 - T.zParT M w π) - Real.sqrt (T.occ w)| ≤
        lamc d * (d * (|Cs| / Real.sqrt (M + 1))) / Real.sqrt pm :=
      le_trans hsa (div_le_div₀ (by positivity) hpar hsq0 hspm)
    have hB : |Real.sqrt (1 - T.zcT M w π i) - Real.sqrt (1 - T.zc w π i)| ≤
        (|Cs| / Real.sqrt (M + 1)) / Real.sqrt pm := by
      refine le_trans hsb (div_le_div₀ (by positivity) ?_ hsq0 hspm')
      rw [show (1 - T.zcT M w π i) - (1 - T.zc w π i) = T.zc w π i - T.zcT M w π i by ring]
      exact hchild i
    have e : (d : ℝ) * Real.sqrt (1 - T.zParT M w π) * Real.sqrt (1 - T.zcT M w π i) -
        (d : ℝ) * Real.sqrt (T.occ w) * Real.sqrt (1 - T.zc w π i) =
        (d : ℝ) * ((Real.sqrt (1 - T.zParT M w π) - Real.sqrt (T.occ w)) *
          Real.sqrt (1 - T.zcT M w π i) +
          Real.sqrt (T.occ w) * (Real.sqrt (1 - T.zcT M w π i) - Real.sqrt (1 - T.zc w π i))) := by
      ring
    rw [e, abs_mul, abs_of_nonneg hd0]
    have hsum : |(Real.sqrt (1 - T.zParT M w π) - Real.sqrt (T.occ w)) *
          Real.sqrt (1 - T.zcT M w π i) +
          Real.sqrt (T.occ w) * (Real.sqrt (1 - T.zcT M w π i) - Real.sqrt (1 - T.zc w π i))| ≤
        lamc d * (d * (|Cs| / Real.sqrt (M + 1))) / Real.sqrt pm +
          (|Cs| / Real.sqrt (M + 1)) / Real.sqrt pm := by
      refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact le_trans (mul_le_of_le_one_right (abs_nonneg _) hb1) hA
      · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact le_trans (mul_le_of_le_one_left (abs_nonneg _) ha1) hB
    calc (d : ℝ) * |(Real.sqrt (1 - T.zParT M w π) - Real.sqrt (T.occ w)) *
          Real.sqrt (1 - T.zcT M w π i) +
          Real.sqrt (T.occ w) * (Real.sqrt (1 - T.zcT M w π i) - Real.sqrt (1 - T.zc w π i))|
        ≤ (d : ℝ) * (lamc d * (d * (|Cs| / Real.sqrt (M + 1))) / Real.sqrt pm +
          (|Cs| / Real.sqrt (M + 1)) / Real.sqrt pm) := mul_le_mul_of_nonneg_left hsum hd0
      _ = (d : ℝ) * (lamc d * d * |Cs| + |Cs|) / Real.sqrt pm / Real.sqrt (M + 1) := by
          field_simp
  · have h1 : T.zcT M w π i = 1 := by unfold DeletionTree.zcT; rw [if_neg hli]
    have h2 : T.zc w π i = 1 := by unfold DeletionTree.zc; rw [if_neg hli]
    rw [h1, h2, sub_self, Real.sqrt_zero, mul_zero, mul_zero, sub_self, abs_zero]
    positivity

/-! ### Scalar facts behind PHI-DRIFT

`gS x = log(q + e^{dx}/d) = -f(x)`. Then `u = max(-x, gS)`, `gS` is convex (Hölder through
weighted AM-GM), `gS x ≥ x` (AM-GM), `u² - x² = k(max x 0)` with `k = gS² - id²` convex and
monotone on `[0, ∞)`, and `u ∘ f ≤ u` on the attainable range (angular non-expansion). -/

section PhiScalar

variable {d : ℕ}

/-- `g(x) = log(q + e^{dx}/d)`, so that `fScal d = -gS d`. -/
noncomputable def s1gS (d : ℕ) (x : ℝ) : ℝ := Real.log (qd d + Real.exp (d * x) / d)

theorem s1_dpos (hd : 2 ≤ d) : (0 : ℝ) < d := by
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  linarith

theorem s1_gS_arg_pos (hd : 2 ≤ d) (x : ℝ) : 0 < qd d + Real.exp (d * x) / d := by
  have := qd_pos hd; have := s1_dpos hd; positivity

theorem s1_fScal_eq (x : ℝ) : fScal d x = -s1gS d x := rfl

theorem s1_q_add (hd : 2 ≤ d) : qd d + 1 / (d : ℝ) = 1 := by
  have := s1_dpos hd
  unfold qd; field_simp; ring

theorem s1_gS_zero (hd : 2 ≤ d) : s1gS d 0 = 0 := by
  simp only [s1gS, mul_zero, Real.exp_zero]
  rw [s1_q_add hd, Real.log_one]

/-- AM-GM: `g(x) ≥ x`. -/
theorem s1_gS_ge (hd : 2 ≤ d) (x : ℝ) : x ≤ s1gS d x := by
  have hdp := s1_dpos hd
  have hq := qd_pos hd
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := qd d) (w₂ := 1 / d) (p₁ := 1)
    (p₂ := Real.exp (d * x)) hq.le (by positivity) zero_le_one (Real.exp_pos _).le (s1_q_add hd)
  rw [Real.one_rpow, one_mul, ← Real.exp_mul] at h
  have e : (d : ℝ) * x * (1 / d) = x := by field_simp
  rw [e] at h
  unfold s1gS
  rw [← Real.exp_le_exp, Real.exp_log (s1_gS_arg_pos hd x)]
  linarith [show qd d * 1 + 1 / (d : ℝ) * Real.exp (d * x) = qd d + Real.exp (d * x) / d by ring]

theorem s1_gS_nonpos (hd : 2 ≤ d) {x : ℝ} (hx : x ≤ 0) : s1gS d x ≤ 0 := by
  have hdp := s1_dpos hd
  unfold s1gS
  apply Real.log_nonpos (s1_gS_arg_pos hd x).le
  have : Real.exp (d * x) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have h1 := s1_q_add hd
  have : Real.exp (d * x) / d ≤ 1 / d := div_le_div_of_nonneg_right this hdp.le
  linarith

theorem s1_gS_mono (hd : 2 ≤ d) : Monotone (s1gS d) := by
  intro a b hab
  have hdp := s1_dpos hd
  unfold s1gS
  apply Real.log_le_log (s1_gS_arg_pos hd a)
  have : Real.exp (d * a) ≤ Real.exp (d * b) := Real.exp_le_exp.2 (by nlinarith)
  have := div_le_div_of_nonneg_right this hdp.le
  linarith

/-- Convexity of `g` (Hölder's inequality for two terms, from weighted AM-GM). -/
theorem s1_gS_convex (hd : 2 ≤ d) : ConvexOn ℝ Set.univ (s1gS d) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have hdp := s1_dpos hd
  have hq := qd_pos hd
  simp only [smul_eq_mul]
  set A := qd d + Real.exp (d * x) / d with hAdef
  set B := qd d + Real.exp (d * y) / d with hBdef
  have hA : 0 < A := s1_gS_arg_pos hd x
  have hB : 0 < B := s1_gS_arg_pos hd y
  unfold s1gS
  rw [← hAdef, ← hBdef, ← Real.log_rpow hA, ← Real.log_rpow hB,
    ← Real.log_mul (Real.rpow_pos_of_pos hA a).ne' (Real.rpow_pos_of_pos hB b).ne']
  apply Real.log_le_log (s1_gS_arg_pos hd _)
  set Ex := Real.exp (d * x) / d with hEx
  set Ey := Real.exp (d * y) / d with hEy
  have hEx0 : 0 < Ex := by positivity
  have hEy0 : 0 < Ey := by positivity
  have hAB : 0 < A ^ a * B ^ b := by positivity
  have h1 := Real.geom_mean_le_arith_mean2_weighted (w₁ := a) (w₂ := b) (p₁ := qd d / A)
    (p₂ := qd d / B) ha hb (by positivity) (by positivity) hab
  have h2 := Real.geom_mean_le_arith_mean2_weighted (w₁ := a) (w₂ := b) (p₁ := Ex / A)
    (p₂ := Ey / B) ha hb (by positivity) (by positivity) hab
  rw [Real.div_rpow hq.le hA.le, Real.div_rpow hq.le hB.le] at h1
  rw [Real.div_rpow hEx0.le hA.le, Real.div_rpow hEy0.le hB.le] at h2
  have hqab : qd d ^ a * qd d ^ b = qd d := by
    rw [← Real.rpow_add hq, hab, Real.rpow_one]
  have hEab : Ex ^ a * Ey ^ b = Real.exp (d * (a * x + b * y)) / d := by
    rw [hEx, hEy, Real.div_rpow (Real.exp_pos _).le hdp.le, Real.div_rpow (Real.exp_pos _).le hdp.le,
      ← Real.exp_mul, ← Real.exp_mul]
    have hdd : (d : ℝ) ^ a * (d : ℝ) ^ b = d := by
      rw [← Real.rpow_add hdp, hab, Real.rpow_one]
    rw [div_mul_div_comm, ← Real.exp_add, hdd]
    congr 2; ring
  have hsum : a * (qd d / A) + b * (qd d / B) + (a * (Ex / A) + b * (Ey / B)) = 1 := by
    have : a * (qd d / A) + b * (qd d / B) + (a * (Ex / A) + b * (Ey / B)) =
        a * ((qd d + Ex) / A) + b * ((qd d + Ey) / B) := by ring
    rw [this, ← hAdef, ← hBdef, div_self hA.ne', div_self hB.ne', mul_one, mul_one, hab]
  have key : qd d ^ a / A ^ a * (qd d ^ b / B ^ b) + Ex ^ a / A ^ a * (Ey ^ b / B ^ b) ≤ 1 := by
    linarith
  have e : qd d ^ a / A ^ a * (qd d ^ b / B ^ b) + Ex ^ a / A ^ a * (Ey ^ b / B ^ b) =
      (qd d + Real.exp (d * (a * x + b * y)) / d) / (A ^ a * B ^ b) := by
    rw [div_mul_div_comm, div_mul_div_comm, ← add_div, hqab, hEab]
  rw [e, div_le_one hAB] at key
  exact key

theorem s1_affine_convex (a b : ℝ) : ConvexOn ℝ Set.univ (fun x : ℝ => a * x + b) := by
  refine ⟨convex_univ, fun x _ y _ α β _ _ hαβ => ?_⟩
  simp only [smul_eq_mul]
  have : a * (α * x + β * y) + b = α * (a * x + b) + β * (a * y + b) := by
    have : b = α * b + β * b := by rw [← add_mul, hαβ, one_mul]
    nth_rewrite 1 [this]; ring
  exact le_of_eq this

theorem s1_uScal_eq_max (hd : 2 ≤ d) (x : ℝ) : uScal d x = max (-x) (s1gS d x) := by
  unfold uScal
  split_ifs with hx
  · exact (max_eq_left (by linarith [s1_gS_nonpos hd hx])).symm
  · have := s1_gS_ge hd x
    rw [s1_fScal_eq, neg_neg]
    exact (max_eq_right (by linarith)).symm

theorem s1_uScal_convex (hd : 2 ≤ d) : ConvexOn ℝ Set.univ (uScal d) := by
  have h1 : ConvexOn ℝ Set.univ (fun x : ℝ => (-1) * x + 0) := s1_affine_convex (-1) 0
  have h2 := h1.sup (s1_gS_convex hd)
  have e : uScal d = (fun x : ℝ => (-1) * x + 0) ⊔ s1gS d := by
    funext x; rw [s1_uScal_eq_max hd x]; simp
  rw [e]; exact h2

theorem s1_uScal_ge_abs (hd : 2 ≤ d) (x : ℝ) : |x| ≤ uScal d x := by
  rw [s1_uScal_eq_max hd]
  exact abs_le.2 ⟨by linarith [le_max_left (-x) (s1gS d x)],
    le_trans (s1_gS_ge hd x) (le_max_right _ _)⟩

theorem s1_uScal_nonneg (hd : 2 ≤ d) (x : ℝ) : 0 ≤ uScal d x :=
  le_trans (abs_nonneg x) (s1_uScal_ge_abs hd x)

/-- `k(y) = g(y)² - y²`. -/
noncomputable def s1k (d : ℕ) (y : ℝ) : ℝ := s1gS d y ^ 2 - y ^ 2

theorem s1_uScal_sq (hd : 2 ≤ d) (x : ℝ) : uScal d x ^ 2 = x ^ 2 + s1k d (max x 0) := by
  unfold s1k uScal
  split_ifs with hx
  · rw [max_eq_right hx, s1_gS_zero hd]; ring
  · rw [max_eq_left (by linarith), s1_fScal_eq, neg_neg]; ring

theorem s1_k_convex_mono (hd : 2 ≤ d) :
    ConvexOn ℝ (Set.Ici 0) (s1k d) ∧ MonotoneOn (s1k d) (Set.Ici 0) := by
  have hg := s1_gS_convex hd
  set φ₁ : ℝ → ℝ := fun y => s1gS d y + ((-1) * y + 0) with hφ₁
  set φ₂ : ℝ → ℝ := fun y => s1gS d y + (1 * y + 0) with hφ₂
  have hc1 : ConvexOn ℝ Set.univ φ₁ := hg.add (s1_affine_convex (-1) 0)
  have hc2 : ConvexOn ℝ Set.univ φ₂ := hg.add (s1_affine_convex 1 0)
  have hn1 : ∀ y, 0 ≤ φ₁ y := fun y => by simp only [hφ₁]; linarith [s1_gS_ge hd y]
  have hn2 : ∀ y, 0 ≤ y → 0 ≤ φ₂ y := fun y hy => by simp only [hφ₂]; linarith [s1_gS_ge hd y]
  have h10 : φ₁ 0 = 0 := by simp only [hφ₁, s1_gS_zero hd]; ring
  have hm1 : MonotoneOn φ₁ (Set.Ici 0) := by
    intro a ha b hb hab
    simp only [Set.mem_Ici] at ha hb
    rcases eq_or_lt_of_le ha with h0 | hpos
    · rw [← h0, h10]; exact hn1 b
    · have hbpos : 0 < b := lt_of_lt_of_le hpos hab
      have h01 : (0 : ℝ) ≤ 1 - a / b := by rw [sub_nonneg, div_le_one hbpos]; exact hab
      have hconv := hc1.2 (Set.mem_univ b) (Set.mem_univ 0) (div_nonneg ha hbpos.le) h01
        (by ring)
      simp only [smul_eq_mul, mul_zero, add_zero, h10] at hconv
      have e : a / b * b = a := by field_simp
      rw [e] at hconv
      have : a / b * φ₁ b ≤ φ₁ b := by
        have h1 : a / b ≤ 1 := by rw [div_le_one hbpos]; exact hab
        nlinarith [hn1 b]
      linarith
  have hm2 : MonotoneOn φ₂ (Set.Ici 0) := by
    intro a _ b _ hab
    simp only [hφ₂]
    linarith [s1_gS_mono hd hab]
  have hk : s1k d = φ₁ * φ₂ := by
    funext y; simp only [s1k, hφ₁, hφ₂, Pi.mul_apply]; ring
  rw [hk]
  refine ⟨ConvexOn.mul (hc1.subset (Set.subset_univ _) (convex_Ici 0))
    (hc2.subset (Set.subset_univ _) (convex_Ici 0)) (fun y _ => hn1 y) (fun y hy => hn2 y hy)
    (hm1.monovaryOn hm2), ?_⟩
  intro a ha b hb hab
  simp only [Pi.mul_apply]
  exact mul_le_mul (hm1 ha hb hab) (hm2 ha hb hab) (hn2 a ha) (hn1 b)

theorem s1_h_convex (hd : 2 ≤ d) : ConvexOn ℝ Set.univ (fun x : ℝ => s1k d (max x 0)) := by
  obtain ⟨hkc, hkm⟩ := s1_k_convex_mono hd
  have himg : (fun x : ℝ => max x 0) '' Set.univ = Set.Ici 0 := by
    ext y
    simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ici]
    constructor
    · rintro ⟨x, rfl⟩; exact le_max_right _ _
    · intro hy; exact ⟨y, max_eq_left hy⟩
  have hf : ConvexOn ℝ Set.univ (fun x : ℝ => max x 0) := by
    have h := (s1_affine_convex 1 0).sup (convexOn_const (0 : ℝ) convex_univ)
    have e : (fun x : ℝ => max x 0) = (fun x : ℝ => 1 * x + 0) ⊔ (fun _ => (0 : ℝ)) := by
      funext x; simp
    rw [e]; exact h
  have := ConvexOn.comp (g := s1k d) (f := fun x : ℝ => max x 0) (himg ▸ hkc) hf (himg ▸ hkm)
  exact this

/-- Jensen with uniform weights over `Fin d`. -/
theorem s1_jensen (hd : 2 ≤ d) {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) (x : Fin d → ℝ) :
    φ ((1 / (d : ℝ)) * ∑ j, x j) ≤ (1 / (d : ℝ)) * ∑ j, φ (x j) := by
  have hdp := s1_dpos hd
  have h := hφ.map_sum_le (t := Finset.univ) (w := fun _ => 1 / (d : ℝ)) (p := x)
    (fun _ _ => by positivity) (by simp; field_simp) (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul, ← Finset.mul_sum] at h
  exact h

/-- Strong convexity of `u²` (constant `1`): `E u(x_j)² - u(m)² ≥ E (x_j - m)²`. -/
theorem s1_u_sq_strong (hd : 2 ≤ d) (x : Fin d → ℝ) :
    (1 / (d : ℝ)) * ∑ j, (x j - (1 / (d : ℝ)) * ∑ i, x i) ^ 2 ≤
      (1 / (d : ℝ)) * ∑ j, uScal d (x j) ^ 2 - uScal d ((1 / (d : ℝ)) * ∑ i, x i) ^ 2 := by
  have hdp := s1_dpos hd
  set m := (1 / (d : ℝ)) * ∑ i, x i with hm
  have hJ := s1_jensen hd (s1_h_convex hd) x
  simp only [s1_uScal_sq hd]
  rw [Finset.sum_add_distrib, mul_add]
  have hvar : (1 / (d : ℝ)) * ∑ j, (x j - m) ^ 2 = (1 / (d : ℝ)) * ∑ j, x j ^ 2 - m ^ 2 := by
    have e1 : ∑ j, (x j - m) ^ 2 = ∑ j, x j ^ 2 - 2 * m * ∑ j, x j + d * m ^ 2 := by
      have : ∀ j, (x j - m) ^ 2 = x j ^ 2 - 2 * m * x j + m ^ 2 := fun j => by ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp
    have e2 : ∑ j, x j = d * m := by rw [hm]; field_simp
    rw [e1, e2]; field_simp; ring
  linarith

/-- `q e^{f(m)} = 1/(1 + λ (q e^m)^d)`: `f` is the homogeneous recursion in log-vacancy form. -/
theorem s1_fScal_vac (hd : 2 ≤ d) (m : ℝ) :
    qd d * Real.exp (fScal d m) = 1 / (1 + lamc d * (qd d * Real.exp m) ^ d) := by
  have hdp := s1_dpos hd
  have hq := qd_pos hd
  have harg := s1_gS_arg_pos hd m
  rw [s1_fScal_eq, s1gS, Real.exp_neg, Real.exp_log harg, mul_pow, ← Real.exp_nat_mul,
    lamc_eq hd]
  field_simp
  ring

/-- `am_ang` is strictly antitone on `(0, 1]` (contrapositive form). -/
theorem s1_ang_anti {a b : ℝ} (ha : 0 < a) (hab : am_ang a ≤ am_ang b) (hb : b ≤ 1) : b ≤ a := by
  by_contra h
  push Not at h
  have h1 : 1 / b - 1 < 1 / a - 1 := by
    have := one_div_lt_one_div_of_lt ha h; linarith
  have h0 : 0 ≤ 1 / b - 1 := by
    have : 1 ≤ 1 / b := by rw [le_div_iff₀ (by linarith)]; linarith
    linarith
  have h2 : Real.sqrt (1 / b - 1) < Real.sqrt (1 / a - 1) := Real.sqrt_lt_sqrt h0 h1
  have h3 : am_ang b < am_ang a := Real.arsinh_lt_arsinh.2 h2
  linarith

theorem s1_ang_q (hd : 2 ≤ d) : am_ang (qd d) = am_y0 d := by
  unfold am_ang am_y0
  congr 2
  rw [lamc_mul_qd_pow hd]
  have h1 : (d : ℝ) - 1 ≠ 0 := by linarith [s1_dpos hd, show (2:ℝ) ≤ d by exact_mod_cast hd]
  have h2 : (d : ℝ) ≠ 0 := (s1_dpos hd).ne'
  unfold qd; field_simp; ring

/-- Homogeneous non-expansion in angles: `|ang z_p - y₀| ≤ |ang z - y₀|` for the parent
`z_p = 1/(1+λ z^d)` of `d` children of vacancy `z`. -/
theorem s1_hom_nonexp (hd : 2 ≤ d) {z : ℝ} (hz0 : 1 / (1 + lamc d) ≤ z) (hz1 : z ≤ 1) :
    |am_ang (1 / (1 + lamc d * z ^ d)) - am_y0 d| ≤ |am_ang z - am_y0 d| := by
  obtain ⟨c, hc, _, hmod⟩ := cs_modulus hd
  have hl := lamc_pos hd
  have hzpos : 0 < z := lt_of_lt_of_le (by positivity) hz0
  have hF : am_F (fun _ : Fin d => am_ang z) = am_ang (1 / (1 + lamc d * z ^ d)) := by
    apply am_F_ang hd (fun _ => z) (fun _ => hzpos) (fun _ => hz1)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    field_simp
  have hy := am_ang_nonneg z
  have hyA := am_ang_le hd hz0
  have h0 := am_y0_nonneg d
  have h0A := am_y0_le_A0 hd
  have hb : |am_ang z - am_y0 d| ≤ am_A0 d := by rw [abs_le]; constructor <;> linarith
  have := hmod (fun _ => am_ang z) (fun _ => am_y0 d) (fun _ => hy) (fun _ => hyA) (fun _ => h0)
    (fun _ => h0A) _ hb (fun _ => le_rfl)
  rw [am_F_const hd, hF] at this
  have hb0 := abs_nonneg (am_ang z - am_y0 d)
  nlinarith [mul_nonneg hc.le (pow_nonneg hb0 3)]

/-- **`u ∘ f ≤ u`** on the attainable range (angles.md line 126). -/
theorem s1_u_f_le (hd : 2 ≤ d) {m : ℝ} (hm0 : 1 / (1 + lamc d) ≤ qd d * Real.exp m)
    (hm1 : qd d * Real.exp m ≤ 1) : uScal d (fScal d m) ≤ uScal d m := by
  have hl := lamc_pos hd
  have hq := qd_pos hd
  rw [s1_uScal_eq_max hd (fScal d m), s1_uScal_eq_max hd m, s1_fScal_eq, neg_neg]
  refine max_le (le_max_right _ _) ?_
  rcases le_or_gt 0 m with hm | hm
  · have : s1gS d (-s1gS d m) ≤ 0 := s1_gS_nonpos hd (by linarith [s1_gS_ge hd m])
    exact le_trans this (le_trans (by linarith [s1_gS_ge hd m]) (le_max_right _ _))
  · refine le_trans ?_ (le_max_left _ _)
    -- vacancies of the two iterates
    set zm := qd d * Real.exp m with hzm
    set zp := 1 / (1 + lamc d * zm ^ d) with hzp
    set zpp := 1 / (1 + lamc d * zp ^ d) with hzpp
    have hzm0 : 0 < zm := by positivity
    have hzp0 : 1 / (1 + lamc d) ≤ zp := by
      apply one_div_le_one_div_of_le (by positivity)
      have : zm ^ d ≤ 1 := pow_le_one₀ hzm0.le hm1
      nlinarith
    have hzp1 : zp ≤ 1 := by rw [hzp, div_le_one (by positivity)]; nlinarith [pow_pos hzm0 d]
    have hzpp1 : zpp ≤ 1 := by
      rw [hzpp, div_le_one (by positivity)]
      nlinarith [pow_pos (lt_of_lt_of_le (by positivity) hzp0) d]
    have hfm : qd d * Real.exp (fScal d m) = zp := by rw [s1_fScal_vac hd m]
    have hffm : qd d * Real.exp (fScal d (fScal d m)) = zpp := by
      rw [s1_fScal_vac hd (fScal d m), hfm]
    have hlt : zm < qd d := by
      rw [hzm]; nlinarith [show Real.exp m < 1 from by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 hm]
    have hang : am_y0 d < am_ang zm := by
      rw [← s1_ang_q hd]
      by_contra h
      push Not at h
      have := s1_ang_anti hzm0 h (qd_lt_one hd).le
      linarith
    have h1 := s1_hom_nonexp hd hm0 hm1
    have h2 := s1_hom_nonexp hd hzp0 hzp1
    rw [abs_of_pos (by linarith : 0 < am_ang zm - am_y0 d)] at h1
    have h3 : am_ang zpp ≤ am_ang zm := by
      have := le_trans h2 h1
      rw [← hzpp] at this
      linarith [le_abs_self (am_ang zpp - am_y0 d)]
    have hzpp0 : 0 < zpp := by
      rw [hzpp]; have := pow_nonneg (le_trans (by positivity) hzp0 : (0 : ℝ) ≤ zp) d; positivity
    have h4 : zm ≤ zpp := s1_ang_anti hzpp0 h3 hm1
    rw [← hffm, hzm] at h4
    have h5 : m ≤ fScal d (fScal d m) := by
      have := (mul_le_mul_iff_of_pos_left hq).1 h4
      exact Real.exp_le_exp.1 this
    rw [s1_fScal_eq, s1_fScal_eq] at h5
    linarith

/-- The truncated square as a function of `u`: `ψ_δ(r) = 2δr - δ² + (δ - r)_+²`. -/
noncomputable def s1Psi (δ r : ℝ) : ℝ := 2 * δ * r - δ ^ 2 + (max (δ - r) 0) ^ 2

theorem s1_phiTr_eq (δ x : ℝ) : phiTr d δ x = s1Psi δ (uScal d x) := by
  unfold phiTr s1Psi
  split_ifs with h
  · rw [max_eq_left (by linarith)]; ring
  · rw [max_eq_right (by linarith)]; ring

theorem s1_Psi_convex (δ : ℝ) : ConvexOn ℝ Set.univ (s1Psi δ) := by
  have h1 : ConvexOn ℝ Set.univ (fun r : ℝ => max (δ - r) 0) := by
    have h := (s1_affine_convex (-1) δ).sup (convexOn_const (0 : ℝ) convex_univ)
    have e : (fun r : ℝ => max (δ - r) 0) = (fun r : ℝ => (-1) * r + δ) ⊔ (fun _ => (0 : ℝ)) := by
      funext r; simp; ring_nf
    rw [e]; exact h
  have h2 := h1.pow (fun r _ => le_max_right _ _) 2
  have h3 := (s1_affine_convex (2 * δ) (-δ ^ 2)).add h2
  have e : s1Psi δ = (fun r : ℝ => 2 * δ * r + -δ ^ 2) + (fun r : ℝ => max (δ - r) 0) ^ 2 := by
    funext r; simp only [s1Psi, Pi.add_apply, Pi.pow_apply]; ring
  rw [e]; exact h3

theorem s1_Psi_mono {δ : ℝ} (hδ : 0 ≤ δ) : MonotoneOn (s1Psi δ) (Set.Ici 0) := by
  intro a ha b _ hab
  simp only [Set.mem_Ici] at ha
  unfold s1Psi
  rcases le_total a δ with h1 | h1 <;> rcases le_total b δ with h2 | h2
  · rw [max_eq_left (by linarith), max_eq_left (by linarith)]; nlinarith
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; nlinarith
  · have : a = b := by linarith
    rw [this]
  · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; nlinarith

end PhiScalar

/-! ### The scalar drift (angles.md §4) -/

/-- `(q e^m)^d = ∏ z_j` (the geometric mean of the children's vacancies). -/
theorem s1_prod_zc_eq (hd : 2 ≤ d) {N : ℕ} (T : DeletionTree d N) {t : ℕ} (w : Word d t) :
    (qd d * Real.exp (T.mv w)) ^ d = ∏ j, T.zc w 1 j := by
  have hq := qd_pos hd
  have hdp := s1_dpos hd
  rw [mul_pow, ← Real.exp_nat_mul]
  have e1 : (d : ℝ) * T.mv w = ∑ j, T.xc w 1 j := by unfold DeletionTree.mv; field_simp
  rw [e1, Real.exp_sum]
  have e2 : ∀ j, Real.exp (T.xc w 1 j) = T.zc w 1 j / qd d :=
    fun j => Real.exp_log (div_pos (T.zc_pos w 1 j) hq)
  simp only [e2, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  field_simp

/-- At a live row the parent log vacancy is `f(m)`. -/
theorem s1_xv_eq (hd : 2 ≤ d) {N : ℕ} (T : DeletionTree d N) {t : ℕ} (w : Word d t)
    (hw : T.live w) : T.xv w = fScal d (T.mv w) := by
  have hq := qd_pos hd
  have h1 := s1_fScal_vac hd (T.mv w)
  rw [s1_prod_zc_eq hd T w, ← T.istab_rec hd w hw 1, one_div_one_div] at h1
  unfold DeletionTree.xv
  rw [← h1, mul_div_cancel_left₀ _ hq.ne', Real.log_exp]

/-- The average log vacancy lies in the attainable range. -/
theorem s1_mv_range (hd : 2 ≤ d) {N : ℕ} (T : DeletionTree d N) {t : ℕ} (w : Word d t) :
    1 / (1 + lamc d) ≤ qd d * Real.exp (T.mv w) ∧ qd d * Real.exp (T.mv w) ≤ 1 := by
  have hq := qd_pos hd
  have hl := lamc_pos hd
  have hd0 : d ≠ 0 := by omega
  have hP := s1_prod_zc_eq hd T w
  have ha : 0 ≤ qd d * Real.exp (T.mv w) := by positivity
  have hP1 : ∏ j, T.zc w 1 j ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ => (T.zc_pos w 1 j).le) fun j _ => T.zc_le_one w 1 j
  have hPm : (1 / (1 + lamc d)) ^ d ≤ ∏ j, T.zc w 1 j := by
    rw [← Fin.prod_const]
    exact Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ => T.am_zc_ge hd w 1 j
  constructor
  · rw [← hP] at hPm
    exact (pow_le_pow_iff_left₀ (by positivity) ha hd0).1 hPm
  · rw [← hP] at hP1
    exact (pow_le_one_iff_of_nonneg ha hd0).1 hP1

/-- **PHI-DRIFT** (angles.md lines 118–128, scale.md line 48, balance.tex eq:phitruncate and
eq:ulogdrift). There is `c > 0` such that at every live row, for every order and every `δ > 0`:
the truncated square `φ_δ = ψ_δ ∘ u` has nonnegative drift `E_j φ_δ(x_j) ≥ φ_δ(x)` (Jensen, `u`
convex, `u(f(m)) ≤ u(m)` and `x = f(m)`); and if `u ≤ δ` at all children and at the parent, the
drift is at least `c` times the variance of the children's log vacancies (`u²` uniformly strongly
convex on the attainable interval). `E_j` is the uniform average over the `d` positions; failed
children have `x_j = log(1/q)`. Not yet formal: `u`'s convexity and `u ∘ f ≤ u` (a two-step
contraction of the scalar map) are the content. -/
theorem phi_drift (hd : 2 ≤ d) : ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) (T : DeletionTree d N) (t : ℕ)
    (w : Word d t), T.live w → ∀ (π : Equiv.Perm (Fin d)) (δ : ℝ), 0 < δ →
      phiTr d δ (T.xv w) ≤ (1 / (d : ℝ)) * ∑ j, phiTr d δ (T.xc w π j) ∧
      ((∀ j, uScal d (T.xc w π j) ≤ δ) → uScal d (T.xv w) ≤ δ →
        c * ((1 / (d : ℝ)) * ∑ j, (T.xc w π j - T.mv w) ^ 2) ≤
          (1 / (d : ℝ)) * ∑ j, phiTr d δ (T.xc w π j) - phiTr d δ (T.xv w)) := by
  refine ⟨1, one_pos, ?_⟩
  intro N T t w hw π δ hδ
  set x : Fin d → ℝ := fun j => T.xc w π j with hx
  have hm : (1 / (d : ℝ)) * ∑ j, x j = T.mv w := T.mv_eq hd w hw π
  have hxv : T.xv w = fScal d (T.mv w) := s1_xv_eq hd T w hw
  obtain ⟨hr0, hr1⟩ := s1_mv_range hd T w
  have hu := s1_u_f_le hd hr0 hr1
  have hJu := s1_jensen hd (s1_uScal_convex hd) x
  rw [hm] at hJu
  have hJP := s1_jensen hd (s1_Psi_convex δ) (fun j => uScal d (x j))
  have hmono := s1_Psi_mono hδ.le
  have hum0 := s1_uScal_nonneg hd (T.mv w)
  have hufm0 := s1_uScal_nonneg hd (fScal d (T.mv w))
  have havg0 : 0 ≤ (1 / (d : ℝ)) * ∑ j, uScal d (x j) := by
    have := s1_dpos hd
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => s1_uScal_nonneg hd _)
  constructor
  · rw [s1_phiTr_eq, hxv]
    simp only [s1_phiTr_eq]
    calc s1Psi δ (uScal d (fScal d (T.mv w))) ≤ s1Psi δ (uScal d (T.mv w)) := hmono hufm0 hum0 hu
      _ ≤ s1Psi δ ((1 / (d : ℝ)) * ∑ j, uScal d (x j)) := hmono hum0 havg0 hJu
      _ ≤ (1 / (d : ℝ)) * ∑ j, s1Psi δ (uScal d (x j)) := hJP
  · intro hux huxv
    have hphi : ∀ j, phiTr d δ (T.xc w π j) = uScal d (T.xc w π j) ^ 2 :=
      fun j => by unfold phiTr; rw [if_pos (hux j)]
    have hphiv : phiTr d δ (T.xv w) = uScal d (T.xv w) ^ 2 := by unfold phiTr; rw [if_pos huxv]
    have hstrong := s1_u_sq_strong hd x
    rw [hm] at hstrong
    have hsq : uScal d (T.xv w) ^ 2 ≤ uScal d (T.mv w) ^ 2 := by
      rw [hxv]; exact pow_le_pow_left₀ hufm0 hu 2
    simp only [hphi, hphiv, one_mul]
    simp only [hx] at hstrong
    linarith

/-! ### Summable row sums -/

open Classical in
/-- Probability of being alive `j` steps ahead. -/
noncomputable def s1Alive {N : ℕ} (T : DeletionTree d N) (j : ℕ) : Fn d :=
  fun t w => condE (fun _ w => if T.live w then 1 else 0) j t w

theorem s1_live_closed {N : ℕ} (T : DeletionTree d N) :
    ∀ t (w : Word d t) ℓ, T.liveP (t + 1) (ext w ℓ) → T.liveP t w :=
  fun _ w' ℓ h => T.live_of_ext w' ℓ h

theorem s1Alive_dead {N : ℕ} (T : DeletionTree d N) :
    ∀ (j t : ℕ) (w : Word d t), ¬ T.live w → s1Alive T j t w = 0
  | 0, t, w, hw => by simp [s1Alive, condE, hw]
  | j + 1, t, w, hw => by
    have h : ∀ ℓ, s1Alive T j (t + 1) (ext w ℓ) = 0 :=
      fun ℓ => s1Alive_dead T j _ _ (fun h => hw (T.live_of_ext w ℓ h))
    show avgL (fun ℓ => s1Alive T j (t + 1) (ext w ℓ)) = 0
    simp only [h, s1_avgL_zero]

theorem s1Alive_mem (hd : 2 ≤ d) {N : ℕ} (T : DeletionTree d N) (j t : ℕ) (w : Word d t) :
    0 ≤ s1Alive T j t w ∧ s1Alive T j t w ≤ 1 := by
  classical
  constructor
  · have := s1_condE_mono (F := fun _ _ => (0 : ℝ)) (G := fun t w => if T.live w then (1 : ℝ) else 0)
      0 (fun t _ w => by split_ifs <;> norm_num) j t w (Nat.zero_le _)
    rw [s1_condE_zero] at this
    simpa [s1Alive] using this
  · have := s1_condE_mono (F := fun t w => if T.live w then (1 : ℝ) else 0) (G := fun _ _ => (1 : ℝ))
      0 (fun t _ w => by split_ifs <;> norm_num) j t w (Nat.zero_le _)
    rw [s1_condE_const hd] at this
    simpa [s1Alive] using this

/-- A row where a failure is possible within `R` moves loses at least `(d!d)^{-R}` of its mass
within `R` moves. -/
theorem s1Alive_close (hd : 2 ≤ d) {N : ℕ} (T : DeletionTree d N) :
    ∀ (R t : ℕ) (w : Word d t), ¬ T.FullR R w →
      s1Alive T R t w ≤ 1 - (((d.factorial * d : ℕ) : ℝ)⁻¹) ^ R
  | 0, t, w, hF => absurd trivial hF
  | R + 1, t, w, hF => by
    classical
    have hk := am_card_pos hd
    set k : ℝ := ((d.factorial * d : ℕ) : ℝ) with hkdef
    have hF' : ¬ ∀ ℓ : Letter d, T.live (ext w ℓ) ∧ T.FullR R (ext w ℓ) := hF
    push Not at hF'
    obtain ⟨ℓ0, hℓ0⟩ := hF'
    have hδ0 : 0 ≤ (k⁻¹) ^ R := by positivity
    have hδ1 : (k⁻¹) ^ R ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by
      have : (1 : ℕ) ≤ d.factorial * d := Nat.mul_pos (Nat.factorial_pos d) (by omega)
      simp only [hkdef]; exact_mod_cast this))
    have hpt : ∀ ℓ, s1Alive T R (t + 1) (ext w ℓ) ≤ 1 - (k⁻¹) ^ R * (if ℓ = ℓ0 then 1 else 0) := by
      intro ℓ
      split_ifs with he
      · subst he
        by_cases hl : T.live (ext w ℓ)
        · have := s1Alive_close hd T R (t + 1) (ext w ℓ) (hℓ0 hl)
          simp only [hkdef] at this ⊢; linarith
        · rw [s1Alive_dead T R _ _ hl]; linarith
      · linarith [(s1Alive_mem hd T R (t + 1) (ext w ℓ)).2]
    have h1 : s1Alive T (R + 1) t w = avgL (fun ℓ => s1Alive T R (t + 1) (ext w ℓ)) := rfl
    rw [h1]
    refine le_trans (am_avgL_mono hpt) (le_of_eq ?_)
    have e : (fun ℓ : Letter d => 1 - (k⁻¹) ^ R * (if ℓ = ℓ0 then (1 : ℝ) else 0)) =
        fun ℓ => 1 + (-(k⁻¹) ^ R) * (if ℓ = ℓ0 then (1 : ℝ) else 0) := by
      funext ℓ; ring
    rw [e, am_avgL_add, am_avgL_const hd, am_avgL_smul]
    have hind : avgL (fun ℓ : Letter d => if ℓ = ℓ0 then (1 : ℝ) else 0) = k⁻¹ := by
      unfold avgL
      rw [Finset.sum_ite_eq' Finset.univ ℓ0, if_pos (Finset.mem_univ _), mul_one]
    rw [hind, pow_succ]
    ring

/-- **L1-CR** (scale.md line 32, balance.tex eq:shortfail): from any prefix the expected remaining
number of close rows is at most `C_R = R (d!·d)^R` (a possible failure within `R` moves has
conditional probability `≥ (d!d)^{-R}`, and each failure lies in at most `R` windows). -/
theorem close_sum_le (hd : 2 ≤ d) (R : ℕ) : ∀ (N : ℕ) (T : DeletionTree d N),
    UnifRem T.liveP (T.closeInd R)
      (R * ((d.factorial * d : ℕ) : ℝ) ^ R) := by
  classical
  intro N T k t w
  have hk := am_card_pos hd
  set K : ℝ := ((d.factorial * d : ℕ) : ℝ) with hKdef
  set Nn : Fn d := fun t w => ∑ j ∈ Finset.range R, s1Alive T j t w with hNn
  set Y : Fn d := fun t w => (K⁻¹) ^ R * T.closeInd R t w with hY
  have hNn0 : ∀ t (w : Word d t), 0 ≤ Nn t w :=
    fun t w => Finset.sum_nonneg fun j _ => (s1Alive_mem hd T j t w).1
  have hNnR : ∀ t (w : Word d t), Nn t w ≤ R := by
    intro t w
    calc Nn t w ≤ ∑ _j ∈ Finset.range R, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ => (s1Alive_mem hd T j t w).2
      _ = R := by simp
  have hshift : ∀ t (w : Word d t),
      avgL (fun ℓ => Nn (t + 1) (ext w ℓ)) = ∑ j ∈ Finset.range R, s1Alive T (j + 1) t w := by
    intro t w
    simp only [hNn]
    unfold avgL
    rw [Finset.sum_comm, Finset.mul_sum]
    rfl
  have hdrift : ∀ t, 0 ≤ t → ∀ w : Word d t, T.liveP t w →
      (fun t w => -Nn t w) t w + Y t w ≤ avgL (fun ℓ => (fun t w => -Nn t w) (t + 1) (ext w ℓ)) := by
    intro t _ w hw
    have hw' : T.live w := hw
    simp only
    have e : avgL (fun ℓ => -Nn (t + 1) (ext w ℓ)) = -avgL (fun ℓ => Nn (t + 1) (ext w ℓ)) := by
      have := am_avgL_smul (-1) (fun ℓ => Nn (t + 1) (ext w ℓ))
      simp only [neg_one_mul] at this; exact this
    rw [e, hshift]
    have htel : ∑ j ∈ Finset.range R, s1Alive T (j + 1) t w =
        Nn t w - s1Alive T 0 t w + s1Alive T R t w := by
      simp only [hNn]
      have := Finset.sum_range_succ (fun j => s1Alive T j t w) R
      have h2 := Finset.sum_range_succ' (fun j => s1Alive T j t w) R
      linarith
    have hA0 : s1Alive T 0 t w = 1 := by simp [s1Alive, condE, hw']
    rw [htel, hA0]
    simp only [hY, DeletionTree.closeInd]
    split_ifs with hc
    · have := s1Alive_close hd T R t w hc
      simp only [hKdef] at this ⊢
      linarith
    · have := (s1Alive_mem hd T R t w).2
      linarith
  have hdead : ∀ t, 0 ≤ t → ∀ w : Word d t, ¬ T.liveP t w →
      (fun t w => -Nn t w) t w ≤ avgL (fun ℓ => (fun t w => -Nn t w) (t + 1) (ext w ℓ)) := by
    intro t _ w hw
    have hw' : ¬ T.live w := hw
    have h0 : ∀ ℓ, Nn (t + 1) (ext w ℓ) = 0 := fun ℓ =>
      Finset.sum_eq_zero fun j _ => s1Alive_dead T j _ _ (fun h => hw' (T.live_of_ext w ℓ h))
    simp only [h0, neg_zero, s1_avgL_zero]
    linarith [hNn0 t w]
  have hrem := s1_remSum_le T.liveP (s1_live_closed T) (fun t w => -Nn t w) Y 0 hdrift hdead
    k t w (Nat.zero_le _)
  have hcE : 0 ≤ condE Nn k t w := by
    have := s1_condE_mono (F := fun _ _ => (0 : ℝ)) (G := Nn) 0 (fun t _ w => hNn0 t w) k t w
      (Nat.zero_le _)
    rwa [s1_condE_zero] at this
  have hneg : condE (fun t w => -Nn t w) k t w = -condE Nn k t w := by
    have := s1_condE_smul (-1) Nn k t w
    simp only [neg_one_mul] at this; exact this
  rw [hneg] at hrem
  have hYrem : remSum T.liveP Y k t w = (K⁻¹) ^ R * remSum T.liveP (T.closeInd R) k t w :=
    s1_remSum_smul T.liveP _ _ k t w
  rw [hYrem] at hrem
  have hKR : 0 < (K⁻¹) ^ R := by positivity
  have h3 : (K⁻¹) ^ R * remSum T.liveP (T.closeInd R) k t w ≤ R := by
    linarith [hNnR t w]
  have h4 : remSum T.liveP (T.closeInd R) k t w ≤ R * K ^ R := by
    have hKR' : (K⁻¹) ^ R * K ^ R = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hk.ne', one_pow]
    have := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ K ^ R)
    calc remSum T.liveP (T.closeInd R) k t w
        = (K⁻¹) ^ R * remSum T.liveP (T.closeInd R) k t w * K ^ R := by
          rw [mul_comm ((K⁻¹) ^ R), mul_assoc, hKR', mul_one]
      _ ≤ R * K ^ R := this
  simpa [hKdef] using h4

/-- **ANG-VAR-ANY** (angles.md line 43, from any prefix): the expected remaining total conditional
variance of the angular weight is bounded. (`angular_variance_budget` is the root case.) -/
theorem angW_var_unif (hd : 2 ≤ d) : ∃ C : ℝ, ∀ (N : ℕ) (T : DeletionTree d N),
    UnifRem T.liveP (rowVar T.wFac) C := by
  classical
  obtain ⟨K₂, hK₂, hrow⟩ := am_row_var hd
  set B := (am_A0 d + am_y0 d) ^ 2 with hB
  refine ⟨K₂ * B, ?_⟩
  intro N T k t w
  have hl := lamc_pos hd
  have h1 : 1 / (1 + lamc d) ≤ (1 : ℝ) := by rw [div_le_one (by positivity)]; linarith
  set Φ : Fn d := fun t w => K₂ * (if T.live w then am_Phi d (T.z w) else am_Phi d 1) with hΦ
  have hΦ0 : ∀ t (w : Word d t), 0 ≤ Φ t w := by
    intro t w; simp only [hΦ]; split_ifs <;> exact mul_nonneg hK₂ (am_Phi_nonneg _)
  have hΦB : ∀ t (w : Word d t), Φ t w ≤ K₂ * B := by
    intro t w; simp only [hΦ]
    apply mul_le_mul_of_nonneg_left _ hK₂
    split_ifs with hw
    · exact am_Phi_le hd (T.am_z_ge hd w hw)
    · exact am_Phi_le hd h1
  have hchild : ∀ t (w : Word d t), avgL (fun ℓ => Φ (t + 1) (ext w ℓ)) =
      K₂ * avgL (fun ℓ => am_Phi d (T.zc w ℓ.1 ℓ.2)) := by
    intro t w
    rw [← am_avgL_smul]
    congr 1; funext ℓ
    simp only [hΦ, DeletionTree.zc]
    split_ifs <;> rfl
  have hdrift : ∀ t, 0 ≤ t → ∀ w : Word d t, T.liveP t w →
      Φ t w + rowVar T.wFac t w ≤ avgL (fun ℓ => Φ (t + 1) (ext w ℓ)) := by
    intro t _ w hw
    have hw' : T.live w := hw
    rw [hchild]
    have := hrow N T t w hw'
    have e : rowVar T.wFac t w = avgL (fun ℓ => T.angW w ℓ ^ 2) - avgL (T.angW w) ^ 2 := rfl
    rw [e]
    simp only [hΦ, if_pos hw']
    nlinarith
  have hdead : ∀ t, 0 ≤ t → ∀ w : Word d t, ¬ T.liveP t w →
      Φ t w ≤ avgL (fun ℓ => Φ (t + 1) (ext w ℓ)) := by
    intro t _ w hw
    have hw' : ¬ T.live w := hw
    have h0 : ∀ ℓ, Φ (t + 1) (ext w ℓ) = Φ t w := by
      intro ℓ
      simp only [hΦ, if_neg hw', if_neg (fun h => hw' (T.live_of_ext w ℓ h))]
    simp only [h0]; rw [am_avgL_const hd]
  have hrem := s1_remSum_le T.liveP (s1_live_closed T) Φ (rowVar T.wFac) 0 hdrift hdead k t w
    (Nat.zero_le _)
  have hcE : condE Φ k t w ≤ K₂ * B := by
    have := s1_condE_mono (F := Φ) (G := fun _ _ => K₂ * B) 0 (fun t _ w => hΦB t w) k t w
      (Nat.zero_le _)
    rwa [s1_condE_const hd] at this
  linarith [hΦ0 t w]

/-- `u(x) ≤ d|x|`. -/
theorem s1_uScal_le (hd : 2 ≤ d) (x : ℝ) : uScal d x ≤ d * |x| := by
  have hdp := s1_dpos hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  rw [s1_uScal_eq_max hd]
  refine max_le (by nlinarith [neg_le_abs x, abs_nonneg x]) ?_
  rcases le_or_gt x 0 with hx | hx
  · exact le_trans (s1_gS_nonpos hd hx) (by positivity)
  · rw [abs_of_pos hx]
    unfold s1gS
    rw [← Real.exp_le_exp, Real.exp_log (s1_gS_arg_pos hd x)]
    have hq := qd_pos hd
    have h1 : 1 ≤ Real.exp (d * x) := Real.one_le_exp (by positivity)
    have h2 := s1_q_add hd
    have : qd d + Real.exp (d * x) / d ≤ Real.exp (d * x) * (qd d + 1 / d) := by
      have e : Real.exp (d * x) * (1 / d) = Real.exp (d * x) / d := by ring
      rw [mul_add, e]; nlinarith
    rw [h2, mul_one] at this; exact this

/-- `|log(a/b)| ≤ |a - b|/c` for `a, b ≥ c > 0`. -/
theorem s1_abs_log_le {a b c : ℝ} (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b) :
    |Real.log (a / b)| ≤ |a - b| / c := by
  have ha0 : 0 < a := lt_of_lt_of_le hc ha
  have hb0 : 0 < b := lt_of_lt_of_le hc hb
  rw [abs_le]
  constructor
  · have h := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
    rw [Real.log_div hb0.ne' ha0.ne'] at h
    rw [Real.log_div ha0.ne' hb0.ne']
    have h2 : b / a - 1 ≤ |a - b| / c := by
      rw [div_sub_one ha0.ne', div_le_div_iff₀ ha0 hc]
      nlinarith [neg_abs_le (a - b), le_abs_self (a - b), abs_nonneg (a - b)]
    linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
    have h2 : a / b - 1 ≤ |a - b| / c := by
      rw [div_sub_one hb0.ne', div_le_div_iff₀ hb0 hc]
      nlinarith [le_abs_self (a - b), abs_nonneg (a - b)]
    linarith

/-- `|q e^x - q e^y| ≤ |x - y|` when `q e^x, q e^y ≤ 1`. -/
theorem s1_qexp_lip (hd : 2 ≤ d) {x y : ℝ} (hx : qd d * Real.exp x ≤ 1) (hy : qd d * Real.exp y ≤ 1) :
    |qd d * Real.exp x - qd d * Real.exp y| ≤ |x - y| := by
  have hq := qd_pos hd
  have key : ∀ a b : ℝ, b ≤ a → qd d * Real.exp a ≤ 1 →
      qd d * Real.exp a - qd d * Real.exp b ≤ a - b := by
    intro a b hab ha
    have h1 : 1 - (a - b) ≤ Real.exp (-(a - b)) := by
      have := Real.add_one_le_exp (-(a - b)); linarith
    have e : Real.exp b = Real.exp a * Real.exp (-(a - b)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e]
    have hea : 0 ≤ qd d * Real.exp a := by positivity
    nlinarith
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (by nlinarith [Real.exp_le_exp.2 h]), abs_of_nonneg (by linarith)]
    exact key x y h hx
  · rw [abs_of_nonpos (by nlinarith [Real.exp_le_exp.2 h]), abs_of_nonpos (by linarith)]
    have := key y x h hy; linarith

/-- On a row with all children live, `Var_ℓ(w) ≤ (d²/p_m) E_ℓ (x_ℓ - m)²`. -/
theorem s1_var_le_dev (hd : 2 ≤ d) {N : ℕ} (T : DeletionTree d N) {t : ℕ} (w : Word d t)
    (hw : T.live w) (hall : ∀ ℓ, T.live (ext w ℓ)) :
    rowVar T.wFac t w ≤ (d : ℝ) ^ 2 / (lamc d * (1 / (1 + lamc d)) ^ d / (1 + lamc d)) *
      avgL (fun ℓ => (T.xc w ℓ.1 ℓ.2 - T.mv w) ^ 2) := by
  have hq := qd_pos hd
  have hl := lamc_pos hd
  have hdp := s1_dpos hd
  set pm := lamc d * (1 / (1 + lamc d)) ^ d / (1 + lamc d) with hpm
  have hpm0 : 0 < pm := by positivity
  have hd0 : d ≠ 0 := by omega
  -- children vacancies are at most `1 - pm`
  have hzc : ∀ π j, T.zc w π j ≤ 1 - pm := by
    intro π j
    have := s1_occ_ge hd T _ (hall (π, j))
    unfold DeletionTree.occ at this
    unfold DeletionTree.zc; rw [if_pos (hall (π, j))]; linarith
  have hgm : qd d * Real.exp (T.mv w) ≤ 1 - pm := by
    have hP := s1_prod_zc_eq hd T w
    have h1 : ∏ j, T.zc w 1 j ≤ (1 - pm) ^ d := by
      rw [← Fin.prod_const]
      exact Finset.prod_le_prod₀ (fun j _ => (T.zc_pos w 1 j).le) fun j _ => hzc 1 j
    rw [← hP] at h1
    have h0 : 0 ≤ 1 - pm := le_trans (T.zc_pos w 1 ⟨0, by omega⟩).le (hzc 1 ⟨0, by omega⟩)
    exact (pow_le_pow_iff_left₀ (by positivity) h0 hd0).1 h1
  set c₀ := (d : ℝ) * Real.sqrt (T.occ w) * Real.sqrt (1 - qd d * Real.exp (T.mv w)) with hc₀
  have hvar := am_var_le hd (T.wFac t w) c₀
  have hpt : ∀ ℓ : Letter d, (T.wFac t w ℓ - c₀) ^ 2 ≤
      (d : ℝ) ^ 2 / pm * (T.xc w ℓ.1 ℓ.2 - T.mv w) ^ 2 := by
    intro ℓ
    obtain ⟨π, i⟩ := ℓ
    have hW : T.wFac t w (π, i) = (d : ℝ) * Real.sqrt (T.occ w) * Real.sqrt (1 - T.zc w π i) :=
      T.am_angW_eq w hw π i
    have hzx : T.zc w π i = qd d * Real.exp (T.xc w π i) := by
      unfold DeletionTree.xc
      rw [Real.exp_log (div_pos (T.zc_pos w π i) hq)]; field_simp
    have hb : pm ≤ 1 - qd d * Real.exp (T.mv w) := by linarith
    have hs := s1_sqrt_sub_le (a := 1 - T.zc w π i) (b := 1 - qd d * Real.exp (T.mv w))
      (by linarith [T.zc_le_one w π i]) (lt_of_lt_of_le hpm0 hb)
    have hlip := s1_qexp_lip hd (x := T.xc w π i) (y := T.mv w) (by rw [← hzx]; exact T.zc_le_one w π i)
      (by linarith)
    have hab : |(1 - T.zc w π i) - (1 - qd d * Real.exp (T.mv w))| ≤ |T.xc w π i - T.mv w| := by
      rw [hzx, show (1 - qd d * Real.exp (T.xc w π i)) - (1 - qd d * Real.exp (T.mv w)) =
        -(qd d * Real.exp (T.xc w π i) - qd d * Real.exp (T.mv w)) by ring, abs_neg]
      exact hlip
    have hsq : Real.sqrt pm ≤ Real.sqrt (1 - qd d * Real.exp (T.mv w)) := Real.sqrt_le_sqrt hb
    have hspm := Real.sqrt_pos.2 hpm0
    have hs2 : |Real.sqrt (1 - T.zc w π i) - Real.sqrt (1 - qd d * Real.exp (T.mv w))| ≤
        |T.xc w π i - T.mv w| / Real.sqrt pm :=
      le_trans hs (div_le_div₀ (abs_nonneg _) hab hspm hsq)
    have ho1 : Real.sqrt (T.occ w) ≤ 1 := by
      rw [Real.sqrt_le_one]; unfold DeletionTree.occ; linarith [T.z_pos w hw]
    have e : T.wFac t w (π, i) - c₀ = (d : ℝ) * Real.sqrt (T.occ w) *
        (Real.sqrt (1 - T.zc w π i) - Real.sqrt (1 - qd d * Real.exp (T.mv w))) := by
      rw [hW, hc₀]; ring
    have habs : |T.wFac t w (π, i) - c₀| ≤ (d : ℝ) * (|T.xc w π i - T.mv w| / Real.sqrt pm) := by
      rw [e, abs_mul, abs_mul, abs_of_nonneg hdp.le, abs_of_nonneg (Real.sqrt_nonneg _)]
      calc (d : ℝ) * Real.sqrt (T.occ w) *
            |Real.sqrt (1 - T.zc w π i) - Real.sqrt (1 - qd d * Real.exp (T.mv w))|
          ≤ (d : ℝ) * 1 * (|T.xc w π i - T.mv w| / Real.sqrt pm) := by
            gcongr
        _ = _ := by ring
    have h2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs] at h2
    calc (T.wFac t w (π, i) - c₀) ^ 2 ≤ ((d : ℝ) * (|T.xc w π i - T.mv w| / Real.sqrt pm)) ^ 2 := h2
      _ = (d : ℝ) ^ 2 / pm * (T.xc w π i - T.mv w) ^ 2 := by
          rw [mul_pow, div_pow, Real.sq_sqrt hpm0.le, sq_abs]; ring
  have h3 := am_avgL_mono hpt
  rw [am_avgL_smul] at h3
  show avgL (fun ℓ => T.wFac t w ℓ ^ 2) - avgL (T.wFac t w) ^ 2 ≤ _
  linarith

/-- **L1-VAR-FAR** (scale.md lines 48–51, balance.tex proof of Lemma `lem:onesided`): on rows with
no failure possible within `R` moves the remaining variance of `w` is `O(δ_R)`, `δ_R = C/√R`
(drift of the truncated square `φ_δ` of `u`). -/
theorem angW_var_far (hd : 2 ≤ d) : ∃ C : ℝ, ∀ R : ℕ, 1 ≤ R → ∀ (N : ℕ) (T : DeletionTree d N),
    UnifRem T.liveP (T.onFull R (rowVar T.wFac))
      (C / Real.sqrt R) := by
  classical
  obtain ⟨Cn, hCn⟩ := near_fixed_point hd
  obtain ⟨c, hc, hdrift⟩ := phi_drift hd
  have hl := lamc_pos hd
  have hq := qd_pos hd
  have hdp := s1_dpos hd
  set pm := lamc d * (1 / (1 + lamc d)) ^ d / (1 + lamc d) with hpm
  have hpm0 : 0 < pm := by positivity
  set A : ℝ := (d : ℝ) * (1 + lamc d) * |Cn| + 1 with hA
  have hA0 : 0 < A := by positivity
  set K : ℝ := (d : ℝ) ^ 2 / pm with hK
  have hK0 : 0 < K := by positivity
  refine ⟨K / c * (2 * d * (1 + lamc d)) * A, ?_⟩
  intro R hR N T k t w
  have hsR : 0 < Real.sqrt R := Real.sqrt_pos.2 (by exact_mod_cast hR)
  set δ : ℝ := A / Real.sqrt R with hδ
  have hδ0 : 0 < δ := by positivity
  have hq0 : 1 / (1 + lamc d) ≤ qd d := (zTrunc_mem hd N T 0 t w).1
  have hc0 : (0 : ℝ) < 1 / (1 + lamc d) := by positivity
  -- attainable log vacancies are bounded by `1 + λ`
  have hxb : ∀ z : ℝ, 1 / (1 + lamc d) ≤ z → z ≤ 1 → |Real.log (z / qd d)| ≤ 1 + lamc d := by
    intro z hz0 hz1
    have := s1_abs_log_le hc0 hz0 hq0
    have h1 : |z - qd d| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [(qd_lt_one hd).le]
    calc |Real.log (z / qd d)| ≤ |z - qd d| / (1 / (1 + lamc d)) := this
      _ = (1 + lamc d) * |z - qd d| := by field_simp
      _ ≤ (1 + lamc d) * 1 := by gcongr
      _ = 1 + lamc d := mul_one _
  have hphi_le : ∀ x : ℝ, |x| ≤ 1 + lamc d → phiTr d δ x ≤ 2 * δ * (d * (1 + lamc d)) := by
    intro x hx
    have hu := s1_uScal_le hd x
    have hu0 := s1_uScal_nonneg hd x
    have hu1 : uScal d x ≤ d * (1 + lamc d) := le_trans hu (by gcongr)
    unfold phiTr
    split_ifs with h
    · nlinarith
    · nlinarith
  have hphi0 : ∀ x : ℝ, 0 ≤ phiTr d δ x := by
    intro x
    have hu0 := s1_uScal_nonneg hd x
    unfold phiTr
    split_ifs with h
    · positivity
    · nlinarith
  set Φ : Fn d := fun t w => if T.live w then phiTr d δ (T.xv w)
    else phiTr d δ (Real.log (1 / qd d)) with hΦ
  have hΦ0 : ∀ t (w : Word d t), 0 ≤ Φ t w := fun t w => by
    simp only [hΦ]; split_ifs <;> exact hphi0 _
  have hΦB : ∀ t (w : Word d t), Φ t w ≤ 2 * δ * (d * (1 + lamc d)) := by
    intro t w
    simp only [hΦ]
    split_ifs with hw
    · exact hphi_le _ (hxb _ (T.am_z_ge hd w hw) (T.z_le_one w hw))
    · exact hphi_le _ (hxb 1 (by rw [div_le_one (by positivity)]; linarith) le_rfl)
  have hchild : ∀ t (w : Word d t) ℓ, Φ (t + 1) (ext w ℓ) = phiTr d δ (T.xc w ℓ.1 ℓ.2) := by
    intro t w ℓ
    simp only [hΦ, DeletionTree.xc, DeletionTree.zc, DeletionTree.xv]
    split_ifs <;> rfl
  -- averages over letters as averages over orders of position averages
  have havg : ∀ f : Letter d → ℝ, avgL f =
      (1 / (d.factorial : ℝ)) * ∑ π : Equiv.Perm (Fin d), ((1 / (d : ℝ)) * ∑ i, f (π, i)) := by
    intro f
    rw [am_avgL_eq, ← Finset.mul_sum, ← mul_assoc]
    congr 1
    push_cast
    have : (d.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos d).ne'
    field_simp
  have hfac : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  have hcard : ∑ _π : Equiv.Perm (Fin d), (1 : ℝ) = d.factorial := by
    simp [Fintype.card_perm]
  have hdr : ∀ t, 0 ≤ t → ∀ w : Word d t, T.liveP t w →
      Φ t w + (c / K) * T.onFull R (rowVar T.wFac) t w ≤ avgL (fun ℓ => Φ (t + 1) (ext w ℓ)) := by
    intro t _ w hw
    have hw' : T.live w := hw
    simp only [hchild]
    rw [havg]
    have hΦw : Φ t w = phiTr d δ (T.xv w) := by simp only [hΦ, if_pos hw']
    rw [hΦw]
    have hsum_le : ∀ (a : ℝ) (b : Equiv.Perm (Fin d) → ℝ),
        (∀ π, a + b π ≤ (1 / (d : ℝ)) * ∑ i, phiTr d δ (T.xc w π i)) →
        a + (1 / (d.factorial : ℝ)) * ∑ π, b π ≤
          (1 / (d.factorial : ℝ)) * ∑ π : Equiv.Perm (Fin d),
            ((1 / (d : ℝ)) * ∑ i, phiTr d δ (T.xc w π i)) := by
      intro a b h
      have h1 := Finset.sum_le_sum fun π (_ : π ∈ (Finset.univ : Finset (Equiv.Perm (Fin d)))) => h π
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, nsmul_eq_mul] at h1
      have e : a = (1 / (d.factorial : ℝ)) * ((d.factorial : ℝ) * a) := by field_simp
      rw [e, ← mul_add]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    by_cases hF : T.FullR R w
    · -- all children live and near critical
      obtain ⟨R', rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
      have hF' : ∀ ℓ : Letter d, T.live (ext w ℓ) ∧ T.FullR R' (ext w ℓ) := hF
      have hRR : ((R' : ℝ) + 1) = ((R' + 1 : ℕ) : ℝ) := by push_cast; ring
      have hubd : ∀ z : ℝ, 1 / (1 + lamc d) ≤ z → |z - qd d| ≤ |Cn| / Real.sqrt ((R' + 1 : ℕ) : ℝ) →
          uScal d (Real.log (z / qd d)) ≤ δ := by
        intro z hz0 hzq
        have h1 := s1_uScal_le hd (Real.log (z / qd d))
        have h2 := s1_abs_log_le hc0 hz0 hq0
        have h3 : |Real.log (z / qd d)| ≤ (1 + lamc d) * (|Cn| / Real.sqrt ((R' + 1 : ℕ) : ℝ)) := by
          calc |Real.log (z / qd d)| ≤ |z - qd d| / (1 / (1 + lamc d)) := h2
            _ = (1 + lamc d) * |z - qd d| := by field_simp
            _ ≤ (1 + lamc d) * (|Cn| / Real.sqrt ((R' + 1 : ℕ) : ℝ)) := by gcongr
        calc uScal d (Real.log (z / qd d)) ≤ d * |Real.log (z / qd d)| := h1
          _ ≤ d * ((1 + lamc d) * (|Cn| / Real.sqrt ((R' + 1 : ℕ) : ℝ))) := by gcongr
          _ ≤ δ := by
              rw [hδ, hA, mul_div_assoc', mul_div_assoc', div_le_div_iff_of_pos_right hsR]
              linarith [mul_nonneg (mul_nonneg hdp.le (by positivity : (0 : ℝ) ≤ 1 + lamc d))
                (abs_nonneg Cn)]
      have hsq1 : Real.sqrt ((R' + 1 : ℕ) : ℝ) ≤ Real.sqrt (((R' + 1 : ℕ) : ℝ) + 1) :=
        Real.sqrt_le_sqrt (by linarith)
      have huv : uScal d (T.xv w) ≤ δ := by
        unfold DeletionTree.xv
        refine hubd _ (T.am_z_ge hd w hw') ?_
        refine le_trans (hCn N T t w hw' (R' + 1) hF) ?_
        exact le_trans (div_le_div_of_nonneg_right (le_abs_self Cn) (Real.sqrt_nonneg _))
          (div_le_div_of_nonneg_left (abs_nonneg _) hsR hsq1)
      have huc : ∀ π j, uScal d (T.xc w π j) ≤ δ := by
        intro π j
        obtain ⟨hl', hF2⟩ := hF' (π, j)
        unfold DeletionTree.xc DeletionTree.zc
        rw [if_pos hl']
        refine hubd _ (T.am_z_ge hd _ hl') ?_
        refine le_trans (hCn N T _ _ hl' R' hF2) ?_
        rw [hRR]
        exact div_le_div_of_nonneg_right (le_abs_self Cn) (Real.sqrt_nonneg _)
      have hvar := s1_var_le_dev hd T w hw' (fun ℓ => (hF' ℓ).1)
      have hon : T.onFull (R' + 1) (rowVar T.wFac) t w = rowVar T.wFac t w := by
        simp only [DeletionTree.onFull, if_pos hF]
      rw [hon]
      have hdev : avgL (fun ℓ => (T.xc w ℓ.1 ℓ.2 - T.mv w) ^ 2) =
          (1 / (d.factorial : ℝ)) * ∑ π : Equiv.Perm (Fin d),
            ((1 / (d : ℝ)) * ∑ i, (T.xc w π i - T.mv w) ^ 2) := havg _
      have key := hsum_le (phiTr d δ (T.xv w))
        (fun π => c * ((1 / (d : ℝ)) * ∑ i, (T.xc w π i - T.mv w) ^ 2))
        (fun π => by
          have := (hdrift N T t w hw' π δ hδ0).2 (huc π) huv
          linarith)
      rw [← Finset.mul_sum] at key
      have hvar' : rowVar T.wFac t w ≤ K * avgL (fun ℓ => (T.xc w ℓ.1 ℓ.2 - T.mv w) ^ 2) := by
        rw [hK, hpm]; exact hvar
      have h5a : (c / K) * rowVar T.wFac t w ≤ c * avgL (fun ℓ => (T.xc w ℓ.1 ℓ.2 - T.mv w) ^ 2) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hK0]
        nlinarith [mul_le_mul_of_nonneg_left hvar' hc.le]
      have h5b : c * avgL (fun ℓ => (T.xc w ℓ.1 ℓ.2 - T.mv w) ^ 2) =
          (1 / (d.factorial : ℝ)) * (c * ∑ π : Equiv.Perm (Fin d),
            ((1 / (d : ℝ)) * ∑ i, (T.xc w π i - T.mv w) ^ 2)) := by
        rw [hdev]; ring
      linarith
    · have hon : T.onFull R (rowVar T.wFac) t w = 0 := by
        simp only [DeletionTree.onFull, if_neg hF]
      rw [hon, mul_zero, add_zero]
      have key := hsum_le (phiTr d δ (T.xv w)) (fun _ => 0)
        (fun π => by have := (hdrift N T t w hw' π δ hδ0).1; linarith)
      simp only [Finset.sum_const_zero, mul_zero, add_zero] at key
      exact key
  have hdd : ∀ t, 0 ≤ t → ∀ w : Word d t, ¬ T.liveP t w →
      Φ t w ≤ avgL (fun ℓ => Φ (t + 1) (ext w ℓ)) := by
    intro t _ w hw
    have hw' : ¬ T.live w := hw
    have e : (fun ℓ => Φ (t + 1) (ext w ℓ)) = fun _ => Φ t w := by
      funext ℓ
      simp only [hΦ, if_neg hw', if_neg (fun h => hw' (T.live_of_ext w ℓ h))]
    rw [e, am_avgL_const hd]
  have hrem := s1_remSum_le T.liveP (s1_live_closed T) Φ
    (fun t w => (c / K) * T.onFull R (rowVar T.wFac) t w) 0 hdr hdd k t w (Nat.zero_le _)
  rw [s1_remSum_smul] at hrem
  have hcE : condE Φ k t w ≤ 2 * δ * (d * (1 + lamc d)) := by
    have := s1_condE_mono (F := Φ) (G := fun _ _ => 2 * δ * (d * (1 + lamc d))) 0
      (fun t _ w => hΦB t w) k t w (Nat.zero_le _)
    rwa [s1_condE_const hd] at this
  have h6 : (c / K) * remSum T.liveP (T.onFull R (rowVar T.wFac)) k t w ≤
      2 * δ * (d * (1 + lamc d)) := by linarith [hΦ0 t w]
  have hcK : 0 < c / K := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hK0] at h6
  rw [hδ] at h6
  rw [le_div_iff₀ hsR]
  have e : K / c * (2 * d * (1 + lamc d)) * A = (2 * (d * (1 + lamc d)) * A * K) / c := by
    field_simp
  rw [e, le_div_iff₀ hc]
  have h7 : c * remSum T.liveP (T.onFull R (rowVar T.wFac)) k t w * Real.sqrt R ≤
      2 * (d * (1 + lamc d)) * A * K := by
    have := mul_le_mul_of_nonneg_right h6 hsR.le
    rw [show 2 * (A / Real.sqrt R) * (d * (1 + lamc d)) * K * Real.sqrt R =
      2 * (d * (1 + lamc d)) * A * K by field_simp] at this
    linarith
  calc remSum T.liveP (T.onFull R (rowVar T.wFac)) k t w * Real.sqrt R * c
      = c * remSum T.liveP (T.onFull R (rowVar T.wFac)) k t w * Real.sqrt R := by ring
    _ ≤ _ := h7

/-! ### angles.md Theorem 2 for general one-row weights, two endpoints, from any prefix -/

/-- Running maximum of the products started at times `≥ t0`: `max(1, max_{t0 ≤ s ≤ t} ∏_{s..t} g)`. -/
noncomputable def s1Rrun (g : Factor d) (t0 : ℕ) : Fn d
  | 0, _ => 1
  | t + 1, w => if t0 ≤ t then max 1 (s1Rrun g t0 t (Fin.tail w) * g t (Fin.tail w) (w 0)) else 1

theorem s1Rrun_succ (g : Factor d) (t0 : ℕ) {t : ℕ} (w : Word d t) (ℓ : Letter d) :
    s1Rrun g t0 (t + 1) (ext w ℓ) = if t0 ≤ t then max 1 (s1Rrun g t0 t w * g t w ℓ) else 1 := by
  simp only [s1Rrun, s1_ext_tail, s1_ext_zero]

theorem s1Rrun_ge_one (g : Factor d) (t0 : ℕ) : ∀ (t : ℕ) (w : Word d t), 1 ≤ s1Rrun g t0 t w
  | 0, _ => le_rfl
  | t + 1, w => by
    simp only [s1Rrun]
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl

theorem s1Rrun_start (g : Factor d) (t0 : ℕ) (w : Word d t0) : s1Rrun g t0 t0 w = 1 := by
  cases t0 with
  | zero => rfl
  | succ t => simp only [s1Rrun]; rw [if_neg (by omega)]

theorem s1_stepProd_le_Rrun {g : Factor d} (hg : ∀ t w ℓ, 0 ≤ g t w ℓ) (t0 : ℕ) :
    ∀ (t : ℕ) (w : Word d t) (s : ℕ), t0 ≤ s → s ≤ t → stepProd g t w s ≤ s1Rrun g t0 t w
  | 0, w, s, h1, h2 => by
    have : s = 0 := by omega
    subst this; simp [stepProd, s1Rrun]
  | t + 1, w, s, h1, h2 => by
    simp only [stepProd, s1Rrun]
    by_cases hs : s ≤ t
    · rw [if_pos hs, if_pos (by omega)]
      have ih := s1_stepProd_le_Rrun hg t0 t (Fin.tail w) s h1 hs
      exact le_trans (mul_le_mul_of_nonneg_right ih (hg _ _ _)) (le_max_right _ _)
    · rw [if_neg hs]
      split_ifs
      · exact le_max_left _ _
      · exact le_rfl

/-- The crossing event `{∃ live t' ∈ [t0, t] : R_{t'} ≥ r}` along a history. -/
def s1Crossed (live : LiveP d) (g : Factor d) (t0 : ℕ) (r : ℝ) : ∀ t : ℕ, Word d t → Prop
  | 0, w => t0 = 0 ∧ live 0 w ∧ r ≤ s1Rrun g t0 0 w
  | t + 1, w => (t0 ≤ t + 1 ∧ live (t + 1) w ∧ r ≤ s1Rrun g t0 (t + 1) w) ∨
      s1Crossed live g t0 r t (Fin.tail w)

theorem s1Crossed_succ (live : LiveP d) (g : Factor d) (t0 : ℕ) (r : ℝ) {t : ℕ} (w : Word d t)
    (ℓ : Letter d) : s1Crossed live g t0 r (t + 1) (ext w ℓ) ↔
      (t0 ≤ t + 1 ∧ live (t + 1) (ext w ℓ) ∧ r ≤ s1Rrun g t0 (t + 1) (ext w ℓ)) ∨
        s1Crossed live g t0 r t w := by
  simp only [s1Crossed, s1_ext_tail]

theorem s1Crossed_lt (live : LiveP d) (g : Factor d) (t0 : ℕ) (r : ℝ) :
    ∀ (t : ℕ) (w : Word d t), t < t0 → ¬ s1Crossed live g t0 r t w
  | 0, w, h => by simp only [s1Crossed]; omega
  | t + 1, w, h => by
    simp only [s1Crossed]
    rintro (h' | h')
    · omega
    · exact s1Crossed_lt live g t0 r t _ (by omega) h'

open Classical in
theorem s1_lmfInd_le_cross (live : LiveP d) (g : Factor d) (t0 : ℕ) (r : ℝ) :
    ∀ (t : ℕ) (w : Word d t),
      liveMaxFrom live t0 (fun t w => if r ≤ s1Rrun g t0 t w then 1 else 0) t w ≤
        if s1Crossed live g t0 r t w then 1 else 0
  | 0, w => by
    simp only [liveMaxFrom]
    by_cases hc : t0 = 0 ∧ live 0 w
    · rw [if_pos hc]
      by_cases hr : r ≤ s1Rrun g t0 0 w
      · have hC : s1Crossed live g t0 r 0 w := ⟨hc.1, hc.2, hr⟩
        rw [if_pos hr, if_pos hC]; simp
      · rw [if_neg hr]; simp only [max_self]; split_ifs <;> norm_num
    · rw [if_neg hc]; split_ifs <;> norm_num
  | t + 1, w => by
    have ih := s1_lmfInd_le_cross live g t0 r t (Fin.tail w)
    have hmono : (if s1Crossed live g t0 r t (Fin.tail w) then (1 : ℝ) else 0) ≤
        if s1Crossed live g t0 r (t + 1) w then 1 else 0 := by
      by_cases h : s1Crossed live g t0 r t (Fin.tail w)
      · rw [if_pos h, if_pos (show s1Crossed live g t0 r (t + 1) w from Or.inr h)]
      · rw [if_neg h]; split_ifs <;> norm_num
    simp only [liveMaxFrom]
    by_cases hc : t0 ≤ t + 1 ∧ live (t + 1) w
    · rw [if_pos hc]
      refine max_le (le_trans ih hmono) ?_
      by_cases hr : r ≤ s1Rrun g t0 (t + 1) w
      · have hC : s1Crossed live g t0 r (t + 1) w := Or.inl ⟨hc.1, hc.2, hr⟩
        rw [if_pos hr, if_pos hC]
      · rw [if_neg hr]; split_ifs <;> norm_num
    · rw [if_neg hc]; exact le_trans ih hmono

open Classical in
theorem s1_pairInd_le_cross (live : LiveP d) {g : Factor d} (hg : ∀ t w ℓ, 0 ≤ g t w ℓ) (t0 : ℕ)
    (r : ℝ) (t : ℕ) (w : Word d t) :
    pairMaxFrom live t0 (fun t w s => if r ≤ stepProd g t w s then 1 else 0) t w ≤
      if s1Crossed live g t0 r t w then 1 else 0 := by
  refine le_trans ?_ (s1_lmfInd_le_cross live g t0 r t w)
  unfold pairMaxFrom
  refine s1_lmf_mono live t0 (fun t ht w _ => ?_) t w
  apply s1_emf_le _ _ _ (by split_ifs <;> norm_num)
  intro s hs hst
  by_cases h1 : r ≤ stepProd g t w s
  · rw [if_pos h1, if_pos (le_trans h1 (s1_stepProd_le_Rrun hg t0 t w s hs hst))]
  · rw [if_neg h1]; split_ifs <;> norm_num

/-- **GEN-THM2** (angles.md Theorem 2, the tail `P(max_{s≤t≤T} W_{s,t} ≥ r) ≤ C/r²`, for any
nonnegative step weights satisfying the three row hypotheses used by its proof: `E g² ≤ 1`,
`1 - E g ≤ C₁(1 - E g²)` and a uniformly summable conditional variance; `g = 0` on failed moves).
scale.md line 46 applies it to `l`. -/
theorem two_endpoint_tail (hd : 2 ≤ d) (C₁ Vb : ℝ) : ∃ C : ℝ, ∀ (N : ℕ) (T : DeletionTree d N)
    (g : Factor d),
    (∀ t w ℓ, 0 ≤ g t w ℓ) → (∀ t (w : Word d t) ℓ, T.live w → ¬ T.live (ext w ℓ) → g t w ℓ = 0) →
    (∀ t (w : Word d t), T.live w → avgL (fun ℓ => g t w ℓ ^ 2) ≤ 1) →
    (∀ t (w : Word d t), T.live w →
      1 - avgL (g t w) ≤ C₁ * (1 - avgL (fun ℓ => g t w ℓ ^ 2))) →
    UnifRem T.liveP (rowVar g) Vb →
    ∀ (t0 : ℕ) (w0 : Word d t0), T.live w0 → ∀ (r : ℝ), 1 ≤ r → ∀ k : ℕ,
      condE (pairMaxFrom T.liveP t0 (fun t w s => if r ≤ stepProd g t w s then 1 else 0))
        k t0 w0 ≤ C / r ^ 2 := by
  classical
  set r₀ := max 1 (4 * C₁) with hr₀def
  have hr₀ : 4 * C₁ ≤ r₀ := le_max_right _ _
  have hr₀1 : 1 ≤ r₀ := le_max_left _ _
  refine ⟨4 + 4 * r₀ ^ 2 * |Vb|, ?_⟩
  intro N T g hg _hfail hsq hmean hvar t0 w0 _hw0 r hr k
  set P : Fn d := pairMaxFrom T.liveP t0 (fun t w s => if r ≤ stepProd g t w s then 1 else 0)
    with hPdef
  set Cr : Fn d := fun t w => if s1Crossed T.liveP g t0 r t w then 1 else 0 with hCr
  have hPC : ∀ t (w : Word d t), P t w ≤ Cr t w :=
    fun t w => s1_pairInd_le_cross T.liveP hg t0 r t w
  have hCr1 : ∀ t (w : Word d t), Cr t w ≤ 1 := fun t w => by simp only [hCr]; split_ifs <;> norm_num
  have hCr0 : ∀ t (w : Word d t), 0 ≤ Cr t w := fun t w => by simp only [hCr]; split_ifs <;> norm_num
  have hPCE : condE P k t0 w0 ≤ condE Cr k t0 w0 :=
    s1_condE_mono t0 (fun t _ w => hPC t w) k t0 w0 le_rfl
  have hr2pos : 0 < r ^ 2 := by positivity
  by_cases hr2 : r ≤ 2
  · have h1 : condE Cr k t0 w0 ≤ 1 := by
      have := s1_condE_mono t0 (F := Cr) (G := fun _ _ => (1 : ℝ)) (fun t _ w => hCr1 t w) k t0 w0
        le_rfl
      rwa [s1_condE_const hd] at this
    have h2 : 1 ≤ (4 + 4 * r₀ ^ 2 * |Vb|) / r ^ 2 := by
      rw [le_div_iff₀ hr2pos]
      have : r ^ 2 ≤ 4 := by nlinarith
      nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg r₀)) (abs_nonneg Vb)]
    linarith
  · have hr2' : 2 < r := lt_of_not_ge hr2
    set ψ : ℝ → ℝ := fun x => (max 1 x - 1) ^ 2 with hψ
    set Φ : Fn d := fun t w => if s1Crossed T.liveP g t0 r t w then (r - 1) ^ 2
      else if T.live w then ψ (s1Rrun g t0 t w) else 0 with hΦ
    have hvar0 : ∀ t (w : Word d t), 0 ≤ rowVar g t w := by
      intro t w
      have := am_var_eq hd (g t w)
      have h0 : 0 ≤ avgL (fun ℓ => (g t w ℓ - avgL (g t w)) ^ 2) :=
        am_avgL_nonneg fun ℓ => sq_nonneg _
      simp only [rowVar]; linarith
    have hΦ0 : ∀ t (w : Word d t), 0 ≤ Φ t w := by
      intro t w; simp only [hΦ]; split_ifs <;> positivity
    have hcrossKeep : ∀ t (w : Word d t) ℓ, s1Crossed T.liveP g t0 r t w →
        s1Crossed T.liveP g t0 r (t + 1) (ext w ℓ) :=
      fun t w ℓ h => (s1Crossed_succ T.liveP g t0 r w ℓ).2 (Or.inr h)
    have hdrift : ∀ t, t0 ≤ t → ∀ w : Word d t, T.liveP t w →
        avgL (fun ℓ => Φ (t + 1) (ext w ℓ)) ≤ Φ t w + r₀ ^ 2 * rowVar g t w := by
      intro t ht w hw
      have hw' : T.live w := hw
      by_cases hc : s1Crossed T.liveP g t0 r t w
      · have e : (fun ℓ => Φ (t + 1) (ext w ℓ)) = fun _ => (r - 1) ^ 2 := by
          funext ℓ; simp only [hΦ, if_pos (hcrossKeep t w ℓ hc)]
        rw [e, am_avgL_const hd]
        simp only [hΦ, if_pos hc]
        nlinarith [hvar0 t w, sq_nonneg r₀]
      · set Rw := s1Rrun g t0 t w with hRw
        have hR1 : 1 ≤ Rw := s1Rrun_ge_one g t0 t w
        have hpt : ∀ ℓ, Φ (t + 1) (ext w ℓ) ≤ (max 1 (Rw * g t w ℓ) - 1) ^ 2 := by
          intro ℓ
          have hRs : s1Rrun g t0 (t + 1) (ext w ℓ) = max 1 (Rw * g t w ℓ) := by
            rw [s1Rrun_succ, if_pos ht]
          simp only [hΦ]
          by_cases hc' : s1Crossed T.liveP g t0 r (t + 1) (ext w ℓ)
          · rw [if_pos hc']
            rcases (s1Crossed_succ T.liveP g t0 r w ℓ).1 hc' with h | h
            · rw [hRs] at h
              have h3 : 0 ≤ r - 1 := by linarith
              have h4 : r - 1 ≤ max 1 (Rw * g t w ℓ) - 1 := by linarith [h.2.2]
              exact pow_le_pow_left₀ h3 h4 2
            · exact absurd h hc
          · rw [if_neg hc']
            split_ifs
            · simp only [hψ, hRs]
              rw [max_eq_right (le_max_left 1 (Rw * g t w ℓ))]
            · exact sq_nonneg _
        have hdr := am_drift hd (g t w) (hg t w) C₁ r₀ Rw hr₀ hR1 (hmean t w hw') (hsq t w hw')
        have hgain : 0 ≤ (if r₀ ≤ Rw then Rw ^ 2 * (1 - avgL (fun ℓ => g t w ℓ ^ 2)) / 2 else 0) := by
          split_ifs
          · have := hsq t w hw'; positivity
          · exact le_rfl
        have hΦw : Φ t w = (Rw - 1) ^ 2 := by
          simp only [hΦ, if_neg hc, if_pos hw', hψ]
          rw [max_eq_right hR1]
        rw [hΦw]
        simp only [rowVar]
        linarith [am_avgL_mono hpt]
    have hdead : ∀ t, t0 ≤ t → ∀ w : Word d t, ¬ T.liveP t w →
        avgL (fun ℓ => Φ (t + 1) (ext w ℓ)) ≤ Φ t w := by
      intro t _ w hw
      have hw' : ¬ T.live w := hw
      have e : (fun ℓ => Φ (t + 1) (ext w ℓ)) = fun _ => Φ t w := by
        funext ℓ
        have hl : ¬ T.live (ext w ℓ) := fun h => hw' (T.live_of_ext w ℓ h)
        by_cases hc : s1Crossed T.liveP g t0 r t w
        · simp only [hΦ, if_pos hc, if_pos (hcrossKeep t w ℓ hc)]
        · have hc' : ¬ s1Crossed T.liveP g t0 r (t + 1) (ext w ℓ) := by
            rw [s1Crossed_succ]
            rintro (h | h)
            · exact hl h.2.1
            · exact hc h
          simp only [hΦ, if_neg hc, if_neg hc', if_neg hl, if_neg hw']
      rw [e, am_avgL_const hd]
    have hup := s1_condE_le T.liveP (s1_live_closed T) Φ (fun t w => r₀ ^ 2 * rowVar g t w) t0
      hdrift hdead k t0 w0 le_rfl
    have hΦstart : Φ t0 w0 = 0 := by
      have hnc : ¬ s1Crossed T.liveP g t0 r t0 w0 := by
        cases t0 with
        | zero =>
          simp only [s1Crossed, s1Rrun]
          rintro ⟨-, -, h⟩; linarith
        | succ t' =>
          simp only [s1Crossed]
          rintro (h | h)
          · rw [s1Rrun_start] at h; linarith [h.2.2]
          · exact s1Crossed_lt T.liveP g (t' + 1) r t' _ (by omega) h
      simp only [hΦ, if_neg hnc, s1Rrun_start, hψ]
      split_ifs
      simp
    have hrem : remSum T.liveP (fun t w => r₀ ^ 2 * rowVar g t w) k t0 w0 ≤ r₀ ^ 2 * |Vb| := by
      rw [s1_remSum_smul]
      exact mul_le_mul_of_nonneg_left (le_trans (hvar k t0 w0) (le_abs_self _)) (sq_nonneg _)
    have hCΦ : condE (fun t w => (r - 1) ^ 2 * Cr t w) k t0 w0 ≤ condE Φ k t0 w0 := by
      refine s1_condE_mono t0 (fun t _ w => ?_) k t0 w0 le_rfl
      by_cases hc : s1Crossed T.liveP g t0 r t w
      · simp only [hCr, hΦ, if_pos hc, mul_one]; exact le_rfl
      · have := hΦ0 t w
        simp only [hCr, if_neg hc, mul_zero]; exact this
    rw [s1_condE_smul] at hCΦ
    have hr1 : 0 < (r - 1) ^ 2 := by nlinarith
    have hfin : condE Cr k t0 w0 ≤ r₀ ^ 2 * |Vb| / (r - 1) ^ 2 := by
      rw [le_div_iff₀ hr1]; linarith
    have hr3 : r ^ 2 / 4 ≤ (r - 1) ^ 2 := by nlinarith
    calc condE P k t0 w0 ≤ condE Cr k t0 w0 := hPCE
      _ ≤ r₀ ^ 2 * |Vb| / (r - 1) ^ 2 := hfin
      _ ≤ r₀ ^ 2 * |Vb| / (r ^ 2 / 4) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hr3
      _ = 4 * r₀ ^ 2 * |Vb| / r ^ 2 := by field_simp
      _ ≤ (4 + 4 * r₀ ^ 2 * |Vb|) / r ^ 2 := by
          apply div_le_div_of_nonneg_right _ hr2pos.le; linarith

/-- **GEN-THM2-MOM.** Consequently every moment of order `p < 2` of the two-endpoint supremum is
bounded from any prefix. -/
theorem two_endpoint_moment (hd : 2 ≤ d) (C₁ Vb p : ℝ) (hp0 : 0 < p) (hp2 : p < 2) :
    ∃ C : ℝ, ∀ (N : ℕ) (T : DeletionTree d N) (g : Factor d),
    (∀ t w ℓ, 0 ≤ g t w ℓ) → (∀ t (w : Word d t) ℓ, T.live w → ¬ T.live (ext w ℓ) → g t w ℓ = 0) →
    (∀ t (w : Word d t), T.live w → avgL (fun ℓ => g t w ℓ ^ 2) ≤ 1) →
    (∀ t (w : Word d t), T.live w →
      1 - avgL (g t w) ≤ C₁ * (1 - avgL (fun ℓ => g t w ℓ ^ 2))) →
    UnifRem T.liveP (rowVar g) Vb →
    ∀ (t0 : ℕ) (w0 : Word d t0), T.live w0 → ∀ k : ℕ,
      condE (pairMaxFrom T.liveP t0 (fun t w s => stepProd g t w s ^ p)) k t0 w0 ≤ C := by
  classical
  obtain ⟨Ctail, hCtail⟩ := two_endpoint_tail hd C₁ Vb
  set Ct := max Ctail 0 with hCt
  set q : ℝ := (2 : ℝ) ^ (p - 2) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine ⟨(2 : ℝ) ^ p * (1 + Ct * (q / (1 - q))), ?_⟩
  intro N T g hg hfail hsq hmean hvar t0 w0 hw0 k
  -- a uniform bound on the products up to time t0 + k
  have hbdd : ∀ n : ℕ, ∃ B : ℝ, 1 ≤ B ∧ ∀ t, t ≤ n → ∀ (w : Word d t) (s : ℕ), stepProd g t w s ≤ B := by
    intro n
    induction n with
    | zero =>
      refine ⟨1, le_rfl, fun t ht w s => ?_⟩
      have : t = 0 := by omega
      subst this; simp [stepProd]
    | succ n ih =>
      obtain ⟨B, hB1, hB⟩ := ih
      set G : ℝ := ∑ x : Word d n × Letter d, g n x.1 x.2 with hG
      have hG0 : 0 ≤ G := Finset.sum_nonneg fun x _ => hg _ _ _
      have hgG : ∀ (w : Word d n) ℓ, g n w ℓ ≤ G := fun w ℓ =>
        Finset.single_le_sum (f := fun x : Word d n × Letter d => g n x.1 x.2)
          (fun x _ => hg _ _ _) (Finset.mem_univ (w, ℓ))
      refine ⟨B + B * G, by nlinarith, fun t ht w s => ?_⟩
      rcases Nat.lt_or_ge t (n + 1) with h | h
      · exact le_trans (hB t (by omega) w s) (by nlinarith)
      · have htn : t = n + 1 := by omega
        subst htn
        simp only [stepProd]
        split_ifs
        · have h1 := hB n le_rfl (Fin.tail w) s
          have h2 := hgG (Fin.tail w) (w 0)
          have h3 := s1_stepProd_nonneg hg n (Fin.tail w) s
          nlinarith [hg n (Fin.tail w) (w 0)]
        · nlinarith
  obtain ⟨B, hB1, hB⟩ := hbdd (t0 + k)
  set J : ℕ := ⌈B⌉₊ with hJ
  have hBJ : B < (2 : ℝ) ^ (J + 1) := by
    have h1 : B ≤ (J : ℝ) := Nat.le_ceil B
    have h2 : (J : ℝ) < (2 : ℝ) ^ J := by exact_mod_cast Nat.lt_two_pow_self
    have h3 : (2 : ℝ) ^ J ≤ (2 : ℝ) ^ (J + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  -- the scalar layer-cake bound
  have hscal : ∀ x : ℝ, 0 ≤ x → x < (2 : ℝ) ^ (J + 1) →
      x ^ p ≤ (2 : ℝ) ^ p * (1 + ∑ j ∈ Finset.range J,
        ((2 : ℝ) ^ (j + 1)) ^ p * (if (2 : ℝ) ^ (j + 1) ≤ x then 1 else 0)) := by
    intro x hx0 hxJ
    have hsum0 : 0 ≤ ∑ j ∈ Finset.range J,
        ((2 : ℝ) ^ (j + 1)) ^ p * (if (2 : ℝ) ^ (j + 1) ≤ x then 1 else 0) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (by split_ifs <;> norm_num)
    by_cases hx2 : x < 2
    · have : x ^ p ≤ (2 : ℝ) ^ p := Real.rpow_le_rpow hx0 hx2.le hp0.le
      have h2p : 0 < (2 : ℝ) ^ p := by positivity
      nlinarith
    · have hx2' : 2 ≤ x := le_of_not_gt hx2
      obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (show (1 : ℝ) ≤ x by linarith)
        (show (1 : ℝ) < 2 by norm_num)
      have hn0 : 1 ≤ n := by
        by_contra hc
        have : n = 0 := by omega
        subst this; norm_num at hn2; linarith
      have hnJ : n ≤ J := by
        by_contra hc
        have : (2 : ℝ) ^ (J + 1) ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      have hmem : n - 1 ∈ Finset.range J := Finset.mem_range.2 (by omega)
      have hterm : ((2 : ℝ) ^ (n - 1 + 1)) ^ p * (if (2 : ℝ) ^ (n - 1 + 1) ≤ x then 1 else 0) =
          ((2 : ℝ) ^ n) ^ p := by
        rw [Nat.sub_add_cancel hn0, if_pos hn1, mul_one]
      have hle := Finset.single_le_sum (f := fun j => ((2 : ℝ) ^ (j + 1)) ^ p *
        (if (2 : ℝ) ^ (j + 1) ≤ x then 1 else 0))
        (fun j _ => mul_nonneg (by positivity) (by split_ifs <;> norm_num)) hmem
      rw [hterm] at hle
      have hxp : x ^ p ≤ ((2 : ℝ) ^ (n + 1)) ^ p := Real.rpow_le_rpow hx0 hn2.le hp0.le
      have e : ((2 : ℝ) ^ (n + 1)) ^ p = (2 : ℝ) ^ p * ((2 : ℝ) ^ n) ^ p := by
        rw [pow_succ, Real.mul_rpow (by positivity) (by norm_num), mul_comm]
      rw [e] at hxp
      have h2p : 0 < (2 : ℝ) ^ p := by positivity
      nlinarith
  -- pointwise comparison of pair maxima
  set Ind : ℕ → Fn d := fun j => pairMaxFrom T.liveP t0
    (fun t w s => if (2 : ℝ) ^ (j + 1) ≤ stepProd g t w s then 1 else 0) with hInd
  have h2p : 0 < (2 : ℝ) ^ p := by positivity
  have hcoef : ∀ j : ℕ, 0 ≤ (2 : ℝ) ^ p * ((2 : ℝ) ^ (j + 1)) ^ p := fun j => by positivity
  have hpw : ∀ t, t = t0 + k → ∀ w : Word d t,
      pairMaxFrom T.liveP t0 (fun t w s => stepProd g t w s ^ p) t w ≤
        (2 : ℝ) ^ p * 1 + ∑ j ∈ Finset.range J, ((2 : ℝ) ^ p * ((2 : ℝ) ^ (j + 1)) ^ p) * Ind j t w := by
    intro t ht w
    have h1 : pairMaxFrom T.liveP t0 (fun t w s => stepProd g t w s ^ p) t w ≤
        liveMaxFrom T.liveP t0 (fun t w => (2 : ℝ) ^ p * 1 + ∑ j ∈ Finset.range J,
          ((2 : ℝ) ^ p * ((2 : ℝ) ^ (j + 1)) ^ p) * endMaxFrom t0
            (fun t w s => if (2 : ℝ) ^ (j + 1) ≤ stepProd g t w s then 1 else 0) t w) t w := by
      unfold pairMaxFrom
      refine s1_lmf_mono_le T.liveP t0 (t0 + k) (fun t' _ ht' w' _ => ?_) t w (by omega)
      have hB0 : 0 ≤ (2 : ℝ) ^ p * 1 + ∑ j ∈ Finset.range J,
          ((2 : ℝ) ^ p * ((2 : ℝ) ^ (j + 1)) ^ p) * endMaxFrom t0
            (fun t w s => if (2 : ℝ) ^ (j + 1) ≤ stepProd g t w s then 1 else 0) t' w' :=
        add_nonneg (by positivity) (Finset.sum_nonneg fun j _ =>
          mul_nonneg (hcoef j) (s1_emf_nonneg _ _ _ _))
      refine s1_emf_le t0 _ w' hB0 (fun s hs hst => ?_)
      have hx0 := s1_stepProd_nonneg hg t' w' s
      have hxB := lt_of_le_of_lt (hB t' ht' w' s) hBJ
      refine le_trans (hscal _ hx0 hxB) ?_
      rw [mul_add, Finset.mul_sum]
      refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (s1_le_emf t0 (fun t w s => if (2 : ℝ) ^ (j + 1) ≤ stepProd g t w s then (1 : ℝ) else 0)
          w' hs hst) (hcoef j)
    refine le_trans h1 (le_trans (s1_lmf_add _ _ _ _ t w) (add_le_add ?_ ?_))
    · exact s1_lmf_le_const _ _ (by positivity) (fun _ _ _ _ => le_rfl) t w
    · refine le_trans (s1_lmf_sum _ _ _ _ t w) (Finset.sum_le_sum fun j _ => ?_)
      rw [s1_lmf_smul _ _ _ (hcoef j)]
      exact le_rfl
  have hcE := s1_condE_mono_at k t0 w0 hpw
  rw [s1_condE_add, s1_condE_const hd, s1_condE_sum] at hcE
  have hIj : ∀ j : ℕ, condE (fun t w => ((2 : ℝ) ^ p * ((2 : ℝ) ^ (j + 1)) ^ p) * Ind j t w) k t0 w0 ≤
      (2 : ℝ) ^ p * Ct * q ^ (j + 1) := by
    intro j
    rw [s1_condE_smul]
    have hr1 : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
    have ht := hCtail N T g hg hfail hsq hmean hvar t0 w0 hw0 _ hr1 k
    have ht' : condE (Ind j) k t0 w0 ≤ Ct / ((2 : ℝ) ^ (j + 1)) ^ 2 :=
      le_trans ht (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
    have hpow : ((2 : ℝ) ^ (j + 1)) ^ p / ((2 : ℝ) ^ (j + 1)) ^ 2 = q ^ (j + 1) := by
      rw [hq, ← Real.rpow_natCast ((2 : ℝ) ^ (p - 2)), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast (2 : ℝ) (j + 1), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast ((2 : ℝ) ^ ((j + 1 : ℕ) : ℝ)) 2, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_sub (by norm_num)]
      congr 1; ring
    have hCt0 : 0 ≤ Ct := le_max_right _ _
    calc (2 : ℝ) ^ p * ((2 : ℝ) ^ (j + 1)) ^ p * condE (Ind j) k t0 w0
        ≤ (2 : ℝ) ^ p * ((2 : ℝ) ^ (j + 1)) ^ p * (Ct / ((2 : ℝ) ^ (j + 1)) ^ 2) :=
          mul_le_mul_of_nonneg_left ht' (hcoef j)
      _ = (2 : ℝ) ^ p * Ct * (((2 : ℝ) ^ (j + 1)) ^ p / ((2 : ℝ) ^ (j + 1)) ^ 2) := by ring
      _ = (2 : ℝ) ^ p * Ct * q ^ (j + 1) := by rw [hpow]
  have hgeo : ∑ j ∈ Finset.range J, q ^ (j + 1) ≤ q / (1 - q) := by
    have e : ∑ j ∈ Finset.range J, q ^ (j + 1) = q * ∑ j ∈ Finset.range J, q ^ j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [e, geom_sum_eq hq1.ne J, le_div_iff₀ (by linarith)]
    have hqJ : 0 ≤ q ^ J := by positivity
    have : (q ^ J - 1) / (q - 1) * (1 - q) = 1 - q ^ J := by
      field_simp [show q - 1 ≠ 0 by linarith]; ring
    nlinarith
  have hCt0 : 0 ≤ Ct := le_max_right _ _
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.range J) => hIj j
  rw [← Finset.mul_sum] at hsum
  calc condE (pairMaxFrom T.liveP t0 (fun t w s => stepProd g t w s ^ p)) k t0 w0
      ≤ (2 : ℝ) ^ p * 1 + ∑ j ∈ Finset.range J,
          condE (fun t w => ((2 : ℝ) ^ p * ((2 : ℝ) ^ (j + 1)) ^ p) * Ind j t w) k t0 w0 := hcE
    _ ≤ (2 : ℝ) ^ p * 1 + (2 : ℝ) ^ p * Ct * ∑ j ∈ Finset.range J, q ^ (j + 1) := by linarith
    _ ≤ (2 : ℝ) ^ p * 1 + (2 : ℝ) ^ p * Ct * (q / (1 - q)) := by
        gcongr
    _ = (2 : ℝ) ^ p * (1 + Ct * (q / (1 - q))) := by ring

/-! ### scale.md Lemma 1 -/

/-- **L1-MOM** (scale.md lines 40–41): the two-endpoint suprema of `W` and of `L` have bounded
moments of each order `p < 2`, from any prefix, with a constant independent of `R` and of all
`M ≥ M₁(R)` (the condition `C_R ζ_M² ≤ 1`). -/
theorem scale_lemma1_moments (hd : 2 ≤ d) : ∀ p : ℝ, 0 < p → p < 2 → ∃ C : ℝ, ∀ R : ℕ,
    ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M → ∀ (N : ℕ) (T : DeletionTree d N) (t0 : ℕ) (w0 : Word d t0),
      T.live w0 → ∀ k : ℕ,
        condE (pairMaxFrom T.liveP t0 (fun t w s => stepProd T.wFac t w s ^ p)) k t0 w0 ≤ C ∧
        condE (pairMaxFrom T.liveP t0 (fun t w s => stepProd (T.lFac R M) t w s ^ p)) k t0 w0 ≤ C := by
  classical
  intro p hp0 hp2
  obtain ⟨C₁w, hC₁w, hmeanw⟩ := angular_mean_deficit hd
  obtain ⟨Vw, hVw⟩ := angW_var_unif hd
  obtain ⟨C₁l, hC₁l, hrowl⟩ := lW_row hd
  obtain ⟨Cζ, hCζ⟩ := lW_close hd
  obtain ⟨Cw, hCw⟩ := two_endpoint_moment hd C₁w Vw p hp0 hp2
  obtain ⟨Cl, hCl⟩ := two_endpoint_moment hd C₁l (2 * |Vw| + 2) p hp0 hp2
  refine ⟨max Cw (max Cl 1), ?_⟩
  intro R
  have hK := am_card_pos hd
  set CR : ℝ := R * ((d.factorial * d : ℕ) : ℝ) ^ R with hCR
  have hCR0 : 0 ≤ CR := by positivity
  refine ⟨⌈Cζ ^ 2 * CR⌉₊, ?_⟩
  intro M hM N T t0 w0 hw0 k
  -- the angular weights
  have hwfail : ∀ t (w : Word d t) ℓ, T.live w → ¬ T.live (ext w ℓ) → T.wFac t w ℓ = 0 := by
    intro t w ℓ _ hl
    show T.angW w ℓ = 0
    unfold DeletionTree.angW; rw [if_neg hl]
  have hW := hCw N T T.wFac (fun t w ℓ => T.am_angW_nonneg w ℓ) hwfail
    (fun t w hw => am_avgL_sq_le_one hd N T t w hw) (fun t w hw => hmeanw N T t w hw) (hVw N T)
    t0 w0 hw0 k
  refine ⟨le_trans hW (le_max_left _ _), ?_⟩
  by_cases hR : R = 0
  · -- `l ≡ 1`
    subst hR
    have h1 : ∀ t (w : Word d t) ℓ, T.lFac 0 M t w ℓ = 1 := by
      intro t w ℓ; show T.lW 0 M w ℓ = 1
      unfold DeletionTree.lW; rw [if_pos (show T.FullR 0 w from trivial)]
    have hp1 : ∀ t (w : Word d t) s, stepProd (T.lFac 0 M) t w s ^ p ≤ 1 := by
      intro t w s
      have : stepProd (T.lFac 0 M) t w s = 1 := by
        induction t with
        | zero => simp [stepProd]
        | succ t ih => simp only [stepProd]; split_ifs <;> simp [ih, h1]
      rw [this, Real.one_rpow]
    have hle : ∀ t (w : Word d t),
        pairMaxFrom T.liveP t0 (fun t w s => stepProd (T.lFac 0 M) t w s ^ p) t w ≤ 1 := by
      intro t w
      unfold pairMaxFrom
      exact s1_lmf_le_const _ _ zero_le_one
        (fun t' _ w' _ => s1_emf_le _ _ _ zero_le_one (fun s _ _ => hp1 t' w' s)) t w
    have := s1_condE_mono t0 (F := pairMaxFrom T.liveP t0
      (fun t w s => stepProd (T.lFac 0 M) t w s ^ p)) (G := fun _ _ => (1 : ℝ))
      (fun t _ w => hle t w) k t0 w0 le_rfl
    rw [s1_condE_const hd] at this
    exact le_trans this (le_trans (le_max_right _ _) (le_max_right _ _))
  · have hR1 : 1 ≤ R := Nat.one_le_iff_ne_zero.2 hR
    set ζ : ℝ := Cζ / Real.sqrt (M + 1) with hζ
    have hζ2 : ζ ^ 2 * CR ≤ 1 := by
      have hM' : Cζ ^ 2 * CR ≤ M := le_trans (Nat.le_ceil _) (by exact_mod_cast hM)
      have hs : Real.sqrt ((M : ℝ) + 1) ^ 2 = M + 1 := Real.sq_sqrt (by positivity)
      have hs0 : 0 < Real.sqrt ((M : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
      rw [hζ, div_pow, hs, div_mul_eq_mul_div, div_le_one (by positivity)]
      linarith
    have hvar : ∀ t, 0 ≤ t → ∀ w : Word d t, T.liveP t w →
        rowVar (T.lFac R M) t w ≤ 2 * rowVar T.wFac t w + 2 * ζ ^ 2 * T.closeInd R t w := by
      intro t _ w hw
      have hw' : T.live w := hw
      have hvw : 0 ≤ rowVar T.wFac t w := by
        have := am_var_eq hd (T.wFac t w)
        have h0 : 0 ≤ avgL (fun ℓ => (T.wFac t w ℓ - avgL (T.wFac t w)) ^ 2) :=
          am_avgL_nonneg fun ℓ => sq_nonneg _
        simp only [rowVar]; linarith
      by_cases hF : T.FullR R w
      · have h1 : ∀ ℓ, T.lFac R M t w ℓ = 1 := fun ℓ => by
          show T.lW R M w ℓ = 1
          unfold DeletionTree.lW; rw [if_pos hF]
        have e : rowVar (T.lFac R M) t w = 0 := by
          have e1 : T.lFac R M t w = fun _ => 1 := funext h1
          simp only [rowVar, e1, one_pow]; rw [am_avgL_const hd]; norm_num
        have hci : 0 ≤ T.closeInd R t w := by
          simp only [DeletionTree.closeInd]; split_ifs <;> norm_num
        rw [e]; positivity
      · have hc : T.Close R w := hF
        have hci : T.closeInd R t w = 1 := by
          simp only [DeletionTree.closeInd]; rw [if_pos hc]
        have hdiff : ∀ ℓ, |T.lFac R M t w ℓ - T.wFac t w ℓ| ≤ ζ := hCζ R M N T t w hw' hc
        have h1 := am_var_le hd (T.lFac R M t w) (avgL (T.wFac t w))
        have h2 : ∀ ℓ, (T.lFac R M t w ℓ - avgL (T.wFac t w)) ^ 2 ≤
            2 * (T.wFac t w ℓ - avgL (T.wFac t w)) ^ 2 + 2 * ζ ^ 2 := by
          intro ℓ
          have := hdiff ℓ
          have h3 : (T.lFac R M t w ℓ - T.wFac t w ℓ) ^ 2 ≤ ζ ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
          nlinarith [sq_nonneg (T.lFac R M t w ℓ - T.wFac t w ℓ -
            (T.wFac t w ℓ - avgL (T.wFac t w)))]
        have h4 := am_avgL_mono h2
        rw [am_avgL_add, am_avgL_smul, am_avgL_const hd, am_var_eq hd] at h4
        rw [hci]
        simp only [rowVar] at h1 ⊢
        linarith
    have hVl : UnifRem T.liveP (rowVar (T.lFac R M)) (2 * |Vw| + 2) := by
      intro k' t w
      have h1 := s1_remSum_mono T.liveP 0 hvar k' t w (Nat.zero_le _)
      rw [s1_remSum_add, s1_remSum_smul, s1_remSum_smul] at h1
      have h2 := hVw N T k' t w
      have h3 := close_sum_le hd R N T k' t w
      have h4 : 2 * ζ ^ 2 * remSum T.liveP (T.closeInd R) k' t w ≤ 2 := by
        have : ζ ^ 2 * remSum T.liveP (T.closeInd R) k' t w ≤ ζ ^ 2 * CR :=
          mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
        linarith
      linarith [le_abs_self Vw]
    have hL := hCl N T (T.lFac R M) (fun t w ℓ => by
        show 0 ≤ T.lW R M w ℓ
        unfold DeletionTree.lW; split_ifs <;> positivity) ?_ ?_ ?_ hVl
      t0 w0 hw0 k
    · exact le_trans hL (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact fun t w ℓ hw hl => (hrowl R M N hR1 T t w hw).2.1 ℓ hl
    · exact fun t w hw => (hrowl R M N hR1 T t w hw).2.2.1
    · exact fun t w hw => (hrowl R M N hR1 T t w hw).2.2.2

/-- A uniform lower bound for the surrogate weights on rows with `J_R = 1` and a live child. -/
theorem s1_lW_lower (hd : 2 ≤ d) : ∃ lmin : ℝ, 0 < lmin ∧ ∀ (R M N : ℕ) (T : DeletionTree d N)
    (t : ℕ) (w : Word d t) (ℓ : Letter d), ¬ T.FullR R w → T.live (ext w ℓ) →
      lmin ≤ T.lW R M w ℓ := by
  classical
  have hl := lamc_pos hd
  have hq := qd_pos hd
  have hdp := s1_dpos hd
  set mm : ℝ := (1 / (1 + lamc d)) ^ d with hmm
  have hmm0 : 0 < mm := by positivity
  set ρ : ℝ := max (qd d) (1 / (1 + lamc d * mm)) with hρ
  have hρ1 : ρ < 1 := max_lt (qd_lt_one hd) (by rw [div_lt_one (by positivity)]; nlinarith)
  have hprod : ∀ c : Fin d → ℝ, (∀ j, 1 / (1 + lamc d) ≤ c j) → mm ≤ ∏ j, c j := by
    intro c hc
    rw [hmm, ← Fin.prod_const]
    exact Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ => hc j
  have hbound : ∀ P : ℝ, mm ≤ P → 1 / (1 + lamc d * P) ≤ ρ := by
    intro P hP
    refine le_trans ?_ (le_max_right _ _)
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have hzT : ∀ (N : ℕ) (T : DeletionTree d N) (M t : ℕ) (w : Word d t), T.zTrunc M w ≤ ρ := by
    intro N T M t w
    cases M with
    | zero => exact le_max_left _ _
    | succ M =>
      simp only [DeletionTree.zTrunc]
      apply hbound
      apply hprod
      intro j
      split_ifs
      · exact (zTrunc_mem hd N T M _ _).1
      · rw [div_le_one (by positivity)]; linarith
  refine ⟨d * (1 - ρ), by nlinarith, ?_⟩
  intro R M N T t w ℓ hF hl'
  obtain ⟨π, i⟩ := ℓ
  rw [s1_lW_close_eq hd T R M w hF]
  have h1 : T.zParT M w π ≤ ρ := by
    unfold DeletionTree.zParT
    exact hbound _ (hprod _ fun j => (s1_zcT_mem hd T M w π j).1)
  have h2 : T.zcT M w π i ≤ ρ := by
    unfold DeletionTree.zcT; rw [if_pos hl']; exact hzT N T M _ _
  have hs1 : Real.sqrt (1 - ρ) ≤ Real.sqrt (1 - T.zParT M w π) := Real.sqrt_le_sqrt (by linarith)
  have hs2 : Real.sqrt (1 - ρ) ≤ Real.sqrt (1 - T.zcT M w π i) := Real.sqrt_le_sqrt (by linarith)
  have hss : Real.sqrt (1 - ρ) * Real.sqrt (1 - ρ) = 1 - ρ := Real.mul_self_sqrt (by linarith)
  have h0 := Real.sqrt_nonneg (1 - ρ)
  calc (d : ℝ) * (1 - ρ) = d * (Real.sqrt (1 - ρ) * Real.sqrt (1 - ρ)) := by rw [hss]
    _ ≤ d * (Real.sqrt (1 - T.zParT M w π) * Real.sqrt (1 - T.zcT M w π i)) := by
        gcongr
    _ = _ := by ring

open Classical in
/-- The martingale increment of scale.md Lemma 1: `(1 - J_R)(w_i - E_i w_i)`. -/
noncomputable def s1ξ {N : ℕ} (T : DeletionTree d N) (R : ℕ) : Factor d := fun _ w ℓ =>
  if T.FullR R w then T.angW w ℓ - avgL (T.angW w) else 0

/-- One step: `w_i ≤ l_i exp(ξ + κ J_R)` on a live move. -/
theorem s1_step_ratio (hd : 2 ≤ d) {N : ℕ} (T : DeletionTree d N) (R M : ℕ) {lmin ζ : ℝ}
    (hlmin : 0 < lmin) (hζ : 0 ≤ ζ)
    (hlow : ∀ (t : ℕ) (w : Word d t) (ℓ : Letter d), ¬ T.FullR R w → T.live (ext w ℓ) →
      lmin ≤ T.lW R M w ℓ)
    (hclose : ∀ (t : ℕ) (w : Word d t), T.live w → T.Close R w → ∀ ℓ,
      |T.lW R M w ℓ - T.angW w ℓ| ≤ ζ)
    {t : ℕ} (w : Word d t) (hw : T.live w) (ℓ : Letter d) (hl : T.live (ext w ℓ)) :
    T.angW w ℓ ≤ T.lW R M w ℓ * Real.exp (s1ξ T R t w ℓ + ζ / lmin * T.closeInd R t w) := by
  classical
  by_cases hF : T.FullR R w
  · have h1 : T.lW R M w ℓ = 1 := by unfold DeletionTree.lW; rw [if_pos hF]
    have hci : T.closeInd R t w = 0 := by
      simp only [DeletionTree.closeInd, DeletionTree.Close, hF, not_true_eq_false, if_false]
    have hξ : s1ξ T R t w ℓ = T.angW w ℓ - avgL (T.angW w) := by simp only [s1ξ, if_pos hF]
    rw [h1, hci, hξ, one_mul, mul_zero, add_zero]
    have hm1 : avgL (T.angW w) ≤ 1 := by
      have h2 := am_avgL_sq_le_one hd N T t w hw
      have h3 := am_var_eq hd (T.angW w)
      have h4 : 0 ≤ avgL (fun ℓ => (T.angW w ℓ - avgL (T.angW w)) ^ 2) :=
        am_avgL_nonneg fun ℓ => sq_nonneg _
      nlinarith
    have := Real.add_one_le_exp (T.angW w ℓ - avgL (T.angW w))
    linarith
  · have hc : T.Close R w := hF
    have hci : T.closeInd R t w = 1 := by
      simp only [DeletionTree.closeInd]; rw [if_pos hc]
    have hξ : s1ξ T R t w ℓ = 0 := by simp only [s1ξ, if_neg hF]
    rw [hci, hξ, zero_add, mul_one]
    have hlw := hlow t w ℓ hF hl
    have hd' := hclose t w hw hc ℓ
    have h1 : T.angW w ℓ ≤ T.lW R M w ℓ + ζ := by linarith [neg_abs_le (T.lW R M w ℓ - T.angW w ℓ)]
    have h2 : ζ ≤ T.lW R M w ℓ * (ζ / lmin) := by
      rw [mul_div_assoc', le_div_iff₀ hlmin]; nlinarith
    have h3 := Real.add_one_le_exp (ζ / lmin)
    have h4 : 0 ≤ T.lW R M w ℓ := le_trans hlmin.le hlw
    nlinarith

/-- Pathwise comparison: along a live history, for every start `s ≥ t0` there is `m` with
`m² ≤ max_{t0 ≤ u ≤ t} M_u²` and `W_{s,t} ≤ L_{s,t} exp(M_t - m + κ S_t)` (`M` the martingale of
far-row increments, `S` the number of close rows since `t0`). -/
theorem s1_path_ratio (hd : 2 ≤ d) {N : ℕ} (T : DeletionTree d N) (R M : ℕ) {lmin ζ : ℝ}
    (hlmin : 0 < lmin) (hζ : 0 ≤ ζ)
    (hlow : ∀ (t : ℕ) (w : Word d t) (ℓ : Letter d), ¬ T.FullR R w → T.live (ext w ℓ) →
      lmin ≤ T.lW R M w ℓ)
    (hclose : ∀ (t : ℕ) (w : Word d t), T.live w → T.Close R w → ∀ ℓ,
      |T.lW R M w ℓ - T.angW w ℓ| ≤ ζ) (t0 : ℕ) :
    ∀ t, t0 ≤ t → ∀ w : Word d t, T.live w → ∀ s, t0 ≤ s → s ≤ t →
      ∃ m : ℝ, m ^ 2 ≤ liveMaxFrom (fun _ _ => True) t0
          (fun t w => s1Mart T.liveP t0 (s1ξ T R) t w ^ 2) t w ∧
        stepProd T.wFac t w s ≤ stepProd (T.lFac R M) t w s *
          Real.exp (s1Mart T.liveP t0 (s1ξ T R) t w - m +
            ζ / lmin * s1Mart T.liveP t0 (fun t w _ => T.closeInd R t w) t w) := by
  classical
  have hκ : 0 ≤ ζ / lmin := div_nonneg hζ hlmin.le
  have hS0 : ∀ t (w : Word d t), 0 ≤ s1Mart T.liveP t0 (fun t w _ => T.closeInd R t w) t w := by
    intro t
    induction t with
    | zero => intro w; simp [s1Mart]
    | succ t ih =>
      intro w
      simp only [s1Mart]
      have := ih (Fin.tail w)
      have h1 : 0 ≤ T.closeInd R t (Fin.tail w) := by
        simp only [DeletionTree.closeInd]; split_ifs <;> norm_num
      split_ifs <;> linarith
  have hexp1 : ∀ t (w : Word d t), 1 ≤ Real.exp (ζ / lmin *
      s1Mart T.liveP t0 (fun t w _ => T.closeInd R t w) t w) :=
    fun t w => Real.one_le_exp (mul_nonneg hκ (hS0 t w))
  have hcur : ∀ t (w : Word d t), t0 ≤ t →
      s1Mart T.liveP t0 (s1ξ T R) t w ^ 2 ≤ liveMaxFrom (fun _ _ => True) t0
        (fun t w => s1Mart T.liveP t0 (s1ξ T R) t w ^ 2) t w :=
    fun t w ht => s1_le_lmf (fun _ _ => True) t0
      (fun t w => s1Mart T.liveP t0 (s1ξ T R) t w ^ 2) w ht trivial
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    intro w _ s hs1 hs2
    have hs : s = t0 := le_antisymm hs2 hs1
    subst hs
    refine ⟨s1Mart T.liveP s (s1ξ T R) s w, hcur s w le_rfl, ?_⟩
    rw [s1_stepProd_self, s1_stepProd_self, sub_self, zero_add, one_mul]
    exact hexp1 s w
  | succ t ht ih =>
    have hkey : ∀ (v : Word d t) (ℓ : Letter d), T.live (ext v ℓ) → ∀ s, t0 ≤ s → s ≤ t + 1 →
        ∃ m : ℝ, m ^ 2 ≤ liveMaxFrom (fun _ _ => True) t0
            (fun t w => s1Mart T.liveP t0 (s1ξ T R) t w ^ 2) (t + 1) (ext v ℓ) ∧
          stepProd T.wFac (t + 1) (ext v ℓ) s ≤ stepProd (T.lFac R M) (t + 1) (ext v ℓ) s *
            Real.exp (s1Mart T.liveP t0 (s1ξ T R) (t + 1) (ext v ℓ) - m +
              ζ / lmin * s1Mart T.liveP t0 (fun t w _ => T.closeInd R t w) (t + 1) (ext v ℓ)) := by
      intro v ℓ hl s hs1 hs2
      have hv : T.live v := T.live_of_ext v ℓ hl
      rcases Nat.lt_or_ge t s with hst | hst
      · have hs : s = t + 1 := by omega
        subst hs
        refine ⟨s1Mart T.liveP t0 (s1ξ T R) (t + 1) (ext v ℓ), hcur _ _ (by omega), ?_⟩
        rw [s1_stepProd_self, s1_stepProd_self, sub_self, zero_add, one_mul]
        exact hexp1 _ _
      · obtain ⟨m, hm2, hWL⟩ := ih v hv s hs1 hst
        refine ⟨m, le_trans hm2 (s1_lmf_le_succ _ t0 _ v ℓ), ?_⟩
        rw [s1_stepProd_succ, s1_stepProd_succ, if_pos hst, if_pos hst, s1Mart_succ, s1Mart_succ,
          if_pos ⟨ht, hv⟩, if_pos ⟨ht, hv⟩]
        have hstep := s1_step_ratio hd T R M hlmin hζ hlow hclose v hv ℓ hl
        have hW0 := s1_stepProd_nonneg (g := T.wFac) (fun t w ℓ => T.am_angW_nonneg w ℓ) t v s
        have hL0 : 0 ≤ stepProd (T.lFac R M) t v s := s1_stepProd_nonneg (fun t w ℓ => by
          show 0 ≤ T.lW R M w ℓ
          unfold DeletionTree.lW; split_ifs <;> positivity) t v s
        have hg0 : 0 ≤ T.wFac t v ℓ := T.am_angW_nonneg v ℓ
        have e : Real.exp (s1Mart T.liveP t0 (s1ξ T R) t v + s1ξ T R t v ℓ - m +
            ζ / lmin * (s1Mart T.liveP t0 (fun t w _ => T.closeInd R t w) t v + T.closeInd R t v)) =
            Real.exp (s1Mart T.liveP t0 (s1ξ T R) t v - m +
              ζ / lmin * s1Mart T.liveP t0 (fun t w _ => T.closeInd R t w) t v) *
            Real.exp (s1ξ T R t v ℓ + ζ / lmin * T.closeInd R t v) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [e]
        calc stepProd T.wFac t v s * T.wFac t v ℓ
            ≤ (stepProd (T.lFac R M) t v s * Real.exp (s1Mart T.liveP t0 (s1ξ T R) t v - m +
                ζ / lmin * s1Mart T.liveP t0 (fun t w _ => T.closeInd R t w) t v)) *
              (T.lW R M v ℓ * Real.exp (s1ξ T R t v ℓ + ζ / lmin * T.closeInd R t v)) :=
              mul_le_mul hWL hstep hg0 (by positivity)
          _ = _ := by simp only [DeletionTree.lFac]; ring
    intro w hw s hs1 hs2
    have := hkey (Fin.tail w) (w 0) (by rwa [s1_ext_self]) s hs1 hs2
    rwa [s1_ext_self] at this

/-- `W ≤ W^{3/2}/√λ + λ` for `W ≥ 0`, `λ > 0`. -/
theorem s1_lin_le_pow (W lam : ℝ) (hW : 0 ≤ W) (hlam : 0 < lam) :
    W ≤ W ^ ((3 : ℝ) / 2) / Real.sqrt lam + lam := by
  have hsl := Real.sqrt_pos.2 hlam
  rcases le_or_gt W lam with h | h
  · have : 0 ≤ W ^ ((3 : ℝ) / 2) / Real.sqrt lam := by positivity
    linarith
  · have hWpos : 0 < W := lt_trans hlam h
    have e : W ^ ((3 : ℝ) / 2) = W * Real.sqrt W := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hWpos, Real.rpow_one,
        Real.sqrt_eq_rpow]
    rw [e, mul_div_assoc]
    have : 1 ≤ Real.sqrt W / Real.sqrt lam := by
      rw [le_div_iff₀ hsl, one_mul]; exact Real.sqrt_le_sqrt h.le
    nlinarith

/-- The scalar inequality at one pair `(s, t)`. -/
theorem s1_pair_scalar {W L Mt m S RM ε lam κ : ℝ} (hW0 : 0 ≤ W) (hL0 : 0 ≤ L)
    (hWL : W ≤ L * Real.exp (Mt - m + κ * S)) (hcur : Mt ^ 2 ≤ RM) (hm2 : m ^ 2 ≤ RM)
    (hε : 0 < ε) (hlam : 0 < lam) (hκ : 0 ≤ κ) (hS : 0 ≤ S) :
    W - L ≤ 3 * ε * W + W ^ ((3 : ℝ) / 2) / Real.sqrt lam +
      lam * ((if ε ^ 2 ≤ RM then 1 else 0) + κ / ε * S) := by
  have hpow0 : 0 ≤ W ^ ((3 : ℝ) / 2) / Real.sqrt lam := by positivity
  have hI0 : (0 : ℝ) ≤ if ε ^ 2 ≤ RM then 1 else 0 := by split_ifs <;> norm_num
  have hκS : 0 ≤ κ / ε * S := by positivity
  have hrest0 : 0 ≤ lam * ((if ε ^ 2 ≤ RM then 1 else 0) + κ / ε * S) := by positivity
  by_cases hgood : RM < ε ^ 2 ∧ κ * S < ε
  · have hM1 : |Mt| < ε := abs_lt_of_sq_lt_sq (lt_of_le_of_lt hcur hgood.1) hε.le
    have hm1 : |m| < ε := abs_lt_of_sq_lt_sq (lt_of_le_of_lt hm2 hgood.1) hε.le
    set x := Mt - m + κ * S with hx
    have hx3 : x ≤ 3 * ε := by
      have h1 := le_abs_self Mt
      have h2 := neg_abs_le m
      linarith [hgood.2]
    have h1 : W * Real.exp (-x) ≤ L := by
      have := mul_le_mul_of_nonneg_right hWL (Real.exp_pos (-x)).le
      rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at this
    have h2 : 1 - Real.exp (-x) ≤ x := by have := Real.add_one_le_exp (-x); linarith
    have h3 : W * (1 - Real.exp (-x)) ≤ W * x := mul_le_mul_of_nonneg_left h2 hW0
    have h4 : W * x ≤ W * (3 * ε) := mul_le_mul_of_nonneg_left hx3 hW0
    have e : W - W * Real.exp (-x) = W * (1 - Real.exp (-x)) := by ring
    linarith
  · have hbad : 1 ≤ (if ε ^ 2 ≤ RM then 1 else 0) + κ / ε * S := by
      by_cases h1 : RM < ε ^ 2
      · have h2 : ε ≤ κ * S := by
          by_contra h3; exact hgood ⟨h1, lt_of_not_ge h3⟩
        have h3 : 1 ≤ κ / ε * S := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hε]; linarith
        linarith
      · rw [if_pos (le_of_not_gt h1)]; linarith
    have h1 := s1_lin_le_pow W lam hW0 hlam
    have h2 : lam ≤ lam * ((if ε ^ 2 ≤ RM then 1 else 0) + κ / ε * S) := by
      have := mul_le_mul_of_nonneg_left hbad hlam.le; linarith
    have h3 : 0 ≤ 3 * ε * W := by positivity
    linarith

/-- The core estimate of scale.md Lemma 1 with explicit constants: for `R ≥ 1`, all `M`, `ε` and
`λ`, the expected two-endpoint maximum of `(W - L)_+` is at most
`3ε C₁ + C₃/√λ + λ C_v/(√R ε²) + λ (ζ_M/l_min/ε) R (d!d)^R`. -/
theorem s1_lemma1_core (hd : 2 ≤ d) : ∃ (C₁ C₃ Cv Cζ lmin : ℝ), 0 < lmin ∧
    ∀ (R : ℕ), 1 ≤ R → ∀ (M : ℕ) (ε lam : ℝ), 0 < ε → 0 < lam →
      ∀ (N : ℕ) (T : DeletionTree d N) (t0 : ℕ) (w0 : Word d t0), T.live w0 → ∀ k : ℕ,
        condE (pairMaxFrom T.liveP t0
          (fun t w s => stepProd T.wFac t w s - stepProd (T.lFac R M) t w s)) k t0 w0 ≤
        3 * ε * C₁ + C₃ / Real.sqrt lam + lam * (Cv / Real.sqrt R / ε ^ 2) +
          lam * (|Cζ| / Real.sqrt ((M : ℝ) + 1) / lmin / ε) *
            (R * ((d.factorial * d : ℕ) : ℝ) ^ R) := by
  classical
  obtain ⟨C₁w, _, hmeanw⟩ := angular_mean_deficit hd
  obtain ⟨Vw, hVw⟩ := angW_var_unif hd
  obtain ⟨Cm1, hCm1⟩ := two_endpoint_moment hd C₁w Vw 1 one_pos (by norm_num)
  obtain ⟨Cm3, hCm3⟩ := two_endpoint_moment hd C₁w Vw (3 / 2) (by norm_num) (by norm_num)
  obtain ⟨Cv, hCv⟩ := angW_var_far hd
  obtain ⟨Cζ, hCζ⟩ := lW_close hd
  obtain ⟨lmin, hlmin, hlow⟩ := s1_lW_lower hd
  refine ⟨Cm1, Cm3, Cv, Cζ, lmin, hlmin, ?_⟩
  intro R hR1 M ε lam hε hlam N T t0 w0 hw0 k
  have hsMpos : 0 < Real.sqrt ((M : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  set ζ : ℝ := |Cζ| / Real.sqrt ((M : ℝ) + 1) with hζdef
  have hζ0 : 0 ≤ ζ := by positivity
  set κ : ℝ := ζ / lmin with hκdef
  have hκ0 : 0 ≤ κ := by positivity
  have hclose : ∀ (t : ℕ) (w : Word d t), T.live w → T.Close R w → ∀ ℓ,
      |T.lW R M w ℓ - T.angW w ℓ| ≤ ζ := fun t w hw hc ℓ =>
    le_trans (hCζ R M N T t w hw hc ℓ) (div_le_div_of_nonneg_right (le_abs_self Cζ) hsMpos.le)
  set Mt := s1Mart T.liveP t0 (s1ξ T R) with hMt
  set S := s1Mart T.liveP t0 (fun t w _ => T.closeInd R t w) with hS
  set RM := liveMaxFrom (fun _ _ => True) t0 (fun t w => Mt t w ^ 2) with hRM
  set I : Fn d := fun t w => if ε ^ 2 ≤ RM t w then 1 else 0 with hI
  have hI0 : ∀ t (w : Word d t), 0 ≤ I t w := fun t w => by simp only [hI]; split_ifs <;> norm_num
  have hci0 : ∀ t (w : Word d t), 0 ≤ T.closeInd R t w := fun t w => by
    simp only [DeletionTree.closeInd]; split_ifs <;> norm_num
  have hSmono : ∀ t (w : Word d t) ℓ, S t w ≤ S (t + 1) (ext w ℓ) := by
    intro t w ℓ
    simp only [hS, s1Mart_succ]
    have := hci0 t w
    split_ifs <;> linarith
  have hS0 : ∀ t (w : Word d t), 0 ≤ S t w := by
    intro t
    induction t with
    | zero => intro w; simp [hS, s1Mart]
    | succ t ih =>
      intro w
      have := hSmono t (Fin.tail w) (w 0)
      rw [s1_ext_self] at this
      exact le_trans (ih _) this
  have hImono : ∀ t (w : Word d t) ℓ, I t w ≤ I (t + 1) (ext w ℓ) := by
    intro t w ℓ
    simp only [hI]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (le_trans h1 (s1_lmf_le_succ _ t0 _ w ℓ)) h2
    · norm_num
    · exact le_rfl
  have hWnn : ∀ t (w : Word d t) s, 0 ≤ stepProd T.wFac t w s :=
    s1_stepProd_nonneg (fun t w ℓ => T.am_angW_nonneg w ℓ)
  have hLnn : ∀ t (w : Word d t) s, 0 ≤ stepProd (T.lFac R M) t w s :=
    s1_stepProd_nonneg (fun t w ℓ => by
      show 0 ≤ T.lW R M w ℓ
      unfold DeletionTree.lW; split_ifs <;> positivity)
  have hsl := Real.sqrt_pos.2 hlam
  -- the per-time bound on the end maximum
  have hend : ∀ t, t0 ≤ t → ∀ w : Word d t, T.liveP t w →
      endMaxFrom t0 (fun t w s => stepProd T.wFac t w s - stepProd (T.lFac R M) t w s) t w ≤
        (3 * ε * endMaxFrom t0 (fun t w s => stepProd T.wFac t w s) t w +
          (1 / Real.sqrt lam) * endMaxFrom t0
            (fun t w s => stepProd T.wFac t w s ^ ((3 : ℝ) / 2)) t w) +
        (lam * I t w + lam * (κ / ε) * S t w) := by
    intro t ht w hw
    have hB0 : 0 ≤ (3 * ε * endMaxFrom t0 (fun t w s => stepProd T.wFac t w s) t w +
        (1 / Real.sqrt lam) * endMaxFrom t0
          (fun t w s => stepProd T.wFac t w s ^ ((3 : ℝ) / 2)) t w) +
        (lam * I t w + lam * (κ / ε) * S t w) := by
      have := s1_emf_nonneg t0 (fun t w s => stepProd T.wFac t w s) t w
      have := s1_emf_nonneg t0 (fun t w s => stepProd T.wFac t w s ^ ((3 : ℝ) / 2)) t w
      have := hI0 t w; have := hS0 t w
      positivity
    refine s1_emf_le t0 _ w hB0 (fun s hs1 hs2 => ?_)
    obtain ⟨m, hm2, hWL⟩ := s1_path_ratio hd T R M hlmin hζ0 (hlow R M N T) hclose t0 t ht w hw s
      hs1 hs2
    have hcur : Mt t w ^ 2 ≤ RM t w :=
      s1_le_lmf (fun _ _ => True) t0 (fun t w => Mt t w ^ 2) w ht trivial
    have hp := s1_pair_scalar (hWnn t w s) (hLnn t w s) hWL hcur hm2 hε hlam hκ0 (hS0 t w)
    have e1 := s1_le_emf t0 (fun t w s => stepProd T.wFac t w s) w hs1 hs2
    have e3 := s1_le_emf t0 (fun t w s => stepProd T.wFac t w s ^ ((3 : ℝ) / 2)) w hs1 hs2
    have e4 : stepProd T.wFac t w s ^ ((3 : ℝ) / 2) / Real.sqrt lam ≤
        (1 / Real.sqrt lam) * endMaxFrom t0
          (fun t w s => stepProd T.wFac t w s ^ ((3 : ℝ) / 2)) t w := by
      rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right e3 hsl.le
    have e5 : 3 * ε * stepProd T.wFac t w s ≤
        3 * ε * endMaxFrom t0 (fun t w s => stepProd T.wFac t w s) t w :=
      mul_le_mul_of_nonneg_left e1 (by positivity)
    have e6 : lam * ((if ε ^ 2 ≤ RM t w then 1 else 0) + κ / ε * S t w) =
        lam * I t w + lam * (κ / ε) * S t w := by simp only [hI]; ring
    linarith
  -- the pointwise bound on the pair maximum
  have hpw : ∀ t (w : Word d t), pairMaxFrom T.liveP t0
      (fun t w s => stepProd T.wFac t w s - stepProd (T.lFac R M) t w s) t w ≤
        3 * ε * pairMaxFrom T.liveP t0 (fun t w s => stepProd T.wFac t w s) t w +
        (1 / Real.sqrt lam) * pairMaxFrom T.liveP t0
          (fun t w s => stepProd T.wFac t w s ^ ((3 : ℝ) / 2)) t w +
        lam * I t w + lam * (κ / ε) * S t w := by
    intro t w
    unfold pairMaxFrom
    refine le_trans (s1_lmf_mono T.liveP t0 hend t w) ?_
    refine le_trans (s1_lmf_add _ _ _ _ t w) ?_
    have hA := s1_lmf_add T.liveP t0
      (fun t w => 3 * ε * endMaxFrom t0 (fun t w s => stepProd T.wFac t w s) t w)
      (fun t w => (1 / Real.sqrt lam) * endMaxFrom t0
        (fun t w s => stepProd T.wFac t w s ^ ((3 : ℝ) / 2)) t w) t w
    have hB := s1_lmf_add T.liveP t0 (fun t w => lam * I t w)
      (fun t w => lam * (κ / ε) * S t w) t w
    rw [s1_lmf_smul _ _ _ (by positivity), s1_lmf_smul _ _ _ (by positivity)] at hA
    rw [s1_lmf_smul _ _ _ hlam.le, s1_lmf_smul _ _ _ (by positivity)] at hB
    have hI1 := mul_le_mul_of_nonneg_left (s1_lmf_le_self T.liveP t0 hImono hI0 t w) hlam.le
    have hS1 := mul_le_mul_of_nonneg_left (s1_lmf_le_self T.liveP t0 hSmono hS0 t w)
      (by positivity : (0 : ℝ) ≤ lam * (κ / ε))
    linarith
  -- expectations
  have hcE := s1_condE_mono t0 (fun t _ w => hpw t w) k t0 w0 le_rfl
  rw [s1_condE_add, s1_condE_add, s1_condE_add, s1_condE_smul, s1_condE_smul, s1_condE_smul,
    s1_condE_smul] at hcE
  have hwfail : ∀ t (w : Word d t) ℓ, T.live w → ¬ T.live (ext w ℓ) → T.wFac t w ℓ = 0 := by
    intro t w ℓ _ hl
    show T.angW w ℓ = 0
    unfold DeletionTree.angW; rw [if_neg hl]
  have hm1 := hCm1 N T T.wFac (fun t w ℓ => T.am_angW_nonneg w ℓ) hwfail
    (fun t w hw => am_avgL_sq_le_one hd N T t w hw) (fun t w hw => hmeanw N T t w hw) (hVw N T)
    t0 w0 hw0 k
  have e1 : (fun t w s => stepProd T.wFac t w s ^ (1 : ℝ)) = fun t w s => stepProd T.wFac t w s := by
    funext t w s; rw [Real.rpow_one]
  rw [e1] at hm1
  have hm3 := hCm3 N T T.wFac (fun t w ℓ => T.am_angW_nonneg w ℓ) hwfail
    (fun t w hw => am_avgL_sq_le_one hd N T t w hw) (fun t w hw => hmeanw N T t w hw) (hVw N T)
    t0 w0 hw0 k
  have hξ : ∀ t, t0 ≤ t → ∀ w : Word d t, T.liveP t w → avgL (s1ξ T R t w) = 0 := by
    intro t _ w _
    by_cases hF : T.FullR R w
    · have e : s1ξ T R t w = fun ℓ => T.angW w ℓ - avgL (T.angW w) := by
        funext ℓ; simp only [s1ξ, if_pos hF]
      rw [e, am_avgL_sub, am_avgL_const hd]; ring
    · have e : s1ξ T R t w = fun _ => 0 := by funext ℓ; simp only [s1ξ, if_neg hF]
      rw [e, s1_avgL_zero]
  have hkol := s1_kolmogorov hd T.liveP (s1_live_closed T) (s1ξ T R) t0 hξ hε k w0
  have hξvar : ∀ t, 0 ≤ t → ∀ w : Word d t, T.liveP t w →
      avgL (fun ℓ => s1ξ T R t w ℓ ^ 2) ≤ T.onFull R (rowVar T.wFac) t w := by
    intro t _ w _
    by_cases hF : T.FullR R w
    · have e : (fun ℓ => s1ξ T R t w ℓ ^ 2) = fun ℓ => (T.angW w ℓ - avgL (T.angW w)) ^ 2 := by
        funext ℓ; simp only [s1ξ, if_pos hF]
      have e2 : T.onFull R (rowVar T.wFac) t w = rowVar T.wFac t w := by
        simp only [DeletionTree.onFull, if_pos hF]
      rw [e, e2, am_var_eq hd]; exact le_rfl
    · have e : (fun ℓ => s1ξ T R t w ℓ ^ 2) = fun _ => (0 : ℝ) := by
        funext ℓ; simp only [s1ξ, if_neg hF]; norm_num
      have e2 : T.onFull R (rowVar T.wFac) t w = 0 := by
        simp only [DeletionTree.onFull, if_neg hF]
      rw [e, e2, s1_avgL_zero]
  have hvar := le_trans (s1_remSum_mono T.liveP 0 hξvar k t0 w0 (Nat.zero_le _))
    (hCv R hR1 N T k t0 w0)
  have hIbd : condE I k t0 w0 ≤ Cv / Real.sqrt R / ε ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have : ε ^ 2 * condE I k t0 w0 ≤ Cv / Real.sqrt R := le_trans hkol hvar
    linarith
  have hSbd : condE S k t0 w0 ≤ R * ((d.factorial * d : ℕ) : ℝ) ^ R :=
    le_trans (s1_condE_Mart_le T.liveP (s1_live_closed T) hd t0 (T.closeInd R) k w0)
      (close_sum_le hd R N T k t0 w0)
  have t1 := mul_le_mul_of_nonneg_left hm1 (by positivity : (0 : ℝ) ≤ 3 * ε)
  have t3 := mul_le_mul_of_nonneg_left hm3 (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt lam)
  have t4 := mul_le_mul_of_nonneg_left hIbd hlam.le
  have t5 := mul_le_mul_of_nonneg_left hSbd (by positivity : (0 : ℝ) ≤ lam * (κ / ε))
  have e3 : 1 / Real.sqrt lam * Cm3 = Cm3 / Real.sqrt lam := by ring
  have e5 : lam * (κ / ε) = lam * (|Cζ| / Real.sqrt ((M : ℝ) + 1) / lmin / ε) := rfl
  rw [e3] at t3
  rw [e5] at t5
  linarith

/-- **SCALE-LEM1** (scale.md Lemma 1, eq. (2)): for every `η > 0`, first `R` and then `M` large,
`E[max_{t0 ≤ s ≤ t < T} (W_{s,t} - L_{s,t})_+ | P_{t0} = w0] ≤ η` from every live prefix `w0`. -/
theorem scale_lemma1 (hd : 2 ≤ d) : ∀ η : ℝ, 0 < η → ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ (N : ℕ) (T : DeletionTree d N) (t0 : ℕ) (w0 : Word d t0),
      T.live w0 → ∀ k : ℕ,
        condE (pairMaxFrom T.liveP t0
          (fun t w s => stepProd T.wFac t w s - stepProd (T.lFac R M) t w s)) k t0 w0 ≤ η := by
  intro η hη
  obtain ⟨Cm1, Cm3, Cv, Cζ, lmin, hlmin, hcore⟩ := s1_lemma1_core hd
  set C1 : ℝ := |Cm1| + 1 with hC1
  set C3 : ℝ := |Cm3| + 1 with hC3
  have hC1p : 0 < C1 := by positivity
  have hC3p : 0 < C3 := by positivity
  set ε : ℝ := η / (9 * C1) with hεdef
  have hε : 0 < ε := by positivity
  set lam : ℝ := (3 * C3 / η) ^ 2 with hlamdef
  have hlam : 0 < lam := by positivity
  have hslam : Real.sqrt lam = 3 * C3 / η := by
    rw [hlamdef, Real.sqrt_sq (by positivity)]
  set A : ℝ := 6 * lam * (|Cv| + 1) / (ε ^ 2 * η) with hAdef
  have hApos : 0 < A := by positivity
  refine ⟨⌈A ^ 2⌉₊ + 1, ?_⟩
  intro R hR
  have hR1 : 1 ≤ R := by omega
  have hsR : A ≤ Real.sqrt R := by
    rw [show A = Real.sqrt (A ^ 2) from (Real.sqrt_sq hApos.le).symm]
    apply Real.sqrt_le_sqrt
    have h1 : A ^ 2 ≤ (⌈A ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈A ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ R := by exact_mod_cast hR
    push_cast at h2
    linarith
  have hsRpos : 0 < Real.sqrt R := lt_of_lt_of_le hApos hsR
  have hK := am_card_pos hd
  set CR : ℝ := R * ((d.factorial * d : ℕ) : ℝ) ^ R with hCR
  have hCR0 : 0 ≤ CR := by positivity
  set B : ℝ := 6 * lam * |Cζ| * CR / (lmin * ε * η) with hBdef
  have hB0 : 0 ≤ B := by positivity
  refine ⟨⌈B ^ 2⌉₊, ?_⟩
  intro M hM N T t0 w0 hw0 k
  have hsM : B ≤ Real.sqrt ((M : ℝ) + 1) := by
    rw [show B = Real.sqrt (B ^ 2) from (Real.sqrt_sq hB0).symm]
    apply Real.sqrt_le_sqrt
    have h1 : B ^ 2 ≤ (⌈B ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈B ^ 2⌉₊ : ℕ) : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hsMpos : 0 < Real.sqrt ((M : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have h := hcore R hR1 M ε lam hε hlam N T t0 w0 hw0 k
  have t1 : 3 * ε * Cm1 ≤ η / 3 := by
    have h1 : 3 * ε * Cm1 ≤ 3 * ε * C1 :=
      mul_le_mul_of_nonneg_left (by rw [hC1]; linarith [le_abs_self Cm1]) (by positivity)
    have e : 3 * ε * C1 = η / 3 := by rw [hεdef]; field_simp; ring
    linarith
  have t3 : Cm3 / Real.sqrt lam ≤ η / 3 := by
    rw [hslam, div_le_iff₀ (by positivity)]
    have : Cm3 ≤ C3 := by rw [hC3]; linarith [le_abs_self Cm3]
    have e : η / 3 * (3 * C3 / η) = C3 := by field_simp
    linarith
  have t4 : lam * (Cv / Real.sqrt R / ε ^ 2) ≤ η / 6 := by
    have h1 : Cv / Real.sqrt R ≤ (|Cv| + 1) / A :=
      le_trans (div_le_div_of_nonneg_right (by linarith [le_abs_self Cv]) hsRpos.le)
        (div_le_div_of_nonneg_left (by positivity) hApos hsR)
    have h2 : lam * ((|Cv| + 1) / A / ε ^ 2) = η / 6 := by
      rw [hAdef]; field_simp
    have h3 : lam * (Cv / Real.sqrt R / ε ^ 2) ≤ lam * ((|Cv| + 1) / A / ε ^ 2) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 (by positivity)) hlam.le
    linarith
  have t5 : lam * (|Cζ| / Real.sqrt ((M : ℝ) + 1) / lmin / ε) * CR ≤ η / 6 := by
    have e : lam * (|Cζ| / Real.sqrt ((M : ℝ) + 1) / lmin / ε) * CR =
        B * (η / 6) / Real.sqrt ((M : ℝ) + 1) := by
      rw [hBdef]; field_simp
    rw [e, div_le_iff₀ hsMpos]
    have := mul_le_mul_of_nonneg_right hsM (by positivity : (0 : ℝ) ≤ η / 6)
    linarith
  linarith

end CritFPTAS
