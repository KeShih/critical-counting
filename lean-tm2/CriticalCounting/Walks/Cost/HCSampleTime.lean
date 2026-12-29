import CriticalCounting.Walks.Cost.HCSample

/-!
# Walks/Cost/HCSampleTime: the time of the whole sample construction `ν_t`

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.1
"Computing the sample" and §3.3 "Arithmetic":

> Construct a separate sample for each final depth `t`. Put `k = 4l`. … At step `s` all
> unconditional weights have denominator dividing `M d^s` … All calculations can use rationals.

## Main results (`L = |V|(d+1)`, `g = gU V d`, `PortInj P`, `0 < d`, `1 ≤ M`, `0 < J₀ ∈ ℕ`)

* `stepRowsM_time_le`: a step from depth `s` (`s + 1 ≤ t`) costs at most `tStep V d t k J₀ M`
  `= tAdv V d t M + 3(dML+1)²(g+2) + (2t+2) + (L(tCompress (dML) M (M d^t) (J₀ d^t)`
  `(2^{t+1} BMk V d t) (tGram V d t t k (size J₀ + 1)) + 1) + 1) + 2(L + 1)`;
* `runRowsM_time_le`: `s ≤ t` steps cost at most `s · tStep V d t k J₀ M`;
* `sampleKM_time_le`;
* **`sampleM_time_le`**: `(sampleM P s0 t l H M).time ≤ tSample V d t l H M`, together with
  **`sampleM_val`** (`HCSampleDefs.lean`): `(sampleM P s0 t l H M).val = sample P s0 t l H M`;
* `sample_out_grid`: every output weight lies on the grid `(M d^t, 1)` (size
  `≤ gsz (M d^t) 1 ≤ 2 size M + 2t size d + 2`), and the output has at most `M L` items
  (`length_sampleK_le`).

## Deviations

* The bound of each step is taken at the worst depth (`s + 1 ≤ t`, suffix length `r ≤ t`);
  this only enlarges it.
* `PortInj P` is assumed (weights `≤ 1`).
-/

namespace CriticalCounting.Walks.Cost

open CriticalCounting CriticalCounting.Ising.Cost TimeM Finset
open CriticalCounting.Walks.HardCore CriticalCounting.Walks.HardCore.Sample

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {d : ℕ}
variable (P : PortNumbering G d)

/-! ## Monotonicity of the Markov and Gram bounds in the depth -/

omit [DecidableEq V] in
theorem BMk_mono (hd : 0 < d) (a : Dart V d) {r r' : ℕ} (h : r ≤ r') : BMk V d r ≤ BMk V d r' := by
  unfold BMk
  have hL := one_le_nDart a
  have := Nat.pow_le_pow_right (Nat.mul_pos hL hd) h
  gcongr

omit [DecidableEq V] in
theorem SMk'_mono (hd : 0 < d) (a : Dart V d) {r r' : ℕ} (h : r ≤ r') :
    SMk' V d r ≤ SMk' V d r' :=
  gsz_mono (Nat.pow_le_pow_right hd h) (BMk_mono hd a h)

omit [DecidableEq V] in
theorem tMarkov_mono (hd : 0 < d) (a : Dart V d) {r r' : ℕ} (h : r ≤ r') :
    tMarkov V d r ≤ tMarkov V d r' := by
  unfold tMarkov
  have h1 := tMstep_mono V d (ℓ := nDart V d) le_rfl (SMk_mono hd a h)
  have h2 := SMk'_mono hd a h
  gcongr

omit [DecidableEq V] in
theorem tGram_mono (hd : 0 < d) (a : Dart V d) {s s' r r' k zJ : ℕ} (hs : s ≤ s') (hr : r ≤ r') :
    tGram V d s r k zJ ≤ tGram V d s' r' k zJ := by
  unfold tGram
  have h1 := cRun_mono V d hs
  have h2 := tMarkov_mono hd a hr
  have h3 := SMk'_mono hd a hr
  gcongr

/-! ## One step -/

/-- The cost of advancing the rows at depth `s`. -/
def tAdv (V : Type) [Fintype V] (d s M : ℕ) : ℕ :=
  nDart V d * (d * ((2 * d + 4) * gU V d + M * ((gsz (M * d ^ s) 1 + Nat.size d + 2) ^ 2 + s + 3) +
    2) + 2) + 1

omit [DecidableEq V] in
theorem tAdv_mono (hd : 0 < d) {s s' M : ℕ} (h : s ≤ s') : tAdv V d s M ≤ tAdv V d s' M := by
  unfold tAdv
  have := gsz_mono (Nat.mul_le_mul_left M (Nat.pow_le_pow_right hd h)) (le_refl 1)
  gcongr

/-- The time bound of one step of the sample construction (worst depth). -/
def tStep (V : Type) [Fintype V] (d t k J0 M : ℕ) : ℕ :=
  tAdv V d t M + 3 * (d * M * nDart V d + 1) ^ 2 * (gU V d + 2) + (2 * t + 2) +
    (nDart V d * (tCompress (d * M * nDart V d) M (M * d ^ t) (J0 * d ^ t)
      (2 ^ (t + 1) * BMk V d t) (tGram V d t t k (Nat.size J0 + 1)) + 1) + 1) +
    2 * (nDart V d + 1)

theorem stepRowsM_time_le (hP : PortInj P) (hd : 0 < d) (s0 : HState V d) (t k : ℕ) {J0 M : ℕ}
    (hJ : 0 < J0) (hM : 1 ≤ M) {s : ℕ} (hs : s + 1 ≤ t) :
    (stepRowsM P s0 t k J0 M (runRows P s0 t k J0 M s).1).time ≤ tStep V d t k J0 M := by
  classical
  set R := (runRows P s0 t k J0 M s).1 with hR
  have hRlen : R.length ≤ nDart V d := length_runRows_le P s0 t k J0 M s
  have hrow : ∀ aL ∈ R, aL.2.length ≤ M := length_row_le P s0 t k J0 hM s
  have hden := den_runRows P hd s0 t k J0 hM s
  have hw1 := weight_le_one P hP hd s0 t k J0 hM s
  have hgw : ∀ aL ∈ R, ∀ wc ∈ aL.2, OnGrid (M * d ^ s) 1 wc.2 := by
    intro aL haL wc hwc
    obtain ⟨n, hn⟩ := (hden aL haL).2 wc hwc
    refine ⟨n, by push_cast; exact hn, ?_⟩
    have := hw1 aL haL wc hwc
    rw [abs_of_pos this.1]; exact_mod_cast this.2
  have hMd : 0 < M * d ^ s := Nat.mul_pos hM (by positivity)
  simp only [stepRowsM, time_bind, advanceM_val, subN, time_charge, val_charge]
  -- advancing
  have hadv : (advRawM P R).time ≤ tAdv V d s M := by
    unfold advRawM tAdv
    have hslot : ∀ aL ∈ R, ∀ k : Fin d, (slotItemsM P aL k).time ≤
        (2 * d + 4) * gU V d + M * ((gsz (M * d ^ s) 1 + Nat.size d + 2) ^ 2 + s + 3) + 1 := by
      intro aL haL k
      simp only [slotItemsM, time_bind, nomCM_val]
      have h1 := nomCM_time_le P aL.1 k
      rcases nomC P aL.1 k with _ | b
      · simp only [time_charge]; omega
      · simp only
        have h2 := mapL_time_le_mem (fun wc : Item d s => (do
          let c ← divQ wc.2 d
          charge (b, ((Fin.snoc wc.1 k : Word d (s + 1)), c)) (s + 2) :
            TimeM (Dart V d × Item d (s + 1)))) aL.2
          (c := (gsz (M * d ^ s) 1 + Nat.size d + 2) ^ 2 + s + 2) (fun wc hwc => by
            simp only [time_bind, divQ, time_charge]
            have e1 := (hgw aL haL wc hwc).sizeQ_le hMd
            have e2 : (sizeQ wc.2 + sizeQ (d : ℚ) + 1) ^ 2 ≤
                (gsz (M * d ^ s) 1 + Nat.size d + 2) ^ 2 := by
              rw [sizeQ_natCast]; exact Nat.pow_le_pow_left (by omega) 2
            omega)
        have h3 := Nat.mul_le_mul_right ((gsz (M * d ^ s) 1 + Nat.size d + 2) ^ 2 + s + 3)
          (hrow aL haL)
        rw [show (gsz (M * d ^ s) 1 + Nat.size d + 2) ^ 2 + s + 2 + 1 =
          (gsz (M * d ^ s) 1 + Nat.size d + 2) ^ 2 + s + 3 by ring] at h2
        omega
    have hrowc : ∀ aL ∈ R, (flatMapL (slotItemsM P aL) (List.finRange d)).time ≤
        d * ((2 * d + 4) * gU V d + M * ((gsz (M * d ^ s) 1 + Nat.size d + 2) ^ 2 + s + 3) + 2) + 1 := by
      intro aL haL
      have := flatMapL_time_le (slotItemsM P aL) (hslot aL haL) (List.finRange d)
      rwa [List.length_finRange] at this
    rw [flatMapL_time]
    have := hc_sum_map_le_mul R _ hrowc
    have h4 := Nat.mul_le_mul_right
      (d * ((2 * d + 4) * gU V d + M * ((gsz (M * d ^ s) 1 + Nat.size d + 2) ^ 2 + s + 3) + 2) + 1)
      hRlen
    rw [Nat.mul_succ]
    omega
  have hadv' := hadv.trans (tAdv_mono hd (by omega : s ≤ t))
  have hflen : (advRaw P R).length ≤ d * M * nDart V d := by
    refine (length_advRaw_le P R).trans ?_
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (sum_lengths_le P s0 t k J0 hM s)
  have hgrp := groupKL_time_le (gU V d) (advRaw P R)
  have hgrp' : 3 * ((advRaw P R).length + 1) ^ 2 * (gU V d + 2) ≤
      3 * (d * M * nDart V d + 1) ^ 2 * (gU V d + 2) := by gcongr
  have hadvM : (advanceM P R).time ≤ tAdv V d t M + 3 * (d * M * nDart V d + 1) ^ 2 * (gU V d + 2) := by
    simp only [advanceM, time_bind, advRawM_val]
    omega
  -- the subtraction
  have hsub : sizeN t + sizeN (s + 1) + 1 ≤ 2 * t + 2 := by
    have := size_le_self t; have := size_le_self (s + 1); unfold sizeN at *; omega
  -- compressions
  have hAlen : (advance P R).length ≤ nDart V d := by
    unfold advance
    have := length_groupK_le_of_keys (l := advRaw P R) (univ : Finset (Dart V d))
      (fun p _ => mem_univ _)
    rwa [card_univ, card_dart] at this
  have hcomp : ∀ bL ∈ advance P R, (compressRowM M (gramCM P s0 k (J0 : ℚ) bL.1 (t - (s + 1)))
      bL.2).time ≤ tCompress (d * M * nDart V d) M (M * d ^ t) (J0 * d ^ t)
        (2 ^ (t + 1) * BMk V d t) (tGram V d t t k (Nat.size J0 + 1)) := by
    intro bL hbL
    have hc : ∀ wc ∈ bL.2, IsNat (wc.2 * ((M * d ^ (s + 1) : ℕ) : ℚ)) ∧ wc.2 ≤ 1 := by
      intro wc hwc
      obtain ⟨aL, haL, k', wc0, hwc0, -, he⟩ := mem_advRaw P (mem_groupK hbL wc hwc)
      simp only at he
      rw [he]
      obtain ⟨n, hn⟩ := (hden aL haL).2 wc0 hwc0
      have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
      refine ⟨⟨n, ?_⟩, ?_⟩
      · rw [← hn]; push_cast; rw [pow_succ]; field_simp
      · have h1 := hw1 aL haL wc0 hwc0
        have hd1 : (1 : ℚ) ≤ d := by exact_mod_cast hd
        simp only
        rw [div_le_one (by positivity)]
        linarith [h1.2]
    have h1 := compressRowM_time_le M (gramCM P s0 k (J0 : ℚ) bL.1 (t - (s + 1))) bL.2
      (D := M * d ^ (s + 1)) (ℓ := d * M * nDart V d) (DK := J0 * d ^ (t - (s + 1)))
      (BK := 2 ^ (s + 1 + 1) * BMk V d (t - (s + 1)))
      (cK := tGram V d (s + 1) (t - (s + 1)) k (sizeQ (J0 : ℚ)))
      (Nat.mul_pos hM (by positivity)) (herd_candidates_le P s0 t k J0 hM s bL hbL)
      (Nat.mul_pos hJ (by positivity)) (Nat.one_le_iff_ne_zero.mpr (by
        unfold BMk; have := one_le_nDart bL.1; positivity)) hc
      (fun a b => gramCM_time_le P hd s0 k (J0 : ℚ) bL.1 _ a b)
      (fun a b => by rw [gramCM_val]; exact gramC_grid P hd s0 k hJ bL.1 _ a b)
    refine h1.trans (tCompress_mono ?_ ?_ ?_ ?_)
    · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd hs)
    · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd (Nat.sub_le _ _))
    · exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega))
        (BMk_mono hd bL.1 (Nat.sub_le _ _))
    · rw [sizeQ_natCast]
      exact tGram_mono hd bL.1 hs (Nat.sub_le _ _)
  have hmap := mapL_time_le_mem (fun bL : Dart V d × List (Item d (s + 1)) => (do
      let c ← compressRowM M (gramCM P s0 k (J0 : ℚ) bL.1 (t - (s + 1))) bL.2
      pure (bL.1, c) : TimeM (Dart V d × (List (Item d (s + 1)) × Bool)))) (advance P R)
    (c := tCompress (d * M * nDart V d) M (M * d ^ t) (J0 * d ^ t)
        (2 ^ (t + 1) * BMk V d t) (tGram V d t t k (Nat.size J0 + 1))) (fun bL hbL => by
      simp only [time_bind, time_pure, add_zero]; exact hcomp bL hbL)
  have hmap' := hmap.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hAlen) 1)
  -- the flag and the projection
  set C := (mapL (fun bL : Dart V d × List (Item d (s + 1)) => (do
      let c ← compressRowM M (gramCM P s0 k (J0 : ℚ) bL.1 (t - (s + 1))) bL.2
      pure (bL.1, c) : TimeM (Dart V d × (List (Item d (s + 1)) × Bool)))) (advance P R)).val
    with hC
  have hClen : C.length ≤ nDart V d := by rw [hC, mapL_val, List.length_map]; exact hAlen
  have hall := allL_time_le (fun x : Dart V d × (List (Item d (s + 1)) × Bool) =>
    (pure x.2.2 : TimeM Bool)) (c := 0) (fun _ => le_rfl) C
  have hproj := hc_mapL_time_le (fun x : Dart V d × (List (Item d (s + 1)) × Bool) =>
    (pure (x.1, x.2.1) : TimeM (Dart V d × List (Item d (s + 1))))) (c := 0) (fun _ => le_rfl) C
  simp only [time_pure, add_zero]
  unfold tStep
  have e1 : C.length * (0 + 1) + 1 ≤ nDart V d + 1 := by omega
  omega

/-! ## All steps and the output -/

theorem runRowsM_time_le (hP : PortInj P) (hd : 0 < d) (s0 : HState V d) (t k : ℕ) {J0 M : ℕ}
    (hJ : 0 < J0) (hM : 1 ≤ M) :
    ∀ s, s ≤ t → (runRowsM P s0 t k J0 M s).time ≤ s * tStep V d t k J0 M
  | 0, _ => by simp [runRowsM]
  | s + 1, hs => by
    simp only [runRowsM, time_bind, runRowsM_val, time_pure, add_zero]
    have ih := runRowsM_time_le hP hd s0 t k hJ hM s (by omega)
    have h1 := stepRowsM_time_le P hP hd s0 t k hJ hM (s := s) hs
    rw [Nat.succ_mul]
    omega

theorem flatMapL_time_le_mem {α β : Type} (f : α → TimeM (List β)) {c : ℕ} (l : List α)
    (hc : ∀ a ∈ l, (f a).time ≤ c) : (flatMapL f l).time ≤ l.length * (c + 1) + 1 := by
  rw [flatMapL_time]
  have := hc_sum_map_le_mul l (fun a => (f a).time) hc
  rw [Nat.mul_succ]; omega

/-- The time bound of `sampleK`. -/
def tSampleK (V : Type) [Fintype V] (d t k J0 M : ℕ) : ℕ :=
  t * tStep V d t k J0 M + (nDart V d * (M * (cRun V d t + 1) + 2) + 1)

theorem sampleKM_time_le (hP : PortInj P) (hd : 0 < d) (s0 : HState V d) (t k : ℕ) {J0 M : ℕ}
    (hJ : 0 < J0) (hM : 1 ≤ M) :
    (sampleKM P s0 t k J0 M).time ≤ tSampleK V d t k J0 M := by
  classical
  simp only [sampleKM, time_bind, runRowsM_val, time_pure, add_zero]
  have h1 := runRowsM_time_le P hP hd s0 t k hJ hM t le_rfl
  have hRlen := length_runRows_le P s0 t k J0 M t
  have hrow := length_row_le P s0 t k J0 hM t
  unfold tSampleK
  refine Nat.add_le_add h1 ?_
  refine (flatMapL_time_le_mem _ (c := M * (cRun V d t + 1) + 1) _ ?_).trans ?_
  · intro bL hbL
    rw [filterL_time]
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
      (hc_sum_map_le_mul _ _ (c := cRun V d t) (fun wc _ => ?_)) _) _) ?_
    · simp only [time_bind, time_pure, add_zero]; exact runCM_time_le P s0 t wc.1
    · have h3 := Nat.mul_le_mul_right (cRun V d t) (hrow bL hbL)
      have h4 := hrow bL hbL
      rw [Nat.mul_succ]
      omega
  · have h5 : (runRows P s0 t k J0 M t).1.length * (M * (cRun V d t + 1) + 1 + 1) ≤
        nDart V d * (M * (cRun V d t + 1) + 2) := Nat.mul_le_mul hRlen (by omega)
    omega

/-- The time bound of the sample `ν_t`. -/
def tSample (V : Type) [Fintype V] (d t l H M : ℕ) : ℕ :=
  (3 + Nat.size l + 1) ^ 2 +
    ((H + 2) * (4 * (4 * H + 12) ^ 2) + (Nat.size (4 * l) + H + 3) + (d + 1) +
      (2 * d + 2 * H + 4) ^ 2) +
    (Nat.size (J0 d (4 * l) H) + 1) + tSampleK V d t (4 * l) (J0 d (4 * l) H) M

/-- **The time of the sample `ν_t`.** -/
theorem sampleM_time_le (hP : PortInj P) (hd : 0 < d) (s0 : HState V d) (t l H M : ℕ)
    (hM : 1 ≤ M) : (sampleM P s0 t l H M).time ≤ tSample V d t l H M := by
  simp only [sampleM, time_bind, mulN, time_charge, val_charge, J0M_val, castQ]
  have h1 := J0M_time_le d (4 * l) H
  have h2 := sampleKM_time_le P hP hd s0 t (4 * l) (J0_pos d (4 * l) H) hM
  have h3 : Nat.size 4 = 3 := by decide
  unfold tSample
  simp only [sizeN, h3] at *
  omega

/-- **Output sizes of the sample**: every output weight lies on the grid `(M d^t, 1)`. -/
theorem sample_out_grid (hP : PortInj P) (hd : 0 < d) (s0 : HState V d) {t l H M : ℕ}
    (hM : 1 ≤ M) : ∀ p ∈ (sample P s0 t l H M).1, OnGrid (M * d ^ t) 1 p.2 := by
  classical
  intro p hp
  obtain ⟨-, bL, hbL, hpb⟩ := mem_sampleK P hp
  obtain ⟨n, hn⟩ := (den_runRows P hd s0 t _ _ hM t bL hbL).2 p hpb
  have hw := weight_le_one P hP hd s0 t _ _ hM t bL hbL p hpb
  refine ⟨n, by push_cast; exact hn, ?_⟩
  rw [abs_of_pos hw.1]; exact_mod_cast hw.2

end CriticalCounting.Walks.Cost
