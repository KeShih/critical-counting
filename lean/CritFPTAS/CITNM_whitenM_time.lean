import CritFPTAS.CITNMDefs
import CriticalCounting.Walks.Cost.HCArith

/-!
# CN-M2 helper: time and entry sizes of the whitening mirror `whitenM` (`CITNMDefs.lean:288`)

For `S` with entries of size `≤ s` and `sizeQ ρ ≤ s`: `(whitenM m S ρ).time ≤ (m + s + 2)^C` and
every entry of the value has size `≤ (m + s + 2)^C`. From the K-LA bounds (`klakitFinal.lean`):
`ldlInv_bits`, `ldlInv_allQ`, `ldlQM_time_inv`, `invQM_time_le`, `invQ_bits`, `sqrtM_time_le`;
values `ldlQM_val`, `invQM_val`, `sqrtLoRelM_val` (`KLAMirror.lean`); `sizeQ_lowerSqrt_le`
(`Walks/Cost/HCArith.lean:96`), `tabF_time_le`, `readF_time_le`, `readM_time`.
Searches: no `whitenM_time`, `whitenArr` size bound in `CritFPTAS`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.CITNM.WT

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM CriticalCounting.Walks.Cost
open CriticalCounting.Walks.Solve (readM)
open CritFPTAS CritFPTAS.KLA CritFPTAS.CITNM

/-! ## Power bookkeeping (`T ≥ 2`) -/

theorem pw_add {T E a b : ℕ} (hT : 2 ≤ T) (ha : a ≤ T ^ E) (hb : b ≤ T ^ E) :
    a + b ≤ T ^ (E + 1) := by
  rw [pow_succ]; nlinarith

theorem pw_mono {T A B : ℕ} (hT : 2 ≤ T) (h : A ≤ B) : T ^ A ≤ T ^ B :=
  Nat.pow_le_pow_right (by omega) h

theorem pw_le {T A B a : ℕ} (hT : 2 ≤ T) (ha : a ≤ T ^ A) (h : A ≤ B) : a ≤ T ^ B :=
  ha.trans (pw_mono hT h)

theorem pw_mul {T A B a b : ℕ} (ha : a ≤ T ^ A) (hb : b ≤ T ^ B) : a * b ≤ T ^ (A + B) := by
  rw [pow_add]; exact Nat.mul_le_mul ha hb

theorem pw_pow {T A a : ℕ} (C : ℕ) (ha : a ≤ T ^ A) : a ^ C ≤ T ^ (A * C) := by
  rw [pow_mul]; exact Nat.pow_le_pow_left ha C

theorem pw_one {T : ℕ} : T ≤ T ^ 1 := (pow_one T).ge

/-- `sizeQ (1/x) ≤ sizeQ x + 2`. -/
theorem sizeQ_one_div_le (x : ℚ) : sizeQ (1 / x) ≤ sizeQ x + 2 := by
  have := sizeQ_div_le (1 : ℚ) x
  rw [sizeQ_one] at this; omega

/-- Size of the relative lower bracket. -/
theorem sizeQ_sqrtLoRel_le (x τ : ℚ) :
    sizeQ (sqrtLoRel x τ) ≤ 21 * (sizeQ x + sizeQ τ) + 50 := by
  unfold sqrtLoRel
  have h1 := sizeQ_lowerSqrt_le x (τ / 2 * x / (x + 1))
  have h2 := sizeQ_div_le (τ / 2 * x) (x + 1)
  have h3 := sizeQ_mul_le (τ / 2) x
  have h4 := sizeQ_div_le τ 2
  have h5 := sizeQ_add_le x 1
  have h6 : sizeQ (2 : ℚ) = 3 := by decide
  rw [sizeQ_one] at h5
  omega

/-- The bracket table of `whitenM` (verbatim from `CITNMDefs.lean:291`). -/
def dhM (m : ℕ) (D : Fin m → ℚ) (ρ : ℚ) : TimeM (Fin m → ℚ) :=
  tabF fun k : Fin m => do
    let Dk ← readF D k
    let pos ← ltQ 0 Dk
    if pos then do
      let iv ← divQ 1 Dk
      sqrtLoRelM iv ρ
    else pure 0

/-- The product table of `whitenM` (verbatim from `CITNMDefs.lean:298`). -/
def wTabM (m : ℕ) (Li : Matrix (Fin m) (Fin m) ℚ) (dh : Fin m → ℚ) :
    TimeM (Fin m → Fin m → ℚ) :=
  tabF fun k => tabF fun i => do
    let a ← readF dh k
    let b ← readM Li k i
    mulQ a b

theorem dhM_le (m : ℕ) (D : Fin m → ℚ) (ρ : ℚ) (R : ℕ) (hm : m ≤ R)
    (hD : ∀ k, sizeQ (D k) ≤ R) (hsq : ∀ k, (sqrtLoRelM (1 / D k) ρ).time ≤ R)
    (hdh : ∀ k, sizeQ (sqrtLoRel (1 / D k) ρ) ≤ R) :
    (dhM m D ρ).time ≤ m * (R + 1 + (R + 3) ^ 2 + ((R + 3) ^ 2 + R) + 1) + 1 ∧
    ∀ k, sizeQ ((dhM m D ρ).val k) ≤ R := by
  refine ⟨tabF_time_le _ fun k => ?_, fun k => ?_⟩
  · have hk := k.isLt
    have hr : (readF D k).time = k.val + 1 := rfl
    have hrv : (readF D k).val = D k := rfl
    have h1 : (ltQ 0 (D k)).time ≤ (R + 3) ^ 2 := by
      rw [ltQ_time, sizeQ_zero]; exact Nat.pow_le_pow_left (by have := hD k; omega) 2
    have h2 : (divQ 1 (D k)).time ≤ (R + 3) ^ 2 := by
      show (sizeQ 1 + sizeQ (D k) + 1) ^ 2 ≤ _
      rw [sizeQ_one]; exact Nat.pow_le_pow_left (by have := hD k; omega) 2
    have h3 := hsq k
    have hdv : (divQ 1 (D k)).val = 1 / D k := rfl
    simp only [time_bind, hr, hrv, ltQ_val]
    by_cases hp : (0 : ℚ) < D k
    · simp only [hp, decide_true, if_true, time_bind, hdv]; omega
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, time_pure]; omega
  · have hrv : (readF D k).val = D k := rfl
    have hdv : (divQ 1 (D k)).val = 1 / D k := rfl
    show sizeQ (((readF D k) >>= fun Dk => (ltQ 0 Dk) >>= fun pos =>
      if pos then (divQ 1 Dk >>= fun iv => sqrtLoRelM iv ρ) else pure 0).val) ≤ R
    simp only [val_bind, hrv, ltQ_val]
    by_cases hp : (0 : ℚ) < D k
    · simp only [hp, decide_true, if_true, val_bind, hdv, sqrtLoRelM_val]; exact hdh k
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, val_pure, sizeQ_zero]
      have := k.isLt; omega

theorem wTabM_le (m : ℕ) (Li : Matrix (Fin m) (Fin m) ℚ) (dh : Fin m → ℚ) (R : ℕ) (hm : m ≤ R)
    (hLi : ∀ k i, sizeQ (Li k i) ≤ R) (hdh : ∀ k, sizeQ (dh k) ≤ R) :
    (wTabM m Li dh).time ≤ m * (m * (R + (R + R + 2) + (R + R + 1) ^ 2 + 1) + 1 + 1) + 1 ∧
    ∀ k i, sizeQ ((wTabM m Li dh).val k i) ≤ R + R := by
  refine ⟨tabF_time_le _ fun k => tabF_time_le _ fun i => ?_, fun k i => ?_⟩
  · have hk := k.isLt
    have hi := i.isLt
    have hr : (readF dh k).time = k.val + 1 := rfl
    have hrv : (readF dh k).val = dh k := rfl
    have hm2 : (readM Li k i).time = k.val + i.val + 2 := rfl
    have hmv : (readM Li k i).val = Li k i := rfl
    have hq : (mulQ (dh k) (Li k i)).time ≤ (R + R + 1) ^ 2 := by
      show (sizeQ (dh k) + sizeQ (Li k i) + 1) ^ 2 ≤ _
      exact Nat.pow_le_pow_left (by have := hdh k; have := hLi k i; omega) 2
    simp only [time_bind, hr, hrv, hm2, hmv]
    omega
  · show sizeQ (dh k * Li k i) ≤ R + R
    exact (sizeQ_mul_le _ _).trans (Nat.add_le_add (hdh k) (hLi k i))

/-- `whitenM` in the `psd` branch is `invQM`, `dhM`, `wTabM`. -/
theorem whitenM_psd (m : ℕ) (S : Matrix (Fin m) (Fin m) ℚ) (ρ : ℚ)
    {L : Matrix (Fin m) (Fin m) ℚ} {D : Fin m → ℚ} (h : ldlQ m S = .psd L D) :
    (whitenM m S ρ).time = (ldlQM m S).time + ((invQM m L).time + ((dhM m D ρ).time +
      (wTabM m (invQ m L) (dhM m D ρ).val).time)) ∧
    (whitenM m S ρ).val = (wTabM m (invQ m L) (dhM m D ρ).val).val := by
  have hv : (ldlQM m S).val = .psd L D := by rw [ldlQM_val, h]
  unfold whitenM
  simp only [time_bind, val_bind, hv]
  rw [invQM_val]
  exact ⟨rfl, rfl⟩

/-- The polynomial collecting the `psd` branch. -/
theorem psd_poly (R m : ℕ) (hR : 2 ≤ R) (hm : m ≤ R) :
    R + (R + ((m * (R + 1 + (R + 3) ^ 2 + ((R + 3) ^ 2 + R) + 1) + 1) +
      (m * (m * (R + (R + R + 2) + (R + R + 1) ^ 2 + 1) + 1 + 1) + 1))) ≤ R ^ 10 := by
  have a1 : (R + 3) ^ 2 ≤ 9 * R ^ 2 := by nlinarith
  have a2 : (R + R + 1) ^ 2 ≤ 9 * R ^ 2 := by nlinarith
  have c1 : R + 1 + (R + 3) ^ 2 + ((R + 3) ^ 2 + R) + 1 ≤ 21 * R ^ 2 := by nlinarith
  have c2 : R + (R + R + 2) + (R + R + 1) ^ 2 + 1 ≤ 13 * R ^ 2 := by nlinarith
  have b1 : m * (R + 1 + (R + 3) ^ 2 + ((R + 3) ^ 2 + R) + 1) ≤ R * (21 * R ^ 2) :=
    Nat.mul_le_mul hm c1
  have b2 : m * (R + (R + R + 2) + (R + R + 1) ^ 2 + 1) ≤ R * (13 * R ^ 2) :=
    Nat.mul_le_mul hm c2
  have b3 : m * (m * (R + (R + R + 2) + (R + R + 1) ^ 2 + 1) + 1 + 1) ≤
      R * (R * (13 * R ^ 2) + 2) := Nat.mul_le_mul hm (by omega)
  have h6 : 64 ≤ R ^ 6 := by
    calc 64 = 2 ^ 6 := by norm_num
      _ ≤ R ^ 6 := Nat.pow_le_pow_left hR 6
  have hR4 : 1 ≤ R ^ 4 := Nat.one_le_pow _ _ (by omega)
  have e1 : R ≤ R ^ 4 := by
    calc R = R ^ 1 := (pow_one R).symm
      _ ≤ R ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have e3 : R * (21 * R ^ 2) ≤ 21 * R ^ 4 := by
    have : R ^ 3 ≤ R ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have e4 : R * (R * (13 * R ^ 2) + 2) ≤ 15 * R ^ 4 := by
    have : R ≤ R ^ 4 := e1
    nlinarith
  calc _ ≤ 40 * R ^ 4 := by omega
    _ ≤ R ^ 6 * R ^ 4 := Nat.mul_le_mul_right _ (by omega)
    _ = R ^ 10 := by rw [← pow_add]

/-- **Time and entry sizes of `whitenM`.** -/
theorem whitenM_time_le : ∃ C : ℕ, ∀ (m s : ℕ) (S : Matrix (Fin m) (Fin m) ℚ) (ρ : ℚ),
    (∀ i j, sizeQ (S i j) ≤ s) → sizeQ ρ ≤ s →
      (whitenM m S ρ).time ≤ (m + s + 2) ^ C ∧
      ∀ k i, sizeQ ((whitenM m S ρ).val k i) ≤ (m + s + 2) ^ C := by
  obtain ⟨C0, hInv⟩ := ldlInv_bits
  obtain ⟨C1, hLT⟩ := ldlQM_time_inv
  obtain ⟨C2, hIT⟩ := invQM_time_le
  obtain ⟨C3, hIB⟩ := invQ_bits
  obtain ⟨C4, hSq⟩ := sqrtM_time_le
  set A := C0 + 2 with hA
  set E0 := A * (C1 + C2 + C3) + (A + 2) * C4 + A + 8 with hE0
  refine ⟨E0 * 10, ?_⟩
  intro m s S ρ hS hρ
  set T := m + s + 2 with hT
  have hT2 : 2 ≤ T := by omega
  set R := T ^ E0 with hRdef
  have hRle : ∀ {X : ℕ}, X ≤ E0 → T ^ X ≤ R := fun h => pw_mono hT2 h
  have hTR : T ≤ R := (pow_one T).ge.trans (hRle (by omega))
  have hR2 : 2 ≤ R := hT2.trans hTR
  have hmR : m ≤ R := (by omega : m ≤ T).trans hTR
  have hfin : R ^ 10 = T ^ (E0 * 10) := by rw [hRdef, ← pow_mul]
  set σ := T ^ (C0 + 1) with hσ
  have hTσ : T ≤ σ := (pow_one T).ge.trans (pw_mono hT2 (by omega))
  have hLI : LDLInv σ m S := (hInv m s S hS).mono (pw_mono hT2 (by omega))
  have hZ : m + σ + 2 ≤ T ^ A := by
    calc m + σ + 2 ≤ σ + σ := by omega
      _ ≤ T ^ (C0 + 1 + 1) := pw_add hT2 le_rfl le_rfl
      _ = T ^ A := by rw [hA]
  have hldl : (ldlQM m S).time ≤ R :=
    ((hLT m σ S hLI).trans (pw_pow C1 hZ)).trans (hRle (by rw [hE0]; nlinarith))
  have hall := ldlInv_allQ hLI
  cases hres : ldlQ m S with
  | neg x =>
    have hv : (ldlQM m S).val = .neg x := by rw [ldlQM_val, hres]
    have hz : ∀ _k : Fin m, (tabF (fun _ : Fin m => (pure 0 : TimeM ℚ))).time ≤ m + 1 := by
      intro _
      have := tabF_time_le (fun _ : Fin m => (pure 0 : TimeM ℚ)) (c := 0) (fun _ => le_rfl)
      omega
    have htab := tabF_time_le (fun _ : Fin m => tabF (fun _ : Fin m => (pure 0 : TimeM ℚ)))
      (c := m + 1) hz
    have hp := psd_poly R m hR2 hmR
    unfold whitenM
    simp only [time_bind, val_bind, hv]
    refine ⟨?_, fun k i => ?_⟩
    · rw [← hfin]
      have : m * (m + 1 + 1) ≤ m * (m * (R + (R + R + 2) + (R + R + 1) ^ 2 + 1) + 1 + 1) :=
        Nat.mul_le_mul_left _ (by nlinarith)
      omega
    · simp only [tabF_val, val_pure, sizeQ_zero]
      rw [← hfin]; exact Nat.one_le_pow _ _ (by omega)
  | psd L D =>
    rw [hres] at hall
    obtain ⟨hLs, hDs⟩ := hall
    have hinv : (invQM m L).time ≤ R :=
      ((hIT m σ L (fun i j => hLs i j)).trans (pw_pow C2 hZ)).trans
        (hRle (by rw [hE0]; nlinarith))
    have hLi : ∀ k i, sizeQ (invQ m L k i) ≤ R := fun k i =>
      ((hIB m σ L (fun i j => hLs i j) k i).trans (pw_pow C3 hZ)).trans
        (hRle (by rw [hE0]; nlinarith))
    have hDA : ∀ k, sizeQ (D k) ≤ T ^ A := fun k => (hDs k).trans (by omega)
    have h2A : 2 ≤ T ^ A := hT2.trans ((pow_one T).ge.trans (pw_mono hT2 (by omega)))
    have hiv : ∀ k, sizeQ (1 / D k) ≤ T ^ (A + 1) := fun k =>
      (sizeQ_one_div_le (D k)).trans ((Nat.add_le_add (hDA k) h2A).trans
        (pw_add hT2 le_rfl le_rfl))
    have hρT : sizeQ ρ ≤ T ^ (A + 1) := hρ.trans ((by omega : s ≤ T).trans
      ((pow_one T).ge.trans (pw_mono hT2 (by omega))))
    have hsq : ∀ k, (sqrtLoRelM (1 / D k) ρ).time ≤ R := by
      intro k
      have h := (hSq (T ^ (A + 1)) (1 / D k) ρ (hiv k) hρT).2
      have h2 : T ^ (A + 1) + 2 ≤ T ^ (A + 2) := by
        have : 2 ≤ T ^ (A + 1) := hT2.trans ((pow_one T).ge.trans (pw_mono hT2 (by omega)))
        exact (Nat.add_le_add_left this _).trans (pw_add hT2 le_rfl le_rfl)
      exact (h.trans (pw_pow C4 h2)).trans (hRle (by rw [hE0]; nlinarith))
    have hdhs : ∀ k, sizeQ (sqrtLoRel (1 / D k) ρ) ≤ R := by
      intro k
      have h := sizeQ_sqrtLoRel_le (1 / D k) ρ
      have h1 : sizeQ (1 / D k) + sizeQ ρ ≤ T ^ (A + 2) := pw_add hT2 (hiv k) hρT
      have h5 : 32 ≤ T ^ 5 := by
        calc 32 = 2 ^ 5 := by norm_num
          _ ≤ T ^ 5 := Nat.pow_le_pow_left hT2 5
      have h2 : 21 * (sizeQ (1 / D k) + sizeQ ρ) ≤ T ^ (A + 7) := by
        calc 21 * (sizeQ (1 / D k) + sizeQ ρ) ≤ T ^ 5 * T ^ (A + 2) :=
              Nat.mul_le_mul (by omega) h1
          _ = T ^ (A + 7) := by rw [← pow_add]; ring_nf
      have h3 : 50 ≤ T ^ (A + 7) := (by omega : 50 ≤ T ^ 5 * 2).trans
        (by rw [show A + 7 = 5 + (A + 2) by omega, pow_add]
            exact Nat.mul_le_mul_left _ (hT2.trans ((pow_one T).ge.trans
              (pw_mono hT2 (by omega)))))
      exact (h.trans (pw_add hT2 h2 h3)).trans (hRle (by rw [hE0]; omega))
    have hDs' : ∀ k, sizeQ (D k) ≤ R := fun k => (hDA k).trans (hRle (by omega))
    obtain ⟨hdT, hdS⟩ := dhM_le m D ρ R hmR hDs' hsq hdhs
    obtain ⟨hwT, hwS⟩ := wTabM_le m (invQ m L) (dhM m D ρ).val R hmR hLi hdS
    obtain ⟨ht, hv⟩ := whitenM_psd m S ρ hres
    rw [ht, hv]
    refine ⟨?_, fun k i => ?_⟩
    · rw [← hfin]
      have hp := psd_poly R m hR2 hmR
      omega
    · rw [← hfin]
      refine (hwS k i).trans ?_
      have : R + R ≤ R ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul_left R hR2 |>.trans' (by omega)
      exact this.trans (Nat.pow_le_pow_right (by omega) (by omega))

end CritFPTAS.CITNM.WT
