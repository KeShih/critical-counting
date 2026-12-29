import CritFPTAS.klakitDefsLA

/-!
# klakit node `ldlQM_time_inv` (time of the `ldlQ` mirror under the size invariant)

Frozen statement: `KLANodes.lean` (`CritFPTAS.KLA.ldlQM_time_inv`, v0 statement unchanged); design
report `formalization/reports/KLA-design.md` §12.5–§12.6 (node 1).  `may_assume`: none.

Source: "Mirrors for all of them", COMPUTABLE-SIMPLIFIED §3 Step 2, and the TimeM bit model "every
rational operation is charged `(sizeQ a + sizeQ b + 1)²`".

## Proof

The analogue of the previous project's `Walks.Solve.solveM_time_le`: induction on `n` with a fixed
budget variable `Y ≥ n + σ + 2` (`ldlQM_time_inv_aux`).  At each level the branch of the mirror is
found with the value lemmas exactly as in `ldlQM_val` (`readM_val`, `ltQ_val`, `isZeroQ_val`,
`findL_val`, `rowNzM_val`, `multM_val`, `schurM_val`, `subM_val`, `ldlQM_val`), and every piece
is bounded by a constant times `Y⁴`:

* reused piece bounds of `Walks/SolveCost.lean`: `subM_time`, `multM_time`, `schurM_time`,
  `dotM_time`, `consM_time`, `tabM_time_le` (all with `hA` = the entry conjunct of `LDLInv`);
  `findL_time_le` of `Walks/Cost/HCBase.lean`; `readM_time`, `isZeroQ_time` of `KLAPrimTime`;
* new piece bounds (this file): `zeroVecM` (`≤ n + 1`), `consLM` (`≤ 15 Y⁴`), the zero-pivot search
  `findL (rowNzM S)` (`≤ 7 Y⁴`), `zeroWitM` (`≤ 500 Y⁴`; a constant number of
  `addQ`/`divQ`/`subQ` on sizes `O(σ)`, by `sizeQ_add_le`, `sizeQ_div_le`, `sizeQ_sub_le`);
* the negative-direction lift: `dotM_time` takes `hx` = the `AllQ` conjunct of
  `LDLInv σ n (schur S)` (`ldlInv_allQ`) and `hs` = the suffix-sum conjunct; the final
  `subQ`/`divQ` act on sizes `≤ σ` (the full suffix sum is `j = 0`) and `≤ 2σ + 3`.

Each level costs at most `1024 · Y⁴`, so `time ≤ n · 1024 · Y⁴ ≤ Y¹⁵` at `Y = n + σ + 2`
(`1024 = 2¹⁰ ≤ Y¹⁰`): the constant is `C = 15`.

Every helper is prefixed `ldlQM_time_inv_`.  No `sorry`; axioms standard.
-/

namespace CritFPTAS.KLA.N

open Matrix Finset
open CriticalCounting.Ising.Cost
open CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Solve (schur readM readV isZeroQ tabM multM schurM subM consM dotM
  readM_val readV_val isZeroQ_val tabM_val multM_val schurM_val subM_val consM_val dotM_val
  tabM_time_le multM_time schurM_time subM_time consM_time dotM_time)
open CriticalCounting.Walks.Cost (findL findL_val findL_time_le)

/-! ## Arithmetic in the budget variable `Y` -/

theorem ldlQM_time_inv_pow4 {Y : ℕ} (hY : 1 ≤ Y) :
    1 ≤ Y ^ 4 ∧ Y ≤ Y ^ 4 ∧ Y ^ 2 ≤ Y ^ 4 ∧ Y ^ 3 ≤ Y ^ 4 :=
  ⟨Nat.one_le_pow _ _ hY, by simpa using Nat.pow_le_pow_right hY (show 1 ≤ 4 by norm_num),
    Nat.pow_le_pow_right hY (by norm_num), Nat.pow_le_pow_right hY (by norm_num)⟩

theorem ldlQM_time_inv_sq {a c Y : ℕ} (hY : 1 ≤ Y) (h : a ≤ c * Y) : a ^ 2 ≤ c * c * Y ^ 4 :=
  calc a ^ 2 ≤ (c * Y) ^ 2 := Nat.pow_le_pow_left h 2
    _ = c * c * Y ^ 2 := by ring
    _ ≤ c * c * Y ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hY (by norm_num))

/-! ## Piece bounds -/

theorem ldlQM_time_inv_zeroVecM (n : ℕ) : (zeroVecM n).time ≤ n + 1 := by
  have h := tabM_time_le n (fun _ => (pure 0 : TimeM ℚ)) 0 0 (fun _ => le_refl _)
  unfold zeroVecM
  omega

theorem ldlQM_time_inv_consM {n Y : ℕ} (x₀ : ℚ) (x' : Fin n → ℚ) (hn : n + 1 ≤ Y) :
    (consM x₀ x').time ≤ 3 * Y ^ 4 := by
  have h := consM_time x₀ x'
  obtain ⟨f1, f2, f3, f4⟩ := ldlQM_time_inv_pow4 (show 1 ≤ Y by omega)
  have h2 : (n + 1) * (n + 1) ≤ Y ^ 4 :=
    calc (n + 1) * (n + 1) ≤ Y * Y := Nat.mul_le_mul hn hn
      _ = Y ^ 2 := by ring
      _ ≤ Y ^ 4 := f3
  omega

theorem ldlQM_time_inv_consLM {n Y : ℕ} (m : Fin n → ℚ) (L : Matrix (Fin n) (Fin n) ℚ)
    (hn : n + 1 ≤ Y) : (consLM m L).time ≤ 15 * Y ^ 4 := by
  have hY1 : 1 ≤ Y := by omega
  have hn' : n ≤ Y := by omega
  obtain ⟨f1, f2, f3, f4⟩ := ldlQM_time_inv_pow4 hY1
  simp only [consLM, time_bind]
  have t1 := ldlQM_time_inv_zeroVecM n
  have t2 := ldlQM_time_inv_consM 1 (zeroVecM n).val hn
  have t3 : (tabM n (fun i => do
      let mi ← readV m i
      let Li ← readV L i
      consM mi Li) (fun _ => 0)).time ≤ 8 * Y ^ 4 := by
    have h := tabM_time_le n (fun i => do
      let mi ← readV m i
      let Li ← readV L i
      consM mi Li) (fun _ => 0) (2 * n + ((n + 1) * (n + 1) + (n + 1) + 1)) (fun i => by
        have a1 : (readV m i).time = i.val + 1 := rfl
        have a2 : (readV L i).time = i.val + 1 := rfl
        have a3 := consM_time (readV m i).val (readV L i).val
        have := i.isLt
        simp only [time_bind]
        omega)
    have h2 : n * (2 * n + ((n + 1) * (n + 1) + (n + 1) + 1)) + n + 1
        ≤ Y * (2 * Y + (Y * Y + Y + 1)) + Y + 1 := by gcongr
    have h3 : Y * (2 * Y + (Y * Y + Y + 1)) + Y + 1 ≤ 8 * Y ^ 4 := by nlinarith
    omega
  have t4 : (tabM (n + 1) (fun i => readV (Fin.cons (consM 1 (zeroVecM n).val).val
      (tabM n (fun i => do
        let mi ← readV m i
        let Li ← readV L i
        consM mi Li) (fun _ => 0)).val : Fin (n + 1) → Fin (n + 1) → ℚ) i)
      (fun _ => 0)).time ≤ 3 * Y ^ 4 := by
    have h := tabM_time_le (n + 1) (fun i => readV (Fin.cons (consM 1 (zeroVecM n).val).val
      (tabM n (fun i => do
        let mi ← readV m i
        let Li ← readV L i
        consM mi Li) (fun _ => 0)).val : Fin (n + 1) → Fin (n + 1) → ℚ) i)
      (fun _ => 0) (n + 1) (fun i => by simp only [readV_time]; have := i.isLt; omega)
    have h2 : (n + 1) * (n + 1) ≤ Y ^ 4 :=
      calc (n + 1) * (n + 1) ≤ Y * Y := Nat.mul_le_mul hn hn
        _ = Y ^ 2 := by ring
        _ ≤ Y ^ 4 := f3
    omega
  omega

theorem ldlQM_time_inv_findL {n σ Y : ℕ} (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ)
    (hA : ∀ i j, sizeQ (S i j) ≤ σ) (hn : n + 1 ≤ Y) (hs : σ + 2 ≤ Y) :
    (findL (rowNzM S) (List.finRange n)).time ≤ 7 * Y ^ 4 := by
  have hY1 : 1 ≤ Y := by omega
  have hn' : n ≤ Y := by omega
  obtain ⟨f1, f2, f3, f4⟩ := ldlQM_time_inv_pow4 hY1
  have hc : ∀ a, (rowNzM S a).time ≤ n + 2 + (σ + 2) ^ 2 := by
    intro a
    simp only [rowNzM, time_bind, readM_time, isZeroQ_time, time_pure, readM_val, sizeQ_zero,
      Fin.val_zero, Fin.val_succ]
    have h1 : (sizeQ (S 0 a.succ) + 1 + 1) ^ 2 ≤ (σ + 2) ^ 2 :=
      Nat.pow_le_pow_left (by have := hA 0 a.succ; omega) 2
    have := a.isLt
    omega
  have h := findL_time_le (rowNzM S) hc (List.finRange n)
  rw [List.length_finRange] at h
  have h2 : n * (n + 2 + (σ + 2) ^ 2 + 1) + 1 ≤ Y * (Y + 2 + Y ^ 2 + 1) + 1 := by gcongr
  have h3 : Y * (Y + 2 + Y ^ 2 + 1) + 1 ≤ 7 * Y ^ 4 := by nlinarith
  omega

theorem ldlQM_time_inv_eqTab {n Y : ℕ} (j : Fin n) (hn : n + 1 ≤ Y) :
    (tabM n (fun i : Fin n => (do
      let e ← eqN i.val j.val
      if e then pure 1 else pure 0 : TimeM ℚ)) 0).time ≤ 5 * Y ^ 4 := by
  have hY1 : 1 ≤ Y := by omega
  have hn' : n ≤ Y := by omega
  obtain ⟨f1, f2, f3, f4⟩ := ldlQM_time_inv_pow4 hY1
  have h := tabM_time_le n (fun i : Fin n => (do
      let e ← eqN i.val j.val
      if e then pure 1 else pure 0 : TimeM ℚ)) 0 (2 * n + 1) (fun i => by
        have h0 : ∀ b : Bool, (if b = true then (pure 1 : TimeM ℚ) else pure 0).time = 0 := by
          intro b; cases b <;> rfl
        simp only [time_bind, eqN_time, h0, sizeN]
        have := size_le_self i.val
        have := size_le_self j.val
        have := i.isLt
        have := j.isLt
        omega)
  have h2 : n * (2 * n + 1) + n + 1 ≤ Y * (2 * Y + 1) + Y + 1 := by gcongr
  have h3 : Y * (2 * Y + 1) + Y + 1 ≤ 5 * Y ^ 4 := by nlinarith
  omega

theorem ldlQM_time_inv_zeroWitM {n σ Y : ℕ} (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ)
    (j : Fin n) (hA : ∀ i j, sizeQ (S i j) ≤ σ) (hn : n + 1 ≤ Y) (hs : σ + 2 ≤ Y) :
    (zeroWitM S j).time ≤ 500 * Y ^ 4 := by
  have hY1 : 1 ≤ Y := by omega
  obtain ⟨f1, f2, f3, f4⟩ := ldlQM_time_inv_pow4 hY1
  have ha := hA 0 j.succ
  have hc := hA j.succ j.succ
  have haa : sizeQ (S 0 j.succ + S 0 j.succ) ≤ 4 * σ + 1 :=
    (sizeQ_add_le _ _).trans (by omega)
  have hq : sizeQ (S j.succ j.succ / (S 0 j.succ + S 0 j.succ)) ≤ 5 * σ + 1 :=
    (sizeQ_div_le _ _).trans (by omega)
  have hnq : sizeQ (0 - S j.succ j.succ / (S 0 j.succ + S 0 j.succ)) ≤ 10 * σ + 5 :=
    (sizeQ_sub_le _ _).trans (by rw [sizeQ_zero]; omega)
  have e1 : (sizeQ (S 0 j.succ) + sizeQ (S 0 j.succ) + 1) ^ 2 ≤ 11 * 11 * Y ^ 4 :=
    ldlQM_time_inv_sq hY1 (by omega)
  have e2 : (sizeQ (S j.succ j.succ) + sizeQ (S 0 j.succ + S 0 j.succ) + 1) ^ 2
      ≤ 11 * 11 * Y ^ 4 := ldlQM_time_inv_sq hY1 (by omega)
  have e3 : (sizeQ 0 + sizeQ (S j.succ j.succ / (S 0 j.succ + S 0 j.succ)) + 1) ^ 2
      ≤ 11 * 11 * Y ^ 4 := ldlQM_time_inv_sq hY1 (by rw [sizeQ_zero]; omega)
  have e4 : (sizeQ (0 - S j.succ j.succ / (S 0 j.succ + S 0 j.succ)) + sizeQ (S 0 j.succ) + 1) ^ 2
      ≤ 11 * 11 * Y ^ 4 := ldlQM_time_inv_sq hY1 (by omega)
  have t1 := ldlQM_time_inv_eqTab j hn
  simp only [zeroWitM, time_bind, readM_time, readM_val, addQ, divQ, subQ, time_charge,
    val_charge, Fin.val_zero, Fin.val_succ]
  have t2 := ldlQM_time_inv_consM ((0 - S j.succ j.succ / (S 0 j.succ + S 0 j.succ)) - S 0 j.succ)
    (tabM n (fun i : Fin n => (do
      let e ← eqN i.val j.val
      if e then pure 1 else pure 0 : TimeM ℚ)) 0).val hn
  have := j.isLt
  omega

theorem ldlQM_time_inv_subM {n Y : ℕ} (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ)
    (hn : n + 1 ≤ Y) : (subM S).time ≤ 8 * Y ^ 4 := by
  have hY1 : 1 ≤ Y := by omega
  have hn' : n ≤ Y := by omega
  obtain ⟨f1, f2, f3, f4⟩ := ldlQM_time_inv_pow4 hY1
  have h := subM_time S
  have h2 : n * (n * (2 * n + 2) + n + 1) + n + 1 ≤ Y * (Y * (2 * Y + 2) + Y + 1) + Y + 1 := by
    gcongr
  have h3 : Y * (Y * (2 * Y + 2) + Y + 1) + Y + 1 ≤ 8 * Y ^ 4 := by nlinarith
  omega

theorem ldlQM_time_inv_multM {n σ Y : ℕ} (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ)
    (hA : ∀ i j, sizeQ (S i j) ≤ σ) (hn : n + 1 ≤ Y) (hs : σ + 2 ≤ Y) :
    (multM S (S 0 0)).time ≤ 16 * Y ^ 4 := by
  have hY1 : 1 ≤ Y := by omega
  have hn' : n ≤ Y := by omega
  have hs' : σ ≤ Y := by omega
  obtain ⟨f1, f2, f3, f4⟩ := ldlQM_time_inv_pow4 hY1
  have h := multM_time S hA
  have h2 : n * (n + 2 + (2 * σ + 1) ^ 2) + n + 1 ≤ Y * (Y + 2 + (2 * Y + 1) ^ 2) + Y + 1 := by
    gcongr
  have h3 : Y * (Y + 2 + (2 * Y + 1) ^ 2) + Y + 1 ≤ 16 * Y ^ 4 := by nlinarith
  omega

theorem ldlQM_time_inv_schurM {n σ Y : ℕ} (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ)
    (hA : ∀ i j, sizeQ (S i j) ≤ σ) (hn : n + 1 ≤ Y) (hs : σ + 2 ≤ Y) :
    (schurM S (fun i => S i.succ 0 / S 0 0)).time ≤ 100 * Y ^ 4 := by
  have hY1 : 1 ≤ Y := by omega
  have hn' : n ≤ Y := by omega
  have hs' : σ ≤ Y := by omega
  obtain ⟨f1, f2, f3, f4⟩ := ldlQM_time_inv_pow4 hY1
  have h := schurM_time S hA
  have h2 : n * (n * (4 * n + 4 + 2 * (4 * σ + 1) ^ 2) + n + 1) + n + 1
      ≤ Y * (Y * (4 * Y + 4 + 2 * (4 * Y + 1) ^ 2) + Y + 1) + Y + 1 := by gcongr
  have h3 : Y * (Y * (4 * Y + 4 + 2 * (4 * Y + 1) ^ 2) + Y + 1) + Y + 1 ≤ 100 * Y ^ 4 := by
    nlinarith
  omega

theorem ldlQM_time_inv_dotM {n σ Y : ℕ} (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ)
    (x : Fin n → ℚ) (hA : ∀ i j, sizeQ (S i j) ≤ σ) (hx : ∀ i, sizeQ (x i) ≤ σ)
    (hsx : ∀ j, sizeQ (((List.finRange n).drop j).map fun l => S 0 l.succ * x l).sum ≤ σ)
    (hn : n + 1 ≤ Y) (hs : σ + 2 ≤ Y) :
    (dotM S x).time ≤ 40 * Y ^ 4 := by
  have hY1 : 1 ≤ Y := by omega
  have hn' : n ≤ Y := by omega
  have hs' : σ ≤ Y := by omega
  obtain ⟨f1, f2, f3, f4⟩ := ldlQM_time_inv_pow4 hY1
  have h := dotM_time S x hA hx hsx
  have h2 : n * (2 * n + 2 + (2 * σ + 1) ^ 2) + n * (4 * σ + 1) ^ 2
      ≤ Y * (2 * Y + 2 + (2 * Y + 1) ^ 2) + Y * (4 * Y + 1) ^ 2 := by gcongr
  have h3 : Y * (2 * Y + 2 + (2 * Y + 1) ^ 2) + Y * (4 * Y + 1) ^ 2 ≤ 40 * Y ^ 4 := by nlinarith
  omega

/-! ## The induction -/

/-- Time of `ldlQM` under `LDLInv σ`, with a fixed budget variable `Y ≥ n + σ + 2`. -/
theorem ldlQM_time_inv_aux (σ Y : ℕ) : ∀ (n : ℕ) (S : Matrix (Fin n) (Fin n) ℚ),
    LDLInv σ n S → n + σ + 2 ≤ Y → (ldlQM n S).time ≤ n * (1024 * Y ^ 4)
  | 0, _, _, _ => by simp [ldlQM]
  | n + 1, S, hI, hY => by
    obtain ⟨hA, -, hzero, hpos⟩ := hI
    have hn : n + 1 ≤ Y := by omega
    have hs : σ + 2 ≤ Y := by omega
    have hY1 : 1 ≤ Y := by omega
    obtain ⟨f1, f2, f3, f4⟩ := ldlQM_time_inv_pow4 hY1
    have hr : (readM S 0 0).time ≤ 2 * Y ^ 4 := by
      simp only [readM_time, Fin.val_zero]; omega
    have hlt : (ltQ (S 0 0) 0).time ≤ 1 * 1 * Y ^ 4 := by
      rw [ltQ_time, sizeQ_zero]
      exact ldlQM_time_inv_sq hY1 (by have := hA 0 0; omega)
    have hiz : (isZeroQ (S 0 0)).time ≤ 1 * 1 * Y ^ 4 := by
      rw [isZeroQ_time, sizeQ_zero]
      exact ldlQM_time_inv_sq hY1 (by have := hA 0 0; omega)
    rw [Nat.succ_mul]
    by_cases hneg : S 0 0 < 0
    · have h1 : (ltQ (S 0 0) 0).val = true := by simp [hneg]
      simp only [ldlQM, time_bind, readM_val, h1, if_true, time_pure]
      have t1 := ldlQM_time_inv_zeroVecM n
      have t2 := ldlQM_time_inv_consM 1 (zeroVecM n).val hn
      omega
    · have h1 : (ltQ (S 0 0) 0).val = false := by simp [hneg]
      by_cases hz : S 0 0 = 0
      · have h2 : (isZeroQ (S 0 0)).val = true := by simp [hz]
        have hfind : (findL (rowNzM S) (List.finRange n)).val
            = (List.finRange n).find? (fun j => !decide (S 0 j.succ = 0)) := by
          rw [findL_val]; simp only [rowNzM_val]
        have tf := ldlQM_time_inv_findL S hA hn hs
        simp only [ldlQM, time_bind, readM_val, h1, Bool.false_eq_true, if_false, h2, if_true,
          hfind]
        cases (List.finRange n).find? (fun j => !decide (S 0 j.succ = 0)) with
        | none =>
          simp only [time_bind, subM_val, ldlQM_val]
          have ih := ldlQM_time_inv_aux σ Y n (S.submatrix Fin.succ Fin.succ) (hzero hz)
            (by omega)
          have tsub := ldlQM_time_inv_subM S hn
          cases ldlQ n (S.submatrix Fin.succ Fin.succ) with
          | psd L D =>
            simp only [time_bind, time_pure]
            have t1 := ldlQM_time_inv_zeroVecM n
            have t2 := ldlQM_time_inv_consLM (zeroVecM n).val L hn
            have t3 := ldlQM_time_inv_consM 0 D hn
            omega
          | neg x =>
            simp only [time_bind, time_pure]
            have t1 := ldlQM_time_inv_consM 0 x hn
            omega
        | some j =>
          simp only [time_bind, time_pure]
          have t1 := ldlQM_time_inv_zeroWitM S j hA hn hs
          omega
      · have hp : 0 < S 0 0 := lt_of_le_of_ne (not_lt.mp hneg) (Ne.symm hz)
        have h2 : (isZeroQ (S 0 0)).val = false := by simp [hz]
        obtain ⟨hI', hsuf⟩ := hpos hp
        have ih := ldlQM_time_inv_aux σ Y n (schur S) hI' (by omega)
        have tm := ldlQM_time_inv_multM S hA hn hs
        have tsc := ldlQM_time_inv_schurM S hA hn hs
        simp only [ldlQM, time_bind, readM_val, h1, Bool.false_eq_true, if_false, h2, multM_val,
          schurM_val, ldlQM_val]
        cases hres : ldlQ n (schur S) with
        | psd L D =>
          simp only [time_bind, time_pure]
          have t1 := ldlQM_time_inv_consLM (fun i => S i.succ 0 / S 0 0) L hn
          have t2 := ldlQM_time_inv_consM (S 0 0) D hn
          omega
        | neg x =>
          simp only [time_bind, time_pure, dotM_val, subQ, divQ, val_charge, time_charge]
          have hx : ∀ i, sizeQ (x i) ≤ σ := by
            have h := ldlInv_allQ hI'
            rw [hres] at h
            exact h
          have hsx := hsuf x hres
          have hdot : sizeQ (∑ l, S 0 l.succ * x l) ≤ σ := by
            have := hsx 0
            rwa [List.drop_zero, ← Fin.sum_univ_def] at this
          have t1 := ldlQM_time_inv_dotM S x hA hx hsx hn hs
          have t2 : (sizeQ 0 + sizeQ (∑ l, S 0 l.succ * x l) + 1) ^ 2 ≤ 1 * 1 * Y ^ 4 :=
            ldlQM_time_inv_sq hY1 (by rw [sizeQ_zero]; omega)
          have hsub : sizeQ (0 - ∑ l, S 0 l.succ * x l) ≤ 2 * σ + 3 :=
            (sizeQ_sub_le _ _).trans (by rw [sizeQ_zero]; omega)
          have t3 : (sizeQ (0 - ∑ l, S 0 l.succ * x l) + sizeQ (S 0 0) + 1) ^ 2 ≤ 3 * 3 * Y ^ 4 :=
            ldlQM_time_inv_sq hY1 (by have := hA 0 0; omega)
          have t4 := ldlQM_time_inv_consM ((0 - ∑ l, S 0 l.succ * x l) / S 0 0) x hn
          omega

/-- **[PROVED] Time of the mirror under the size invariant** (frozen statement
`CritFPTAS.KLA.ldlQM_time_inv`, `KLANodes.lean`, verbatim; source: "Mirrors for all of them",
COMPUTABLE-SIMPLIFIED §3 Step 2, and the TimeM bit model "every rational operation is charged
`(sizeQ a + sizeQ b + 1)²`").  Constant `C = 15`. -/
theorem ldlQM_time_inv :
    ∃ C : ℕ, ∀ (n σ : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), LDLInv σ n S →
      (ldlQM n S).time ≤ (n + σ + 2) ^ C := by
  refine ⟨15, fun n σ S hI => ?_⟩
  have h := ldlQM_time_inv_aux σ (n + σ + 2) n S hI le_rfl
  have hY : 2 ≤ n + σ + 2 := by omega
  have h1 : n ≤ n + σ + 2 := by omega
  have h2 : 1024 ≤ (n + σ + 2) ^ 10 :=
    calc 1024 = 2 ^ 10 := by norm_num
      _ ≤ (n + σ + 2) ^ 10 := Nat.pow_le_pow_left hY 10
  calc (ldlQM n S).time ≤ n * (1024 * (n + σ + 2) ^ 4) := h
    _ ≤ (n + σ + 2) * ((n + σ + 2) ^ 10 * (n + σ + 2) ^ 4) :=
        Nat.mul_le_mul h1 (Nat.mul_le_mul_right _ h2)
    _ = (n + σ + 2) ^ 15 := by ring

/-- The same theorem under the name requested by the round-1 task (`ldlQM_time_inv_proof`);
its type is the frozen statement verbatim. -/
theorem ldlQM_time_inv_proof :
    ∃ C : ℕ, ∀ (n σ : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), LDLInv σ n S →
      (ldlQM n S).time ≤ (n + σ + 2) ^ C :=
  ldlQM_time_inv

end CritFPTAS.KLA.N
