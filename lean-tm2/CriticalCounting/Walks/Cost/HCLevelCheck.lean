import CriticalCounting.Walks.Cost.HCLevelFit

/-!
# Walks/Cost/HCLevelCheck: time and bit sizes of the normal equations of (3.10)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.3:

> With `c'` the coefficients of all unknowns in (3.8), compute
> `σ² = min_{c'} {∑_{i,j} ‖E_{i,j}‖²_{2,ν_t} + 2^{-2l}‖c'‖²_2}`. (3.10) … This is one more
> positive definite linear solve. … All calculations can use rationals.

Bit sizes and times of the entries of the matrix (`checkEntryM`) and of the right-hand side
(`checkRhsEntryM`) of the normal equations of (3.10), for a sample of `N ≤ Ns` points with
weights of size `≤ SW`, inputs `x = (q, p)` of size `≤ Sx`, depth `t ≤ H`, `J = 2m + 1`.
Every sum is bounded by clearing denominators (`sumSz`, `HCLevelBase.lean`).

* `coefB_size` (`≤ Scoef Sx J`), `constB_size` (`≤ Scb Sb0 Sx J`), `coefBM_time_le`,
  `constBM_time_le`;
* `checkTermM_time_le`, `checkEntry_size` (`≤ SMC`), `checkEntryM_time_le` (`≤ tCE`);
* `checkRhsTermM_time_le`, `checkRhs_size` (`≤ SRC`), `checkRhsEntryM_time_le` (`≤ tCR`).
-/

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Cost

open CriticalCounting CriticalCounting.Ising.Cost TimeM Finset
open CriticalCounting.Walks.HardCore CriticalCounting.Walks.HardCore.Arith
open CriticalCounting.Walks.HardCore.Alg (Par Pred)

variable {d : ℕ}

theorem ixC_mono {a b : ℕ} (h : a ≤ b) : ixC a ≤ ixC b := by
  unfold ixC
  have := size_mono h
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)

theorem size_succ_le {j J : ℕ} (h : j + 1 ≤ J) : Nat.size (j + 1) ≤ Nat.size J := size_mono h

/-! ## A small cost logic

`tb`: the time of `m >>= f` is at most `a + b` if `m` costs `≤ a`, its value satisfies `Q`, and
`f x` costs `≤ b` for every `x` satisfying `Q`.  With the operation bounds below this avoids
restating the intermediate values. -/

theorem tb {α β : Type} {m : TimeM α} {f : α → TimeM β} {a b : ℕ} (Q : α → Prop)
    (hm : m.time ≤ a) (hv : Q m.val) (hf : ∀ x, Q x → (f x).time ≤ b) : (m >>= f).time ≤ a + b := by
  rw [time_bind']; exact Nat.add_le_add hm (hf _ hv)

theorem tbT {α β : Type} {m : TimeM α} {f : α → TimeM β} {a b : ℕ}
    (hm : m.time ≤ a) (hf : ∀ x, (f x).time ≤ b) : (m >>= f).time ≤ a + b := by
  rw [time_bind']; exact Nat.add_le_add hm (hf _)

theorem hc_op_le {x y : ℚ} {U : ℕ} (hx : sizeQ x ≤ U) (hy : sizeQ y ≤ U) :
    (sizeQ x + sizeQ y + 1) ^ 2 ≤ (2 * U + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2

theorem addQ_tle {x y : ℚ} {U : ℕ} (hx : sizeQ x ≤ U) (hy : sizeQ y ≤ U) :
    (addQ x y).time ≤ (2 * U + 1) ^ 2 := hc_op_le hx hy
theorem subQ_tle {x y : ℚ} {U : ℕ} (hx : sizeQ x ≤ U) (hy : sizeQ y ≤ U) :
    (subQ x y).time ≤ (2 * U + 1) ^ 2 := hc_op_le hx hy
theorem mulQ_tle {x y : ℚ} {U : ℕ} (hx : sizeQ x ≤ U) (hy : sizeQ y ≤ U) :
    (mulQ x y).time ≤ (2 * U + 1) ^ 2 := hc_op_le hx hy
theorem divQ_tle {x y : ℚ} {U : ℕ} (hx : sizeQ x ≤ U) (hy : sizeQ y ≤ U) :
    (divQ x y).time ≤ (2 * U + 1) ^ 2 := hc_op_le hx hy
theorem leQ_tle {x y : ℚ} {U : ℕ} (hx : sizeQ x ≤ U) (hy : sizeQ y ≤ U) :
    (hc_leQ x y).time ≤ (2 * U + 1) ^ 2 := hc_op_le hx hy
theorem negQ_tle {x : ℚ} {U : ℕ} (hx : sizeQ x ≤ U) : (negQ x).time ≤ (2 * U + 1) ^ 2 := by
  show sizeQ x + 1 ≤ _; nlinarith
theorem castQ_tle {n : ℕ} {U : ℕ} (h : Nat.size n + 1 ≤ U) : (castQ n).time ≤ (2 * U + 1) ^ 2 := by
  show sizeN n + 1 ≤ _; unfold sizeN; nlinarith

theorem add3_size {a b c : ℚ} {A B C : ℕ} (ha : sizeQ a ≤ A) (hb : sizeQ b ≤ B)
    (hc : sizeQ c ≤ C) : sizeQ (a + b + c) ≤ 2 * (2 * (A + B) + 1 + C) + 1 := by
  have h1 := sizeQ_add_le a b
  have h2 := sizeQ_add_le (a + b) c
  omega

theorem addsub_size {a b c : ℚ} {A B C : ℕ} (ha : sizeQ a ≤ A) (hb : sizeQ b ≤ B)
    (hc : sizeQ c ≤ C) : sizeQ (a + b - c) ≤ 2 * (2 * (A + B) + 1 + C) + 1 := by
  have h1 := sizeQ_add_le a b
  have h2 := sizeQ_sub_le (a + b) c
  omega

theorem sizeQ_ite_le {c : Prop} [Decidable c] {a b : ℚ} {S : ℕ} (ha : sizeQ a ≤ S)
    (hb : sizeQ b ≤ S) : sizeQ (if c then a else b) ≤ S := by
  split_ifs <;> assumption

theorem sizeQ_ite01 {c : Prop} [Decidable c] : sizeQ (if c then (1 : ℚ) else 0) ≤ 2 :=
  sizeQ_ite_le (by decide) (by decide)
theorem sizeQ_iteM1 {c : Prop} [Decidable c] : sizeQ (if c then (-1 : ℚ) else 0) ≤ 2 :=
  sizeQ_ite_le (by decide) (by decide)
theorem sizeQ_ite001 {c c' : Prop} [Decidable c] [Decidable c'] :
    sizeQ (if c then (0 : ℚ) else if c' then 0 else 1) ≤ 2 :=
  sizeQ_ite_le (by decide) (sizeQ_ite_le (by decide) (by decide))

/-! ## `coefB` and `constB` -/

/-- Size bound of `−x/(j+1)`. -/
def Sfrac (Sx J : ℕ) : ℕ := Sx + Nat.size J + 1

/-- Size bound of `coefB`. -/
def Scoef (Sx J : ℕ) : ℕ := 2 * (2 * (2 + Sfrac Sx J) + 1 + 2) + 1

/-- Size bound of `constB`. -/
def Scb (Sb0 Sx J : ℕ) : ℕ := 2 * (2 * (Sb0 + 2 + Sfrac Sx J) + 1 + 2) + 1

theorem frac_size {xi : ℚ} {Sx J j : ℕ} (hx : sizeQ xi ≤ Sx) (hj : j + 1 ≤ J) :
    sizeQ (-(xi / ((j + 1 : ℕ) : ℚ))) ≤ Sfrac Sx J := by
  rw [sizeQ_neg]
  refine (sizeQ_div_le _ _).trans ?_
  rw [sizeQ_natCast]
  have := size_succ_le hj
  unfold Sfrac; omega

/-- The fraction branch `−x/(j+1)` of `coefB`/`constB`. -/
theorem fracM_val_size (c : Bool) {xi : ℚ} {Sx J j : ℕ} (hx : sizeQ xi ≤ Sx) (hj : j + 1 ≤ J) :
    sizeQ (condM c (do let jq ← castQ (j + 1); let z ← divQ xi jq; negQ z)).val ≤ Sfrac Sx J := by
  simp only [condM_val, val_bind', castQ_v, divQ_v, negQ_val]
  exact sizeQ_ite_le (frac_size hx hj) (by rw [sizeQ_zero]; unfold Sfrac; omega)

theorem fracM_time_le (c : Bool) {xi : ℚ} {Sx J j U : ℕ} (hx : sizeQ xi ≤ Sx) (hj : j + 1 ≤ J)
    (hU : Sfrac Sx J ≤ U) :
    (condM c (do let jq ← castQ (j + 1); let z ← divQ xi jq; negQ z)).time ≤
      3 * (2 * U + 1) ^ 2 := by
  refine (condM_time_le _ _).trans ?_
  have hjs := size_succ_le hj
  unfold Sfrac at hU
  refine le_trans (b := (2 * U + 1) ^ 2 + ((2 * U + 1) ^ 2 + (2 * U + 1) ^ 2)) ?_ (by omega)
  refine tb (fun jq : ℚ => sizeQ jq ≤ Nat.size J + 1) (castQ_tle (U := U) (by omega)) ?_
    fun jq hjq => ?_
  · show sizeQ ((j + 1 : ℕ) : ℚ) ≤ _
    rw [sizeQ_natCast]; omega
  · refine tb (fun z : ℚ => sizeQ z ≤ Sx + Nat.size J + 1) (divQ_tle (U := U) (by omega) (by omega))
      ?_ fun z hz => negQ_tle (U := U) (by omega)
    show sizeQ (xi / jq) ≤ _
    exact (sizeQ_div_le _ _).trans (by omega)

theorem coefBM_size (J Nc : ℕ) {xi : ℚ} {Sx : ℕ} (hx : sizeQ xi ≤ Sx) (i : Fin (d + 1)) {j : ℕ}
    (hj : j + 1 ≤ J) (i' : Fin (d + 1)) (j' : ℕ) :
    sizeQ (coefBM J Nc xi i j i' j').val ≤ Scoef Sx J := by
  unfold coefBM
  simp only [val_bind', ixM_val, addQ_v]
  exact (add3_size sizeQ_ite01 (fracM_val_size _ hx hj) sizeQ_iteM1).trans
    (by unfold Scoef; omega)

/-- Time bound of `coefBM`. -/
def tCoef (Nc Sx J : ℕ) : ℕ := ixC Nc + 5 * (2 * Scoef Sx J + 1) ^ 2

theorem coefBM_time_le (J Nc : ℕ) {xi : ℚ} {Sx : ℕ} (hx : sizeQ xi ≤ Sx) (i : Fin (d + 1))
    {j : ℕ} (hj : j + 1 ≤ J) (i' : Fin (d + 1)) (j' : ℕ) :
    (coefBM J Nc xi i j i' j').time ≤ tCoef Nc Sx J := by
  unfold coefBM tCoef
  have hU : Sfrac Sx J + 2 ≤ Scoef Sx J := by unfold Scoef; omega
  refine le_trans (b := ixC Nc + (3 * (2 * Scoef Sx J + 1) ^ 2 + ((2 * Scoef Sx J + 1) ^ 2 +
    (2 * Scoef Sx J + 1) ^ 2))) ?_ (by omega)
  refine tbT (ixM_time _ _).le fun c => ?_
  · refine tb (fun b : ℚ => sizeQ b ≤ Sfrac Sx J) (fracM_time_le _ hx hj (U := Scoef Sx J)
      (by omega)) (fracM_val_size _ hx hj) fun b hb => ?_
    refine tb (fun s : ℚ => sizeQ s ≤ 2 * (2 + Sfrac Sx J) + 1)
      (addQ_tle (U := Scoef Sx J) (sizeQ_ite01.trans (by omega)) (by omega)) ?_
      fun s hs => addQ_tle (U := Scoef Sx J) (by unfold Scoef; omega)
        (sizeQ_iteM1.trans (by omega))
    show sizeQ (_ + b) ≤ _
    exact (sizeQ_add_le _ _).trans (by have := @sizeQ_ite01 (c.1 = true) _; omega)

theorem constBM_size (J Nc : ℕ) {b0 xi : ℚ} {Sb0 Sx : ℕ} (hb0 : sizeQ b0 ≤ Sb0)
    (hx : sizeQ xi ≤ Sx) (i : Fin (d + 1)) {j : ℕ} (hj : j + 1 ≤ J) :
    sizeQ (constBM J Nc b0 xi i j).val ≤ Scb Sb0 Sx J := by
  unfold constBM
  simp only [val_bind', ixM_val, addQ_v, subQ_v]
  exact (addsub_size (sizeQ_ite_le (S := Sb0 + 2) (by omega) (by rw [sizeQ_zero]; omega))
    (fracM_val_size _ hx hj) sizeQ_ite001).trans (by unfold Scb; omega)

/-- Time bound of `constBM`. -/
def tConstB (Nc Sb0 Sx J : ℕ) : ℕ := ixC Nc + 5 * (2 * Scb Sb0 Sx J + 1) ^ 2

theorem constBM_time_le (J Nc : ℕ) {b0 xi : ℚ} {Sb0 Sx : ℕ} (hb0 : sizeQ b0 ≤ Sb0)
    (hx : sizeQ xi ≤ Sx) (i : Fin (d + 1)) {j : ℕ} (hj : j + 1 ≤ J) :
    (constBM J Nc b0 xi i j).time ≤ tConstB Nc Sb0 Sx J := by
  unfold constBM tConstB
  have hU : Sfrac Sx J + Sb0 + 2 ≤ Scb Sb0 Sx J := by unfold Scb; omega
  refine le_trans (b := ixC Nc + (3 * (2 * Scb Sb0 Sx J + 1) ^ 2 + ((2 * Scb Sb0 Sx J + 1) ^ 2 +
    (2 * Scb Sb0 Sx J + 1) ^ 2))) ?_ (by omega)
  refine tbT (ixM_time _ _).le fun c => ?_
  · refine tb (fun b : ℚ => sizeQ b ≤ Sfrac Sx J) (fracM_time_le _ hx hj (U := Scb Sb0 Sx J)
      (by omega)) (fracM_val_size _ hx hj) fun b hb => ?_
    have h1 : sizeQ (if c.1 = true then b0 else 0) ≤ Sb0 + 2 :=
      sizeQ_ite_le (by omega) (by rw [sizeQ_zero]; omega)
    refine tb (fun s : ℚ => sizeQ s ≤ 2 * (Sb0 + 2 + Sfrac Sx J) + 1)
      (addQ_tle (U := Scb Sb0 Sx J) (h1.trans (by omega)) (by omega)) ?_
      fun s hs => subQ_tle (U := Scb Sb0 Sx J) (by unfold Scb; omega)
        (sizeQ_ite001.trans (by omega))
    show sizeQ (_ + b) ≤ _
    exact (sizeQ_add_le _ _).trans (by omega)

theorem coefBM_time_le' (J Nc Ncb : ℕ) (hNc : Nc ≤ Ncb) {xi : ℚ} {Sx : ℕ} (hx : sizeQ xi ≤ Sx)
    (i : Fin (d + 1)) {j : ℕ} (hj : j + 1 ≤ J) (i' : Fin (d + 1)) (j' : ℕ) :
    (coefBM J Nc xi i j i' j').time ≤ tCoef Ncb Sx J :=
  (coefBM_time_le J Nc hx i hj i' j').trans (by unfold tCoef; have := ixC_mono hNc; omega)

theorem constBM_time_le' (J Nc Ncb : ℕ) (hNc : Nc ≤ Ncb) {b0 xi : ℚ} {Sb0 Sx : ℕ}
    (hb0 : sizeQ b0 ≤ Sb0) (hx : sizeQ xi ≤ Sx) (i : Fin (d + 1)) {j : ℕ} (hj : j + 1 ≤ J) :
    (constBM J Nc b0 xi i j).time ≤ tConstB Ncb Sb0 Sx J :=
  (constBM_time_le J Nc hb0 hx i hj).trans (by unfold tConstB; have := ixC_mono hNc; omega)

theorem condM_val_size (c : Bool) {a : TimeM ℚ} {S : ℕ} (h : sizeQ a.val ≤ S) :
    sizeQ (condM c a).val ≤ S + 1 := by
  rw [condM_val]
  exact sizeQ_ite_le (by omega) (by rw [sizeQ_zero]; omega)

/-! ## Triple sums -/

/-- Size bound of a triple sum `∑_{k < Ns} ∑_{i < d₁} ∑_{j < J}` of terms of size `≤ S`. -/
def S3 (Ns d1 J S : ℕ) : ℕ := sumSz Ns (sumSz d1 (sumSz J S))

/-- Time bound of a triple sum of terms of cost `≤ c` and size `≤ S`. -/
def T3 (Ns d1 J c S : ℕ) : ℕ :=
  Ns * (d1 * (J * (c + (2 * sumSz J S + 1) ^ 2) + (2 * sumSz d1 (sumSz J S) + 1) ^ 2) +
    (2 * S3 Ns d1 J S + 1) ^ 2)

theorem sum3_size {N d1 J Ns : ℕ} (hN : N ≤ Ns) (f : Fin N → Fin d1 → Fin J → TimeM ℚ) {S : ℕ}
    (hs : ∀ k i j, sizeQ (f k i j).val ≤ S) :
    sizeQ (sumF fun k => sumF fun i => sumF fun j => f k i j).val ≤ S3 Ns d1 J S :=
  sizeQ_sumF_le _ (fun k => sizeQ_sumF_le _ (fun i => sizeQ_sumF_le _ (fun j => hs k i j) le_rfl)
    le_rfl) hN

theorem sum3_time {N d1 J Ns : ℕ} (hN : N ≤ Ns) (f : Fin N → Fin d1 → Fin J → TimeM ℚ) {c S : ℕ}
    (hc : ∀ k i j, (f k i j).time ≤ c) (hs : ∀ k i j, sizeQ (f k i j).val ≤ S) :
    (sumF fun k => sumF fun i => sumF fun j => f k i j).time ≤ T3 Ns d1 J c S := by
  unfold T3 S3
  refine sumF_time_sz _ hN (fun k => ?_) (fun k => ?_)
  · refine sumF_time_sz _ le_rfl (fun i => ?_) (fun i => ?_)
    · exact sumF_time_sz _ le_rfl (fun j => hc k i j) (fun j => hs k i j)
    · exact sizeQ_sumF_le _ (fun j => hs k i j) le_rfl
  · exact sizeQ_sumF_le _ (fun i => sizeQ_sumF_le _ (fun j => hs k i j) le_rfl) le_rfl

/-! ## Entries of the matrix of (3.10) -/

section Entries

variable {N : ℕ}

/-- Size bound of a summand of an entry of the matrix of (3.10). -/
def Sterm (SW SK Sx J : ℕ) : ℕ := SW + 2 * (Scoef Sx J + SK)

/-- Time bound of a summand of an entry of the matrix of (3.10). -/
def tCT (Ns d Ncb SW SK Sx J : ℕ) : ℕ :=
  Ns + Ns * (d + 1) + 2 * tCoef Ncb Sx J + 2 * (Ns * Ns) + 4 * (2 * Sterm SW SK Sx J + 1) ^ 2

theorem readF_le {α : Type} {s Ns : ℕ} (hs : s ≤ Ns) (f : Fin s → α) (i : Fin s) :
    (readF f i).time ≤ Ns := (readF_time_le f i).trans hs

theorem read2_le {α : Type} {s Ns : ℕ} (hs : s ≤ Ns) (G : Fin s → Fin s → α) (i j : Fin s) :
    (read2 G i j).time ≤ Ns * Ns := (read2_time_le G i j).trans (Nat.mul_le_mul hs hs)

theorem readR_le {α : Type} {s m Ns : ℕ} (hs : s ≤ Ns) (G : Fin s → Fin m → α) (i : Fin s)
    (j : Fin m) : (readR G i j).time ≤ Ns * m :=
  (readR_time_le G i j).trans (Nat.mul_le_mul_right m hs)

theorem checkTermM_size (J : ℕ) (W : Fin N → ℚ) (Kl : Fin N → Fin N → ℚ)
    (x : Fin N → Fin (d + 1) → ℚ) {SW SK Sx : ℕ} (hW : ∀ k, sizeQ (W k) ≤ SW)
    (hK : ∀ k k', sizeQ (Kl k k') ≤ SK) (hx : ∀ k i, sizeQ (x k i) ≤ Sx)
    (bv bv' : Fin (d + 1) × Fin J × Fin N) (k : Fin N) (i : Fin (d + 1)) (j : Fin J) :
    sizeQ (checkTermM J W Kl x bv bv' k i j).val ≤ Sterm SW SK Sx J := by
  unfold checkTermM
  simp only [val_bind', readF, readR_val, read2_val, val_charge, mulQ_v]
  have hj : (j : ℕ) + 1 ≤ J := j.isLt
  have h1 := coefBM_size J ((d + 1) * (J * N)) (hx k i) i hj bv.1 bv.2.1
  have h2 := coefBM_size J ((d + 1) * (J * N)) (hx k i) i hj bv'.1 bv'.2.1
  refine (sizeQ_mul_le _ _).trans ?_
  have h3 := sizeQ_mul_le (coefBM J ((d + 1) * (J * N)) (x k i) i (↑j) bv.1 ↑bv.2.1).val
    (Kl k bv.2.2)
  have h4 := sizeQ_mul_le (coefBM J ((d + 1) * (J * N)) (x k i) i (↑j) bv'.1 ↑bv'.2.1).val
    (Kl k bv'.2.2)
  have h5 := sizeQ_mul_le ((coefBM J ((d + 1) * (J * N)) (x k i) i (↑j) bv.1 ↑bv.2.1).val *
    Kl k bv.2.2) ((coefBM J ((d + 1) * (J * N)) (x k i) i (↑j) bv'.1 ↑bv'.2.1).val *
    Kl k bv'.2.2)
  have := hW k; have := hK k bv.2.2; have := hK k bv'.2.2
  unfold Sterm; omega

theorem checkTermM_time_le (J : ℕ) {Ns Ncb : ℕ} (hN : N ≤ Ns)
    (hNc : (d + 1) * (J * N) ≤ Ncb) (W : Fin N → ℚ) (Kl : Fin N → Fin N → ℚ)
    (x : Fin N → Fin (d + 1) → ℚ) {SW SK Sx : ℕ} (hW : ∀ k, sizeQ (W k) ≤ SW)
    (hK : ∀ k k', sizeQ (Kl k k') ≤ SK) (hx : ∀ k i, sizeQ (x k i) ≤ Sx)
    (bv bv' : Fin (d + 1) × Fin J × Fin N) (k : Fin N) (i : Fin (d + 1)) (j : Fin J) :
    (checkTermM J W Kl x bv bv' k i j).time ≤ tCT Ns d Ncb SW SK Sx J := by
  unfold checkTermM
  have hj : (j : ℕ) + 1 ≤ J := j.isLt
  have hcU : Scoef Sx J + SK ≤ Sterm SW SK Sx J := by unfold Sterm; omega
  have hWU : SW ≤ Sterm SW SK Sx J := by unfold Sterm; omega
  refine le_trans (b := Ns + (Ns * (d + 1) + (tCoef Ncb Sx J + (Ns * Ns + ((2 * Sterm SW SK Sx J + 1) ^ 2 +
    (tCoef Ncb Sx J + (Ns * Ns + ((2 * Sterm SW SK Sx J + 1) ^ 2 + ((2 * Sterm SW SK Sx J + 1) ^ 2 +
    (2 * Sterm SW SK Sx J + 1) ^ 2))))))))) ?_ (by unfold tCT; omega)
  refine tb (fun w : ℚ => sizeQ w ≤ SW) (readF_le hN _ _) (hW k) fun w hw => ?_
  refine tb (fun xi : ℚ => sizeQ xi ≤ Sx) (readR_le hN _ _ _) (hx k i) fun xi hxi => ?_
  refine tb (fun cb : ℚ => sizeQ cb ≤ Scoef Sx J)
    (coefBM_time_le' J _ Ncb hNc hxi i hj bv.1 bv.2.1)
    (coefBM_size J _ hxi i hj bv.1 bv.2.1) fun cb hcb => ?_
  refine tb (fun kk : ℚ => sizeQ kk ≤ SK) (read2_le hN _ _ _) (hK _ _) fun kk hkk => ?_
  refine tb (fun X : ℚ => sizeQ X ≤ Scoef Sx J + SK) (mulQ_tle (by omega) (by omega))
    ((sizeQ_mul_le _ _).trans (by omega)) fun X hX => ?_
  refine tb (fun cb : ℚ => sizeQ cb ≤ Scoef Sx J)
    (coefBM_time_le' J _ Ncb hNc hxi i hj bv'.1 bv'.2.1)
    (coefBM_size J _ hxi i hj bv'.1 bv'.2.1) fun cb' hcb' => ?_
  refine tb (fun kk : ℚ => sizeQ kk ≤ SK) (read2_le hN _ _ _) (hK _ _) fun kk' hkk' => ?_
  refine tb (fun X : ℚ => sizeQ X ≤ Scoef Sx J + SK) (mulQ_tle (by omega) (by omega))
    ((sizeQ_mul_le _ _).trans (by omega)) fun X' hX' => ?_
  refine tb (fun XX : ℚ => sizeQ XX ≤ 2 * (Scoef Sx J + SK)) (mulQ_tle (U := Sterm SW SK Sx J) (by omega)
    (by omega)) ((sizeQ_mul_le _ _).trans (by omega)) fun XX hXX => ?_
  exact mulQ_tle (by omega) (by unfold Sterm; omega)

/-- Size bound of an entry of the matrix of (3.10) (`Sc2 ≥ sizeQ 2^{-2l}`). -/
def SMC (Ns d J SW SK Sx Sc2 : ℕ) : ℕ :=
  2 * (S3 Ns (d + 1) J (Sterm SW SK Sx J) + (Sc2 + (SK + 1))) + 1

/-- Time bound of an entry of the matrix of (3.10). -/
def tCE (Ns d Ncb SW SK Sx J Sc2 : ℕ) : ℕ :=
  3 * ixC Ncb + T3 Ns (d + 1) J (tCT Ns d Ncb SW SK Sx J) (Sterm SW SK Sx J) + Ns * Ns +
    2 * (2 * SMC Ns d J SW SK Sx Sc2 + 1) ^ 2

theorem checkEntryM_size (J : ℕ) {Ns : ℕ} (hN : N ≤ Ns) (W : Fin N → ℚ)
    (Kl : Fin N → Fin N → ℚ) (x : Fin N → Fin (d + 1) → ℚ) {SW SK Sx Sc2 : ℕ}
    (hW : ∀ k, sizeQ (W k) ≤ SW) (hK : ∀ k k', sizeQ (Kl k k') ≤ SK)
    (hx : ∀ k i, sizeQ (x k i) ≤ Sx) {c2l : ℚ} (hc2 : sizeQ c2l ≤ Sc2)
    (v v' : Fin ((d + 1) * (J * N))) :
    sizeQ (checkEntryM J W Kl x c2l v v').val ≤ SMC Ns d J SW SK Sx Sc2 := by
  unfold checkEntryM
  simp only [val_bind', addQ_v, mulQ_v]
  have key : ∀ S kv : ℚ, sizeQ S ≤ S3 Ns (d + 1) J (Sterm SW SK Sx J) → sizeQ kv ≤ SK + 1 →
      sizeQ (S + c2l * kv) ≤ SMC Ns d J SW SK Sx Sc2 := by
    intro S kv h1 h2
    have := sizeQ_add_le S (c2l * kv)
    have := sizeQ_mul_le c2l kv
    unfold SMC; omega
  exact key _ _ (sum3_size hN _ fun k i j => checkTermM_size J W Kl x hW hK hx _ _ k i j)
    (condM_val_size _ (by rw [read2_val]; exact hK _ _))

theorem checkEntryM_time_le (J : ℕ) {Ns Ncb : ℕ} (hN : N ≤ Ns)
    (hNc : (d + 1) * (J * N) ≤ Ncb) (W : Fin N → ℚ) (Kl : Fin N → Fin N → ℚ)
    (x : Fin N → Fin (d + 1) → ℚ) {SW SK Sx Sc2 : ℕ} (hW : ∀ k, sizeQ (W k) ≤ SW)
    (hK : ∀ k k', sizeQ (Kl k k') ≤ SK) (hx : ∀ k i, sizeQ (x k i) ≤ Sx) {c2l : ℚ}
    (hc2 : sizeQ c2l ≤ Sc2) (v v' : Fin ((d + 1) * (J * N))) :
    (checkEntryM J W Kl x c2l v v').time ≤ tCE Ns d Ncb SW SK Sx J Sc2 := by
  unfold checkEntryM blkM
  have hU1 : S3 Ns (d + 1) J (Sterm SW SK Sx J) + (Sc2 + (SK + 1)) ≤ SMC Ns d J SW SK Sx Sc2 := by
    unfold SMC; omega
  have hix := ixC_mono hNc
  refine le_trans (b := ixC Ncb + (ixC Ncb + (T3 Ns (d + 1) J (tCT Ns d Ncb SW SK Sx J)
    (Sterm SW SK Sx J) + (ixC Ncb + (Ns * Ns + ((2 * SMC Ns d J SW SK Sx Sc2 + 1) ^ 2 +
    (2 * SMC Ns d J SW SK Sx Sc2 + 1) ^ 2)))))) ?_ (by unfold tCE; omega)
  refine tbT (by rw [ixM_time]; exact hix) fun bv => ?_
  refine tbT (by rw [ixM_time]; exact hix) fun bv' => ?_
  refine tb (fun S : ℚ => sizeQ S ≤ S3 Ns (d + 1) J (Sterm SW SK Sx J))
    (sum3_time hN _ (fun k i j => checkTermM_time_le J hN hNc W Kl x hW hK hx bv bv' k i j)
      (fun k i j => checkTermM_size J W Kl x hW hK hx bv bv' k i j))
    (sum3_size hN _ fun k i j => checkTermM_size J W Kl x hW hK hx bv bv' k i j) fun S hS => ?_
  refine tbT (by rw [ixM_time]; exact hix) fun c => ?_
  refine tb (fun kv : ℚ => sizeQ kv ≤ SK + 1)
    ((condM_time_le _ _).trans (read2_le hN _ _ _))
    (condM_val_size _ (by rw [read2_val]; exact hK _ _)) fun kv hkv => ?_
  refine tb (fun pen : ℚ => sizeQ pen ≤ Sc2 + (SK + 1))
    (mulQ_tle (U := SMC Ns d J SW SK Sx Sc2) (by omega) (by omega))
    ((sizeQ_mul_le _ _).trans (by omega)) fun pen hpen => ?_
  exact addQ_tle (by omega) (by omega)

/-- Size bound of a summand of the right-hand side of (3.10). -/
def Srt (SW SK Sx Sb0 J : ℕ) : ℕ := SW + (Scb Sb0 Sx J + (Scoef Sx J + SK))

/-- Time bound of a summand of the right-hand side of (3.10). -/
def tCRT (Ns d Ncb SW SK Sx Sb0 J : ℕ) : ℕ :=
  Ns + Ns * (d + 1) + tConstB Ncb Sb0 Sx J + tCoef Ncb Sx J + Ns * Ns +
    3 * (2 * Srt SW SK Sx Sb0 J + 1) ^ 2

theorem checkRhsTermM_size (J : ℕ) (b0 : ℚ) (W : Fin N → ℚ) (Kl : Fin N → Fin N → ℚ)
    (x : Fin N → Fin (d + 1) → ℚ) {SW SK Sx Sb0 : ℕ} (hb0 : sizeQ b0 ≤ Sb0)
    (hW : ∀ k, sizeQ (W k) ≤ SW) (hK : ∀ k k', sizeQ (Kl k k') ≤ SK)
    (hx : ∀ k i, sizeQ (x k i) ≤ Sx) (bv : Fin (d + 1) × Fin J × Fin N) (k : Fin N)
    (i : Fin (d + 1)) (j : Fin J) :
    sizeQ (checkRhsTermM J b0 W Kl x bv k i j).val ≤ Srt SW SK Sx Sb0 J := by
  unfold checkRhsTermM
  simp only [val_bind', readF, readR_val, read2_val, val_charge, mulQ_v]
  have hj : (j : ℕ) + 1 ≤ J := j.isLt
  have key : ∀ w cb cx kk : ℚ, sizeQ w ≤ SW → sizeQ cb ≤ Scb Sb0 Sx J → sizeQ cx ≤ Scoef Sx J →
      sizeQ kk ≤ SK → sizeQ (w * (cb * (cx * kk))) ≤ Srt SW SK Sx Sb0 J := by
    intro w cb cx kk h1 h2 h3 h4
    have := sizeQ_mul_le w (cb * (cx * kk)); have := sizeQ_mul_le cb (cx * kk)
    have := sizeQ_mul_le cx kk
    unfold Srt; omega
  exact key _ _ _ _ (hW k) (constBM_size J _ hb0 (hx k i) i hj)
    (coefBM_size J _ (hx k i) i hj _ _) (hK _ _)

theorem checkRhsTermM_time_le (J : ℕ) {Ns Ncb : ℕ} (hN : N ≤ Ns)
    (hNc : (d + 1) * (J * N) ≤ Ncb) (b0 : ℚ) (W : Fin N → ℚ) (Kl : Fin N → Fin N → ℚ)
    (x : Fin N → Fin (d + 1) → ℚ) {SW SK Sx Sb0 : ℕ} (hb0 : sizeQ b0 ≤ Sb0)
    (hW : ∀ k, sizeQ (W k) ≤ SW) (hK : ∀ k k', sizeQ (Kl k k') ≤ SK)
    (hx : ∀ k i, sizeQ (x k i) ≤ Sx) (bv : Fin (d + 1) × Fin J × Fin N) (k : Fin N)
    (i : Fin (d + 1)) (j : Fin J) :
    (checkRhsTermM J b0 W Kl x bv k i j).time ≤ tCRT Ns d Ncb SW SK Sx Sb0 J := by
  unfold checkRhsTermM
  have hj : (j : ℕ) + 1 ≤ J := j.isLt
  have hU : SW + (Scb Sb0 Sx J + (Scoef Sx J + SK)) ≤ Srt SW SK Sx Sb0 J := le_rfl
  refine le_trans (b := Ns + (Ns * (d + 1) + (tConstB Ncb Sb0 Sx J + (tCoef Ncb Sx J +
    (Ns * Ns + ((2 * Srt SW SK Sx Sb0 J + 1) ^ 2 + ((2 * Srt SW SK Sx Sb0 J + 1) ^ 2 +
    (2 * Srt SW SK Sx Sb0 J + 1) ^ 2))))))) ?_ (by unfold tCRT; omega)
  refine tb (fun w : ℚ => sizeQ w ≤ SW) (readF_le hN _ _) (hW k) fun w hw => ?_
  refine tb (fun xi : ℚ => sizeQ xi ≤ Sx) (readR_le hN _ _ _) (hx k i) fun xi hxi => ?_
  refine tb (fun cb : ℚ => sizeQ cb ≤ Scb Sb0 Sx J)
    (constBM_time_le' J _ Ncb hNc hb0 hxi i hj) (constBM_size J _ hb0 hxi i hj) fun cb hcb => ?_
  refine tb (fun cx : ℚ => sizeQ cx ≤ Scoef Sx J)
    (coefBM_time_le' J _ Ncb hNc hxi i hj bv.1 bv.2.1)
    (coefBM_size J _ hxi i hj bv.1 bv.2.1) fun cx hcx => ?_
  refine tb (fun kk : ℚ => sizeQ kk ≤ SK) (read2_le hN _ _ _) (hK _ _) fun kk hkk => ?_
  refine tb (fun X : ℚ => sizeQ X ≤ Scoef Sx J + SK)
    (mulQ_tle (U := Srt SW SK Sx Sb0 J) (by omega) (by omega))
    ((sizeQ_mul_le _ _).trans (by omega)) fun X hX => ?_
  refine tb (fun CX : ℚ => sizeQ CX ≤ Scb Sb0 Sx J + (Scoef Sx J + SK))
    (mulQ_tle (U := Srt SW SK Sx Sb0 J) (by omega) (by omega))
    ((sizeQ_mul_le _ _).trans (by omega)) fun CX hCX => ?_
  exact mulQ_tle (by omega) (by omega)

/-- Size bound of an entry of the right-hand side of (3.10). -/
def SRC (Ns d J SW SK Sx Sb0 : ℕ) : ℕ := S3 Ns (d + 1) J (Srt SW SK Sx Sb0 J)

/-- Time bound of an entry of the right-hand side of (3.10). -/
def tCR (Ns d Ncb SW SK Sx Sb0 J : ℕ) : ℕ :=
  ixC Ncb + T3 Ns (d + 1) J (tCRT Ns d Ncb SW SK Sx Sb0 J) (Srt SW SK Sx Sb0 J) +
    (2 * SRC Ns d J SW SK Sx Sb0 + 1) ^ 2

theorem checkRhsEntryM_size (J : ℕ) {Ns : ℕ} (hN : N ≤ Ns) (b0 : ℚ) (W : Fin N → ℚ)
    (Kl : Fin N → Fin N → ℚ) (x : Fin N → Fin (d + 1) → ℚ) {SW SK Sx Sb0 : ℕ}
    (hb0 : sizeQ b0 ≤ Sb0) (hW : ∀ k, sizeQ (W k) ≤ SW) (hK : ∀ k k', sizeQ (Kl k k') ≤ SK)
    (hx : ∀ k i, sizeQ (x k i) ≤ Sx) (v : Fin ((d + 1) * (J * N))) :
    sizeQ (checkRhsEntryM J b0 W Kl x v).val ≤ SRC Ns d J SW SK Sx Sb0 := by
  unfold checkRhsEntryM
  simp only [val_bind', negQ_val, sizeQ_neg]
  exact sum3_size hN _ fun k i j => checkRhsTermM_size J b0 W Kl x hb0 hW hK hx _ k i j

theorem checkRhsEntryM_time_le (J : ℕ) {Ns Ncb : ℕ} (hN : N ≤ Ns)
    (hNc : (d + 1) * (J * N) ≤ Ncb) (b0 : ℚ) (W : Fin N → ℚ) (Kl : Fin N → Fin N → ℚ)
    (x : Fin N → Fin (d + 1) → ℚ) {SW SK Sx Sb0 : ℕ} (hb0 : sizeQ b0 ≤ Sb0)
    (hW : ∀ k, sizeQ (W k) ≤ SW) (hK : ∀ k k', sizeQ (Kl k k') ≤ SK)
    (hx : ∀ k i, sizeQ (x k i) ≤ Sx) (v : Fin ((d + 1) * (J * N))) :
    (checkRhsEntryM J b0 W Kl x v).time ≤ tCR Ns d Ncb SW SK Sx Sb0 J := by
  unfold checkRhsEntryM blkM
  refine le_trans (b := ixC Ncb + (T3 Ns (d + 1) J (tCRT Ns d Ncb SW SK Sx Sb0 J)
    (Srt SW SK Sx Sb0 J) + (2 * SRC Ns d J SW SK Sx Sb0 + 1) ^ 2)) ?_ (by unfold tCR; omega)
  refine tbT (by rw [ixM_time]; exact ixC_mono hNc) fun bv => ?_
  refine tb (fun S : ℚ => sizeQ S ≤ SRC Ns d J SW SK Sx Sb0)
    (sum3_time hN _ (fun k i j => checkRhsTermM_time_le J hN hNc b0 W Kl x hb0 hW hK hx bv k i j)
      (fun k i j => checkRhsTermM_size J b0 W Kl x hb0 hW hK hx bv k i j))
    (sum3_size hN _ fun k i j => checkRhsTermM_size J b0 W Kl x hb0 hW hK hx bv k i j)
    fun S hS => negQ_tle hS

end Entries

end CriticalCounting.Walks.Cost
