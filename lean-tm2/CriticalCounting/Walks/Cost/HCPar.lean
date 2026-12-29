import CriticalCounting.Walks.Cost.HCLevelSpec
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Walks/Cost/HCPar: the trial parameters `Alg.mkPar` in the cost model

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.3:

> Put `θ = ε/(16Δ(n+2)²)`. Try `l = 1, 2, 4, …`, and for each `l` try `1 ≤ h ≤ l`. Use
> `τ = θ²/(h+1)`, `R = 4(1+A_l)²`, `ζ = (τ/R)²`.

and §3.1 (`m` the least `m ≥ 4` with `4(2/3)^m ≤ τ`; `M ≥ (H+2)² J₀/ζ²`; `H = n + 1`; `b₀`).

* `orderSearchM`, `leastOrderM` (`= Arith.leastOrder`), with time bounds (`leastOrderM_time_le`,
  `tLeast`); `leastOrder_le`: `leastOrder τ ≤ 2 sizeQ τ + 10`;
* **`mkParM`** (`mkParM_val`: `= Alg.mkPar`) with **`mkParM_time_le`** (`≤ tPar d n Se h l`,
  `Se ≥ sizeQ ε`; every rational of the computation has size `≤ UP d n Se h l`);
* `Bker_le_pow`: `B_k(m) ≤ (m+1)^k`, hence `J0_le_pow`: `J₀ = 2^d B_{4l}(H+1) ≤ 2^d (H+2)^{4l}`
  (quasipolynomial, not exponential in `n`; used for the list size `M` in `HCClosed.lean`,
  `mkPar_M_eq`).

## Deviations

* The natural numbers `16(d+1)(n+2)²` and `(d+1)(n+2)` are charged as one bundle each
  (`3(size + 1)²`, two multiplications), as `ordCapM` does in `HCDriver.lean`.
-/

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Cost

open CriticalCounting CriticalCounting.Ising.Cost TimeM Finset
open CriticalCounting.Walks.HardCore CriticalCounting.Walks.HardCore.Arith
open CriticalCounting.Walks.HardCore.Alg (Par Pred)

/-! ## The least order -/

/-- `Arith.orderSearch` in the cost model. -/
def orderSearchM (tol : ℚ) : ℕ → ℕ → TimeM ℕ
  | m, 0 => pure m
  | m, k + 1 => do
    let p ← powQ (2 / 3) m
    let f ← mulQ 4 p
    let c ← hc_leQ f tol
    if c then pure m else orderSearchM tol (m + 1) k

theorem orderSearchM_val (tol : ℚ) : ∀ m k, (orderSearchM tol m k).val = orderSearch tol m k
  | m, 0 => rfl
  | m, k + 1 => by
    simp only [orderSearchM, val_bind', powQ_val, mulQ_v, leQ_v, orderSearch]
    by_cases h : 4 * (2 / 3 : ℚ) ^ m ≤ tol
    · simp only [h, decide_true, if_true, pure_v]
    · simp only [h, decide_false, Bool.false_eq_true, if_false]
      exact orderSearchM_val tol (m + 1) k

theorem sizeQ_two_thirds : sizeQ (2 / 3 : ℚ) = 4 := by
  have h1 : (2 / 3 : ℚ) = mkRat 2 3 := by norm_num [Rat.mkRat_eq_div]
  unfold sizeQ; rw [h1]; simp [Rat.mkRat_eq_divInt]; decide

theorem sizeQ_four : sizeQ (4 : ℚ) = 4 := by decide

/-- The cost of one test `4(2/3)^m ≤ tol` with `m ≤ Mx`, `sizeQ tol ≤ St`. -/
def tOrd1 (Mx St : ℕ) : ℕ := Mx * ((Mx + 1) * 4 + 3) ^ 2 + (4 * Mx + 7) ^ 2 + (4 * Mx + 11 + St) ^ 2

theorem orderSearchM_time_le (tol : ℚ) {St Mx : ℕ} (hs : sizeQ tol ≤ St) :
    ∀ m k, m + k ≤ Mx → (orderSearchM tol m k).time ≤ k * tOrd1 Mx St
  | m, 0, _ => by simp [orderSearchM]
  | m, k + 1, hmk => by
    simp only [orderSearchM, time_bind', powQ_val, mulQ_v, leQ_v]
    have h1 := powQ_time (2 / 3 : ℚ) m
    rw [sizeQ_two_thirds] at h1
    have hp := sizeQ_pow_le (2 / 3 : ℚ) m
    rw [sizeQ_two_thirds] at hp
    have h1' : m * ((m + 1) * 4 + 3) ^ 2 ≤ Mx * ((Mx + 1) * 4 + 3) ^ 2 :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
    have h2 : (mulQ 4 ((2 / 3 : ℚ) ^ m)).time ≤ (4 * Mx + 7) ^ 2 := by
      show (sizeQ 4 + sizeQ ((2 / 3 : ℚ) ^ m) + 1) ^ 2 ≤ _
      rw [sizeQ_four]; exact Nat.pow_le_pow_left (by omega) 2
    have hf := sizeQ_mul_le (4 : ℚ) ((2 / 3 : ℚ) ^ m)
    rw [sizeQ_four] at hf
    have h3 : (hc_leQ (4 * (2 / 3 : ℚ) ^ m) tol).time ≤ (4 * Mx + 11 + St) ^ 2 := by
      show (sizeQ (4 * (2 / 3 : ℚ) ^ m) + sizeQ tol + 1) ^ 2 ≤ _
      exact Nat.pow_le_pow_left (by omega) 2
    have ih := orderSearchM_time_le tol hs (Mx := Mx) (m + 1) k (by omega)
    have hone : (powQ (2 / 3 : ℚ) m).time + (mulQ 4 ((2 / 3 : ℚ) ^ m)).time +
        (hc_leQ (4 * (2 / 3 : ℚ) ^ m) tol).time ≤ tOrd1 Mx St := by
      unfold tOrd1; omega
    rw [Nat.succ_mul]
    rcases decide (4 * (2 / 3 : ℚ) ^ m ≤ tol) with _ | _
    · simp only [Bool.false_eq_true, if_false]; omega
    · simp only [if_true, time_pure]; omega

/-- `Arith.leastOrder` in the cost model. -/
def leastOrderM (tol : ℚ) : TimeM ℕ := do
  let g ← gridExpM tol
  let k ← mulN 2 g
  orderSearchM tol 4 k

theorem leastOrderM_val (tol : ℚ) : (leastOrderM tol).val = leastOrder tol := by
  simp only [leastOrderM, val_bind', gridExpM_val, mulN_v, orderSearchM_val, leastOrder]

/-- The time bound of `leastOrder` (`sizeQ tol ≤ St`). -/
def tLeast (St : ℕ) : ℕ :=
  3 * (St + 5) ^ 2 + (Nat.size (St + 3) + 4) ^ 2 + (2 * St + 6) * tOrd1 (2 * St + 10) St

theorem leastOrderM_time_le (tol : ℚ) {St : ℕ} (hs : sizeQ tol ≤ St) :
    (leastOrderM tol).time ≤ tLeast St := by
  simp only [leastOrderM, time_bind', gridExpM_val, mulN_v]
  have h1 := (gridExpM_time_le tol).trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left
    (by omega : sizeQ tol + 5 ≤ St + 5) 2))
  have hg := gridExp_le_sizeQ tol
  have h2 : (mulN 2 (gridExp tol)).time ≤ (Nat.size (St + 3) + 4) ^ 2 := by
    show (sizeN 2 + sizeN (gridExp tol) + 1) ^ 2 ≤ _
    have : sizeN 2 = 2 := by decide
    rw [this]; unfold sizeN
    exact Nat.pow_le_pow_left (by have := size_mono (show gridExp tol ≤ St + 3 by omega); omega) 2
  have h3 := orderSearchM_time_le tol hs (Mx := 2 * St + 10) 4 (2 * gridExp tol) (by omega)
  have h4 : 2 * gridExp tol * tOrd1 (2 * St + 10) St ≤ (2 * St + 6) * tOrd1 (2 * St + 10) St :=
    Nat.mul_le_mul_right _ (by omega)
  unfold tLeast
  omega

theorem leastOrder_le (tol : ℚ) : leastOrder tol ≤ 2 * sizeQ tol + 10 := by
  unfold leastOrder
  have h : ∀ m k, orderSearch tol m k ≤ m + k := by
    intro m k
    induction k generalizing m with
    | zero => simp [orderSearch]
    | succ k ih =>
      simp only [orderSearch]
      split_ifs
      · omega
      · have := ih (m + 1); omega
  have := h 4 (2 * gridExp tol)
  have := gridExp_le_sizeQ tol
  omega

/-! ## The kernel normalisation `B_k(m) ≤ (m+1)^k` -/

theorem Bker_le_pow (k m : ℕ) : Bker k m ≤ (m + 1) ^ k := by
  unfold Bker
  have h1 : ∑ j ∈ range (min k m + 1), m.choose j ≤ ∑ j ∈ range (k + 1), m ^ j :=
    (sum_le_sum fun j _ => Nat.choose_le_pow m j).trans
      (sum_le_sum_of_subset (range_subset_range.mpr (by omega)))
  have h2 : ∀ k, ∑ j ∈ range (k + 1), m ^ j ≤ (m + 1) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ]
      have h3 : m ^ (k + 1) ≤ m * (m + 1) ^ k := by
        rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) k)
      calc ∑ j ∈ range (k + 1), m ^ j + m ^ (k + 1) ≤ (m + 1) ^ k + m * (m + 1) ^ k :=
            Nat.add_le_add ih h3
        _ = (m + 1) ^ (k + 1) := by ring
  exact h1.trans (h2 k)

theorem J0_le_pow (d k H : ℕ) : Sample.J0 d k H ≤ 2 ^ d * (H + 2) ^ k :=
  Nat.mul_le_mul_left _ (Bker_le_pow k (H + 1))

/-! ## The parameters -/

/-- **`Alg.mkPar` in the cost model.** -/
def mkParM (d n : ℕ) (ε : ℚ) (h l : ℕ) : TimeM Par := do
  let N16 ← charge (16 * (d + 1) * (n + 2) ^ 2) (3 * (Nat.size (16 * (d + 1) * (n + 2) ^ 2) + 1) ^ 2)
  let Nq ← castQ N16
  let θ ← divQ ε Nq
  let θ2 ← mulQ θ θ
  let hq ← castQ (h + 1)
  let τ ← divQ θ2 hq
  let H ← addN n 1
  let base ← charge ((d + 1) * (n + 2)) (3 * (Nat.size ((d + 1) * (n + 2)) + 1) ^ 2)
  let bq ← castQ base
  let bp ← powQ bq (2 * l + 2)
  let t2 ← pow2Q l
  let a1 ← mulQ 3 t2
  let A ← mulQ a1 bp
  let A1 ← addQ 1 A
  let A2 ← mulQ A1 A1
  let R ← mulQ 4 A2
  let tR ← divQ τ R
  let ζ ← mulQ tR tR
  let k4 ← mulN 4 l
  let J ← J0M d k4 H
  let Hq ← castQ H
  let H2 ← addQ Hq 2
  let H22 ← mulQ H2 H2
  let Jq ← castQ J
  let num ← mulQ H22 Jq
  let ζ2 ← mulQ ζ ζ
  let X ← divQ num ζ2
  let M ← ceilQ X
  let m ← leastOrderM τ
  let b0 ← b0QM d τ
  pure { h := h, l := l, m := m, H := H, M := M, τ := τ, θ := θ, b0 := b0 }

/-- The rational whose ceiling is `M`. -/
def Xpar (d n : ℕ) (ε : ℚ) (h l : ℕ) : ℚ :=
  ((((n + 1 : ℕ) : ℚ) + 2) ^ 2 * (Sample.J0 d (4 * l) (n + 1) : ℚ) /
    zetaParQ (tauParQ (thetaParQ d n ε) h) (RparQ d n l) ^ 2)

theorem mkParM_val (d n : ℕ) (ε : ℚ) (h l : ℕ) : (mkParM d n ε h l).val = Alg.mkPar d n ε h l := by
  simp only [mkParM, val_bind', val_charge, castQ_v, divQ_v, mulQ_v, addN_v, powQ_val, pow2Q_val,
    addQ_v, mulN_v, J0M_val, ceilQ, leastOrderM_val, b0QM_val, pure_v]
  have eθ : ε / ((16 * (d + 1) * (n + 2) ^ 2 : ℕ) : ℚ) = thetaParQ d n ε := by
    unfold thetaParQ; push_cast; ring
  have eτ : thetaParQ d n ε * thetaParQ d n ε / ((h + 1 : ℕ) : ℚ) =
      tauParQ (thetaParQ d n ε) h := by
    unfold tauParQ; push_cast; ring
  have eR : 4 * ((1 + 3 * 2 ^ l * (((d + 1) * (n + 2) : ℕ) : ℚ) ^ (2 * l + 2)) *
      (1 + 3 * 2 ^ l * (((d + 1) * (n + 2) : ℕ) : ℚ) ^ (2 * l + 2))) = RparQ d n l := by
    unfold RparQ AcoefQ; push_cast; ring
  rw [eθ, eτ, eR]
  unfold Alg.mkPar
  simp only [Alg.Par.mk.injEq, true_and]
  refine ⟨?_, ?_⟩
  · congr 1
    unfold zetaParQ; push_cast; ring
  · trivial

/-! ## The time of `mkParM` -/

section ParTime

variable (d n Se h l : ℕ)

def s16 : ℕ := Nat.size (16 * (d + 1) * (n + 2) ^ 2)
def SthP : ℕ := Se + s16 d n + 1
def shP : ℕ := Nat.size (h + 1) + 1
def StauP : ℕ := 2 * SthP d n Se + shP h
def sbP : ℕ := Nat.size ((d + 1) * (n + 2)) + 1
def SAP : ℕ := (3 + (l + 2)) + ((2 * l + 2) * sbP d n + 2)
def SRP : ℕ := 4 + 2 * (2 * (2 * (2 + SAP d n l) + 1))
def SzetaP : ℕ := 2 * (StauP d n Se h + SRP d n l)
def sJP : ℕ := Nat.size (Sample.J0 d (4 * l) (n + 1)) + 1
def sHP : ℕ := Nat.size (n + 1) + 1
def SXP : ℕ := (2 * (2 * (sHP n + 3) + 1) + sJP d n l) + 2 * SzetaP d n Se h l
def UP : ℕ := SXP d n Se h l + SRP d n l + StauP d n Se h + SthP d n Se + Se + s16 d n + sbP d n +
  shP h + sJP d n l + sHP n + 10

/-- The time bound of `mkParM` (in the nested order of its operations). -/
def tPar : ℕ :=
  3 * (s16 d n + 1) ^ 2 + ((s16 d n + 1) + ((2 * UP d n Se h l + 1) ^ 2 +
    ((2 * UP d n Se h l + 1) ^ 2 + (shP h + ((2 * UP d n Se h l + 1) ^ 2 + ((Nat.size n + 2) +
    (3 * (Nat.size ((d + 1) * (n + 2)) + 1) ^ 2 + (sbP d n +
    ((2 * l + 2) * ((2 * l + 2 + 1) * sbP d n + 3) ^ 2 + ((2 * l + 3) +
    ((2 * UP d n Se h l + 1) ^ 2 + ((2 * UP d n Se h l + 1) ^ 2 + ((2 * UP d n Se h l + 1) ^ 2 +
    ((2 * UP d n Se h l + 1) ^ 2 + ((2 * UP d n Se h l + 1) ^ 2 + ((2 * UP d n Se h l + 1) ^ 2 +
    ((2 * UP d n Se h l + 1) ^ 2 + ((Nat.size l + 4) ^ 2 +
    (((n + 1 + 2) * (4 * (4 * (n + 1) + 12) ^ 2) + (Nat.size (4 * l) + (n + 1) + 3) + (d + 1) +
      (2 * d + 2 * (n + 1) + 4) ^ 2) +
    (sHP n + ((2 * UP d n Se h l + 1) ^ 2 + ((2 * UP d n Se h l + 1) ^ 2 + (sJP d n l +
    ((2 * UP d n Se h l + 1) ^ 2 + ((2 * UP d n Se h l + 1) ^ 2 + ((2 * UP d n Se h l + 1) ^ 2 +
    ((SXP d n Se h l + 1) ^ 2 + (tLeast (StauP d n Se h) +
    ((tLam d + tLowerSqrt (SL d + StauP d n Se h)) + 0)))))))))))))))))))))))))))))

end ParTime

theorem sizeQ_three : sizeQ (3 : ℚ) = 3 := by decide

theorem sizeQ_castQ_val (k : ℕ) : sizeQ (castQ k).val = Nat.size k + 1 := sizeQ_natCast k

theorem castQ_time_eq (k : ℕ) : (castQ k).time = Nat.size k + 1 := rfl

theorem mkParM_time_le (d n : ℕ) (ε : ℚ) (h l : ℕ) {Se : ℕ} (hε : sizeQ ε ≤ Se) :
    (mkParM d n ε h l).time ≤ tPar d n Se h l := by
  unfold mkParM tPar
  have hU : SXP d n Se h l + SRP d n l + StauP d n Se h + SthP d n Se + Se + s16 d n + sbP d n +
      shP h + sJP d n l + sHP n + 10 ≤ UP d n Se h l := le_rfl
  -- `16(d+1)(n+2)²`
  refine tb (fun N : ℕ => N = 16 * (d + 1) * (n + 2) ^ 2) le_rfl rfl fun N hN => ?_
  subst hN
  refine tb (fun x : ℚ => sizeQ x ≤ s16 d n + 1) (le_of_eq (castQ_time_eq _))
    (le_of_eq (sizeQ_castQ_val _)) fun Nq hNq => ?_
  refine tb (fun x : ℚ => sizeQ x ≤ SthP d n Se) (divQ_tle (by omega) (by omega))
    ((sizeQ_div_le _ _).trans (by unfold SthP; omega)) fun θ hθ => ?_
  refine tb (fun x : ℚ => sizeQ x ≤ 2 * SthP d n Se) (mulQ_tle (by omega) (by omega))
    ((sizeQ_mul_le _ _).trans (by omega)) fun θ2 hθ2 => ?_
  refine tb (fun x : ℚ => sizeQ x ≤ shP h) (le_of_eq (castQ_time_eq _))
    (le_of_eq (sizeQ_castQ_val _)) fun hq hhq => ?_
  refine tb (fun x : ℚ => sizeQ x ≤ StauP d n Se h) (divQ_tle (by unfold StauP at hU; omega)
    (by omega)) ((sizeQ_div_le _ _).trans (by unfold StauP; omega)) fun τ hτ => ?_
  have hadd : (addN n 1).time ≤ Nat.size n + 2 := by
    show sizeN n + sizeN 1 + 1 ≤ _; unfold sizeN; rw [size_one]
  refine tb (fun H : ℕ => H = n + 1) hadd rfl fun H hH => ?_
  subst hH
  refine tb (fun b : ℕ => b = (d + 1) * (n + 2)) le_rfl rfl fun b hb => ?_
  subst hb
  refine tb (fun x : ℚ => sizeQ x ≤ sbP d n) (le_of_eq (castQ_time_eq _))
    (le_of_eq (sizeQ_castQ_val _)) fun bq hbq => ?_
  refine tb (fun x : ℚ => sizeQ x ≤ (2 * l + 2) * sbP d n + 2)
    ((powQ_time _ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by
      have := Nat.mul_le_mul_left (2 * l + 2 + 1) hbq; omega) 2)))
    (by rw [powQ_val]; exact (sizeQ_pow_le _ _).trans (by
      have := Nat.mul_le_mul_left (2 * l + 2) hbq; omega))
    fun bp hbp => ?_
  refine tb (fun x : ℚ => sizeQ x ≤ l + 2) (le_of_eq (pow2Q_time l))
    (le_of_eq (by rw [pow2Q_val, sizeQ_two_pow])) fun t2 ht2 => ?_
  have hSA : (3 + (l + 2)) + ((2 * l + 2) * sbP d n + 2) ≤ SAP d n l := le_rfl
  have hSR : 4 + 2 * (2 * (2 * (2 + SAP d n l) + 1)) ≤ SRP d n l := le_rfl
  refine tb (fun x : ℚ => sizeQ x ≤ 3 + (l + 2)) (mulQ_tle (by rw [sizeQ_three]; omega)
    (by omega)) ((sizeQ_mul_le _ _).trans (by rw [sizeQ_three]; omega)) fun a1 ha1 => ?_
  refine tb (fun x : ℚ => sizeQ x ≤ SAP d n l) (mulQ_tle (by omega) (by omega))
    ((sizeQ_mul_le _ _).trans (by omega)) fun A hA => ?_
  refine tb (fun x : ℚ => sizeQ x ≤ 2 * (2 + SAP d n l) + 1) (addQ_tle (by rw [sizeQ_one]; omega)
    (by omega)) ((sizeQ_add_le _ _).trans (by rw [sizeQ_one]; omega)) fun A1 hA1 => ?_
  refine tb (fun x : ℚ => sizeQ x ≤ 2 * (2 * (2 + SAP d n l) + 1)) (mulQ_tle (by omega)
    (by omega)) ((sizeQ_mul_le _ _).trans (by omega)) fun A2 hA2 => ?_
  refine tb (fun x : ℚ => sizeQ x ≤ SRP d n l) (mulQ_tle (by rw [sizeQ_four]; omega)
    (by omega)) ((sizeQ_mul_le _ _).trans (by rw [sizeQ_four]; omega)) fun R hR => ?_
  refine tb (fun x : ℚ => sizeQ x ≤ StauP d n Se h + SRP d n l) (divQ_tle (by omega) (by omega))
    ((sizeQ_div_le _ _).trans (by omega)) fun tR htR => ?_
  refine tb (fun x : ℚ => sizeQ x ≤ SzetaP d n Se h l) (mulQ_tle (by omega) (by omega))
    ((sizeQ_mul_le _ _).trans (by unfold SzetaP; omega)) fun ζ hζ => ?_
  have hmul4 : (mulN 4 l).time ≤ (Nat.size l + 4) ^ 2 := by
    show (sizeN 4 + sizeN l + 1) ^ 2 ≤ _
    have : sizeN 4 = 3 := by decide
    rw [this]; unfold sizeN; exact Nat.pow_le_pow_left (by omega) 2
  refine tb (fun k : ℕ => k = 4 * l) hmul4 rfl fun k4 hk4 => ?_
  subst hk4
  refine tb (fun J : ℕ => J = Sample.J0 d (4 * l) (n + 1)) ((J0M_time_le _ _ _).trans
    (by unfold sizeN; omega)) (J0M_val _ _ _) fun J hJ => ?_
  subst hJ
  refine tb (fun x : ℚ => sizeQ x ≤ sHP n) (le_of_eq (castQ_time_eq _))
    (le_of_eq (sizeQ_castQ_val _)) fun Hq hHq => ?_
  refine tb (fun x : ℚ => sizeQ x ≤ 2 * (sHP n + 3) + 1) (addQ_tle (by omega)
    (by rw [sizeQ_two]; omega)) ((sizeQ_add_le _ _).trans (by rw [sizeQ_two]; omega))
    fun H2 hH2 => ?_
  refine tb (fun x : ℚ => sizeQ x ≤ 2 * (2 * (sHP n + 3) + 1)) (mulQ_tle
    (by unfold SXP at hU; omega) (by unfold SXP at hU; omega))
    ((sizeQ_mul_le _ _).trans (by omega)) fun H22 hH22 => ?_
  refine tb (fun x : ℚ => sizeQ x ≤ sJP d n l) (le_of_eq (castQ_time_eq _))
    (le_of_eq (sizeQ_castQ_val _)) fun Jq hJq => ?_
  refine tb (fun x : ℚ => sizeQ x ≤ 2 * (2 * (sHP n + 3) + 1) + sJP d n l)
    (mulQ_tle (by unfold SXP at hU; omega) (by omega)) ((sizeQ_mul_le _ _).trans (by omega))
    fun num hnum => ?_
  refine tb (fun x : ℚ => sizeQ x ≤ 2 * SzetaP d n Se h l) (mulQ_tle (by unfold SXP at hU; omega)
    (by unfold SXP at hU; omega)) ((sizeQ_mul_le _ _).trans (by omega)) fun ζ2 hζ2 => ?_
  refine tb (fun x : ℚ => sizeQ x ≤ SXP d n Se h l) (divQ_tle (by unfold SXP at hU; omega)
    (by unfold SXP at hU; omega)) ((sizeQ_div_le _ _).trans (by unfold SXP; omega))
    fun X hX => ?_
  refine tbT (by show (sizeQ X + 1) ^ 2 ≤ _; exact Nat.pow_le_pow_left (by omega) 2) fun M => ?_
  refine tbT (leastOrderM_time_le τ hτ) fun m => ?_
  refine tbT (by
    refine (b0QM_time_le d τ).trans ?_
    exact Nat.add_le_add_left (tLowerSqrt_mono (by omega)) _) fun b0 => ?_
  exact le_of_eq rfl

end CriticalCounting.Walks.Cost
