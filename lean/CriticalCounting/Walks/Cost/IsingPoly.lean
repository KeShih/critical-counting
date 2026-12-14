import CriticalCounting.Walks.Cost.IsingPolySizes

/-!
# Walks/Cost/IsingPoly: the Ising algorithm runs in polynomial time (Theorem 1.1(1), time)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026),
Theorem 1.1(1): "For rational `|t_e| ≤ 1/d` of either sign, the time for `Z_I` is polynomial in
the input length and `1/ε`", and §2, last paragraph: "All arithmetic and comparisons therefore
take polynomial bit time in the input size and `1/ε`. This proves the Ising FPTAS."

## Input-size convention

For `G : QMultigraph (Fin n) (Fin m)` (endpoints `fst snd : Fin m → Fin n`, rational parameters
`t : Fin m → ℚ`) and the accuracy `ε : ℚ`:

  `inputSize G ε = n + m + ∑_e sizeQ (t_e) + sizeQ ε`,

where `sizeQ q = size |num q| + size (den q)` is the bit size of the cost model
(`Ising/Cost/TimeM.lean`).  (The endpoints of an edge take `O(log n)` bits; they are dominated by
the term `n + m`.)  The time bound is stated in `X = inputSize G ε + ⌈1/ε⌉`.

## Main results

* `isingPoly Δ X = 130000 · Rb^14 · Ub^7 · Zb^3` evaluated at `Y = X + 2`, with
  - `Rb Δ Y = 5000 (Δ+1)² (Y+Δ+4)²` (bound for all small counts: `n`, `m`, ports, darts, the
    oracle price, `J`),
  - `Ub Δ Y = 8 Δ³ (64 Δ⁵)^Δ Y^{5Δ+1}` (bound for the compression size `M`),
  - `Zb Δ Y = 5000 (Δ+1)³ (Y+Δ+10)` (bound for all bit-size budgets);
  for fixed `Δ` this is a polynomial in `X` of degree `28 + 7(5Δ+1) + 3 = 35Δ + 38`.
* **`isingAlgM_time_poly`**: for `3 ≤ Δ`, `G.Fits Δ` (maximum degree `≤ Δ`), `|t_e| ≤ 1/(Δ−1)`
  and `0 < ε`: `(isingAlgM G Δ ε).time ≤ isingPoly Δ (inputSize G ε + ⌈1/ε⌉)`.
* `isingAlgM_time_reject`: on inputs failing the check `3 ≤ Δ ∧ G.Fits Δ` the time is
  `≤ checkCost n m Δ` (cubic in `n + m + Δ`).
* **`ising_fptas`**: with `IsingFinal.isingAlgM_val` (`(isingAlgM G Δ ε).val = isingAlg G Δ ε`)
  and `Final.isingAlg_correct`: accuracy `|Ẑ/Z − 1| ≤ ε` and the time bound together — the
  deterministic FPTAS of Theorem 1.1(1).

## Deviations

* The degree `35Δ + 38` is far from optimal (crude bounds throughout); the paper only claims
  "polynomial".  For fixed `Δ` the coefficient `130000 · …` is an explicit constant.
* The bit size of `ε` is part of the input size (the algorithm divides by `ε`).
* Input-size convention: the graph contributes `n + m` (vertices and edges; the `O(m log n)`
  bits of the endpoint table are not counted separately — every read of an endpoint is charged
  its index by `readF`, and all such charges are covered by the bound).
-/

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Cost

namespace IsingRun

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Final
open IsingNet Finset

/-! ## The input size and the bounds -/

variable {n m : ℕ}

/-- **The input size**: `n + m + ∑_e sizeQ (t_e) + sizeQ ε`. -/
def inputSize (G : QMultigraph (Fin n) (Fin m)) (ε : ℚ) : ℕ :=
  n + m + (∑ e, sizeQ (G.t e)) + sizeQ ε

/-- The bound for the small counts. -/
def Rb (Δ Y : ℕ) : ℕ := 5000 * (Δ + 1) ^ 2 * (Y + Δ + 4) ^ 2

/-- The bound for the compression size `M`. -/
def Ub (Δ Y : ℕ) : ℕ := 8 * Δ ^ 3 * (64 * Δ ^ 5) ^ Δ * Y ^ (5 * Δ + 1)

/-- The bound for the bit-size budgets. -/
def Zb (Δ Y : ℕ) : ℕ := 5000 * (Δ + 1) ^ 3 * (Y + Δ + 10)

/-- **The polynomial** `P_Δ(X)` (degree `35Δ + 38` in `X` for fixed `Δ`). -/
def isingPoly (Δ X : ℕ) : ℕ :=
  130000 * Rb Δ (X + 2) ^ 14 * Ub Δ (X + 2) ^ 7 * Zb Δ (X + 2) ^ 3

theorem size_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    Nat.size (∏ i ∈ s, f i) ≤ (∑ i ∈ s, Nat.size (f i)) + 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have := size_mul_le (f a) (∏ i ∈ s, f i)
    omega

theorem size_le_self' (x : ℕ) : Nat.size x ≤ x := size_le_self x

section Bounds

variable (G : QMultigraph (Fin n) (Fin m)) {Δ : ℕ} {ε : ℚ}

theorem nm_le_Y : n + m + 2 ≤ inputSize G ε + ⌈1 / ε⌉₊ + 2 := by
  unfold inputSize; omega

theorem t_le_Y (e : Fin m) : sizeQ (G.t e) ≤ inputSize G ε + ⌈1 / ε⌉₊ + 2 := by
  have := Finset.single_le_sum (f := fun e => sizeQ (G.t e)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ e)
  unfold inputSize; omega

theorem eps_le_Y : sizeQ ε ≤ inputSize G ε + ⌈1 / ε⌉₊ + 2 := by unfold inputSize; omega

theorem ceil_le_Y : ⌈1 / ε⌉₊ ≤ inputSize G ε + ⌈1 / ε⌉₊ + 2 := by omega

theorem tDen_size_le_Y : Nat.size (tDen G) ≤ inputSize G ε + ⌈1 / ε⌉₊ + 2 := by
  unfold tDen
  refine (size_finset_prod _ _).trans ?_
  have : ∑ e, Nat.size (G.t e).den ≤ ∑ e, sizeQ (G.t e) :=
    Finset.sum_le_sum fun e _ => by unfold sizeQ; omega
  unfold inputSize; omega

end Bounds

section Counts

variable {n m Δ Y : ℕ} {ε : ℚ}

theorem dartCount_le (hn : n ≤ Y) (hm : m ≤ Y) (hΔ : 1 ≤ Δ) : dartCount n m Δ ≤ 2 * Δ * Y := by
  unfold dartCount
  have h1 : n * (Δ - 1) ≤ Y * (Δ - 1) := Nat.mul_le_mul_right _ hn
  have h2 : Y * (Δ - 1) + Y = Y * Δ := by
    have : Δ - 1 + 1 = Δ := by omega
    calc Y * (Δ - 1) + Y = Y * (Δ - 1 + 1) := by ring
      _ = Y * Δ := by rw [this]
  nlinarith

theorem errDen_le (hn : n ≤ Y) (hm : m + 1 ≤ Y) (hΔ : 1 ≤ Δ) :
    errDen n m Δ ≤ 64 * Δ ^ 5 * Y ^ 4 := by
  rw [errDen_eq]
  have hD := dartCount_le (n := n) (m := m) (Δ := Δ) hn (by omega) hΔ
  unfold dartCount at hD
  calc 16 * (Δ - 1) ^ 2 * (n * Δ) * (2 * (n * (Δ - 1) + m)) ^ 2 * (m + 1) ≤
      16 * Δ ^ 2 * (Y * Δ) * (2 * Δ * Y) ^ 2 * Y := by gcongr; omega
    _ = 64 * Δ ^ 5 * Y ^ 4 := by ring

theorem kPar_le_mul (_hε : 0 < ε) : kPar n m Δ ε ≤ errDen n m Δ * ⌈1 / ε⌉₊ := by
  unfold kPar
  rw [Nat.ceil_le]
  push_cast
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)

theorem kPar_le (hε : 0 < ε) (hn : n ≤ Y) (hm : m + 1 ≤ Y) (hΔ : 1 ≤ Δ) (hc : ⌈1 / ε⌉₊ ≤ Y) :
    kPar n m Δ ε ≤ 64 * Δ ^ 5 * Y ^ 5 := by
  calc kPar n m Δ ε ≤ errDen n m Δ * ⌈1 / ε⌉₊ := kPar_le_mul hε
    _ ≤ 64 * Δ ^ 5 * Y ^ 4 * Y := Nat.mul_le_mul (errDen_le hn hm hΔ) hc
    _ = 64 * Δ ^ 5 * Y ^ 5 := by ring

theorem Mpar_le_Ub (hε : 0 < ε) (hn : n ≤ Y) (hm : m + 1 ≤ Y) (hΔ : 1 ≤ Δ)
    (hc : ⌈1 / ε⌉₊ ≤ Y) : Mpar n m Δ ε ≤ Ub Δ Y := by
  unfold Mpar Ub
  have hK := kPar_le hε hn hm hΔ hc
  have hD := dartCount_le (n := n) (m := m) (Δ := Δ) hn (by omega) hΔ
  calc 4 * (Δ - 1) ^ 2 * dartCount n m Δ * kPar n m Δ ε ^ Δ ≤
      4 * Δ ^ 2 * (2 * Δ * Y) * (64 * Δ ^ 5 * Y ^ 5) ^ Δ := by gcongr; omega
    _ = 8 * Δ ^ 3 * (64 * Δ ^ 5) ^ Δ * Y ^ (5 * Δ + 1) := by
      rw [mul_pow, ← pow_mul, pow_succ]; ring

theorem size_kPar_le (hε : 0 < ε) (hn : n ≤ Y) (hm : m + 1 ≤ Y) (hΔ : 1 ≤ Δ)
    (hc : ⌈1 / ε⌉₊ ≤ Y) : Nat.size (kPar n m Δ ε) ≤ 5 * Y + 5 * Δ + 9 := by
  refine (size_mono (kPar_le hε hn hm hΔ hc)).trans ?_
  have h1 := size_mul_le (64 * Δ ^ 5) (Y ^ 5)
  have h2 := size_mul_le 64 (Δ ^ 5)
  have h3 := size_pow_le Δ 5
  have h4 := size_pow_le Y 5
  have h5 : Nat.size 64 = 7 := by decide
  have h6 := size_le_self Δ
  have h7 := size_le_self Y
  omega

theorem log_kPar_le (hε : 0 < ε) (hn : n ≤ Y) (hm : m + 1 ≤ Y) (hΔ : 1 ≤ Δ)
    (hc : ⌈1 / ε⌉₊ ≤ Y) : Nat.log 2 (kPar n m Δ ε) ≤ 5 * Y + 5 * Δ + 9 := by
  have h := size_kPar_le hε hn hm hΔ hc
  rcases Nat.eq_zero_or_pos (kPar n m Δ ε) with h0 | h0
  · rw [h0]; simp
  · have := Nat.log_lt_of_lt_pow (b := 2) (by omega) (Nat.lt_size_self (kPar n m Δ ε))
    omega

theorem Jpar_le_Rb (hε : 0 < ε) (hn : n ≤ Y) (hm : m + 1 ≤ Y) (hΔ : 1 ≤ Δ)
    (hc : ⌈1 / ε⌉₊ ≤ Y) : Jpar n m Δ ε ≤ Rb Δ Y := by
  have hL := log_kPar_le hε hn hm hΔ hc
  rw [Jpar_eq]
  unfold Rb
  calc (Δ - 1) * (1 + Δ * (Nat.log 2 (kPar n m Δ ε) + 1)) ≤
      (Δ + 1) * (1 + (Δ + 1) * (5 * (Y + Δ + 4) + 1)) := by gcongr <;> omega
    _ ≤ 5000 * (Δ + 1) ^ 2 * (Y + Δ + 4) ^ 2 := by
      obtain ⟨a, ha⟩ : ∃ a, Δ + 1 = a + 1 := ⟨Δ, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b, Y + Δ + 4 = b + 4 := ⟨Y + Δ, by omega⟩
      rw [ha, hb]
      ring_nf; omega

theorem cRun_le_Rb {T : ℕ} (hn : n + m + 2 ≤ Y) (hT : T ≤ Y) : cRun n m Δ T ≤ Rb Δ Y := by
  unfold cRun netCost wordW Rb
  calc 400 * (n + m + Δ + 2) ^ 2 + (T + (n + m + Δ + 2) + 4) ^ 2 ≤
      400 * (Y + Δ + 4) ^ 2 + (2 * (Y + Δ + 4)) ^ 2 := by gcongr <;> omega
    _ ≤ 5000 * (Δ + 1) ^ 2 * (Y + Δ + 4) ^ 2 := by
      have : 1 ≤ (Δ + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      nlinarith

theorem size_Ub_le (hΔ : 1 ≤ Δ) (hY : 2 ≤ Y) : Nat.size (Ub Δ Y) ≤ 10 * (Δ + 1) ^ 2 * Y := by
  unfold Ub
  have h1 := size_mul_le (8 * Δ ^ 3 * (64 * Δ ^ 5) ^ Δ) (Y ^ (5 * Δ + 1))
  have h2 := size_mul_le (8 * Δ ^ 3) ((64 * Δ ^ 5) ^ Δ)
  have h3 := size_mul_le 8 (Δ ^ 3)
  have h4 := size_pow_le Δ 3
  have h5 := size_pow_le (64 * Δ ^ 5) Δ
  have h6 := size_mul_le 64 (Δ ^ 5)
  have h7 := size_pow_le Δ 5
  have h8 := size_pow_le Y (5 * Δ + 1)
  have h9 : Nat.size 8 = 4 := by decide
  have h10 : Nat.size 64 = 7 := by decide
  have h11 := size_le_self Δ
  have h12 := size_le_self Y
  have k1 : Δ * Nat.size (64 * Δ ^ 5) ≤ Δ * (5 * Δ + 8) := Nat.mul_le_mul_left _ (by omega)
  have k2 : (5 * Δ + 1) * Nat.size Y ≤ (5 * Δ + 1) * Y := Nat.mul_le_mul_left _ h12
  have k3 : 3 * Nat.size Δ ≤ 3 * Δ := by omega
  nlinarith

theorem size_Rb_le (Δ Y : ℕ) : Nat.size (Rb Δ Y) ≤ 2 * Y + 4 * Δ + 25 := by
  unfold Rb
  have h1 := size_mul_le (5000 * (Δ + 1) ^ 2) ((Y + Δ + 4) ^ 2)
  have h2 := size_mul_le 5000 ((Δ + 1) ^ 2)
  have h3 := size_pow_le (Δ + 1) 2
  have h4 := size_pow_le (Y + Δ + 4) 2
  have h5 : Nat.size 5000 = 13 := by decide
  have h6 := size_le_self (Δ + 1)
  have h7 := size_le_self (Y + Δ + 4)
  omega

theorem size_fact_le (Δ : ℕ) : Nat.size (Nat.factorial (Δ - 1)) ≤ Δ ^ 2 + 1 := by
  have h1 := size_factorial_le (Δ - 1)
  have h2 := size_le_self (Δ - 1)
  have h3 : (Δ - 1) * Nat.size (Δ - 1) ≤ Δ * Δ := Nat.mul_le_mul (by omega) (by omega)
  nlinarith

end Counts

/-! ## The bound on `parBig` -/

section ParBig

variable {n m Δ Y : ℕ} {ε : ℚ}

theorem parBig_le (hε : 0 < ε) (hn : n ≤ Y) (hm : m + 1 ≤ Y) (hΔ : 1 ≤ Δ) (hc : ⌈1 / ε⌉₊ ≤ Y) :
    parBig n m Δ ε ≤ 25 * (128 * (Δ ^ 6 * Y ^ 5)) + (64 * Δ ^ 5 * Y ^ 5) ^ Δ := by
  have hD := dartCount_le (n := n) (m := m) (Δ := Δ) hn (by omega) hΔ
  unfold dartCount at hD
  have hE := errDen_le hn hm hΔ
  have hK := kPar_le hε hn hm hΔ hc
  have hL : Nat.log 2 (kPar n m Δ ε) ≤ 64 * Δ ^ 5 * Y ^ 5 := (Nat.log_le_self 2 _).trans hK
  have hY1 : 1 ≤ Y := by omega
  have hd : Δ - 1 ≤ Δ := Nat.sub_le Δ 1
  -- the base monomial `B0 = Δ⁶ Y⁵`
  have pΔ : ∀ k, k ≤ 6 → Δ ^ k ≤ Δ ^ 6 := fun k hk => Nat.pow_le_pow_right hΔ hk
  have pY : ∀ k, k ≤ 5 → Y ^ k ≤ Y ^ 5 := fun k hk => Nat.pow_le_pow_right hY1 hk
  have mono : ∀ a b, a ≤ 6 → b ≤ 5 → Δ ^ a * Y ^ b ≤ Δ ^ 6 * Y ^ 5 :=
    fun a b ha hb => Nat.mul_le_mul (pΔ a ha) (pY b hb)
  have m10 := mono 1 0 (by norm_num) (by norm_num)
  have m01 := mono 0 1 (by norm_num) (by norm_num)
  have m20 := mono 2 0 (by norm_num) (by norm_num)
  have m11 := mono 1 1 (by norm_num) (by norm_num)
  have m22 := mono 2 2 (by norm_num) (by norm_num)
  have m31 := mono 3 1 (by norm_num) (by norm_num)
  have m53 := mono 5 3 (by norm_num) (by norm_num)
  have m54 := mono 5 4 (by norm_num) (by norm_num)
  have m65 := mono 6 5 (by norm_num) (by norm_num)
  simp only [pow_zero, mul_one, one_mul, pow_one] at m10 m01 m20 m11 m22 m31 m53 m54 m65
  generalize hB : Δ ^ 6 * Y ^ 5 = B at *
  -- the terms
  have t1 : (Δ - 1) * (Δ - 1) ≤ B := by
    have : (Δ - 1) * (Δ - 1) ≤ Δ ^ 2 := by rw [sq]; exact Nat.mul_le_mul hd hd
    omega
  have t2 : n * (Δ - 1) ≤ B := by
    have : n * (Δ - 1) ≤ Δ * Y := by rw [mul_comm Δ]; exact Nat.mul_le_mul hn hd
    omega
  have t4 : n * Δ ≤ B := by
    have : n * Δ ≤ Δ * Y := by rw [mul_comm Δ]; exact Nat.mul_le_mul_right _ hn
    omega
  have t5 : 2 * (n * (Δ - 1) + m) * (2 * (n * (Δ - 1) + m)) ≤ 4 * B := by
    have : 2 * (n * (Δ - 1) + m) * (2 * (n * (Δ - 1) + m)) ≤ (2 * Δ * Y) * (2 * Δ * Y) :=
      Nat.mul_le_mul hD hD
    have e : (2 * Δ * Y) * (2 * Δ * Y) = 4 * (Δ ^ 2 * Y ^ 2) := by ring
    omega
  have t7 : 16 * ((Δ - 1) * (Δ - 1)) * (n * Δ) ≤ 16 * B := by
    have h1 : (Δ - 1) * (Δ - 1) ≤ Δ * Δ := Nat.mul_le_mul hd hd
    have h2 : n * Δ ≤ Y * Δ := Nat.mul_le_mul_right _ hn
    have : 16 * ((Δ - 1) * (Δ - 1)) * (n * Δ) ≤ 16 * (Δ * Δ) * (Y * Δ) := by gcongr
    have e : 16 * (Δ * Δ) * (Y * Δ) = 16 * (Δ ^ 3 * Y) := by ring
    omega
  have t8 : 16 * ((Δ - 1) * (Δ - 1)) * (n * Δ) * (2 * (n * (Δ - 1) + m) * (2 * (n * (Δ - 1) + m)))
      ≤ 64 * B := by
    have h1 : (Δ - 1) * (Δ - 1) ≤ Δ * Δ := Nat.mul_le_mul hd hd
    have h2 : n * Δ ≤ Y * Δ := Nat.mul_le_mul_right _ hn
    have : 16 * ((Δ - 1) * (Δ - 1)) * (n * Δ) * (2 * (n * (Δ - 1) + m) * (2 * (n * (Δ - 1) + m)))
        ≤ 16 * (Δ * Δ) * (Y * Δ) * ((2 * Δ * Y) * (2 * Δ * Y)) := by gcongr
    have e : 16 * (Δ * Δ) * (Y * Δ) * ((2 * Δ * Y) * (2 * Δ * Y)) = 64 * (Δ ^ 5 * Y ^ 3) := by ring
    omega
  have t9 : 4 * ((Δ - 1) * (Δ - 1)) * (2 * (n * (Δ - 1) + m)) ≤ 8 * B := by
    have h1 : (Δ - 1) * (Δ - 1) ≤ Δ * Δ := Nat.mul_le_mul hd hd
    have : 4 * ((Δ - 1) * (Δ - 1)) * (2 * (n * (Δ - 1) + m)) ≤ 4 * (Δ * Δ) * (2 * Δ * Y) := by
      gcongr
    have e : 4 * (Δ * Δ) * (2 * Δ * Y) = 8 * (Δ ^ 3 * Y) := by ring
    omega
  have t10 : Δ * (Nat.log 2 (kPar n m Δ ε) + 1) ≤ 65 * B := by
    have : Δ * (Nat.log 2 (kPar n m Δ ε) + 1) ≤ Δ * (64 * Δ ^ 5 * Y ^ 5 + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have e : Δ * (64 * Δ ^ 5 * Y ^ 5 + 1) = 64 * (Δ ^ 6 * Y ^ 5) + Δ := by ring
    rw [hB] at e
    omega
  have t11 : kPar n m Δ ε ^ Δ ≤ (64 * Δ ^ 5 * Y ^ 5) ^ Δ := Nat.pow_le_pow_left hK Δ
  have t12 : errDen n m Δ ≤ 64 * B := by
    have e : 64 * Δ ^ 5 * Y ^ 4 = 64 * (Δ ^ 5 * Y ^ 4) := by ring
    omega
  have t13 : Nat.log 2 (kPar n m Δ ε) ≤ 64 * B := by
    have e : 64 * Δ ^ 5 * Y ^ 5 = 64 * (Δ ^ 5 * Y ^ 5) := by ring
    have : Δ ^ 5 * Y ^ 5 ≤ B := by rw [← hB]; exact Nat.mul_le_mul (pΔ 5 (by norm_num)) le_rfl
    omega
  have hB1 : 1 ≤ B := by rw [← hB]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  unfold parBig
  omega

end ParBig

/-! ## Polynomial facts in `Δ`, `Y` -/

section PolyFacts

variable {Δ Y : ℕ}

theorem Rb_ge (Δ Y : ℕ) : 2 * ((Δ + 1) * (Y + Δ + 4)) ≤ Rb Δ Y := by
  unfold Rb
  obtain ⟨a, ha⟩ : ∃ a, Δ + 1 = a + 1 := ⟨Δ, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, Y + Δ + 4 = b + 4 := ⟨Y + Δ, by omega⟩
  rw [ha, hb]
  ring_nf; omega

theorem cRun_poly (Δ Y : ℕ) :
    400 * (Y + Δ + 4) ^ 2 + (2 * (Y + Δ + 4)) ^ 2 ≤ 5000 * (Δ + 1) ^ 2 * (Y + Δ + 4) ^ 2 := by
  obtain ⟨b, hb⟩ : ∃ b, Y + Δ + 4 = b + 4 := ⟨Y + Δ, by omega⟩
  rw [hb]
  ring_nf; omega

theorem Zb_atoms (Δ Y : ℕ) :
    30 * (10 * (Δ + 1) ^ 2 * Y + (2 * Y + 4 * Δ + 25) + Y + (Δ ^ 2 + 1) +
      (Y * Δ * (Δ ^ 2 + 1) + 1)) + 50 ≤ Zb Δ Y := by
  unfold Zb
  ring_nf; omega

theorem Zb_par (Δ Y : ℕ) : 5 * Δ ^ 2 + 5 * Δ * Y + 15 * Δ + 5 * Y + 17 ≤ Zb Δ Y := by
  unfold Zb
  ring_nf; omega

theorem Zb_lin (Δ Y : ℕ) : 5 * Y + 5 * Δ + 30 ≤ Zb Δ Y := by
  unfold Zb
  ring_nf; omega

theorem two_le_Ub (hΔ : 1 ≤ Δ) (hY : 1 ≤ Y) : 2 ≤ Ub Δ Y := by
  unfold Ub
  have h1 : 1 ≤ (64 * Δ ^ 5) ^ Δ := Nat.one_le_pow _ _ (by positivity)
  have h2 : 1 ≤ Y ^ (5 * Δ + 1) := Nat.one_le_pow _ _ (by omega)
  have h3 : 1 ≤ Δ ^ 3 := Nat.one_le_pow _ _ (by omega)
  calc 2 ≤ 8 * 1 * 1 * 1 := by norm_num
    _ ≤ 8 * Δ ^ 3 * (64 * Δ ^ 5) ^ Δ * Y ^ (5 * Δ + 1) := by gcongr

end PolyFacts

/-! ## The budget of the run -/

section Main

variable (G : QMultigraph (Fin n) (Fin m)) {Δ : ℕ} {ε : ℚ}

/-- **The budget hypotheses hold** with `R = Rb`, `U = Ub`, `Z = Zb` at `Y = X + 2`. -/
theorem budget_holds (hΔ : 3 ≤ Δ) (hε : 0 < ε) :
    Budget n m Δ (inputSize G ε + ⌈1 / ε⌉₊ + 2) ε (tDen G)
      (Rb Δ (inputSize G ε + ⌈1 / ε⌉₊ + 2)) (Ub Δ (inputSize G ε + ⌈1 / ε⌉₊ + 2))
      (Zb Δ (inputSize G ε + ⌈1 / ε⌉₊ + 2)) := by
  have hnm := nm_le_Y G (ε := ε)
  have hP := tDen_size_le_Y G (ε := ε)
  have hεY := eps_le_Y G (ε := ε)
  have hcY := ceil_le_Y G (ε := ε)
  generalize inputSize G ε + ⌈1 / ε⌉₊ + 2 = Y at *
  have hY : 2 ≤ Y := by omega
  have hn : n ≤ Y := by omega
  have hm : m + 1 ≤ Y := by omega
  have hΔ1 : 1 ≤ Δ := by omega
  have hRb := Rb_ge Δ Y
  have hRx : (Δ + 1) * (Y + Δ + 4) ≥ Y + Δ + 4 := Nat.le_mul_of_pos_left _ (by omega)
  have hRx2 : Y * Δ ≤ (Δ + 1) * (Y + Δ + 4) := by
    rw [mul_comm (Δ + 1)]; exact Nat.mul_le_mul (by omega) (by omega)
  have hD := dartCount_le (n := n) (m := m) (Δ := Δ) hn (by omega) hΔ1
  have hDR : dartCount n m Δ ≤ Rb Δ Y := by
    have : 2 * Δ * Y = 2 * (Y * Δ) := by ring
    nlinarith
  have hnVR : n * Δ ≤ Rb Δ Y := by
    have : n * Δ ≤ Y * Δ := Nat.mul_le_mul_right _ hn
    nlinarith
  have hMU := Mpar_le_Ub hε hn hm hΔ1 hcY
  -- atom sizes
  have sU := size_Ub_le hΔ1 hY
  have sR := size_Rb_le Δ Y
  have sD0 := size_fact_le Δ
  have sH : Nat.size (Nat.factorial (Δ - 1) ^ (n * Δ)) ≤ n * Δ * (Δ ^ 2 + 1) + 1 := by
    have := size_pow_le (Nat.factorial (Δ - 1)) (n * Δ)
    have := Nat.mul_le_mul_left (n * Δ) sD0
    omega
  have sM : Nat.size (Mpar n m Δ ε) ≤ Nat.size (Ub Δ Y) := size_mono hMU
  have sDc : Nat.size (dartCount n m Δ) ≤ Nat.size (Rb Δ Y) := size_mono hDR
  have sV : Nat.size (n * Δ) ≤ Nat.size (Rb Δ Y) := size_mono hnVR
  have sK : Nat.size (Δ - 1) ≤ Nat.size (Rb Δ Y) := size_mono (by omega)
  -- the atom sum and `Z`
  have hnΔ : n * Δ * (Δ ^ 2 + 1) ≤ Y * Δ * (Δ ^ 2 + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hn)
  have hA : 30 * (Nat.size (Ub Δ Y) + Nat.size (Rb Δ Y) + Y + (Δ ^ 2 + 1) +
      (n * Δ * (Δ ^ 2 + 1) + 1)) + 50 ≤ Zb Δ Y := by
    have := Zb_atoms Δ Y
    omega
  -- the generic size lemmas, instantiated
  have zSp := zSp_le (D := dartCount n m Δ) (SH := n * Δ * (Δ ^ 2 + 1) + 1) sM sDc hP sD0
  have zH := zH_le (K := Δ - 1) (SH := n * Δ * (Δ ^ 2 + 1) + 1) sM sDc hP sD0 sK sV sH
  have zG := zG_le sM sDc hP sD0 sV sH
  have zMix := zMix_le (D := dartCount n m Δ) (LR := Nat.size (Rb Δ Y))
    (SH := n * Δ * (Δ ^ 2 + 1) + 1) sM sDc hP sD0
  have zAsm := zAsm_le (SH := n * Δ * (Δ ^ 2 + 1) + 1) sM sDc hP sD0
  have zTop := zTop_le (M := Mpar n m Δ ε) (D := dartCount n m Δ) (D0 := Nat.factorial (Δ - 1))
    (SH := n * Δ * (Δ ^ 2 + 1) + 1) sM sDc hP sD0
  have zF := zF_le (SH := n * Δ * (Δ ^ 2 + 1) + 1) sM sDc hP sD0
  have zAns := zAns_le sM sDc hP sD0 sK
  have hans : ansZ n m Δ (Mpar n m Δ ε) (tDen G) ≤
      4 * Nat.size (Rb Δ Y) + 6 * Nat.size (Ub Δ Y) + 3 * (Δ ^ 2 + 1) + 3 * Y + 10 := zAns
  have hins : insZ n m Δ (Mpar n m Δ ε) (tDen G) ≤
      2 * (2 * (Δ ^ 2 + 1) + (4 * Nat.size (Rb Δ Y) + 6 * Nat.size (Ub Δ Y) + 3 * (Δ ^ 2 + 1) +
        3 * Y + 10)) + 5 := by
    unfold insZ; omega
  -- the parameters
  have hpar := parBig_le hε hn hm hΔ1 hcY
  have hsize_par : Nat.size (parBig n m Δ ε) ≤ 5 * Δ ^ 2 + 5 * Δ * Y + 15 * Δ + 5 * Y + 17 := by
    have h1 := size_mono hpar
    have h2 := size_add_le (25 * (128 * (Δ ^ 6 * Y ^ 5))) ((64 * Δ ^ 5 * Y ^ 5) ^ Δ)
    have h3 := size_mul_le 25 (128 * (Δ ^ 6 * Y ^ 5))
    have h4 := size_mul_le 128 (Δ ^ 6 * Y ^ 5)
    have h5 := size_mul_le (Δ ^ 6) (Y ^ 5)
    have h6 := size_pow_le Δ 6
    have h7 := size_pow_le Y 5
    have h8 := size_pow_le (64 * Δ ^ 5 * Y ^ 5) Δ
    have h9 := size_mul_le (64 * Δ ^ 5) (Y ^ 5)
    have h10 := size_mul_le 64 (Δ ^ 5)
    have h11 := size_pow_le Δ 5
    have e1 : Nat.size 25 = 5 := by decide
    have e2 : Nat.size 128 = 8 := by decide
    have e3 : Nat.size 64 = 7 := by decide
    have s1 := size_le_self Δ
    have s2 := size_le_self Y
    have k1 : Δ * Nat.size (64 * Δ ^ 5 * Y ^ 5) ≤ Δ * (5 * Δ + 5 * Y + 9) :=
      Nat.mul_le_mul_left _ (by omega)
    have k2 : Δ * (5 * Δ + 5 * Y + 9) = 5 * Δ ^ 2 + 5 * Δ * Y + 9 * Δ := by ring
    have k3 : 6 * Nat.size Δ ≤ 6 * Δ := by omega
    have k4 : 5 * Nat.size Y ≤ 5 * Y := by omega
    omega
  have hZpar := Zb_par Δ Y
  have hsK := size_kPar_le hε hn hm hΔ1 hcY
  have hlogK := log_kPar_le hε hn hm hΔ1 hcY
  have hsE : Nat.size (errDen n m Δ) ≤ 5 * Y + 5 * Δ + 9 := by
    refine (size_mono (errDen_le hn hm hΔ1)).trans ?_
    have h1 := size_mul_le (64 * Δ ^ 5) (Y ^ 4)
    have h2 := size_mul_le 64 (Δ ^ 5)
    have h3 := size_pow_le Δ 5
    have h4 := size_pow_le Y 4
    have h5 : Nat.size 64 = 7 := by decide
    have := size_le_self Δ
    have := size_le_self Y
    omega
  have hZ5 := Zb_lin Δ Y
  have hnsz := size_le_self n
  have hmsz := size_le_self m
  have hΔsz := size_le_self Δ
  have hc := cRun_le_Rb (n := n) (m := m) (Δ := Δ) (T := Y) (by omega) le_rfl
  have hJ := Jpar_le_Rb hε hn hm hΔ1 hcY
  have hR2 : 2 ≤ Rb Δ Y := by omega
  have hU2 := two_le_Ub hΔ1 (by omega : 1 ≤ Y)
  have hZ2 : 2 ≤ Zb Δ Y := by omega
  have hE2 : 2 * (n * Δ * Nat.size (Nat.factorial (Δ - 1)) + 1) ≤ Zb Δ Y := by
    have : n * Δ * Nat.size (Nat.factorial (Δ - 1)) ≤ n * Δ * (Δ ^ 2 + 1) :=
      Nat.mul_le_mul_left _ sD0
    omega
  exact
    { two_R := hR2
      two_U := hU2
      two_Z := hZ2
      hnV := hnVR
      hD := hDR
      hc := hc
      hJ := hJ
      hK := by omega
      hm := by omega
      hΔ := by omega
      hW := by omega
      hword := by unfold wordW; omega
      hM := hMU
      zSp := by omega
      zE := hE2
      zG := by omega
      zH := by omega
      zM := by omega
      zMix := by omega
      zAsm := by omega
      zTop := by omega
      zNV := by unfold sizeN; omega
      zF := by omega
      zA := by omega
      zIns := by omega
      zPar := by unfold sizeN; omega
      zErr := by unfold sizeN; omega
      zK := by unfold sizeN; omega
      zL := by omega
      zs1 := by unfold sizeN; omega
      zs2 := by unfold sizeN; omega
      zs3 := by unfold sizeN; omega }

/-- **Theorem 1.1(1), time.** For `3 ≤ Δ`, maximum degree at most `Δ` (`G.Fits Δ`),
`|t_e| ≤ 1/(Δ−1)` and `0 < ε`, the mirror `isingAlgM` of the Ising algorithm runs in time at most
`isingPoly Δ X` with `X = inputSize G ε + ⌈1/ε⌉`: a polynomial of degree `35Δ + 38` in `X` for
fixed `Δ`. -/
theorem isingAlgM_time_poly (ok : G.Fits Δ) (hΔ : 3 ≤ Δ)
    (ht : ∀ e, |G.t e| ≤ 1 / ((Δ - 1 : ℕ) : ℚ)) (hε : 0 < ε) :
    (isingAlgM G Δ ε).time ≤ isingPoly Δ (inputSize G ε + ⌈1 / ε⌉₊) := by
  have h1 := isingAlgM_time_le G ok hΔ ht (T := inputSize G ε + ⌈1 / ε⌉₊ + 2)
    (fun e => t_le_Y G e) hε
  have h2 := ising_le (budget_holds G hΔ hε)
  exact h1.trans h2

/-- On inputs failing the check `3 ≤ Δ ∧ G.Fits Δ` the algorithm stops after the check. -/
theorem isingAlgM_time_reject (h : ¬ (3 ≤ Δ ∧ G.Fits Δ)) :
    (isingAlgM G Δ ε).time ≤ checkCost n m Δ := by
  have hb : ¬ (certify (validM G Δ) (P := fun b => b = decide (3 ≤ Δ ∧ G.Fits Δ))
      (validM_val G Δ)).val.1 = true := by
    simp only [val_certify, validM_val, decide_eq_true_eq]; exact h
  have tV := validM_time_le G Δ
  unfold isingAlgM
  simp only [time_bind, time_certify]
  rw [dif_neg hb]
  unfold checkCost
  simp only [time_pure, add_zero]
  exact tV


/-- **Theorem 1.1(1): the deterministic FPTAS for zero-field Ising.** For `3 ≤ Δ`, maximum degree
at most `Δ`, rational `|t_e| ≤ 1/(Δ−1)` and `0 < ε < 1`, the `TimeM` program `isingAlgM G Δ ε`
returns `Ẑ` with `|Ẑ / Z_I(G) − 1| ≤ ε` (and `Z_I(G) > 0`) in time at most
`isingPoly Δ (inputSize G ε + ⌈1/ε⌉)`, a polynomial of degree `35Δ + 38`. -/
theorem ising_fptas (ok : G.Fits Δ) (hΔ : 3 ≤ Δ) (ht : ∀ e, |G.t e| ≤ 1 / ((Δ - 1 : ℕ) : ℚ))
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < G.toReal.Z ∧ |(((isingAlgM G Δ ε).val : ℚ) : ℝ) / G.toReal.Z - 1| ≤ ε ∧
      (isingAlgM G Δ ε).time ≤ isingPoly Δ (inputSize G ε + ⌈1 / ε⌉₊) := by
  rw [isingAlgM_val]
  have h := isingAlg_correct G ok hΔ ht hε0 hε1
  exact ⟨h.1, h.2, isingAlgM_time_poly G ok hΔ ht hε0⟩

end Main

end IsingRun

end CriticalCounting.Walks.Cost
