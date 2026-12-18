import CriticalCounting.Walks.Cost.HCClosed2
import CriticalCounting.Walks.HardCore.BridgeMain

/-!
# Walks/Cost/HCHeadline: the quasipolynomial time bound of the hard-core algorithm

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026),
Theorem 1, part 2: "For `λ = d^d/(d−1)^{d+1}`, the time for `Z_HC` is
`exp(O_Δ((1+log((n+2)/ε))^{C_Δ}))`", and §3.3: "This proves the deterministic quasipolynomial
bound given Proposition 3.1."

## Main results

* `hcAlgM_time_closed`: for `Δ ≥ 3` there is `c` (depending only on `Δ`) such that, whenever the
  driver satisfies the acceptance condition with an order bound `Lst` (a trial of order `≤ Lst`
  is accepted, or none is and the order cap is `≤ Lst` — the condition `hacc` of HC-cost-pre's
  `hcAlgPM_time_le_of_accept`, part 1 of HC-bridge's `DriverBound`),
  `time(hcAlgM G Δ ε) ≤ 2^{c (Z+1)²} + tAccQ (sizeQ ε)`, `Z = Lst + size(n+2) + gridExp ε`.
* `hcAlgM_quasipoly_of_accept`: with `Lst ≤ C (1 + log((n+2)/ε))^K`,
  `time ≤ exp(C' (1 + log((n+2)/ε))^{K'}) + tAccQ (sizeQ ε)`.
* **`hcAlgM_quasipoly`** (the headline): under Proposition 3.1 (`Prop31 (Δ − 1)`, HC-complete's
  statement), via HC-bridge's `Alg.hcAlg_accept_polylog`:
  `∃ C' K', ∀ n, ∀ G on Fin n of maximum degree ≤ Δ, ∀ rational 0 < ε < 1,`
  `(hcAlgM G Δ ε).val = Alg.hcAlg G Δ ε` and
  `time(hcAlgM G Δ ε) ≤ exp(C' (1 + log((n+2)/ε))^{K'}) + tAccQ(sizeQ ε)`.

## Deviation from the paper's statement

The additive term `tAccQ (sizeQ ε) = 3(s+5)² + 2s + 9 + (s+9)²`, `s = sizeQ ε` (the bit length
of the input accuracy), is the cost of reading `ε` and rounding it down to `2^{-gridExp ε}`
("We use an accuracy of the form `2^{-k}`, rounding down within a factor two if necessary").
It cannot be absorbed into `exp(C'(1+log((n+2)/ε))^{K'})`: an `ε` close to `1/2` with a huge
denominator has small `log(1/ε)` but large bit length.  For `ε = 2^{-k}` it is `O(k²)`.
Everything after the rounding depends on `ε` only through `gridExp ε ≤ log₂(1/ε) + 1`.

## Scope and cost-model caveats (final audit, 2026-12-14)

* **Conditional here; discharged elsewhere.** The time bound below assumes `Prop31 (Δ − 1)` (Proposition 3.1),
  passed as a hypothesis. Since 2026-12-17 the proposition is proved (`Walks.Prop31.Final.prop31`) and the
  unconditional bound is `Walks.Prop31.Final.hcAlgM_quasipoly_unconditional` (with accuracy:
  `Walks.Prop31.hardcore_qptas`). The remarks that follow describe this conditional statement.  Being a hypothesis, not an axiom, it does not appear in
  `#print axioms`.  Without it no time bound is proved: the driver may run every trial up to the cap
  `ordCap` before the brute-force fallback (the trials alone may cost `2^{O((n + log(1/ε))²)}`).
* **Cost model.** `time` is the charged cost of the monadic mirror `hcAlgM` in the `TimeM` writer
  monad (`Ising/Cost/TimeM.lean`), tied to `Alg.hcAlg` by `hcAlgM_val`; it is not a statement about
  compiled code or a Turing machine.  Known undercharges, all polynomial in `n` and so irrelevant to
  the quasipolynomial bound: the port table `portNum` is passed as free data; adjacency queries in the
  degree check are charged `size n + 1`; port lookups and alive-set operations are charged a declared
  constant `gU = (n+1)(d+2)²`; in `lvlOnM` some reads of the tabulated sample `T` (pull table, kernel
  tables) are plain function applications (free), up to about `4N³` unbilled reads per level.
* `C'`, `K'` are existential (from the constants of Proposition 3.1 and the closure tactic).
-/

namespace CriticalCounting.Walks.Cost

open CriticalCounting CriticalCounting.Ising.Cost Finset
open CriticalCounting.Walks.HardCore CriticalCounting.Walks.HardCore.Arith

section Raw

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- **The natural-number closed form.** -/
theorem hcAlgM_time_closed {Δ : ℕ} (hΔ : 3 ≤ Δ) : ∃ c : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ Δ) (ε : ℚ) (Lst : ℕ),
    ((∃ lh, Alg.acceptOrder (Alg.portNum G (Δ - 1) (degOK_of_le G hΔ hdeg)) (Alg.vertList n)
        ε = some lh ∧ lh.1 ≤ Lst) ∨
      (Alg.acceptOrder (Alg.portNum G (Δ - 1) (degOK_of_le G hΔ hdeg)) (Alg.vertList n) ε = none ∧
        Alg.ordCap (Δ - 1) n ε ≤ Lst)) →
    (hcAlgM G Δ ε).time ≤ 2 ^ (c * (Z0 n ε Lst + 1) ^ 2) + tAccQ (sizeQ ε) := by
  obtain ⟨c1, h1⟩ := closed_tPre0 Δ
  obtain ⟨c2, h2⟩ := closed_tDrv (Δ - 1)
  obtain ⟨c3, h3⟩ := closed_tBrute (Δ - 1)
  refine ⟨c1 + c2 + c3 + 2, fun n G _ hdeg ε Lst hacc => ?_⟩
  have ht := hcAlgM_time_le_of_accept G hΔ hdeg ε hacc
  rw [tPre_eq] at ht
  set W := (Z0 n ε Lst + 1) ^ 2 with hW
  have hW1 : 1 ≤ W := one_le_sq _
  have a1 : tPre0 n Δ ≤ 2 ^ ((c1 + c2 + c3) * W) :=
    (h1 n ε Lst).trans (pow_le_pow_of_le (Nat.mul_le_mul_right _ (by omega)))
  have a2 : tDrv (Δ - 1) n (gridExp ε + 2) (Alg.ordCap (Δ - 1) n ε) (TbSum n (Δ - 1) ε Lst) ≤
      2 ^ ((c1 + c2 + c3) * W) :=
    (h2 n ε Lst).trans (pow_le_pow_of_le (Nat.mul_le_mul_right _ (by omega)))
  have a3 : (if Alg.acceptOrder (Alg.portNum G (Δ - 1) (degOK_of_le G hΔ hdeg)) (Alg.vertList n) ε =
      none then tBrute n (Δ - 1) else 0) ≤ 2 ^ ((c1 + c2 + c3) * W) := by
    split_ifs with hnone
    · rcases hacc with ⟨lh, hs, -⟩ | ⟨-, hcap⟩
      · rw [hs] at hnone; cases hnone
      · have hn2 : n + 2 ≤ Z0 n ε Lst + 1 := by
          have := Alg.le_ordCap (Δ - 1) n ε; unfold Z0; omega
        refine (h3 n).trans (pow_le_pow_of_le ?_)
        calc c3 * (n + 2) ^ 2 ≤ c3 * W := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn2 2)
          _ ≤ (c1 + c2 + c3) * W := Nat.mul_le_mul_right _ (by omega)
    · exact Nat.zero_le _
  have e4 : 2 ^ ((c1 + c2 + c3) * W) * 4 ≤ 2 ^ ((c1 + c2 + c3 + 2) * W) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
    exact pow_le_pow_of_le (by rw [Nat.add_mul]; nlinarith)
  omega

end Raw

/-! ## From the order bound to `exp(C'(1+log((n+2)/ε))^{K'})` -/

theorem size_le_logb (m : ℕ) (hm : 1 ≤ m) :
    ((Nat.size m : ℕ) : ℝ) ≤ Real.log m / Real.log 2 + 1 := by
  have hs : 1 ≤ Nat.size m := Nat.one_le_iff_ne_zero.mpr (by
    rw [Ne, Nat.size_eq_zero]; omega)
  have h1 : 2 ^ (Nat.size m - 1) ≤ m := Nat.lt_size.mp (by omega)
  have h2 : ((2 : ℝ) ^ (Nat.size m - 1)) ≤ (m : ℝ) := by exact_mod_cast h1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : ((Nat.size m - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log m := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h2
  have h4 : ((Nat.size m - 1 : ℕ) : ℝ) ≤ Real.log m / Real.log 2 := by
    rw [le_div_iff₀ hl2]; exact h3
  have h5 : ((Nat.size m : ℕ) : ℝ) = ((Nat.size m - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub hs]; push_cast; ring
  linarith

theorem gridExp_le_logb {ε : ℚ} (h0 : 0 < ε) (h1 : ε < 1) :
    ((gridExp ε : ℕ) : ℝ) ≤ Real.log (1 / (ε : ℝ)) / Real.log 2 + 1 := by
  have h := two_pow_gridExp_le_two_div h0 (by linarith)
  have h' : ((2 : ℝ) ^ gridExp ε) ≤ 2 / (ε : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at this; exact this
  have hε : (0 : ℝ) < ε := by exact_mod_cast h0
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : ((gridExp ε : ℕ) : ℝ) * Real.log 2 ≤ Real.log (2 / (ε : ℝ)) := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h'
  have h4 : Real.log (2 / (ε : ℝ)) = Real.log 2 + Real.log (1 / (ε : ℝ)) := by
    rw [show (2 / (ε : ℝ)) = 2 * (1 / ε) by ring, Real.log_mul (by norm_num) (by positivity)]
  rw [h4] at h3
  rw [div_add_one hl2.ne', le_div_iff₀ hl2]
  linarith

/-- `Z + 1 ≤ (|C| + 5) L^{K+1}` with `L = 1 + log((n+2)/ε) ≥ 1`. -/
theorem Z0_le_polylog {n : ℕ} {ε : ℚ} (h0 : 0 < ε) (h1 : ε < 1) {Lst : ℕ} {C : ℝ} {K : ℕ}
    (hL : (Lst : ℝ) ≤ C * (1 + Real.log ((n + 2) / (ε : ℝ))) ^ K) :
    ((Z0 n ε Lst + 1 : ℕ) : ℝ) ≤ (|C| + 5) * (1 + Real.log ((n + 2) / (ε : ℝ))) ^ (K + 1) := by
  set L := 1 + Real.log ((n + 2) / (ε : ℝ)) with hLdef
  have hε : (0 : ℝ) < ε := by exact_mod_cast h0
  have hε1 : (ε : ℝ) < 1 := by exact_mod_cast h1
  have hlogn : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
  have hloge : 0 ≤ Real.log (1 / (ε : ℝ)) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hsum : Real.log ((n + 2) / (ε : ℝ)) = Real.log ((n : ℝ) + 2) + Real.log (1 / (ε : ℝ)) := by
    rw [show ((n : ℝ) + 2) / ε = ((n : ℝ) + 2) * (1 / ε) by ring,
      Real.log_mul (by positivity) (by positivity)]
  have hL1 : 1 ≤ L := by rw [hLdef, hsum]; linarith
  have hs := size_le_logb (n + 2) (by omega)
  have hg := gridExp_le_logb h0 h1
  have hl2 : Real.log 2 > 0.69 := by
    have := Real.log_two_gt_d9; linarith
  have hk1 : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
  rw [hk1] at hs
  have hdiv : (Real.log ((n : ℝ) + 2) + Real.log (1 / (ε : ℝ))) / Real.log 2 ≤
      2 * (Real.log ((n : ℝ) + 2) + Real.log (1 / (ε : ℝ))) := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hZ : ((Z0 n ε Lst + 1 : ℕ) : ℝ) = (Lst : ℝ) + (Nat.size (n + 2) : ℝ) + (gridExp ε : ℝ) + 1 := by
    unfold Z0; push_cast; ring
  have hpow1 : L ^ K ≤ L ^ (K + 1) := pow_le_pow_right₀ hL1 (by omega)
  have hpow2 : L ≤ L ^ (K + 1) := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ (K + 1) := pow_le_pow_right₀ hL1 (by omega)
  have hpow3 : (1 : ℝ) ≤ L ^ (K + 1) := one_le_pow₀ hL1
  have hCL : C * L ^ K ≤ |C| * L ^ (K + 1) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
      (mul_le_mul_of_nonneg_left hpow1 (abs_nonneg C))
  rw [hZ]
  have e1 : Real.log ((n : ℝ) + 2) / Real.log 2 + Real.log (1 / (ε : ℝ)) / Real.log 2 =
      (Real.log ((n : ℝ) + 2) + Real.log (1 / (ε : ℝ))) / Real.log 2 := by ring
  have hLL : Real.log ((n : ℝ) + 2) + Real.log (1 / (ε : ℝ)) = L - 1 := by rw [hLdef, hsum]; ring
  nlinarith

theorem two_pow_le_exp (m : ℕ) : ((2 ^ m : ℕ) : ℝ) = Real.exp (m * Real.log 2) := by
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]; push_cast; ring

/-- **Quasipolynomial time from a polylogarithmic order bound.** -/
theorem hcAlgM_quasipoly_of_accept {Δ : ℕ} (hΔ : 3 ≤ Δ) {C : ℝ} {K : ℕ}
    (hB : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ Δ)
      (ε : ℚ), 0 < ε → ε < 1 → ∃ Lst : ℕ,
        (Lst : ℝ) ≤ C * (1 + Real.log ((n + 2) / (ε : ℝ))) ^ K ∧
        ((∃ lh, Alg.acceptOrder (Alg.portNum G (Δ - 1) (degOK_of_le G hΔ hdeg)) (Alg.vertList n)
            ε = some lh ∧ lh.1 ≤ Lst) ∨
          (Alg.acceptOrder (Alg.portNum G (Δ - 1) (degOK_of_le G hΔ hdeg)) (Alg.vertList n) ε =
            none ∧ Alg.ordCap (Δ - 1) n ε ≤ Lst))) :
    ∃ (C' : ℝ) (K' : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ Δ) → ∀ ε : ℚ, 0 < ε → ε < 1 →
        ((hcAlgM G Δ ε).time : ℝ) ≤
          Real.exp (C' * (1 + Real.log ((n + 2) / (ε : ℝ))) ^ K') + tAccQ (sizeQ ε) := by
  obtain ⟨c, hc⟩ := hcAlgM_time_closed hΔ
  refine ⟨c * Real.log 2 * (|C| + 5) ^ 2, 2 * (K + 1), fun n G _ hdeg ε h0 h1 => ?_⟩
  obtain ⟨Lst, hLst, hacc⟩ := hB n G hdeg ε h0 h1
  have ht := hc n G hdeg ε Lst hacc
  have ht' : ((hcAlgM G Δ ε).time : ℝ) ≤ ((2 ^ (c * (Z0 n ε Lst + 1) ^ 2) : ℕ) : ℝ) +
      (tAccQ (sizeQ ε) : ℝ) := by exact_mod_cast ht
  refine ht'.trans (add_le_add ?_ le_rfl)
  rw [two_pow_le_exp]
  apply Real.exp_le_exp.mpr
  have hZ := Z0_le_polylog h0 h1 hLst
  set L := 1 + Real.log ((n + 2) / (ε : ℝ))
  have hZ0 : (0 : ℝ) ≤ ((Z0 n ε Lst + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hsq : (((Z0 n ε Lst + 1 : ℕ) : ℝ)) ^ 2 ≤ ((|C| + 5) * L ^ (K + 1)) ^ 2 :=
    pow_le_pow_left₀ hZ0 hZ 2
  have hl2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  calc ((c * (Z0 n ε Lst + 1) ^ 2 : ℕ) : ℝ) * Real.log 2
      = c * Real.log 2 * (((Z0 n ε Lst + 1 : ℕ) : ℝ)) ^ 2 := by push_cast; ring
    _ ≤ c * Real.log 2 * ((|C| + 5) * L ^ (K + 1)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = c * Real.log 2 * (|C| + 5) ^ 2 * L ^ (2 * (K + 1)) := by ring

/-- **Headline: the hard-core algorithm runs in quasipolynomial time, given Proposition 3.1.**
For `Δ ≥ 3` and `Prop31 (Δ − 1)` (HC-complete's statement of Proposition 3.1) there are
constants `C'`, `K'` (depending only on `Δ`) such that for every simple graph `G` on `Fin n` of
maximum degree `≤ Δ` and every rational `0 < ε < 1`, the `TimeM` mirror `hcAlgM G Δ ε` computes
`Alg.hcAlg G Δ ε` in time `≤ exp(C' (1 + log((n+2)/ε))^{K'}) + tAccQ (sizeQ ε)`, where the
last term is the cost of reading and rounding the input `ε`. -/
theorem hcAlgM_quasipoly {Δ : ℕ} (hΔ : 3 ≤ Δ) (hP31 : Prop31 (Δ - 1)) :
    ∃ (C' : ℝ) (K' : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ Δ) → ∀ ε : ℚ, 0 < ε → ε < 1 →
        (hcAlgM G Δ ε).val = Alg.hcAlg G Δ ε ∧
        ((hcAlgM G Δ ε).time : ℝ) ≤
          Real.exp (C' * (1 + Real.log ((n + 2) / (ε : ℝ))) ^ K') + tAccQ (sizeQ ε) := by
  obtain ⟨C, K, hB⟩ := Alg.hcAlg_accept_polylog hΔ hP31
  obtain ⟨C', K', hQ⟩ := hcAlgM_quasipoly_of_accept hΔ (C := C) (K := K)
    (fun n G _ hdeg ε h0 h1 => by
      obtain ⟨Lst, hL, hD⟩ := hB n G (degOK_of_le G hΔ hdeg) ε h0 h1
      have h := hD.1
      simp only [Fintype.card_fin] at h
      exact ⟨Lst, hL, h⟩)
  exact ⟨C', K', fun n G _ hdeg ε h0 h1 => ⟨hcAlgM_val G Δ ε, hQ n G hdeg ε h0 h1⟩⟩

end CriticalCounting.Walks.Cost
