import CritFPTAS.engaDefsEng

/-!
# enga node `herdPoolM_time_le` (Node E-T-HERD: time of herding one pool)

Frozen statement: `lean/CritFPTAS/EngANodes.lean`, theorem `CritFPTAS.EngA.herdPoolM_time_le`
(v1 sub-node E-T-HERD); its type is `P_herdPoolM_time_le` (`engaDefsEng.lean`; the skeleton
checks `example : P_herdPoolM_time_le := @herdPoolM_time_le`). Proved here as
`N.herdPoolM_time_le : P_avoidM_time_le → P_engAM_vals → P_avoidRow_inv → P_herdPoolM_time_le`
(the three frozen nodes it may assume, as explicit hypotheses), and restated as
`N.herdPoolM_time_le_proof`.

Source (contact.md §5.9, quoted in the skeleton): "Engine A: at most `s` cuts × `|darts|·|Ξ|`
states × `(M_A|L|(d+2))²` Gram entries per state × an `O(s·N_D·|L|)` dynamic program." One pool
whose masses lie on the grid `1/Q` (nonnegative, total `≤ 1`), weights on `1/W` (modulus `≤ 1`),
erased sets of length `≤ e`.

## Proof

The pool `[]` costs `0`. For a pool `l = c0 :: cs` of length `n`, write
`B = n + M + r + L + |U| + e + size Q + size W + cI + ceU + ceX + 2` (the base of the statement,
a plain variable in `herdPoolM_time_le_cons`) and let `C_A` be the exponent of
`avoidM_time_le`. The mirror `herdPoolM` is seven charged stages (`time_bind`); each is bounded by
a power of `B` in its own lemma over generic values (`_s1` … `_s7`):

1. `m_t ← sumL` of the masses: `sumL_time_grid` (masses on `1/Q`, suffix sums on `(Q, n)`,
   `gsz Q n ≤ B²`): `≤ B^9`.
2. `wv ← tabF (getL; divQ c.m m_t)`: `tabF_time_le`; operand sizes `≤ B²`: `≤ B^12`.
3. `K ← tabF² (getL; getL; gramEM)`: one entry (`_gram`) is `appendM` (`|E| + |E'| + 5`) +
   `avoidM` (`avoidM_time_le` with `|F| ≤ 2e`, base `≤ B²`: `≤ B^{2 C_A}`) + `mulQ` (sizes
   `≤ gsz W 1 ≤ B²`) + `mulQ` (sizes `≤ B⁴`: the product of two weights, and the avoidance value,
   a row sum on `1/L^r` in `[0,1]` by `avoidRow_inv`, its value given by `engAM_vals`), so
   `≤ B^{2 C_A + 15}`; the table: `≤ B^{2 C_A + 23}`.
4. `idx ← hc_herdM M wv K`: `hc_herdM_time_le` with weights on the grid `Dw = m_t·Q ≤ Q`
   (`wv_i = (c_i.m Q)/(m_t Q)`, modulus `≤ 1`; `Dw = 1` if `m_t = 0`; `_wgrid`), `Bw = 1`, and the
   Gram table on `DK = W·W·L^r`, `BK = 1` (`gramE = w w' · avoid`, `engAM_vals`). The explicit
   polynomial: `tHerd s M S ≤ (s + M + S + 2)^12` (`_tHerd`, from monotonicity `_tHerd_mono` and
   the one-variable bound `_tHerd_diag`: `tHerd N N N = 57N⁴ + … ≤ 128N⁴ ≤ N^12`), and
   `n + M + herdCap + 2 ≤ B^5` (`_cap`, `size_mul_le`/`size_pow_le`): `≤ B^60`.
5. `keep ← filterL (anyL eqN) (finRange n)` with `|idx| ≤ M` (`herd_length_le`): `≤ B^8`.
6. `mm ← divQ m_t M`: `≤ B^8`.
7. `mapL (getL; countL; castQ; mulQ)` over `keep` (`|keep| ≤ n`, counts `≤ M`, `_body`): `≤ B^16`.

The sum of the seven is `≤ 7·B^{2 C_A + 60} ≤ B^{2 C_A + 63}`; so `C = 2 C_A + 63`.
Power bookkeeping uses small lemmas for a base `B ≥ 2` (`herdPoolM_time_le_one`, `_mono`, `_self`,
`_add`, `_mul`, `_op`, `_lin`, `_cmul`).

## Reuse

Previous project (`Ising/Cost/TimeM.lean`, `Walks/Cost/HCBase.lean`, `Walks/Cost/HCHerd.lean`,
`Walks/Average.lean`): `time_bind`, `time_charge`, `val_charge`, `time_pure`, `val_bind`,
`sumL_val`, `mapL_time`, `flatMapL_time`, `filterL_val`, `tabF_val`, `tabF_time_le`,
`sumL_time_grid`, `anyL_time_le`, `countL_time_le`, `countL_val`, `filterL_time_le`,
`hc_mapL_time_le`, `eqN_time`, `hc_herdM_val`, `hc_herdM_time_le`, `tHerd`, `tIter`, `herdCap`,
`herd_length_le`, `OnGrid` (`.sizeQ_le`, `.mul`, `.mono`, `.zero`, `.list_sum`), `gsz`,
`gsz_mono`, `size_mul_le`, `size_pow_le`, `size_le_self`, `size_mono`, `size_one`, `sizeQ_mul_le`,
`sizeQ_div_le`, `sizeQ_natCast`. Mathlib/core: `List.single_le_sum`, `List.sum_nonneg`,
`List.mem_map_of_mem`, `List.getD_eq_getElem?_getD`, `List.getElem?_eq_getElem`,
`Option.getD_some`, `List.getElem_mem`, `List.length_filter_le`, `List.length_finRange`,
`List.length_append`, `List.length_map`, `Int.toNat_of_nonneg`, `div_le_one`, `abs_div`,
`Nat.pow_le_pow_left`, `Nat.pow_le_pow_right`, `Nat.one_le_pow`, `pow_mul`, `pow_add`.
Negative search: no single-power bound of `tHerd`/`herdCap` exists in the previous project (it
uses them directly in `HCSampleTime`); proved here (`herdPoolM_time_le_tHerd`, `_cap`).
-/

namespace CritFPTAS.EngA.N

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM CriticalCounting.Walks.Cost
open CritFPTAS.EngA

/-! ## Power bookkeeping for a base `B ≥ 2` -/

section Pow

variable {B : ℕ}

theorem herdPoolM_time_le_one (hB : 2 ≤ B) (i : ℕ) : 1 ≤ B ^ i :=
  Nat.one_le_pow _ _ (by omega)

theorem herdPoolM_time_le_mono (hB : 2 ≤ B) {a i j : ℕ} (ha : a ≤ B ^ i) (hij : i ≤ j) :
    a ≤ B ^ j :=
  ha.trans (Nat.pow_le_pow_right (by omega) hij)

theorem herdPoolM_time_le_self (hB : 2 ≤ B) {i : ℕ} (hi : 1 ≤ i) : B ≤ B ^ i :=
  herdPoolM_time_le_mono hB (pow_one B).ge hi

theorem herdPoolM_time_le_add (hB : 2 ≤ B) {a b i : ℕ} (ha : a ≤ B ^ i) (hb : b ≤ B ^ i) :
    a + b ≤ B ^ (i + 1) := by
  rw [pow_succ]
  calc a + b ≤ B ^ i + B ^ i := Nat.add_le_add ha hb
    _ = B ^ i * 2 := by ring
    _ ≤ B ^ i * B := Nat.mul_le_mul_left _ hB

theorem herdPoolM_time_le_mul {a b i j : ℕ} (ha : a ≤ B ^ i) (hb : b ≤ B ^ j) :
    a * b ≤ B ^ (i + j) := by
  rw [pow_add]; exact Nat.mul_le_mul ha hb

/-- An operation on two operands of size `≤ B^k` costs `≤ B^(2k+4)`. -/
theorem herdPoolM_time_le_op (hB : 2 ≤ B) {a b k : ℕ} (ha : a ≤ B ^ k) (hb : b ≤ B ^ k) :
    (a + b + 1) ^ 2 ≤ B ^ (2 * k + 4) := by
  have h1 := herdPoolM_time_le_add hB (herdPoolM_time_le_add hB ha hb)
    (herdPoolM_time_le_one hB (k + 1))
  calc (a + b + 1) ^ 2 ≤ (B ^ (k + 1 + 1)) ^ 2 := Nat.pow_le_pow_left h1 2
    _ = B ^ (2 * k + 4) := by rw [← pow_mul]; ring_nf

/-- The shape `x · (y + 1) + 1` of `tabF_time_le`, `filterL_time_le`, `hc_mapL_time_le`. -/
theorem herdPoolM_time_le_lin (hB : 2 ≤ B) {x y i j : ℕ} (hx : x ≤ B ^ i) (hy : y ≤ B ^ j) :
    x * (y + 1) + 1 ≤ B ^ (i + j + 2) := by
  have h1 := herdPoolM_time_le_add hB hy (herdPoolM_time_le_one hB j)
  have h2 := herdPoolM_time_le_mul hx h1
  have h3 := herdPoolM_time_le_add hB h2 (herdPoolM_time_le_one hB (i + (j + 1)))
  rwa [show i + (j + 1) + 1 = i + j + 2 by omega] at h3

/-- A constant factor `c ≤ 2^m` costs `m` powers. -/
theorem herdPoolM_time_le_cmul (hB : 2 ≤ B) {c k m : ℕ} (hc : c ≤ 2 ^ m) :
    c * B ^ k ≤ B ^ (k + m) := by
  calc c * B ^ k ≤ B ^ m * B ^ k := Nat.mul_le_mul_right _ (hc.trans (Nat.pow_le_pow_left hB m))
    _ = B ^ (k + m) := by ring

end Pow

/-! ## The explicit polynomial of the greedy, as one power -/

/-- `tHerd` is monotone in its three arguments (all its coefficients are nonnegative). -/
theorem herdPoolM_time_le_tHerd_mono {s M S s' M' S' : ℕ} (hs : s ≤ s') (hM : M ≤ M')
    (hS : S ≤ S') : tHerd s M S ≤ tHerd s' M' S' := by
  unfold tHerd tIter
  gcongr

/-- On the diagonal, `tHerd N N N = 57N⁴ + 66N³ + 20N² + 9N + 5 ≤ 128 N⁴ ≤ N^12` (`N ≥ 2`). -/
theorem herdPoolM_time_le_tHerd_diag (N : ℕ) (hN : 2 ≤ N) : tHerd N N N ≤ N ^ 12 := by
  have h2 : tHerd N N N ≤ 128 * N ^ 4 := by
    unfold tHerd tIter
    have e1 : N ^ 3 * 2 ≤ N ^ 4 := by
      rw [pow_succ N 3]; exact Nat.mul_le_mul_left _ hN
    have e2 : N ^ 2 * 2 ≤ N ^ 3 := by
      rw [pow_succ N 2]; exact Nat.mul_le_mul_left _ hN
    have e3 : N * 2 ≤ N ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul_left _ hN
    ring_nf
    omega
  have h3 : 128 * N ^ 4 ≤ N ^ 12 := by
    have : 128 ≤ N ^ 8 := by
      calc 128 ≤ 2 ^ 8 := by norm_num
        _ ≤ N ^ 8 := Nat.pow_le_pow_left hN 8
    calc 128 * N ^ 4 ≤ N ^ 8 * N ^ 4 := Nat.mul_le_mul_right _ this
      _ = N ^ 12 := by ring
  omega

/-- `tHerd s M S ≤ (s + M + S + 2)^12`: the explicit polynomial of `hc_herdM_time_le` as one
power. -/
theorem herdPoolM_time_le_tHerd (s M S : ℕ) : tHerd s M S ≤ (s + M + S + 2) ^ 12 :=
  (herdPoolM_time_le_tHerd_mono (s' := s + M + S + 2) (M' := s + M + S + 2)
    (S' := s + M + S + 2) (by omega) (by omega) (by omega)).trans
    (herdPoolM_time_le_tHerd_diag _ (by omega))

/-! ## Grids -/

/-- The normalized weights `c.m / m_t` of a pool with masses on `1/Q` (nonnegative, total
`≤ 1`) lie on a grid `1/Dw` with `0 < Dw ≤ Q` (`Dw = m_t·Q`, or `1` if `m_t = 0`). -/
theorem herdPoolM_time_le_wgrid {X : Type} (l : List (Cand X)) (Q : ℕ) (hQ : 0 < Q)
    (hl : ∀ c ∈ l, OnGrid Q 1 c.m ∧ 0 ≤ c.m) (hsum : (l.map Cand.m).sum ≤ 1) :
    ∃ Dw : ℕ, 0 < Dw ∧ Dw ≤ Q ∧ ∀ c ∈ l, OnGrid Dw 1 (c.m / (l.map Cand.m).sum) := by
  have hnn : ∀ x ∈ l.map Cand.m, (0 : ℚ) ≤ x := fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx; exact (hl c hc).2
  have hmt0 : 0 ≤ (l.map Cand.m).sum := List.sum_nonneg hnn
  obtain ⟨b, hb, -⟩ := OnGrid.list_sum (D := Q) (B := 1) (l := l.map Cand.m) (fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx; exact (hl c hc).1)
  rcases eq_or_lt_of_le hmt0 with h0 | hpos
  · refine ⟨1, one_pos, hQ, fun c _ => ?_⟩
    rw [← h0, div_zero]
    exact (OnGrid.zero (D := 1)).mono (by norm_num)
  · have hQq : (0 : ℚ) < Q := by exact_mod_cast hQ
    have hbpos : (0 : ℚ) < b := by rw [← hb]; positivity
    have hbpos' : 0 < b := by exact_mod_cast hbpos
    have hbQ : (b : ℚ) ≤ Q := by
      rw [← hb]
      calc (l.map Cand.m).sum * (Q : ℚ) ≤ 1 * Q := mul_le_mul_of_nonneg_right hsum hQq.le
        _ = Q := one_mul _
    have hbQ' : b ≤ Q := by exact_mod_cast hbQ
    have hcast : ((b.toNat : ℕ) : ℚ) = (b : ℚ) := by
      have : ((b.toNat : ℕ) : ℤ) = b := Int.toNat_of_nonneg hbpos'.le
      exact_mod_cast this
    refine ⟨b.toNat, by omega, by omega, fun c hc => ?_⟩
    obtain ⟨⟨a, ha, -⟩, hm0⟩ := hl c hc
    refine ⟨a, ?_, ?_⟩
    · rw [hcast, ← hb, ← ha]
      field_simp
    · rw [Nat.cast_one, abs_div, abs_of_nonneg hm0, abs_of_pos hpos, div_le_one hpos]
      exact List.single_le_sum hnn _ (List.mem_map_of_mem hc)

/-- The avoidance probability is a row sum on `1/L^r` in `[0, 1]` (`avoidRow_inv`). -/
theorem herdPoolM_time_le_avoid_grid (H_avoidRow_inv : P_avoidRow_inv) {U X : Type}
    [DecidableEq U] [DecidableEq X] [Fintype U] (I : Inst U X) (F : List X) (u : U) (r : ℕ) :
    OnGrid (I.L ^ r) 1 (avoid I F u r) := by
  obtain ⟨h1, h2, -⟩ := H_avoidRow_inv I F u r
  obtain ⟨z, hz, -⟩ := OnGrid.list_sum (D := I.L ^ r) (B := 1)
    (l := (avoidRow I F u r).map Prod.snd) (fun x hx => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx; exact (h1 p hp).1)
  have h0 : 0 ≤ ((avoidRow I F u r).map Prod.snd).sum := List.sum_nonneg fun x hx => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx; exact (h1 p hp).2
  refine ⟨z, hz, ?_⟩
  unfold avoid
  rw [abs_of_nonneg h0]
  exact_mod_cast h2

theorem herdPoolM_time_le_appendM_time {X : Type} (E E' : List X) :
    (appendM E E').time = E.length + E'.length + 5 := by
  simp [appendM, flatMapL_time, mapL_time]
  omega

theorem herdPoolM_time_le_appendM_val {X : Type} (E E' : List X) :
    (appendM E E').val = E ++ E' := by
  simp [appendM]

/-- One record of the output (stage 7): read the candidate, count its multiplicity in `idx`
(`|idx| ≤ M`), cast it and scale by `mm` (size `≤ B^3`). -/
theorem herdPoolM_time_le_body {U X : Type} {B n M : ℕ} (hB : 2 ≤ B) (hn : n ≤ B)
    (hM : M + 1 ≤ B) (l : List (Cand X)) (c0 : Cand X) (u : U) (idx : List (Fin n))
    (hidx : idx.length ≤ M) (mm : ℚ) (hmm : sizeQ mm ≤ B ^ 3) (i : Fin n) :
    (do
      let c ← getL l i.val c0
      let cnt ← countL (fun k => eqN k.val i.val) idx
      let cq ← castQ cnt
      let m' ← mulQ cq mm
      pure (⟨u, c.E, c.w, m'⟩ : Rec U X) : TimeM (Rec U X)).time ≤ B ^ 13 := by
  simp only [time_bind, getL, time_charge, val_charge, castQ, mulQ, time_pure, add_zero]
  have hcnt : (countL (fun k => eqN k.val i.val) idx).val ≤ M := by
    rw [countL_val]; exact (List.length_filter_le _ _).trans hidx
  have hct : (countL (fun k => eqN k.val i.val) idx).time ≤ idx.length * (2 * B + 2) + 2 :=
    countL_time_le _ (c := 2 * B) (fun k => by
      simp only [eqN_time, sizeN]
      have h1 := size_le_self k.val
      have h2 := size_le_self i.val
      have := k.isLt
      have := i.isLt
      omega) idx
  set cnt := (countL (fun k => eqN k.val i.val) idx).val
  have hBB : 2 * B ≤ B * B := Nat.mul_le_mul_right _ hB
  have hB4 : 4 ≤ B * B := Nat.mul_le_mul hB hB
  have hB10 : B * B * (B * B) ≤ B ^ 10 := by
    have : B * B * (B * B) = B ^ 4 := by ring
    rw [this]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have h44 : 4 * (B * B) ≤ B * B * (B * B) := Nat.mul_le_mul_right _ hB4
  have hself : B ≤ B * B := Nat.le_mul_of_pos_left _ (by omega)
  have hsc : sizeQ (cnt : ℚ) ≤ B ^ 3 := by
    rw [sizeQ_natCast]
    have := size_le_self cnt
    exact (show Nat.size cnt + 1 ≤ B by omega).trans (herdPoolM_time_le_self hB (by omega))
  have t4 := herdPoolM_time_le_op hB hsc hmm
  have t1 : (i : ℕ) + 1 ≤ B := by have := i.isLt; omega
  have t2 : idx.length * (2 * B + 2) ≤ B * (2 * B + 2) := Nat.mul_le_mul_right _ (by omega)
  have e2 : B * (2 * B + 2) = 2 * (B * B) + 2 * B := by ring
  have t3 : sizeN cnt ≤ cnt := size_le_self cnt
  have t5 : B ^ (2 * 3 + 4) ≤ B ^ 10 := le_rfl
  have h4 : 4 * B ^ 10 ≤ B ^ 13 :=
    (herdPoolM_time_le_cmul hB (k := 10) (m := 2) (by norm_num)).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  omega

/-! ## The seven stages, each over generic values -/

theorem herdPoolM_time_le_getD_mem {α : Type} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem _

/-- Stage 1: the pool total. -/
theorem herdPoolM_time_le_s1 {X : Type} {B : ℕ} (hB : 2 ≤ B) (l : List (Cand X)) (Q : ℕ)
    (hQ : 0 < Q) (hl : ∀ c ∈ l, OnGrid Q 1 c.m) (hn : l.length ≤ B)
    (hg : gsz Q (l.length * 1) ≤ B ^ 2) :
    (sumL (fun c : Cand X => (pure c.m : TimeM ℚ)) l).time ≤ B ^ 9 := by
  have h0 := sumL_time_grid (fun c : Cand X => (pure c.m : TimeM ℚ)) l hQ (c := 0)
    (fun a _ => le_of_eq rfl) (fun a ha => hl a ha)
  have h1 : (2 * gsz Q (l.length * 1) + 1) ^ 2 ≤ B ^ 8 := by
    have := herdPoolM_time_le_op hB hg hg
    rw [← two_mul] at this
    exact this
  have hn1 : l.length ≤ B ^ 1 := by rw [pow_one]; exact hn
  have h2 : l.length * (2 * gsz Q (l.length * 1) + 1) ^ 2 ≤ B ^ 9 :=
    herdPoolM_time_le_mul hn1 h1
  rw [zero_add] at h0
  exact h0.trans h2

/-- Stage 2: the weight table. -/
theorem herdPoolM_time_le_s2 {X : Type} {B : ℕ} (hB : 2 ≤ B) (l : List (Cand X)) (c0 : Cand X)
    (mt : ℚ) (hn : l.length ≤ B) (hm : ∀ c ∈ l, sizeQ c.m ≤ B ^ 2) (hmt : sizeQ mt ≤ B ^ 2) :
    (tabF (s := l.length) fun i => do
      let c ← getL l i.val c0
      divQ c.m mt).time ≤ B ^ 12 := by
  refine (tabF_time_le _ (c := B ^ 9) (fun i => ?_)).trans ?_
  · simp only [time_bind, getL, time_charge, val_charge, divQ]
    have h1 : (sizeQ (l.getD i.val c0).m + sizeQ mt + 1) ^ 2 ≤ B ^ 8 :=
      herdPoolM_time_le_op hB (hm _ (herdPoolM_time_le_getD_mem l c0 i.isLt)) hmt
    have h2 : (i : ℕ) + 1 ≤ B := by have := i.isLt; omega
    have h3 : B ≤ B ^ 8 := herdPoolM_time_le_self hB (by norm_num)
    have h4 : B ^ 8 + B ^ 8 ≤ B ^ 9 := herdPoolM_time_le_add hB le_rfl le_rfl
    omega
  · have hn1 : l.length ≤ B ^ 1 := by rw [pow_one]; exact hn
    exact herdPoolM_time_le_lin hB hn1 (le_refl (B ^ 9))

/-- Stage 3: the Gram table, from a bound `B^t` on one Gram entry. -/
theorem herdPoolM_time_le_s3 {X : Type} {B t : ℕ} (hB : 2 ≤ B) (ht : 1 ≤ t)
    (l : List (Cand X)) (c0 : Cand X) (G : Cand X → Cand X → TimeM ℚ) (hn : l.length ≤ B)
    (hG : ∀ c ∈ l, ∀ c' ∈ l, (G c c').time ≤ B ^ t) :
    (tabF (s := l.length) fun i => tabF (s := l.length) fun k => do
      let c ← getL l i.val c0
      let c' ← getL l k.val c0
      G c c').time ≤ B ^ (t + 8) := by
  have hn1 : l.length ≤ B ^ 1 := by rw [pow_one]; exact hn
  refine (tabF_time_le _ (c := l.length * (B ^ (t + 2) + 1) + 1) (fun i => ?_)).trans ?_
  · refine tabF_time_le _ (fun k => ?_)
    simp only [time_bind, getL, time_charge, val_charge]
    have h1 := hG _ (herdPoolM_time_le_getD_mem l c0 i.isLt) _
      (herdPoolM_time_le_getD_mem l c0 k.isLt)
    have hi : (i : ℕ) + 1 ≤ B := by have := i.isLt; omega
    have hk : (k : ℕ) + 1 ≤ B := by have := k.isLt; omega
    have hs : B ≤ B ^ t := herdPoolM_time_le_self hB ht
    have h3 : 3 * B ^ t ≤ B ^ (t + 2) := herdPoolM_time_le_cmul hB (by norm_num)
    omega
  · have h1 := herdPoolM_time_le_lin hB hn1 (le_refl (B ^ (t + 2)))
    have h2 := herdPoolM_time_le_lin hB hn1 h1
    exact herdPoolM_time_le_mono hB h2 (by omega)

/-- Stage 4: the greedy, from the grids of its weights and Gram table. -/
theorem herdPoolM_time_le_s4 {n M B Dw DK : ℕ} (hDw : 0 < Dw) (hDK : 0 < DK)
    (w : Fin n → ℚ) (K : Fin n → Fin n → ℚ) (hw : ∀ i, OnGrid Dw 1 (w i))
    (hK : ∀ i k, OnGrid DK 1 (K i k)) (hcap : n + M + herdCap n M Dw 1 DK 1 + 2 ≤ B ^ 5) :
    (hc_herdM M w K).time ≤ B ^ 60 := by
  refine (hc_herdM_time_le M w K hDw hDK le_rfl le_rfl hw hK).trans
    ((herdPoolM_time_le_tHerd _ _ _).trans ?_)
  calc _ ≤ (B ^ 5) ^ 12 := Nat.pow_le_pow_left hcap 12
    _ = B ^ 60 := by rw [← pow_mul]

/-- Stage 5: the kept indices. -/
theorem herdPoolM_time_le_s5 {n M B : ℕ} (hB : 2 ≤ B) (hn : n ≤ B) (hM : M ≤ B)
    (idx : List (Fin n)) (hidx : idx.length ≤ M) :
    (filterL (fun i => anyL (fun k => eqN k.val i.val) idx) (List.finRange n)).time ≤ B ^ 8 := by
  have hBB : 2 * B ≤ B ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hB
  refine (filterL_time_le _ (c := B ^ 5) (fun i => ?_) _).trans ?_
  · refine (anyL_time_le _ (c := 2 * B) (fun k => ?_) _).trans ?_
    · simp only [eqN_time, sizeN]
      have h1 := size_le_self k.val
      have h2 := size_le_self i.val
      have := k.isLt
      have := i.isLt
      omega
    · have hi1 : idx.length ≤ B ^ 1 := by rw [pow_one]; exact hidx.trans hM
      exact herdPoolM_time_le_lin hB hi1 hBB
  · rw [List.length_finRange]
    have hn1 : n ≤ B ^ 1 := by rw [pow_one]; exact hn
    exact herdPoolM_time_le_lin hB hn1 (le_refl (B ^ 5))

/-- Stage 6: the mass unit `m_t / M`. -/
theorem herdPoolM_time_le_s6 {B M : ℕ} (hB : 2 ≤ B) (x : ℚ) (hx : sizeQ x ≤ B ^ 2)
    (hM : sizeQ (M : ℚ) ≤ B ^ 2) : (divQ x (M : ℚ)).time ≤ B ^ 8 := by
  simp only [divQ, time_charge]
  exact herdPoolM_time_le_op hB hx hM

/-- Stage 7: the records. -/
theorem herdPoolM_time_le_s7 {U X : Type} {B n M : ℕ} (hB : 2 ≤ B) (hn : n ≤ B)
    (hM : M + 1 ≤ B) (l : List (Cand X)) (c0 : Cand X) (u : U) (idx : List (Fin n))
    (hidx : idx.length ≤ M) (mm : ℚ) (hmm : sizeQ mm ≤ B ^ 3) (keep : List (Fin n))
    (hkeep : keep.length ≤ B) :
    (mapL (fun i => do
      let c ← getL l i.val c0
      let cnt ← countL (fun k => eqN k.val i.val) idx
      let cq ← castQ cnt
      let m' ← mulQ cq mm
      pure (⟨u, c.E, c.w, m'⟩ : Rec U X)) keep).time ≤ B ^ 16 := by
  refine (hc_mapL_time_le _ (c := B ^ 13)
    (fun i => herdPoolM_time_le_body hB hn hM l c0 u idx hidx mm hmm i) keep).trans ?_
  have hk1 : keep.length ≤ B ^ 1 := by rw [pow_one]; exact hkeep
  exact herdPoolM_time_le_lin hB hk1 (le_refl (B ^ 13))

/-- One Gram entry (inside stage 3): `appendM`, the avoidance program, two products. -/
theorem herdPoolM_time_le_gram {U X : Type} [DecidableEq U] [DecidableEq X] (I : Inst U X)
    (IM : InstM I) {B CA e : ℕ} (hB : 2 ≤ B) (u : U) (r : ℕ)
    (hval : ∀ F, (avoidM I IM.nextM IM.arrM IM.ceU IM.ceX (I.L : ℚ) F u r).val = avoid I F u r)
    (hA : ∀ F : List X, F.length ≤ 2 * e →
      (avoidM I IM.nextM IM.arrM IM.ceU IM.ceX (I.L : ℚ) F u r).time ≤ B ^ (2 * CA))
    (hav : ∀ F, sizeQ (avoid I F u r) ≤ B ^ 4) (he : 2 * e + 5 ≤ B ^ 2) (c c' : Cand X)
    (hE : c.E.length ≤ e) (hE' : c'.E.length ≤ e) (hw : sizeQ c.w ≤ B ^ 2)
    (hw' : sizeQ c'.w ≤ B ^ 2) :
    (gramEM I IM.nextM IM.arrM IM.ceU IM.ceX (I.L : ℚ) u r c c').time ≤ B ^ (2 * CA + 15) := by
  simp only [gramEM, time_bind, mulQ, time_charge, val_charge, herdPoolM_time_le_appendM_val,
    hval, herdPoolM_time_le_appendM_time]
  have t1 : c.E.length + c'.E.length + 5 ≤ B ^ (2 * CA + 12) :=
    herdPoolM_time_le_mono hB (i := 2) (by omega) (by omega)
  have t2 : (avoidM I IM.nextM IM.arrM IM.ceU IM.ceX (I.L : ℚ) (c.E ++ c'.E) u r).time ≤
      B ^ (2 * CA + 12) :=
    herdPoolM_time_le_mono hB (hA _ (by rw [List.length_append]; omega)) (by omega)
  have t3 : (sizeQ c.w + sizeQ c'.w + 1) ^ 2 ≤ B ^ (2 * CA + 12) :=
    herdPoolM_time_le_mono hB (herdPoolM_time_le_op hB hw hw') (by omega)
  have hx : sizeQ (c.w * c'.w) ≤ B ^ 4 := by
    have h0 := sizeQ_mul_le c.w c'.w
    have h3 : B ^ 2 + B ^ 2 ≤ B ^ 3 := herdPoolM_time_le_add hB le_rfl le_rfl
    have h4 : B ^ 3 ≤ B ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have t4 : (sizeQ (c.w * c'.w) + sizeQ (avoid I (c.E ++ c'.E) u r) + 1) ^ 2 ≤
      B ^ (2 * CA + 12) :=
    herdPoolM_time_le_mono hB (herdPoolM_time_le_op hB hx (hav _)) (by omega)
  have h4 : 4 * B ^ (2 * CA + 12) ≤ B ^ (2 * CA + 15) :=
    herdPoolM_time_le_mono hB (herdPoolM_time_le_cmul hB (k := 2 * CA + 12) (m := 2)
      (by norm_num)) (by omega)
  omega

/-- The size cap of the greedy for a pool on `(Q, W, L^r)`. -/
theorem herdPoolM_time_le_cap {n M B Dw Q W L r : ℕ} (hB : 2 ≤ B) (hDwQ : Dw ≤ Q)
    (hbase : n + M + Nat.size Q + Nat.size W + 2 ≤ B) (hrL : r * Nat.size L ≤ B * B) :
    n + M + herdCap n M Dw 1 (W * W * L ^ r) 1 + 2 ≤ B ^ 5 := by
  unfold herdCap gsz
  have s1 := size_mul_le ((2 * M + 1) * ((1 + n * 1) ^ 2 * 1)) (Dw * Dw * (W * W * L ^ r))
  have s2 := size_mul_le (2 * M + 1) ((1 + n * 1) ^ 2 * 1)
  have s3 := size_mul_le ((1 + n * 1) ^ 2) 1
  have s4 := size_pow_le (1 + n * 1) 2
  have s5 := size_le_self (1 + n * 1)
  have s6 := size_le_self (2 * M + 1)
  have s7 := size_mul_le (Dw * Dw) (W * W * L ^ r)
  have s8 := size_mul_le Dw Dw
  have s9 := size_mul_le (W * W) (L ^ r)
  have s10 := size_mul_le W W
  have s11 := size_pow_le L r
  have s13 : Nat.size Dw ≤ Nat.size Q := size_mono hDwQ
  have s15 : Nat.size 1 = 1 := size_one
  have s16 : 2 * B ≤ B * B := Nat.mul_le_mul_right _ hB
  have hB4 : 4 ≤ B * B := Nat.mul_le_mul hB hB
  have s17 : 8 * (B * B) ≤ B ^ 5 := by
    have e : B ^ 5 = (B * B) * (B * B) * B := by ring
    rw [e]
    have : 4 * (B * B) ≤ (B * B) * (B * B) := Nat.mul_le_mul_right _ hB4
    calc 8 * (B * B) = 4 * (B * B) * 2 := by ring
      _ ≤ (B * B) * (B * B) * B := Nat.mul_le_mul this hB
  omega

/-! ## The node -/

/-- A nonempty pool, the base of the statement as a variable `B`. -/
theorem herdPoolM_time_le_cons (H_avoidRow_inv : P_avoidRow_inv) {U X : Type} [DecidableEq U]
    [Fintype U] [DecidableEq X] (I : Inst U X) (IM : InstM I) {cI CA : ℕ} (hL : 0 < I.L)
    (hvals : ∀ (F : List X) (u : U) (r : ℕ),
      (avoidM I IM.nextM IM.arrM IM.ceU IM.ceX (I.L : ℚ) F u r).val = avoid I F u r)
    (hgv : ∀ (u : U) (r : ℕ) (c c' : Cand X),
      (gramEM I IM.nextM IM.arrM IM.ceU IM.ceX (I.L : ℚ) u r c c').val = gramE I u r c c')
    (hA : ∀ (F : List X) (u : U) (r : ℕ),
      (avoidM I IM.nextM IM.arrM IM.ceU IM.ceX (I.L : ℚ) F u r).time ≤
        (r + I.L + Fintype.card U + F.length + cI + IM.ceU + IM.ceX + 2) ^ CA)
    (M r : ℕ) (u : U) (c0 : Cand X) (cs : List (Cand X)) (Q W e : ℕ) (hQ : 0 < Q) (hW : 0 < W)
    (hcs : ∀ c ∈ c0 :: cs, OnGrid Q 1 c.m ∧ 0 ≤ c.m ∧ OnGrid W 1 c.w ∧ c.E.length ≤ e)
    (hsum : ((c0 :: cs).map Cand.m).sum ≤ 1) (B : ℕ)
    (hBdef : (c0 :: cs).length + M + r + I.L + Fintype.card U + e + Nat.size Q + Nat.size W + cI +
      IM.ceU + IM.ceX + 2 = B) :
    (herdPoolM I IM.nextM IM.arrM IM.ceU IM.ceX (I.L : ℚ) (M : ℚ) M r u (c0 :: cs)).time ≤
      B ^ (2 * CA + 63) := by
  -- the base
  have hB2 : 2 ≤ B := by omega
  have hnB : (c0 :: cs).length ≤ B := by omega
  have hMB : M ≤ B := by omega
  have hlen : 1 ≤ (c0 :: cs).length := by rw [List.length_cons]; omega
  have hBB : 2 * B ≤ B ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hB2
  have hB4 : 4 ≤ B * B := Nat.mul_le_mul hB2 hB2
  -- sizes
  have hgQ : gsz Q ((c0 :: cs).length * 1) ≤ B ^ 2 := by
    unfold gsz
    have h1 := size_mul_le ((c0 :: cs).length * 1) Q
    have h2 := size_le_self ((c0 :: cs).length * 1)
    omega
  have hmt_grid : OnGrid Q ((c0 :: cs).length * 1) ((c0 :: cs).map Cand.m).sum := by
    have := OnGrid.list_sum (D := Q) (B := 1) (l := (c0 :: cs).map Cand.m) fun x hx => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx; exact (hcs c hc).1
    rwa [List.length_map] at this
  have hszm : ∀ c ∈ c0 :: cs, sizeQ c.m ≤ B ^ 2 := fun c hc =>
    (((hcs c hc).1.sizeQ_le hQ).trans (gsz_mono le_rfl (by omega))).trans hgQ
  have hmt_val : (sumL (fun c : Cand X => (pure c.m : TimeM ℚ)) (c0 :: cs)).val =
      ((c0 :: cs).map Cand.m).sum := by
    rw [sumL_val]; rfl
  have hszmt : sizeQ (sumL (fun c : Cand X => (pure c.m : TimeM ℚ)) (c0 :: cs)).val ≤ B ^ 2 := by
    rw [hmt_val]; exact (hmt_grid.sizeQ_le hQ).trans hgQ
  have hszw : ∀ c ∈ c0 :: cs, sizeQ c.w ≤ B ^ 2 := fun c hc => by
    have h1 := (hcs c hc).2.2.1.sizeQ_le hW
    unfold gsz at h1
    rw [one_mul] at h1
    omega
  have hszav : ∀ F : List X, sizeQ (avoid I F u r) ≤ B ^ 4 := fun F => by
    have h1 := (herdPoolM_time_le_avoid_grid H_avoidRow_inv I F u r).sizeQ_le (pow_pos hL r)
    unfold gsz at h1
    rw [one_mul] at h1
    have h2 := size_pow_le I.L r
    have h3 := size_le_self I.L
    have h4 : r * Nat.size I.L ≤ B * B := Nat.mul_le_mul (by omega) (by omega)
    have h5 : 4 * (B * B) ≤ (B * B) * (B * B) := Nat.mul_le_mul_right _ hB4
    have e : B ^ 4 = (B * B) * (B * B) := by ring
    omega
  have hszM : sizeQ (M : ℚ) ≤ B ^ 2 := by
    rw [sizeQ_natCast]; have := size_le_self M; omega
  have hszmm : sizeQ ((sumL (fun c : Cand X => (pure c.m : TimeM ℚ)) (c0 :: cs)).val / (M : ℚ)) ≤
      B ^ 3 := by
    have h1 := sizeQ_div_le (sumL (fun c : Cand X => (pure c.m : TimeM ℚ)) (c0 :: cs)).val (M : ℚ)
    have h3 : B ^ 2 + B ^ 2 ≤ B ^ 3 := herdPoolM_time_le_add hB2 le_rfl le_rfl
    omega
  -- the Gram entries
  have hAu : ∀ F : List X, F.length ≤ 2 * e →
      (avoidM I IM.nextM IM.arrM IM.ceU IM.ceX (I.L : ℚ) F u r).time ≤ B ^ (2 * CA) := by
    intro F hF
    refine (hA F u r).trans ?_
    calc _ ≤ (B ^ 2) ^ CA := Nat.pow_le_pow_left (by omega) CA
      _ = B ^ (2 * CA) := by rw [← pow_mul]
  have hgram : ∀ c ∈ c0 :: cs, ∀ c' ∈ c0 :: cs,
      (gramEM I IM.nextM IM.arrM IM.ceU IM.ceX (I.L : ℚ) u r c c').time ≤ B ^ (2 * CA + 15) :=
    fun c hc c' hc' => herdPoolM_time_le_gram I IM hB2 u r (fun F => hvals F u r) hAu hszav
      (by omega) c c' (hcs c hc).2.2.2 (hcs c' hc').2.2.2 (hszw c hc) (hszw c' hc')
  have hKg : ∀ c ∈ c0 :: cs, ∀ c' ∈ c0 :: cs, OnGrid (W * W * I.L ^ r) 1 (gramE I u r c c') := by
    intro c hc c' hc'
    exact ((hcs c hc).2.2.1.mul (hcs c' hc').2.2.1).mul
      (herdPoolM_time_le_avoid_grid H_avoidRow_inv I (c.E ++ c'.E) u r)
  -- the weights
  obtain ⟨Dw, hDw0, hDwQ, hwg⟩ := herdPoolM_time_le_wgrid (c0 :: cs) Q hQ
    (fun c hc => ⟨(hcs c hc).1, (hcs c hc).2.1⟩) hsum
  have hcap : (c0 :: cs).length + M + herdCap (c0 :: cs).length M Dw 1 (W * W * I.L ^ r) 1 + 2 ≤
      B ^ 5 :=
    herdPoolM_time_le_cap hB2 hDwQ (by omega)
      (Nat.mul_le_mul (by omega) ((size_le_self I.L).trans (by omega)))
  have hidx : ∀ (w : Fin (c0 :: cs).length → ℚ) (K : Fin (c0 :: cs).length →
      Fin (c0 :: cs).length → ℚ), (hc_herdM M w K).val.length ≤ M := fun w K => by
    rw [hc_herdM_val]; exact CriticalCounting.Walks.herd_length_le _ _ _
  have hkeep : ∀ p : Fin (c0 :: cs).length → TimeM Bool,
      (filterL p (List.finRange (c0 :: cs).length)).val.length ≤ B := fun p => by
    rw [filterL_val]
    exact (List.length_filter_le _ _).trans (by rw [List.length_finRange]; exact hnB)
  -- the sum of the seven stages
  have key : ∀ {a1 a2 a3 a4 a5 a6 a7 : ℕ}, a1 ≤ B ^ 9 → a2 ≤ B ^ 12 →
      a3 ≤ B ^ (2 * CA + 15 + 8) → a4 ≤ B ^ 60 → a5 ≤ B ^ 8 → a6 ≤ B ^ 8 → a7 ≤ B ^ 16 →
      a1 + (a2 + (a3 + (a4 + (a5 + (a6 + a7))))) ≤ B ^ (2 * CA + 63) := by
    intro a1 a2 a3 a4 a5 a6 a7 h1 h2 h3 h4 h5 h6 h7
    have m1 := herdPoolM_time_le_mono hB2 h1 (j := 2 * CA + 60) (by omega)
    have m2 := herdPoolM_time_le_mono hB2 h2 (j := 2 * CA + 60) (by omega)
    have m3 := herdPoolM_time_le_mono hB2 h3 (j := 2 * CA + 60) (by omega)
    have m4 := herdPoolM_time_le_mono hB2 h4 (j := 2 * CA + 60) (by omega)
    have m5 := herdPoolM_time_le_mono hB2 h5 (j := 2 * CA + 60) (by omega)
    have m6 := herdPoolM_time_le_mono hB2 h6 (j := 2 * CA + 60) (by omega)
    have m7 := herdPoolM_time_le_mono hB2 h7 (j := 2 * CA + 60) (by omega)
    have h8 : 7 * B ^ (2 * CA + 60) ≤ B ^ (2 * CA + 63) :=
      herdPoolM_time_le_mono hB2 (herdPoolM_time_le_cmul hB2 (k := 2 * CA + 60) (m := 3)
        (by norm_num)) (by omega)
    omega
  simp only [herdPoolM, time_bind]
  refine key ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact herdPoolM_time_le_s1 hB2 (c0 :: cs) Q hQ (fun c hc => (hcs c hc).1) hnB hgQ
  · exact herdPoolM_time_le_s2 hB2 (c0 :: cs) c0 _ hnB hszm hszmt
  · exact herdPoolM_time_le_s3 hB2 (by omega) (c0 :: cs) c0
      (gramEM I IM.nextM IM.arrM IM.ceU IM.ceX (I.L : ℚ) u r) hnB hgram
  · refine herdPoolM_time_le_s4 hDw0 (by positivity) _ _ (fun i => ?_) (fun i k => ?_) hcap
    · simp only [tabF_val, val_bind, getL, val_charge, divQ, hmt_val]
      exact hwg _ (herdPoolM_time_le_getD_mem _ c0 i.isLt)
    · simp only [tabF_val, val_bind, getL, val_charge]
      rw [hgv]
      exact hKg _ (herdPoolM_time_le_getD_mem _ c0 i.isLt) _
        (herdPoolM_time_le_getD_mem _ c0 k.isLt)
  · exact herdPoolM_time_le_s5 hB2 hnB hMB _ (hidx _ _)
  · exact herdPoolM_time_le_s6 hB2 _ hszmt hszM
  · exact herdPoolM_time_le_s7 hB2 hnB (by omega) (c0 :: cs) c0 u _ (hidx _ _) _ hszmm _
      (hkeep _)

/-- **Node E-T-HERD (v1 sub-node: time of herding one pool).** contact.md §5.9: "Engine A: at
most `s` cuts × `|darts|·|Ξ|` states × `(M_A|L|(d+2))²` Gram entries per state × an
`O(s·N_D·|L|)` dynamic program." One pool whose masses lie on the grid `1/Q` (nonnegative, total
`≤ 1`), weights on `1/W` (modulus `≤ 1`), erased sets of length `≤ e`. -/
theorem herdPoolM_time_le (H_avoidM_time_le : P_avoidM_time_le) (H_engAM_vals : P_engAM_vals)
    (H_avoidRow_inv : P_avoidRow_inv) : P_herdPoolM_time_le := by
  obtain ⟨CA, hA⟩ := H_avoidM_time_le
  refine ⟨2 * CA + 63, ?_⟩
  intro U X _ _ _ I IM cI hIM hL M r u cs Q W e hQ hW hcs hsum
  rcases cs with _ | ⟨c0, cs⟩
  · simp [herdPoolM]
  have hvals := H_engAM_vals I IM cI hIM
  exact herdPoolM_time_le_cons H_avoidRow_inv I IM hL hvals.2.1 hvals.2.2.1
    (hA U X I IM cI hIM) M r u c0 cs Q W e hQ hW hcs hsum _ rfl

/-- **The node, restated** with the frozen statement verbatim (the type `P_herdPoolM_time_le`
unfolded), from the frozen statements it may assume. -/
theorem herdPoolM_time_le_proof (H_avoidM_time_le : P_avoidM_time_le)
    (H_engAM_vals : P_engAM_vals) (H_avoidRow_inv : P_avoidRow_inv) :
    ∃ C : ℕ, ∀ (U X : Type) [DecidableEq U] [Fintype U] [DecidableEq X] (I : Inst U X)
    (IM : InstM I) (cI : ℕ), IM.Honest cI → 0 < I.L →
    ∀ (M r : ℕ) (u : U) (cs : List (Cand X)) (Q W e : ℕ), 0 < Q → 0 < W →
      (∀ c ∈ cs, OnGrid Q 1 c.m ∧ 0 ≤ c.m ∧ OnGrid W 1 c.w ∧ c.E.length ≤ e) →
      (cs.map Cand.m).sum ≤ 1 →
      (herdPoolM I IM.nextM IM.arrM IM.ceU IM.ceX (I.L : ℚ) (M : ℚ) M r u cs).time ≤
        (cs.length + M + r + I.L + Fintype.card U + e + Nat.size Q + Nat.size W + cI + IM.ceU +
          IM.ceX + 2) ^ C :=
  herdPoolM_time_le H_avoidM_time_le H_engAM_vals H_avoidRow_inv

end CritFPTAS.EngA.N
