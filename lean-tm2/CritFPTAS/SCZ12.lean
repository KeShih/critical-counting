import CritFPTAS.SCZ12Defs

/-!
# SC-Z12: the (Z12) phase query (`proof/shortening.md` §4) — targets and nodes

Obligation `scz12`. Design log: `reports/SCZ12-design.md`. Definitions: `SCZ12Defs.lean`
(sorry-free).

## Source (`proof/shortening.md:145–159`)

> A family of distinct reads can all be answered in expectation with cost
> `exp(ε|D| + C_ε Σ_{a read} l_a)`.   (Z12)
> […] An unread test contributes one in expectation by the moments `q^h` of the Poisson kernel (for
> positive powers the uniform component vanishes). A read matches precisely `h = |D∩J_a|`. Taking
> `B′` large makes `Σ_{a:j∈J_a} log(1/q_a) ≤ ε`. This proves (Z12), writing `q_a = 1 − 2p_a`.

## Targets (frozen)

Generic data (graph-free; `d6phi`/RD4 instantiate them): a finite type `A` of possible reads, a type
`L` of emitting labels, receptive sets `J : A → Finset L`, charges `ℓ : A → ℕ` with `ℓ a ≥ 1`. The
two source counts are the only hypotheses of the modulus bound:
* `hJ`: `|J_a| ≤ e^{C ℓ_a}` ("A receptive set `J_a` consists of at most `e^{C l_a}` possible
  emitting labels");
* `hcount`: `#{a : j ∈ J_a, ℓ_a = l} ≤ e^{Cl}` ("There are at most `e^{Cl}` read identifiers of
  charge `l` through one emitting label").

Constants first: `ε > 0`, `C ≥ 0`, then the fixed `B′ = z12B ε C`, `C_ε = z12Ceps ε C`; then the
instance `(A, L, J, ℓ)`, which fixes the law; then `u`, `D`, `R`.

* `z12_law`: the product of the trial laws is a probability law, with success probability `p_a`
  at each `a`.
* `z12_mean` (exact): `E[phaseProd u D R] = ∏_{a∈R} ∏_{j∈D∩J_a} u_{aj}`.
* `z12_bound`: `|phaseProd u D R| ≤ exp(ε|D| + C_ε Σ_{a∈R} ℓ_a)` at every outcome, if `|u| ≤ 1`.
* `z12`: the three together, in the source's order.

## DAG (design log §3)

`z12 ⇐ {z12_law, z12_mean, z12_bound}`;
`z12_law ⇐ {z12Wt_nonneg ⇐ z12Dens_ge ⇐ SCAn.A20.poisson_trunc_ge, law_prod, z12Wt_sum ⇐
z12Pi_moment, law_marginal ⇐ {law_prod, z12Wt_sum, z12Wt_succ}, z12p_le}`;
`z12_mean ⇐ {expect_prod, trial_unread ⇐ {prod_z12Emit, z12Pi_moment, circPt_moment},
trial_read ⇐ {prod_z12Emit, circPt_moment}, z12p_le}`;
`z12_bound ⇐ {emitProd_norm_le ⇐ {norm_z12Emit_le, inv_one_sub_two_mul_le, label_load_le,
z12p_le}, readProd_norm_le ⇐ {norm_z12Read_le, read_cost_le, z12p_le}}`.

## Status (round 0, 2026-12-23)

**All nodes and targets PROVED** (no `sorry`; `#print axioms` = `propext, Classical.choice,
Quot.sound`). The 25 frozen declarations (statements and docstrings) are identical to the frozen
copy `frozen-snapshots/scz12/SCZ12.lean` (SHA-256 `21853a2f…`); only the proofs and four proved
helpers (`z12B_ge_log4`, `conj_circPt`, `z12Pi_sum`, `two_le_exp_one'`) were added.

Reused: `CritFPTAS.SCAn.A20.poisson_trunc_ge`, `SCAn.A20.expGrid1`, `SCAn.A20.expGrid1'`
(`SCAnA20.lean`); `AH.circPt`, `AH.norm_circPt` (`AHFourierCoef.lean`); `AH.sum_circPt_pow`,
`AH.sum_circPt_inv_pow_mul_pow`, `AH.conj_inv_circPt` (`AHBern.lean`); Mathlib `Fintype.prod_sum`
(independence), `Finset.sum_comm'`, `Finset.sum_comp`, `geom_sum_Ico_le_of_lt_one`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SC.Z12

open Finset

/-! ## 1. Constants -/

/-- `p > 0` (proved). -/
theorem z12p_pos (B : ℝ) (l : ℕ) : 0 < z12p B l := Real.exp_pos _

/-- `B′ ≥ log 4` (helper, proved). -/
theorem z12B_ge_log4 {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) : Real.log 4 ≤ z12B ε C := by
  unfold z12B
  have : 0 ≤ Real.log (1 + 32 / ε) :=
    Real.log_nonneg (by have : 0 ≤ 32 / ε := by positivity
                        linarith)
  linarith

/-- **N-CONST.** With `B′ = z12B ε C` and `l ≥ 1`: `p = e^{−B′l} ≤ 1/4`, so `q = 1 − 2p ≥ 1/2`
(source: "`p_a = e^{−B′l_a}`, `q = 1 − 2p_a`"; `B′ ≥ log 4`). -/
theorem z12p_le {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) {l : ℕ} (hl : 1 ≤ l) :
    z12p (z12B ε C) l ≤ 1 / 4 := by
  have hB := z12B_ge_log4 hε hC
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hBl : Real.log 4 ≤ z12B ε C * l := by
    nlinarith [mul_le_mul_of_nonneg_left hl' (h4.trans hB)]
  unfold z12p
  calc Real.exp (-(z12B ε C * l)) ≤ Real.exp (-Real.log 4) := Real.exp_le_exp.2 (by linarith)
    _ = 1 / 4 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num

/-! ## 2. One trial: positivity and moments -/

/-- **N-POS** (`shortening.md:154`: "This is positive since `min P_q = (1−q)/(1+q)`"), for the
truncated kernel: if `0 < p ≤ 1/4` and `K ≥ ⌈p^{−4}⌉` then `p ≤ 1 + 2Σ_{n=1}^K q^n cos(nv)`,
`q = 1 − 2p`. Via `SCAn.A20.poisson_trunc_ge` (`(1−q)/(1+q) = p/(1−p)`; tail `2q^{K+1}/(1−q) ≤
p²/(1−p)`). -/
theorem z12Dens_ge {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 4) {K : ℕ} (hK : ⌈p⁻¹ ^ 4⌉₊ ≤ K)
    (v : ℝ) : p ≤ z12Dens (1 - 2 * p) K v := by
  set q := 1 - 2 * p with hq
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q < 1 := by linarith
  have hPT := SCAn.A20.poisson_trunc_ge hq0 hq1 K v
  have hKp : p⁻¹ ^ 4 ≤ (K : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hK)
  have hexp : q ^ (K + 1) ≤ p ^ 3 := by
    have h1 : q ≤ Real.exp (-(2 * p)) := by
      have := Real.one_sub_le_exp_neg (2 * p); linarith
    have h2 : q ^ (K + 1) ≤ Real.exp (-(2 * p)) ^ (K + 1) := pow_le_pow_left₀ hq0 h1 _
    rw [← Real.exp_nat_mul] at h2
    refine h2.trans ?_
    rw [mul_neg, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
    have hx := Real.add_one_le_exp (((K + 1 : ℕ) : ℝ) * (2 * p))
    have hpinv : (p ^ 3)⁻¹ = p⁻¹ ^ 4 * p := by field_simp
    have : (p ^ 3)⁻¹ ≤ ((K + 1 : ℕ) : ℝ) * (2 * p) := by
      rw [hpinv]; push_cast
      nlinarith [mul_le_mul_of_nonneg_right hKp hp0.le]
    linarith
  have h1q : 1 - q = 2 * p := by rw [hq]; ring
  have hmain : p + p ^ 2 ≤ (1 - q) / (1 + q) := by
    rw [le_div_iff₀ (by linarith), h1q, hq]; nlinarith [pow_pos hp0 3]
  have htail : 2 * q ^ (K + 1) / (1 - q) ≤ p ^ 2 := by
    rw [h1q, div_le_iff₀ (by positivity)]; nlinarith [hexp]
  unfold z12Dens; linarith

/-- **N-MOM** (`shortening.md:159`: "the moments `q^h` of the Poisson kernel"): the grid law `π` has
`E X^h = q^h` for `0 ≤ h ≤ K` (no aliasing on `2K+1` points). -/
theorem z12Pi_moment (q : ℝ) (K : ℕ) {h : ℕ} (hh : h ≤ K) :
    ∑ k, (z12Pi q K k : ℂ) * AH.circPt (2 * K + 1) k ^ h = (q : ℂ) ^ h := by
  classical
  set N := 2 * K + 1 with hN
  set z : ℕ → ℂ := fun j => AH.circPt N j with hz
  have hNc : ((N : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hNc' : (2 * (K : ℂ) + 1) = ((N : ℕ) : ℂ) := by rw [hN]; push_cast; ring
  have hwt : ∀ k : Fin N, (z12Pi q K k : ℂ) =
      (1 + 2 * ∑ n ∈ Icc 1 K, (q : ℂ) ^ n * ((z k ^ n + (z k)⁻¹ ^ n) / 2)) /
        (2 * (K : ℂ) + 1) := by
    intro k
    unfold z12Pi z12Dens
    push_cast
    simp only [Complex.cos, SCAn.A20.expGrid1, SCAn.A20.expGrid1', hz]
    rfl
  have hpt : ∀ k : Fin N, (z12Pi q K k : ℂ) * z k ^ h =
      (z k ^ h + ∑ n ∈ Icc 1 K, (q : ℂ) ^ n * (z k ^ (n + h) + (z k)⁻¹ ^ n * z k ^ h)) /
        ((N : ℕ) : ℂ) := by
    intro k
    rw [hwt k, hNc']
    have s : (2 * ∑ n ∈ Icc 1 K, (q : ℂ) ^ n * ((z k ^ n + (z k)⁻¹ ^ n) / 2)) * z k ^ h =
        ∑ n ∈ Icc 1 K, (q : ℂ) ^ n * (z k ^ (n + h) + (z k)⁻¹ ^ n * z k ^ h) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [pow_add]; ring
    rw [← s]; ring
  have o0 : ∀ a : ℕ, a < N → ∑ k : Fin N, z k ^ a = if a = 0 then ((N : ℕ) : ℂ) else 0 :=
    fun a ha => AH.sum_circPt_pow ha
  have o1 : ∀ n : ℕ, n < N →
      ∑ k : Fin N, (z k)⁻¹ ^ n * z k ^ h = if h = n then ((N : ℕ) : ℂ) else 0 :=
    fun n hn => AH.sum_circPt_inv_pow_mul_pow hn (by omega)
  have T : ∀ n ∈ Icc 1 K,
      ∑ k : Fin N, (q : ℂ) ^ n * (z k ^ (n + h) + (z k)⁻¹ ^ n * z k ^ h) =
        (q : ℂ) ^ n * (if h = n then ((N : ℕ) : ℂ) else 0) := by
    intro n hn
    have hn1 := (mem_Icc.1 hn).1
    have hnK := (mem_Icc.1 hn).2
    rw [← Finset.mul_sum, Finset.sum_add_distrib, o0 (n + h) (by omega), if_neg (by omega),
      zero_add, o1 n (by omega)]
  rw [Finset.sum_congr rfl fun k _ => hpt k, ← Finset.sum_div, Finset.sum_add_distrib,
    o0 h (by omega), Finset.sum_comm, Finset.sum_congr rfl T]
  rcases Nat.eq_zero_or_pos h with rfl | hpos
  · have h1 : ∑ n ∈ Icc 1 K, (q : ℂ) ^ n * (if 0 = n then ((N : ℕ) : ℂ) else 0) = 0 :=
      Finset.sum_eq_zero fun n hn => by
        rw [if_neg (by have := (mem_Icc.1 hn).1; omega), mul_zero]
    rw [h1, if_pos rfl, add_zero, div_self hNc, pow_zero]
  · have h1 : ∑ n ∈ Icc 1 K, (q : ℂ) ^ n * (if h = n then ((N : ℕ) : ℂ) else 0) =
        (q : ℂ) ^ h * ((N : ℕ) : ℂ) := by
      rw [Finset.sum_eq_single h]
      · rw [if_pos rfl]
      · intro n _ hnh; rw [if_neg (Ne.symm hnh), mul_zero]
      · intro hn'; exact absurd (mem_Icc.2 ⟨hpos, hh⟩) hn'
    rw [h1, if_neg (by omega), zero_add, mul_div_assoc, div_self hNc, mul_one]

/-- On the unit circle `conj ω = ω⁻¹` (helper, proved; from `AH.conj_inv_circPt`). -/
theorem conj_circPt (M j : ℕ) : (starRingEnd ℂ) (AH.circPt M j) = (AH.circPt M j)⁻¹ := by
  have := congrArg (starRingEnd ℂ) (AH.conj_inv_circPt M j)
  rw [Complex.conj_conj] at this
  exact this.symm

/-- **N-UNIF** (`shortening.md:159`: "for positive powers the uniform component vanishes"; "A read
matches precisely `h = |D∩J_a|`"): `Σ_k ω_k^n ω̄_k^h = N·1{n = h}` for `n, h ≤ K`. -/
theorem circPt_moment (K : ℕ) {n h : ℕ} (hn : n ≤ K) (hh : h ≤ K) :
    ∑ k : Fin (2 * K + 1), AH.circPt (2 * K + 1) k ^ n *
        (starRingEnd ℂ) (AH.circPt (2 * K + 1) k) ^ h =
      if n = h then ((2 * K + 1 : ℕ) : ℂ) else 0 := by
  simp_rw [conj_circPt, mul_comm (AH.circPt (2 * K + 1) _ ^ n)]
  exact AH.sum_circPt_inv_pow_mul_pow (by omega) (by omega)

/-- **N-EMIT** (algebra): the emissions of one trial at the labels `S`:
`∏_{j∈S} X(succ ? u_j : 1)/q = X^{|S|} (succ ? ∏_{j∈S} u_j : 1) / q^{|S|}`. -/
theorem prod_z12Emit {K : ℕ} (q : ℝ) {ι : Type*} (S : Finset ι) (u : ι → ℂ) (o : Out K) :
    ∏ j ∈ S, z12Emit q (u j) o =
      z12X o ^ S.card * (if o.1 then ∏ j ∈ S, u j else 1) / (q : ℂ) ^ S.card := by
  obtain ⟨b, k⟩ := o
  cases b <;> simp [z12Emit, prod_mul_distrib, prod_div_distrib, prod_const]

/-- **N-UNREAD** (`shortening.md:159`: "An unread test contributes one in expectation by the moments
`q^h` of the Poisson kernel (for positive powers the uniform component vanishes)"). -/
theorem trial_unread {p q : ℝ} (hq : q ≠ 0) {K : ℕ} {ι : Type*} (S : Finset ι) (hS : S.card ≤ K)
    (u : ι → ℂ) :
    ∑ o : Out K, (z12Wt p q K o : ℂ) * ∏ j ∈ S, z12Emit q (u j) o = 1 := by
  classical
  set n := S.card with hn
  set N := 2 * K + 1 with hN
  have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  have hNc : ((N : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  simp_rw [prod_z12Emit]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [z12Wt, z12X, if_true, Bool.false_eq_true, if_false]
  have hs0 : ∑ k : Fin N, AH.circPt N k ^ n = if n = 0 then ((N : ℕ) : ℂ) else 0 :=
    AH.sum_circPt_pow (by omega)
  have hsπ := z12Pi_moment q K hS
  have e1 : ∑ k : Fin N, ((p / ((N : ℕ) : ℝ) : ℝ) : ℂ) *
        (AH.circPt N k ^ n * (∏ j ∈ S, u j) / (q : ℂ) ^ n) =
      ((p / ((N : ℕ) : ℝ) : ℝ) : ℂ) * (∏ j ∈ S, u j) / (q : ℂ) ^ n *
        ∑ k : Fin N, AH.circPt N k ^ n := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  have e2 : ∑ k : Fin N, ((z12Pi q K k - p / ((N : ℕ) : ℝ) : ℝ) : ℂ) *
        (AH.circPt N k ^ n * 1 / (q : ℂ) ^ n) =
      ((q : ℂ) ^ n)⁻¹ * (∑ k : Fin N, (z12Pi q K k : ℂ) * AH.circPt N k ^ n -
        ((p / ((N : ℕ) : ℝ) : ℝ) : ℂ) * ∑ k : Fin N, AH.circPt N k ^ n) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast; ring
  rw [e1, e2, hsπ, hs0]
  have hqn : (q : ℂ) ^ n ≠ 0 := pow_ne_zero _ hqc
  by_cases h0 : n = 0
  · have hS0 : S = ∅ := Finset.card_eq_zero.1 h0
    rw [if_pos h0, hS0, prod_empty, h0, pow_zero]
    push_cast
    field_simp
    ring
  · rw [if_neg h0]
    simp only [mul_zero, sub_zero, zero_add]
    exact inv_mul_cancel₀ hqn

/-- **N-READ** (`shortening.md:159`: "A read matches precisely `h = |D∩J_a|`"): with
`|S| ≤ m ≤ K`, the read factor recovers `∏_{j∈S} u_j` exactly. -/
theorem trial_read {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) {K m : ℕ} (hm : m ≤ K) {ι : Type*}
    (S : Finset ι) (hS : S.card ≤ m) (u : ι → ℂ) :
    ∑ o : Out K, (z12Wt p q K o : ℂ) * ((∏ j ∈ S, z12Emit q (u j) o) * z12Read p q m o) =
      ∏ j ∈ S, u j := by
  classical
  set n := S.card with hn
  set N := 2 * K + 1 with hN
  have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  have hNc : ((N : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  simp_rw [prod_z12Emit]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [z12Wt, z12Read, z12X, if_true, Bool.false_eq_true, if_false, zero_div, zero_mul,
    mul_zero, Finset.sum_const_zero, add_zero]
  have key : ∀ k : Fin N, ((p / ((N : ℕ) : ℝ) : ℝ) : ℂ) *
      (AH.circPt N k ^ n * (∏ j ∈ S, u j) / (q : ℂ) ^ n *
        (1 / (p : ℂ) * ∑ h ∈ range (m + 1), (q : ℂ) ^ h *
          (starRingEnd ℂ) (AH.circPt N k) ^ h)) =
      (∏ j ∈ S, u j) / (((N : ℕ) : ℂ) * (q : ℂ) ^ n) *
        ∑ h ∈ range (m + 1), (q : ℂ) ^ h *
          (AH.circPt N k ^ n * (starRingEnd ℂ) (AH.circPt N k) ^ h) := by
    intro k
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    push_cast
    field_simp
  rw [Finset.sum_congr rfl fun k _ => key k, ← Finset.mul_sum, Finset.sum_comm]
  have hT : ∀ h ∈ range (m + 1), ∑ k : Fin N, (q : ℂ) ^ h *
      (AH.circPt N k ^ n * (starRingEnd ℂ) (AH.circPt N k) ^ h) =
        (q : ℂ) ^ h * (if n = h then ((N : ℕ) : ℂ) else 0) := by
    intro h hh
    rw [← Finset.mul_sum, circPt_moment K (by omega)
      (by have := Finset.mem_range.1 hh; omega)]
  rw [Finset.sum_congr rfl hT, Finset.sum_eq_single n]
  · rw [if_pos rfl]; field_simp
  · intro h _ hnh; rw [if_neg (Ne.symm hnh), mul_zero]
  · intro hn'; exact absurd (Finset.mem_range.2 (by omega)) hn'

/-- **N-LAW1** (`shortening.md:150–154`: "On failure draw `η` with density […]
`(P_q − p_a)/(1 − p_a)`. This is positive"): the trial weights are nonnegative. -/
theorem z12Wt_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 4) {K : ℕ} (hK : ⌈p⁻¹ ^ 4⌉₊ ≤ K)
    (o : Out K) : 0 ≤ z12Wt p (1 - 2 * p) K o := by
  have hN : (0 : ℝ) < ((2 * K + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨b, k⟩ := o
  cases b
  · simp only [z12Wt, Bool.false_eq_true, if_false, z12Pi]
    rw [← sub_div]
    have hd := z12Dens_ge hp0 hp1 hK (2 * Real.pi * (k : ℕ) / (2 * K + 1))
    exact div_nonneg (by linarith) hN.le
  · simp only [z12Wt, if_true]
    positivity

/-- `π` has mass one (helper, proved; the moment `h = 0` of `z12Pi_moment`). -/
theorem z12Pi_sum (q : ℝ) (K : ℕ) : ∑ k, z12Pi q K k = 1 := by
  have h0 := z12Pi_moment q K (Nat.zero_le K)
  simp only [pow_zero, mul_one] at h0
  exact_mod_cast h0

/-- **N-LAW2**: the trial weights sum to one (`π` has mass one: the moment `h = 0`). -/
theorem z12Wt_sum (p q : ℝ) (K : ℕ) : ∑ o : Out K, z12Wt p q K o = 1 := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [z12Wt, if_true, Bool.false_eq_true, if_false]
  rw [Finset.sum_sub_distrib, z12Pi_sum]
  ring

/-- **N-LAW3** (`shortening.md:150`: "an independent trial at each possible `a` with success
probability `p_a`"): the success weights sum to `p`. -/
theorem z12Wt_succ (p q : ℝ) (K : ℕ) : ∑ k, z12Wt p q K (true, k) = p := by
  simp only [z12Wt, if_true]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : ((2 * K + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

/-! ## 3. Independence (product law) -/

section Config

variable {A L : Type*} [Fintype A] [DecidableEq A] [DecidableEq L]

/-- **N-INDEP (ℝ)**: under the product law, `E[∏_a g_a(ω_a)] = ∏_a E_a[g_a]`
(Mathlib `Fintype.prod_sum`). -/
theorem law_prod (B : ℝ) (J : A → Finset L) (ℓ : A → ℕ) (g : ∀ a, Out (Ka B J ℓ a) → ℝ) :
    ∑ ω : Omega B J ℓ, law B J ℓ ω * ∏ a, g a (ω a) =
      ∏ a, ∑ x, z12Wt (z12p B (ℓ a)) (z12q B (ℓ a)) (Ka B J ℓ a) x * g a x := by
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [law, ← Finset.prod_mul_distrib]

/-- **N-INDEP (ℂ)**: the same for complex factors ("an independent trial at each possible `a`"). -/
theorem expect_prod (B : ℝ) (J : A → Finset L) (ℓ : A → ℕ) (f : ∀ a, Out (Ka B J ℓ a) → ℂ) :
    expect B J ℓ (fun ω => ∏ a, f a (ω a)) =
      ∏ a, ∑ x, (z12Wt (z12p B (ℓ a)) (z12q B (ℓ a)) (Ka B J ℓ a) x : ℂ) * f a x := by
  rw [Fintype.prod_sum, expect]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [law, Complex.ofReal_prod, ← Finset.prod_mul_distrib]

/-- **N-MARG**: the success marginal of the trial at `a` under the product law. -/
theorem law_marginal (B : ℝ) (J : A → Finset L) (ℓ : A → ℕ) (a : A) :
    ∑ ω : Omega B J ℓ with (ω a).1 = true, law B J ℓ ω =
      ∑ k, z12Wt (z12p B (ℓ a)) (z12q B (ℓ a)) (Ka B J ℓ a) (true, k) := by
  have h := law_prod B J ℓ (fun b x => if b = a then (if x.1 = true then (1 : ℝ) else 0) else 1)
  have hl : ∀ ω : Omega B J ℓ,
      (∏ b, (if b = a then (if (ω b).1 = true then (1 : ℝ) else 0) else 1)) =
        if (ω a).1 = true then 1 else 0 := fun ω =>
    Fintype.prod_ite_eq' a (fun b => if (ω b).1 = true then (1 : ℝ) else 0)
  simp only [hl] at h
  rw [Finset.sum_filter]
  have h2 : ∑ ω : Omega B J ℓ, (if (ω a).1 = true then law B J ℓ ω else 0) =
      ∑ ω : Omega B J ℓ, law B J ℓ ω * (if (ω a).1 = true then 1 else 0) :=
    Finset.sum_congr rfl fun ω _ => by split_ifs <;> simp
  rw [h2, h, Finset.prod_eq_single a]
  · simp only [if_true]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp
  · intro b _ hba
    simp only [hba, if_false, mul_one]
    exact z12Wt_sum _ _ _
  · intro ha; exact absurd (Finset.mem_univ a) ha

end Config

/-! ## 4. Moduli -/

/-- **N-NORM-E** (`shortening.md:154`: "multiply by `ζu_{aj}/q` on success, `η/q` otherwise"; `|ζ| =
|η| = 1`, `|u_{aj}| ≤ 1`): an emission factor has modulus `≤ 1/q`. -/
theorem norm_z12Emit_le {K : ℕ} {q : ℝ} (hq : 0 < q) {u : ℂ} (hu : ‖u‖ ≤ 1) (o : Out K) :
    ‖z12Emit q u o‖ ≤ q⁻¹ := by
  unfold z12Emit z12X
  rw [norm_div, norm_mul, AH.norm_circPt, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hq, div_eq_mul_inv]
  have : ‖(if o.1 then u else 1)‖ ≤ 1 := by split_ifs <;> simp [hu]
  calc ‖(if o.1 then u else 1)‖ * q⁻¹ ≤ 1 * q⁻¹ :=
        mul_le_mul_of_nonneg_right this (inv_nonneg.2 hq.le)
    _ = q⁻¹ := one_mul _

/-- **N-NORM-R**: a read factor has modulus `≤ (m+1)/p` for `0 ≤ q ≤ 1`. -/
theorem norm_z12Read_le {K : ℕ} {p q : ℝ} (hp : 0 < p) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (m : ℕ)
    (o : Out K) : ‖z12Read p q m o‖ ≤ (m + 1) / p := by
  unfold z12Read z12X
  rw [norm_mul]
  have h1 : ‖(if o.1 then (1 : ℂ) else 0) / (p : ℂ)‖ ≤ 1 / p := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
    apply div_le_div_of_nonneg_right _ hp.le
    split_ifs <;> simp
  have h2 : ‖∑ h ∈ range (m + 1), (q : ℂ) ^ h *
      (starRingEnd ℂ) (AH.circPt (2 * K + 1) o.2) ^ h‖ ≤ m + 1 := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ h ∈ range (m + 1), ‖(q : ℂ) ^ h *
        (starRingEnd ℂ) (AH.circPt (2 * K + 1) o.2) ^ h‖ ≤ 1 := by
      intro h _
      rw [norm_mul, norm_pow, norm_pow, Complex.norm_conj, AH.norm_circPt, one_pow, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq0]
      exact pow_le_one₀ hq0 hq1
    calc _ ≤ ∑ h ∈ range (m + 1), (1 : ℝ) := Finset.sum_le_sum this
      _ = m + 1 := by simp
  calc _ ≤ (1 / p) * (m + 1) := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = (m + 1) / p := by ring

/-- **N-QINV** (`log(1/q) ≤ 4p` for `p ≤ 1/4`, the elementary step behind "Taking `B′` large makes
`Σ_{a:j∈J_a} log(1/q_a) ≤ ε`"): `(1 − 2p)^{−1} ≤ e^{4p}`. -/
theorem inv_one_sub_two_mul_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 4) :
    (1 - 2 * p)⁻¹ ≤ Real.exp (4 * p) := by
  have h1 : 0 < 1 - 2 * p := by linarith
  have hx := Real.add_one_le_exp (4 * p)
  rw [inv_eq_one_div, div_le_iff₀ h1]
  nlinarith [mul_nonneg (sub_nonneg.2 hx) h1.le,
    mul_nonneg hp0 (by linarith : (0 : ℝ) ≤ 2 - 8 * p)]

/-- `2 ≤ e` (helper, proved). -/
theorem two_le_exp_one' : (2 : ℝ) ≤ Real.exp 1 := by
  have := Real.add_one_le_exp (1 : ℝ); linarith

/-- **N-READCOST** (`shortening.md:145`: "`J_a` consists of at most `e^{C l_a}` possible emitting
labels"): `(m + 1)/p ≤ e^{C_ε l}` if `m ≤ e^{Cl}`, `l ≥ 1`. -/
theorem read_cost_le {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) {m l : ℕ} (hl : 1 ≤ l)
    (hm : (m : ℝ) ≤ Real.exp (C * l)) :
    (m + 1) / z12p (z12B ε C) l ≤ Real.exp (z12Ceps ε C * l) := by
  have _ := hε
  unfold z12p z12Ceps
  rw [div_eq_mul_inv, ← Real.exp_neg, neg_neg]
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have h1 : 1 ≤ Real.exp (C * l) := Real.one_le_exp (by positivity)
  have h2 : 2 ≤ Real.exp (l : ℝ) := two_le_exp_one'.trans (Real.exp_le_exp.2 hl')
  have h3 : (m : ℝ) + 1 ≤ Real.exp l * Real.exp (C * l) := by nlinarith
  calc ((m : ℝ) + 1) * Real.exp (z12B ε C * l)
      ≤ Real.exp l * Real.exp (C * l) * Real.exp (z12B ε C * l) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = Real.exp ((z12B ε C + C + 1) * l) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

section Config

variable {A L : Type*} [Fintype A] [DecidableEq A] [DecidableEq L]

/-- **N-COUNT** (`shortening.md:145,159`: "There are at most `e^{Cl}` read identifiers of charge `l`
through one emitting label"; "Taking `B′` large makes `Σ_{a:j∈J_a} log(1/q_a) ≤ ε`"): the load of
one label, `Σ_{a : j ∈ J_a} 4p_a ≤ ε`. -/
theorem label_load_le {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) (J : A → Finset L) (ℓ : A → ℕ)
    (hℓ : ∀ a, 1 ≤ ℓ a)
    (hcount : ∀ (j : L) (l : ℕ), ((univ.filter fun a => j ∈ J a ∧ ℓ a = l).card : ℝ) ≤
      Real.exp (C * l))
    (j : L) : ∑ a ∈ univ.filter (fun a => j ∈ J a), 4 * z12p (z12B ε C) (ℓ a) ≤ ε := by
  have _ := hC
  set B := z12B ε C with hBdef
  set S := univ.filter (fun a => j ∈ J a) with hSdef
  set x := Real.exp (C - B) with hxdef
  have hx : x = ε / (4 * (ε + 32)) := by
    rw [hxdef, hBdef]
    unfold z12B
    rw [show C - (C + Real.log 4 + Real.log (1 + 32 / ε)) =
        -(Real.log 4 + Real.log (1 + 32 / ε)) by ring,
      ← Real.log_mul (by norm_num) (by positivity), Real.exp_neg,
      Real.exp_log (by positivity)]
    field_simp
  have hx0 : 0 ≤ x := (Real.exp_pos _).le
  have hxq : x ≤ 1 / 4 := by
    rw [hx, div_le_iff₀ (by positivity)]; linarith
  have hx128 : x ≤ ε / 128 := by
    rw [hx]; exact div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith)
  have hx1 : x < 1 := by linarith
  have hpow : ∀ l : ℕ, Real.exp (C * l) * z12p B l = x ^ l := by
    intro l
    unfold z12p
    rw [← Real.exp_add, hxdef, ← Real.exp_nat_mul]
    congr 1; ring
  have hgroup : ∑ a ∈ S, z12p B (ℓ a) ≤ ∑ l ∈ S.image ℓ, x ^ l := by
    rw [Finset.sum_comp (fun l => z12p B l) ℓ]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [nsmul_eq_mul, ← hpow l]
    refine mul_le_mul_of_nonneg_right ?_ (z12p_pos B l).le
    have : (S.filter fun a => ℓ a = l) = univ.filter (fun a => j ∈ J a ∧ ℓ a = l) := by
      rw [hSdef, Finset.filter_filter]
    rw [this]; exact hcount j l
  have hsub : S.image ℓ ⊆ Ico 1 (univ.sup ℓ + 1) := by
    intro l hl
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hl
    exact Finset.mem_Ico.2 ⟨hℓ a, Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ a))⟩
  have hgeom : ∑ l ∈ S.image ℓ, x ^ l ≤ x / (1 - x) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hx0 _).trans ?_
    simpa using geom_sum_Ico_le_of_lt_one (m := 1) (n := univ.sup ℓ + 1) hx0 hx1
  have hfin : x / (1 - x) ≤ ε / 4 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  rw [← Finset.mul_sum]
  linarith

/-- **N-EMITBOUND**: all emissions together have modulus `≤ e^{ε|D|}`. -/
theorem emitProd_norm_le {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) (J : A → Finset L) (ℓ : A → ℕ)
    (hℓ : ∀ a, 1 ≤ ℓ a)
    (hcount : ∀ (j : L) (l : ℕ), ((univ.filter fun a => j ∈ J a ∧ ℓ a = l).card : ℝ) ≤
      Real.exp (C * l))
    (u : A → L → ℂ) (hu : ∀ a j, ‖u a j‖ ≤ 1) (D : Finset L) (ω : Omega (z12B ε C) J ℓ) :
    ‖emitProd (z12B ε C) J ℓ u D ω‖ ≤ Real.exp (ε * D.card) := by
  rw [emitProd, norm_prod]
  have hstep : ∀ a, ‖∏ j ∈ D ∩ J a, z12Emit (z12q (z12B ε C) (ℓ a)) (u a j) (ω a)‖ ≤
      Real.exp (∑ j ∈ D ∩ J a, 4 * z12p (z12B ε C) (ℓ a)) := by
    intro a
    rw [norm_prod, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
    have hp4 := z12p_le hε hC (hℓ a)
    have hp0 := z12p_pos (z12B ε C) (ℓ a)
    have hq : 0 < z12q (z12B ε C) (ℓ a) := by unfold z12q; linarith
    exact (norm_z12Emit_le hq (hu a j) _).trans (inv_one_sub_two_mul_le hp0.le hp4)
  calc ∏ a, ‖∏ j ∈ D ∩ J a, z12Emit (z12q (z12B ε C) (ℓ a)) (u a j) (ω a)‖
      ≤ ∏ a, Real.exp (∑ j ∈ D ∩ J a, 4 * z12p (z12B ε C) (ℓ a)) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun a _ => hstep a
    _ = Real.exp (∑ a, ∑ j ∈ D ∩ J a, 4 * z12p (z12B ε C) (ℓ a)) := (Real.exp_sum _ _).symm
    _ = Real.exp (∑ j ∈ D, ∑ a ∈ univ.filter (fun a => j ∈ J a), 4 * z12p (z12B ε C) (ℓ a)) := by
        congr 1
        exact Finset.sum_comm' fun a j => by
          simp only [Finset.mem_univ, true_and, Finset.mem_inter, Finset.mem_filter]
          tauto
    _ ≤ Real.exp (∑ j ∈ D, ε) :=
        Real.exp_le_exp.2 (Finset.sum_le_sum fun j _ => label_load_le hε hC J ℓ hℓ hcount j)
    _ = Real.exp (ε * D.card) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **N-READBOUND**: the read factors of `R` together have modulus `≤ e^{C_ε Σ_{a∈R} ℓ_a}`. -/
theorem readProd_norm_le {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) (J : A → Finset L) (ℓ : A → ℕ)
    (hℓ : ∀ a, 1 ≤ ℓ a) (hJ : ∀ a, ((J a).card : ℝ) ≤ Real.exp (C * ℓ a)) (R : Finset A)
    (ω : Omega (z12B ε C) J ℓ) :
    ‖readProd (z12B ε C) J ℓ R ω‖ ≤ Real.exp (z12Ceps ε C * ∑ a ∈ R, (ℓ a : ℝ)) := by
  rw [readProd, norm_prod, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun a _ => ?_
  have hp4 := z12p_le hε hC (hℓ a)
  have hp0 := z12p_pos (z12B ε C) (ℓ a)
  refine (norm_z12Read_le hp0 (by unfold z12q; linarith) (by unfold z12q; linarith) _ _).trans ?_
  exact read_cost_le hε hC (hℓ a) (hJ a)

/-! ## 5. Targets (frozen), assembled from the nodes -/

/-- **(Z12), the law** (`shortening.md:150`: "Use an independent trial at each possible `a` with
success probability `p_a = e^{−B′l_a}`"): the product of the trial laws is a probability law and the
trial at `a` succeeds with probability `p_a`. -/
theorem z12_law {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) (J : A → Finset L) (ℓ : A → ℕ)
    (hℓ : ∀ a, 1 ≤ ℓ a) :
    (∀ ω, 0 ≤ law (z12B ε C) J ℓ ω) ∧ (∑ ω, law (z12B ε C) J ℓ ω = 1) ∧
      ∀ a, ∑ ω : Omega (z12B ε C) J ℓ with (ω a).1 = true, law (z12B ε C) J ℓ ω =
        z12p (z12B ε C) (ℓ a) := by
  have hp : ∀ a, 0 < z12p (z12B ε C) (ℓ a) := fun a => z12p_pos _ _
  have hp4 : ∀ a, z12p (z12B ε C) (ℓ a) ≤ 1 / 4 := fun a => z12p_le hε hC (hℓ a)
  refine ⟨fun ω => prod_nonneg fun a _ =>
      z12Wt_nonneg (hp a) (hp4 a) (Nat.le_add_left _ _) (ω a), ?_, fun a => ?_⟩
  · have h := law_prod (z12B ε C) J ℓ (fun _ _ => (1 : ℝ))
    simp only [prod_const_one, mul_one] at h
    rw [h]
    exact prod_eq_one fun a _ => z12Wt_sum _ _ _
  · rw [law_marginal, z12Wt_succ]

/-- **(Z12), the identity** (`shortening.md:145`: "A read requests `∏_{j∈D∩J_a} u_{aj}` […] A
family of distinct reads can all be answered in expectation"): exactly
`E[phaseProd u D R] = ∏_{a∈R} ∏_{j∈D∩J_a} u_{aj}`, for every `u`, every set `D` of actual emitting
labels and every family `R` of distinct reads. -/
theorem z12_mean {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) (J : A → Finset L) (ℓ : A → ℕ)
    (hℓ : ∀ a, 1 ≤ ℓ a) (u : A → L → ℂ) (D : Finset L) (R : Finset A) :
    expect (z12B ε C) J ℓ (phaseProd (z12B ε C) J ℓ u D R) = ∏ a ∈ R, ∏ j ∈ D ∩ J a, u a j := by
  have hfac : phaseProd (z12B ε C) J ℓ u D R = fun ω => ∏ a,
      ((∏ j ∈ D ∩ J a, z12Emit (z12q (z12B ε C) (ℓ a)) (u a j) (ω a)) *
        (if a ∈ R then z12Read (z12p (z12B ε C) (ℓ a)) (z12q (z12B ε C) (ℓ a)) (J a).card (ω a)
          else 1)) := by
    funext ω
    rw [phaseProd, emitProd, readProd, prod_mul_distrib, prod_ite_mem, univ_inter]
  rw [hfac, expect_prod (z12B ε C) J ℓ (fun a x =>
      (∏ j ∈ D ∩ J a, z12Emit (z12q (z12B ε C) (ℓ a)) (u a j) x) *
        (if a ∈ R then z12Read (z12p (z12B ε C) (ℓ a)) (z12q (z12B ε C) (ℓ a)) (J a).card x
          else 1)),
    show ∏ a ∈ R, ∏ j ∈ D ∩ J a, u a j = ∏ a, if a ∈ R then ∏ j ∈ D ∩ J a, u a j else 1 by
      rw [prod_ite_mem, univ_inter]]
  refine prod_congr rfl fun a _ => ?_
  have hp := z12p_pos (z12B ε C) (ℓ a)
  have hp4 := z12p_le hε hC (hℓ a)
  have hq : z12q (z12B ε C) (ℓ a) ≠ 0 := by unfold z12q; linarith
  have hS : (D ∩ J a).card ≤ (J a).card := card_le_card inter_subset_right
  have hK : (J a).card ≤ Ka (z12B ε C) J ℓ a := Nat.le_add_right _ _
  split_ifs with ha
  · exact trial_read hp.ne' hq hK _ hS _
  · simp only [mul_one]
    exact trial_unread hq _ (hS.trans hK) _

/-- **(Z12), the cost** (`shortening.md:146–148`: "with cost `exp(ε|D| + C_ε Σ_{a read} l_a)`"): at
every outcome, `|phaseProd u D R| ≤ exp(ε|D| + C_ε Σ_{a∈R} ℓ_a)` if `|u_{aj}| ≤ 1`. -/
theorem z12_bound {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) (J : A → Finset L) (ℓ : A → ℕ)
    (hℓ : ∀ a, 1 ≤ ℓ a) (hJ : ∀ a, ((J a).card : ℝ) ≤ Real.exp (C * ℓ a))
    (hcount : ∀ (j : L) (l : ℕ), ((univ.filter fun a => j ∈ J a ∧ ℓ a = l).card : ℝ) ≤
      Real.exp (C * l))
    (u : A → L → ℂ) (hu : ∀ a j, ‖u a j‖ ≤ 1) (D : Finset L) (R : Finset A)
    (ω : Omega (z12B ε C) J ℓ) :
    ‖phaseProd (z12B ε C) J ℓ u D R ω‖ ≤
      Real.exp (ε * D.card + z12Ceps ε C * ∑ a ∈ R, (ℓ a : ℝ)) := by
  rw [phaseProd, norm_mul, Real.exp_add]
  exact mul_le_mul (emitProd_norm_le hε hC J ℓ hℓ hcount u hu D ω)
    (readProd_norm_le hε hC J ℓ hℓ hJ R ω) (norm_nonneg _) (Real.exp_pos _).le

/-- **(Z12)** (`proof/shortening.md:145–159`), generic form. Constants first (`ε > 0`, `C ≥ 0`, then
the fixed `B′ = z12B ε C` and `C_ε = z12Ceps ε C`); then the possible reads `A`, labels `L`,
receptive sets `J` and charges `ℓ ≥ 1` with the two source counts, which fix the law; then for every
`u` with `|u| ≤ 1`, every set `D` of actual emitting labels and every family `R` of distinct reads:
the law is a probability law with success probabilities `p_a`, the expectation identity is exact,
and the phase product has modulus `≤ exp(ε|D| + C_ε Σ_{a∈R} ℓ_a)` at every outcome. -/
theorem z12 {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) (J : A → Finset L) (ℓ : A → ℕ)
    (hℓ : ∀ a, 1 ≤ ℓ a) (hJ : ∀ a, ((J a).card : ℝ) ≤ Real.exp (C * ℓ a))
    (hcount : ∀ (j : L) (l : ℕ), ((univ.filter fun a => j ∈ J a ∧ ℓ a = l).card : ℝ) ≤
      Real.exp (C * l)) :
    ((∀ ω, 0 ≤ law (z12B ε C) J ℓ ω) ∧ (∑ ω, law (z12B ε C) J ℓ ω = 1) ∧
      ∀ a, ∑ ω : Omega (z12B ε C) J ℓ with (ω a).1 = true, law (z12B ε C) J ℓ ω =
        z12p (z12B ε C) (ℓ a)) ∧
    ∀ (u : A → L → ℂ), (∀ a j, ‖u a j‖ ≤ 1) → ∀ (D : Finset L) (R : Finset A),
      expect (z12B ε C) J ℓ (phaseProd (z12B ε C) J ℓ u D R) = ∏ a ∈ R, ∏ j ∈ D ∩ J a, u a j ∧
      ∀ ω, ‖phaseProd (z12B ε C) J ℓ u D R ω‖ ≤
        Real.exp (ε * D.card + z12Ceps ε C * ∑ a ∈ R, (ℓ a : ℝ)) :=
  ⟨z12_law hε hC J ℓ hℓ, fun u hu D R =>
    ⟨z12_mean hε hC J ℓ hℓ u D R, z12_bound hε hC J ℓ hℓ hJ hcount u hu D R⟩⟩

end Config

end CritFPTAS.SC.Z12
