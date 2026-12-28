import CritFPTAS.AHDummy
import CritFPTAS.AHReqTable
import CritFPTAS.AHAssembly
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# APPROXHYP node T6 (READ-TABLE): the fixed readout table and the resource clauses of `ApproxHypT`

Design: `formalization/reports/APPROXHYP-design.md` §1.2 S4, §1.4 F7/F11/F12, §2.4 T6, §4.1 item 5
(R-G2(i)), §4.2 items 16–17.

Sources:

* `proof/readout.md:133`: "The same reverse trial can be shared at the time of use, or separate
  copies can be used at the two classes. The total number of trial blocks is bounded and their
  envelopes add in (A2). … Every **public** list is independent of these mixtures and can be
  generated with the asserted time and bit bounds by reading strings, following slot paths and
  summing rational masses with denominators of polynomial bit size."
* `proof/readout.md:17–25` (R17, the reverse trial at **every** departure), `proof/packets.md:15`
  ("A fixed finite number of such tables may be used in succession"; fixed by design §4.1 item 5 as
  four copies of one universal request table, one per kind: (R13) flags, (R13) openings, (R14)
  requests, records), `proof/packets.md:3` (the dummy block at the terminal),
  `proof/scale.md:266` and `proof/pivots.md:115` (deterministic reads for `U` and `M_T`).
* `proof/algorithm.md:27–31` (the resource clauses): tuples of length `O_d(L)`, constructible in
  `exp(O_d(L))`, (A2) with fixed `a > 0` and a majorant of bounded row and column sums; "The table
  algorithm and bounds must be uniform in the graph and in `t`."

## The table

`readTable P H κ c B Q r₁ = base ⊕ dummy(base)` with
`base = revTable P H κ c ⊕ reqTable P B Q ⊕ reqTable P B Q ⊕ reqTable P B Q ⊕ reqTable P B Q ⊕
ballRead P r₁` (`PublicTable.append`, left-nested) and `dummy = dummyTable P base` (T7).  It has
`12` trials.  It is a **fixed definition** (F11): it does not depend on the level `t`, on `D⁺`, or
on the damping exponent; it depends on the graph only through `G[S]`, the slots and `S`.

**Deviation from design S4 ("does not depend on … rb"):** the deterministic read must have radius
`r₁ ≥ rb + 2` for the damping `U` (T4, `AHULocal.isTableReading_dampU`, from UADAT's
`ballLocal_dampStep`), so `r₁` — and through it the constants below — depends on the damping radius.
This is allowed by `ApproxHypT`, whose `C, a, C_J, tab` are chosen after `rb` and `bexp`, and agrees
with `scale.md:270` ("with constants allowed to depend on `b, r, d`").  With `H = ⌈C_H L⌉`,
`Q = ⌈C_Q L⌉` (`cutL`), the resource constants depend only on `d` and the fixed parameters
`(κ, c, B, a, C_H, C_Q, r₁)`; `κ, c, a, B` are supplied by RD10 (`AHParams.readout_params`) as
functions of `d`.

## Statements

* `readTable_k` (proved, `rfl`) — `12` trials.
* `readTable_A2` (frozen) — (A2) with the explicit majorant `readJ = J_base + dummyJ J_base`,
  `J_base = revJ + 4 reqJ + ballReadJ`, and its row/column bound `CJread`.
* `readTable_res` (frozen, **main**) — the full resource clause list `TabRes C a C_J n s` of
  `ApproxHypT` (= `UADAT.TableRes`, verbatim copy `AH.TabRes` of `AHAssembly`) for the table at
  `H = ⌈C_H L⌉`, `Q = ⌈C_Q L⌉`, with `C, C_J` quantified **before** the vertex type, the problem,
  `n` and `s`.

Reused: `revTable_res`, `revTable_A2` (FT-2), `reqTable_res`, `reqTable_A2` (FT-3),
`PublicTable.ballRead_*`, `ballReadJ_rowColBounded`, `A2_append`, `RowColBounded_add`,
`TupleLenLE_append`, `SuppCardLE_append`, `LawBitsLE_append`, and T7 (`AHDummy`).
-/

namespace CritFPTAS.AH

open Finset

section Defs

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- The base block of the readout table: (R17), four copies of the universal request table (one
per kind, design §4.1 item 5), and the deterministic read of radius `r₁`. -/
noncomputable def readBase (P : DirectedProblem V d) (H : ℕ) (κ c : ℚ) (B Q r₁ : ℕ) :
    PublicTable V d :=
  (((((revTable P H κ c).append (reqTable P B Q)).append (reqTable P B Q)).append
    (reqTable P B Q)).append (reqTable P B Q)).append (PublicTable.ballRead P r₁)

/-- **The readout table** `𝔗_read` (`proof/readout.md:133`; design §1.2 S4, §2.4 T6): the base block
followed by its dummy block at the terminal (T7). -/
noncomputable def readTable (P : DirectedProblem V d) (H : ℕ) (κ c : ℚ) (B Q r₁ : ℕ) :
    PublicTable V d :=
  (readBase P H κ c B Q r₁).append (dummyTable P (readBase P H κ c B Q r₁))

/-- The (A2) majorant of the base block: `revJ + 4 reqJ + ballReadJ`. -/
noncomputable def readBaseJ (P : DirectedProblem V d) (κ c : ℚ) (B Q r₁ : ℕ) (a : ℝ) :
    V → V → ℝ :=
  fun u v => revJ P κ c a u v + 4 * reqJ P B Q a u v + PublicTable.ballReadJ P r₁ a u v

/-- The (A2) majorant of the readout table: the base majorant plus its neighbour sum (T7). -/
noncomputable def readJ (P : DirectedProblem V d) (κ c : ℚ) (B Q r₁ : ℕ) (a : ℝ) : V → V → ℝ :=
  fun u v => readBaseJ P κ c B Q r₁ a u v + dummyJ P (readBaseJ P κ c B Q r₁ a) u v

end Defs

/-- The row/column bound of `readJ`:
`(d+2) (c e^a ((d+1)/d)² / (1 − κ e^a)² + 4 Creq d B a + e^{a (d+2)^{r₁}} (d+2)^{r₁})`. -/
noncomputable def CJread (d : ℕ) (κ c : ℚ) (B r₁ : ℕ) (a : ℝ) : ℝ :=
  ((d : ℝ) + 2) *
    ((c : ℝ) * Real.exp a * (((d : ℝ) + 1) / d) ^ 2 / (1 - κ * Real.exp a) ^ 2 +
      4 * Creq d B a + Real.exp (a * ((d + 2) ^ r₁ : ℕ)) * ((d + 2) ^ r₁ : ℕ))

/-- The cutoff `⌈C L⌉` with `L = scaleL n s` (the source's `H = O(L)`, `Q ≤ C H`). -/
noncomputable def cutL (C : ℝ) (n : ℕ) (s : ℝ) : ℕ := ⌈C * scaleL n s⌉₊

/-! ### Helpers (proved, not frozen) -/

section Helpers

variable {V : Type*} [DecidableEq V] {d : ℕ}

theorem A2_mono' {𝔗 : PublicTable V d} {a : ℝ} {J J' : V → V → ℝ} (h : 𝔗.A2 a J)
    (hJ : ∀ u v, J u v ≤ J' u v) : 𝔗.A2 a J' :=
  fun t p u ℓ v => (h t p u ℓ v).trans (hJ u v)

omit [DecidableEq V] in
theorem TupleLenLE_mono' {𝔗 : PublicTable V d} {m m' : ℕ} (h : 𝔗.TupleLenLE m) (hm : m ≤ m') :
    𝔗.TupleLenLE m' :=
  fun i t p c ℓ T hT => (h i t p c ℓ T hT).trans hm

omit [DecidableEq V] in
theorem SuppCardLE_mono' {𝔗 : PublicTable V d} {N N' : ℕ} (h : 𝔗.SuppCardLE N) (hN : N ≤ N') :
    𝔗.SuppCardLE N' :=
  fun i t p c ℓ => (h i t p c ℓ).trans hN

omit [DecidableEq V] in
theorem LawBitsLE_mono' {𝔗 : PublicTable V d} {B B' : ℕ} (h : 𝔗.LawBitsLE B) (hB : B ≤ B') :
    𝔗.LawBitsLE B' := by
  intro i t p c ℓ T
  obtain ⟨h1, h2⟩ := h i t p c ℓ T
  have hm : (2 : ℕ) ^ B ≤ 2 ^ B' := Nat.pow_le_pow_right (by norm_num) hB
  exact ⟨h1.trans hm, h2.trans hm⟩

theorem RowColBounded_mono' {V : Type*} [Fintype V] {J : V → V → ℝ} {C C' : ℝ}
    (h : RowColBounded J C) (hC : C ≤ C') : RowColBounded J C' :=
  ⟨h.1, fun u => (h.2.1 u).trans hC, fun v => (h.2.2 v).trans hC⟩

omit [DecidableEq V] in
theorem TupleLenLE_append_same {𝔗₁ 𝔗₂ : PublicTable V d} {m : ℕ} (h₁ : 𝔗₁.TupleLenLE m)
    (h₂ : 𝔗₂.TupleLenLE m) : (𝔗₁.append 𝔗₂).TupleLenLE m := by
  simpa using PublicTable.TupleLenLE_append _ _ h₁ h₂

omit [DecidableEq V] in
theorem SuppCardLE_append_same {𝔗₁ 𝔗₂ : PublicTable V d} {N : ℕ} (h₁ : 𝔗₁.SuppCardLE N)
    (h₂ : 𝔗₂.SuppCardLE N) : (𝔗₁.append 𝔗₂).SuppCardLE N := by
  simpa using PublicTable.SuppCardLE_append _ _ h₁ h₂

omit [DecidableEq V] in
theorem LawBitsLE_append_same {𝔗₁ 𝔗₂ : PublicTable V d} {B : ℕ} (h₁ : 𝔗₁.LawBitsLE B)
    (h₂ : 𝔗₂.LawBitsLE B) : (𝔗₁.append 𝔗₂).LawBitsLE B := by
  simpa using PublicTable.LawBitsLE_append _ _ h₁ h₂

end Helpers

/-- `⌈C L⌉ + 1 ≤ (max C 0 + 2) L` for `L ≥ 1`. -/
theorem cast_ceil_add_one_le (C : ℝ) {L : ℝ} (hL : 1 ≤ L) :
    ((⌈C * L⌉₊ : ℕ) : ℝ) + 1 ≤ (max C 0 + 2) * L := by
  have h2 : C * L ≤ max C 0 * L := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  have h3 : (0 : ℝ) ≤ max C 0 * L := mul_nonneg (le_max_right _ _) (by linarith)
  have h4 := Nat.ceil_lt_add_one h3
  have h5 : ((⌈C * L⌉₊ : ℕ) : ℝ) ≤ ⌈max C 0 * L⌉₊ := by exact_mod_cast Nat.ceil_mono h2
  nlinarith [le_max_right C 0]

/-- `L = log((2n+2)/s) ≥ 1` for `s ∈ (0, 1/2)`. -/
theorem one_le_scaleL {n : ℕ} {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) : 1 ≤ scaleL n s := by
  unfold scaleL
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h4 : 4 ≤ (2 * (n : ℝ) + 2) / s := by
    rw [le_div_iff₀ hs0]; nlinarith
  have he : Real.exp 1 ≤ (2 * (n : ℝ) + 2) / s := by
    have := Real.exp_one_lt_three
    linarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log ((2 * (n : ℝ) + 2) / s) := Real.log_le_log (Real.exp_pos 1) he

section Theorems

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- The readout table has `12` trials (`6` blocks, each doubled by the dummy block). -/
theorem readTable_k (P : DirectedProblem V d) (H : ℕ) (κ c : ℚ) (B Q r₁ : ℕ) :
    (readTable P H κ c B Q r₁).k = 12 := rfl

/-- **T6 (A2)** (`proof/readout.md:25, 133`, "their envelopes add in (A2)"; `packets.md:3, 15–19`):
under the (R17) mass condition, `κ e^a < 1`, `a ≥ 0` and `(d+2)² e^a < B`, the readout table
satisfies (A2) with exponent `a` and the majorant `readJ`, whose row and column sums are at most
`CJread d κ c B r₁ a` (uniformly in the graph, `H` and `Q`). -/
theorem readTable_A2 (hd : 2 ≤ d) {κ c : ℚ} (hκ : 0 < κ ∧ κ < 1)
    (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) {B : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (hκa : (κ : ℝ) * Real.exp a < 1) (hB : ((d : ℝ) + 2) ^ 2 * Real.exp a < B)
    (P : DirectedProblem V d) (H Q r₁ : ℕ) :
    (readTable P H κ c B Q r₁).A2 a (readJ P κ c B Q r₁ a) ∧
      RowColBounded (readJ P κ c B Q r₁ a) (CJread d κ c B r₁ a) := by
  obtain ⟨hrevA, hrevB⟩ := revTable_A2 hd hκ hc P H hκa
  obtain ⟨hreqA, hreqB⟩ := reqTable_A2 P B Q ha hB
  have hballA := PublicTable.ballRead_A2 P r₁ ha
  have hballB := PublicTable.ballReadJ_rowColBounded P r₁ a
  have h5 := PublicTable.A2_append _ _ (PublicTable.A2_append _ _ (PublicTable.A2_append _ _
    (PublicTable.A2_append _ _ (PublicTable.A2_append _ _ hrevA hreqA) hreqA) hreqA) hreqA) hballA
  have hbase : (readBase P H κ c B Q r₁).A2 a (readBaseJ P κ c B Q r₁ a) :=
    A2_mono' h5 fun u v => le_of_eq (by simp only [readBaseJ]; ring)
  set Cb : ℝ := (c : ℝ) * Real.exp a * (((d : ℝ) + 1) / d) ^ 2 / (1 - κ * Real.exp a) ^ 2 +
    4 * Creq d B a + Real.exp (a * ((d + 2) ^ r₁ : ℕ)) * ((d + 2) ^ r₁ : ℕ) with hCb
  have hbaseB : RowColBounded (readBaseJ P κ c B Q r₁ a) Cb := by
    refine ⟨fun u v => ?_, fun u => ?_, fun v => ?_⟩
    · unfold readBaseJ
      have := hrevB.1 u v; have := hreqB.1 u v; have := hballB.1 u v
      positivity
    · unfold readBaseJ
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have := hrevB.2.1 u; have := hreqB.2.1 u; have := hballB.2.1 u
      rw [hCb]; linarith
    · unfold readBaseJ
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have := hrevB.2.2 v; have := hreqB.2.2 v; have := hballB.2.2 v
      rw [hCb]; linarith
  have hdum := dummyTable_A2 P (readBase P H κ c B Q r₁) hbase hbaseB.1
  have hdumB := dummyJ_rowColBounded P hbaseB
  refine ⟨PublicTable.A2_append _ _ hbase hdum, ?_⟩
  refine RowColBounded_mono' (RowColBounded_add hbaseB hdumB) (le_of_eq ?_)
  rw [CJread, hCb]
  ring

end Theorems

/-- **T6: the resource clauses of `ApproxHypT` for the readout table** (`proof/algorithm.md:27–35`,
`proof/readout.md:133`; design §2.4 T6): for `d ≥ 2`, a rational reverse rate `0 < κ < 1`, a
rational `c > 0` with the (R17) mass condition, an integer `B`, an (A2) exponent `a > 0` with
`κ e^a < 1` and `(d+2)² e^a < B`, cutoff constants `C_H, C_Q` and a ball radius `r₁`, there are
constants `C, C_J ≥ 0` — fixed **before** the vertex type, the directed problem, `n` and `s` — such
that for every directed problem, every `n` and every `s ∈ (0, 1/2)` the readout table with
`H = ⌈C_H L⌉`, `Q = ⌈C_Q L⌉` satisfies `TabRes C a C_J n s`: at most `C` trials, tuples of length at
most `⌊C L⌋`, explicit supports of at most `⌊e^{C L}⌋` tuples, law entries of at most `⌊e^{C L}⌋`
bits, and (A2) with exponent `a` and a majorant of row and column sums at most `C_J`.  (Uses
`L ≥ log 4`; the table does not depend on the level `t`, so the clauses hold for every `t`.) -/
theorem readTable_res {d : ℕ} (hd : 2 ≤ d) {κ c : ℚ} (hκ : 0 < κ ∧ κ < 1)
    (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) {B : ℕ} {a : ℝ} (ha : 0 < a)
    (hκa : (κ : ℝ) * Real.exp a < 1) (hB : ((d : ℝ) + 2) ^ 2 * Real.exp a < B)
    (CH CQ : ℝ) (r₁ : ℕ) :
    ∃ C CJ : ℝ, 0 ≤ C ∧ 0 ≤ CJ ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ) (s : ℝ),
        0 < s → s < 1 / 2 →
        TabRes C a CJ n s (readTable P (cutL CH n s) κ c B (cutL CQ n s) r₁) := by
  obtain ⟨B₀, hB₀⟩ := revTable_res (d := d) κ c
  have hA0 : 0 ≤ max CH 0 := le_max_right _ _
  have hA'0 : 0 ≤ max CQ 0 := le_max_right _ _
  have hlog : 0 ≤ Real.log ((d : ℝ) + 2) :=
    Real.log_nonneg (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)
  obtain ⟨C, hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8⟩ : ∃ C : ℝ, max CH 0 + 2 ≤ C ∧
      max CQ 0 + 2 ≤ C ∧ (((d + 2) ^ r₁ : ℕ) : ℝ) ≤ C ∧
      (max CH 0 + 2) * Real.log ((d : ℝ) + 2) ≤ C ∧
      (max CQ 0 + 2) * Real.log ((d : ℝ) + 2) ≤ C ∧ (B₀ : ℝ) * (max CH 0 + 2) ≤ C ∧
      (max CQ 0 + 2) * ((Nat.log2 B : ℝ) + 1) ≤ C ∧ 12 ≤ C := by
    have e1 : (0 : ℝ) ≤ (((d + 2) ^ r₁ : ℕ) : ℝ) := Nat.cast_nonneg _
    have e2a : 0 ≤ (max CH 0 + 2) * Real.log ((d : ℝ) + 2) := mul_nonneg (by linarith) hlog
    have e2b : 0 ≤ (max CQ 0 + 2) * Real.log ((d : ℝ) + 2) := mul_nonneg (by linarith) hlog
    have e3 : 0 ≤ (B₀ : ℝ) * (max CH 0 + 2) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    have e4 : 0 ≤ (max CQ 0 + 2) * ((Nat.log2 B : ℝ) + 1) :=
      mul_nonneg (by linarith) (by have : (0 : ℝ) ≤ Nat.log2 B := Nat.cast_nonneg _; linarith)
    refine ⟨12 + (max CH 0 + 2) + (max CQ 0 + 2) + (((d + 2) ^ r₁ : ℕ) : ℝ) +
      (max CH 0 + 2) * Real.log ((d : ℝ) + 2) + (max CQ 0 + 2) * Real.log ((d : ℝ) + 2) +
      (B₀ : ℝ) * (max CH 0 + 2) + (max CQ 0 + 2) * ((Nat.log2 B : ℝ) + 1),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hC0 : 0 ≤ C := by linarith
  -- the (A2) constant is nonnegative
  have hBpos : (0 : ℝ) < B := lt_of_le_of_lt (by positivity) hB
  have hCJ0 : 0 ≤ CJread d κ c B r₁ a := by
    unfold CJread Creq
    have hc0 : (0 : ℝ) ≤ c := by exact_mod_cast hc.1.le
    have hx : ((d : ℝ) + 2) ^ 2 * Real.exp a / B < 1 := (div_lt_one hBpos).2 hB
    have hx0 : 0 ≤ ((d : ℝ) + 2) ^ 2 * Real.exp a / B := by positivity
    have t1 : 0 ≤ (c : ℝ) * Real.exp a * (((d : ℝ) + 1) / d) ^ 2 / (1 - κ * Real.exp a) ^ 2 :=
      div_nonneg (mul_nonneg (mul_nonneg hc0 (Real.exp_pos a).le) (sq_nonneg _)) (sq_nonneg _)
    have t2 : 0 ≤ Real.exp a * ((((d : ℝ) + 2) ^ 2 * Real.exp a / B) /
        (1 - ((d : ℝ) + 2) ^ 2 * Real.exp a / B)) :=
      mul_nonneg (Real.exp_pos a).le (div_nonneg hx0 (by linarith))
    have t3 : 0 ≤ Real.exp (a * ((d + 2) ^ r₁ : ℕ)) * ((d + 2) ^ r₁ : ℕ) :=
      mul_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)
    refine mul_nonneg (by positivity) ?_
    exact add_nonneg (add_nonneg t1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) t2)) t3
  refine ⟨C, CJread d κ c B r₁ a, hC0, hCJ0, fun V _ _ P n s hs0 hs1 => ?_⟩
  have hL1 : 1 ≤ scaleL n s := one_le_scaleL hs0 hs1
  have hL0 : 0 ≤ scaleL n s := by linarith
  have hH : ((cutL CH n s : ℕ) : ℝ) + 1 ≤ (max CH 0 + 2) * scaleL n s :=
    cast_ceil_add_one_le CH hL1
  have hQ : ((cutL CQ n s : ℕ) : ℝ) + 1 ≤ (max CQ 0 + 2) * scaleL n s :=
    cast_ceil_add_one_le CQ hL1
  have hHC : (max CH 0 + 2) * scaleL n s ≤ C * scaleL n s := mul_le_mul_of_nonneg_right hC1 hL0
  have hQC : (max CQ 0 + 2) * scaleL n s ≤ C * scaleL n s := mul_le_mul_of_nonneg_right hC2 hL0
  obtain ⟨-, hrevT, hrevS, hrevB⟩ := hB₀ P (cutL CH n s)
  obtain ⟨-, hreqT, hreqS, hreqB⟩ := reqTable_res P B (cutL CQ n s)
  have hballT := PublicTable.ballRead_TupleLenLE P r₁
  have hballS := PublicTable.ballRead_SuppCardLE P r₁
  have hballB := PublicTable.ballRead_LawBitsLE P r₁
  have hCL : C ≤ C * scaleL n s := le_mul_of_one_le_right hC0 hL1
  have hCL0 : 0 ≤ C * scaleL n s := mul_nonneg hC0 hL0
  have hexpCL : C * scaleL n s ≤ Real.exp (C * scaleL n s) := by
    linarith [Real.add_one_le_exp (C * scaleL n s)]
  have hTle : ∀ m : ℕ, (m : ℝ) ≤ C * scaleL n s → m ≤ ⌊C * scaleL n s⌋₊ :=
    fun m h => Nat.le_floor h
  have hSle : ∀ m : ℕ, (m : ℝ) ≤ Real.exp (C * scaleL n s) → m ≤ ⌊gaugeExp C n s⌋₊ :=
    fun m h => Nat.le_floor (by unfold gaugeExp; exact h)
  have hpowexp : ∀ m : ℕ, (m : ℝ) * Real.log ((d : ℝ) + 2) ≤ C * scaleL n s →
      (((d + 2) ^ m : ℕ) : ℝ) ≤ Real.exp (C * scaleL n s) := by
    intro m hm
    have e : (((d + 2) ^ m : ℕ) : ℝ) = Real.exp (m * Real.log ((d : ℝ) + 2)) := by
      rw [← Real.log_pow, Real.exp_log (by positivity)]
      push_cast; ring
    rw [e, Real.exp_le_exp]
    exact hm
  have hS1 : 1 ≤ ⌊gaugeExp C n s⌋₊ := hSle 1 (by simpa using Real.one_le_exp hCL0)
  -- tuple lengths
  have T1 : (revTable P (cutL CH n s) κ c).TupleLenLE ⌊C * scaleL n s⌋₊ :=
    TupleLenLE_mono' hrevT (hTle _ (by push_cast; linarith))
  have T2 : (reqTable P B (cutL CQ n s)).TupleLenLE ⌊C * scaleL n s⌋₊ :=
    TupleLenLE_mono' hreqT (hTle _ (by push_cast; linarith))
  have T3 : (PublicTable.ballRead P r₁).TupleLenLE ⌊C * scaleL n s⌋₊ :=
    TupleLenLE_mono' hballT (hTle _ (by linarith))
  have Tb : (readBase P (cutL CH n s) κ c B (cutL CQ n s) r₁).TupleLenLE ⌊C * scaleL n s⌋₊ :=
    TupleLenLE_append_same (TupleLenLE_append_same (TupleLenLE_append_same
      (TupleLenLE_append_same (TupleLenLE_append_same T1 T2) T2) T2) T2) T3
  -- supports
  have S1 : (revTable P (cutL CH n s) κ c).SuppCardLE ⌊gaugeExp C n s⌋₊ := by
    refine SuppCardLE_mono' hrevS (hSle _ (hpowexp _ ?_))
    push_cast
    calc ((cutL CH n s : ℝ) + 1) * Real.log ((d : ℝ) + 2)
        ≤ (max CH 0 + 2) * scaleL n s * Real.log ((d : ℝ) + 2) :=
          mul_le_mul_of_nonneg_right hH hlog
      _ = (max CH 0 + 2) * Real.log ((d : ℝ) + 2) * scaleL n s := by ring
      _ ≤ C * scaleL n s := mul_le_mul_of_nonneg_right hC4 hL0
  have S2 : (reqTable P B (cutL CQ n s)).SuppCardLE ⌊gaugeExp C n s⌋₊ := by
    refine SuppCardLE_mono' hreqS (hSle _ (hpowexp _ ?_))
    push_cast
    calc ((cutL CQ n s : ℝ) + 1) * Real.log ((d : ℝ) + 2)
        ≤ (max CQ 0 + 2) * scaleL n s * Real.log ((d : ℝ) + 2) :=
          mul_le_mul_of_nonneg_right hQ hlog
      _ = (max CQ 0 + 2) * Real.log ((d : ℝ) + 2) * scaleL n s := by ring
      _ ≤ C * scaleL n s := mul_le_mul_of_nonneg_right hC5 hL0
  have S3 : (PublicTable.ballRead P r₁).SuppCardLE ⌊gaugeExp C n s⌋₊ :=
    SuppCardLE_mono' hballS hS1
  have Sb : (readBase P (cutL CH n s) κ c B (cutL CQ n s) r₁).SuppCardLE ⌊gaugeExp C n s⌋₊ :=
    SuppCardLE_append_same (SuppCardLE_append_same (SuppCardLE_append_same
      (SuppCardLE_append_same (SuppCardLE_append_same S1 S2) S2) S2) S2) S3
  -- law bits
  have B1 : (revTable P (cutL CH n s) κ c).LawBitsLE ⌊gaugeExp C n s⌋₊ := by
    refine LawBitsLE_mono' hrevB (hSle _ ?_)
    push_cast
    calc (B₀ : ℝ) * ((cutL CH n s : ℝ) + 1) ≤ (B₀ : ℝ) * ((max CH 0 + 2) * scaleL n s) :=
          mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _)
      _ = (B₀ : ℝ) * (max CH 0 + 2) * scaleL n s := by ring
      _ ≤ C * scaleL n s := mul_le_mul_of_nonneg_right hC6 hL0
      _ ≤ Real.exp (C * scaleL n s) := hexpCL
  have B2 : (reqTable P B (cutL CQ n s)).LawBitsLE ⌊gaugeExp C n s⌋₊ := by
    refine LawBitsLE_mono' hreqB (hSle _ ?_)
    push_cast
    have hl : (0 : ℝ) ≤ (Nat.log2 B : ℝ) + 1 := by positivity
    calc ((cutL CQ n s : ℝ) + 1) * ((Nat.log2 B : ℝ) + 1)
        ≤ ((max CQ 0 + 2) * scaleL n s) * ((Nat.log2 B : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hQ hl
      _ = (max CQ 0 + 2) * ((Nat.log2 B : ℝ) + 1) * scaleL n s := by ring
      _ ≤ C * scaleL n s := mul_le_mul_of_nonneg_right hC7 hL0
      _ ≤ Real.exp (C * scaleL n s) := hexpCL
  have B3 : (PublicTable.ballRead P r₁).LawBitsLE ⌊gaugeExp C n s⌋₊ :=
    LawBitsLE_mono' hballB (Nat.zero_le _)
  have Bb : (readBase P (cutL CH n s) κ c B (cutL CQ n s) r₁).LawBitsLE ⌊gaugeExp C n s⌋₊ :=
    LawBitsLE_append_same (LawBitsLE_append_same (LawBitsLE_append_same
      (LawBitsLE_append_same (LawBitsLE_append_same B1 B2) B2) B2) B2) B3
  obtain ⟨-, Td, Sd, Bd⟩ := dummyTable_res P (readBase P (cutL CH n s) κ c B (cutL CQ n s) r₁)
    Tb Sb Bb
  rw [max_eq_left hS1] at Sd
  refine ⟨?_, TupleLenLE_append_same Tb Td, SuppCardLE_append_same Sb Sd,
    LawBitsLE_append_same Bb Bd, readJ P κ c B (cutL CQ n s) r₁ a, ?_⟩
  · rw [readTable_k]
    push_cast
    linarith
  · obtain ⟨h1, h2⟩ := readTable_A2 hd hκ hc ha.le hκa hB P (cutL CH n s) (cutL CQ n s) r₁
    exact ⟨h2, h1⟩

end CritFPTAS.AH
