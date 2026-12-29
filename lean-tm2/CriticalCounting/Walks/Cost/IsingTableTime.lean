import CriticalCounting.Walks.Cost.IsingTable

/-!
# Walks/Cost/IsingTableTime: time of the table of signed lists (§2.1), generic network

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §2, last
paragraph:

> There are `O_Δ((M+1)²)` candidates per compression, each with at most `N` signed darts.
> Compression resets the weights to `1/M`. The only other mixture weights use a bounded number of
> the input fractions and turn probabilities. The Gram calculations use at most `N` raw steps.
> … All arithmetic and comparisons therefore take polynomial bit time in the input size and
> `1/ε`.

This file bounds the time of the mirrors of `IsingTable.lean` for a generic rational turn network
`N` with costed oracles `o` (`o.Computes N`, every call `≤ c`), under:

* `NetBits N D0` (common denominator `D0` of the turn weights, absolute row sums `≤ 1`);
* a **uniform witness** `Wit (N.r a) Dr Dr` of the dart factors (`|r_a| ≤ 1`, `r_a · Dr ∈ ℤ`);
* at most `K` departures of positive weight from every dart (`#{b : Q_ab ≠ 0} ≤ K`);
* `1 ≤ M`, a complete dart list `ds` without repetitions (`n = |ds|`), `card V ≤ ℓ`.

## The weights (the paper's "compression resets the weights to `1/M`")

* every iterate of step 2 has weights with witness `(M, M)` (`wit_iterU`: `1` at `j = 0`, `1/M`
  after a compression) and at most `M` lists;
* every mixture `F_a` of the table, at **every** level, has weights with the witness
  `(fDen, fNum) = (D0 M Dr, (nM+2)(D0 M + nM · D0 M)(2 Dr))` (`wit_tblF`) — independent of the
  level, because every `F` is assembled from iterates of mass `1/M`;
* every herd candidate (a spliced pair) has `(sDen, sNum) = (fDen · M · D0, fNum · M (M+1) 2 D0)`.

## Main results

* `iterUM_time`: `J` iterations cost `≤ 1 + J · iterCost` (one splice of `≤ (KM+2)` against
  `≤ M` lists, one compression of `≤ (KM+2)(M+1)` candidates at level `≤ h'`);
* `levelM_time`: one level costs `≤ levelCost … h'`;
* **`tblAuxM_time`**: the stored table from level `h ≤ nV` up costs
  `≤ (nV − h)(2 size(nV) + 1 + levelCost … nV) + 2 size(nV) + 1 + topCost`.

All budgets are explicit expressions in `n, c, D0, M, K, J, ℓ, Dr, nV` built from the budgets of
`IsingBase*` (`spliceCost`, `compressCost`, `mixUCost`, `asmZ`, `mulRCost`, …); their
monotonicity in the level is proved here (`compressCost_mono`, `levelCost_mono`).

## Deviations

* The departure bound `K` is a hypothesis (for the port network `K = d`,
  `FinalSizes.rawNet_departures_le`).
-/

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Cost

namespace IsingRun

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists
open CriticalCounting.Walks.Ising.Table
open Finset

/-! ## Monotonicity of the budgets -/

theorem spliceCost_mono {n₁ n₂ ℓ c Z n₁' n₂' Z' : ℕ} (h1 : n₁ ≤ n₁') (h2 : n₂ ≤ n₂')
    (hZ : Z ≤ Z') : spliceCost n₁ n₂ ℓ c Z ≤ spliceCost n₁' n₂' ℓ c Z' := by
  unfold spliceCost; gcongr

theorem spliceZ_mono {n₂ n₂' D₁ B₁ D₂ B₂ DQ BQ : ℕ} (h : n₂ ≤ n₂') :
    spliceZ n₂ D₁ B₁ D₂ B₂ DQ BQ ≤ spliceZ n₂' D₁ B₁ D₂ B₂ DQ BQ := by
  unfold spliceZ
  have := size_mono (show (B₁ + 1) * (B₂ + 1) * (n₂ + 1) * (DQ + BQ + 1) ≤
    (B₁ + 1) * (B₂ + 1) * (n₂' + 1) * (DQ + BQ + 1) by gcongr)
  omega

theorem herdZ_mono {s s' M Dw Bw DK BK DK' BK' : ℕ} (hs : s ≤ s') (hDK : DK ≤ DK')
    (hBK : BK ≤ BK') : herdZ s M Dw Bw DK BK ≤ herdZ s' M Dw Bw DK' BK' := by
  unfold herdZ herdB herdP
  have h1 : (2 * M + 3) * ((BK + 1) * (Dw + (s + 1) * Bw) ^ 2) ≤
      (2 * M + 3) * ((BK' + 1) * (Dw + (s' + 1) * Bw) ^ 2) := by gcongr
  have h2 : Dw ^ 2 * DK ≤ Dw ^ 2 * DK' := by gcongr
  exact Nat.add_le_add (size_mono h1) (size_mono h2)

theorem herdCost_mono {s s' M Z Z' : ℕ} (hs : s ≤ s') (hZ : Z ≤ Z') :
    herdCost s M Z ≤ herdCost s' M Z' := by
  unfold herdCost; gcongr

theorem gramSize_mono_h {D0 h h' ℓ₁ ℓ₂ : ℕ} (hD : 1 ≤ D0) (hh : h ≤ h') :
    gramSize D0 h ℓ₁ ℓ₂ ≤ gramSize D0 h' ℓ₁ ℓ₂ := by
  unfold gramSize
  have hp : D0 ^ h ≤ D0 ^ h' := Nat.pow_le_pow_right hD hh
  have h1 := size_mono (show 2 * (ℓ₁ + 1) * (ℓ₂ + 1) * D0 ^ h ≤ 2 * (ℓ₁ + 1) * (ℓ₂ + 1) * D0 ^ h'
    by gcongr)
  have h2 := size_mono hp
  omega

theorem gramCost_mono_h {n c D0 h h' ℓ₁ ℓ₂ : ℕ} (hD : 1 ≤ D0) (hh : h ≤ h') :
    gramCost n c D0 h ℓ₁ ℓ₂ ≤ gramCost n c D0 h' ℓ₁ ℓ₂ := by
  unfold gramCost
  have h1 := avoidCost_mono (n := n) (hl := ℓ₁ + ℓ₂ + 1) (c := c) le_rfl le_rfl le_rfl
    (show 2 * (h * Nat.size D0 + 1) ≤ 2 * (h' * Nat.size D0 + 1) by gcongr)
  have h2 := gramSize_mono_h (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) hD hh
  gcongr

theorem compressCost_mono {s s' M n c D0 h h' ℓ Dw Bw : ℕ} (hD : 1 ≤ D0) (hs : s ≤ s')
    (hh : h ≤ h') : compressCost s M n c D0 h ℓ Dw Bw ≤ compressCost s' M n c D0 h' ℓ Dw Bw := by
  unfold compressCost
  have hp : D0 ^ h ≤ D0 ^ h' := Nat.pow_le_pow_right hD hh
  have h1 := gramCost_mono_h (n := n) (c := c) (ℓ₁ := ℓ) (ℓ₂ := ℓ) hD hh
  have h2 := herdCost_mono (M := M) hs (herdZ_mono (M := M) (Dw := Dw) (Bw := Bw) hs hp
    (show ℓ * (ℓ * (2 * D0 ^ h)) ≤ ℓ * (ℓ * (2 * D0 ^ h')) by gcongr))
  have h3 : (s + 1) ^ 2 * (gramCost n c D0 h ℓ ℓ + 1) ≤ (s' + 1) ^ 2 * (gramCost n c D0 h' ℓ ℓ + 1) :=
    by gcongr
  have h4 : M * (s + 1) ≤ M * (s' + 1) := by gcongr
  omega

theorem mixUCost_mono {n c TU TU' nU R : ℕ} (h : TU ≤ TU') :
    mixUCost n c TU nU R ≤ mixUCost n c TU' nU R := by
  unfold mixUCost; gcongr

/-! ## The budgets -/

/-- The denominator of the weights of every `F` mixture. -/
def fDen (D0 M Dr : ℕ) : ℕ := D0 * M * Dr

/-- The numerator bound of the weights of every `F` mixture (`n = |ds|`). -/
def fNum (n M D0 Dr : ℕ) : ℕ := (n * M + 2) * (D0 * M + n * M * (D0 * M)) * (Dr + Dr)

/-- The denominator of the weights of every herd candidate. -/
def sDen (D0 M Dr : ℕ) : ℕ := fDen D0 M Dr * M * D0

/-- The numerator bound of the weights of every herd candidate. -/
def sNum (n M D0 Dr : ℕ) : ℕ := fNum n M D0 Dr * M * (M + 1) * (D0 + D0)

/-- One iteration of step 2: a splice and a compression at level `h`. -/
def iterCost (n c D0 M K ℓ Dr h : ℕ) : ℕ :=
  spliceCost (K * M + 2) M ℓ c (spliceZ M (fDen D0 M Dr) (fNum n M D0 Dr) M M D0 D0) +
    compressCost ((K * M + 2) * (M + 1)) M n c D0 h ℓ (sDen D0 M Dr) (sNum n M D0 Dr)

/-- The continuation family of step 3: a lookup and `J` iterations. -/
def uCost (n c D0 M K J ℓ Dr h : ℕ) : ℕ := n * (c + 1) + 1 + (1 + J * iterCost n c D0 M K ℓ Dr h)

/-- Step 3 for one dart (`assembleM`), with the continuation budget `TU`. -/
def asmCost (n c TU M ℓ D0 Dr : ℕ) : ℕ :=
  mixUCost n c TU M ((2 * mixUZ M M D0 D0 + 1) ^ 2) +
    n * M * (2 * asmZ (n * M) M M D0 D0 Dr Dr + 1) ^ 2 +
    (2 * asmZ (n * M) M M D0 D0 Dr Dr + 1) ^ 2 +
    ((n * M + 1) * ((ℓ + 1) * (c + (ℓ + 1) * (c + 1) + 2) + 2) + 1) + c +
    mulRCost (n * M + 1) (ℓ + 1) (asmZ (n * M) M M D0 D0 Dr Dr)

/-- One stored level. -/
def levelCost (n c D0 M K J ℓ Dr h : ℕ) : ℕ :=
  n * (asmCost n c (uCost n c D0 M K J ℓ Dr h) M ℓ D0 Dr + 1) + 1

/-- The top level. -/
def topCost (n c Dr : ℕ) : ℕ := n * (c + mulRCost 1 1 (mulRZ 1 1 1 Dr Dr) + 1) + 1

theorem iterCost_mono {n c D0 M K ℓ Dr h h' : ℕ} (hD : 1 ≤ D0) (hh : h ≤ h') :
    iterCost n c D0 M K ℓ Dr h ≤ iterCost n c D0 M K ℓ Dr h' := by
  unfold iterCost
  have := compressCost_mono (s := (K * M + 2) * (M + 1)) (M := M) (n := n) (c := c) (ℓ := ℓ)
    (Dw := sDen D0 M Dr) (Bw := sNum n M D0 Dr) hD le_rfl hh
  omega

theorem levelCost_mono {n c D0 M K J ℓ Dr h h' : ℕ} (hD : 1 ≤ D0) (hh : h ≤ h') :
    levelCost n c D0 M K J ℓ Dr h ≤ levelCost n c D0 M K J ℓ Dr h' := by
  unfold levelCost asmCost uCost
  have h1 := iterCost_mono (n := n) (c := c) (M := M) (K := K) (ℓ := ℓ) (Dr := Dr) hD hh
  have h2 := Nat.mul_le_mul_left J h1
  have h3 := mixUCost_mono (n := n) (c := c) (nU := M) (R := (2 * mixUZ M M D0 D0 + 1) ^ 2)
    (show n * (c + 1) + 1 + (1 + J * iterCost n c D0 M K ℓ Dr h) ≤
      n * (c + 1) + 1 + (1 + J * iterCost n c D0 M K ℓ Dr h') by omega)
  gcongr

/-! ## Weights and lengths of the pure table -/

section Pure

variable {V D : Type} [DecidableEq V] [DecidableEq D] [Fintype D]

theorem wit_iterU (N : TurnNet V D ℚ) (ds : List D) (x : V) (b₀ : D) (h : ℕ) {M : ℕ}
    (hM : 1 ≤ M) (a b : D) (Fb : Mix D) (j : ℕ) :
    ∀ p ∈ iterU N ds x b₀ h M a b Fb j, Wit p.1 M M := by
  intro p hp
  cases j with
  | zero =>
    simp only [iterU, List.mem_singleton] at hp
    rw [hp]
    simpa using Wit.one.scale (show 0 < M by omega)
  | succ j =>
    exact (wit_compress N ds x b₀ h M (by omega) _ p hp).mono hM

theorem length_iterU_le_M [Fintype V] (N : TurnNet V D ℚ) (ds : List D) (x : V) (b₀ : D) (h : ℕ) {M : ℕ}
    (hM : 1 ≤ M) (a b : D) (Fb : Mix D) (j : ℕ) : (iterU N ds x b₀ h M a b Fb j).length ≤ M :=
  (length_iterU_le N ds x b₀ h M a b Fb j).trans (by omega)

theorem entry_length_iterU [Fintype V] (N : TurnNet V D ℚ) (ds : List D) (x : V) (b₀ : D)
    (h M : ℕ) (a b : D) (Fb : Mix D) (j : ℕ) :
    ∀ p ∈ iterU N ds x b₀ h M a b Fb j, p.2.length ≤ Fintype.card V :=
  fun p hp => length_le_card_of_headsNodup N (allNodup_iterU N ds x b₀ h M a b Fb j p hp)

variable [Fintype V]

/-- **The weights of every `F` mixture have the witness `(fDen, fNum)`, at every level.** -/
theorem wit_tblF {N : TurnNet V D ℚ} {D0 Dr : ℕ} (hB : NetBits N D0)
    (hr : ∀ a, Wit (N.r a) Dr Dr) (x : V) (b₀ : D) {M : ℕ} (hM : 1 ≤ M) (J : ℕ) (ds : List D)
    (h : ℕ) (a : D) :
    ∀ p ∈ tblF N x b₀ M J ds h a, Wit p.1 (fDen D0 M Dr) (fNum ds.length M D0 Dr) := by
  have hD0 := hB.pos
  have hDr := (hr a).pos
  by_cases hh : Fintype.card V ≤ h
  · rw [tblF_of_le N x b₀ M J ds hh]
    intro p hp
    have h1 := (wit_top N a (hr a) p hp).scale (show 0 < D0 * M by positivity)
    refine (h1.congr_D (by unfold fDen; ring)).mono ?_
    unfold fNum
    have : 2 * (Dr + Dr) * (D0 * M) ≤ (ds.length * M + 2) * (D0 * M) * (Dr + Dr) := by
      have := Nat.mul_le_mul_right (D0 * M * (Dr + Dr)) (show 2 ≤ ds.length * M + 2 by omega)
      nlinarith
    calc 2 * (Dr + Dr) * (D0 * M) ≤ (ds.length * M + 2) * (D0 * M) * (Dr + Dr) := this
      _ ≤ (ds.length * M + 2) * (D0 * M + ds.length * M * (D0 * M)) * (Dr + Dr) := by gcongr; omega
  · rw [tblF_of_lt N x b₀ M J ds (not_le.1 hh)]
    intro p hp
    have hU : ∀ b, ∀ q ∈ tblU N x b₀ M J ds h a b, Wit q.1 M M :=
      fun b => wit_iterU N ds x b₀ h hM a b _ J
    have h1 := wit_assemble N ds a (fun b => tblU N x b₀ M J ds h a b) hU (by omega)
      hB.wit_Q (hr a) p hp
    have hl := length_mixU_le N ds a (fun b => tblU N x b₀ M J ds h a b) (nU := M)
      fun b => length_iterU_le_M N ds x b₀ h hM a b _ J
    refine (h1.congr_D (by unfold fDen; ring)).mono ?_
    unfold fNum
    gcongr

/-- `F` mixtures have at most `K M + 2` lists. -/
theorem length_tblF_le_KM {N : TurnNet V D ℚ} {K : ℕ}
    (hK : ∀ a, (univ.filter fun b => N.Q a b ≠ 0).card ≤ K) (x : V) (b₀ : D) {M : ℕ} (hM : 1 ≤ M)
    (J : ℕ) {ds : List D} (hds : ∀ b, b ∈ ds) (h : ℕ) (a : D) :
    (tblF N x b₀ M J ds h a).length ≤ K * M + 2 := by
  have := length_tblF_le_of_deg N x b₀ M J hds hK h a
  rwa [max_eq_left hM] at this

theorem length_tblStored' (N : TurnNet V D ℚ) (x : V) (b₀ : D) (M J : ℕ) (ds : List D) (h : ℕ) :
    (tblStored N x b₀ M J ds h).length = ds.length := by
  rw [tblStored]
  split_ifs <;> simp

end Pure

/-! ## Times -/

section Times

variable {V D : Type} [DecidableEq V] [DecidableEq D] [Fintype D]
variable {o : NetOps V D} {N : TurnNet V D ℚ} {c D0 : ℕ}

/-- **Time of the iterates of step 2.** -/
theorem iterUM_time [Fintype V] (hN : o.Computes N) (hc : o.TimeLe c) (hB : NetBits N D0)
    {ds : List D} (hnd : ds.Nodup) (hds : ∀ b, b ∈ ds) (x : V) (b₀ : D) {h h' M K ℓ Dr : ℕ}
    (hh : h ≤ h') (hM : 1 ≤ M) (hℓ : Fintype.card V ≤ ℓ) (hDr : 0 < Dr) (a b : D) {Fb : Mix D}
    (hFn : Fb.length ≤ K * M + 2) (hFw : ∀ p ∈ Fb, Wit p.1 (fDen D0 M Dr) (fNum ds.length M D0 Dr))
    (hFl : ∀ p ∈ Fb, p.2.length ≤ ℓ) (j : ℕ) :
    (iterUM o ds x b₀ h M a b Fb j).time ≤ 1 + j * iterCost ds.length c D0 M K ℓ Dr h' := by
  have hD0 := hB.pos
  induction j with
  | zero => simp [iterUM]
  | succ j ih =>
    set it := (iterUM o ds x b₀ h M a b Fb j).val with hit
    have hitv : it = iterU N ds x b₀ h M a b Fb j := iterUM_val hN hnd hds x b₀ h M a b Fb j
    have hitn : it.length ≤ M := hitv ▸ length_iterU_le_M N ds x b₀ h hM a b Fb j
    have hitw : ∀ q ∈ it, Wit q.1 M M := hitv ▸ wit_iterU N ds x b₀ h hM a b Fb j
    have hitl : ∀ q ∈ it, q.2.length ≤ ℓ := fun q hq =>
      (entry_length_iterU N ds x b₀ h M a b Fb j q (hitv ▸ hq)).trans hℓ
    have hDF : 0 < fDen D0 M Dr := by unfold fDen; positivity
    -- the splice
    have tS := spliceM_time_le hN hc a b hFw hDF hitw (by omega) hB.wit_Q hFl hitl
    have tS' : (spliceM o a b Fb it).time ≤
        spliceCost (K * M + 2) M ℓ c (spliceZ M (fDen D0 M Dr) (fNum ds.length M D0 Dr) M M D0 D0) :=
      tS.trans (spliceCost_mono hFn hitn (spliceZ_mono hitn))
    -- the compression
    set sp := (spliceM o a b Fb it).val with hsp
    have hspv : sp = splice N a b Fb it := spliceM_val hN a b Fb it
    have hspn : sp.length ≤ (K * M + 2) * (M + 1) := by
      rw [hspv]
      exact (length_splice_le N a b Fb it).trans (Nat.mul_le_mul hFn (by omega))
    have hspl : ∀ p ∈ sp, p.2.length ≤ ℓ := fun p hp =>
      (length_le_card_splice N a b Fb it p (hspv ▸ hp)).trans hℓ
    have hspw : ∀ p ∈ sp, Wit p.1 (sDen D0 M Dr) (sNum ds.length M D0 Dr) := by
      intro p hp
      have := wit_splice N a b hFw hitw (by omega) hB.wit_Q p (hspv ▸ hp)
      refine this.mono ?_
      unfold sNum
      gcongr
    have tC := compressM_time_le hN hc hB hnd hds x b₀ h M sp hspl hspw
    have tC' := tC.trans (compressCost_mono (M := M) (n := ds.length) (c := c) (ℓ := ℓ)
      (Dw := sDen D0 M Dr) (Bw := sNum ds.length M D0 Dr) hD0 hspn hh)
    simp only [iterUM, time_bind]
    rw [← hit, ← hsp]
    unfold iterCost
    have e : (j + 1) * (spliceCost (K * M + 2) M ℓ c
        (spliceZ M (fDen D0 M Dr) (fNum ds.length M D0 Dr) M M D0 D0) +
        compressCost ((K * M + 2) * (M + 1)) M ds.length c D0 h' ℓ (sDen D0 M Dr)
          (sNum ds.length M D0 Dr)) =
        j * (spliceCost (K * M + 2) M ℓ c
        (spliceZ M (fDen D0 M Dr) (fNum ds.length M D0 Dr) M M D0 D0) +
        compressCost ((K * M + 2) * (M + 1)) M ds.length c D0 h' ℓ (sDen D0 M Dr)
          (sNum ds.length M D0 Dr)) +
        (spliceCost (K * M + 2) M ℓ c
        (spliceZ M (fDen D0 M Dr) (fNum ds.length M D0 Dr) M M D0 D0) +
        compressCost ((K * M + 2) * (M + 1)) M ds.length c D0 h' ℓ (sDen D0 M Dr)
          (sNum ds.length M D0 Dr)) := by ring
    unfold iterCost at ih
    omega

/-- The hypotheses on a stored level `T` used by the next level: one entry per listed dart, and
every looked-up `F_b` has at most `K M + 2` lists of length `≤ ℓ` with weights `(fDen, fNum)`. -/
structure LevelOK (ds : List D) (D0 M K ℓ Dr : ℕ) (T : List (D × Mix D)) : Prop where
  len : T.length = ds.length
  num : ∀ b, (fetch [] T b).length ≤ K * M + 2
  wit : ∀ b, ∀ p ∈ fetch [] T b, Wit p.1 (fDen D0 M Dr) (fNum ds.length M D0 Dr)
  lists : ∀ b, ∀ p ∈ fetch [] T b, p.2.length ≤ ℓ

theorem uM_time [Fintype V] (hN : o.Computes N) (hc : o.TimeLe c) (hB : NetBits N D0)
    {ds : List D} (hnd : ds.Nodup) (hds : ∀ b, b ∈ ds) (x : V) (b₀ : D) {h h' M K J ℓ Dr : ℕ}
    (hh : h ≤ h') (hM : 1 ≤ M) (hℓ : Fintype.card V ≤ ℓ) (hDr : 0 < Dr) {T : List (D × Mix D)}
    (hT : LevelOK ds D0 M K ℓ Dr T) (a b : D) :
    (uM o ds x b₀ h M J T a b).time ≤ uCost ds.length c D0 M K J ℓ Dr h' := by
  have t1 := fetchM_time_le hc.eqD [] T b
  rw [hT.len] at t1
  have hv := fetchM_val hN.eqD [] T b
  have t2 := iterUM_time hN hc hB hnd hds x b₀ (Fb := (fetchM o.eqD [] T b).val) hh hM hℓ hDr a b
    (by rw [hv]; exact hT.num b) (by rw [hv]; exact hT.wit b) (by rw [hv]; exact hT.lists b) J
  simp only [uM, time_bind]
  unfold uCost
  omega

/-- **Time of one stored level.** -/
theorem levelM_time [Fintype V] (hN : o.Computes N) (hc : o.TimeLe c) (hB : NetBits N D0)
    {ds : List D} (hnd : ds.Nodup) (hds : ∀ b, b ∈ ds) (x : V) (b₀ : D) {h h' M K J ℓ Dr : ℕ}
    (hh : h ≤ h') (hM : 1 ≤ M) (hℓ : Fintype.card V ≤ ℓ) (hr : ∀ a, Wit (N.r a) Dr Dr)
    (hDr : 0 < Dr) {T : List (D × Mix D)} (hT : LevelOK ds D0 M K ℓ Dr T) :
    (levelM o ds x b₀ h M J T).time ≤ levelCost ds.length c D0 M K J ℓ Dr h' := by
  have hUv : ∀ a b, (uM o ds x b₀ h M J T a b).val = iterU N ds x b₀ h M a b (fetch [] T b) J :=
    fun a b => uM_val hN hnd hds x b₀ h M J T a b
  have hA : ∀ a, (assembleM o ds a (uM o ds x b₀ h M J T a)).time ≤
      asmCost ds.length c (uCost ds.length c D0 M K J ℓ Dr h') M ℓ D0 Dr := by
    intro a
    have := assembleM_time_le hN hc ds a (uM o ds x b₀ h M J T a)
      (TU := uCost ds.length c D0 M K J ℓ Dr h') (nU := M) (DU := M) (BU := M) (DQ := D0)
      (BQ := D0) (Dr := Dr) (Br := Dr) (ℓ := ℓ)
      (fun b => uM_time hN hc hB hnd hds x b₀ hh hM hℓ hDr hT a b)
      (fun b => by rw [hUv]; exact length_iterU_le_M N ds x b₀ h hM a b _ J)
      (fun b => by rw [hUv]; exact wit_iterU N ds x b₀ h hM a b _ J)
      (fun b p hp => by
        rw [hUv] at hp; exact (entry_length_iterU N ds x b₀ h M a b _ J p hp).trans hℓ)
      (by omega) hB.wit_Q (hr a)
    unfold asmCost
    exact this
  unfold levelM levelCost
  rw [mapL_time]
  have := sum_map_le_mul ds (fun a => (do
      let F ← assembleM o ds a (uM o ds x b₀ h M J T a)
      pure (a, F) : TimeM (D × Mix D)).time)
    (asmCost ds.length c (uCost ds.length c D0 M K J ℓ Dr h') M ℓ D0 Dr) fun a _ => by
      simp only [time_bind, time_pure, add_zero]; exact hA a
  have e : ds.length * (asmCost ds.length c (uCost ds.length c D0 M K J ℓ Dr h') M ℓ D0 Dr + 1)
      + 1 = ds.length * asmCost ds.length c (uCost ds.length c D0 M K J ℓ Dr h') M ℓ D0 Dr +
        ds.length + 1 := by ring
  omega

/-- **Time of the top level.** -/
theorem topLevelM_time (hN : o.Computes N) (hc : o.TimeLe c) (ds : List D) {Dr : ℕ}
    (hr : ∀ a, Wit (N.r a) Dr Dr) : (topLevelM o ds).time ≤ topCost ds.length c Dr := by
  unfold topLevelM topCost
  rw [mapL_time]
  have := sum_map_le_mul ds (fun a => (do
      let F ← topM o a
      pure (a, F) : TimeM (D × Mix D)).time)
    (c + mulRCost 1 1 (mulRZ 1 1 1 Dr Dr)) fun a _ => by
      simp only [time_bind, time_pure, add_zero]; exact topM_time_le hN hc a (hr a)
  have e : ds.length * (c + mulRCost 1 1 (mulRZ 1 1 1 Dr Dr) + 1) + 1 =
      ds.length * (c + mulRCost 1 1 (mulRZ 1 1 1 Dr Dr)) + ds.length + 1 := by ring
  omega

/-- A stored level of the pure table satisfies the hypotheses of the next level. -/
theorem levelOK_tblStored [Fintype V] {N : TurnNet V D ℚ} (hB : NetBits N D0) {ds : List D}
    (hds : ∀ b, b ∈ ds) (x : V) (b₀ : D) {M K J ℓ Dr : ℕ} (hM : 1 ≤ M)
    (hK : ∀ a, (univ.filter fun b => N.Q a b ≠ 0).card ≤ K) (hℓ : Fintype.card V ≤ ℓ)
    (hr : ∀ a, Wit (N.r a) Dr Dr) (h : ℕ) :
    LevelOK ds D0 M K ℓ Dr (tblStored N x b₀ M J ds h) := by
  refine ⟨length_tblStored' N x b₀ M J ds h, fun b => ?_, fun b => ?_, fun b => ?_⟩
  · rw [fetch_tblStored N x b₀ M J hds]; exact length_tblF_le_KM hK x b₀ hM J hds h b
  · rw [fetch_tblStored N x b₀ M J hds]; exact wit_tblF hB hr x b₀ hM J ds h b
  · rw [fetch_tblStored N x b₀ M J hds]
    exact fun p hp => (length_le_card_tblF N x b₀ M J ds h b p hp).trans hℓ

/-- **Time of the stored table** from level `h ≤ nV` up. -/
theorem tblAuxM_time [Fintype V] (hN : o.Computes N) (hc : o.TimeLe c) (hB : NetBits N D0)
    {ds : List D} (hnd : ds.Nodup) (hds : ∀ b, b ∈ ds) {nV : ℕ} (hnV : nV = Fintype.card V)
    (x : V) (b₀ : D) {M K J ℓ Dr : ℕ} (hM : 1 ≤ M)
    (hK : ∀ a, (univ.filter fun b => N.Q a b ≠ 0).card ≤ K) (hℓ : Fintype.card V ≤ ℓ)
    (hr : ∀ a, Wit (N.r a) Dr Dr) (hDr : 0 < Dr) :
    ∀ fuel h, h ≤ nV → nV - h ≤ fuel →
      (tblAuxM o nV x b₀ M J ds fuel h).time ≤
        (nV - h) * (2 * sizeN nV + 1 + levelCost ds.length c D0 M K J ℓ Dr nV) +
          (2 * sizeN nV + 1) + topCost ds.length c Dr := by
  have tTop := topLevelM_time hN hc ds hr
  intro fuel
  induction fuel with
  | zero =>
    intro h hh hf
    have hhe : h = nV := by omega
    subst hhe
    simp only [tblAuxM, time_bind, leN_time]
    omega
  | succ fuel ih =>
    intro h hh hf
    have hsz : sizeN h ≤ sizeN nV := size_mono hh
    by_cases hcmp : nV ≤ h
    · have hhe : h = nV := by omega
      subst hhe
      simp only [tblAuxM, time_bind, leN_time, leN_val, le_refl, decide_true, if_true]
      omega
    · have hv := tblAuxM_val hN hnd hds hnV x b₀ M J fuel (h + 1) (by omega)
      have hT := levelOK_tblStored (J := J) hB hds x b₀ hM hK hℓ hr (h + 1)
      rw [← hv] at hT
      have tL := levelM_time hN hc hB hnd hds x b₀ (h := h) (h' := nV) (J := J) hh hM hℓ hr hDr hT
      have tI := ih (h + 1) (by omega) (by omega)
      simp only [tblAuxM, time_bind, leN_time, leN_val, hcmp, decide_false, Bool.false_eq_true,
        if_false]
      have e : nV - h = (nV - (h + 1)) + 1 := by omega
      rw [e]
      have e2 : (nV - (h + 1) + 1) * (2 * sizeN nV + 1 + levelCost ds.length c D0 M K J ℓ Dr nV) =
          (nV - (h + 1)) * (2 * sizeN nV + 1 + levelCost ds.length c D0 M K J ℓ Dr nV) +
          (2 * sizeN nV + 1 + levelCost ds.length c D0 M K J ℓ Dr nV) := by ring
      omega

end Times

end IsingRun

end CriticalCounting.Walks.Cost
