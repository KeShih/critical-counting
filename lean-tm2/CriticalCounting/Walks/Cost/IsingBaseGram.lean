import CriticalCounting.Walks.Cost.IsingBase

/-!
# Walks/Cost/IsingBaseGram: bit sizes and cost of the avoidance DP and the Gram matrix

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §2.1
("Compression") and §2, last paragraph:

> For an inner product only matching darts contribute. Their common head must be hit and all
> earlier heads in both lists avoided. Subtract two ordinary Markov probabilities of avoidance,
> one with the common head also forbidden. Multiply by the two signs. Thus the Gram matrix in
> Lemma 1.1 is computable.
> …
> The Gram calculations use at most `N` raw steps. Each transition has denominator at most `d`,
> so a common denominator for raw path probabilities divides `(d!)^N`.

## Bit sizes (generic network)

`NetBits N D0`: `D0 > 0` is a common denominator of all turn weights (`Q_ab · D0 ∈ ℤ`) and every
absolute row sum is at most one (`∑_b |Q_ab| ≤ 1`).  Then
* `NetBits.wit_Q : Wit (Q a b) D0 D0`;
* `wit_avoidAux : Wit (avoidAux N H k a) (D0^k) (D0^k)` (`|·| ≤ 1`, denominator divides `D0^k`:
  the paper's "common denominator for raw path probabilities");
* `wit_avoidMass : Wit (avoidMass N x b₀ h H) (D0^h) (D0^h)`;
* `wit_gram : Wit (gram N x b₀ h L₁ L₂) (D0^h) (|L₁| · (|L₂| · (2 D0^h)))` (and `wit_gramDP`).

## Mirrors (all with value theorems)

* `avoidTermM`, `avoidStepM`, `avoidTabM`: the tabulated avoidance DP `Lists.avoidTab`
  (`avoidTabM_val`); `avoidMassDPM` (`avoidMassDPM_val`: `= Lists.avoidMassDP`);
* `termsM` (`termsM_val`), `gramPairM`, `gramDPM` (`gramDPM_val : = Lists.gramDP`);
* `gramTableM o ds x b₀ h m`: the Gram matrix of all lists of a mixture, stored as a list of rows
  (`gramTableM_val`, `gramTable_entry`).

## Time bounds

With `n = |ds|`, oracle cost `c`, `E_k = 2(k · size D0 + 1)`:
* `avoidTabM_time_le : time (avoidTabM … k) ≤ (k+1) · avoidCost n |H| c E_k`, where
  `avoidCost n hl c E = (n+1)² ((hl+n+2)(c+1) + 2(2E+1)²)`;
* `avoidMassDPM_time_le : ≤ (h+1) · avoidCost n L c E_h` (frozen list of length `≤ L`);
* `gramDPM_time_le : ≤ gramCost n c D0 h |L₁| |L₂|` with
  `gramCost = (ℓ₁+1)(ℓ₂+1)(2((h+1) avoidCost n (ℓ₁+ℓ₂+1) c E_h) + 3(2 gramSize+1)² + 2c + ℓ₁ + ℓ₂ + 4)`
  and `gramSize D0 h ℓ₁ ℓ₂ = size(2(ℓ₁+1)(ℓ₂+1) D0^h) + size(D0^h)` (a bound for the size of every
  rational in the Gram computation);
* `gramTableM_time_le : ≤ (|m|+1)² (gramCost n c D0 h ℓ ℓ + 1)` (all lists of length `≤ ℓ`).

All are polynomial in `n, c, h, ℓ, size D0` (`avoidCost` is cubic in `n + |H|` times `(c+1)` plus
`n² (h · size D0)²`).

## Deviations

* The mirrors evaluate each `avoidMassDP` by recomputing its DP (as the specification does); the
  frozen sets are lists (`t₁ ++ t₂`, `head :: (t₁ ++ t₂)`) tested by linear scans.
* The `Finset` sums `∑ b` of `avoidTab` are evaluated as list sums over `ds`; the value theorems
  assume `ds.Nodup` and `∀ b, b ∈ ds`.
* `wit_gram` uses the crude bound `|gram| ≤ 2|L₁||L₂|` (not the Cauchy–Schwarz bound `≤ 1`); it is
  polynomial and avoids the real-analytic Gram identity.
-/

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Cost

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists
open Finset

variable {V D : Type} [DecidableEq V] [DecidableEq D]

/-! ## Bit sizes -/

/-- Bit hypotheses on a rational network: `D0 > 0` clears every turn weight and every absolute
row sum is at most one. -/
structure NetBits [Fintype D] (N : TurnNet V D ℚ) (D0 : ℕ) : Prop where
  pos : 0 < D0
  den : ∀ a b, ∃ z : ℤ, N.Q a b * D0 = z
  row : ∀ a, ∑ b, |N.Q a b| ≤ 1

section Bits

variable [Fintype D] {N : TurnNet V D ℚ} {D0 : ℕ}

theorem NetBits.abs_Q_le (hB : NetBits N D0) (a b : D) : |N.Q a b| ≤ 1 :=
  (Finset.single_le_sum (f := fun b => |N.Q a b|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ b)).trans (hB.row a)

theorem NetBits.wit_Q (hB : NetBits N D0) (a b : D) : Wit (N.Q a b) D0 D0 :=
  Wit.of_abs_le_one hB.pos (hB.den a b) (hB.abs_Q_le a b)

theorem Wit.int_mul {x : ℚ} {D B : ℕ} (h : Wit x D B) (E : ℕ) :
    ∃ z : ℤ, x * ((D * E : ℕ) : ℚ) = z := by
  obtain ⟨_, z, hz, _⟩ := h
  exact ⟨z * E, by push_cast; rw [← mul_assoc, hz]⟩

theorem avoidAux_abs_le (hB : NetBits N D0) (H : Finset V) (k : ℕ) (a : D) :
    |avoidAux N H k a| ≤ 1 := by
  induction k generalizing a with
  | zero => simp [avoidAux]
  | succ k ih =>
    simp only [avoidAux]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun b _ => ?_).trans
      (hB.row a))
    rw [abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    split_ifs
    · simp
    · exact ih b

/-- **Raw path probabilities**: the avoidance mass after `k` raw steps has denominator dividing
`D0^k` and absolute value at most one. -/
theorem wit_avoidAux (hB : NetBits N D0) (H : Finset V) (k : ℕ) (a : D) :
    Wit (avoidAux N H k a) (D0 ^ k) (D0 ^ k) := by
  induction k generalizing a with
  | zero => simpa [avoidAux] using Wit.one
  | succ k ih =>
    have hp : 0 < D0 * D0 ^ k := Nat.mul_pos hB.pos (pow_pos hB.pos k)
    have hterm : ∀ b ∈ (univ : Finset D),
        Wit (N.Q a b * (if N.head b ∈ H then 0 else avoidAux N H k b)) (D0 * D0 ^ k)
          (D0 * D0 ^ k) := by
      intro b _
      refine (hB.wit_Q a b).mul ?_
      split_ifs
      · exact (Wit.zero (pow_pos hB.pos k)).mono (Nat.zero_le _)
      · exact ih b
    have hs := Wit.finset_sum hp hterm
    have h1 : Wit (avoidAux N H (k + 1) a) (D0 * D0 ^ k) (D0 * D0 ^ k) :=
      Wit.of_abs_le_one hp hs.int (avoidAux_abs_le hB H (k + 1) a)
    rwa [← pow_succ'] at h1

theorem avoidMass_abs_le (hB : NetBits N D0) (x : V) (b₀ : D) (h : ℕ) (H : Finset V) :
    |avoidMass N x b₀ h H| ≤ 1 := by
  match h with
  | 0 => simp [avoidMass]
  | 1 => simp only [avoidMass]; split_ifs <;> simp
  | k + 2 =>
    simp only [avoidMass]
    split_ifs
    · simp
    · exact avoidAux_abs_le hB H k b₀

/-- The avoidance masses of `µ_h` have the witness `(D0^h, D0^h)`. -/
theorem wit_avoidMass (hB : NetBits N D0) (x : V) (b₀ : D) (h : ℕ) (H : Finset V) :
    Wit (avoidMass N x b₀ h H) (D0 ^ h) (D0 ^ h) := by
  have hp : 0 < D0 ^ h := pow_pos hB.pos h
  refine Wit.of_abs_le_one hp ?_ (avoidMass_abs_le hB x b₀ h H)
  match h with
  | 0 => exact ⟨0, by simp [avoidMass]⟩
  | 1 =>
    simp only [avoidMass]
    split_ifs
    · exact ⟨0, by simp⟩
    · exact ⟨D0, by simp⟩
  | k + 2 =>
    simp only [avoidMass]
    split_ifs
    · exact ⟨0, by simp⟩
    · have := (wit_avoidAux hB H k b₀).int_mul (D0 ^ 2)
      rwa [← pow_add] at this

theorem wit_sgnK (σ : Bool) : Wit (sgnK σ : ℚ) 1 1 := by
  cases σ
  · simpa [sgnK] using Wit.one.neg
  · simpa [sgnK] using Wit.one

theorem length_terms (N : TurnNet V D ℚ) (seen : Finset V) (L : SList D) :
    (terms N seen L).length = L.length := by
  induction L generalizing seen with
  | nil => rfl
  | cons p L ih => obtain ⟨a, σ⟩ := p; simp [terms, ih]

theorem wit_gramTerm (hB : NetBits N D0) (x : V) (b₀ : D) (h : ℕ)
    (t₁ t₂ : D × Bool × Finset V) : Wit (gramTerm N x b₀ h t₁ t₂) (D0 ^ h) (2 * D0 ^ h) := by
  unfold gramTerm
  split_ifs
  · have h1 := ((wit_sgnK t₁.2.1).mul (wit_sgnK t₂.2.1)).mul
      ((wit_avoidMass hB x b₀ h (t₁.2.2 ∪ t₂.2.2)).sub
        (wit_avoidMass hB x b₀ h (insert (N.head t₁.1) (t₁.2.2 ∪ t₂.2.2))))
    simp only [one_mul] at h1
    exact h1.mono (by omega)
  · exact Wit.zero (pow_pos hB.pos h) |>.mono (Nat.zero_le _)

/-- **Gram entries**: denominator dividing `D0^h`, numerator at most `2|L₁||L₂| D0^h`. -/
theorem wit_gram (hB : NetBits N D0) (x : V) (b₀ : D) (h : ℕ) (L₁ L₂ : SList D) :
    Wit (gram N x b₀ h L₁ L₂) (D0 ^ h) (L₁.length * (L₂.length * (2 * D0 ^ h))) := by
  have hp : 0 < D0 ^ h := pow_pos hB.pos h
  unfold gram
  have := Wit.list_sum (D := D0 ^ h) (B := L₂.length * (2 * D0 ^ h)) hp
    (l := (terms N ∅ L₁).map fun t₁ => ((terms N ∅ L₂).map fun t₂ =>
      gramTerm N x b₀ h t₁ t₂).sum) (by
    intro y hy
    obtain ⟨t₁, -, rfl⟩ := List.mem_map.1 hy
    have := Wit.list_sum (D := D0 ^ h) (B := 2 * D0 ^ h) hp
      (l := (terms N ∅ L₂).map fun t₂ => gramTerm N x b₀ h t₁ t₂) (by
      intro z hz
      obtain ⟨t₂, -, rfl⟩ := List.mem_map.1 hz
      exact wit_gramTerm hB x b₀ h t₁ t₂)
    simpa [length_terms] using this)
  simpa [length_terms] using this

theorem wit_gramDP (hB : NetBits N D0) {ds : List D} (hds : ∀ b, b ∈ ds) (x : V) (b₀ : D)
    (h : ℕ) (L₁ L₂ : SList D) :
    Wit (gramDP N ds x b₀ h L₁ L₂) (D0 ^ h) (L₁.length * (L₂.length * (2 * D0 ^ h))) := by
  rw [gramDP_eq N hds]
  exact wit_gram hB x b₀ h L₁ L₂

end Bits

/-! ## The avoidance DP -/

/-- One summand of a DP step: `Q_ab · (0 if head b ∈ H else T_b)`. -/
def avoidTermM (o : NetOps V D) (H : List V) (T : List (D × ℚ)) (a b : D) : TimeM ℚ := do
  let q ← o.Q a b
  let v ← o.head b
  let inH ← memM o.eqV v H
  let y ← if inH then pure 0 else fetchM o.eqD 0 T b
  mulQ q y

/-- One step of the avoidance DP: the new vector over `ds` from the stored one `T`. -/
def avoidStepM (o : NetOps V D) (H : List V) (ds : List D) (T : List (D × ℚ)) :
    TimeM (List (D × ℚ)) :=
  mapL (fun a => do
    let s ← sumL (avoidTermM o H T a) ds
    charge (a, s) 1) ds

/-- **The tabulated avoidance DP** (mirror of `Lists.avoidTab`). -/
def avoidTabM (o : NetOps V D) (H : List V) (ds : List D) : ℕ → TimeM (List (D × ℚ))
  | 0 => charge (ds.map fun a => (a, 1)) (ds.length + 1)
  | k + 1 => do
    let T ← avoidTabM o H ds k
    avoidStepM o H ds T

/-- Mirror of `Lists.avoidMassDP` (frozen set given as a list). -/
def avoidMassDPM (o : NetOps V D) (ds : List D) (x : V) (b₀ : D) : ℕ → List V → TimeM ℚ
  | 0, _ => pure 0
  | 1, H => do
    let bx ← memM o.eqV x H
    pure (if bx then 0 else 1)
  | k + 2, H => do
    let bx ← memM o.eqV x H
    let v ← o.head b₀
    let bv ← memM o.eqV v H
    if bx || bv then pure 0 else do
      let T ← avoidTabM o H ds k
      fetchM o.eqD 0 T b₀

section DPValue

variable [Fintype D] {o : NetOps V D} {N : TurnNet V D ℚ}

theorem avoidTermM_val (hN : o.Computes N) {H : List V} {Hs : Finset V}
    (hH : ∀ v, v ∈ H ↔ v ∈ Hs) (T : List (D × ℚ)) (a b : D) :
    (avoidTermM o H T a b).val = N.Q a b * (if N.head b ∈ Hs then 0 else fetch 0 T b) := by
  simp only [avoidTermM, val_bind, val_ite, val_pure, mulQ_val, hN.Q, hN.head,
    memM_val hN.eqV, fetchM_val hN.eqD, decide_eq_true_eq, hH]
  split_ifs <;> rfl

theorem avoidTabM_val (hN : o.Computes N) {H : List V} {Hs : Finset V}
    (hH : ∀ v, v ∈ H ↔ v ∈ Hs) {ds : List D} (hnd : ds.Nodup) (hds : ∀ b, b ∈ ds) (k : ℕ) :
    (avoidTabM o H ds k).val = avoidTab N Hs ds k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [avoidTabM, val_bind, ih, avoidStepM, mapL_val, avoidTab]
    refine List.map_congr_left fun a _ => ?_
    simp only [val_charge, sumL_val, avoidTermM_val hN hH]
    rw [sum_univ_eq_list_sum hnd hds]

theorem length_avoidTab (N : TurnNet V D ℚ) (H : Finset V) (ds : List D) (k : ℕ) :
    (avoidTab N H ds k).length = ds.length := by
  cases k <;> simp [avoidTab]

theorem avoidMassDPM_val (hN : o.Computes N) {H : List V} {Hs : Finset V}
    (hH : ∀ v, v ∈ H ↔ v ∈ Hs) {ds : List D} (hnd : ds.Nodup) (hds : ∀ b, b ∈ ds) (x : V)
    (b₀ : D) (h : ℕ) : (avoidMassDPM o ds x b₀ h H).val = avoidMassDP N ds x b₀ h Hs := by
  match h with
  | 0 => rfl
  | 1 =>
    simp only [avoidMassDPM, avoidMassDP, val_bind, val_pure, memM_val hN.eqV, decide_eq_true_eq,
      hH]
  | k + 2 =>
    simp only [avoidMassDPM, avoidMassDP, val_bind, val_pure, val_ite, memM_val hN.eqV, hN.head,
      fetchM_val hN.eqD, avoidTabM_val hN hH hnd hds, Bool.or_eq_true, decide_eq_true_eq, hH]

end DPValue

/-! ### Time of the DP -/

/-- The time budget of one step of the avoidance DP: `n` darts, frozen list of length `hl`,
oracle cost `c`, operand sizes at most `E`. -/
def avoidCost (n hl c E : ℕ) : ℕ := (n + 1) ^ 2 * ((hl + n + 2) * (c + 1) + 2 * (2 * E + 1) ^ 2)

theorem avoidCost_mono {n hl c E n' hl' c' E' : ℕ} (hn : n ≤ n') (hh : hl ≤ hl') (hc : c ≤ c')
    (hE : E ≤ E') : avoidCost n hl c E ≤ avoidCost n' hl' c' E' := by
  unfold avoidCost
  gcongr

theorem one_le_avoidCost (n hl c E : ℕ) : 1 ≤ avoidCost n hl c E := by
  unfold avoidCost
  have : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have : 1 ≤ (hl + n + 2) * (c + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  nlinarith

theorem le_avoidCost {X n hl c E : ℕ} (hX : X ≤ (hl + n + 2) * (c + 1)) :
    X ≤ avoidCost n hl c E := by
  unfold avoidCost
  calc X ≤ (hl + n + 2) * (c + 1) + 2 * (2 * E + 1) ^ 2 := hX.trans (Nat.le_add_right _ _)
    _ ≤ (n + 1) ^ 2 * ((hl + n + 2) * (c + 1) + 2 * (2 * E + 1) ^ 2) :=
      Nat.le_mul_of_pos_left _ (by positivity)

theorem size_pow_D0_le (D0 k : ℕ) : Nat.size (D0 ^ k) ≤ k * Nat.size D0 + 1 := size_pow_le D0 k

section DPTime

variable [Fintype D] {o : NetOps V D} {N : TurnNet V D ℚ} {c D0 : ℕ}

/-- Absolute value of a partial sum of a DP step. -/
theorem abs_suffix_le (hB : NetBits N D0) (a : D) {l : List D} (hl : l.Nodup) (f : D → ℚ)
    (hf : ∀ b, |f b| ≤ |N.Q a b|) : |(l.map f).sum| ≤ 1 := by
  rw [← List.sum_toFinset f hl]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun b _ => hf b).trans ?_
  exact (Finset.sum_le_univ_sum_of_nonneg fun b => abs_nonneg _).trans (hB.row a)

theorem avoidStepM_time_le (hN : o.Computes N) (hc : o.TimeLe c) (hB : NetBits N D0)
    {H : List V} {Hs : Finset V} (hH : ∀ v, v ∈ H ↔ v ∈ Hs) {ds : List D} (hnd : ds.Nodup)
    (hds : ∀ b, b ∈ ds) (k : ℕ) :
    (avoidStepM o H ds (avoidTab N Hs ds k)).time ≤
      avoidCost ds.length H.length c (2 * ((k + 1) * Nat.size D0 + 1)) := by
  set E := 2 * ((k + 1) * Nat.size D0 + 1) with hE
  set n := ds.length with hn
  set T := avoidTab N Hs ds k
  have hfetch : ∀ b, fetch 0 T b = avoidAux N Hs k b := fun b => fetch_avoidTab N Hs hds k b
  have hpk := pow_pos hB.pos k
  have hpk1 := pow_pos hB.pos (k + 1)
  have hsz : Nat.size (D0 ^ (k + 1)) ≤ (k + 1) * Nat.size D0 + 1 := size_pow_D0_le D0 (k + 1)
  have hszk : Nat.size (D0 ^ k) ≤ k * Nat.size D0 + 1 := size_pow_D0_le D0 k
  -- the value of a summand
  have hval : ∀ a b, (avoidTermM o H T a b).val =
      N.Q a b * (if N.head b ∈ Hs then 0 else avoidAux N Hs k b) := by
    intro a b
    rw [avoidTermM_val hN hH, hfetch]
  -- witness of a summand
  have hwit : ∀ a b, Wit (avoidTermM o H T a b).val (D0 ^ (k + 1)) (D0 ^ (k + 1)) := by
    intro a b
    rw [hval]
    have h1 := (hB.wit_Q a b).mul (show Wit (if N.head b ∈ Hs then 0 else avoidAux N Hs k b)
      (D0 ^ k) (D0 ^ k) by
        split_ifs
        · exact (Wit.zero hpk).mono (Nat.zero_le _)
        · exact wit_avoidAux hB Hs k b)
    rwa [← pow_succ'] at h1
  -- time of a summand
  have hterm : ∀ a b, (avoidTermM o H T a b).time ≤
      (H.length + n + 2) * (c + 1) + (2 * E + 1) ^ 2 := by
    intro a b
    have hq := hc.Q a b
    have hh := hc.head b
    have hm := memM_time_le hc.eqV ((o.head b).val) H
    have hf := fetchM_time_le hc.eqD (0 : ℚ) T b
    rw [length_avoidTab] at hf
    have hsq : sizeQ (o.Q a b).val ≤ Nat.size D0 + Nat.size D0 := by
      rw [hN.Q]; exact (hB.wit_Q a b).sizeQ_le
    have hsy : ∀ y : ℚ, Wit y (D0 ^ k) (D0 ^ k) → sizeQ y ≤ 2 * (k * Nat.size D0 + 1) := by
      intro y hy; have := hy.sizeQ_le; omega
    simp only [avoidTermM, time_bind, time_ite, time_pure, mulQ_time, val_pure]
    have hD0 : Nat.size D0 ≤ k * Nat.size D0 + Nat.size D0 := Nat.le_add_left _ _
    split_ifs with hin
    · have h0 : sizeQ (0 : ℚ) ≤ 2 * (k * Nat.size D0 + 1) := by rw [sizeQ_zero]; omega
      have hop : (sizeQ (o.Q a b).val + sizeQ 0 + 1) ^ 2 ≤ (2 * E + 1) ^ 2 :=
        Nat.pow_le_pow_left (by rw [hE]; nlinarith) 2
      nlinarith
    · have hy : sizeQ (fetchM o.eqD 0 T b).val ≤ 2 * (k * Nat.size D0 + 1) := by
        rw [fetchM_val hN.eqD, hfetch]; exact hsy _ (wit_avoidAux hB Hs k b)
      have hop : (sizeQ (o.Q a b).val + sizeQ (fetchM o.eqD 0 T b).val + 1) ^ 2 ≤
          (2 * E + 1) ^ 2 := Nat.pow_le_pow_left (by rw [hE]; nlinarith) 2
      nlinarith
  -- time of one row sum
  have hrow : ∀ a, (sumL (avoidTermM o H T a) ds).time ≤
      n * ((H.length + n + 2) * (c + 1) + 2 * (2 * E + 1) ^ 2) := by
    intro a
    have hS : ∀ j, sizeQ ((ds.drop j).map fun b => (avoidTermM o H T a b).val).sum ≤ E := by
      intro j
      have hw : Wit ((ds.drop j).map fun b => (avoidTermM o H T a b).val).sum (D0 ^ (k + 1))
          (D0 ^ (k + 1)) := by
        refine Wit.of_abs_le_one hpk1 ?_ ?_
        · exact (Wit.list_sum hpk1 fun y hy => by
            obtain ⟨b, -, rfl⟩ := List.mem_map.1 hy; exact hwit a b).int
        · refine abs_suffix_le hB a (hnd.sublist (List.drop_sublist _ _)) _ fun b => ?_
          rw [hval, abs_mul]
          refine mul_le_of_le_one_right (abs_nonneg _) ?_
          split_ifs
          · simp
          · exact avoidAux_abs_le hB Hs k b
      have := hw.sizeQ_le
      omega
    have hx : ∀ b ∈ ds, sizeQ (avoidTermM o H T a b).val ≤ E := by
      intro b _
      have := (hwit a b).sizeQ_le
      omega
    refine (sumL_time_le _ ds E hx hS).trans ?_
    have := sum_map_le_mul ds (fun b => (avoidTermM o H T a b).time) _ fun b _ => hterm a b
    rw [← hn] at this ⊢
    nlinarith
  -- the step
  unfold avoidStepM
  rw [mapL_time]
  have hX : ∀ a ∈ ds, (do
      let s ← sumL (avoidTermM o H T a) ds
      charge (a, s) 1 : TimeM (D × ℚ)).time ≤
        n * ((H.length + n + 2) * (c + 1) + 2 * (2 * E + 1) ^ 2) + 1 := by
    intro a _
    simp only [time_bind, time_charge]
    exact Nat.add_le_add_right (hrow a) 1
  have h1 := sum_map_le_mul ds _ _ hX
  rw [← hn] at h1 ⊢
  unfold avoidCost
  set X := (H.length + n + 2) * (c + 1) + 2 * (2 * E + 1) ^ 2
  have hX1 : 1 ≤ X := by
    have : 1 ≤ (H.length + n + 2) * (c + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  nlinarith

/-- **Time of the tabulated avoidance DP** for `k` steps. -/
theorem avoidTabM_time_le (hN : o.Computes N) (hc : o.TimeLe c) (hB : NetBits N D0)
    {H : List V} {Hs : Finset V} (hH : ∀ v, v ∈ H ↔ v ∈ Hs) {ds : List D} (hnd : ds.Nodup)
    (hds : ∀ b, b ∈ ds) (k : ℕ) :
    (avoidTabM o H ds k).time ≤
      (k + 1) * avoidCost ds.length H.length c (2 * (k * Nat.size D0 + 1)) := by
  induction k with
  | zero =>
    simp only [avoidTabM, time_charge, zero_add, one_mul]
    exact le_avoidCost (by nlinarith)
  | succ k ih =>
    simp only [avoidTabM, time_bind, avoidTabM_val hN hH hnd hds]
    have h1 := avoidStepM_time_le hN hc hB hH hnd hds k
    have h2 : avoidCost ds.length H.length c (2 * (k * Nat.size D0 + 1)) ≤
        avoidCost ds.length H.length c (2 * ((k + 1) * Nat.size D0 + 1)) :=
      avoidCost_mono le_rfl le_rfl le_rfl (by nlinarith)
    nlinarith

/-- **Time of one avoidance mass** (frozen list of length at most `L`). -/
theorem avoidMassDPM_time_le (hN : o.Computes N) (hc : o.TimeLe c) (hB : NetBits N D0)
    {H : List V} {Hs : Finset V} (hH : ∀ v, v ∈ H ↔ v ∈ Hs) {ds : List D} (hnd : ds.Nodup)
    (hds : ∀ b, b ∈ ds) (x : V) (b₀ : D) (h : ℕ) {L : ℕ} (hL : H.length ≤ L) :
    (avoidMassDPM o ds x b₀ h H).time ≤
      (h + 1) * avoidCost ds.length L c (2 * (h * Nat.size D0 + 1)) := by
  set A := avoidCost ds.length L c (2 * (h * Nat.size D0 + 1)) with hAdef
  have hmem : ∀ v, (memM o.eqV v H).time ≤ A := fun v =>
    (memM_time_le hc.eqV v H).trans (le_avoidCost (by nlinarith))
  rcases h with _ | _ | k
  · simp [avoidMassDPM]
  · simp only [avoidMassDPM, time_bind, time_pure]
    have := hmem x
    linarith
  · simp only [avoidMassDPM, time_bind, time_ite, time_pure]
    have h1 := hmem x
    have h2 := hmem (o.head b₀).val
    have h3 := hc.head b₀
    have h4 := avoidTabM_time_le hN hc hB hH hnd hds k
    have h5 := fetchM_time_le hc.eqD (0 : ℚ) (avoidTabM o H ds k).val b₀
    have hlen : (avoidTabM o H ds k).val.length = ds.length := by
      rw [avoidTabM_val hN hH hnd hds, length_avoidTab]
    rw [hlen] at h5
    have h6 : avoidCost ds.length H.length c (2 * (k * Nat.size D0 + 1)) ≤ A :=
      avoidCost_mono le_rfl hL le_rfl (by nlinarith)
    have h7 : (k + 1) * avoidCost ds.length H.length c (2 * (k * Nat.size D0 + 1)) ≤
        (k + 1) * A := Nat.mul_le_mul_left _ h6
    have m1 := memM_time_le hc.eqV x H
    have m2 := memM_time_le hc.eqV (o.head b₀).val H
    have hHL : H.length * (c + 1) ≤ L * (c + 1) := Nat.mul_le_mul_right _ hL
    have h8 : H.length * (c + 1) + 1 + c ≤ A := le_avoidCost (by nlinarith)
    have h9 : H.length * (c + 1) + 1 + (ds.length * (c + 1) + 1) ≤ A :=
      le_avoidCost (by nlinarith)
    have e : (k + 1 + 1 + 1) * A = (k + 1) * A + A + A := by ring
    split_ifs
    · omega
    · omega

end DPTime

/-! ## The Gram matrix -/

/-- Mirror of `Lists.terms` (the sets of earlier heads as lists). -/
def termsM (o : NetOps V D) : List V → SList D → TimeM (List (D × Bool × List V))
  | _, [] => charge [] 1
  | seen, (a, σ) :: L => do
    let v ← o.head a
    let r ← termsM o (v :: seen) L
    charge ((a, σ, seen) :: r) 1

/-- The contribution of one pair of positions. -/
def gramPairM (o : NetOps V D) (ds : List D) (x : V) (b₀ : D) (h : ℕ)
    (t₁ t₂ : D × Bool × List V) : TimeM ℚ := do
  let e ← o.eqD t₁.1 t₂.1
  if e then do
    let v ← o.head t₁.1
    let H ← charge (t₁.2.2 ++ t₂.2.2) (t₁.2.2.length + 1)
    let m₁ ← avoidMassDPM o ds x b₀ h H
    let m₂ ← avoidMassDPM o ds x b₀ h (v :: H)
    let dd ← subQ m₁ m₂
    let sg ← charge (sgnK t₁.2.1 * sgnK t₂.2.1 : ℚ) 1
    mulQ sg dd
  else pure 0

/-- **The Gram matrix entry** of two signed lists (mirror of `Lists.gramDP`). -/
def gramDPM (o : NetOps V D) (ds : List D) (x : V) (b₀ : D) (h : ℕ) (L₁ L₂ : SList D) :
    TimeM ℚ := do
  let T₁ ← termsM o [] L₁
  let T₂ ← termsM o [] L₂
  sumL (fun t₁ => sumL (fun t₂ => gramPairM o ds x b₀ h t₁ t₂) T₂) T₁

/-- **The Gram table** of a mixture: row `i` is the list of entries `(i, j)`. -/
def gramTableM (o : NetOps V D) (ds : List D) (x : V) (b₀ : D) (h : ℕ) (m : Mix D) :
    TimeM (List (List ℚ)) :=
  mapL (fun p => mapL (fun q => gramDPM o ds x b₀ h p.2 q.2) m) m

section GramValue

variable {o : NetOps V D} {N : TurnNet V D ℚ}

theorem termsM_val (hN : o.Computes N) (seen : List V) (L : SList D) :
    (termsM o seen L).val.map (fun t => (t.1, t.2.1, t.2.2.toFinset)) =
      terms N seen.toFinset L := by
  induction L generalizing seen with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨a, σ⟩ := p
    simp only [termsM, val_bind, val_charge, List.map_cons, terms, ih, hN.head,
      List.toFinset_cons]

theorem termsM_length (seen : List V) (L : SList D) : (termsM o seen L).val.length = L.length := by
  induction L generalizing seen with
  | nil => rfl
  | cons p L ih => obtain ⟨a, σ⟩ := p; simp [termsM, ih]

theorem termsM_seen_le (seen : List V) (L : SList D) :
    ∀ t ∈ (termsM o seen L).val, t.2.2.length ≤ seen.length + L.length := by
  induction L generalizing seen with
  | nil => simp [termsM]
  | cons p L ih =>
    obtain ⟨a, σ⟩ := p
    intro t ht
    simp only [termsM, val_bind, val_charge, List.mem_cons] at ht
    rcases ht with rfl | ht
    · simp
    · have := ih _ t ht
      simp only [List.length_cons] at this ⊢
      omega

theorem termsM_time_le {c : ℕ} (hc : o.TimeLe c) (seen : List V) (L : SList D) :
    (termsM o seen L).time ≤ L.length * (c + 1) + 1 := by
  induction L generalizing seen with
  | nil => simp [termsM]
  | cons p L ih =>
    obtain ⟨a, σ⟩ := p
    simp only [termsM, time_bind, time_charge, List.length_cons]
    have := hc.head a
    have := ih ((o.head a).val :: seen)
    nlinarith

variable [Fintype D]

theorem gramPairM_val (hN : o.Computes N) {ds : List D} (hnd : ds.Nodup) (hds : ∀ b, b ∈ ds)
    (x : V) (b₀ : D) (h : ℕ) (t₁ t₂ : D × Bool × List V) :
    (gramPairM o ds x b₀ h t₁ t₂).val =
      if t₁.1 = t₂.1 then
        sgnK t₁.2.1 * sgnK t₂.2.1 *
          (avoidMassDP N ds x b₀ h (t₁.2.2.toFinset ∪ t₂.2.2.toFinset) -
            avoidMassDP N ds x b₀ h (insert (N.head t₁.1) (t₁.2.2.toFinset ∪ t₂.2.2.toFinset)))
      else 0 := by
  have hH1 : ∀ v, v ∈ t₁.2.2 ++ t₂.2.2 ↔ v ∈ t₁.2.2.toFinset ∪ t₂.2.2.toFinset := by
    intro v; simp
  have hH2 : ∀ v, v ∈ N.head t₁.1 :: (t₁.2.2 ++ t₂.2.2) ↔
      v ∈ insert (N.head t₁.1) (t₁.2.2.toFinset ∪ t₂.2.2.toFinset) := by
    intro v; simp
  simp only [gramPairM, val_bind, val_ite, val_pure, val_charge, hN.eqD, hN.head,
    decide_eq_true_eq, subQ_val, mulQ_val]
  split_ifs
  · rw [avoidMassDPM_val hN hH1 hnd hds, avoidMassDPM_val hN hH2 hnd hds]
  · rfl

/-- **Value of the Gram mirror**: it computes `Lists.gramDP`. -/
theorem gramDPM_val (hN : o.Computes N) {ds : List D} (hnd : ds.Nodup) (hds : ∀ b, b ∈ ds)
    (x : V) (b₀ : D) (h : ℕ) (L₁ L₂ : SList D) :
    (gramDPM o ds x b₀ h L₁ L₂).val = gramDP N ds x b₀ h L₁ L₂ := by
  have e₁ := termsM_val (o := o) hN [] L₁
  have e₂ := termsM_val (o := o) hN [] L₂
  rw [List.toFinset_nil] at e₁ e₂
  simp only [gramDPM, val_bind, sumL_val, gramDP, ← e₁, ← e₂, List.map_map]
  congr 1
  refine List.map_congr_left fun t₁ _ => ?_
  simp only [Function.comp_apply]
  congr 1
  refine List.map_congr_left fun t₂ _ => ?_
  simp only [Function.comp_apply, gramPairM_val hN hnd hds]

/-- **Value of the Gram table.** -/
theorem gramTableM_val (hN : o.Computes N) {ds : List D} (hnd : ds.Nodup) (hds : ∀ b, b ∈ ds)
    (x : V) (b₀ : D) (h : ℕ) (m : Mix D) :
    (gramTableM o ds x b₀ h m).val =
      m.map fun p => m.map fun q => gramDP N ds x b₀ h p.2 q.2 := by
  simp only [gramTableM, mapL_val, gramDPM_val hN hnd hds]

end GramValue

/-- Reading entry `(i, j)` of a stored table of a mixture. -/
theorem gramTable_entry {α : Type} (m : List α) (f : α → α → ℚ) (i j : Fin m.length) :
    (((m.map fun p => m.map fun q => f p q).getD i []).getD j 0) = f m[i] m[j] := by
  simp [List.getD_eq_getElem?_getD]

/-! ### Time of the Gram matrix -/

/-- A bound for the bit size of every rational in the Gram computation. -/
def gramSize (D0 h ℓ₁ ℓ₂ : ℕ) : ℕ :=
  Nat.size (2 * (ℓ₁ + 1) * (ℓ₂ + 1) * D0 ^ h) + Nat.size (D0 ^ h)

/-- The time budget of one Gram entry of lists of lengths `ℓ₁, ℓ₂`. -/
def gramCost (n c D0 h ℓ₁ ℓ₂ : ℕ) : ℕ :=
  (ℓ₁ + 1) * (ℓ₂ + 1) * (2 * ((h + 1) * avoidCost n (ℓ₁ + ℓ₂ + 1) c (2 * (h * Nat.size D0 + 1))) +
    3 * (2 * gramSize D0 h ℓ₁ ℓ₂ + 1) ^ 2 + 2 * c + ℓ₁ + ℓ₂ + 4)

theorem gramSize_mono {D0 h ℓ₁ ℓ₂ ℓ₁' ℓ₂' : ℕ} (h₁ : ℓ₁ ≤ ℓ₁') (h₂ : ℓ₂ ≤ ℓ₂') :
    gramSize D0 h ℓ₁ ℓ₂ ≤ gramSize D0 h ℓ₁' ℓ₂' := by
  unfold gramSize
  have : 2 * (ℓ₁ + 1) * (ℓ₂ + 1) * D0 ^ h ≤ 2 * (ℓ₁' + 1) * (ℓ₂' + 1) * D0 ^ h := by gcongr
  have := size_mono this
  omega

theorem gramCost_mono {n c D0 h ℓ₁ ℓ₂ ℓ₁' ℓ₂' : ℕ} (h₁ : ℓ₁ ≤ ℓ₁') (h₂ : ℓ₂ ≤ ℓ₂') :
    gramCost n c D0 h ℓ₁ ℓ₂ ≤ gramCost n c D0 h ℓ₁' ℓ₂' := by
  unfold gramCost
  have := avoidCost_mono (n := n) (c := c) (E := 2 * (h * Nat.size D0 + 1)) le_rfl
    (show ℓ₁ + ℓ₂ + 1 ≤ ℓ₁' + ℓ₂' + 1 by omega) le_rfl le_rfl
  have := gramSize_mono (D0 := D0) (h := h) h₁ h₂
  gcongr

section GramTime

variable [Fintype D] {o : NetOps V D} {N : TurnNet V D ℚ} {c D0 : ℕ}

theorem gram_le_aux (a b X : ℕ) : b * (2 * X) ≤ 2 * (a + 1) * (b + 1) * X := by
  have h : b ≤ (a + 1) * (b + 1) := by nlinarith
  calc b * (2 * X) = 2 * b * X := by ring
    _ ≤ 2 * ((a + 1) * (b + 1)) * X := by gcongr
    _ = 2 * (a + 1) * (b + 1) * X := by ring

theorem gram_le_aux2 (a b X : ℕ) : a * (b * (2 * X)) ≤ 2 * (a + 1) * (b + 1) * X := by
  have h : a * b ≤ (a + 1) * (b + 1) := by nlinarith
  calc a * (b * (2 * X)) = 2 * (a * b) * X := by ring
    _ ≤ 2 * ((a + 1) * (b + 1)) * X := by gcongr
    _ = 2 * (a + 1) * (b + 1) * X := by ring

/-- The final arithmetic of `gramDPM_time_le`. -/
theorem gram_arith {tt s ℓ₁ ℓ₂ c A Q : ℕ} (ht : tt ≤ (ℓ₁ + ℓ₂) * (c + 1) + 2)
    (hs : s ≤ ℓ₁ * (ℓ₂ * (2 * c + ℓ₁ + 2 + 2 * A + 2 * Q) + ℓ₂ * Q) + ℓ₁ * Q) :
    tt + s ≤ (ℓ₁ + 1) * (ℓ₂ + 1) * (2 * A + 3 * Q + 2 * c + ℓ₁ + ℓ₂ + 4) := by
  set Y := 2 * A + 3 * Q + 2 * c + ℓ₁ + ℓ₂ + 4
  have e1 : ℓ₁ * (ℓ₂ * (2 * c + ℓ₁ + 2 + 2 * A + 2 * Q) + ℓ₂ * Q) ≤ ℓ₁ * ℓ₂ * Y := by
    have h : 2 * c + ℓ₁ + 2 + 2 * A + 2 * Q + Q ≤ Y := by omega
    calc ℓ₁ * (ℓ₂ * (2 * c + ℓ₁ + 2 + 2 * A + 2 * Q) + ℓ₂ * Q)
        = ℓ₁ * ℓ₂ * (2 * c + ℓ₁ + 2 + 2 * A + 2 * Q + Q) := by ring
      _ ≤ ℓ₁ * ℓ₂ * Y := Nat.mul_le_mul_left _ h
  have e2 : ℓ₁ * Q + ℓ₁ * (c + 1) ≤ ℓ₁ * Y := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  have e3 : ℓ₂ * (c + 1) ≤ ℓ₂ * Y := Nat.mul_le_mul_left _ (by omega)
  have e4 : 2 ≤ Y := by omega
  have e5 : (ℓ₁ + 1) * (ℓ₂ + 1) * Y = ℓ₁ * ℓ₂ * Y + ℓ₁ * Y + ℓ₂ * Y + Y := by ring
  have e6 : (ℓ₁ + ℓ₂) * (c + 1) = ℓ₁ * (c + 1) + ℓ₂ * (c + 1) := by ring
  omega

theorem gramPairM_time_le (hN : o.Computes N) (hc : o.TimeLe c) (hB : NetBits N D0)
    {ds : List D} (hnd : ds.Nodup) (hds : ∀ b, b ∈ ds) (x : V) (b₀ : D) (h : ℕ)
    {ℓ₁ ℓ₂ : ℕ} (t₁ t₂ : D × Bool × List V) (h₁ : t₁.2.2.length ≤ ℓ₁)
    (h₂ : t₂.2.2.length ≤ ℓ₂) :
    (gramPairM o ds x b₀ h t₁ t₂).time ≤
      2 * c + ℓ₁ + 2 + 2 * ((h + 1) * avoidCost ds.length (ℓ₁ + ℓ₂ + 1) c
        (2 * (h * Nat.size D0 + 1))) + 2 * (2 * gramSize D0 h ℓ₁ ℓ₂ + 1) ^ 2 := by
  obtain ⟨A, hA⟩ : ∃ A, A = (h + 1) * avoidCost ds.length (ℓ₁ + ℓ₂ + 1) c
      (2 * (h * Nat.size D0 + 1)) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = gramSize D0 h ℓ₁ ℓ₂ := ⟨_, rfl⟩
  rw [← hA, ← hG]
  have hp : 0 < D0 ^ h := pow_pos hB.pos h
  have hdom : ∀ {y : ℚ} {B : ℕ}, Wit y (D0 ^ h) B → B ≤ 2 * (ℓ₁ + 1) * (ℓ₂ + 1) * D0 ^ h →
      sizeQ y ≤ G := fun hy hBle => by rw [hG]; exact hy.sizeQ_le_of le_rfl hBle
  have hbig : 2 * D0 ^ h ≤ 2 * (ℓ₁ + 1) * (ℓ₂ + 1) * D0 ^ h := by
    calc 2 * D0 ^ h = 2 * 1 * 1 * D0 ^ h := by ring
      _ ≤ 2 * (ℓ₁ + 1) * (ℓ₂ + 1) * D0 ^ h := by gcongr <;> omega
  have hmass : ∀ Hl : List V, ∀ Hs : Finset V, (∀ v, v ∈ Hl ↔ v ∈ Hs) →
      sizeQ (avoidMassDPM o ds x b₀ h Hl).val ≤ G ∧
        Wit (avoidMassDPM o ds x b₀ h Hl).val (D0 ^ h) (D0 ^ h) := by
    intro Hl Hs hH
    rw [avoidMassDPM_val hN hH hnd hds, avoidMassDP_eq N hds]
    exact ⟨hdom (wit_avoidMass hB x b₀ h Hs) (by omega), wit_avoidMass hB x b₀ h Hs⟩
  have hH1 : ∀ v, v ∈ t₁.2.2 ++ t₂.2.2 ↔ v ∈ t₁.2.2.toFinset ∪ t₂.2.2.toFinset := by
    intro v; simp
  have hH2 : ∀ v, v ∈ (o.head t₁.1).val :: (t₁.2.2 ++ t₂.2.2) ↔
      v ∈ insert (o.head t₁.1).val (t₁.2.2.toFinset ∪ t₂.2.2.toFinset) := by
    intro v; simp
  obtain ⟨hs1, hw1⟩ := hmass _ _ hH1
  obtain ⟨hs2, hw2⟩ := hmass _ _ hH2
  have hlen1 : (t₁.2.2 ++ t₂.2.2).length ≤ ℓ₁ + ℓ₂ + 1 := by simp; omega
  have hlen2 : ((o.head t₁.1).val :: (t₁.2.2 ++ t₂.2.2)).length ≤ ℓ₁ + ℓ₂ + 1 := by
    simp; omega
  have ht1 := avoidMassDPM_time_le hN hc hB hH1 hnd hds x b₀ h hlen1
  have ht2 := avoidMassDPM_time_le hN hc hB hH2 hnd hds x b₀ h hlen2
  rw [← hA] at ht1 ht2
  have hwd := hw1.sub hw2
  have hsd : sizeQ ((avoidMassDPM o ds x b₀ h (t₁.2.2 ++ t₂.2.2)).val -
      (avoidMassDPM o ds x b₀ h ((o.head t₁.1).val :: (t₁.2.2 ++ t₂.2.2))).val) ≤ G :=
    hdom hwd (by omega)
  have hsg : sizeQ (sgnK t₁.2.1 * sgnK t₂.2.1 : ℚ) ≤ G := by
    have := (wit_sgnK t₁.2.1).mul (wit_sgnK t₂.2.1)
    rw [hG]
    exact this.sizeQ_le_of (by simpa using Nat.one_le_iff_ne_zero.2 hp.ne') (by simp; omega)
  have he := hc.eqD t₁.1 t₂.1
  have hh := hc.head t₁.1
  simp only [gramPairM, time_bind, time_ite, time_pure, time_charge, val_charge,
    subQ_time, mulQ_time, subQ_val]
  split_ifs
  · have o1 := op_le hs1 hs2
    have o2 := op_le hsg hsd
    omega
  · omega

/-- **Time of one Gram entry.** -/
theorem gramDPM_time_le (hN : o.Computes N) (hc : o.TimeLe c) (hB : NetBits N D0)
    {ds : List D} (hnd : ds.Nodup) (hds : ∀ b, b ∈ ds) (x : V) (b₀ : D) (h : ℕ)
    (L₁ L₂ : SList D) :
    (gramDPM o ds x b₀ h L₁ L₂).time ≤ gramCost ds.length c D0 h L₁.length L₂.length := by
  obtain ⟨ℓ₁, hℓ₁⟩ : ∃ ℓ, ℓ = L₁.length := ⟨_, rfl⟩
  obtain ⟨ℓ₂, hℓ₂⟩ : ∃ ℓ, ℓ = L₂.length := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = (h + 1) * avoidCost ds.length (ℓ₁ + ℓ₂ + 1) c
      (2 * (h * Nat.size D0 + 1)) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = gramSize D0 h ℓ₁ ℓ₂ := ⟨_, rfl⟩
  obtain ⟨T₁, hT₁def⟩ : ∃ T, T = (termsM o [] L₁).val := ⟨_, rfl⟩
  obtain ⟨T₂, hT₂def⟩ : ∃ T, T = (termsM o [] L₂).val := ⟨_, rfl⟩
  have hp : 0 < D0 ^ h := pow_pos hB.pos h
  have hT₁ : T₁.length = ℓ₁ := by rw [hT₁def, hℓ₁]; exact termsM_length [] L₁
  have hT₂ : T₂.length = ℓ₂ := by rw [hT₂def, hℓ₂]; exact termsM_length [] L₂
  have hs₁ : ∀ t ∈ T₁, t.2.2.length ≤ ℓ₁ := fun t ht => by
    rw [hT₁def] at ht; rw [hℓ₁]; simpa using termsM_seen_le (o := o) [] L₁ t ht
  have hs₂ : ∀ t ∈ T₂, t.2.2.length ≤ ℓ₂ := fun t ht => by
    rw [hT₂def] at ht; rw [hℓ₂]; simpa using termsM_seen_le (o := o) [] L₂ t ht
  -- witness of a pair value
  have hwp : ∀ t₁ t₂ : D × Bool × List V,
      Wit (gramPairM o ds x b₀ h t₁ t₂).val (D0 ^ h) (2 * D0 ^ h) := by
    intro t₁ t₂
    rw [gramPairM_val hN hnd hds]
    split_ifs
    · have h1 := ((wit_sgnK t₁.2.1).mul (wit_sgnK t₂.2.1)).mul
        ((wit_avoidMass hB x b₀ h (t₁.2.2.toFinset ∪ t₂.2.2.toFinset)).sub
          (wit_avoidMass hB x b₀ h (insert (N.head t₁.1) (t₁.2.2.toFinset ∪ t₂.2.2.toFinset))))
      rw [avoidMassDP_eq N hds, avoidMassDP_eq N hds]
      simp only [one_mul] at h1
      exact h1.mono (by omega)
    · exact (Wit.zero hp).mono (Nat.zero_le _)
  -- the inner sums
  have hinner : ∀ t₁ ∈ T₁,
      (sumL (fun t₂ => gramPairM o ds x b₀ h t₁ t₂) T₂).time ≤
        ℓ₂ * (2 * c + ℓ₁ + 2 + 2 * A + 2 * (2 * G + 1) ^ 2) + ℓ₂ * (2 * G + 1) ^ 2 := by
    intro t₁ ht₁
    refine (sumL_time_wit _ T₂ hp fun t₂ _ => hwp t₁ t₂).trans ?_
    have h1 := sum_map_le_mul T₂ (fun t₂ => (gramPairM o ds x b₀ h t₁ t₂).time) _
      fun t₂ ht₂ => gramPairM_time_le hN hc hB hnd hds x b₀ h t₁ t₂ (hs₁ t₁ ht₁) (hs₂ t₂ ht₂)
    rw [hT₂, ← hA, ← hG] at h1
    rw [hT₂]
    have h2 : Nat.size (ℓ₂ * (2 * D0 ^ h)) + Nat.size (D0 ^ h) ≤ G := by
      rw [hG]; unfold gramSize
      have := size_mono (gram_le_aux ℓ₁ ℓ₂ (D0 ^ h))
      omega
    have h3 : (2 * (Nat.size (ℓ₂ * (2 * D0 ^ h)) + Nat.size (D0 ^ h)) + 1) ^ 2 ≤
        (2 * G + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h4 := Nat.mul_le_mul_left ℓ₂ h3
    omega
  -- witness of an inner sum
  have hwi : ∀ t₁ : D × Bool × List V,
      Wit (sumL (fun t₂ => gramPairM o ds x b₀ h t₁ t₂) T₂).val (D0 ^ h) (ℓ₂ * (2 * D0 ^ h)) := by
    intro t₁
    rw [sumL_val]
    have := Wit.list_sum hp (l := T₂.map fun t₂ => (gramPairM o ds x b₀ h t₁ t₂).val)
      (B := 2 * D0 ^ h) fun y hy => by
        obtain ⟨t₂, -, rfl⟩ := List.mem_map.1 hy; exact hwp t₁ t₂
    simpa [hT₂] using this
  have hterms := termsM_time_le (o := o) hc [] L₁
  have hterms2 := termsM_time_le (o := o) hc [] L₂
  rw [← hℓ₁] at hterms
  rw [← hℓ₂] at hterms2
  have houter := sumL_time_wit (fun t₁ => sumL (fun t₂ => gramPairM o ds x b₀ h t₁ t₂) T₂) T₁
    hp fun t₁ _ => hwi t₁
  have h1 := sum_map_le_mul T₁ _ _ hinner
  rw [hT₁] at houter h1
  have h2 : Nat.size (ℓ₁ * (ℓ₂ * (2 * D0 ^ h))) + Nat.size (D0 ^ h) ≤ G := by
    rw [hG]; unfold gramSize
    have := size_mono (gram_le_aux2 ℓ₁ ℓ₂ (D0 ^ h))
    omega
  have h3 : (2 * (Nat.size (ℓ₁ * (ℓ₂ * (2 * D0 ^ h))) + Nat.size (D0 ^ h)) + 1) ^ 2 ≤
      (2 * G + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h4 := Nat.mul_le_mul_left ℓ₁ h3
  simp only [gramDPM, time_bind]
  rw [← hT₁def, ← hT₂def]
  unfold gramCost
  rw [← hℓ₁, ← hℓ₂, ← hA, ← hG]
  have := gram_arith (tt := (termsM o [] L₁).time + (termsM o [] L₂).time)
    (s := (sumL (fun t₁ => sumL (fun t₂ => gramPairM o ds x b₀ h t₁ t₂) T₂) T₁).time)
    (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) (c := c) (A := A) (Q := (2 * G + 1) ^ 2) (by
      have : (ℓ₁ + ℓ₂) * (c + 1) = ℓ₁ * (c + 1) + ℓ₂ * (c + 1) := by ring
      omega) (by omega)
  omega

/-- **Time of the Gram table** of a mixture whose lists have length at most `ℓ`. -/
theorem gramTableM_time_le (hN : o.Computes N) (hc : o.TimeLe c) (hB : NetBits N D0)
    {ds : List D} (hnd : ds.Nodup) (hds : ∀ b, b ∈ ds) (x : V) (b₀ : D) (h : ℕ) (m : Mix D)
    {ℓ : ℕ} (hℓ : ∀ p ∈ m, p.2.length ≤ ℓ) :
    (gramTableM o ds x b₀ h m).time ≤
      (m.length + 1) ^ 2 * (gramCost ds.length c D0 h ℓ ℓ + 1) := by
  set GC := gramCost ds.length c D0 h ℓ ℓ
  have hrow : ∀ p ∈ m, (mapL (fun q => gramDPM o ds x b₀ h p.2 q.2) m).time ≤
      m.length * GC + m.length + 1 := by
    intro p hp
    rw [mapL_time]
    have := sum_map_le_mul m (fun q => (gramDPM o ds x b₀ h p.2 q.2).time) GC fun q hq =>
      (gramDPM_time_le hN hc hB hnd hds x b₀ h p.2 q.2).trans
        (gramCost_mono (hℓ p hp) (hℓ q hq))
    omega
  unfold gramTableM
  rw [mapL_time]
  have := sum_map_le_mul m _ _ hrow
  nlinarith

/-- Witness of a stored Gram entry. -/
theorem wit_gramTable_entry (hB : NetBits N D0) {ds : List D} (hds : ∀ b, b ∈ ds) (x : V)
    (b₀ : D) (h : ℕ) {ℓ : ℕ} (L₁ L₂ : SList D) (h₁ : L₁.length ≤ ℓ) (h₂ : L₂.length ≤ ℓ) :
    Wit (gramDP N ds x b₀ h L₁ L₂) (D0 ^ h) (ℓ * (ℓ * (2 * D0 ^ h))) :=
  (wit_gramDP hB hds x b₀ h L₁ L₂).mono (by gcongr)

end GramTime

end CriticalCounting.Walks.Cost
