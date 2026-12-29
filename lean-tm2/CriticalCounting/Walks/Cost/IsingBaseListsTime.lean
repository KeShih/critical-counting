import CriticalCounting.Walks.Cost.IsingBaseLists

/-!
# Walks/Cost/IsingBaseListsTime: time bounds of the list operations

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §2, last
paragraph: "There are `O_Δ((M+1)²)` candidates per compression, each with at most `N` signed
darts. … The only other mixture weights use a bounded number of the input fractions and turn
probabilities. … All arithmetic and comparisons therefore take polynomial bit time".

Cost model `Ising/Cost/TimeM.lean`; oracles `o : NetOps V D` with `o.TimeLe c`.  Throughout,
`ℓ` bounds the number of items of the lists involved and `R = (2Z+1)²` is the price of one
rational operation on operands of size `≤ Z`.

## Main bounds

* `signLM_time_le : ≤ |L| + 1`; `cutAtM_time_le : ≤ |L|(2c+1) + 1`;
  `retainAuxM_time_le : ≤ |L|(c + (|seen|+|L|)(c+1) + 2) + 1` (`retainM`: `seen = []`);
  `ansItemM_time_le : ≤ |L|(c + |S|(c+1) + 2) + 1`; `dedupM_time_le : ≤ |l|(|l|(c+1)+2) + 1`;
* `pruneM_time_le : ≤ |m|((Z+2)² + 1) + 1` (weights of size `≤ Z`);
  `massM_time_le : ≤ n(2(size(nB) + size D)+1)²` (weights with witness `(D,B)`, `|m| ≤ n`);
* **`mulRM_time_le`**: weights `(Dm, B)`, `r` with `(Dr, Br)`, `|m| ≤ n`, lists `≤ ℓ`:
  `≤ mulRCost n ℓ (mulRZ n Dm B Dr Br)`, `mulRCost n ℓ Z = (n+2)(ℓ + 4(2Z+1)² + 4)`,
  `mulRZ n Dm B Dr Br = size((n+1)(B+1)(Dr+Br+1)) + size(Dm·Dr)`;
* **`spliceM_time_le`**: weights of `m₁` `(D₁,B₁)`, of `m₂` `(D₂,B₂)`, all `Q` `(DQ,BQ)`, lists
  `≤ ℓ`: `≤ spliceCost |m₁| |m₂| ℓ c (spliceZ |m₂| D₁ B₁ D₂ B₂ DQ BQ)`,
  `spliceCost n₁ n₂ ℓ c Z = 6(n₁+1)(n₂+2)((2ℓ+2)²(c+2) + 4(2Z+1)²)`,
  `spliceZ = size((B₁+1)(B₂+1)(n₂+1)(DQ+BQ+1)) + size(D₁D₂DQ)`;
* **`mixUM_time_le`**, **`assembleM_time_le`**, **`topM_time_le`**: explicit sums (see the
  statements), with the time `TU` of the continuation family as a parameter.

## Deviations

None beyond those of the mirrors (`IsingBaseLists.lean`).  The bounds are upper bounds with
generous constants; they are not optimized.
-/

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Cost

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists

variable {V D : Type} [DecidableEq V] [DecidableEq D]

/-- Time of a `mapL` whose body costs at most `X` per element. -/
theorem mapL_time_le {α β : Type} (f : α → TimeM β) (l : List α) (X : ℕ)
    (h : ∀ a ∈ l, (f a).time ≤ X) : (mapL f l).time ≤ l.length * X + l.length + 1 := by
  rw [mapL_time]
  have := sum_map_le_mul l (fun a => (f a).time) X h
  omega

/-! ## Scans -/

section Scans

variable {o : NetOps V D} {c : ℕ}

theorem signLM_time_le (σ : Bool) (L : SList D) : (signLM σ L).time ≤ L.length + 1 := by
  cases σ <;> simp [signLM]

theorem cutAtM_time_le (hc : o.TimeLe c) (v : V) (L : SList D) :
    (cutAtM o v L).time ≤ L.length * (2 * c + 1) + 1 := by
  induction L with
  | nil => simp [cutAtM]
  | cons p L ih =>
    obtain ⟨d, σ⟩ := p
    simp only [cutAtM, time_bind, time_ite, time_charge, List.length_cons]
    have h1 := hc.head d
    have h2 := hc.eqV (o.head d).val v
    have e : (L.length + 1) * (2 * c + 1) = L.length * (2 * c + 1) + 2 * c + 1 := by ring
    split_ifs <;> omega

theorem retainAuxM_time_le (hc : o.TimeLe c) (seen : List V) (L : SList D) :
    (retainAuxM o seen L).time ≤ L.length * (c + (seen.length + L.length) * (c + 1) + 2) + 1 := by
  induction L generalizing seen with
  | nil => simp [retainAuxM]
  | cons p L ih =>
    obtain ⟨a, σ⟩ := p
    simp only [retainAuxM, time_bind, time_ite, time_charge, List.length_cons]
    have h1 := hc.head a
    have h2 := memM_time_le hc.eqV (o.head a).val seen
    have h3 := ih seen
    have h4 := ih ((o.head a).val :: seen)
    simp only [List.length_cons] at h4
    obtain ⟨X, hX⟩ : ∃ X, X = c + (seen.length + (L.length + 1)) * (c + 1) + 2 := ⟨_, rfl⟩
    have e3 : L.length * (c + (seen.length + L.length) * (c + 1) + 2) ≤ L.length * X :=
      Nat.mul_le_mul_left _ (by rw [hX]; nlinarith)
    have e4 : L.length * (c + (seen.length + 1 + L.length) * (c + 1) + 2) ≤ L.length * X :=
      Nat.mul_le_mul_left _ (by rw [hX]; nlinarith)
    have e5 : seen.length * (c + 1) + c + 3 ≤ X := by rw [hX]; nlinarith
    have e6 : (L.length + 1) * X = L.length * X + X := by ring
    rw [← hX]
    split_ifs <;> omega

theorem retainM_time_le (hc : o.TimeLe c) (L : SList D) :
    (retainM o L).time ≤ L.length * (c + L.length * (c + 1) + 2) + 1 := by
  have := retainAuxM_time_le hc [] L
  simpa [retainM] using this

theorem ansItemM_time_le (hc : o.TimeLe c) (S : List V) (L : SList D) :
    (ansItemM o S L).time ≤ L.length * (c + S.length * (c + 1) + 2) + 1 := by
  induction L with
  | nil => simp [ansItemM]
  | cons p L ih =>
    obtain ⟨a, σ⟩ := p
    simp only [ansItemM, time_bind, time_ite, time_charge, List.length_cons]
    have h1 := hc.head a
    have h2 := memM_time_le hc.eqV (o.head a).val S
    have e : (L.length + 1) * (c + S.length * (c + 1) + 2) =
        L.length * (c + S.length * (c + 1) + 2) + (c + S.length * (c + 1) + 2) := by ring
    split_ifs <;> omega

theorem dedupM_time_le {eq : D → D → TimeM Bool} (heq : ∀ a b, (eq a b).val = decide (a = b))
    (hc : ∀ a b, (eq a b).time ≤ c) (l : List D) :
    (dedupM eq l).time ≤ l.length * (l.length * (c + 1) + 2) + 1 := by
  induction l with
  | nil => simp [dedupM]
  | cons a l ih =>
    simp only [dedupM, time_bind, time_charge, List.length_cons]
    have h1 := memM_time_le hc a (dedupM eq l).val
    have h2 : (dedupM eq l).val.length ≤ l.length := by
      rw [dedupM_val heq]; exact (List.dedup_sublist l).length_le
    have h3 : (dedupM eq l).val.length * (c + 1) ≤ l.length * (c + 1) :=
      Nat.mul_le_mul_right _ h2
    have h4 : l.length * (l.length * (c + 1) + 2) ≤ l.length * ((l.length + 1) * (c + 1) + 2) :=
      Nat.mul_le_mul_left _ (by nlinarith)
    have e : (l.length + 1) * ((l.length + 1) * (c + 1) + 2) =
        l.length * ((l.length + 1) * (c + 1) + 2) + l.length * (c + 1) + (c + 1) + 2 := by ring
    omega

end Scans

/-! ## Weights: `prune`, `mass`, `mulR` -/

section Weights

theorem pruneM_time_le (m : Mix D) (Z : ℕ) (h : ∀ p ∈ m, sizeQ p.1 ≤ Z) :
    (pruneM m).time ≤ m.length * ((Z + 2) ^ 2 + 1) + 1 := by
  unfold pruneM
  rw [filterL_time]
  have := sum_map_le_mul m (fun p => (do
      let z ← eqQ p.1 0
      pure (!z) : TimeM Bool).time) ((Z + 2) ^ 2) fun p hp => by
    simp only [time_bind, eqQ_time, time_pure, sizeQ_zero, add_zero]
    exact Nat.pow_le_pow_left (by have := h p hp; omega) 2
  have e : m.length * ((Z + 2) ^ 2 + 1) = m.length * (Z + 2) ^ 2 + m.length := by ring
  omega

theorem massM_time_le {m : Mix D} {Dm B n : ℕ} (hD : 0 < Dm) (h : ∀ p ∈ m, Wit p.1 Dm B)
    (hn : m.length ≤ n) :
    (massM m).time ≤ n * (2 * (Nat.size (n * B) + Nat.size Dm) + 1) ^ 2 := by
  have h1 := sumL_time_wit (fun p : ℚ × SList D => (pure p.1 : TimeM ℚ)) m (D := Dm) (B := B) hD
    (fun p hp => h p hp)
  have h0 : (m.map fun p => (pure p.1 : TimeM ℚ).time).sum = 0 := by simp
  have : Nat.size (m.length * B) ≤ Nat.size (n * B) := size_mono (Nat.mul_le_mul_right _ hn)
  have h2 := Nat.mul_le_mul hn (Nat.pow_le_pow_left
    (show 2 * (Nat.size (m.length * B) + Nat.size Dm) + 1 ≤
      2 * (Nat.size (n * B) + Nat.size Dm) + 1 by omega) 2)
  unfold massM
  omega

/-- The size budget of `mulR`. -/
def mulRZ (n Dm B Dr Br : ℕ) : ℕ := Nat.size ((n + 1) * (B + 1) * (Dr + Br + 1)) + Nat.size (Dm * Dr)

/-- The time budget of `mulR`. -/
def mulRCost (n ℓ Z : ℕ) : ℕ := (n + 2) * (ℓ + 4 * (2 * Z + 1) ^ 2 + 4)

theorem one_le_size_of_pos {x : ℕ} (hx : 0 < x) : 1 ≤ Nat.size x := by
  rw [Nat.one_le_iff_ne_zero, Ne, Nat.size_eq_zero]; omega

/-- **Time of `mulR`.** -/
theorem mulRM_time_le {r : ℚ} {m : Mix D} {Dm B Dr Br n ℓ : ℕ} (hm : ∀ p ∈ m, Wit p.1 Dm B)
    (hD : 0 < Dm) (hr : Wit r Dr Br) (hn : m.length ≤ n) (hℓ : ∀ p ∈ m, p.2.length ≤ ℓ) :
    (mulRM r m).time ≤ mulRCost n ℓ (mulRZ n Dm B Dr Br) := by
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = mulRZ n Dm B Dr Br := ⟨_, rfl⟩
  rw [← hZ]
  have hDr : 0 < Dr := hr.pos
  obtain ⟨Bm, hBm⟩ : ∃ Bm, Bm = (n + 1) * (B + 1) * (Dr + Br + 1) := ⟨_, rfl⟩
  have hdom : ∀ {y : ℚ} {D' B' : ℕ}, Wit y D' B' → D' ≤ Dm * Dr → B' ≤ Bm → sizeQ y ≤ Z :=
    fun hy hD' hB' => by rw [hZ, mulRZ, ← hBm]; exact hy.sizeQ_le_of hD' hB'
  have hZ1 : 1 ≤ Z := by
    rw [hZ, mulRZ]; have := one_le_size_of_pos (Nat.mul_pos hD hDr); omega
  -- domination facts
  have dDm : Dm ≤ Dm * Dr := Nat.le_mul_of_pos_right _ hDr
  have dDr : Dr ≤ Dm * Dr := Nat.le_mul_of_pos_left _ hD
  have d1 : 1 ≤ Dm * Dr := Nat.mul_pos hD hDr
  have hBm1 : (n + 1) * (B + 1) ≤ Bm := by rw [hBm]; exact Nat.le_mul_of_pos_right _ (by omega)
  have bB : B ≤ Bm :=
    ((Nat.le_succ B).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos n))).trans hBm1
  have bnB : n * B ≤ Bm := (Nat.mul_le_mul (Nat.le_succ n) (Nat.le_succ B)).trans hBm1
  have hBm2 : Dr + Br + 1 ≤ Bm := by
    rw [hBm]; exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos B))
  have bBr : Br ≤ Bm := le_trans (by omega) hBm2
  have bDrBr : Dr + Br ≤ Bm := le_trans (by omega) hBm2
  have bOne : 1 ≤ Bm := le_trans (by omega) hBm2
  have bw0 : n * B * (Dr + Br) ≤ Bm := by
    rw [hBm]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ n) (Nat.le_succ B)) (Nat.le_succ _)
  have bw1 : B * Br ≤ Bm := by
    rw [hBm]
    have h1 : B * Br ≤ (B + 1) * (Dr + Br + 1) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : (B + 1) * (Dr + Br + 1) ≤ (n + 1) * ((B + 1) * (Dr + Br + 1)) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
    have h3 : (n + 1) * ((B + 1) * (Dr + Br + 1)) = (n + 1) * (B + 1) * (Dr + Br + 1) := by ring
    omega
  -- sizes
  have sr : sizeQ r ≤ Z := hdom hr dDr bBr
  have sar : sizeQ (|r|) ≤ Z := hdom hr.abs dDr bBr
  have s1 : sizeQ (1 : ℚ) ≤ Z := hdom Wit.one (by omega) bOne
  have hwm : Wit (mass m) Dm (n * B) := (wit_mass hD hm).mono (Nat.mul_le_mul_right _ hn)
  have sms : sizeQ (mass m) ≤ Z := hdom hwm dDm bnB
  have h1r : Wit (1 - |r|) Dr (Dr + Br) := wit_one_sub hr.abs
  have s1r : sizeQ (1 - |r|) ≤ Z := hdom h1r dDr bDrBr
  have hw0 : Wit (mass m * (1 - |r|)) (Dm * Dr) (n * B * (Dr + Br)) := hwm.mul h1r
  have sw0 : sizeQ (mass m * (1 - |r|)) ≤ Z := hdom hw0 le_rfl bw0
  have sw : ∀ p ∈ m, sizeQ p.1 ≤ Z := fun p hp => hdom (hm p hp) dDm bB
  have sw1 : ∀ p ∈ m, sizeQ (p.1 * |r|) ≤ Z := fun p hp => hdom ((hm p hp).mul hr.abs) le_rfl bw1
  obtain ⟨R, hR⟩ : ∃ R, R = (2 * Z + 1) ^ 2 := ⟨_, rfl⟩
  have hR2 : (Z + 2) ^ 2 ≤ R := by rw [hR]; exact Nat.pow_le_pow_left (by omega) 2
  -- the pieces
  have tA : (absQ r).time ≤ R := by rw [absQ_time]; exact hR2.trans' (Nat.pow_le_pow_left (by omega) 2)
  have tL : (leQ 0 r).time ≤ R := by
    rw [leQ_time, sizeQ_zero]; exact hR2.trans' (Nat.pow_le_pow_left (by omega) 2)
  have tM : (massM m).time ≤ n * R := by
    refine (massM_time_le hD hm hn).trans (Nat.mul_le_mul_left _ ?_)
    rw [hR]; refine Nat.pow_le_pow_left ?_ 2
    have : Nat.size (n * B) + Nat.size Dm ≤ Z := by
      rw [hZ, mulRZ]
      exact Nat.add_le_add (size_mono (bnB.trans (le_of_eq hBm))) (size_mono dDm)
    omega
  have tS : (subQ 1 |r|).time ≤ R := by rw [subQ_time, hR]; exact op_le s1 sar
  have tW : (mulQ (mass m) (1 - |r|)).time ≤ R := by rw [mulQ_time, hR]; exact op_le sms s1r
  have tmap : (mapL (mulREntryM (|r|) (decide (0 ≤ r))) m).time ≤ n * (R + ℓ + 1) + n + 1 := by
    rw [mapL_time]
    have := sum_map_le_mul m (fun p => (mulREntryM (|r|) (decide (0 ≤ r)) p).time) (R + ℓ + 1)
      fun p hp => by
      simp only [mulREntryM, time_bind, mulQ_time, time_pure, add_zero]
      have := signLM_time_le (decide (0 ≤ r)) p.2
      have := op_le (sw p hp) sar
      have := hℓ p hp
      rw [hR]; omega
    have h2 : m.length * (R + ℓ + 1) ≤ n * (R + ℓ + 1) := Nat.mul_le_mul_right _ hn
    omega
  have hrest : (mapL (mulREntryM (|r|) (decide (0 ≤ r))) m).val =
      m.map fun p => (p.1 * |r|, signL (decide (0 ≤ r)) p.2) := by
    simp only [mapL_val, mulREntryM_val]
  have tP : (pruneM ((mass m * (1 - |r|), []) ::
      m.map fun p => (p.1 * |r|, signL (decide (0 ≤ r)) p.2))).time ≤ (n + 1) * (R + 1) + 1 := by
    refine (pruneM_time_le _ Z fun p hp => ?_).trans ?_
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact sw0
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp; exact sw1 q hq
    · simp only [List.length_cons, List.length_map]
      have := Nat.mul_le_mul (show m.length + 1 ≤ n + 1 by omega)
        (show (Z + 2) ^ 2 + 1 ≤ R + 1 by omega)
      omega
  simp only [mulRM, time_bind, absQ_val, leQ_val, massM_val, subQ_val, mulQ_val]
  rw [hrest]
  unfold mulRCost
  rw [← hR]
  have e1 : (n + 2) * (ℓ + 4 * R + 4) = n * ℓ + 4 * (n * R) + 4 * n + 2 * ℓ + 8 * R + 8 := by ring
  have e2 : n * (R + ℓ + 1) = n * R + n * ℓ + n := by ring
  have e3 : (n + 1) * (R + 1) = n * R + n + R + 1 := by ring
  omega

end Weights

/-! ## The splice -/

section Splice

variable {o : NetOps V D} {N : TurnNet V D ℚ} {c : ℕ}

theorem spliceOneM_time_le (hN : o.Computes N) (hc : o.TimeLe c) (a b : D) (W₂ : ℚ)
    (m₂ : Mix D) (p : ℚ × SList D) {ℓ Z : ℕ} (hℓ₁ : p.2.length ≤ ℓ)
    (hℓ₂ : ∀ q ∈ m₂, q.2.length ≤ ℓ) (hp : sizeQ p.1 ≤ Z) (hW : sizeQ W₂ ≤ Z)
    (hpW : sizeQ (p.1 * W₂) ≤ Z) (h1 : sizeQ (1 : ℚ) ≤ Z)
    (hQ : ∀ c', sizeQ (N.Q c' b) ≤ Z ∧ sizeQ (1 - N.Q c' b) ≤ Z)
    (hq : ∀ q ∈ m₂, sizeQ q.1 ≤ Z ∧ sizeQ (p.1 * q.1) ≤ Z) :
    (spliceOneM o (N.head a) a b W₂ m₂ p).time ≤
      (m₂.length + 1) * ((2 * ℓ + 2) ^ 2 * (c + 2) + 4 * (2 * Z + 1) ^ 2) := by
  obtain ⟨R, hR⟩ : ∃ R, R = (2 * Z + 1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (2 * ℓ + 2) ^ 2 * (c + 2) + 4 * R := ⟨_, rfl⟩
  rw [← hR, ← hY]
  have hA2 : 2 * ((ℓ + 1) * (c + 2)) ≤ (2 * ℓ + 2) ^ 2 * (c + 2) := by
    have h : 2 * (ℓ + 1) ≤ (2 * ℓ + 2) ^ 2 := by nlinarith
    calc 2 * ((ℓ + 1) * (c + 2)) = (2 * (ℓ + 1)) * (c + 2) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h
  have hA : 2 * ((ℓ + 1) * (c + 2)) + 4 * R ≤ Y := by rw [hY]; omega
  have hcut := cutAtM_time_le hc (N.head a) p.2
  have hcl := length_cutAt_le N (N.head a) p.2
  unfold spliceOneM
  simp only [time_bind]
  rw [cutAtM_val hN]
  have e0 : p.2.length * (2 * c + 1) ≤ ℓ * (2 * c + 1) := Nat.mul_le_mul_right _ hℓ₁
  have e1 : ℓ * (2 * c + 1) + 2 * c + 3 ≤ 2 * ((ℓ + 1) * (c + 2)) := by nlinarith
  have hYge : (m₂.length + 1) * Y = m₂.length * Y + Y := by ring
  rcases h : (cutAt N (N.head a) p.2).2 with _ | ⟨c', σ⟩
  · simp only [time_bind, mulQ_time, time_charge]
    have := op_le hp hW
    rw [← hR] at this
    have : 0 ≤ m₂.length * Y := Nat.zero_le _
    omega
  · simp only [time_bind, time_ite, mulQ_time, subQ_time, time_charge, mulQ_val, subQ_val,
      hN.Q]
    have he := hc.eqD c' a
    split_ifs
    · have := op_le hp hW
      rw [← hR] at this
      omega
    · have hq' := hc.Q c' b
      have o1 := op_le hp hW
      have o2 := op_le h1 (hQ c').1
      have o3 := op_le hpW (hQ c').2
      rw [← hR] at o1 o2 o3
      have hmap : (mapL (pairEntryM p.1 (N.Q c' b) (cutAt N (N.head a) p.2).1 σ)
            m₂).time ≤ m₂.length * (2 * R + 2 * ℓ + 3) + 1 := by
        rw [mapL_time]
        have := sum_map_le_mul m₂
          (fun q₂ => (pairEntryM p.1 (N.Q c' b) (cutAt N (N.head a) p.2).1 σ q₂).time)
          (2 * R + 2 * ℓ + 2) fun q₂ hq₂ => by
          simp only [pairEntryM, time_bind, mulQ_time, time_charge, mulQ_val]
          have := op_le (hq q₂ hq₂).1 hp
          have := op_le hp (hq q₂ hq₂).1
          have := op_le (hq q₂ hq₂).2 (hQ c').1
          have := signLM_time_le (!σ) q₂.2
          have := hℓ₂ q₂ hq₂
          rw [← hR] at *
          omega
        have e : m₂.length * (2 * R + 2 * ℓ + 3) = m₂.length * (2 * R + 2 * ℓ + 2) + m₂.length :=
          by ring
        omega
      have hmY : m₂.length * (2 * R + 2 * ℓ + 3) ≤ m₂.length * Y := Nat.mul_le_mul_left _ (by
        have : 2 * ℓ + 3 ≤ 2 * ((ℓ + 1) * (c + 2)) := by nlinarith
        omega)
      omega

/-- The size budget of the splice. -/
def spliceZ (n₂ D₁ B₁ D₂ B₂ DQ BQ : ℕ) : ℕ :=
  Nat.size ((B₁ + 1) * (B₂ + 1) * (n₂ + 1) * (DQ + BQ + 1)) + Nat.size (D₁ * D₂ * DQ)

/-- The time budget of the splice. -/
def spliceCost (n₁ n₂ ℓ c Z : ℕ) : ℕ :=
  6 * (n₁ + 1) * (n₂ + 2) * ((2 * ℓ + 2) ^ 2 * (c + 2) + 4 * (2 * Z + 1) ^ 2)

theorem retain_le_Y (ℓ c : ℕ) :
    2 * ℓ * (c + 2 * ℓ * (c + 1) + 2) + 2 ≤ (2 * ℓ + 2) ^ 2 * (c + 2) := by
  have : (2 * ℓ + 2) ^ 2 * (c + 2) = 2 * ℓ * (c + 2 * ℓ * (c + 1) + 2) + 2 +
      (4 * ℓ ^ 2 + 6 * ℓ * c + 12 * ℓ + 4 * c + 6) := by ring
  omega

/-- **Time of the splice** (step 2, one iteration before compression). -/
theorem spliceM_time_le (hN : o.Computes N) (hc : o.TimeLe c) (a b : D) {m₁ m₂ : Mix D}
    {D₁ B₁ D₂ B₂ DQ BQ ℓ : ℕ} (h₁ : ∀ p ∈ m₁, Wit p.1 D₁ B₁) (hD₁ : 0 < D₁)
    (h₂ : ∀ q ∈ m₂, Wit q.1 D₂ B₂) (hD₂ : 0 < D₂) (hQ : ∀ c b, Wit (N.Q c b) DQ BQ)
    (hℓ₁ : ∀ p ∈ m₁, p.2.length ≤ ℓ) (hℓ₂ : ∀ q ∈ m₂, q.2.length ≤ ℓ) :
    (spliceM o a b m₁ m₂).time ≤
      spliceCost m₁.length m₂.length ℓ c (spliceZ m₂.length D₁ B₁ D₂ B₂ DQ BQ) := by
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = spliceZ m₂.length D₁ B₁ D₂ B₂ DQ BQ := ⟨_, rfl⟩
  rw [← hZ]
  obtain ⟨n₁, hn₁⟩ : ∃ n, n = m₁.length := ⟨_, rfl⟩
  obtain ⟨n₂, hn₂⟩ : ∃ n, n = m₂.length := ⟨_, rfl⟩
  rw [← hn₁, ← hn₂]
  rw [← hn₂] at hZ
  have hDQ : 0 < DQ := (hQ a b).pos
  obtain ⟨Bz, hBz⟩ : ∃ B, B = (B₁ + 1) * (B₂ + 1) * (n₂ + 1) * (DQ + BQ + 1) := ⟨_, rfl⟩
  obtain ⟨Dz, hDz⟩ : ∃ D, D = D₁ * D₂ * DQ := ⟨_, rfl⟩
  have hdom : ∀ {y : ℚ} {D' B' : ℕ}, Wit y D' B' → D' ≤ Dz → B' ≤ Bz → sizeQ y ≤ Z :=
    fun hy hD' hB' => by rw [hZ, spliceZ, ← hBz, ← hDz]; exact hy.sizeQ_le_of hD' hB'
  -- domination of the denominators
  have dD₁ : D₁ ≤ Dz := by rw [hDz]; nlinarith [Nat.mul_pos hD₂ hDQ]
  have dD₂ : D₂ ≤ Dz := by rw [hDz]; nlinarith [Nat.mul_pos hD₁ hDQ]
  have dDQ : DQ ≤ Dz := by rw [hDz]; nlinarith [Nat.mul_pos hD₁ hD₂]
  have dD₁₂ : D₁ * D₂ ≤ Dz := by rw [hDz]; exact Nat.le_mul_of_pos_right _ hDQ
  have d1 : 1 ≤ Dz := by rw [hDz]; exact Nat.mul_pos (Nat.mul_pos hD₁ hD₂) hDQ
  -- domination of the numerators
  have hBz' : ∀ {x y u v : ℕ}, x ≤ B₁ + 1 → y ≤ B₂ + 1 → u ≤ n₂ + 1 → v ≤ DQ + BQ + 1 →
      x * y * u * v ≤ Bz := fun hx hy hu hv => by
    rw [hBz]; gcongr
  have bB₁ : B₁ ≤ Bz := le_of_eq_of_le (by ring) (hBz' (x := B₁) (y := 1) (u := 1) (v := 1)
    (by omega) (by omega) (by omega) (by omega))
  have bB₂ : B₂ ≤ Bz := le_of_eq_of_le (by ring) (hBz' (x := 1) (y := B₂) (u := 1) (v := 1)
    (by omega) (by omega) (by omega) (by omega))
  have bnB₂ : n₂ * B₂ ≤ Bz := le_of_eq_of_le (by ring) (hBz' (x := 1) (y := B₂) (u := n₂) (v := 1)
    (by omega) (by omega) (by omega) (by omega))
  have bQ : BQ ≤ Bz := le_of_eq_of_le (by ring) (hBz' (x := 1) (y := 1) (u := 1) (v := BQ)
    (by omega) (by omega) (by omega) (by omega))
  have bOneQ : DQ + BQ ≤ Bz := le_of_eq_of_le (by ring) (hBz' (x := 1) (y := 1) (u := 1)
    (v := DQ + BQ) (by omega) (by omega) (by omega) (by omega))
  have bOne : 1 ≤ Bz := le_of_eq_of_le (by ring) (hBz' (x := 1) (y := 1) (u := 1) (v := 1)
    (by omega) (by omega) (by omega) (by omega))
  have bpW : B₁ * (n₂ * B₂) ≤ Bz := le_of_eq_of_le (by ring) (hBz' (x := B₁) (y := B₂) (u := n₂)
    (v := 1) (by omega) (by omega) (by omega) (by omega))
  have bpq : B₁ * B₂ ≤ Bz := le_of_eq_of_le (by ring) (hBz' (x := B₁) (y := B₂) (u := 1) (v := 1)
    (by omega) (by omega) (by omega) (by omega))
  have bout : B₁ * B₂ * (n₂ + 1) * (DQ + BQ) ≤ Bz := hBz' (by omega) (by omega) le_rfl (by omega)
  -- sizes
  have hW : Wit (mass m₂) D₂ (n₂ * B₂) := by rw [hn₂]; exact wit_mass hD₂ h₂
  have sW : sizeQ (mass m₂) ≤ Z := hdom hW dD₂ bnB₂
  have s1 : sizeQ (1 : ℚ) ≤ Z := hdom Wit.one (by omega) bOne
  have sQ : ∀ c' : D, sizeQ (N.Q c' b) ≤ Z ∧ sizeQ (1 - N.Q c' b) ≤ Z := fun c' =>
    ⟨hdom (hQ c' b) dDQ bQ, hdom (wit_one_sub (hQ c' b)) dDQ bOneQ⟩
  have hZ1 : 1 ≤ Z := by
    rw [hZ, spliceZ]; have := one_le_size_of_pos (Nat.mul_pos (Nat.mul_pos hD₁ hD₂) hDQ); omega
  obtain ⟨R, hR⟩ : ∃ R, R = (2 * Z + 1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (2 * ℓ + 2) ^ 2 * (c + 2) + 4 * R := ⟨_, rfl⟩
  have hYR : R + 1 ≤ Y := by
    rw [hY]; have : 1 ≤ (2 * ℓ + 2) ^ 2 * (c + 2) := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  have hYc : c + 1 ≤ Y := by
    rw [hY]
    have : c + 2 ≤ (2 * ℓ + 2) ^ 2 * (c + 2) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    omega
  -- the pairings
  have tparts : (mapL (spliceOneM o (N.head a) a b (mass m₂) m₂) m₁).time ≤
      n₁ * ((n₂ + 1) * Y) + n₁ + 1 := by
    rw [mapL_time]
    have := sum_map_le_mul m₁ (fun p => (spliceOneM o (N.head a) a b (mass m₂) m₂ p).time)
      ((n₂ + 1) * Y) fun p hp => by
      have := spliceOneM_time_le hN hc a b (mass m₂) m₂ p (hℓ₁ p hp) hℓ₂
        (hdom (h₁ p hp) dD₁ bB₁) sW (hdom ((h₁ p hp).mul hW) dD₁₂ bpW) s1 sQ
        (fun q hq => ⟨hdom (h₂ q hq) dD₂ bB₂, hdom ((h₁ p hp).mul (h₂ q hq)) dD₁₂ bpq⟩)
      rw [← hn₂, ← hR, ← hY] at this
      exact this
    rw [← hn₁] at this ⊢
    omega
  -- the flattened list
  set F := m₁.flatMap (spliceOne N a b (mass m₂) m₂) with hF
  have hpartsv : (mapL (spliceOneM o (N.head a) a b (mass m₂) m₂) m₁).val =
      m₁.map (spliceOne N a b (mass m₂) m₂) := by
    simp only [mapL_val, spliceOneM_val hN]
  have hFl : F.length ≤ n₁ * (n₂ + 1) := by
    rw [hn₁, hn₂]; exact length_flat_splice_le N a b (mass m₂) m₁ m₂
  have hFe : ∀ p ∈ F, p.2.length ≤ 2 * ℓ := by
    intro p hp
    obtain ⟨p₁, hp₁, hp⟩ := List.mem_flatMap.1 hp
    exact entry_length_spliceOne N a b (mass m₂) m₂ p₁ (hℓ₁ p₁ hp₁) hℓ₂ p hp
  have hFw : ∀ p ∈ F, sizeQ p.1 ≤ Z := fun p hp =>
    hdom (wit_flat_splice N a b h₁ h₂ hD₂ hQ p hp) (by rw [hDz]) (by rw [← hn₂]; exact bout)
  have tret : (mapL (retEntryM o) F).time ≤ F.length * Y + F.length + 1 := by
    rw [mapL_time]
    have := sum_map_le_mul F (fun p => (retEntryM o p).time) Y fun p hp => by
      simp only [retEntryM, time_bind, time_pure, add_zero]
      have h1 := retainM_time_le hc p.2
      have h2 := hFe p hp
      have h3 : p.2.length * (c + p.2.length * (c + 1) + 2) ≤
          2 * ℓ * (c + 2 * ℓ * (c + 1) + 2) := by gcongr
      have h4 := retain_le_Y ℓ c
      rw [hY]; omega
    omega
  have hretv : (mapL (retEntryM o) F).val = F.map fun p => (p.1, retain N p.2) := by
    simp only [mapL_val, retEntryM_val hN]
  have tprune : (pruneM (F.map fun p => (p.1, retain N p.2))).time ≤ F.length * (R + 1) + 1 := by
    refine (pruneM_time_le _ Z fun p hp => ?_).trans ?_
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp; exact hFw q hq
    · rw [List.length_map]
      have : (Z + 2) ^ 2 ≤ R := by rw [hR]; exact Nat.pow_le_pow_left (by omega) 2
      have := Nat.mul_le_mul_left F.length (show (Z + 2) ^ 2 + 1 ≤ R + 1 by omega)
      omega
  have thead := hc.head a
  have tmass : (massM m₂).time ≤ n₂ * R := by
    refine (massM_time_le hD₂ h₂ (le_of_eq hn₂.symm)).trans (Nat.mul_le_mul_left _ ?_)
    rw [hR]; refine Nat.pow_le_pow_left ?_ 2
    have : Nat.size (n₂ * B₂) + Nat.size D₂ ≤ Z := by
      rw [hZ, spliceZ, ← hBz, ← hDz]; exact Nat.add_le_add (size_mono bnB₂) (size_mono dD₂)
    omega
  -- assemble the pieces
  unfold spliceM
  simp only [time_bind, time_charge, val_charge, hN.head, massM_val]
  rw [hpartsv]
  have hflat : ((m₁.map (spliceOne N a b (mass m₂) m₂)).map List.length).sum = F.length := by
    rw [hF, List.length_flatMap, List.map_map]; rfl
  have hflat2 : (m₁.map (spliceOne N a b (mass m₂) m₂)).flatten = F := by
    rw [hF, List.flatMap_def]
  rw [hflat, hflat2, hretv]
  unfold spliceCost
  rw [← hR, ← hY]
  -- arithmetic
  have hE : F.length * Y ≤ n₁ * (n₂ + 1) * Y := Nat.mul_le_mul_right _ hFl
  have hER : F.length * (R + 1) ≤ n₁ * (n₂ + 1) * Y := le_trans (Nat.mul_le_mul_left _ hYR) hE
  have hEY : F.length ≤ n₁ * (n₂ + 1) * Y := le_trans hFl (Nat.le_mul_of_pos_right _ (by omega))
  have hnR : n₂ * R ≤ n₂ * Y := Nat.mul_le_mul_left _ (by omega)
  have hn₁Y : n₁ ≤ n₁ * Y := Nat.le_mul_of_pos_right _ (by omega)
  have e1 : 6 * (n₁ + 1) * (n₂ + 2) * Y =
      6 * (n₁ * (n₂ + 1) * Y) + 6 * (n₁ * Y) + 6 * (n₂ * Y) + 12 * Y := by ring
  have e2 : n₁ * ((n₂ + 1) * Y) = n₁ * (n₂ + 1) * Y := by ring
  omega

end Splice

/-! ## Steps 3 and 1 -/

section Assemble

variable {o : NetOps V D} {N : TurnNet V D ℚ} {c : ℕ}

/-- The time budget of `mixU`: `n` darts, continuation family of time `≤ TU` with at most `nU`
entries, rational operations at price `R`. -/
def mixUCost (n c TU nU R : ℕ) : ℕ :=
  n * (n * (c + 1) + 2) + 1 + (n * (c + R + TU + nU * (R + 1) + 3) + 1) + (n * nU + 1)

/-- The size budget of `mixU`. -/
def mixUZ (DU BU DQ BQ : ℕ) : ℕ := Nat.size ((BQ + 1) * (BU + 1)) + Nat.size (DQ * DU)

theorem mixUBodyM_time_le (hN : o.Computes N) (hc : o.TimeLe c) (a : D)
    (UM : D → TimeM (Mix D)) {TU nU Z : ℕ} (hUt : ∀ b, (UM b).time ≤ TU)
    (hUn : ∀ b, (UM b).val.length ≤ nU) (hZ1 : 1 ≤ Z) (sQ : ∀ b, sizeQ (N.Q a b) ≤ Z)
    (sU : ∀ b, ∀ p ∈ (UM b).val, sizeQ p.1 ≤ Z) (b : D) :
    (mixUBodyM o a UM b).time ≤ c + (2 * Z + 1) ^ 2 + TU + nU * ((2 * Z + 1) ^ 2 + 1) + 2 := by
  obtain ⟨R, hR⟩ : ∃ R, R = (2 * Z + 1) ^ 2 := ⟨_, rfl⟩
  rw [← hR]
  have h1 := hc.Q a b
  have hv : (o.Q a b).val = N.Q a b := hN.Q a b
  have h2 : (sizeQ (o.Q a b).val + sizeQ 0 + 1) ^ 2 ≤ R := by
    rw [hv, sizeQ_zero, hR]; exact Nat.pow_le_pow_left (by have := sQ b; omega) 2
  unfold mixUBodyM
  simp only [time_bind, eqQ_time]
  split_ifs with hz
  · simp only [time_charge]
    omega
  · rw [time_bind, mapL_time]
    have := sum_map_le_mul (UM b).val (fun p => (scaleEntryM (o.Q a b).val p).time) R
      fun p hp => by
        simp only [scaleEntryM, time_bind, mulQ_time, time_pure, add_zero]
        rw [hv, hR]; exact op_le (sQ b) (sU b p hp)
    have h3 := hUt b
    have h4 := hUn b
    have h5 : (UM b).val.length * R ≤ nU * R := Nat.mul_le_mul_right _ h4
    have e : nU * (R + 1) = nU * R + nU := by ring
    omega

theorem mixUBodyM_length_le (hN : o.Computes N) (a : D) (UM : D → TimeM (Mix D)) {nU : ℕ}
    (hUn : ∀ b, (UM b).val.length ≤ nU) (b : D) : (mixUBodyM o a UM b).val.length ≤ nU := by
  rw [mixUBodyM_val hN]
  split_ifs
  · simp
  · simpa using hUn b

/-- **Time of the mixture of step 3.** -/
theorem mixUM_time_le (hN : o.Computes N) (hc : o.TimeLe c) (ds : List D) (a : D)
    (UM : D → TimeM (Mix D)) {TU nU DU BU DQ BQ : ℕ} (hUt : ∀ b, (UM b).time ≤ TU)
    (hUn : ∀ b, (UM b).val.length ≤ nU) (hUw : ∀ b, ∀ p ∈ (UM b).val, Wit p.1 DU BU)
    (hDU : 0 < DU) (hQ : ∀ c b, Wit (N.Q c b) DQ BQ) :
    (mixUM o ds a UM).time ≤
      mixUCost ds.length c TU nU ((2 * mixUZ DU BU DQ BQ + 1) ^ 2) := by
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = mixUZ DU BU DQ BQ := ⟨_, rfl⟩
  rw [← hZ]
  have hDQ : 0 < DQ := (hQ a a).pos
  have hdom : ∀ {y : ℚ} {D' B' : ℕ}, Wit y D' B' → D' ≤ DQ * DU → B' ≤ (BQ + 1) * (BU + 1) →
      sizeQ y ≤ Z := fun hy hD' hB' => by rw [hZ, mixUZ]; exact hy.sizeQ_le_of hD' hB'
  have hZ1 : 1 ≤ Z := by
    rw [hZ, mixUZ]; have := one_le_size_of_pos (Nat.mul_pos hDQ hDU); omega
  have sQ : ∀ b, sizeQ (N.Q a b) ≤ Z := fun b =>
    hdom (hQ a b) (Nat.le_mul_of_pos_right _ hDU)
      (le_trans (Nat.le_succ BQ) (Nat.le_mul_of_pos_right _ (Nat.succ_pos BU)))
  have sU : ∀ b, ∀ p ∈ (UM b).val, sizeQ p.1 ≤ Z := fun b p hp =>
    hdom (hUw b p hp) (Nat.le_mul_of_pos_left _ hDQ)
      (le_trans (Nat.le_succ BU) (Nat.le_mul_of_pos_left _ (Nat.succ_pos BQ)))
  have hdd := dedupM_time_le hN.eqD hc.eqD ds
  have hddl : (dedupM o.eqD ds).val.length ≤ ds.length := by
    rw [dedupM_val hN.eqD]; exact (List.dedup_sublist ds).length_le
  obtain ⟨X, hX⟩ : ∃ X, X = c + (2 * Z + 1) ^ 2 + TU + nU * ((2 * Z + 1) ^ 2 + 1) + 2 :=
    ⟨_, rfl⟩
  have hs := sum_map_le_mul (dedupM o.eqD ds).val (fun b => (mixUBodyM o a UM b).time) X
    fun b _ => by rw [hX]; exact mixUBodyM_time_le hN hc a UM hUt hUn hZ1 sQ sU b
  have hl := sum_map_le_mul (dedupM o.eqD ds).val (fun b => (mixUBodyM o a UM b).val.length) nU
    fun b _ => mixUBodyM_length_le hN a UM hUn b
  unfold mixUM
  simp only [time_bind, time_charge, mapL_time, mapL_val, List.map_map]
  have e1 := Nat.mul_le_mul_right X hddl
  have e2 := Nat.mul_le_mul_right nU hddl
  unfold mixUCost
  have e3 : ds.length * (c + (2 * Z + 1) ^ 2 + TU + nU * ((2 * Z + 1) ^ 2 + 1) + 3) =
      ds.length * X + ds.length := by rw [hX]; ring
  simp only [Function.comp_def] at hl ⊢
  omega

/-- The size budget of step 3 (after `mixU`): `K` bounds `|mixU|`. -/
def asmZ (K DU BU DQ BQ Dr Br : ℕ) : ℕ := mulRZ (K + 1) (DQ * DU) (DQ * DU + K * (BQ * BU)) Dr Br

/-- **Time of step 3.** `K = |ds| · nU` bounds the number of entries of `mixU`; `ℓ` bounds the
lists of the continuation family. -/
theorem assembleM_time_le (hN : o.Computes N) (hc : o.TimeLe c) (ds : List D) (a : D)
    (UM : D → TimeM (Mix D)) {TU nU DU BU DQ BQ Dr Br ℓ : ℕ} (hUt : ∀ b, (UM b).time ≤ TU)
    (hUn : ∀ b, (UM b).val.length ≤ nU) (hUw : ∀ b, ∀ p ∈ (UM b).val, Wit p.1 DU BU)
    (hUl : ∀ b, ∀ p ∈ (UM b).val, p.2.length ≤ ℓ)
    (hDU : 0 < DU) (hQ : ∀ c b, Wit (N.Q c b) DQ BQ) (hr : Wit (N.r a) Dr Br) :
    (assembleM o ds a UM).time ≤
      mixUCost ds.length c TU nU ((2 * mixUZ DU BU DQ BQ + 1) ^ 2) +
      ds.length * nU * (2 * asmZ (ds.length * nU) DU BU DQ BQ Dr Br + 1) ^ 2 +
      (2 * asmZ (ds.length * nU) DU BU DQ BQ Dr Br + 1) ^ 2 +
      ((ds.length * nU + 1) * ((ℓ + 1) * (c + (ℓ + 1) * (c + 1) + 2) + 2) + 1) + c +
      mulRCost (ds.length * nU + 1) (ℓ + 1) (asmZ (ds.length * nU) DU BU DQ BQ Dr Br) := by
  obtain ⟨K, hK⟩ : ∃ K, K = ds.length * nU := ⟨_, rfl⟩
  rw [← hK]
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = asmZ K DU BU DQ BQ Dr Br := ⟨_, rfl⟩
  rw [← hZ]
  have hDQ : 0 < DQ := (hQ a a).pos
  have hDr : 0 < Dr := hr.pos
  set U := fun b => (UM b).val with hUdef
  have hmu : (mixUM o ds a UM).val = mixU N ds a U := mixUM_val hN ds a UM
  have hmul : (mixU N ds a U).length ≤ K := by rw [hK]; exact length_mixU_le N ds a U hUn
  have hmuw := wit_mixU N ds a U hUw hQ
  have hpos : 0 < DQ * DU := Nat.mul_pos hDQ hDU
  -- the list mixture handed to `mulR`
  have hlstw : ∀ p ∈ ((1 - mass (mixU N ds a U), []) :: mixU N ds a U).map
      (fun p => (p.1, retain N ((a, true) :: p.2))),
      Wit p.1 (DQ * DU) (DQ * DU + K * (BQ * BU)) := by
    intro p hp
    obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
    rcases List.mem_cons.1 hp' with rfl | hp'
    · exact wit_one_sub ((wit_mass hpos hmuw).mono (Nat.mul_le_mul_right _ hmul))
    · refine (hmuw p' hp').mono ?_
      have : 1 ≤ K := le_trans (List.length_pos_of_mem hp') hmul
      calc BQ * BU ≤ K * (BQ * BU) := Nat.le_mul_of_pos_left _ this
        _ ≤ DQ * DU + K * (BQ * BU) := Nat.le_add_left _ _
  have hlstl : ∀ p ∈ ((1 - mass (mixU N ds a U), []) :: mixU N ds a U).map
      (fun p => (p.1, retain N ((a, true) :: p.2))), p.2.length ≤ ℓ + 1 := by
    intro p hp
    obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
    refine (length_retainAux_le N [] _).trans ?_
    rcases List.mem_cons.1 hp' with rfl | hp'
    · simp
    · obtain ⟨b, -, hb⟩ := List.mem_flatMap.1 hp'
      split_ifs at hb
      · simp at hb
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
        simpa using hUl b q hq
  have hlstn : (((1 - mass (mixU N ds a U), []) :: mixU N ds a U).map
      (fun p => (p.1, retain N ((a, true) :: p.2)))).length ≤ K + 1 := by
    simp only [List.length_map, List.length_cons]; omega
  have tmulR := mulRM_time_le hlstw hpos hr hlstn hlstl
  -- sizes for the mass and the leftover
  have hZdef : Z = mulRZ (K + 1) (DQ * DU) (DQ * DU + K * (BQ * BU)) Dr Br := by rw [hZ, asmZ]
  have hdom : ∀ {y : ℚ} {B' : ℕ}, Wit y (DQ * DU) B' → B' ≤ DQ * DU + K * (BQ * BU) →
      sizeQ y ≤ Z := by
    intro y B' hy hB'
    rw [hZdef, mulRZ]
    refine hy.sizeQ_le_of (Nat.le_mul_of_pos_right _ hDr) (le_trans hB' ?_)
    calc DQ * DU + K * (BQ * BU) ≤ 1 * (DQ * DU + K * (BQ * BU) + 1) * 1 := by omega
      _ ≤ (K + 1 + 1) * (DQ * DU + K * (BQ * BU) + 1) * (Dr + Br + 1) := by
          gcongr <;> omega
  have hZ1 : 1 ≤ Z := by
    rw [hZdef, mulRZ]
    have := one_le_size_of_pos (Nat.mul_pos hpos hDr); omega
  have hwm : Wit (mass (mixU N ds a U)) (DQ * DU) (K * (BQ * BU)) :=
    (wit_mass hpos hmuw).mono (Nat.mul_le_mul_right _ hmul)
  have sms : sizeQ (mass (mixU N ds a U)) ≤ Z := hdom hwm (by omega)
  have s1 : sizeQ (1 : ℚ) ≤ Z := hdom (by simpa using Wit.one.scale hpos) (by omega)
  have tmass : (massM (mixU N ds a U)).time ≤ K * (2 * Z + 1) ^ 2 := by
    refine (massM_time_le hpos hmuw hmul).trans (Nat.mul_le_mul_left _ ?_)
    refine Nat.pow_le_pow_left ?_ 2
    have : Nat.size (K * (BQ * BU)) + Nat.size (DQ * DU) ≤ Z := by
      rw [hZdef, mulRZ]
      refine Nat.add_le_add (size_mono ?_) (size_mono (Nat.le_mul_of_pos_right _ hDr))
      calc K * (BQ * BU) ≤ 1 * (DQ * DU + K * (BQ * BU) + 1) * 1 := by omega
        _ ≤ (K + 1 + 1) * (DQ * DU + K * (BQ * BU) + 1) * (Dr + Br + 1) := by
            gcongr <;> omega
    omega
  have tsub : (subQ 1 (mass (mixU N ds a U))).time ≤ (2 * Z + 1) ^ 2 := by
    rw [subQ_time]; exact op_le s1 sms
  have tret : (mapL (retConsM o a) ((1 - mass (mixU N ds a U), []) :: mixU N ds a U)).time ≤
        (K + 1) * ((ℓ + 1) * (c + (ℓ + 1) * (c + 1) + 2) + 2) + 1 := by
    have := mapL_time_le (retConsM o a) ((1 - mass (mixU N ds a U), []) :: mixU N ds a U)
      ((ℓ + 1) * (c + (ℓ + 1) * (c + 1) + 2) + 1) fun p hp => by
        simp only [retConsM, time_bind, time_pure, add_zero]
        have h1 := retainM_time_le hc ((a, true) :: p.2)
        have h2 : ((a, true) :: p.2).length ≤ ℓ + 1 := by
          rcases List.mem_cons.1 hp with rfl | hp
          · simp
          · obtain ⟨b, -, hb⟩ := List.mem_flatMap.1 hp
            split_ifs at hb
            · simp at hb
            · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
              simpa using hUl b q hq
        have h3 : ((a, true) :: p.2).length * (c + ((a, true) :: p.2).length * (c + 1) + 2) ≤
            (ℓ + 1) * (c + (ℓ + 1) * (c + 1) + 2) := by gcongr
        omega
    simp only [List.length_cons] at this
    have h4 := Nat.mul_le_mul_right ((ℓ + 1) * (c + (ℓ + 1) * (c + 1) + 2) + 1)
      (show (mixU N ds a U).length + 1 ≤ K + 1 by omega)
    have e : (K + 1) * ((ℓ + 1) * (c + (ℓ + 1) * (c + 1) + 2) + 2) =
        (K + 1) * ((ℓ + 1) * (c + (ℓ + 1) * (c + 1) + 2) + 1) + (K + 1) := by ring
    omega
  have hretv : (mapL (retConsM o a) ((1 - mass (mixU N ds a U), []) :: mixU N ds a U)).val =
      ((1 - mass (mixU N ds a U), []) :: mixU N ds a U).map
        (fun p => (p.1, retain N ((a, true) :: p.2))) := by
    simp only [mapL_val, retConsM_val hN]
  have tmix := mixUM_time_le hN hc ds a UM hUt hUn hUw hDU hQ
  have tr := hc.r a
  rw [← hZdef] at tmulR
  unfold assembleM
  simp only [time_bind, massM_val, subQ_val]
  rw [hmu, hretv, hN.r]
  omega

/-- **Time of step 1.** -/
theorem topM_time_le (hN : o.Computes N) (hc : o.TimeLe c) (a : D) {Dr Br : ℕ}
    (hr : Wit (N.r a) Dr Br) :
    (topM o a).time ≤ c + mulRCost 1 1 (mulRZ 1 1 1 Dr Br) := by
  unfold topM
  simp only [time_bind]
  rw [hN.r]
  have := mulRM_time_le (m := [(1, [(a, true)])]) (n := 1) (ℓ := 1) (Dm := 1) (B := 1)
    (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact Wit.one) one_pos hr
    (by simp) (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; simp)
  have := hc.r a
  omega

end Assemble

end CriticalCounting.Walks.Cost
