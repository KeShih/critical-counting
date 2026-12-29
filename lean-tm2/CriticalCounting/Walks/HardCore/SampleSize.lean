import CriticalCounting.Walks.HardCore.SampleMain

/-!
# Walks/HardCore/SampleSize: size bounds for the sample (for the cost analysis)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.1,
"Computing the sample" (`paper/critical-counting-walks.tex` l. 255):

> Compress by Lemma 1.1, or keep the mixture unchanged when it has at most `M` terms. At step `s`
> all unconditional weights have denominator dividing `M d^s`, by induction using the exact
> nominal dart masses.

## Main results (all for `1 ≤ M`, `0 < d` where needed)

* `length_runRows_le`: at most `|V|(d + 1)` rows (one per dart) at every step;
  `length_row_le`: every row has at most `M` items;
* `length_advRaw_le`, `herd_candidates_le`: before compression a row has at most
  `d · M · |V|(d + 1)` items (the number of candidates of one call of `herd`);
* `length_sampleK_le`: the output has at most `M · |V|(d + 1)` items;
* **`den_runRows`** (denominators): at step `s`, every row mass times `d^s` and every item weight
  times `M d^s` is a natural number; `den_sampleK`: every output weight times `M d^t` is a
  natural number; `weight_le_one`: every weight is in `(0, 1]`;
* Markov product: `length_mrow_le` (at most `|V|(d + 1)` darts per row of the dynamic program),
  `mrow_den`, `markovC_den` (`markovC · d^r ∈ ℕ`), `gramC_den` (`gramC · J₀ · d^r ∈ ℕ` for
  `J₀ ∈ ℕ`, the common scale of the reference implementation), `abs_gramC_le_one`
  (`|gramC| ≤ 1`).

## Deviations

* The candidate bound uses all rows (`d · M · |V|(d + 1)`); the sharper per-dart bound (at most
  `d` predecessor pairs under `PortInj`, i.e. `d · M` candidates) is not formalized.
* "Terms" of a mixture are list items: identical prefixes are not merged.  Before the first
  compression all prefixes are distinct (so the decision to compress and the flag `unchanged`
  are the same as with merging); afterwards lists may contain repeated prefixes.
-/

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.HardCore

open Finset CriticalCounting

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

namespace Sample

/-- `x` is (the cast of) a natural number. -/
def IsNat (x : ℚ) : Prop := ∃ n : ℕ, x = n

lemma IsNat.add {x y : ℚ} (hx : IsNat x) (hy : IsNat y) : IsNat (x + y) := by
  obtain ⟨m, rfl⟩ := hx; obtain ⟨n, rfl⟩ := hy; exact ⟨m + n, by push_cast; ring⟩

lemma IsNat.mul {x y : ℚ} (hx : IsNat x) (hy : IsNat y) : IsNat (x * y) := by
  obtain ⟨m, rfl⟩ := hx; obtain ⟨n, rfl⟩ := hy; exact ⟨m * n, by push_cast; ring⟩

lemma IsNat.natCast (n : ℕ) : IsNat n := ⟨n, rfl⟩

lemma IsNat.list_sum {α : Type*} (l : List α) (f : α → ℚ) (h : ∀ x ∈ l, IsNat (f x)) :
    IsNat (l.map f).sum := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons]
    exact (h x (by simp)).add (ih fun y hy => h y (by simp [hy]))

lemma IsNat.fin_sum {n : ℕ} (f : Fin n → ℚ) (h : ∀ i, IsNat (f i)) : IsNat (∑ i, f i) := by
  rw [Fin.sum_univ_def]
  exact IsNat.list_sum _ f fun i _ => h i

variable (P : PortNumbering G d)

/-! ### Lengths -/

lemma card_dart : Fintype.card (Dart V d) = Fintype.card V * (d + 1) := by
  simp [Fintype.card_prod]

theorem length_runRows_le (s0 : HState V d) (t k : ℕ) (J0 : ℚ) (M : ℕ) :
    ∀ s, (runRows P s0 t k J0 M s).1.length ≤ Fintype.card V * (d + 1)
  | 0 => by
    have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨s0.x⟩
    simp only [runRows, initRows, List.length_singleton]
    nlinarith
  | s + 1 => by
    rw [runRows_succ, stepRows_fst, List.length_map, advance, ← card_dart, ← card_univ]
    exact length_groupK_le_of_keys univ fun p _ => mem_univ _

theorem length_row_le (s0 : HState V d) (t k : ℕ) (J0 : ℚ) {M : ℕ} (hM : 1 ≤ M) :
    ∀ s, ∀ bL ∈ (runRows P s0 t k J0 M s).1, bL.2.length ≤ M
  | 0, bL, hbL => by
    simp only [runRows, initRows, List.mem_singleton] at hbL
    subst hbL
    simpa using hM
  | s + 1, bL, hbL => by
    rw [runRows_succ, stepRows_fst] at hbL
    obtain ⟨bL0, -, rfl⟩ := List.mem_map.mp hbL
    exact length_compressRow_le M _ _

theorem length_advRaw_le {s : ℕ} (R : Rows V d s) :
    (advRaw P R).length ≤ d * (R.map fun bL => bL.2.length).sum := by
  unfold advRaw
  rw [List.length_flatMap, ← List.sum_map_mul_left]
  apply List.sum_le_sum
  intro aL _
  rw [List.length_flatMap]
  calc ((List.finRange d).map fun k => ((nomC P aL.1 k).elim [] fun b =>
        aL.2.map fun wc => (b, ((Fin.snoc wc.1 k : Word d (s + 1)), wc.2 / (d : ℚ)))).length).sum
      ≤ ((List.finRange d).map fun _ => aL.2.length).sum := by
        apply List.sum_le_sum
        intro k _
        rcases nomC P aL.1 k with _ | b <;> simp
    _ = d * aL.2.length := by simp

lemma sum_lengths_le (s0 : HState V d) (t k : ℕ) (J0 : ℚ) {M : ℕ} (hM : 1 ≤ M) (s : ℕ) :
    ((runRows P s0 t k J0 M s).1.map fun bL => bL.2.length).sum
      ≤ M * (Fintype.card V * (d + 1)) := by
  calc ((runRows P s0 t k J0 M s).1.map fun bL => bL.2.length).sum
      ≤ ((runRows P s0 t k J0 M s).1.map fun _ => M).sum :=
        List.sum_le_sum fun bL hbL => length_row_le P s0 t k J0 hM s bL hbL
    _ = (runRows P s0 t k J0 M s).1.length * M := by simp
    _ ≤ (Fintype.card V * (d + 1)) * M :=
        Nat.mul_le_mul_right _ (length_runRows_le P s0 t k J0 M s)
    _ = M * (Fintype.card V * (d + 1)) := Nat.mul_comm _ _

/-- **The number of candidates of one compression** is at most `d · M · |V|(d + 1)`. -/
theorem herd_candidates_le (s0 : HState V d) (t k : ℕ) (J0 : ℚ) {M : ℕ} (hM : 1 ≤ M) (s : ℕ) :
    ∀ bL ∈ advance P (runRows P s0 t k J0 M s).1,
      bL.2.length ≤ d * M * (Fintype.card V * (d + 1)) := by
  intro bL hbL
  calc bL.2.length ≤ (advRaw P (runRows P s0 t k J0 M s).1).length := length_mem_groupK_le hbL
    _ ≤ d * ((runRows P s0 t k J0 M s).1.map fun bL => bL.2.length).sum :=
        length_advRaw_le P _
    _ ≤ d * (M * (Fintype.card V * (d + 1))) :=
        Nat.mul_le_mul_left _ (sum_lengths_le P s0 t k J0 hM s)
    _ = d * M * (Fintype.card V * (d + 1)) := by ring

/-- The output has at most `M · |V|(d + 1)` items. -/
theorem length_sampleK_le (s0 : HState V d) (t k : ℕ) (J0 : ℚ) {M : ℕ} (hM : 1 ≤ M) :
    (sampleK P s0 t k J0 M).1.length ≤ M * (Fintype.card V * (d + 1)) := by
  unfold sampleK
  dsimp only
  rw [List.length_flatMap]
  refine le_trans (List.sum_le_sum fun bL _ => List.length_filter_le _ _) ?_
  exact sum_lengths_le P s0 t k J0 hM t

/-! ### Denominators -/

lemma mem_groupK_eq {α β : Type*} [DecidableEq α] {l : List (α × β)} {bL : α × List β}
    (h : bL ∈ groupK l) : bL.2 = (l.filter fun p => p.1 = bL.1).map Prod.snd := by
  unfold groupK at h
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp h
  rfl

/-- The mass of the new row of `b` is `∑_a #{k : a →_k b} · mass(row a) / d`. -/
lemma mass_advance {s : ℕ} (R : Rows V d s) {bL : Dart V d × List (Item d (s + 1))}
    (h : bL ∈ advance P R) :
    mass bL.2 = (R.map fun aL => ((List.finRange d).map fun k =>
      if nomC P aL.1 k = some bL.1 then mass aL.2 / d else 0).sum).sum := by
  rw [mem_groupK_eq h, mass, List.map_map, advRaw, List.filter_flatMap, sum_map_flatMap]
  congr 1
  refine List.map_congr_left fun aL _ => ?_
  rw [List.filter_flatMap, sum_map_flatMap]
  congr 1
  refine List.map_congr_left fun k _ => ?_
  rcases hk : nomC P aL.1 k with _ | b
  · simp
  · simp only [Option.elim_some]
    by_cases hb : b = bL.1
    · subst hb
      rw [if_pos rfl, List.filter_eq_self.mpr (fun p hp => by
        obtain ⟨wc, _, rfl⟩ := List.mem_map.mp hp; simp)]
      simp only [List.map_map, mass, Function.comp_def, div_eq_mul_inv]
      rw [List.sum_map_mul_right]
    · rw [if_neg (fun h => hb (Option.some_injective _ h)),
        List.filter_eq_nil_iff.mpr (fun p hp => by
          obtain ⟨wc, _, rfl⟩ := List.mem_map.mp hp; simpa using hb)]
      simp

/-- **Denominators.** At step `s`, every row mass times `d^s` and every weight times `M d^s` is
a natural number. -/
theorem den_runRows (hd : 0 < d) (s0 : HState V d) (t k : ℕ) (J0 : ℚ) {M : ℕ} (hM : 1 ≤ M) :
    ∀ s, ∀ bL ∈ (runRows P s0 t k J0 M s).1,
      IsNat (mass bL.2 * (d : ℚ) ^ s) ∧ ∀ wc ∈ bL.2, IsNat (wc.2 * (M * (d : ℚ) ^ s))
  | 0, bL, hbL => by
    simp only [runRows, initRows, List.mem_singleton] at hbL
    subst hbL
    refine ⟨⟨1, by simp [mass]⟩, fun wc hwc => ?_⟩
    simp only [List.mem_singleton] at hwc
    subst hwc
    exact ⟨M, by simp⟩
  | s + 1, bL, hbL => by
    have ih := den_runRows hd s0 t k J0 hM s
    have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
    rw [runRows_succ, stepRows_fst] at hbL
    obtain ⟨bL0, hbL0, rfl⟩ := List.mem_map.mp hbL
    have hmass : IsNat (mass bL0.2 * (d : ℚ) ^ (s + 1)) := by
      rw [mass_advance P _ hbL0, ← List.sum_map_mul_right]
      apply IsNat.list_sum
      intro aL haL
      rw [← List.sum_map_mul_right]
      apply IsNat.list_sum
      intro k _
      split_ifs
      · have e : mass aL.2 / d * (d : ℚ) ^ (s + 1) = mass aL.2 * (d : ℚ) ^ s := by
          rw [pow_succ]; field_simp
        rw [e]
        exact (ih aL haL).1
      · exact ⟨0, by simp⟩
    refine ⟨by rw [mass_compressRow hM]; exact hmass, fun wc hwc => ?_⟩
    rcases (mem_compressRow hwc).2 with h | h
    · obtain ⟨aL, haL, k, wc0, hwc0, -, he⟩ := mem_advRaw P (mem_groupK hbL0 wc h)
      simp only at he
      rw [he]
      have e : wc0.2 / d * (M * (d : ℚ) ^ (s + 1)) = wc0.2 * (M * (d : ℚ) ^ s) := by
        rw [pow_succ]; field_simp
      rw [e]
      exact (ih aL haL).2 wc0 hwc0
    · rw [h]
      have e : mass bL0.2 / M * (M * (d : ℚ) ^ (s + 1)) = mass bL0.2 * (d : ℚ) ^ (s + 1) := by
        field_simp
      rw [e]
      exact hmass

/-- Every output weight times `M d^t` is a natural number. -/
theorem den_sampleK (hd : 0 < d) (s0 : HState V d) (t k : ℕ) (J0 : ℚ) {M : ℕ} (hM : 1 ≤ M)
    {p : Word d t × ℚ} (h : p ∈ (sampleK P s0 t k J0 M).1) : IsNat (p.2 * (M * (d : ℚ) ^ t)) := by
  obtain ⟨-, bL, hbL, hp⟩ := mem_sampleK P h
  exact (den_runRows P hd s0 t k J0 hM t bL hbL).2 p hp

/-- Every weight lies in `(0, 1]`. -/
theorem weight_le_one (hP : PortInj P) (hd : 0 < d) (s0 : HState V d) (t k : ℕ) (J0 : ℚ)
    {M : ℕ} (hM : 1 ≤ M) (s : ℕ) :
    ∀ bL ∈ (runRows P s0 t k J0 M s).1, ∀ wc ∈ bL.2, 0 < wc.2 ∧ wc.2 ≤ 1 := by
  intro bL hbL wc hwc
  have hinv := rowInv_runRows P hP hd s0 t k J0 hM s
  refine ⟨(hinv bL hbL wc hwc).1, ?_⟩
  have h1 : (wc.2 : ℝ) ≤ Lsum bL.2 (fun _ => 1) := by
    unfold Lsum
    simp only [mul_one]
    exact List.single_le_sum (fun x hx => by
      obtain ⟨wc', hwc', rfl⟩ := List.mem_map.mp hx
      exact_mod_cast (hinv bL hbL wc' hwc').1.le) _ (List.mem_map_of_mem hwc)
  have h2 : Lsum bL.2 (fun _ => 1) ≤ Phi (runRows P s0 t k J0 M s).1 (fun _ => 1) := by
    unfold Phi
    exact List.single_le_sum (fun x hx => by
      obtain ⟨bL', hbL', rfl⟩ := List.mem_map.mp hx
      exact Lsum_nonneg (fun wc h => (hinv bL' hbL' wc h).1) fun _ => zero_le_one)
      _ (List.mem_map_of_mem hbL)
  have := mass_runRows_le P hP hd s0 t k J0 hM s
  exact_mod_cast h1.trans (h2.trans this)

/-! ### The Markov product of (3.7) -/

theorem length_mrow_le (S : Finset V) (a : Dart V d) :
    ∀ r, (mrow P S a r).length ≤ Fintype.card V * (d + 1)
  | 0 => by
    have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨a.1⟩
    simp only [mrow, List.length_singleton]
    nlinarith
  | r + 1 => by
    simp only [mrow, mstep, mergeQ, List.length_map]
    rw [← card_dart, ← card_univ]
    exact length_groupK_le_of_keys univ fun p _ => mem_univ _

theorem mrow_den (hd : 0 < d) (S : Finset V) (a : Dart V d) :
    ∀ r, ∀ p ∈ mrow P S a r, IsNat (p.2 * (d : ℚ) ^ r)
  | 0, p, hp => by
    simp only [mrow, List.mem_singleton] at hp
    subst hp
    exact ⟨1, by simp⟩
  | r + 1, p, hp => by
    have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    simp only [mrow, mstep, mergeQ] at hp
    obtain ⟨aL, haL, rfl⟩ := List.mem_map.mp hp
    simp only
    rw [show aL.2.sum = (aL.2.map id).sum by simp, ← List.sum_map_mul_right]
    apply IsNat.list_sum
    intro y hy
    have hmem := mem_groupK haL y hy
    obtain ⟨ex, hex, hy'⟩ := List.mem_flatMap.mp hmem
    obtain ⟨k, -, hk⟩ := List.mem_filterMap.mp hy'
    rcases hc : stepC P S k ex.1 with _ | c
    · rw [hc] at hk; cases hk
    · rw [hc] at hk
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hk
      rw [← hk.2, id]
      have e : ex.2 / d * (d : ℚ) ^ (r + 1) = ex.2 * (d : ℚ) ^ r := by
        rw [pow_succ]; field_simp
      rw [e]
      exact mrow_den hd S a r ex hex

/-- `markovC · d^r` is a natural number. -/
theorem markovC_den (hd : 0 < d) (S : Finset V) (a : Dart V d) (r : ℕ) :
    IsNat (markovC P S a r * (d : ℚ) ^ r) := by
  unfold markovC
  rw [← List.sum_map_mul_right]
  apply IsNat.list_sum
  intro ex hex
  rw [mul_right_comm]
  exact (mrow_den P hd S a r ex hex).mul ⟨2 ^ bcntC P S ex.1, by push_cast; ring⟩

/-- `gramC · J₀ · d^r` is a natural number (the common scale of the reference implementation). -/
theorem gramC_den (hd : 0 < d) (s0 : HState V d) (k : ℕ) {J0 : ℕ} (hJ : 0 < J0)
    (a : Dart V d) (r : ℕ) {s : ℕ} (w w' : Word d s) :
    IsNat (gramC P s0 k J0 a r w w' * J0 * (d : ℚ) ^ r) := by
  have hJ' : (J0 : ℚ) ≠ 0 := by exact_mod_cast hJ.ne'
  unfold gramC
  rcases runC P s0 s w with _ | st
  · exact ⟨0, by simp⟩
  rcases runC P s0 s w' with _ | st'
  · exact ⟨0, by simp⟩
  simp only
  have e : (Bker k (agreeC P s0 w w') : ℚ) / J0 * markovC P (st.S ∩ st'.S) a r * J0 * (d : ℚ) ^ r
      = Bker k (agreeC P s0 w w') * (markovC P (st.S ∩ st'.S) a r * (d : ℚ) ^ r) := by
    field_simp
  rw [e]
  exact (IsNat.natCast _).mul (markovC_den P hd _ a r)

/-- Gram entries are at most one in absolute value (Cauchy–Schwarz). -/
theorem abs_gramC_le_one (hP : PortInj P) (s0 : HState V d) (k : ℕ) {J0 : ℚ} (hJ : 0 < J0)
    (a : Dart V d) (r : ℕ) {s : ℕ} (hsJ : (Bker k (s + 1) : ℝ) * 2 ^ d ≤ J0)
    (w w' : Word d s) : |(gramC P s0 k J0 a r w w' : ℝ)| ≤ 1 := by
  have hJ' : (0 : ℝ) < J0 := by exact_mod_cast hJ
  rw [gramC_eq P hP s0 k hJ a r w w']
  refine (abs_real_inner_le_norm _ _).trans ?_
  have h1 := norm_vec_le P s0 k hJ' a r hsJ w
  have h2 := norm_vec_le P s0 k hJ' a r hsJ w'
  nlinarith [norm_nonneg (vec P s0 k (J0 : ℝ) a r w), norm_nonneg (vec P s0 k (J0 : ℝ) a r w')]

end Sample

end CriticalCounting.Walks.HardCore
