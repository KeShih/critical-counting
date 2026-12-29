import CritFPTAS.CA1V2_P12_Spins
import CritFPTAS.CA1V2_D2
import CritFPTAS.CA1V2_D3
import CritFPTAS.CA1V2_D9
import CritFPTAS.CA1V2_P16_Outer

/-!
# P16 (altAgy). Degree-indexed `D2` source multiplicity and `D9` spin-table bounds

Bounds the initial `D9.spinTable` on all unit spin configurations (using
`P12.UnitSpins` and `P12.Bounded`) by a constant exponential only in the active
transition/side count on the span (independent of span length `l` and horizon `t`),
and proves the local `D2.Source` cardinality bound restricted to any fixed
support set `S : Finset (Fin t)`.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgy
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D2 D3 D9 P12

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

/-! ## Elementary `d`-only bounds for `D2`/`D3` spin factors -/

section SpinTable
variable {d t : ℕ} (hd : 2 ≤ d)

include hd in
lemma p0_le_half : p0 d ≤ 1 / 2 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold p0
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

include hd in
lemma inv_one_sub_p0_le_two : (1 - p0 d)⁻¹ ≤ 2 := by
  have h1 : 1 / 2 ≤ 1 - p0 d := by linarith [p0_le_half hd]
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  linarith

include hd in
lemma qd_ge_half : (1 / 2 : ℝ) ≤ qd d := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold qd
  rw [div_le_div_iff₀ (by norm_num) (by linarith)]
  linarith

include hd in
lemma inv_qd_le_two : (qd d)⁻¹ ≤ 2 := by
  have h1 := qd_ge_half hd
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  linarith

include hd in
lemma pd_le_one : pd d ≤ 1 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold pd
  rw [div_le_one (by linarith)]
  linarith

include hd in
lemma fPiv_abs_le_one {a a' : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (ha' : 0 ≤ a' ∧ a' ≤ 1) :
    |fPiv d a a'| ≤ 1 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have h1 : 0 ≤ 1 / (d : ℝ) * (1 - a) := by
    apply mul_nonneg (by positivity) (by linarith [ha.2])
  have h2 : 1 / (d : ℝ) * (1 - a) ≤ 1 := by
    calc
      1 / (d : ℝ) * (1 - a) ≤ 1 * (1 - a) :=
        mul_le_mul_of_nonneg_right ((div_le_one hd0).mpr (by linarith)) (by linarith [ha.2])
      _ ≤ 1 := by linarith [ha.1]
  unfold fPiv
  rw [abs_le]
  exact ⟨by linarith [ha'.2], by linarith [ha'.1]⟩

include hd in
lemma initialVal_abs_le {a : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (pin : Bool) :
    |D2.initialVal d a pin| ≤ if pin then 2 else 1 := by
  cases pin with
  | false => simp [D2.initialVal]
  | true =>
    simp only [D2.initialVal, if_true]
    have hp0 : 0 ≤ p0 d := (p0_pos d).le
    have hp1 : p0 d ≤ 1 := (p0_le_half hd).trans (by norm_num)
    have hden : 0 < 1 - p0 d := by linarith [p0_le_half hd]
    rw [abs_div, abs_of_pos hden, div_eq_mul_inv]
    have hnum : |p0 d - a| ≤ 1 := abs_le.mpr ⟨by linarith [ha.2], by linarith [ha.1]⟩
    exact (mul_le_mul hnum (inv_one_sub_p0_le_two hd) (inv_nonneg.mpr hden.le) zero_le_one).trans
      (by norm_num)

include hd in
lemma armVal_abs_le {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (k j : ℕ) :
    |D2.armVal d a k j| ≤ 1 := by
  have hp0 : 0 ≤ p0 d := (p0_pos d).le
  have hp1 : p0 d ≤ 1 := (p0_le_half hd).trans (by norm_num)
  match j with
  | 0 => simp [D2.armVal]
  | 1 =>
    simp only [D2.armVal, abs_of_nonneg hp0]
    exact hp1
  | r + 2 =>
    simp only [D2.armVal]
    split
    · rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg (by unfold pd; positivity : 0 ≤ pd d)]
      have hpow : pd d ^ (k - r) ≤ 1 := pow_le_one₀ (by unfold pd; positivity) (pd_le_one hd)
      have hdiff : |a r - p0 d| ≤ 1 :=
        abs_le.mpr ⟨by linarith [(ha r).1], by linarith [(ha r).2]⟩
      exact mul_le_one₀ hpow (abs_nonneg _) hdiff
    · simp

include hd in
lemma armWeight_abs_le (s : Source d t) (ys : List (ℕ × FM))
    {σ : D3.Spins d} (hσ : P12.UnitSpins σ) (k : Fin t) :
    |D3.armWeight s ys σ k| ≤ if s.transition k = none then 1 else 2 := by
  have hqd : 0 < qd d := by linarith [qd_ge_half hd]
  unfold D3.armWeight
  split
  · cases hs : s.transition k with
    | none => simp
    | some j =>
      simp only [reduceCtorEq, if_false]
      split
      · rw [abs_div, abs_of_pos hqd, div_eq_mul_inv]
        exact (mul_le_mul (armVal_abs_le hd hσ.1 k.val j) (inv_qd_le_two hd)
          (inv_nonneg.mpr hqd.le) zero_le_one).trans (by norm_num)
      · norm_num
  · cases hs : s.transition k with
    | none => simp [D2.transitionVal]
    | some j =>
      simp only [D2.transitionVal, reduceCtorEq, if_false]
      split
      · rw [abs_div, abs_mul, abs_of_pos hqd, div_eq_mul_inv]
        have hm : |D2.armVal d σ.a k.val j| * |fPiv d (σ.a k.val) (σ.a (k.val + 1))| ≤ 1 :=
          mul_le_one₀ (armVal_abs_le hd hσ.1 k.val j) (abs_nonneg _)
            (fPiv_abs_le_one hd (hσ.1 k.val) (hσ.1 (k.val + 1)))
        exact (mul_le_mul hm (inv_qd_le_two hd) (inv_nonneg.mpr hqd.le) zero_le_one).trans
          (by norm_num)
      · norm_num

include hd in
lemma sideScalar_abs_le (c : D2.SideChoice) : |D3.sideScalar d c| ≤ 4 := by
  have hp0 : 0 ≤ p0 d := (p0_pos d).le
  have hp1 : p0 d ≤ 1 := (p0_le_half hd).trans (by norm_num)
  have hden : 0 < 1 - p0 d := by linarith [p0_le_half hd]
  have hqd : 0 < qd d := by linarith [qd_ge_half hd]
  unfold D3.sideScalar
  rw [abs_div, abs_mul, abs_of_pos hqd, div_eq_mul_inv]
  have h1 : |if c.1 then p0 d else 1| ≤ 1 := by
    cases c.1 <;> simp [abs_of_nonneg hp0, hp1]
  have h2 : |if c.2.isSome then (1 - p0 d)⁻¹ else 1| ≤ 2 := by
    cases c.2.isSome with
    | false => norm_num
    | true =>
      rw [if_pos rfl, abs_of_pos (inv_pos.mpr hden)]
      exact inv_one_sub_p0_le_two hd
  have h12 : |if c.1 then p0 d else 1| * |if c.2.isSome then (1 - p0 d)⁻¹ else 1| ≤ 2 :=
    (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans (by norm_num)
  exact (mul_le_mul h12 (inv_qd_le_two hd) (inv_nonneg.mpr hqd.le) (by norm_num)).trans
    (by norm_num)

include hd in
lemma sideVal_abs_le {a z : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hz : 0 ≤ z ∧ z ≤ 1)
    (c : D2.SideChoice) :
    |D2.sideVal d a z c| ≤ if D2.selected c then 4 else 1 := by
  by_cases hs : D2.selected c = true
  · rw [if_pos hs]
    unfold D2.sideVal
    rw [if_pos hs]
    have heq : (if c.1 then p0 d else 1) * (if c.2.isSome then (1 - p0 d)⁻¹ else 1) *
        (yInc d a z / qd d) = D3.sideScalar d c * yInc d a z := by
      unfold D3.sideScalar
      ring
    rw [heq, abs_mul]
    exact (mul_le_mul (sideScalar_abs_le hd c) (P12.y_le hd ha hz)
      (abs_nonneg _) (by norm_num)).trans (by norm_num)
  · rw [if_neg hs]
    unfold D2.sideVal
    rw [if_neg hs, abs_one]

def spanTransCount (s : Source d t) (z : D4.Span) : ℕ :=
  (univ.filter fun k : Fin t => k.val ∈ Icc z.1 z.2 ∧ s.transition k ≠ none).card

def spanSideCount (s : Source d t) (z : D4.Span) : ℕ :=
  ∑ k ∈ univ.filter (fun k : Fin t => k.val ∈ Icc z.1 z.2), (D2.labels (D2.row s k)).card

def spanKeptCount (t : ℕ) (z : D4.Span) (xs : List (Side d)) : ℕ :=
  ∑ k ∈ univ.filter (fun k : Fin t => k.val ∈ Icc z.1 z.2),
    (univ.filter fun j : Fin (d - 1) => (⟨k.val, j⟩ : Side d) ∈ xs).card

include hd in
lemma sideProduct_abs_le (s : Source d t) (xs : List (Side d))
    {σ : D3.Spins d} (hσ : P12.UnitSpins σ) (k : Fin t) :
    |D9.sideProduct s xs σ k| ≤
      (4 : ℝ) ^ ((D2.labels (D2.row s k)).card +
        (univ.filter fun j : Fin (d - 1) => (⟨k.val, j⟩ : Side d) ∈ xs).card) := by
  unfold D9.sideProduct
  rw [Finset.abs_prod]
  let A := D2.labels (D2.row s k)
  let B := univ.filter fun j : Fin (d - 1) => (⟨k.val, j⟩ : Side d) ∈ xs
  have hterm : ∀ j : Fin (d - 1),
      |if (⟨k.val, j⟩ : Side d) ∈ xs then D3.sideScalar d (D2.row s k j)
       else D2.sideVal d (σ.a k.val) (σ.z k.val j) (D2.row s k j)| ≤
      (if j ∈ A then (4 : ℝ) else 1) * (if j ∈ B then (4 : ℝ) else 1) := by
    intro j
    by_cases hB : (⟨k.val, j⟩ : Side d) ∈ xs
    · have hjB : j ∈ B := mem_filter.mpr ⟨mem_univ _, hB⟩
      rw [if_pos hB, if_pos hjB]
      have hA1 : 1 ≤ if j ∈ A then (4 : ℝ) else 1 := by split <;> norm_num
      exact (sideScalar_abs_le hd _).trans (le_mul_of_one_le_left (by norm_num) hA1)
    · have hjB : j ∉ B := fun h => hB (mem_filter.mp h).2
      rw [if_neg hB, if_neg hjB, mul_one]
      have hsel : D2.selected (D2.row s k j) = true ↔ j ∈ A := by
        simp [A, D2.labels]
      by_cases hA : j ∈ A
      · rw [if_pos hA]
        simpa [hsel.mpr hA] using sideVal_abs_le hd (hσ.1 k.val) (hσ.2 k.val j) (D2.row s k j)
      · rw [if_neg hA]
        have hn : ¬ D2.selected (D2.row s k j) = true := mt hsel.mp hA
        simpa [hn] using sideVal_abs_le hd (hσ.1 k.val) (hσ.2 k.val j) (D2.row s k j)
  refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => hterm j)).trans ?_
  rw [prod_mul_distrib, prod_ite, prod_const_one, mul_one, prod_const,
    prod_ite, prod_const_one, mul_one, prod_const, pow_add]
  have h1 : (univ.filter (· ∈ A)).card = A.card := by simp
  have h2 : (univ.filter (· ∈ B)).card = B.card := by simp
  rw [h1, h2]

include hd in
/-- Degree-indexed bound on `D9.spinTable` over all unit spin configurations:
depends only on the number of active transitions, active sides, and kept sides
inside `z`, with zero dependence on the span length `z.2 - z.1` or `t`. -/
theorem spinTable_bounded (s : Source d t) (z : D4.Span)
    (xs : List (Side d)) (ys : List (ℕ × FM)) :
    P12.Bounded (D9.spinTable s z xs ys)
      ((if z.1 = 0 ∧ s.initial then 2 else 1) *
        2 ^ spanTransCount s z *
        4 ^ (spanSideCount s z + spanKeptCount t z xs)) := by
  intro σ hσ
  unfold D9.spinTable
  rw [abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod]
  have hinit : |if z.1 = 0 then D2.initialVal d (σ.a 0) s.initial else 1| ≤
      if z.1 = 0 ∧ s.initial then 2 else 1 := by
    by_cases hz0 : z.1 = 0
    · rw [if_pos hz0]
      simpa [hz0] using initialVal_abs_le hd (hσ.1 0) s.initial
    · simp [hz0]
  have harm : ∏ k ∈ univ.filter (fun k : Fin t => k.val ∈ Icc z.1 z.2),
      |D3.armWeight s ys σ k| ≤ (2 : ℝ) ^ spanTransCount s z := by
    calc
      ∏ k ∈ univ.filter (fun k : Fin t => k.val ∈ Icc z.1 z.2), |D3.armWeight s ys σ k|
        ≤ ∏ k ∈ univ.filter (fun k : Fin t => k.val ∈ Icc z.1 z.2),
            (if s.transition k = none then (1 : ℝ) else 2) :=
          prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun k _ => armWeight_abs_le hd s ys hσ k)
      _ = (2 : ℝ) ^ spanTransCount s z := by
          rw [prod_ite, prod_const_one, one_mul, prod_const]
          congr 1
          unfold spanTransCount
          congr 1
          ext k
          simp
  have hside : ∏ k ∈ univ.filter (fun k : Fin t => k.val ∈ Icc z.1 z.2),
      |D9.sideProduct s xs σ k| ≤ (4 : ℝ) ^ (spanSideCount s z + spanKeptCount t z xs) := by
    calc
      ∏ k ∈ univ.filter (fun k : Fin t => k.val ∈ Icc z.1 z.2), |D9.sideProduct s xs σ k|
        ≤ ∏ k ∈ univ.filter (fun k : Fin t => k.val ∈ Icc z.1 z.2),
            (4 : ℝ) ^ ((D2.labels (D2.row s k)).card +
              (univ.filter fun j : Fin (d - 1) => (⟨k.val, j⟩ : Side d) ∈ xs).card) :=
          prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun k _ => sideProduct_abs_le hd s xs hσ k)
      _ = (4 : ℝ) ^ (spanSideCount s z + spanKeptCount t z xs) := by
          rw [Finset.prod_pow_eq_pow_sum, sum_add_distrib]
          rfl
  exact mul_le_mul (mul_le_mul hinit harm (prod_nonneg fun _ _ => abs_nonneg _)
    (by split <;> norm_num)) hside (prod_nonneg fun _ _ => abs_nonneg _)
    (mul_nonneg (by split <;> norm_num) (by positivity))

end SpinTable

/-! ## Local `D2.Source` cardinality at fixed support (independent of `t`) -/

section SourceMultiplicity
variable {d t : ℕ}

/-- Every `s ∈ D2.sources d t` comes from canonical `(pin, f, e, v, C)`. -/
lemma mem_sources_iff {s : Source d t} :
    s ∈ D2.sources d t ↔
      ∃ (pin : Bool) (f : D2.Transitions t) (e : Fin t → D2.Ends)
        (v : D2.Sides d t) (C : Finset (Fin t)),
        f ∈ D2.transitions t ∧
        (∀ k, e k ∈ D2.endOpts (f k)) ∧
        C ⊆ D2.priorityTimes v ∧
        s = D2.source pin f e v C := by
  classical
  simp only [D2.sources, D2.endTables, D2.sideTables, D2.tables, D2.centers, D2.ordered,
    List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false,
    Finset.mem_sort, Fintype.mem_piFinset, Finset.mem_univ, true_and, Finset.mem_powerset]
  constructor
  · rintro ⟨pin, _, f, hf, e, he, v, C, hC, rfl⟩
    exact ⟨pin, f, e, v, C, hf, he, hC, rfl⟩
  · rintro ⟨pin, f, e, v, C, hf, he, hC, rfl⟩
    exact ⟨pin, by cases pin <;> simp, f, hf, e, he, v, C, hC, rfl⟩

lemma long_start_lt {f : D2.Transitions t} (hf : f ∈ D2.transitions t)
    {k : Fin t} {r : ℕ} (hfk : f k = some (r + 2)) : r < k.val := by
  have hsel : f k ∈ D2.selOpts k :=
    Fintype.mem_piFinset.mp (mem_filter.mp hf).1 k
  unfold D2.selOpts at hsel
  split at hsel
  · rw [hfk] at hsel
    rcases mem_insert.mp hsel with h0 | h1
    · cases h0
    · obtain ⟨a, ha, heq⟩ := mem_image.mp h1
      have : a = r + 2 := Option.some.inj heq
      rw [mem_range] at ha
      omega
  · rw [hfk] at hsel
    cases mem_singleton.mp hsel

lemma armSites_sub_support (R : ℕ) (s : Source d t) (k : Fin t) :
    D2.armSites k.val (s.transition k) ⊆ D2.support R s := by
  intro a ha
  apply mem_union_left
  apply mem_union_right
  exact mem_biUnion.mpr ⟨k, mem_univ _, ha⟩

lemma self_mem_support_of_transition {R : ℕ} {s : Source d t}
    (hs : s ∈ D2.sources d t) {k : Fin t} (hk : s.transition k ≠ none) :
    k.val ∈ D2.support R s := by
  obtain ⟨pin, f, e, v, C, hf, _, _, rfl⟩ := mem_sources_iff.mp hs
  apply armSites_sub_support R (D2.source pin f e v C) k
  cases hfk : f k with
  | none => exact (hk hfk).elim
  | some j =>
    cases j with
    | zero => simp [D2.source, hfk, D2.armSites]
    | succ j =>
      cases j with
      | zero => simp [D2.source, hfk, D2.armSites]
      | succ r =>
        simp only [D2.source, hfk, D2.armSites]
        exact mem_Icc.mpr ⟨(long_start_lt hf hfk).le, le_rfl⟩

lemma self_mem_support_of_labels (R : ℕ) (s : Source d t) {k : Fin t}
    (hk : (D2.labels (D2.row s k)).Nonempty) :
    k.val ∈ D2.support R s := by
  apply mem_union_right
  exact mem_biUnion.mpr ⟨k, mem_univ _, by simp [hk]⟩

/-- Local code of a transition on `S : Finset (Fin t)`:
the first component classifies `f k` (`0=none, 1=some 0, 2=some 1, 3=long`),
and the second marks whether `k` is the left start `r` of some long arm. -/
private def transCode (f : D2.Transitions t) (k : Fin t) : Fin 4 × Bool :=
  let kind : Fin 4 := match f k with
    | none => 0
    | some 0 => 1
    | some 1 => 2
    | some (_ + 2) => 3
  let isStart : Bool := decide (∃ j : Fin t, f j = some (k.val + 2))
  (kind, isStart)

private lemma long_unique_start {f : D2.Transitions t} (hf : f ∈ D2.transitions t)
    {k : Fin t} {r : ℕ} (hfk : f k = some (r + 2)) :
    ∀ j : Fin t, ∀ r' : ℕ, f j = some (r' + 2) → r' < k.val → r' ≤ r := by
  intro j r' hfj hr'
  have hlc : D2.LongCompat f := (mem_filter.mp hf).2
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · have hlt := hlc j k hjk (by simp [D2.isLong, hfj]) (by simp [D2.isLong, hfk])
    rw [hfk] at hlt
    have hr'j : r' < j.val := long_start_lt hf hfj
    dsimp only [Option.getD] at hlt
    omega
  · rw [hfk] at hfj
    have := Option.some.inj hfj
    omega
  · have hlt := hlc k j hkj (by simp [D2.isLong, hfk]) (by simp [D2.isLong, hfj])
    rw [hfj] at hlt
    dsimp only [Option.getD] at hlt
    omega

private lemma transCode_inj (S : Finset (Fin t)) :
    Set.InjOn (fun f : D2.Transitions t => fun k : S => transCode f k.1)
      {f | f ∈ D2.transitions t ∧ ∀ k : Fin t,
        (f k ≠ none → k ∈ S) ∧
        (∀ r, f k = some (r + 2) → ∃ h : r < t, (⟨r, h⟩ : Fin t) ∈ S)} := by
  intro f ⟨hf, hSf⟩ g ⟨hg, hSg⟩ heq
  have hcode : ∀ k : Fin t, transCode f k = transCode g k := by
    intro k
    by_cases hk : k ∈ S
    · exact congrFun heq ⟨k, hk⟩
    · have hfn : f k = none := by_contra fun h => hk ((hSf k).1 h)
      have hgn : g k = none := by_contra fun h => hk ((hSg k).1 h)
      have hfs : ¬ ∃ j : Fin t, f j = some (k.val + 2) := by
        rintro ⟨j, hj⟩
        obtain ⟨_, hmem⟩ := (hSf j).2 k.val hj
        exact hk hmem
      have hgs : ¬ ∃ j : Fin t, g j = some (k.val + 2) := by
        rintro ⟨j, hj⟩
        obtain ⟨_, hmem⟩ := (hSg j).2 k.val hj
        exact hk hmem
      simp [transCode, hfn, hgn, hfs, hgs]
  funext k
  have hck := hcode k
  cases hfk : f k with
  | none =>
    cases hgk : g k with
    | none => rfl
    | some j => cases j with
      | zero => simp [transCode, hfk, hgk] at hck
      | succ j => cases j <;> simp [transCode, hfk, hgk] at hck
  | some j =>
    cases j with
    | zero =>
      cases hgk : g k with
      | none => simp [transCode, hfk, hgk] at hck
      | some j' => cases j' with
        | zero => rfl
        | succ j' => cases j' <;> simp [transCode, hfk, hgk] at hck
    | succ j =>
      cases j with
      | zero =>
        cases hgk : g k with
        | none => simp [transCode, hfk, hgk] at hck
        | some j' => cases j' with
          | zero => simp [transCode, hfk, hgk] at hck
          | succ j' => cases j' with
            | zero => rfl
            | succ _ => simp [transCode, hfk, hgk] at hck
      | succ r =>
        cases hgk : g k with
        | none => simp [transCode, hfk, hgk] at hck
        | some j' => cases j' with
          | zero => simp [transCode, hfk, hgk] at hck
          | succ j' => cases j' with
            | zero => simp [transCode, hfk, hgk] at hck
            | succ r' =>
              have hr_lt : r < k.val := long_start_lt hf hfk
              have hr'_lt : r' < k.val := long_start_lt hg hgk
              have hrf : (transCode f ⟨r, lt_trans hr_lt k.isLt⟩).2 = true := by
                simp only [transCode, decide_eq_true_eq]
                exact ⟨k, hfk⟩
              have hrg : (transCode g ⟨r, lt_trans hr_lt k.isLt⟩).2 = true := by
                rw [← hcode ⟨r, lt_trans hr_lt k.isLt⟩]; exact hrf
              simp only [transCode, decide_eq_true_eq] at hrg
              obtain ⟨j₁, hj₁⟩ := hrg
              have hle1 : r ≤ r' := long_unique_start hg hgk j₁ r hj₁ hr_lt
              have hr'g : (transCode g ⟨r', lt_trans hr'_lt k.isLt⟩).2 = true := by
                simp only [transCode, decide_eq_true_eq]
                exact ⟨k, hgk⟩
              have hr'f : (transCode f ⟨r', lt_trans hr'_lt k.isLt⟩).2 = true := by
                rw [hcode ⟨r', lt_trans hr'_lt k.isLt⟩]; exact hr'g
              simp only [transCode, decide_eq_true_eq] at hr'f
              obtain ⟨j₂, hj₂⟩ := hr'f
              have hle2 : r' ≤ r := long_unique_start hf hfk j₂ r' hj₂ hr'_lt
              have : r = r' := le_antisymm hle1 hle2
              rw [this]

/-- Local encoding of a source `s ∈ D2.sources d t` whose `D2.support R s ⊆ U`:
records `initial` plus, at each `k` with `k.val ∈ U`, its transition code,
endpoint flags, side row, and centering bit. -/
private abbrev LocalCode (d t : ℕ) (S : Finset (Fin t)) :=
  Bool × (S → (Fin 4 × Bool) × D2.Ends × D2.Row d × Bool)

open Classical in
/-- **Horizon-independent source multiplicity**: the number of `s ∈ D2.sources d t`
whose support `D2.support R s` is contained in `U` is at most
`2 * (64 * 6 ^ (d - 1)) ^ |{k : Fin t | k.val ∈ U}|`, purely exponential in `|U|`
with zero dependence on `t` or `R`. -/
theorem sources_supported_card_le (R : ℕ) (U : Finset ℕ) :
    let S : Finset (Fin t) := univ.filter fun k => k.val ∈ U
    ((D2.sources d t).toFinset.filter fun s => D2.support R s ⊆ U).card ≤
      2 * (64 * 6 ^ (d - 1)) ^ S.card := by
  classical
  dsimp only
  let S : Finset (Fin t) := univ.filter fun k => k.val ∈ U
  let F := (D2.sources d t).toFinset.filter fun s => D2.support R s ⊆ U
  let enc : Source d t → LocalCode d t S := fun s =>
    (s.initial, fun k =>
      (transCode s.transition k.1,
        (decide ((s.branch k.1)[0]?.getD 0 = 1), decide ((s.branch k.1)[1]?.getD 0 = 1)),
        D2.row s k.1,
        decide (k.1 ∈ s.centered)))
  have hinj : Set.InjOn enc (F : Set (Source d t)) := by
    intro s₁ hs₁ s₂ hs₂ hEq
    have hs₁' := mem_filter.mp hs₁
    have hs₂' := mem_filter.mp hs₂
    obtain ⟨pin₁, f₁, e₁, v₁, C₁, hf₁, he₁, hC₁, rfl⟩ :=
      mem_sources_iff.mp (List.mem_toFinset.mp hs₁'.1)
    obtain ⟨pin₂, f₂, e₂, v₂, C₂, hf₂, he₂, hC₂, rfl⟩ :=
      mem_sources_iff.mp (List.mem_toFinset.mp hs₂'.1)
    have hpin : pin₁ = pin₂ := congrArg Prod.fst hEq
    have hrest := congrArg Prod.snd hEq
    -- Use `transCode_inj` to equate `f₁ = f₂`.
    have hf_eq : f₁ = f₂ := by
      refine transCode_inj S ?_ ?_ (funext fun k => congrArg Prod.fst (congrFun hrest k))
      · refine ⟨hf₁, fun k => ⟨fun hne => mem_filter.mpr ⟨mem_univ _, hs₁'.2
          (self_mem_support_of_transition (List.mem_toFinset.mp hs₁'.1) hne)⟩, fun r hfk => ?_⟩⟩
        have hrlt : r < t := lt_trans (long_start_lt hf₁ hfk) k.isLt
        exact ⟨hrlt, mem_filter.mpr ⟨mem_univ _, hs₁'.2 (armSites_sub_support R _ k
          (by simp [D2.source, hfk, D2.armSites, (long_start_lt hf₁ hfk).le]))⟩⟩
      · refine ⟨hf₂, fun k => ⟨fun hne => mem_filter.mpr ⟨mem_univ _, hs₂'.2
          (self_mem_support_of_transition (List.mem_toFinset.mp hs₂'.1) hne)⟩, fun r hfk => ?_⟩⟩
        have hrlt : r < t := lt_trans (long_start_lt hf₂ hfk) k.isLt
        exact ⟨hrlt, mem_filter.mpr ⟨mem_univ _, hs₂'.2 (armSites_sub_support R _ k
          (by simp [D2.source, hfk, D2.armSites, (long_start_lt hf₂ hfk).le]))⟩⟩
    have he_eq : e₁ = e₂ := by
      funext k
      by_cases hk : k ∈ S
      · have h2 := congrArg (fun x => x.2.1) (congrFun hrest ⟨k, hk⟩)
        dsimp only [enc] at h2
        simp only [D2.source, D2.branch, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some] at h2
        rcases he1k : e₁ k with ⟨a₁, b₁⟩
        rcases he2k : e₂ k with ⟨a₂, b₂⟩
        simp only [he1k, he2k] at h2
        cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> simp_all
      · have hfn₁ : f₁ k = none := by_contra fun h => hk (mem_filter.mpr ⟨mem_univ _, hs₁'.2
          (self_mem_support_of_transition (List.mem_toFinset.mp hs₁'.1) h)⟩)
        have hfn₂ : f₂ k = none := by rw [← hf_eq]; exact hfn₁
        have h1 := he₁ k; rw [hfn₁] at h1
        have h2 := he₂ k; rw [hfn₂] at h2
        simp only [D2.endOpts, mem_singleton] at h1 h2
        rw [h1, h2]
    have hv_eq : v₁ = v₂ := by
      funext k
      by_cases hk : k ∈ S
      · have h3 := congrArg (fun x => x.2.2.1) (congrFun hrest ⟨k, hk⟩)
        simpa only [enc, D2.row_source] using h3
      · have hno (pin : Bool) (f : D2.Transitions t) (e : Fin t → D2.Ends) (v : D2.Sides d t)
            (C : Finset (Fin t)) (hU : D2.support R (D2.source pin f e v C) ⊆ U) :
            v k = fun _ => (false, none) := by
          funext j
          by_contra hne
          have hsel : D2.selected (v k j) = true := by
            rcases hvk : v k j with ⟨b, o⟩
            cases b <;> cases o <;> simp_all [D2.selected]
          have hlab : (D2.labels (D2.row (D2.source pin f e v C) k)).Nonempty :=
            ⟨j, mem_filter.mpr ⟨mem_univ _, by simpa [D2.row_source] using hsel⟩⟩
          exact hk (mem_filter.mpr ⟨mem_univ _, hU (self_mem_support_of_labels R _ hlab)⟩)
        rw [hno pin₁ f₁ e₁ v₁ C₁ hs₁'.2, hno pin₂ f₂ e₂ v₂ C₂ hs₂'.2]
    have hC_eq : C₁ = C₂ := by
      ext k
      by_cases hk : k ∈ S
      · have h4 := congrArg (fun x => x.2.2.2) (congrFun hrest ⟨k, hk⟩)
        exact decide_eq_decide.mp (by simpa only [enc, D2.source] using h4)
      · have hnot (v : D2.Sides d t) (C : Finset (Fin t)) (hC : C ⊆ D2.priorityTimes v)
            (hU : D2.support R (D2.source pin₁ f₁ e₁ v C) ⊆ U) (hv : v = v₁) : k ∉ C := by
          intro hkC
          have hp := mem_filter.mp (hC hkC)
          obtain ⟨j, hj⟩ := hp.2
          have hlab : (D2.labels (D2.row (D2.source pin₁ f₁ e₁ v C) k)).Nonempty :=
            ⟨j, mem_filter.mpr ⟨mem_univ _, by simp [D2.row_source, D2.selected, hj]⟩⟩
          exact hk (mem_filter.mpr ⟨mem_univ _, hU (self_mem_support_of_labels R _ hlab)⟩)
        have hnot₁ : k ∉ C₁ := hnot v₁ C₁ hC₁ hs₁'.2 rfl
        have hnot₂ : k ∉ C₂ := by
          intro hkC
          have hp := mem_filter.mp (hC₂ hkC)
          obtain ⟨j, hj⟩ := hp.2
          have hlab : (D2.labels (D2.row (D2.source pin₂ f₂ e₂ v₂ C₂) k)).Nonempty :=
            ⟨j, mem_filter.mpr ⟨mem_univ _, by simp [D2.row_source, D2.selected, hj]⟩⟩
          exact hk (mem_filter.mpr ⟨mem_univ _, hs₂'.2 (self_mem_support_of_labels R _ hlab)⟩)
        exact iff_of_false hnot₁ hnot₂
    subst hpin hf_eq he_eq hv_eq hC_eq
    rfl
  calc
    F.card = (F.image enc).card := (card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (LocalCode d t S) := card_le_univ _
    _ = 2 * (64 * 6 ^ (d - 1)) ^ S.card := by
        simp only [LocalCode, D2.Ends, D2.Row, D2.SideChoice, Fintype.card_prod,
          Fintype.card_pi, Fintype.card_bool, Fintype.card_fin, Fintype.card_option,
          Finset.prod_const]
        norm_num
        ring

end SourceMultiplicity

end CritFPTAS.CA1V2J.P16.altAgy
end
