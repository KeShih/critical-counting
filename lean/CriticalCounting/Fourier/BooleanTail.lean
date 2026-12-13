import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

open scoped BigOperators
open Finset

namespace CriticalCounting.Fourier

abbrev Cube (n : ℕ) := Fin n → Bool

def signPair (a b : Bool) : ℝ := if a && b then -1 else 1

def walsh {n : ℕ} (a x : Cube n) : ℝ :=
  ∏ i, signPair (a i) (x i)

theorem walsh_symm {n : ℕ} (a x : Cube n) : walsh a x = walsh x a := by
  unfold walsh
  apply Finset.prod_congr rfl
  intro i _
  simp only [signPair, Bool.and_comm]

private theorem signPair_orth (a b : Bool) :
    (∑ x : Bool, signPair a x * signPair b x) = if a = b then 2 else 0 := by
  cases a <;> cases b <;> norm_num [signPair]

theorem walsh_orth {n : ℕ} (a b : Cube n) :
    (∑ x : Cube n, walsh a x * walsh b x) = if a = b then (2 : ℝ)^n else 0 := by
  classical
  simp only [walsh, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Bool)
    (fun i x => signPair (a i) x * signPair (b i) x)]
  simp only [signPair_orth]
  by_cases h : a = b
  · subst b
    simp
  · rw [if_neg h]
    have hex : ∃ i, a i ≠ b i := by
      by_contra hn
      push Not at hn
      exact h (funext hn)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

noncomputable def walshCoeff {n : ℕ} (f : Cube n → ℝ) (a : Cube n) : ℝ :=
  ((2 : ℝ)^n)⁻¹ * ∑ x, f x * walsh a x

theorem walsh_inversion {n : ℕ} (f : Cube n → ℝ) (x : Cube n) :
    (∑ a, walshCoeff f a * walsh a x) = f x := by
  classical
  have orth (y : Cube n) : (∑ a, walsh a y * walsh a x) =
      if y = x then (2 : ℝ)^n else 0 := by
    simpa only [walsh_symm y, walsh_symm x] using walsh_orth y x
  calc
    _ = ((2 : ℝ)^n)⁻¹ * (∑ a, ∑ y, f y * (walsh a y * walsh a x)) := by
      simp only [walshCoeff, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = ((2 : ℝ)^n)⁻¹ * (f x * (2 : ℝ)^n) := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, orth, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
    _ = f x := by
      rw [mul_left_comm, inv_mul_cancel₀ (by positivity), mul_one]

theorem walsh_parseval {n : ℕ} (f : Cube n → ℝ) :
    (∑ a, (walshCoeff f a)^2) = ((2 : ℝ)^n)⁻¹ * ∑ x, (f x)^2 := by
  classical
  calc
    _ = ((2 : ℝ)^n)⁻¹ * ∑ a, ∑ x, f x * (walshCoeff f a * walsh a x) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [pow_two]
      conv_lhs => rhs; rw [walshCoeff]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, walsh_inversion, pow_two]

/-- Orthogonality for any subset of distinct characters. -/
theorem walsh_synth_energy {n : ℕ} {ι : Type*} (S : Finset ι)
    (g : ι → Cube n) (c : ι → ℝ) (h : ∀ a ∈ S, ∀ b ∈ S, g a = g b → a = b) :
    (∑ y : Cube n, (∑ a ∈ S, c a * walsh (g a) y)^2) =
      (2 : ℝ)^n * ∑ a ∈ S, (c a)^2 := by
  classical
  calc
    _ = ∑ y : Cube n, ∑ a ∈ S, ∑ b ∈ S,
        (c a * c b) * (walsh (g a) y * walsh (g b) y) := by
      apply Finset.sum_congr rfl
      intro y _
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = ∑ a ∈ S, ∑ b ∈ S, (c a * c b) *
        (∑ y : Cube n, walsh (g a) y * walsh (g b) y) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      simp only [walsh_orth]
      rw [Finset.sum_eq_single a]
      · simp
        ring
      · intro b hb hba
        rw [if_neg (fun he => hba (h a ha b hb he).symm), mul_zero]
      · exact fun hn => (hn ha).elim

def onMask {n : ℕ} (M a : Cube n) : Cube n := fun i => M i && a i

def offMask {n : ℕ} (M a : Cube n) : Cube n := fun i => !(M i) && a i

theorem eq_of_masks {n : ℕ} {M a b : Cube n} (h₁ : onMask M a = onMask M b)
    (h₂ : offMask M a = offMask M b) : a = b := by
  funext i
  cases h : M i
  · simpa [offMask, h] using congrFun h₂ i
  · simpa [onMask, h] using congrFun h₁ i

noncomputable def restrictSpectral {n : ℕ} (f : Cube n → ℝ) (M b y : Cube n) : ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a => onMask M a = b),
    walshCoeff f a * walsh (offMask M a) y

/-- For a fixed set of free coordinates, averaging over all fixed signs
kills the cross terms on each restricted Fourier character. The free
coordinates of the random full assignment are ignored by this expression. -/
theorem restricted_energy {n : ℕ} (f : Cube n → ℝ) (M b : Cube n) :
    (∑ y : Cube n, (restrictSpectral f M b y)^2) =
      (2 : ℝ)^n * ∑ a ∈ Finset.univ.filter (fun a => onMask M a = b),
        (walshCoeff f a)^2 := by
  unfold restrictSpectral
  apply walsh_synth_energy
  intro a ha d hd hfix
  exact eq_of_masks ((Finset.mem_filter.mp ha).2.trans
    (Finset.mem_filter.mp hd).2.symm) hfix

def fill {n : ℕ} (M x y : Cube n) : Cube n := fun i => if M i then x i else y i

theorem walsh_fill {n : ℕ} (M a x y : Cube n) :
    walsh a (fill M x y) = walsh (onMask M a) x * walsh (offMask M a) y := by
  unfold walsh
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases h : M i <;> simp [h, fill, signPair, onMask, offMask]

theorem walshCoeff_synth {n : ℕ} {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (g : ι → Cube n) (b : Cube n) :
    walshCoeff (fun x => ∑ a, c a * walsh (g a) x) b =
      ∑ a ∈ Finset.univ.filter (fun a => g a = b), c a := by
  classical
  calc
    _ = ((2 : ℝ)^n)⁻¹ * ∑ a, c a * ∑ x : Cube n, walsh (g a) x * walsh b x := by
      unfold walshCoeff
      simp only [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      simp only [Finset.mul_sum, Finset.sum_filter, walsh_orth]
      apply Finset.sum_congr rfl
      intro a _
      split_ifs with h
      · rw [mul_left_comm, inv_mul_cancel₀ (by positivity), mul_one]
      · simp

/-- The spectral definition equals the Fourier coefficient of the actual
restricted function, viewed on the original cube by ignoring fixed variables. -/
theorem restrictedCoeff_eq {n : ℕ} (f : Cube n → ℝ) (M b y : Cube n) :
    walshCoeff (fun x => f (fill M x y)) b = restrictSpectral f M b y := by
  classical
  have hf : (fun x => f (fill M x y)) =
      fun x => ∑ a, (walshCoeff f a * walsh (offMask M a) y) *
        walsh (onMask M a) x := by
    funext x
    rw [← walsh_inversion f (fill M x y)]
    apply Finset.sum_congr rfl
    intro a _
    rw [walsh_fill]
    ring
  rw [hf, walshCoeff_synth]
  rfl

theorem restrictedCoeff_energy {n : ℕ} (f : Cube n → ℝ) (M b : Cube n) :
    (∑ y : Cube n, (walshCoeff (fun x => f (fill M x y)) b)^2) =
      (2 : ℝ)^n * ∑ a ∈ Finset.univ.filter (fun a => onMask M a = b),
        (walshCoeff f a)^2 := by
  simp only [restrictedCoeff_eq, restricted_energy]

theorem weighted_restricted_energy {n : ℕ} (f : Cube n → ℝ) (M : Cube n)
    (w : Cube n → ℝ) :
    (∑ b, w b * ∑ y : Cube n, (walshCoeff (fun x => f (fill M x y)) b)^2) =
      (2 : ℝ)^n * ∑ a, w (onMask M a) * (walshCoeff f a)^2 := by
  classical
  simp only [restrictedCoeff_energy, Finset.sum_filter]
  simp only [Finset.mul_sum]
  calc
    _ = ∑ a, ∑ b, w b * ((2 : ℝ)^n *
        (if onMask M a = b then (walshCoeff f a)^2 else 0)) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      ring

def degree {n : ℕ} (a : Cube n) : ℕ :=
  (Finset.univ.filter fun i => a i = true).card

def bitFlip {n : ℕ} (i : Fin n) (x : Cube n) : Cube n :=
  fun j => if j = i then !(x j) else x j

def bitFlipEquiv {n : ℕ} (i : Fin n) : Cube n ≃ Cube n where
  toFun := bitFlip i
  invFun := bitFlip i
  left_inv x := by funext j; by_cases h : j = i <;> simp [bitFlip, h]
  right_inv x := by funext j; by_cases h : j = i <;> simp [bitFlip, h]

theorem walsh_bitFlip {n : ℕ} (i : Fin n) (a x : Cube n) (hi : a i = true) :
    walsh a (bitFlip i x) = -walsh a x := by
  have other : (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i,
      signPair (a j) (bitFlip i x j)) =
      ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, signPair (a j) (x j) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [bitFlip, if_neg (Finset.mem_erase.mp hj).1]
  have atI : signPair (a i) (bitFlip i x i) = -signPair (a i) (x i) := by
    cases h : x i <;> norm_num [bitFlip, signPair, hi, h]
  unfold walsh
  rw [← Finset.mul_prod_erase _ (fun j => signPair (a j) (bitFlip i x j))
      (Finset.mem_univ i), atI, other, neg_mul,
    Finset.mul_prod_erase _ (fun j => signPair (a j) (x j)) (Finset.mem_univ i)]

theorem walshCoeff_eq_zero_of_flipInvariant {n : ℕ} (f : Cube n → ℝ)
    (a : Cube n) (i : Fin n) (hi : a i = true)
    (hf : ∀ x, f (bitFlip i x) = f x) : walshCoeff f a = 0 := by
  have e : (∑ x : Cube n, f (bitFlip i x) * walsh a (bitFlip i x)) =
      ∑ x : Cube n, f x * walsh a x :=
    Equiv.sum_comp (bitFlipEquiv i) (fun x => f x * walsh a x)
  simp only [hf, walsh_bitFlip i a _ hi, mul_neg, Finset.sum_neg_distrib] at e
  unfold walshCoeff
  have z : (∑ x : Cube n, f x * walsh a x) = 0 := by linarith
  rw [z, mul_zero]

/-- A cylinder depending on at most D distinct coordinates has degree at most D. -/
theorem walshCoeff_eq_zero_of_supportedOn {n : ℕ} (f : Cube n → ℝ)
    (a : Cube n) (S : Finset (Fin n))
    (hf : ∀ x y : Cube n, (∀ i ∈ S, x i = y i) → f x = f y)
    (hdeg : S.card < degree a) : walshCoeff f a = 0 := by
  have hnot : ¬ (Finset.univ.filter fun i => a i = true) ⊆ S := by
    intro hsub
    exact Nat.not_le_of_lt hdeg (Finset.card_le_card hsub)
  obtain ⟨i, hi, hiS⟩ := Finset.not_subset.mp hnot
  apply walshCoeff_eq_zero_of_flipInvariant f a i (Finset.mem_filter.mp hi).2
  intro x
  apply hf
  intro j hj
  unfold bitFlip
  rw [if_neg (show j ≠ i from fun eq => hiS (eq ▸ hj))]

def maskWeight {n : ℕ} (p : ℝ) (M : Cube n) : ℝ :=
  ∏ i, if M i then p else 1 - p

theorem pow_degree {n : ℕ} (s : ℝ) (a : Cube n) :
    s ^ degree a = ∏ i, if a i then s else 1 := by
  classical
  unfold degree
  rw [← Finset.prod_filter (fun i => a i = true)]
  simp

/-- Exact binomial probability generating function for the retained degree. -/
theorem retained_degree_pgf {n : ℕ} (p s : ℝ) (a : Cube n) :
    (∑ M : Cube n, maskWeight p M * s ^ degree (onMask M a)) =
      (1 + p * (s - 1)) ^ degree a := by
  classical
  simp only [maskWeight, pow_degree, ← Finset.prod_mul_distrib]
  change (∑ M : Cube n, ∏ i, (if M i then p else 1 - p) *
    (if M i && a i then s else 1)) = _
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Bool)
    (fun i b => (if b then p else 1 - p) * (if b && a i then s else 1))]
  apply Finset.prod_congr rfl
  intro i _
  cases h : a i
  · simp
  · simp
    ring

noncomputable def tail {n : ℕ} (f : Cube n → ℝ) (k : ℕ) : ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a => k ≤ degree a), (walshCoeff f a)^2

noncomputable def spectralMoment {n : ℕ} (f : Cube n → ℝ) (s : ℝ) : ℝ :=
  ∑ a, s ^ degree a * (walshCoeff f a)^2

/-- Averaging the restricted spectrum replaces the moment base by the
binomial thinning transform. This direction needs no switching lemma. -/
theorem spectralMoment_restrict {n : ℕ} (f : Cube n → ℝ) (p s : ℝ) :
    (∑ M : Cube n, maskWeight p M *
      (∑ b, s ^ degree b * ∑ y : Cube n, (walshCoeff (fun x => f (fill M x y)) b)^2)) =
        (2 : ℝ)^n * spectralMoment f (1 + p * (s - 1)) := by
  simp only [weighted_restricted_energy, spectralMoment]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [← retained_degree_pgf p s a]
  simp only [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro M _
  ring

theorem tail_le_of_moment {n : ℕ} (f : Cube n → ℝ) (s : ℝ) (hs : 1 ≤ s) (k : ℕ) :
    s ^ k * tail f k ≤ spectralMoment f s := by
  classical
  simp only [tail, spectralMoment, Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro a _
  split_ifs with h
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hs h) (sq_nonneg _)
  · simpa only [mul_zero] using
      (mul_nonneg (pow_nonneg (zero_le_one.trans hs) (degree a)) (sq_nonneg (walshCoeff f a)))

theorem moment_le_of_degree {n : ℕ} (f : Cube n → ℝ) (s : ℝ) (hs : 1 ≤ s)
    (D : ℕ) (hdeg : ∀ a : Cube n, D < degree a → walshCoeff f a = 0)
    (hbound : ∀ x : Cube n, (f x)^2 ≤ 1) :
    spectralMoment f s ≤ s ^ D := by
  classical
  have hN : (0 : ℝ) < (2 : ℝ)^n := by positivity
  have hpar : (∑ a, (walshCoeff f a)^2) ≤ 1 := by
    rw [walsh_parseval]
    calc
      _ ≤ ((2 : ℝ)^n)⁻¹ * ∑ _ : Cube n, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hbound x) (by positivity)
      _ = _ := by
        have card : (Fintype.card (Cube n) : ℝ) = (2 : ℝ)^n := by
          simp [Cube, Fintype.card_pi]
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_one, card, inv_mul_cancel₀ hN.ne']
  calc
    _ ≤ ∑ a, s ^ D * (walshCoeff f a)^2 := by
      apply Finset.sum_le_sum
      intro a _
      by_cases h : D < degree a
      · simp [hdeg a h]
      · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hs (Nat.le_of_not_gt h)) (sq_nonneg _)
    _ = s ^ D * ∑ a, (walshCoeff f a)^2 := by rw [Finset.mul_sum]
    _ ≤ s ^ D := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hpar (pow_nonneg (zero_le_one.trans hs) D)

/-- A dimension-independent moment budget for the restricted functions
gives the required original exponential tail. The sole non-algebraic
input is the restriction moment budget. -/
theorem tail_le_of_restriction_budget {n : ℕ} (f : Cube n → ℝ) (p s C : ℝ)
    (hp : 0 < p) (hs : 1 < s) (k : ℕ)
    (hbudget : (∑ M : Cube n, maskWeight p M *
      (∑ b, s ^ degree b * ∑ y : Cube n, (walshCoeff (fun x => f (fill M x y)) b)^2)) ≤
        (2 : ℝ)^n * C) :
    tail f k ≤ C * Real.exp (-Real.log (1 + p * (s - 1)) * (k : ℝ)) := by
  let t := 1 + p * (s - 1)
  have ht : 1 < t := lt_add_of_pos_right _ (mul_pos hp (sub_pos.mpr hs))
  have ht₀ : 0 < t := zero_lt_one.trans ht
  have hN : (0 : ℝ) < (2 : ℝ)^n := by positivity
  rw [spectralMoment_restrict] at hbudget
  have hm : spectralMoment f t ≤ C := (mul_le_mul_iff_right₀ hN).mp hbudget
  have hpow : t ^ k = Real.exp (Real.log t * (k : ℝ)) := by
    rw [mul_comm (Real.log t), Real.exp_nat_mul, Real.exp_log ht₀]
  change tail f k ≤ C * Real.exp (-Real.log t * (k : ℝ))
  calc
    _ ≤ C / t ^ k := (le_div_iff₀ (pow_pos ht₀ _)).mpr (by
      rw [mul_comm (tail f k)]
      exact (tail_le_of_moment f t ht.le k).trans hm)
    _ = _ := by
      rw [div_eq_mul_inv, hpow, ← Real.exp_neg, neg_mul]

abbrev Literal (n : ℕ) := Fin n × Bool

inductive DecisionTree (n : ℕ) where
  | leaf (value : Bool)
  | query (i : Fin n) (onFalse onTrue : DecisionTree n)

namespace DecisionTree

def depth {n : ℕ} : DecisionTree n → ℕ
  | leaf _ => 0
  | query _ l r => max l.depth r.depth + 1

def eval {n : ℕ} : DecisionTree n → Cube n → ℝ
  | leaf b, _ => if b then 1 else 0
  | query i l r, x => if x i then r.eval x else l.eval x

def acceptPaths {n : ℕ} : DecisionTree n → List (List (Literal n))
  | leaf b => if b then [[]] else []
  | query i l r => (l.acceptPaths.map ((i, false) :: ·)) ++
      r.acceptPaths.map ((i, true) :: ·)

theorem path_le_depth {n : ℕ} (t : DecisionTree n) (p : List (Literal n))
    (h : p ∈ t.acceptPaths) : p.length ≤ t.depth := by
  induction t generalizing p with
  | leaf b =>
    cases b <;> simp [acceptPaths, depth] at h ⊢
    simp [h]
  | query i l r hl hr =>
    simp only [acceptPaths, List.mem_append, List.mem_map] at h
    rcases h with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · exact Nat.succ_le_succ ((hl q hq).trans (le_max_left _ _))
    · exact Nat.succ_le_succ ((hr q hq).trans (le_max_right _ _))

def cylinder {n : ℕ} : List (Literal n) → Cube n → ℝ
  | [], _ => 1
  | (i,b) :: p, x => if x i = b then cylinder p x else 0

theorem eval_eq_paths {n : ℕ} (t : DecisionTree n) (x : Cube n) :
    t.eval x = (t.acceptPaths.map (fun p => cylinder p x)).sum := by
  induction t with
  | leaf b => cases b <;> simp [eval, acceptPaths, cylinder]
  | query i l r hl hr =>
    simp only [eval, acceptPaths, List.map_append, List.sum_append, List.map_map]
    cases h : x i
    · simp [Function.comp_def, cylinder, h, hl]
    · simp [Function.comp_def, cylinder, h, hr]

theorem cylinder_supported {n : ℕ} (p : List (Literal n)) (x y : Cube n)
    (h : ∀ i ∈ (p.map Prod.fst).toFinset, x i = y i) :
    cylinder p x = cylinder p y := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rcases a with ⟨i,b⟩
    simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert] at h
    simp only [cylinder, h i (Or.inl rfl), ih (fun j hj => h j (Or.inr hj))]

private theorem walshCoeff_add {n : ℕ} (f g : Cube n → ℝ) (a : Cube n) :
    walshCoeff (fun x => f x + g x) a = walshCoeff f a + walshCoeff g a := by
  simp only [walshCoeff, add_mul, Finset.sum_add_distrib, mul_add]

private theorem walshCoeff_paths {n : ℕ} (ps : List (List (Literal n))) (a : Cube n) :
    walshCoeff (fun x => (ps.map fun p => cylinder p x).sum) a =
      (ps.map fun p => walshCoeff (cylinder p) a).sum := by
  induction ps with
  | nil => simp [walshCoeff]
  | cons p ps ih => simp only [List.map_cons, List.sum_cons, walshCoeff_add, ih]

/-- A decision tree has Fourier degree at most its depth. -/
theorem coeff_zero_of_depth_lt {n : ℕ} (t : DecisionTree n) (a : Cube n)
    (h : t.depth < degree a) : walshCoeff t.eval a = 0 := by
  have eq : t.eval = fun x => (t.acceptPaths.map (fun p => cylinder p x)).sum :=
    funext (eval_eq_paths t)
  rw [eq, walshCoeff_paths]
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
  apply walshCoeff_eq_zero_of_supportedOn _ _ (p.map Prod.fst).toFinset
  · exact cylinder_supported p
  · exact lt_of_le_of_lt
      ((List.toFinset_card_le _).trans (by simpa using path_le_depth t p hp)) h


theorem eval_sq_le_one {n : ℕ} (t : DecisionTree n) (x : Cube n) :
    (t.eval x)^2 ≤ 1 := by
  induction t with
  | leaf b => cases b <;> norm_num [eval]
  | query i l r hl hr =>
    cases h : x i
    · simpa [eval, h] using hl
    · simpa [eval, h] using hr

end DecisionTree

theorem maskWeight_nonneg {n : ℕ} {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (M : Cube n) :
    0 ≤ maskWeight p M := by
  apply Finset.prod_nonneg
  intro i _
  split_ifs
  · exact h₀
  · exact sub_nonneg.mpr h₁

/-- Once a random restriction has a computing decision tree, only a bound
on its depth moment is needed. There are no assumptions on the choice of
trees or on the CNF structure in this transfer theorem. -/
theorem tail_le_of_treeDepthMoment {n : ℕ} (f : Cube n → ℝ) (p s C : ℝ)
    (hp : 0 < p) (hp₁ : p ≤ 1) (hs : 1 < s) (k : ℕ)
    (t : Cube n → Cube n → DecisionTree n)
    (heval : ∀ M y, (t M y).eval = fun x => f (fill M x y))
    (hdepth : (∑ M : Cube n, maskWeight p M * ∑ y : Cube n, s ^ (t M y).depth)
      ≤ (2 : ℝ)^n * C) :
    tail f k ≤ C * Real.exp (-Real.log (1 + p * (s - 1)) * (k : ℝ)) := by
  apply tail_le_of_restriction_budget f p s C hp hs k
  refine le_trans ?_ hdepth
  apply Finset.sum_le_sum
  intro M _
  apply mul_le_mul_of_nonneg_left _ (maskWeight_nonneg hp.le hp₁ M)
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro y _
  rw [← heval]
  exact moment_le_of_degree (t M y).eval s hs.le (t M y).depth
    (DecisionTree.coeff_zero_of_depth_lt _) (DecisionTree.eval_sq_le_one _)

def indicator {n : ℕ} (formula : List (List (Literal n))) (x : Cube n) : ℝ :=
  if formula.all (fun clause => clause.any fun l => x l.1 == l.2) then 1 else 0

def BooleanTail : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (n : ℕ) (formula : List (List (Literal n))) (k : ℕ),
      (∀ clause ∈ formula, clause.length ≤ 2) →
      tail (indicator formula) k ≤ C * Real.exp (-c * (k : ℝ))

end CriticalCounting.Fourier
