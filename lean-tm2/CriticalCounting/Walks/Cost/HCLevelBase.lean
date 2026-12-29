import CriticalCounting.Walks.Cost.HCDriver
import CriticalCounting.Walks.SolveCost

/-!
# Walks/Cost/HCLevelBase: generic size bounds for sums and for the exact solves

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.3
"Arithmetic":

> All calculations can use rationals. … Clearing denominators and bounding minors gives
> polynomial bit length in the listed sizes for all solves.

Two generic tools for the level step of the hard-core algorithm (`HCLevel*.lean`):

* **Sums by clearing denominators** (`sumSz`, `sizeQ_drop_sum_le`, `sumL_time_sz`,
  `sumF_time_sz`): `≤ Nb` rationals of bit size `≤ S` all lie on the grid of the product `D` of
  their denominators (`size D ≤ Nb·S + 1`), so every partial (suffix) sum has bit size
  `≤ sumSz Nb S = 2·Nb·S + S + size Nb + 4`.  This is cruder than a hand-made common grid but
  needs no knowledge of where the summands come from; it is used for every sum of the level step.
* **The exact solve** of HC-solve (`Walks/SolveCost.lean`, `Walks/SolveBits.lean`), with the
  dimension bounded by `Nb` and the input entry sizes by `s`:
  `solveM_time_nb` (time `≤ tSolve Nb s`, from `solveM_time_input`), and `solve_grid` (the
  output of one solve has **one** common denominator `0 < D ≤ solDen Nb s` and numerators
  bounded by `solDen Nb s`; from `LevelOf.den_solve` with `levelOf_self` and the clearing of
  `scaled_denProd`), with `solDen Nb s = Nb!·(2^{s + Nb((Nb+1)s+1) + 1})^{Nb}` (`minorBound`).

## Deviations

* `solve_grid` clears the input by the product of all its denominators (HC-solve's
  `scaled_denProd`) instead of the paper's "clearing denominators" of the specific fit system;
  both give polynomial bit length.
-/

namespace CriticalCounting.Walks.Cost

open CriticalCounting CriticalCounting.Ising.Cost TimeM Finset

/-! ## Sums of rationals of bounded size -/

/-- A rational lies on the grid of any multiple of its denominator. -/
theorem onGrid_of_den_dvd {x : ℚ} {D : ℕ} (hD : x.den ∣ D) : OnGrid D x.num.natAbs x := by
  obtain ⟨c, rfl⟩ := hD
  refine ⟨x.num * c, ?_, ?_⟩
  · push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  · have h1 : |x| * x.den = |(x.num : ℚ)| := by
      rw [← Rat.mul_den_eq_num x, abs_mul, abs_of_pos (by exact_mod_cast x.den_pos : (0:ℚ) < x.den)]
    have h2 : (1 : ℚ) ≤ x.den := by exact_mod_cast x.den_pos
    have h3 : |x| ≤ |x| * x.den := le_mul_of_one_le_right (abs_nonneg _) h2
    rw [h1] at h3
    simpa [Nat.cast_natAbs] using h3

theorem natAbs_num_lt_two_pow {x : ℚ} {S : ℕ} (h : sizeQ x ≤ S) : x.num.natAbs < 2 ^ S :=
  (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by norm_num)
    ((Nat.le_add_right _ _).trans h))

theorem size_den_le {x : ℚ} {S : ℕ} (h : sizeQ x ≤ S) : Nat.size x.den ≤ S :=
  (Nat.le_add_left _ _).trans h

theorem size_list_prod_le (l : List ℕ) : Nat.size l.prod ≤ (l.map Nat.size).sum + 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons, List.map_cons, List.sum_cons]
    have := size_mul_le a l.prod
    omega

/-- The size bound of a sum of `≤ Nb` rationals of size `≤ S`. -/
def sumSz (Nb S : ℕ) : ℕ := 2 * (Nb * S) + S + Nat.size Nb + 4

theorem le_sumSz (Nb S : ℕ) : S ≤ sumSz Nb S := by unfold sumSz; omega

theorem sumSz_mono {Nb Nb' S S' : ℕ} (hN : Nb ≤ Nb') (hS : S ≤ S') : sumSz Nb S ≤ sumSz Nb' S' := by
  unfold sumSz
  have := size_mono hN
  have := Nat.mul_le_mul hN hS
  omega

/-- **Clearing denominators**: every suffix sum of `≤ Nb` rationals of size `≤ S` has size
`≤ sumSz Nb S`. -/
theorem sizeQ_drop_sum_le (l : List ℚ) {S Nb : ℕ} (h : ∀ x ∈ l, sizeQ x ≤ S)
    (hN : l.length ≤ Nb) (j : ℕ) : sizeQ (l.drop j).sum ≤ sumSz Nb S := by
  set D := (l.map Rat.den).prod with hD
  have hDpos : 0 < D := by
    rw [hD]
    exact List.prod_pos fun a ha => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
      exact x.den_pos
  have hg : ∀ x ∈ l, OnGrid D (2 ^ S) x := by
    intro x hx
    have hdvd : x.den ∣ D := List.dvd_prod (List.mem_map.mpr ⟨x, hx, rfl⟩)
    exact (onGrid_of_den_dvd hdvd).mono (natAbs_num_lt_two_pow (h x hx)).le
  have hsum := OnGrid.drop_sum hg j
  have hsz := hsum.sizeQ_le hDpos
  have hsD : Nat.size D ≤ Nb * S + 1 := by
    refine (size_list_prod_le _).trans ?_
    have : ((l.map Rat.den).map Nat.size).sum ≤ l.length * S := by
      rw [List.map_map]
      exact hc_sum_map_le_mul l _ fun x hx => size_den_le (h x hx)
    have := Nat.mul_le_mul_right S hN
    omega
  refine hsz.trans ?_
  unfold gsz sumSz
  have e1 := size_mul_le (l.length * 2 ^ S) D
  have e2 := size_mul_le l.length (2 ^ S)
  have e3 : Nat.size (2 ^ S) = S + 1 := by rw [Nat.size_pow]
  have e4 := size_mono hN
  omega

theorem sizeQ_list_sum_le (l : List ℚ) {S Nb : ℕ} (h : ∀ x ∈ l, sizeQ x ≤ S)
    (hN : l.length ≤ Nb) : sizeQ l.sum ≤ sumSz Nb S := by
  simpa using sizeQ_drop_sum_le l h hN 0

section Sums

variable {α : Type}

theorem sizeQ_sumL_le (f : α → TimeM ℚ) (l : List α) {S Nb : ℕ}
    (hs : ∀ a ∈ l, sizeQ (f a).val ≤ S) (hN : l.length ≤ Nb) :
    sizeQ (sumL f l).val ≤ sumSz Nb S := by
  rw [sumL_val]
  refine sizeQ_list_sum_le _ (fun x hx => ?_) (by simpa using hN)
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact hs a ha

/-- **Time of a sum** of `≤ Nb` summands, each of size `≤ S` and cost `≤ c`. -/
theorem sumL_time_sz (f : α → TimeM ℚ) (l : List α) {S c Nb : ℕ} (hN : l.length ≤ Nb)
    (hc : ∀ a ∈ l, (f a).time ≤ c) (hs : ∀ a ∈ l, sizeQ (f a).val ≤ S) :
    (sumL f l).time ≤ Nb * (c + (2 * sumSz Nb S + 1) ^ 2) := by
  have hl : ∀ x ∈ l.map (fun a => (f a).val), sizeQ x ≤ S := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact hs a ha
  have h := sumL_time_le f l (sumSz Nb S) (fun a ha => (hs a ha).trans (le_sumSz Nb S))
    (fun j => by
      have := sizeQ_drop_sum_le (l.map fun a => (f a).val) hl (by simpa using hN) j
      rw [List.map_drop]
      exact this)
  have h2 := hc_sum_map_le_mul l (fun a => (f a).time) hc
  have h3 := Nat.mul_le_mul_right c hN
  have h4 := Nat.mul_le_mul_right ((2 * sumSz Nb S + 1) ^ 2) hN
  rw [Nat.mul_add]
  omega

theorem sizeQ_sumF_le {s : ℕ} (f : Fin s → TimeM ℚ) {S Nb : ℕ}
    (hs : ∀ i, sizeQ (f i).val ≤ S) (hN : s ≤ Nb) : sizeQ (sumF f).val ≤ sumSz Nb S :=
  sizeQ_sumL_le f (List.finRange s) (fun a _ => hs a) (by simpa using hN)

theorem sumF_time_sz {s : ℕ} (f : Fin s → TimeM ℚ) {S c Nb : ℕ} (hN : s ≤ Nb)
    (hc : ∀ i, (f i).time ≤ c) (hs : ∀ i, sizeQ (f i).val ≤ S) :
    (sumF f).time ≤ Nb * (c + (2 * sumSz Nb S + 1) ^ 2) :=
  sumL_time_sz f (List.finRange s) (by simpa using hN) (fun a _ => hc a) (fun a _ => hs a)

end Sums

/-! ## The exact solve with bounded dimension and entry sizes -/

open Solve in
/-- The internal size bound `σ` of `solveM_time_input`. -/
def solSig (N s : ℕ) : ℕ :=
  6 * N * (Nat.size N + ((N * ((N + 1) * s + 1) + 1) + s + 1)) + Nat.size N
    + 2 * (N * ((N + 1) * s + 1) + 1) + 12

theorem solSig_mono {N N' s s' : ℕ} (hN : N ≤ N') (hs : s ≤ s') : solSig N s ≤ solSig N' s' := by
  unfold solSig
  have h1 := size_mono hN
  have h2 : (N + 1) * s ≤ (N' + 1) * s' := Nat.mul_le_mul (by omega) hs
  have h3 : N * ((N + 1) * s + 1) ≤ N' * ((N' + 1) * s' + 1) := Nat.mul_le_mul hN (by omega)
  have h4 : 6 * N * (Nat.size N + ((N * ((N + 1) * s + 1) + 1) + s + 1)) ≤
      6 * N' * (Nat.size N' + ((N' * ((N' + 1) * s' + 1) + 1) + s' + 1)) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 6 hN) (by omega)
  omega

/-- The time bound of one exact solve of dimension `≤ Nb` with entries of size `≤ s`. -/
def tSolve (Nb s : ℕ) : ℕ := Nb * Solve.levelBound Nb (solSig Nb s)

theorem aug_size_le {N s : ℕ} {A : Matrix (Fin N) (Fin N) ℚ} {y : Fin N → ℚ}
    (hA : ∀ i j, sizeQ (A i j) ≤ s) (hy : ∀ i, sizeQ (y i) ≤ s) :
    ∀ i c, sizeQ (Solve.aug A y i c) ≤ s := by
  intro i c
  cases c with
  | none => simpa [Solve.aug] using hy i
  | some j => simpa [Solve.aug] using hA i j

/-- **Time of one solve.** -/
theorem solveM_time_nb {N Nb s : ℕ} (hN : N ≤ Nb) (A : Matrix (Fin N) (Fin N) ℚ) (y : Fin N → ℚ)
    (hA : ∀ i j, sizeQ (A i j) ≤ s) (hy : ∀ i, sizeQ (y i) ≤ s) :
    (Solve.solveM N A y).time ≤ tSolve Nb s := by
  have h := Solve.solveM_time_input A y (aug_size_le hA hy)
  refine h.trans ?_
  unfold tSolve
  refine Nat.mul_le_mul hN ((Solve.levelBound_mono hN).trans (Solve.levelBound_mono_right ?_))
  exact solSig_mono hN le_rfl

/-- The bound on the common denominator and the numerators of one solve. -/
def solDen (Nb s : ℕ) : ℕ := Solve.minorBound Nb (2 ^ (s + (Nb * ((Nb + 1) * s + 1) + 1)))

theorem minorBound_mono {N N' B B' : ℕ} (hN : N ≤ N') (hB1 : 1 ≤ B) (hB : B ≤ B') :
    Solve.minorBound N B ≤ Solve.minorBound N' B' := by
  unfold Solve.minorBound
  refine Nat.mul_le_mul (Nat.factorial_le hN) ?_
  calc B ^ N ≤ B' ^ N := Nat.pow_le_pow_left hB N
    _ ≤ B' ^ N' := Nat.pow_le_pow_right (by omega) hN

theorem one_le_solDen (Nb s : ℕ) : 1 ≤ solDen Nb s :=
  Solve.one_le_minorBound (Nat.one_le_two_pow)

/-- **One common denominator per solve.** The output of one exact solve of dimension `N ≤ Nb`
with entries of size `≤ s` has a common denominator `0 < D ≤ solDen Nb s`, and all its entries
have absolute value `≤ solDen Nb s`. -/
theorem solve_grid {N Nb s : ℕ} (hN : N ≤ Nb) (A : Matrix (Fin N) (Fin N) ℚ) (y : Fin N → ℚ)
    (hA : ∀ i j, sizeQ (A i j) ≤ s) (hy : ∀ i, sizeQ (y i) ≤ s) :
    ∃ D : ℕ, 0 < D ∧ D ≤ solDen Nb s ∧ ∀ i, OnGrid D (solDen Nb s) (Solve.solve N A y i) := by
  have hs := aug_size_le hA hy
  set L := Solve.denProd (Solve.aug A y) with hL
  have hLpos : 0 < L := Solve.denProd_pos _
  have hsc := Solve.scaled_denProd (Solve.aug A y) hs
  have hB : 1 ≤ 2 ^ s * L := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by positivity) hLpos.ne')
  obtain ⟨d, hd0, hdb, hz⟩ := Solve.LevelOf.den_solve hsc hB hLpos (Solve.levelOf_self)
  -- monotonicity of the minor bound
  have hSL : Nat.size L ≤ N * ((N + 1) * s + 1) + 1 := by
    have := Solve.size_denProd_le (Solve.aug A y) hs
    simpa [Fintype.card_option, Fintype.card_fin] using this
  have hBle : 2 ^ s * L ≤ 2 ^ (s + (Nb * ((Nb + 1) * s + 1) + 1)) := by
    have h1 : L < 2 ^ Nat.size L := Nat.lt_size_self L
    have h2 : Nat.size L ≤ Nb * ((Nb + 1) * s + 1) + 1 := by
      have : N * ((N + 1) * s + 1) ≤ Nb * ((Nb + 1) * s + 1) :=
        Nat.mul_le_mul hN (by have := Nat.mul_le_mul_right s (show N + 1 ≤ Nb + 1 by omega); omega)
      omega
    have h3 : L ≤ 2 ^ (Nb * ((Nb + 1) * s + 1) + 1) :=
      h1.le.trans (Nat.pow_le_pow_right (by norm_num) h2)
    rw [pow_add]
    exact Nat.mul_le_mul_left _ h3
  have hmono : Solve.minorBound N (2 ^ s * L) ≤ solDen Nb s := minorBound_mono hN hB hBle
  refine ⟨d.natAbs, Int.natAbs_pos.mpr hd0, ?_, fun i => ?_⟩
  · have : (d.natAbs : ℤ) ≤ (Solve.minorBound N (2 ^ s * L) : ℕ) := by
      rw [Int.natCast_natAbs]; exact hdb
    exact (by exact_mod_cast this : d.natAbs ≤ Solve.minorBound N (2 ^ s * L)).trans hmono
  · obtain ⟨z, hzi, hzb⟩ := hz i
    set x := Solve.solve N A y i
    have hd1 : (1 : ℚ) ≤ |(d : ℚ)| := by
      have : (1 : ℤ) ≤ |d| := Int.one_le_abs hd0
      exact_mod_cast this
    have hxabs : |x| ≤ |(z : ℚ)| := by
      rw [← hzi, abs_mul]
      exact le_mul_of_one_le_right (abs_nonneg _) hd1
    have hzb' : |(z : ℚ)| ≤ (solDen Nb s : ℚ) := by
      have h1 : (|z| : ℤ) ≤ (solDen Nb s : ℤ) := hzb.trans (by exact_mod_cast hmono)
      have h2 : ((|z| : ℤ) : ℚ) ≤ ((solDen Nb s : ℤ) : ℚ) := by exact_mod_cast h1
      simpa using h2
    refine ⟨if 0 ≤ d then z else -z, ?_, hxabs.trans hzb'⟩
    have e : ((d.natAbs : ℕ) : ℚ) = |(d : ℚ)| := by simp [Nat.cast_natAbs]
    rw [e]
    split_ifs with hd
    · rw [abs_of_nonneg (by exact_mod_cast hd)]; exact hzi
    · rw [abs_of_neg (by push Not at hd; exact_mod_cast hd)]
      push_cast; rw [← hzi]; ring

end CriticalCounting.Walks.Cost
