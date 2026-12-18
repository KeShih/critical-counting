import CriticalCounting.Walks.SolveDet
import CriticalCounting.Ising.Cost.TimeM
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

/-!
# Walks/SolveBits: bit length of every rational produced by the elimination

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.3,
"Arithmetic":
> All calculations can use rationals. ... Clearing denominators and bounding minors gives
> polynomial bit length in the listed sizes for all solves.

Input convention (`Scaled L B M`): every entry of the augmented input `[A₀ | y₀]` (size `N`)
times a common positive integer `L` is an integer of absolute value at most `B ≥ 1`. Put
`H = N! · B^N` (`minorBound`).

* `minor_scaled`: every square minor of size `s` of `[A₀ | y₀]`, times `L^s`, is an integer of
  absolute value at most `H` (Leibniz bound `Matrix.det_le`; minors with repeated rows vanish).
* `ElimInv P Q n A y` (recursive, following `solve` exactly): `P` holds for every entry of the
  matrix and right-hand side at every recursion level and for every entry of every
  intermediate solution, and `Q` holds for every partial (suffix) sum of the back-substitution
  dot products `∑_l A 0 (l+1) · x'_l`.
* **`elimInv_scaled`**: for integer-scaled input,
  `ElimInv (NumDen H (H·L)) (NumDen (N·H²) (H²·L)) N A₀ y₀`, where `NumDen h d x` means
  `|num x| ≤ h` and `den x ≤ d` (lowest terms, as Lean's `ℚ` stores them). For integer input
  (`L = 1`) every elimination entry has numerator and denominator at most `N! B^N`, as the brief
  asks.
* `elimInv_size`: the same with `sizeQ x ≤ solveSize N B L` (the bit size of
  `Ising/Cost/TimeM.lean`), and `solveSize_le`:
  `solveSize N B L ≤ 6 N (size N + size B) + size N + 2 size L + 12`.
* Arbitrary rational input: `scaled_denProd` (entries of bit size `≤ s` are integer-scaled with
  `L = ∏ den`, `B = 2^s L`) and `size_denProd_le` (`size L ≤ N(|γ| s + 1) + 1`).

Proof route: an entry of a level with `q` earlier pivots is (minor of size `q+1`)/(minor of
size `q`) of `[A₀ | y₀]` (`LevelOf`, `Walks/SolveDet.lean`); an entry of an intermediate solution
is a ratio of two minors of equal size (`solve_cramer` transported by `LevelOf`); a suffix sum is
cleared by the product of the two common denominators.

## Deviations

* The bounds are stated for the elimination of `Walks/Solve.lean` (zero pivots skipped).
* Back-substitution partial sums get the weaker bound `N·H²`, `H²·L` (they are not single
  ratios of minors).
-/

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Solve

open Matrix Finset CriticalCounting.Ising.Cost

/-- Integer-scaled input: every entry times `L` is an integer of absolute value at most `B`. -/
def Scaled {N : ℕ} {γ : Type*} (L B : ℕ) (M : Matrix (Fin N) γ ℚ) : Prop :=
  ∀ i c, ∃ z : ℤ, M i c * L = z ∧ |z| ≤ B

/-- The minor bound `H = N! · B^N`. -/
def minorBound (N B : ℕ) : ℕ := N.factorial * B ^ N

lemma one_le_minorBound {N B : ℕ} (hB : 1 ≤ B) : 1 ≤ minorBound N B :=
  Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero N)
    (pow_ne_zero _ (by omega)))

/-- **Minor bound.** Every square minor of size `s` of an integer-scaled matrix, times `L^s`, is
an integer of absolute value at most `N! · B^N`. -/
theorem minor_scaled {N : ℕ} {γ : Type*} {L B : ℕ} {M : Matrix (Fin N) γ ℚ} (hM : Scaled L B M)
    (hB : 1 ≤ B) {s : ℕ} (r : Fin s → Fin N) (c : Fin s → γ) :
    ∃ z : ℤ, (M.submatrix r c).det * (L : ℚ) ^ s = z ∧ |z| ≤ minorBound N B := by
  choose Z hZ using hM
  set Zrc : Matrix (Fin s) (Fin s) ℤ := Matrix.of fun i j => Z (r i) (c j) with hZrc
  have hmap : (L : ℚ) • M.submatrix r c = (Int.castRingHom ℚ).mapMatrix Zrc := by
    ext i j
    simp only [Matrix.smul_apply, submatrix_apply, smul_eq_mul, RingHom.mapMatrix_apply,
      map_apply, hZrc, of_apply, eq_intCast]
    rw [← (hZ _ _).1, mul_comm]
  have hcast : (M.submatrix r c).det * (L : ℚ) ^ s = ((Zrc.det : ℤ) : ℚ) := by
    calc (M.submatrix r c).det * (L : ℚ) ^ s = ((L : ℚ) • M.submatrix r c).det := by
          rw [det_smul, Fintype.card_fin, mul_comm]
      _ = ((Int.castRingHom ℚ).mapMatrix Zrc).det := by rw [hmap]
      _ = ((Zrc.det : ℤ) : ℚ) := by rw [← RingHom.map_det]; rfl
  refine ⟨Zrc.det, hcast, ?_⟩
  by_cases hs : s ≤ N
  · have h1 := Matrix.det_le (A := Zrc) (abv := AbsoluteValue.abs) (x := (B : ℤ))
      (fun i j => by simpa [hZrc] using (hZ (r i) (c j)).2)
    rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply] at h1
    refine h1.trans ?_
    have h2 : s.factorial * B ^ s ≤ minorBound N B :=
      Nat.mul_le_mul (Nat.factorial_le hs) (Nat.pow_le_pow_right hB hs)
    exact_mod_cast h2
  · obtain ⟨a, b, hab, hr⟩ := Fintype.exists_ne_map_eq_of_card_lt r (by simp; omega)
    have h0 : Zrc.det = 0 := det_zero_of_row_eq hab (funext fun j => by simp [hZrc, hr])
    rw [h0, abs_zero]
    exact_mod_cast Nat.zero_le _

/-! ### Common denominators at a level -/

/-- `NumDen h d x`: the reduced numerator has absolute value `≤ h` and the denominator `≤ d`. -/
def NumDen (h d : ℕ) (x : ℚ) : Prop := x.num.natAbs ≤ h ∧ x.den ≤ d

lemma numDen_of_clear {x : ℚ} {d z : ℤ} {h D : ℕ} (hd : d ≠ 0) (hdD : |d| ≤ D)
    (hx : x * d = z) (hz : |z| ≤ h) : NumDen h D x := by
  have hD' : 0 < d.natAbs := Int.natAbs_pos.mpr hd
  have e : ((d.natAbs : ℕ) : ℚ) = |(d : ℚ)| := by simp [Nat.cast_natAbs]
  have key : ∃ z' : ℤ, x * (d.natAbs : ℚ) = z' ∧ z'.natAbs = z.natAbs := by
    rcases lt_or_gt_of_ne hd with hneg | hpos
    · refine ⟨-z, ?_, Int.natAbs_neg z⟩
      have hneg' : (d : ℚ) < 0 := by exact_mod_cast hneg
      rw [e, abs_of_neg hneg']
      push_cast; rw [← hx]; ring
    · refine ⟨z, ?_, rfl⟩
      have hpos' : (0 : ℚ) < d := by exact_mod_cast hpos
      rw [e, abs_of_pos hpos', hx]
  obtain ⟨z', hz', hz'abs⟩ := key
  obtain ⟨h1, h2⟩ := clear_le hD' hz'
  have hdn : d.natAbs ≤ D := by
    rw [Int.abs_eq_natAbs] at hdD; exact_mod_cast hdD
  have hzn : z.natAbs ≤ h := by
    rw [Int.abs_eq_natAbs] at hz; exact_mod_cast hz
  exact ⟨by omega, h1.trans hdn⟩

section Level

variable {N : ℕ} {γ₀ : Type*} {Big₀ : Matrix (Fin N) γ₀ ℚ} {L B : ℕ}

/-- All entries of a level share the denominator `D · L^{q+1}` (as an integer, `≤ H·L`). -/
theorem LevelOf.den_entries (hs : Scaled L B Big₀) (hB : 1 ≤ B) (hL : 0 < L) {n : ℕ}
    {γ : Type*} {M : Matrix (Fin n) γ ℚ} {q : ℕ} {D : ℚ} (h : LevelOf Big₀ M q D) :
    ∃ d : ℤ, d ≠ 0 ∧ |d| ≤ (minorBound N B * L : ℕ) ∧
      ∀ i c, ∃ z : ℤ, M i c * d = z ∧ |z| ≤ minorBound N B := by
  obtain ⟨r0, c0, hD⟩ := h.den
  obtain ⟨zD, hzD, hzDb⟩ := minor_scaled hs hB r0 c0
  have hL' : (L : ℚ) ≠ 0 := by exact_mod_cast hL.ne'
  have hzD0 : zD ≠ 0 := by
    intro h0
    have : D * (L : ℚ) ^ q = 0 := by rw [hD, hzD, h0]; simp
    exact (mul_ne_zero h.1 (pow_ne_zero _ hL')) this
  refine ⟨zD * L, mul_ne_zero hzD0 (by exact_mod_cast hL.ne'), ?_, fun i c => ?_⟩
  · rw [abs_mul, Nat.abs_cast]; push_cast
    exact mul_le_mul_of_nonneg_right hzDb (by positivity)
  · obtain ⟨r1, c1, he⟩ := h.entry i c
    obtain ⟨z1, hz1, hz1b⟩ := minor_scaled hs hB r1 c1
    refine ⟨z1, ?_, hz1b⟩
    push_cast
    rw [← hz1, ← he, ← hzD, ← hD]
    ring

/-- All entries of the output of `solve` at a level share one denominator (`≤ H`). -/
theorem LevelOf.den_solve (hs : Scaled L B Big₀) (hB : 1 ≤ B) (hL : 0 < L) {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℚ} {y : Fin n → ℚ} {q : ℕ} {D : ℚ}
    (h : LevelOf Big₀ (aug A y) q D) :
    ∃ d : ℤ, d ≠ 0 ∧ |d| ≤ minorBound N B ∧
      ∀ i, ∃ z : ℤ, solve n A y i * d = z ∧ |z| ≤ minorBound N B := by
  obtain ⟨Q, R, hΔ, hΔaug, hx⟩ := solve_cramer n A y
  obtain ⟨r', c', e⟩ := h.2 Q R (some ∘ R)
  rw [hΔaug] at e
  obtain ⟨zΔ, hzΔ, hzΔb⟩ := minor_scaled hs hB r' c'
  have hL' : (L : ℚ) ≠ 0 := by exact_mod_cast hL.ne'
  have hzΔ0 : zΔ ≠ 0 := by
    intro h0
    have : D * (A.submatrix R R).det * (L : ℚ) ^ (Q + q) = 0 := by rw [e, hzΔ, h0]; simp
    exact (mul_ne_zero (mul_ne_zero h.1 hΔ) (pow_ne_zero _ hL')) this
  refine ⟨zΔ, hzΔ0, hzΔb, fun i => ?_⟩
  rcases hx i with h0 | ⟨c, hc⟩
  · exact ⟨0, by simp [h0], by simp⟩
  · obtain ⟨r2, c2, e2⟩ := h.2 Q R c
    obtain ⟨zi, hzi, hzib⟩ := minor_scaled hs hB r2 c2
    refine ⟨zi, ?_, hzib⟩
    rw [← hzi, ← e2, ← hc, ← hzΔ, ← e]
    ring

end Level

/-- Clearing a list of products by the product of two common denominators. -/
lemma list_sum_clear {α : Type*} (l : List α) (f g : α → ℚ) {dA dx : ℤ} {H₁ H₂ : ℕ}
    (hf : ∀ a ∈ l, ∃ z : ℤ, f a * dA = z ∧ |z| ≤ H₁)
    (hg : ∀ a ∈ l, ∃ z : ℤ, g a * dx = z ∧ |z| ≤ H₂) :
    ∃ z : ℤ, (l.map fun a => f a * g a).sum * (dA * dx) = z ∧ |z| ≤ (l.length * H₁ * H₂ : ℕ) := by
  induction l with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons a l ih =>
    obtain ⟨za, hza, hzab⟩ := hf a List.mem_cons_self
    obtain ⟨wa, hwa, hwab⟩ := hg a List.mem_cons_self
    obtain ⟨z', hz', hz'b⟩ := ih (fun b hb => hf b (List.mem_cons_of_mem a hb))
      (fun b hb => hg b (List.mem_cons_of_mem a hb))
    refine ⟨za * wa + z', ?_, ?_⟩
    · push_cast
      rw [List.map_cons, List.sum_cons, ← hza, ← hwa, ← hz']
      ring
    · calc |za * wa + z'| ≤ |za| * |wa| + |z'| := by rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ (H₁ : ℤ) * H₂ + ((l.length * H₁ * H₂ : ℕ) : ℤ) :=
            add_le_add (mul_le_mul hzab hwab (abs_nonneg _) (by positivity)) hz'b
        _ = (((a :: l).length * H₁ * H₂ : ℕ) : ℤ) := by push_cast [List.length_cons]; ring

/-! ### The invariant along the recursion -/

/-- `P` holds for all entries of all levels and of all intermediate solutions, `Q` for all
suffix sums of the back-substitution dot products. -/
def ElimInv (P Q : ℚ → Prop) : (n : ℕ) → Matrix (Fin n) (Fin n) ℚ → (Fin n → ℚ) → Prop
  | 0, _, _ => True
  | n + 1, A, y =>
    (∀ i j, P (A i j)) ∧ (∀ i, P (y i)) ∧ (∀ i, P (solve (n + 1) A y i)) ∧
    (A 0 0 = 0 → ElimInv P Q n (A.submatrix Fin.succ Fin.succ) (fun i => y i.succ)) ∧
    (A 0 0 ≠ 0 →
      (∀ j, Q (((List.finRange n).drop j).map
        fun l => A 0 l.succ * solve n (schur A) (schurRhs A y) l).sum) ∧
      ElimInv P Q n (schur A) (schurRhs A y))

theorem ElimInv.mono {P Q P' Q' : ℚ → Prop} (hP : ∀ x, P x → P' x) (hQ : ∀ x, Q x → Q' x) :
    ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℚ} {y : Fin n → ℚ},
      ElimInv P Q n A y → ElimInv P' Q' n A y
  | 0, _, _, _ => trivial
  | _ + 1, _, _, ⟨h1, h2, h3, h4, h5⟩ =>
    ⟨fun i j => hP _ (h1 i j), fun i => hP _ (h2 i), fun i => hP _ (h3 i),
      fun hp => ElimInv.mono hP hQ (h4 hp),
      fun hp => ⟨fun j => hQ _ ((h5 hp).1 j), ElimInv.mono hP hQ (h5 hp).2⟩⟩

section Main

variable {N : ℕ} {Big₀ : Matrix (Fin N) (Option (Fin N)) ℚ} {L B : ℕ}

theorem elimInv_level (hs : Scaled L B Big₀) (hB : 1 ≤ B) (hL : 0 < L) :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) (y : Fin n → ℚ) (q : ℕ) (D : ℚ),
      LevelOf Big₀ (aug A y) q D → n ≤ N →
      ElimInv (NumDen (minorBound N B) (minorBound N B * L))
        (NumDen (N * minorBound N B * minorBound N B) (minorBound N B * minorBound N B * L))
        n A y
  | 0, _, _, _, _, _, _ => trivial
  | n + 1, A, y, q, D, h, hn => by
    set H := minorBound N B
    have hH : 1 ≤ H := one_le_minorBound hB
    obtain ⟨dE, hdE0, hdEb, hE⟩ := h.den_entries hs hB hL
    obtain ⟨dX, hdX0, hdXb, hX⟩ := h.den_solve hs hB hL
    have hHL : (H : ℤ) ≤ ((H * L : ℕ) : ℤ) := by exact_mod_cast Nat.le_mul_of_pos_right H hL
    refine ⟨fun i j => ?_, fun i => ?_, fun i => ?_,
      fun hp => elimInv_level hs hB hL n _ _ q D h.skip (by omega),
      fun hp => ⟨fun j => ?_, elimInv_level hs hB hL n _ _ (q + 1) (D * A 0 0) (h.step hp)
        (by omega)⟩⟩
    · obtain ⟨z, hz, hzb⟩ := hE i (some j); exact numDen_of_clear hdE0 hdEb hz hzb
    · obtain ⟨z, hz, hzb⟩ := hE i none; exact numDen_of_clear hdE0 hdEb hz hzb
    · obtain ⟨z, hz, hzb⟩ := hX i; exact numDen_of_clear hdX0 (hdXb.trans hHL) hz hzb
    · obtain ⟨dX', hdX'0, hdX'b, hX'⟩ := (h.step hp).den_solve hs hB hL
      obtain ⟨z, hz, hzb⟩ := list_sum_clear ((List.finRange n).drop j) (fun l => A 0 l.succ)
        (fun l => solve n (schur A) (schurRhs A y) l) (fun l _ => hE 0 (some l.succ))
        (fun l _ => hX' l)
      refine numDen_of_clear (mul_ne_zero hdE0 hdX'0) ?_ (by rw [Int.cast_mul]; exact hz)
        (hzb.trans ?_)
      · rw [abs_mul]
        calc |dE| * |dX'| ≤ ((H * L : ℕ) : ℤ) * (H : ℤ) :=
              mul_le_mul hdEb hdX'b (abs_nonneg _) (by positivity)
          _ = ((H * H * L : ℕ) : ℤ) := by push_cast; ring
      · have hlen : ((List.finRange n).drop j).length ≤ N := by
          rw [List.length_drop, List.length_finRange]; omega
        exact_mod_cast Nat.mul_le_mul_right H (Nat.mul_le_mul_right H hlen)

/-- **Bit bounds for the elimination (numerators and denominators).** For integer-scaled input
`[A₀ | y₀]` (`L`, `B ≥ 1`, size `N`, `H = N! B^N`): every entry of every elimination level and of
every intermediate solution has `|num| ≤ H`, `den ≤ H·L`; every back-substitution partial sum has
`|num| ≤ N·H²`, `den ≤ H²·L`. -/
theorem elimInv_scaled (A₀ : Matrix (Fin N) (Fin N) ℚ) (y₀ : Fin N → ℚ)
    (hs : Scaled L B (aug A₀ y₀)) (hB : 1 ≤ B) (hL : 0 < L) :
    ElimInv (NumDen (minorBound N B) (minorBound N B * L))
      (NumDen (N * minorBound N B * minorBound N B) (minorBound N B * minorBound N B * L))
      N A₀ y₀ :=
  elimInv_level hs hB hL N A₀ y₀ 0 1 levelOf_self le_rfl

end Main

/-! ### Bit sizes -/

/-- A uniform bit-size bound for all rationals of the elimination. -/
def solveSize (N B L : ℕ) : ℕ :=
  Nat.size (minorBound N B) + Nat.size (minorBound N B * L) +
    Nat.size (N * minorBound N B * minorBound N B) +
    Nat.size (minorBound N B * minorBound N B * L)

lemma sizeQ_le_of_numDen {h d : ℕ} {x : ℚ} (hx : NumDen h d x) :
    sizeQ x ≤ Nat.size h + Nat.size d :=
  Nat.add_le_add (size_mono hx.1) (size_mono hx.2)

/-- **Bit bounds for the elimination (sizes).** -/
theorem elimInv_size {N L B : ℕ} (A₀ : Matrix (Fin N) (Fin N) ℚ) (y₀ : Fin N → ℚ)
    (hs : Scaled L B (aug A₀ y₀)) (hB : 1 ≤ B) (hL : 0 < L) :
    ElimInv (fun x => sizeQ x ≤ solveSize N B L) (fun x => sizeQ x ≤ solveSize N B L) N A₀ y₀ :=
  (elimInv_scaled A₀ y₀ hs hB hL).mono
    (fun x hx => (sizeQ_le_of_numDen hx).trans (by unfold solveSize; omega))
    (fun x hx => (sizeQ_le_of_numDen hx).trans (by unfold solveSize; omega))

lemma size_minorBound_le (N B : ℕ) :
    Nat.size (minorBound N B) ≤ N * (Nat.size N + Nat.size B) + 2 := by
  unfold minorBound
  have h1 := size_mul_le N.factorial (B ^ N)
  have h2 : Nat.size N.factorial ≤ N * Nat.size N + 1 :=
    (size_mono (Nat.factorial_le_pow N)).trans (size_pow_le N N)
  have h3 := size_pow_le B N
  nlinarith

/-- `solveSize` is polynomial: `≤ 6 N (size N + size B) + size N + 2 size L + 12`. -/
theorem solveSize_le (N B L : ℕ) :
    solveSize N B L ≤ 6 * N * (Nat.size N + Nat.size B) + Nat.size N + 2 * Nat.size L + 12 := by
  have hH := size_minorBound_le N B
  set H := minorBound N B
  have a1 := size_mul_le H L
  have a2 := size_mul_le (N * H) H
  have a3 := size_mul_le N H
  have a4 := size_mul_le (H * H) L
  have a5 := size_mul_le H H
  unfold solveSize
  nlinarith

/-! ### Arbitrary rational input: clearing by the product of all denominators -/

/-- The product of all denominators of a matrix. -/
def denProd {N : ℕ} {γ : Type*} [Fintype γ] (M : Matrix (Fin N) γ ℚ) : ℕ :=
  ∏ i, ∏ c, (M i c).den

lemma denProd_pos {N : ℕ} {γ : Type*} [Fintype γ] (M : Matrix (Fin N) γ ℚ) : 0 < denProd M :=
  Finset.prod_pos fun i _ => Finset.prod_pos fun c _ => (M i c).den_pos

/-- Any rational matrix with entries of bit size `≤ s` is integer-scaled with
`L = ∏ den` and `B = 2^s · L`. -/
theorem scaled_denProd {N : ℕ} {γ : Type*} [Fintype γ] (M : Matrix (Fin N) γ ℚ) {s : ℕ}
    (hs : ∀ i c, sizeQ (M i c) ≤ s) : Scaled (denProd M) (2 ^ s * denProd M) M := by
  intro i c
  have hdvd : (M i c).den ∣ denProd M :=
    dvd_trans (Finset.dvd_prod_of_mem (fun c => (M i c).den) (mem_univ c))
      (Finset.dvd_prod_of_mem (fun i => ∏ c, (M i c).den) (mem_univ i))
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨(M i c).num * k, ?_, ?_⟩
  · rw [hk]; push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  · have hnum : (M i c).num.natAbs < 2 ^ s :=
      (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by norm_num)
        ((Nat.le_add_right _ _).trans (hs i c)))
    have hk1 : k ≤ (M i c).den * k := Nat.le_mul_of_pos_left k (M i c).den_pos
    rw [abs_mul, Int.abs_eq_natAbs, Nat.abs_cast, hk]
    have : (M i c).num.natAbs * k ≤ 2 ^ s * ((M i c).den * k) :=
      Nat.mul_le_mul hnum.le hk1
    exact_mod_cast this

lemma size_prod_le {α : Type*} (t : Finset α) (f : α → ℕ) :
    Nat.size (∏ a ∈ t, f a) ≤ ∑ a ∈ t, Nat.size (f a) + 1 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [prod_insert ha, sum_insert ha]
    have := size_mul_le (f a) (∏ a ∈ t, f a)
    omega

theorem size_denProd_le {N : ℕ} {γ : Type*} [Fintype γ] (M : Matrix (Fin N) γ ℚ) {s : ℕ}
    (hs : ∀ i c, sizeQ (M i c) ≤ s) :
    Nat.size (denProd M) ≤ N * (Fintype.card γ * s + 1) + 1 := by
  unfold denProd
  refine (size_prod_le _ _).trans ?_
  have h : ∀ i, Nat.size (∏ c, (M i c).den) ≤ Fintype.card γ * s + 1 := by
    intro i
    refine (size_prod_le _ _).trans ?_
    have : ∑ c, Nat.size (M i c).den ≤ ∑ _c : γ, s :=
      sum_le_sum fun c _ => (Nat.le_add_left _ _).trans (hs i c)
    rw [sum_const, card_univ, smul_eq_mul] at this
    omega
  have : ∑ i, Nat.size (∏ c, (M i c).den) ≤ ∑ _i : Fin N, (Fintype.card γ * s + 1) :=
    sum_le_sum fun i _ => h i
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
  omega

end CriticalCounting.Walks.Solve
