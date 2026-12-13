import CriticalCounting.HardCore.Forecast.LayerEnergy
import CriticalCounting.HardCore.Forecast.TriangularReadout
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Appendix E: activation columns to ANOVA tails by paired cancellation

We bypass the exact 2^R replacement identity. For a set Q of R coordinates,
alternating swaps kill every nonempty activation inside the mixed derivative.
For each fixed second draw, f minus the surviving alternating expression has
zero ANOVA projection on every sector containing Q. Cauchy and invariance of
the independent pair give a factor 4^R, harmless at the explicit order below.

Integration notes (review). Status. Proved here, for any finite product law μ (null atoms allowed) and any readout F satisfying `Activated`: single_Q, Σ_{A⊇Q} ‖P_A f‖² ≤ 4^|Q|·E_{x,y}[D_Q²], and replacement_bound, binom(k+1,R)·‖f − anovaTrunc μ k f‖² ≤ 4^R·Σ_{|Q|=R} E_{x,y}[D_Q²]. Here D_Q = row F Q is the paper's ∂_Q f_{D(X)}(∅), with base draw x = X and Q's activated words taken from an independent copy y with the same law. The paper's exact swap identity Σ E|Δ_Q f|² = 2^R Σ_A binom(|A|,R)‖P_A f‖² is not formalized. The bound proved is weaker than the paper's combined constant by a factor 2^R. That factor is absorbed by taking k = ⌈C R²/α²⌉ with a larger constant C, since R ≥ C0·L. Not proved here:
- that the physical virtual readout, extended to all word tuples through the union of erasures, satisfies `Activated`;
- estimate (II) and the order induction;
- the transfer of (II) to the conditioned passing product;
- the discard of high-score base draws;
- the choice of R ≤ k+1 and k;
- validity/chronology transfer, the assembly over levels, and the forecast theorem.

Contributed through the Dot helper handoff resumed-forecast-20261213/validity/signed-swap; rechecked here.
-/

noncomputable section

namespace CriticalCounting.ForecastSwap

open Finset Seeds Integration Integration.Selector ForecastLayers

variable {m : ℕ} {Ω : Fin m → Type*}

abbrev Vec (Ω : Fin m → Type*) := ∀ i, Ω i

/-- Replace the values in S by those of the second draw. -/
def flipAt (S : Finset (Fin m)) (x y : Vec Ω) : Vec Ω := Triangular.keep S y x

lemma flip_insert {a : Fin m} {S : Finset (Fin m)} (ha : a ∉ S) (x y : Vec Ω) :
    flipAt (insert a S) x y = flipAt {a} (flipAt S x y) (flipAt S y x) := by
  funext i
  by_cases hi : i = a
  · subst i; simp [flipAt, Triangular.keep, ha]
  · simp [flipAt, Triangular.keep, hi]

/-- A pair function antisymmetrised in the coordinates of Q. -/
def alt (Q : Finset (Fin m)) (D : Vec Ω → Vec Ω → ℝ) (x y : Vec Ω) : ℝ :=
  ∑ S ∈ Q.powerset, (-1 : ℝ)^S.card * D (flipAt S x y) (flipAt S y x)

theorem alt_cancel (Q : Finset (Fin m)) {a : Fin m} (ha : a ∈ Q)
    (D : Vec Ω → Vec Ω → ℝ)
    (hi : ∀ x y, D (flipAt {a} x y) (flipAt {a} y x) = D x y)
    (x y : Vec Ω) : alt Q D x y = 0 := by
  unfold alt
  rw [← insert_erase ha, sum_powerset_insert (notMem_erase a Q), ← sum_add_distrib]
  refine sum_eq_zero fun S hS => ?_
  have hn : a ∉ S := notMem_mono (mem_powerset.mp hS) (notMem_erase a Q)
  rw [card_insert_of_notMem hn, pow_succ, flip_insert hn, flip_insert hn, hi]
  ring

/-- A virtual readout under a base draw x with the erasures of y added at I.
These two equalities hold for genuine unions of erasures. -/
structure Activated (f : Vec Ω → ℝ) (F : Vec Ω → Finset (Fin m) → Vec Ω → ℝ) : Prop where
  empty : ∀ x y, F x ∅ y = f x
  swap : ∀ I, ∀ a ∈ I, ∀ x y, F (flipAt {a} x y) I (flipAt {a} y x) = F x I y

def row (F : Vec Ω → Finset (Fin m) → Vec Ω → ℝ) (Q : Finset (Fin m))
    (x y : Vec Ω) : ℝ := Triangular.diff (F x) Q ∅ y

variable {f : Vec Ω → ℝ} {F : Vec Ω → Finset (Fin m) → Vec Ω → ℝ}

theorem alt_row (hf : Activated f F) (Q : Finset (Fin m)) (x y : Vec Ω) :
    alt Q (row F Q) x y = (-1 : ℝ)^Q.card * alt Q (fun u _ => f u) x y := by
  have step : alt Q (row F Q) x y =
      ∑ I ∈ Q.powerset, (-1 : ℝ)^(Q.card - I.card) * alt Q (fun u v => F u I v) x y := by
    simp only [alt, row, Triangular.diff, empty_union, Finset.mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun I _ => sum_congr rfl fun S _ => mul_left_comm _ _ _
  rw [step, sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset Q))]
  · simp [alt, hf.empty]
  · intro I hI hne
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    rw [alt_cancel Q (mem_powerset.mp hI ha) (fun u v => F u I v) (hf.swap I a ha), mul_zero]

/-- All sectors containing Q, including Q itself. -/
def above (Q : Finset (Fin m)) : Finset (Finset (Fin m)) :=
  univ.filter fun A => Q ⊆ A

variable [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)] {μ : ∀ i, Ω i → ℝ}

/-- For fixed y all nontrivial swaps omit at least one Q coordinate of x. -/
theorem silent_residual (hμ1 : ∀ i, ∑ ω, μ i ω = 1) (Q : Finset (Fin m))
    (f : Vec Ω → ℝ) (y : Vec Ω) :
    Silent μ (above Q) (fun x => f x - alt Q (fun u _ => f u) x y) := by
  have decomp (x : Vec Ω) : f x - alt Q (fun u _ => f u) x y =
      ∑ S ∈ Q.powerset.erase ∅, -((-1 : ℝ)^S.card * f (flipAt S x y)) := by
    unfold alt
    rw [← add_sum_erase _ _ (mem_powerset.mpr (empty_subset Q)), Finset.sum_neg_distrib]
    have hz : flipAt ∅ x y = x := by funext i; simp [flipAt, Triangular.keep]
    rw [hz, card_empty, pow_zero, one_mul]
    ring
  intro A hA x _
  rw [anova_eq_sum_anovaKernel]
  simp_rw [decomp, Finset.mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun S hS => ?_
  rw [← anova_eq_sum_anovaKernel]
  apply anova_of_missing_coordinate hμ1 (S := univ \ S)
  · intro u v huv
    have same : flipAt S u y = flipAt S v y := by
      funext i
      by_cases hi : i ∈ S
      · simp [flipAt, Triangular.keep, hi]
      · simp [flipAt, Triangular.keep, hi, huv i (mem_sdiff.mpr ⟨mem_univ i, hi⟩)]
    change -((-1 : ℝ)^S.card * f (flipAt S u y)) = -((-1 : ℝ)^S.card * f (flipAt S v y))
    rw [same]
  · intro hsub
    obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr (mem_erase.mp hS).1
    have haQ := mem_powerset.mp (mem_erase.mp hS).2 ha
    exact (mem_sdiff.mp (hsub ((mem_filter.mp hA).2 haQ))).2 ha

/-- Energy on independent full draws, including the zero-mass case. -/
def pairSq (μ : ∀ i, Ω i → ℝ) (D : Vec Ω → Vec Ω → ℝ) : ℝ :=
  ∑ p : Vec Ω × Vec Ω, pmass μ p.1 * pmass μ p.2 * (D p.1 p.2)^2

omit [∀ i, DecidableEq (Ω i)] in
lemma pairSq_flip (μ : ∀ i, Ω i → ℝ) (S : Finset (Fin m)) (D : Vec Ω → Vec Ω → ℝ) :
    pairSq μ (fun x y => D (flipAt S x y) (flipAt S y x)) = pairSq μ D := by
  let E : Equiv.Perm (Vec Ω × Vec Ω) := (Equiv.prodComm _ _).trans (Triangular.swapFresh S)
  let W := fun p : Vec Ω × Vec Ω => pmass μ p.1 * pmass μ p.2 * (D p.1 p.2)^2
  calc
    _ = ∑ p, W (E p) := by
      refine sum_congr rfl fun p _ => ?_
      change _ = pmass μ (Triangular.keep S p.2 p.1) * pmass μ (Triangular.keep S p.1 p.2) *
        (D (flipAt S p.1 p.2) (flipAt S p.2 p.1))^2
      rw [Triangular.keep_mass, mul_comm (pmass μ p.2)]
    _ = _ := Equiv.sum_comp E W

lemma sign_sq (n : ℕ) : ((-1 : ℝ)^n)^2 = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num

omit [∀ i, DecidableEq (Ω i)] in
theorem alt_bound (hμ0 : ∀ i ω, 0 ≤ μ i ω) (Q : Finset (Fin m)) (D : Vec Ω → Vec Ω → ℝ) :
    pairSq μ (alt Q D) ≤ 4^Q.card * pairSq μ D := by
  let N : ℝ := Q.powerset.card
  have hpt (x y : Vec Ω) : alt Q D x y ^ 2 ≤ N *
      ∑ S ∈ Q.powerset, D (flipAt S x y) (flipAt S y x) ^ 2 := by
    simpa only [alt, sign_sq, N, sum_const, nsmul_eq_mul, mul_one] using Finset.sum_mul_sq_le_sq_mul_sq Q.powerset
      (fun S => (-1 : ℝ)^S.card) (fun S => D (flipAt S x y) (flipAt S y x))
  let W := fun p : Vec Ω × Vec Ω => pmass μ p.1 * pmass μ p.2
  calc
    _ ≤ ∑ p : Vec Ω × Vec Ω, W p * (N *
          ∑ S ∈ Q.powerset, D (flipAt S p.1 p.2) (flipAt S p.2 p.1)^2) :=
      sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hpt p.1 p.2)
        (mul_nonneg (pmass_nonneg hμ0 _) (pmass_nonneg hμ0 _))
    _ = N * ∑ S ∈ Q.powerset, pairSq μ (fun x y => D (flipAt S x y) (flipAt S y x)) := by
      simp only [pairSq, W, Finset.mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun S _ => sum_congr rfl fun p _ => mul_left_comm _ _ _
    _ = _ := by
      simp_rw [pairSq_flip]
      rw [sum_const, nsmul_eq_mul, ← mul_assoc]
      have h : N * (Q.powerset.card : ℝ) = 4^Q.card := by
        simp only [N, card_powerset, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]; norm_num
      rw [h]

theorem single_Q (hμ0 : ∀ i ω, 0 ≤ μ i ω) (hμ1 : ∀ i, ∑ ω, μ i ω = 1)
    (hf : Activated f F) (Q : Finset (Fin m)) :
    ∑ A ∈ above Q, energy μ f A ≤ 4^Q.card * pairSq μ (row F Q) := by
  let D := alt Q (row F Q)
  have point (y : Vec Ω) :
      ∑ A ∈ above Q, energy μ f A ≤ ∑ x, pmass μ x * (D x y)^2 := by
    refine (energy_le_witness hμ0 hμ1 _ f _ (silent_residual hμ1 Q f y)).trans_eq ?_
    refine sum_congr rfl fun x _ => ?_
    simp only [D, alt_row hf, mul_pow, sign_sq, one_mul, sub_sub_cancel]
  apply le_trans _ (alt_bound hμ0 Q (row F Q))
  calc
    _ = ∑ y : Vec Ω, pmass μ y * ∑ A ∈ above Q, energy μ f A := by
      rw [← sum_mul, sum_pmass hμ1, one_mul]
    _ ≤ ∑ y : Vec Ω, pmass μ y * ∑ x, pmass μ x * (D x y)^2 :=
      sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (point y) (pmass_nonneg hμ0 y)
    _ = pairSq μ D := by
      unfold pairSq
      rw [Fintype.sum_prod_type]
      simp only [Finset.mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

/-- One charge per R-subset of an original sector. -/
theorem above_sum (m R : ℕ) (w : Finset (Fin m) → ℝ) :
    ∑ Q ∈ (univ : Finset (Fin m)).powersetCard R, ∑ A ∈ above Q, w A =
      ∑ A : Finset (Fin m), (A.card.choose R : ℝ) * w A := by
  simp only [above, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  rw [← sum_filter]
  have hs : (univ.powersetCard R).filter (fun Q : Finset (Fin m) => Q ⊆ A) =
      A.powersetCard R := by
    ext Q
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, and_comm]
  rw [hs, sum_const, card_powersetCard, nsmul_eq_mul]

/-- Finite replacement bound, no positivity restriction on any atom. -/
theorem replacement_bound (hμ0 : ∀ i ω, 0 ≤ μ i ω) (hμ1 : ∀ i, ∑ ω, μ i ω = 1)
    (hf : Activated f F) (R k : ℕ) :
    ((k+1).choose R : ℝ) * (∑ x, pmass μ x * (f x - anovaTrunc μ k f x)^2) ≤
      4^R * ∑ Q ∈ (univ : Finset (Fin m)).powersetCard R, pairSq μ (row F Q) := by
  unfold pmass
  rw [anova_trunc_error_eq hμ1 f k]
  change ((k+1).choose R : ℝ) *
    (∑ A ∈ univ.filter (fun A : Finset (Fin m) => k.succ ≤ A.card), energy μ f A) ≤ _
  calc
    _ ≤ ∑ A : Finset (Fin m), (A.card.choose R : ℝ) * energy μ f A := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine sum_le_sum fun A _ => ?_
      split_ifs with h
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose R h)
          (energy_nonneg hμ0 _ _)
      · exact mul_nonneg (by positivity) (energy_nonneg hμ0 _ _)
    _ = _ := (above_sum m R (energy μ f)).symm
    _ ≤ _ := by
      rw [Finset.mul_sum]
      refine sum_le_sum fun Q hQ => ?_
      simpa only [(mem_powersetCard.mp hQ).2] using single_Q hμ0 hμ1 hf Q

end CriticalCounting.ForecastSwap

