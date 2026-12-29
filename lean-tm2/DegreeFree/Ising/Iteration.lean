import DegreeFree.Ising.Perturb
import DegreeFree.Ising.Compress

/-!
One branch iterates the same splice with a fixed child. Its local error
is bounded by a scalar recurrence with ratio 1/2 plus the measured
compression error. The square is integrated under the raw law.
-/

namespace CriticalCounting.Threshold.Spin
open Finset CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists
open CriticalCounting.Walks.Ising.TurnNet (l1)

variable {D V : Type}

def iterate (G : Gram D) (M : ℕ) (update : Mix D → Mix D) : ℕ → Mix D
  | 0 => [(1,[])]
  | n+1 => shrink G M (update (iterate G M update n))

variable {G : Gram D} {M : ℕ} {update : Mix D → Mix D}

def Preserves (f : Mix D → Mix D) : Prop := ∀ m, IsProb m → IsProb (f m)

theorem iterate_prob [Fintype D] [DecidableEq D] (hM : 1 ≤ M) (hu : Preserves update) (n : ℕ) :
    IsProb (iterate G M update n) := by
  induction n with
  | zero => exact ⟨by simp [iterate],by simp [iterate,mass]⟩
  | succ n ih => exact shrink_prob _ hM (hu _ ih)

theorem iterate_size (G : Gram D) (hM : 1 ≤ M) (update : Mix D → Mix D) (n : ℕ) :
    (iterate G M update n).length ≤ M := by
  cases n
  · exact hM
  · exact shrink_size _ _ _

noncomputable section
variable [DecidableEq V] [DecidableEq D] [Fintype D] (N : TurnNet V D ℚ)

def noise (G : Gram D) (M : ℕ) (update : Mix D → Mix D) (n : ℕ) (S : Finset V) :=
  l1 (mans N (iterate G M update (n+1)) S - mans N (update (iterate G M update n)) S)

def allowance (G : Gram D) (M : ℕ) (update : Mix D → Mix D) : ℕ → Finset V → ℝ
  | 0, _ => 1
  | n+1, S => allowance G M update n S / 2 + noise N G M update n S

def delta (G : Gram D) (M : ℕ) (update : Mix D → Mix D) (n : ℕ) (S : Finset V) :=
  min 1 (allowance N G M update n S)

theorem allowance_nonneg (G : Gram D) (M : ℕ) (update : Mix D → Mix D) (n : ℕ) (S : Finset V) :
    0 ≤ allowance N G M update n S := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih => exact add_nonneg (by positivity : 0 ≤ allowance N G M update n S / 2) (l1_nonneg _)

theorem delta_range (G : Gram D) (M : ℕ) (update : Mix D → Mix D) (n : ℕ) (S : Finset V) :
    0 ≤ delta N G M update n S ∧ delta N G M update n S ≤ 2 :=
  ⟨le_min zero_le_one (allowance_nonneg _ _ _ _ _ _), (min_le_left _ _).trans (by norm_num)⟩

theorem iterate_gap {S : Finset V} {r : Rule D} {x y : D → ℝ}
    (hM : 1 ≤ M) (hu : Preserves update) (hr : r.Valid)
    (hx : ∀ m, IsProb m → mans N (update m) S = r.step x (mans N m S))
    (hy : ∀ c, |y c| ≤ 1) (hp : |r.price y| ≤ 1/3) (n : ℕ) :
    gap (mans N (iterate G M update n) S) (r.solve y) ≤
      gap x y / (1 - |r.price y|) + delta N G M update n S := by
  have hn : 0 < 1 - |r.price y| := by linarith
  have hb (k : ℕ) := l1_mans_le_one N (iterate_prob (G := G) hM hu k) S
  have h0 (k : ℕ) := gap_le (hb k) (Rule.solution_bound hr hy hp)
  have h1 := gap_nonneg x y
  rw [delta,← min_add_add_left]
  refine le_min ((h0 n).trans (le_add_of_nonneg_left (by positivity))) ?_
  induction n with
  | zero => exact (h0 0).trans (le_add_of_nonneg_left (by positivity))
  | succ n ih =>
    have ha := hr.advance (u := mans N (iterate G M update (n+1)) S) (x := x) hp (hb n)
    rw [← hx _ (iterate_prob hM hu n)] at ha
    have hw := mul_le_mul_of_nonneg_left ih (abs_nonneg (r.price y))
    have hh := div_mul_cancel₀ (gap x y) hn.ne'
    have hc := mul_le_mul_of_nonneg_right (show |r.price y| ≤ 1/2 by linarith) (allowance_nonneg N G M update n S)
    rw [allowance]
    unfold noise
    linarith only [ha,hw,hh,hc]

variable [Fintype V] {μ : Finset V → ℝ}

theorem allowance_sq (hμ : ∀ S, 0 ≤ μ S) (h1 : ∑ S, μ S ≤ 1)
    (hG : Represents N μ G) (hM : 1 ≤ M) (hu : Preserves update) (n : ℕ) :
    ∑ S, μ S * allowance N G M update n S ^ 2 ≤
      (1/2:ℝ)^n + 4 * ((Fintype.card D:ℝ) / M) := by
  induction n with
  | zero =>
    simp only [allowance,one_pow,mul_one,pow_zero]
    exact h1.trans (le_add_of_nonneg_right (by positivity))
  | succ n ih =>
    have hc : ∑ S, μ S * noise N G M update n S ^ 2 ≤ (Fintype.card D:ℝ) / M :=
      shrink_error N hμ h1 hG hM (hu _ (iterate_prob hM hu n))
    calc
      _ ≤ (1/2:ℝ) * ∑ S, μ S * allowance N G M update n S ^ 2 +
          2 * ∑ S, μ S * noise N G M update n S ^ 2 := by
        rw [mul_sum,mul_sum,← sum_add_distrib]
        refine sum_le_sum fun S _ => ?_
        rw [allowance]
        linarith only [mul_nonneg (hμ S) (sq_nonneg
          (allowance N G M update n S / 2 - noise N G M update n S))]
      _ ≤ _ := by rw [pow_succ]; linarith only [ih,hc]

theorem delta_sq (hμ : ∀ S, 0 ≤ μ S) (h1 : ∑ S, μ S ≤ 1)
    (hG : Represents N μ G) (hM : 1 ≤ M) (hu : Preserves update) (n : ℕ) :
    ∑ S, μ S * delta N G M update n S ^ 2 ≤
      (1/2:ℝ)^n + 4 * ((Fintype.card D:ℝ) / M) := by
  refine le_trans (sum_le_sum ?_) (allowance_sq N hμ h1 hG hM hu n)
  exact fun S _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (delta_range N G M update n S).1 (min_le_right _ _) 2) (hμ S)

#print axioms iterate_gap
#print axioms delta_sq
end
end CriticalCounting.Threshold.Spin
