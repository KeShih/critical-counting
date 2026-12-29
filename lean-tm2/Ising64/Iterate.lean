import Ising64.Error
import Ising64.Noise

/-! A branch update with a balanced merge in every iteration. -/
namespace CriticalCounting.Threshold.Spin.Fast
open Finset CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists
open CriticalCounting.Walks.Ising.TurnNet (l1)

variable {D V : Type} (b : ℕ)

def iterate (G : Gram D) (M : ℕ) (update : Mix D → Mix D) : ℕ → Mix D
  | 0 => [(1,[])]
  | n+1 => batch G M b (update (iterate G M update n))

variable {G : Gram D} {M : ℕ} {update : Mix D → Mix D}

theorem iterate_prob [Fintype D] [DecidableEq D] (hM : 1 ≤ M) (hu : Preserves update) (n : ℕ) :
    IsProb (iterate b G M update n) := by
  induction n with
  | zero => exact ⟨by simp [iterate],by simp [iterate,mass]⟩
  | succ n ih => exact batch_prob _ hM (hu _ ih) b

theorem iterate_size (G : Gram D) (hM : 1 ≤ M) (update : Mix D → Mix D) (n : ℕ) :
    (iterate b G M update n).length ≤ M := by
  cases n
  · exact hM
  · exact batch_size _ _ _ _

noncomputable section
variable [DecidableEq V] [DecidableEq D] [Fintype D] (N : TurnNet V D ℚ)

def noise (G : Gram D) (M : ℕ) (update : Mix D → Mix D) (n : ℕ) (S : Finset V) :=
  l1 (mans N (iterate b G M update (n+1)) S - mans N (update (iterate b G M update n)) S)

def allowance (G : Gram D) (M : ℕ) (update : Mix D → Mix D) : ℕ → Finset V → ℝ
  | 0, _ => 1
  | n+1, S => allowance G M update n S / 2 + noise b N G M update n S

def delta (G : Gram D) (M : ℕ) (update : Mix D → Mix D) (n : ℕ) (S : Finset V) :=
  min 2 (allowance b N G M update n S)

theorem allowance_nonneg (G : Gram D) (M : ℕ) (update : Mix D → Mix D) (n : ℕ) (S : Finset V) :
    0 ≤ allowance b N G M update n S := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih => exact add_nonneg (by positivity : 0 ≤ allowance b N G M update n S / 2) (l1_nonneg _)

theorem delta_range (G : Gram D) (M : ℕ) (update : Mix D → Mix D) (n : ℕ) (S : Finset V) :
    0 ≤ delta b N G M update n S ∧ delta b N G M update n S ≤ 2 :=
  ⟨le_min (by norm_num) (allowance_nonneg _ _ _ _ _ _ _), min_le_left _ _⟩

theorem iterate_err {S : Finset V} {r : Rule D} {x y : D → ℝ}
    (hM : 1 ≤ M) (hu : Preserves update) (hr : r.Valid)
    (hx : ∀ m, IsProb m → mans N (update m) S = r.step x (mans N m S))
    (hy : l1 (r.solve y) ≤ 1) (hp : |r.price y| ≤ 1/3) (n : ℕ) :
    err (mans N (iterate b G M update n) S) (r.solve y) ≤
      err x y / (1 - |r.price y|) + delta b N G M update n S := by
  have hn : 0 < 1 - |r.price y| := by linarith
  have hb (k : ℕ) := l1_mans_le_one N (iterate_prob b (G := G) hM hu k) S
  have h0 (k : ℕ) : err (mans N (iterate b G M update k) S) (r.solve y) ≤ 2 := by
    refine (l1_sub _ _).trans ?_
    linarith only [hb k,hy]
  have h1 := err_nonneg x y
  rw [delta,← min_add_add_left]
  refine le_min ((h0 n).trans (le_add_of_nonneg_left (by positivity))) ?_
  induction n with
  | zero =>
    have h : (1:ℝ) ≤ err x y / (1-|r.price y|) + 1 := le_add_of_nonneg_left (div_nonneg h1 hn.le)
    rw [iterate,allowance]
    simpa [err,mans_cons,l1] using hy.trans h
  | succ n ih =>
    have ha := advance (u := mans N (iterate b G M update (n+1)) S) (x := x) hr hp (hb n)
    rw [← hx _ (iterate_prob b hM hu n)] at ha
    have hw := mul_le_mul_of_nonneg_left ih (abs_nonneg (r.price y))
    have hh := div_mul_cancel₀ (err x y) hn.ne'
    have hc := mul_le_mul_of_nonneg_right (show |r.price y| ≤ 1/2 by linarith) (allowance_nonneg b N G M update n S)
    rw [allowance]
    unfold noise
    linarith only [ha,hw,hh,hc]

variable [Fintype V] {μ : Finset V → ℝ}

theorem allowance_sq (hμ : ∀ S, 0 ≤ μ S) (h1 : ∑ S, μ S ≤ 1)
    (hG : Represents N μ G) (hM : 1 ≤ M) (hu : Preserves update) (n : ℕ) :
    ∑ S, μ S * allowance b N G M update n S ^ 2 ≤
      (1/2:ℝ)^n + 4 * ((Fintype.card D:ℝ) * (((b:ℝ)+1)^2 / M)) := by
  induction n with
  | zero =>
    simp only [allowance,one_pow,mul_one,pow_zero]
    exact h1.trans (le_add_of_nonneg_right (by positivity))
  | succ n ih =>
    have hc : ∑ S, μ S * noise b N G M update n S ^ 2 ≤ (Fintype.card D:ℝ) * (((b:ℝ)+1)^2 / M) :=
      batch_error N hμ h1 hG hM (hu _ (iterate_prob b hM hu n)) b
    calc
      _ ≤ (1/2:ℝ) * ∑ S, μ S * allowance b N G M update n S ^ 2 +
          2 * ∑ S, μ S * noise b N G M update n S ^ 2 := by
        rw [mul_sum,mul_sum,← sum_add_distrib]
        refine sum_le_sum fun S _ => ?_
        rw [allowance]
        linarith only [mul_nonneg (hμ S) (sq_nonneg
          (allowance b N G M update n S / 2 - noise b N G M update n S))]
      _ ≤ _ := by rw [pow_succ]; linarith only [ih,hc]

theorem delta_sq (hμ : ∀ S, 0 ≤ μ S) (h1 : ∑ S, μ S ≤ 1)
    (hG : Represents N μ G) (hM : 1 ≤ M) (hu : Preserves update) (n : ℕ) :
    ∑ S, μ S * delta b N G M update n S ^ 2 ≤
      (1/2:ℝ)^n + 4 * ((Fintype.card D:ℝ) * (((b:ℝ)+1)^2 / M)) := by
  refine le_trans (sum_le_sum ?_) (allowance_sq b N hμ h1 hG hM hu n)
  exact fun S _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (delta_range b N G M update n S).1 (min_le_right _ _) 2) (hμ S)

#print axioms iterate_err
#print axioms delta_sq
end
end CriticalCounting.Threshold.Spin.Fast
