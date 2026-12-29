import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Restricted visits: the entropy step, in an elementary form (Appendix C.1)

Paper, Appendix C.1, end of the proof of "restricted visits":

> The law conditioned on survival to `k`, of mass `p > 0`, has relative entropy `log(1/p)`
> against the raw law. Each window contributes at least its raw collision probability by
> conditioning away that event; chain rule counts each one-step entropy at most `l` times. The
> tail follows [...]

The conclusion of this step is: if along every surviving word the raw collision probabilities
of the next-`l`-step windows add up to at least `β`, then the survival mass is
`p ≤ e^{−β/l}` (since `log(1/p) ≥ β/l`). This file proves exactly that conclusion for an
abstract process (`entropy_step`), by an elementary route instead of relative entropy: split
the windows into the `l` residue classes of their starting times (windows in one class are
disjoint), show that `1_{no bad window} · exp(Σ_class c_t)` has expectation `≤ 1` (a
supermartingale, `(1 − c) e^{c} ≤ 1`), and average the `l` classes with Jensen's inequality
for `exp`.

## Setting

* Letters from a finite type `α`; words are lists, oldest letter first; a kernel
  `κ : List α → α → ℝ` (`IsKernel`: nonnegative, total mass one) gives the next letter given the
  history; `ex κ n w F` is the expectation of `F` after `n` more letters from history `w`.
* `bad t h`: the window starting at time `t` is bad (a collision), decided by the history `h` of
  length `t + l`; `cw κ l bad t h = ex κ l h 1_{bad t}`: its raw probability given the history
  `h` of length `t`.

## Main result

* `entropy_step`: if every word `ω` of length `T` in the event `A` has no bad window and
  `Σ_{t + l ≤ T} c_t(ω|_t) ≥ β`, then `P(A) ≤ e^{−β/l}`.

## Deviations

* Relative entropy and the chain rule are replaced by the supermartingale/Jensen argument
  above (same conclusion, no information theory).
* The alphabet is finite (for the paper's application the letters are the raw steps or the
  capped excursions of the traced walk). The collision lower bound (the paper's
  `((d − 1)(k − 1) − 2Δ − Δm/l)/(2d) − l`) and the trace construction are not formalized.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real

namespace CriticalCounting.HardCore.Walk.Entropy

variable {α : Type*} [Fintype α]

/-- A Markov kernel on histories. -/
structure IsKernel (κ : List α → α → ℝ) : Prop where
  nonneg : ∀ w a, 0 ≤ κ w a
  sum_one : ∀ w, ∑ a, κ w a = 1

/-- The expectation of `F` after `n` more letters drawn from the history `w`. -/
def ex (κ : List α → α → ℝ) : ℕ → List α → (List α → ℝ) → ℝ
  | 0, w, F => F w
  | n + 1, w, F => ∑ a, κ w a * ex κ n (w ++ [a]) F

variable {κ : List α → α → ℝ}

lemma ex_congr (n : ℕ) (w : List α) {F F' : List α → ℝ}
    (h : ∀ u : List α, u.length = n → F (w ++ u) = F' (w ++ u)) : ex κ n w F = ex κ n w F' := by
  induction n generalizing w with
  | zero => simpa [ex] using h [] rfl
  | succ n ih =>
    simp only [ex]
    refine sum_congr rfl fun a _ => ?_
    rw [ih (w ++ [a]) fun u hu => by
      simpa [List.append_assoc] using h (a :: u) (by simp [hu])]

lemma ex_mono (hκ : IsKernel κ) (n : ℕ) (w : List α) {F F' : List α → ℝ}
    (h : ∀ u : List α, u.length = n → F (w ++ u) ≤ F' (w ++ u)) : ex κ n w F ≤ ex κ n w F' := by
  induction n generalizing w with
  | zero => simpa [ex] using h [] rfl
  | succ n ih =>
    simp only [ex]
    refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hκ.nonneg w a)
    exact ih (w ++ [a]) fun u hu => by
      simpa [List.append_assoc] using h (a :: u) (by simp [hu])

lemma ex_const (hκ : IsKernel κ) (n : ℕ) (w : List α) (c : ℝ) : ex κ n w (fun _ => c) = c := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => simp only [ex, ih, ← sum_mul, hκ.sum_one, one_mul]

lemma ex_mul_const (n : ℕ) (w : List α) (c : ℝ) (F : List α → ℝ) :
    ex κ n w (fun ω => c * F ω) = c * ex κ n w F := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    simp only [ex, ih, mul_sum]
    refine sum_congr rfl fun a _ => by ring

lemma ex_sub (n : ℕ) (w : List α) (F G : List α → ℝ) :
    ex κ n w (fun ω => F ω - G ω) = ex κ n w F - ex κ n w G := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    simp only [ex, ih, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => by ring

lemma ex_sum {ι : Type*} (s : Finset ι) (n : ℕ) (w : List α) (F : ι → List α → ℝ) :
    ex κ n w (fun ω => ∑ i ∈ s, F i ω) = ∑ i ∈ s, ex κ n w (F i) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    simp only [ex, ih, mul_sum]
    rw [sum_comm]

lemma ex_nonneg (hκ : IsKernel κ) (n : ℕ) (w : List α) {F : List α → ℝ}
    (h : ∀ u : List α, u.length = n → 0 ≤ F (w ++ u)) : 0 ≤ ex κ n w F := by
  have := ex_mono hκ n w (F := fun _ => 0) (F' := F) (by simpa using h)
  rwa [ex_const hκ] at this

/-- The tower property. -/
lemma ex_add (n m : ℕ) (w : List α) (F : List α → ℝ) :
    ex κ (n + m) w F = ex κ n w (fun w' => ex κ m w' F) := by
  induction n generalizing w with
  | zero => simp [ex]
  | succ n ih =>
    rw [show n + 1 + m = (n + m) + 1 by omega]
    simp only [ex, ih]

/-! ### Windows -/

variable (κ) (l : ℕ) (bad : ℕ → List α → Prop) [∀ t, DecidablePred (bad t)]

/-- The raw probability, given the history `h` (of length `t`), that the window starting at
`t` is bad. -/
def cw (t : ℕ) (h : List α) : ℝ := ex κ l h (fun h' => if bad t h' then 1 else 0)

/-- The product over the windows starting at `s, s + l, …, s + (N − 1) l` of
`1_{not bad} · exp(c_t)`. -/
def winProd (s N : ℕ) (ω : List α) : ℝ :=
  ∏ i ∈ range N, ((if bad (s + i * l) (ω.take (s + (i + 1) * l)) then 0 else 1) *
    exp (cw κ l bad (s + i * l) (ω.take (s + i * l))))

variable {κ l bad}

lemma winProd_nonneg (s N : ℕ) (ω : List α) : 0 ≤ winProd κ l bad s N ω :=
  prod_nonneg fun i _ => mul_nonneg (by split_ifs <;> norm_num) (exp_pos _).le

lemma cw_le_one (hκ : IsKernel κ) (t : ℕ) (h : List α) : cw κ l bad t h ≤ 1 := by
  have := ex_mono hκ l h (F := fun h' => if bad t h' then (1 : ℝ) else 0) (F' := fun _ => 1)
    (fun u _ => by split_ifs <;> norm_num)
  rwa [ex_const hκ] at this

/-- **One residue class is a supermartingale:** `E[Π_windows 1_{not bad} e^{c_t}] ≤ 1`. -/
theorem ex_winProd_le (hκ : IsKernel κ) (N R : ℕ) :
    ∀ (s : ℕ) (w : List α), w.length = s → ex κ (N * l + R) w (winProd κ l bad s N) ≤ 1 := by
  induction N with
  | zero =>
    intro s w _
    have h1 : winProd κ l bad s 0 = fun _ => 1 := by funext ω; simp [winProd]
    rw [zero_mul, zero_add, h1, ex_const hκ]
  | succ N ih =>
    intro s w hw
    rw [show (N + 1) * l + R = l + (N * l + R) by ring, ex_add]
    -- the first window factor is constant once the first `l` letters are drawn
    have hstep : ∀ u : List α, u.length = l →
        ex κ (N * l + R) (w ++ u) (winProd κ l bad s (N + 1)) ≤
          (if bad s (w ++ u) then 0 else 1) * exp (cw κ l bad s w) := by
      intro u hu
      have hfac : ex κ (N * l + R) (w ++ u) (winProd κ l bad s (N + 1)) =
          ex κ (N * l + R) (w ++ u) (fun ω => ((if bad s (w ++ u) then 0 else 1) *
            exp (cw κ l bad s w)) * winProd κ l bad (s + l) N ω) := by
        refine ex_congr _ _ fun v _ => ?_
        simp only [winProd]
        rw [prod_range_succ', mul_comm]
        have h1 : (w ++ u ++ v).take (s + l) = w ++ u := by
          rw [List.take_left']; simp [hw, hu]
        have h2 : (w ++ u ++ v).take s = w := by
          rw [List.append_assoc, List.take_left']; simp [hw]
        congr 1
        · rw [show s + (0 + 1) * l = s + l by ring, show s + 0 * l = s by ring, h1, h2]
        · refine prod_congr rfl fun i _ => ?_
          rw [show s + l + i * l = s + (i + 1) * l by ring,
            show s + l + (i + 1) * l = s + (i + 1 + 1) * l by ring]
      rw [hfac, ex_mul_const]
      have hpos : 0 ≤ (if bad s (w ++ u) then (0 : ℝ) else 1) * exp (cw κ l bad s w) :=
        mul_nonneg (by split_ifs <;> norm_num) (exp_pos _).le
      calc _ ≤ ((if bad s (w ++ u) then 0 else 1) * exp (cw κ l bad s w)) * 1 :=
            mul_le_mul_of_nonneg_left (ih (s + l) (w ++ u) (by simp [hw, hu])) hpos
        _ = _ := mul_one _
    calc ex κ l w (fun w' => ex κ (N * l + R) w' (winProd κ l bad s (N + 1)))
        ≤ ex κ l w (fun w' => (if bad s w' then 0 else 1) * exp (cw κ l bad s w)) :=
          ex_mono hκ l w fun u hu => hstep u hu
      _ = exp (cw κ l bad s w) * (1 - cw κ l bad s w) := by
          rw [show (fun w' => (if bad s w' then (0 : ℝ) else 1) * exp (cw κ l bad s w)) =
              fun w' => exp (cw κ l bad s w) * ((fun _ => (1 : ℝ)) w' -
                (fun h' => if bad s h' then (1 : ℝ) else 0) w') by
                funext w'; by_cases hb : bad s w' <;> simp [hb]]
          rw [ex_mul_const, ex_sub, ex_const hκ]
          rfl
      _ ≤ exp (cw κ l bad s w) * exp (-cw κ l bad s w) := by
          refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
          linarith [add_one_le_exp (-cw κ l bad s w)]
      _ = 1 := by rw [← exp_add]; simp

/-! ### Residue classes -/

/-- Number of windows in residue class `r` (starting times `r + i l` with `r + (i + 1) l ≤ T`). -/
def nWin (l T r : ℕ) : ℕ := (T - r) / l

lemma mem_class_iff (hl : 1 ≤ l) {T r i : ℕ} :
    i < nWin l T r ↔ r + i * l + l ≤ T := by
  unfold nWin
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega)]
  constructor
  · intro h; rw [add_mul, one_mul] at h; omega
  · intro h; rw [add_mul, one_mul]; omega

/-- Reindexing the windows by residue class. -/
lemma sum_windows_eq (hl : 1 ≤ l) (T : ℕ) (f : ℕ → ℝ) :
    ∑ t ∈ range (T + 1 - l), f t = ∑ r ∈ range l, ∑ i ∈ range (nWin l T r), f (r + i * l) := by
  rw [sum_sigma']
  refine (sum_bij' (fun p _ => ⟨p % l, p / l⟩) (fun q _ => q.1 + q.2 * l) ?_ ?_ ?_ ?_ ?_)
  · intro t ht
    rw [mem_range] at ht
    simp only [mem_sigma, mem_range]
    have hmod : t % l < l := Nat.mod_lt _ (by omega)
    refine ⟨hmod, (mem_class_iff hl).2 ?_⟩
    have := Nat.mod_add_div t l
    rw [mul_comm] at this
    omega
  · intro q hq
    simp only [mem_sigma, mem_range] at hq ⊢
    have := (mem_class_iff hl).1 hq.2
    omega
  · intro t _
    simp only
    have := Nat.mod_add_div t l
    rw [mul_comm] at this
    exact this
  · intro q hq
    simp only [mem_sigma, mem_range] at hq
    ext
    · simp only; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq.1]
    · simp only
      rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hq.1, zero_add]
  · intro t _
    simp only
    congr 1
    have := Nat.mod_add_div t l
    rw [mul_comm] at this
    exact this.symm

/-- **The entropy step.** If every word `ω` of length `T` in `A` has no bad window and the raw
collision probabilities of its windows add up to at least `β`, then `P(A) ≤ e^{−β/l}`. -/
theorem entropy_step (hκ : IsKernel κ) (hl : 1 ≤ l) (T : ℕ) (A : List α → Prop)
    [DecidablePred A] (β : ℝ)
    (hA : ∀ ω : List α, ω.length = T → A ω →
      (∀ t, t + l ≤ T → ¬ bad t (ω.take (t + l))) ∧
        β ≤ ∑ t ∈ range (T + 1 - l), cw κ l bad t (ω.take t)) :
    ex κ T [] (fun ω => if A ω then 1 else 0) ≤ exp (-(β / l)) := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  -- each residue class has expectation at most one
  have hclass : ∀ r ∈ range l, ex κ T [] (winProd κ l bad r (nWin l T r)) ≤ 1 := by
    intro r _
    by_cases hrT : r ≤ T
    · set M := nWin l T r with hM
      have hT : T = r + (M * l + (T - r - M * l)) := by
        have : M * l ≤ T - r := by rw [hM]; unfold nWin; exact Nat.div_mul_le_self _ _
        omega
      have key : ex κ (r + (M * l + (T - r - M * l))) [] (winProd κ l bad r M) ≤ 1 := by
        rw [ex_add]
        have := ex_mono hκ r [] (F := fun w => ex κ (M * l + (T - r - M * l)) w
          (winProd κ l bad r M)) (F' := fun _ => 1) fun u hu =>
            ex_winProd_le hκ _ _ r _ (by simpa using hu)
        rwa [ex_const hκ] at this
      rwa [← hT] at key
    · have h0 : nWin l T r = 0 := by unfold nWin; rw [Nat.sub_eq_zero_of_le (by omega)]; simp
      have h1 : winProd κ l bad r 0 = fun _ => 1 := by funext ω; simp [winProd]
      rw [h0, h1, ex_const hκ]
  -- the pointwise bound `1_A ≤ e^{−β/l} (1/l) Σ_r X_r`
  have hpt : ∀ u : List α, u.length = T → (if A ([] ++ u) then (1 : ℝ) else 0) ≤
      exp (-(β / l)) * ((1 / (l : ℝ)) * ∑ r ∈ range l, winProd κ l bad r (nWin l T r) ([] ++ u)) := by
    intro u hu
    simp only [List.nil_append]
    split_ifs with hAu
    · obtain ⟨hnb, hβ⟩ := hA u hu hAu
      -- on `A`, every window factor is `exp(c_t)`
      have hX : ∀ r ∈ range l, winProd κ l bad r (nWin l T r) u =
          exp (∑ i ∈ range (nWin l T r), cw κ l bad (r + i * l) (u.take (r + i * l))) := by
        intro r hr
        rw [exp_sum, winProd]
        refine prod_congr rfl fun i hi => ?_
        rw [if_neg, one_mul]
        have := (mem_class_iff hl).1 (mem_range.1 hi)
        have h := hnb (r + i * l) (by omega)
        rwa [show r + i * l + l = r + (i + 1) * l by ring] at h
      rw [sum_congr rfl hX]
      -- Jensen for `exp`
      have hJ := convexOn_exp.map_sum_le (t := range l) (w := fun _ => 1 / (l : ℝ))
        (p := fun r => ∑ i ∈ range (nWin l T r), cw κ l bad (r + i * l) (u.take (r + i * l)))
        (fun _ _ => by positivity) (by rw [sum_const, card_range, nsmul_eq_mul]; field_simp)
        (fun _ _ => Set.mem_univ _)
      simp only [smul_eq_mul, ← mul_sum] at hJ
      have hsum : β ≤ ∑ r ∈ range l,
          ∑ i ∈ range (nWin l T r), cw κ l bad (r + i * l) (u.take (r + i * l)) := by
        rw [← sum_windows_eq hl T (fun t => cw κ l bad t (u.take t))]; exact hβ
      have hmono : exp (β / l) ≤ exp (1 / (l : ℝ) * ∑ r ∈ range l,
          ∑ i ∈ range (nWin l T r), cw κ l bad (r + i * l) (u.take (r + i * l))) := by
        rw [exp_le_exp, one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right hsum hl0.le
      calc (1 : ℝ) = exp (-(β / l)) * exp (β / l) := by rw [← exp_add]; simp
        _ ≤ exp (-(β / l)) * (1 / (l : ℝ) * ∑ r ∈ range l, exp (∑ i ∈ range (nWin l T r),
              cw κ l bad (r + i * l) (u.take (r + i * l)))) :=
            mul_le_mul_of_nonneg_left (hmono.trans hJ) (exp_pos _).le
    · exact mul_nonneg (exp_pos _).le (mul_nonneg (by positivity)
        (sum_nonneg fun r _ => winProd_nonneg _ _ _))
  calc ex κ T [] (fun ω => if A ω then 1 else 0)
      ≤ ex κ T [] (fun ω => exp (-(β / l)) *
          ((1 / (l : ℝ)) * ∑ r ∈ range l, winProd κ l bad r (nWin l T r) ω)) :=
        ex_mono hκ T [] hpt
    _ = exp (-(β / l)) * ((1 / (l : ℝ)) *
          ∑ r ∈ range l, ex κ T [] (winProd κ l bad r (nWin l T r))) := by
        rw [ex_mul_const, ex_mul_const, ex_sum]
    _ ≤ exp (-(β / l)) * ((1 / (l : ℝ)) * ∑ _r ∈ range l, (1 : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (sum_le_sum hclass) (by positivity)) (exp_pos _).le
    _ = exp (-(β / l)) := by
        rw [sum_const, card_range, nsmul_eq_mul, mul_one]; field_simp

end CriticalCounting.HardCore.Walk.Entropy
