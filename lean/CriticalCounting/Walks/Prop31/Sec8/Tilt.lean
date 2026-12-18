import CriticalCounting.Walks.Prop31.Sec8.Unroll
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sec8/Tilt: tilting along a stopped path and the event estimate (B3 S8.16, (eq:event))

Lane L8. Paper (§8, proof of Lemma 8.1, tex 661–664):

> To prove (eq:event), multiply each factor by `h_i^θ` or `h_i^{σ_1}` respectively, where `h_i` is
> the ratio of the event's conditional probability at child and parent, one if the denominator is
> zero. Then `E_i h_i = 1`, `0 ≤ h_i ≤ d`, and the ratios telescope to `1/p` on the event. Apply the
> forward conclusion of Lemma 7.1 to these modified products.

Formalization on L4's tree (`stop`, root `v`, fuel `n`). For an event `E` (a `{0,1}`-valued
function of the terminal node), `condP y` is its conditional probability from `y` (with the
remaining fuel) and `tilt y i = condP (y·i) / condP y` (one if `condP y = 0`).

* `tilt_nonneg`, `tilt_le_d`, `tilt_sum` (**S8.16**: `0 ≤ h_i ≤ d`, `Σ_i h_i = d` at rows);
* `tE_mono_reach`: monotonicity of `tE` using only *reachable* terminal nodes;
* `telescope`: along a reachable path with `condP > 0`, `Π h = condP / p`;
* **`event_bound`** ((eq:event) from Lemma 7.1 forward): if the tilted rows `Rt` (with
  `opS^{Rt}_i = h_i^κ · opS^R_i`) satisfy L4's `RHyp`, then for the forward process `X` of `R`,
  `E[𝟙_E ‖X_σ‖²] ≤ p^{2κ} (32C/c) ‖X_v‖²`, `p = P(E)`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real

namespace CriticalCounting.Walks.Prop31.Sec8

open Transport

variable {d : ℕ} {ι : Type} [Fintype ι] {w : ι → ℝ}

/-- Conditional probability of the event `E` from `y` (remaining fuel). -/
def condP (stop : Word d → Bool) (E : Word d → ℝ) (v : Word d) (n : ℕ) (y : Word d) : ℝ :=
  tE stop E y (n + v.length - y.length)

/-- The tilting ratio `h_i(y)`. -/
def tilt (stop : Word d → Bool) (E : Word d → ℝ) (v : Word d) (n : ℕ) (y : Word d) (i : Fin d) :
    ℝ :=
  if 0 < condP stop E v n y then condP stop E v n (y ++ [i]) / condP stop E v n y else 1

/-- Scalar path product. -/
def sPath (h : Word d → Fin d → ℝ) : Word d → List (Fin d) → ℝ
  | _, [] => 1
  | y, i :: x => h y i * sPath h (y ++ [i]) x

lemma sPath_append (h : Word d → Fin d → ℝ) :
    ∀ (x : List (Fin d)) (y : Word d) (i : Fin d), sPath h y (x ++ [i]) = sPath h y x * h (y ++ x) i
  | [], y, i => by simp [sPath]
  | j :: x, y, i => by
    simp only [List.cons_append, sPath]
    rw [sPath_append h x (y ++ [j]) i]
    simp [mul_assoc]

lemma sPath_nonneg {h : Word d → Fin d → ℝ} (hh : ∀ y i, 0 ≤ h y i) :
    ∀ (x : List (Fin d)) (y : Word d), 0 ≤ sPath h y x
  | [], _ => by simp [sPath]
  | j :: x, y => by simp only [sPath]; exact mul_nonneg (hh _ _) (sPath_nonneg hh x _)

variable (stop : Word d → Bool) {E : Word d → ℝ}

lemma condP_nonneg (hE : ∀ y, 0 ≤ E y) (v : Word d) (n : ℕ) (y : Word d) :
    0 ≤ condP stop E v n y := tE_nonneg' _ hE _ _

lemma condP_row (v x : Word d) (n : ℕ) (hx : x.length < n) (hs : stop (v ++ x) = false) :
    condP stop E v n (v ++ x) = (∑ i, condP stop E v n (v ++ x ++ [i])) / d := by
  unfold condP
  have e1 : n + v.length - (v ++ x).length = (n - x.length - 1) + 1 := by simp; omega
  have e2 : ∀ i : Fin d, n + v.length - (v ++ x ++ [i]).length = n - x.length - 1 := by
    intro i; simp; omega
  rw [e1, tE_succ_of_not stop _ hs]
  simp only [e2]

lemma tilt_nonneg (hE : ∀ y, 0 ≤ E y) (v : Word d) (n : ℕ) (y : Word d) (i : Fin d) :
    0 ≤ tilt stop E v n y i := by
  unfold tilt; split_ifs with h
  · exact div_nonneg (condP_nonneg stop hE v n _) h.le
  · norm_num

/-- `Σ_i h_i = d` at rows. -/
lemma tilt_sum (hd : 2 ≤ d) (v x : Word d) (n : ℕ) (hx : x.length < n)
    (hs : stop (v ++ x) = false) : ∑ i, tilt stop E v n (v ++ x) i = d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  unfold tilt
  split_ifs with h
  · rw [← sum_div, div_eq_iff h.ne']
    have := condP_row stop v x n hx hs (E := E)
    rw [this]; field_simp
  · simp

/-- `h_i ≤ d` at rows. -/
lemma tilt_le_d (hd : 2 ≤ d) (hE : ∀ y, 0 ≤ E y) (v x : Word d) (n : ℕ) (hx : x.length < n)
    (hs : stop (v ++ x) = false) (i : Fin d) : tilt stop E v n (v ++ x) i ≤ d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  unfold tilt
  split_ifs with h
  · rw [div_le_iff₀ h, condP_row stop v x n hx hs, mul_div_cancel₀ _ hd0.ne']
    exact single_le_sum (f := fun j => condP stop E v n (v ++ x ++ [j]))
      (fun j _ => condP_nonneg stop hE v n _) (mem_univ i)
  · exact_mod_cast (by omega : 1 ≤ d)

/-- Monotonicity of `tE` using only reachable terminal nodes (all proper prefixes are rows). -/
lemma tE_mono_reach {g g' : Word d → ℝ} :
    ∀ {n : ℕ} {v : Word d},
    (∀ x : Word d, x.length ≤ n → (x.length = n ∨ stop (v ++ x) = true) →
      (∀ k < x.length, stop (v ++ x.take k) = false) → g (v ++ x) ≤ g' (v ++ x)) →
    tE stop g v n ≤ tE stop g' v n
  | 0, v, h => by simpa using h [] le_rfl (Or.inl rfl) (by simp)
  | n + 1, v, h => by
    by_cases hs : stop v = true
    · rw [tE_of_stop stop hs, tE_of_stop stop hs]
      simpa using h [] (by simp) (Or.inr (by simpa using hs)) (by simp)
    · have hsf : stop v = false := by simpa using hs
      rw [tE_succ_of_not stop _ hsf, tE_succ_of_not stop _ hsf]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      refine sum_le_sum fun i _ => tE_mono_reach (fun x hx ht hp => ?_)
      have := h ([i] ++ x) (by simp; omega) (by
        rcases ht with ht | ht
        · left; simp; omega
        · right; simpa using ht) (by
        intro k hk
        cases k with
        | zero => simpa using hsf
        | succ k =>
          have := hp k (by simp at hk; omega)
          simpa [List.take_succ_cons] using this)
      simpa using this

/-- Telescoping of the tilts along a reachable path. -/
lemma telescope (hd : 2 ≤ d) (hE : ∀ y, 0 ≤ E y) (v : Word d) (n : ℕ)
    (hp : 0 < condP stop E v n v) :
    ∀ x : Word d, x.length ≤ n → (∀ k < x.length, stop (v ++ x.take k) = false) →
      0 < condP stop E v n (v ++ x) →
      sPath (tilt stop E v n) v x = condP stop E v n (v ++ x) / condP stop E v n v := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  intro x
  induction x using List.reverseRecOn with
  | nil => intro _ _ _; simp [sPath, div_self hp.ne']
  | append_singleton x i ih =>
    intro hx hpre hpos
    have hxn : x.length < n := by simp at hx; omega
    have hsx : stop (v ++ x) = false := by
      have := hpre x.length (by simp); simpa [List.take_append_of_le_length] using this
    have hrow := condP_row stop (E := E) v x n hxn hsx
    have hposx : 0 < condP stop E v n (v ++ x) := by
      rw [hrow]
      apply div_pos _ hd0
      have := single_le_sum (f := fun j => condP stop E v n (v ++ x ++ [j]))
        (fun j _ => condP_nonneg stop hE v n _) (mem_univ i)
      have hpos' : 0 < condP stop E v n (v ++ x ++ [i]) := by simpa using hpos
      linarith
    have ih' := ih (by omega) (fun k hk => by
      have := hpre k (by simp; omega)
      rwa [List.take_append_of_le_length (by omega)] at this) hposx
    rw [sPath_append, ih']
    unfold tilt
    rw [if_pos hposx]
    simp only [List.append_assoc]
    field_simp

/-- **(eq:event) from Lemma 7.1 (forward).** -/
theorem event_bound (hd : 2 ≤ d) (hw : ∀ x, 0 ≤ w x) (hE01 : ∀ y, E y = 0 ∨ E y = 1)
    {R Rt : Word d → Row d ι} {κ : ℝ} (hκ : 0 < κ) (v : Word d) (n : ℕ)
    (hRt : ∀ x : Word d, x.length < n → stop (v ++ x) = false → ∀ i u,
      (Rt (v ++ x)).opS i u = (((tilt stop E v n (v ++ x) i) ^ κ : ℝ) : ℂ) • (R (v ++ x)).opS i u)
    {C c γ : ℝ} (hRH : RHyp w C c γ stop Rt v n) (hC : 1 ≤ C) (hc : 0 < c) (hc1 : c ≤ 1)
    (hγ0 : 0 ≤ γ) (hsm : T71Small n C c γ) {X : Word d → ι → ℂ}
    (hX : ∀ x : Word d, x.length < n → stop (v ++ x) = false → ∀ i,
      X (v ++ x ++ [i]) = (R (v ++ x)).opS i (X (v ++ x))) :
    tE stop (fun y => E y * nsq w (X y)) v n ≤
      condP stop E v n v ^ (2 * κ) * (32 * C / c) * nsq w (X v) := by
  have : NeZero d := ⟨by omega⟩
  have hE : ∀ y, 0 ≤ E y := fun y => by rcases hE01 y with h | h <;> rw [h] <;> norm_num
  set p := condP stop E v n v with hpdef
  have hp0 : 0 ≤ p := condP_nonneg stop hE v n v
  set T : Word d → ℝ := fun y => sPath (tilt stop E v n) v (y.drop v.length) with hTdef
  have hT0 : ∀ y, 0 ≤ T y := fun y => sPath_nonneg (tilt_nonneg stop hE v n) _ _
  -- the tilted process
  set Xt : Word d → ι → ℂ := fun y => (((T y) ^ κ : ℝ) : ℂ) • X y with hXt
  have hXt_root : Xt v = X v := by
    simp [hXt, hTdef, sPath]
  have hXtrec : ∀ x : Word d, x.length < n → stop (v ++ x) = false → ∀ i,
      Xt (v ++ x ++ [i]) = (Rt (v ++ x)).opS i (Xt (v ++ x)) := by
    intro x hx hs i
    have hTi : T (v ++ x ++ [i]) = T (v ++ x) * tilt stop E v n (v ++ x) i := by
      simp only [hTdef, List.append_assoc, List.drop_left]
      rw [sPath_append]
    have hlin : ∀ (a : ℂ) (u : ι → ℂ), (R (v ++ x)).opS i (a • u) = a • (R (v ++ x)).opS i u := by
      intro a u
      simp only [Row.opS, dg_smul, map_smul, smul_add]
    simp only [hXt]
    rw [hRt x hx hs, hX x hx hs, hTi, Real.mul_rpow (hT0 _) (tilt_nonneg stop hE v n _ _),
      hlin, smul_smul, Complex.ofReal_mul, mul_comm]
  have hfwd := forward' hRH hC hc hc1 hγ0 hsm hXtrec
  rw [hXt_root] at hfwd
  -- pointwise comparison at reachable terminals
  have hpt : ∀ x : Word d, x.length ≤ n → (x.length = n ∨ stop (v ++ x) = true) →
      (∀ k < x.length, stop (v ++ x.take k) = false) →
      E (v ++ x) * nsq w (X (v ++ x)) ≤ p ^ (2 * κ) * nsq w (Xt (v ++ x)) := by
    intro x hx ht hpre
    rcases hE01 (v ++ x) with h0 | h1
    · rw [h0, zero_mul]
      exact mul_nonneg (Real.rpow_nonneg hp0 _) (nsq_nonneg hw _)
    · have hterm : condP stop E v n (v ++ x) = 1 := by
        unfold condP
        rcases ht with ht | ht
        · have : n + v.length - (v ++ x).length = 0 := by simp; omega
          rw [this]; simpa using h1
        · rw [tE_of_stop stop ht]; exact h1
      have hpos : 0 < condP stop E v n (v ++ x) := by rw [hterm]; norm_num
      -- p > 0 by telescoping positivity
      have hppos : 0 < p := by
        have key : ∀ k, k ≤ x.length → 0 < condP stop E v n (v ++ x.take (x.length - k)) := by
          intro k
          induction k with
          | zero => intro _; simpa using hpos
          | succ k ih =>
            intro hk
            have hpos' := ih (by omega)
            set m := x.length - (k + 1)
            have hm : m < x.length := by omega
            have hsx := hpre m hm
            have hlen : (x.take m).length = m := by simp; omega
            have hrow := condP_row stop (E := E) v (x.take m) n (by rw [hlen]; omega) hsx
            have htake : x.take (x.length - k) = x.take m ++ [x[m]] := by
              rw [show x.length - k = m + 1 by omega]
              exact (List.take_concat_get' x m hm).symm
            rw [htake, ← List.append_assoc] at hpos'
            rw [hrow]
            apply div_pos _ (by exact_mod_cast (by omega : 0 < d))
            have := single_le_sum (f := fun j => condP stop E v n (v ++ x.take m ++ [j]))
              (fun j _ => condP_nonneg stop hE v n _) (mem_univ x[m])
            linarith
        have := key x.length le_rfl
        simpa using this
      have htel := telescope stop hd hE v n hppos x hx hpre hpos
      rw [hterm] at htel
      have hTx : T (v ++ x) = 1 / p := by simp only [hTdef, List.drop_left]; exact htel
      rw [h1, one_mul]
      simp only [hXt, nsq_smul, hTx]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      rw [← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have e : κ * ((2 : ℕ) : ℝ) = 2 * κ := by push_cast; ring
      rw [e, ← Real.mul_rpow hp0 (by positivity), mul_one_div_cancel hppos.ne', Real.one_rpow,
        one_mul]
  have h1 := tE_mono_reach stop (g := fun y => E y * nsq w (X y))
    (g' := fun y => p ^ (2 * κ) * nsq w (Xt y)) (n := n) (v := v) hpt
  rw [tE_mul_left] at h1
  calc tE stop (fun y => E y * nsq w (X y)) v n ≤ p ^ (2 * κ) * tE stop (fun y => nsq w (Xt y)) v n := h1
    _ ≤ p ^ (2 * κ) * (32 * C / c * nsq w (X v)) :=
        mul_le_mul_of_nonneg_left hfwd (Real.rpow_nonneg hp0 _)
    _ = _ := by ring

end CriticalCounting.Walks.Prop31.Sec8
