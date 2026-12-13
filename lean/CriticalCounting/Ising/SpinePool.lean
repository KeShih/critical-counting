import CriticalCounting.Ising.SpineBatch
import CriticalCounting.Ising.SpineGram
import CriticalCounting.Integration.Ratio

/-!
# Pool all fixed lengths before normalizing a retained Ising row

The *same* greedy list controls the unsigned denominator and signed
numerator at one suffix boundary. The position, length and row sums
below are additive, even if some length buckets have no accepting words.

This is a conditional error theorem. A graph decoder must still show the
cut equalities and the single-row hybrid identity. The use of finite types
in that interface is not a construction or a runtime bound.

Integration notes (review). Scope (review 2026-12-13). This module is arithmetic around the spine route's per-row accounting (IsingSpine.txt §§2, 6). `keep_bounds`/`active_floor`/`kept_cap` prove the dyadic downward rounding of route eq. (2): given the INPUT identity 3d·Σ_ℓ Q_ℓ = Σ_C w(C)·Batch.proposal, we have 0 ≤ b ≤ pre(capLaw,b), pre − b ≤ 2δ, and b>0 ⇒ Σ_ℓ Q_ℓ ≥ γ = δ/max(1,3dξ2^B). Only the sum of the Q_ℓ is constrained; their per-length meaning is a decoder obligation. `pool` is Tape 3 (`Integration.abs_div_sub_div_le`) applied to N length buckets of M slots each, normalized once, with error 2Ne/γ. The per-length split is a design choice beyond the refereed route, which uses a single stopped path with error 2e/γ (N=1 recovers it). `joint_bound`…`hybrid_bound` sum `SpineGram.Cut.replace_both` over boundary states (total prefix mass ≤ 1), L positions and R rows. `Swap`, `Hybrid`, `Bucket` and `Position` are numerical existentials. Their witnesses (Q, J, H, F, Cuts) are not tied to the graph, to the row (a,x), to `capLaw`, to `kept_cap`'s Q or γ, or to each other. `hybrid_query` is therefore `capped_query` with its positive-row premise supplied by such a chain. Two things are decoder obligations hidden in `hy`: identifying the chain's increments with the actual postorder replacements, and identifying its start `mean … capLaw …` with the product of locally normalized laws. `zero_bucket` is not used downstream. SpineBatch's open majors are NOT addressed. The premises 0 ≤ T ≤ 1/8 and 0 ≤ b ≤ T are still assumed (again in `observable_budget`). The bias term Σ_s(exactMass − ξ^{-(k+1)}b) is unbounded: only the single-row rounding loss pre − b ≤ 2δ is proved, and it is not propagated. No corollary yet turns `kept_cap` at all rows into `Down`. The floor in `kept_cap` is a candidate for SpineScalar's missing ancestor floor Q_{b,u} ≥ γ, but it is not linked. No cost model is formalized. N·M is a count of indices, `cap_size` is a real inequality, and the 'sufficient schedule' of the handoff note (δ = 2^{-B-1}, ρ = min(1, ηξ^j/(2·4^j)), the bound on γ^{-1}, polynomiality) is informal apart from `representatives`, `counts`, `cap_size` and `observable_budget`.

Open (review major, carried over from `SpineBatch`): `hybrid_query` still assumes the child-mass premises `0 ≤ T ≤ 1/8`, `0 ≤ b ≤ T`, and the bias term is not bounded; `kept_cap` gives only the local Down condition and the single-row rounding loss.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-pool (sha256 8cf6e9ad...); rechecked here.

Update (integration, 2026-12-13): the rounding-table premises `hd` (Down) and `hr` (pre − z ≤ 2^-B) of `canonical_analytic` are discharged for a compiled rational table built bottom-up over shapes (`SpineCertified.stored_down`, `stored_error`; `stored_query` is `canonical_analytic` without them). The `Pool.Hybrid` premise remains, and it is still satisfiable by R = 0 with est = mean, so `stored_query` certifies the exact signed mean with a computed denominator table, not a sampled estimate. CriticalCounting.lean imports this module.
-/

noncomputable section
open Finset PowerSeries
open CriticalCounting.Integration
set_option linter.unusedSectionVars false
namespace CriticalCounting.Ising.Spine.Pool

variable {N M L R : ℕ} {ζ γ δ ρ : ℝ}

lemma sum_error {f g : Fin N → ℝ} {e : ℝ} (h : ∀ i, |f i - g i| ≤ e) :
    |(∑ i, f i) - ∑ i, g i| ≤ (N : ℝ) * e := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun i _ => h i)

/-- Downward rounding at grid δ. Natural floor already clips negatives to zero. -/
def keep (δ a : ℝ) : ℝ := δ * (⌊(a - δ/2) / δ⌋₊ : ℝ)

theorem keep_bounds {A a : ℝ} (hδ : 0 < δ) (hA : 0 ≤ A) (ha : |a-A| ≤ δ/2) :
    0 ≤ keep δ a ∧ keep δ a ≤ A ∧ A - keep δ a ≤ 2*δ ∧
      (0 < keep δ a → δ ≤ keep δ a) := by
  have he := abs_le.mp ha
  let r := (a - δ/2) / δ
  change 0 ≤ δ * (⌊r⌋₊ : ℝ) ∧ δ * (⌊r⌋₊ : ℝ) ≤ A ∧
    A - δ * (⌊r⌋₊ : ℝ) ≤ 2*δ ∧ (0 < δ * (⌊r⌋₊ : ℝ) → δ ≤ δ * (⌊r⌋₊ : ℝ))
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · rcases le_total 0 r with hr | hr
    · have hu := (le_div_iff₀ hδ).mp (Nat.floor_le hr)
      linarith
    · rw [Nat.floor_of_nonpos hr, Nat.cast_zero, mul_zero]; exact hA
  · have hl := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one r)
    linarith
  · intro hp
    have hn : 1 ≤ ⌊r⌋₊ := by
      by_contra! h
      rw [show ⌊r⌋₊ = 0 by omega, Nat.cast_zero, mul_zero] at hp
      exact (lt_irrefl _ hp)
    exact le_mul_of_one_le_right hδ.le (by exact_mod_cast hn)

/-- Work with a sum, not an average, of the N length integrals. C0 is
3d ξ 2^B. No lower bound on a particular length or a child product. -/
theorem active_floor {C : ℝ} {Q a : Fin N → ℝ} (hN : 0 < N)
    (hC : 0 < C) (hδ : 0 < δ) (hQ : 0 ≤ ∑ l, Q l)
    (ha : ∀ l, |a l - Q l| ≤ δ / ((2:ℝ) * N * max 1 C)) :
    let A := C * ∑ l, Q l
    let b := keep δ (C * ∑ l, a l)
    0 ≤ b ∧ b ≤ A ∧ A - b ≤ 2*δ ∧ (0 < b → δ / max 1 C ≤ ∑ l, Q l) := by
  have hc : 0 < max 1 C := lt_of_lt_of_le hC (le_max_right _ _)
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have he : |C * (∑ l, a l) - C * ∑ l, Q l| ≤ δ/2 := by
    rw [← mul_sub, abs_mul, abs_of_pos hC]
    refine (mul_le_mul_of_nonneg_left (sum_error ha) hC.le).trans ?_
    calc C * (N * (δ / ((2:ℝ) * N * max 1 C))) ≤
           max 1 C * (N * (δ / ((2:ℝ) * N * max 1 C))) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ = δ/2 := by field_simp
  obtain ⟨h0, h1, h2, hp⟩ := keep_bounds hδ (mul_nonneg hC.le hQ) he
  refine ⟨h0, h1, h2, fun hb => (div_le_iff₀ hc).mpr ?_⟩
  rw [mul_comm]
  exact ((hp hb).trans h1).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hQ)

/-- The standard cap has polynomial-sized *exponential* in the displayed
quantities. At logarithmic order j, the right side does not hide a 2^(j²). -/
theorem cap_size (j N : ℕ) {ξ η : ℝ} (hξ : 0 < ξ) (hη : 0 < η) :
    (2:ℝ) ^ WalkNorm.RetainedBudget.bits j N ξ η ≤
      2 * (4 * (4:ℝ)^(j+1) * ((N:ℝ)+1) * (ξ⁻¹)^j / η + 1) := by
  let a := 4 * (4:ℝ)^(j+1) * ((N:ℝ)+1) * (ξ⁻¹)^j / η
  have ha : 0 ≤ a := by unfold a; positivity
  change (2:ℝ)^(Nat.clog 2 ⌈a⌉₊) ≤ 2*(a+1)
  cases h : Nat.clog 2 ⌈a⌉₊ with
  | zero => rw [pow_zero]; linarith
  | succ B =>
    have hp : (2:ℕ)^B < ⌈a⌉₊ := Nat.pow_lt_of_lt_clog (by rw [h]; exact Nat.lt_succ_self _)
    have hp' : (2:ℝ)^B < (⌈a⌉₊ : ℝ) := by exact_mod_cast hp
    rw [pow_succ]
    linarith [Nat.ceil_lt_add_one ha]

/-- Equal list length M in each bucket. The stored lists have N*M entries
in all, with one common denominator. -/
abbrev Lists (N M : ℕ) := Fin N → Fin M → ℝ

def avg (A : Lists N M) (l : Fin N) := (M : ℝ)⁻¹ * ∑ i, A l i

def mass (H : Lists N M) := ∑ l, ∑ i, H l i

def prob (H : Lists N M) (l : Fin N) (i : Fin M) := H l i / mass H

def value (H F : Lists N M) := ∑ l, ∑ i, prob H l i * F l i

lemma slots_card (N M : ℕ) : Fintype.card (Fin N × Fin M) = N * M := by
  simp [Fintype.card_prod]

/-- On a zero-acceptance bucket every sample chosen on positive support
has weight zero. This requires no numerical test for zero. -/
lemma zero_bucket {Ω : Type*} [Fintype Ω] {p h : Ω → ℝ}
    (hp : ∀ u, 0 ≤ p u) (hh : ∀ u, 0 ≤ h u) (hz : ∑ u, p u * h u = 0)
    {c : Fin M → Ω} (hs : ∀ i, 0 < p (c i)) (i : Fin M) : h (c i) = 0 := by
  have hu := (sum_eq_zero_iff_of_nonneg (fun u _ => mul_nonneg (hp u) (hh u))).mp hz
    (c i) (mem_univ _)
  exact (mul_eq_zero.mp hu).resolve_left (hs i).ne'

lemma sum_avg (H : Lists N M) : ∑ l, avg H l = (M : ℝ)⁻¹ * mass H := by
  unfold avg mass
  rw [mul_sum]

lemma mass_eq {H : Lists N M} (hM : 0 < M) :
    mass H = M * ∑ l, avg H l := by
  have hm : (M : ℝ) ≠ 0 := by positivity
  rw [sum_avg, ← mul_assoc, mul_inv_cancel₀ hm, one_mul]

lemma normalized {H : Lists N M} (hH : ∀ l i, 0 ≤ H l i) (hm : 0 < mass H) :
    (∀ l i, 0 ≤ prob H l i) ∧ ∑ l, ∑ i, prob H l i = 1 := by
  refine ⟨fun l i => div_nonneg (hH l i) hm.le, ?_⟩
  simp only [prob, ← sum_div]
  exact div_self hm.ne'

lemma value_eq (H F : Lists N M) (hM : 0 < M) :
    value H F = (∑ l, avg (fun k i => H k i * F k i) l) / ∑ l, avg H l := by
  have hm : (M : ℝ)⁻¹ ≠ 0 := by positivity
  rw [sum_avg, sum_avg, mul_div_mul_left _ _ hm]
  simp only [value, prob, div_mul_eq_mul_div, ← sum_div, mass]

lemma signed_bound {H F : Lists N M} (hH : ∀ l i, 0 ≤ H l i) (hF : ∀ l i, |F l i| ≤ 1) :
    |∑ l, avg (fun k i => H k i * F k i) l| ≤ ∑ l, avg H l := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
  rw [avg, avg, abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_))
    (by positivity)
  rw [abs_mul, abs_of_nonneg (hH l i)]
  exact mul_le_of_le_one_right (hH l i) (hF l i)

/-- Lower bound on the empirical denominator and the true single-division
formula; in particular, normalization is not using Lean's choice at zero. -/
theorem pool {H F : Lists N M} {Q J : Fin N → ℝ} {e : ℝ}
    (hM : 0 < M) (hγ : 0 < γ) (hQ : γ ≤ ∑ l, Q l)
    (hH : ∀ l i, 0 ≤ H l i) (hF : ∀ l i, |F l i| ≤ 1)
    (hd : ∀ l, |avg H l - Q l| ≤ e)
    (hn : ∀ l, |avg (fun k i => H k i * F k i) l - J l| ≤ e)
    (hs : 2 * (N * e) ≤ γ) :
    γ/2 ≤ ∑ l, avg H l ∧ 0 < mass H ∧
    (∀ l i, 0 ≤ prob H l i) ∧ (∑ l, ∑ i, prob H l i) = 1 ∧
    |value H F - (∑ l, J l) / (∑ l, Q l)| ≤ 2 * (N * e) / γ := by
  have he := sum_error hd
  have hp : γ/2 ≤ ∑ l, avg H l := by linarith [(abs_le.mp he).1]
  have hm : 0 < mass H := by
    rw [mass_eq hM]
    exact mul_pos (by positivity) (lt_of_lt_of_le (by positivity : 0 < γ / 2) hp)
  obtain ⟨h0,h1⟩ := normalized hH hm
  refine ⟨hp,hm,h0,h1,?_⟩
  rw [value_eq H F hM, abs_sub_comm]
  refine (abs_div_sub_div_le (Q' := ∑ l, avg H l) (N := ∑ l, J l)
    (N' := ∑ l, avg (fun k i => H k i * F k i) l) (δ := (N:ℝ)*e) (hγ.trans_le hQ) (by rw [abs_sub_comm]; exact he)
    (by rw [abs_sub_comm]; exact sum_error hn) (signed_bound hH hF)).trans ?_
  exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num)
    ((abs_nonneg _).trans he)) hγ hQ

/-- A single replacement, indexed by its actual prefix mass and the two
changes. The candidate type C is the positive support, which may change
with the position or boundary. The same c is used for both changes. -/
inductive Joint (M : ℕ) (ζ : ℝ) : ℝ → ℝ → ℝ → Prop where
  | cut {P Z C A : Type} [Fintype P] [Fintype Z] [Fintype C] [DecidableEq A]
      (d : Cut P Z C A) (α : C → ℝ) (φ : C → C → ℝ) (c : ℕ → C)
      (hα : ∀ b, 0 < α b) (hα₁ : ∑ b, α b = 1)
      (hφ : d.Accurate φ ζ) (hc : IsGreedy (d.table φ) α c) :
      Joint M ζ d.beta (Cut.changeOf α c M d.Q) (Cut.changeOf α c M d.N)

def rate (M : ℕ) (ζ : ℝ) := 1 / Real.sqrt M + Real.sqrt (6 * ζ)

theorem joint_bound (hM : 0 < M) (hζ : 0 ≤ ζ) {β q j : ℝ} (h : Joint M ζ β q j) :
    |q| ≤ 2*β*rate M ζ ∧ |j| ≤ 2*β*rate M ζ := by
  cases h with
  | cut d α φ c hα hα₁ hφ hc =>
    exact d.replace_both (fun b => (hα b).le) hα₁ hζ hφ hc hM

/-- A sum over boundary states, with total prefix mass at most one.
A zero change may be padded using no boundary states. -/
def Position (M : ℕ) (ζ q j : ℝ) : Prop :=
  ∃ (n : ℕ) (β dq dj : Fin n → ℝ), (∑ y, β y) ≤ 1 ∧
    (∀ y, Joint M ζ (β y) (dq y) (dj y)) ∧ q = ∑ y, dq y ∧ j = ∑ y, dj y

theorem position_bound (hM : 0 < M) (hζ : 0 ≤ ζ) {q j : ℝ} (h : Position M ζ q j) :
    |q| ≤ 2*rate M ζ ∧ |j| ≤ 2*rate M ζ := by
  obtain ⟨n, β, dq, dj, hb, hj, rfl, rfl⟩ := h
  have hf (f : Fin n → ℝ) (hu : ∀ y, |f y| ≤ 2 * β y * rate M ζ) :
      |∑ y, f y| ≤ 2*rate M ζ := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun y _ => hu y).trans ?_)
    rw [← sum_mul, ← mul_sum]
    exact mul_le_mul_of_nonneg_right (by linarith) (by unfold rate; positivity)
  exact ⟨hf dq (fun y => (joint_bound hM hζ (hj y)).1),
         hf dj (fun y => (joint_bound hM hζ (hj y)).2)⟩

/-- Equality of the two net changes to the sums of the suffix-cut changes.
This equality must come from the decoder, not an assumed error estimate. -/
def Bucket (L M : ℕ) (ζ q j : ℝ) : Prop :=
  ∃ dq dj : Fin L → ℝ, (∀ t, Position M ζ (dq t) (dj t)) ∧
    q = ∑ t, dq t ∧ j = ∑ t, dj t

def cost (L M : ℕ) (ζ : ℝ) := (L : ℝ) * (2 * rate M ζ)

theorem bucket_bound (hM : 0 < M) (hζ : 0 ≤ ζ) {q j : ℝ} (h : Bucket L M ζ q j) :
    |q| ≤ cost L M ζ ∧ |j| ≤ cost L M ζ := by
  obtain ⟨dq,dj,hp,rfl,rfl⟩ := h
  have hf (f : Fin L → ℝ) (hu : ∀ t, |f t| ≤ 2 * rate M ζ) :
      |∑ t, f t| ≤ cost L M ζ := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, cost] using
      sum_le_sum (s := univ) (fun t _ => hu t)
  exact ⟨hf dq (fun t => (position_bound hM hζ (hp t)).1),
         hf dj (fun t => (position_bound hM hζ (hp t)).2)⟩

/-- One postorder update is either inactive, or changes a single pooled
row while the rest of the hybrid remains fixed. J and F can already include
the signed outside expectation. Nothing asserts that it integrates to one. -/
def Swap (N M L : ℕ) (ζ γ a b : ℝ) : Prop :=
  b = a ∨ ∃ (Q J : Fin N → ℝ) (H F : Lists N M),
    γ ≤ ∑ l, Q l ∧ (∀ l i, 0 ≤ H l i) ∧ (∀ l i, |F l i| ≤ 1) ∧
    (∀ l, Bucket L M ζ (avg H l - Q l) (avg (fun k i => H k i * F k i) l - J l)) ∧
    b - a = value H F - (∑ l, J l) / (∑ l, Q l)

def rowCost (N M L : ℕ) (ζ γ : ℝ) := 2 * (N * cost L M ζ) / γ

theorem swap_bound (hM : 0 < M) (hζ : 0 ≤ ζ) (hγ : 0 < γ)
    (hs : 2 * (N * cost L M ζ) ≤ γ) {a b : ℝ} (h : Swap N M L ζ γ a b) :
    |b-a| ≤ rowCost N M L ζ γ := by
  rcases h with rfl | ⟨Q,J,H,F,hQ,hH,hF,hb,he⟩
  · rw [sub_self, abs_zero]
    unfold rowCost cost rate
    positivity
  · rw [he]
    exact (pool hM hγ hQ hH hF (fun l => (bucket_bound hM hζ (hb l)).1)
      (fun l => (bucket_bound hM hζ (hb l)).2) hs).2.2.2.2

def Hybrid (N M L R : ℕ) (ζ γ a b : ℝ) : Prop :=
  ∃ u : ℕ → ℝ, u 0 = a ∧ u R = b ∧ ∀ r < R, Swap N M L ζ γ (u r) (u (r+1))

theorem hybrid_bound (hM : 0 < M) (hζ : 0 ≤ ζ) (hγ : 0 < γ)
    (hs : 2 * (N * cost L M ζ) ≤ γ) {a b : ℝ} (h : Hybrid N M L R ζ γ a b) :
    |b-a| ≤ R * rowCost N M L ζ γ := by
  obtain ⟨u,rfl,rfl,hu⟩ := h
  induction R with
  | zero => simp
  | succ r ih =>
    have hr := swap_bound hM hζ hγ hs (hu r (Nat.lt_succ_self _))
    have hp := ih fun t ht => hu t (Nat.lt_succ_of_lt ht)
    refine (abs_sub_le _ (u r) _).trans ((add_le_add hr hp).trans_eq ?_)
    push_cast
    ring

/-- Explicit per-length precision. The ceiling is both sufficient and
bounded above by the displayed quadratic plus one. -/
theorem representatives {a : ℝ} (ha : 0 < a) (hL : 0 < L) :
    let M := ⌈(4 * (L:ℝ) / a)^2⌉₊
    let ζ := (a / (4 * (L:ℝ)))^2 / 6
    0 < M ∧ (M : ℝ) < (4 * (L:ℝ) / a)^2 + 1 ∧ 0 ≤ ζ ∧ cost L M ζ ≤ a := by
  intro m z
  have hp : 0 < 4 * (L:ℝ) / a := by positivity
  have hm : (4 * (L:ℝ) / a)^2 ≤ (m : ℝ) := Nat.le_ceil _
  have hm0 : 0 < (m : ℝ) := lt_of_lt_of_le (by positivity) hm
  refine ⟨by exact_mod_cast hm0, Nat.ceil_lt_add_one (by positivity), by unfold z; positivity, ?_⟩
  have hr := Real.sqrt_le_sqrt hm
  rw [Real.sqrt_sq hp.le] at hr
  have hi := one_div_le_one_div_of_le hp hr
  have hs : Real.sqrt (6*z) = a / (4 * (L:ℝ)) := by
    have he : 6*z = (a / (4 * (L:ℝ)))^2 := by unfold z; ring
    rw [he, Real.sqrt_sq (by positivity)]
  unfold cost rate
  rw [hs]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add hi (le_refl (a / (4 * (L:ℝ))))) (by norm_num : (0:ℝ) ≤ 2))
    (Nat.cast_nonneg L)).trans_eq ?_
  field_simp; ring

/-- Sufficient aggregate scale: a is per length, not per normalized row. -/
theorem counts {a : ℝ} (hR : 0 < R) (hγ : 0 < γ) (hρ : ρ ≤ 1)
    (hc : cost L M ζ ≤ a) (ha : (2:ℝ) * R * N * a ≤ ρ * γ) :
    2 * (N * cost L M ζ) ≤ γ ∧ R * rowCost N M L ζ γ ≤ ρ := by
  have h1 : R * (2 * (N * cost L M ζ)) ≤ ρ * γ := by
    have hh := (mul_le_mul_of_nonneg_left hc (by positivity : (0:ℝ) ≤ (2:ℝ)*R*N)).trans ha
    calc _ = (2:ℝ) * R * N * cost L M ζ := by ring
      _ ≤ _ := hh
  constructor
  · have hR' : (1:ℝ) ≤ R := by exact_mod_cast hR
    exact (le_mul_of_one_le_left (by unfold cost rate; positivity) hR').trans
      (h1.trans (mul_le_of_le_one_left hγ.le hρ))
  · rw [rowCost, ← mul_div_assoc, div_le_iff₀ hγ]
    exact h1

open Retain WeightedMultigraph AncestorMask PlaneShape Device

/-- The only decoder input here is an *unscaled* accepted-word identity
for a full row. It is not implied by a signed tape integral. -/
theorem kept_cap {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {H : WeightedMultigraph V E} {ord : V → Finset E → List V} {W : Finset V}
    {ξ d : ℝ} {w : E → ℝ} {b : PlaneShape → V → ℝ} {B : ℕ}
    {s : PlaneShape} {x : V} {Q a : Fin N → ℝ} (hN : 0 < N)
    (hd : 0 < d) (hξ : 0 < ξ) (hδ : 0 < δ) (hQ : 0 ≤ ∑ l, Q l)
    (hraw : 3 * d * (∑ l, Q l) = ∑ C ∈ H.polymersThrough x W, (∏ e ∈ C, w e) *
      Proposal.Batch.proposal (arity s) B (table b s) (doneCount (arity s)) (ord x C))
    (ha : ∀ l, |a l - Q l| ≤ δ / ((2:ℝ) * N * max 1 (3 * d * ξ * 2^B)))
    (hb : b s x = keep δ (3 * d * ξ * 2^B * (∑ l, a l))) :
    0 ≤ b s x ∧ b s x ≤ pre H ord W (capLaw ord b w ξ B) b s x ∧
    pre H ord W (capLaw ord b w ξ B) b s x - b s x ≤ 2*δ ∧
    (0 < b s x → δ / max 1 (3 * d * ξ * 2^B) ≤ ∑ l, Q l) := by
  have hA : pre H ord W (capLaw ord b w ξ B) b s x = 3 * d * ξ * 2^B * (∑ l, Q l) := by
    rw [pre_proposal]
    calc _ = ξ * 2^B * (∑ C ∈ H.polymersThrough x W, (∏ e ∈ C, w e) *
          Proposal.Batch.proposal (arity s) B (table b s) (doneCount (arity s)) (ord x C)) := by
            rw [mul_sum]
            exact sum_congr rfl fun C _ => by ring
      _ = _ := by rw [← hraw]; ring
  rw [hA, hb]
  exact active_floor (C := 3 * d * ξ * 2^B) hN (by positivity) hδ hQ ha

/-- Control of the observable term only. Bias from discarded mass is a
separate quantity in hybrid_query. -/
theorem observable_budget {V : Type*} {x : V} (k : ℕ) {ξ : ℝ} (hξ : 0 < ξ)
    {b : PlaneShape → V → ℝ} (hb : ∀ s, b s x ≤ 1/8) (hρ : 0 ≤ ρ) :
    (∑ s ∈ layer k, (ξ⁻¹) ^ (k+1) * b s x * ρ) ≤
      4^k * ((ξ⁻¹) ^ (k+1) * (1/8) * ρ) := by
  calc _ ≤ ∑ _s ∈ layer k, (ξ⁻¹) ^ (k+1) * (1/8) * ρ := by
        exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hb s) (by positivity)) hρ
    _ = (layer k).card * ((ξ⁻¹) ^ (k+1) * (1/8) * ρ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_layer_le k) (by positivity)

/-- The entry observable is the actual capped allocation-sensitive mean,
not Tape2Accurate at the uniformly rescaled Device.retφ. -/
theorem hybrid_query {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {H : WeightedMultigraph V E} {ord : V → Finset E → List V} {W : Finset V}
    {ξ : ℝ} {w : E → ℝ} {b : PlaneShape → V → ℝ} {B : ℕ}
    (hord : H.IsOrientation ord) (hd : Down H ord W (capLaw ord b w ξ B) b)
    {T : V → ℝ} (ht : ∀ v, 0 ≤ T v ∧ T v ≤ 1/8) (hb : ∀ s v, 0 ≤ b s v ∧ b s v ≤ T v)
    (hw : ∀ e, |H.t e| ≤ w e) (hw0 : ∀ e, 0 < w e) (hξ : 0 < ξ)
    (x : V) (k : ℕ) (est : PlaneShape → ℝ) (hM : 0 < M) (hζ : 0 ≤ ζ) (hγ : 0 < γ)
    (hs : 2 * (N * cost L M ζ) ≤ γ) (hr : R * rowCost N M L ζ γ ≤ ρ)
    (hy : ∀ s ∈ layer k, 0 < b s x →
      Hybrid N M L R ζ γ (mean H ord W (capLaw ord b w ξ B) b w s x) (est s)) :
    |query b ξ est x k - coeff (k+1) (H.Bser W x)| ≤
    (∑ s ∈ layer k, (ξ⁻¹) ^ (k+1) * b s x * ρ) +
      ∑ s ∈ layer k, (exactMass H ord W w s x - (ξ⁻¹) ^ (k+1) * b s x) :=
  capped_query hord hd ht hb hw hw0 hξ x k est ρ
    (fun s hs' hp => (hybrid_bound hM hζ hγ hs (hy s hs' hp)).trans hr)

end CriticalCounting.Ising.Spine.Pool

