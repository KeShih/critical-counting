import CriticalCounting.Walks.Prop31.Lift.Asg
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Basic

/-!
# Walks Prop 3.1, lane L6: difference coordinates and lifts (blueprint B2 O5–O9, S6.1–S6.4, S6.11)

Paper (*Critical Ising and hard-core counting by compressing walks*, §6, tex 476–495):

> Set `ℋ_s = ⊕_{|T| ≤ s} L²(χ_T)` with product probabilities on each summand. Change coordinates
> by `g ↦ (c_{|A|} ∂_A g(∅))_A`, `c_k = α^k/√(k!)`. A function `f` of the assignment becomes
> `f̃ = Φ f Φ^{-1}`, with blocks
> `(f̃)_{A,T} u_T = (c_{|A|}/c_{|T|}) (∂_{A∖T} f)(T) u_T`   (eq:blocks)
> [...] Use the adjoints for real symbols as `f̃^-`, extending complex linearly. An unspecified
> tilde permits either sign. Products and analytic identities are preserved.

## Representation

* An *assignment function* is `f : Asg Ω → ℂ`. A vector of `ℋ_s` is a function `u : Asg Ω → ℂ`
  of which only the values on `𝒜_s = As s` (at most `s` words) matter; the squared norm is
  `nrm2 ρ s u = Σ_{a ∈ 𝒜_s} π(a) |u(a)|²` and the inner product `ip ρ s w v`
  (conjugate-linear in `w`). All operators below send functions to functions and their values on
  `𝒜_s` depend only on the input on `𝒜_s` (`liftP_congr`; `liftM` only reads `𝒜_s` by definition),
  so they are operators on `ℋ_s`.
* `mdiff f b a = Σ_{b ≼ c ≼ a} (−1)^{|a|+|c|} f(c)`: the paper's `∂_{a∖b} f(b)` (O7).
* `phi α g a = c_{|a|} ∂_a g(∅)` (O9), `phiInv α u a = Σ_{b ≼ a} u(b)/c_{|b|}`.
* Plus lift `liftP α f = Φ ∘ M_f ∘ Φ⁻¹` (definition, as in the paper).
* Minus lift `liftM ρ α s f`: **defined by the explicit formula** of B2 S6.3(ii),
  `(f̃⁻ v)(b) = Σ_{a ≽ b, |a| ≤ s} (π(a)/π(b)) (c_{|a|}/c_{|b|}) ∂_{a∖b} f(b) v(a)`, and proved to be
  the `ℋ_s`-adjoint of the plus lift of `f̄` (`ip_liftM`, S6.3(i)); for real `f` it is the adjoint
  of `f̃⁺` ("the adjoints for real symbols", S6.7). By B2 S6.3(i) this is `Ψ M_f Ψ⁻¹`,
  `Ψ = (Φ^†)⁻¹`.

## Main statements

`phiInv_phi`, `phi_phiInv` (S6.1, Möbius inversion); `liftP_apply` (S6.2, (eq:blocks));
`liftP_mul`, `liftP_add`, `liftP_const`, `liftP_comm` (S6.4, plus sign); `liftP_eEmp` (S6.11:
`(f̃⁺ e_∅)(a) = c_{|a|} ∂_a f(∅)`); `ip_liftM` (S6.3(i)).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Lift

open Asg

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
  [∀ j, DecidableEq (Ω j)] [∀ j, Fintype (Ω j)]

/-! ### The weights `c_k` (O8) -/

/-- `c_k = α^k / √(k!)`. -/
def cK (α : ℝ) (k : ℕ) : ℝ := α ^ k / Real.sqrt (k.factorial)

lemma cK_pos {α : ℝ} (hα : 0 < α) (k : ℕ) : 0 < cK α k :=
  div_pos (pow_pos hα k) (Real.sqrt_pos.mpr (by exact_mod_cast k.factorial_pos))

@[simp] lemma cK_zero (α : ℝ) : cK α 0 = 1 := by simp [cK]

lemma cK_sq (α : ℝ) (k : ℕ) : cK α k ^ 2 = α ^ (2 * k) / k.factorial := by
  rw [cK, div_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm k 2]

/-- `c_k² / c_{k-1}² = α²/k`, in the form `c_{k+1}² = c_k² α² / (k+1)`. -/
lemma cK_sq_succ (α : ℝ) (k : ℕ) : cK α (k + 1) ^ 2 = cK α k ^ 2 * α ^ 2 / (k + 1) := by
  rw [cK_sq, cK_sq, Nat.factorial_succ]
  push_cast
  rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]
  field_simp

/-- `C(t,k) (c_t/c_{t−k})² = c_k²` (O8), multiplied out. -/
lemma choose_cK_sq {α : ℝ} (hα : 0 < α) {t k : ℕ} (hk : k ≤ t) :
    (t.choose k : ℝ) * cK α t ^ 2 = cK α k ^ 2 * cK α (t - k) ^ 2 := by
  rw [cK_sq, cK_sq, cK_sq]
  have h1 := Nat.choose_mul_factorial_mul_factorial hk
  have h2 : (t.choose k : ℝ) * k.factorial * (t - k).factorial = t.factorial := by exact_mod_cast h1
  have hk' : 2 * t = 2 * k + 2 * (t - k) := by omega
  rw [hk', pow_add]
  have : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have : (0 : ℝ) < (t - k).factorial := by exact_mod_cast (t - k).factorial_pos
  have : (0 : ℝ) < t.choose k := by exact_mod_cast Nat.choose_pos hk
  rw [← h2]
  field_simp

/-! ### Mixed differences (O7) -/

/-- `mdiff f b a = Σ_{b ≼ c ≼ a} (−1)^{|a|+|c|} f(c)` (the paper's `∂_{a∖b} f(b)`). -/
def mdiff (f : Asg Ω → ℂ) (b a : Asg Ω) : ℂ := ∑ c ∈ ivl b a, (-1 : ℂ) ^ (sz a + sz c) * f c

lemma mdiff_self (f : Asg Ω → ℂ) (a : Asg Ω) : mdiff f a a = f a := by
  have : ivl a a = {a} := by
    ext c; simp only [mem_ivl, mem_singleton]
    exact ⟨fun h => sub_antisymm h.2 h.1, fun h => h ▸ ⟨sub_refl _, sub_refl _⟩⟩
  rw [mdiff, this, sum_singleton, ← two_mul, pow_mul]; simp

lemma mdiff_add (f g : Asg Ω → ℂ) (b a : Asg Ω) :
    mdiff (f + g) b a = mdiff f b a + mdiff g b a := by
  simp only [mdiff, Pi.add_apply, mul_add, sum_add_distrib]

lemma mdiff_sub (f g : Asg Ω → ℂ) (b a : Asg Ω) :
    mdiff (f - g) b a = mdiff f b a - mdiff g b a := by
  simp only [mdiff, Pi.sub_apply, mul_sub, sum_sub_distrib]

lemma mdiff_conj (f : Asg Ω → ℂ) (b a : Asg Ω) :
    starRingEnd ℂ (mdiff (fun c => starRingEnd ℂ (f c)) b a) = mdiff f b a := by
  simp [mdiff, map_sum]

/-- Möbius with the sign of the top: `Σ_{b ≼ c ≼ a} (−1)^{|a|+|c|} = [b = a]`. -/
lemma sum_ivl_sign' {a b : Asg Ω} (h : Sub b a) :
    ∑ c ∈ ivl b a, (-1 : ℂ) ^ (sz a + sz c) = if b = a then 1 else 0 := by
  have e : ∀ c ∈ ivl b a, (-1 : ℂ) ^ (sz a + sz c)
      = (-1 : ℂ) ^ (sz a + sz b) * (-1 : ℂ) ^ (sz c + sz b) := by
    intro c _
    have h2 : ((-1 : ℂ) ^ sz b) ^ 2 = 1 := by rw [← pow_mul, pow_mul', neg_one_sq, one_pow]
    have : (-1 : ℂ) ^ (sz a + sz b) * (-1) ^ (sz c + sz b)
        = (-1) ^ (sz a + sz c) * ((-1 : ℂ) ^ sz b) ^ 2 := by ring
    rw [this, h2, mul_one]
  rw [sum_congr rfl e, ← mul_sum, sum_ivl_sign h]
  split_ifs with hab
  · subst hab; rw [← two_mul, pow_mul]; simp
  · simp

/-! ### The coordinate change `Φ` (O9) and Möbius inversion (S6.1) -/

/-- `(Φ g)(a) = c_{|a|} ∂_a g(∅)`. -/
def phi (α : ℝ) (g : Asg Ω → ℂ) : Asg Ω → ℂ := fun a => (cK α (sz a) : ℂ) * mdiff g emp a

/-- `(Φ⁻¹ u)(a) = Σ_{b ≼ a} u(b)/c_{|b|}`. -/
def phiInv (α : ℝ) (u : Asg Ω → ℂ) : Asg Ω → ℂ := fun a => ∑ b ∈ subs a, u b / (cK α (sz b) : ℂ)

/-- Diagonal multiplication `M_f`. -/
def mulF (f u : Asg Ω → ℂ) : Asg Ω → ℂ := fun a => f a * u a

lemma phi_apply' (α : ℝ) (g : Asg Ω → ℂ) (a : Asg Ω) :
    phi α g a = (cK α (sz a) : ℂ) * ∑ b ∈ subs a, (-1 : ℂ) ^ (sz a + sz b) * g b := by
  rw [phi, mdiff, ivl_emp]

/-- **S6.1** `Φ⁻¹ Φ = id`. -/
theorem phiInv_phi {α : ℝ} (hα : 0 < α) (g : Asg Ω → ℂ) : phiInv α (phi α g) = g := by
  funext a
  have hc : ∀ k, (cK α k : ℂ) ≠ 0 := fun k => by exact_mod_cast (cK_pos hα k).ne'
  simp only [phiInv, phi_apply']
  have e : ∀ c ∈ subs a, (cK α (sz c) : ℂ) * (∑ b ∈ subs c, (-1 : ℂ) ^ (sz c + sz b) * g b)
      / (cK α (sz c) : ℂ) = ∑ b ∈ subs c, (-1 : ℂ) ^ (sz c + sz b) * g b := by
    intro c _; field_simp [hc]
  rw [sum_congr rfl e, sum_subs_subs]
  have e2 : ∀ b ∈ subs a, ∑ c ∈ ivl b a, (-1 : ℂ) ^ (sz c + sz b) * g b
      = if b = a then g a else 0 := by
    intro b hb
    rw [← sum_mul, sum_ivl_sign (mem_subs.mp hb)]
    split_ifs with h <;> simp [h]
  rw [sum_congr rfl e2, sum_ite_eq' (subs a) a]
  simp [sub_refl]

/-- **S6.1** `Φ Φ⁻¹ = id`. -/
theorem phi_phiInv {α : ℝ} (hα : 0 < α) (u : Asg Ω → ℂ) : phi α (phiInv α u) = u := by
  funext a
  simp only [phi_apply', phiInv]
  have e : ∑ c ∈ subs a, (-1 : ℂ) ^ (sz a + sz c) * ∑ b ∈ subs c, u b / (cK α (sz b) : ℂ)
      = ∑ c ∈ subs a, ∑ b ∈ subs c, (-1 : ℂ) ^ (sz a + sz c) * (u b / (cK α (sz b) : ℂ)) := by
    simp only [mul_sum]
  rw [e, sum_subs_subs]
  have e2 : ∀ b ∈ subs a, ∑ c ∈ ivl b a, (-1 : ℂ) ^ (sz a + sz c) * (u b / (cK α (sz b) : ℂ))
      = if b = a then u a / (cK α (sz a) : ℂ) else 0 := by
    intro b hb
    rw [← sum_mul, sum_ivl_sign' (mem_subs.mp hb)]
    split_ifs with h <;> simp [h]
  rw [sum_congr rfl e2, sum_ite_eq' (subs a) a, if_pos (mem_subs.mpr (sub_refl a))]
  have : (cK α (sz a) : ℂ) ≠ 0 := by exact_mod_cast (cK_pos hα _).ne'
  field_simp

/-! ### The plus lift and its blocks (S6.2) -/

/-- The plus lift `f̃⁺ = Φ M_f Φ⁻¹`. -/
def liftP (α : ℝ) (f : Asg Ω → ℂ) (u : Asg Ω → ℂ) : Asg Ω → ℂ := phi α (mulF f (phiInv α u))

/-- **S6.2 (eq:blocks)**: `(f̃⁺ u)(a) = Σ_{b ≼ a} (c_{|a|}/c_{|b|}) ∂_{a∖b} f(b) u(b)`. -/
theorem liftP_apply (α : ℝ) (f u : Asg Ω → ℂ) (a : Asg Ω) :
    liftP α f u a = ∑ b ∈ subs a, ((cK α (sz a) / cK α (sz b) : ℝ) : ℂ) * mdiff f b a * u b := by
  simp only [liftP, phi_apply', mulF, phiInv, mul_sum]
  rw [sum_subs_subs]
  refine sum_congr rfl fun b _ => ?_
  rw [mdiff, mul_sum, sum_mul]
  refine sum_congr rfl fun c _ => ?_
  push_cast
  ring

/-- The value of `f̃⁺ u` at `a` only depends on `u` below `a`; in particular `f̃⁺` is an
operator on `ℋ_s`. -/
lemma liftP_congr (α : ℝ) (f : Asg Ω → ℂ) {u u' : Asg Ω → ℂ} {a : Asg Ω}
    (h : ∀ b, Sub b a → u b = u' b) : liftP α f u a = liftP α f u' a := by
  rw [liftP_apply, liftP_apply]
  exact sum_congr rfl fun b hb => by rw [h b (mem_subs.mp hb)]

/-- The diagonal part of the blocks: `f̃⁺ u (a) − f(a) u(a) = Σ_{b ≺ a} …`. -/
lemma liftP_sub_mulF {α : ℝ} (hα : 0 < α) (f u : Asg Ω → ℂ) (a : Asg Ω) :
    liftP α f u a - mulF f u a = ∑ b ∈ (subs a).erase a,
      ((cK α (sz a) / cK α (sz b) : ℝ) : ℂ) * mdiff f b a * u b := by
  rw [liftP_apply, ← add_sum_erase _ _ (mem_subs.mpr (sub_refl a)), mdiff_self, mulF,
    div_self (cK_pos hα _).ne']
  push_cast; ring

/-! ### The empty input (S6.11) -/

/-- The unit vector `e_∅`. -/
def eEmp : Asg Ω → ℂ := fun b => if b = emp then 1 else 0

/-- **S6.11**: `(f̃⁺ e_∅)(a) = c_{|a|} ∂_a f(∅)`. -/
theorem liftP_eEmp (α : ℝ) (f : Asg Ω → ℂ) (a : Asg Ω) :
    liftP α f eEmp a = (cK α (sz a) : ℂ) * mdiff f emp a := by
  rw [liftP_apply, sum_eq_single emp]
  · simp [eEmp]
  · intro b _ hb; simp [eEmp, hb]
  · intro h; exact absurd (mem_subs.mpr (emp_sub a)) h

/-! ### Homomorphism (S6.4, plus sign) -/

lemma phi_add (α : ℝ) (g h : Asg Ω → ℂ) : phi α (g + h) = phi α g + phi α h := by
  funext a; simp [phi, mdiff_add, mul_add]

lemma liftP_mul {α : ℝ} (hα : 0 < α) (f g u : Asg Ω → ℂ) :
    liftP α (f * g) u = liftP α f (liftP α g u) := by
  simp only [liftP, phiInv_phi hα]
  congr 1; funext a; simp [mulF, mul_assoc]

lemma liftP_comm {α : ℝ} (hα : 0 < α) (f g u : Asg Ω → ℂ) :
    liftP α f (liftP α g u) = liftP α g (liftP α f u) := by
  rw [← liftP_mul hα, ← liftP_mul hα, mul_comm]

lemma liftP_add (α : ℝ) (f g u : Asg Ω → ℂ) :
    liftP α (f + g) u = liftP α f u + liftP α g u := by
  simp only [liftP, ← phi_add]
  congr 1; funext a; simp [mulF, add_mul]

lemma liftP_const {α : ℝ} (hα : 0 < α) (c : ℂ) (u : Asg Ω → ℂ) :
    liftP α (fun _ => c) u = c • u := by
  have : mulF (fun _ => c) (phiInv α u) = phiInv α (c • u) := by
    funext a; simp [mulF, phiInv, mul_sum, mul_div_assoc]
  rw [liftP, this, phi_phiInv hα]

/-! ### The weighted space `ℋ_s` and the minus lift (S6.3) -/

/-- Inner product of `ℋ_s` (conjugate-linear in the first argument). -/
def ip (ρ : ∀ j, Ω j → ℝ) (s : ℕ) (w v : Asg Ω → ℂ) : ℂ :=
  ∑ a ∈ As s, (wt ρ a : ℂ) * (starRingEnd ℂ (w a) * v a)

/-- Squared norm of `ℋ_s`. -/
def nrm2 (ρ : ∀ j, Ω j → ℝ) (s : ℕ) (u : Asg Ω → ℂ) : ℝ := ∑ a ∈ As s, wt ρ a * ‖u a‖ ^ 2

/-- The minus lift (explicit formula of B2 S6.3(ii)). -/
def liftM (ρ : ∀ j, Ω j → ℝ) (α : ℝ) (s : ℕ) (f v : Asg Ω → ℂ) : Asg Ω → ℂ := fun b =>
  ∑ a ∈ (sups b).filter (fun a => sz a ≤ s),
    ((wt ρ a / wt ρ b * (cK α (sz a) / cK α (sz b)) : ℝ) : ℂ) * mdiff f b a * v a

/-- **S6.3(i)**: the minus lift is the `ℋ_s`-adjoint of the plus lift of `f̄`. -/
theorem ip_liftM {ρ : ∀ j, Ω j → ℝ} (hρ : ∀ j ω, 0 < ρ j ω) (α : ℝ) (s : ℕ)
    (f w v : Asg Ω → ℂ) :
    ip ρ s w (liftM ρ α s f v) = ip ρ s (liftP α (fun c => starRingEnd ℂ (f c)) w) v := by
  simp only [ip, liftM, liftP_apply, mul_sum, sum_mul, map_sum, map_mul, Complex.conj_ofReal,
    mdiff_conj]
  rw [← sum_As_sups s]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  have hb : (wt ρ b : ℂ) ≠ 0 := by exact_mod_cast (wt_pos hρ b).ne'
  push_cast
  field_simp

end CriticalCounting.Walks.Prop31.Lift
