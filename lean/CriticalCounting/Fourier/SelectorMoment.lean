import CriticalCounting.Integration.Anova
import CriticalCounting.Fourier.BooleanTail

/-!
A two-sample Boolean selector pushes the Walsh degree generating function
to the ANOVA degree generating function by s ↦ (1+s)/2.
No atom is inverted, and no sign assumption on the normalized weights is
needed for the identity.

Draft for critical-counting c8ba7e2. This file is not a certified build.
-/

open Finset CriticalCounting.Fourier

noncomputable section

namespace CriticalCounting.Integration.Selector

private def pt {α : Type*} [DecidableEq α] (u x : α) : ℝ :=
  if u = x then 1 else 0

private def bitCoeff {α : Type*} [DecidableEq α] (x y u : α) (a : Bool) : ℝ :=
  (pt u x + signPair a true * pt u y) / 2

private theorem bitCoeff_sum {α : Type*} [DecidableEq α] (x y u : α) (a : Bool) :
    bitCoeff x y u a =
      ∑ b : Bool, (2 : ℝ)⁻¹ * signPair a b * pt u (if b then y else x) := by
  cases a <;> simp [bitCoeff, signPair] <;> ring

private theorem sum_pt {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → ℝ) (u : α) :
    ∑ x, p x * pt u x = p u := by
  simp [pt, mul_ite]

private theorem sum_pt_pt {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → ℝ) (u v : α) :
    ∑ x, p x * pt u x * pt v x = p u * pt v u := by
  rw [Finset.sum_eq_single u]
  · simp [pt]
  · intro x _ hx
    simp [pt, Ne.symm hx]
  · simp

private def joint {α : Type*} [DecidableEq α] (p : α → ℝ) (s : ℝ)
    (u v x y : α) (a : Bool) : ℝ :=
  p x * p y * (if a then s else 1) * bitCoeff x y u a * bitCoeff x y v a

/-- Two diagonal terms and two independent terms, with their Walsh signs. -/
private theorem joint_sum {α : Type*} [Fintype α] [DecidableEq α]
    {p : α → ℝ} (hp : ∑ x, p x = 1) (s : ℝ) (u v : α) :
    (∑ x, ∑ y, ∑ a, joint p s u v x y a) =
      p u * (((1+s)/2) * (pt v u - p v) + p v) := by
  calc
    _ = ((1+s)/4) * ((∑ x, p x * pt u x * pt v x) * (∑ y, p y)) +
        ((1+s)/4) * ((∑ x, p x) * (∑ y, p y * pt u y * pt v y)) +
        ((1-s)/4) * ((∑ x, p x * pt u x) * (∑ y, p y * pt v y)) +
        ((1-s)/4) * ((∑ x, p x * pt v x) * (∑ y, p y * pt u y)) := by
      simp only [Finset.sum_mul_sum]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      refine Finset.sum_congr rfl fun y _ => ?_
      simp [joint, bitCoeff, signPair]
      ring
    _ = _ := by
      simp only [hp, sum_pt_pt p, sum_pt p]
      ring

private theorem transpose32 {α β γ δ ε : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε]
    (G : α → β → γ → δ → ε → ℝ) :
    (∑ x, ∑ y, ∑ a, ∑ u, ∑ v, G x y a u v) =
      ∑ u, ∑ v, ∑ x, ∑ y, ∑ a, G x y a u v := by
  have ht :
      (∑ p : α × β × γ, ∑ q : δ × ε, G p.1 p.2.1 p.2.2 q.1 q.2) =
        ∑ q : δ × ε, ∑ p : α × β × γ, G p.1 p.2.1 p.2.2 q.1 q.2 :=
    Finset.sum_comm
  simpa only [Fintype.sum_prod_type] using ht

variable {m : ℕ} {Ω : Fin m → Type*} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]

omit [∀ i, Fintype (Ω i)] in
private theorem point_prod (u v : ∀ i, Ω i) :
    (∏ i, pt (u i) (v i)) = pt u v := by
  unfold pt
  rw [Fintype.prod_boole]
  congr 1
  exact propext ⟨fun h => funext h, fun h i => congrFun h i⟩

private def coeffKernel (x y u : ∀ i, Ω i) (a : Cube m) : ℝ :=
  ∏ i, bitCoeff (x i) (y i) (u i) (a i)

/-- Pull the selector through a Walsh coefficient, atom by atom. -/
private theorem pull_coeff (f : (∀ i, Ω i) → ℝ) (x y : ∀ i, Ω i) (a : Cube m) :
    walshCoeff (fun z : Cube m => f (fun i => if z i then y i else x i)) a =
      ∑ u, f u * coeffKernel x y u a := by
  classical
  have hk (u : ∀ i, Ω i) :
      coeffKernel x y u a =
        ∑ z : Cube m, ((2 : ℝ)^m)⁻¹ * walsh a z *
          pt u (fun i => if z i then y i else x i) := by
    unfold coeffKernel
    simp_rw [bitCoeff_sum]
    rw [Fintype.prod_sum (κ := fun _ : Fin m => Bool)
      (fun i b => (2 : ℝ)⁻¹ * signPair (a i) b * pt (u i) (if b then y i else x i))]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, inv_pow, walsh]
    rw [point_prod u (fun i => if z i then y i else x i)]
  unfold walshCoeff
  simp only [hk, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [pt, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

variable {μ : ∀ i, Ω i → ℝ}

private theorem pull_kernel (hμ : ∀ i, ∑ ω, μ i ω = 1)
    (s : ℝ) (u v : ∀ i, Ω i) :
    (∑ x : (∀ i, Ω i), ∑ y : (∀ i, Ω i), ∑ a : Cube m,
      (∏ i, μ i (x i)) * (∏ i, μ i (y i)) * s ^ degree a *
        coeffKernel x y u a * coeffKernel x y v a) =
      (∏ i, μ i (u i)) * ∑ A : Finset (Fin m), ((1+s)/2)^A.card * anovaKernel μ A u v := by
  classical
  let R (i : Fin m) (x y : Ω i) (a : Bool) := joint (μ i) s (u i) (v i) x y a
  calc
    _ = ∑ x : (∀ i, Ω i), ∑ y : (∀ i, Ω i), ∑ a : Cube m, ∏ i, R i (x i) (y i) (a i) := by
      simp only [R, joint, coeffKernel, Finset.prod_mul_distrib, pow_degree]
    _ = ∏ i, ∑ x, ∑ y, ∑ a, R i x y a := by
      symm
      rw [Fintype.prod_sum (κ := Ω) (fun i x => ∑ y, ∑ a, R i x y a)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fintype.prod_sum (κ := Ω) (fun i y => ∑ a, R i (x i) y a)]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Fintype.prod_sum (κ := fun _ : Fin m => Bool) (fun i a => R i (x i) (y i) a)]
    _ = (∏ i, μ i (u i)) * ∏ i,
        (((1+s)/2) * ((if v i = u i then 1 else 0) - μ i (v i)) + μ i (v i)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      exact joint_sum (hμ i) s (u i) (v i)
    _ = _ := by
      rw [Fintype.prod_add]
      simp only [anovaKernel_split, Finset.prod_mul_distrib, Finset.prod_const, mul_assoc]

private theorem anova_diag (hμ : ∀ i, ∑ ω, μ i ω = 1)
    (f : (∀ i, Ω i) → ℝ) (A : Finset (Fin m)) :
    (∑ u, (∏ i, μ i (u i)) * f u * anova μ A f u) =
      ∑ u, (∏ i, μ i (u i)) * (anova μ A f u)^2 := by
  calc
    _ = ∑ u, (∏ i, μ i (u i)) *
        (∑ B : Finset (Fin m), anova μ B f u) * anova μ A f u := by
      simp_rw [sum_anova]
    _ = _ := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm, Finset.sum_eq_single A]
      · simp only [pow_two, mul_assoc]
      · intro B _ hBA
        exact anova_orthogonal hμ hBA f f
      · simp

/-- Selector identity for arbitrary finite coordinate laws, including zero-mass states. -/
theorem selector_moment (hμ : ∀ i, ∑ ω, μ i ω = 1)
    (f : (∀ i, Ω i) → ℝ) (s : ℝ) :
    (∑ x : (∀ i, Ω i), ∑ y : (∀ i, Ω i),
      (∏ i, μ i (x i)) * (∏ i, μ i (y i)) *
        spectralMoment (fun z : Cube m => f (fun i => if z i then y i else x i)) s) =
    ∑ A : Finset (Fin m), ((1+s)/2)^A.card *
      ∑ u : (∀ i, Ω i), (∏ i, μ i (u i)) * (anova μ A f u)^2 := by
  classical
  calc
    _ = ∑ x : (∀ i, Ω i), ∑ y : (∀ i, Ω i), ∑ a : Cube m, ∑ u, ∑ v,
        (f u * f v) * ((∏ i, μ i (x i)) * (∏ i, μ i (y i)) * s ^ degree a *
          coeffKernel x y u a * coeffKernel x y v a) := by
      simp only [spectralMoment, pull_coeff f, pow_two, Finset.sum_mul_sum]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      refine Finset.sum_congr rfl fun y _ => ?_
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun u _ => ?_
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
    _ = ∑ u, ∑ v, (f u * f v) * ((∏ i, μ i (u i)) *
        ∑ A : Finset (Fin m), ((1+s)/2)^A.card * anovaKernel μ A u v) := by
      simp_rw [← pull_kernel hμ s]
      simp only [Finset.mul_sum]
      exact transpose32 (fun (x y : ∀ i, Ω i) (a : Cube m) u v => (f u * f v) *
        ((∏ i, μ i (x i)) * (∏ i, μ i (y i)) * s ^ degree a *
          coeffKernel x y u a * coeffKernel x y v a))
    _ = ∑ A : Finset (Fin m), ((1+s)/2)^A.card *
        ∑ u, (∏ i, μ i (u i)) * f u * anova μ A f u := by
      simp only [anova_eq_sum_anovaKernel, Finset.mul_sum]
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      refine Finset.sum_congr rfl fun A _ => ?_
      ring
    _ = _ := by simp_rw [anova_diag hμ f]

end CriticalCounting.Integration.Selector

end
