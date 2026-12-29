import CriticalCounting.Ising.WalkNorm.CaseC

/-!
# Loss propagation from the walk norm (§1.4, equation (4))

For nonnegative T and a with M(T) ≤ 1/8, the cycle operator with a single
marked site and exponential tilt 2T has M-norm at most 16 C_Δ M(a).
Both sides use half the sum over oriented cycles, as in rR. This also
covers M(a)=0: a vanishes on every present cycle in that case.

No lower bound on a positive local mass and no bound on rooted length
enters the proof. The estimate is independent of the size of the residual.
-/

noncomputable section
set_option linter.unusedSectionVars false
open Finset
namespace CriticalCounting.Ising.WalkNorm
open CriticalCounting.Ising.Proposal WeightedMultigraph

namespace Chain
variable {D W : Type*} [Fintype D] [Fintype W] [DecidableEq D] [DecidableEq W]
  (K : Chain D W)

/-- Positive linear domination for the walk norm, including the case of no valid start. -/
lemma M_le_lin {R f g : W → ℝ} {b c : ℝ}
    (hf : ∀ v, 0 ≤ f v) (hg : ∀ v, 0 ≤ g v) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : ∀ v, R v ≤ b * f v + c * g v) :
    K.M R ≤ b * K.M f + c * K.M g := by
  apply K.M_le (add_nonneg (mul_nonneg hb (K.M_nonneg hf)) (mul_nonneg hc (K.M_nonneg hg)))
  intro p hp
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (K.val_le_M f hp) hb)
    (mul_le_mul_of_nonneg_left (K.val_le_M g hp) hc))
  rw [K.val_eq_sum, K.val_eq_sum, K.val_eq_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun l _ => ?_
  split_ifs
  · have e := mul_le_mul_of_nonneg_left (h (K.vert (endPos p l))) (K.pathProb_nonneg p l)
    exact e.trans_eq (by ring)
  · simp

lemma M_le_mul {R f : W → ℝ} {b : ℝ} (hf : ∀ v, 0 ≤ f v) (hb : 0 ≤ b)
    (h : ∀ v, R v ≤ b * f v) : K.M R ≤ b * K.M f := by
  simpa only [zero_mul, add_zero] using
    (K.M_le_lin (R := R) hf hf hb (le_refl (0 : ℝ)) (by simpa only [zero_mul, add_zero] using h))

end Chain

namespace Loss
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {Δ : ℕ}
variable (H : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (hΔ : 2 ≤ Δ) (hinj : Function.Injective (H.endPort pf ps)) (U : Finset (V × Fin Δ))
local notation "K" => propChain H pf ps hΔ hinj U
local notation "X" => H.expand Δ pf ps

/-- The sum along the heads of a cycle, with each site counted once. -/
def load (a : V × Fin Δ → ℝ) (c : List (XDart V E Δ)) : ℝ :=
  (c.map fun f => a (dartHead X f)).sum

/-- Equation (4)'s left-hand side before applying M. -/
def marked (T a : V × Fin Δ → ℝ) (x : V × Fin Δ) : ℝ :=
  (1 / 2) * ∑ c ∈ OCyc H pf ps U x,
    wexp H pf ps (fun v => 2 * T v) c * load H pf ps a c

lemma load_add_mul (b : ℝ) (T a : V × Fin Δ → ℝ) (c : List (XDart V E Δ)) :
    load H pf ps (fun v => T v + b * a v) c = load H pf ps T c + b * load H pf ps a c := by
  induction c with
  | nil => simp [load]
  | cons f c ih =>
    unfold load at *
    simp only [List.map_cons, List.sum_cons, ih]
    ring

lemma load_zero (a : V × Fin Δ → ℝ) (ha : ∀ v, 0 ≤ a v)
    (hzero : (K).M a = 0) (c : List (XDart V E Δ))
    (hc : ∀ f ∈ c, Present H pf ps U f) : load H pf ps a c = 0 := by
  induction c with
  | nil => simp [load]
  | cons f c ih =>
    have hv := le_M_of_mem H pf ps hΔ hinj U ha (hc f List.mem_cons_self).2
    have h0 : a (dartHead X f) = 0 := le_antisymm (hv.trans_eq hzero) (ha _)
    have hrest := ih (fun g hg => hc g (List.mem_cons_of_mem _ hg))
    unfold load at hrest ⊢
    rw [List.map_cons, List.sum_cons, h0, hrest, add_zero]

lemma tilt_scalar {A s : ℝ} (hA : 0 ≤ A) (h0 : A = 0 → s = 0) :
    s ≤ 4 * A * Real.exp (1 / (4 * A) * s) := by
  rcases hA.eq_or_lt with ha | ha
  · rw [h0 ha.symm, ← ha]
    simp
  · have h4 : 0 < 4 * A := by positivity
    rw [mul_comm (4 * A), ← div_le_iff₀ h4, one_div, inv_mul_eq_div]
    linarith [Real.add_one_le_exp (s / (4 * A))]

lemma marked_le_tilt (T a : V × Fin Δ → ℝ) (ha : ∀ v, 0 ≤ a v) (x : V × Fin Δ) :
    marked H pf ps U T a x ≤
      (4 * (K).M a) * rR H pf ps U (fun v => 2 * T v + 1 / (4 * (K).M a) * a v) x := by
  unfold marked rR
  rw [mul_left_comm (4 * (K).M a), mul_sum _ _ (4 * (K).M a)]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun c hc => ?_) (by norm_num)
  have hp := ((mem_OCyc H pf ps).mp hc).present
  have hS := tilt_scalar ((K).M_nonneg ha) (s := load H pf ps a c)
    (fun h => load_zero H pf ps hΔ hinj U a ha h c hp)
  have hW := wexp_nonneg H pf ps hΔ (fun v => 2 * T v) c
  refine (mul_le_mul_of_nonneg_left hS hW).trans_eq ?_
  have hload := load_add_mul H pf ps (1 / (4 * (K).M a)) (fun v => 2 * T v) a c
  unfold load at hload ⊢
  unfold wexp
  rw [hload, Real.exp_add]
  ring

lemma constWalk_nonneg (hΔ3 : 3 ≤ Δ) : 0 ≤ constWalk Δ := by
  have hd := dR_pos (Δ := Δ) (by omega)
  have hB := constB_nonneg hΔ3
  unfold constWalk
  positivity

lemma bounded_tilt (hΔ3 : 3 ≤ Δ) (R : V × Fin Δ → ℝ) (hR : ∀ v, 0 ≤ R v)
    (hM : (K).M R ≤ 1 / 2) : (K).M (rR H pf ps U R) ≤ 4 * constWalk Δ := by
  have h1 : 0 < 1 - (K).M R := by linarith
  have h2 : (1 - (K).M R)⁻¹ ≤ 2 := by
    rw [← one_div, div_le_iff₀ h1]
    linarith
  refine (walkNorm H pf ps hΔ hinj U hΔ3 R hR (by linarith)).trans ?_
  have h3 := pow_le_pow_left₀ (inv_nonneg.mpr h1.le) h2 2
  exact (mul_le_mul_of_nonneg_left h3 (constWalk_nonneg hΔ3)).trans_eq (by ring)

/-- **The paper's loss propagation estimate (4)**, with constant 16 C_Δ. -/
theorem loss_propagation (hΔ3 : 3 ≤ Δ) (T a : V × Fin Δ → ℝ)
    (hT : ∀ v, 0 ≤ T v) (ha : ∀ v, 0 ≤ a v) (hMT : (K).M T ≤ 1 / 8) :
    (K).M (marked H pf ps U T a) ≤ 16 * constWalk Δ * (K).M a := by
  let A := (K).M a
  have hA : 0 ≤ A := (K).M_nonneg ha
  let b : ℝ := 1 / (4 * A)
  have hb : 0 ≤ b := by unfold b; positivity
  have hbA : b * A ≤ 1 / 4 := by
    unfold b
    rcases hA.eq_or_lt with hz | hz
    · rw [← hz]
      norm_num
    · apply le_of_eq
      field_simp
  let R := fun v => 2 * T v + b * a v
  have hR : ∀ v, 0 ≤ R v :=
    fun v => add_nonneg (mul_nonneg (by norm_num) (hT v)) (mul_nonneg hb (ha v))
  have hMR : (K).M R ≤ 1 / 2 := by
    refine ((K).M_le_lin hT ha (by norm_num : (0 : ℝ) ≤ 2) hb (fun _ => le_rfl)).trans ?_
    change 2 * (K).M T + b * A ≤ 1 / 2
    linarith
  have hval := bounded_tilt H pf ps hΔ hinj U hΔ3 R hR hMR
  calc (K).M (marked H pf ps U T a)
      ≤ 4 * A * (K).M (rR H pf ps U R) :=
        (K).M_le_mul (rR_nonneg H pf ps hΔ U R) (by positivity)
          (marked_le_tilt H pf ps hΔ hinj U T a ha)
    _ ≤ 4 * A * (4 * constWalk Δ) := mul_le_mul_of_nonneg_left hval (by positivity)
    _ = 16 * constWalk Δ * (K).M a := by unfold A; ring

end Loss
end CriticalCounting.Ising.WalkNorm
end
/-! ### The discounted unrestricted component map (§1.4)

This section follows Loss.lean. For nonnegative masses S ≤ T with M(T) ≤ 1/8,
the discounted iteration is monotone, stays inside the ball if ξ C_Δ ≤ 1/32,
and is Lipschitz with constant 32 ξ C_Δ in this ordered comparison.
-/

noncomputable section
set_option linter.unusedSectionVars false
open Finset
namespace CriticalCounting.Ising.WalkNorm.Loss
open CriticalCounting.Ising.Proposal WeightedMultigraph

lemma inv_pair {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1 / 8) :
    0 ≤ (1 - s)⁻¹ ∧ (1 - s)⁻¹ ≤ (1 - t)⁻¹ ∧ (1 - t)⁻¹ ≤ Real.exp (2 * t) ∧
    (1 - t)⁻¹ - (1 - s)⁻¹ ≤ 2 * Real.exp (2 * t) * (t - s) := by
  have h1 : 0 < 1 - t := by linarith
  have h2 : 0 < 1 - s := by linarith
  have h3 : (1 - t)⁻¹ ≤ Real.exp (2 * t) := by
    rw [← one_div, div_le_iff₀ h1]
    have ha := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * t)) h1.le
    have h4 : 0 ≤ t * (1 - 2 * t) := mul_nonneg (hs.trans hst) (by linarith)
    nlinarith
  refine ⟨(inv_pos.mpr h2).le, ?_, h3, ?_⟩
  · simpa only [one_div] using one_div_le_one_div_of_le h1 (show 1 - t ≤ 1 - s by linarith)
  have h4 : (1 - s)⁻¹ ≤ 2 := by rw [← one_div, div_le_iff₀ h2]; linarith
  calc (1 - t)⁻¹ - (1 - s)⁻¹
      = (1 - s)⁻¹ * (1 - t)⁻¹ * (t - s) := by field_simp; ring
    _ ≤ 2 * Real.exp (2 * t) * (t - s) :=
      mul_le_mul_of_nonneg_right (mul_le_mul h4 h3 (inv_pos.mpr h1).le (by norm_num))
        (sub_nonneg.mpr hst)

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {Δ : ℕ}
variable (H : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (hΔ : 2 ≤ Δ) (hinj : Function.Injective (H.endPort pf ps)) (U : Finset (V × Fin Δ))
local notation "K" => propChain H pf ps hΔ hinj U
local notation "X" => H.expand Δ pf ps

def massProduct (T : V × Fin Δ → ℝ) (c : List (XDart V E Δ)) : ℝ :=
  (c.map fun f => (1 - T (dartHead X f))⁻¹).prod

lemma product_pair (S T : V × Fin Δ → ℝ)
    (hS : ∀ v, 0 ≤ S v) (hST : ∀ v, S v ≤ T v) (hMT : (K).M T ≤ 1 / 8)
    (c : List (XDart V E Δ)) (hc : ∀ f ∈ c, Present H pf ps U f) :
    0 ≤ massProduct H pf ps S c ∧
    massProduct H pf ps S c ≤ massProduct H pf ps T c ∧
    massProduct H pf ps T c ≤ Real.exp (load H pf ps (fun v => 2 * T v) c) ∧
    massProduct H pf ps T c - massProduct H pf ps S c ≤
      2 * Real.exp (load H pf ps (fun v => 2 * T v) c) * load H pf ps (fun v => T v - S v) c := by
  induction c with
  | nil => simp [massProduct, load]
  | cons f c ih =>
    let v := dartHead X f
    have hv : T v ≤ 1 / 8 := (le_M_of_mem H pf ps hΔ hinj U
      (fun z => (hS z).trans (hST z)) (hc f List.mem_cons_self).2).trans hMT
    obtain ⟨hs, hst, ht, hd⟩ := inv_pair (hS v) (hST v) hv
    obtain ⟨hs', hst', ht', hd'⟩ := ih (fun g hg => hc g (List.mem_cons_of_mem _ hg))
    simp only [massProduct, load, List.map_cons, List.prod_cons, List.sum_cons, Real.exp_add]
    refine ⟨mul_nonneg hs hs', mul_le_mul hst hst' hs' (hs.trans hst),
      mul_le_mul ht ht' (hs'.trans hst') (Real.exp_pos _).le, ?_⟩
    have hx := mul_le_mul hd ht' (hs'.trans hst')
      (mul_nonneg (by positivity) (sub_nonneg.mpr (hST v)))
    have hy := mul_le_mul (hst.trans ht) hd' (sub_nonneg.mpr hst') (Real.exp_pos _).le
    unfold massProduct load at hx hy
    unfold v at hx hy
    linarith only [hx, hy]

/-- Discounted unrestricted mass map, summing one contribution per unoriented cycle. -/
def stepMass (ξ : ℝ) (T : V × Fin Δ → ℝ) (x : V × Fin Δ) : ℝ :=
  ξ * ((1 / 2) * ∑ c ∈ OCyc H pf ps U x, wordWeight c * massProduct H pf ps T c)

lemma stepMass_pair {ξ : ℝ} (hξ : 0 ≤ ξ) (S T : V × Fin Δ → ℝ)
    (hS : ∀ v, 0 ≤ S v) (hST : ∀ v, S v ≤ T v) (hMT : (K).M T ≤ 1 / 8)
    (x : V × Fin Δ) :
    0 ≤ stepMass H pf ps U ξ S x ∧
    stepMass H pf ps U ξ S x ≤ stepMass H pf ps U ξ T x ∧
    stepMass H pf ps U ξ T x ≤ ξ * rR H pf ps U (fun v => 2 * T v) x ∧
    stepMass H pf ps U ξ T x - stepMass H pf ps U ξ S x ≤
      2 * ξ * marked H pf ps U T (fun v => T v - S v) x := by
  have hpair := fun c (hc : c ∈ OCyc H pf ps U x) =>
    product_pair H pf ps hΔ hinj U S T hS hST hMT c ((mem_OCyc H pf ps).mp hc).present
  have hh : (0 : ℝ) ≤ 1 / 2 := by norm_num
  unfold stepMass rR marked
  refine ⟨mul_nonneg hξ (mul_nonneg hh (sum_nonneg fun c hc =>
    mul_nonneg (wordWeight_nonneg hΔ c) (hpair c hc).1)), ?_, ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_le_sum fun c hc =>
      mul_le_mul_of_nonneg_left (hpair c hc).2.1 (wordWeight_nonneg hΔ c)) hh) hξ
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_le_sum fun c hc =>
      mul_le_mul_of_nonneg_left (hpair c hc).2.2.1 (wordWeight_nonneg hΔ c)) hh) hξ
  · rw [← mul_sub, ← mul_sub, ← sum_sub_distrib, mul_comm (2 : ℝ) ξ, mul_assoc ξ,
      mul_left_comm (2 : ℝ) (1 / 2 : ℝ), mul_sum _ _ (2 : ℝ)]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (sum_le_sum fun c hc => ?_) hh) hξ
    rw [← mul_sub]
    exact (mul_le_mul_of_nonneg_left (hpair c hc).2.2.2 (wordWeight_nonneg hΔ c)).trans_eq
      (by unfold wexp load; ring)

/-- For ξ C_Δ ≤ 1/32 the 1/8-ball of nonnegative masses is invariant. -/
theorem stepMass_ball (hΔ3 : 3 ≤ Δ) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hξC : ξ * constWalk Δ ≤ 1 / 32) (T : V × Fin Δ → ℝ)
    (hT : ∀ v, 0 ≤ T v) (hMT : (K).M T ≤ 1 / 8) :
    (∀ v, 0 ≤ stepMass H pf ps U ξ T v) ∧ (K).M (stepMass H pf ps U ξ T) ≤ 1 / 8 := by
  have hp := stepMass_pair H pf ps hΔ hinj U hξ T T hT (fun _ => le_rfl) hMT
  have h2 : (K).M (fun v => 2 * T v) ≤ 1 / 2 :=
    ((K).M_le_mul (R := fun v => 2 * T v) hT (by norm_num : (0 : ℝ) ≤ 2)
      (fun _ => le_rfl)).trans (by linarith)
  have hval := bounded_tilt H pf ps hΔ hinj U hΔ3 _ (fun v => mul_nonneg
    (by norm_num : (0 : ℝ) ≤ 2) (hT v)) h2
  refine ⟨fun v => (hp v).1, ?_⟩
  calc (K).M (stepMass H pf ps U ξ T)
      ≤ ξ * (K).M (rR H pf ps U (fun v => 2 * T v)) :=
        (K).M_le_mul (rR_nonneg H pf ps hΔ U _) hξ (fun v => (hp v).2.2.1)
    _ ≤ ξ * (4 * constWalk Δ) := mul_le_mul_of_nonneg_left hval hξ
    _ ≤ 1 / 8 := by linarith

lemma load_nonneg (a : V × Fin Δ → ℝ) (ha : ∀ v, 0 ≤ a v) (c : List (XDart V E Δ)) :
    0 ≤ load H pf ps a c := by
  induction c with
  | nil => simp [load]
  | cons f c ih =>
    simp only [load, List.map_cons, List.sum_cons] at ih ⊢
    exact add_nonneg (ha _) ih

/-- The ordered Lipschitz constant is < 1 whenever ξ C_Δ < 1/32. -/
theorem stepMass_lipschitz (hΔ3 : 3 ≤ Δ) {ξ : ℝ} (hξ : 0 ≤ ξ) (S T : V × Fin Δ → ℝ)
    (hS : ∀ v, 0 ≤ S v) (hST : ∀ v, S v ≤ T v) (hMT : (K).M T ≤ 1 / 8) :
    (K).M (fun v => stepMass H pf ps U ξ T v - stepMass H pf ps U ξ S v) ≤
      (32 * ξ * constWalk Δ) * (K).M (fun v => T v - S v) := by
  let a := fun v => T v - S v
  have hT : ∀ v, 0 ≤ T v := fun v => (hS v).trans (hST v)
  have ha : ∀ v, 0 ≤ a v := fun v => sub_nonneg.mpr (hST v)
  have hp := stepMass_pair H pf ps hΔ hinj U hξ S T hS hST hMT
  have hm : ∀ v, 0 ≤ marked H pf ps U T a v := fun _ =>
    mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sum_nonneg fun c _ =>
      mul_nonneg (wexp_nonneg H pf ps hΔ _ c) (load_nonneg H pf ps a ha c))
  have hL := loss_propagation H pf ps hΔ hinj U hΔ3 T a hT ha hMT
  have h2 : 0 ≤ 2 * ξ := by positivity
  calc (K).M (fun v => stepMass H pf ps U ξ T v - stepMass H pf ps U ξ S v)
      ≤ 2 * ξ * (K).M (marked H pf ps U T a) :=
        (K).M_le_mul hm h2 (fun v => (hp v).2.2.2)
    _ ≤ 2 * ξ * (16 * constWalk Δ * (K).M a) := mul_le_mul_of_nonneg_left hL h2
    _ = (32 * ξ * constWalk Δ) * (K).M (fun v => T v - S v) := by unfold a; ring

end CriticalCounting.Ising.WalkNorm.Loss
end
