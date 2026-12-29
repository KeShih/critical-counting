import CritFPTAS.CoefficientRules
import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D8
import CritFPTAS.CA1V2_D13
import CritFPTAS.CA1V2_P8

/-!
# CA-1 v2, P9. Retained Taylor coefficients

We adapt the polynomial convolution of RD4V4N_taylor_poly.lean:23–216 to
lists with multiplicity and D8's local cutoffs (packets.md:83). The grades
are nonnegative, so each factor of a retained term meets its local cutoffs.
P8's finite separation of the hidden variable makes the Taylor integral
identity a consequence of linearity.

The assembly theorems retain P5's `h_paid` and `h_graded` as explicit inputs.
The component proofs use D8's exact monomials directly and hold independently
of those two bounds.
-/

noncomputable section
namespace CritFPTAS.CA1V2J
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi
set_option maxHeartbeats 900000

variable {d m t : ℕ}

namespace P9
open D8

private lemma coef_zero (b : ℕ) : taylorCoef b (fun _ => 0) = 0 := by
  simp [taylorCoef]

private lemma coef_add {f g : ℂ → ℂ} (b : ℕ) (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) :
    taylorCoef b (fun v => f v + g v) = taylorCoef b f + taylorCoef b g := by
  unfold taylorCoef
  rw [iteratedDeriv_fun_add (n := b) hf.contDiffAt hg.contDiffAt, mul_add]

private lemma coef_const_mul (b : ℕ) (c : ℂ) (f : ℂ → ℂ) :
    taylorCoef b (fun v => c * f v) = c * taylorCoef b f := by
  unfold taylorCoef
  rw [iteratedDeriv_const_mul_field, mul_left_comm]

/-- Linearity on the finite separated sums of CA1V2_P8_Weights.lean:106–109. -/
lemma coef_integral {α : Type} [MeasurableSpace α] {F : α → ℂ → ℂ}
    (ν : Measure α) [IsFiniteMeasure ν] (hF : P8.Sep 0 F) (b : ℕ) :
    taylorCoef b (fun v => ∫ η, F η v ∂ν) = ∫ η, taylorCoef b (F η) ∂ν := by
  induction hF with
  | atom _ _ => simp_rw [integral_mul_const, coef_const_mul, integral_mul_const]
  | @add f g hf hg ihf ihg =>
    simp_rw [fun v => integral_add ((hf.eval v).integrable (μ := ν)) (hg.eval v).integrable,
      coef_add b (hf.integral ν) (hg.integral ν),
      fun η => coef_add b (hf.analytic η) (hg.analytic η)]
    rw [ihf, ihg, integral_add (hf.taylor b).integrable (hg.taylor b).integrable]

private lemma coef_mul {f g : ℂ → ℂ} (b : ℕ) (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) :
    taylorCoef b (fun v => f v * g v) =
      ∑ i ∈ range (b + 1), taylorCoef i f * taylorCoef (b - i) g := by
  unfold taylorCoef
  rw [iteratedDeriv_fun_mul (n := b) hf.contDiffAt hg.contDiffAt, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hle := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hfac : (b.choose i : ℂ) * i.factorial * (b - i).factorial = (b.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hne (j : ℕ) : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have he : (b.factorial : ℂ)⁻¹ * b.choose i =
      (i.factorial : ℂ)⁻¹ * ((b - i).factorial : ℂ)⁻¹ := by
    field_simp [hne]
    linear_combination hfac
  rw [← mul_assoc, ← mul_assoc, he]
  ring

private def trunc (N : ℕ) (f : ℂ → ℂ) : Polynomial ℂ :=
  ∑ b ∈ range (N + 1), Polynomial.monomial b (taylorCoef b f)

private lemma trunc_coeff {N b : ℕ} (hb : b ≤ N) (f : ℂ → ℂ) :
    (trunc N f).coeff b = taylorCoef b f := by
  unfold trunc
  rw [Polynomial.finsetSum_coeff]
  simp [Polynomial.coeff_monomial, Finsupp.single_apply, Nat.lt_succ_of_le hb]

/-- Insert a polynomial in coordinate 4 at the given original and cost grades. -/
private def encode (a : A3) (k : ℕ) (q : Polynomial ℂ) : RPol :=
  MvPolynomial.monomial (PhiIn.expUZ a k) 1 *
    Polynomial.aeval (MvPolynomial.X (4 : Fin 6) : RPol) q

private lemma encode_mul (a a' : A3) (k k' : ℕ) (q r : Polynomial ℂ) :
    encode a k q * encode a' k' r = encode (a + a') (k + k') (q * r) := by
  unfold encode
  rw [mul_mul_mul_comm, MvPolynomial.monomial_mul, one_mul, map_mul]
  have he : PhiIn.expUZ a k + PhiIn.expUZ a' k' = PhiIn.expUZ (a + a') (k + k') := by
    simp only [PhiIn.expUZ, Prod.fst_add, Prod.snd_add, Finsupp.single_add]
    abel
  rw [he]

private lemma encode_term (a : A3) (k b : ℕ) (z : ℂ) :
    encode a k (Polynomial.monomial b z) = MvPolynomial.monomial (retExp a k b) z := by
  unfold encode
  rw [Polynomial.aeval_monomial]
  change _ * (MvPolynomial.C z * (MvPolynomial.X (4 : Fin 6) : RPol) ^ b) = _
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_apply, MvPolynomial.monomial_mul,
    zero_add, mul_one, MvPolynomial.monomial_mul, one_mul]
  rfl

private lemma retExp_eq (a a' : A3) (k k' b b' : ℕ) :
    retExp a k b = retExp a' k' b' ↔ (a = a' ∧ k = k') ∧ b = b' := by
  refine ⟨fun h => ?_, by rintro ⟨⟨rfl,rfl⟩,rfl⟩; rfl⟩
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h 1
  have h2 := DFunLike.congr_fun h 2
  have h3 := DFunLike.congr_fun h 3
  have h4 := DFunLike.congr_fun h 4
  simp [retExp] at h0 h1 h2 h3 h4
  exact ⟨⟨Prod.ext h0 (Prod.ext h1 h2),h3⟩,h4⟩

private lemma encode_sum (a : A3) (k : ℕ) (s : Finset ℕ) (f : ℕ → ℂ) :
    encode a k (∑ b ∈ s, Polynomial.monomial b (f b)) =
      ∑ b ∈ s, MvPolynomial.monomial (retExp a k b) (f b) := by
  simp_rw [← encode_term]
  unfold encode
  rw [map_sum, mul_sum]

private lemma encode_coeff (a a' : A3) (k k' b : ℕ) (q : Polynomial ℂ) :
    AddMonoidAlgebra.coeff (encode a k q) (retExp a' k' b) =
      if a = a' ∧ k = k' then q.coeff b else 0 := by
  conv_lhs => rw [q.as_sum_support]
  rw [encode_sum, MvPolynomial.coeff_sum]
  simp_rw [CritFPTAS.CoefficientRules.coeff_monomial, retExp_eq]
  by_cases h : a = a' ∧ k = k'
  · simp only [h, true_and, if_true, sum_ite_eq']
    split
    · rfl
    · rename_i hb
      exact (Polynomial.notMem_support_iff.mp hb).symm
  · simp [h]

private lemma setE1_term (a : A3) (k b e : ℕ) (z : ℂ) :
    setE1 (MvPolynomial.C z * RD12L.d7Mono a k b e) =
      MvPolynomial.monomial (retExp a k b) z := by
  simp [setE1, RD12L.d7Mono, PhiIn.monoU]
  simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, MvPolynomial.C_apply,
    zero_add, mul_one, retExp]

private def clipped (N : ℕ) (I : Part d t) (f : ℂ → ℂ) : Polynomial ℂ :=
  if I.intrinsic.1 + I.intrinsic.2.1 + I.intrinsic.2.2 ≤ N ∧ I.cost ≤ N then
    trunc N f
  else 0

private lemma clipped_coeff {N b : ℕ} (I : Part d t) (f : ℂ → ℂ)
    (hk : keep N I.intrinsic I.cost b) :
    (clipped N I f).coeff b = taylorCoef b f := by
  rw [clipped, if_pos ⟨hk.1,hk.2.1⟩, trunc_coeff hk.2.2]

private lemma prod_coeff (N : ℕ) (f : Part d t → ℂ → ℂ)
    (hf : ∀ I, AnalyticAt ℂ (f I) 0) (c : List (Part d t)) :
    AnalyticAt ℂ (fun v => (c.map fun I => f I v).prod) 0 ∧
    ∀ b, keep N (uGrade c) (zGrade c) b →
      (c.map fun I => clipped N I (f I)).prod.coeff b =
        taylorCoef b (fun v => (c.map fun I => f I v).prod) := by
  induction c with
  | nil =>
    refine ⟨analyticAt_const, fun b _ => ?_⟩
    cases b <;> simp [taylorCoef, iteratedDeriv_const, Polynomial.coeff_one]
  | cons I c ih =>
    simp only [List.map_cons, List.prod_cons]
    refine ⟨(hf I).mul ih.1, fun b hk => ?_⟩
    rw [Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => (clipped N I (f I)).coeff i *
          (c.map fun J => clipped N J (f J)).prod.coeff j),
      coef_mul b (hf I) ih.1]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    simp only [keep, uGrade, zGrade, List.map_cons, List.sum_cons, Prod.fst_add,
      Prod.snd_add] at hk
    rw [clipped_coeff I (f I) (b := i) (N := N) (by unfold keep; omega),
      ih.2 (b-i) (by unfold keep uGrade zGrade; omega)]

variable (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
  (w : Word d x.t) (ρ : Fin x.t → Fin m) (η : Ω L p x)

private lemma encode_jet (I : Part d x.t) :
    setE1 (jet Q L p x w ρ η I) =
      encode I.intrinsic I.cost (clipped (H p x) I (localVal Q L p x w ρ η I)) := by
  simp only [jet, clipped, localVal]
  split
  · rw [map_sum, trunc, encode_sum]
    exact sum_congr rfl fun _ _ => setE1_term _ _ _ _ _
  · simp [encode]

private lemma encode_prod (c : List (Part d x.t)) :
    setE1 (c.map (jet Q L p x w ρ η)).prod =
      encode (uGrade c) (zGrade c)
        (c.map fun I => clipped (H p x) I (localVal Q L p x w ρ η I)).prod := by
  induction c with
  | nil => simp [uGrade, zGrade, encode, PhiIn.expUZ]
  | cons I c ih =>
    rw [List.map_cons, List.prod_cons, map_mul, encode_jet, ih, encode_mul]
    simp only [uGrade, zGrade, List.map_cons, List.sum_cons, List.prod_cons]

private lemma placement_coeff (a : A3) (k b : ℕ) (hk : keep (H p x) a k b)
    (hf : ∀ I, AnalyticAt ℂ (localVal Q L p x w ρ η I) 0) (c : List (Part d x.t)) :
    AnalyticAt ℂ (fun v => if uGrade c = a ∧ zGrade c = k then
      (c.map fun I => localVal Q L p x w ρ η I v).prod else 0) 0 ∧
    taylorCoef b (fun v => if uGrade c = a ∧ zGrade c = k then
      (c.map fun I => localVal Q L p x w ρ η I v).prod else 0) =
        coefRet a k b (c.map (jet Q L p x w ρ η)).prod := by
  rw [coefRet, encode_prod, encode_coeff]
  obtain ⟨ha, ht⟩ := prod_coeff (H p x) _ hf c
  by_cases he : uGrade c = a ∧ zGrade c = k
  · simp only [if_pos he]
    exact ⟨ha, (ht b (by rw [he.1, he.2]; exact hk)).symm⟩
  · simp only [if_neg he]
    exact ⟨analyticAt_const, coef_zero b⟩

/-- Occurrences are summed with their multiplicities (CA1V2JA.lean:584–585). -/
lemma bucket_coeff (a : A3) (k b : ℕ) (hk : keep (H p x) a k b)
    (hf : ∀ I, AnalyticAt ℂ (localVal Q L p x w ρ η I) 0) :
    taylorCoef b (P8.bucket Q p x L w ρ a k η) =
      coefRet a k b (((placements L p x w).map fun c =>
        (c.map (jet Q L p x w ρ η)).prod).sum) := by
  let F := fun (c : List (Part d x.t)) (v : ℂ) =>
    if uGrade c = a ∧ zGrade c = k then
      (c.map fun I => localVal Q L p x w ρ η I v).prod else 0
  suffices ∀ s : List (List (Part d x.t)),
      AnalyticAt ℂ (fun v => (s.map fun c => F c v).sum) 0 ∧
      taylorCoef b (fun v => (s.map fun c => F c v).sum) =
        coefRet a k b ((s.map fun c => (c.map (jet Q L p x w ρ η)).prod).sum) from
    (this _).2
  intro s
  induction s with
  | nil =>
    refine ⟨analyticAt_const, ?_⟩
    simp [coefRet, coef_zero]
  | cons c s ih =>
    obtain ⟨hc, ht⟩ := placement_coeff Q L p x w ρ η a k b hk hf c
    simp only [List.map_cons, List.sum_cons]
    refine ⟨hc.add ih.1, ?_⟩
    rw [coef_add b hc ih.1, ht, ih.2]
    simp only [coefRet, map_add, MvPolynomial.coeff_add]

/-- Outside D8's degree box every summand of this bucket vanishes.
Use the same pre-grid bound as CA1V2_P8.lean:61–73. -/
private lemma phi_eq (hw : x.P.live w) (a : A3) (k : ℕ) :
    phi Q L p x w ρ a k = fun v =>
      (SC.KID.extFull x.P x.Dr p.rb p.bexp x.n x.T x.t w : ℂ) *
        ∫ η, P8.bucket Q p x L w ρ a k η v ∂μ L p x := by
  classical
  unfold phi
  split
  · rfl
  rename_i hout
  have hz (η : Ω L p x) (v : ℂ) : P8.bucket Q p x L w ρ a k η v = 0 := by
    unfold P8.bucket
    apply List.sum_eq_zero
    intro y hy
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hy
    apply if_neg
    rintro ⟨rfl,rfl⟩
    obtain ⟨s, hs, hcs⟩ := List.mem_flatMap.mp (List.mem_filter.mp hc).1
    refine hout ⟨x.P.sdl_bareLive_of_live w hw, ?_, D5.le_preGridMax L p x
      (fun _ => zGrade) w hs hcs⟩
    have hu : (uGrade c).1 + (uGrade c).2.1 + (uGrade c).2.2 ≤ uCap L p x :=
      le_trans (D5.le_preGridMax L p x (fun _ c =>
        (uGrade c).1 + (uGrade c).2.1 + (uGrade c).2.2) w hs hcs) (le_max_right _ _)
    simp only [boxU, mem_product, mem_range]
    omega
  funext v
  simp [hz]

end P9

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)

local notation "L₀" => plan hd Q ε h

namespace P9

/-- The scalar is analytic on the same domain as the uncut sum
(CA1V2JSelected.lean:86–93). -/
theorem localJet :
    ∀ w : Word d x.t, x.P.live w → ∀ ρ η, ∀ I ∈ parts L₀ p x,
      DifferentiableOn ℂ (localVal Q L₀ p x w ρ η I) (dom L₀) ∧
      (∀ u z, ∀ v ∈ dom L₀, full Q L₀ p x w ρ η I u z v =
        mon I.intrinsic u * z^I.cost * localVal Q L₀ p x w ρ η I v) ∧
      ∀ b, keep (H p x) I.intrinsic I.cost b →
        coefRet I.intrinsic I.cost b (jet Q L₀ p x w ρ η I) =
          taylorCoef b (localVal Q L₀ p x w ρ η I) := by
  intro w _ ρ η I _
  refine ⟨fun v hv => ?_, fun _ _ _ _ => rfl, fun b hb => ?_⟩
  · have hs := P8.plan_sep hd Q ε h p x w ρ (P8.plan_effective hd Q ε h p x v hv) I
    exact (hs.analytic η).differentiableAt.differentiableWithinAt
  · rw [coefRet, encode_jet, encode_coeff, if_pos ⟨rfl, rfl⟩, clipped_coeff I _ hb]

/-- Coefficients at fixed hidden data, before the integral of CA1V2JA.lean:669–674. -/
lemma jetSum_coeff (w : Word d x.t) (ρ : Fin x.t → Fin m) (a : A3) (k b : ℕ)
    (hk : keep (H p x) a k b) (η : Ω L₀ p x) :
    taylorCoef b (P8.bucket Q p x L₀ w ρ a k η) =
      coefRet a k b (jetSum (make hd Q ε h p x) w ρ η) :=
  bucket_coeff Q L₀ p x w ρ η a k b hk fun I =>
    (P8.zero_sep hd Q ε h p x w ρ I).analytic η

/-- The first integrability clause of the exchange (CA1V2JSelected.lean:111–116). -/
lemma integrable_jetSum (w : Word d x.t) (ρ : Fin x.t → Fin m) (a : A3) (k b : ℕ)
    (hk : keep (H p x) a k b) :
    Integrable (fun η : Ω L₀ p x => coefRet a k b (jetSum (make hd Q ε h p x) w ρ η))
      (μ L₀ p x) := by
  have hs := P8.bucket_sep Q p x L₀ w ρ (P8.zero_sep hd Q ε h p x w ρ) a k
  simpa only [jetSum_coeff hd Q ε h p x w ρ a k b hk] using
    (hs.taylor b).integrable (μ := μ L₀ p x)

/-- The exterior is constant in the Taylor variable (CA1V2JA.lean:669–674). -/
theorem jetAt :
    ∀ w : Word d x.t, x.P.live w → ∀ ρ (a : A3) k b,
      a.1+a.2.1+a.2.2 ≤ cutL p.CH x.n x.s → k ≤ cutL p.CH x.n x.s → b ≤ cutL p.CH x.n x.s →
      taylorCoef b (phi Q L₀ p x w ρ a k) =
        ((maskV x.P x.n x.T x.t w * cstar d * x.P.dampU x.Dr p.rb p.bexp x.t w : ℝ) : ℂ) *
          ∫ η, coefRet a k b (jetSum (make hd Q ε h p x) w ρ η) ∂μ L₀ p x := by
  intro w hw ρ a k b ha hk hb
  have hs := P8.bucket_sep Q p x L₀ w ρ (P8.zero_sep hd Q ε h p x w ρ) a k
  rw [phi_eq Q L₀ p x w ρ hw, coef_const_mul, coef_integral _ hs]
  simp_rw [jetSum_coeff hd Q ε h p x w ρ a k b ⟨ha,hk,hb⟩]
  rfl

end P9

section
-- Keep the scheduled P5 arguments at both assembly interfaces.
set_option linter.unusedVariables false

/-- Local coefficients for the fixed family (CA1V2JSelected.lean:190). -/
theorem localJet_proof (hx : OK (L₀).K ε p x)
    (h_paid : Paid (make hd Q ε h p x))
    (h_graded : Graded (make hd Q ε h p x)) :
    LocalJet (make hd Q ε h p x) (aux hd Q ε h p x) :=
  P9.localJet hd Q ε h p x

/-- Integrated retained coefficients for the same family (CA1V2JSelected.lean:191). -/
theorem jetAt_proof (hx : OK (L₀).K ε p x)
    (h_paid : Paid (make hd Q ε h p x))
    (h_graded : Graded (make hd Q ε h p x)) :
    JetAt (make hd Q ε h p x) :=
  P9.jetAt hd Q ε h p x

end
end CritFPTAS.CA1V2J
end
