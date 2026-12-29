import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D13
import CritFPTAS.CA1V2_P6
import CritFPTAS.CA1V2_P9
import CritFPTAS.CA1V2_P10
import CritFPTAS.CA1V2_P11
import CritFPTAS.ahm2bN_rd5_identity

/-!
# CA-1 v2, P21. The recorded and implicit sums

CA1V2JSelected.lean:104–116 and packets.md:81–115. Keep list
multiplicities in both D8 placements and D9 fibres. Only physical
addresses are deduplicated, after the disjointness test.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P21
open Finset MeasureTheory AH AH.N ReadoutAsm CA2 SC.Phi P8
set_option maxHeartbeats 190000
set_option maxRecDepth 4096

section Polynomial

variable {α ι : Type} [MeasurableSpace α]

/-- Fixed polynomials with bounded measurable scalar coefficients
(CA1V2_P8_Weights.lean:106–129). -/
private inductive Poly : (α → RPol) → Prop
  | term {a : α → ℂ} (ha : BM a) (p : RPol) : Poly (fun η => MvPolynomial.C (a η) * p)
  | add {f g} (hf : Poly f) (hg : Poly g) : Poly (fun η => f η + g η)

namespace Poly
variable {f g : α → RPol}

private lemma const (p : RPol) : Poly (fun _ : α => p) := by
  simpa using term (BM.const (α := α) 1) p

private lemma mul (hf : Poly f) (hg : Poly g) : Poly (fun η => f η * g η) := by
  induction hf with
  | add _ _ ih ik => simp_rw [add_mul]; exact ih.add ik
  | term ha p =>
    induction hg with
    | add _ _ ih ik => simp_rw [mul_add]; exact ih.add ik
    | term hb q =>
      convert term (ha.mul hb) (p * q) using 1
      funext η
      rw [map_mul, mul_mul_mul_comm]

private lemma sum (s : Finset ι) {F : ι → α → RPol} (h : ∀ i ∈ s, Poly (F i)) :
    Poly (fun η => ∑ i ∈ s, F i η) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (α := α) 0
  | insert i s hi ih =>
    simp_rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun _ hj => h _ (mem_insert_of_mem hj))

private lemma prod (s : Finset ι) {F : ι → α → RPol} (h : ∀ i ∈ s, Poly (F i)) :
    Poly (fun η => ∏ i ∈ s, F i η) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (α := α) 1
  | insert i s hi ih =>
    simp_rw [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun _ hj => h _ (mem_insert_of_mem hj))

private lemma listSum (s : List ι) {F : ι → α → RPol} (h : ∀ i, Poly (F i)) :
    Poly (fun η => (s.map fun i => F i η).sum) := by
  induction s with
  | nil => exact const 0
  | cons i s ih => simpa only [List.map_cons, List.sum_cons] using (h i).add ih

private lemma listProd (s : List ι) {F : ι → α → RPol} (h : ∀ i, Poly (F i)) :
    Poly (fun η => (s.map fun i => F i η).prod) := by
  induction s with
  | nil => exact const 1
  | cons i s ih => simpa only [List.map_cons, List.prod_cons] using (h i).mul ih

private lemma ret (hf : Poly f) (a : A3) (k b : ℕ) :
    BM (fun η => coefRet a k b (f η)) := by
  simp only [rd5i_coefRet_eq]
  induction hf with
  | term ha p =>
    simp only [← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul]
    exact ha.mul (BM.const _)
  | add _ _ ih ik => simp only [map_add]; exact ih.add ik

end Poly
end Polynomial

variable {d m : ℕ} (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
  (w : Word d x.t) (ρ : Fin x.t → Fin m)

def piece (c : List (Part d x.t)) (η : Ω L p x) : RPol :=
  (c.map (jet Q L p x w ρ η)).prod

open Classical in
def allowed (c : List (Part d x.t)) : Finset (Finset (Name L p x)) :=
  univ.filter fun F => sep (kit Q L p x).tpl F ∧ ∀ i ∈ F, ¬ ban L p x w c i

/-- Terminal multiplier of CA1V2JA.lean:282–286. -/
def forecast (n : Name L p x) (η : Ω L p x) : ℂ :=
  match kind L p x n with
  | .D j =>
    (1 - (d : ℂ) * (if slotChron w (procTime (iv L p x n)) = some j then 1 else 0)) *
      bs L p x w η (procTime (iv L p x n)) j
  | _ => fore L p x w η n

/-- One unsigned static summand, with its actual forecast and Taylor grade zero. -/
def entry (n : Name L p x) (I : Part d x.t) (η : Ω L p x) : RPol :=
  let a := iv L p x n
  let v := (D9.priorityFactor Q I.hist.src w ρ : ℂ) *
    D9.multiplier L p x (D9.slots a w) η a.cls I
  MvPolynomial.C (forecast L p x w n η * v) * RD12L.d7Mono I.intrinsic I.cost 0 0

def free (n : Name L p x) (η : Ω L p x) : RPol :=
  let f := fiber L p x n
  ∑ j : Fin f.length, entry Q L p x w ρ n (f.get j) η

def factor (n : Name L p x) (η : Ω L p x) : ℂ :=
  1 + D7.sign L p x η (D9.address L p x w n)

private lemma factor_move (f s u v : ℂ) (z : RPol) :
    MvPolynomial.C f * (MvPolynomial.C (s * u * v) * z) =
      MvPolynomial.C s * (MvPolynomial.C (f * (u * v)) * z) := by
  rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, mul_assoc s u v, mul_left_comm f]

lemma weight_eq (n : Name L p x) (η : Ω L p x) :
    (kit Q L p x).weight w ρ η n =
      MvPolynomial.C (factor L p x w n η) * free Q L p x w ρ n η := by
  trans MvPolynomial.C (forecast L p x w n η) * coef Q L p x w ρ η n
  · simp only [Engine.weight, kit, forecast]
    cases kind L p x n <;> rfl
  simp only [coef, free, Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  exact factor_move _ _ _ _ _

private lemma poly_piece (c : List (Part d x.t))
    (hs : ∀ I, Sep 0 (fun η => localVal Q L p x w ρ η I)) :
    Poly (piece Q L p x w ρ c) := by
  unfold piece
  refine Poly.listProd _ fun I => ?_
  simp only [jet]
  split
  · exact Poly.sum _ fun b _ => Poly.term ((hs I).taylor b) _
  · exact Poly.const 0

private abbrev State := Finset x.V × Finset x.V × ((D6.hidden x L p).toV2.St → Bool)
private def state (η : Ω L p x) : State L p x := (η.1.1,η.1.2.1,η.1.2.2.1)
private def fix (s : State L p x) : Ω L p x :=
  ((s.1, s.2.1, s.2.2, (basePoint L p x).1.2.2.2), (basePoint L p x).2)

private lemma finite_state (f : Ω L p x → ℂ)
    (h : ∀ η, f (fix L p x (state L p x η)) = f η) : BM f := by
  have hm : Measurable (state L p x) := by unfold state; fun_prop
  simpa only [h] using BM.of_fintype (fun s => f (fix L p x s)) hm

private lemma bm_forecast (n : Name L p x) : BM (forecast L p x w n) := by
  apply finite_state
  intro η
  unfold forecast
  split <;> rfl

private lemma bm_row (I : IRec2 d) (q : D4.Inc d) (hq : q.1.isStatic = true) :
    BM (fun η => D9.staticRow L p x w η I q) := by
  have ht : q.1.term = .static := by simp [RowD.isStatic] at hq; exact hq.1.1.1
  apply finite_state
  intro η
  simp only [D9.staticRow]
  split
  · next he =>
    split
    · simp only [D8.row, ht, reduceCtorEq, if_false]
      split
      · rfl
      · simp only [D8.before, he, ht]
        simp only [D8.atDepth, he]
        rfl
    · rfl
  · rfl
  · rfl


private lemma bm_mul (dir : Bool) (I : Part d x.t) (hi : I.recd.base.implicitShape = true) :
    BM (fun η => D9.multiplier L p x w η dir I) := by
  have hr : BM (fun η => D9.replay L p x w η dir I) :=
    finite_state L p x _ (fun _ => rfl)
  unfold D9.multiplier
  refine ((hr.mul (P8.cover L p x w I)).mul (bounded_emit L p x w I)).mul ?_
  have ha : ∀ q ∈ D4.rows I.recd, q.1.isStatic = true := by
    intro q hq
    simp only [IRec.implicitShape, Bool.and_eq_true, List.all_eq_true] at hi
    exact hi.1.1.2 q.1 (List.of_mem_zip hq).1
  generalize D4.rows I.recd = s at ha ⊢
  induction s with
  | nil => exact BM.const 1
  | cons q s ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (bm_row L p x w I.recd q (ha q (by simp))).mul
      (ih fun r hr => ha r (List.mem_cons_of_mem _ hr))

private lemma poly_free (n : Name L p x) : Poly (free Q L p x w ρ n) := by
  unfold free
  refine Poly.sum _ fun j _ => ?_
  have hi := ((D9.mem_fiber L p x n _).mp (List.get_mem _ j)).2.1
  exact Poly.term ((bm_forecast L p x w n).mul
    ((BM.const _).mul (bm_mul L p x _ _ _ hi))) _

private lemma bm_factor (n : Name L p x) : BM (factor L p x w n) := by
  refine (BM.const 1).add (BM.of_fintype (fun a : Fin 2 => unitRoot 2 a)
    (g := fun η : Ω L p x => D7.signs L p x η (D9.address L p x w n)) ?_)
  unfold D7.signs
  fun_prop

def unsigned (c : List (Part d x.t)) (F : Finset (Name L p x)) (η : Ω L p x) : RPol :=
  piece Q L p x w ρ c η * ∏ n ∈ F, free Q L p x w ρ n η

def signed (c : List (Part d x.t)) (F : Finset (Name L p x)) (η : Ω L p x) : RPol :=
  piece Q L p x w ρ c η * ∏ n ∈ F, (kit Q L p x).weight w ρ η n

lemma signed_eq (c : List (Part d x.t)) (F : Finset (Name L p x)) (η : Ω L p x) :
    signed Q L p x w ρ c F η =
      MvPolynomial.C (∏ n ∈ F, factor L p x w n η) * unsigned Q L p x w ρ c F η := by
  simp only [signed, weight_eq, prod_mul_distrib, unsigned, map_prod]
  exact mul_left_comm _ _ _

variable (hs : ∀ I, Sep 0 (fun η => localVal Q L p x w ρ η I))
include hs in
private lemma poly_unsigned (c : List (Part d x.t)) (F : Finset (Name L p x)) :
    Poly (unsigned Q L p x w ρ c F) :=
  (poly_piece Q L p x w ρ c hs).mul (Poly.prod F fun i _ => poly_free Q L p x w ρ i)

include hs in
private lemma poly_signed (c : List (Part d x.t)) (F : Finset (Name L p x)) :
    Poly (signed Q L p x w ρ c F) := by
  rw [show signed Q L p x w ρ c F = _ from funext (signed_eq Q L p x w ρ c F)]
  have hp := Poly.term (BM.prod F fun i _ => bm_factor L p x w i) 1
  simp only [mul_one] at hp
  exact hp.mul (poly_unsigned Q L p x w ρ hs c F)

def expanded (W : List (Part d x.t) → Finset (Name L p x) → Ω L p x → RPol)
    (η : Ω L p x) : RPol :=
  ((recorded L p x w).map fun c => ∑ F ∈ allowed Q L p x w c, W c F η).sum



section Averages

variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
  {ν : Measure A} {τ : Measure B} [IsProbabilityMeasure ν] [IsProbabilityMeasure τ]

private lemma bySection {f g : A × B → ℂ} (hf : BM f) (hg : BM g)
    (he : ∀ a, (∫ b, f (a,b) ∂τ) = ∫ b, g (a,b) ∂τ) :
    (∫ y, f y ∂ν.prod τ) = ∫ y, g y ∂ν.prod τ := by
  rw [integral_prod _ hf.integrable, integral_prod _ hg.integrable]
  simp_rw [he]

private lemma eraseFactor {g : A → ℂ} (hg : BM g) (hi : (∫ a, g a ∂ν) = 1)
    {f : A × B → ℂ} (hf : BM f) (a₀ : A) (he : ∀ a b, f (a,b) = f (a₀,b)) :
    (∫ y, g y.1 * f y ∂ν.prod τ) = ∫ y, f y ∂ν.prod τ := by
  rw [integral_prod_symm _ ((hg.comp measurable_fst).mul hf).integrable,
    integral_prod_symm _ hf.integrable]
  apply integral_congr_ae
  filter_upwards with b
  have hf' : (fun a => f (a,b)) = fun _ => f (a₀,b) := funext fun a => he a b
  change (∫ a, g a * (fun a => f (a,b)) a ∂ν) = ∫ a, (fun a => f (a,b)) a ∂ν
  rw [hf', integral_mul_const, hi, one_mul, integral_const, probReal_univ, one_smul]

private lemma sections {f : A × B → ℂ} (hf : BM f) (a : A) :
    BM (fun b => f (a,b)) := hf.comp (measurable_const.prodMk measurable_id)

end Averages

open D7 in
private lemma average (hd : 2 ≤ d) (hK : (D6.Grid L p x).Ok)
    (S : Finset (SignAddr L p x)) (f : Ω L p x → ℂ) (hf : BM f)
    (he : ∀ a c z s r, f (a,c,z,s,r) = f (a,c,z,0,r)) :
    (∫ η, (∏ j ∈ S, (1 + sign L p x η j)) * f η ∂μ L p x) =
      ∫ η, f η ∂μ L p x := by
  let g := fun s : Signs L p x => ∏ j ∈ S, (1 + unitRoot 2 (s j))
  have hg : BM g := BM.of_fintype g measurable_id
  have hi : (∫ s, g s ∂signLaw L p x) = 1 := by
    simpa [g] using sign_moment L p x S ∅
  have hs := sampleLaw_prob L p x hd hK
  have hc := coverPoint_prob _ hK
  have hu := N2.unitLaw_prob
  have ht := uniform_prob (by decide : 0 < 2)
  have _ss : IsProbabilityMeasure (signLaw L p x) := by unfold signLaw; infer_instance
  have hp := uniform_prob (show 0 < order L p x from Nat.succ_pos _)
  have hw := RD4L.w_law (occurrences L p x)
  have hr := discrete_prob _ hw.1 hw.2.1
  have hb : BM (fun η : Ω L p x => g (signs L p x η) * f η) :=
    (hg.comp (by unfold signs; fun_prop)).mul hf
  rw [μ_eq L p x hd hK]
  unfold extraLaw coverLaw fourierLaw signLaw phaseLaw collisionLaw
  refine bySection hb hf fun a => ?_
  refine bySection (sections hb a) (sections hf a) fun c => ?_
  refine bySection (sections (sections hb a) c) (sections (sections hf a) c) fun z => ?_
  exact eraseFactor hg hi (sections (sections (sections hf a) c) z) 0 (he a c z)


def amount (a : A3) (k b : ℕ) (W : Ω L p x → RPol) : ℂ :=
  ∫ η, coefRet a k b (W η) ∂μ L p x

private lemma amount_list {ι : Type} (a : A3) (k b : ℕ) (s : List ι)
    (f : ι → Ω L p x → RPol) (hf : ∀ i, Poly (f i)) :
    amount L p x a k b (fun η => (s.map fun i => f i η).sum) =
      (s.map fun i => amount L p x a k b (f i)).sum := by
  induction s with
  | nil => simp [amount, rd5i_coefRet_eq]
  | cons i s ih =>
    simp only [List.map_cons, List.sum_cons, ← ih]
    have h1 := ((hf i).ret a k b).integrable (μ := μ L p x)
    have h2 := ((Poly.listSum s hf).ret a k b).integrable (μ := μ L p x)
    simp only [amount, rd5i_coefRet_eq, map_add] at h1 h2 ⊢
    exact integral_add h1 h2

private lemma amount_sum {ι : Type} (a : A3) (k b : ℕ) (s : Finset ι)
    (f : ι → Ω L p x → RPol) (hf : ∀ i ∈ s, Poly (f i)) :
    amount L p x a k b (fun η => ∑ i ∈ s, f i η) =
      ∑ i ∈ s, amount L p x a k b (f i) := by
  simp only [amount, rd5i_coefRet_eq, map_sum]
  apply integral_finsetSum
  intro i hi
  simpa only [rd5i_coefRet_eq] using ((hf i hi).ret a k b).integrable (μ := μ L p x)

section NoSigns
variable (a : D6.Sample L p x) (z : D7.Cover L p x) (y : D7.Fourier L p x)
  (s : D7.Signs L p x) (r : D7.Phases L p x × D7.Collisions L p x)
local notation "η₁" => ((a,z,y,s,r) : Ω L p x)
local notation "η₀" => ((a,z,y,0,r) : Ω L p x)

private lemma depth_sign :
    D8.atDepth L p x w η₁ = D8.atDepth L p x w η₀ := by
  funext I q i n v
  have he : D8.cube L p x η₁ = D8.cube L p x η₀ := rfl
  simp only [D8.atDepth, D8.status, D8.vacancy, D8.output, he, D8.phase, D8.matrixW,
    D7.W,D7.collisions]

private lemma change_sign (u : D8.Request x) :
    D8.change L p x η₁ u = D8.change L p x η₀ u := by
  funext B v
  simp only [D8.change, depth_sign L p x u.path a z y s r]

private lemma before_sign :
    D8.before L p x w η₁ = D8.before L p x w η₀ := by
  funext I q i
  have hf : D8.first L p x w η₁ = D8.first L p x w η₀ := by
    funext j g R reach
    have he : D8.retained L p x w η₁ = D8.retained L p x w η₀ := rfl
    simp only [D8.first, he]
  simp only [D8.before, hf, D8.vacancy, depth_sign L p x w a z y s r]

private lemma row_sign : D8.row L p x w η₁ = D8.row L p x w η₀ := by
  have hd : D8.deformation L p x η₁ = D8.deformation L p x η₀ := by
    funext u v
    simp only [D8.deformation, D8.low, D8.high, D8.difference, D8.testProduct,
      D8.read, D8.frequency, D7.fourier, D8.response, D8.remainder, change_sign L p x a z y s r]
  funext I q v
  simp only [D8.row, hd, before_sign L p x w a z y s r]

private lemma emission_sign : D8.emit L p x w η₁ = D8.emit L p x w η₀ := by
  have hf : D8.frequency L p x η₁ = D8.frequency L p x η₀ := by
    funext u B k
    simp only [D8.frequency,D7.fourier]
  have he : D8.entries L p x η₁ = D8.entries L p x η₀ := by
    have hl : D8.lowPhase L p x η₁ = D8.lowPhase L p x η₀ := by
      funext u n B j
      simp only [D8.lowPhase, hf]
    funext u
    simp only [D8.entries, hl]
  have hp : D8.phaseAt L p x η₁ = D8.phaseAt L p x η₀ := by
    funext b
    simp only [D8.phaseAt,D8.dictionary,he]
  funext I
  simp only [D8.emit,hp]

private lemma jet_sign : jet Q L p x w ρ η₁ = jet Q L p x w ρ η₀ := by
  have he : D8.scalar L p x w η₁ Q ρ = D8.scalar L p x w η₀ Q ρ := by
    funext I v
    simp only [D8.scalar, row_sign L p x w a z y s r, emission_sign L p x w a z y s r,
      D8.coverFactor,D8.tagValue,D7.cover,D8.replayFactor]
  funext I
  simp only [jet,he]

private lemma multiplier_sign : D9.multiplier L p x w η₁ = D9.multiplier L p x w η₀ := by
  have hrow : D9.staticRow L p x w η₁ = D9.staticRow L p x w η₀ := by
    funext I q
    simp only [D9.staticRow, D8.vacancy, row_sign L p x w a z y s r]
  funext dir I
  simp only [D9.multiplier,hrow,emission_sign L p x w a z y s r,D8.coverFactor,
    D8.tagValue,D7.cover,D9.replay]

private lemma unsigned_sign (c : List (Part d x.t)) (F : Finset (Name L p x)) :
    unsigned Q L p x w ρ c F η₁ = unsigned Q L p x w ρ c F η₀ := by
  have hf (n : Name L p x) : forecast L p x w n η₁ = forecast L p x w n η₀ := by
    unfold forecast
    split <;> rfl
  have hm (w' : Word d x.t) := multiplier_sign L p x w' a z y s r
  simp only [unsigned, piece, jet_sign Q L p x w ρ a z y s r, free, entry, hm, hf]

end NoSigns
include hs in
private lemma amount_sign (hd : 2 ≤ d) (hK : (D6.Grid L p x).Ok)
    (a : A3) (k b : ℕ) (c : List (Part d x.t)) (F : Finset (Name L p x))
    (hinj : Set.InjOn (D9.address L p x w) F) :
    amount L p x a k b (signed Q L p x w ρ c F) =
      amount L p x a k b (unsigned Q L p x w ρ c F) := by
  let f := unsigned Q L p x w ρ c F
  have hi := average L p x hd hK (F.image (D9.address L p x w))
    (fun η => coefRet a k b (f η)) ((poly_unsigned Q L p x w ρ hs c F).ret a k b)
    (fun a' z y s r => congrArg (coefRet a k b) (unsigned_sign Q L p x w ρ a' z y s r c F))
  simp only [prod_image hinj] at hi
  refine Eq.trans ?_ hi
  unfold amount
  apply integral_congr_ae
  filter_upwards with η
  simp only [signed_eq, rd5i_coefRet_eq, ← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul]
  rfl

section Plan
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "D₀" => (make hd Q ε h p x)
local notation "A₀" => (aux hd Q ε h p x)

variable (w : Word d x.t) (ρ : Fin x.t → Fin m)

private lemma filter_irrel {α : Type} {f : α → Prop} {a b : DecidablePred f} {s : Finset α} :
    @Finset.filter α f a s = @Finset.filter α f b s := by
  rw [Subsingleton.elim a b]

lemma middle_eq (η : Ω L₀ p x) :
    middle D₀ A₀ w ρ η = expanded Q L₀ p x w (signed Q L₀ p x w ρ) η := by
  simp only [middle, expanded, signed, Finset.mul_sum, make, aux, allowed, piece]
  apply congrArg List.sum
  refine List.map_congr_left fun c _ => ?_
  refine sum_congr ?_ fun F _ => rfl
  exact @filter_irrel _ _ _ _ _

/-- Each coefficient is integrable on the original space, even before
using the address test or the cut. -/
lemma integrable_middle (a : A3) (k b : ℕ) :
    Integrable (fun η : Ω L₀ p x => coefRet a k b (middle D₀ A₀ w ρ η)) (μ L₀ p x) := by
  simp_rw [middle_eq hd Q ε h p x]
  apply BM.integrable
  apply Poly.ret
  unfold expanded
  apply Poly.listSum
  intro c
  exact Poly.sum _ (fun F _ => poly_signed Q L₀ p x w ρ (P8.zero_sep hd Q ε h p x w ρ) c F)

lemma address_inj (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    {c : List (Part d x.t)} {F : Finset (Name L₀ p x)} (hf : F ∈ allowed Q L₀ p x w c) :
    Set.InjOn (D9.address L₀ p x w) F := by
  classical
  have hk := P10.keys hd Q ε h p x hx
  have hp := physical_proof D₀ (fun v hv i => congrArg Prod.fst ((hk v hv).1 i))
  intro i hi j hj e
  by_contra hn
  exact hp w hw i j (congrArg Subtype.val e) ((mem_filter.mp hf).2.1 hi hj hn)

/-- Average the physical signs only after restricting to the actual
permitted subsets. No independence is imposed on the remaining factors. -/
lemma middle_average (hx : OK (L₀).K ε p x) (hw : x.P.live w) (a : A3) (k b : ℕ) :
    (∫ η : Ω L₀ p x, coefRet a k b (middle D₀ A₀ w ρ η) ∂μ L₀ p x) =
      ((recorded L₀ p x w).map fun c => ∑ F ∈ allowed Q L₀ p x w c,
        amount L₀ p x a k b (unsigned Q L₀ p x w ρ c F)).sum := by
  have hp := poly_signed Q L₀ p x w ρ (P8.zero_sep hd Q ε h p x w ρ)
  simp_rw [middle_eq hd Q ε h p x]
  refine (amount_list L₀ p x a k b (recorded L₀ p x w)
    (fun c η => ∑ F ∈ allowed Q L₀ p x w c, signed Q L₀ p x w ρ c F η)
    (fun c => Poly.sum _ fun F _ => hp c F)).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro c _
  refine (amount_sum L₀ p x a k b _ (signed Q L₀ p x w ρ c) (fun F _ => hp c F)).trans ?_
  apply sum_congr rfl
  intro F hF
  exact amount_sign Q L₀ p x w ρ (P8.zero_sep hd Q ε h p x w ρ) hd
    (P6.grid hd Q ε h p x).2.1 a k b c F (address_inj hd Q ε h p x w hx hw hF)
end Plan


/-! ### Occurrence sums and the retained grades -/

/-- Positions keep even coinciding histories distinct. A name with an
empty fibre gives no choices. -/
abbrev Choices (F : Finset (Name L p x)) :=
  ∀ i : ↥F, Fin (fiber L p x i.val).length

def chosen {F : Finset (Name L p x)} (j : Choices L p x F) (i : ↥F) :=
  (fiber L p x i.val).get (j i)

def occurrence (c : List (Part d x.t)) (F : Finset (Name L p x))
    (j : Choices L p x F) (η : Ω L p x) :=
  piece Q L p x w ρ c η * ∏ i : ↥F, entry Q L p x w ρ i.val (chosen L p x j i) η

lemma unsigned_eq (c : List (Part d x.t)) (F : Finset (Name L p x)) (η : Ω L p x) :
    unsigned Q L p x w ρ c F η =
      ∑ j : Choices L p x F, occurrence Q L p x w ρ c F j η := by
  unfold unsigned occurrence chosen
  rw [← Finset.mul_sum, ← Finset.prod_attach F]
  congr 1
  exact Fintype.prod_sum (fun (i : ↥F) (k : Fin (fiber L p x i.val).length) =>
    entry Q L p x w ρ i.val ((fiber L p x i.val).get k) η)

include hs in
private lemma poly_occurrence (c : List (Part d x.t)) (F : Finset (Name L p x))
    (j : Choices L p x F) : Poly (occurrence Q L p x w ρ c F j) := by
  unfold occurrence
  refine (poly_piece Q L p x w ρ c hs).mul (Poly.prod _ fun i _ => ?_)
  have hi := ((D9.mem_fiber L p x i.val _).mp (List.get_mem _ (j i))).2.1
  exact Poly.term ((bm_forecast L p x w i.val).mul
    ((BM.const _).mul (bm_mul L p x _ _ _ hi))) _

/-- Keep the exact original and cost grades through the auxiliary
specialization. The Taylor grade is left free. -/
private def AtGrade (a : A3) (k : ℕ) (P : RPol) : Prop :=
  ∀ u ∈ (setE1 P).support, (u 0, u 1, u 2) = a ∧ u 3 = k

namespace AtGrade
variable {a a' : A3} {k k' : ℕ} {P T : RPol}

private lemma one : AtGrade 0 0 1 := by
  intro u hu
  simp only [map_one, MvPolynomial.support_one, mem_singleton] at hu
  subst u
  exact ⟨rfl,rfl⟩

private lemma term (a : A3) (k b e : ℕ) (z : ℂ) :
    AtGrade a k (MvPolynomial.C z * RD12L.d7Mono a k b e) := by
  -- The same specialization as CA1V2_P9.lean:138–143.
  have he : setE1 (MvPolynomial.C z * RD12L.d7Mono a k b e) =
      MvPolynomial.monomial (retExp a k b) z := by
    simp [setE1, RD12L.d7Mono, PhiIn.monoU]
    simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, MvPolynomial.C_apply,
      zero_add, mul_one, retExp]
  intro u hu
  rw [he] at hu
  obtain rfl := mem_singleton.mp (MvPolynomial.support_monomial_subset hu)
  simp [retExp]

private lemma mul (hp : AtGrade a k P) (ht : AtGrade a' k' T) :
    AtGrade (a + a') (k + k') (P * T) := by
  classical
  intro u hu
  rw [map_mul] at hu
  obtain ⟨v,hv,y,hy,rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hu)
  rw [← (hp v hv).1, ← (hp v hv).2, ← (ht y hy).1, ← (ht y hy).2]
  exact ⟨rfl,rfl⟩

private lemma prod {ι : Type} (s : Finset ι) (δ : ι → A3) (z : ι → ℕ) (f : ι → RPol)
    (hf : ∀ i, AtGrade (δ i) (z i) (f i)) :
    AtGrade (∑ i ∈ s, δ i) (∑ i ∈ s, z i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | insert i s hi ih => simpa only [prod_insert hi, sum_insert hi] using (hf i).mul ih

private lemma eq_of_ne (hp : AtGrade a k P) {b : ℕ} (h : coefRet a' k' b P ≠ 0) :
    a = a' ∧ k = k' := by
  have hu := hp (retExp a' k' b) (MvPolynomial.mem_support_iff.mpr h)
  exact ⟨hu.1.symm.trans (by simp [retExp]),hu.2.symm.trans (rd5i_retExp_three _ _ _)⟩

end AtGrade

private lemma piece_grade (c : List (Part d x.t)) (η : Ω L p x) :
    AtGrade (D8.uGrade c) (D8.zGrade c) (piece Q L p x w ρ c η) := by
  induction c with
  | nil => exact AtGrade.one
  | cons i c ih =>
    have hi : AtGrade i.intrinsic i.cost (jet Q L p x w ρ η i) := by
      intro u hu
      simp only [jet] at hu
      split at hu
      · rw [map_sum] at hu
        obtain ⟨j,_,hj⟩ := mem_biUnion.mp (MvPolynomial.support_sum hu)
        exact AtGrade.term i.intrinsic i.cost j i.aux
          (taylorCoef j (D8.scalar L p x w η Q ρ i)) u hj
      · simp at hu
    exact hi.mul ih

def originalGrade (c : List (Part d x.t)) {F : Finset (Name L p x)} (j : Choices L p x F) :=
  D8.uGrade c + ∑ i : ↥F, (chosen L p x j i).intrinsic

def costGrade (c : List (Part d x.t)) {F : Finset (Name L p x)} (j : Choices L p x F) :=
  D8.zGrade c + ∑ i : ↥F, (chosen L p x j i).cost

private lemma occurrence_grade (c : List (Part d x.t)) (F : Finset (Name L p x))
    (j : Choices L p x F) (η : Ω L p x) :
    AtGrade (originalGrade L p x c j) (costGrade L p x c j) (occurrence Q L p x w ρ c F j η) :=
  (piece_grade Q L p x w ρ c η).mul
    (AtGrade.prod univ (fun i => (chosen L p x j i).intrinsic) (fun i => (chosen L p x j i).cost)
      (fun i => entry Q L p x w ρ i.val (chosen L p x j i) η) fun _ => AtGrade.term _ _ 0 0 _)

lemma length_le_cost (c : List (Part d x.t)) {F : Finset (Name L p x)} (j : Choices L p x F) :
    D8.zGrade c + ∑ n ∈ F, (iv L p x n).len ≤ costGrade L p x c j := by
  unfold costGrade
  rw [← Finset.sum_attach F]
  exact Nat.add_le_add_left (Finset.sum_le_sum fun i _ => (D9.grades L p x i.val (j i)).2.1) _

/-- Cut at the retained cost. Retaining the whole fibre until this step
is essential since distinct occurrences of a name can have different costs. -/
def surviving (c : List (Part d x.t)) (F : Finset (Name L p x)) (a : A3) (k : ℕ) :=
  (univ : Finset (Choices L p x F)).filter fun j =>
    originalGrade L p x c j = a ∧ costGrade L p x c j = k

lemma length_le_of_mem {c : List (Part d x.t)} {F : Finset (Name L p x)}
    {a : A3} {k : ℕ} {j : Choices L p x F} (hj : j ∈ surviving L p x c F a k) :
    D8.zGrade c + ∑ n ∈ F, (iv L p x n).len ≤ k :=
  (length_le_cost L p x c j).trans_eq (mem_filter.mp hj).2.2

include hs in
private lemma amount_occurrences (c : List (Part d x.t)) (F : Finset (Name L p x))
    (a : A3) (k b : ℕ) :
    amount L p x a k b (unsigned Q L p x w ρ c F) =
      ∑ j ∈ surviving L p x c F a k, amount L p x a k b (occurrence Q L p x w ρ c F j) := by
  rw [show unsigned Q L p x w ρ c F = _ from funext (unsigned_eq Q L p x w ρ c F)]
  refine (amount_sum L p x a k b univ (occurrence Q L p x w ρ c F)
    (fun j _ => poly_occurrence Q L p x w ρ hs c F j)).trans ?_
  symm
  refine sum_subset (filter_subset _ _) fun j hj hn => ?_
  have he (η : Ω L p x) : coefRet a k b (occurrence Q L p x w ρ c F j η) = 0 := by
    by_contra hne
    exact hn (mem_filter.mpr ⟨hj,(occurrence_grade Q L p x w ρ c F j η).eq_of_ne hne⟩)
  simp [amount,he]

open Classical in
def missingLists : List (List (Part d x.t)) :=
  (D8.placements L p x w).filter fun c => decide (¬ D9.allRecorded c)

/-- Unhit implicit occurrences on the full-list side. -/
def remaining (a : A3) (k b : ℕ) :=
  (((missingLists L p x w).filter fun c => decide (D8.uGrade c = a ∧ D8.zGrade c = k)).map
    fun c => amount L p x a k b (piece Q L p x w ρ c)).sum

def extensions (a : A3) (k b : ℕ) :=
  ((recorded L p x w).map fun c =>
    ∑ F ∈ (allowed Q L p x w c).erase ∅, ∑ j ∈ surviving L p x c F a k,
      amount L p x a k b (occurrence Q L p x w ρ c F j)).sum

open Classical in
private lemma amount_split (a : A3) (k b : ℕ) (hk : k ≤ H p x)
    (s : List (List (Part d x.t))) :
    (s.map fun c => amount L p x a k b (piece Q L p x w ρ c)).sum =
      ((s.filter fun c => decide (D8.zGrade c ≤ H p x ∧ D9.allRecorded c)).map fun c =>
        amount L p x a k b (piece Q L p x w ρ c)).sum +
      (((s.filter fun c => decide (¬ D9.allRecorded c)).filter fun c =>
        decide (D8.uGrade c = a ∧ D8.zGrade c = k)).map fun c =>
        amount L p x a k b (piece Q L p x w ρ c)).sum := by
  classical
  induction s with
  | nil => simp
  | cons c cs ih =>
    have hz (hn : ¬ (D8.uGrade c = a ∧ D8.zGrade c = k)) :
        amount L p x a k b (piece Q L p x w ρ c) = 0 := by
      have he (η : Ω L p x) : coefRet a k b (piece Q L p x w ρ c η) = 0 := by
        by_contra hne
        exact hn ((piece_grade Q L p x w ρ c η).eq_of_ne hne)
      simp [amount,he]
    by_cases hr : D9.allRecorded c
    · by_cases hc : D8.zGrade c ≤ H p x
      · simp only [List.filter_cons, decide_eq_true_eq, hr, hc, and_self, not_true,
          ↓reduceIte, List.map_cons, List.sum_cons, ih, add_assoc]
      · have h0 := hz fun hg => hc (hg.2.trans_le hk)
        simp only [List.filter_cons, decide_eq_true_eq, hc, false_and, hr, not_true,
          ↓reduceIte, List.map_cons, List.sum_cons, ih, h0, zero_add]
    · by_cases hc : D8.uGrade c = a ∧ D8.zGrade c = k
      · simp only [List.filter_cons, decide_eq_true_eq, hr, and_false, not_false_eq_true,
          ↓reduceIte, List.map_cons, List.sum_cons, ih, hc.1, hc.2, and_self, add_left_comm]
      · simp only [List.filter_cons, decide_eq_true_eq, hr, and_false, not_false_eq_true,
          ↓reduceIte, List.map_cons, List.sum_cons, ih, hc, hz hc, zero_add]


lemma empty_allowed (c : List (Part d x.t)) : ∅ ∈ allowed Q L p x w c := by
  classical
  refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
  · intro i hi; exact False.elim (notMem_empty _ hi)
  · simp

include hs in
private lemma separate_empty (a : A3) (k b : ℕ) (c : List (Part d x.t)) :
    (∑ F ∈ allowed Q L p x w c, amount L p x a k b (unsigned Q L p x w ρ c F)) =
      amount L p x a k b (piece Q L p x w ρ c) +
      ∑ F ∈ (allowed Q L p x w c).erase ∅, ∑ j ∈ surviving L p x c F a k,
        amount L p x a k b (occurrence Q L p x w ρ c F j) := by
  rw [← add_sum_erase _ _ (empty_allowed Q L p x w c)]
  refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun F _ =>
    amount_occurrences Q L p x w ρ hs c F a k b)
  simp [amount,unsigned]

section Plan
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "D₀" => (make hd Q ε h p x)
local notation "A₀" => (aux hd Q ε h p x)

/-- Coefficientwise exchange reduces to the two sides of the restriction
of *nonempty* unhit families. Both sides retain their list multiplicities. -/
theorem coefficient_iff (hx : OK (L₀).K ε p x) (w : Word d x.t) (hw : x.P.live w)
    (ρ : Fin x.t → Fin m) (a : A3) (k b : ℕ) (hk : keep (H p x) a k b) :
    ((∫ η : Ω L₀ p x, coefRet a k b (jetSum D₀ w ρ η) ∂μ L₀ p x) =
      ∫ η : Ω L₀ p x, coefRet a k b (middle D₀ A₀ w ρ η) ∂μ L₀ p x) ↔
    remaining Q L₀ p x w ρ a k b = extensions Q L₀ p x w ρ a k b := by
  have hs := P8.zero_sep hd Q ε h p x w ρ
  have hj : (∫ η : Ω L₀ p x, coefRet a k b (jetSum D₀ w ρ η) ∂μ L₀ p x) =
      ((recorded L₀ p x w).map fun c => amount L₀ p x a k b (piece Q L₀ p x w ρ c)).sum +
      remaining Q L₀ p x w ρ a k b :=
    (amount_list L₀ p x a k b (D8.placements L₀ p x w) (piece Q L₀ p x w ρ)
      (fun c => poly_piece Q L₀ p x w ρ c hs)).trans
      (amount_split Q L₀ p x w ρ a k b hk.2.1 (D8.placements L₀ p x w))
  rw [hj, middle_average hd Q ε h p x w ρ hx hw a k b]
  simp_rw [separate_empty Q L₀ p x w ρ hs a k b]
  rw [List.sum_map_add, add_right_inj]
  rfl

theorem regroup_iff (hx : OK (L₀).K ε p x) :
    Exchange D₀ (jetSum D₀) (middle D₀ A₀) ↔
    ∀ w : Word d x.t, x.P.live w → ∀ ρ a k b, keep (H p x) a k b →
      remaining Q L₀ p x w ρ a k b = extensions Q L₀ p x w ρ a k b := by
  constructor
  · intro ex w hw ρ a k b hk
    exact (coefficient_iff hd Q ε h p x hx w hw ρ a k b hk).mp (ex w hw ρ a k b hk).2.2
  · intro he w hw ρ a k b hk
    exact ⟨P9.integrable_jetSum hd Q ε h p x w ρ a k b hk,
      integrable_middle hd Q ε h p x w ρ a k b,
      (coefficient_iff hd Q ε h p x hx w hw ρ a k b hk).mpr (he w hw ρ a k b hk)⟩

end Plan

end CritFPTAS.CA1V2J.P21
