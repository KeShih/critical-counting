import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D8

/-!
# CA-1 v2, P8. Finite separation of the hidden and interpolation variables

The elementary bounds follow ConcreteA4N_nintAll4. All sums here are
finite. Separation lets us take coefficients and integrals without any
uniform differentiation under the integral.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P8
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi
set_option maxHeartbeats 1200000

def BM {α : Type*} [MeasurableSpace α] (f : α → ℂ) : Prop :=
  Measurable f ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖f x‖ ≤ M

lemma BM.const {α : Type*} [MeasurableSpace α] (c : ℂ) :
    BM (fun _ : α => c) :=
  ⟨measurable_const, ‖c‖, norm_nonneg c, fun _ => le_rfl⟩

lemma BM.comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : β → ℂ} {g : α → β} (hf : BM f) (hg : Measurable g) :
    BM (fun x => f (g x)) :=
  ⟨hf.1.comp hg, let ⟨M, h0, hM⟩ := hf.2; ⟨M, h0, fun x => hM (g x)⟩⟩

lemma BM.of_fintype {α β : Type*} [MeasurableSpace α] [Fintype β]
    [MeasurableSpace β] [MeasurableSingletonClass β] (f : β → ℂ) {g : α → β}
    (hg : Measurable g) : BM (fun x => f (g x)) :=
  ⟨(measurable_of_finite f).comp hg, ∑ b : β, ‖f b‖,
    Finset.sum_nonneg fun _ _ => norm_nonneg _,
    fun x => Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ (g x))⟩

lemma BM.add {α : Type*} [MeasurableSpace α] {f g : α → ℂ}
    (hf : BM f) (hg : BM g) : BM (fun x => f x + g x) := by
  obtain ⟨hfm, Mf, hMf0, hMf⟩ := hf
  obtain ⟨hgm, Mg, hMg0, hMg⟩ := hg
  exact ⟨hfm.add hgm, Mf + Mg, add_nonneg hMf0 hMg0,
    fun x => (norm_add_le _ _).trans (add_le_add (hMf x) (hMg x))⟩

lemma BM.mul {α : Type*} [MeasurableSpace α] {f g : α → ℂ}
    (hf : BM f) (hg : BM g) : BM (fun x => f x * g x) := by
  obtain ⟨hfm, Mf, hMf0, hMf⟩ := hf
  obtain ⟨hgm, Mg, hMg0, hMg⟩ := hg
  refine ⟨hfm.mul hgm, Mf * Mg, mul_nonneg hMf0 hMg0, fun x => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hMf x) (hMg x) (norm_nonneg _) hMf0

lemma BM.div_const {α : Type*} [MeasurableSpace α] {f : α → ℂ}
    (hf : BM f) (c : ℂ) : BM (fun x => f x / c) := by
  simpa only [div_eq_mul_inv] using hf.mul (BM.const c⁻¹)

lemma BM.ite {α : Type*} [MeasurableSpace α] {P : α → Prop} [DecidablePred P]
    (hP : MeasurableSet {x | P x}) {f g : α → ℂ} (hf : BM f) (hg : BM g) :
    BM (fun x => if P x then f x else g x) := by
  obtain ⟨hfm, Mf, hMf0, hMf⟩ := hf
  obtain ⟨hgm, Mg, _, hMg⟩ := hg
  refine ⟨Measurable.ite hP hfm hgm, max Mf Mg, hMf0.trans (le_max_left _ _), fun x => ?_⟩
  dsimp only
  split_ifs
  · exact (hMf x).trans (le_max_left _ _)
  · exact (hMg x).trans (le_max_right _ _)

lemma BM.sum {α ι : Type*} [MeasurableSpace α] (S : Finset ι)
    {f : ι → α → ℂ} (h : ∀ i ∈ S, BM (f i)) :
    BM (fun x => ∑ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using BM.const (0 : ℂ)
  | insert i s hi ih =>
    have h1 := h i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    simpa [Finset.sum_insert hi] using h1.add h2

lemma BM.prod {α ι : Type*} [MeasurableSpace α] (S : Finset ι)
    {f : ι → α → ℂ} (h : ∀ i ∈ S, BM (f i)) :
    BM (fun x => ∏ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using BM.const (1 : ℂ)
  | insert i s hi ih =>
    have h1 := h i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    simpa [Finset.prod_insert hi] using h1.mul h2

lemma BM.integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℂ} (hf : BM f) : Integrable f μ := by
  obtain ⟨hm, M, _, hM⟩ := hf
  exact Integrable.of_bound hm.aestronglyMeasurable M (Filter.Eventually.of_forall hM)


section
variable {α β : Type} [MeasurableSpace α] {f g : α → ℂ}

lemma BM.sub (hf : BM f) (hg : BM g) : BM (fun x => f x - g x) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add ((BM.const (-1)).mul hg)

lemma BM.listProd (s : List β) {F : β → α → ℂ} (hf : ∀ i, BM (F i)) :
    BM (fun x => (s.map fun i => F i x).prod) := by
  induction s with
  | nil => exact BM.const 1
  | cons i s ih => simpa only [List.map_cons, List.prod_cons] using (hf i).mul ih

inductive Sep (u : ℂ) : (α → ℂ → ℂ) → Prop
  | atom {a : α → ℂ} {b : ℂ → ℂ} (ha : BM a) (hb : AnalyticAt ℂ b u) :
      Sep u (fun η v => a η * b v)
  | add {F G} (hf : Sep u F) (hg : Sep u G) : Sep u (fun η v => F η v + G η v)

namespace Sep
variable {u : ℂ} {F G : α → ℂ → ℂ}

lemma mul (hf : Sep u F) (hg : Sep u G) : Sep u (fun η v => F η v * G η v) := by
  induction hf with
  | add _ _ ih il => simp_rw [add_mul]; exact ih.add il
  | @atom a b ha hb =>
    induction hg with
    | add _ _ ih il => simp_rw [mul_add]; exact ih.add il
    | @atom c d hc hd =>
      convert atom (ha.mul hc) (hb.mul hd) using 1
      funext η v
      exact mul_mul_mul_comm _ _ _ _

lemma left (hf : BM f) : Sep u (fun η _ => f η) := by
  simpa using atom hf (show AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) u from analyticAt_const)

lemma const (c : ℂ) : Sep u (fun _ : α => fun _ => c) := left (BM.const c)

lemma right {b : ℂ → ℂ} (hb : AnalyticAt ℂ b u) : Sep u (fun _ : α => b) := by
  simpa using atom (BM.const (α := α) 1) hb

lemma neg (hf : Sep u F) : Sep u (fun η v => -F η v) := by
  simpa only [neg_one_mul] using (const (-1)).mul hf

lemma sub (hf : Sep u F) (hg : Sep u G) : Sep u (fun η v => F η v - G η v) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma sum (s : Finset β) {A : β → α → ℂ → ℂ} (ha : ∀ i ∈ s, Sep u (A i)) :
    Sep u (fun η v => ∑ i ∈ s, A i η v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (α := α) (u := u) 0
  | insert i s hi ih =>
    simp_rw [sum_insert hi]
    exact (ha i (mem_insert_self _ _)).add (ih fun _ h => ha _ (mem_insert_of_mem h))

lemma listProd (s : List β) {A : β → α → ℂ → ℂ} (ha : ∀ i, Sep u (A i)) :
    Sep u (fun η v => (s.map fun i => A i η v).prod) := by
  induction s with
  | nil => exact const 1
  | cons i s ih => simpa only [List.map_cons, List.prod_cons] using (ha i).mul ih

lemma listSum (s : List β) {A : β → α → ℂ → ℂ} (ha : ∀ i, Sep u (A i)) :
    Sep u (fun η v => (s.map fun i => A i η v).sum) := by
  induction s with
  | nil => exact const 0
  | cons i s ih => simpa only [List.map_cons, List.sum_cons] using (ha i).add ih

lemma eval (hf : Sep u F) (v : ℂ) : BM (fun η => F η v) := by
  induction hf with
  | atom ha _ => exact ha.mul (BM.const _)
  | add _ _ ih il => exact ih.add il

lemma analytic (hf : Sep u F) (η : α) : AnalyticAt ℂ (F η) u := by
  induction hf with
  | atom _ hb => exact analyticAt_const.mul hb
  | add _ _ ih il => exact ih.add il

lemma taylor (hf : Sep 0 F) (n : ℕ) : BM (fun η => taylorCoef n (F η)) := by
  induction hf with
  | @atom a b ha hb =>
    simp only [taylorCoef,iteratedDeriv_const_mul_field]
    exact (BM.const _).mul (ha.mul (BM.const _))
  | @add f g h k ih il =>
    have e (η : α) : taylorCoef n (fun v => f η v + g η v) =
        taylorCoef n (f η) + taylorCoef n (g η) := by
      unfold taylorCoef
      rw [iteratedDeriv_fun_add (n := n) (h.analytic η).contDiffAt (k.analytic η).contDiffAt,
        mul_add]
    simp_rw [e]
    exact ih.add il

lemma integral (hf : Sep u F) (ν : Measure α) [IsFiniteMeasure ν] :
    AnalyticAt ℂ (fun v => ∫ η, F η v ∂ν) u := by
  induction hf with
  | atom ha hb => simp_rw [integral_mul_const]; exact analyticAt_const.mul hb
  | add h k ih il =>
    simp_rw [fun v => integral_add ((h.eval v).integrable (μ := ν)) (k.eval v).integrable]
    exact ih.add il

lemma select [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {s : α → β} (hs : Measurable s) {A : β → α → ℂ → ℂ} (ha : ∀ i, Sep u (A i)) :
    Sep u (fun η v => A (s η) η v) := by
  classical
  have h (i : β) := (left (BM.of_fintype (fun j => if i = j then 1 else 0) hs)).mul (ha i)
  simpa [ite_mul] using sum univ (fun i _ => h i)

end Sep
end

open SCShort D8
open scoped ContDiff

-- The extension and support argument from SCShortN_s4_fourier_tail.
-- We need the extension itself here to retain the Jacobian bound.

private lemma rho_eq_zero_outside {ρ : ℝ → ℝ} (hρ : ThDensOK ρ) {t : ℝ}
    (ht : t < 1 / 2 ∨ 1 < t) : ρ t = 0 := by
  by_contra hne
  have hmem := hρ.2.2.1 t hne
  rcases ht with hlt | hgt <;> linarith

private lemma thCDF_eq_intervalIntegral {ρ : ℝ → ℝ} (hρ : ThDensOK ρ) (x : ℝ) :
    thCDF ρ x = ∫ t in (0 : ℝ)..x, ρ t := by
  unfold thCDF
  rcases le_or_gt 0 x with hx | hx
  · rw [intervalIntegral.integral_of_le hx, ← integral_indicator measurableSet_Iic,
      ← integral_indicator measurableSet_Ioc]
    congr 1
    ext t
    by_cases h1 : t ∈ Set.Ioc 0 x
    · have h2 : t ∈ Set.Iic x := h1.2
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    · rw [Set.indicator_of_notMem h1]
      by_cases h2 : t ∈ Set.Iic x
      · rw [Set.indicator_of_mem h2]
        have ht0 : t ≤ 0 := le_of_not_gt fun hgt => h1 ⟨hgt, h2⟩
        exact rho_eq_zero_outside hρ (Or.inl (by linarith))
      · rw [Set.indicator_of_notMem h2]
  · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hx.le,
      ← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ioc]
    have hL : (Set.Iic x).indicator ρ = 0 := by
      ext t
      by_cases h : t ∈ Set.Iic x
      · rw [Set.indicator_of_mem h]
        exact rho_eq_zero_outside hρ (Or.inl (by linarith [Set.mem_Iic.mp h]))
      · simp [Set.indicator_of_notMem h]
    have hR : (Set.Ioc x 0).indicator ρ = 0 := by
      ext t
      by_cases h : t ∈ Set.Ioc x 0
      · rw [Set.indicator_of_mem h]
        exact rho_eq_zero_outside hρ (Or.inl (by linarith [h.2]))
      · simp [Set.indicator_of_notMem h]
    simp [hL, hR]

private lemma thTail_contDiff {ρ : ℝ → ℝ} (hρ : ThDensOK ρ) :
    ContDiff ℝ ∞ (thTail ρ) := by
  have hρ_infty : ContDiff ℝ ∞ ρ := contDiff_infty.2 hρ.1
  have hρ_cont : Continuous ρ := hρ_infty.continuous
  have hfun : thCDF ρ = fun x => ∫ t in (0 : ℝ)..x, ρ t :=
    funext (thCDF_eq_intervalIntegral hρ)
  have hderiv : ∀ x : ℝ, HasDerivAt (thCDF ρ) (ρ x) x := fun x => by
    rw [hfun]
    exact intervalIntegral.integral_hasDerivAt_right (hρ_cont.intervalIntegrable 0 x)
      hρ_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hρ_cont.continuousAt
  have hcdf_infty : ContDiff ℝ ∞ (thCDF ρ) := by
    refine contDiff_infty_iff_deriv.2 ⟨fun x => (hderiv x).differentiableAt, ?_⟩
    have hd : deriv (thCDF ρ) = ρ := funext fun x => (hderiv x).deriv
    rwa [hd]
  exact contDiff_const.sub hcdf_infty

private lemma thTail_eq_zero_of_one_le {ρ : ℝ → ℝ} (hρ : ThDensOK ρ) {x : ℝ} (hx : 1 ≤ x) :
    thTail ρ x = 0 := by
  unfold thTail thCDF
  have heq : ∫ t in Set.Iic x, ρ t = ∫ t in Set.Icc (1 / 2 : ℝ) 1, ρ t := by
    rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Icc]
    congr 1
    ext t
    by_cases h1 : t ∈ Set.Icc (1 / 2 : ℝ) 1
    · have h2 : t ∈ Set.Iic x := le_trans h1.2 hx
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    · rw [Set.indicator_of_notMem h1]
      by_cases h2 : t ∈ Set.Iic x
      · rw [Set.indicator_of_mem h2]
        have hout : t < 1 / 2 ∨ 1 < t := by
          rcases lt_or_ge t (1 / 2) with hlt | hge
          · exact Or.inl hlt
          · exact Or.inr (lt_of_not_ge fun hle => h1 ⟨hge, hle⟩)
        exact rho_eq_zero_outside hρ hout
      · rw [Set.indicator_of_notMem h2]
  rw [heq, hρ.2.2.2, sub_self]

lemma bounded_density {d : ℕ} (L : Plan d) (hρ : ThDensOK L.block.thDens) :
    BM (density L) := by
  let ρ := L.block.thDens
  let χ : ℝ → ℝ := fun x => Real.smoothTransition (x + 1)
  let gR : ℝ → ℝ := fun x => χ x * thTail ρ x
  let g : ℝ → ℂ := fun x => (gR x : ℂ)
  have hχ_smooth : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)
  have hgR_smooth : ContDiff ℝ ∞ gR := hχ_smooth.mul (thTail_contDiff hρ)
  have hg_smooth : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp hgR_smooth
  have hg_supp : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) ?_
    intro t ht
    have hgR_ne : gR t ≠ 0 := by
      intro h0
      exact ht (by simp [g, h0])
    constructor
    · exact le_of_not_gt fun hlt => hgR_ne (by
        have hχ0 : χ t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
        simp [gR, hχ0])
    · exact le_of_not_gt fun hgt => hgR_ne (by
        have ht0 : thTail ρ t = 0 := thTail_eq_zero_of_one_le hρ hgt.le
        simp [gR, ht0])

  let G := FourierTransform.fourier (hg_supp.toSchwartzMap hg_smooth)
  have eq : density L = fun ξ => ((Real.pi * (1 + ξ^2) : ℝ) : ℂ) * G ξ := by
    unfold G
    rw [SchwartzMap.fourier_coe]
    rfl
  rw [eq]
  refine ⟨((Complex.continuous_ofReal.comp (continuous_const.mul
    (continuous_const.add (continuous_id.pow 2)))).mul G.continuous).measurable,
    Real.pi * (SchwartzMap.seminorm ℝ 0 0 G + SchwartzMap.seminorm ℝ 2 0 G),
    by positivity, fun ξ => ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ Real.pi * (1 + ξ^2)),
    mul_assoc, add_mul, one_mul]
  apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
  apply add_le_add (SchwartzMap.norm_le_seminorm ℝ G ξ)
  simpa only [Real.norm_eq_abs,sq_abs] using SchwartzMap.norm_pow_mul_le_seminorm ℝ G 2 ξ

variable {d m : ℕ} (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

def basePoint : Ω L p x :=
  ((∅, ∅, fun _ => false, fun _ => (false, 0), fun _ => 0, fun _ => 0, fun _ => 0),
    (fun _ => (0, 0)), (fun _ _ => 0), (fun _ => 0),
    (fun _ => ⟨0, Nat.succ_pos _⟩), (fun _ => ⟨0, Nat.succ_pos _⟩))

lemma replay (Q : Quadrature d m) (ρ : Fin x.t → Fin m) (I : Part d x.t) :
    BM (fun η => replayFactor L p x w η Q ρ I) :=
  BM.of_fintype (fun s => replayFactor L p x w
    ((s, (basePoint L p x).1.2), (basePoint L p x).2) Q ρ I)
    (show Measurable (fun η : Ω L p x => η.1.1) from measurable_fst.fst)

lemma cover (I : Part d x.t) : BM (fun η => coverFactor L p x w η I) :=
  BM.of_fintype (fun s => coverFactor L p x w
    ((basePoint L p x).1, s, (basePoint L p x).2.2) I)
    (show Measurable (fun η : Ω L p x => η.2.1) from measurable_snd.fst)

lemma collision (q : Dart x) : BM (fun η => matrixW L p x η q) := by
  unfold matrixW
  dsimp only
  split
  · unfold D7.W D7.collisions
    apply BM.of_fintype (wV (D7.occurrences L p x))
    fun_prop
  · exact BM.const _

lemma bounded_read (n : ℕ) : BM (fun η => D8.read L p x η n) := by
  simp only [D8.read]
  split
  · exact BM.of_fintype (SC.Z12.readProd _ _ _ _)
      (show Measurable (fun η : Ω L p x => η.1.2.2.2.1) from measurable_fst.snd.snd.snd.fst)
  · exact BM.const _

lemma freq (n : ℕ) (neg : Mask d) (z : SC.Proj.Pos (d-1)) :
    Measurable (fun η => frequency L p x η n neg z) := by
  simp only [frequency]
  split
  · split
    · have ht : Measurable Real.tan := by
        simp_rw [show Real.tan = fun t => Real.sin t / Real.cos t from funext Real.tan_eq_sin_div_cos]
        fun_prop
      apply ht.comp
      unfold D7.fourier
      fun_prop
    · exact measurable_const
  · exact measurable_const

lemma tests (hr : ThDensOK L.block.thDens) (a : Request x) (A : Mask d) (b : ℕ) :
    BM (fun η => testProduct L p x η a A b) := by
  unfold testProduct
  refine BM.sum _ fun neg _ => ((BM.const _).mul (bounded_read L p x _)).mul ?_
  exact BM.prod _ fun z _ => (bounded_density L hr).comp (freq L p x _ neg z)


section Dictionary
variable {α β : Type} [MeasurableSpace α]
private abbrev Entry := ℕ × (ℕ → ℂ)
private inductive Table : (α → List Entry) → Prop
  | nil : Table (fun _ => [])
  | cons (n : ℕ) {f : α → ℕ → ℂ} (h : ∀ j, BM (fun η => f η j))
      {s} (t : Table s) : Table (fun η => (n,f η) :: s η)

private lemma Table.append {s r : α → List Entry} (hs : Table s) (hr : Table r) :
    Table (fun η => s η ++ r η) := by
  induction hs with
  | nil => exact hr
  | cons n h _ ih => exact cons n h ih

private lemma Table.flat (s : List β) {f : β → α → List Entry} (hf : ∀ i, Table (f i)) :
    Table (fun η => s.flatMap fun i => f i η) := by
  induction s with
  | nil => exact nil
  | cons i s ih => exact (hf i).append ih

private lemma Table.map (s : List β) (n : β → ℕ) {f : β → α → ℕ → ℂ}
    (hf : ∀ i j, BM (fun η => f i η j)) : Table (fun η => s.map fun i => (n i, f i η)) := by
  induction s with
  | nil => exact nil
  | cons i s ih => exact cons (n i) (hf i) ih

private lemma Table.find {s : α → List Entry} (hs : Table s) (n j : ℕ) :
    BM (fun η => (((s η).find? fun e => e.1 == n).map Prod.snd).getD (fun _ => 1) j) := by
  induction hs with
  | nil => exact BM.const 1
  | cons k h _ ih =>
    by_cases hk : k = n
    · simp only [List.find?_cons, hk, beq_self_eq_true]
      exact h j
    · simp only [List.find?_cons, show (k == n) = false by simp [hk]]
      exact ih

private lemma table_entries (a : Request x) : Table (fun η => entries L p x η a) := by
  simp only [entries]
  apply Table.append
  · refine Table.flat _ fun b => Table.flat _ fun A => Table.map _ _ fun neg j => ?_
    unfold lowPhase
    refine BM.prod _ fun z _ => ⟨?_, 1, zero_le_one, fun η => ?_⟩
    · exact Complex.continuous_exp.measurable.comp ((measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp (freq L p x _ neg z))).mul measurable_const)
    · simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  · exact Table.map _ _ fun _ _ => BM.const _

lemma bounded_phase (a : D7.ReadAddr L p x) (j : ℕ) :
    BM (fun η => phaseAt L p x η a j) := by
  apply Table.find
  unfold dictionary
  refine Table.flat _ fun u => Table.flat _ fun I => Table.flat _ fun q => ?_
  split
  · exact Table.flat _ fun i => table_entries L p x _
  · exact Table.nil

end Dictionary

private lemma one_trial {α : Type} [MeasurableSpace α] {K : ℕ} (q : ℝ)
    {f : α → ℂ} (hf : BM f) {g : α → SC.Z12.Out K} (hg : Measurable g) :
    BM (fun η => SC.Z12.z12Emit q (f η) (g η)) := by
  have hm : MeasurableSet {η | (g η).1 = true} := hg.fst (measurableSet_singleton true)
  exact ((BM.of_fintype SC.Z12.z12X hg).mul
    (BM.ite (P := fun η => (g η).1 = true) hm hf (BM.const 1))).div_const _

private lemma emit_aux {A α : Type} [Fintype A] [MeasurableSpace α]
    (B : ℝ) (J : A → Finset ℕ) (ℓ : A → ℕ) (D : Finset ℕ)
    (f : α → A → ℕ → ℂ) (hf : ∀ a j, BM (fun η => f η a j))
    (g : α → SC.Z12.Omega B J ℓ) (hg : Measurable g) :
    BM (fun η => SC.Z12.emitProd B J ℓ (f η) D (g η)) := by
  classical
  unfold SC.Z12.emitProd
  refine BM.prod _ fun a _ => BM.prod _ fun j _ => ?_
  exact one_trial _ (hf a j) ((measurable_pi_apply a).comp hg)

lemma bounded_emit (I : Part d x.t) : BM (fun η => emit L p x w η I) :=
  emit_aux (D6.Grid L p x).BZ12 (Hid2.JA (D6.hidden x L p).toV2)
    (Hid2.ℓA (D6.hidden x L p).toV2) (((emissions x I).map (D5.emEnc x w)).toFinset)
    (phaseAt L p x) (bounded_phase L p x) (fun η => η.1.2.2.2.1) measurable_fst.snd.snd.snd.fst

end CritFPTAS.CA1V2J.P8
end
