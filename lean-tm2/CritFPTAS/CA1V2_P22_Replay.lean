import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D13
import CritFPTAS.CA1V2_P17
import CritFPTAS.CA1V2_P18
import CritFPTAS.CA1V2_P20
import CritFPTAS.CA1V2_P22_Bounds
import CritFPTAS.CA1V2_P22_Signs
import CritFPTAS.CA1V2_P22_Moments
import CritFPTAS.CA1V2_P22_Proposal
import CritFPTAS.CA1V2_P22_Windows
import CritFPTAS.CA1V2_P22_Projection
import CritFPTAS.CA1V2_P22_Trace
import CritFPTAS.CA1V2_P22_Count
import CritFPTAS.CA1V2_P22_Reports
import CritFPTAS.CA1V2_P22_Contour
import CritFPTAS.CA1V2_P22_Remote
import CritFPTAS.CA1V2_P22_Dictionary
import CritFPTAS.CA1V2_P22_Components
import CritFPTAS.CA1V2_P22_Locality

/-!
# CA-1 v2, P22. Exclusion on the common law

CA1V2JSelected.lean:104–116. The recorded list keeps multiplicity. The
negative signs range only over D11 correction sets. We compare their
contribution to the ban test separately for each retained coefficient.

`registers_iff_history_averages` gives the exact remaining equality.
`exchange_of_replay` gives a stronger sufficient condition, `P22.Replay`,
which compares two finite polynomial sums for each physical subset.
`expected_components` partitions an occurrence into connected factors
with distinct trial clocks. `Components.sub_record_iff` reduces membership
of each factor to the D8 placement list. `Dictionary.lookup_factor`
separates the common action from the jet sum on the chosen row.
The open steps include the occurrence counts for split placements,
positive-grade jet sums across partial reports, and the realization
of the component products by the complete sparse register runs.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22
open Finset MeasureTheory AH AH.N ReadoutAsm CA2 SC.Phi P8
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
variable {d m : ℕ} (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
  (w : Word d x.t) (ρ : Fin x.t → Fin m)

section Averages

variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
  {ν : Measure A} {τ : Measure B} [IsProbabilityMeasure ν] [IsProbabilityMeasure τ]

private lemma bySection {f g : A × B → ℂ} (hf : BM f) (hg : BM g)
    (he : ∀ a, (∫ b, f (a,b) ∂τ) = ∫ b, g (a,b) ∂τ) :
    (∫ y, f y ∂ν.prod τ) = ∫ y, g y ∂ν.prod τ := by
  rw [integral_prod _ hf.integrable, integral_prod _ hg.integrable]
  simp_rw [he]


private theorem signSection {f : A × B → ℂ} (hf : BM f)
    (a₀ : A) (he : ∀ a b, f (a,b) = f (a₀,b))
    (g h : A → ℂ) (hg : BM g) (hh : BM h)
    (hi : (∫ a, g a ∂ν) = ∫ a, h a ∂ν) :
    (∫ y, g y.1 * f y ∂ν.prod τ) = ∫ y, h y.1 * f y ∂ν.prod τ := by
  rw [integral_prod_symm _ ((hg.comp measurable_fst).mul hf).integrable,
    integral_prod_symm _ ((hh.comp measurable_fst).mul hf).integrable]
  apply integral_congr_ae
  filter_upwards with b
  have hf' : (fun a => f (a,b)) = fun _ => f (a₀,b) := funext fun a => he a b
  change (∫ a, g a * (fun a => f (a,b)) a ∂ν) =
      ∫ a, h a * (fun a => f (a,b)) a ∂ν
  rw [hf',integral_mul_const,integral_mul_const,hi]

private lemma sections {f : A × B → ℂ} (hf : BM f) (a : A) :
    BM (fun b => f (a,b)) := hf.comp (measurable_const.prodMk measurable_id)

end Averages


open D7 in
private theorem sign_average (hd : 2 ≤ d) (hK : (D6.Grid L p x).Ok)
    (f : Ω L p x → ℂ) (hf : BM f)
    (he : ∀ a c z s r, f (a,c,z,s,r) = f (a,c,z,0,r))
    (g h : Signs L p x → ℂ) (hi : (∫ s, g s ∂signLaw L p x) = ∫ s, h s ∂signLaw L p x) :
    (∫ η, g (signs L p x η) * f η ∂μ L p x) =
      ∫ η, h (signs L p x η) * f η ∂μ L p x := by
  have hg : BM g := BM.of_fintype g measurable_id
  have hh : BM h := BM.of_fintype h measurable_id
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

  have hb' : BM (fun η : Ω L p x => h (signs L p x η) * f η) :=
    (hh.comp (by unfold signs; fun_prop)).mul hf
  rw [μ_eq L p x hd hK]
  unfold extraLaw coverLaw fourierLaw phaseLaw collisionLaw
  refine bySection hb hb' fun a => ?_
  refine bySection (sections hb a) (sections hb' a) fun c => ?_
  refine bySection (sections (sections hb a) c) (sections (sections hb' a) c) fun z => ?_
  exact signSection (sections (sections (sections hf a) c) z) 0 (he a c z) g h hg hh hi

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

/-- The unpriced, signed correction for a recorded occurrence. -/
def adjusted (c : List (Part d x.t)) (F : Finset (Name L p x)) (η : Ω L p x) : RPol :=
  MvPolynomial.C (exclusion L p x w c (D7.signs L p x η)) * signed Q L p x w ρ c F η

open Classical in
def disjointSets : Finset (Finset (Name L p x)) :=
  univ.filter (fun F : Finset (Name L p x) => sep (kit Q L p x).tpl F)

def corrected (η : Ω L p x) : RPol :=
  ((recorded L p x w).map fun c =>
    ∑ F ∈ disjointSets Q L p x, adjusted Q L p x w ρ c F η).sum

theorem corrected_eq (η : Ω L p x) :
    corrected Q L p x w ρ η =
      ((recorded L p x w).map fun c =>
        MvPolynomial.C (exclusion L p x w c (D7.signs L p x η)) * piece Q L p x w ρ c η).sum *
      ∑ F ∈ disjointSets Q L p x, ∏ n ∈ F, (kit Q L p x).weight w ρ η n := by
  unfold corrected adjusted signed
  rw [← List.sum_map_mul_right]
  simp only [Finset.mul_sum,mul_assoc]

variable (hs : ∀ I, Sep 0 (fun η => localVal Q L p x w ρ η I))

include hs in
private lemma poly_adjusted (c : List (Part d x.t)) (F : Finset (Name L p x)) :
    Poly (adjusted Q L p x w ρ c F) := by
  have hg : BM (fun η => exclusion L p x w c (D7.signs L p x η)) :=
    BM.of_fintype _ (by unfold D7.signs; fun_prop)
  have hc := Poly.term hg 1
  simp only [mul_one] at hc
  exact hc.mul (poly_signed Q L p x w ρ hs c F)

open Classical in
include hs in
theorem amount_adjusted (hd : 2 ≤ d) (hK : (D6.Grid L p x).Ok) (hw : x.P.live w)
    (a : A3) (k b : ℕ) (hk : k ≤ H p x) (c : List (Part d x.t)) (F : Finset (Name L p x))
    (hf : sep (kit Q L p x).tpl F) :
    amount L p x a k b (adjusted Q L p x w ρ c F) =
      if ∀ i ∈ F, ¬ ban L p x w c i then amount L p x a k b (signed Q L p x w ρ c F)
      else 0 := by
  by_cases hl : D8.zGrade c + (∑ n ∈ F, (iv L p x n).len) ≤ H p x
  · let D := chosen L p x w F
    let g := fun s => positive L p x D s * exclusion L p x w c s
    let t := fun s => if ∀ i ∈ F, ¬ ban L p x w c i then positive L p x D s else 0
    have hi : (∫ s, g s ∂D7.signLaw L p x) = ∫ s, t s ∂D7.signLaw L p x := by
      refine (r15 Q L p x w hw c F hf hl).trans ?_
      by_cases he : ∀ i ∈ F, ¬ ban L p x w c i
      · simp only [t,if_pos he]
        simpa [positive] using (D7.sign_moment L p x D ∅).symm
      · simp only [t,if_neg he,integral_zero]
    let f := unsigned Q L p x w ρ c F
    have hav := sign_average L p x hd hK (fun η => coefRet a k b (f η))
      ((poly_unsigned Q L p x w ρ hs c F).ret a k b)
      (fun a' z y s r => congrArg (coefRet a k b) (unsigned_fixed Q L p x w ρ a' z y s 0 r r rfl c F))
      g t hi
    have hprod (η : Ω L p x) :
        (∏ i ∈ F, factor L p x w i η) = positive L p x D (D7.signs L p x η) := by
      unfold positive D chosen
      rw [prod_image (address_inj Q L p x w F hw hf)]
      rfl
    refine Eq.trans ?_ (hav.trans ?_)
    · unfold amount
      apply integral_congr_ae
      filter_upwards with η
      simp only [adjusted,signed_eq,hprod,rd5i_coefRet_eq,← MvPolynomial.smul_eq_C_mul,
        map_smul,smul_eq_mul,g,f]
      exact (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm
    · by_cases he : ∀ i ∈ F, ¬ ban L p x w c i
      · rw [if_pos he]
        unfold amount
        apply integral_congr_ae
        filter_upwards with η
        simp only [t,if_pos he,f,signed_eq,hprod,rd5i_coefRet_eq,
          ← MvPolynomial.smul_eq_C_mul,map_smul,smul_eq_mul]
      · simp only [t,if_neg he,zero_mul,integral_zero]
  · have ht (η : Ω L p x) : coefRet a k b (signed Q L p x w ρ c F η) = 0 :=
      rd5i_coefRet_of_mem_I (joint_tail Q L p x w ρ η c F (lt_of_not_ge hl)) a hk b
    have hu (η : Ω L p x) : coefRet a k b (adjusted Q L p x w ρ c F η) = 0 :=
      rd5i_coefRet_of_mem_I ((rd5i_I _).mul_mem_left _
        (joint_tail Q L p x w ρ η c F (lt_of_not_ge hl))) a hk b
    simp only [amount,ht,hu,integral_zero,ite_self]

section Transfer

def background (η : Ω L p x) : RPol :=
  ∑ F ∈ disjointSets Q L p x, ∏ n ∈ F, (kit Q L p x).weight w ρ η n

/-- The recorded occurrence list, including the empty occurrence, with
one negative character for each affordable physical subset. -/
def target (η : Ω L p x) : RPol :=
  ((recorded L p x w).map fun c =>
    MvPolynomial.C (exclusion L p x w c (D7.signs L p x η)) * piece Q L p x w ρ c η).sum

/-- Transfer through the eight trials at every departure, with the label
probabilities and the restoration factors cancelled. -/
def transfer (η : Ω L p x) : RPol :=
  (List.finRange x.t).reverse.foldr (unpriced Q L p x w ρ η) terminal []

open D7 in
def contract (a : A3) (k b : ℕ) (f : Ω L p x → RPol)
    (u : D6.Sample L p x) (v : Cover L p x) (z : Fourier L p x) (c : Collisions L p x) : ℂ :=
  ∫ r : Slots L p x,
    coefRet a k b (f (u,v,z,resample L p x c r) *
      background Q L p x w ρ (u,v,z,resample L p x c r)) ∂slotLaw L p x

open D7 in
def outerMean (g : D6.Sample L p x → Cover L p x → Fourier L p x → Collisions L p x → ℂ) :=
  ∫ u, (∫ v, (∫ z, (∫ y, g u v z y ∂collisionLaw L p x)
    ∂fourierLaw L p x) ∂coverLaw L p x) ∂sampleLaw L p x

open D7 in
theorem outer_formula (hd : 2 ≤ d) (hK : (D6.Grid L p x).Ok)
    (f : Ω L p x → ℂ) (hf : BM f) :
    (∫ η, f η ∂μ L p x) = outerMean L p x
      (fun u v z c => ∫ r, f (u,v,z,resample L p x c r) ∂slotLaw L p x) := by
  have hs := sampleLaw_prob L p x hd hK
  have hv := coverPoint_prob _ hK
  have hu := N2.unitLaw_prob
  have ht := uniform_prob (by decide : 0 < 2)
  have _ss : IsProbabilityMeasure (signLaw L p x) := by unfold signLaw; infer_instance
  have hp := uniform_prob (show 0 < order L p x from Nat.succ_pos _)
  have hw := RD4L.w_law (occurrences L p x)
  have hr := discrete_prob _ hw.1 hw.2.1
  rw [μ_eq L p x hd hK]
  unfold outerMean extraLaw coverLaw fourierLaw phaseLaw collisionLaw
  rw [integral_prod _ hf.integrable]
  apply integral_congr_ae
  filter_upwards with u
  rw [integral_prod _ (sections hf u).integrable]
  apply integral_congr_ae
  filter_upwards with v
  rw [integral_prod _ (sections (sections hf u) v).integrable]
  apply integral_congr_ae
  filter_upwards with z
  exact (resample_mean L p x (fun r => f (u,v,z,r))).symm

section Reference

open D7
variable (a : A3) (k b : ℕ) (u : D6.Sample L p x) (v : Cover L p x)
  (z : Fourier L p x) (y : Collisions L p x)

def referenceTerm (c : List (Part d x.t)) (F : Finset (Name L p x))
    (T : D11.Signs L p x) : History L p x :=
  ⟨[],[],[],T.toList,chosen L p x w F,
    coefRet a k b (unsigned Q L p x w ρ c F (u,v,z,0,(fun _ => ⟨0,Nat.succ_pos _⟩),y))⟩

def reference : List (History L p x) :=
  (recorded L p x w).flatMap fun c =>
    (disjointSets Q L p x).toList.flatMap fun F =>
      (affordable L p x w c).toList.map (referenceTerm Q L p x w ρ a k b u v z y c F)

private lemma bounded_reference :
    ∀ t ∈ reference Q L p x w ρ a k b u v z y, History.Bounded t := by
  intro t ht
  obtain ⟨c,_,hc⟩ := List.mem_flatMap.mp ht
  obtain ⟨F,_,hF⟩ := List.mem_flatMap.mp hc
  obtain ⟨T,_,rfl⟩ := List.mem_map.mp hF
  simp [History.Bounded,referenceTerm,Finset.nodup_toList]

private lemma adjusted_eval (hw : x.P.live w) (c : List (Part d x.t)) (F : Finset (Name L p x))
    (hf : sep (kit Q L p x).tpl F) (r : Slots L p x) :
    coefRet a k b (adjusted Q L p x w ρ c F (u,v,z,resample L p x y r)) =
      ∑ T ∈ affordable L p x w c,
        (referenceTerm Q L p x w ρ a k b u v z y c F T).eval r := by
  let η : Ω L p x := (u,v,z,resample L p x y r)
  have hprod : (∏ i ∈ F, factor L p x w i η) = positive L p x (chosen L p x w F) r.1 := by
    unfold positive chosen
    rw [prod_image (address_inj Q L p x w F hw hf)]
    rfl
  have hem : unsigned Q L p x w ρ c F η =
      unsigned Q L p x w ρ c F (u,v,z,0,(fun _ => ⟨0,Nat.succ_pos _⟩),y) :=
    unsigned_fixed Q L p x w ρ u v z r.1 0 (r.2.1,mix L p x y r.2.2)
      ((fun _ => ⟨0,Nat.succ_pos _⟩),y) (matrix_mix L p x u v z _ _ _ _ _ _) c F
  change coefRet a k b (adjusted Q L p x w ρ c F η) = _
  simp only [adjusted,signed_eq,hprod,hem,rd5i_coefRet_eq,
    ← MvPolynomial.smul_eq_C_mul,map_smul,smul_eq_mul,exclusion,Finset.sum_mul]
  refine sum_congr rfl fun T _ => ?_
  simp only [referenceTerm,History.eval,List.map_nil,List.prod_nil,one_mul,
    Finset.prod_map_toList,negative,← mul_assoc]
  exact congrArg (· * _) (mul_comm _ _)

theorem reference_eval (hw : x.P.live w) (r : Slots L p x) :
    coefRet a k b (target Q L p x w ρ (u,v,z,resample L p x y r) *
      background Q L p x w ρ (u,v,z,resample L p x y r)) =
      ((reference Q L p x w ρ a k b u v z y).map (fun t => t.eval r)).sum := by
  classical
  rw [target,background,← corrected_eq]
  simp only [corrected,rd5i_coefRet_eq,map_list_sum,map_sum,List.map_map,Function.comp_def,
    reference,SCGen.sum_map_flatMap,Finset.sum_map_toList]
  refine congrArg List.sum (List.map_congr_left fun c _ => ?_)
  exact sum_congr rfl fun F hF =>
    adjusted_eval Q L p x w ρ a k b u v z y hw c F (mem_filter.mp hF).2 r

theorem target_contract (hw : x.P.live w) :
    contract Q L p x w ρ a k b (target Q L p x w ρ) u v z y =
      ((reference Q L p x w ρ a k b u v z y).map History.result).sum := by
  unfold contract
  simp_rw [reference_eval Q L p x w ρ a k b u v z y hw]
  exact project_list _ (bounded_reference Q L p x w ρ a k b u v z y)

/-- Attach the unsigned implicit polynomial to an actual register path.
The positive character occupies the physical image of the selected pads. -/
def actualTerm (t : Trace.Term L p x) (F : Finset (Name L p x)) : History L p x :=
  let η := Trace.Base.fixed (L := L) (p := p) (x := x) (u,v,z,y)
  ⟨t.ids,t.opens,t.full,t.neg,chosen L p x w F,
    coefRet a k b (t.pol * ∏ i ∈ F, free Q L p x w ρ i η)⟩

def actual : List (History L p x) :=
  (Trace.paths Q L p x w ρ (u,v,z,y) (List.finRange x.t).reverse []).flatMap fun t =>
    (disjointSets Q L p x).toList.map (actualTerm Q L p x w ρ a k b u v z y t)

private lemma actualTerm_eval (hw : x.P.live w) (t : Trace.Term L p x)
    (F : Finset (Name L p x)) (hf : sep (kit Q L p x).tpl F) (r : Slots L p x) :
    coefRet a k b (Trace.Term.eval r t *
      ∏ n ∈ F, (kit Q L p x).weight w ρ (u,v,z,resample L p x y r) n) =
      (actualTerm Q L p x w ρ a k b u v z y t F).eval r := by
  let η : Ω L p x := (u,v,z,resample L p x y r)
  let η₀ := Trace.Base.fixed (L := L) (p := p) (x := x) (u,v,z,y)
  have hprod : (∏ i ∈ F, factor L p x w i η) = positive L p x (chosen L p x w F) r.1 := by
    unfold positive chosen
    rw [prod_image (address_inj Q L p x w F hw hf)]
    rfl
  have hem : unsigned Q L p x w ρ [] F η = unsigned Q L p x w ρ [] F η₀ :=
    unsigned_fixed Q L p x w ρ u v z r.1 0 (r.2.1,mix L p x y r.2.2)
      ((fun _ => ⟨0,Nat.succ_pos _⟩),y) (matrix_mix L p x u v z _ _ _ _ _ _) [] F
  simp only [unsigned,piece,List.map_nil,List.prod_nil,one_mul] at hem
  have hweight : (∏ n ∈ F, (kit Q L p x).weight w ρ η n) =
      MvPolynomial.C (positive L p x (chosen L p x w F) r.1) *
        ∏ i ∈ F, free Q L p x w ρ i η₀ := by
    simp only [weight_eq,prod_mul_distrib,← map_prod,hprod,hem]
  change coefRet a k b (Trace.Term.eval r t * ∏ n ∈ F, (kit Q L p x).weight w ρ η n) = _
  rw [hweight,Trace.Term.eval,mul_mul_mul_comm,← map_mul]
  simp only [actualTerm,History.eval,Trace.Term.scale,rd5i_coefRet_eq,← MvPolynomial.smul_eq_C_mul,
    map_smul,smul_eq_mul,η₀,mul_assoc]
  ac_rfl

theorem actual_eval (hw : x.P.live w) (r : Slots L p x) :
    coefRet a k b (transfer Q L p x w ρ (u,v,z,resample L p x y r) *
      background Q L p x w ρ (u,v,z,resample L p x y r)) =
      ((actual Q L p x w ρ a k b u v z y).map (fun t => t.eval r)).sum := by
  classical
  have ht : transfer Q L p x w ρ (u,v,z,resample L p x y r) =
      Trace.eval r (Trace.paths Q L p x w ρ (u,v,z,y) (List.finRange x.t).reverse []) :=
    (Trace.paths_eval Q L p x w ρ (u,v,z,y) r _ _).symm
  rw [ht,Trace.eval,← List.sum_map_mul_right]
  simp only [background,Finset.mul_sum,rd5i_coefRet_eq,map_list_sum,map_sum,List.map_map,
    Function.comp_def,actual,SCGen.sum_map_flatMap,Finset.sum_map_toList]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  exact sum_congr rfl fun F hF =>
    actualTerm_eval Q L p x w ρ a k b u v z y hw t F (mem_filter.mp hF).2 r

theorem actual_bounded : ∀ t ∈ actual Q L p x w ρ a k b u v z y, History.Bounded t := by
  intro t ht
  obtain ⟨e,he,ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨F,_,rfl⟩ := List.mem_map.mp ht
  exact (Trace.paths_bounded Q L p x w ρ (u,v,z,y)).bounded le_rfl he _ _

theorem transfer_contract (hw : x.P.live w) :
    contract Q L p x w ρ a k b (transfer Q L p x w ρ) u v z y =
      ((actual Q L p x w ρ a k b u v z y).map History.result).sum := by
  unfold contract
  simp_rw [actual_eval Q L p x w ρ a k b u v z y hw]
  exact project_list _ (actual_bounded Q L p x w ρ a k b u v z y)

end Reference

section Replay

open Classical in
/-- Collect surviving paths by their physical negative subset. The
positive signs can be restored afterwards, on either side of the
comparison. In particular the implicit product is absent here. -/
def pathAt (t : Trace.Term L p x) (T : D11.Signs L p x) : RPol :=
  if t.ids.Nodup ∧ t.opens.Nodup ∧ t.opens.toFinset ⊆ t.full.toFinset ∧
      t.neg.toFinset = T then t.pol else 0

namespace Dictionary

open D11 D7 Trace
open D10 (Code)
set_option maxHeartbeats 900000

/-- A continuation may inspect all writes, keep the phase lists in
order, and test collisions with arbitrary earlier and later terms. -/
abbrev Test :=
  List (Write (Descriptor L p x)) → Multiset (Identifier L p x) →
    List (Descriptor L p x) → List (Descriptor L p x) → List (SignAddr L p x) → RPol

def assess (K : Test L p x) (s : Step L p x) : RPol :=
  (s.e.map fun t => AH.setE1 t.pol * K s.writes t.ids t.opens t.full t.neg).sum

open Classical in
def retain (T : D11.Signs L p x) : Test L p x :=
  fun _ ids early late neg =>
    if ids.Nodup ∧ early.Nodup ∧ early.toFinset ⊆ late.toFinset ∧ neg.toFinset = T
      then 1 else 0

theorem assess_retain (T : D11.Signs L p x) (s : Step L p x) :
    assess L p x (retain L p x T) s =
      ((specialize s.e).map fun t => pathAt L p x t T).sum := by
  classical
  unfold assess specialize
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  simp [retain,pathAt]

def dependencies (r : Record L p x) :=
  (baseReads L x w r.parts).map (readAddr L p x w)

def readIds (ls : List (Option (ReadAddr L p x))) : List (Identifier L p x) :=
  (ls.filterMap id).map fun i => .inr (.inr (.inl i))

private theorem read_product (ls : List (ℕ × Tape)) :
    prodExpr (ls.map (readTerm L p x w)) =
      let rs := ls.map (readAddr L p x w)
      if none ∈ rs then [] else [{ ids := readIds L p x rs, pol := 1 }] := by
  induction ls with
  | nil => simp [prodExpr,pureTerm,readIds]
  | cons a ls ih =>
    change times (readTerm L p x w a) (prodExpr (ls.map (readTerm L p x w))) = _
    rw [ih]
    cases he : readAddr L p x w a with
    | none => simp [readTerm,he,times]
    | some i =>
      by_cases h : none ∈ ls.map (readAddr L p x w)
      · simp only [readTerm,he,List.map_cons,List.mem_cons,h,or_true,if_true]
        rfl
      · simp only [readTerm,he,List.map_cons,List.mem_cons,h,reduceCtorEq,or_false,if_false]
        simp [times,Term.join,readIds]

def idsOf (r : Record L p x) : List (Identifier L p x) :=
  ((marks L p x w r).toList.map Sum.inl ++
    r.neg.toList.map (fun i => Sum.inr (Sum.inl i))) ++ readIds L p x (dependencies L p x w r)

def localJet (u : Base L p x) (f : Priorities x m) (r : Record L p x) : RPol :=
  let U := D11.required L p x w r.parts r.neg
  let σ : Fin x.t → Fin m := fun j =>
    let k := AH.depKey x.P w j
    if k.1 ∈ U then f k else ⟨0,Nat.zero_lt_of_lt (f k).isLt⟩
  (r.parts.map (jet Q L p x w σ (Base.fixed u))).prod

private theorem shape (u : Base L p x) (f : Priorities x m) (r : Record L p x) :
    Trace.value Q L p x w u f r =
      if none ∈ dependencies L p x w r then [] else
        [{ids := idsOf L p x w r,neg := r.neg.toList,pol := localJet Q L p x w u f r}] := by
  unfold Trace.value
  rw [read_product]
  by_cases h : none ∈ dependencies L p x w r
  · rw [if_pos h]
    unfold dependencies at h
    simp only [h,if_true]
    rfl
  · rw [if_neg h]
    unfold dependencies at h
    simp only [h,if_false]
    simp [times,Term.join,markTerm,pureTerm,idsOf,dependencies,localJet]

def choices (r : Record L p x) : List (Step L p x) :=
  (D4.product ((demands L p x w r).map fun z => Trace.demand L p x w z.1 z.2)).map
    Trace.combine

def payload (r : Record L p x) (K : Test L p x) (s : Step L p x) : RPol :=
  if none ∈ dependencies L p x w r then 0 else
    (s.e.map fun t => AH.setE1 t.pol * K s.writes
      (↑(idsOf L p x w r) + ↑t.ids) t.opens t.full (r.neg.toList ++ t.neg)).sum

def response (r : Record L p x) (K : Test L p x) : RPol :=
  ((choices L p x w r).map (payload L p x w r K)).sum

theorem designate_sum (u : Base L p x) (f : Priorities x m) (r : Record L p x)
    (K : Test L p x) :
    ((Trace.designate Q L p x w u f r).map (assess L p x K)).sum =
      AH.setE1 (localJet Q L p x w u f r) * response L p x w r K := by
  unfold response
  rw [← List.sum_map_mul_left,Trace.designate,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  simp only [Function.comp_apply,assess,shape,payload]
  by_cases h : none ∈ dependencies L p x w r
  · simp [h,times]
  · simp only [h,if_false,times,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.map_map,Function.comp_def,Term.join,List.nil_append,map_mul,
      Multiset.coe_add,mul_assoc,List.sum_map_mul_left]

variable (v : Word d x.t)

theorem Same.ids_perm {r q : Record L p x} (e : Same L p x w v r q) :
    (idsOf L p x w r).Perm (idsOf L p x v q) := by
  rw [idsOf,idsOf,e.marks,e.neg]
  exact List.Perm.append_left _ ((e.reads.filterMap id).map _)

theorem Same.payload_eq {r q : Record L p x} (e : Same L p x w v r q)
    (K : Test L p x) : payload L p x w r K = payload L p x v q K := by
  have he := Multiset.coe_eq_coe.mpr (Same.ids_perm L p x w v e)
  have hnone : none ∈ dependencies L p x w r ↔ none ∈ dependencies L p x v q := e.reads.mem_iff
  funext s
  simp only [payload,hnone,e.neg,he]

theorem matching_response (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hw : x.P.live w) (hv : x.P.live v) (n : ℕ) (hn : n ≤ x.t)
    (s t : Code d) (ht : t ∈ pieces s) (r q : Record L p x)
    (hm : r ∈ matching L p x w (Reports.snap x w n hn s) t)
    (hq : q ∈ matching L p x v (Reports.snap x w n hn s) t) (K : Test L p x) :
    response L p x v q K = response L p x w r K := by
  have e := same_of_matching L p x w v hw hv _ _ _ _ hm hq
  unfold response choices
  rw [matched_demand_eq L p x w v hr hg hw hv n hn s t ht r q hm hq,
    Same.payload_eq L p x w v e K]

def jetSum (u : Base L p x) (f : Priorities x m) (rs : List (Record L p x)) : RPol :=
  AH.setE1 (rs.map (localJet Q L p x w u f)).sum

/-- The complete row is tested against a single continuation, once for
each occurrence. Multiplicity enters only through the sum of the jets. -/
theorem row_factor (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hw : x.P.live w) (hv : x.P.live v) (n : ℕ) (hn : n ≤ x.t)
    (s t : Code d) (ht : t ∈ pieces s) (r : Record L p x)
    (hm : r ∈ matching L p x w (Reports.snap x w n hn s) t)
    (u : Base L p x) (f : Priorities x m) (K : Test L p x) :
    let rs := matching L p x v (Reports.snap x w n hn s) t
    ((rs.flatMap (Trace.designate Q L p x v u f)).map (assess L p x K)).sum =
      jetSum Q L p x v u f rs * response L p x w r K := by
  dsimp only
  rw [List.map_flatMap,List.flatMap_def,List.sum_flatten,List.map_map,jetSum,
    map_list_sum,List.map_map,← List.sum_map_mul_right]
  apply congrArg List.sum
  apply List.map_congr_left
  intro q hq
  simp only [Function.comp_apply,designate_sum,
    matching_response L p x w v hr hg hw hv n hn s t ht r q hm hq]


/-- Factor the actual first-row lookup, including the case in which a
different live word is chosen. The second equality uses the very same
response on the entire actual fibre. -/
theorem lookup_factor (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hw : x.P.live w) (s t : Code d) (ht : t ∈ pieces s)
    (r : Record L p x) (hm : r ∈ records L p x w) (hc : recordCode L p x w r = some t)
    (u : Base L p x) (f : Priorities x m) :
    let n := issuer x w (D11.required L p x w r.parts r.neg)
    ∃ (hn : n ≤ x.t) (v : Word d x.t),
      let g := Reports.snap x w n hn s
      let rs := matching L p x v g t
      let actual := fibre L p x w (n,some t)
      x.P.live v ∧ rs ≠ [] ∧ ∀ K : Test L p x,
        ((Trace.lookup Q L p x u f g t).map (assess L p x K)).sum =
          jetSum Q L p x v u f rs * response L p x w r K ∧
        ((actual.flatMap (Trace.designate Q L p x w u f)).map (assess L p x K)).sum =
          jetSum Q L p x w u f actual * response L p x w r K := by
  have hg' : 1 ≤ L.block.g := by omega
  obtain ⟨hn,v,hv,hrs,hlook,_⟩ := Contour.lookup_row p x L w Q hd hg' hw s t ht r hm hc u f
  obtain ⟨_,hm'⟩ := Contour.record_mem p x L w hd hg' hw s t ht r hm hc
  refine ⟨hn,v,hv,hrs,?_⟩
  intro K
  constructor
  · rw [hlook]
    exact row_factor Q L p x w v hr hg hw hv _ hn s t ht r hm' u f K
  · rw [← matching_fibre L p x w hd hg' hw _ hn s t ht]
    exact row_factor Q L p x w w hr hg hw hw _ hn s t ht r hm' u f K


end Dictionary

def recordAt (e : Trace.Base L p x) (c : List (Part d x.t))
    (T : D11.Signs L p x) : RPol :=
  if T ∈ affordable L p x w c then piece Q L p x w ρ c e.fixed else 0

def written (e : Trace.Base L p x) (T : D11.Signs L p x) :=
  ((Trace.paths Q L p x w ρ e (List.finRange x.t).reverse []).map
    fun t => pathAt L p x t T).sum

def expected (e : Trace.Base L p x) (T : D11.Signs L p x) :=
  ((recorded L p x w).map fun c => recordAt Q L p x w ρ e c T).sum

open Classical in
/-- Count one partition per original occurrence, including the empty
partition.  Keeping the outer sum over the list is essential when
different histories have equal projected parts. -/
theorem expected_components (hg : 1 ≤ L.block.g) (hw : x.P.live w)
    (e : Trace.Base L p x) (T : D11.Signs L p x) :
    expected Q L p x w ρ e T =
      ((recorded L p x w).map fun c =>
        ∑ F ∈ (univ : Finset (Finset (Components.Block L p x c))).filter
            (Components.Partition L p x w c T),
          if T ∈ affordable L p x w c then
            ∏ B ∈ F, piece Q L p x w ρ (Components.sub L p x c B).parts e.fixed
          else 0).sum := by
  unfold expected
  apply congrArg List.sum
  apply List.map_congr_left
  intro c hc
  by_cases h : T ∈ affordable L p x w c
  · obtain ⟨F,hF⟩ := Components.exists_partition L p x w c T
    have hu : univ.filter (Components.Partition L p x w c T) = {F} := by
      ext G
      rw [mem_filter,mem_singleton]
      refine ⟨fun hh => Components.unique L p x w c T hg hw hc
        (mem_filter.mp h).1 hh.2 hF,?_⟩
      rintro rfl
      exact ⟨mem_univ _,hF⟩
    rw [hu,sum_singleton,recordAt,if_pos h,if_pos h]
    exact Components.prod_parts L p x w c T (jet Q L p x w ρ e.fixed) hg hc hF
  · simp [recordAt,h]

namespace Components
open D11
variable (c : Parts x) (T : D11.Signs L p x) {F : Finset (Block L p x c)}

/-- The component passes all correction, connectivity and targeting tests.
The only remaining membership test concerns the D8 split list itself. -/
theorem sub_record_iff (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hw : x.P.live w)
    (hc : c ∈ recorded L p x w) (ht : T ∈ affordable L p x w c)
    (hF : Partition L p x w c T F) {B : Block L p x c} (hb : B ∈ F) :
    sub L p x c B ∈ records L p x w ↔
      (sub L p x c B).parts ∈ D8.placements L p x w := by
  classical
  constructor
  · intro h
    exact (List.mem_filter.mp (Contour.record_data p x L w _ h).1).1
  intro hp
  obtain ⟨hs,hcost⟩ := mem_filter.mp ht
  have hle := (sub_cost L p x w c T (by omega) hw hc hs hF hb).trans hcost
  have hz : D8.zGrade (sub L p x c B).parts ≤ H p x := (Nat.le_add_right _ _).trans hle
  have hrec : (sub L p x c B).parts ∈ recorded L p x w :=
    List.mem_filter.mpr ⟨hp,decide_eq_true ⟨hz,allRecorded L p x w c T hc hF hb⟩⟩
  have hcor := correction_subsets L p x w c T hw (Dictionary.marks_in_pad L p x hr hg) hs hF hb
  refine List.mem_flatMap.mpr ⟨_,hrec,List.mem_filterMap.mpr ⟨_,mem_toList.mpr hcor,?_⟩⟩
  exact if_pos (sub_connected L p x w c T hF B hb)

theorem required_nonempty (hg : 1 ≤ L.block.g) (hw : x.P.live w)
    (hc : c ∈ recorded L p x w) (ht : T ∈ subsets L p x w c)
    (hF : Partition L p x w c T F) {B : Block L p x c} (hb : B ∈ F) :
    (D11.required L p x w (sub L p x c B).parts B.2).Nonempty := by
  by_cases h : B.1.Nonempty
  · obtain ⟨i,hi⟩ := h
    obtain ⟨ht,hm⟩ := Contour.part_core p x L w hg c hc _ (List.get_mem c i)
    have hi' := (mem_sub L p x c B _).mpr ⟨i,hi,rfl⟩
    exact ⟨_,Contour.core_mem p x L w _ B.2 _ ht (mem_union_left _
      (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨_,hi',mem_toList.mpr hm⟩)))⟩
  have hn : B.2.Nonempty := by
    by_contra h'
    exact (hF.1 B hb).1 (Prod.ext (not_nonempty_iff_eq_empty.mp h)
      (not_nonempty_iff_eq_empty.mp h'))
  obtain ⟨a,ha⟩ := hn
  obtain ⟨i,hi,hm⟩ := Contour.sign_core p x L w hw c T ht a (sign_sub L p x w c T hF hb ha)
  exact ⟨_,Contour.core_mem p x L w _ B.2 i hi
    (mem_union_right _ (mem_biUnion.mpr ⟨a,ha,hm⟩))⟩

/-- Thus no two components require the record trial at the same time. -/
theorem issuer_inj (hg : 1 ≤ L.block.g) (hw : x.P.live w)
    (hc : c ∈ recorded L p x w) (ht : T ∈ subsets L p x w c)
    (hF : Partition L p x w c T F) :
    Set.InjOn (fun B : Block L p x c =>
      issuer x w (D11.required L p x w (sub L p x c B).parts B.2)) (F : Set _) := by
  intro B hb D hd he
  have hm (E : Block L p x c) (h : E ∈ F) :
      D6.vertex x w (issuer x w (D11.required L p x w (sub L p x c E).parts E.2)) ∈
        marks L p x w (sub L p x c E) :=
    Dictionary.required_marks L p x w _ (Contour.issuer_mem x w hw _
      (Contour.required_sub p x L w _ _) (required_nonempty L p x w c T hg hw hc ht hF h)).2
  by_contra hne
  have hb' := hm B hb
  dsimp only at he
  rw [he] at hb'
  exact disjoint_left.mp (disjoint_marks L p x w c T hF hb hd hne) hb' (hm D hd)

end Components


namespace Dictionary
open D11
open D10 (Code)

def atom (e : Trace.Base L p x) (T : D11.Signs L p x) (r : Record L p x) : RPol :=
  if r.neg = T ∧ D8.zGrade r.parts + signCost L p x T ≤ H p x
    then piece Q L p x w ρ r.parts e.fixed else 0

open Classical in
def remainder (e : Trace.Base L p x) (T : D11.Signs L p x) (c : D11.Parts x) : RPol :=
  if connected (footprints L p x w c T) then 0 else recordAt Q L p x w ρ e c T

open Classical in
private theorem filter_records (e : Trace.Base L p x) (T : D11.Signs L p x)
    (c : D11.Parts x) (l : List (D11.Signs L p x)) :
    ((l.filterMap fun F =>
      if connected (footprints L p x w c F) then some (⟨c,F⟩ : Record L p x) else none).map
        (atom Q L p x w ρ e T)).sum =
    (l.map fun F => if F = T then
      (if connected (footprints L p x w c T) then atom Q L p x w ρ e T ⟨c,T⟩ else 0)
      else 0).sum := by
  induction l with
  | nil => rfl
  | cons F l ih =>
    rw [List.filterMap_cons,List.map_cons,List.sum_cons]
    by_cases h : connected (footprints L p x w c F)
    · rw [if_pos h]
      simp only [List.map_cons,List.sum_cons,ih]
      by_cases hf : F = T
      · subst F; simp [h]
      · simp [atom,hf]
    · rw [if_neg h]
      by_cases hf : F = T
      · subst F; simpa only [if_true,if_neg h,zero_add] using ih
      · simpa only [if_neg hf,zero_add] using ih

private theorem record_sum (e : Trace.Base L p x) (T : D11.Signs L p x) :
    expected Q L p x w ρ e T =
      ((recorded L p x w).map (remainder Q L p x w ρ e T)).sum +
      ((records L p x w).map (atom Q L p x w ρ e T)).sum := by
  classical
  rw [expected,records,List.map_flatMap,List.flatMap_def,List.sum_flatten,
    List.map_map,← List.sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro c _
  simp only [Function.comp_apply,filter_records,Finset.sum_map_toList,Finset.sum_ite_eq']
  by_cases h : connected (footprints L p x w c T)
  · simp [remainder,h,recordAt,affordable,atom,ite_and]
  · simp [remainder,h]

/-- Regroup the connected terms in the reference sum into dictionary
fibres. Keep the whole unencoded fibre and the disconnected remainder
explicit. No hypothesis on the capacity of the spelling is used here. -/
theorem expected_fibres (e : Trace.Base L p x) (T : D11.Signs L p x) :
    expected Q L p x w ρ e T =
      ((recorded L p x w).map (remainder Q L p x w ρ e T)).sum +
      ∑ k ∈ ((records L p x w).map (serial L p x w)).toFinset,
        ((fibre L p x w k).map (atom Q L p x w ρ e T)).sum := by
  rw [record_sum,sum_fibres]

theorem localJet_full (hw : x.P.live w) (j : Fin x.t) (e : Trace.Base L p x)
    (r : Record L p x) (hfull : D11.required L p x w r.parts r.neg = path x w) :
    localJet Q L p x w e (byKey x w ρ j) r = piece Q L p x w ρ r.parts e.fixed := by
  unfold localJet
  dsimp only
  rw [priorities_full L p x w hw ρ j r hfull]
  rfl

/-- Even a partial observation includes all centered positions of
each part, so extending the priority table off it has no effect. -/
theorem localJet_extend (hg : 1 ≤ L.block.g) (hw : x.P.live w) (f : Priorities x m)
    (e : Trace.Base L p x) (r : Record L p x) (hr : r ∈ records L p x w) :
    localJet Q L p x w e f r =
      piece Q L p x w (fun i => f (depKey x.P w i)) r.parts e.fixed := by
  unfold localJet piece
  dsimp only
  apply congrArg List.prod
  apply List.map_congr_left
  intro I hi
  apply jet_congr
  intro k hk
  have hm : (depKey x.P w k.rev).1 ∈ D11.required L p x w r.parts r.neg := by
    rw [Reports.key x w hw,Fin.rev_rev]
    exact centered_required L p x w hg r hr I hi k hk
  exact if_pos hm

theorem localJet_actual (hg : 1 ≤ L.block.g) (hw : x.P.live w) (j : Fin x.t)
    (e : Trace.Base L p x) (r : Record L p x) (hr : r ∈ records L p x w) :
    localJet Q L p x w e (byKey x w ρ j) r = piece Q L p x w ρ r.parts e.fixed := by
  rw [localJet_extend Q L p x w hg hw _ e r hr,funext (byKey_depKey x w hw ρ j)]

/-- Any selected row, including a row with no occurrence on the
observed word, contributes an ordinary sum of whole jet products.
The report determines the common response of all occurrences. -/
theorem chosen_row (hg : 1 ≤ L.block.g) (g : Context x) (t : Code d)
    (u : Trace.Base L p x) (f : Priorities x m)
    (hsel : Trace.lookup Q L p x u f g t ≠ []) :
    ∃ (v : Word d x.t) (r : Record L p x), x.P.live v ∧ r ∈ matching L p x v g t ∧
      ∀ e f' K, ((Trace.lookup Q L p x e f' g t).map (assess L p x K)).sum =
        AH.setE1 ((matching L p x v g t).map fun q =>
          piece Q L p x v (fun i => f' (depKey x.P v i)) q.parts e.fixed).sum *
          response L p x v r K := by
  obtain ⟨v,r,hv,hr,he⟩ := nonempty_lookup L p x Q g u f t hsel
  refine ⟨v,r,hv,hr,?_⟩
  intro e f' K
  rw [he,List.map_flatMap,List.flatMap_def,List.sum_flatten,List.map_map,
    map_list_sum,List.map_map,← List.sum_map_mul_right]
  apply congrArg List.sum
  apply List.map_congr_left
  intro q hq
  have h := same_of_matching L p x v v hv hv g t q r hq hr
  have hresp : response L p x v q K = response L p x v r K := by
    unfold response choices
    rw [h.demands,Same.payload_eq L p x v v h K]
  simp only [Function.comp_apply,designate_sum,hresp,
    localJet_extend Q L p x v hg hv f' e q (List.mem_filter.mp hq).1]

/-- A grade exceeding the remaining capacity kills the whole lookup,
even when its selected realizing word differs from the actual word. -/
theorem lookup_tail (hg : 1 ≤ L.block.g) (hw : x.P.live w)
    (g : Context x) (t : Code d) (r : Record L p x) (hr : r ∈ matching L p x w g t)
    (B : ℕ) (hb : B < D8.zGrade r.parts)
    (e : Trace.Base L p x) (f : Priorities x m) (K : Test L p x) :
    ((Trace.lookup Q L p x e f g t).map (assess L p x K)).sum ∈ rd5i_I B := by
  by_cases hs : Trace.lookup Q L p x e f g t = []
  · simp [hs]
  obtain ⟨v,q,hv,_,he⟩ := chosen_row Q L p x hg g t e f hs
  rw [he]
  apply Ideal.mul_mem_right
  apply rd5i_setE1_mem_I
  apply list_sum_mem
  intro z hz
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
  apply rd5i_mem_I.mpr
  intro ν hν
  have hgrade := (same_of_matching L p x w v hw hv g t r a hr ha).grade
  rw [parts_grade Q L p x v (fun i => f (depKey x.P v i)) e.fixed a.parts ν hν,← hgrade]
  exact hb

theorem actual_fibre_sum (hd : 2 ≤ d) (hg : 1 ≤ L.block.g) (hw : x.P.live w)
    (n : ℕ) (hn : n ≤ x.t) (s t : Code d) (ht : t ∈ pieces s)
    (j : Fin x.t) (e : Trace.Base L p x) (r : Record L p x)
    (hm : r ∈ fibre L p x w (n,some t))
    (hc : D8.zGrade r.parts + signCost L p x r.neg ≤ H p x) :
    jetSum Q L p x w e (byKey x w ρ j) (fibre L p x w (n,some t)) =
      AH.setE1 ((fibre L p x w (n,some t)).map (atom Q L p x w ρ e r.neg)).sum := by
  rw [← matching_fibre L p x w hd hg hw n hn s t ht] at hm ⊢
  unfold jetSum
  apply congrArg AH.setE1
  apply congrArg List.sum
  apply List.map_congr_left
  intro q hq
  have he := same_of_matching L p x w w hw hw _ _ q r hq hm
  rw [atom,if_pos ⟨he.neg,by rw [he.grade]; exact hc⟩]
  exact localJet_actual Q L p x w ρ hg hw j e q (List.mem_filter.mp hq).1

/-- With a full report the lookup computes exactly the graded reference
fibre for every continuation, preserving all duplicate occurrences. -/
theorem full_lookup (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hw : x.P.live w)
    (n : ℕ) (hn : n ≤ x.t) (s t : Code d) (ht : t ∈ pieces s)
    (j : Fin x.t) (e : Trace.Base L p x) (r : Record L p x)
    (hm : r ∈ fibre L p x w (n,some t))
    (hfull : D11.required L p x w r.parts r.neg = path x w)
    (hc : D8.zGrade r.parts + signCost L p x r.neg ≤ H p x) (K : Test L p x) :
    ((Trace.lookup Q L p x e (byKey x w ρ j) (Reports.snap x w n hn s) t).map
      (assess L p x K)).sum =
      AH.setE1 ((fibre L p x w (n,some t)).map (atom Q L p x w ρ e r.neg)).sum *
        response L p x w r K := by
  classical
  have hg' : 1 ≤ L.block.g := by omega
  have hm' := hm
  rw [← matching_fibre L p x w hd hg' hw n hn s t ht] at hm'
  have he := (of_decide_eq_true (List.mem_filter.mp hm').2).2.2.1.trans hfull
  rw [lookup_fibre L p x w Q hd hg' hw n hn s t ht _ _ (Or.inr he.symm.subset),
    ← actual_fibre_sum Q L p x w ρ hd hg' hw n hn s t ht j e r hm hc,
    ← matching_fibre L p x w hd hg' hw n hn s t ht]
  exact row_factor Q L p x w w hr hg hw hw n hn s t ht r hm' e _ K

end Dictionary

/-- The modulus for a correction of cost q is z^(H+1-q). As in
`Trace.branch`, specialize the auxiliary variable before comparing
polynomials. Only disjoint pads with q at most H in the image of the
actual word's positive sign table require a comparison. -/
def Through (K : ℕ) : Prop :=
  ∀ (e : Trace.Base L p x) (T : D11.Signs L p x),
    T ⊆ chosen L p x w univ →
    D11.signCost L p x T ≤ K →
    (T : Set (D7.SignAddr L p x)).Pairwise
      (fun i j => Disjoint (D11.pad x w i.val) (D11.pad x w j.val)) →
    AH.setE1 (written Q L p x w ρ e T - expected Q L p x w ρ e T) ∈
      rd5i_I (K - D11.signCost L p x T)

def Replay : Prop := Through Q L p x w ρ (H p x)

variable (a : A3) (k b : ℕ) (e : Trace.Base L p x) (F : Finset (Name L p x))

private def restore (f : D11.Signs L p x → RPol) : ℂ :=
  ∑ T ∈ (chosen L p x w F).powerset,
    (-1 : ℂ)^T.card * coefRet a k b (f T * ∏ i ∈ F, free Q L p x w ρ i e.fixed)

private lemma restore_list {ι : Type} (l : List ι) (f : ι → D11.Signs L p x → RPol) :
    restore Q L p x w ρ a k b e F (fun T => (l.map fun i => f i T).sum) =
      (l.map fun i => restore Q L p x w ρ a k b e F (f i)).sum := by
  induction l with
  | nil => simp [restore,rd5i_coefRet_eq]
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,← ih]
    simp only [restore,List.map_cons,List.sum_cons,add_mul,rd5i_coefRet_eq,map_add,
      mul_add,Finset.sum_add_distrib]

private lemma restore_record (c : List (Part d x.t)) :
    restore Q L p x w ρ a k b e F (recordAt Q L p x w ρ e c) =
      ∑ T ∈ affordable L p x w c,
        (referenceTerm Q L p x w ρ a k b e.1 e.2.1 e.2.2.1 e.2.2.2 c F T).result := by
  classical
  let f := fun T : D11.Signs L p x =>
    (-1 : ℂ)^T.card * coefRet a k b (unsigned Q L p x w ρ c F e.fixed)
  have ha : ((chosen L p x w F).powerset.filter (· ∈ affordable L p x w c)) =
      (affordable L p x w c).filter (· ⊆ chosen L p x w F) := by
    ext T
    simp [and_comm]
  refine Eq.trans (b := ∑ T ∈ (chosen L p x w F).powerset.filter
      (· ∈ affordable L p x w c), f T) ?_ ?_
  · rw [restore,Finset.sum_filter]
    apply sum_congr rfl
    intro T _
    by_cases hT : T ∈ affordable L p x w c
    · rw [recordAt,if_pos hT,if_pos hT]
      rfl
    · simp [recordAt,hT,rd5i_coefRet_eq]
  · rw [ha,Finset.sum_filter]
    apply sum_congr rfl
    intro T _
    simp only [referenceTerm,History.result,History.accept,List.nodup_nil,
      List.toFinset_nil,Finset.empty_subset,Finset.toList_toFinset,true_and,length_toList]
    rfl

private lemma restore_path (t : Trace.Term L p x)
    (ht : t ∈ Trace.paths Q L p x w ρ e (List.finRange x.t).reverse []) :
    restore Q L p x w ρ a k b e F (pathAt L p x t) =
      (actualTerm Q L p x w ρ a k b e.1 e.2.1 e.2.2.1 e.2.2.2 t F).result := by
  classical
  have hb := (Trace.paths_bounded Q L p x w ρ e).bounded le_rfl ht (chosen L p x w F) 0
  unfold restore
  by_cases h : t.ids.Nodup ∧ t.opens.Nodup ∧ t.opens.toFinset ⊆ t.full.toFinset
  · have hn : t.neg.Nodup := (hb.2.2 h.1).2
    have he (T : D11.Signs L p x) : pathAt L p x t T =
        if t.neg.toFinset = T then t.pol else 0 := by simp [pathAt,h.1,h.2.1,h.2.2]
    have hm (A : Prop) [Decidable A] (P : RPol) : rd5i_coefRetL a k b (if A then P else 0) =
        if A then rd5i_coefRetL a k b P else 0 := by split <;> simp
    simp only [he,ite_mul,zero_mul,rd5i_coefRet_eq,hm,mul_ite,mul_zero,
      Finset.sum_ite_eq,mem_powerset,actualTerm,History.result,History.accept,h.1,h.2.1,h.2.2,
      true_and,List.toFinset_card_of_nodup hn]
  · have hz (T : D11.Signs L p x) : pathAt L p x t T = 0 :=
      if_neg (fun he => h ⟨he.1,he.2.1,he.2.2.1⟩)
    have hr : ¬(actualTerm Q L p x w ρ a k b e.1 e.2.1 e.2.2.1 e.2.2.2 t F).accept :=
      fun he => h ⟨he.1,he.2.1,he.2.2.1⟩
    simp [hz,rd5i_coefRet_eq,History.result,hr]

private lemma free_lb (n : Name L p x) :
    rd5i_LB 0 (iv L p x n).len (free Q L p x w ρ n e.fixed) := by
  intro ν hν
  unfold free at hν
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp (MvPolynomial.support_sum hν)
  unfold entry at hj
  have hm := AH.N2.fold_support_C_mul _ _ hj
  rw [RD12L.N.d7Mono_eq] at hm
  obtain rfl := mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
  simpa [rd5i_ω] using (D9.grades L p x n j).2.1

theorem specialize_twice (f : RPol) : AH.setE1 (AH.setE1 f) = AH.setE1 f := by
  have he : AH.setE1.comp AH.setE1 = AH.setE1 := by
    ext i
    by_cases h : i = 5 <;> simp [rd5i_setE1_X,h]
  exact DFunLike.congr_fun he f

set_option maxHeartbeats 1500000 in
theorem restore_through (K : ℕ) (hw : x.P.live w) (hk : k ≤ K)
    (hs : sep (kit Q L p x).tpl F) (hr : Through Q L p x w ρ K) :
    restore Q L p x w ρ a k b e F (written Q L p x w ρ e) =
      restore Q L p x w ρ a k b e F (expected Q L p x w ρ e) := by
  classical
  unfold restore
  apply sum_congr rfl
  intro T hT
  have hm := mem_powerset.mp hT
  have hc : D11.signCost L p x T ≤ ∑ i ∈ F, (iv L p x i).len := by
    rw [← chosen_cost Q L p x w F hw hs]
    exact sum_le_sum_of_subset hm
  let P := AH.setE1 (written Q L p x w ρ e T - expected Q L p x w ρ e T)
  have hI : P * (∏ i ∈ F, free Q L p x w ρ i e.fixed) ∈ rd5i_I (K) := by
    apply rd5i_mem_I.mpr
    intro ν hν
    obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hν)
    have h := rd5i_LB_prod (C := 0) F (fun i => free Q L p x w ρ i e.fixed)
      (fun i => ((iv L p x i).len : ℤ)) (fun i _ => free_lb Q L p x w ρ e i) v hv
    rw [← Nat.cast_sum] at h
    simp only [rd5i_ω,Nat.cast_zero,zero_add,one_mul] at h
    change K + 1 ≤ u 3 + v 3
    by_cases ht : D11.signCost L p x T ≤ K
    · have hrange : T ⊆ chosen L p x w univ :=
        hm.trans (image_mono (D9.address L p x w) (subset_univ F))
      have hl := rd5i_mem_I.mp (hr e T hrange ht
        ((chosen_disjoint Q L p x w F hw hs).mono (coe_subset.mpr hm))) u hu
      omega
    · omega
  refine congrArg (_ * ·) (rd5i_coefRet_congr_setE1 ?_ a hk b)
  rw [← map_sub, ← sub_mul]
  simpa only [P,map_mul,specialize_twice] using rd5i_setE1_mem_I hI


theorem restore_eq (hw : x.P.live w) (hk : k ≤ H p x)
    (hs : sep (kit Q L p x).tpl F) (hr : Replay Q L p x w ρ) :
    restore Q L p x w ρ a k b e F (written Q L p x w ρ e) =
      restore Q L p x w ρ a k b e F (expected Q L p x w ρ e) :=
  restore_through Q L p x w ρ a k b e F (H p x) hw hk hs hr

private theorem sum_list_finset {ι β : Type} (l : List ι) (s : Finset β)
    (f : ι → β → ℂ) :
    (l.map fun i => ∑ j ∈ s, f i j).sum = ∑ j ∈ s, (l.map fun i => f i j).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,ih]

/-- Restoring the implicit family is a linear operation for each selected
negative set. Only the complementary written degree can reach the
retained range. -/
theorem history_sums_through (K : ℕ) (hw : x.P.live w) (hk : k ≤ K)
    (hr : Through Q L p x w ρ K) :
    ((reference Q L p x w ρ a k b e.1 e.2.1 e.2.2.1 e.2.2.2).map History.result).sum =
    ((actual Q L p x w ρ a k b e.1 e.2.1 e.2.2.1 e.2.2.2).map History.result).sum := by
  classical
  let ts := Trace.paths Q L p x w ρ e (List.finRange x.t).reverse []
  simp only [reference,actual,SCGen.sum_map_flatMap,List.map_map,
    Function.comp_def,Finset.sum_map_toList]
  rw [sum_list_finset,sum_list_finset]
  apply sum_congr rfl
  intro F hF
  refine Eq.trans ?_ ((restore_through Q L p x w ρ a k b e F K hw hk (mem_filter.mp hF).2 hr).symm.trans ?_)
  · unfold expected
    rw [restore_list Q L p x w ρ a k b e F (recorded L p x w) (recordAt Q L p x w ρ e)]
    exact congrArg List.sum (List.map_congr_left (fun i _ => (restore_record Q L p x w ρ a k b e F i).symm))
  · unfold written
    rw [restore_list Q L p x w ρ a k b e F ts (pathAt L p x)]
    exact congrArg List.sum (List.map_congr_left (fun t ht => restore_path Q L p x w ρ a k b e F t ht))

theorem history_sums_of_replay (hw : x.P.live w) (hk : k ≤ H p x)
    (hr : Replay Q L p x w ρ) :
    ((reference Q L p x w ρ a k b e.1 e.2.1 e.2.2.1 e.2.2.2).map History.result).sum =
    ((actual Q L p x w ρ a k b e.1 e.2.1 e.2.2.1 e.2.2.2).map History.result).sum :=
  history_sums_through Q L p x w ρ a k b e (H p x) hw hk hr

end Replay
end Transfer

section Plan
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "D₀" => (make hd Q ε h p x)
local notation "A₀" => (aux hd Q ε h p x)

/-- R15 including both clipping tests, at the exact common measure. -/
theorem corrections_exchange : Exchange D₀ (middle D₀ A₀) (corrected Q L₀ p x) := by
  classical
  intro w hw ρ a k b hk
  have hs := zero_sep hd Q ε h p x w ρ
  have hp := poly_signed Q L₀ p x w ρ hs
  have hq := poly_adjusted Q L₀ p x w ρ hs
  refine ⟨integrable_middle hd Q ε h p x w ρ a k b,?_,?_⟩
  · have hc : Poly (corrected Q L₀ p x w ρ) :=
      Poly.listSum _ fun c => Poly.sum _ fun F _ => hq c F
    exact ((hc.ret a k b).integrable (μ := μ L₀ p x))
  · change (∫ η : Ω L₀ p x, coefRet a k b (middle D₀ A₀ w ρ η) ∂μ L₀ p x) = _
    simp_rw [middle_eq hd Q ε h p x]
    refine (amount_list L₀ p x a k b (recorded L₀ p x w)
      (fun c η => ∑ F ∈ allowed Q L₀ p x w c, signed Q L₀ p x w ρ c F η)
      (fun c => Poly.sum _ fun F _ => hp c F)).trans ?_
    refine Eq.trans ?_ (amount_list L₀ p x a k b (recorded L₀ p x w)
      (fun c η => ∑ F ∈ disjointSets Q L₀ p x, adjusted Q L₀ p x w ρ c F η)
      (fun c => Poly.sum _ fun F _ => hq c F)).symm
    apply congrArg List.sum
    apply List.map_congr_left
    intro c _
    rw [amount_sum _ _ _ _ _ _ _ (signed Q L₀ p x w ρ c) (fun F _ => hp c F),
      amount_sum _ _ _ _ _ _ _ (adjusted Q L₀ p x w ρ c) (fun F _ => hq c F)]
    have ha : allowed Q L₀ p x w c =
        (disjointSets Q L₀ p x).filter (fun F => ∀ i ∈ F, ¬ ban L₀ p x w c i) := by
      simp only [allowed,disjointSets,filter_filter]
      all_goals exact filter_eq _ _ _ _
    rw [ha,Finset.sum_filter]
    refine sum_congr rfl fun F hF => ?_
    exact (amount_adjusted Q L₀ p x w ρ hs hd (P6.grid hd Q ε h p x).2.1
      hw a k b hk.2.1 c F (mem_filter.mp hF).2).symm

theorem read_eq (hx : OK (L₀).K ε p x) (w : Word d x.t) (hw : x.P.live w)
    (ρ : Fin x.t → Fin m) (η : Ω L₀ p x) :
    readSum D₀ w ρ η = transfer Q L₀ p x w ρ η * background Q L₀ p x w ρ η := by
  simp only [readSum,make,transfer,background,disjointSets]
  refine congrArg₂ (· * ·) (proposal hd Q ε h p x hx w hw ρ η) ?_
  refine sum_congr ?_ fun F _ => rfl
  exact filter_eq _ _ _ _

theorem coefficient_iff (hx : OK (L₀).K ε p x) (w : Word d x.t) (hw : x.P.live w)
    (ρ : Fin x.t → Fin m) (a : A3) (k b : ℕ) (hk : keep (H p x) a k b) :
    (Integrable (fun η => coefRet a k b (middle D₀ A₀ w ρ η)) (D₀).kit.μ ∧
     Integrable (fun η => coefRet a k b (readSum D₀ w ρ η)) (D₀).kit.μ ∧
     (∫ η, coefRet a k b (middle D₀ A₀ w ρ η) ∂(D₀).kit.μ) =
       ∫ η, coefRet a k b (readSum D₀ w ρ η) ∂(D₀).kit.μ) ↔
      outerMean L₀ p x (fun u v z y =>
        ((reference Q L₀ p x w ρ a k b u v z y).map History.result).sum) =
      outerMean L₀ p x (fun u v z y =>
        ((actual Q L₀ p x w ρ a k b u v z y).map History.result).sum) := by
  obtain ⟨hm,_,he⟩ := corrections_exchange hd Q ε h p x w hw ρ a k b hk
  have hr : Integrable (fun η => coefRet a k b (readSum D₀ w ρ η)) (D₀).kit.μ :=
    integrable_read hd Q ε h p x w ρ a k b
  rw [and_iff_right hm,and_iff_right hr,he]
  have hf : Poly (corrected Q L₀ p x w ρ) :=
    Poly.listSum _ fun c => Poly.sum _ fun F _ =>
      poly_adjusted Q L₀ p x w ρ (zero_sep hd Q ε h p x w ρ) c F
  have hg := poly_read hd Q ε h p x w ρ
  have hK := (P6.grid hd Q ε h p x).2.1
  change (∫ η, coefRet a k b (corrected Q L₀ p x w ρ η) ∂μ L₀ p x) =
      (∫ η, coefRet a k b (readSum D₀ w ρ η) ∂μ L₀ p x) ↔ _
  rw [outer_formula L₀ p x hd hK _ (hf.ret a k b),
    outer_formula L₀ p x hd hK _ (hg.ret a k b)]
  have h₁ (u v z y) := target_contract Q L₀ p x w ρ a k b u v z y hw
  have h₂ (u v z y) := transfer_contract Q L₀ p x w ρ a k b u v z y hw
  simp_rw [← h₁,← h₂,read_eq hd Q ε h p x hx w hw,corrected_eq]
  rfl

/-- Exact reduction with all remaining averages explicit. This form allows
cancellations involving hidden choices before comparing recorded terms and
paths. No integrability condition is left in the finite calculation. -/
theorem registers_iff_history_averages (hx : OK (L₀).K ε p x) :
    Exchange D₀ (middle D₀ A₀) (readSum D₀) ↔
    ∀ w : Word d x.t, x.P.live w → ∀ ρ a k b, keep (H p x) a k b →
      outerMean L₀ p x (fun u v z y =>
        ((reference Q L₀ p x w ρ a k b u v z y).map History.result).sum) =
      outerMean L₀ p x (fun u v z y =>
        ((actual Q L₀ p x w ρ a k b u v z y).map History.result).sum) := by
  unfold Exchange
  apply forall_congr'
  intro w
  apply forall_congr'
  intro hw
  refine forall_congr' fun ρ => forall_congr' fun a => forall_congr' fun k =>
    forall_congr' fun b => forall_congr' fun hk => ?_
  exact coefficient_iff hd Q ε h p x hx w hw ρ a k b hk

/-- A sufficient deterministic identity for P22. Both lists here are
explicit, with the same projection, and the right list is generated
from D11's actual menus and transitions, including the depth test. -/
theorem exchange_of_history_sums (hx : OK (L₀).K ε p x)
    (hsum : ∀ w : Word d x.t, x.P.live w → ∀ ρ a k b, keep (H p x) a k b →
      ∀ u v z y,
        ((reference Q L₀ p x w ρ a k b u v z y).map History.result).sum =
        ((actual Q L₀ p x w ρ a k b u v z y).map History.result).sum) :
    Exchange D₀ (middle D₀ A₀) (readSum D₀) := by
  apply (registers_iff_history_averages hd Q ε h p x hx).mpr
  intro w hw ρ a k b hk
  exact congrArg (outerMean L₀ p x)
    (funext fun u => funext fun v => funext fun z => funext (hsum w hw ρ a k b hk u v z))


/-- Sufficient coefficientwise comparison with the implicit product and
all three auxiliary random tables removed. -/
theorem exchange_of_replay (hx : OK (L₀).K ε p x)
    (hr : ∀ w : Word d x.t, x.P.live w → ∀ ρ, Replay Q L₀ p x w ρ) :
    Exchange D₀ (middle D₀ A₀) (readSum D₀) := by
  apply exchange_of_history_sums hd Q ε h p x hx
  intro w hw ρ a k b hk u v z y
  exact history_sums_of_replay Q L₀ p x w ρ a k b (u,v,z,y) hw hk.2.1 (hr w hw ρ)

namespace Dictionary
open D11
open D10 (Code)
set_option maxHeartbeats 650000
variable (w : Word d x.t)

/-- The empty list of parts occurs once, before applying the independent
choices of correction sets. The extra filters of D9 preserve it. -/
theorem empty_once (hx : OK (L₀).K ε p x) (hw : x.P.live w) :
    (recorded L₀ p x w).filter List.isEmpty = [[]] := by
  classical
  have hcount := (missing_proof hd Q ε h p x hx w (x.P.sdl_bareLive_of_live w hw)).1
  change (D8.placements L₀ p x w).countP List.isEmpty = 1 at hcount
  rw [List.countP_eq_length_filter] at hcount
  have hf : (recorded L₀ p x w).filter List.isEmpty =
      (D8.placements L₀ p x w).filter List.isEmpty := by
    rw [recorded,List.filter_filter]
    apply List.filter_congr
    intro c _
    cases c <;> simp [D8.zGrade,D9.allRecorded]
  rw [hf]
  obtain ⟨c,hc⟩ := List.length_eq_one_iff.mp hcount
  have hmem : c ∈ (D8.placements L₀ p x w).filter List.isEmpty :=
    hc.symm ▸ List.mem_singleton_self c
  have he : c = [] := List.isEmpty_iff.mp (List.mem_filter.mp hmem).2
  rw [hc,he]

theorem zero_empty (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (c : D11.Parts x) (hc : c ∈ recorded L₀ p x w) (hz : D8.zGrade c = 0) :
    c = [] := by
  classical
  by_contra he
  obtain ⟨I,hi⟩ := List.exists_mem_of_ne_nil _ he
  have hmissing := missing_proof hd Q ε h p x hx
  have hi' := (hmissing w (x.P.sdl_bareLive_of_live w hw)).2 c (List.mem_filter.mp hc).1 I hi
  have hp := (paid_proof hd Q ε h p x hx hmissing (origin_proof hd Q ε h p x hx)
    (walls_proof hd Q ε h p x hx) I hi').1
  have hc' : I.cost ≤ D8.zGrade c := List.le_sum_of_mem (List.mem_map_of_mem hi)
  omega

private theorem empty_signs_nd (hx : OK (L₀).K ε p x) (hw : x.P.live w) :
    ((records L₀ p x w).filter fun r => r.parts.isEmpty).Nodup := by
  classical
  let f (c : Parts x) := (subsets L₀ p x w c).toList.filterMap fun F =>
    if connected (footprints L₀ p x w c F) then some (⟨c,F⟩ : Record L₀ p x) else none
  have hf (l : List (Parts x)) :
      (l.flatMap f).filter (fun r => r.parts.isEmpty) =
        (l.filter List.isEmpty).flatMap f := by
    induction l with
    | nil => rfl
    | cons c l ih =>
      have hparts (r : Record L₀ p x) (hr : r ∈ f c) : r.parts = c := by
        obtain ⟨T,_,ht⟩ := List.mem_filterMap.mp hr
        split at ht
        · cases ht; rfl
        · contradiction
      rw [List.flatMap_cons,List.filter_append,ih,List.filter_cons]
      split
      · rename_i hc
        rw [List.flatMap_cons,List.filter_eq_self.mpr (fun r hr => by rw [hparts r hr,hc])]
      · rename_i hc
        rw [List.filter_eq_nil_iff.mpr (fun r hr => by rw [hparts r hr]; exact hc),
          List.nil_append]
  change ((recorded L₀ p x w).flatMap f |>.filter (fun r => r.parts.isEmpty)).Nodup
  rw [hf,empty_once hd Q ε h p x w hx hw,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  unfold f
  refine List.Nodup.filterMap ?_ (Finset.nodup_toList _)
  intro a b r ha hb
  simp only [Option.mem_def] at ha hb
  split at ha
  · cases ha
    split at hb
    · cases hb; rfl
    · contradiction
  · contradiction

/-- A compatible correction-only row contains one occurrence, regardless
of how many live words give the same incomplete report. -/
theorem zero_singleton (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (g : Context x) (t : Code d) (r : Record L₀ p x)
    (hr : r ∈ matching L₀ p x w g t) (hz : D8.zGrade r.parts = 0) :
    matching L₀ p x w g t = [r] := by
  classical
  have eq (q : Record L₀ p x) (hq : q ∈ matching L₀ p x w g t) : q = r := by
    have he := same_of_matching L₀ p x w w hw hw g t q r hq hr
    have hq' := zero_empty hd Q ε h p x w hx hw q.parts
      (Contour.record_data p x L₀ w q (List.mem_filter.mp hq).1).1 (he.grade.trans hz)
    have hr' := zero_empty hd Q ε h p x w hx hw r.parts
      (Contour.record_data p x L₀ w r (List.mem_filter.mp hr).1).1 hz
    have hs := he.neg
    cases r
    cases q
    simp only at hs hq' hr'
    simp [hs,hq',hr']
  have er := zero_empty hd Q ε h p x w hx hw r.parts
    (Contour.record_data p x L₀ w r (List.mem_filter.mp hr).1).1 hz
  have hnd : (matching L₀ p x w g t).Nodup := by
    have hsub : matching L₀ p x w g t =
        ((records L₀ p x w).filter (fun a => a.parts.isEmpty)).filter
          (fun q => decide (matchesReport L₀ p x w g t q)) := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro q hq
      by_cases hh : matchesReport L₀ p x w g t q
      · have hqr := eq q (List.mem_filter.mpr ⟨hq,decide_eq_true hh⟩)
        simp [hh,show q.parts = [] from hqr.symm ▸ er]
      · simp [hh]
    rw [hsub]
    exact (empty_signs_nd hd Q ε h p x w hx hw).filter _
  cases hm : matching L₀ p x w g t with
  | nil => exact (List.ne_nil_of_mem hr hm).elim
  | cons a l =>
    have ha := eq a (by rw [hm]; exact List.mem_cons_self)
    rw [hm] at hnd
    have hl : l = [] := by
      by_contra hn
      obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil _ hn
      have e := eq q (by rw [hm]; exact List.mem_cons_of_mem _ hq)
      exact (List.nodup_cons.mp hnd).1 ((e.trans ha.symm) ▸ hq)
    rw [ha,hl]

/-- For a correction-only piece, a partial observation determines the
entire instruction list on the actual path. -/
theorem zero_lookup (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (s t : Code d) (ht : t ∈ pieces s) (r : Record L₀ p x)
    (hr : r ∈ records L₀ p x w) (hc : recordCode L₀ p x w r = some t)
    (hz : D8.zGrade r.parts = 0) (u : Trace.Base L₀ p x) (f : Priorities x m) :
    ∃ hn : issuer x w (D11.required L₀ p x w r.parts r.neg) ≤ x.t,
      Trace.lookup Q L₀ p x u f (Reports.snap x w _ hn s) t =
        Trace.designate Q L₀ p x w u f r := by
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hg' : 1 ≤ (L₀).block.g := by omega
  obtain ⟨hn,v,hv,hne,hlook,_⟩ := Contour.lookup_row p x L₀ w Q hd hg' hw s t ht r hr hc u f
  obtain ⟨_,hm⟩ := Contour.record_mem p x L₀ w hd hg' hw s t ht r hr hc
  obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil _ hne
  have he := same_of_matching L₀ p x w v hw hv _ _ r q hm hq
  have hqz := he.grade.symm.trans hz
  have er := zero_empty hd Q ε h p x w hx hw r.parts
    (Contour.record_data p x L₀ w r hr).1 hz
  have eq := zero_empty hd Q ε h p x v hx hv q.parts
    (Contour.record_data p x L₀ v q (List.mem_filter.mp hq).1).1 hqz
  have hev : Trace.value Q L₀ p x v u f q = Trace.value Q L₀ p x w u f r := by
    simp only [Trace.value,Trace.markTerm,eq,er,he.marks,he.neg,List.map_nil,baseReads,
      List.flatMap_nil]
  have hdemand := matched_demand_eq L₀ p x w v hx.1 hg hw hv _ hn s t ht r q hm hq
  refine ⟨hn,?_⟩
  rw [hlook,zero_singleton hd Q ε h p x v hx hv _ _ q hq hqz,
    List.flatMap_cons,List.flatMap_nil,List.append_nil]
  simp only [Trace.designate,hdemand,hev]

/-- A surviving correction-only lookup is already present on the
actual word. No assumption of an actual occurrence is needed here.
The address-range and disjointness hypotheses are supplied by R15. -/
theorem zero_realized (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (v : Word d x.t) (hv : x.P.live v)
    (n : ℕ) (hn : n ≤ x.t) (s t : Code d) (ht : t ∈ pieces s)
    (r : Record L₀ p x) (hr : r ∈ matching L₀ p x v (Reports.snap x w n hn s) t)
    (hz : D8.zGrade r.parts = 0) (hc : verdict L₀ p x w v r ≠ 0)
    (ha : r.neg ⊆ chosen L₀ p x w univ)
    (hd' : (r.neg : Set (D7.SignAddr L₀ p x)).Pairwise
      (fun a b => Disjoint (D11.pad x w a.val) (D11.pad x w b.val))) :
    r ∈ matching L₀ p x w (Reports.snap x w n hn s) t := by
  classical
  have hrec := (List.mem_filter.mp hr).1
  obtain ⟨hc',_,hconn⟩ := Contour.record_data p x L₀ v r hrec
  have hem := zero_empty hd Q ε h p x v hx hv _ hc' hz
  have hag := agrees_of_match L₀ p x w v hw hv n hn s t ht r hr
  have hfp : footprints L₀ p x v r.parts r.neg = footprints L₀ p x w r.parts r.neg := by
    rw [hem]
    exact transfer_footprints L₀ p x w v hw hv r hrec hag hc ha (Subset.refl _)
  have hcor := transfer_corrections L₀ p x w v hw hv r hrec hem hag hc ha hd'
  have hrec' : r ∈ records L₀ p x w := by
    have hrp : r.parts ∈ recorded L₀ p x w := by
      rw [hem]
      have hm := empty_once hd Q ε h p x w hx hw
      have he : [] ∈ (recorded L₀ p x w).filter List.isEmpty := by rw [hm]; simp
      exact (List.mem_filter.mp he).1
    have hneg : r.neg ∈ subsets L₀ p x w r.parts := by
      rw [hem]
      exact (mem_filter.mp hcor).1
    refine List.mem_flatMap.mpr ⟨_,hrp,List.mem_filterMap.mpr ⟨_,mem_toList.mpr hneg,?_⟩⟩
    rw [hfp] at hconn
    exact if_pos hconn
  have hreq : D11.required L₀ p x v r.parts r.neg = D11.required L₀ p x w r.parts r.neg := by
    rw [hem]
    exact transfer_required L₀ p x w v hw hv r hrec hag hc ha (Subset.refl _)
  have hguard := of_decide_eq_true (List.mem_filter.mp hr).2
  obtain ⟨hi,hsite,hm,_,hcode⟩ := hguard
  have hdm := transfer_demands L₀ p x w v hw hv r hrec hag hc ha hem
  have hseen := Reports.seen_sub x w hw n hn s t ht
  rw [hreq] at hm
  have hclock : issuer x w (D11.required L₀ p x w r.parts r.neg) = n := by
    rw [← hm,issuer]
    apply le_antisymm
    · apply Finset.sup_le
      intro z hz
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
      obtain ⟨j,hj,rfl⟩ := mem_image.mp (hseen hu)
      have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
      exact (atSite_vertex x w hw ⟨j,Nat.lt_succ_of_le (hj'.trans hn)⟩).le.trans hj'
    · have hmem : D6.vertex x w n ∈
          (seen x (Reports.snap x w n hn s) t).image Prod.fst :=
        mem_image_of_mem _ (mem_insert_self _ _)
      exact (atSite_vertex x w hw ⟨n,Nat.lt_succ_of_le hn⟩).symm.le.trans
        (Finset.le_sup (f := atSite x w) hmem)
  refine List.mem_filter.mpr ⟨hrec',decide_eq_true ⟨hclock,rfl,hm,hseen,?_⟩⟩
  have hmarks : marks L₀ p x v r = marks L₀ p x w r := by unfold marks; rw [hfp]
  change issuer x v (D11.required L₀ p x v r.parts r.neg) = n at hi
  change D6.vertex x v n = D6.vertex x w n at hsite
  unfold recordCode at hcode ⊢
  dsimp only at hcode ⊢
  rw [hi,hsite,hreq,hmarks,hdm] at hcode
  rw [hclock]
  have hdet : details x v [] = details x w [] := by funext z; rfl
  simpa only [hem,baseReads,List.flatMap_nil,List.map_nil,hdet] using hcode

/-- Exact lookup on a surviving correction-only report, including
reports obtained from the first realizing word as well as the actual
word. The result is the unmodified occurrence fibre. -/
theorem zero_lookup_fibre (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (v : Word d x.t) (hv : x.P.live v)
    (n : ℕ) (hn : n ≤ x.t) (s t : Code d) (ht : t ∈ pieces s)
    (r : Record L₀ p x) (hr : r ∈ matching L₀ p x v (Reports.snap x w n hn s) t)
    (hz : D8.zGrade r.parts = 0) (hc : verdict L₀ p x w v r ≠ 0)
    (ha : r.neg ⊆ chosen L₀ p x w univ)
    (hd' : (r.neg : Set (D7.SignAddr L₀ p x)).Pairwise
      (fun a b => Disjoint (D11.pad x w a.val) (D11.pad x w b.val)))
    (u : Trace.Base L₀ p x) (f : Priorities x m) :
    Trace.lookup Q L₀ p x u f (Reports.snap x w n hn s) t =
      (fibre L₀ p x w (n,some t)).flatMap (Trace.designate Q L₀ p x w u f) := by
  classical
  have hg : 1 ≤ (L₀).block.g := le_trans (by decide : 1 ≤ 6) (le_max_left _ _)
  have hm := zero_realized hd Q ε h p x w hx hw v hv n hn s t ht r hr hz hc ha hd'
  rw [← matching_fibre L₀ p x w hd hg hw n hn s t ht,
    zero_singleton hd Q ε h p x w hx hw _ t r hm hz,
    List.flatMap_cons,List.flatMap_nil,List.append_nil]
  obtain ⟨hrec,hmatch⟩ := List.mem_filter.mp hm
  obtain ⟨hi,_,_,_,hcode⟩ := of_decide_eq_true hmatch
  change issuer x w (D11.required L₀ p x w r.parts r.neg) = n at hi
  obtain ⟨hb,he⟩ := zero_lookup hd Q ε h p x w hx hw s t ht r hrec hcode hz u f
  subst n
  exact he

end Dictionary

end Plan
end CritFPTAS.CA1V2J.P22
end
