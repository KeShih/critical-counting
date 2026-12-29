import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D8
import CritFPTAS.CA1V2_P8_Masks
import CritFPTAS.CA1V2_P8_Radius
import CritFPTAS.CA1V2_P8_Tree

/-!
# CA-1 v2, P8. Analytic grades

Every placement occurrence contributes once. We first extract the two
grades pointwise, then commute the two finite sums with the hidden
integral. The common tube follows from angular contraction on each
regular block and the weighted bound on surviving stops.
-/

noncomputable section
namespace CritFPTAS.CA1V2J
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi
set_option maxHeartbeats 900000

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)

local notation "L₀" => plan hd Q ε h

open Classical in
/-- The placement list is unchanged in the full shadow (CA1V2I_A.lean:665). -/
theorem valued_proof : OK (L₀).K ε p x →
    ∀ w : Word d x.t, (x.P.bareRun w).isSome → ∀ ρ η u z, ∀ v ∈ dom L₀,
      shadow Q L₀ p x w ρ η u z v =
        ((((finals L₀ p x (permanents x.P w)).flatMap (split L₀ p x)).filter
          fun c => decide (compatible L₀ p x w c)).map fun c =>
            (c.map fun I => full Q L₀ p x w ρ η I u z v).prod).sum := by
  intros
  rfl

/-- Outside the two declared grades the entire function is zero (ReadoutAsmDefs.lean:310). -/
theorem out.deg_proof : OK (L₀).K ε p x →
    ∀ w ρ (α : ℕ × ℕ × ℕ) k, α ∉ boxU (du L₀ p x) ∨ dz L₀ p x < k →
      phi Q L₀ p x w ρ α k = 0 := by
  intro _ w ρ α k hk
  exact if_neg fun h => hk.elim (fun ha => ha h.2.1) (not_lt_of_ge h.2.2)

/-- The polynomial degree is included in D8's maximum (CA1V2I_Selected.lean:152). -/
theorem out.cap_proof : OK (L₀).K ε p x → ConcreteA.cpolyDegA d x.t p.R ≤ du L₀ p x :=
  fun _ => le_max_left _ _

alias deg_proof := out.deg_proof
alias cap_proof := out.cap_proof

namespace P8
open D8

variable (L : Plan d) (w : Word d x.t) (ρ : Fin x.t → Fin m)

def bucket (a : A3) (k : ℕ) (η : Ω L p x) (v : ℂ) : ℂ :=
  ((placements L p x w).map fun c =>
    if uGrade c = a ∧ zGrade c = k then
      (c.map fun I => localVal Q L p x w ρ η I v).prod else 0).sum

private lemma grades {c : List (Part d x.t)} (hc : c ∈ placements L p x w) :
    uGrade c ∈ boxU (du L p x) ∧ zGrade c ∈ range (dz L p x + 1) := by
  classical
  obtain ⟨a,ha,hc⟩ := List.mem_flatMap.mp (List.mem_filter.mp hc).1
  have hu : (uGrade c).1 + (uGrade c).2.1 + (uGrade c).2.2 ≤ du L p x :=
    le_trans (D5.le_preGridMax L p x (fun _ c =>
      (uGrade c).1 + (uGrade c).2.1 + (uGrade c).2.2) w ha hc) (le_max_right _ _)
  have hz : zGrade c ≤ dz L p x := D5.le_preGridMax L p x (fun _ => zGrade) w ha hc
  simp only [boxU,mem_product,mem_range]
  omega

private lemma factor (η : Ω L p x) (u : U3) (z v : ℂ) (c : List (Part d x.t)) :
    (c.map fun I => full Q L p x w ρ η I u z v).prod =
      mon (uGrade c) u * z ^ zGrade c *
        (c.map fun I => localVal Q L p x w ρ η I v).prod := by
  induction c with
  | nil => simp [uGrade,zGrade,mon]
  | cons a c ih =>
    rw [List.map_cons,List.prod_cons,ih]
    simp only [uGrade,zGrade,List.map_cons,List.sum_cons,List.prod_cons,mon,Prod.fst_add,
      Prod.snd_add,pow_add,full,localVal]
    ac_rfl

private lemma expand (η : Ω L p x) (u : U3) (z v : ℂ) :
    shadow Q L p x w ρ η u z v =
      ∑ a ∈ boxU (du L p x), ∑ k ∈ range (dz L p x + 1),
        mon a u * z ^ k * bucket Q p x L w ρ a k η v := by
  unfold shadow bucket
  have hg := fun c (h : c ∈ placements L p x w) => grades p x L w h
  generalize placements L p x w = s at hg ⊢
  induction s with
  | nil => simp
  | cons c s ih =>
    obtain ⟨hu,hz⟩ := hg c (by simp)
    simp only [List.map_cons,List.sum_cons,mul_add,sum_add_distrib]
    rw [ih (fun i hi => hg i (by simp [hi])), factor]
    congr 1
    rw [sum_eq_single_of_mem (uGrade c) hu]
    · rw [sum_eq_single_of_mem (zGrade c) hz]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
    · intro a _ ha
      simp [Ne.symm ha]

lemma dom_tube : IsOpen (dom L₀) ∧ InterpLog.tube (L₀).K.rv ⊆ dom L₀ :=
  ⟨Metric.isOpen_thickening, Metric.self_subset_thickening (D0.tube_pos hd ε h) _⟩

lemma bucket_sep {t : ℂ} (hs : ∀ I, Sep t (fun η => localVal Q L p x w ρ η I))
    (a : A3) (k : ℕ) :
    Sep t (fun η => bucket Q p x L w ρ a k η) := by
  unfold bucket
  refine Sep.listSum _ fun c => ?_
  split
  · exact Sep.listProd _ hs
  · exact Sep.const _

lemma phi_analyticAt {t : ℂ} (hs : ∀ I, Sep t (fun η => localVal Q L p x w ρ η I))
    (a : A3) (k : ℕ) : AnalyticAt ℂ (phi Q L p x w ρ a k) t := by
  unfold phi
  split
  · exact analyticAt_const.mul ((bucket_sep Q p x L w ρ hs a k).integral (μ L p x))
  · exact analyticAt_const

lemma analytic_aux (hw : x.P.live w) (hs : ∀ I, Sep 0 (fun η => localVal Q L p x w ρ η I))
    (u : U3) (z v : ℂ) :
    Integrable (fun η => shadow Q L p x w ρ η u z v) (μ L p x) ∧
    (∑ a ∈ boxU (du L p x), ∑ k ∈ range (dz L p x + 1),
      mon a u * z ^ k * phi Q L p x w ρ a k v) =
      (SC.KID.extFull x.P x.Dr p.rb p.bexp x.n x.T x.t w : ℂ) *
        ∫ η, shadow Q L p x w ρ η u z v ∂μ L p x := by
  have hb : (x.P.bareRun w).isSome := x.P.sdl_bareLive_of_live w hw
  have hi (a : A3) (k : ℕ) : Integrable (fun η =>
      mon a u * z ^ k * bucket Q p x L w ρ a k η v) (μ L p x) :=
    ((bucket_sep Q p x L w ρ hs a k).eval v).integrable.const_mul _
  have hj (a : A3) : Integrable (fun η => ∑ k ∈ range (dz L p x + 1),
      mon a u * z ^ k * bucket Q p x L w ρ a k η v) (μ L p x) :=
    integrable_finsetSum _ fun k _ => hi a k
  simp_rw [expand Q p x L w ρ]
  refine ⟨integrable_finsetSum _ fun a _ => hj a, ?_⟩
  rw [integral_finsetSum _ (fun a _ => hj a), mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [integral_finsetSum _ (fun k _ => hi a k), mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [integral_const_mul, mul_left_comm]
  unfold phi
  rw [if_pos ⟨hb,ha,Nat.le_of_lt_succ (mem_range.mp hk)⟩]
  rfl

private lemma len_pos : 1 ≤ (L₀).block.Lblk :=
  le_trans (by decide : 1 ≤ 8) (le_max_left _ _)

private lemma depth_pos : 2 ≤ (L₀).block.bblk :=
  (ConcreteCA1.L.blocks_pos d (D0.small hd ε)).2

lemma plan_sep {v : ℂ} (he : EffectiveAt L₀ p x v) (I : Part d x.t) :
    Sep v (fun η => localVal Q L₀ p x w ρ η I) := by
  obtain ⟨_,_,_,_,_,_,hProm,_,h1,h2,h3,h4,_⟩ := N2.K0_ok
  exact scalar_sep L₀ p x w (hProm 2) hd (len_pos hd Q ε h) (depth_pos hd Q ε h)
    ⟨h1,h2,h3,h4⟩ he Q ρ I

lemma real_sep {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (I : Part d x.t) :
    Sep (t : ℂ) (fun η => localVal Q L₀ p x w ρ η I) :=
  plan_sep hd Q ε h p x w ρ
    (effective_real L₀ p x hd (len_pos hd Q ε h) (depth_pos hd Q ε h) ht) I

lemma zero_sep (I : Part d x.t) : Sep 0 (fun η => localVal Q L₀ p x w ρ η I) := by
  simpa only [Complex.ofReal_zero] using
    real_sep hd Q ε h p x w ρ (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨le_rfl,zero_le_one⟩) I

end P8

/-- Integration of the uncut, graded expansion (CA1V2I_A.lean:576). -/
theorem analytic_proof : OK (L₀).K ε p x →
    ∀ w : Word d x.t, x.P.live w → ∀ ρ u z, ∀ v ∈ dom L₀,
    Integrable (fun η => shadow Q L₀ p x w ρ η u z v) (μ L₀ p x) ∧
    (∑ a ∈ boxU (du L₀ p x), ∑ k ∈ range (dz L₀ p x + 1),
      u 0 ^ a.1 * u 1 ^ a.2.1 * u 2 ^ a.2.2 * z ^ k * phi Q L₀ p x w ρ a k v) =
      ((maskV x.P x.n x.T x.t w * cstar d * x.P.dampU x.Dr p.rb p.bexp x.t w : ℝ) : ℂ) *
        ∫ η, shadow Q L₀ p x w ρ η u z v ∂μ L₀ p x := by
  intro _ w hw ρ u z v _
  exact P8.analytic_aux Q p x L₀ w ρ hw (P8.zero_sep hd Q ε h p x w ρ) u z v

theorem out.hol_of_effectiveAt (he : ∀ v ∈ dom L₀, P8.EffectiveAt L₀ p x v) :
    OK (L₀).K ε p x →
    IsOpen (dom L₀) ∧ InterpLog.tube (L₀).K.rv ⊆ dom L₀ ∧
      ∀ w ρ a k, DifferentiableOn ℂ (phi Q L₀ p x w ρ a k) (dom L₀) := by
  intro _
  obtain ⟨ho,ht⟩ := P8.dom_tube hd Q ε h
  refine ⟨ho,ht,fun w ρ a k v hv => ?_⟩
  exact (P8.phi_analyticAt Q p x L₀ w ρ
    (P8.plan_sep hd Q ε h p x w ρ (he v hv)) a k).differentiableAt.differentiableWithinAt


/-- Reduction to a weighted estimate for the surviving stop masks.
The hypothesis mentions no hidden law, placement sum or Taylor term. -/
theorem out.hol_of_sparse
    (hg : ∀ v ∈ dom L₀, ∀ a : D8.Request x, D8.possible L₀ x a →
      ∀ B ∈ (D8.roots L₀ x a).powerset, P8.Sparse L₀ x a (D8.stopped L₀ x a B) →
        P8.Good L₀ p x (D8.tree x a) (D8.stopped L₀ x a B) v) :
    OK (L₀).K ε p x →
    IsOpen (dom L₀) ∧ InterpLog.tube (L₀).K.rv ⊆ dom L₀ ∧
      ∀ w ρ a k, DifferentiableOn ℂ (phi Q L₀ p x w ρ a k) (dom L₀) := by
  refine out.hol_of_effectiveAt hd Q ε h p x fun v hv => ?_
  obtain ⟨_,_,_,_,_,_,_,_,h1,h2,h3,h4,_⟩ := N2.K0_ok
  exact P8.effective_of_sparse L₀ p x hd (P8.plan_decay hd Q ε h) ⟨h1,h2,h3,h4⟩ (hg v hv)


namespace P8
open SCShort SC.Proj D8

private lemma sparse_energy (hd : 2 ≤ d) {L : Plan d} (a : Request x) (U : Mask d)
    (hs : Sparse L x a (stopped L x a U)) :
    ∀ v, isRegOf L.block.Lblk L.block.bblk (T0D (tree x a)) (stopped L x a U) v = true →
      energy (decay L) (stopSet L.block.Lblk L.block.bblk (T0D (tree x a))
        (fun z => if z ∈ U then 1 else 0) (fun _ => 1)) v ≤ 2 := by
  classical
  intro v hv
  have he : (stopSet L.block.Lblk L.block.bblk (T0D (tree x a))
      (fun z => if z ∈ U then 1 else 0) (fun _ => 1)).filter (v <+: ·) =
      below L x a (stopped L x a U) v := by
    ext z
    simp [below,stopped,stoppedFn,stopSet,roots,and_assoc]
  unfold energy
  rw [he,show ((d-1+1 : ℕ) : ℝ) = (d : ℝ) by exact_mod_cast (show d-1+1=d by omega)]
  exact hs v hv

/-- The same budget works for every request in D8 (shortening.md:46–61). -/
lemma plan_effective (v : ℂ) (hv : v ∈ dom L₀) : EffectiveAt L₀ p x v := by
  obtain ⟨B,hr,hc,ht⟩ := plan_budget hd Q ε h
  obtain ⟨t,hw⟩ := ht v hv
  obtain ⟨_,_,_,_,_,_,_,_,h1,h2,h3,h4,_⟩ := N2.K0_ok
  refine effective_of_sparse L₀ p x hd (plan_decay hd Q ε h) ⟨h1,h2,h3,h4⟩ ?_
  intro a _ U _ hs st σ
  exact tree_analytic B (decay L₀) hr (len_pos hd Q ε h) (depth_pos hd Q ε h) hc
    (T0D (tree x a)) (fun z => if z ∈ U then 1 else 0) (fun _ => 1) st σ
    (sparse_energy x hd a U hs) hw (L₀).block.Bbuf (L₀).block.omegaK4 (tree x a).J

end P8

/-- The full coefficient family is holomorphic on D8's domain at the
installed readout radius (CA1V2I_Selected.lean:154). -/
theorem out.hol_proof : OK (L₀).K ε p x →
    IsOpen (dom L₀) ∧ InterpLog.tube (L₀).K.rv ⊆ dom L₀ ∧
      ∀ w ρ a k, DifferentiableOn ℂ (phi Q L₀ p x w ρ a k) (dom L₀) :=
  out.hol_of_effectiveAt hd Q ε h p x (P8.plan_effective hd Q ε h p x)

alias hol_proof := out.hol_proof

/-- A common complex tube at the prescribed radius, even before applying OK. -/
theorem P8.instance_tube :
    ∃ r : ℝ, 0 < r ∧ ∀ w ρ a k,
      DifferentiableOn ℂ (phi Q L₀ p x w ρ a k)
        (Metric.thickening r (InterpLog.tube r)) := by
  refine ⟨(L₀).K.rv,D0.tube_pos hd ε h,fun w ρ a k v hv => ?_⟩
  exact (P8.phi_analyticAt Q p x L₀ w ρ
    (P8.plan_sep hd Q ε h p x w ρ (P8.plan_effective hd Q ε h p x v hv)) a k
    ).differentiableAt.differentiableWithinAt

end CritFPTAS.CA1V2J
end
