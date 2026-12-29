import CritFPTAS.CA1V2_P7K_I

/-!
# CA-1 v2, P7K, Step 5 (part a). Gibbs disintegration of a pre-placement

`rawAverage` of any list of parts is the Gibbs sum of its block tables times its
conditional value (`rawAverage_cond`), via `N2.integral_decomp`
(d6phi2N_phi2_z12_integrated.lean:93). The integrand is bounded measurable by the row
regularity of CA1V2_P7_Regularity (`change_sep`, `before_sep`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi SC.Words
open P7.Regularity
open private before_sep from CritFPTAS.CA1V2_P7_Regularity

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}

section BM
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
variable (hh : ContDiff ℝ 2 (D6.Grid L p x).hProm) (hd : 2 ≤ d)
  (hL : 1 ≤ L.block.Lblk) (hb : 2 ≤ L.block.bblk)

include hh hd hL hb in
theorem lawRow_bm (I : IRec2 d) (i : D6.Index d x.t) (q : D4.Inc d) (D : D8.Labels x) :
    BM (fun η : Ω L p x => P7.lawRow L p x w η I i q D 1) := by
  classical
  unfold P7.lawRow
  split
  · let cap' : ((D6.hidden x L p).toV2.St → Bool) → ℕ := fun s =>
      D6.cap x w L (D6.actual x w L (D6.statusOf x (D6.hidden x L p) s)) i
    have hs : MeasurableSet {η : Ω L p x |
        q.1.rho = D6.cap x w L (D6.actual x w L (D6.observed x L p η.1).status) i} := by
      change MeasurableSet ((fun η : Ω L p x => η.1.2.2.1) ⁻¹' {s | q.1.rho = cap' s})
      exact (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))
        (Set.to_countable _).measurableSet
    refine BM.ite hs ?_ (BM.const 0)
    unfold P7.meanChange
    split
    · refine BM.sum _ fun B _ => (BM.const _).mul ?_
      have hg := good_real L p x hd hL hb (D8.tree x ⟨w, I, q, i⟩)
        (D8.stopped L x ⟨w, I, q, i⟩ B) (t := 1) ⟨zero_le_one, le_rfl⟩
      rw [Complex.ofReal_one] at hg
      exact (change_sep L p x hh _ B hg).eval 1
    · exact BM.const 0
  · exact (before_sep L p x w hh I q.1 i (u := 1)).eval 1

include hh hd hL hb in
theorem averagedRow_bm (a : P7.Entry d) (D : D8.Labels x) :
    BM (fun η : Ω L p x => P7.averagedRow L p x w η a D) := by
  unfold P7.averagedRow
  split
  · exact BM.const 0
  · exact (BM.const _).mul (lawRow_bm L p x w hh hd hL hb _ _ _ _)

include hh hd hL hb in
theorem meanProduct_bm (c : List (Part d x.t)) :
    BM (fun η : Ω L p x => P7.meanProduct L p x w c η) := by
  unfold P7.meanProduct
  exact BM.prod univ fun j _ => averagedRow_bm L p x w hh hd hL hb _ _

theorem embed_measurable :
    Measurable (fun y : D6.Sample L p x × P7.Tail L p x => P7.embed L p x y.1 y.2) := by
  unfold P7.embed
  exact measurable_fst.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_snd))

include hh hd hL hb in
/-- The tail-averaged row product is bounded measurable on the sample space. -/
theorem tail_bm (c : List (Part d x.t)) :
    BM (fun z : D6.Sample L p x =>
      ∫ t, P7.meanProduct L p x w c (P7.embed L p x z t) ∂P7.tailLaw L p x) := by
  have := P7.tail_prob L p x
  have hF := (meanProduct_bm L p x w hh hd hL hb c).comp (embed_measurable L p x)
  obtain ⟨hm, M, hM0, hM⟩ := hF
  refine ⟨?_, M, hM0, fun z => ?_⟩
  · have hs : StronglyMeasurable (Function.uncurry fun (z : D6.Sample L p x)
        (t : P7.Tail L p x) => P7.meanProduct L p x w c (P7.embed L p x z t)) :=
      hm.stronglyMeasurable
    exact (hs.integral_prod_right' (ν := P7.tailLaw L p x)).measurable
  · refine (norm_integral_le_of_norm_le_const (C := M)
      (Filter.Eventually.of_forall fun t => hM (z, t))).trans ?_
    simp

end BM

section Disintegration
variable (L : Plan d) (p : Par) (x : Instc d)

/-- Integrate the Gibbs coordinate last (SCPhi2Hid.lean:189). -/
theorem integral_cond (hd : 2 ≤ d) (hk : (D6.Grid L p x).Ok)
    (φ : D6.Sample L p x → ℂ) (hφ : BM φ) :
    (∫ z, φ z ∂D7.sampleLaw L p x) =
      ∑ σ : Finset x.V, (Hid2.spinLaw x.P σ : ℂ) * condE σ φ := by
  have := D7.sampleLaw_prob L p x hd hk
  let K := D6.Grid L p x
  let X := (D6.hidden x L p).toV2
  have hl : ∀ a, 1 ≤ Hid2.ℓA X a := fun _ => le_max_left 1 _
  obtain ⟨hn, _, _⟩ := SC.Z12.z12_law hk.2.2.2.2.1 hk.2.2.2.2.2.1 (Hid2.JA X) (Hid2.ℓA X) hl
  have hspin (σ : Finset x.V) : 0 ≤ Hid2.spinLaw x.P σ := by
    unfold Hid2.spinLaw
    split
    · exact (N2.gibbsW_pos _ hd _).le
    · exact le_rfl
  change (∫ z, φ z ∂Hid2.muPhi2 K (D7.PS x) X) = _
  rw [N2.integral_decomp hφ.integrable]
  refine Finset.sum_congr rfl fun σ _ => ?_
  unfold condE
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ' _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun ω _ => ?_
  rw [N2.cw_eq σ ω (hn ω), D7.spinLaw_PS, ENNReal.toReal_ofReal (hspin σ), Complex.ofReal_mul, mul_assoc]

variable (Q : Quadrature d m) (w : Word d x.t) (ρ : Fin x.t → Fin m)

/-- On a component of the decomposition the spin coordinate is the fixed `σ`. -/
theorem condE_spin (σ : Finset x.V) (F : Finset x.V → ℂ) (G : D6.Sample L p x → ℂ) :
    condE σ (fun z => F z.1 * G z) = F σ * condE σ G := by
  unfold condE
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ' _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun ω _ => ?_
  change _ * ∫ c, F σ * G _ ∂_ = _
  rw [integral_const_mul]
  ring

/-- **Disintegrated pre-placement value.** -/
theorem rawAverage_cond (hd : 2 ≤ d) (hk : (D6.Grid L p x).Ok)
    (hh : ContDiff ℝ 2 (D6.Grid L p x).hProm) (hL : 1 ≤ L.block.Lblk) (hb : 2 ≤ L.block.bblk)
    (e : List (Part d x.t)) :
    P7.rawAverage L p x Q w ρ e =
      ∑ σ : Finset x.V, (Hid2.spinLaw x.P σ : ℂ) *
        ((e.map (P7.slotProduct L p x Q w ρ σ)).prod * condValue L p x w σ e) := by
  have hG := tail_bm L p x w hh hd hL hb e
  have hS : BM (fun z : D6.Sample L p x => (e.map (P7.slotProduct L p x Q w ρ z.1)).prod) :=
    BM.of_fintype (fun σ => (e.map (P7.slotProduct L p x Q w ρ σ)).prod) measurable_fst
  unfold P7.rawAverage
  rw [integral_cond L p x hd hk _ (hS.mul hG), Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [condE_spin L p x σ (fun σ => (e.map (P7.slotProduct L p x Q w ρ σ)).prod)]
  unfold condValue
  ring

end Disintegration

end CritFPTAS.CA1V2J.P7K
end
