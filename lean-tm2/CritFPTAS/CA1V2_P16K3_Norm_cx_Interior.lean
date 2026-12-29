import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P16K3_Norm_cx_Redraw

/-!
# The pointwise interior near zero input

The raw coefficients have a common bound in the hidden variables and
the whole closed shortening tube. At zero input every nonempty list has
positive degree, even on a status table of probability zero. This gives
a positive inner radius at each instance for the full normalized system.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.NormCX.Interior
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K P16K2 P16K2S
open Classical altAgy altAgy.W2 P16K.P3acx D7 Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096

lemma compact_tube (r : ℝ) : IsCompact (InterpLog.tube r) := by
  let s := Set.Icc (0:ℝ) 1 ×ˢ Metric.closedBall (0:ℂ) r
  let f : ℝ × ℂ → ℂ := fun q => (q.1 : ℂ) + q.2
  have he : InterpLog.tube r = f '' s := by
    ext z
    constructor
    · rintro ⟨x,hx,hx',hz⟩
      exact ⟨(x,z-x),⟨⟨hx,hx'⟩,Metric.mem_closedBall.mpr (by simpa using hz)⟩,add_sub_cancel ..⟩
    rintro ⟨⟨x,y⟩,⟨⟨hx,hx'⟩,hy⟩,rfl⟩
    refine ⟨x,hx,hx',?_⟩
    simpa [f] using Metric.mem_closedBall.mp hy
  rw [he]
  exact (isCompact_Icc.prod (isCompact_closedBall _ _)).image (by unfold f; fun_prop)

section Analytic
variable {α : Type} [MeasurableSpace α] {F : α → ℂ → ℂ}

private lemma sep_local {t : ℂ} (hs : P8.Sep t F) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ v in 𝓝 t, ∀ y, ‖F y v‖ ≤ M := by
  induction hs with
  | @atom a b ha hb =>
    obtain ⟨A,hA,hm⟩ := ha.2
    have he : ∀ᶠ v in 𝓝 t, ‖b v‖ < ‖b t‖ + 1 :=
      hb.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))
    refine ⟨A * (‖b t‖ + 1),by positivity,?_⟩
    filter_upwards [he] with v hv
    intro y
    rw [norm_mul]
    exact mul_le_mul (hm y) hv.le (norm_nonneg _) hA
  | add _ _ ih ij =>
    obtain ⟨A,hA,ha⟩ := ih
    obtain ⟨B,hB,hb⟩ := ij
    refine ⟨A+B,add_nonneg hA hB,?_⟩
    filter_upwards [ha,hb] with v hv hw
    exact fun y => (norm_add_le _ _).trans (add_le_add (hv y) (hw y))

lemma sep_uniform {K : Set ℂ} (hk : IsCompact K) (hs : ∀ t ∈ K, P8.Sep t F) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v ∈ K, ∀ y, ‖F y v‖ ≤ M := by
  choose M hm hu using fun t ht => sep_local (hs t ht)
  obtain ⟨s,hcov⟩ := hk.elim_nhds_subcover' (fun t ht => {v | ∀ y, ‖F y v‖ ≤ M t ht}) hu
  let r (t : K) := M t t.2
  refine ⟨∑ t ∈ s, r t, sum_nonneg (fun t _ => hm t t.2),?_⟩
  intro v hv y
  obtain ⟨t,ht⟩ := Set.mem_iUnion.mp (hcov hv)
  obtain ⟨ht',hle⟩ := Set.mem_iUnion.mp ht
  exact (hle y).trans (single_le_sum (f := r) (fun t _ => hm t t.2) ht')

end Analytic

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
  (x : Instc d) (w : Word d x.t) (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m)
local notation "L₀" => (plan hd Q ε h)
local notation "H₀" => (D6.Sample L₀ p x)
local notation "A₀" => (D7.Cover L₀ p x)
local notation "θ₀" => (Fin x.t → Fin m)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "I₀" => (Fin (List.length C₀))
local notation "Γ₀" => (Comp hd Q ε h p x w)
local notation "W₀" => (Fibre.raw hd Q ε h p x w)
local notation "τ₀" => (D0.tolerance hd ε h)
local notation "χ₀" => (KBDTol.χ τ₀)
local notation "δ₀" => (δK hd ε h)
local notation "K₀" => (D6.Grid L₀ p x)
local notation "X₀" => (Hid3.HidIdx3.toV2 (D6.hidden x L₀ p))

lemma stripped_sep {t : ℂ} (ht : t ∈ InterpLog.tube (L₀).K.rv) (I : Part d x.t) :
    P8.Sep t (fun y v => ReplayScale.stripped L₀ p x w y I 1 1 v) := by
  obtain ⟨_,_,_,_,_,_,hProm,_,h1,h2,h3,h4,_⟩ := N2.K0_ok
  have he := P8.plan_effective hd Q ε h p x t ((P8.dom_tube hd Q ε h).2 ht)
  have hl : 1 ≤ (L₀).block.Lblk := le_trans (by decide : 1 ≤ 8) (le_max_left _ _)
  have hb : 2 ≤ (L₀).block.bblk := (ConcreteCA1.L.blocks_pos d (D0.small hd ε)).2
  have hr : P8.BM (fun y => D9.replay L₀ p x w y false I) :=
    P8.BM.of_fintype (fun s => D9.replay L₀ p x w
      ((s, (P8.basePoint L₀ p x).1.2), (P8.basePoint L₀ p x).2) false I)
      (show Measurable (fun y : Ω L₀ p x => y.1.1) from measurable_fst.fst)
  unfold ReplayScale.stripped
  refine (P8.Sep.const _).mul ((P8.Sep.left ((hr.mul (P8.cover L₀ p x w I)).mul
    (P8.bounded_emit L₀ p x w I))).mul (P8.Sep.listProd _ fun q => ?_))
  by_cases hq : q.1.term = .z4
  · unfold D8.row
    split
    · exact P8.Sep.const _
    simp only [if_pos hq]
    exact (P8.Sep.const _).mul
      (P8.deformation_sep L₀ p x (hProm 2) hd hl hb ⟨h1,h2,h3,h4⟩ he _)
  have hrow : (fun y => D8.row L₀ p x w y I.recd q) =
      (fun y (_ : ℂ) => D8.row L₀ p x w y I.recd q 0) := by
    funext y v
    simp only [D8.row,if_neg hq]
  rw [hrow]
  exact P8.Sep.left (u := t)
    (P7.Regularity.row_bound p x w hd Q ε h I.recd q 0)

theorem raw_uniform (i : I₀) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v ∈ InterpLog.tube (L₀).K.rv, ∀ η : H₀, ‖W₀ η a 1 1 v θ i‖ ≤ M := by
  let c := (C₀).get i
  let F (y : Ω L₀ p x) (v : ℂ) :=
    (c.map fun I => ReplayScale.stripped L₀ p x w y I 1 1 v).prod
  obtain ⟨B,hB,hF⟩ := sep_uniform (F := F) (compact_tube (L₀).K.rv)
    (fun _ ht => P8.Sep.listProd _ fun I => stripped_sep hd Q ε h p x w ht I)
  let R := ∑ ω, ‖(Hid2.z12Law K₀ X₀ ω : ℂ)‖ * B
  have hR : 0 ≤ R := sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) hB
  refine ⟨R * ‖Copies.scalar Q L₀ p x.P w θ c‖,by positivity,?_⟩
  intro v hv η
  unfold Fibre.raw
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  unfold core direct trialsAvg
  refine (norm_sum_le _ _).trans (sum_le_sum fun ω _ => ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  unfold privAvg
  exact (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall
    fun b => hF v hv (refresh K₀ X₀ η ω,a,b))).trans (by simp)


section Rate
variable {α ι : Type} {S : ℝ → α → Prop} {f g : α → ℝ}

/-- Linear control on the parameter domain S r for every r up to one. -/
def Rate (S : ℝ → α → Prop) (f : α → ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ∀ y, S r y → f y ≤ r * B

lemma Rate.add (hf : Rate S f) (hg : Rate S g) : Rate S (fun y => f y + g y) := by
  obtain ⟨A,hA,ha⟩ := hf
  obtain ⟨B,hB,hb⟩ := hg
  refine ⟨A+B,add_nonneg hA hB,fun r hr h1 y hy => ?_⟩
  rw [mul_add]
  exact add_le_add (ha r hr h1 y hy) (hb r hr h1 y hy)

lemma Rate.sum (s : Finset ι) (F : α → ι → ℝ)
    (hf : ∀ i ∈ s, Rate S (fun y => F y i)) : Rate S (fun y => ∑ i ∈ s, F y i) := by
  unfold Rate at hf
  choose B hB hb using hf
  refine ⟨∑ i : s, B i i.2,sum_nonneg fun _ _ => hB _ _,fun r hr h1 y hy => ?_⟩
  change (∑ i ∈ s, F y i) ≤ _
  rw [← sum_attach s, Finset.mul_sum]
  exact sum_le_sum (s := s.attach) fun i _ => hb i.val i.property r hr h1 y hy

lemma Rate.sel (hf : Rate S f) (P : Prop) [Decidable P] :
    Rate S (fun y => if P then f y else 0) := by
  obtain ⟨A,hA,ha⟩ := hf
  refine ⟨A,hA,fun r hr h1 y hy => ?_⟩
  split
  · exact ha r hr h1 y hy
  · exact mul_nonneg hr hA

lemma Rate.mul (hf : Rate S f) {b : ℝ} (hb : 0 ≤ b) :
    Rate S (fun y => f y * b) := by
  obtain ⟨A,hA,ha⟩ := hf
  refine ⟨A*b,mul_nonneg hA hb,fun r hr h1 y hy => ?_⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (ha r hr h1 y hy) hb

lemma Rate.logSq (hf : Rate S f) (hn : ∀ y, 0 ≤ f y) :
    Rate S (fun y => Real.log (1 + f y ^ 2)) := by
  obtain ⟨A,hA,ha⟩ := hf
  refine ⟨2*A,by positivity,fun r hr h1 y hy => ?_⟩
  have hlog := Budget.log_sq_add (x := 0) (hn y)
  norm_num at hlog
  linarith only [hlog,ha r hr h1 y hy]

end Rate

local notation "Y₀" => (U3 × ℂ × ℂ × H₀)

def domain (r : ℝ) (y : Y₀) : Prop :=
  (∀ j, ‖y.1 j‖ ≤ r) ∧ ‖y.2.1‖ ≤ Real.exp (L₀).K.ν ∧
    y.2.2.1 ∈ InterpLog.tube (L₀).K.rv
local notation "D₀" => (domain hd Q ε h p x)

private lemma mon_le_radius (k : A3) (hk : 0 < degTotal k) (u : U3)
    {r : ℝ} (hr : 0 ≤ r) (h1 : r ≤ 1) (hu : ∀ i, ‖u i‖ ≤ r) : ‖mon k u‖ ≤ r := by
  refine le_trans ?_ ((pow_le_pow_of_le_one hr h1 hk).trans_eq (pow_one _))
  unfold mon degTotal
  rw [norm_mul,norm_mul,norm_pow,norm_pow,norm_pow,pow_add,pow_add]
  gcongr <;> exact hu _

theorem raw_rate (hx : OK (L₀).K ε p x) (hw : x.P.live w) (i : I₀) (hi : (C₀).get i ≠ []) :
    Rate D₀ (fun y => ‖W₀ y.2.2.2 a y.1 y.2.1 y.2.2.1 θ i‖) := by
  let c := (C₀).get i
  obtain ⟨M,hM,hb⟩ := raw_uniform hd Q ε h p x w a θ i
  refine ⟨Real.exp (L₀).K.ν ^ D8.zGrade c * M,by positivity,?_⟩
  rintro r hr h1 ⟨u,z,v,η⟩ ⟨hu,hz,hv⟩
  have hm := mon_le_radius (D8.uGrade c) (comp_degree_pos hd Q ε h p x w hx hw i hi) u hr h1 hu
  change ‖W₀ η a u z v θ i‖ ≤ _
  have he : W₀ η a u z v θ i = mon (D8.uGrade c) u * z ^ D8.zGrade c * W₀ η a 1 1 v θ i := by
    unfold Fibre.raw
    rw [term_grade hd Q ε h p x η a w u z v i,mul_assoc]
  rw [he,norm_mul,norm_mul,norm_pow,← mul_assoc]
  exact mul_le_mul (mul_le_mul hm (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity) hr)
    (hb v hv η) (norm_nonneg _) (by positivity)

theorem bill_rate (hx : OK (L₀).K ε p x) (hw : x.P.live w) :
    Rate D₀ (fun y => Redraw.bill hd Q ε h p x y.1 y.2.1 y.2.2.1 w a θ y.2.2.2) := by
  have hc (γ : Γ₀) : Rate D₀ (fun y =>
      SitePayment.weight hd Q ε h p x w y.2.2.2 a y.1 y.2.1 y.2.2.1 θ 0 γ *
        altCore.cperm hd ε h ^ (sigC hd Q ε h p x w γ).card) := by
    simp only [SitePayment.weight,Pi.zero_apply,sum_const_zero,neg_zero,Real.exp_zero,one_mul,WCS]
    exact ((raw_rate hd Q ε h p x w a θ hx hw γ.1 γ.2.1).mul
      (Real.exp_pos _).le).mul (pow_nonneg (altCore.cperm_pos hd ε h).le _)
  unfold Redraw.bill
  refine Rate.add (Rate.add ?_ ?_) ?_
  · unfold Redraw.gasCap
    exact Rate.sum _ _ fun i hi => raw_rate hd Q ε h p x w a θ hx hw i (mem_filter.mp hi).2
  · unfold SitePayment.emptyLoad
    exact Rate.sum _ _ fun c _ => (hc c).sel _
  refine Rate.sum _ _ fun j _ => Rate.logSq ?_ (fun y => SitePayment.markedLoad_nonneg ..)
  unfold SitePayment.markedLoad
  exact Rate.sum _ _ fun c _ => Rate.sum _ _ fun _ _ => (hc c).sel _


/-- A single real constant controls the entire family of pointwise
tests at this finite instance. It does not depend on a lower bound
for any probability, nor on an order or an interpolation parameter. -/
def Controls (B : ℝ) : Prop :=
  ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ∀ u : U3, (∀ j, ‖u j‖ ≤ r) →
    ∀ z : ℂ, ‖z‖ ≤ Real.exp (L₀).K.ν → ∀ v ∈ InterpLog.tube (L₀).K.rv,
    ∀ b : Word d x.t, x.P.live b → ∀ (A : A₀) (t : θ₀) (η : H₀),
      Redraw.bill hd Q ε h p x u z v b A t η ≤ r * B

theorem control_exists (hx : OK (L₀).K ε p x) :
    ∃ B, 0 < B ∧ Controls hd Q ε h p x B := by
  let J := Word d x.t × A₀ × θ₀
  have H (j : J) : ∃ B : ℝ, 0 ≤ B ∧ (x.P.live j.1 →
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ∀ y : Y₀, D₀ r y →
      Redraw.bill hd Q ε h p x y.1 y.2.1 y.2.2.1 j.1 j.2.1 j.2.2 y.2.2.2 ≤ r * B) := by
    by_cases hl : x.P.live j.1
    · obtain ⟨B,hB,hb⟩ := bill_rate hd Q ε h p x j.1 j.2.1 j.2.2 hx hl
      exact ⟨B,hB,fun _ => hb⟩
    exact ⟨0,le_rfl,fun he => (hl he).elim⟩
  choose B hB hb using H
  refine ⟨(∑ j, B j) + 1,add_pos_of_nonneg_of_pos (sum_nonneg fun j _ => hB j) one_pos,?_⟩
  intro r hr h1 u hu z hz v hv b hl A t η
  exact (hb (b,A,t) hl r hr h1 (u,z,v,η) ⟨hu,hz,hv⟩).trans
    (mul_le_mul_of_nonneg_left ((single_le_sum (f := B) (fun j _ => hB j) (mem_univ _)).trans
      (le_add_of_nonneg_right zero_le_one)) hr)

local notation "f₀" => (euStatic hd Q ε h p x)

/-- A finite first-power test for the whole normalized system, including
the gas. No policy variation or forecast cap is required. -/
theorem core_of_control (hx : OK (L₀).K ε p x) (ht : (L₀).block.g < x.t)
    (hn : x.t < x.P.S.card) {B r : ℝ} (hc : Controls hd Q ε h p x B)
    (hr : 0 ≤ r) (h1 : r ≤ 1) (hc' : r * B ≤ χ₀)
    (u : U3) (hu : ∀ j, ‖u j‖ ≤ r) (z : ℂ) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν)
    (v : ℂ) (hv : v ∈ InterpLog.tube (L₀).K.rv) :
    NormCore hd Q ε h p x f₀ 0 u z v := by
  intro b hl hm y hy A t
  refine Redraw.norm_of_bill hd Q ε h p x u z v b A t y f₀ 0 hx ht hn hl hm hy ?_ ?_
  · have hs : 1 ≤ scoreEOf hd Q ε h p x f₀ b y A :=
      scoreB26_ge_one _ _ _ _ (fun b _ _ a => euStatic_nonneg hd Q ε h p x b a _)
        (obstacle_ge hd ε) b y A
    exact (hc r hr h1 u hu z hz v hv b hl A t y).trans
      (hc'.trans (le_mul_of_one_le_right (D0.tolerance_pos hd ε h).1.le hs))
  have hp : play hd Q ε h p x f₀ 0 (Score.view hd Q ε h p x y) A u z v = 0 := by
    funext l
    simp [play,Predict.guard]
  rw [hp,linear_null]

def CoreOn (r : ℝ) : Prop :=
  (L₀).block.g < x.t → x.t < x.P.S.card →
    ∀ u : U3, (∀ j, ‖u j‖ ≤ r) → ∀ z : ℂ, ‖z‖ ≤ Real.exp (L₀).K.ν →
    ∀ v ∈ InterpLog.tube (L₀).K.rv, NormCore hd Q ε h p x f₀ 0 u z v

private lemma choose_radius {ρ c B : ℝ} (hρ : 0 < ρ) (hc : 0 < c) (hB : 0 < B) :
    ∃ r : ℝ, 0 < r ∧ r ≤ ρ ∧ r ≤ 1 ∧ r * B ≤ c := by
  refine ⟨min ρ (min 1 (c / B)),lt_min hρ (lt_min one_pos (div_pos hc hB)),
    min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),?_⟩
  exact (le_div_iff₀ hB).mp ((min_le_right _ _).trans (min_le_right _ _))

theorem inner (hx : OK (L₀).K ε p x) :
    ∃ r : ℝ, 0 < r ∧ r ≤ (L₀).K.ρu ∧ CoreOn hd Q ε h p x r := by
  obtain ⟨B,hB,hc⟩ := control_exists hd Q ε h p x hx
  obtain ⟨r,hr,hrρ,h1,hsize⟩ := choose_radius (ρ := (L₀).K.ρu) (D0.tube_pos hd ε h)
    (D0.tolerance_pos hd ε h).1 hB
  exact ⟨r,hr,hrρ,fun ht hn => core_of_control hd Q ε h p x hx ht hn hc hr.le h1 hsize⟩

def Outside (r : ℝ) : Prop :=
  (L₀).block.g < x.t → x.t < x.P.S.card →
    (∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0) →
    ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (L₀).K.ρu) → (∃ j, r < ‖u j‖) →
    ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (L₀).K.ν →
    ∀ v ∈ InterpLog.tube (L₀).K.rv,
    ∃ f : Predict.Units hd Q ε h p x, Predict.Nonneg hd Q ε h p x f ∧
      Paid hd Q ε h p x f ∧ ∃ g, Redraw.LegalCore hd Q ε h p x u z v f g

theorem norm_of_outside (hx : OK (L₀).K ε p x) {r : ℝ}
    (hi : CoreOn hd Q ε h p x r) (ho : Outside hd Q ε h p x r) :
    NormCoreInterior hd Q ε h p x := by
  intro ht hn ha u hu hu' z hz hz' v hv
  by_cases hr : ∀ j, ‖u j‖ ≤ r
  · exact ⟨f₀,euStatic_nonneg hd Q ε h p x,euStatic_paid hd Q ε h p x (by omega),0,
      hi ht hn u hr z hz' v hv⟩
  push Not at hr
  obtain ⟨f,hf,hp,g,hg⟩ := ho ht hn ha u hu hu' hr z hz hz' v hv
  exact Redraw.extend_core hd Q ε h p x u z v f g hx ht hn hf hp hg

theorem norm_of_control (hx : OK (L₀).K ε p x) {B : ℝ}
    (hc : Controls hd Q ε h p x B) (h1 : (L₀).K.ρu ≤ 1) (hsize : (L₀).K.ρu * B ≤ χ₀) :
    NormCoreInterior hd Q ε h p x := by
  intro ht hn _ u _ hu z _ hz v hv
  exact ⟨f₀,euStatic_nonneg hd Q ε h p x,euStatic_paid hd Q ε h p x (by omega),0,
    core_of_control hd Q ε h p x hx ht hn hc (D0.tube_pos hd ε h).le h1 hsize u hu z hz v hv⟩

end CritFPTAS.CA1V2J.P16.P16K3.NormCX.Interior
end
