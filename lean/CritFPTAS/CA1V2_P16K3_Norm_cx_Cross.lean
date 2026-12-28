import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P16K3_Norm_cx_Keys

/-!
# Interior control near both coordinate axes

Every nonempty accepted placement contributes at least one factor of
the input and at least one power of the cost marker. The same constants
control all samples, including status tables of zero measure.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.NormCX.Interior.Cross
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K P16K2 P16K2S
open Classical altAgy altAgy.W2 P16K.P3acx D7 Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096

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


theorem cost_pos (hx : OK (L₀).K ε p x) (hw : x.P.live w) (i : I₀) (hi : (C₀).get i ≠ []) :
    0 < D8.zGrade ((C₀).get i) := by
  have hm := missing_proof hd Q ε h p x hx
  have hp := paid_proof hd Q ε h p x hx hm (origin_proof hd Q ε h p x hx)
    (walls_proof hd Q ε h p x hx)
  have hb : (x.P.bareRun w).isSome := by
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hw
    obtain ⟨s,hs,_⟩ := x.P.live_bare w v hv
    exact Option.isSome_iff_exists.mpr ⟨s,hs⟩
  have hc : (C₀).get i ∈ C₀ := List.get_mem _ _
  revert hi hc
  generalize (C₀).get i = c
  cases c with
  | nil => exact fun hn => False.elim (hn rfl)
  | cons I l =>
    intro _ hc
    have hI := (hp I ((hm w hb).2 _ hc I (List.mem_cons_self ..))).1
    simp only [D8.zGrade,List.map_cons,List.sum_cons]
    exact Nat.add_pos_left hI _

private lemma power {t R : ℝ} (ht : 0 ≤ t) (hR : t ≤ R) {n : ℕ} (hn : 0 < n) :
    t ^ n ≤ t * R ^ (n-1) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht hR n) ht

local notation "Y₀" => (U3 × ℂ × ℂ × H₀)

def domain (r : ℝ) (y : Y₀) : Prop :=
  (∀ j, ‖y.1 j‖ ≤ (L₀).K.ρu) ∧ ‖y.2.1‖ ≤ Real.exp (L₀).K.ν ∧
    ‖y.1‖ * ‖y.2.1‖ ≤ r ∧ y.2.2.1 ∈ InterpLog.tube (L₀).K.rv
local notation "D₀" => (domain hd Q ε h p x)

private lemma mon_bound (k : A3) (hk : 0 < degTotal k) (u : U3) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hu : ∀ i, ‖u i‖ ≤ ρ) : ‖mon k u‖ ≤ ‖u‖ * ρ ^ (degTotal k - 1) := by
  refine le_trans ?_ (power (norm_nonneg u) ((pi_norm_le_iff_of_nonneg hρ).mpr hu) hk)
  unfold mon degTotal
  rw [norm_mul,norm_mul,norm_pow,norm_pow,norm_pow,pow_add,pow_add]
  gcongr <;> exact norm_le_pi_norm _ _

theorem raw_rate (hx : OK (L₀).K ε p x) (hw : x.P.live w) (i : I₀) (hi : (C₀).get i ≠ []) :
    Rate D₀ (fun y => ‖W₀ y.2.2.2 a y.1 y.2.1 y.2.2.1 θ i‖) := by
  let c := (C₀).get i
  let U := (L₀).K.ρu ^ (degTotal (D8.uGrade c) - 1)
  let Z := Real.exp (L₀).K.ν ^ (D8.zGrade c - 1)
  have hρ : 0 ≤ (L₀).K.ρu := (D0.tube_pos hd ε h).le
  have hU : 0 ≤ U := pow_nonneg hρ _
  have hZ : 0 ≤ Z := pow_nonneg (Real.exp_pos _).le _
  obtain ⟨M,hM,hb⟩ := raw_uniform hd Q ε h p x w a θ i
  refine ⟨U * Z * M,mul_nonneg (mul_nonneg hU hZ) hM,?_⟩
  rintro r hr _ ⟨u,z,v,η⟩ ⟨hu,hz,hrz,hv⟩
  have hm : ‖mon (D8.uGrade c) u‖ ≤ ‖u‖ * U :=
    mon_bound _ (comp_degree_pos hd Q ε h p x w hx hw i hi) u hρ hu
  have hz' : ‖z‖ ^ D8.zGrade c ≤ ‖z‖ * Z :=
    power (norm_nonneg z) hz (cost_pos hd Q ε h p x w hx hw i hi)
  change ‖W₀ η a u z v θ i‖ ≤ _
  have he : W₀ η a u z v θ i = mon (D8.uGrade c) u * z ^ D8.zGrade c * W₀ η a 1 1 v θ i := by
    unfold Fibre.raw
    rw [term_grade hd Q ε h p x η a w u z v i,mul_assoc]
  rw [he,norm_mul,norm_mul,norm_pow,← mul_assoc]
  refine mul_le_mul ?_ (hb v hv η) (norm_nonneg _) (mul_nonneg hr (mul_nonneg hU hZ))
  refine (mul_le_mul hm hz' (pow_nonneg (norm_nonneg z) _) (mul_nonneg (norm_nonneg u) hU)).trans ?_
  rw [mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_right hrz (mul_nonneg hU hZ)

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
  ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ∀ u : U3, (∀ j, ‖u j‖ ≤ (L₀).K.ρu) →
    ∀ z : ℂ, ‖z‖ ≤ Real.exp (L₀).K.ν → ‖u‖ * ‖z‖ ≤ r → ∀ v ∈ InterpLog.tube (L₀).K.rv,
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
  intro r hr h1 u hu z hz hrz v hv b hl A t η
  exact (hb (b,A,t) hl r hr h1 (u,z,v,η) ⟨hu,hz,hrz,hv⟩).trans
    (mul_le_mul_of_nonneg_left ((single_le_sum (f := B) (fun j _ => hB j) (mem_univ _)).trans
      (le_add_of_nonneg_right zero_le_one)) hr)

local notation "f₀" => (euStatic hd Q ε h p x)

/-- A finite first-power test for the whole normalized system, including
the gas. No policy variation or forecast cap is required. -/
theorem core_of_control (hx : OK (L₀).K ε p x) (ht : (L₀).block.g < x.t)
    (hn : x.t < x.P.S.card) {B r : ℝ} (hc : Controls hd Q ε h p x B)
    (hr : 0 ≤ r) (h1 : r ≤ 1) (hc' : r * B ≤ χ₀)
    (u : U3) (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) (z : ℂ) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν)
    (hrz : ‖u‖ * ‖z‖ ≤ r) (v : ℂ) (hv : v ∈ InterpLog.tube (L₀).K.rv) :
    NormCore hd Q ε h p x f₀ 0 u z v := by
  intro b hl hm y hy A t
  refine Redraw.norm_of_bill hd Q ε h p x u z v b A t y f₀ 0 hx ht hn hl hm hy ?_ ?_
  · have hs : 1 ≤ scoreEOf hd Q ε h p x f₀ b y A :=
      scoreB26_ge_one _ _ _ _ (fun b _ _ a => euStatic_nonneg hd Q ε h p x b a _)
        (obstacle_ge hd ε) b y A
    exact (hc r hr h1 u hu z hz hrz v hv b hl A t y).trans
      (hc'.trans (le_mul_of_one_le_right (D0.tolerance_pos hd ε h).1.le hs))
  have hp : play hd Q ε h p x f₀ 0 (Score.view hd Q ε h p x y) A u z v = 0 := by
    funext l
    simp [play,Predict.guard]
  rw [hp,linear_null]

def CoreOn (r : ℝ) : Prop :=
  (L₀).block.g < x.t → x.t < x.P.S.card →
    ∀ u : U3, (∀ j, ‖u j‖ ≤ (L₀).K.ρu) → ∀ z : ℂ, ‖z‖ ≤ Real.exp (L₀).K.ν → ‖u‖ * ‖z‖ ≤ r →
    ∀ v ∈ InterpLog.tube (L₀).K.rv, NormCore hd Q ε h p x f₀ 0 u z v


theorem inner (hx : OK (L₀).K ε p x) :
    ∃ r : ℝ, 0 < r ∧ CoreOn hd Q ε h p x r := by
  obtain ⟨B,hB,hc⟩ := control_exists hd Q ε h p x hx
  let r := min 1 (χ₀/B)
  have hr : 0 < r := lt_min one_pos (div_pos (D0.tolerance_pos hd ε h).1 hB)
  exact ⟨r,hr,fun ht hn => core_of_control hd Q ε h p x hx ht hn hc hr.le
    (min_le_left _ _) ((le_div_iff₀ hB).mp (min_le_right _ _))⟩

def Outside (r : ℝ) : Prop :=
  (L₀).block.g < x.t → x.t < x.P.S.card →
    (∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0) →
    ∀ u : U3, (∀ j, ‖u j‖ ≤ (L₀).K.ρu) →
    ∀ z : ℂ, ‖z‖ ≤ Real.exp (L₀).K.ν → r < ‖u‖ * ‖z‖ →
    ∀ v ∈ InterpLog.tube (L₀).K.rv,
    ∃ f : Predict.Units hd Q ε h p x, Predict.Nonneg hd Q ε h p x f ∧
      Paid hd Q ε h p x f ∧ ∃ g, Redraw.LegalCore hd Q ε h p x u z v f g

theorem norm_of_outside (hx : OK (L₀).K ε p x)
    (ho : ∀ r, 0 < r → CoreOn hd Q ε h p x r → Outside hd Q ε h p x r) :
    NormCoreInterior hd Q ε h p x := by
  obtain ⟨r,hr,hi⟩ := inner hd Q ε h p x hx
  intro ht hn ha u _ hu z _ hz v hv
  rcases le_or_gt (‖u‖ * ‖z‖) r with hle|hgt
  · exact ⟨f₀,euStatic_nonneg hd Q ε h p x,euStatic_paid hd Q ε h p x (by omega),0,
      hi ht hn u hu z hz hle v hv⟩
  obtain ⟨f,hf,hp,g,hg⟩ := ho r hr hi ht hn ha u hu z hz hgt v hv
  exact Redraw.extend_core hd Q ε h p x u z v f g hx ht hn hf hp hg

end CritFPTAS.CA1V2J.P16.P16K3.NormCX.Interior.Cross
end
