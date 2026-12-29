import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P16K3_Norm_cx_Entropy
import CritFPTAS.CA1V2_P16K3_Norm_cx_Cross

/-!
# One conditional estimate for the signed normalized interior

The signed optional sum can be kept intact until the deletion step. At each
order we minimize the required joint bill over the *same* site prices for
the two loads. The minimum is attained. This avoids separately estimating
a raw squared load, or charging the entire optional bill on words where
the required bill is small.

The score and guard come from one entropy estimate. The estimate is on
the conditional spin pair law and allows a different deletion, order, and
sample for each spin pair. No revised tube or shifted-rate projection is
used in this reduction.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.NormCX.Signed
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K P16K2 P16K2S
open Classical altAgy altAgy.W2 P16K.P3acx Stop
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (u : U3) (z v : ℂ)

local notation "L₀" => (plan hd Q ε h)
local notation "K₀" => (D6.Grid L₀ p x)
local notation "X₀" => (D6.hidden x L₀ p)
local notation "V₀" => (Score.View hd Q ε h p x)
local notation "H₀" => (D6.Sample L₀ p x)
local notation "A₀" => (D7.Cover L₀ p x)
local notation "W₀" => (Word d x.t)
local notation "T₀" => (Fin (x.t+1))
local notation "q₀" => (Score.view hd Q ε h p x)
local notation "B₀" => (Real.log (D0.base0 hd ε h))
local notation "χ₀" => (KBDTol.χ (D0.tolerance hd ε h))
local notation "ξ₀" => (KBDTol.ξ (D0.tolerance hd ε h))
local notation "δ₀" => (δK hd ε h)
local notation "O₀" => (fun b => D0.obstacle hd ε * (1 + SCB26.rObs (Instc.P x) (Instc.t x) b))

variable (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
  (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m)
local notation "Z₀" => (optionalS hd Q ε h p x w η a u z v θ)
local notation "E₀" => (SitePayment.emptyLoad hd Q ε h p x w η a u z v θ)
local notation "M₀" => (SitePayment.markedLoad hd Q ε h p x w η a u z v θ)

def cost (H : T₀ → ℝ) : ℝ :=
  (∑ i, H i) + E₀ H + (∑ j, Real.log (1 + M₀ H j ^ 2)) / 2

local notation "C₀" => (cost hd Q ε h p x u z v w η a θ)

private lemma log_sq_cont {X : Type} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) :
    Continuous (fun x => Real.log (1 + f x ^ 2)) := by
  have ha : Continuous (fun x => 1 + f x ^ 2) :=
    (continuous_const (y := (1 : ℝ))).add (hf.pow 2)
  exact ha.log (fun x => (add_pos_of_pos_of_nonneg one_pos (sq_nonneg (f x))).ne')

lemma cost_cont : Continuous C₀ := by
  have hw (c : Comp hd Q ε h p x w) :
      Continuous (fun H => SitePayment.weight hd Q ε h p x w η a u z v θ H c) := by
    unfold SitePayment.weight
    fun_prop
  have he : Continuous E₀ := by
    unfold SitePayment.emptyLoad
    apply continuous_finsetSum
    intro c _
    split
    · exact (hw c).mul continuous_const
    exact continuous_const
  have hm (j : Fin x.t) : Continuous (fun H => M₀ H j) := by
    unfold SitePayment.markedLoad
    apply continuous_finsetSum
    intro c _
    apply continuous_finsetSum
    intro s _
    split
    · exact (hw c).mul continuous_const
    exact continuous_const
  unfold cost
  have hs : Continuous (fun H : T₀ → ℝ => ∑ i, H i) :=
    continuous_finsetSum _ fun i _ => continuous_apply i
  have hl : Continuous (fun H => ∑ j, Real.log (1 + M₀ H j ^ 2)) := by
    apply continuous_finsetSum
    intro j _
    exact log_sq_cont (hm j)
  exact (hs.add he).add (hl.div_const (2 : ℝ))

lemma cost_ge (H : T₀ → ℝ) : (∑ i, H i) ≤ C₀ H :=
  le_add_of_le_of_nonneg (le_add_of_nonneg_right (SitePayment.emptyLoad_nonneg ..))
    (div_nonneg (sum_nonneg fun j _ => Real.log_nonneg
      (le_add_of_nonneg_right (sq_nonneg _))) (by norm_num))

/-- A minimizer exists even with zero weights and coincident marks. -/
theorem minimum :
    ∃ H, (∀ i, 0 ≤ H i) ∧ ∀ K, (∀ i, 0 ≤ K i) → C₀ H ≤ C₀ K := by
  have hp : 0 ≤ C₀ 0 := by simpa using cost_ge hd Q ε h p x u z v w η a θ 0
  have h0 : (0 : T₀ → ℝ) ∈ Set.Icc 0 (fun _ => C₀ 0) := ⟨le_rfl, fun _ => hp⟩
  obtain ⟨H,hH,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨_,h0⟩
    (cost_cont hd Q ε h p x u z v w η a θ).continuousOn
  refine ⟨H,hH.1,fun K hK => ?_⟩
  rcases le_total (C₀ 0) (C₀ K) with he | he
  · exact (hmin h0).trans he
  exact hmin ⟨hK,fun i => (single_le_sum (fun j _ => hK j) (mem_univ i)).trans
    ((cost_ge hd Q ε h p x u z v w η a θ K).trans he)⟩

def optimum := sInf {t : ℝ | ∃ H, (∀ i, 0 ≤ H i) ∧ C₀ H = t}
local notation "N₀" => (optimum hd Q ε h p x u z v w η a θ)

theorem optimal : ∃ H, (∀ i, 0 ≤ H i) ∧ C₀ H = N₀ ∧ ∀ K, (∀ i, 0 ≤ K i) → N₀ ≤ C₀ K := by
  obtain ⟨H,hH,hmin⟩ := minimum hd Q ε h p x u z v w η a θ
  have he : C₀ H = N₀ := by
    symm
    apply IsLeast.csInf_eq
    exact ⟨⟨H,hH,rfl⟩,by rintro _ ⟨K,hK,rfl⟩; exact hmin K hK⟩
  exact ⟨H,hH,he,he ▸ hmin⟩

variable (r : Predict.Input hd Q ε h p x)

/-- The requested unit price of one nonzero deleted sum. -/
def request (Y : Finset (Site' x)) : ℝ :=
  (Real.log ‖Z₀ (univ \ Y)‖ - δ₀ * Y.card + N₀ -
    linear (r (q₀ η) a u z v) w - B₀) / χ₀ - O₀ w

/-- A request for the guard can use any good continuation, including a
bare run with no full witness. The other request is only on a live word. -/
def menu : Entropy.Requests hd Q ε h p x := fun b A q =>
  {t | t = 0 ∨
    (Good x b ∧ t = variation (r q A u z v) b / ξ₀ - O₀ b) ∨
    (x.P.live b ∧ maskBare x.P x.n x.T b ≠ 0 ∧
      ∃ y : H₀, y.1 ∈ indepSets x.P.G x.P.S ∧ legal hd Q ε h p x q ∧ q₀ y = q ∧
        ∃ k Y, optionalS hd Q ε h p x b y A u z v k (univ \ Y) ≠ 0 ∧
          t = request hd Q ε h p x u z v b y A k r Y)}

local notation "D₀" => (menu hd Q ε h p x u z v r)
local notation "g₀" => (Entropy.score hd Q ε h p x D₀)

lemma zero_mem (b : W₀) (A : A₀) (q : V₀) : 0 ∈ D₀ b A q := Or.inl rfl

variable (htest : Entropy.Budget hd Q ε h p x (menu hd Q ε h p x u z v r))
include htest in
lemma play_eq (hw : x.P.live w) (hm : maskBare x.P x.n x.T w ≠ 0)
    (hy : η.1 ∈ indepSets x.P.G x.P.S) (hl : legal hd Q ε h p x (q₀ η)) :
    linear (play hd Q ε h p x g₀ r (q₀ η) a u z v) w = linear (r (q₀ η) a u z v) w := by
  refine P16K.P3.linear_play_eq hd Q ε h p x g₀ r _ a u z v ?_ w
    ⟨x.P.sdl_bareLive_of_live w hw,hm⟩
  intro b hb
  have hs := Entropy.covers hd Q ε h p x D₀ (zero_mem hd Q ε h p x u z v r)
    htest b hb.1 η hy hl a (r := variation (r (q₀ η) a u z v) b / ξ₀ - O₀ b)
      (Or.inr (Or.inl ⟨hb,rfl⟩))
  unfold allowance
  rw [sub_le_iff_le_add,div_le_iff₀ (D0.tolerance_pos hd ε h).2.2.2.1,mul_comm] at hs
  exact hs

local notation "ℓ₀" => (linear (r (q₀ η) a u z v) w)
local notation "S₀" => (scoreEOf hd Q ε h p x g₀ w η a)

include htest in
theorem deleted (hw : x.P.live w) (hm : maskBare x.P x.n x.T w ≠ 0)
    (hy : η.1 ∈ indepSets x.P.G x.P.S) (hl : legal hd Q ε h p x (q₀ η))
    (Y : Finset (Site' x)) :
    ‖Z₀ (univ \ Y)‖ ≤ Real.exp (ℓ₀ + χ₀ * S₀ + B₀ - N₀) * Real.exp (δ₀ * Y.card) := by
  by_cases hz : Z₀ (univ \ Y) = 0
  · rw [hz,norm_zero]; positivity
  have hs := Entropy.covers hd Q ε h p x D₀ (zero_mem hd Q ε h p x u z v r)
    htest w (x.P.sdl_bareLive_of_live w hw) η hy hl a
    (r := request hd Q ε h p x u z v w η a θ r Y)
    (Or.inr (Or.inr ⟨hw,hm,η,hy,hl,rfl,θ,Y,hz,rfl⟩))
  rw [request,sub_le_iff_le_add,div_le_iff₀ (D0.tolerance_pos hd ε h).1,mul_comm] at hs
  rw [← Real.exp_add,← Real.log_le_iff_le_exp (norm_pos_iff.mpr hz)]
  change _ ≤ ℓ₀ + χ₀ * (g₀ w a (q₀ η) + O₀ w) + B₀ - N₀ + _
  linarith only [hs]

include htest in
theorem point (hx : OK (L₀).K ε p x) (ht : (L₀).block.g < x.t)
    (hn : x.t < x.P.S.card) (hw : x.P.live w) (hm : maskBare x.P x.n x.T w ≠ 0)
    (hy : η.1 ∈ indepSets x.P.G x.P.S) (hl : legal hd Q ε h p x (q₀ η)) :
    NormAt hd Q ε h p x g₀ r u z v w η a θ := by
  obtain ⟨H,hH,he,_⟩ := optimal hd Q ε h p x u z v w η a θ
  let S := SitePayment.system hd Q ε h p x w η a u z v θ H hH hx ht hn hw hm hy
  refine ⟨Site' x,inferInstance,inferInstance,Z₀,SitePayment.scaled hd Q ε h p x w η a u z v θ H,
    δ₀,(ℓ₀ + χ₀ * S₀ + B₀ - N₀) + ∑ i, H i,S,
    signed_of_delete hd Q ε h p x u z v w η a θ hx hw
      (deleted hd Q ε h p x u z v w η a θ r htest hw hm hy hl) H,?_⟩
  rw [play_eq hd Q ε h p x u z v w η a r htest hw hm hy hl]
  change 2 * (ℓ₀ + χ₀ * S₀ + B₀ - N₀ + (∑ i, H i) + E₀ H) +
    (∑ j, Real.log (1 + M₀ H j ^ 2)) ≤ 2 * (ℓ₀ + χ₀ * S₀ + B₀)
  unfold cost at he
  linarith only [he]

include htest in
theorem core (hx : OK (L₀).K ε p x) (ht : (L₀).block.g < x.t)
    (hn : x.t < x.P.S.card) :
    ∃ f : Predict.Units hd Q ε h p x, Predict.Nonneg hd Q ε h p x f ∧ Paid hd Q ε h p x f ∧
      ∃ s, NormCore hd Q ε h p x f s u z v := by
  have h0 := zero_mem hd Q ε h p x u z v r
  refine Redraw.extend_core hd Q ε h p x u z v g₀ r hx ht hn
    (Entropy.score_nn hd Q ε h p x D₀ h0) (Entropy.paid hd Q ε h p x D₀ h0 htest) ?_
  intro b hb hm y hy hl A k
  exact point hd Q ε h p x u z v b y A k r htest hx ht hn hb hm hy hl

def Endpoint : Prop :=
  (L₀).block.g < x.t → x.t < x.P.S.card →
  (∃ w : W₀, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0) →
  ∀ u : U3, u ≠ 0 → (∀ i, ‖u i‖ ≤ (L₀).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (L₀).K.ν →
  ∀ v ∈ InterpLog.tube (L₀).K.rv, ∃ r,
    Entropy.Budget hd Q ε h p x (menu hd Q ε h p x u z v r)

theorem norm_of_endpoint (hx : OK (L₀).K ε p x)
    (he : Endpoint hd Q ε h p x) : NormCoreInterior hd Q ε h p x := by
  intro ht hn hw u hu hu' z hz hz' v hv
  obtain ⟨r,hr⟩ := he ht hn hw u hu hu' z hz hz' v hv
  exact core hd Q ε h p x u z v r hr hx ht hn

/-- Sufficient test for the conditional estimate. It uses a common score
for all continuations. Both hypotheses are required only on actual views. -/
theorem budget_of_prices (f : Predict.Units hd Q ε h p x)
    (hf : Predict.Nonneg hd Q ε h p x f) (hp : Paid hd Q ε h p x f)
    (hvar : ∀ b, Good x b → ∀ y : H₀, ∀ A : A₀,
      variation (r (q₀ y) A u z v) b ≤ allowance hd Q ε h p x f (q₀ y) A b)
    (hcost : ∀ b, x.P.live b → maskBare x.P x.n x.T b ≠ 0 →
      ∀ y : H₀, y.1 ∈ indepSets x.P.G x.P.S → legal hd Q ε h p x (q₀ y) →
      ∀ A k Y, optionalS hd Q ε h p x b y A u z v k (univ \ Y) ≠ 0 →
        Real.log ‖optionalS hd Q ε h p x b y A u z v k (univ \ Y)‖ - δ₀ * Y.card +
          optimum hd Q ε h p x u z v b y A k ≤
            linear (r (q₀ y) A u z v) b + χ₀ * scoreEOf hd Q ε h p x f b y A + B₀) :
    Entropy.Budget hd Q ε h p x D₀ := by
  refine (Entropy.budget_iff hd Q ε h p x D₀ (zero_mem hd Q ε h p x u z v r)).mpr
    ⟨f,hf,hp,?_⟩
  intro b hb τ A s _ t ht
  rcases ht with rfl | ⟨hg,rfl⟩ | ⟨hw,hm,y,hy,hl,he,k,Y,hY,rfl⟩
  · exact hf _ _ _
  · rw [sub_le_iff_le_add,div_le_iff₀ (D0.tolerance_pos hd ε h).2.2.2.1,mul_comm]
    exact hvar b hg (s.1,s.2,τ) A
  rw [← he] at hl ⊢
  have hh := hcost b hw hm y hy hl A k Y hY
  rw [request,sub_le_iff_le_add,div_le_iff₀ (D0.tolerance_pos hd ε h).1,mul_comm _ χ₀]
  change _ ≤ χ₀ * scoreEOf hd Q ε h p x f b y A
  linarith only [hh]

theorem cost_le_bill (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (Y : Finset (Site' x)) (hY : Z₀ (univ \ Y) ≠ 0) :
    Real.log ‖Z₀ (univ \ Y)‖ - δ₀ * Y.card + N₀ ≤
      Redraw.bill hd Q ε h p x u z v w a θ η := by
  have hz := Redraw.delete hd Q ε h p x u z v w a θ η hx hw Y
  rw [← Real.exp_add,← Real.log_le_iff_le_exp (norm_pos_iff.mpr hY)] at hz
  obtain ⟨_,_,_,he⟩ := optimal hd Q ε h p x u z v w η a θ
  have hc := he 0 (fun _ => le_rfl)
  simp only [cost, Pi.zero_apply, sum_const_zero, zero_add] at hc
  have hm : 0 ≤ ∑ j, Real.log (1 + M₀ 0 j ^ 2) :=
    sum_nonneg fun j _ => Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _))
  unfold Redraw.bill
  linarith only [hz,hm,hc]

/-- The entropy condition holds on a whole neighbourhood of both axes,
uniformly in the order, sample, and cover, for each fixed instance. -/
theorem inner (hx : OK (L₀).K ε p x) (ht : 1 ≤ x.t) :
    ∃ R : ℝ, 0 < R ∧ ∀ u : U3, (∀ j, ‖u j‖ ≤ (L₀).K.ρu) →
      ∀ z : ℂ, ‖z‖ ≤ Real.exp (L₀).K.ν → ‖u‖ * ‖z‖ ≤ R →
      ∀ v ∈ InterpLog.tube (L₀).K.rv,
        Entropy.Budget hd Q ε h p x (menu hd Q ε h p x u z v 0) := by
  obtain ⟨B,hB,hc⟩ := Interior.Cross.control_exists hd Q ε h p x hx
  let R := min 1 (χ₀ / B)
  have hr : 0 < R := lt_min one_pos (div_pos (D0.tolerance_pos hd ε h).1 hB)
  have hr' : R * B ≤ χ₀ := (le_div_iff₀ hB).mp (min_le_right _ _)
  have hstat (b : W₀) (y : H₀) (A : A₀) : 1 ≤ scoreEOf hd Q ε h p x
      (euStatic hd Q ε h p x) b y A :=
    scoreB26_ge_one _ _ _ _ (fun w _ _ a => euStatic_nonneg hd Q ε h p x w a _)
      (obstacle_ge hd ε) b y A
  refine ⟨R,hr,?_⟩
  intro u hu z hz hprod v hv
  refine budget_of_prices hd Q ε h p x u z v 0 _
    (euStatic_nonneg hd Q ε h p x) (euStatic_paid hd Q ε h p x ht) ?_ ?_
  · intro b _ y A
    simp only [Pi.zero_apply, variation, norm_zero, sum_const_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact mul_nonneg (D0.tolerance_pos hd ε h).2.2.2.1.le (zero_le_one.trans (hstat b y A))
  intro b hb _ y _ _ A k Y hY
  simp only [Pi.zero_apply, linear_null, zero_add]
  exact (cost_le_bill hd Q ε h p x u z v b y A k hx hb Y hY).trans
    ((hc R hr.le (min_le_left _ _) u hu z hz hprod v hv b hb A k y).trans
      (hr'.trans (le_add_of_le_of_nonneg (le_mul_of_one_le_right
        (D0.tolerance_pos hd ε h).1.le (hstat b y A)) (Real.log_nonneg (D0.base0_ge hd ε h)))))

end CritFPTAS.CA1V2J.P16.P16K3.NormCX.Signed
end
