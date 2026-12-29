import CritFPTAS.CA1V2_P16_Point

/-!
# P16. Live-path restriction

The predictable bound still uses every masked bare success, including
the slots leading to failure. The signed fibre inequality is needed
only on live paths where the addresses of readers are distinct.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Witness
set_option maxHeartbeats 950000
set_option maxRecDepth 4096
variable {d m : ℕ}

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "K₀" => (D6.Grid L₀ p x)
local notation "X₀" => (D6.hidden x L₀ p)
local notation "H₀" => (D6.Sample L₀ p x)
local notation "A₀" => (D7.Cover L₀ p x)
local notation "a₀" => (coverWt L₀ p x)
local notation "U₀" => (D0.u7 hd ε h)
local notation "τ₀" => (D0.tolerance hd ε h)
local notation "g₀" => (D0.layout hd ε)
local notation "B₀" => (D0.base0 hd ε h)
local notation "C₀" => (D0.obstacle hd ε)


variable (D : Data hd Q ε h p x)
local notation "Φ₀" => (carrier hd Q ε h p x D)
local notation "E₀" => (scoreB26 K₀ x.P X₀ D.eu C₀)

open Classical in
def onLive : PhiB25Data x.P Q x.Dr p.rb p.bexp x.n x.t x.T where
  Hid0 := H₀
  μ0 := D7.sampleLaw L₀ p x
  probH0 := D7.sampleLaw_prob L₀ p x hd (grid_ok hd Q ε h p x)
  A20 := A₀
  a20Law := a₀
  a20_nonneg := fun _ => measureReal_nonneg
  a20_sum := cover_sum L₀ p x (grid_ok hd Q ε h p x)
  Phi := fun w ρ u z v => if x.P.live w then (Φ₀).Phi w ρ u z v else 0
  Zdirect := fun w ρ η a u z v => if x.P.live w then (Φ₀).Zdirect w ρ η a u z v else 0
  phi_eq := by
    intro w ρ u z v
    by_cases hw : x.P.live w
    · simp only [if_pos hw]
      exact (Φ₀).phi_eq w ρ u z v
    simp [hw]
  Zdirect_int := by
    intro w ρ u z v
    by_cases hw : x.P.live w
    · simp only [if_pos hw]
      exact (Φ₀).Zdirect_int w ρ u z v
    simp [hw]
  score := E₀
  score_ge_one := (Φ₀).score_ge_one
  lpred := D.lp
  b29_int := D.exp_int

local notation "Ψ₀" => (onLive hd Q ε h p x D)
local notation "M₀" => (make hd Q ε h p x)
local notation "cmp₀" => (comparison hd Q ε h p x)

def LiveCharge (u : U3) (z v : ℂ) : Prop :=
  ∀ (w : Word d x.t) (η : H₀) (a : A₀),
    (x.P.bareRun w).isSome → maskBare x.P x.n x.T w ≠ 0 →
    variation (D.lp η a u z v) w ≤ (τ₀).ξ * E₀ w η a ∧
    (x.P.live w → ∀ θ s, Copies.charge hd Q ε h p x w η a u z v θ s ≤
      2 * Real.exp (2 * linear (D.lp η a u z v) w + 2 * (τ₀).χ * E₀ w η a))

theorem point_live (u : U3) (z v : ℂ) (hc : LiveCharge hd Q ε h p x D u z v) :
    B25PointHyps x.P Q x.Dr p.rb p.bexp x.n x.t x.T Ψ₀ u z v (g₀).g
      (D0.padding hd ε) (cPiB25 d) B₀ (τ₀).ρ (τ₀).χ (τ₀).χ' (τ₀).ξ := by
  classical
  constructor
  · exact fun η a w hb hm => b28_of_variation _ _ (hc w η a hb hm).1
  intro w η a hb hm
  have hdec : ∃ b : Sig (permBare x.P w) → ℂ,
      (∀ ρ, (Ψ₀).Zdirect w ρ η a u z v =
        ∑ s, (wt (permBare x.P w) B₀ (τ₀).ρ s : ℂ) * b s) ∧
      ∀ s, ‖b s‖^2 ≤ 2 * Real.exp
        (2 * linear (D.lp η a u z v) w + 2 * (τ₀).χ * E₀ w η a) := by
    by_cases hw : x.P.live w
    · obtain ⟨θ,b,he,hb'⟩ := Copies.decompose hd Q ε h p x w η a u z v
      refine ⟨b,fun ρ => ?_,fun s => (hb' s).trans ((hc w η a hb hm).2 hw θ s)⟩
      simp only [onLive,if_pos hw]
      exact he
    · refine ⟨fun _ => 0,fun _ => by simp [onLive,hw],fun s => ?_⟩
      simp only [norm_zero,zero_pow (by decide : 2 ≠ 0)]
      positivity
  obtain ⟨b,he,hb'⟩ := hdec
  have hE := scoreB26_ge_one K₀ x.P X₀ D.eu D.nonneg (obstacle_ge hd ε) w η a
  have hπ : ((permBare x.P w).card : ℝ) ≤ cPiB25 d * E₀ w η a :=
    (target_pi_count_rObs (by omega : 1 ≤ d) x.P w hb).2.2 _
      (scoreB26_ge _ _ _ _ D.nonneg (obstacle_ge hd ε) w η a)
  have hχ : 0 < (τ₀).χ' := (D0.kbdSpec hd ε h).2.2.1
  have hχ' : (τ₀).χ' ≤ 1/2 := (D0.kbdSpec hd ε h).2.2.2.1
  have hr := (D0.tolerance_pos hd ε h).2.2.2.2.1
  have hB := zero_lt_one.trans_le (D0.base0_ge hd ε h)
  have hw : 1 ≤ D0.padding hd ε := by unfold D0.padding; omega
  let P := permBare x.P w
  let k := fun s : Sig P => s.val.card
  refine ⟨E₀ w η a,Sig P,inferInstance,fun s => contracted d m x.t (b s),
    wt P B₀ (τ₀).ρ,k,k,fun _ => 0,zero_le_one.trans hE,le_rfl,hπ,
    fun s => (price P hB hr s).le,?_,fun s => edge _,?_,?_,?_,strat _ _ _ hw hB.le hr.le⟩
  · intro ρ
    exact (he ρ).trans (sum_congr rfl fun s _ => congrArg (_ * ·) (Witness.eval _ ρ).symm)
  · exact fun s => p4 Q w (b s) (hb' s)
  · exact fun s => ⟨ties (b s) (half_pos hχ) (by linarith only [hχ']) hE,
      mul_nonneg (by positivity) (zero_le_one.trans hE)⟩
  · exact fun s => (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ hw)

theorem square_of_live_charge (hx : OK (L₀).K ε p x) (D : Data hd Q ε h p x)
    {u : U3} (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) {z : ℂ} (hz : ‖z‖ ≤ Real.exp (L₀).K.ν)
    {v : ℂ} (hv : v ∈ InterpLog.tube (L₀).K.rv) (hs : LiveCharge hd Q ε h p x D u z v) :
    SquareBound hd Q ε h p x u z v := by
  classical
  refine le_trans (posterior_to_joint hd x.P Q x.Dr p.rb p.bexp x.n x.T
    (fun w ρ => (M₀).kit.model.base.phiAt w ρ u z v)
    (avg hd Q ε h p x u z v) ?_) ?_
  · exact fun w hw ρ =>
      (analytic_proof hd Q ε h p x hx w hw ρ u z v ((P8.dom_tube hd Q ε h).2 hv)).2
  let Φ := onLive hd Q ε h p x D
  have hp := point_live hd Q ε h p x D u z v hs
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hn,hD,hT,_⟩ := hx
  have hK := (D0.kbdSpec hd ε h).2.2.2.2.2.2.2.2 x.P Q
  refine le_trans (le_of_eq (sum_congr rfl fun w _ => ?_))
    (hK x.Dr (x.P.sdl_sandwich_bounds hD) p.rb p.bexp x.n x.t x.T hT
      (fun w ρ _ _ _ => Φ.Phi w ρ u z v) (L₀).K.ρu (L₀).K.ν (L₀).K.rv (L₀).K.CB
      le_rfl ⟨fixed Φ u z v,rfl,?_,fun y _ r _ s _ =>
        fixed_point Φ u z v hp y r s⟩ u hu z hz v hv)
  · by_cases hw : x.P.live w
    · have he (ρ) : Φ.Phi w ρ u z v = cmp₀ w ρ u z v := by
        simp only [Φ,onLive,if_pos hw]
        rfl
      simp_rw [he]
      unfold comparison pathWt
      rw [← sum_mul,← Complex.ofReal_sum,postW_sum Q hd,Complex.ofReal_one,one_mul,
      norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      mul_pow,sq_abs,sq_abs,mul_assoc]
    · have h0 : liveMass (x.P.toTree hd) w = 0 :=
        if_neg (show ¬ (x.P.toTree hd).live w from hw)
      simp [pathWt,h0]
  · -- Revision 6: B26 read at `D7.PS x`; walk, `bareE`, `rObs` agree (CA1V2_D7_PSWalk).
    have h26 := (D0.b26 hd ε h).choose_spec.choose_spec.choose_spec.2.2.2.2 (D7.PS x) Q
    have hk := grid_ok hd Q ε h p x
    have hB := h26 x.n x.T x.t hn K₀ hk (X₀).toV2 (fun _ => le_max_left 1 _)
      a₀ (fun _ => measureReal_nonneg) (cover_sum L₀ p x hk).le D.eu
      (fun w _ => D.nonneg w)
      (fun w hw τ a => by
        rw [D7.bareRun_PS] at hw
        rw [D7.zWord_PS, D7.biasBare_PS]
        exact D.moment w hw τ a) D.meas
    unfold SCB26.B26IntIface at hB ⊢
    simp only [D7.bareE_PS, D7.rObs_PS] at hB
    exact hB

open Predict

def LiveCopy (f : Units hd Q ε h p x) (r : Input hd Q ε h p x) (u : U3) (z v : ℂ) : Prop :=
  ∀ w, x.P.live w → maskBare x.P x.n x.T w ≠ 0 → ∀ (η : H₀) (a : A₀) (θ : Fin x.t → Fin m) (s : Sig (permBare x.P w)),
    Copies.Budget x.P w (Copies.names hd Q ε h p x w)
      (Copies.normalized hd Q ε h p x w η a u z v θ s)
      (linear (play hd Q ε h p x f r (Score.view hd Q ε h p x η) a u z v) w)
      ((τ₀).χ * scoreB26 K₀ x.P X₀ (pay hd Q ε h p x f) C₀ w η a)

theorem square_of_live (hx : OK (L₀).K ε p x)
    {u : U3} (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) {z : ℂ} (hz : ‖z‖ ≤ Real.exp (L₀).K.ν)
    {v : ℂ} (hv : v ∈ InterpLog.tube (L₀).K.rv)
    (f : Units hd Q ε h p x) (r : Input hd Q ε h p x)
    (hf : Nonneg hd Q ε h p x f) (hp : Paid hd Q ε h p x f)
    (hs : LiveCopy hd Q ε h p x f r u z v) :
    SquareBound hd Q ε h p x u z v := by
  apply square_of_live_charge hd Q ε h p x hx (data hd Q ε h p x f r hf hp) hu hz hv
  intro w η a hw hm
  refine ⟨variation_paid hd Q ε h p x f r hf hp u z v w ⟨hw,hm⟩ η a,fun hl θ s => ?_⟩
  rw [mul_assoc 2 (τ₀).χ]
  exact Copies.budget_charge hd Q x.P w _ _ _ _ (hs w hl hm η a θ s)

end CritFPTAS.CA1V2J.P16
end
