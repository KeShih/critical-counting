import CritFPTAS.CA1V2_P16_Slices

/-!
# P16. From charges on the signed coefficients to K-BD

Use the conditional moment already in Data. The predictable bound is on
the squared sum of absolute coefficients at the actual prefixes. All
the prices in the reduction are those selected by D0.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Witness
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
variable {d m t : ℕ}

def variation (lp : List (Letter d) → Fin d → ℂ) (w : Word d t) : ℝ :=
  ∑ j ∈ range t, (∑ i, ‖lp ((wordToList w).take j) i‖)^2

lemma b28_of_variation (lp : List (Letter d) → Fin d → ℂ) (w : Word d t) {ξ E : ℝ}
    (hb : variation lp w ≤ ξ * E) :
    pathSum (fun pref _ => Bj (fun _ => True) lp pref ^ 2) (wordToList w) ≤ (d : ℝ)^2 * ξ * E := by
  rw [pathSum_eq_sum_take (fun u => Bj (fun _ => True) lp u ^ 2) (wordToList w),
    wordToList_length]
  simpa [variation,Bj,frozen,mul_pow,← Finset.mul_sum,mul_assoc] using
    mul_le_mul_of_nonneg_left hb (sq_nonneg (d : ℝ))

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

/-- A deterministic score available independently of the stop inputs.
This spends the whole conditional moment on the bare word. -/
def wordPrice (w : Word d x.t) : ℝ :=
  (U₀).choose_spec.choose * (Probe2A5.zWord x.P (D0.path hd ε) w +
    Probe2A5.biasBare x.P w) / (U₀).choose

def prefixData
    (pred : Score.View hd Q ε h p x → A₀ → U3 → ℂ → ℂ → List (Letter d) → Fin d → ℂ) :
    Data hd Q ε h p x where
  eu := fun w _ _ _ => wordPrice hd ε h x w
  lp := fun η => pred (Score.view hd Q ε h p x η)
  nonneg := by
    intro w _ _ _
    have h₀ := (U₀).choose_spec.choose_spec.choose_spec.choose_spec
    exact div_nonneg (mul_nonneg h₀.2.1.le (add_nonneg (Score.z_nonneg hd ε x w)
      (Probe2A5.biasBare_nonneg x.P w))) h₀.1.le
  moment := by
    intro w _ τ a
    have hs := (SCB26.N.jointLaw2_facts hd x.V K₀ (D7.PS x) (X₀).toV2 τ).1.2
    have hp := (U₀).choose_spec.choose_spec.choose_spec.choose_spec.1
    rw [← sum_mul,hs,one_mul,wordPrice,mul_div_cancel₀ _ hp.ne']
  meas := fun _ _ => measurable_const
  exp_int := fun u z v r =>
    Score.view_integrable hd Q ε h p x (fun q => ∑ a, a₀ a *
      bareE x.P Q x.n x.T x.t (fun w _ => Real.exp
        (2 * pathSum (ReL rawSlot (fun _ => True) (pred q a u z v)) (wordToList w) +
        2 * r * (wordPrice hd ε h x w + C₀ * (1 + SCB26.rObs x.P x.t w)))))

variable (D : Data hd Q ε h p x)
local notation "Φ₀" => (carrier hd Q ε h p x D)
local notation "E₀" => (scoreB26 K₀ x.P X₀ D.eu C₀)

def Charges (u : U3) (z v : ℂ) : Prop :=
  ∀ (w : Word d x.t) (η : H₀) (a : A₀),
    (x.P.bareRun w).isSome → maskBare x.P x.n x.T w ≠ 0 →
    variation (D.lp η a u z v) w ≤ (τ₀).ξ * E₀ w η a ∧
    ∀ θ s, Copies.charge hd Q ε h p x w η a u z v θ s ≤
      2 * Real.exp (2 * linear (D.lp η a u z v) w + 2 * (τ₀).χ * E₀ w η a)

theorem point_of_charges (u : U3) (z v : ℂ) (hc : Charges hd Q ε h p x D u z v) :
    B25PointHyps x.P Q x.Dr p.rb p.bexp x.n x.t x.T Φ₀ u z v (g₀).g
      (D0.padding hd ε) (cPiB25 d) B₀ (τ₀).ρ (τ₀).χ (τ₀).χ' (τ₀).ξ := by
  constructor
  · exact fun η a w hb hm => b28_of_variation _ _ (hc w η a hb hm).1
  intro w η a hb hm
  obtain ⟨θ,b,he,hb'⟩ := Copies.decompose hd Q ε h p x w η a u z v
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
    exact he.trans (sum_congr rfl fun s _ => congrArg (_ * ·) (Witness.eval _ ρ).symm)
  · exact fun s => p4 Q w (b s) ((hb' s).trans ((hc w η a hb hm).2 θ s))
  · exact fun s => ⟨ties (b s) (half_pos hχ) (by linarith only [hχ']) hE,
      mul_nonneg (by positivity) (zero_le_one.trans hE)⟩
  · exact fun s => (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ hw)

theorem kbd_of_charges (hx : OK (L₀).K ε p x)
    (hs : ∀ u : U3, (∀ i, ‖u i‖ ≤ (L₀).K.ρu) → ∀ z : ℂ, ‖z‖ ≤ Real.exp (L₀).K.ν →
      ∀ v ∈ InterpLog.tube (L₀).K.rv, Charges hd Q ε h p x D u z v) :
    KBDBody hd x.P Q (make hd Q ε h p x).kit.model.base.phiAt
      (L₀).K.ρu (L₀).K.ν (L₀).K.rv (L₀).K.CB x.n x.T := by
  apply kbd_of_comparison hd Q ε h p x hx
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hn,hD,hT,_⟩ := hx
  have hK := (D0.kbdSpec hd ε h).2.2.2.2.2.2.2.2 x.P Q
  refine hK x.Dr (x.P.sdl_sandwich_bounds hD) p.rb p.bexp x.n x.t x.T hT
    (comparison hd Q ε h p x) (L₀).K.ρu (L₀).K.ν (L₀).K.rv (L₀).K.CB le_rfl ⟨Φ₀,rfl,?_,fun u hu z hz v hv =>
      point_of_charges hd Q ε h p x D u z v (hs u hu z hz v hv)⟩
  -- Revision 6: B26 read at `D7.PS x`; walk, `bareE`, `rObs` agree (CA1V2_D7_PSWalk).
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

end CritFPTAS.CA1V2J.P16
end
