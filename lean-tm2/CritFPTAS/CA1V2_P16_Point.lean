import CritFPTAS.CA1V2_P16_Predict
import CritFPTAS.CA1V2_P16_Activity
import CritFPTAS.CA1V2_P16_Ties

/-!
# P16. Pointwise specialization of SCB25

The common constants are fixed by D0. The conditional score and
predictor can be chosen separately at each interpolation point. In
particular only one signed sum has to be estimated at a time.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Witness
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {d m t : ℕ}

section Freeze
variable {V : Type} [Fintype V] [DecidableEq V] {P : DirectedProblem V d} {Q : Quadrature d m}
    {D : V → ℝ} {rb bexp n : ℕ} {T : ℝ}
    (Φ : PhiB25Data P Q D rb bexp n t T) (u : U3) (z v : ℂ)

def fixed : PhiB25Data P Q D rb bexp n t T where
  Hid0 := Φ.Hid0
  μ0 := Φ.μ0
  A20 := Φ.A20
  a20Law := Φ.a20Law
  a20_nonneg := Φ.a20_nonneg
  a20_sum := Φ.a20_sum
  Phi := fun w ρ _ _ _ => Φ.Phi w ρ u z v
  Zdirect := fun w ρ η a _ _ _ => Φ.Zdirect w ρ η a u z v
  phi_eq := fun w ρ _ _ _ => Φ.phi_eq w ρ u z v
  Zdirect_int := fun w ρ _ _ _ => Φ.Zdirect_int w ρ u z v
  score := Φ.score
  score_ge_one := Φ.score_ge_one
  lpred := fun η a _ _ _ => Φ.lpred η a u z v
  b29_int := fun _ _ _ => Φ.b29_int u z v

lemma fixed_point {g c : ℕ} {M B r χ χ' ξ : ℝ}
    (hp : B25PointHyps P Q D rb bexp n t T Φ u z v g c M B r χ χ' ξ)
    (u' : U3) (z' v' : ℂ) :
    B25PointHyps P Q D rb bexp n t T (fixed Φ u z v) u' z' v' g c M B r χ χ' ξ :=
  ⟨hp.b28_at,hp.decor_at⟩

end Freeze

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "K₀" => (D6.Grid L₀ p x)
local notation "X₀" => (D6.hidden x L₀ p)
local notation "H₀" => (D6.Sample L₀ p x)
local notation "A₀" => (D7.Cover L₀ p x)
local notation "a₀" => (coverWt L₀ p x)
local notation "τ₀" => (D0.tolerance hd ε h)
local notation "C₀" => (D0.obstacle hd ε)
local notation "M₀" => (make hd Q ε h p x)
local notation "cmp₀" => (comparison hd Q ε h p x)

theorem square_of_charges (hx : OK (L₀).K ε p x) (D : Data hd Q ε h p x)
    {u : U3} (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) {z : ℂ} (hz : ‖z‖ ≤ Real.exp (L₀).K.ν)
    {v : ℂ} (hv : v ∈ InterpLog.tube (L₀).K.rv) (hs : Charges hd Q ε h p x D u z v) :
    SquareBound hd Q ε h p x u z v := by
  refine le_trans (posterior_to_joint hd x.P Q x.Dr p.rb p.bexp x.n x.T
    (fun w ρ => (M₀).kit.model.base.phiAt w ρ u z v)
    (avg hd Q ε h p x u z v) ?_) ?_
  · exact fun w hw ρ =>
      (analytic_proof hd Q ε h p x hx w hw ρ u z v ((P8.dom_tube hd Q ε h).2 hv)).2
  let Φ := carrier hd Q ε h p x D
  have hp := point_of_charges hd Q ε h p x D u z v hs
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hn,hD,hT,_⟩ := hx
  have hK := (D0.kbdSpec hd ε h).2.2.2.2.2.2.2.2 x.P Q
  refine le_trans (le_of_eq (sum_congr rfl fun w _ => ?_))
    (hK x.Dr (x.P.sdl_sandwich_bounds hD) p.rb p.bexp x.n x.t x.T hT
      (fun w ρ _ _ _ => cmp₀ w ρ u z v) (L₀).K.ρu (L₀).K.ν (L₀).K.rv (L₀).K.CB
      le_rfl ⟨fixed Φ u z v,rfl,?_,fun y _ r _ s _ =>
        fixed_point Φ u z v hp y r s⟩ u hu z hz v hv)
  · unfold comparison pathWt
    rw [← sum_mul,← Complex.ofReal_sum,postW_sum Q hd,Complex.ofReal_one,one_mul,
      norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      mul_pow,sq_abs,sq_abs,mul_assoc]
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

namespace Copies

/-- A one-copy majorant. A site j may be charged along with an entire
set A of other sites. Only the sum over A enters the square. -/
def Budget {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (w : Word d t) (K : Finset (Key d t)) (b : Key d t → ℂ) (l loss : ℝ) : Prop :=
  ∃ (f : Finset (Fin t) → ℝ) (q : Fin t → Finset (Fin t) → ℝ),
    (∀ J, mass P w K b J ≤ f J) ∧ (∀ j A, 0 ≤ q j A) ∧ Peel f q ∧
    f ∅ ≤ Real.exp (l + loss / 2) ∧ ∑ j, weight q j ^ 2 ≤ loss

include hd in
lemma budget_charge {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (w : Word d t) (K : Finset (Key d t)) (b : Key d t → ℂ) (l loss : ℝ)
    (h : Budget P w K b l loss) :
    paired P Q w K b ≤ 2 * Real.exp (2 * l + 2 * loss) := by
  obtain ⟨f,q,hm,hq,hp,he,ht⟩ := h
  have h0 : 0 ≤ f ∅ :=
    (sum_nonneg (fun k _ => c_nonneg P w b ∅ k)).trans (hm ∅)
  refine (paired_bound P Q hd w K b f q hm hq hp).trans ?_
  refine le_trans (mul_le_mul (pow_le_pow_left₀ h0 he 2) (Real.exp_le_exp.mpr ht)
    (Real.exp_pos _).le (sq_nonneg _)) ?_
  rw [sq,← Real.exp_add,← Real.exp_add,
    show l+loss/2+(l+loss/2)+loss = 2*l+2*loss by ring]
  exact le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num)

end Copies

open Predict

def OneCopy (f : Units hd Q ε h p x) (r : Input hd Q ε h p x) (u : U3) (z v : ℂ) : Prop :=
  ∀ w, Good x w → ∀ (η : H₀) (a : A₀) (θ : Fin x.t → Fin m) (s : Sig (permBare x.P w)),
    Copies.Budget x.P w (Copies.names hd Q ε h p x w)
      (Copies.normalized hd Q ε h p x w η a u z v θ s)
      (linear (play hd Q ε h p x f r (Score.view hd Q ε h p x η) a u z v) w)
      ((τ₀).χ * scoreB26 K₀ x.P X₀ (pay hd Q ε h p x f) C₀ w η a)

theorem square_of_one (hx : OK (L₀).K ε p x)
    {u : U3} (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) {z : ℂ} (hz : ‖z‖ ≤ Real.exp (L₀).K.ν)
    {v : ℂ} (hv : v ∈ InterpLog.tube (L₀).K.rv)
    (f : Units hd Q ε h p x) (r : Input hd Q ε h p x)
    (hf : Nonneg hd Q ε h p x f) (hp : Paid hd Q ε h p x f)
    (hs : OneCopy hd Q ε h p x f r u z v) :
    SquareBound hd Q ε h p x u z v := by
  apply square_of_charges hd Q ε h p x hx (data hd Q ε h p x f r hf hp) hu hz hv
  intro w η a hw hm
  refine ⟨variation_paid hd Q ε h p x f r hf hp u z v w ⟨hw,hm⟩ η a,fun θ s => ?_⟩
  rw [mul_assoc 2 (τ₀).χ]
  exact Copies.budget_charge hd Q x.P w _ _ _ _ (hs w ⟨hw,hm⟩ η a θ s)

end CritFPTAS.CA1V2J.P16
end
