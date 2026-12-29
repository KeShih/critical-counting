import CritFPTAS.CA1V2_P16K3_TrimLoad
import CritFPTAS.CA1V2_P16K3_Norm_cx_Budget

/-! Peel the multi-component families in first power. On the remaining
single arrow components use a square at a specified free mark. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Principal.Mixed.Trim
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K
open ReqRead altAgy altAgy.W2
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

section Separate
variable {Γ J T : Type} [DecidableEq Γ] [Fintype J] [DecidableEq J]
  [Fintype T] [DecidableEq T]
  (marks : Γ → Finset J) (free : Γ → Prop) (b : Γ → T) (F : Γ → ℝ)
  (C S : Finset Γ)

def firstMass : ℝ := ∑ c ∈ C with free c, F c

theorem joint_le (hF : ∀ c, 0 ≤ F c) (hS : S ⊆ C) :
    NormCX.Budget.joint marks free b F C ≤
      4 * firstMass free F C +
      (∑ j, NormCX.Budget.marked marks F (C \ S) j ^ 2) +
      2 * ∑ c ∈ S, 4 ^ (marks c).card * F c := by
  have he : ∑ i, Real.log (1 + NormCX.Budget.emptyAt free b F C i) ≤ ∑ c ∈ C with free c, F c := by
    rw [← NormCX.Budget.emptyAt_sum free b]
    exact sum_le_sum fun i _ => NormCX.Budget.log_le (NormCX.Budget.emptyAt_nn free b F C hF i)
  have hm : (∑ j, Real.log (1 + NormCX.Budget.marked marks F C j ^ 2)) ≤
      (∑ j, NormCX.Budget.marked marks F (C \ S) j ^ 2) + 2 * ∑ j, NormCX.Budget.marked marks F S j := by
    rw [Finset.mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have heq : NormCX.Budget.marked marks F C j =
        NormCX.Budget.marked marks F (C \ S) j + NormCX.Budget.marked marks F S j :=
      (sum_sdiff hS).symm
    rw [heq]
    exact (NormCX.Budget.log_sq_add (NormCX.Budget.marked_nn marks F S hF j)).trans
      (add_le_add (NormCX.Budget.log_le (sq_nonneg _)) le_rfl)
  have hl := NormCX.Budget.marked_sum marks F S (fun c => (marks c).card) (fun _ => le_rfl) hF
  unfold NormCX.Budget.joint firstMass
  linarith only [he,hm,hl]

end Separate
variable {d m t : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "δ₀" => (δK hd ε h)
local notation "Γ₀" => (CanonComp d x.t)
local notation "T₀" => (Fin (x.t+1))
local notation "C₀" => (allReqComps hd Q ε h p x w η)
local notation "M₀" => (CanonPart d x.t)
local notation "A₀" => (edgeCap hd Q ε h p x w)
local notation "P₀" => (selfPaid hd Q ε h p x w η a)
local notation "W₀" => (partW hd Q ε h p x w η a)
local notation "r₀" => (D0.tube hd ε h)
local notation "eu₀" => (Stop.jointUnits hd Q ε h p x (shifted_mark hd) (shifted_slope hd))
local notation "b₀" => (KBDTol.χ (D0.tolerance hd ε h) * scoreEOf hd Q ε h p x eu₀ w η a)
local notation "R₀" => (PlacedReq hd Q ε h p x w)
local notation "f₀" => (ReqSelf.loop hd Q ε h p x w η)

attribute [local irreducible] allReqComps validChoices reqCompCount reqCompVal liftToIdx siteCls

variable (v : ℂ) (H : Fin (x.t+1) → ℝ)


open Chosen hiding Dominates Required dominates_discount required_of_log_load
local notation "B₀" => (boosted hd Q ε h p x w η a v H)
local notation "m₀" => (compMarks x w)
local notation "N₀" => (fun γ : Γ₀ => compSingles x w γ = ∅)
local notation "c₀" => (altCore.cperm hd ε h)

def weighted (W : Γ₀ → ℝ) (γ : Γ₀) := W γ * c₀ ^ (compSig x w γ).card
local notation "F₁" => (weighted hd ε h x w)

theorem weighted_nn (W : Γ₀ → ℝ) (hW : ∀ γ, 0 ≤ W γ) (γ : Γ₀) : 0 ≤ F₁ W γ :=
  mul_nonneg (hW γ) (pow_nonneg (altCore.cperm_pos hd ε h).le _)

theorem load_le_marked (W : Γ₀ → ℝ) (hW : ∀ γ, 0 ≤ W γ) (j : Fin x.t) :
    markedAt hd Q ε h p x w η W j ≤ NormCX.Budget.marked m₀ (F₁ W) C₀ j := by
  refine (markedAt_le_pinned hd Q ε h p x w η W hW j).trans_eq ?_
  rw [Finset.sum_filter]
  rfl

theorem load_le_empty (W : Γ₀ → ℝ) (b : Γ₀ → T₀) (i : T₀) :
    unmarkedAt hd Q ε h p x w η W b i ≤ NormCX.Budget.emptyAt N₀ b (F₁ W) C₀ i := by
  unfold unmarkedAt NormCX.Budget.emptyAt
  rw [Finset.sum_filter]
  refine sum_le_sum fun γ _ => ?_
  by_cases hb : b γ = i <;> simp [hb,weighted]

local notation "F₀" => (mkComp hd Q ε h p x w)
local notation "D₁" => (fun (q : Γ₀ → ℝ) (K : T₀ → ℝ) => F₁ (discount L₀ K (B₀ q)))

/-- No anchor estimate is needed on the part paid in first power. -/
theorem required_of_split (hx : OK (L₀).K ε p x) (ht : 1 ≤ x.t) (hw : x.P.live w)
    (hη : η.1 ∈ indepSets x.P.G x.P.S) (hH : ∀ i, 0 ≤ H i)
    (hv : v ∈ InterpLog.tube (L₀).K.rv)
    (q : Γ₀ → ℝ) (U : ℝ)
    (K : T₀ → ℝ) (hK : ∀ i, 0 ≤ K i)
    (hdark : ∀ r : R₀, let Γ := F₀ r (f₀ r)
      (∑ γ ∈ C₀ with ¬ main γ, discount L₀ K (P₀ v H (trimTargets Γ)) γ) ≤
        U + ∑ γ ∈ Γ with main γ, q γ)
    (hU : 0 ≤ U)
    (hT : (∑ i, H i) + U + (∑ i, K i) ≤ 3 * b₀ / 64)
    (S : Finset Γ₀) (hS : S ⊆ C₀)
    (hsplit : 4 * firstMass N₀ (D₁ q K) C₀ +
      (∑ j, NormCX.Budget.marked m₀ (D₁ q K) (C₀ \ S) j ^ 2) +
      2 * (∑ γ ∈ S, 4 ^ (m₀ γ).card * D₁ q K γ) ≤
      11 * b₀ / 8 + 2 * Real.log (D0.base0 hd ε h))
    (u : U3) (hu : ∀ j, ‖u j‖ ≤ r₀) (z : ℂ) (hz : ‖z‖ ≤ Real.exp r₀)
    (θ : Fin x.t → Fin m) :
    Required hd Q ε h p x eu₀ u z v w η a θ := by
  let b : Γ₀ → T₀ := fun γ => if hγ : γ ∈ C₀ then
    (time_nonempty hd Q ε h p x w η γ hγ).choose else 0
  have hb (γ : Γ₀) (hγ : γ ∈ C₀) (_ : N₀ γ) : b γ ∈ time L₀ γ := by
    rw [show b γ = _ from dif_pos hγ]
    exact (time_nonempty hd Q ε h p x w η γ hγ).choose_spec
  have hW := discount_nonneg L₀ K (B₀ q) (fun _ => boosted_nn ..)
  refine required_of_dark hd Q ε h p x w η a v H hx ht hw hη hH hv q U K hK hdark hU hT b hb
    _ _ (load_le_empty hd Q ε h p x w η _ b)
    (load_le_marked hd Q ε h p x w η _ hW) ?_ u hu z hz θ
  refine (joint_le m₀ N₀ b (D₁ q K) C₀ S (weighted_nn hd ε h x w _ hW) hS).trans ?_
  exact hsplit

end CritFPTAS.CA1V2J.P16.P16K3.Principal.Mixed.Trim
