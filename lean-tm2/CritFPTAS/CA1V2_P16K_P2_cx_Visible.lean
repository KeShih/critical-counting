import CritFPTAS.CA1V2_P16K_P2_Local

/-!
# A weaker sufficient envelope at the original P16K interface

Use the actual class of required placements. Charge an avoidance cost only
on the complement of the required footprint, with the required weight.
The original component system, P1b (including its cardinality inequality),
P3 and P4 are unchanged.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K.P2cx
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words Predict P16
open altAgy.DartHardCore Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 1800

section Shift
variable {ι R : Type} [Fintype ι] [DecidableEq ι]

def shifted (F : Finset ι) (Y : Finset ι → ℂ) (S : Finset ι) : ℂ :=
  if F ⊆ S then Y (S \ F) else 0

lemma shifted_le (Z Y : Finset ι → ℂ) (hZ : Z ∅ = 1) (F : Finset ι) (δ : ℝ) :
    Connected.cost Z (shifted F Y) δ ≤
      Real.exp (δ * F.card) * Connected.cost Z Y δ := by
  have hA : altCore.CondForm ({()} : Finset Unit) (fun _ => F) (fun _ => 1)
      (fun _ => Y) (shifted F Y) := by
    intro S
    rw [sum_filter, sum_singleton, one_mul]
    rfl
  simpa using cost_le_condCost hZ hA δ

lemma cost_le_shifted {s : Finset R} {F : R → Finset ι} {w : R → ℂ} {Y : R → Finset ι → ℂ}
    {A Z : Finset ι → ℂ} (hZ : Z ∅ = 1) (hA : altCore.CondForm s F w Y A) (δ : ℝ) :
    Connected.cost Z A δ ≤
      ∑ i ∈ s, ‖w i‖ * Connected.cost Z (shifted (F i) (Y i)) δ := by
  have heq : A = fun S => ∑ i ∈ s, w i * shifted (F i) (Y i) S := by
    funext S
    rw [hA S, sum_filter]
    simp only [shifted, mul_ite, mul_zero]
  rw [heq]
  refine (cost_sum_le Z hZ s (fun i S => w i * shifted (F i) (Y i) S) δ).trans ?_
  exact le_of_eq (sum_congr rfl fun i _ => cost_smul Z _ hZ _ δ)

end Shift

/-- Only require the weighted inequality within a class. The shift means that
a term of the connected quotient meeting the occupied footprint is discarded. -/
def Visible : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν →
  ∀ v ∈ InterpLog.tube (plan hd Q ε h).K.rv,
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m)
    (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t),
    ∑ i ∈ reqIdx hd Q ε h p x w D k, ‖Fibre.raw hd Q ε h p x w η a u z v θ i‖ *
      Connected.cost (Fibre.optional hd Q ε h p x w η a u z v θ)
        (shifted (fp hd Q ε h p x w i)
          (optAvoid hd Q ε h p x w η a u z v θ (dts hd Q ε h p x w i))) (δK hd ε h) ≤
    ∑ i ∈ reqIdx hd Q ε h p x w D k, ‖Fibre.raw hd Q ε h p x w η a u z v θ i‖ *
      Real.exp (δK hd ε h * (fp hd Q ε h p x w i).card) * 2 ^ (dts hd Q ε h p x w i).card

theorem visible_of_p2 (h2 : P2) : Visible := by
  intro d m hd Q ε h p x hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ D k
  have hZ := Fibre.background hd Q ε h p x w η a u z v θ hx hw
  refine sum_le_sum fun i _ => ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((shifted_le _ _ hZ _ _).trans ?_) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_left
    (h2 hd Q ε h p x hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ _) (Real.exp_pos _).le

theorem fineCoreInterior_of_visible (h1a : P1a) (h1b : P1b) (h2 : Visible) (h3 : P3)
    (h4 : P4) : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
      (x : Instc d), OK (plan hd Q ε h).K ε p x →
        altCore.FineCoreInterior hd Q ε h p x (altOpusPI.C_PI hd ε h) := by
  intro d m hd Q ε h p x hx ht hn hex u hu hu' z hz hz' v hv
  obtain ⟨r, hr⟩ := h3 hd Q ε h p x hx ht hn hex u hu hu' z hz hz' v hv
  refine ⟨r, fun w hw hm η hη a θ => ?_⟩
  have hdom (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t) :
      Connected.cost (Fibre.optional hd Q ε h p x w η a u z v θ)
        (Fibre.restrict hd Q ε h p x w η a u z v θ D k) (δK hd ε h) ≤
        ∑ ρ ∈ clsC hd Q ε h p x w D k, ∏ γ ∈ ρ, WC hd Q ε h p x w η a u z v θ γ := by
    have hZ := Fibre.background hd Q ε h p x w η a u z v θ hx hw
    have hA : altCore.CondForm (reqIdx hd Q ε h p x w D k) (fp hd Q ε h p x w)
        (Fibre.raw hd Q ε h p x w η a u z v θ)
        (fun i => optAvoid hd Q ε h p x w η a u z v θ (dts hd Q ε h p x w i))
        (Fibre.restrict hd Q ε h p x w η a u z v θ D k) := fun S =>
      h1a hd Q ε h p x hx ht hn w hw hm η hη a u z v θ D k S
    obtain ⟨dec, hinj, hdec⟩ := h1b hd Q ε h p x hx ht hn w hw hm η hη a u z v θ D k
    have hcost := h2 hd Q ε h p x hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ D k
    refine ((cost_le_shifted hZ hA (δK hd ε h)).trans hcost).trans
      ((sum_le_sum fun i hi => ?_).trans (sum_le_of_injOn hinj (fun i hi => (hdec i hi).1)
        (fun ρ _ => prod_nonneg fun γ _ => WC_nonneg hd Q ε h p x w η a u z v θ γ)))
    obtain ⟨-, hraw, hf, he⟩ := hdec i hi
    exact term_le (dec i) (δK_pos hd ε h).le hraw (fun _ => norm_nonneg _) hf he le_rfl
      (by positivity)
  refine ⟨δK hd ε h, δK_pos hd ε h, sysOf hd Q ε h p x hdom, ?_, ?_⟩
  · rw [sysOf_unmarked]
    exact hr w hw hm η hη a θ
  · simp_rw [sysOf_markedAt]
    exact h4 hd Q ε h p x hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ

end CritFPTAS.CA1V2J.P16.P16K.P2cx
