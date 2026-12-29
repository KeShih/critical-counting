import CritFPTAS.CA1V2_P25_Walsh
import CritFPTAS.CA1V2_P25_Z12

/-!
# CA-1 v2, P25. A scalar estimate before replay counting

A low-order test is priced only after taking the mixed difference,
so masks that cancel need not be charged. Prices no longer involve
Walsh characters or outcomes of Z12, Fourier, or cover trials.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P25
open AH ReadoutAsm CA2 SC.Phi Finset
set_option maxHeartbeats 360000
set_option maxRecDepth 4096
attribute [local irreducible] D0.disc D0.variation D0.tube
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "N₀" => (H p x)
local notation "r₀" => (D0.disc hd ε h p.B)

/-- No weight for a mixed difference that cancels, independently of
the number of characters in the same trial dictionary. -/
def changePrice (η : Ω L₀ p x) (a : D8.Request x) : ℝ :=
  ∑ b ∈ range (N₀+1),
    (∑ A ∈ (D8.roots L₀ x a).powerset,
      ‖D8.difference L₀ p x η a A b‖ * testPrice L₀ x a A b) * r₀^b

theorem change_le (η : Ω L₀ p x) (a : D8.Request x) :
    Series.mass N₀ r₀ (D8.deformation L₀ p x η a) ≤ changePrice hd Q ε h p x η a := by
  have hr := D0.disc_pos hd ε h p.B
  refine (deformation_le hd Q ε h p x η a _ hr.le).trans (sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr.le b))
  refine (norm_sum_le _ _).trans (sum_le_sum fun A _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (test_norm p x hd Q ε h η a A b) (norm_nonneg _)

open Classical in
def rowPrice (w : Word d x.t) (η : Ω L₀ p x) (I : IRec2 d) (q : D4.Inc d) : ℝ :=
  match D6.index x I q with
  | none => 0
  | some i =>
    ‖D8.multiplier x w q‖ *
      if q.1.term = .z4 then
        let a : D8.Request x := ⟨w,I,q,i⟩
        let rp := D6.actual x w L₀ (D6.observed x L₀ p η.1).status
        if q.1.rho = D6.cap x w L₀ rp i ∧ D8.possible L₀ x a then
          changePrice hd Q ε h p x η a
        else 0
      else ‖D8.before L₀ p x w η I q.1 i‖

theorem row_le (w : Word d x.t) (η : Ω L₀ p x) (I : IRec2 d) (q : D4.Inc d) :
    Series.mass N₀ r₀ (D8.row L₀ p x w η I q) ≤ rowPrice hd Q ε h p x w η I q := by
  unfold D8.row rowPrice
  cases hi : D6.index x I q with
  | none => simp [Series.fixed]
  | some i =>
    dsimp only
    rw [Series.const_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    split
    · let a : D8.Request x := ⟨w,I,q,i⟩
      have hr := change_le hd Q ε h p x η a
      unfold D8.deformation at hr
      simp only [D8.deformation,a] at hr ⊢
      split
      · rename_i h₁
        simpa only [if_pos h₁] using hr
      · simp [Series.fixed]
    · exact (Series.fixed _ _ _).le

theorem rows_le (w : Word d x.t) (η : Ω L₀ p x) (I : IRec2 d) (qs : List (D4.Inc d)) :
    let f := fun v => (qs.map fun q => D8.row L₀ p x w η I q v).prod
    AnalyticAt ℂ f 0 ∧
      Series.mass N₀ r₀ f ≤ (qs.map (rowPrice hd Q ε h p x w η I)).prod := by
  have hr := (D0.disc_pos hd ε h p.B).le
  induction qs with
  | nil =>
    simp only [List.map_nil,List.prod_nil]
    exact ⟨analyticAt_const,by simp [Series.fixed]⟩
  | cons q qs ih =>
    simp only [List.map_cons,List.prod_cons]
    have ha := row_analytic hd Q ε h p x η w I q
    have hb := row_le hd Q ε h p x w η I q
    exact ⟨ha.mul ih.1,(Series.mul_le _ _ hr ha ih.1).trans
      (mul_le_mul hb ih.2 (Series.nonneg _ _ hr _) ((Series.nonneg _ _ hr _).trans hb))⟩

def partPrice (w : Word d x.t) (η : Ω L₀ p x) (ρ : Fin x.t → Fin m) (I : Part d x.t) : ℝ :=
  ‖D8.replayFactor L₀ p x w η Q ρ I‖ * coverPrice L₀ p x w I *
    Real.exp (D0.small hd ε * I.cost) *
    ((D4.rows I.recd).map (rowPrice hd Q ε h p x w η I.recd)).prod

theorem scalar_mass (w : Word d x.t) (η : Ω L₀ p x) (ρ : Fin x.t → Fin m) (I : Part d x.t)
    (hc : I.cost = I.recd.base.cost (L₀).block.toV1) :
    Series.mass N₀ r₀ (D8.scalar L₀ p x w η Q ρ I) ≤ partPrice hd Q ε h p x w η ρ I := by
  have hk := cover_norm L₀ p x w η I (eps0_pos p x hd Q ε h)
  have hn := (norm_nonneg _).trans hk
  have hr := (D0.disc_pos hd ε h p.B).le
  have he := emit_le_cost p x hd Q ε h w η I hc
  have hs := (rows_le hd Q ε h p x w η I.recd (D4.rows I.recd)).2
  unfold D8.scalar
  rw [Series.const_mul,norm_mul,norm_mul,partPrice]
  exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hk (norm_nonneg _))
    he (norm_nonneg _) (by positivity)) hs (Series.nonneg _ _ hr _) (by positivity)

end CritFPTAS.CA1V2J.P25
end
