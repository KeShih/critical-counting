import CritFPTAS.CA1V2_P16K3_ReqDarkFore
import CritFPTAS.CA1V2_P16K3_ReqMatRoot

/-! The row selected for an actual matrix change is priced as a fixed label.
The remaining component is summed at a fixed header before the word sum. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqDark
open Finset Function AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K SC.Words
open altAgy altAgyR2 altAgy.W2 Principal.Mixed ReqSelf ReqRead ConcreteD
open P16K2Skeptic.DartCX ArrowForest ReqRole
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 4096

variable {d m t : ℕ}

open ReqRead.Kernel

def matrixAllowance (hd : 2 ≤ d) (ε : ℝ) (P : ℕ) (r : RowD) : ℝ :=
  Real.exp (D0.small hd ε / 65536 * ((1 + 2*P + 2 * MatJoint.length r +
    r.suppWin.card + r.rho : ℕ) : ℝ))

private theorem debit_row (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε) (q : D4.Inc d)
    (P N : ℕ) (hr : MatJoint.length q.1 ≤ 2 * q.1.rho + 2)
    (hN : N ≤ P + (q.1.suppWin.card + 2) + 4) :
    ReqWord.endFee hd ε h q *
      (Real.exp (δK hd ε h * N) * Real.exp (D0.tube hd ε h * q.1.kappa) /
        Real.exp (3 * (D0.small hd ε / 65536) * P)) *
      matrixAllowance hd ε P q.1 ≤ matTilt hd ε h q.1 := by
  have hs := D0.small_pos hd h
  have hδ := D0.etaE_fine hd ε h (D0.tolerance hd ε h)
  change δK hd ε h ≤ _ at hδ
  have hh := matRoot_raise hd ε h q.1 hr (X := 1+2*P+2*MatJoint.length q.1+
    q.1.suppWin.card+q.1.rho) (Y := 1+2*P) le_rfl
  have hn : (N:ℝ) ≤ ((q.1.suppWin.card:ℝ)+1) + ((P:ℝ)+5) := by
    exact_mod_cast (show N ≤ q.1.suppWin.card+1+(P+5) by omega)
  have hcost := mul_le_mul_of_nonneg_left hn (δK_pos hd ε h).le
  rw [mul_add] at hcost
  have hd' := mul_le_mul_of_nonneg_right hδ (show 0 ≤ (P:ℝ) + 5 by positivity)
  simp only [matrixAllowance,ReqWord.endFee,ReqWord.miles,ReqFore.raise,
    matTilt,←Real.exp_add,←Real.exp_sub,Real.exp_le_exp] at hh ⊢
  push_cast at hh ⊢
  linarith only [hh,hcost,hd',hs,mul_nonneg hs.le (Nat.cast_nonneg (α:=ℝ) q.1.suppWin.card)]

private theorem divide_row {E D X B T : ℝ} (hB : 0 < B) (hT : 0 < T)
    (hX : 0 ≤ X) (hb : E * D * B ≤ T) :
    E * (X * D / T) ≤ X / B := by
  rw [←mul_div_assoc,div_le_div_iff₀ hT hB]
  exact (show E * (X*D) * B = X * (E*D*B) by ring).trans_le
    (mul_le_mul_of_nonneg_left hb hX)

private theorem move_row {T : ℝ} (Y B X P E Z : ℝ) (hZ : 0 < Z) (hT : 0 < T) :
    Y * (B * (X * P * E)) / T = X * Z * P * (Y * (B * E / Z) / T) := by
  field_simp

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (v : ℂ) (G : Finset (CanonPart d x.t))
  (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
local notation "L₀" => (plan hd Q ε h)
local notation "F₀" => (canonPart L₀ p)
local notation "σ₀" => (D0.small hd ε / 65536)
local notation "ν₀" => (D0.tube hd ε h)
local notation "α₀" => (D0.Link.alpha hd ε h)
local notation "P₀" => (PlacedRoot hd Q ε h p x w η a v α₀ G)
local notation "W₀" => (plain hd Q ε h p x w η a α₀)
local notation "Y₀" => (CanonComp d x.t)
local notation "A₀" => (ReqRole.Atom d x.t)
local notation "B₀" => (ReqRead.Kernel.Atom d)
local notation "K₀" => (ReqRead.Kernel.atom hd Q ε h p x w)
local notation "O₀" => (others hd Q ε h p x w η a α₀)
local notation "T₀" => (tilt hd Q ε h x)
variable (D : Finset (ReqRole.Atom d x.t)) (R : ReqRole.Atom d x.t → ReqRole.Atom d x.t → Prop)
  (W A : ReqRole.Atom d x.t → ℝ)
  (S : Finset (CanonComp d x.t)) (z : CanonComp d x.t → Pick d x.t)
local notation "U₁" => (fun γ => primary (Pick.owner (z γ)))
local notation "X₁" => (fun γ => O₀ γ (z γ))

local notation "s₀" => (D0.small hd ε)
local notation "TF" => (terminalCoeff hd Q ε h p x w η a α₀)
local notation "L₁" => (fun γ => K₀ (Pick.entry (z γ)))
local notation "K₁" => (fun r => Real.exp (3 * s₀) * ReqRead.Kernel.atomWeight hd ε r)
local notation "Z₁" => (fun P : ℕ => Real.exp (3 * σ₀ * (P:ℝ)))
local notation "AH₁" => (ReqWord.Actual L₀ p x w)
local notation "P₁" => (ReqWord.padB hd ε)
local notation "M₁" => (markPad hd ε)
local notation "H₁" => (fun γ => ReqRole.header (F₀ (Pick.home (z γ))))
local notation "D₁" => (fun γ => grades (Pick.home (z γ)))
local notation "W₁" => (fun P γ => X₁ γ * (T₀ (Pick.owner (z γ)) *
  Real.exp (ν₀ * (RowD.kappa (Prod.fst (Pick.row (z γ))):ℝ)) / Z₁ P))
local notation "E₁" => (fun I => List.prod (List.map (ReqWord.endFee hd ε h) (ReqLayout.back I)))
local notation "R₁" => (fun γ => A (U₁ γ) ≤ σ₀ * (1 + 2 * (M₁ (Pick.home (z γ)):ℝ) +
  (RowD.rho (Prod.fst (Pick.row (z γ))):ℝ)))
variable {γ γ' : CanonComp d x.t} {b c : Pick d x.t} {r : ReqRead.Kernel.Atom d}
  {j k l g : ℕ}
local notation "U₂" => (fun γ => P7K.S2w.unw (Pick.row (z γ)))
local notation "T₂" => (matTilt hd ε h)
local notation "M₂" => (fun γ => TF γ (z γ) / T₂ (Prod.fst (U₂ γ)))
local notation "B₂" => (matrixAllowance hd ε)
variable {q : D4.Inc d} {C : ℝ}

/-- The family left after fixing one atom, its unwired matrix row,
the three word indices and the header of the selected part. -/
def MatrixHeaders (C : ℝ) : Prop :=
  ∀ T ⊆ S, T.Nonempty → ∀ r q k l g b,
    (∀ γ ∈ T, L₁ γ = r ∧ U₂ γ = q ∧ D₁ γ = (k,l,g) ∧ H₁ γ = b) →
    ∑ γ ∈ T, X₁ γ ≤ B₂ (P₁ k l g) q.1 * C

include hx in
theorem matrix_debt (hz : P₀ γ b)
    (hj : b.stop = none ∧ b.row.1.ch = .mat)
    (ha : AH₁ j k l g b.home) (hr : P7K.S2w.unw b.row = q) :
    E₁ b.home * (T₀ b.owner * Real.exp (ν₀ * b.row.1.kappa) / Z₁ (P₁ k l g)) *
      B₂ (P₁ k l g) q.1 ≤ T₂ q.1 := by
  have hn : (sites' L₀ x b.owner.core).card ≤
      P₁ k l g + (b.row.1.suppWin.card+2) + 4 := by
    have hh := ha.sites_le hd Q ε h p x w hx.1 (ha.long hd Q ε h p x w hx.1)
    rw [ReqWord.wins,(hz.terminal hj.1).1] at hh
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
      ReqWord.win] at hh
    rw [← show F₀ b.home = b.owner from hz.canon _ hz.mem]
    exact hh
  dsimp only
  rw [(hz.terminal hj.1).1,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,←hr]
  exact debit_row hd ε h b.row _ _
    (matData_length hd Q ε h p x w η (hz.matrix hj.2)) hn

include hx hw in
theorem matrix_grade
    (hz : ∀ γ ∈ S, P₀ γ (z γ))
    (hj : ∀ γ ∈ S, (z γ).stop = none ∧ (z γ).row.1.ch = .mat)
    (hs : SampleGood hd Q ε h p x η)
    (hk : ∀ γ ∈ S, L₁ γ = r) (hq : ∀ γ ∈ S, U₂ γ = q)
    (he : ∀ γ ∈ S, D₁ γ = (k,l,g))
    (hne : S.Nonempty) (hC : 0 ≤ C)
    (hh : MatrixHeaders hd Q ε h p x w η a S z C) :
    1 ≤ k ∧ ∑ γ ∈ S, M₂ γ ≤
      C * (ReqWord.pref hd ε σ₀ * (ν₀ * ReqWord.degree hd ε h σ₀)^k *
        optLRate hd ε ^ l * Real.exp (-3*s₀*g)) := by
  have ha (γ) (hγ : γ ∈ S) := forecast_actual hd Q ε h p x w η a v G
    (hz γ hγ) (hj γ hγ).1 (hk γ hγ) (he γ hγ)
  obtain ⟨β,hβ⟩ := hne
  have ht := (ha β hβ).long hd Q ε h p x w hx.1
  refine ⟨((ha β hβ).profile hd Q ε h p x w hx.1).1,?_⟩
  let V := fun γ => W₁ (P₁ k l g) γ / T₂ q.1
  have hT : 0 < T₂ q.1 := Real.exp_pos _
  have hB : 0 < B₂ (P₁ k l g) q.1 := Real.exp_pos _
  have hW (γ) (_ : γ ∈ S) : 0 ≤ V γ :=
    div_nonneg (mul_nonneg (others_nn ..) (div_nonneg
      (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (Real.exp_pos _).le)) hT.le
  have hy := ReqWord.outer_weighted hd Q ε h p x w η a hx.1 ht
    (x.P.sdl_bareLive_of_live w hw) hs (D0.tube_le_fine hd ε h) S
    (fun γ => (z γ).home) V hW ha hC (by
      intro u hu
      let T := S.filter (fun γ => H₁ γ = u)
      have hsub : T ⊆ S := filter_subset _ _
      have hne : T.Nonempty := by
        obtain ⟨γ,hγ,e⟩ := mem_image.mp hu
        exact ⟨γ,mem_filter.mpr ⟨hγ,e⟩⟩
      have hx' := hh T hsub hne r q k l g u (fun γ hy =>
        ⟨hk γ (hsub hy),hq γ (hsub hy),he γ (hsub hy),(mem_filter.mp hy).2⟩)
      have hh' : (∑ γ ∈ T, X₁ γ) / B₂ (P₁ k l g) q.1 ≤ C :=
        (div_le_iff₀ hB).mpr (hx'.trans_eq (mul_comm _ _))
      rw [sum_div] at hh'
      refine le_trans (sum_le_sum fun γ hγ => ?_) hh'
      exact divide_row hB hT (others_nn ..)
        (matrix_debt hd Q ε h p x w η a v G hx (hz γ (hsub hγ))
          (hj γ (hsub hγ)) (ha γ (hsub hγ)) (hq γ (hsub hγ))))
  refine le_trans ?_ hy
  refine le_of_eq (sum_congr rfl fun γ hγ => ?_)
  change TF γ (z γ) / T₂ (U₂ γ).1 = _
  rw [hq γ hγ]
  exact move_row _ _ _ _ _ _ (Real.exp_pos _) hT

theorem MatrixHeaders.mono {T : Finset (CanonComp d x.t)}
    (hh : MatrixHeaders hd Q ε h p x w η a S z C) (hsub : T ⊆ S) :
    MatrixHeaders hd Q ε h p x w η a T z C :=
  fun U hu => hh U (hu.trans hsub)

include hx hw in
theorem matrix_budget
    (hC : 0 ≤ C) (hz : ∀ γ ∈ S, P₀ γ (z γ))
    (hj : ∀ γ ∈ S, (z γ).stop = none ∧ (z γ).row.1.ch = .mat)
    (hs : SampleGood hd Q ε h p x η)
    (ht : ν₀ ≤ gradesCap hd ε h)
    (hh : MatrixHeaders hd Q ε h p x w η a S z C) :
    MatBudget hd Q ε h p x w η a α₀ S z (C * gradesPrice hd ε h * ν₀) := by
  intro r _ q _
  let T := (S.filter fun γ => L₁ γ = r).filter fun γ => U₂ γ = q
  rw [mul_assoc C]
  refine grades_sum hd ε h T D₁ M₂ (gradesCap_le hd ε h ht) hC ?_
  rintro ⟨k,l,g⟩ hu
  let U := T.filter fun γ => D₁ γ = (k,l,g)
  have hT (γ) (hγ : γ ∈ U) : γ ∈ T := (mem_filter.mp hγ).1
  have hS : U ⊆ S := fun γ hγ => (mem_filter.mp (mem_filter.mp (hT γ hγ)).1).1
  refine matrix_grade hd Q ε h p x w η a v G hx hw U z
    (fun γ hy => hz γ (hS hy)) (fun γ hy => hj γ (hS hy)) hs
    (fun γ hy => (mem_filter.mp (mem_filter.mp (hT γ hy)).1).2)
    (fun γ hy => (mem_filter.mp (hT γ hy)).2) (fun _ hy => (mem_filter.mp hy).2)
    ?_ hC (MatrixHeaders.mono hd Q ε h p x w η a S z hh hS)
  obtain ⟨γ,hγ,e⟩ := mem_image.mp hu
  exact ⟨γ,mem_filter.mpr ⟨hγ,e⟩⟩

include hx hw in
theorem matrix_by_headers
    (hC : 0 ≤ C) (hz : ∀ γ ∈ S, P₀ γ (z γ))
    (hs : SampleGood hd Q ε h p x η)
    (ht : ν₀ ≤ gradesCap hd ε h)
    (hh : MatrixHeaders hd Q ε h p x w η a (matrices x S z) z C) :
    MatBudget hd Q ε h p x w η a α₀ (matrices x S z) z
      (C * gradesPrice hd ε h * ν₀) :=
  matrix_budget hd Q ε h p x w η a v G hx hw (matrices x S z) z hC
    (fun γ hγ => hz γ (mem_filter.mp hγ).1) (fun _ hγ => (mem_filter.mp hγ).2) hs ht hh
end CritFPTAS.CA1V2J.P16.P16K3.ReqDark
end
