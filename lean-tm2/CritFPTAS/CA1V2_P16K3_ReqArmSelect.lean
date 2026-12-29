import CritFPTAS.CA1V2_P16K3_ReqArmReserve
import CritFPTAS.CA1V2_P16K3_ReqArmNorm
import CritFPTAS.CA1V2_P16K3_DemandSlot

/-! Actual scalar readers at one arm. Use the physical incidence for the
charge and the unwired row to index the finite slot menu. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRead.Kernel
open Finset AH ReadoutAsm CA2 SC.Phi SC.Proj SCShort D8 P8 P16 P16K altAgy altNamed altAgyR2
open Probe2Layout Probe2Layout.PTree
open ConcreteC (vEnc vDec)
open scoped Classical
open private DemandSum.tags DemandSum.tags_card DemandSum.atSlot_shape
  from CritFPTAS.CA1V2_P16K3_DemandSlot
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "s₀" => (D0.small hd ε)
local notation "ν₀" => (D0.tube hd ε h)
local notation "K₁" => (qualified hd Q ε h p x w η)

def armMenuBase : ℝ := (d:ℝ) * ((2 * (d+1) + 1 : ℕ) : ℝ) * armPinBase hd ε h

theorem armMenuBase_nn : 0 ≤ armMenuBase hd ε h :=
  mul_nonneg (by positivity) (armPinBase_nn hd ε h)

theorem arm_menu_decay (i : ℕ) (A : List ℕ)
    (T : Finset (D4.Inc d)) (E : D4.Inc d → P7.Entry d)
    (hE : ∀ q ∈ T, P7K.S2w.unw (E q).2 = q)
    (hmem : ∀ q ∈ T, ∃ s, q ∈ D4.atSlot L₀ x w i i none s)
    (hqual : ∀ q ∈ T, K₁ (E q)) (hdem : ∀ q ∈ T, D4.demand q.1)
    (hleg : ∀ q ∈ T, D4.mainLeg q.1 = A)
    (hz : ∀ q ∈ T, q.1.term = .z4)
    (hwin : ∀ q ∈ T, q.1.suppWin.card ≤ CgZ4 hd ε + 2 * q.1.rho)
    (v : D4.Inc d → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hval : ∀ q ∈ T, v q ≤ Real.exp (s₀ * q.1.suppWin.card) *
      Real.exp (ν₀ * q.1.kappa) * Real.exp (4 * s₀ * ((A.length - 1 : ℕ) : ℝ) + 16 * s₀ * q.1.rho) * C) :
    (∑ q ∈ T, armTail hd ε (E q) * v q) * (1+2*((A.length - 1 : ℕ) : ℝ))^2 ≤
      Real.exp (ν₀*((A.length - 1 : ℕ) : ℝ)) *
        (armMenuBase hd ε h * Real.exp (-(3*s₀*((A.length - 1 : ℕ) : ℝ))) * C) := by
  let B := A.map (vDec x.P)
  let U := (univ : Finset (Fin d)) ×ˢ DemandSum.tags x B
  let : NeZero d := ⟨by omega⟩
  let : Nonempty x.V := ⟨x.P.root⟩
  have hex (q) (hq : q ∈ T) : ∃ y ∈ U,
      q ∈ D4.atSlot L₀ x w i i none y.1 ∧ D4.tagOf x q.1 = some y.2 ∧
      q.1.legs = [B.map vEnc] := by
    obtain ⟨s,hs⟩ := hmem q hq
    obtain ⟨P,_,t,ht,hq',hP⟩ := DemandSum.atSlot_shape L₀ x w hs (hdem q hq)
    have hA : A = P.map vEnc := by rw [← hleg q hq,D4.mainLeg,hP]; rfl
    have hB : B = P := by
      simp [B,hA,List.map_map,Function.comp_def,ConcreteC.vDec_vEnc]
    refine ⟨(s,t),mem_product.mpr ⟨mem_univ _,?_⟩,hs,hq',?_⟩
    · rw [hB]; exact ht
    · rw [hB]; exact hP
  choose! c hc hc' using hex
  rw [← sum_fiberwise_of_maps_to (g := c) hc (fun q => armTail hd ε (E q) * v q),sum_mul]
  let r : ℝ := (A.length - 1 : ℕ)
  let Y := Real.exp (ν₀ * r) * (armPinBase hd ε h * Real.exp (-(3*s₀*r)) * C)
  have hY : 0 ≤ Y := by
    have hb := armPinBase_nn hd ε h
    unfold Y
    positivity
  refine le_trans (b := ∑ _y ∈ U, Y) (sum_le_sum ?_) ?_
  · intro y _
    refine arm_slot_decay hd Q ε h p x w η i i none y.1 B y.2 _ E
      (fun q hq => hE q (mem_filter.mp hq).1) ?_
      (fun q hq => hqual q (mem_filter.mp hq).1)
      (fun q hq => hdem q (mem_filter.mp hq).1) (A.length-1) ?_
      (fun q hq => hz q (mem_filter.mp hq).1)
      (fun q hq => hwin q (mem_filter.mp hq).1) v hC
      (fun q hq => hval q (mem_filter.mp hq).1)
    · intro q hq
      rw [← (mem_filter.mp hq).2]
      exact hc' q (mem_filter.mp hq).1
    · intro q hq
      rw [hleg q (mem_filter.mp hq).1]
  · have hu : U.card ≤ d * (2 * (d+1) + 1) := by
      unfold U
      rw [card_product,card_univ,Fintype.card_fin]
      exact Nat.mul_le_mul_left _ (DemandSum.tags_card x _)
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) hY).trans ?_
    unfold Y r armMenuBase
    rw [Nat.cast_mul]
    exact le_of_eq (by ring)

end CritFPTAS.CA1V2J.P16.P16K3.ReqRead.Kernel
end

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqDark
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Proj SCShort D8 P8 P16 P16K altAgy altNamed altAgyR2
open SCProb Predict SC.Words Probe2Layout Probe2Layout.PTree
open altAgy.W2 Principal.Mixed ReqSelf ReqRead ReqRead.Kernel ConcreteD
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (v : ℂ) (α : ℝ) (G : Finset (CanonPart d x.t))
local notation "L₀" => (plan hd Q ε h)
local notation "H₀" => (ReqStop.charge hd Q ε h p x w η α)
local notation "OK₀" => (PlacedRoot hd Q ε h p x w η a v α G)
local notation "ν₀" => (D0.tube hd ε h)
local notation "s₀" => (D0.small hd ε)

theorem selected_window {γ : (CanonComp d x.t)} {z : (Pick d x.t)} (hz : OK₀ γ z) (hj : z.stop = none)
    (hdem : D4.demand z.row.1) :
    z.row.1.suppWin.card ≤ CgZ4 hd ε + 2*z.row.1.rho := by
  have hp : partW hd Q ε h p x w η a v H₀ (canonPart L₀ p z.home) ≠ 0 := by
    rw [show canonPart L₀ p z.home = z.owner from hz.canon z.owner hz.mem]
    exact hz.pos z.owner hz.mem
  have hr : z.row ∈ ReqLayout.back z.home := by rw [(hz.terminal hj).1]; simp
  have hq : z.row ∈ D4.rows z.home.recd := List.mem_of_mem_drop hr
  obtain ⟨B,_,_,hn⟩ :=
    (partW_splive hd Q ε h p x w η a v H₀ hp z.row hq).2 hz.change
  have hc : z.row.1.ch = .phys ∨ z.row.1.ch = .aux := of_decide_eq_true hdem
  exact suppWin_le hd Q ε h p x w η v z.entry
    (hc.imp_right (fun h => Or.inl h)) ⟨B,hn⟩

variable (S : Finset (CanonComp d x.t)) (z : CanonComp d x.t → Pick d x.t)

/-- The only remaining input for one arm and mode is the coefficient
at each specified unwired row, with the dependence on the selected
head displayed explicitly. -/
theorem selected_arm_sum (k : ℕ × List ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hz : ∀ γ ∈ S, OK₀ γ (z γ))
    (hs : ∀ γ ∈ S, (z γ).stop = none ∧ D4.demand (z γ).row.1)
    (hk : ∀ γ ∈ S, armKey (Pick.entry (z γ)) = k)
    (hval : ∀ q ∈ S.image (fun γ => P7K.S2w.unw (z γ).row),
      ∑ γ ∈ S.filter (fun γ => P7K.S2w.unw (z γ).row = q), terminalCoeff hd Q ε h p x w η a α γ (z γ) ≤
        Real.exp (s₀ * q.1.suppWin.card) *
        Real.exp (ν₀ * q.1.kappa) * Real.exp (4 * s₀ * ((k.2.length - 1 : ℕ) : ℝ) + 16 * s₀ * q.1.rho) * C) :
    (∑ γ ∈ S, armTail hd ε (Pick.entry (z γ)) * terminalCoeff hd Q ε h p x w η a α γ (z γ)) * (1+2*((k.2.length - 1 : ℕ) : ℝ))^2 ≤
      Real.exp (ν₀*((k.2.length - 1 : ℕ) : ℝ)) *
        (armMenuBase hd ε h * Real.exp (-(3*s₀*((k.2.length - 1 : ℕ) : ℝ))) * C) := by
  let T := S.image (fun γ => P7K.S2w.unw (z γ).row)
  let V (q : D4.Inc d) : ℝ :=
    ∑ γ ∈ S.filter (fun γ => P7K.S2w.unw (z γ).row = q), terminalCoeff hd Q ε h p x w η a α γ (z γ)
  have hex (q) (hq : q ∈ T) : ∃ γ ∈ S, P7K.S2w.unw (z γ).row = q := mem_image.mp hq
  choose! f hf hf' using hex
  let E : D4.Inc d → P7.Entry d := fun q => Pick.entry (z (f q))
  have hu : ∀ q ∈ T, P7K.S2w.unw (E q).2 = q := hf'
  have he :
      ∑ γ ∈ S, armTail hd ε (Pick.entry (z γ)) * terminalCoeff hd Q ε h p x w η a α γ (z γ) =
      ∑ q ∈ T, armTail hd ε (E q) * V q := by
    have ht (γ) (hγ : γ ∈ S) : P7K.S2w.unw (z γ).row ∈ T :=
      mem_image_of_mem (fun y => P7K.S2w.unw (z y).row) hγ
    refine (sum_fiberwise_of_maps_to (g := fun γ => P7K.S2w.unw (z γ).row) ht
      (fun γ => armTail hd ε (Pick.entry (z γ)) *
        terminalCoeff hd Q ε h p x w η a α γ (z γ))).symm.trans ?_
    refine sum_congr rfl fun q hq => ?_
    unfold V
    rw [mul_sum]
    refine sum_congr rfl fun γ hγ => ?_
    have h0 : P7K.S2w.unw (z γ).row = P7K.S2w.unw (E q).2 := (mem_filter.mp hγ).2.trans (hu q hq).symm
    have h1 := congrArg (fun u => armTail hd ε ((E q).1,u) * terminalCoeff hd Q ε h p x w η a α γ (z γ)) h0
    exact h1
  rw [he]
  refine arm_menu_decay (C:=C) hd Q ε h p x w η k.1 k.2 T E hu ?_
    (fun q hq => (hz _ (hf q hq)).admissible) ?_ ?_ ?_ ?_ V hC hval
  · intro q hq
    have hslot := ((hz _ (hf q hq)).terminal (hs _ (hf q hq)).1).2
    unfold rawSlot at hslot
    have hp : (z (f q)).row.1.pos = (z (f q)).home.recd.base.tmark :=
      (P7K.S1.Geo.atSlot_shape x w hslot).2.1
    have hx : k.1 = (z (f q)).home.recd.base.tmark :=
      (congrArg Prod.fst (hk _ (hf q hq))).symm.trans hp
    refine ⟨(z (f q)).home.recd.base.tslot,?_⟩
    rw [hx]
    rw [hf' q hq] at hslot
    exact hslot
  · intro q hq
    rw [← hf' q hq]
    exact (hs _ (hf q hq)).2
  · intro q hq
    rw [← hf' q hq]
    exact congrArg Prod.snd (hk _ (hf q hq))
  · intro q hq
    rw [← hf' q hq]
    exact (hz _ (hf q hq)).change
  · intro q hq
    rw [← hf' q hq]
    exact selected_window hd Q ε h p x w η a v α G
      (hz _ (hf q hq)) (hs _ (hf q hq)).1 (hs _ (hf q hq)).2

local notation "c₈" => (cZ8 hd ε (CgZ4 hd ε))

/-- Assemble the scalar arm budget directly from the unintegrated G5
estimate and the sum per fixed unwired row. The quadratic dependence on
the first length occurs only on the G5 side. -/
theorem armBudget_of_raw {ι : Type*} (I : Finset ι) (mode : (CanonComp d x.t) → ι)
    (Λ : ι → Type*) (T : ∀ i, Finset (Λ i)) (key : ∀ i, Λ i → ℕ × List ℕ)
    (ρ μ F : ∀ i, Λ i → ℝ) (r : ι → ℕ) (B A : ι → ℝ) {C E : ℝ}
    (hz : ∀ γ ∈ S, OK₀ γ (z γ))
    (hs : ∀ γ ∈ S, (z γ).stop = none ∧ D4.demand (z γ).row.1)
    (hI : ∀ γ ∈ S, mode γ ∈ I) (hE : 0 ≤ E)
    (hB : ∀ i ∈ I, 0 ≤ B i) (hA : ∀ i ∈ I, 0 ≤ A i)
    (hρ : ∀ i ∈ I, ∀ u ∈ T i, 0 ≤ ρ i u)
    (hF : ∀ i ∈ I, ∀ u ∈ T i, 0 ≤ F i u)
    (hlen : ∀ i ∈ I, ∀ u ∈ T i, (key i u).2.length - 1 = r i)
    (hcap : ∀ i ∈ I, ∀ k, ∑ u ∈ (T i).filter (fun u => key i u = k), ρ i u ≤ B i)
    (hden : ∀ i ∈ I, ∀ u ∈ T i, ((d : ℝ)^(r i))⁻¹ * ρ i u ≤ B i * μ i u)
    (hpin : ∀ i ∈ I, ∑ u ∈ T i, μ i u * (F i u) ^ 2 ≤
      (A i * (1 + 2*(r i:ℝ))^2)^2 * E)
    (hC : ∑ i ∈ I, Real.exp (-(c₈/4 * (r i:ℝ))) * B i *
      (armMenuBase hd ε h * Real.exp (-(3*s₀*(r i:ℝ))) * A i) ≤ C)
    (hval : ∀ k ∈ S.image (fun γ => armKey (Pick.entry (z γ))), ∀ i ∈ I,
      let R := (S.filter (fun γ => armKey (Pick.entry (z γ)) = k)).filter (fun γ => mode γ = i)
      ∀ q ∈ R.image (fun γ => P7K.S2w.unw (z γ).row),
        ∑ γ ∈ R.filter (fun γ => P7K.S2w.unw (z γ).row = q), terminalCoeff hd Q ε h p x w η a α γ (z γ) ≤
        Real.exp (s₀ * q.1.suppWin.card) * Real.exp (ν₀ * q.1.kappa) *
          Real.exp (4 * s₀ * ((k.2.length - 1 : ℕ) : ℝ) + 16 * s₀ * q.1.rho) *
          ∑ u ∈ (T i).filter (fun u => key i u = k), ρ i u * F i u) :
    ArmBudget hd Q ε h p x w η a α S z C E := by
  let K : Finset (ℕ × List ℕ) :=
    S.image (fun γ => armKey (Pick.entry (z γ))) ∪ I.biUnion (fun i => (T i).image (key i))
  let P := fun n : ℕ => (1 + 2*(n:ℝ))^2
  let Y := fun n : ℕ => armMenuBase hd ε h * Real.exp (-(3*s₀*(n:ℝ)))
  have hp (n) : 0 < P n := by unfold P; positivity
  have hy (n) : 0 ≤ Y n := mul_nonneg (armMenuBase_nn ..) (Real.exp_pos _).le
  let F' := fun i (u : Λ i) => Y (r i) / P (r i) * F i u
  refine armBudget_of_pins (C:=C) (E:=E) hd Q ε h p x w η a α S z I mode K Λ T key ρ μ F' r B
    (fun i => Y (r i) * A i) hI (fun _ hγ => mem_union_left _ (mem_image_of_mem _ hγ))
    hE hB (fun i hi => mul_nonneg (hy _) (hA i hi)) hρ ?_ hlen
    (fun i hi k _ => hcap i hi k) hden ?_ hC ?_
  · intro i hi u hu
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_image_of_mem _ hu⟩)
  · intro i hi
    have he : ∑ u ∈ T i, μ i u * F' i u ^ 2 =
        (Y (r i) / P (r i))^2 * ∑ u ∈ T i, μ i u * F i u ^ 2 := by
      rw [mul_sum]
      exact sum_congr rfl fun u _ => by unfold F'; ring
    rw [he]
    refine (mul_le_mul_of_nonneg_left (hpin i hi) (sq_nonneg _)).trans ?_
    change (Y (r i) / P (r i))^2 * ((A i * P (r i))^2 * E) ≤ _
    have hh := (hp (r i)).ne'
    rw [← mul_assoc,← mul_pow,← mul_assoc,div_mul_eq_mul_div,div_mul_cancel₀ _ hh]
  · intro k hk i hi
    let R := (S.filter (fun γ => armKey (Pick.entry (z γ)) = k)).filter (fun γ => mode γ = i)
    let V := ∑ u ∈ (T i).filter (fun u => key i u = k), ρ i u * F i u
    let n := k.2.length - 1
    have hv : 0 ≤ V := sum_nonneg fun u hu =>
      mul_nonneg (hρ i hi u (mem_filter.mp hu).1) (hF i hi u (mem_filter.mp hu).1)
    have ht (γ) (hγ : γ ∈ R) := (mem_filter.mp (mem_filter.mp hγ).1).1
    have hh := selected_arm_sum hd Q ε h p x w η a v α G R z k hv
      (fun γ hγ => hz γ (ht γ hγ)) (fun γ hγ => hs γ (ht γ hγ))
      (fun γ hγ => (mem_filter.mp (mem_filter.mp hγ).1).2) (hval k hk i hi)
    have he : ∑ u ∈ (T i).filter (fun u => key i u = k), ρ i u * F' i u =
        Y n / P n * V := by
      unfold V
      rw [mul_sum]
      refine sum_congr rfl fun u hu => ?_
      have hm : n = r i := by
        unfold n
        rw [← (mem_filter.mp hu).2]
        exact hlen i hi u (mem_filter.mp hu).1
      rw [hm]
      unfold F'
      ring
    rw [he]
    refine ((le_div_iff₀ (hp n)).mpr hh).trans ?_
    change Real.exp (ν₀ * (n:ℝ)) * (Y n * V) / P n ≤ _
    exact le_of_eq (by ring)

end CritFPTAS.CA1V2J.P16.P16K3.ReqDark
end
