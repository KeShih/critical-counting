import CritFPTAS.CA1V2_P16K3_ReqRoleArc
import CritFPTAS.CA1V2_P16K3_ReqFineLocal
import CritFPTAS.CA1V2_P16K3_ReqForeSum
import CritFPTAS.CA1V2_P16K3_TimeForeG10

/-! Measures on the common finite row carrier. Only rows occurring at a
coordinate in the actual fibre receive mass at that coordinate. -/
noncomputable section
namespace CritFPTAS.CA1V2J
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words SCProb P16.Predict
open P16 P16K P16.P16K3
open P16K2Skeptic.DartCX
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)

namespace D0.Time
local notation "χ₀" => (SCB25.KBDTol.χ (D0.tolerance hd ε h))
local notation "F₀" => (foreSq hd ε h)

private theorem foreSq_pos_req : 0 < F₀ := by
  have hc := (D0.tolerance_pos hd ε h).1
  have hu := D0.envelope_pos hd ε h
  unfold foreSq
  positivity

theorem reqScale_ge : 1 ≤ reqScale hd ε h :=
  le_add_of_nonneg_right (div_nonneg (D0.tolerance_pos hd ε h).1.le
    (foreSq_pos_req hd ε h).le)

theorem req_coef : ReqRead.rate hd ε h ^ 2 * ReqRead.coef hd ε h = χ₀ / 256 := by
  have hc := ReqRead.coef_pos hd ε h
  have ht := (D0.tolerance_pos hd ε h).1
  unfold ReqRead.rate
  rw [Real.sq_sqrt (by positivity)]
  field_simp
  ring

theorem reqScale_bound :
    ReqRead.rate hd ε h ^ 2 * ReqRead.coef hd ε h ≤ F₀ * reqScale hd ε h := by
  have hf := foreSq_pos_req hd ε h
  rw [req_coef,reqScale,mul_add,mul_one,mul_comm F₀ (χ₀ / F₀),div_mul_cancel₀ _ hf.ne']
  linarith only [hf,(D0.tolerance_pos hd ε h).1]
end D0.Time

namespace P16.P16K3.ReqRole.Mode.Pool
open altAgy altAgy.W2 altAgyR2 ConcreteD ReqLand

local notation "R₀" => (ReqFore.μ hd ε h)

/-- Fixed offset and fixed role determine the forecast name and its
word. Sum over all available slots at this pivot exactly once. -/
private theorem fixed_pivot {L : Plan d} {x : Instc d} {w : Word d x.t}
    {M : Mode} (hf : M.ch = .fore) (j : Fin x.t) (S : Finset (D4.Inc d))
    (hs : ∀ q ∈ S, core q = q ∧ M.Shape L x w q ∧ q.1.pos = j.val) :
    ∑ q ∈ S, R₀ q ≤ 1 := by
  let wd := j.val - M.offset
  let T := ReqFore.menu L x w wd j.val (M.nm d wd)
  have ht : S ⊆ univ.biUnion T := by
    intro q hq
    obtain ⟨hfix,hshape,hpos⟩ := hs q hq
    obtain ⟨s,hslot⟩ := hshape.slot
    rw [hfix,hpos] at hslot
    have hch := hshape.ch.trans hf
    have hr := (P7K.S3w.atSlot_facts hslot).2.2.2.2
    have ho : Joint.offered q = q := by
      simp [Joint.offered, Joint.plain, ReqLayout.scal, D4.eraseRow, D4.eraseOut,
        Joint.eraseMatrix, D4.demand, hch, hr.out]
    refine mem_biUnion.mpr ⟨s,mem_univ _,mem_filter.mpr ⟨?_,hch⟩⟩
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨q,hslot,ho⟩)
  refine (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => ReqFore.μ_nn ..)).trans ?_
  exact (SCArms.N.geo_cnt_sum_biUnion_le univ T R₀ (ReqFore.μ_nn hd ε h)).trans
    (ReqFore.μ_mass hd ε h x w L wd j.val (M.nm d wd))

variable {ι : Type} {U : Finset (D4.Inc d)}

theorem fixed_menu {L : Plan d} {x : Instc d} {w : Word d x.t}
    {B : Finset (D4.Inc d)} {M : Mode} (hU : ∀ q ∈ U, q.1.pos < x.t)
    (hfix : ∀ q ∈ U, core q = q) (hsub : B ⊆ U)
    (hl : ∀ q ∈ B, Supported x w q ∧ M.Shape L x w q) :
    M.Menu L x w (pivot x U hU) Subtype.val (fun z => mass M B R₀ z.val) := by
  refine mass_menu hU hfix hl (fun _ _ => ReqFore.μ_nn ..) ?_
  intro hf j
  refine fiber_le hU j (fun S hs => fixed_pivot hd ε h (L := L) (w := w) hf j S ?_)
  intro q hq
  obtain ⟨hq',he⟩ := hs q hq
  exact ⟨hfix q (hsub hq'),(hl q hq').2,he⟩

section Actual

variable (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "u₀" => (Stop.jointUnits hd Q ε h p x (shifted_mark hd) (shifted_slope hd))
local notation "E₀" => (scoreEOf hd Q ε h p x u₀ w η a)
local notation "V₀" => (ReqFine.vtx hd Q ε h p x w η)
local notation "F₀" => (D0.Time.foreSq hd ε h)

theorem measure_sq (ht : 1 ≤ x.t) (hU : ∀ q ∈ U, q.1.pos < x.t)
    (hw : (x.P.bareRun w).isSome) {M : Mode} {μ : ↥U → ℝ}
    (hm : M.Menu L₀ x w (pivot x U hU) Subtype.val μ) (hf : M.ch = .fore) :
    ∑ z, μ z * (V₀ z.val)^2 ≤ F₀ * (D0.Time.reqScale hd ε h * E₀) := by
  have hv := ReqFore.root_sq hd Q ε h p x w η a ht hw
  have hn : 0 ≤ ReqRead.rate hd ε h ^ 2 * ReqRead.coef hd ε h * E₀ :=
    le_trans (sum_nonneg fun z _ => sq_nonneg _) hv
  have hE : 0 ≤ E₀ := nonneg_of_mul_nonneg_right hn
    (mul_pos (pow_pos (ReqRead.rate_pos hd ε h) _) (ReqRead.coef_pos hd ε h))
  refine TimeGeo.forecast_moment (pivot x U hU) μ (fun z _ => V₀ z.val)
    (ReqFore.root hd Q ε h p x w η) hm.nn ?_ (hm.fore hf) ?_
  · intro z hz
    have hch := (hm.live z hz).2.1.ch.trans hf
    have hpos : z.val.1.pos < x.t+1 := Nat.lt_succ_of_lt (hU _ z.property)
    refine ⟨ReqFine.vtx_nn ..,le_of_eq ?_⟩
    rw [ReqFine.vtx,if_pos hch,ReqFine.pivot,D6.atFin,dif_pos hpos]
    rfl
  · rw [← mul_assoc]
    exact hv.trans (mul_le_mul_of_nonneg_right (D0.Time.reqScale_bound hd ε h) hE)

/-- An arbitrary family of label vectors supplies all coordinate menus
simultaneously. The terminal measure is exact at every represented row. -/
theorem measure_menu (ht : 1 ≤ x.t) (hU : ∀ q ∈ U, q.1.pos < x.t)
    (hfix : ∀ q ∈ U, core q = q) (hw : (x.P.bareRun w).isSome)
    (C : ι → Mode) (A : Finset (ι → ↥U))
    (hs : ∀ ℓ ∈ A, ∀ i, Supported x w (ℓ i).val ∧ (C i).Shape L₀ x w (ℓ i).val) :
    ∃ μ : ι → ↥U → ℝ,
      (∀ i, (C i).Menu L₀ x w (pivot x U hU) Subtype.val (μ i)) ∧
      (∀ ℓ ∈ A, ∀ i, μ i (ℓ i) = ReqFine.μ hd ε h (ℓ i).val) ∧
      (∀ i, (C i).ch = .fore → ∑ z, μ i z * (V₀ z.val)^2 ≤
        F₀ * (D0.Time.reqScale hd ε h * E₀)) := by
  let B (i : ι) := A.image (fun ℓ => (ℓ i).val)
  let μ (i : ι) (z : ↥U) := mass (C i) (B i) R₀ z.val
  have hm (i) : (C i).Menu L₀ x w (pivot x U hU) Subtype.val (μ i) := by
    refine fixed_menu hd ε h (B := B i) hU hfix ?_ ?_
    · intro q hq
      obtain ⟨ℓ,_,rfl⟩ := mem_image.mp hq
      exact (ℓ i).property
    · intro q hq
      obtain ⟨ℓ,hℓ,rfl⟩ := mem_image.mp hq
      exact hs ℓ hℓ i
  refine ⟨μ,hm,?_,fun i => measure_sq hd Q ε h p x w η a ht hU hw (hm i)⟩
  intro ℓ hℓ i
  have hi : (ℓ i).val ∈ B i := mem_image_of_mem _ hℓ
  have he := (hs ℓ hℓ i).2
  simp only [μ,mass,if_pos hi,ReqFine.μ,he.ch,he.length,nominal]

end Actual
end P16.P16K3.ReqRole.Mode.Pool
end CritFPTAS.CA1V2J
end
