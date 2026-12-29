import CritFPTAS.CA1V2_P16K3_ReqGrouped

/-! Directional scalar labels can be grouped by the issuing pivot and
main arm. The switch and radius discounts stay inside each group. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRead.Kernel
open Finset AH ReadoutAsm CA2 SC.Phi SC.Proj SCShort D8 P8 P16 P16K altAgy altNamed altAgyR2
open Probe2Layout Probe2Layout.PTree
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (ht : 1 ≤ x.t) (w : Word d x.t)
  (hw : (x.P.bareRun w).isSome) (η : D6.Sample (plan hd Q ε h) p x) (b : ℕ → ℝ)
local notation "L₀" => (plan hd Q ε h)
local notation "L₁" => (ShortLabel (d-1))
local notation "U₁" => (W2.CanonPart d x.t)
local notation "a₀" => (P7.ask x w hd)
local notation "L₂" => (ReqRich.label hd Q ε h p x)
local notation "V₁" => (menuPrice hd Q ε h x w)
local notation "E₀" => (edgePrice hd Q ε h p x w)
local notation "a₂" => (aZ2 hd ε)
local notation "c₈" => (cZ8 hd ε (CgZ4 hd ε))
local notation "K₁" => (qualified hd Q ε h p x w η)
local notation "R₁" => (actualLabel hd Q ε h p x w)

open private altAgyR2.unionLen_singleton_em from CritFPTAS.CA1V2_P16_alt_agyR2_Z4Edge
local notation "A₁" => (atom hd Q ε h p x w)
local notation "I₁" => (incidence hd Q ε h p x w)

def armKey (e : P7.Entry d) := (e.2.1.pos, D4.mainLeg e.2.1)

theorem scalar_label {a : D8.Request x} {ℓ : L₁} (hs : D4.demand a.inc.1)
    (hl : L₂ a = some ℓ) :
    ∃ z, ℓ.routes = [z] ∧ D8.arm x (D8.tree x a) z = some (D4.mainLeg a.inc.1) ∧
      ℓ.gDist = (a.inc.1.alt.map Prod.fst).getD 0 := by
  have hc : a.inc.1.ch = .phys ∨ a.inc.1.ch = .aux := of_decide_eq_true hs
  have hm : a.inc.1.ch ≠ .mat := by rcases hc with h|h <;> rw [h] <;> decide
  have hnew : ¬ ∃ z γ, ReqRich.fresh hd Q ε h p x a z γ := by
    rintro ⟨z,γ,hz⟩
    exact hm hz.1
  rw [ReqRich.label,dif_neg hnew] at hl
  obtain ⟨z,hz,hℓ⟩ : ∃ z, D8.arm x (D8.tree x a) z = some (D4.mainLeg a.inc.1) ∧
      ℓ = rowShortLabel hd Q ε h p x (D8.tree x a) a.inc.1 z := by
    unfold reqShortLabel at hl
    dsimp only at hl
    rcases hc with hq|hq <;> rw [hq] at hl <;> dsimp only at hl <;>
      split at hl
    · rename_i hz
      exact ⟨_, hz.choose_spec.2, (Option.some.inj hl).symm⟩
    · contradiction
    · rename_i hz
      exact ⟨_, hz.choose_spec.2, (Option.some.inj hl).symm⟩
    · contradiction
  rw [hℓ]
  refine ⟨z,?_,hz,(ReqRich.row_switch hd Q ε h p x _ _ z).2⟩
  unfold rowShortLabel
  dsimp only
  cases a.inc.1.alt <;> simp [hm,ShortLabel.routes]

theorem arm_data {e : P7.Entry d} (he : K₁ e) (hs : D4.demand e.2.1) :
    (R₁ e).routes[0]?.bind (D8.arm x (D8.tree x (a₀ e))) = some (armKey e).2 ∧
    (R₁ e).m0 + 1 = (armKey e).2.length - 1 ∧
    (R₁ e).gDist = (e.2.1.alt.map Prod.fst).getD 0 := by
  obtain ⟨ℓ,hℓ,_⟩ := he.2.2
  rw [actualLabel,hℓ,Option.getD_some]
  obtain ⟨z,hz,ha,hg⟩ := scalar_label hd Q ε h p x hs hℓ
  refine ⟨?_,?_,hg⟩
  · rw [hz]
    exact ha
  · change ℓ.m0 + 1 = (D4.mainLeg (a₀ e).inc.1).length - 1
    rw [ShortLabel.m0,hz,altAgyR2.unionLen_singleton_em,altAgyR2.arm_length_eq x _ ha]
    omega

theorem atom_arm_eq {e e' : P7.Entry d}
    (he : K₁ e) (he' : K₁ e') (hs : D4.demand e.2.1) (hs' : D4.demand e'.2.1)
    (hA : A₁ e = A₁ e') : armKey e = armKey e' := by
  obtain ⟨hk,hl,hρ⟩ := (show key e = key e' ∧ R₁ e = R₁ e' ∧ e.2.1.rho = e'.2.1.rho from
    by simpa only [atom,Prod.mk.injEq] using hA)
  have hp : e.2.1.pos = e'.2.1.pos := congrArg Prod.fst hk
  have hslot : e.2.1.slot = e'.2.1.slot := by
    rw [(key_slot hd Q ε h p x w η he).1,(key_slot hd Q ε h p x w η he').1,hk]
  have hi := directional_index_eq hd x w e e' he.1 he'.1 hp hslot
  have ht : D8.tree x (a₀ e) = D8.tree x (a₀ e') := by
    have hρ' : (a₀ e).inc.1.rho = (a₀ e').inc.1.rho := hρ
    rw [D8.tree,D8.tree,hi,hρ']
    rfl
  have ha := (arm_data hd Q ε h p x w η he hs).1
  rw [ht,hl] at ha
  exact Prod.ext hp (Option.some.inj (ha.symm.trans (arm_data hd Q ε h p x w η he' hs').1))

def armPrice (k : ℕ × List ℕ) : ℝ :=
  Real.exp (-(c₈ * ((k.2.length - 1 : ℕ) : ℝ))) * ((d:ℝ)^(k.2.length - 1))⁻¹

def armResidue (a : Atom d) : ℝ :=
  Real.exp (-(c₈ / 2 * a.2.1.gDist + a₂ / 4 * a.2.2))

def armTail (e : P7.Entry d) : ℝ :=
  Real.exp (-(c₈ / 2 * (((e.2.1.alt.map Prod.fst).getD 0 : ℕ) : ℝ) + a₂ / 4 * e.2.1.rho))

theorem armPrice_nn (k : ℕ × List ℕ) : 0 ≤ armPrice hd ε k := by
  unfold armPrice
  positivity

theorem armTail_eq {e : P7.Entry d} (he : K₁ e) (hs : D4.demand e.2.1) :
    armResidue hd ε (A₁ e) = armTail hd ε e := by
  simp only [armResidue,atom,armTail,(arm_data hd Q ε h p x w η he hs).2.2]

theorem factor_discount {e : P7.Entry d} (he : K₁ e) (hs : D4.demand e.2.1) :
    atomDiscount hd ε (A₁ e) =
      (d * Real.exp c₈) * armPrice hd ε (armKey e) * (armResidue hd ε (A₁ e)) ^ 2 := by
  have hlen := (arm_data hd Q ε h p x w η he hs).2.1
  have hd₀ : (d:ℝ) ≠ 0 := (by exact_mod_cast (by omega : (0:ℕ) < d) : (0:ℝ) < d).ne'
  simp only [atomDiscount,atom,armPrice,armResidue,← hlen,pow_succ,mul_inv,Nat.cast_add,Nat.cast_one]
  rw [show -(c₈ * (((R₁ e).m0:ℝ) + (R₁ e).gDist) + a₂ / 2 * (e.2.1.rho:ℝ)) =
    c₈ + -(c₈ * (((R₁ e).m0:ℝ) + 1)) + 2 * -(c₈ / 2 * (R₁ e).gDist + a₂ / 4 * e.2.1.rho)
    by ring, Real.exp_add, Real.exp_add,two_mul,Real.exp_add]
  field_simp

variable {ι α β : Type*}

theorem fibre_expand [DecidableEq α] (S : Finset ι) (A : ι → α)
    (F : ι → ℝ) (c : α → ℝ) :
    (∑ a ∈ S.image A, c a * (∑ i ∈ S.filter (fun i => A i = a), F i)^2) =
      ∑ i ∈ S, c (A i) * F i * ∑ j ∈ S.filter (fun j => A j = A i), F j := by
  rw [← sum_fiberwise_of_maps_to (s := S) (t := S.image A) (g := A)
    (fun _ hi => mem_image_of_mem A hi)]
  refine sum_congr rfl fun a ha => ?_
  rw [sq,← mul_assoc,mul_sum]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]; ring

theorem coarsen_sq [DecidableEq α] [DecidableEq β]
    (S : Finset ι) (A : ι → α) (B : ι → β) (F : ι → ℝ)
    (c : α → ℝ) (q : β → ℝ) (r : α → ℝ)
    (hF : ∀ i ∈ S, 0 ≤ F i) (hq : ∀ b, 0 ≤ q b) (hr : ∀ a, 0 ≤ r a)
    (h : ∀ i ∈ S, ∀ j ∈ S, A i = A j → B i = B j)
    (he : ∀ i ∈ S, c (A i) = q (B i) * (r (A i)) ^ 2) :
    (∑ a ∈ S.image A, c a * (∑ i ∈ S.filter (fun i => A i = a), F i)^2) ≤
      ∑ b ∈ S.image B, q b * (∑ i ∈ S.filter (fun i => B i = b), r (A i) * F i)^2 := by
  rw [fibre_expand,fibre_expand]
  refine sum_le_sum fun i hi => ?_
  rw [he i hi]
  have hs : S.filter (fun j => A j = A i) ⊆ S.filter (fun j => B j = B i) := by
    intro j hj
    obtain ⟨hj,hji⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hj,h j hj i hi hji⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hs (fun j hj _ =>
      mul_nonneg (hr _) (hF j (mem_filter.mp hj).1)))
    (mul_nonneg (hq _) (mul_nonneg (hr _) (hF i hi))))
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun j hj => le_of_eq ?_
  rw [(mem_filter.mp hj).2]
  ring

def scalarTotal : ℝ := total hd ε h * d * (d * Real.exp c₈)

theorem scalarTotal_nn : 0 ≤ scalarTotal hd ε h :=
  mul_nonneg (mul_nonneg (total_nn ..) (Nat.cast_nonneg _))
    (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)

def armSquare (S : Finset ι) (E : ι → P7.Entry d) (F : ι → ℝ) :=
  ∑ k ∈ S.image (fun i => armKey (E i)), armPrice hd ε k *
    (∑ i ∈ S.filter (fun i => armKey (E i) = k), armTail hd ε (E i) * F i)^2

theorem armSquare_nn (S : Finset ι) (E : ι → P7.Entry d) (F : ι → ℝ) :
    0 ≤ armSquare hd ε S E F := sum_nonneg fun _ _ => mul_nonneg (armPrice_nn ..) (sq_nonneg _)

include ht hw in
/-- Directional scalar Cauchy inequality with all menu variables grouped
by the pivot and main arm. The constant is independent of the input. -/
theorem grouped_scalar_sq (hb : Fits hd Q ε h x w b)
    (G : Finset U₁) (hG : ∀ u ∈ G, emission x u)
    (S : Finset ι) (E : ι → P7.Entry d) (hE : ∀ i ∈ S, K₁ (E i))
    (hs : ∀ i ∈ S, D4.demand (E i).2.1) (F : ι → ℝ) (hF : ∀ i ∈ S, 0 ≤ F i) :
    (∑ i ∈ S, F i * I₁ G (E i)) ^ 2 ≤
      scalarTotal hd ε h * G.card * armSquare hd ε S E F := by
  have hn : 0 ≤ total hd ε h * d * G.card :=
    mul_nonneg (mul_nonneg (total_nn ..) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hq (k) : 0 ≤ (d * Real.exp c₈) * armPrice hd ε k :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) (armPrice_nn ..)
  have hh := coarsen_sq S (fun i => A₁ (E i)) (fun i => armKey (E i)) F
    (atomDiscount hd ε) (fun k => (d * Real.exp c₈) * armPrice hd ε k) (armResidue hd ε)
    hF hq (fun _ => (Real.exp_pos _).le)
    (fun i hi j hj => atom_arm_eq hd Q ε h p x w η (hE i hi) (hE j hj) (hs i hi) (hs j hj))
    (fun i hi => factor_discount hd Q ε h p x w η (hE i hi) (hs i hi))
  refine ((grouped_sq hd Q ε h p x ht w hw η b hb G hG S E hE F hF).trans
    (mul_le_mul_of_nonneg_left hh hn)).trans_eq ?_
  unfold scalarTotal armSquare
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have heq : (∑ i ∈ S.filter (fun i => armKey (E i) = k),
      armResidue hd ε (A₁ (E i)) * F i) =
      ∑ i ∈ S.filter (fun i => armKey (E i) = k), armTail hd ε (E i) * F i := by
    refine sum_congr rfl fun i hi => ?_
    have hi' := (mem_filter.mp hi).1
    rw [armTail_eq hd Q ε h p x w η (hE i hi') (hs i hi')]
  rw [heq]
  ring

local notation "s₀" => (D0.small hd ε)
local notation "β₀" => (D0.tube hd ε h)

/-- The menu decay remains fixed when the positive trajectory tilt decreases. -/
def armExponent : ℝ := min (s₀ / 16) (c₈ / 4)

local notation "α₀" => (armExponent hd ε)

include h in
theorem armExponent_pos : 0 < α₀ :=
  lt_min (div_pos (D0.small_pos hd h) (by norm_num))
    (div_pos (cZ8_pos hd ε _) (by norm_num))

theorem radius_slack_fixed : 2 * s₀ + β₀ + α₀ ≤ a₂ / 4 := by
  have hc : 0 < (D0.cap hd ε : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 97) (D0.cap_ge hd ε)
  have hl := ConcreteCA1.L.log_pos_of_two_le hd
  have hm : 3 * s₀ ≤ a₂ / 4 := by
    unfold D0.small aZ2
    field_simp
    linarith only [hl,mul_le_mul_of_nonneg_right (beta_le_tiny_log hd ε h) hc.le,mul_pos hl hc]
  have ha : α₀ ≤ s₀ / 16 := min_le_left _ _
  linarith only [tube_le_small_div_16 hd ε h,D0.small_pos hd h,ha,hm]

theorem radius_slack : 2 * s₀ + 2 * β₀ ≤ a₂ / 4 := by
  have ha : β₀ ≤ α₀ := le_min (tube_le_small_div_16 hd ε h)
    (by linarith only [D0.tube_pos hd ε h,tube_le_cZ8 hd ε h])
  linarith only [ha,radius_slack_fixed hd ε h]

theorem armTail_tilt (e : P7.Entry d) (hz : e.2.1.term = .z4)
    (hwin : e.2.1.suppWin.card ≤ CgZ4 hd ε + 2 * e.2.1.rho) :
    Real.exp (s₀ * e.2.1.suppWin.card) * Real.exp (β₀ * e.2.1.kappa) * armTail hd ε e ≤
      Real.exp (s₀ + s₀ * CgZ4 hd ε) * Real.exp (β₀ * e.2.1.traj) *
        Real.exp (-(α₀ * (((e.2.1.alt.map Prod.fst).getD 0 : ℕ) : ℝ))) *
        Real.exp (-(α₀ * e.2.1.rho)) := by
  set g : ℕ := (e.2.1.alt.map Prod.fst).getD 0 with heq
  have hk : e.2.1.kappa ≤ e.2.1.traj + g + e.2.1.rho + 2 := by
    unfold g
    cases ha : e.2.1.alt <;> simp [RowD.kappa,hz,ha] <;> omega
  have hk' := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hk) (D0.tube_pos hd ε h).le
  have hg' := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hwin) (D0.small_pos hd h).le
  have ha : β₀ + α₀ ≤ c₈ / 2 := by
    have hl : α₀ ≤ c₈ / 4 := min_le_right _ _
    linarith only [hl,D0.tube_pos hd ε h,tube_le_cZ8 hd ε h]
  have hb : 2 * β₀ ≤ s₀ := by linarith only [tube_le_small_div_16 hd ε h,D0.small_pos hd h]
  rw [armTail,← heq]
  simp only [← Real.exp_add,Real.exp_le_exp]
  push_cast at hk' hg'
  linarith only [hk',hg',hb,mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) g),
    mul_le_mul_of_nonneg_right (radius_slack_fixed hd ε h) (Nat.cast_nonneg (α:=ℝ) e.2.1.rho)]

end CritFPTAS.CA1V2J.P16.P16K3.ReqRead.Kernel
