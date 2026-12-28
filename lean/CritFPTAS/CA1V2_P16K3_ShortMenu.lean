import CritFPTAS.CA1V2_P16K3_ShortWeight
import CritFPTAS.CA1V2_P16K3_ShortForm
import CritFPTAS.CA1V2_P16_alt_agy_OptShortErrGeom

/-! The physical terminal of a short row. Static terms keep their upstream
weight, corrections retain a square-summable directional screen. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ShortForm
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words ConcreteD
open P16 altAgy altAgy.W2 altAgy.ShiftedN15 altAgyR2 SCStops
open ConcreteC (vEnc)
open private altAgy.ShortGeo.unit_eq altAgy.ShortGeo.u2Val altAgy.ShortGeo.u2Val_zero from
  CritFPTAS.CA1V2_P16_alt_agy_OptShortErrGeom
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4096

def withTerm {d : ℕ} (L : Plan d) (r : RowD) (c : CTerm) : RowD :=
  {r with term := c, qry := if c = .u2lo then D4.lowRange L r else r.qry}

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
  (hδ : D0.markLoss hd ≤ δcapSh hd) (hM : M_sh hd = D0.stopSlope hd)
  (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
  (hw : (x.P.bareRun w).isSome) (hs : SampleGood hd Q ε h p x η)
local notation "L₀" => (plan hd Q ε h)
local notation "D₀" => (D6.observed x L₀ p η)
local notation "α₀" => (auxSrc hd Q ε h x w (D6.Draw.status D₀))
local notation "ι₀" => (StopsSrc.ι α₀)
local notation "A₀" => (D6.actual x w L₀ (D6.Draw.status D₀))
local notation "U₀" => (MarkerScale.energy hd Q ε h p x w η)
local notation "t₀" => (fun i : ι₀ => Stop.issuerTime (Subtype.val i))
local notation "τ₀" => (D0.tube hd ε h)

def screenAt (b : Fin (x.t+1)) : ℝ :=
  Real.sqrt (∑ i ∈ (@univ ι₀ (α₀).fι).filter (fun i => t₀ i = b), U₀ i)

local notation "H₀" => (screenAt hd Q ε h p x w η)

theorem screenAt_nn (b : Fin (x.t+1)) : 0 ≤ H₀ b := Real.sqrt_nonneg _

theorem screenAt_sq_sum (a : D7.Cover L₀ p x) (ht : 1 ≤ x.t)
    (hw' : (x.P.bareRun w).isSome) :
    ∑ b, H₀ b ^ 2 ≤ MarkerScale.coef hd ε h *
      scoreEOf hd Q ε h p x (units hd Q ε h p x) w η a := by
  refine le_trans (le_of_eq ?_) (MarkerScale.energy_sum hd Q ε h p x w η a ht hw')
  have he (b : Fin (x.t+1)) : H₀ b ^ 2 =
      ∑ i ∈ (@univ ι₀ (α₀).fι).filter (fun i => t₀ i = b), U₀ i :=
    Real.sq_sqrt (sum_nonneg fun i _ => MarkerScale.energy_nn hd Q ε h p x w η i)
  simp_rw [he]
  exact sum_fiberwise_of_maps_to (s := @univ ι₀ (α₀).fι) (t := univ)
    (g := t₀) (fun _ _ => mem_univ _) _

private theorem slot_screen_le (i : ι₀) (hi : i.1.len = 0) :
    Terminal.screen hd Q ε h p x w η i ≤ H₀ (t₀ i) := by
  have he := Terminal.joint_dom hd Q ε h p x w η i
  rw [hi, Nat.cast_zero, mul_zero, zero_div, neg_zero, Real.exp_zero, one_mul] at he
  refine he.trans (Real.sqrt_le_sqrt (single_le_sum
    (fun k _ => MarkerScale.energy_nn hd Q ε h p x w η k) ?_))
  exact mem_filter.mpr ⟨@mem_univ ι₀ (α₀).fι i, rfl⟩

section
variable (J : IRec2 d) (j : Fin x.t) (s : Fin d) (r : RowD)
local notation "i₀" => (Sum.inr (Fin.castSucc j,s) : D6.Index d x.t)
local notation "R₀" => (SCLevels.LvRows.R (RowRep.F A₀) i₀)
local notation "N₀" => (D4.lowRange L₀ r)
local notation "B₀" => (queryPrice hd ε h (RowD.traj r) (Option.getD (Option.map Prod.fst (RowD.alt r)) 0))
local notation "P₀" => (Terminal.price hd ε h r)

private theorem price_eq :
    B₀ = Real.exp (τ₀ * ((Terminal.size r + 2 + N₀ : ℕ) : ℝ)) := by
  rw [Terminal.lowRange_eq hd Q ε h]
  rfl

private theorem kappa_static : Real.exp (τ₀ * ((withTerm L₀ r .static).kappa : ℝ)) ≤ B₀ := by
  rw [price_eq hd Q ε h r]
  refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_)
    (D0.tube_pos hd ε h).le)
  cases ha : r.alt <;> simp [withTerm, RowD.kappa, Terminal.size, ha] <;> omega

private theorem kappa_low : Real.exp (τ₀ * ((withTerm L₀ r .u2lo).kappa : ℝ)) ≤ B₀ := by
  rw [price_eq hd Q ε h r]
  refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_)
    (D0.tube_pos hd ε h).le)
  cases ha : r.alt <;> simp [withTerm, RowD.kappa, Terminal.size, ha]
  omega

include hδ hM in
private theorem kappa_high (n : ℕ) : Real.exp (τ₀ * ((withTerm L₀ r (.u2hi n)).kappa : ℝ)) ≤ B₀ * Real.exp (κ_sh_in hd * n) := by
  have ht : τ₀ ≤ κ_sh_in hd := by
    linarith only [Stop.tilt_le hd ε h hδ hM, Stop.two_tube_le hd ε h, D0.tube_pos hd ε h]
  have hk : (withTerm L₀ r (.u2hi n)).kappa ≤ Terminal.size r + 2 + N₀ + n := by
    cases ha : r.alt <;> simp [withTerm, RowD.kappa, Terminal.size, ha] <;> omega
  rw [price_eq hd Q ε h r, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk)
    (D0.tube_pos hd ε h).le).trans ?_)
  rw [Nat.cast_add, mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _))

variable (hch : r.ch = .phys)
include hch

private theorem outside_zero (c : CTerm)
    (hc : c ∉ insert CTerm.static (insert CTerm.u2lo ((Ico N₀ R₀).image CTerm.u2hi))) :
    unitBefore L₀ p x w η J (withTerm L₀ r c) i₀ = 0 := by
  rw [altAgy.ShortGeo.unit_eq hd Q ε h p x w η J (withTerm L₀ r c) (Or.inl hch) j.castSucc s]
  have hn : D4.lowRange L₀ (withTerm L₀ r c) = N₀ := rfl
  rw [hn, show (withTerm L₀ r c).term = c from rfl]
  cases c with
  | static => exact False.elim <| hc <| mem_insert_self _ _
  | u2lo => exact False.elim <| hc <| mem_insert_of_mem (mem_insert_self _ _)
  | u2hi n =>
    have hgate : ¬ (N₀ ≤ n ∧ n < R₀) := fun hg => hc (mem_insert_of_mem
      (mem_insert_of_mem (mem_image.mpr ⟨n,mem_Ico.mpr hg,rfl⟩)))
    exact if_neg hgate
  | u4E g _ => cases g <;> rfl
  | _ => rfl

private theorem triv_zero (hm : i₀ ∉ rowsL (D6.auxiliary x w L₀ (D6.Draw.status D₀)))
    (c : CTerm) : unitBefore L₀ p x w η J (withTerm L₀ r c) i₀ = 0 := by
  have hwgt : D6.weight x w i₀ (some (j.val,s)) = 1 := by
    by_contra hw'
    exact hm (mem_filter.mpr ⟨by simp [rowsV,Idx13.valid],decide_eq_false hw'⟩)
  rw [altAgy.ShortGeo.unit_eq hd Q ε h p x w η J (withTerm L₀ r c) (Or.inl hch) j.castSucc s]
  apply altAgy.ShortGeo.u2Val_zero
  intro n
  have hem := slot_nodes_empty_of_trivial hd x w i₀ n
    (Or.inr (Or.inr ⟨j.val,s,rfl,Or.inr hwgt⟩))
  simp [unitAtDepth, show (withTerm L₀ r c).ch = .phys from hch, D8.layout, hem]

include hw hs in
private theorem static_le : ‖unitBefore L₀ p x w η J (withTerm L₀ r .static) i₀‖ ≤ P₀ := by
  have ha : ‖unitBefore L₀ p x w η J (withTerm L₀ r .static) i₀‖ ≤ Terminal.lowPrice hd ε h r := by
    rw [altAgy.ShortGeo.unit_eq hd Q ε h p x w η J (withTerm L₀ r .static)
      (Or.inl hch) j.castSucc s, show (withTerm L₀ r .static).term = .static from rfl]
    simp only [altAgy.ShortGeo.u2Val, SC.KID.RowSplitKind.termVal]
    split_ifs <;> exact unitAtDepth_short_sharp_le hd Q ε h p x
      (Nat.succ_le_of_lt ((Nat.zero_le j.val).trans_lt j.isLt)) w hw η hs.1 J
      (withTerm L₀ r .static) (Or.inl hch) i₀ _
  unfold Terminal.price
  rw [show matScale r = 1 from if_neg (by simp [hch]), norm_one, one_mul]
  exact ha.trans ((le_mul_of_one_le_right (Terminal.lowPrice_nonneg hd ε h r)
    (Real.one_le_exp (mul_nonneg (D0.beta_pos hd h).le (Nat.cast_nonneg _)))).trans
    (le_add_of_nonneg_right (Terminal.highCost_nonneg hd ε h r)))

include hw hs hδ hM
variable (hpos : r.pos = j.val) (hlegs : ∀ leg ∈ r.legs, leg.length ≤ Terminal.size r + 6)
  (hsz : Terminal.size r ≤ x.t + 2 * Fintype.card x.V + 4)
include hpos hlegs hsz

private theorem corr_le :
    ‖unitBefore L₀ p x w η J (withTerm L₀ r .u2lo) i₀‖ +
      ∑ n ∈ Ico N₀ R₀, Real.exp (κ_sh_in hd * n) *
        ‖unitBefore L₀ p x w η J (withTerm L₀ r (.u2hi n)) i₀‖ ≤
      P₀ * H₀ j.castSucc := by
  by_cases hm : i₀ ∈ rowsL (D6.auxiliary x w L₀ (D6.Draw.status D₀))
  · let i : ι₀ := ⟨i₀,hm⟩
    have ht : 1 ≤ x.t := Nat.succ_le_of_lt ((Nat.zero_le j.val).trans_lt j.isLt)
    have hb := Terminal.corrections_le hd Q ε h p x w η hδ hM ht hw hs J r (Or.inl hch)
      i (j.val,s) rfl hpos hlegs hsz
    refine le_trans (le_of_eq ?_) (hb.trans (mul_le_mul_of_nonneg_left
      (slot_screen_le hd Q ε h p x w η i rfl) (Terminal.price_nonneg hd ε h r)))
    have hlo : withTerm L₀ r .u2lo = {r with term := .u2lo, qry := N₀} := rfl
    have hhi (n : ℕ) : withTerm L₀ r (.u2hi n) = {r with term := .u2hi n} := rfl
    simp only [Terminal.corrections, i, before_initial, matScale, hch, reduceCtorEq,
      if_false, one_mul, hlo, hhi]
  · have hv := triv_zero hd Q ε h p x w η J j s r hch hm
    simp only [hv, norm_zero, mul_zero, sum_const_zero, add_zero]
    exact mul_nonneg (Terminal.price_nonneg hd ε h r) (screenAt_nn hd Q ε h p x w η j.castSucc)

theorem row_menu_le (T : Finset CTerm) (A : ℝ) (hA : 0 ≤ A) :
    ∑ c ∈ T, (if c = .static then A else 1) *
      (Real.exp (τ₀ * ((withTerm L₀ r c).kappa : ℝ)) * ‖unitBefore L₀ p x w η J (withTerm L₀ r c) i₀‖) ≤
      B₀ * P₀ * (A + H₀ j.castSucc) := by
  let f (c : CTerm) := (if c = .static then A else 1) *
    (Real.exp (τ₀ * ((withTerm L₀ r c).kappa : ℝ)) * ‖unitBefore L₀ p x w η J (withTerm L₀ r c) i₀‖)
  let S := insert CTerm.static (insert CTerm.u2lo ((Ico N₀ R₀).image CTerm.u2hi))
  have hf (c : CTerm) : 0 ≤ f c :=
    mul_nonneg (ite_nonneg hA zero_le_one) (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
  have ht : ∑ c ∈ T, f c ≤ ∑ c ∈ S, f c := by
    have he : ∑ c ∈ T ∩ S, f c = ∑ c ∈ T, f c := by
      refine sum_subset inter_subset_left ?_
      intro c hc hn
      have hn' : c ∉ S := fun hh => hn (mem_inter.mpr ⟨hc,hh⟩)
      simp only [f, outside_zero hd Q ε h p x w η J j s r hch c hn', norm_zero, mul_zero]
    rw [← he]
    exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun c _ _ => hf c
  refine ht.trans ?_
  have hB := (queryPrice_pos hd ε h r.traj ((r.alt.map Prod.fst).getD 0)).le
  have hK : f .static ≤ B₀ * P₀ * A := by
    rw [mul_comm _ A]
    simp only [f, if_true]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (kappa_static hd Q ε h r)
      (static_le hd Q ε h p x w η hw hs J j s r hch) (norm_nonneg _) hB) hA
  unfold S
  rw [sum_insert (by simp [mem_image]), sum_insert (by simp [mem_image]), sum_image
    (show Set.InjOn CTerm.u2hi ↑(Ico N₀ R₀) from fun _ _ _ _ he => CTerm.u2hi.inj he),
    mul_add]
  refine add_le_add hK ?_
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (corr_le hd Q ε h p x hδ hM w η hw hs J j s r hch hpos hlegs hsz) hB)
  rw [mul_add,mul_sum]
  apply add_le_add
  · simp only [f, reduceCtorEq, if_false, one_mul]
    exact mul_le_mul_of_nonneg_right (kappa_low hd Q ε h r) (norm_nonneg _)
  · refine sum_le_sum fun n _ => ?_
    simp only [f, reduceCtorEq, if_false, one_mul]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (kappa_high hd Q ε h hδ hM r n) (norm_nonneg _)
end

include hδ hM hw hs in
theorem menu_weighted (J : IRec2 d) (j : Fin x.t) (s : Fin d) (path : List x.V)
    (hpath : path ∈ D4.arms x w j.val s false)
    (alt : Option (ℕ × Bool)) (halt : AltOK x.t j.val alt)
    (T : Finset CTerm) (A : ℝ) (hA : 0 ≤ A) :
    ∑ c ∈ T, Real.exp (D0.small hd ε / 2 * ((path.length-1+2 : ℕ) : ℝ)) *
      (if c = .static then A else 1) *
      (Real.exp (τ₀ * ((source L₀ x j.val s path alt c).1.kappa : ℝ)) *
       ‖unitBefore L₀ p x w η J (source L₀ x j.val s path alt c).1 (.inr (j.castSucc,s))‖ *
       Real.exp (D0.small hd ε * ((alt.map Prod.fst).getD 0 : ℝ))) ≤
      menuBase hd ε h * (A + H₀ j.castSucc) * armRate d (path.length-1) *
        altRate d ((alt.map Prod.fst).getD 0) := by
  have ht : 1 ≤ x.t := Nat.succ_le_of_lt ((Nat.zero_le j.val).trans_lt j.isLt)
  obtain ⟨h2,hcard,harm⟩ := arms_false_mem_SCLevels_arms x ht w hw j.isLt.le s hpath
  have hnd : path.Nodup := ((SCLevels.mem_arms x.P.GS).mp harm).1.2.1
  let r := phys x j.val s path alt
  let a := (alt.map Prod.fst).getD 0
  let R := path.length - 1
  have htraj : r.traj = R := legEdges_map_vEnc_card_of_nodup x hnd
  have hsize : Terminal.size r = R + a := congrArg (· + a) htraj
  have ha : a ≤ x.t := by
    dsimp only [a]
    rcases halt with rfl | ⟨n,b,_,ht',rfl⟩
    · exact Nat.zero_le _
    · change n ≤ x.t
      omega
  have hlegs : ∀ leg ∈ r.legs, leg.length ≤ Terminal.size r + 6 := by
    intro leg hl
    obtain rfl := List.mem_singleton.mp (show leg ∈ [path.map vEnc] from hl)
    rw [List.length_map, hsize]
    unfold R
    omega
  have hsz : Terminal.size r ≤ x.t + 2 * Fintype.card x.V + 4 := by
    rw [hsize]
    unfold R
    omega
  have hleg : (D4.mainLeg r).length - 2 = R - 1 := by
    change (path.map vEnc).length - 2 = path.length - 1 - 1
    rw [List.length_map]
    omega
  have hp : Terminal.price hd ε h r ≤ rowPrice hd ε h R a := by
    have hp' := Terminal.price_le hd ε h r
    rw [htraj, hleg, show matScale r = 1 from rfl, norm_one, one_mul] at hp'
    exact hp'
  have hh := row_menu_le hd Q ε h p x hδ hM w η hw hs J j s r rfl rfl hlegs hsz T A hA
  have hnn := add_nonneg hA (screenAt_nn hd Q ε h p x w η j.castSucc)
  let E := Real.exp (D0.small hd ε / 2 * ((R + 2 : ℕ) : ℝ))
  let F := Real.exp (D0.small hd ε * (a : ℝ))
  have hB : queryPrice hd ε h r.traj ((r.alt.map Prod.fst).getD 0) =
      queryPrice hd ε h R a := congrArg (fun b => queryPrice hd ε h b a) htraj
  rw [hB] at hh
  have hh' := hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp (queryPrice_pos hd ε h R a).le) hnn)
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh' (show 0 ≤ E from (Real.exp_pos _).le))
    (show 0 ≤ F from (Real.exp_pos _).le)).trans ?_)
  · rw [mul_sum, sum_mul]
    refine sum_congr rfl fun c _ => ?_
    rw [show (source L₀ x j.val s path alt c).1 = withTerm L₀ r c from rfl]
    dsimp only [E, F, R, a]
    ring
  · refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right
      (menu_decay hd ε h (show 1 ≤ R by unfold R; omega) a) hnn).trans_eq ?_)
    · dsimp only [E,F]
      ring
    · dsimp only [R,a]
      ring

end CritFPTAS.CA1V2J.P16.P16K3.ShortForm
end
