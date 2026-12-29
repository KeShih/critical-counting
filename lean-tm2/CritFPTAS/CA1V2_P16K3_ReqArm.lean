import CritFPTAS.CA1V2_P16K3_ReqPrices
import CritFPTAS.CA1V2_P16K3_ReqCap
import CritFPTAS.CA1V2_P16K3_ReqCodeMass

/-! Column estimate for an individual Z4 arm.  Interpolate the trajectory
estimate with the distance envelope so that the alternative and level
remain summable after the tube weight is applied. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRead
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words SC.Proj SCShort P16 P16K
open scoped Classical
open altAgy altAgy.W2 altAgyR2 ConcreteD
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (H : Fin (x.t+1) → ℝ)
  (c : List (Part d x.t)) (o : P7.Occ x c)
local notation "L₀" => (plan hd Q ε h)
local notation "s₀" => (D0.small hd ε)
local notation "β₀" => (D0.tube hd ε h)
local notation "a₀" => (cZ8 hd ε (CgZ4 hd ε))
local notation "ρ₀" => (rate hd ε h)
local notation "e₀" => (List.get (P7.ordered x c) o)
local notation "K₀" => (capped hd Q ε h p x w η H c o)
local notation "V₀" => (Real.exp (β₀ * (RowD.kappa (Prod.fst (Prod.snd e₀)) : ℝ)) * K₀)

def armIndex (r : RowD) : ℕ := (D4.mainLeg r).length - 1
def altIndex (r : RowD) : ℕ := (r.alt.map Prod.fst).getD 0
def armDecay (d R : ℕ) : ℝ :=
  ((d : ℝ)⁻¹)^R * Real.exp (Real.log d / 32768 * (R : ℝ))

theorem armDecay_nn (d R : ℕ) : 0 ≤ armDecay d R :=
  mul_nonneg (pow_nonneg (by positivity) _) (Real.exp_pos _).le

include h in
private theorem z_small : 1572864 * s₀ ≤ etaZ8 hd ε := by
  have hc : 0 < (D0.cap hd ε : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 97) (D0.cap_ge hd ε)
  have hl := ConcreteCA1.L.log_pos_of_two_le hd
  unfold D0.small etaZ8 aZ2
  field_simp
  linarith only [hl,mul_le_mul_of_nonneg_right (beta_le_tiny_log hd ε h) hc.le,mul_pos hl hc]

private theorem z_tube : 262144 * β₀ ≤ a₀ := by
  have hcost : CgZ4 hd ε + 2 ≤ 4 * D0.auxPrice d s₀ := by
    have hl : D0.len d s₀ ≤ D0.buffer d s₀ := by
      unfold D0.buffer D0.disp D0.last Probe2Layout.Blast
      omega
    have hs : 2 * D0.gap d s₀ + 4 ≤ D0.sitePrice d s₀ := by
      unfold D0.sitePrice
      exact le_trans (show _ ≤ D0.span d s₀ + 2 * D0.gap d s₀ + 4 by omega)
        ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
          (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
    unfold CgZ4 D0.auxPrice
    have hg : 4 * D0.buffer d s₀ + 5 ≤ D0.gap d s₀ := le_max_right _ _
    omega
  have hcost' : (CgZ4 hd ε : ℝ) + 2 ≤ 4 * (D0.auxPrice d s₀ : ℝ) := by exact_mod_cast hcost
  have ha : (D0.activity hd ε h).choose ≤ s₀ :=
    (altAgy.activity_le_small_div_envelope hd ε h).trans
      (div_le_self (D0.small_pos hd h).le (by linarith only [altOpusPI.envelope_ge_two hd ε h]))
  have hp : β₀ * ((CgZ4 hd ε : ℝ) + 2) ≤ 2 * s₀ := by
    have ht := D0.tube_pos hd ε h
    linarith only [mul_le_mul_of_nonneg_left hcost' ht.le,ht,
      mul_pos ht (D0.envelope_pos hd ε h), (D0.tube_mul_divisor_le hd ε h).trans ha]
  have hb := z_small hd ε h
  unfold cZ8
  rw [le_div_iff₀ (by positivity)]
  linarith only [hp,hb]

local notation "W₀" => (Real.log d)
local notation "C₀" => (((d:ℝ)-1) * Cz4All hd ε h)
local notation "C₁" => (((d:ℝ)-1) * (CetaZ8 hd ε (CgZ4 hd ε) * Cz4All hd ε h) * ρ₀⁻¹)

def zArmBase : ℝ := (C₀ + C₁) * (d:ℝ) * Real.exp (2*β₀ + s₀ * CgZ4 hd ε)

private theorem z_base_nn : 0 ≤ C₀ ∧ 0 ≤ C₁ := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact ⟨mul_nonneg (by linarith only [hd2]) (Cz4All_nonneg hd ε h),
    mul_nonneg (mul_nonneg (by linarith only [hd2])
      (mul_nonneg (CetaZ8_nonneg hd ε (CgZ4 hd ε)) (Cz4All_nonneg hd ε h)))
      (inv_nonneg.mpr (rate_pos hd ε h).le)⟩

theorem zArmBase_nn : 0 ≤ zArmBase hd ε h :=
  mul_nonneg (mul_nonneg (add_nonneg (z_base_nn hd ε h).1 (z_base_nn hd ε h).2)
    (Nat.cast_nonneg _)) (Real.exp_pos _).le

private theorem z_trajectory :
    β₀ + epsZ8 hd ε * W₀ + W₀ / 65536 ≤ W₀ / 32768 := by
  have hh := ConcreteCA1.L.log_pos_of_two_le hd
  have h1 := epsZ8_le_decRate_half hd ε
  unfold decRate at h1
  have h2 := (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mp h1
  have h3 := (le_div_iff₀ (by positivity)).mp h2
  linarith only [h3,hh,beta_le_tiny_log hd ε h, tube_le_small_div_16 hd ε h,
    small_150_le_epsZ8_log hd ε h]

private theorem z_choice (M A N : ℝ) (hm : 0 ≤ M) (ha : 0 ≤ A) (hn : 0 ≤ N) :
    min (W₀ * -((1 - epsZ8 hd ε) * M)) (-(a₀ * (M+A)) + -(3 * aZ2 hd ε / 4 * N)) ≤
      W₀ - W₀ * (M+1) + W₀ / 32768 * (M+1) -
        β₀ * A - β₀ * N - β₀ * (M+1 + A + N) - 2 * s₀ * N := by
  have ht := z_tube hd ε h
  have hr : 262144 * (β₀ + s₀) ≤ 3 * aZ2 hd ε / 4 := by
    have hx := z_small hd ε h
    unfold etaZ8 at hx
    linarith only [hx,tube_le_small_div_16 hd ε h,D0.small_pos hd h]
  have hl := ConcreteCA1.L.log_pos_of_two_le hd
  have hs := z_trajectory hd ε h
  have hε := mul_pos (epsZ8_pos hd ε h) hl
  have h₁ : 131072 * β₀ * A ≤ a₀ * A :=
    mul_le_mul_of_nonneg_right (by linarith only [ht,D0.tube_pos hd ε h]) ha
  have h₂ : 131072 * (β₀ + s₀) * N ≤ 3 * aZ2 hd ε / 4 * N :=
    mul_le_mul_of_nonneg_right
      (by linarith only [hr,D0.tube_pos hd ε h,D0.small_pos hd h]) hn
  rw [min_le_iff]
  by_contra! hbad
  have h₃ := mul_le_mul_of_nonneg_right hs hm
  have h₄ := mul_nonneg hε.le hm
  have h₅ := mul_nonneg (cZ8_pos hd ε (CgZ4 hd ε)).le hm
  linarith only [hbad.1,hbad.2,hs,hl,hε,h₁,h₂,h₃,h₄,h₅]

theorem z_interpolate (M A N K G : ℕ) (hG : G ≤ CgZ4 hd ε + 2*N) (hk : K ≤ M + 1 + A + N + 2)
    {y : ℝ}
    (h₁ : y ≤ C₀ * dpow (d - 1) ((1 - epsZ8 hd ε) * (M:ℝ)))
    (h₂ : y ≤ C₁ * (Real.exp (-(a₀ * ((M:ℝ)+A))) * Real.exp (-(3 * aZ2 hd ε / 4 * N)))) :
    Real.exp (s₀ * (G:ℝ)) * (Real.exp (β₀ * (K:ℝ)) * y) ≤ zArmBase hd ε h * armDecay d (M+1) *
      Real.exp (-(β₀ * (A:ℝ))) * Real.exp (-(β₀ * (N:ℝ))) := by
  have h0 : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hD : ((d-1+1 : ℕ):ℝ) = d := by exact_mod_cast (by omega : d-1+1=d)
  have hc := z_base_nn hd ε h
  have hC := add_nonneg hc.1 hc.2
  unfold dpow at h₁
  rw [hD,Real.rpow_def_of_pos h0] at h₁
  rw [← Real.exp_add] at h₂
  have hpow : (d:ℝ) * ((d:ℝ)⁻¹)^(M+1) = Real.exp (W₀ - W₀ * ((M+1:ℕ):ℝ)) := by
    rw [Real.exp_sub,Real.exp_log h0,mul_comm W₀,Real.exp_nat_mul,Real.exp_log h0,
      inv_pow,div_eq_mul_inv]
  have h₃ := z_choice hd ε h M A N (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  generalize HE : W₀ - W₀ * ((M:ℝ)+1) + W₀ / 32768 * ((M:ℝ)+1) -
      β₀ * (A:ℝ) - β₀ * (N:ℝ) - β₀ * ((M:ℝ)+1 + A + N) - 2 * s₀ * N = E at h₃
  have hy : y ≤ (C₀ + C₁) * Real.exp E := by
    rcases min_le_iff.mp h₃ with he|he
    · exact h₁.trans (mul_le_mul (le_add_of_nonneg_right hc.2)
        (Real.exp_le_exp.mpr he) (Real.exp_pos _).le hC)
    · exact h₂.trans (mul_le_mul (le_add_of_nonneg_left hc.1)
        (Real.exp_le_exp.mpr he) (Real.exp_pos _).le hC)
  have hk' := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hk)
    (D0.tube_pos hd ε h).le
  have hG' := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hG)
    (D0.small_pos hd h).le
  have hk'' : s₀ * (G:ℝ) + β₀ * (K:ℝ) + E ≤
      W₀ - W₀ * ((M+1:ℕ):ℝ) + (2*β₀ + s₀ * CgZ4 hd ε) +
      W₀/32768 * ((M+1:ℕ):ℝ) + -(β₀ * (A:ℝ)) + -(β₀ * N) := by
    push_cast at hk' hG' ⊢
    linarith only [HE,hk',hG']
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hk'') hC).trans_eq ?_)
  · rw [Real.exp_add,Real.exp_add]; ring
  · rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, ← hpow]
    unfold zArmBase armDecay
    ring

private theorem z_label (r : RowD) (D : D8.SlotD x.V d)
    (hde : D4.demand r) {z : Pos (d - 1)}
    (ha : D8.arm x D z = some (D4.mainLeg r)) :
    let ℓ := rowShortLabel hd Q ε h p x D r z
    armIndex r = ℓ.m0 + 1 ∧ altIndex r = ℓ.gDist := by
  have hl := altAgyR2.arm_length_eq x D ha
  have hc : r.ch ≠ .mat := by
    intro hc
    simp [D4.demand,hc] at hde
  cases hx : r.alt <;>
    simp [rowShortLabel,hc,hx,armIndex,altIndex,ShortLabel.m0,ShortLabel.routes,ShortLabel.gDist,
      unionLen,routeE_card,hl]

private theorem z_req (a : D8.Request x) (hde : D4.demand a.inc.1)
    {ℓ : ShortLabel (d-1)} (hl : reqShortLabel hd Q ε h p x a = some ℓ) :
    armIndex a.inc.1 = ℓ.m0 + 1 ∧ altIndex a.inc.1 = ℓ.gDist := by
  have hd' : a.inc.1.ch = .phys ∨ a.inc.1.ch = .aux := of_decide_eq_true hde
  rcases hd' with hx|hx <;> simp only [reqShortLabel,hx] at hl <;>
    split_ifs at hl with hex <;> try contradiction
  all_goals
    cases Option.some.inj hl
    exact z_label hd Q ε h p x _ _ hde hex.choose_spec.2

theorem z_demand (hde : D4.demand (e₀).2.1) (hr : (e₀).2.1.term = .z4)
    (ht : (e₀).2.1.traj = armIndex (e₀).2.1)
    (hwin : (e₀).2.1.suppWin.card ≤ CgZ4 hd ε + 2*(e₀).2.1.rho) :
    Real.exp (s₀ * ((e₀).2.1.suppWin.card:ℝ)) * V₀ ≤ zArmBase hd ε h * armDecay d (armIndex (e₀).2.1) *
      Real.exp (-(β₀ * (altIndex (e₀).2.1 : ℝ))) * Real.exp (-(β₀ * ((e₀).2.1.rho:ℝ))) := by
  have z_degree (r : RowD) (hr : r.term = .z4) (ht : r.traj = armIndex r) :
      r.kappa ≤ armIndex r + altIndex r + r.rho + 2 := by
    cases ha : r.alt <;> simp [RowD.kappa, altIndex, ht, hr, ha] <;> omega
  let e := e₀
  let a := P7.ask x w hd e
  have hp : K₀ ≤ z10RowBound hd Q ε h p x w (fun _ => ρ₀⁻¹) e := by
    simp only [capped,hr, if_true]
    exact min_le_left _ _
  have hq : K₀ ≤ zEnvelope hd Q ε h p x w e * ρ₀⁻¹ := by
    simp only [capped,hr, if_true]
    refine ((min_le_right _ _).trans (min_le_right _ _)).trans ?_
    exact mul_le_mul_of_nonneg_right (zRestricted_le hd Q ε h p x w e)
      (inv_nonneg.mpr (rate_pos hd ε h).le)
  unfold z10RowBound at hp
  dsimp only at hp
  cases hl : reqShortLabel hd Q ε h p x a with
  | none =>
    rw [show reqShortLabel hd Q ε h p x (P7.ask x w hd e) = none from hl] at hp
    exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hp)).trans
      (mul_nonneg (mul_nonneg (mul_nonneg (zArmBase_nn hd ε h)
        (armDecay_nn d _)) (Real.exp_pos _).le) (Real.exp_pos _).le)
  | some ℓ =>
    have hl' : reqShortLabel hd Q ε h p x (P7.ask x w hd e) = some ℓ := hl
    rw [hl'] at hp
    obtain ⟨hR,hA⟩ := z_req hd Q ε h p x a hde hl
    change armIndex (e₀).2.1 = ℓ.m0 + 1 at hR
    change altIndex (e₀).2.1 = ℓ.gDist at hA
    have hk := z_degree (e₀).2.1 hr ht
    rw [hR,hA] at hk ⊢
    refine z_interpolate hd ε h _ _ _ _ _ hwin hk (hp.trans (min_le_left _ _)) (hq.trans_eq ?_)
    simp only [zEnvelope,zRadius,zExponent,hl']
    dsimp only [e]
    ring


end CritFPTAS.CA1V2J.P16.P16K3.ReqRead
end

/-! Static and U2 rows at a fixed arm. Retain the depth discount
of the high term until after the slot summation. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRead
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words SC.Proj SCShort P16 P16K
open scoped Classical
open altAgy altAgy.W2 altAgyR2 ConcreteD
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (H : Fin (x.t+1) → ℝ)
  (c : List (Part d x.t)) (o : P7.Occ x c)
local notation "L₀" => (plan hd Q ε h)
local notation "s₀" => (D0.small hd ε)
local notation "β₀" => (D0.tube hd ε h)
local notation "a₀" => (cZ8 hd ε (CgZ4 hd ε))
local notation "ρ₀" => (rate hd ε h)
local notation "e₀" => (List.get (P7.ordered x c) o)
local notation "K₀" => (capped hd Q ε h p x w η H c o)
local notation "V₀" => (Real.exp (β₀ * (RowD.kappa (Prod.fst (Prod.snd e₀)) : ℝ)) * K₀)

open P7K altAgy.ShiftedN15 SCStops
local notation "r₀" => (Prod.fst (Prod.snd e₀))
local notation "m₀" => (terminalRate hd ε h)
local notation "P₀" => (Terminal.price hd ε h)
local notation "J₀" => (terminalCharge hd Q ε h p x w η)
local notation "f₀" => (Real.exp (s₀ / 2 * ((foreLen (Prod.fst e₀) (Prod.snd e₀)):ℝ)))
local notation "b₀" => ((d:ℝ) * (1 + m₀⁻¹))
local notation "D₀" => (D6.observed x L₀ p η)
local notation "α₀" => (auxSrc hd Q ε h x w (D6.Draw.status D₀))
local notation "ι₀" => (StopsSrc.ι α₀)

private def UTerm (L : Plan d) (r : RowD) : Prop :=
  r.term = .static ∨ (r.term = .u2lo ∧ r.qry = D4.lowRange L r) ∨ ∃ j, r.term = .u2hi j

private theorem slot_uTerm {L : Plan d} {x : Instc d} {w : Word d x.t}
    {wd j : ℕ} {name : Option (TieName d)} {s : Fin d} {q : D4.Inc d}
    (hq : q ∈ D4.atSlot L x w wd j name s)
    (hdm : D4.demand q.1) (hz : q.1.term ≠ .z4) : UTerm L q.1 := by
  obtain ⟨u,hu,t,htr,rfl⟩ := S1.mem_atSlot hq
  obtain ⟨v,hv,htv⟩ := List.mem_flatMap.mp htr
  have hc : t.ch = .phys ∨ t.ch = .aux := of_decide_eq_true hdm
  have hch : v.ch = .phys ∨ v.ch = .aux := by
    rw [← (S1.er_fields (S1.er_of_mem_terms htv)).2.1]
    exact hc
  have hst : v.term = .static := by
    obtain ⟨a,rfl,_⟩ := S1.mem_alternatives hv
    exact (S1.label_props hu).1
  change t.term ≠ .z4 at hz
  change UTerm L t
  rcases List.mem_cons.mp htv with rfl|hc
  · exact .inl hst
  rcases List.mem_append.mp hc with hc|hc
  · rcases hch with hc'|hc' <;> simp only [hc'] at hc
    all_goals
      rcases List.mem_cons.mp hc with rfl|hc
      · exact .inr (.inl ⟨rfl,rfl⟩)
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp hc
      exact .inr (.inr ⟨k,rfl⟩)
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hc
    exact (hz rfl).elim

private theorem u_shape (hc : c ∈ D8.placements L₀ p x w) (hde : D4.demand r₀)
    (hz : (r₀).term ≠ .z4) :
    UTerm L₀ r₀ ∧ 1 ≤ armIndex r₀ ∧
      (∀ v ∈ (r₀).legs, v.length ≤ Terminal.size r₀ + 6) ∧
      Terminal.size r₀ ≤ x.t + 2 * Fintype.card x.V + 4 := by
  obtain ⟨I,hI,q,hq,heq⟩ := S4c.mem_ordered x (List.get_mem (P7.ordered x c) o)
  rw [heq] at hde hz ⊢
  have hdv := (of_decide_eq_true (List.mem_filter.mp hc).2).resolve_left (List.ne_nil_of_mem hI)
  obtain ⟨fs,wired,hf,hw,_,hc'⟩ := S1.mem_decorate.mp hdv.1
  rw [hc'] at hI
  obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hI
  obtain ⟨F,hF,hg⟩ := S3w.forall₂_mem hw hG
  obtain ⟨_,_,hfr⟩ := S3w.forall₂_mem hf hF
  change q ∈ D4.rows G.recd at hq
  obtain ⟨qs,hqs,rfl⟩ := S3w.wire_rows hg
  change q ∈ D4.rows (D4.project F.recd.base qs) at hq
  rw [S3w.rows_project] at hq
  obtain ⟨q₀,hq₀,ha⟩ := S3w.forall₂_mem hqs hq
  have hs := S3w.arrows_same ha
  change D4.demand q.1 at hde
  change q.1.term ≠ .z4 at hz
  have hm : D4.demand q₀.1 := by simpa only [D4.demand,hs.ch] using hde
  rcases S1.Geo.frame_row_shape x w hfr hq₀ with hstop | ⟨wd,nm,s,hslot,_⟩
  · simp [D4.demand,hstop.1] at hm
  obtain ⟨A,hA,hlegs,_⟩ := S1.C1c.atSlot_demand hslot hm
  obtain ⟨_,_,_,ha,_⟩ := S1.C1c.arms_spec x w hA
  obtain ⟨_,hl,hsize⟩ := Terminal.atSlot_caps L₀ x w _ _ _ _ hslot
  rw [hs.term] at hz
  refine ⟨?_,?_,?_⟩
  · rw [hs.row (UTerm L₀) (fun _ => by rfl)]
    exact slot_uTerm hslot hm hz
  · simp [armIndex,D4.mainLeg,hs.legs,hlegs,ha]
  · rw [hs.legs,hs.row Terminal.size (fun _ => by rfl)]
    exact ⟨hl,hsize⟩

private theorem u_trivial (I : IRec2 d) (r : RowD) (i : D6.Index d x.t)
    (hch : r.ch = .phys ∨ r.ch = .aux)
    (htriv : D6.physical x w i = none ∨
      ∃ j s, D6.physical x w i = some (j,s) ∧ D6.weight x w i (some (j,s)) = 1) :
    unitBefore L₀ p x w η I r i = 0 := by
  have hA (n : ℕ) : unitAtDepth L₀ p x w η I r i n none = 0 := by
    have hem := slot_nodes_empty_of_trivial hd x w i n
      (Or.inr (htriv.imp_right fun ⟨j,s,he,h⟩ => ⟨j,s,he,Or.inr h⟩))
    rcases hch with hc|hc <;> simp [unitAtDepth,hc,D8.layout,hem]
  rcases hch with hc|hc <;> cases ht : r.term <;>
    simp [unitBefore,hc,ht,SC.KID.RowSplitKind.termVal,hA]

private theorem u_static (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) (I : IRec2 d) (r : RowD)
    (hch : r.ch = .phys ∨ r.ch = .aux) (i : D6.Index d x.t) (hst : r.term = .static) :
    ‖unitBefore L₀ p x w η I r i‖ ≤ P₀ r := by
  have hc : r.ch = .phys ∨ r.ch = .aux ∨ r.ch = .mat := hch.imp_right Or.inl
  have hA (n : ℕ) : ‖unitAtDepth L₀ p x w η I r i n none‖ ≤ Terminal.lowPrice hd ε h r :=
    unitAtDepth_short_sharp_le hd Q ε h p x ht w hw η hs.1 I r hc i n
  have hl : ‖unitBefore L₀ p x w η I r i‖ ≤ Terminal.lowPrice hd ε h r := by
    rcases hch with hc|hc <;> simp only [unitBefore,hc,hst,SC.KID.RowSplitKind.termVal,
      if_true] <;> split_ifs <;> exact hA _
  have hm : r.ch ≠ .mat := by rcases hch with hc|hc <;> simp [hc]
  unfold Terminal.price
  rw [show matScale r = 1 from if_neg hm, norm_one, one_mul]
  exact hl.trans ((le_mul_of_one_le_right (Terminal.lowPrice_nonneg hd ε h r)
    (Real.one_le_exp (mul_nonneg (D0.beta_pos hd h).le (Nat.cast_nonneg _)))).trans
    (le_add_of_nonneg_right (Terminal.highCost_nonneg hd ε h r)))

private theorem u_corr (I : IRec2 d) (r : RowD) (i : D6.Index d x.t)
    (hde : D4.demand r) (hu : UTerm L₀ r) (hne : r.term ≠ .static) :
    Real.exp (κ_sh_in hd * depth r) * ‖unitBefore L₀ p x w η I r i‖ ≤
      Terminal.corrections hd Q ε h p x w η I r i := by
  have hch : r.ch = .phys ∨ r.ch = .aux := of_decide_eq_true hde
  have hm : matScale r = 1 := if_neg (by rcases hch with hc|hc <;> simp [hc])
  rcases hu with he|⟨hl,hq⟩|⟨j,hj⟩
  · contradiction
  · have hl' := Terminal.low_correction hd Q ε h p x w η I r i hl hq
    rw [before_initial,hm,one_mul] at hl'
    simpa only [depth,hl,Nat.cast_zero,mul_zero,Real.exp_zero,one_mul] using hl'
  · have hj' := Terminal.high_correction hd Q ε h p x w η I r i (hch.imp_right Or.inl) j hj
    rw [before_initial,hm,one_mul] at hj'
    simpa only [depth,hj] using hj'

private theorem u_charge (hr : 1 ≤ p.R) (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) (hc : c ∈ D8.placements L₀ p x w)
    (hde : D4.demand r₀) (hz : (r₀).term ≠ .z4) (i : D6.Index d x.t)
    (hi : D6.index x (e₀).1 (e₀).2 = some i) :
    Real.exp (-(J₀ (ReqStop.issuer x e₀))) * (Real.exp (κ_sh_in hd * depth r₀) *
      ‖unitBefore L₀ p x w η (e₀).1 r₀ i‖) ≤ P₀ r₀ * ((1 + m₀⁻¹) * f₀) := by
  have foreLen_eq (I : IRec2 d) (q : D4.Inc d) {i : D6.Index d x.t}
      (hi : D6.index x I q = some i) (w : Word d x.t) :
      foreLen I q = i.len := by
    let b : D8.Request x := ⟨w,I,q,i⟩
    by_cases hn : q.2.nm.isSome
    · obtain ⟨j,hj,_,hl,_⟩ := P7.ordinary_index x b hi hn
      change i = .inl j at hj
      rw [foreLen,if_pos hn,hj]
      exact hl.symm
    · obtain ⟨j,k,hj,_⟩ := P7.directional_index x b hi (Option.not_isSome_iff_eq_none.mp hn)
      change i = .inr (j,k) at hj
      rw [foreLen,if_neg hn,hj]
      rfl
  have hch : (r₀).ch = .phys ∨ (r₀).ch = .aux := of_decide_eq_true hde
  have hf : 1 ≤ f₀ := Real.one_le_exp (mul_nonneg (by have := D0.small_pos hd h; positivity)
    (Nat.cast_nonneg _))
  have hr' := inv_nonneg.mpr (terminalRate_pos hd ε h).le
  have hm := Terminal.price_nonneg hd ε h r₀
  have hh : P₀ r₀ ≤ P₀ r₀ * ((1 + m₀⁻¹) * f₀) :=
    le_mul_of_one_le_right hm (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hr') hf)
  by_cases hst : (r₀).term = .static
  · have hv : depth r₀ = 0 := by simp only [depth,hst]
    rw [hv,Nat.cast_zero,mul_zero,Real.exp_zero,one_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans
      ((u_static hd Q ε h p x w η ht hw hs _ _ hch i hst).trans hh)
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (terminalCharge_nn ..))
  obtain ⟨hu,_,hl,hsz⟩ := u_shape hd Q ε h p x w c o hc hde hz
  obtain ⟨hv,hp⟩ := valid_index hd Q ε h p x w c hr hc (List.get_mem _ o) hi
  cases ha : D6.physical x w i with
  | none =>
    rw [u_trivial hd Q ε h p x w η _ _ i hch (.inl ha),norm_zero,mul_zero,mul_zero]
    exact hm.trans hh
  | some u =>
    by_cases ht' : D6.weight x w i (some u) = 1
    · rw [u_trivial hd Q ε h p x w η _ _ i hch (.inr ⟨u.1,u.2,ha,ht'⟩),norm_zero,mul_zero,mul_zero]
      exact hm.trans hh
    have hne : D6.weight x w i (D6.book x w i) ≠ 1 := by
      rwa [D6.book_weight,D6.physical_placed x w i u ha]
    let j : ι₀ := ⟨i,mem_filter.mpr ⟨hv,decide_eq_false hne⟩⟩
    have hpos : (r₀).pos = u.1 := hp.trans (d6_physical_pos_eq_posOf x w i (j:=u.1) (s:=u.2) ha).1
    have hc' := terminal_discount hd Q ε h p x w η ht hw hs (e₀).1 r₀
      (hch.imp_right Or.inl) j u ha hpos hl hsz
    rw [terminal_site hd Q ε h p x w η hr hc (List.get_mem _ o) j hi]
    refine (mul_le_mul_of_nonneg_left (u_corr hd Q ε h p x w η _ _ i hde hu hst)
      (Real.exp_pos _).le).trans (hc'.trans (mul_le_mul_of_nonneg_left ?_ hm))
    have he : s₀ * (j.1.len:ℝ) / 2 = s₀ / 2 * (i.len:ℝ) := by dsimp [j]; ring
    rw [foreLen_eq _ _ hi w,div_eq_mul_inv,mul_comm (Real.exp _),he]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.exp_pos _).le

private theorem u_capped (hr : 1 ≤ p.R) (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) (hc : c ∈ D8.placements L₀ p x w)
    (hde : D4.demand r₀) (hz : (r₀).term ≠ .z4) :
    Real.exp (κ_sh_in hd * depth r₀) * K₀ ≤ b₀ * f₀ * P₀ r₀ := by
  have hch : (r₀).ch = .phys ∨ (r₀).ch = .aux := of_decide_eq_true hde
  have hst : (r₀).ch ≠ .stop := by rcases hch with he|he <;> rw [he] <;> decide
  have hfo : (r₀).ch ≠ .fore := by rcases hch with he|he <;> rw [he] <;> decide
  have hplain : K₀ ≤ Real.exp (-(J₀ (ReqStop.issuer x e₀))) *
      ‖unitFixedRow L₀ p x w hd η e₀‖ := by
    simp only [capped,if_neg hz,if_neg hst,if_neg hfo]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_left hplain (Real.exp_pos _).le).trans ?_
  cases hi : D6.index x (e₀).1 (e₀).2 with
  | none =>
    simp only [unitFixedRow,hi,norm_zero,mul_zero]
    have hm := inv_nonneg.mpr (terminalRate_pos hd ε h).le
    exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg zero_le_one hm)) (Real.exp_pos _).le) (Terminal.price_nonneg hd ε h r₀)
  | some i =>
    simp only [unitFixedRow,hi,if_neg hz,norm_mul]
    refine le_trans (le_of_eq ?_) ((mul_le_mul (altAgy.multiplier_norm_le hd x w (e₀).2)
      (u_charge hd Q ε h p x w η c o hr ht hw hs hc hde hz i hi)
      (mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)))
      (Nat.cast_nonneg _)).trans_eq ?_) <;> ring

private theorem u_kappa (r : RowD) (hu : UTerm L₀ r) :
    Real.exp (β₀ * (r.kappa : ℝ)) ≤
      ShortForm.queryPrice hd ε h r.traj (altIndex r) * Real.exp (-(β₀ * depth r)) *
        Real.exp (κ_sh_in hd * depth r) := by
  have hk : r.kappa ≤ Terminal.size r + 2 + D4.lowRange L₀ r + depth r := by
    rcases hu with ht|⟨ht,hq⟩|⟨j,ht⟩ <;>
      cases ha : r.alt <;> simp [RowD.kappa,ht,ha,depth,Terminal.size] <;> omega
  have hp : ShortForm.queryPrice hd ε h r.traj (altIndex r) =
      Real.exp (β₀ * ((Terminal.size r + 2 + D4.lowRange L₀ r : ℕ) : ℝ)) := by
    rw [Terminal.lowRange_eq hd Q ε h]
    rfl
  rw [hp,← Real.exp_add, ← Real.exp_add,Real.exp_le_exp]
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) (D0.tube_pos hd ε h).le).trans ?_
  have hu' := (Stop.two_tube_le hd ε h).trans
    (Stop.tilt_le hd ε h (shifted_mark hd) (shifted_slope hd))
  rw [Nat.cast_add]
  linarith only [mul_le_mul_of_nonneg_right hu' (Nat.cast_nonneg (α:=ℝ) (depth r))]

private theorem u_decay (r : RowD) (hde : D4.demand r) (ht : r.traj = armIndex r)
    (hR : 1 ≤ armIndex r) :
    ShortForm.queryPrice hd ε h r.traj (altIndex r) * P₀ r * Real.exp (s₀ * (r.suppWin.card:ℝ)) ≤
      ShortForm.menuBase hd ε h * armDecay d (armIndex r) *
        Real.exp (-(β₀ * (altIndex r:ℝ))) := by
  have hch : r.ch = .phys ∨ r.ch = .aux := of_decide_eq_true hde
  have hm : matScale r = 1 := if_neg (by rcases hch with hc|hc <;> simp [hc])
  have hprice : P₀ r ≤ ShortForm.rowPrice hd ε h r.traj (altIndex r) := by
    have hv : (D4.mainLeg r).length - 2 = r.traj - 1 := by rw [ht,armIndex,Nat.sub_sub]
    have hc := Terminal.price_le hd ε h r
    rw [hm,norm_one,one_mul,hv] at hc
    exact hc
  have ha : ShortForm.armRate d (armIndex r) ≤ armDecay d (armIndex r) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))) (by positivity)
    rw [div_eq_inv_mul (Real.log d)]
    exact mul_le_mul_of_nonneg_right (by norm_num [ConcreteCA1.L.gammaT,ConcreteCA1.L.CmT])
      (ConcreteCA1.L.log_pos_of_two_le hd).le
  have hb : ShortForm.altRate d (altIndex r) ≤ Real.exp (-(β₀ * (altIndex r:ℝ))) := by
    refine Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)))
    have hx := small_le_c1G7_log hd ε h
    unfold cAlt etaAlt
    linarith only [hx,tube_le_small_div_16 hd ε h,D0.small_pos hd h]
  have hC := ShortForm.menuBase_nn hd ε h
  have hq := (ShortForm.queryPrice_pos hd ε h r.traj (altIndex r)).le
  have hp := ShortForm.rowPrice_nn hd ε h r.traj (altIndex r)
  have hsw : r.suppWin.card = altIndex r := by
    cases h : r.alt <;> simp [RowD.suppWin,altIndex,h,Nat.card_Icc]
  rw [hsw]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprice hq)
    (Real.exp_pos _).le).trans ?_
  have hst := (D0.small_pos hd h).le
  have h₁ := Real.one_le_exp (mul_nonneg (div_nonneg hst (by norm_num : (0:ℝ) ≤ 2))
    (Nat.cast_nonneg (α:=ℝ) (r.traj+2)))
  have hdcy := ShortForm.menu_decay hd ε h (hR.trans_eq ht.symm) (altIndex r)
  refine ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hq h₁) hp)
    (Real.exp_pos _).le).trans hdcy).trans ?_
  rw [ht]
  exact mul_le_mul (mul_le_mul_of_nonneg_left ha hC) hb (ShortForm.altRate_pos ..).le
    (mul_nonneg hC (armDecay_nn ..))

def uArmBase : ℝ := b₀ * ShortForm.menuBase hd ε h

theorem uArmBase_nn : 0 ≤ uArmBase hd ε h :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg zero_le_one (inv_nonneg.mpr (terminalRate_pos hd ε h).le)))
    (ShortForm.menuBase_nn ..)

theorem u_demand (hr : 1 ≤ p.R) (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) (hc : c ∈ D8.placements L₀ p x w)
    (hde : D4.demand r₀) (hz : (r₀).term ≠ .z4) (htr : (r₀).traj = armIndex r₀) :
    Real.exp (s₀ * ((r₀).suppWin.card:ℝ)) * V₀ ≤ f₀ * (uArmBase hd ε h * armDecay d (armIndex r₀) *
      Real.exp (-(β₀ * (altIndex r₀:ℝ))) * Real.exp (-(β₀ * depth r₀))) := by
  obtain ⟨hu,hR,_⟩ := u_shape hd Q ε h p x w c o hc hde hz
  have hq := (ShortForm.queryPrice_pos hd ε h (r₀).traj (altIndex r₀)).le
  have hJ : 0 ≤ Real.exp (-(β₀ * depth r₀)) := (Real.exp_pos _).le
  have hb : 0 ≤ b₀ := mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg zero_le_one (inv_nonneg.mpr (terminalRate_pos hd ε h).le))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (u_kappa hd Q ε h r₀ hu)
    (capped_nn hd Q ε h p x w η H c o)) (Real.exp_pos _).le).trans ?_
  rw [mul_assoc _ (Real.exp (κ_sh_in hd * (depth r₀:ℝ)))]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (u_capped hd Q ε h p x w η H c o hr ht hw hs hc hde hz)
    (mul_nonneg hq hJ)) (Real.exp_pos _).le).trans ?_
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (u_decay hd ε h r₀ hde htr hR)
    (mul_nonneg (mul_nonneg hb (show 0 ≤ f₀ from (Real.exp_pos _).le)) hJ)).trans_eq ?_)
  · ring
  · unfold uArmBase; ring

end CritFPTAS.CA1V2J.P16.P16K3.ReqRead
end

/-! Price of one offered demand row. The expression is independent of
the owner and the assigned target. It keeps both the pivot guard and
the small margin needed for the declaration cost. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRead
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words SC.Proj SCShort P16 P16K
open scoped Classical
open altAgy altAgy.W2 altAgyR2 ConcreteD
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (H : Fin (x.t+1) → ℝ)
  (c : List (Part d x.t)) (o : P7.Occ x c)
local notation "L₀" => (plan hd Q ε h)
local notation "s₀" => (D0.small hd ε)
local notation "β₀" => (D0.tube hd ε h)
local notation "a₀" => (cZ8 hd ε (CgZ4 hd ε))
local notation "ρ₀" => (rate hd ε h)
local notation "e₀" => (List.get (P7.ordered x c) o)
local notation "K₀" => (capped hd Q ε h p x w η H c o)
local notation "V₀" => (Real.exp (β₀ * (RowD.kappa (Prod.fst (Prod.snd e₀)) : ℝ)) * K₀)

open ConcreteC (vEnc)
local notation "r₀" => (Prod.fst (Prod.snd e₀))
local notation "f₀" => (Real.exp (s₀ / 2 * ((foreLen (Prod.fst e₀) (Prod.snd e₀)):ℝ)))
local notation "B₀" => (zArmBase hd ε h + uArmBase hd ε h)

def armCode (q : D4.Inc d) : ℝ :=
  if q.1.pos ∈ SCGeom.Jcap (P2cx.backbone x w) ConcreteCA1.L.CmT 1 (armIndex q.1)
  then B₀ * armDecay d (armIndex q.1) *
    Real.exp (-(β₀ * (altIndex q.1:ℝ))) * Real.exp (-(β₀ * depth q.1)) else 0

theorem armCode_nn (q : D4.Inc d) : 0 ≤ armCode hd ε h x w q := by
  unfold armCode
  split
  · exact mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg (zArmBase_nn ..)
      (uArmBase_nn ..)) (armDecay_nn ..)) (Real.exp_pos _).le) (Real.exp_pos _).le
  exact le_rfl

theorem armCode_gate (q : D4.Inc d)
    (hn : q.1.pos ∉ SCGeom.Jcap (P2cx.backbone x w) ConcreteCA1.L.CmT 1
      ((D4.mainLeg q.1).length - 1)) :
    armCode hd ε h x w q = 0 := if_neg hn

theorem armCode_same {q q' : D4.Inc d} (he : P7K.S3w.Same q q') :
    armCode hd ε h x w q' = armCode hd ε h x w q :=
  he.inc (armCode hd ε h x w) (fun _ _ => by rfl)

theorem capped_demand (hr : 1 ≤ p.R) (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) (hc : c ∈ D8.placements L₀ p x w)
    (hde : D4.demand r₀)
    (hwin : (r₀).term = .z4 → (r₀).suppWin.card ≤ CgZ4 hd ε + 2*(r₀).rho) :
    Real.exp (s₀ * ((r₀).suppWin.card:ℝ)) * V₀ ≤ f₀ * armCode hd ε h x w (e₀).2 := by
  by_cases hne : K₀ = 0
  · rw [hne,mul_zero,mul_zero]
    exact mul_nonneg (Real.exp_pos _).le (armCode_nn ..)
  have htr := demand_traj hd Q ε h p x w c o hr hc hde
  have hcap := demand_cap hd Q ε h p x w η H c o hr hc hde hne
  change (r₀).pos ∈ SCGeom.Jcap (P2cx.backbone x w) ConcreteCA1.L.CmT 1 (armIndex r₀) at hcap
  rw [armCode,if_pos hcap]
  by_cases hz : (r₀).term = .z4
  · have hd' : depth r₀ = (r₀).rho := by simp only [depth,hz]
    rw [hd']
    have hf : 1 ≤ f₀ := Real.one_le_exp (mul_nonneg
      (div_nonneg (D0.small_pos hd h).le (by norm_num)) (Nat.cast_nonneg _))
    refine (z_demand hd Q ε h p x w η H c o hde hz htr (hwin hz)).trans ?_
    refine le_trans ?_ (le_mul_of_one_le_left (mul_nonneg (mul_nonneg
      (mul_nonneg (add_nonneg (zArmBase_nn ..) (uArmBase_nn ..)) (armDecay_nn ..))
      (Real.exp_pos _).le) (Real.exp_pos _).le) hf)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (uArmBase_nn ..))
        (armDecay_nn ..)) (Real.exp_pos _).le) (Real.exp_pos _).le
  refine (u_demand hd Q ε h p x w η H c o hr ht hw hs hc hde hz htr).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (zArmBase_nn ..))
      (armDecay_nn ..)) (Real.exp_pos _).le) (Real.exp_pos _).le) (Real.exp_pos _).le

def armColumn := B₀ * Real.exp (Real.log d / 32768) * geom β₀

theorem armColumn_nn : 0 ≤ armColumn hd ε h :=
  mul_nonneg (mul_nonneg (add_nonneg (zArmBase_nn ..) (uArmBase_nn ..))
    (Real.exp_pos _).le) (geom_nn _)

include hd in
private theorem arm_volume (R : ℕ) :
    armDecay d R * Real.exp (Real.log d / 65536 * (2 + (R:ℝ))) ≤
      Real.exp (Real.log d / 32768) *
        (((d:ℝ)⁻¹)^R * Real.exp (Real.log d / 16384 * (R:ℝ))) := by
  unfold armDecay
  rw [mul_assoc, mul_left_comm (Real.exp (Real.log d / 32768)), ← Real.exp_add, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  linarith only [mul_nonneg (ConcreteCA1.L.log_pos_of_two_le hd).le (Nat.cast_nonneg (α:=ℝ) R)]

theorem arm_slot (L : Plan d) (wd i : ℕ) (name : Option (TieName d)) (s : Fin d)
    {v : D4.Inc d → ℝ}
    (hv : ∀ q ∈ D4.atSlot L x w wd i name s, v q ≤
      armCode hd ε h x w q * Real.exp (Real.log d / 65536 * (2 + (q.1.traj:ℝ))))
    (A : List x.V) (t : CA2.Key x.V) :
    (∑ q ∈ (D4.atSlot L x w wd i name s).toFinset.filter
      (fun q => D4.tagOf x q.1 = some t ∧ q.1.legs = [A.map vEnc]), v q) ≤
      armColumn hd ε h * (((d : ℝ)⁻¹) ^ (A.length - 1) *
        Real.exp (Real.log d / 16384 * ((A.length - 1 : ℕ) : ℝ))) := by
  let R := A.length - 1
  let E := Real.exp (Real.log d / 32768)
  let M := ((d : ℝ)⁻¹)^R * Real.exp (Real.log d / 16384 * (R:ℝ))
  have hB : 0 ≤ B₀ := add_nonneg (zArmBase_nn ..) (uArmBase_nn ..)
  have hC : 0 ≤ B₀ * E * M := mul_nonneg (mul_nonneg hB (Real.exp_pos _).le)
    (mul_nonneg (pow_nonneg (by positivity) _) (Real.exp_pos _).le)
  refine le_trans (code_mass x w L wd i name s A t hC (D0.tube_pos hd ε h) ?_) ?_
  · intro q hq
    obtain ⟨hmem,htag,hlegs⟩ := mem_filter.mp hq
    have hslot := List.mem_toFinset.mp hmem
    have hde : D4.demand q.1 := by
      cases hch : q.1.ch <;> simp [D4.tagOf,hch,D4.demand] at htag ⊢
    have hR : armIndex q.1 = R := by simp [armIndex,D4.mainLeg,hlegs,R]
    have htraj : q.1.traj = R :=
      (slot_traj L x w wd i name s q hslot hde).trans hR
    refine (hv q hslot).trans ?_
    rw [armCode,htraj,hR]
    split
    · have hc := mul_le_mul_of_nonneg_left (arm_volume hd R) hB
      refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc (show 0 ≤ Real.exp (-(β₀ * (altIndex q.1:ℝ))) from
          (Real.exp_pos _).le)) (show 0 ≤ Real.exp (-(β₀ * depth q.1)) from
            (Real.exp_pos _).le)).trans_eq ?_)
      · ring
      · dsimp [altIndex,E,M]; ring
    · rw [zero_mul]
      exact mul_nonneg (mul_nonneg hC (Real.exp_pos _).le) (Real.exp_pos _).le
  · dsimp only [armColumn,E,M,R]
    exact le_of_eq (mul_right_comm _ _ _)

end CritFPTAS.CA1V2J.P16.P16K3.ReqRead
end
