import CritFPTAS.CA1V2_P16K3_ReqPrefixActual
import CritFPTAS.CA1V2_P16K3_ReqMatAtom

/-! A simultaneous prepaid column for distinguished stop changes. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRead.Kernel
open Finset AH ReadoutAsm CA2 SC.Phi SC.Proj SCShort D8 P8 P16 P16K altAgy altNamed altAgyR2
open Probe2Layout Probe2Layout.PTree SC.Words ConcreteD
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (ht : 1 ≤ x.t) (w : Word d x.t)
  (hw : (x.P.bareRun w).isSome) (η : D6.Sample (plan hd Q ε h) p x) (b : ℕ → ℝ)
local notation "L₀" => (plan hd Q ε h)
local notation "L₁" => (ShortLabel (d-1))
local notation "U₁" => (W2.CanonPart d x.t)
local notation "a₀" => (P7.ask x w hd)
local notation "a₂" => (aZ2 hd ε)
local notation "s₀" => (D0.small hd ε)
local notation "ν₀" => (D0.tube hd ε h)
local notation "g₀" => (CgZ4 hd ε)
local notation "K₁" => (qualified hd Q ε h p x w η)
local notation "R₁" => (actualLabel hd Q ε h p x w)
local notation "A₁" => (atom hd Q ε h p x w)
local notation "I₁" => (incidence hd Q ε h p x w)
open private matRates stopTilt from CritFPTAS.CA1V2_P16K3_ReqMatAtom

def stopFactor := Real.exp (s₀ * (4 * g₀ + 1))

def stopCoef := stopFactor hd ε ^ 2 * (total hd ε h * d)

theorem stopCoef_nn : 0 ≤ stopCoef hd ε h :=
  mul_nonneg (sq_nonneg _) (mul_nonneg (total_nn ..) (Nat.cast_nonneg _))

def stopLive (e : P7.Entry d) : Prop :=
  K₁ e ∧ e.2.1.ch = .stop ∧ e.2.1.term = .z4 ∧ e.2.1.kappa = 1 + e.2.1.rho ∧
  ∃ c ∈ D8.placements L₀ p x w, e ∈ P7.ordered x c
local notation "Z₁" => (stopLive hd Q ε h p x w η)

include ht hw in
theorem stopLive_of_part (hη : η.1 ∈ indepSets x.P.G x.P.S) {v : ℂ} (hv : v ∈ dom L₀)
    (a : D7.Cover L₀ p x) (H : Fin (x.t+1) → ℝ)
    (hr : 1 ≤ p.R) {c : List (Part d x.t)} (hc : c ∈ D8.placements L₀ p x w)
    {I : Part d x.t} (hI : I ∈ c) (hD : I.recd.base.tkind = .D)
    (hP : partW hd Q ε h p x w η a v H (W2.canonPart L₀ p I) ≠ 0)
    {q : D4.Inc d} (hq : q ∈ ReqLayout.front I) (hz : q.1.term = .z4) :
    Z₁ (I.recd,q) := by
  have ho := ReqStop.prefixOK_of_placed hd Q ε h p x w hr hc hI
  obtain ⟨ij,_,hs⟩ := P7K.S3w.forall₂_mem ho.1 hq
  obtain ⟨_,_,_,hc',_⟩ := P7K.S4c.stopped_data L₀ x w hs
  have hm : q ∈ D4.rows I.recd := List.mem_of_mem_take hq
  refine ⟨qualified_of_part hd Q ε h p x ht w hw η hη hv a H hr hc hI hD hP hm hz,
    hc',hz,stopTilt hd Q ε h x w hs hz,c,hc,?_⟩
  exact List.mem_flatMap.mpr ⟨I,hI,List.mem_map.mpr ⟨q,hm,rfl⟩⟩

variable (G : Finset (W2.CanonPart d x.t))

private def stopBid (e : P7.Entry d) : ℝ :=
  stopFactor hd ε * (Real.exp (a₂ / 4 * e.2.1.rho) * incidence hd Q ε h p x w G e)
local notation "B₁" => (stopBid hd Q ε h p x w G)

private theorem bid_nn (e : P7.Entry d) : 0 ≤ B₁ e :=
  mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le
    (sum_nonneg fun _ _ => edgePrice_nn ..))

private theorem bid_sq (e : P7.Entry d) :
    B₁ e ^ 2 ≤ stopFactor hd ε ^ 2 * (atomWeight hd ε (A₁ e) *
       (incidence hd Q ε h p x w G e + (d:ℝ)^(A₁ e).2.1.m0 * incidence hd Q ε h p x w G e ^ 2)) := by
  have hI : 0 ≤ incidence hd Q ε h p x w G e := sum_nonneg fun _ _ => edgePrice_nn ..
  rw [stopBid,mul_pow,mul_pow]
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (sq_nonneg _) (Real.exp_pos _).le)
    (sq_nonneg _)
  · rw [← Real.exp_nat_mul,atomWeight,Real.exp_le_exp]
    have hA : (A₁ e).2.2 = e.2.1.rho := rfl
    rw [hA]
    push_cast
    refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left (mul_nonneg (cZ8_pos hd ε g₀).le
      (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))))
    ring
  · exact (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by exact_mod_cast
      (le_trans (by decide : 1 ≤ 2) hd) : (1:ℝ) ≤ d))).trans (le_add_of_nonneg_left hI)

private theorem bid_le (e : P7.Entry d) (hc : e.2.1.ch = .stop)
    (hk : e.2.1.kappa = 1 + e.2.1.rho) :
    Real.exp (ν₀ * e.2.1.kappa) * incidence hd Q ε h p x w G e ≤
      B₁ e * Stop.price hd ε ^ (D5.stopGap e.1.base e.2.1.pos) := by
  let j := D5.stopGap e.1.base e.2.1.pos
  by_cases hj : j ≤ g₀ + 2*e.2.1.rho
  · rw [hk,stopBid,stopFactor,Stop.price_eq hd ε h,Stop.tilt,← Real.exp_nat_mul]
    rw [← mul_assoc,mul_right_comm _ (incidence hd Q ε h p x w G e),← Real.exp_add,← Real.exp_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
      (sum_nonneg fun _ _ => edgePrice_nn ..)
    have hs := D0.small_pos hd h
    have hj' : (j:ℝ) ≤ g₀ + 2*(e.2.1.rho:ℝ) := by exact_mod_cast hj
    push_cast
    linarith only [hs,mul_le_mul_of_nonneg_left hj' hs.le,
      mul_le_mul_of_nonneg_right (tube_le_small_div_16 hd ε h)
        (by positivity : 0 ≤ 1+(e.2.1.rho:ℝ)),
      mul_le_mul_of_nonneg_right (matRates hd ε h) (Nat.cast_nonneg (α := ℝ) e.2.1.rho),
      mul_nonneg hs.le (Nat.cast_nonneg (α:=ℝ) e.2.1.rho)]
  · have hcap : edgeCap hd Q ε h p x w e ≤
        zRestricted hd Q ε h p x w e * (rate hd ε h)⁻¹ := by
      simp only [edgeCap,hc,reduceCtorEq,if_false]
      exact (min_le_left _ _).trans (min_le_right _ _)
    unfold zRestricted at hcap
    rw [if_pos ⟨hc,hj⟩,zero_mul] at hcap
    have hI : incidence hd Q ε h p x w G e ≤ 0 := by
      rw [incidence,edgePrice_sum]
      exact (min_le_right _ _).trans hcap
    exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hI).trans
      (mul_nonneg (bid_nn ..) (pow_nonneg (Stop.price_pos ..).le _))

def StopColumn (V : ℕ → ℝ) : Prop :=
  (∀ i, 0 ≤ V i) ∧
  (∑ i ∈ range (x.t+1), V i ^ 2) ≤ stopCoef hd ε h * G.card ∧
  ∀ e : P7.Entry d, Z₁ e → Real.exp (ν₀ * e.2.1.kappa) * incidence hd Q ε h p x w G e ≤
    V e.2.1.pos * Stop.price hd ε ^ (D5.stopGap e.1.base e.2.1.pos)

include ht hw in
theorem stopColumn_exists (hb : Fits hd Q ε h x w b) (hG : ∀ u ∈ G, emission x u) :
    ∃ V : ℕ → ℝ, StopColumn hd Q ε h p x w η G V := by
  let S := ((D8.placements L₀ p x w).flatMap (P7.ordered x)).toFinset.filter Z₁
  have hmem (e : P7.Entry d) : e ∈ S ↔ Z₁ e := by
    refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
    exact List.mem_toFinset.mpr (List.mem_flatMap.mpr h.2.2.2.2)
  rcases S.eq_empty_or_nonempty with he|hn
  · refine ⟨fun _ => 0,fun _ => le_rfl,?_,fun e hx => ?_⟩
    · simpa using mul_nonneg (stopCoef_nn hd ε h) (Nat.cast_nonneg (α:=ℝ) G.card)
    · exact (notMem_empty _ (he ▸ (hmem e).mpr hx)).elim
  let pos := fun e : P7.Entry d => e.2.1.pos
  let T := S.image pos
  obtain ⟨r,hr⟩ := largest_in_fibres S hn pos B₁
  let V : ℕ → ℝ := fun i => if i ∈ T then B₁ (r i) else 0
  refine ⟨V,fun i => ite_nonneg (bid_nn ..) le_rfl,?_,?_⟩
  · let P := fun i => A₁ (r i)
    have he (i : ℕ) (hi : i ∈ T) : (P i).1.1 = i := (hr i hi).2.1
    have hi : Set.InjOn P (T : Set ℕ) := by
      intro i hi j hj hp
      exact (he i hi).symm.trans ((congrArg (fun a => a.1.1) hp).trans (he j hj))
    have ha (a : Atom d) (ha : a ∈ T.image P) : K₁ (r a.1.1) ∧ A₁ (r a.1.1) = a := by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      rw [he i hi]
      exact ⟨((hmem _).mp (hr i hi).1).1,rfl⟩
    have hZ := atom_z9 hd Q ε h p x ht w hw η b hb G hG (T.image P) (fun a => r a.1.1) ha
    rw [sum_image hi] at hZ
    have hV : (∑ i ∈ range (x.t + 1), V i ^ 2) ≤ ∑ i ∈ T, B₁ (r i) ^ 2 := by
      have hs : (∑ i ∈ range (x.t+1), V i ^ 2) =
          ∑ i ∈ (range (x.t+1)).filter (· ∈ T), B₁ (r i) ^ 2 := by
        rw [sum_filter]
        refine sum_congr rfl fun i _ => ?_
        by_cases hi : i ∈ T <;> simp [V,hi]
      rw [hs]
      exact sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2) (fun _ _ _ => sq_nonneg _)
    refine hV.trans ?_
    rw [stopCoef,mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hZ (sq_nonneg _))
    rw [mul_sum]
    refine sum_le_sum fun i hx => ?_
    rw [he i hx]
    exact bid_sq hd Q ε h p x w G (r i)
  · intro e hx
    have ht : pos e ∈ T := mem_image_of_mem _ ((hmem e).mpr hx)
    refine (bid_le hd Q ε h p x w G e hx.2.1 hx.2.2.2.1).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Stop.price_pos ..).le _)
    rw [show V e.2.1.pos = B₁ (r (pos e)) from if_pos ht]
    exact (hr _ ht).2.2 e ((hmem e).mpr hx) rfl
end CritFPTAS.CA1V2J.P16.P16K3.ReqRead.Kernel
end
