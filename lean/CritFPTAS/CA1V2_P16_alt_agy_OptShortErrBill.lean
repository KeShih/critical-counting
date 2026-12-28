import CritFPTAS.CA1V2_P16_alt_agy_OptShortErrSeries
import CritFPTAS.CA1V2_P16K3_ShortTransfer
import CritFPTAS.CA1V2_P16K3_ShortMenu
import CritFPTAS.CA1V2_P16K3_ShortRoute

/-!
# The bill for nonstatic terms at a single short block

The static terminal is multiplied by the spread of the preceding stop
errors. A corrected terminal has its own square-summable screen.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ShortForm
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D4 P21 P12 P12.altCodex P16
open AH.N.RD8S (slotL)
open ConcreteC (vEnc vDec)
open altAgy altAgy.W2 altAgyR2 LinkSum
open LinkForm (issue code stopRow extra byTime linkPrice linkKappa charge_by_time)
open P16K P16K.P3acx
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
set_option autoImplicit false
variable {d m : ℕ}
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "s₀" => (D0.small hd ε)
local notation "t₀" => (D0.tube hd ε h)
local notation "X₀" => (P21.Path.Index d x.t × Part d x.t)


local notation "χ₀" => (SCB25.KBDTol.χ (D0.tolerance hd ε h))
local notation "δ₀" => (δK hd ε h)
local notation "U₀" => (screenAt hd Q ε h p x w η)

def errBase : ℝ :=
  ((d : ℝ) - 1) * SCAn.A20.a20C (D0.layout hd ε).ε0 *
    ETilt.pref hd ε h * menuBase hd ε h

def errCost (B R : ℝ) : ℝ :=
  errSeries d (errBase hd ε h) (degreePrice hd ε h B) (ETilt.cont hd ε) (gapPrice hd ε R)

include h in
private theorem cover_nn : 0 ≤ ((d : ℝ) - 1) * SCAn.A20.a20C (D0.layout hd ε).ε0 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hε : 0 < (D0.layout hd ε).ε0 :=
    div_pos (D0.small_pos hd h) (mul_pos (by norm_num) (D0.tagPrice_pos hd _))
  exact mul_nonneg (by linarith only [hd']) (zero_le_one.trans (SCAn.A20.one_le_a20C hε))

theorem errBase_nn : 0 ≤ errBase hd ε h :=
  mul_nonneg (mul_nonneg (cover_nn hd ε h) (ETilt.pref_pos hd ε h).le) (menuBase_nn hd ε h)

private def flagAlt (n : ℕ) (b : Bool) : Option (ℕ × Bool) :=
  if n = 0 then none else some (n,b)

private def switchDist (y : X₀) : ℕ :=
  ((y.2.recd.base.rows.getLast?.map RowD.alt).join.map Prod.fst).getD 0

theorem err_path (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t)
    (hbr : (x.P.bareRun w).isSome) (hs : SampleGood hd Q ε h p x η)
    {u : U3} (hu : ∀ i, ‖u i‖ ≤ (L₀).K.ρu)
    {zv : ℂ} (hzv : ‖zv‖ ≤ Real.exp (L₀).K.ν)
    (v : ℂ) (θ : Fin x.t → Fin m)
    (M : Fin (x.t+1) → ℝ) (hM : ∀ i, 0 < M i)
    (j : Fin x.t) (s : Fin d) (path : List x.V) (alt : Option (ℕ × Bool))
    (hpath : path ∈ D4.arms x w j.val s false) (halt : AltOK x.t j.val alt)
    (k l G : ℕ) (hk : 2 ≤ k)
    {B₀ B₁ Y R δ : ℝ} (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hY : 0 ≤ Y)
    (hR : Y * Real.exp s₀ ≤ R) (hδ : δ ≤ s₀)
    (S : Finset X₀) (hN : S.Nonempty)
    (hS : ∀ y ∈ S, y.1 ∈ P21.Path.indices L₀ p x ∅ ∧
      [y.2] ∈ split L₀ p x (P21.Path.replayAt L₀ p x ∅ y.1) ∧
      [y.2] ∈ D4.decorate L₀ p x w [y.2.hist] ∧
      D4.filterPair L₀ x w y.2.recd y.2.recd ∧
      isOptPart L₀ p x y.2 ∧ HasShort y.2 ∧
      (∃ q ∈ D4.rows y.2.recd, q.1.term ≠ .static) ∧
      y.2.recd.base.tmark = j.val ∧ y.2.recd.base.tslot = s ∧
      y.2.recd.base.rows.getLast?.map D4.mainLeg = some (path.map vEnc) ∧
      y.2.recd.base.rows.getLast?.map RowD.alt = some alt ∧
      (∃ tb, y.2.recd.base.rows.getLast?.map RowD.term = some tb) ∧
      y.2.recd.base.kDeg = k ∧ y.2.recd.base.lCont = l ∧ y.2.recd.base.Gst = G)
    (hprice : ∀ y ∈ S, ∀ z : P12.Profile d, P12.FitsProfile y.2 z →
      (∀ i, D5.stopGap y.2.recd.base (issue z j i).val = z.2.2.2.1 i) →
      ∀ i, linkPrice hd Q ε h p x w η y.2.recd z j i .static ≤ B₀ * Y ^ (z.2.2.2.1 i) ∧
      (∑ c ∈ extra x w z j i, linkPrice hd Q ε h p x w η y.2.recd z j i c) ≤
        M (issue z j i).castSucc * (B₁ * Y ^ (z.2.2.2.1 i))) :
    ∑ y ∈ S, Real.exp (-(∑ i ∈ footprint' L₀ x [y.2], charge (byTime x M i))) *
      Real.exp (δ * (footprint' L₀ x [y.2]).card) *
      ‖rawExact hd Q ε h p x w η a u zv v θ [y.2]‖ ≤
    errBase hd ε h * (t₀ * degreePrice hd ε h (B₀+B₁))^k * (ETilt.cont hd ε)^l *
      (gapPrice hd ε R)^G * (spread x s₀ M j + U₀ j.castSucc) *
      armFactor d (path.length - 1) * Real.exp (-(cAlt d / 4 * ((alt.map Prod.fst).getD 0 : ℝ))) := by
  classical
  obtain ⟨y₀, _⟩ := hN
  let J := y₀.2.recd
  let W (y : X₀) := Real.exp (-(∑ i ∈ footprint' L₀ x [y.2], charge (byTime x M i))) *
      Real.exp (δ * (footprint' L₀ x [y.2]).card) *
      ‖rawExact hd Q ε h p x w η a u zv v θ [y.2]‖
  let f (y : X₀) := (y.2.recd.base.rows.getLast?.map RowD.term).getD .static
  let T := S.image f
  let A := spread x s₀ M j
  let D := ((d : ℝ) - 1) * SCAn.A20.a20C (D0.layout hd ε).ε0
  let C := ETilt.pref hd ε h * (t₀ * degreePrice hd ε h (B₀+B₁)) ^ k *
      (ETilt.cont hd ε) ^ l * (gapPrice hd ε R) ^ G * D
  let V (tb : CTerm) :=
    let qb := source L₀ x j.val s path alt tb
    Real.exp ((s₀ / 2) * ((path.length - 1 + 2 : ℕ) : ℝ)) *
      (if tb = .static then A else 1) *
      (Real.exp (t₀ * (qb.1.kappa : ℝ)) *
        ‖altAgy.unitBefore L₀ p x w η J qb.1 (.inr (j.castSucc,s))‖ *
        Real.exp (s₀ * (((alt.map Prod.fst).getD 0 : ℕ) : ℝ)))
  have hC : 0 ≤ C := by
    have hD : 0 ≤ D := cover_nn hd ε h
    have hB : 0 ≤ degreePrice hd ε h (B₀+B₁) :=
      mul_nonneg (linkBase_nonneg hd ε h (add_nonneg hB₀ hB₁)) (Real.exp_pos _).le
    have hL : 0 ≤ ETilt.cont hd ε := mul_nonneg (optLRate_pos hd ε).le (Real.exp_pos _).le
    have hg : 0 ≤ gapPrice hd ε R :=
      mul_nonneg ((mul_nonneg hY (Real.exp_pos _).le).trans hR) (Real.exp_pos _).le
    have := ETilt.pref_pos hd ε h
    have ht' := D0.tube_pos hd ε h
    unfold C
    positivity
  have hA : 0 ≤ A := (spread_pos x s₀ M (D0.small_pos hd h).le hM j).le
  have htb (tb : CTerm) : ∑ y ∈ S.filter (fun y => f y = tb), W y ≤ C * V tb := by
    let A' := if tb = .static then A else 1
    have hA' : (A' = spread x s₀ M j ∧ tb = .static) ∨ A' = 1 := by
      by_cases htb : tb = .static
      · exact Or.inl ⟨if_pos htb,htb⟩
      · exact Or.inr (if_neg htb)
    let S' := S.filter (fun y => f y = tb)
    have hb := fixed_slice hd Q ε h p x w η a hr ht hu hzv v θ M hM j s path alt tb
      J k l G hB₀ hB₁ hY hA' hR hδ S' (fun y hy => by
        obtain ⟨hy₀, hf⟩ := mem_filter.mp hy
        obtain ⟨hi,hsp,hdec,hfp,ho,hsh,he,htm,hts,hm,ha,⟨c,hc⟩,hk',hl,hg⟩ := hS y hy₀
        refine ⟨hi,hsp,hdec,hfp,ho,hsh,he,htm,hts,hm,ha,?_,hk',hl,hg⟩
        rw [← hf]
        unfold f
        simp only [hc, Option.getD_some]) (fun y hy => hprice y (mem_filter.mp hy).1)
    dsimp only at hb
    rw [if_pos hk] at hb
    refine hb.trans_eq ?_
    have hε0 : (D6.Grid L₀ p x).ε0 = (D0.layout hd ε).ε0 := rfl
    rw [hε0]
    dsimp only [C, V, A', D]
    ring
  have hmenu := menu_weighted hd Q ε h p x (shifted_mark hd) (shifted_slope hd) w η
    hbr hs J j s path hpath alt halt T A hA
  change ∑ y ∈ S, W y ≤ _
  rw [← sum_fiberwise_of_maps_to (s := S) (t := T) (g := f) (fun y hy => mem_image_of_mem _ hy) W]
  refine (sum_le_sum (fun t _ => htb t)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hmenu hC).trans_eq ?_
  unfold errBase C D A armFactor armRate altRate
  ring

theorem err_placed (hx : OK (L₀).K ε p x) (ht : (L₀).block.g + 1 < x.t)
    (hw : x.P.live w) (hs : SampleGood hd Q ε h p x η)
    {u : U3} (hu : ∀ i, ‖u i‖ ≤ (L₀).K.ρu)
    {zv : ℂ} (hzv : ‖zv‖ ≤ Real.exp (L₀).K.ν)
    (v : ℂ) (θ : Fin x.t → Fin m)
    (M : Fin (x.t+1) → ℝ) (hM : ∀ i, 0 < M i)
    {B₀ B₁ Y R δ : ℝ} (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hY : 0 ≤ Y)
    (hR : Y * Real.exp s₀ ≤ R) (hδ : δ ≤ s₀) (hgap : gapPrice hd ε R < 1)
    (hTube : t₀ * degreePrice hd ε h (B₀+B₁) ≤ 1/2)
    (hprice : ∀ (y : X₀), y.1 ∈ P21.Path.indices L₀ p x ∅ →
      [y.2] ∈ split L₀ p x (P21.Path.replayAt L₀ p x ∅ y.1) →
      [y.2] ∈ D4.decorate L₀ p x w [y.2.hist] →
      D4.filterPair L₀ x w y.2.recd y.2.recd →
      isOptPart L₀ p x y.2 → HasShort y.2 → ∀ z : P12.Profile d, P12.FitsProfile y.2 z →
      ∀ j : Fin x.t, y.2.recd.base.tmark = j.val →
      (∀ i, D5.stopGap y.2.recd.base (issue z j i).val = z.2.2.2.1 i) →
      ∀ i, linkPrice hd Q ε h p x w η y.2.recd z j i .static ≤ B₀ * Y ^ (z.2.2.2.1 i) ∧
      (∑ c ∈ extra x w z j i, linkPrice hd Q ε h p x w η y.2.recd z j i c) ≤
        M (issue z j i).castSucc * (B₁ * Y ^ (z.2.2.2.1 i))) :
    ∑ γ ∈ singleShortErrComps hd Q ε h p x w,
      Real.exp (-(∑ i ∈ footprint' L₀ x γ.1.1.2, charge (byTime x M i))) *
      Real.exp (δ * (footprint' L₀ x γ.1.1.2).card) *
      ‖cutOptW hd Q ε h p x w η a u zv v θ γ‖ ≤
    errCost hd ε h (B₀+B₁) R * t₀^2 *
      ∑ j : Fin x.t, (spread x s₀ M j + U₀ j.castSucc) * shLoopVec hd ε x w j.val := by
  classical
  have hbr : (x.P.bareRun w).isSome := x.P.sdl_bareLive_of_live w hw
  let F (I : Finset (Site' x)) (z : ℂ) := Real.exp (-(∑ i ∈ I, charge (byTime x M i))) *
    Real.exp (δ * I.card) * ‖z‖
  let P₀ := (emptyShortErrPlaced hd Q ε h p x w).filter
    (fun y => D4.obstacles (L₀).block (permanents x.P w) y.2.recd)
  let wt (y : X₀) := rawExact hd Q ε h p x w η a u zv v θ [y.2]
  let W (y : X₀) := F (footprint' L₀ x [y.2]) (wt y)
  let S := P₀.filter (fun y => wt y ≠ 0)
  have hW (y : X₀) : 0 ≤ W y :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (norm_nonneg _)
  have he : ∑ y ∈ S, W y = ∑ y ∈ P₀, W y := by
    refine sum_subset (filter_subset _ _) fun y hy hn => ?_
    have hz : wt y = 0 := Classical.byContradiction fun hne => hn (mem_filter.mpr ⟨hy,hne⟩)
    simp [W, F, hz]
  refine (sum_transfer hd Q ε h p x hx w hw η a u zv v θ F).trans_le ?_
  change ∑ y ∈ P₀, W y ≤ _
  rw [← he]
  have hg (y : X₀) (hy : y ∈ S) :=
    nonzero_geometry hd Q ε h p x hx w hw η a u zv v θ
      (y := y) (mem_filter.mp hy).1 (mem_filter.mp hy).2
  let P := fun (y : X₀) (s : Fin d) (b : Bool) (q : List x.V) =>
    y.2.recd.base.tslot = s ∧
    y.2.recd.base.rows.getLast?.map D4.mainLeg = some (q.map vEnc) ∧
    y.2.recd.base.rows.getLast?.map RowD.alt = some (flagAlt (switchDist x y) b) ∧
    q ∈ D4.arms x w y.2.recd.base.tmark s false ∧
    AltOK x.t y.2.recd.base.tmark (flagAlt (switchDist x y) b)
  have hj (y : X₀) (hy : y ∈ S) : y.2.recd.base.tmark < x.t := by
    obtain ⟨j,_,_,_,_,_,_,_,_,_,_,_,htm,_⟩ := hg y hy
    exact htm.trans_lt j.isLt
  have hk (y : X₀) (hy : y ∈ S) : 2 ≤ y.2.recd.base.kDeg := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hk,_⟩ := hg y hy
    exact hk
  have hc (y : X₀) (hy : y ∈ S) (j : Fin x.t) (hjy : y.2.recd.base.tmark = j.val) :
      ∃ s b q, P y s b q ∧ reaches hd ε x w j q := by
    obtain ⟨j',s,q,t,_,_,_,_,_,_,_,_,htm,hts,hl,ha,_,_,hp,ht',_,hr,harm,hrel⟩ := hg y hy
    have heq : j' = j := Fin.ext (htm.symm.trans hjy)
    subst j'
    have hflag : ∃ b, flagAlt (switchDist x y) b = t := by
      unfold switchDist
      rw [ha]
      rcases ht' with rfl | ⟨n,b,hn,_,rfl⟩
      · exact ⟨false,rfl⟩
      · exact ⟨b, if_neg (by exact Nat.ne_of_gt hn)⟩
    obtain ⟨b,hb⟩ := hflag
    refine ⟨s,b,q,⟨hts,hl,ha.trans (congrArg some hb.symm),?_,?_⟩,?_,harm,hrel⟩
    · rwa [hjy]
    · rwa [hjy,hb]
    · exact mem_Icc.mpr ⟨(mem_Icc.mp hr).1, (mem_Icc.mp hr).2.trans (min_le_left _ _)⟩
  have hB : 0 ≤ degreePrice hd ε h (B₀+B₁) :=
    mul_nonneg (linkBase_nonneg hd ε h (add_nonneg hB₀ hB₁)) (Real.exp_pos _).le
  have hL : 0 ≤ ETilt.cont hd ε := mul_nonneg (optLRate_pos hd ε).le (Real.exp_pos _).le
  have hG : 0 ≤ gapPrice hd ε R :=
    mul_nonneg ((mul_nonneg hY (Real.exp_pos _).le).trans hR) (Real.exp_pos _).le
  refine err_total hd ε x w S W hW (fun y => y.2.recd.base.tmark) (fun y => y.2.recd.base.kDeg)
    (fun y => y.2.recd.base.lCont) (fun y => y.2.recd.base.Gst) (switchDist x) hj hk P hc
    (fun j => spread x s₀ M j + U₀ j.castSucc)
    (fun j => add_nonneg (spread_pos x s₀ M (D0.small_pos hd h).le hM j).le
      (screenAt_nn hd Q ε h p x w η j.castSucc))
    (errBase_nn hd ε h) (D0.tube_pos hd ε h).le hB hL hG hTube
    (ETilt.rates hd ε h).1.1 hgap ?_
  intro j k l g n s b q hk U hU hN hb
  obtain ⟨y₀,hy₀⟩ := hN
  obtain ⟨htm,_,_,_,ha,_,_,_,hp,ht'⟩ := hb y₀ hy₀
  rw [htm] at hp
  rw [htm,ha] at ht'
  have hslice := err_path hd Q ε h p x w η a hx.1 ht hbr hs hu hzv v θ M hM
    j s q (flagAlt n b) hp ht' k l g hk hB₀ hB₁ hY hR hδ U ⟨y₀,hy₀⟩
    (fun y hy => by
      obtain ⟨_,_,_,_,tb,hi,hsp,hdec,hfp,ho,hsh,he,_,_,_,_,htb,_⟩ := hg y (hU hy)
      obtain ⟨htm,hk',hl,hg',ha,hts,hleg,halt,_⟩ := hb y hy
      rw [ha] at halt
      exact ⟨hi,hsp,hdec,hfp,ho,hsh,he,htm,hts,hleg,halt,⟨tb,htb⟩,hk',hl,hg'⟩)
    (fun y hy z hz => by
      obtain ⟨_,_,_,_,_,hi,hsp,hdec,hfp,ho,hsh,_⟩ := hg y (hU hy)
      exact hprice y hi hsp hdec hfp ho hsh z hz j (hb y hy).1)
  have hd' : ((flagAlt n b).map Prod.fst).getD 0 = n := by
    by_cases hn : n = 0 <;> simp [flagAlt, hn]
  rw [hd'] at hslice
  exact hslice

/-- Express the short-block price in terms of the common stop series. -/
theorem errCost_eq (B R : ℝ) :
    errCost hd ε h B R =
      2 * (d : ℝ) * ((d : ℝ) - 1) * SCAn.A20.a20C (D0.layout hd ε).ε0 *
        menuBase hd ε h * degreePrice hd ε h B * totalPrice hd ε h B R *
        (1 - Real.exp (-(cAlt d / 4)))⁻¹ := by
  unfold errCost errSeries errBase totalPrice
  ring

theorem errCost_nn {B R : ℝ} (hgap : gapPrice hd ε R < 1) :
    0 ≤ errCost hd ε h B R := by
  have hL : 0 < 1 - ETilt.cont hd ε := sub_pos.mpr (ETilt.rates hd ε h).1.1
  have hG : 0 < 1 - gapPrice hd ε R := sub_pos.mpr hgap
  have ha : 0 < 1 - Real.exp (-(cAlt d / 4)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos (cAlt_pos hd) (by norm_num))))
  have hC := errBase_nn hd ε h
  unfold errCost errSeries
  positivity

/-- The error bill of a single short block, under a common upper score.
All coefficients in the price assumption are independent of the input. -/
theorem err_log (hx : OK (L₀).K ε p x) (ht : (L₀).block.g + 1 < x.t)
    (hw : x.P.live w) (hs : SampleGood hd Q ε h p x η)
    (M : Fin (x.t+1) → ℝ) (hM : ∀ i, 0 < M i)
    {E B₀ B₁ Y R : ℝ} (hE : 0 ≤ E) (hstatic : P16K.scoreE hd Q ε h p x w η a ≤ 2 * E)
    (hunit : scoreEOf hd Q ε h p x (units hd Q ε h p x) w η a ≤ 2 * E)
    (hm : ∑ i, M i ^ 2 ≤ χ₀ * E / 128)
    (hsq : ∑ j, spread x s₀ M j ^ 2 ≤ χ₀ * E / 64)
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hY : 0 ≤ Y)
    (hR : Y * Real.exp s₀ ≤ R) (hgap : gapPrice hd ε R < 1)
    (hTube : t₀ * degreePrice hd ε h (B₀+B₁) ≤ 1/2)
    (hbudget : errCost hd ε h (B₀+B₁) R * t₀ ^ 2 *
        (χ₀ / 64 + 2 * MarkerScale.coef hd ε h + 2 * C_shLoopSq hd ε) ≤ χ₀ / 128)
    (hprice : ∀ (y : X₀), y.1 ∈ P21.Path.indices L₀ p x ∅ →
      [y.2] ∈ split L₀ p x (P21.Path.replayAt L₀ p x ∅ y.1) →
      [y.2] ∈ D4.decorate L₀ p x w [y.2.hist] →
      D4.filterPair L₀ x w y.2.recd y.2.recd →
      isOptPart L₀ p x y.2 → HasShort y.2 → ∀ z : P12.Profile d, P12.FitsProfile y.2 z →
      ∀ j : Fin x.t, y.2.recd.base.tmark = j.val →
      (∀ i, D5.stopGap y.2.recd.base (issue z j i).val = z.2.2.2.1 i) →
      ∀ i, linkPrice hd Q ε h p x w η y.2.recd z j i .static ≤ B₀ * Y ^ (z.2.2.2.1 i) ∧
      (∑ c ∈ extra x w z j i, linkPrice hd Q ε h p x w η y.2.recd z j i c) ≤
        M (issue z j i).castSucc * (B₁ * Y ^ (z.2.2.2.1 i))) :
    ∃ H : Site' x → ℝ, (∀ i, 0 ≤ H i) ∧
      (∑ i, H i) + (∑ γ ∈ singleShortErrComps hd Q ε h p x w,
      Real.log (1 + Real.exp (-(∑ i ∈ footprint' L₀ x γ.1.1.2, H i)) *
       (Real.exp (δ₀ * ((footprint' L₀ x γ.1.1.2).card : ℝ)) *
         atRadius hd Q ε h p x w η a γ))) ≤ χ₀ * E / 64 := by
  let H := fun i => charge (byTime x M i)
  have hsum : ∑ i, H i ≤ χ₀ * E / 128 := (charge_by_time x M).trans hm
  have hbr : (x.P.bareRun w).isSome := x.P.sdl_bareLive_of_live w hw
  have ht' : 1 ≤ x.t := by omega
  have hmarker := (screenAt_sq_sum hd Q ε h p x w η a ht' hbr).trans
    (mul_le_mul_of_nonneg_left hunit (MarkerScale.coef_pos hd ε h).le)
  have hloop := (shLoopVec_sq_sum_le hd Q ε h p x w hbr η a).trans
    (mul_le_mul_of_nonneg_left hstatic (C_shLoopSq_nonneg hd ε))
  have hmix := (marker_loop hd ε x w (spread x s₀ M) U₀).trans
    (add_le_add (add_le_add hsq hmarker) hloop)
  have hbudget' : errCost hd ε h (B₀+B₁) R * t₀^2 *
      (∑ j : Fin x.t, (spread x s₀ M j + U₀ j.castSucc) * shLoopVec hd ε x w j.val)
      ≤ χ₀ * E / 128 := by
    refine (mul_le_mul_of_nonneg_left hmix (mul_nonneg
      (errCost_nn hd ε h hgap) (sq_nonneg _))).trans ?_
    rw [show χ₀ * E / 64 + MarkerScale.coef hd ε h * (2*E) + C_shLoopSq hd ε * (2*E) =
        (χ₀ / 64 + 2 * MarkerScale.coef hd ε h + 2 * C_shLoopSq hd ε) * E by ring,
      ← mul_assoc, show χ₀ * E / 128 = χ₀ / 128 * E by ring]
    exact mul_le_mul_of_nonneg_right hbudget hE
  have hu : ∀ i : Fin 3, ‖(fun _ : Fin 3 => (D0.tube hd ε h : ℂ)) i‖ ≤ (L₀).K.ρu := by
    intro i
    rw [Complex.norm_real, Real.norm_of_nonneg (D0.tube_pos hd ε h).le]
    exact le_rfl
  have hz : ‖(Real.exp (L₀).K.ν : ℂ)‖ ≤ Real.exp (L₀).K.ν := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hδ : δ₀ ≤ s₀ :=
    le_trans (min_le_right _ _) (by linarith only [D0.small_pos hd h])
  have hraw := (err_placed hd Q ε h p x w η a hx ht hw hs
    (u := fun _ => (D0.tube hd ε h : ℂ)) hu hz 0 (firstOrder Q x.t)
    M hM hB₀ hB₁ hY hR hδ hgap hTube hprice).trans hbudget'
  refine ⟨H, fun i => charge_nn _, ?_⟩
  rw [show χ₀ * E / 64 = χ₀ * E / 128 + χ₀ * E / 128 by ring]
  refine add_le_add hsum (le_trans ?_ hraw)
  refine sum_le_sum fun γ _ => ?_
  rw [shAtRadius_eq hd Q ε h p x w η a γ]
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
  rw [add_sub_cancel_left, mul_assoc]


end CritFPTAS.CA1V2J.P16.P16K3.ShortForm
