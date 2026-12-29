import CritFPTAS.CA1V2_P16K3_ETilt

/-! Count the original paths after summing the menu of link corrections
over a fixed route. The degree price and the gap rate here are independent
of the particular profile or input. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.LinkSum
open altAgy altAgy.ETilt
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D4 P21 P12 P12.altCodex P16
open AH.N.RD8S (slotL)
open CritFPTAS.CA1V2J.P16.altAgy.W2
open CritFPTAS.CA1V2J.P16.altAgyR2

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option autoImplicit false

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)

def degreePrice (B : ℝ) :=
  let g := D0.gap d (D0.small hd ε)
  let spanK := D0.span d (D0.small hd ε) + 2 * g + 4
  linkBase hd ε h B * Real.exp (2 * D0.small hd ε * (spanK : ℝ))

def gapPrice (R : ℝ) := R * Real.exp (2 * D0.small hd ε)

def totalPrice (B R : ℝ) :=
  2 * pref hd ε h * degreePrice hd ε h B * (1 - cont hd ε)⁻¹ * (1 - gapPrice hd ε R)⁻¹

def routePrice (B Y F : ℝ) (k l G : ℕ) (z : Profile d) :=
  let g := (plan hd Q ε h).block.g
  let padB := G + (D0.span d (D0.small hd ε) + 2 * g + 4) * k + l + (g + 1)
  (D0.tube hd ε h) ^ k * P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l *
    (∏ i : Fin z.1, B * Y ^ (z.2.2.2.1 i)) *
    Real.exp ((D0.small hd ε / 2) * (padB : ℝ) +
      D0.tube hd ε h * ((2 * k + l + padB : ℕ) : ℝ)) * F

theorem route_slice (p : Par) (x : Instc d)
    (hr : 1 ≤ p.R) (ht : (plan hd Q ε h).block.g + 1 < x.t)
    (j : Fin x.t) (S : Finset (P21.Path.Index d x.t × Part d x.t))
    (W : P21.Path.Index d x.t × Part d x.t → ℝ)
    (hw : ∀ e, 0 ≤ W e)
    (hS : ∀ e ∈ S, FreeIso (plan hd Q ε h) p x e.1 e.2 ∧ e.2.recd.base.tmark = j.val)
    {B Y R F : ℝ} (hB : 0 ≤ B) (hY : 0 ≤ Y) (hR : Y * Real.exp (D0.small hd ε) ≤ R)
    (hF0 : 0 ≤ F)
    (hroute : ∀ k l G, ∀ z ∈ P12.profiles hd ε h k l G, ∀ idx, ∀ T ⊆ S,
      (∀ e ∈ T, e.1 = idx ∧ e.2.recd.base.kDeg = k ∧ e.2.recd.base.lCont = l ∧
        e.2.recd.base.Gst = G ∧ P12.FitsProfile e.2 z) →
      ∑ e ∈ T, W e ≤ routePrice hd Q ε h B Y F k l G z) (k l G : ℕ) :
  ∑ xI ∈ S.filter (fun xI =>
          xI.2.recd.base.kDeg = k ∧ xI.2.recd.base.lCont = l ∧ xI.2.recd.base.Gst = G),
        Real.exp (2 * D0.small hd ε * (pad hd ε xI.2.recd.base : ℝ)) * W xI ≤
      (if 1 ≤ k then
        pref hd ε h * (D0.tube hd ε h * degreePrice hd ε h B) ^ k *
          (cont hd ε) ^ l * (gapPrice hd ε R) ^ G * F
      else 0) := by
  classical
  have hslice (k l G : ℕ) :
      ∑ xI ∈ S.filter (fun xI =>
          xI.2.recd.base.kDeg = k ∧ xI.2.recd.base.lCont = l ∧ xI.2.recd.base.Gst = G),
        W xI ≤
      (if 1 ≤ k then
        optPref hd ε h * (D0.tube hd ε h * linkBase hd ε h B) ^ k *
          (optLRate hd ε) ^ l * (R) ^ G * F
      else 0) := by
    set SklG := S.filter (fun xI =>
      xI.2.recd.base.kDeg = k ∧ xI.2.recd.base.lCont = l ∧ xI.2.recd.base.Gst = G)
    by_cases hk : 1 ≤ k
    · rw [if_pos hk]
      have h1 : ∑ xI ∈ SklG, W xI ≤
          ∑ z ∈ P12.profiles hd ε h k l G,
            ∑ xI ∈ SklG.filter (fun xI => P12.FitsProfile xI.2 z),
              W xI :=
        sum_le_sum_filter_of_exists SklG (P12.profiles hd ε h k l G)
          (fun z xI => P12.FitsProfile xI.2 z) _ hw fun xI hxI => by
            obtain ⟨hxS, hk', hl', hG'⟩ := mem_filter.mp hxI
            have hF := (hS xI hxS).1
            obtain ⟨_, z, hz, hfit⟩ := free_has_profile hd Q ε h p x hr hF
            rw [hk', hl', hG'] at hz
            exact ⟨z, hz, hfit⟩
      set padB : ℕ := G + (D0.span d (D0.small hd ε) + 2 * (plan hd Q ε h).block.g + 4) * k + l + ((plan hd Q ε h).block.g + 1)
      have hz_bd (z : Profile d) (_hz : z ∈ P12.profiles hd ε h k l G) :
          ∑ xI ∈ SklG.filter (fun xI => P12.FitsProfile xI.2 z),
            W xI ≤
          P12.altCodex.routeCount hd Q ε h k z *
            P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l *
            (∏ i : Fin z.1,
              B * Y ^ (z.2.2.2.1 i)) *
            Real.exp ((D0.small hd ε / 2) * (padB : ℝ) +
              D0.tube hd ε h * ((2 * k + l + padB : ℕ) : ℝ)) *
            (D0.tube hd ε h) ^ k * F := by
        set Sz := SklG.filter (fun xI => P12.FitsProfile xI.2 z)
        let inds := Sz.image Prod.fst
        have hsum : ∑ e ∈ Sz, W e ≤
            ∑ _idx ∈ inds, routePrice hd Q ε h B Y F k l G z := by
          rw [← sum_fiberwise_of_maps_to (s := Sz) (t := inds) (g := Prod.fst)
            (f := W) (fun e he => mem_image_of_mem _ he)]
          refine sum_le_sum fun idx _ => hroute k l G z _hz idx _ ?_ ?_
          · exact fun _ he => (mem_filter.mp (mem_filter.mp (mem_filter.mp he).1).1).1
          · intro e he
            obtain ⟨he', heq⟩ := mem_filter.mp he
            obtain ⟨he'', hfit⟩ := mem_filter.mp he'
            obtain ⟨_, hk', hl', hG'⟩ := mem_filter.mp he''
            exact ⟨heq, hk', hl', hG', hfit⟩
        rw [sum_const, nsmul_eq_mul] at hsum
        have hcard : (inds.card : ℝ) ≤ P12.altCodex.routeCount hd Q ε h k z := by
          refine free_count_routes_tmark hd Q ε h p x hr ht (j := j.val) (k := k) (z := z)
            inds fun idx hidx => ?_
          obtain ⟨e, he, rfl⟩ := mem_image.mp hidx
          obtain ⟨he', hfit⟩ := mem_filter.mp he
          obtain ⟨heS, hk', _, _⟩ := mem_filter.mp he'
          exact ⟨e.2, (hS e heS).1, (hS e heS).2, hk', hfit⟩
        have hfac : 0 ≤ routePrice hd Q ε h B Y F k l G z := by
          have hsc : 0 ≤ P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l := by
            unfold P12.altCodex.scale; have := (thetaW_pos hd).le; have := zero_le_one.trans (stagePrice_one d); positivity
          have hpr : 0 ≤ ∏ i : Fin z.1, B * Y ^ (z.2.2.2.1 i) :=
            prod_nonneg fun _ _ => mul_nonneg hB (pow_nonneg hY _)
          exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (D0.tube_pos hd ε h).le _) hsc) hpr)
            (Real.exp_pos _).le) hF0
        refine hsum.trans ((mul_le_mul_of_nonneg_right hcard hfac).trans_eq ?_)
        unfold routePrice
        dsimp only
        ring
      have h2 := h1.trans (sum_le_sum hz_bd)
      have hprof := profile_by_link hd ε h Q hB hY hR (k := k) (l := l) (G := G) hk
      dsimp only at hprof
      refine h2.trans ?_
      have hfact : ∑ z ∈ P12.profiles hd ε h k l G,
          P12.altCodex.routeCount hd Q ε h k z *
            P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l *
            (∏ i : Fin z.1,
              B * Y ^ (z.2.2.2.1 i)) *
            Real.exp ((D0.small hd ε / 2) * (padB : ℝ) +
              D0.tube hd ε h * ((2 * k + l + padB : ℕ) : ℝ)) *
            (D0.tube hd ε h) ^ k * F =
          ((∑ z ∈ P12.profiles hd ε h k l G,
            P12.altCodex.routeCount hd Q ε h k z *
              P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l *
              (∏ i : Fin z.1,
                B * Y ^ (z.2.2.2.1 i))) *
            Real.exp ((D0.small hd ε / 2) * (padB : ℝ) +
              D0.tube hd ε h * ((2 * k + l + padB : ℕ) : ℝ))) *
          ((D0.tube hd ε h) ^ k * F) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
        ring
      rw [hfact]
      have h3 := mul_le_mul_of_nonneg_right hprof (mul_nonneg (pow_nonneg (D0.tube_pos hd ε h).le k) hF0)
      refine h3.trans (le_of_eq ?_)
      rw [mul_pow]; ring
    · rw [if_neg hk]
      have hemp : SklG = ∅ := eq_empty_of_forall_notMem fun xI hxI => by
        obtain ⟨hxS, hk', _, _⟩ := mem_filter.mp hxI
        have h1 := (free_has_profile hd Q ε h p x hr (hS xI hxS).1).1
        omega
      rw [hemp, sum_empty]

  let g := (plan hd Q ε h).block.g
  let spanK := D0.span d (D0.small hd ε) + 2 * g + 4
  let padB := G + spanK * k + l + (g + 1)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (hslice k l G)
    (Real.exp_pos (2 * D0.small hd ε * ((padB + 1 : ℕ) : ℝ))).le).trans_eq ?_)
  · rw [Finset.mul_sum]
    refine le_of_eq (sum_congr rfl fun xI hxI => ?_)
    obtain ⟨_, hk', hl', hG'⟩ := mem_filter.mp hxI
    unfold pad
    dsimp only
    rw [hk', hl', hG']
    rfl
  · by_cases hk : 1 ≤ k
    · have hexp : Real.exp (2 * D0.small hd ε * ((padB + 1 : ℕ) : ℝ)) =
          Real.exp (2 * D0.small hd ε * ((g + 1 + 1 : ℕ) : ℝ)) *
          Real.exp (2 * D0.small hd ε * (spanK : ℝ)) ^ k *
          Real.exp (2 * D0.small hd ε) ^ l * Real.exp (2 * D0.small hd ε) ^ G := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
          ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        simp only [padB, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
        ring
      rw [if_pos hk, if_pos hk, hexp]
      change _ = optPref hd ε h * Real.exp (2 * D0.small hd ε * ((g + 1 + 1 : ℕ) : ℝ)) *
        (D0.tube hd ε h * (linkBase hd ε h B * Real.exp (2 * D0.small hd ε * (spanK : ℝ)))) ^ k *
        (optLRate hd ε * Real.exp (2 * D0.small hd ε)) ^ l *
        (R * Real.exp (2 * D0.small hd ε)) ^ G * F
      simp only [mul_pow]
      ring
    · rw [if_neg hk, if_neg hk, mul_zero]

theorem route_total (p : Par) (x : Instc d)
    (hr : 1 ≤ p.R) (ht : (plan hd Q ε h).block.g + 1 < x.t)
    (j : Fin x.t) (S : Finset (P21.Path.Index d x.t × Part d x.t))
    (W : P21.Path.Index d x.t × Part d x.t → ℝ)
    (hw : ∀ e, 0 ≤ W e)
    (hS : ∀ e ∈ S, FreeIso (plan hd Q ε h) p x e.1 e.2 ∧ e.2.recd.base.tmark = j.val)
    {B Y R F : ℝ} (hB : 0 ≤ B) (hY : 0 ≤ Y) (hR : Y * Real.exp (D0.small hd ε) ≤ R)
    (hF0 : 0 ≤ F)
    (hroute : ∀ k l G, ∀ z ∈ P12.profiles hd ε h k l G, ∀ idx, ∀ T ⊆ S,
      (∀ e ∈ T, e.1 = idx ∧ e.2.recd.base.kDeg = k ∧ e.2.recd.base.lCont = l ∧
        e.2.recd.base.Gst = G ∧ P12.FitsProfile e.2 z) →
      ∑ e ∈ T, W e ≤ routePrice hd Q ε h B Y F k l G z)
    (hTube : D0.tube hd ε h * degreePrice hd ε h B ≤ 1 / 2)
    (hgap : gapPrice hd ε R < 1) :
    ∑ xI ∈ S, Real.exp (2 * D0.small hd ε * (pad hd ε xI.2.recd.base : ℝ)) * W xI ≤
      totalPrice hd ε h B R * D0.tube hd ε h * F := by
  classical
  have hR0 := (mul_nonneg hY (Real.exp_pos _).le).trans hR
  have hbase : 0 ≤ degreePrice hd ε h B :=
    mul_nonneg (linkBase_nonneg hd ε h hB) (Real.exp_pos _).le
  set Kmax : ℕ := S.sup (fun xI => xI.2.recd.base.kDeg) + 1
  set Lmax : ℕ := S.sup (fun xI => xI.2.recd.base.lCont) + 1
  set Gmax : ℕ := S.sup (fun xI => xI.2.recd.base.Gst) + 1
  -- Partition `S` by `(kDeg, lCont, Gst)`
  have hpart : ∑ xI ∈ S, Real.exp (2 * D0.small hd ε * (pad hd ε xI.2.recd.base : ℝ)) * W xI =
      ∑ k ∈ range Kmax, ∑ l ∈ range Lmax, ∑ G ∈ range Gmax,
        ∑ xI ∈ S.filter (fun xI =>
            xI.2.recd.base.kDeg = k ∧ xI.2.recd.base.lCont = l ∧ xI.2.recd.base.Gst = G),
          Real.exp (2 * D0.small hd ε * (pad hd ε xI.2.recd.base : ℝ)) * W xI := by
    let key : P21.Path.Index d x.t × Part d x.t → ℕ × ℕ × ℕ := fun xI =>
      (xI.2.recd.base.kDeg, xI.2.recd.base.lCont, xI.2.recd.base.Gst)
    have hfib := Finset.sum_fiberwise_of_maps_to (s := S)
      (t := (range Kmax) ×ˢ ((range Lmax) ×ˢ (range Gmax))) (g := key)
      (f := fun xI => Real.exp (2 * D0.small hd ε * (pad hd ε xI.2.recd.base : ℝ)) * W xI)
      (fun xI hxI => mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := fun y : P21.Path.Index d x.t × Part d x.t => y.2.recd.base.kDeg) hxI)),
        mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := fun y : P21.Path.Index d x.t × Part d x.t => y.2.recd.base.lCont) hxI)),
          mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := fun y : P21.Path.Index d x.t × Part d x.t => y.2.recd.base.Gst) hxI))⟩⟩)
    rw [← hfib, sum_product]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_product]
    refine sum_congr rfl fun l _ => sum_congr rfl fun G _ => ?_
    refine sum_congr ?_ fun _ _ => rfl
    ext xI; simp [key]
  have hslice := route_slice hd Q ε h p x hr ht j S W hw hS hB hY hR hF0 hroute
  -- Sum over `(k, l, G)` via `triple_geom_sum_le`
  rw [hpart]
  refine (sum_le_sum fun k _ => sum_le_sum fun l _ => sum_le_sum fun G _ => hslice k l G).trans ?_
  have hpull :
      ∑ k ∈ range Kmax, ∑ l ∈ range Lmax, ∑ G ∈ range Gmax,
        (if 1 ≤ k then
          pref hd ε h * (D0.tube hd ε h * degreePrice hd ε h B) ^ k *
            (cont hd ε) ^ l * (gapPrice hd ε R) ^ G * F
        else 0) =
      pref hd ε h * F *
        ∑ k ∈ range Kmax, ∑ l ∈ range Lmax, ∑ G ∈ range Gmax,
          (if 1 ≤ k then
            (D0.tube hd ε h * degreePrice hd ε h B) ^ k * (cont hd ε) ^ l * (gapPrice hd ε R) ^ G
          else 0) := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun G _ => ?_
    by_cases hk : 1 ≤ k
    · simp only [hk, ↓reduceIte]; ring
    · simp only [hk, ↓reduceIte, mul_zero]
  rw [hpull]
  have htrip := triple_geom_sum_le
    (mul_nonneg (D0.tube_pos hd ε h).le hbase) hTube
    (mul_pos (optLRate_pos hd ε) (Real.exp_pos _)).le (ETilt.rates hd ε h).1.1
    (mul_nonneg hR0 (Real.exp_pos _).le) hgap Kmax Lmax Gmax
  refine (mul_le_mul_of_nonneg_left htrip (mul_nonneg (pref_pos hd ε h).le hF0)).trans (le_of_eq ?_)
  unfold totalPrice cont gapPrice
  ring

end CritFPTAS.CA1V2J.P16.P16K3.LinkSum
