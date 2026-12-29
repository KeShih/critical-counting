import CritFPTAS.CA1V2_P16_alt_agy_OptFore

/-!
# CA-1 v2, P16 (`altAgy`). Convergent Profile Sums, `rPred` Variation `(B28)`, and Guard Removal

* `optSeriesConst`, `optFore_sum_at_term_le`, `foreTerm_dir_le`: convergent triple-series
  bound for single-part `.fore` optional realizations at fixed `(j, s, t_back)` and exact
  directional `.fore` domination.
* `emptyPred_slot_sum_le`, `rPred_slot_sum_le`, `variation_rPred_le`, `rPred_play_eq`:
  slot-sum bound, `(B28)` quadratic variation bound, and guard removal for `rPred`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgy

open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D4 P21 P12 P12.altCodex P16
open AH.N.RD8S (slotL)
open CritFPTAS.CA1V2J.P16.altAgy.W2
open CritFPTAS.CA1V2J.P16.altAgyR2

set_option maxHeartbeats 1600000
attribute [local irreducible] D0.tube D0.envelope
set_option maxRecDepth 4096

lemma sum_le_sum_filter_of_exists {α β : Type*} (S : Finset α) (K : Finset β)
    (P : β → α → Prop) [∀ k, DecidablePred (P k)] (g : α → ℝ)
    (hg : ∀ x, 0 ≤ g x) (hcov : ∀ x ∈ S, ∃ k ∈ K, P k x) :
    ∑ x ∈ S, g x ≤ ∑ k ∈ K, ∑ x ∈ S.filter (P k), g x := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x hx => ?_
  obtain ⟨k, hk, hP⟩ := hcov x hx
  calc g x = (if P k x then g x else 0) := (if_pos hP).symm
    _ ≤ ∑ k' ∈ K, if P k' x then g x else 0 :=
      Finset.single_le_sum (f := fun k' => if P k' x then g x else 0)
        (fun k' _ => by split_ifs <;> [exact hg x; exact le_rfl]) hk

lemma sum_le_filter_add_range_filter {α β : Type*} [DecidableEq β] (S : Finset α)
    (f : α → β) (b0 : β) (R : ℕ) (b : ℕ → β) (g : α → ℝ)
    (hg : ∀ x, 0 ≤ g x) (hcov : ∀ x ∈ S, f x = b0 ∨ ∃ r < R, f x = b r) :
    ∑ x ∈ S, g x ≤ (∑ x ∈ S.filter (fun x => f x = b0), g x) +
      ∑ r ∈ range R, ∑ x ∈ S.filter (fun x => f x = b r), g x := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm (s := range R), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x hx => ?_
  have h0_nn : 0 ≤ (if f x = b0 then g x else 0) := by split_ifs <;> [exact hg x; exact le_rfl]
  have hr_nn : ∀ r' ∈ range R, 0 ≤ (if f x = b r' then g x else 0) := fun _ _ => by
    split_ifs <;> [exact hg x; exact le_rfl]
  rcases hcov x hx with h0 | ⟨r, hr, hbr⟩
  · rw [if_pos h0]
    exact le_add_of_nonneg_right (Finset.sum_nonneg hr_nn)
  · have hs : g x ≤ ∑ r' ∈ range R, if f x = b r' then g x else 0 := by
      calc g x = (if f x = b r then g x else 0) := (if_pos hbr).symm
        _ ≤ _ := Finset.single_le_sum hr_nn (mem_range.mpr hr)
    linarith

/-! ## 2. Convergent single-term profile summation and directional `.fore` bounds -/

section OptForeSum
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)

/-- Convergent triple-series constant for single-part optional sums at `D0.tube * optDegBase ≤ 1/2`. -/
def optSeriesConst : ℝ :=
  2 * optPref hd ε h * optDegBase hd ε h * (1 - optLRate hd ε)⁻¹ * (1 - optGRate hd ε)⁻¹

theorem optSeriesConst_nonneg : 0 ≤ optSeriesConst hd ε h := by
  have h1 := (optPref_pos hd ε h).le
  have h2 := optDegBase_nonneg hd ε h
  have h3 : 0 < 1 - optLRate hd ε := by linarith [optLRate_lt_one hd ε h]
  have h4 : 0 < 1 - optGRate hd ε := by linarith [optGRate_lt_one hd ε]
  unfold optSeriesConst; positivity

/-- **Fixed-`(j, s, t_back)` convergent series bound**: sums `‖rawExactNoMul‖` over ANY finite
set `S` of single-part `isOptForePart` realizations at `(j, s, t_back)`. -/
theorem optFore_sum_at_term_le (p : Par) (x : Instc d)
    (hr : 1 ≤ p.R) (ht : (plan hd Q ε h).block.g + 1 < x.t)
    (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    {u : U3} (hu : ∀ i, ‖u i‖ ≤ (plan hd Q ε h).K.ρu)
    {zv : ℂ} (hzv : ‖zv‖ ≤ Real.exp (plan hd Q ε h).K.ν)
    (hTube : D0.tube hd ε h * optDegBase hd ε h ≤ 1 / 2)
    (j : Fin x.t) (s : Fin d) (t_back : CTerm)
    (S : Finset (P21.Path.Index d x.t × Part d x.t))
    (hS : ∀ xI ∈ S,
      xI.1 ∈ P21.Path.indices (plan hd Q ε h) p x ∅ ∧
      [xI.2] ∈ split (plan hd Q ε h) p x (P21.Path.replayAt (plan hd Q ε h) p x ∅ xI.1) ∧
      [xI.2] ∈ D4.decorate (plan hd Q ε h) p x w [xI.2.hist] ∧
      isOptForePart (plan hd Q ε h) p x xI.2 ∧
      xI.2.recd.base.tmark = j.val ∧
      xI.2.recd.base.tslot = s ∧
      xI.2.recd.base.rows.getLast?.map RowD.term = some t_back) :
    let L₀ := plan hd Q ε h
    ∑ xI ∈ S, ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ ≤
      optSeriesConst hd ε h * L₀.K.ρu *
        Real.exp (D0.tube hd ε h * (foreTermKappa t_back : ℝ)) *
        |altAgy.foreTerm x L₀ w (D6.observed x L₀ p η) (.inr (j.castSucc, s))
          { D4.vacant j.val s .fore with term := t_back }| := by
  classical
  dsimp only
  have hg : 2 ≤ (plan hd Q ε h).block.g := two_le_plan_g hd Q ε h
  set F : ℝ := Real.exp (D0.tube hd ε h * (foreTermKappa t_back : ℝ)) *
    |altAgy.foreTerm x (plan hd Q ε h) w (D6.observed x (plan hd Q ε h) p η) (.inr (j.castSucc, s))
      { D4.vacant j.val s .fore with term := t_back }|
  have hF0 : 0 ≤ F := mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  set Kmax : ℕ := S.sup (fun xI => xI.2.recd.base.kDeg) + 1
  set Lmax : ℕ := S.sup (fun xI => xI.2.recd.base.lCont) + 1
  set Gmax : ℕ := S.sup (fun xI => xI.2.recd.base.Gst) + 1
  -- Partition `S` by `(kDeg, lCont, Gst)`
  have hpart : ∑ xI ∈ S, ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ =
      ∑ k ∈ range Kmax, ∑ l ∈ range Lmax, ∑ G ∈ range Gmax,
        ∑ xI ∈ S.filter (fun xI =>
            xI.2.recd.base.kDeg = k ∧ xI.2.recd.base.lCont = l ∧ xI.2.recd.base.Gst = G),
          ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ := by
    let key : P21.Path.Index d x.t × Part d x.t → ℕ × ℕ × ℕ := fun xI =>
      (xI.2.recd.base.kDeg, xI.2.recd.base.lCont, xI.2.recd.base.Gst)
    have hfib := Finset.sum_fiberwise_of_maps_to (s := S)
      (t := (range Kmax) ×ˢ ((range Lmax) ×ˢ (range Gmax))) (g := key)
      (f := fun xI => ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖)
      (fun xI hxI => mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := fun y : P21.Path.Index d x.t × Part d x.t => y.2.recd.base.kDeg) hxI)),
        mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := fun y : P21.Path.Index d x.t × Part d x.t => y.2.recd.base.lCont) hxI)),
          mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := fun y : P21.Path.Index d x.t × Part d x.t => y.2.recd.base.Gst) hxI))⟩⟩)
    rw [← hfib, sum_product]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_product]
    refine sum_congr rfl fun l _ => sum_congr rfl fun G _ => ?_
    refine sum_congr ?_ fun _ _ => rfl
    ext xI; simp [key]
  -- Bound each `(k, l, G)` slice
  have hslice (k l G : ℕ) :
      ∑ xI ∈ S.filter (fun xI =>
          xI.2.recd.base.kDeg = k ∧ xI.2.recd.base.lCont = l ∧ xI.2.recd.base.Gst = G),
        ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ ≤
      (if 1 ≤ k then
        optPref hd ε h * (D0.tube hd ε h * optDegBase hd ε h) ^ k *
          (optLRate hd ε) ^ l * (optGRate hd ε) ^ G * F
      else 0) := by
    set SklG := S.filter (fun xI =>
      xI.2.recd.base.kDeg = k ∧ xI.2.recd.base.lCont = l ∧ xI.2.recd.base.Gst = G)
    by_cases hk : 1 ≤ k
    · rw [if_pos hk]
      have h1 : ∑ xI ∈ SklG, ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ ≤
          ∑ z ∈ P12.profiles hd ε h k l G,
            ∑ xI ∈ SklG.filter (fun xI => P12.FitsProfile xI.2 z),
              ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ :=
        sum_le_sum_filter_of_exists SklG (P12.profiles hd ε h k l G)
          (fun z xI => P12.FitsProfile xI.2 z) _ (fun _ => norm_nonneg _) fun xI hxI => by
            obtain ⟨hxS, hk', hl', hG'⟩ := mem_filter.mp hxI
            obtain ⟨hidx, hsp, _, hof, _, _, _⟩ := hS xI hxS
            have hF : FreeIso (plan hd Q ε h) p x xI.1 xI.2 := ⟨hidx, hsp, by rw [hof.1.1]; decide⟩
            obtain ⟨_, z, hz, hfit⟩ := free_has_profile hd Q ε h p x hr hF
            rw [hk', hl', hG'] at hz
            exact ⟨z, hz, hfit⟩
      set padB : ℕ := G + (D0.span d (D0.small hd ε) + 2 * (plan hd Q ε h).block.g + 4) * k + l + ((plan hd Q ε h).block.g + 1)
      have hz_bd (z : Profile d) (_hz : z ∈ P12.profiles hd ε h k l G) :
          ∑ xI ∈ SklG.filter (fun xI => P12.FitsProfile xI.2 z),
            ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ ≤
          P12.altCodex.routeCount hd Q ε h k z *
            P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l *
            (∏ i : Fin z.1,
              ((d : ℝ) - 1) * |D0.proj5 hd ε| *
                ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ (z.2.2.2.1 i)) *
            Real.exp ((D0.small hd ε / 2) * (padB : ℝ) +
              D0.tube hd ε h * ((2 * k + l + padB : ℕ) : ℝ)) *
            (D0.tube hd ε h) ^ k * F := by
        set Sz := SklG.filter (fun xI => P12.FitsProfile xI.2 z)
        have hterm : ∀ xI ∈ Sz,
            ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ ≤
            (D0.tube hd ε h) ^ k *
              P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l *
              (∏ i : Fin z.1,
                ((d : ℝ) - 1) * |D0.proj5 hd ε| *
                  ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ (z.2.2.2.1 i)) *
              Real.exp ((D0.small hd ε / 2) * (padB : ℝ) +
                D0.tube hd ε h * ((2 * k + l + padB : ℕ) : ℝ)) * F := by
          intro xI hxI
          obtain ⟨hxklG, hfit⟩ := mem_filter.mp hxI
          obtain ⟨hxS, hk', hl', hG'⟩ := mem_filter.mp hxklG
          obtain ⟨hidx, hsp, hdec, hof, htm, hts, htb⟩ := hS xI hxS
          have hbd := optFore_rawExactNoMul_le hd Q ε h p x hr ht w η a hu hzv hidx hsp hdec hof
            hfit htm hts htb
          dsimp only at hbd
          rw [hk', hl', hG'] at hbd
          refine hbd.trans (le_of_eq ?_)
          unfold F padB; ring
        have hsum_card : ∑ xI ∈ Sz, ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ ≤
            (Sz.card : ℝ) *
              ((D0.tube hd ε h) ^ k *
                P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l *
                (∏ i : Fin z.1,
                  ((d : ℝ) - 1) * |D0.proj5 hd ε| *
                    ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ (z.2.2.2.1 i)) *
                Real.exp ((D0.small hd ε / 2) * (padB : ℝ) +
                  D0.tube hd ε h * ((2 * k + l + padB : ℕ) : ℝ)) * F) := by
          calc ∑ xI ∈ Sz, ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖
              ≤ ∑ _xI ∈ Sz, _ := sum_le_sum hterm
            _ = _ := by rw [sum_const, nsmul_eq_mul]
        -- Cardinality bound: `(idx, I) ↦ idx` is injective on `Sz` by `optFore_unique_of_idx_tslot_term`
        have hinj : Set.InjOn Prod.fst (Sz : Set (P21.Path.Index d x.t × Part d x.t)) := by
          intro x₁ hx₁ x₂ hx₂ heq
          obtain ⟨hx₁', _⟩ := mem_filter.mp hx₁
          obtain ⟨hx₂', _⟩ := mem_filter.mp hx₂
          obtain ⟨hidx₁, hsp₁, hdec₁, hof₁, _, hts₁, htb₁⟩ := hS x₁ (mem_filter.mp hx₁').1
          obtain ⟨hidx₂, hsp₂, hdec₂, hof₂, _, hts₂, htb₂⟩ := hS x₂ (mem_filter.mp hx₂').1
          have h12 : x₁.1 = x₂.1 := heq
          have hrows_eq : x₁.2.recd.base.rows.getLast? = x₂.2.recd.base.rows.getLast? := by
            obtain ⟨_, _, _, j₁, f₁, qb₁, _, _, _, _, _, _, _, htm₁, _, _, _, hqb₁, hI₁⟩ :=
              optFore_part_structure hd (plan hd Q ε h) p x hr hg w hidx₁ hsp₁ hdec₁ hof₁
            obtain ⟨_, _, _, j₂, f₂, qb₂, _, _, _, _, _, _, _, htm₂, _, _, _, hqb₂, hI₂⟩ :=
              optFore_part_structure hd (plan hd Q ε h) p x hr hg w hidx₂ hsp₂ hdec₂ hof₂
            have htm12 : j₁ = j.val := htm₁.symm.trans (hS x₁ (mem_filter.mp hx₁').1).2.2.2.2.1
            have htm22 : j₂ = j.val := htm₂.symm.trans (hS x₂ (mem_filter.mp hx₂').1).2.2.2.2.1
            have hr1 : x₁.2.recd.base.rows = f₁.map Prod.fst ++ [qb₁.1] := by
              rw [hI₁, emit_nil_recd]; simp [D4.project]
            have hr2 : x₂.2.recd.base.rows = f₂.map Prod.fst ++ [qb₂.1] := by
              rw [hI₂, emit_nil_recd]; simp [D4.project]
            rw [hr1, List.getLast?_append_of_ne_nil _ (by simp)] at htb₁ ⊢
            rw [hr2, List.getLast?_append_of_ne_nil _ (by simp)] at htb₂ ⊢
            have ht1 : qb₁.1.term = t_back := by simpa using htb₁
            have ht2 : qb₂.1.term = t_back := by simpa using htb₂
            have hqb1_eq : qb₁.1 = { D4.vacant j.val s .fore with term := t_back } := by
              rw [htm12, hts₁] at hqb₁
              rcases hqb₁ with rfl | ⟨r, _, rfl⟩ | ⟨r, _, rfl⟩ <;> rw [← ht1] <;> rfl
            have hqb2_eq : qb₂.1 = { D4.vacant j.val s .fore with term := t_back } := by
              rw [htm22, hts₂] at hqb₂
              rcases hqb₂ with rfl | ⟨r, _, rfl⟩ | ⟨r, _, rfl⟩ <;> rw [← ht2] <;> rfl
            simp [hqb1_eq, hqb2_eq]
          refine Prod.ext h12 ?_
          exact optFore_unique_of_idx_tslot_term hd (plan hd Q ε h) p x hr hg w hidx₂ (h12 ▸ hsp₁) hsp₂
            hdec₁ hdec₂ hof₁ hof₂ (hts₁.trans hts₂.symm) hrows_eq
        have hcard_le : (Sz.card : ℝ) ≤ P12.altCodex.routeCount hd Q ε h k z := by
          rw [← Finset.card_image_of_injOn hinj]
          refine free_count_routes_tmark hd Q ε h p x hr ht (j := j.val) (k := k) (z := z)
            (Sz.image Prod.fst) fun idx0 hidx0 => ?_
          obtain ⟨xI, hxI, rfl⟩ := mem_image.mp hidx0
          obtain ⟨hxklG, hfit⟩ := mem_filter.mp hxI
          obtain ⟨hxS, hk', _, _⟩ := mem_filter.mp hxklG
          obtain ⟨hidx, hsp, _, hof, htm, _, _⟩ := hS xI hxS
          exact ⟨xI.2, ⟨hidx, hsp, by rw [hof.1.1]; decide⟩, htm, hk', hfit⟩
        have hfac_nn : 0 ≤ (D0.tube hd ε h) ^ k *
            P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l *
            (∏ i : Fin z.1,
              ((d : ℝ) - 1) * |D0.proj5 hd ε| *
                ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ (z.2.2.2.1 i)) *
            Real.exp ((D0.small hd ε / 2) * (padB : ℝ) +
              D0.tube hd ε h * ((2 * k + l + padB : ℕ) : ℝ)) * F := by
          have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
          have hsc : 0 ≤ P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l := by
            unfold P12.altCodex.scale; have := (thetaW_pos hd).le; have := zero_le_one.trans (stagePrice_one d); positivity
          have hpr : 0 ≤ ∏ i : Fin z.1, ((d : ℝ) - 1) * |D0.proj5 hd ε| *
              ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ (z.2.2.2.1 i) :=
            prod_nonneg fun _ _ => mul_nonneg (mul_nonneg (by linarith) (abs_nonneg _)) (by positivity)
          exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (D0.tube_pos hd ε h).le _) hsc) hpr)
            (Real.exp_pos _).le) hF0
        exact hsum_card.trans ((mul_le_mul_of_nonneg_right hcard_le hfac_nn).trans (le_of_eq (by ring)))
      have h2 := h1.trans (sum_le_sum hz_bd)
      have hprof := profile_weighted_sum_le hd ε h Q (k := k) (l := l) (G := G) hk
      dsimp only at hprof
      refine h2.trans ?_
      have hfact : ∑ z ∈ P12.profiles hd ε h k l G,
          P12.altCodex.routeCount hd Q ε h k z *
            P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l *
            (∏ i : Fin z.1,
              ((d : ℝ) - 1) * |D0.proj5 hd ε| *
                ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ (z.2.2.2.1 i)) *
            Real.exp ((D0.small hd ε / 2) * (padB : ℝ) +
              D0.tube hd ε h * ((2 * k + l + padB : ℕ) : ℝ)) *
            (D0.tube hd ε h) ^ k * F =
          ((∑ z ∈ P12.profiles hd ε h k l G,
            P12.altCodex.routeCount hd Q ε h k z *
              P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l *
              (∏ i : Fin z.1,
                ((d : ℝ) - 1) * |D0.proj5 hd ε| *
                  ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ (z.2.2.2.1 i))) *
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
        obtain ⟨hidx, hsp, _, hof, _, _, _⟩ := hS xI hxS
        have h1 := (free_has_profile hd Q ε h p x hr ⟨hidx, hsp, by rw [hof.1.1]; decide⟩).1
        omega
      rw [hemp, sum_empty]
  -- Sum over `(k, l, G)` via `triple_geom_sum_le`
  rw [hpart]
  refine (sum_le_sum fun k _ => sum_le_sum fun l _ => sum_le_sum fun G _ => hslice k l G).trans ?_
  have hpull :
      ∑ k ∈ range Kmax, ∑ l ∈ range Lmax, ∑ G ∈ range Gmax,
        (if 1 ≤ k then
          optPref hd ε h * (D0.tube hd ε h * optDegBase hd ε h) ^ k *
            (optLRate hd ε) ^ l * (optGRate hd ε) ^ G * F
        else 0) =
      optPref hd ε h * F *
        ∑ k ∈ range Kmax, ∑ l ∈ range Lmax, ∑ G ∈ range Gmax,
          (if 1 ≤ k then
            (D0.tube hd ε h * optDegBase hd ε h) ^ k * (optLRate hd ε) ^ l * (optGRate hd ε) ^ G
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
    (mul_nonneg (D0.tube_pos hd ε h).le (optDegBase_nonneg hd ε h)) hTube
    (optLRate_pos hd ε).le (optLRate_lt_one hd ε h)
    (optGRate_pos hd ε).le (optGRate_lt_one hd ε) Kmax Lmax Gmax
  refine (mul_le_mul_of_nonneg_left htrip (mul_nonneg (optPref_pos hd ε h).le hF0)).trans (le_of_eq ?_)
  unfold optSeriesConst F
  change optPref hd ε h * _ * _ = _ * D0.tube hd ε h * _ * _
  ring

/-- Pointwise directional `.fore` bounds at `i = .inr (j.castSucc, s)` (where `i.len = 0` and
`D6.actual` = `D6.auxiliary`!):
1. `.static` is bounded by `altNamed.Wone (Fin.rev j) + √(statConst) * bStat (Fin.rev j)`.
2. `.n16A r` is bounded by `exp(-δW * r) * altNamed.Wone (Fin.rev j)`. -/
theorem foreTerm_dir_le (p : Par) (x : Instc d) (ht : 1 ≤ x.t)
    (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (η : D6.Sample (plan hd Q ε h) p x) (j : Fin x.t) (s : Fin d) :
    let L₀ := plan hd Q ε h
    let draw := D6.observed x L₀ p η
    let i : D6.Index d x.t := .inr (j.castSucc, s)
    |altAgy.foreTerm x L₀ w draw i (D4.vacant j.val s .fore)| ≤
      altNamed.Wone hd Q ε h p x w η (Fin.rev j) +
        Real.sqrt (altAgyR2.statConst hd ε h) * altAgyR2.bStat hd Q ε h p x w η (Fin.rev j) ∧
    ∀ r : ℕ, |altAgy.foreTerm x L₀ w draw i { D4.vacant j.val s .fore with term := .n16A r }| ≤
      Real.exp (-((D0.stops hd ε h).δW * (r : ℝ))) * altNamed.Wone hd Q ε h p x w η (Fin.rev j) := by
  classical
  dsimp only
  set draw := D6.observed x (plan hd Q ε h) p η
  set i : D6.Index d x.t := .inr (j.castSucc, s)
  have hiV : i ∈ ConcreteD.rowsV d x.t 1 (D0.roles d) := by
    simp [ConcreteD.rowsV, i, ConcreteD.Idx13.valid]
  have hstat_eq : (D6.actual x w (plan hd Q ε h) draw.status).stat i =
      (D6.auxiliary x w (plan hd Q ε h) draw.status).stat i := rfl
  have hpos_eq : (D6.auxiliary x w (plan hd Q ε h) draw.status).F.pos i = j.val := rfl
  have hlen_eq : i.len = 0 := rfl
  have hoff_eq : i.off = 0 := rfl
  have hWone_nn := altNamed.Wone_nonneg hd Q ε h p x w η (Fin.rev j)
  have hbStat_nn := altAgyR2.bStat_nonneg hd Q ε h p x w η (Fin.rev j)
  by_cases hst : (D6.auxiliary x w (plan hd Q ε h) draw.status).stat i = true
  · have hst_act : (D6.actual x w (plan hd Q ε h) draw.status).stat i = true := hstat_eq.trans hst
    constructor
    · have h1 := (altAgy.stat_fore_bound hd Q ε h x ht w hw draw 0 0).1 i hst_act
        (D4.vacant j.val s .fore)
      have hcnt : 1 ≤ altAgyR2.statCount hd Q ε h p x w η (Fin.rev j) 0 0 :=
        card_pos.mpr ⟨i, mem_filter.mpr ⟨hiV, hst, hlen_eq, hoff_eq, by
          rw [Fin.rev_rev]; exact hpos_eq⟩⟩
      have hge1 : (1 : ℝ) ≤ (altAgyR2.statCount hd Q ε h p x w η (Fin.rev j) 0 0 : ℝ) := by
        exact_mod_cast hcnt
      have hsum_ge : (1 : ℝ) ≤ ∑ m₁ ∈ range (x.t + 2), ∑ o₁ ∈ range (m₁ + 1),
          Real.exp (-(2 * D0.small hd ε * (m₁ : ℝ))) *
            (altAgyR2.statCount hd Q ε h p x w η (Fin.rev j) m₁ o₁ : ℝ) := by
        refine le_trans ?_ (single_le_sum (f := fun m₁ => ∑ o₁ ∈ range (m₁ + 1),
            Real.exp (-(2 * D0.small hd ε * (m₁ : ℝ))) *
              (altAgyR2.statCount hd Q ε h p x w η (Fin.rev j) m₁ o₁ : ℝ))
            (fun _ _ => sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _))
            (mem_range.mpr (by omega : 0 < x.t + 2)))
        simp only [Nat.zero_add, range_one, sum_singleton, Nat.cast_zero, mul_zero, neg_zero,
          Real.exp_zero, one_mul]
        exact hge1
      have hb_ge : (1 : ℝ) ≤ Real.sqrt (altAgyR2.statConst hd ε h) *
          altAgyR2.bStat hd Q ε h p x w η (Fin.rev j) := by
        unfold altAgyR2.bStat
        rw [← Real.sqrt_mul (altAgyR2.statConst_pos hd ε h).le, ← mul_assoc,
          mul_inv_cancel₀ (altAgyR2.statConst_pos hd ε h).ne', one_mul]
        exact Real.le_sqrt_of_sq_le (by linarith)
      linarith
    · intro r
      have hfl : (D6.actual x w (plan hd Q ε h) draw.status).flat i = true := by
        simp [ConcreteD.RowRep.flat, hst_act]
      have hz : altAgy.foreTerm x (plan hd Q ε h) w draw i { D4.vacant j.val s .fore with term := .n16A r } = 0 := by
        simp [altAgy.foreTerm, D6.incrementA, hfl]
      rw [hz, abs_zero]
      exact mul_nonneg (Real.exp_pos _).le hWone_nn
  · have hst_f : (D6.auxiliary x w (plan hd Q ε h) draw.status).stat i = false := Bool.eq_false_iff.mpr hst
    have hiL : i ∈ ConcreteD.rowsL (D6.auxiliary x w (plan hd Q ε h) draw.status) :=
      mem_filter.mpr ⟨hiV, hst_f⟩
    let ii : (altAgy.auxSrc hd Q ε h x w (altNamed.statusAt hd Q ε h p x η)).ι := ⟨i, hiL⟩
    have hWpr_le_Wone :
        (altAgy.auxSys hd Q ε h x w draw.status).Wpr d
            (D0.stops hd ε h).Kw (D0.stops hd ε h).Cb (D0.stops hd ε h).δW ii (η.1, η.2.1) ≤
          altNamed.Wone hd Q ε h p x w η (Fin.rev j) := by
      have h1 := altAgyR2.Wpr_le_Wfam hd Q ε h p x w η ii
      dsimp only at h1
      have hpv : (altAgy.auxSys hd Q ε h x w (altNamed.statusAt hd Q ε h p x η)).piv ii =
          (Fin.rev (Fin.rev j)).castSucc := by
        apply Fin.ext
        change min x.t ((D6.auxiliary x w (plan hd Q ε h) draw.status).F.pos i) = (Fin.rev (Fin.rev j)).val
        simp [hpos_eq, j.isLt.le]
      rw [hpv] at h1
      have h2 := altAgyR2.Wfam_le_Wone hd Q ε h p x w η (Fin.rev j)
        ((altAgy.auxSys hd Q ε h x w (altNamed.statusAt hd Q ε h p x η)).win ii)
      have hkl : ((altAgy.auxSys hd Q ε h x w (altNamed.statusAt hd Q ε h p x η)).win ii).1.1.val = 0 := hlen_eq
      rw [hkl] at h2
      simp only [Nat.cast_zero, mul_zero, zero_div, Real.exp_zero, one_mul] at h2
      exact h1.trans h2
    constructor
    · have h1 : |altAgy.foreTerm x (plan hd Q ε h) w draw i (D4.vacant j.val s .fore)| ≤
          (altAgy.auxSys hd Q ε h x w draw.status).Wpr d
            (D0.stops hd ε h).Kw (D0.stops hd ε h).Cb (D0.stops hd ε h).δW ii (η.1, η.2.1) := by
        have h0 := altAgy.foreTerm_le_Wpr hd Q ε h p x w hw η i hiL (D4.vacant j.val s .fore)
        exact le_trans (by simp [D4.vacant, draw]) h0
      have h2 := h1.trans hWpr_le_Wone
      linarith [mul_nonneg (Real.sqrt_nonneg (altAgyR2.statConst hd ε h)) hbStat_nn]
    · intro r
      have h1 : Real.exp ((D0.stops hd ε h).δW * (r : ℝ)) *
          |altAgy.foreTerm x (plan hd Q ε h) w draw i { D4.vacant j.val s .fore with term := .n16A r }| ≤
          (altAgy.auxSys hd Q ε h x w draw.status).Wpr d
            (D0.stops hd ε h).Kw (D0.stops hd ε h).Cb (D0.stops hd ε h).δW ii (η.1, η.2.1) :=
        altAgy.foreTerm_le_Wpr hd Q ε h p x w hw η i hiL
          { D4.vacant j.val s .fore with term := .n16A r }
      have h2 := h1.trans hWpr_le_Wone
      have hmul := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-((D0.stops hd ε h).δW * (r : ℝ)))).le
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
      exact hmul

end OptForeSum

/-! ## 3. `rPred` slot sum, quadratic variation `(B28)`, and guard removal -/

section PredictorVariation
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)

/-- Constant bounding the `.static` + `.n16A` series at one directional slot. -/
def n16ASumConst : ℝ :=
  max (1 + Real.exp (D0.tube hd ε h) * (1 - Real.exp (-((D0.stops hd ε h).δW / 2)))⁻¹)
    (Real.sqrt (altAgyR2.statConst hd ε h))

theorem n16ASumConst_nonneg : 0 ≤ n16ASumConst hd ε h :=
  le_trans (Real.sqrt_nonneg _) (le_max_right _ _)

/-- Explicit constant `C_rPred` for the `rPred` slot-sum and quadratic-variation bounds. -/
def C_rPred : ℝ := (d : ℝ) * optSeriesConst hd ε h * n16ASumConst hd ε h

theorem C_rPred_nonneg : 0 ≤ C_rPred hd ε h :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (optSeriesConst_nonneg hd ε h))
    (n16ASumConst_nonneg hd ε h)

/-- Helper: sum `‖rawExactNoMul‖` over `(emptyPredPlaced w).filter (tmark = j ∧ tslot = s)`
for fixed `(j, s)`. -/
theorem emptyPred_slot_sum_le (p : Par) (x : Instc d)
    (hr : 1 ≤ p.R) (ht : (plan hd Q ε h).block.g + 1 < x.t)
    (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    {u : U3} (hu : ∀ i, ‖u i‖ ≤ (plan hd Q ε h).K.ρu)
    {zv : ℂ} (hzv : ‖zv‖ ≤ Real.exp (plan hd Q ε h).K.ν)
    (hTube : D0.tube hd ε h * optDegBase hd ε h ≤ 1 / 2)
    (j : Fin x.t) (s : Fin d) :
    let L₀ := plan hd Q ε h
    ∑ xI ∈ (emptyPredPlaced hd Q ε h p x w).filter
        (fun xI => xI.2.recd.base.tmark = j.val ∧ xI.2.recd.base.tslot = s),
      ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ ≤
      optSeriesConst hd ε h * n16ASumConst hd ε h * L₀.K.ρu *
        (altNamed.Wone hd Q ε h p x w η (Fin.rev j) +
          altAgyR2.bStat hd Q ε h p x w η (Fin.rev j)) := by
  classical
  dsimp only
  have hg : 2 ≤ (plan hd Q ε h).block.g := two_le_plan_g hd Q ε h
  have ht1 : 1 ≤ x.t := by omega
  set Sjs := (emptyPredPlaced hd Q ε h p x w).filter
    (fun xI => xI.2.recd.base.tmark = j.val ∧ xI.2.recd.base.tslot = s)
  set R := D4.depth x w j.val s
  -- Every `xI ∈ Sjs` has terminal row term either `.static` or `.n16A r` (`r < R`)
  have hterm_mem : ∀ xI ∈ Sjs,
      xI.2.recd.base.rows.getLast?.map RowD.term = some .static ∨
      ∃ r < R, xI.2.recd.base.rows.getLast?.map RowD.term = some (.n16A r) := by
    intro xI hxI
    obtain ⟨hmem, htm, hts⟩ := mem_filter.mp hxI
    obtain ⟨hiso, hpred, hdec, _, _, _⟩ := mem_filter.mp hmem
    obtain ⟨hidx, hsp⟩ := (P21.Occurrence.isolated_mem (plan hd Q ε h) p x).mp (List.mem_toFinset.mp hiso)
    obtain ⟨_, _, _, j0, front, q_back, _, _, _, _, _, _, _, htm0, _, _, _, hqb, hIeq⟩ :=
      optFore_part_structure hd (plan hd Q ε h) p x hr hg w hidx hsp hdec (isOptForePart_of_isPredPart hpred)
    have hj0 : j0 = j.val := htm0.symm.trans htm
    have hrows_list : xI.2.recd.base.rows = front.map Prod.fst ++ [q_back.1] := by
      rw [hIeq, emit_nil_recd]; simp [D4.project]
    rw [hrows_list, List.getLast?_append_of_ne_nil _ (by simp)]
    simp only [List.getLast?_singleton, Option.map_some]
    rw [hj0, hts] at hqb
    rcases hqb with rfl | ⟨r, hr_lt, rfl⟩ | ⟨r, _, hqe⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨r, hr_lt, rfl⟩
    · exfalso
      have hqb_pred : isPredRow q_back := hpred.2 q_back (by
        rw [hIeq, emit_nil_recd, rows_project_eq']; simp)
      rw [hqe] at hqb_pred
      rcases hqb_pred.2.2 with ⟨_, h1 | ⟨_, h2⟩⟩ | ⟨h3, _⟩
      · cases h1
      · cases h2
      · cases h3
  have hsplit_S :
      ∑ xI ∈ Sjs, ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ ≤
      (∑ xI ∈ Sjs.filter (fun xI => xI.2.recd.base.rows.getLast?.map RowD.term = some .static),
          ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖) +
      ∑ r ∈ range R,
        ∑ xI ∈ Sjs.filter (fun xI => xI.2.recd.base.rows.getLast?.map RowD.term = some (.n16A r)),
          ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ :=
    sum_le_filter_add_range_filter Sjs (fun xI => xI.2.recd.base.rows.getLast?.map RowD.term)
      (some .static) R (fun r => some (.n16A r)) _ (fun _ => norm_nonneg _) hterm_mem
  have hS_hyp (t_back : CTerm) :
      ∀ xI ∈ Sjs.filter (fun xI => xI.2.recd.base.rows.getLast?.map RowD.term = some t_back),
        xI.1 ∈ P21.Path.indices (plan hd Q ε h) p x ∅ ∧
        [xI.2] ∈ split (plan hd Q ε h) p x (P21.Path.replayAt (plan hd Q ε h) p x ∅ xI.1) ∧
        [xI.2] ∈ D4.decorate (plan hd Q ε h) p x w [xI.2.hist] ∧
        isOptForePart (plan hd Q ε h) p x xI.2 ∧
        xI.2.recd.base.tmark = j.val ∧
        xI.2.recd.base.tslot = s ∧
        xI.2.recd.base.rows.getLast?.map RowD.term = some t_back := by
    intro xI hxI
    obtain ⟨hxSjs, htb⟩ := mem_filter.mp hxI
    obtain ⟨hmem, htm, hts⟩ := mem_filter.mp hxSjs
    obtain ⟨hiso, hpred, hdec, _, _, _⟩ := mem_filter.mp hmem
    obtain ⟨hidx, hsp⟩ := (P21.Occurrence.isolated_mem (plan hd Q ε h) p x).mp (List.mem_toFinset.mp hiso)
    exact ⟨hidx, hsp, hdec, isOptForePart_of_isPredPart hpred, htm, hts, htb⟩
  obtain ⟨hstat_dir, hn16A_dir⟩ := foreTerm_dir_le hd Q ε h p x ht1 w hw η j s
  have hst_bd := optFore_sum_at_term_le hd Q ε h p x hr ht w η a hu hzv hTube j s .static
    _ (hS_hyp .static)
  dsimp only at hst_bd
  simp only [foreTermKappa, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at hst_bd
  have hst_bd' :
      ∑ xI ∈ Sjs.filter (fun xI => xI.2.recd.base.rows.getLast?.map RowD.term = some .static),
        ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ ≤
      optSeriesConst hd ε h * (plan hd Q ε h).K.ρu *
        (altNamed.Wone hd Q ε h p x w η (Fin.rev j) +
          Real.sqrt (altAgyR2.statConst hd ε h) * altAgyR2.bStat hd Q ε h p x w η (Fin.rev j)) :=
    hst_bd.trans (mul_le_mul_of_nonneg_left hstat_dir
      (mul_nonneg (optSeriesConst_nonneg hd ε h) (D0.tube_pos hd ε h).le))
  have hδW : 0 < (D0.stops hd ε h).δW := by
    change 0 < D0.levelRate hd / 16; linarith [D0.levelRate_pos hd]
  have hq_lt : Real.exp (-((D0.stops hd ε h).δW / 2)) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith)
  have h16_each (r : ℕ) :
      ∑ xI ∈ Sjs.filter (fun xI => xI.2.recd.base.rows.getLast?.map RowD.term = some (.n16A r)),
        ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ ≤
      optSeriesConst hd ε h * (plan hd Q ε h).K.ρu * Real.exp (D0.tube hd ε h) *
        altNamed.Wone hd Q ε h p x w η (Fin.rev j) *
        (Real.exp (-((D0.stops hd ε h).δW / 2))) ^ r := by
    have hbd := optFore_sum_at_term_le hd Q ε h p x hr ht w η a hu hzv hTube j s (.n16A r)
      _ (hS_hyp (.n16A r))
    dsimp only at hbd
    have hmul := hbd.trans (mul_le_mul_of_nonneg_left (hn16A_dir r)
      (mul_nonneg (mul_nonneg (optSeriesConst_nonneg hd ε h) (D0.tube_pos hd ε h).le)
        (Real.exp_pos _).le))
    refine hmul.trans ?_
    have hexp_le : Real.exp (D0.tube hd ε h * (foreTermKappa (.n16A r) : ℝ)) *
        Real.exp (-((D0.stops hd ε h).δW * (r : ℝ))) ≤
        Real.exp (D0.tube hd ε h) * (Real.exp (-((D0.stops hd ε h).δW / 2))) ^ r := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have ht_le := tube_le_deltaW_half hd ε h
      simp only [foreTermKappa, Nat.cast_add, Nat.cast_one]
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      linarith only [mul_le_mul_of_nonneg_right ht_le hr0]
    have hnn := mul_nonneg (mul_nonneg (optSeriesConst_nonneg hd ε h) (D0.tube_pos hd ε h).le)
      (altNamed.Wone_nonneg hd Q ε h p x w η (Fin.rev j))
    calc optSeriesConst hd ε h * (plan hd Q ε h).K.ρu * Real.exp (D0.tube hd ε h * (foreTermKappa (.n16A r) : ℝ)) *
            (Real.exp (-((D0.stops hd ε h).δW * (r : ℝ))) * altNamed.Wone hd Q ε h p x w η (Fin.rev j))
        = (optSeriesConst hd ε h * (plan hd Q ε h).K.ρu * altNamed.Wone hd Q ε h p x w η (Fin.rev j)) *
            (Real.exp (D0.tube hd ε h * (foreTermKappa (.n16A r) : ℝ)) *
              Real.exp (-((D0.stops hd ε h).δW * (r : ℝ)))) := by ring
      _ ≤ (optSeriesConst hd ε h * (plan hd Q ε h).K.ρu * altNamed.Wone hd Q ε h p x w η (Fin.rev j)) *
            (Real.exp (D0.tube hd ε h) * (Real.exp (-((D0.stops hd ε h).δW / 2))) ^ r) :=
          mul_le_mul_of_nonneg_left hexp_le hnn
      _ = _ := by ring
  have h16_sum :
      ∑ r ∈ range R,
        ∑ xI ∈ Sjs.filter (fun xI => xI.2.recd.base.rows.getLast?.map RowD.term = some (.n16A r)),
          ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ ≤
      optSeriesConst hd ε h * (plan hd Q ε h).K.ρu *
        (Real.exp (D0.tube hd ε h) * (1 - Real.exp (-((D0.stops hd ε h).δW / 2)))⁻¹) *
        altNamed.Wone hd Q ε h p x w η (Fin.rev j) := by
    refine (sum_le_sum fun r _ => h16_each r).trans ?_
    rw [← Finset.mul_sum]
    have hgeo := geom_sum_le_inv (Real.exp_pos _).le hq_lt R
    have hnn : 0 ≤ optSeriesConst hd ε h * (plan hd Q ε h).K.ρu * Real.exp (D0.tube hd ε h) *
        altNamed.Wone hd Q ε h p x w η (Fin.rev j) :=
      mul_nonneg (mul_nonneg (mul_nonneg (optSeriesConst_nonneg hd ε h) (D0.tube_pos hd ε h).le)
        (Real.exp_pos (D0.tube hd ε h)).le) (altNamed.Wone_nonneg hd Q ε h p x w η (Fin.rev j))
    exact (mul_le_mul_of_nonneg_left hgeo hnn).trans (le_of_eq (by ring))
  refine hsplit_S.trans ((add_le_add hst_bd' h16_sum).trans ?_)
  have hW_nn := altNamed.Wone_nonneg hd Q ε h p x w η (Fin.rev j)
  have hB_nn := altAgyR2.bStat_nonneg hd Q ε h p x w η (Fin.rev j)
  have hO_nn := mul_nonneg (optSeriesConst_nonneg hd ε h) (D0.tube_pos hd ε h).le
  have hM1 : 1 + Real.exp (D0.tube hd ε h) * (1 - Real.exp (-((D0.stops hd ε h).δW / 2)))⁻¹ ≤
      n16ASumConst hd ε h := le_max_left _ _
  have hM2 : Real.sqrt (altAgyR2.statConst hd ε h) ≤ n16ASumConst hd ε h := le_max_right _ _
  calc optSeriesConst hd ε h * (plan hd Q ε h).K.ρu *
          (altNamed.Wone hd Q ε h p x w η (Fin.rev j) +
            Real.sqrt (altAgyR2.statConst hd ε h) * altAgyR2.bStat hd Q ε h p x w η (Fin.rev j)) +
        optSeriesConst hd ε h * (plan hd Q ε h).K.ρu *
          (Real.exp (D0.tube hd ε h) * (1 - Real.exp (-((D0.stops hd ε h).δW / 2)))⁻¹) *
          altNamed.Wone hd Q ε h p x w η (Fin.rev j)
      = optSeriesConst hd ε h * (plan hd Q ε h).K.ρu *
          ((1 + Real.exp (D0.tube hd ε h) * (1 - Real.exp (-((D0.stops hd ε h).δW / 2)))⁻¹) *
              altNamed.Wone hd Q ε h p x w η (Fin.rev j) +
            Real.sqrt (altAgyR2.statConst hd ε h) * altAgyR2.bStat hd Q ε h p x w η (Fin.rev j)) := by ring
    _ ≤ optSeriesConst hd ε h * (plan hd Q ε h).K.ρu *
          (n16ASumConst hd ε h * altNamed.Wone hd Q ε h p x w η (Fin.rev j) +
            n16ASumConst hd ε h * altAgyR2.bStat hd Q ε h p x w η (Fin.rev j)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hO_nn
        · exact mul_le_mul_of_nonneg_right hM1 hW_nn
        · exact mul_le_mul_of_nonneg_right hM2 hB_nn
    _ = _ := by ring

/-- **Slot-sum bound for `rPred`**: at every issuing time `j : Fin x.t`,
`∑ s : Fin d, ‖rPred (Score.view η) a u z v ((wordToList w).take j.val) s‖ ≤ C_rPred * ρu * (Wone (rev j) + bStat (rev j))`. -/
theorem rPred_slot_sum_le (p : Par) (x : Instc d)
    (hr : 1 ≤ p.R) (ht : (plan hd Q ε h).block.g + 1 < x.t)
    (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    {u : U3} (hu : ∀ i, ‖u i‖ ≤ (plan hd Q ε h).K.ρu)
    {zv : ℂ} (hzv : ‖zv‖ ≤ Real.exp (plan hd Q ε h).K.ν) (v : ℂ)
    (hTube : D0.tube hd ε h * optDegBase hd ε h ≤ 1 / 2)
    (j : Fin x.t) :
    let L₀ := plan hd Q ε h
    ∑ s : Fin d,
      ‖rPred hd Q ε h p x (Score.view hd Q ε h p x η) a u zv v
        ((wordToList w).take j.val) s‖ ≤
      C_rPred hd ε h * L₀.K.ρu *
        (altNamed.Wone hd Q ε h p x w η (Fin.rev j) +
          altAgyR2.bStat hd Q ε h p x w η (Fin.rev j)) := by
  classical
  dsimp only
  have hlen : ((wordToList w).take j.val).length = j.val := by
    rw [List.length_take, wordToList_length, min_eq_left j.isLt.le]
  set wPref := Predict.history hd x.t (((wordToList w).take j.val).map rawSlot)
  set ηRef := Predict.reference hd Q ε h p x (Score.view hd Q ε h p x η)
  have hsl : ∀ k : Fin x.t, k.val < j.val → slotL (letterAt wPref k) = slotL (letterAt w k) :=
    fun k hk => history_slotL_eq hd w j.val j.isLt.le k hk
  have hobs : D6.observed x (plan hd Q ε h) p ηRef = D6.observed x (plan hd Q ε h) p η :=
    observed_reference_view hd Q ε h p x η
  have hslot (s : Fin d) :
      rPred hd Q ε h p x (Score.view hd Q ε h p x η) a u zv v ((wordToList w).take j.val) s =
      ∑ xI ∈ (emptyPredPlaced hd Q ε h p x w).filter
          (fun xI => xI.2.recd.base.tmark = j.val ∧ xI.2.recd.base.tslot = s),
        rawExactNoMul hd Q ε h p x w η a u zv xI.2 := by
    unfold rPred
    dsimp only
    refine Finset.sum_congr ?_ ?_
    · ext xI
      simp only [mem_filter, hlen]
      constructor
      · rintro ⟨hmem, htm, hts⟩
        exact ⟨(emptyPredPlaced_prefix_iff hd Q ε h p x hr xI
          (fun k hk => hsl k (htm ▸ hk))).mp hmem, htm, hts⟩
      · rintro ⟨hmem, htm, hts⟩
        exact ⟨(emptyPredPlaced_prefix_iff hd Q ε h p x hr xI
          (fun k hk => hsl k (htm ▸ hk))).mpr hmem, htm, hts⟩
    · intro xI hxI
      obtain ⟨hmem_w, htm, _⟩ := mem_filter.mp hxI
      have hmem_p := (emptyPredPlaced_prefix_iff hd Q ε h p x hr xI
        (fun k hk => hsl k (htm ▸ hk))).mpr hmem_w
      obtain ⟨hiso, hpred, hdec_p, _, _, _⟩ := mem_filter.mp hmem_p
      obtain ⟨hidx, hsp⟩ := (P21.Occurrence.isolated_mem (plan hd Q ε h) p x).mp (List.mem_toFinset.mp hiso)
      exact rawExactNoMul_congr hd Q ε h p x hr a u zv hidx hsp hdec_p hpred
        (fun k hk => hsl k (htm ▸ hk)) hobs
  calc ∑ s : Fin d, ‖rPred hd Q ε h p x (Score.view hd Q ε h p x η) a u zv v
          ((wordToList w).take j.val) s‖
      ≤ ∑ s : Fin d, ∑ xI ∈ (emptyPredPlaced hd Q ε h p x w).filter
            (fun xI => xI.2.recd.base.tmark = j.val ∧ xI.2.recd.base.tslot = s),
          ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ :=
        sum_le_sum fun s _ => by rw [hslot s]; exact norm_sum_le _ _
    _ ≤ ∑ _s : Fin d, optSeriesConst hd ε h * n16ASumConst hd ε h * (plan hd Q ε h).K.ρu *
          (altNamed.Wone hd Q ε h p x w η (Fin.rev j) +
            altAgyR2.bStat hd Q ε h p x w η (Fin.rev j)) :=
        sum_le_sum fun s _ => emptyPred_slot_sum_le hd Q ε h p x hr ht w hw η a hu hzv hTube j s
    _ = C_rPred hd ε h * (plan hd Q ε h).K.ρu *
          (altNamed.Wone hd Q ε h p x w η (Fin.rev j) +
            altAgyR2.bStat hd Q ε h p x w η (Fin.rev j)) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        unfold C_rPred; ring

/-- **Quadratic variation bound `(B28)` for `rPred`**:
`Predict.variation (rPred (Score.view η) a u z v) w ≤ 2 * (C_rPred * ρu)^2 * (D0.envelope + 1) * scoreE`. -/
theorem variation_rPred_le (p : Par) (x : Instc d)
    (hr : 1 ≤ p.R) (ht : (plan hd Q ε h).block.g + 1 < x.t)
    (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    {u : U3} (hu : ∀ i, ‖u i‖ ≤ (plan hd Q ε h).K.ρu)
    {zv : ℂ} (hzv : ‖zv‖ ≤ Real.exp (plan hd Q ε h).K.ν) (v : ℂ)
    (hTube : D0.tube hd ε h * optDegBase hd ε h ≤ 1 / 2) :
    let L₀ := plan hd Q ε h
    P16.variation (rPred hd Q ε h p x (Score.view hd Q ε h p x η) a u zv v) w ≤
      2 * (C_rPred hd ε h * L₀.K.ρu) ^ 2 * (D0.envelope hd ε h + 1) *
        P16K.scoreE hd Q ε h p x w η a := by
  dsimp only
  have ht1 : 1 ≤ x.t := by omega
  unfold P16.variation
  rw [← Fin.sum_univ_eq_sum_range]
  have hterm (j : Fin x.t) :
      (∑ s : Fin d, ‖rPred hd Q ε h p x (Score.view hd Q ε h p x η) a u zv v
        ((wordToList w).take j.val) s‖) ^ 2 ≤
      2 * (C_rPred hd ε h * (plan hd Q ε h).K.ρu) ^ 2 *
        (altNamed.Wone hd Q ε h p x w η (Fin.rev j) ^ 2 +
          altAgyR2.bStat hd Q ε h p x w η (Fin.rev j) ^ 2) := by
    have h1 := rPred_slot_sum_le hd Q ε h p x hr ht w hw η a hu hzv v hTube j
    have h2 : (∑ s : Fin d, ‖rPred hd Q ε h p x (Score.view hd Q ε h p x η) a u zv v
        ((wordToList w).take j.val) s‖) ^ 2 ≤
        (C_rPred hd ε h * (plan hd Q ε h).K.ρu *
          (altNamed.Wone hd Q ε h p x w η (Fin.rev j) +
            altAgyR2.bStat hd Q ε h p x w η (Fin.rev j))) ^ 2 :=
      pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) h1 2
    refine h2.trans ?_
    rw [mul_pow]
    have hsq : (altNamed.Wone hd Q ε h p x w η (Fin.rev j) +
        altAgyR2.bStat hd Q ε h p x w η (Fin.rev j)) ^ 2 ≤
        2 * (altNamed.Wone hd Q ε h p x w η (Fin.rev j) ^ 2 +
          altAgyR2.bStat hd Q ε h p x w η (Fin.rev j) ^ 2) := by
      exact add_sq_le (a := altNamed.Wone hd Q ε h p x w η (Fin.rev j))
        (b := altAgyR2.bStat hd Q ε h p x w η (Fin.rev j))
    calc (C_rPred hd ε h * (plan hd Q ε h).K.ρu) ^ 2 *
            (altNamed.Wone hd Q ε h p x w η (Fin.rev j) +
              altAgyR2.bStat hd Q ε h p x w η (Fin.rev j)) ^ 2
        ≤ (C_rPred hd ε h * (plan hd Q ε h).K.ρu) ^ 2 *
            (2 * (altNamed.Wone hd Q ε h p x w η (Fin.rev j) ^ 2 +
              altAgyR2.bStat hd Q ε h p x w η (Fin.rev j) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      _ = _ := by rw [← mul_assoc, mul_comm _ (2 : ℝ)]
  refine (sum_le_sum fun j _ => hterm j).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have hrev1 : ∑ j : Fin x.t, altNamed.Wone hd Q ε h p x w η (Fin.rev j) ^ 2 =
      ∑ j : Fin x.t, altNamed.Wone hd Q ε h p x w η j ^ 2 :=
    Equiv.sum_comp Fin.revPerm (fun j => altNamed.Wone hd Q ε h p x w η j ^ 2)
  have hrev2 : ∑ j : Fin x.t, altAgyR2.bStat hd Q ε h p x w η (Fin.rev j) ^ 2 =
      ∑ j : Fin x.t, altAgyR2.bStat hd Q ε h p x w η j ^ 2 :=
    Equiv.sum_comp Fin.revPerm (fun j => altAgyR2.bStat hd Q ε h p x w η j ^ 2)
  rw [hrev1, hrev2]
  have hE1 := altNamed.envelope_paid hd Q ε h p x ht1 w hw η a
  have hE2 := (altAgyR2.bStat_paid1 hd Q ε h p x ht1 w hw η a).2
  have hadd : (∑ j : Fin x.t, altNamed.Wone hd Q ε h p x w η j ^ 2) +
      (∑ j : Fin x.t, altAgyR2.bStat hd Q ε h p x w η j ^ 2) ≤
      (D0.envelope hd ε h + 1) * P16K.scoreE hd Q ε h p x w η a := by
    linarith
  exact (mul_le_mul_of_nonneg_left hadd (by positivity)).trans (le_of_eq (by ring))

/-- **Guard removal for `rPred`**: under `hTube` and the `(B28)` variance threshold `hVar`,
`Predict.play ... euStatic rPred` removes nothing along any `Predict.Good` word. -/
theorem rPred_play_eq (p : Par) (x : Instc d)
    (hr : 1 ≤ p.R) (ht : (plan hd Q ε h).block.g + 1 < x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    {u : U3} (hu : ∀ i, ‖u i‖ ≤ (plan hd Q ε h).K.ρu)
    {zv : ℂ} (hzv : ‖zv‖ ≤ Real.exp (plan hd Q ε h).K.ν) (v : ℂ)
    (hTube : D0.tube hd ε h * optDegBase hd ε h ≤ 1 / 2)
    (hVar : 2 * (C_rPred hd ε h * (plan hd Q ε h).K.ρu) ^ 2 * (D0.envelope hd ε h + 1) ≤
      (D0.tolerance hd ε h).ξ)
    (w : Word d x.t) (hw : Predict.Good x w) :
    P16.linear (Predict.play hd Q ε h p x (altAgy.euStatic hd Q ε h p x)
      (rPred hd Q ε h p x) (Score.view hd Q ε h p x η) a u zv v) w =
    P16.linear (rPred hd Q ε h p x (Score.view hd Q ε h p x η) a u zv v) w := by
  refine P16K.P3.linear_play_eq hd Q ε h p x (altAgy.euStatic hd Q ε h p x)
    (rPred hd Q ε h p x) (Score.view hd Q ε h p x η) a u zv v (fun b hb => ?_) w hw
  have hE0 : 0 ≤ P16K.scoreE hd Q ε h p x b η a :=
    zero_le_one.trans (SCB25.scoreB26_ge_one (D6.Grid (plan hd Q ε h) p x) x.P
      (D6.hidden x (plan hd Q ε h) p) (Predict.pay hd Q ε h p x (altAgy.euStatic hd Q ε h p x))
      (fun w _ _ a => altAgy.euStatic_nonneg hd Q ε h p x w a _)
      (show (1 : ℝ) ≤ D0.obstacle hd ε by
        unfold D0.obstacle; linarith [Nat.cast_nonneg (α := ℝ) (D0.padding hd ε)]) b η a)
  exact (variation_rPred_le hd Q ε h p x hr ht b hb.1 η a hu hzv v hTube).trans
    (mul_le_mul_of_nonneg_right hVar hE0)

end PredictorVariation

end CritFPTAS.CA1V2J.P16.altAgy
end
