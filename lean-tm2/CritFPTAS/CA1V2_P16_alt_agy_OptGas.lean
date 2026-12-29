import CritFPTAS.CA1V2_P16_alt_agy_OptDisc

/-!
# CA-1 v2, P16 (`altAgy`). Bucket 2 (`n16EOptComps`) and First-Order Optional Gas Summary

* `sum_dir_incrementE_le_scoreE`: dominates directional `.n16E` increments directly by `scoreE`.
* `n16EOptComps_sum_le`: bounds `∑ γ ∈ n16EOptComps, ‖cutOptW γ‖ ≤ C_n16E * ρu * scoreE`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgy

open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D4 P21 P12 P12.altCodex P16
open AH.N.RD8S (slotL)
open CritFPTAS.CA1V2J.P16.altAgy.W2
open CritFPTAS.CA1V2J.P16.altAgyR2

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-! ## 5. Bucket 2 bound (`n16EOptComps_sum_le`) directly from `n17score ≤ scoreE` -/

section Bucket2N16E
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)

/-- Explicit constant `C_n16E` for Bucket 2 (`n16EOptComps`). -/
def C_n16E : ℝ := ((d : ℝ) - 1) * optSeriesConst hd ε h * Real.exp (D0.tube hd ε h)

theorem C_n16E_nonneg : 0 ≤ C_n16E hd ε h := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold C_n16E
  exact mul_nonneg (mul_nonneg (by linarith) (optSeriesConst_nonneg hd ε h)) (Real.exp_pos _).le

/-- Exact `n17score ≤ euStatic ≤ scoreE` domination of ALL directional `.n16E` increments
across all `(j : Fin x.t, s : Fin d, r < D4.depth x w j.val s)` simultaneously. -/
theorem sum_dir_incrementE_le_scoreE (p : Par) (x : Instc d)
    (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x) :
    let L₀ := plan hd Q ε h
    let draw := D6.observed x L₀ p η
    ∑ j : Fin x.t, ∑ s : Fin d, ∑ r ∈ range (D4.depth x w j.val s),
      Real.exp ((D0.stops hd ε h).κ'' * (r : ℝ)) *
        |D6.incrementE x w L₀ draw (.inr (j.castSucc, s)) r| ≤
      P16K.scoreE hd Q ε h p x w η a := by
  classical
  dsimp only
  set draw := D6.observed x (plan hd Q ε h) p η
  set X := altAgy.auxSys hd Q ε h x w draw.status
  have hle_eu :
      ∑ j : Fin x.t, ∑ s : Fin d, ∑ r ∈ range (D4.depth x w j.val s),
        Real.exp ((D0.stops hd ε h).κ'' * (r : ℝ)) *
          |D6.incrementE x w (plan hd Q ε h) draw (.inr (j.castSucc, s)) r| ≤
      altAgy.euStatic hd Q ε h p x w a (Score.view hd Q ε h p x η) := by
    -- Lower bound `euStatic` by its `n17score` component
    have hn17_le :
        ∑ ii : (altAgy.auxSrc hd Q ε h x w draw.status).ι,
          Real.exp (-((D0.stops hd ε h).ε' * (X.mW ii : ℝ))) *
            ∑ r ∈ range (X.R ii),
              Real.exp ((D0.stops hd ε h).κ'' * (r : ℝ)) * |X.En ii r (η.1, η.2.1)| ≤
        altAgy.euStatic hd Q ε h p x w a (Score.view hd Q ε h p x η) := by
      unfold altAgy.euStatic SCStops.Sys.EU SCStops.Sys.n17score
      dsimp only
      have hz0 : 0 ≤ Probe2A5.zWord x.P (D0.path hd ε) w := Score.z_nonneg hd ε x w
      have hb0 : 0 ≤ Probe2A5.biasBare x.P w := Probe2A5.biasBare_nonneg x.P w
      have h1_nn : 0 ≤ ∑ i : (altAgy.auxSrc hd Q ε h x w draw.status).ι,
          Real.exp (-((D0.stops hd ε h).δ' * (X.spanK (X.win i) : ℝ))) *
            (X.dsc (D0.stops hd ε h).CB (D0.stops hd ε h).M (D0.stops hd ε h).Nst
              (D0.stops hd ε h).β (D0.stops hd ε h).κ (D0.stops hd ε h).κ₁ i (η.1, η.2.1) ^ 2 +
            ∑ g ∈ X.gaps i,
              X.Tsq (ConcreteEU4.u7m3_at (D0.stops hd ε h) (D0.stops_side hd h)).choose i g (η.1, η.2.1) +
            X.bstar i ^ 2 + X.extra i ^ 2) := by
        refine sum_nonneg fun i _ => mul_nonneg (Real.exp_pos _).le ?_
        refine add_nonneg (add_nonneg (add_nonneg (sq_nonneg _) ?_) (sq_nonneg _)) (sq_nonneg _)
        exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
          mul_nonneg (Real.exp_pos _).le (Real.iSup_nonneg fun _ => sq_nonneg _)
      have hsum_le :
          ∑ i : (altAgy.auxSrc hd Q ε h x w draw.status).ι,
            Real.exp (-((D0.stops hd ε h).ε' * (X.mW i : ℝ))) *
              ∑ r ∈ range (X.R i),
                Real.exp ((D0.stops hd ε h).κ'' * (r : ℝ)) * |X.En i r (η.1, η.2.1)| ≤
          ∑ i : (altAgy.auxSrc hd Q ε h x w draw.status).ι,
            Real.exp (-((D0.stops hd ε h).ε' * (X.mW i : ℝ))) *
              (X.Bn d i (η.1, η.2.1) ^ 2 + X.Jn d i (η.1, η.2.1) ^ 2 +
                ∑ r ∈ range (X.R i),
                  Real.exp ((D0.stops hd ε h).κ'' * (r : ℝ)) *
                    (X.An i r (η.1, η.2.1) ^ 2 + |X.En i r (η.1, η.2.1)|)) := by
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have hinner : ∑ r ∈ range (X.R i), Real.exp ((D0.stops hd ε h).κ'' * (r : ℝ)) * |X.En i r (η.1, η.2.1)| ≤
            ∑ r ∈ range (X.R i), Real.exp ((D0.stops hd ε h).κ'' * (r : ℝ)) *
              (X.An i r (η.1, η.2.1) ^ 2 + |X.En i r (η.1, η.2.1)|) :=
          sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_left (sq_nonneg _)) (Real.exp_pos _).le
        linarith [sq_nonneg (X.Bn d i (η.1, η.2.1)), sq_nonneg (X.Jn d i (η.1, η.2.1))]
      have hst_eq : D6.statusOf x (D6.hidden x (plan hd Q ε h) p) (Score.view hd Q ε h p x η).1.1 = draw.status := rfl
      have hsp_eq : ((Score.view hd Q ε h p x η).2.1, (Score.view hd Q ε h p x η).2.2) = (η.1, η.2.1) := rfl
      change _ ≤ Probe2A5.zWord x.P (D0.path hd ε) w + Probe2A5.biasBare x.P w + _ + _
      rw [hst_eq, hsp_eq]
      linarith
    refine le_trans ?_ hn17_le
    -- Map non-`stat` directional pairs `(j, s)` injectively into `auxSrc.ι`
    rw [← Finset.sum_product']
    set P_js : Finset (Fin x.t × Fin d) :=
      ((univ : Finset (Fin x.t)) ×ˢ (univ : Finset (Fin d))).filter fun js =>
        (D6.auxiliary x w (plan hd Q ε h) draw.status).stat (.inr (js.1.castSucc, js.2)) = false
    have hzero_stat :
        ∑ js ∈ (univ : Finset (Fin x.t)) ×ˢ (univ : Finset (Fin d)),
          ∑ r ∈ range (D4.depth x w js.1.val js.2),
            Real.exp ((D0.stops hd ε h).κ'' * (r : ℝ)) *
              |D6.incrementE x w (plan hd Q ε h) draw (.inr (js.1.castSucc, js.2)) r| =
        ∑ js ∈ P_js,
          ∑ r ∈ range (D4.depth x w js.1.val js.2),
            Real.exp ((D0.stops hd ε h).κ'' * (r : ℝ)) *
              |D6.incrementE x w (plan hd Q ε h) draw (.inr (js.1.castSucc, js.2)) r| := by
      rw [← sum_filter_add_sum_filter_not ((univ : Finset (Fin x.t)) ×ˢ (univ : Finset (Fin d)))
        (fun js => (D6.auxiliary x w (plan hd Q ε h) draw.status).stat (.inr (js.1.castSucc, js.2)) = false)]
      have hz : ∑ js ∈ ((univ : Finset (Fin x.t)) ×ˢ (univ : Finset (Fin d))).filter
            (fun js => ¬ (D6.auxiliary x w (plan hd Q ε h) draw.status).stat (.inr (js.1.castSucc, js.2)) = false),
          ∑ r ∈ range (D4.depth x w js.1.val js.2),
            Real.exp ((D0.stops hd ε h).κ'' * (r : ℝ)) *
              |D6.incrementE x w (plan hd Q ε h) draw (.inr (js.1.castSucc, js.2)) r| = 0 := by
        refine sum_eq_zero fun js hjs => sum_eq_zero fun r _ => ?_
        have hst_t : (D6.actual x w (plan hd Q ε h) draw.status).stat (.inr (js.1.castSucc, js.2)) = true :=
          Bool.eq_true_of_not_eq_false (mem_filter.mp hjs).2
        have hfl : (D6.actual x w (plan hd Q ε h) draw.status).flat (.inr (js.1.castSucc, js.2)) = true := by
          simp [ConcreteD.RowRep.flat, hst_t]
        simp [D6.incrementE, hfl]
      rw [hz, add_zero]
    rw [hzero_stat]
    let emb : ∀ js ∈ P_js, (altAgy.auxSrc hd Q ε h x w draw.status).ι := fun js hjs =>
      ⟨.inr (js.1.castSucc, js.2),
        mem_filter.mpr ⟨by simp [ConcreteD.rowsV, ConcreteD.Idx13.valid], (mem_filter.mp hjs).2⟩⟩
    have hinj : ∀ js₁ h₁ js₂ h₂, emb js₁ h₁ = emb js₂ h₂ → js₁ = js₂ := by
      intro js₁ h₁ js₂ h₂ he
      have h1 := congrArg Subtype.val he
      simp only [emb, Sum.inr.injEq, Prod.mk.injEq] at h1
      exact Prod.ext (Fin.ext (congrArg (fun i : Fin (x.t + 1) => i.val) h1.1)) h1.2
    have hterm_eq : ∀ (js : Fin x.t × Fin d) (hjs : js ∈ P_js),
        ∑ r ∈ range (D4.depth x w js.1.val js.2),
          Real.exp ((D0.stops hd ε h).κ'' * (r : ℝ)) *
            |D6.incrementE x w (plan hd Q ε h) draw (.inr (js.1.castSucc, js.2)) r| =
        Real.exp (-((D0.stops hd ε h).ε' * (X.mW (emb js hjs) : ℝ))) *
          ∑ r ∈ range (X.R (emb js hjs)),
            Real.exp ((D0.stops hd ε h).κ'' * (r : ℝ)) * |X.En (emb js hjs) r (η.1, η.2.1)| := by
      intro js hjs
      have hmW : X.mW (emb js hjs) = 0 := rfl
      rw [hmW, Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, one_mul]
      have hst_f : (D6.auxiliary x w (plan hd Q ε h) draw.status).stat (.inr (js.1.castSucc, js.2)) = false :=
        (mem_filter.mp hjs).2
      have hwt_ne1 : D6.weight x w (.inr (js.1.castSucc, js.2)) (some (js.1.val, js.2)) ≠ 1 := by
        intro h1
        have : (D6.auxiliary x w (plan hd Q ε h) draw.status).stat (.inr (js.1.castSucc, js.2)) = true := by
          simp [D6.auxiliary, D6.represent, D6.book, h1]
        rw [hst_f] at this; exact Bool.false_ne_true this
      have hR_eq : X.R (emb js hjs) = D4.depth x w js.1.val js.2 := by
        unfold D4.depth
        cases hr0 : D4.slotRoot x w js.1.val js.2 with
        | none =>
          exfalso; apply hwt_ne1; simp [D6.weight, hr0]
        | some u0 =>
          simp only [X, altAgy.auxSys, altAgy.auxRawSys, ConcreteD.sysOf, altAgy.auxSrc, emb,
            SCLevels.LvRows.R, D6.auxiliary, D6.represent, D6.book, D6.frame, D6.weight, Fin.val_castSucc, hr0,
            D6.originalWeight]
      rw [hR_eq]
      refine sum_congr rfl fun r hr_lt => ?_
      congr 1
      have hsh_f : (D6.actual x w (plan hd Q ε h) draw.status).short (.inr (js.1.castSucc, js.2)) = false := rfl
      have hfl_f : (D6.actual x w (plan hd Q ε h) draw.status).flat (.inr (js.1.castSucc, js.2)) = false := by
        simp [ConcreteD.RowRep.flat, hsh_f]; exact hst_f
      have hR_act : (D6.actual x w (plan hd Q ε h) draw.status).F.R (.inr (js.1.castSucc, js.2)) =
          D4.depth x w js.1.val js.2 := hR_eq
      have hr_lt' : r < D4.depth x w js.1.val js.2 := mem_range.mp hr_lt
      have hDlev : Probe3LEVELS.Dlev (SCLevels.rowS x.P.GS (ConcreteD.bbOf x.P w)
            (D6.actual x w (plan hd Q ε h) draw.status).F r) (.inr (js.1.castSucc, js.2))
            (ConcreteD.bv draw.redraw) = X.dtr (emb js hjs) r (η.1, η.2.1) := by
        unfold Probe3LEVELS.Dlev SCLevels.rowS SCStops.Sys.dtr
        dsimp only
        rw [SCLevels.chg3_sum]
        rfl
      have hEn_eq : D6.incrementE x w (plan hd Q ε h) draw (.inr (js.1.castSucc, js.2)) r =
          X.En (emb js hjs) r (η.1, η.2.1) := by
        unfold D6.incrementE
        rw [if_neg (by rw [hfl_f]; decide), D6.vertex_eq x w hw, SCLevels.rowE, Probe3LEVELS.Eval,
          hDlev]
        have hXsh : X.short (emb js hjs) = false := rfl
        simp only [SCStops.Sys.En, hXsh, Bool.false_eq_true, if_false, Probe3LEVELS.ind,
          hR_act, hr_lt', if_true, one_mul, neg_mul]
        rfl
      rw [hEn_eq]
    calc ∑ js ∈ P_js, ∑ r ∈ range (D4.depth x w js.1.val js.2),
            Real.exp ((D0.stops hd ε h).κ'' * (r : ℝ)) *
              |D6.incrementE x w (plan hd Q ε h) draw (.inr (js.1.castSucc, js.2)) r|
        = ∑ js ∈ P_js.attach,
            Real.exp (-((D0.stops hd ε h).ε' * (X.mW (emb js.1 js.2) : ℝ))) *
              ∑ r ∈ range (X.R (emb js.1 js.2)),
                Real.exp ((D0.stops hd ε h).κ'' * (r : ℝ)) * |X.En (emb js.1 js.2) r (η.1, η.2.1)| := by
          rw [← Finset.sum_attach P_js]
          exact sum_congr rfl fun js _ => hterm_eq js.1 js.2
      _ = ∑ ii ∈ P_js.attach.image (fun js => emb js.1 js.2),
            Real.exp (-((D0.stops hd ε h).ε' * (X.mW ii : ℝ))) *
              ∑ r ∈ range (X.R ii),
                Real.exp ((D0.stops hd ε h).κ'' * (r : ℝ)) * |X.En ii r (η.1, η.2.1)| :=
          by rw [Finset.sum_image (fun a _ b _ he => Subtype.ext (hinj a.1 a.2 b.1 b.2 he))]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
          mul_nonneg (Real.exp_pos _).le (sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
  exact hle_eu.trans (altNamed.euStatic_le_score hd Q ε h p x w η a)

private def blockOfWorkG {d : ℕ} (work : List (Item d)) : D4.Block d :=
  ⟨SC.Phi.words work.dropLast, work.getLastD (Item.ob 0 0 [])⟩

private lemma blockOfWorkG_restrictTo {d t : ℕ} (g R : ℕ) (a : Replay d t) (B : D4.Block d) :
    blockOfWorkG (D4.restrictTo g R a B).work = B := by
  have words_map_wdG (xs : List (WWord d)) : SC.Phi.words (xs.map Item.wd) = xs := by
    induction xs with
    | nil => rfl
    | cons _ _ _ => simp [SC.Phi.words]

  have getLastD_append_singletonG (xs : List (Item d)) (a d0 : Item d) :
      (xs ++ [a]).getLastD d0 = a := by
    induction xs with
    | nil => rfl
    | cons _ _ ih => simp [List.getLastD]

  rcases B with ⟨st, tm⟩
  unfold blockOfWorkG D4.restrictTo D4.Block.work
  dsimp only
  rw [List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton, List.append_nil,
    words_map_wdG, getLastD_append_singletonG]

private lemma arrows_preserve_channel (x : Instc d) (w : Word d x.t)
    (ds : List (D4.Declaration x.V)) (rs : List (D4.Inc d)) : ∀ q q', q' ∈ D4.arrows x w ds rs q → q'.1.ch = q.1.ch := by
    intro q q' hq'
    unfold D4.arrows at hq'
    split_ifs at hq' with h1 h2
    · obtain ⟨y, _, hy⟩ := List.mem_filterMap.mp hq'
      unfold D4.matchInput at hy
      cases hq1 : q.1.matIO with
      | none => simp [hq1] at hy
      | some pe =>
        cases hy1 : y.1.matIO with
        | none => simp [hq1, hy1] at hy
        | some pa =>
          by_cases hg : q.2.wd ≠ y.2.wd ∧ pe.2 = pa.1
          · simp [hq1, hy1, hg] at hy; rw [← hy]
          · simp [hq1, hy1, hg] at hy
    · cases ht : D4.tagOf x q.1 with
      | none => simp [ht] at hq'
      | some a =>
        simp only [ht] at hq'
        obtain ⟨D, _, hD⟩ := List.mem_filterMap.mp hq'
        unfold D4.land at hD
        simp only [Option.bind_eq_bind, guard, Option.pure_def] at hD
        by_cases hg : q.2.wd ≠ D.owner ∨ D.str = true
        · simp only [hg, ↓reduceIte, Option.bind_some] at hD
          cases hf : D.faces.zipIdx.find? fun z => decide (a ∈ z.1.tags) with
          | none => simp [hf] at hD
          | some fn =>
            simp only [hf, Option.bind_some, Option.some.injEq] at hD
            rw [← hD]
        · simp [hg] at hD
    · rcases List.mem_singleton.mp hq' with rfl; rfl

/-- Transfer a fixed-term estimate through the placement bijection. The footprint
does not change when the replay tape is replaced. -/
theorem n16EOptComps_sum_of_slot (δ C : ℝ) (hC : 0 ≤ C) (p : Par) (x : Instc d)
    (hx : OK (plan hd Q ε h).K ε p x) (ht : (plan hd Q ε h).block.g + 1 < x.t)
    (w : Word d x.t) (hw : x.P.live w)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    {u : U3} (hu : ∀ i, ‖u i‖ ≤ (plan hd Q ε h).K.ρu)
    {zv : ℂ} (hzv : ‖zv‖ ≤ Real.exp (plan hd Q ε h).K.ν) (v : ℂ) (θ : Fin x.t → Fin m)
    (hslot : ∀ (j : Fin x.t) (s : Fin d) (t_back : CTerm)
    (S : Finset (P21.Path.Index d x.t × Part d x.t))
    (hS : ∀ xI ∈ S,
      xI.1 ∈ P21.Path.indices (plan hd Q ε h) p x ∅ ∧
      [xI.2] ∈ split (plan hd Q ε h) p x (P21.Path.replayAt (plan hd Q ε h) p x ∅ xI.1) ∧
      [xI.2] ∈ D4.decorate (plan hd Q ε h) p x w [xI.2.hist] ∧
      isOptForePart (plan hd Q ε h) p x xI.2 ∧
      xI.2.recd.base.tmark = j.val ∧
      xI.2.recd.base.tslot = s ∧
      xI.2.recd.base.rows.getLast?.map RowD.term = some t_back),
    let L₀ := plan hd Q ε h
    ∑ xI ∈ S, Real.exp (δ * ((footprint' (plan hd Q ε h) x [xI.2]).card : ℝ)) * ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ ≤
      C * L₀.K.ρu *
        Real.exp (D0.tube hd ε h * (foreTermKappa t_back : ℝ)) *
        |altAgy.foreTerm x L₀ w (D6.observed x L₀ p η) (.inr (j.castSucc, s))
          { D4.vacant j.val s .fore with term := t_back }|) :
    let L₀ := plan hd Q ε h
    ∑ γ ∈ n16EOptComps hd Q ε h p x w,
      Real.exp (δ * ((footprint' (plan hd Q ε h) x γ.1.1.2).card : ℝ)) * ‖cutOptW hd Q ε h p x w η a u zv v θ γ‖ ≤
      ((d : ℝ) - 1) * C * Real.exp (D0.tube hd ε h) * L₀.K.ρu * P16K.scoreE hd Q ε h p x w η a := by
  classical
  dsimp only
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hr : 1 ≤ p.R := hx.1
  have hg : 2 ≤ (plan hd Q ε h).block.g := two_le_plan_g hd Q ε h
  have hbr : (x.P.bareRun w).isSome := x.P.sdl_bareLive_of_live w hw
  let P := permanents x.P w
  obtain ⟨uEmpty⟩ := empty_grouped_unique hd Q ε h p x hx w hw
  let OkBlock (b : D4.Block d) : Prop :=
    D4.kind b.terminal ≠ .wall ∧ P21.Gap.Fits (plan hd Q ε h).block.g P [] b []
  have hfac : ∀ b : D4.Block d, OkBlock b →
      ∃ e : P21.Slice.Grouped (plan hd Q ε h) p x P [b] ≃ P21.Slice.Grouped (plan hd Q ε h) p x ∅ [b],
        ∀ gP, P21.Slice.Cut (plan hd Q ε h) p x P b gP.val uEmpty.default.val (e gP).val := by
    intro b hb
    obtain ⟨er, hcut⟩ := P21.Gap.factor_fits (L := (plan hd Q ε h)) (p := p) (x := x) (w := w)
      (U := []) (V := []) (B := b) hd hr hg hb.1 hb.2
    let e0 : P21.Slice.Grouped (plan hd Q ε h) p x P ([] ++ []) × P21.Slice.Grouped (plan hd Q ε h) p x ∅ [b] ≃
        P21.Slice.Grouped (plan hd Q ε h) p x ∅ [b] :=
      ⟨fun pr => pr.2, fun g => (uEmpty.default, g),
        fun ⟨a, g⟩ => Prod.ext (uEmpty.uniq a).symm rfl, fun _ => rfl⟩
    refine ⟨er.trans e0, fun gP => ?_⟩
    have heq1 : (er gP).1 = uEmpty.default := uEmpty.uniq _
    have hcut' := hcut gP; rw [heq1] at hcut'; exact hcut'
  -- Step 1: Every `γ ∈ n16EOptComps` gives a single-part `isOptForePart` with `.n16E r` terminal row
  have hγ_data : ∀ γ ∈ n16EOptComps hd Q ε h p x w,
      ∃ (I : Part d x.t) (gP : P21.Slice.Grouped (plan hd Q ε h) p x P [blockOfWorkG I.hist.work]),
        γ.1.1.2 = [I] ∧ gP.val = γ.1.1.1 ∧
        I.hist = D4.restrictTo (plan hd Q ε h).block.g p.R (P21.Path.replayAt (plan hd Q ε h) p x P gP.val)
          (blockOfWorkG I.hist.work) ∧
        OkBlock (blockOfWorkG I.hist.work) := by
    intro γ hγ
    obtain ⟨_, hlen, _⟩ := mem_filter.mp hγ
    obtain ⟨I, hIeq⟩ := List.length_eq_one_iff.mp hlen
    have hpl := (P21.Occurrence.placed_mem (plan hd Q ε h) p x w).mp γ.1.2
    rw [hIeq] at hpl
    obtain ⟨⟨hiP, hspP⟩, hcomp⟩ := hpl
    obtain ⟨bs, hbs, hlay⟩ := P21.Occurrence.layout_of_split (P3.perm_bound x w) hiP hspP
    have hbs1 : bs.length = 1 := by
      have := congrArg List.length hlay; simp only [List.length_map] at this; exact this.symm
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hbs1
    have hhist : I.hist = D4.restrictTo (plan hd Q ε h).block.g p.R (P21.Path.replayAt (plan hd Q ε h) p x P γ.1.1.1) b :=
      (List.cons.inj hlay).1
    have hbw : blockOfWorkG I.hist.work = b := by rw [hhist, blockOfWorkG_restrictTo]
    have hdec : [I] ∈ D4.decorate (plan hd Q ε h) p x w [I.hist] := (hcomp.resolve_left (by simp)).1
    have hval : D4.valid (plan hd Q ε h) x w [I] := (hcomp.resolve_left (by simp)).2
    obtain ⟨hf, hl, htk, _, _, _⟩ := P21.Extraction.shape hdec List.mem_cons_self hhist
    have hoptI : isOptPart (plan hd Q ε h) p x I := γ.2.1 I (hIeq ▸ List.mem_cons_self)
    have hnw : I.recd.base.tkind ≠ .wall := by rw [hoptI.1]; decide
    have hobsI := hval.1 I List.mem_cons_self
    have hcl := W2.clear_of_ne_wall hg hf hl hnw hobsI.1 hobsI.2
    refine ⟨I, ⟨γ.1.1.1, hiP, hbw.symm ▸ hbs⟩, hIeq, rfl, hbw.symm ▸ hhist, ?_⟩
    rw [hbw]; exact ⟨htk ▸ hnw, hcl, by simp, by simp⟩
  -- Define injective transport `Φ : n16EOptComps → Path.Index × Part`
  let Φ : ∀ γ ∈ n16EOptComps hd Q ε h p x w, P21.Path.Index d x.t × Part d x.t := fun γ hγ =>
    let hd1 := hγ_data γ hγ
    let I := hd1.choose
    let gP := hd1.choose_spec.choose
    let hok := hd1.choose_spec.choose_spec.2.2.2
    let e := (hfac (blockOfWorkG I.hist.work) hok).choose
    let g0 := e gP
    (g0.val, P21.Transport.part (P21.Path.replayAt (plan hd Q ε h) p x ∅ g0.val) I)
  have hΦ_spec : ∀ (γ : CutOptComp hd Q ε h p x w) (hγ : γ ∈ n16EOptComps hd Q ε h p x w),
      let xI := Φ γ hγ
      xI.1 ∈ P21.Path.indices (plan hd Q ε h) p x ∅ ∧
      [xI.2] ∈ split (plan hd Q ε h) p x (P21.Path.replayAt (plan hd Q ε h) p x ∅ xI.1) ∧
      [xI.2] ∈ D4.decorate (plan hd Q ε h) p x w [xI.2.hist] ∧
      isOptForePart (plan hd Q ε h) p x xI.2 ∧
      ¬ isPredPart (plan hd Q ε h) p x xI.2 ∧
      ‖cutOptW hd Q ε h p x w η a u zv v θ γ‖ ≤
        ((d : ℝ) - 1) * ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ := by
    intro γ hγ
    dsimp only [Φ]
    let I := (hγ_data γ hγ).choose
    let gP := (hγ_data γ hγ).choose_spec.choose
    obtain ⟨hIeq, hgPval, hhist, hok⟩ := (hγ_data γ hγ).choose_spec.choose_spec
    let b := blockOfWorkG I.hist.work
    let e := (hfac b hok).choose
    have hcut := (hfac b hok).choose_spec gP
    let g0 := e gP
    let u0 := P21.Path.replayAt (plan hd Q ε h) p x ∅ g0.val
    obtain ⟨hct, heqH⟩ := W2.histEquiv_of_cut_internal hd Q (plan hd Q ε h) p x hr hg w θ hok.1 hok.2
      gP uEmpty.default g0 hcut
    have hpe : altAgy.PartEquiv (plan hd Q ε h) p x w I (P21.Transport.part u0 I) :=
      (W2.PartEquiv.of_changeTape hhist hct heqH).toSites
    have hpl := (P21.Occurrence.placed_mem (plan hd Q ε h) p x w).mp γ.1.2
    rw [hIeq] at hpl
    have hdecP : [I] ∈ D4.decorate (plan hd Q ε h) p x w [I.hist] := (hpl.2.resolve_left (by simp)).1
    have hI0_hist : (P21.Transport.part u0 I).hist = D4.restrictTo (plan hd Q ε h).block.g p.R u0 b := by
      change P21.Transport.changeTape u0 I.hist = _; rw [hhist]; exact hct
    have hdec0 : [P21.Transport.part u0 I] ∈ D4.decorate (plan hd Q ε h) p x w [(P21.Transport.part u0 I).hist] := by
      have := P21.Transport.decorate (plan hd Q ε h) p x w u0 hdecP; simpa [P21.Transport.part] using this
    have hlay0 : P21.Occurrence.Layout (plan hd Q ε h) p u0 [b] [P21.Transport.part u0 I] := by
      unfold P21.Occurrence.Layout; simp [hI0_hist]
    have hsp0 : [P21.Transport.part u0 I] ∈ split (plan hd Q ε h) p x u0 :=
      P21.Occurrence.split_of_nonempty (fun n hn => by simp at hn) g0 hlay0 (by simp)
        (mem_biUnion.mpr ⟨w, mem_univ _, List.mem_toFinset.mpr (by simpa using hdec0)⟩)
    -- Prove `isOptForePart (plan hd Q ε h) p x (P21.Transport.part u0 I)` from `γ ∈ n16EOptComps`
    obtain ⟨_, _, hn16_prop⟩ := mem_filter.mp hγ
    obtain ⟨hnotPredI, hnoShortI, hnoU4EI⟩ := hn16_prop I (hIeq ▸ List.mem_cons_self)
    have hoptI : isOptPart (plan hd Q ε h) p x I := γ.2.1 I (hIeq ▸ List.mem_cons_self)
    have hopt0 : isOptPart (plan hd Q ε h) p x (P21.Transport.part u0 I) := hpe.isOptPart_iff.mp hoptI
    have hnotPred0 : ¬ isPredPart (plan hd Q ε h) p x (P21.Transport.part u0 I) := by
      rwa [← isPredPart_of_partEquiv hpe]
    -- Every row of `P21.Transport.part u0 I` is `isOptForeRow` (since no short, no `.u4E`, no `.z4`, `.D` terminal)
    have hof0 : isOptForePart (plan hd Q ε h) p x (P21.Transport.part u0 I) := by
      refine ⟨hopt0, fun q hq => ?_⟩
      have hqI : q ∈ D4.rows I.recd := by rwa [← hpe.recd] at hq
      have hsh_f : D4.short q.1 = false := hnoShortI q hqI
      have hne_u4E : ∀ g' r', q.1.term ≠ .u4E g' r' := hnoU4EI q hqI
      have hne_z4 : q.1.term ≠ .z4 := hoptI.2.2.2 q hqI
      -- Since `[I0] ∈ D4.decorate (plan hd Q ε h) p x w [I0.hist]` and no row is short (`D4.short = false`),
      -- every row came from `D4.frames` with `vacant .stop` or `vacant .fore` (`dir = true`)!
      have hch_fs : q.1.ch = .fore ∨ q.1.ch = .stop := by
        cases hch : q.1.ch <;> simp [D4.short, hch] at hsh_f ⊢
      -- `D4.decorate` only changes arrows on `mat` or `demand` rows; since `ch ∈ {fore, stop}` for all rows,
      -- `D4.matrix = []`, `D4.wire` is identity, so `I0 = emit [] F` with `F ∈ frames`!
      have hno_md : ∀ q' ∈ D4.rows (P21.Transport.part u0 I).recd,
          q'.1.ch ≠ .mat ∧ D4.demand q'.1 = false := fun q' hq' => by
        have hs' := hnoShortI q' (hpe.recd ▸ hq')
        cases hc : q'.1.ch <;> simp [D4.short, D4.demand, hc] at hs' ⊢
      -- Extract `F ∈ D4.frames` directly from `hdec0`
      unfold D4.decorate at hdec0
      obtain ⟨fs, hfs, hdec0⟩ := List.mem_flatMap.mp hdec0
      obtain ⟨F, hF, rfl⟩ : ∃ F ∈ D4.frames (plan hd Q ε h) p x w (P21.Transport.part u0 I).hist, fs = [F] := by
        simpa [D4.product] using hfs
      obtain ⟨wired, hwired, he⟩ := List.mem_filterMap.mp hdec0
      obtain ⟨G, hG, rfl⟩ : ∃ G ∈ D4.wire x w _ _ F, wired = [G] := by
        simpa [D4.product] using hwired
      dsimp only at he
      split_ifs at he with hcyc
      · have hGI : D4.emit (plan hd Q ε h) x w (D4.matrix [G]) G = P21.Transport.part u0 I :=
          (List.cons.inj (Option.some.inj he)).1
        have hG_rows : D4.rows G.recd = D4.rows (P21.Transport.part u0 I).recd := by
          rw [← hGI]; simp [D4.emit, D4.rows, D4.signed]
        have hqG : q ∈ D4.rows G.recd := hG_rows ▸ hq
        unfold D4.wire at hG
        obtain ⟨qs, hqs, hGeq⟩ := List.mem_map.mp hG
        have hfa_w := mem_product_iff_forall₂'.mp hqs
        rw [List.forall₂_map_right_iff] at hfa_w
        have hqs_eq : qs = D4.rows G.recd := by rw [← hGeq]; exact rows_project_eq'.symm
        obtain ⟨qF, hqF, hq_arr⟩ := forall2_mem_left'' hfa_w (hqs_eq.symm ▸ hqG)
        -- `q.1.ch` is `.fore` or `.stop`, so `qF.1.ch = q.1.ch` and `D4.arrows ... qF = [qF]`, hence `q = qF`!
        have hch_eq : q.1.ch = qF.1.ch := arrows_preserve_channel x w _ _ qF q hq_arr
        have hq_eq_qF : q = qF := by
          have hnm : qF.1.ch ≠ .mat := by rw [← hch_eq]; exact (hno_md q hq).1
          have hnd : D4.demand qF.1 = false := by
            unfold D4.demand; rw [← hch_eq]; exact (hno_md q hq).2
          unfold D4.arrows at hq_arr
          rw [if_neg hnm, if_neg (by rw [hnd]; decide)] at hq_arr
          exact List.mem_singleton.mp hq_arr
        subst hq_eq_qF
        -- Now read `q ∈ D4.rows F.recd` directly from `F ∈ D4.frames` (where `tkind = .D`)!
        unfold D4.frames at hF
        obtain ⟨s, _, hF⟩ := List.mem_flatMap.mp hF
        obtain ⟨front', hfront', hF⟩ := List.mem_flatMap.mp hF
        obtain ⟨back', hback', rfl⟩ := List.mem_map.mp hF
        rw [rows_project_eq'] at hqF
        rcases List.mem_append.mp hqF with hqf | hqb
        · have hfa_s := mem_product_iff_forall₂'.mp hfront'
          unfold D4.stopMenus at hfa_s; rw [List.forall₂_map_right_iff] at hfa_s
          obtain ⟨ij, _, hq_st⟩ := forall2_mem_left'' hfa_s hqf
          unfold D4.stopped at hq_st
          by_cases hi : ij.1 < x.t
          · rw [dif_pos hi] at hq_st
            obtain ⟨r, hr_t, rfl⟩ := List.mem_map.mp hq_st
            unfold D4.terms at hr_t; dsimp only at hr_t
            rcases List.mem_cons.mp hr_t with rfl | hr_t
            · exact ⟨rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩
            · rcases List.mem_append.mp hr_t with hc | hch'
              · obtain ⟨j', _, rfl⟩ := List.mem_map.mp hc
                exact (hne_u4E _ _ rfl).elim
              · obtain ⟨k', _, rfl⟩ := List.mem_map.mp hch'
                exact (hne_z4 rfl).elim
          · rw [dif_neg hi] at hq_st; cases hq_st
        · have htkF : D4.kind (D4.terminal (P21.Transport.part u0 I).hist) = .D := by
            have h1 := hopt0.1
            rw [← hGI, ← hGeq] at h1
            simpa [D4.emit, D4.signed, D4.project, D4.skeleton] using h1
          unfold D4.terminalRows at hback'
          cases htmF : D4.terminal (P21.Transport.part u0 I).hist with
          | ob _ _ _ => rw [htmF] at htkF; cases htkF
          | wd uW =>
            rw [htmF] at htkF hback'; dsimp only at hback'
            cases hstW : uW.st with
            | CD jW =>
              rw [hstW] at hback'
              obtain ⟨qb, hqb_at, rfl⟩ := List.mem_map.mp hback'
              rcases List.mem_singleton.mp hqb with rfl
              unfold D4.atSlot at hqb_at; dsimp only at hqb_at
              obtain ⟨r, hr_t, rfl⟩ := List.mem_map.mp hqb_at
              obtain ⟨r1, hr1, hr2⟩ := List.mem_flatMap.mp hr_t
              obtain ⟨r0, hr0, hr1⟩ := List.mem_flatMap.mp hr1
              have hch0 := (terms_ch' (plan hd Q ε h) x w s true 0 hr2).trans (alternatives_ch' x.t true hr1)
              rcases List.mem_cons.mp hr0 with rfl | hr0_out
              · simp only [Option.isNone_none] at hr1 hr2
                set v0 := D4.vacant jW s .fore
                have htr : ({ v0 with traj := legsEdgeCount v0 } : RowD) = v0 := rfl
                have hralt : D4.alternatives x.t true v0 = [v0] := rfl
                rw [hralt] at hr1; rcases List.mem_singleton.mp hr1 with rfl
                unfold D4.terms at hr2; dsimp only at hr2
                rw [htr] at hr2
                rcases List.mem_cons.mp hr2 with rfl | hr2
                · exact ⟨rfl, rfl, Or.inl ⟨rfl, Or.inl rfl⟩⟩
                · rcases List.mem_append.mp hr2 with hc | hch'
                  · have hch1 : v0.ch = .fore := rfl
                    have hpos : v0.pos = jW := rfl
                    simp only [hch1, hpos, ↓reduceIte, List.nil_append, List.mem_flatMap,
                      List.mem_range] at hc
                    obtain ⟨k', _, hk'⟩ := hc
                    rcases List.mem_cons.mp hk' with rfl | hk'
                    · exact ⟨rfl, rfl, Or.inl ⟨rfl, Or.inr (Or.inl ⟨k', rfl⟩)⟩⟩
                    · rcases List.mem_singleton.mp hk' with rfl
                      exact ⟨rfl, rfl, Or.inl ⟨rfl, Or.inr (Or.inr ⟨k', rfl⟩)⟩⟩
                  · obtain ⟨k', _, rfl⟩ := List.mem_map.mp hch'
                    exact (hne_z4 rfl).elim
              · have hne := outputs_ch_ne' x w jW s hr0_out
                rcases hch_fs with h1 | h1
                · exact (hne.1 (hch0.symm.trans h1)).elim
                · exact (hne.2 (hch0.symm.trans h1)).elim
            | U1 _ | U2 _ _ | U3 _ _ | CO _ _ | CP _ =>
              simp [D4.kind, kindOf, hstW] at htkF
    -- Bound `‖cutOptW γ‖ ≤ (d - 1) * ‖rawExactNoMul xI.2‖`
    have hnorm_le : ‖cutOptW hd Q ε h p x w η a u zv v θ γ‖ ≤
        ((d : ℝ) - 1) * ‖rawExactNoMul hd Q ε h p x w η a u zv (P21.Transport.part u0 I)‖ := by
      have hcut_eq : cutOptW hd Q ε h p x w η a u zv v θ γ =
          rawExact hd Q ε h p x w η a u zv v θ [P21.Transport.part u0 I] := by
        unfold cutOptW
        have h1 : rawExact hd Q ε h p x w η a u zv v θ γ.1.1.2 =
            rawExact hd Q ε h p x w η a u zv v θ [I] := congrArg _ hIeq
        rw [h1]
        exact listForall2_rawExact hd Q ε h p x w η a u zv v θ (.cons hpe .nil)
      rw [hcut_eq]
      obtain ⟨_, _, _, j0, front, q_back, _, _, _, _, _, _, hj0t, htm0, _, hrows, hfa, hqb_sp, _⟩ :=
        optFore_part_structure hd (plan hd Q ε h) p x hr hg w g0.property.1 hsp0 hdec0 hof0
      have hopt_list : isOpt (plan hd Q ε h) p x [P21.Transport.part u0 I] :=
        fun J hJ => (List.mem_singleton.mp hJ) ▸ hopt0
      have hsc := copies_scalar_of_isOpt Q (plan hd Q ε h) p x w θ hopt_list
      have hdarts : P7.Matrix.darts x (P7.matrixRows x [P21.Transport.part u0 I]) = [] := by
        unfold P7.Matrix.darts P7.matrixRows P7.ordered
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map,
          Function.comp_def, List.filterMap_eq_nil_iff]
        intro r hr_m
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr_m
        simp [isOptForeRow_no_mat (hof0.2 q hq)]
      have hout : Readers.outer (plan hd Q ε h) p x w [P21.Transport.part u0 I] η a =
          D9.replay (plan hd Q ε h) p x w (Readers.atTail (plan hd Q ε h) p x η a (P8.basePoint (plan hd Q ε h) p x).2.2.2) true
              (P21.Transport.part u0 I) *
            D8.coverFactor (plan hd Q ε h) p x w (Readers.atTail (plan hd Q ε h) p x η a (P8.basePoint (plan hd Q ε h) p x).2.2.2)
              (P21.Transport.part u0 I) := by
        unfold Readers.outer
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        rw [replay_empty_classD_const hd (plan hd Q ε h) p x hr hg g0.property.1 hsp0 hopt0.1 w _]
      have hact_empty : P7.activeReaders (plan hd Q ε h) p x w [P21.Transport.part u0 I] hd
          (P7.Matrix.env (plan hd Q ε h) p x η (P7.Matrix.initial (plan hd Q ε h) p x)) = ∅ := by
        refine eq_empty_of_forall_notMem fun k hk => ?_
        have hact := (mem_filter.mp hk).2
        have hmem := List.get_mem (P7.ordered x [P21.Transport.part u0 I]) k
        unfold P7.ordered at hmem
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_map] at hmem
        obtain ⟨q, hq, hqeq⟩ := hmem
        exact hopt0.2.2.2 q hq ((congrArg (fun p : P7.Entry d => p.2.1.term) hqeq).trans hact.2.1)
      have hfac_mul : rawExact hd Q ε h p x w η a u zv v θ [P21.Transport.part u0 I] =
          SCB25.slotMul d (rawSlot (letterAt w ⟨j0, hj0t⟩)) (P21.Transport.part u0 I).recd.base.tslot *
            rawExactNoMul hd Q ε h p x w η a u zv (P21.Transport.part u0 I) := by
        have hus : altAgy.unitStoppedRows (plan hd Q ε h) p x w [P21.Transport.part u0 I] hd η v =
            SCB25.slotMul d (rawSlot (letterAt w ⟨j0, hj0t⟩))
                (P21.Transport.part u0 I).recd.base.tslot *
              ((D4.rows (P21.Transport.part u0 I).recd).map fun q =>
                unitFixedRowNoForeMul (plan hd Q ε h) p x w hd η (P21.Transport.part u0 I).recd q).prod := by
          unfold altAgy.unitStoppedRows altAgy.unitFixedProduct
          rw [hact_empty, prod_empty, mul_one]
          have hord : P7.ordered x [P21.Transport.part u0 I] =
              (D4.rows (P21.Transport.part u0 I).recd).map ((P21.Transport.part u0 I).recd, ·) := by
            simp [P7.ordered]
          have hget : (∏ j1 : Fin (P7.ordered x [P21.Transport.part u0 I]).length,
                altAgy.unitFixedRow (plan hd Q ε h) p x w hd η ((P7.ordered x [P21.Transport.part u0 I]).get j1)) =
              ((P7.ordered x [P21.Transport.part u0 I]).map
                (altAgy.unitFixedRow (plan hd Q ε h) p x w hd η)).prod := by
            rw [← List.ofFn_getElem_eq_map, Fin.prod_ofFn]; rfl
          change (∏ j1, altAgy.unitFixedRow (plan hd Q ε h) p x w hd η _) = _
          rw [hget, hord, List.map_map, hrows, List.map_append, List.map_append,
            List.prod_append, List.prod_append, List.map_singleton, List.map_singleton,
            List.prod_singleton, List.prod_singleton]
          have hf_eq : (front.map ((altAgy.unitFixedRow (plan hd Q ε h) p x w hd η) ∘
                ((P21.Transport.part u0 I).recd, ·))).prod =
              (front.map fun q => unitFixedRowNoForeMul (plan hd Q ε h) p x w hd η
                (P21.Transport.part u0 I).recd q).prod := by
            refine congrArg List.prod (List.map_congr_left fun q hq => ?_)
            have hch : q.1.ch = .stop := by
              obtain ⟨ij, _, hi, rfl⟩ := forall2_mem_left'' hfa hq
              rfl
            have hterm : q.1.term = .static := by
              obtain ⟨ij, _, hi, rfl⟩ := forall2_mem_left'' hfa hq
              rfl
            have hne_z4 : q.1.term ≠ .z4 := by rw [hterm]; decide
            have hne_fore : q.1.ch ≠ .fore := by rw [hch]; decide
            unfold Function.comp altAgy.unitFixedRow unitFixedRowNoForeMul
            cases D6.index x (P21.Transport.part u0 I).recd q with
            | none => rfl
            | some j => simp [hne_z4, hne_fore]
          have hb_eq : altAgy.unitFixedRow (plan hd Q ε h) p x w hd η ((P21.Transport.part u0 I).recd, q_back) =
              SCB25.slotMul d (rawSlot (letterAt w ⟨j0, hj0t⟩))
                  (P21.Transport.part u0 I).recd.base.tslot *
                unitFixedRowNoForeMul (plan hd Q ε h) p x w hd η (P21.Transport.part u0 I).recd q_back := by
            have hch : q_back.1.ch = .fore := by
              rcases hqb_sp with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
            have hne_z4 := isOptForeRow_ne_z4 (hof0.2 q_back (by rw [hrows]; simp))
            have hmul := multiplier_eq_slotMul x w q_back ⟨j0, hj0t⟩
              (P21.Transport.part u0 I).recd.base.tslot
              (by rcases hqb_sp with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
              (by rcases hqb_sp with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
              (by rcases hqb_sp with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
            unfold altAgy.unitFixedRow unitFixedRowNoForeMul
            cases D6.index x (P21.Transport.part u0 I).recd q_back with
            | none => simp
            | some j => simp [hne_z4, hch, hmul]
          rw [hf_eq]; dsimp only [Function.comp]; rw [hb_eq]; ring
        unfold rawExact rawExactNoMul
        rw [hsc, hdarts, if_pos List.nodup_nil, one_mul, hout, hus]
        ring
      rw [hfac_mul, norm_mul]
      have hsm : ‖SCB25.slotMul d (rawSlot (letterAt w ⟨j0, hj0t⟩))
          (P21.Transport.part u0 I).recd.base.tslot‖ ≤ (d : ℝ) - 1 := by
        unfold SCB25.slotMul
        by_cases he : rawSlot (letterAt w ⟨j0, hj0t⟩) = (P21.Transport.part u0 I).recd.base.tslot
        · rw [if_pos he, mul_one, show (1 : ℂ) - (d : ℂ) = ((1 - (d : ℝ) : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]; linarith
        · rw [if_neg he, mul_zero, sub_zero, norm_one]; linarith
      exact mul_le_mul_of_nonneg_right hsm (norm_nonneg _)
    exact ⟨g0.property.1, hsp0, hdec0, hof0, hnotPred0, hnorm_le⟩
  -- Step 2: Prove `Φ` is injective on `n16EOptComps`
  have hΦ_inj : ∀ γ₁ (h₁ : γ₁ ∈ n16EOptComps hd Q ε h p x w)
      γ₂ (h₂ : γ₂ ∈ n16EOptComps hd Q ε h p x w), Φ γ₁ h₁ = Φ γ₂ h₂ → γ₁ = γ₂ := by
    intro γ₁ h₁ γ₂ h₂ heq
    dsimp only [Φ] at heq
    let I₁ := (hγ_data γ₁ h₁).choose
    let gP₁ := (hγ_data γ₁ h₁).choose_spec.choose
    obtain ⟨hI₁, hgP₁, hhist₁, hok₁⟩ := (hγ_data γ₁ h₁).choose_spec.choose_spec
    let I₂ := (hγ_data γ₂ h₂).choose
    let gP₂ := (hγ_data γ₂ h₂).choose_spec.choose
    obtain ⟨hI₂, hgP₂, hhist₂, hok₂⟩ := (hγ_data γ₂ h₂).choose_spec.choose_spec
    have hpart_eq : P21.Transport.part (P21.Path.replayAt (plan hd Q ε h) p x ∅ ((hfac (blockOfWorkG I₁.hist.work) hok₁).choose gP₁).val) I₁ =
        P21.Transport.part (P21.Path.replayAt (plan hd Q ε h) p x ∅ ((hfac (blockOfWorkG I₂.hist.work) hok₂).choose gP₂).val) I₂ :=
      congrArg Prod.snd heq
    have hbw_eq : blockOfWorkG I₁.hist.work = blockOfWorkG I₂.hist.work := by
      have hw1 : (P21.Transport.part (P21.Path.replayAt (plan hd Q ε h) p x ∅ ((hfac (blockOfWorkG I₁.hist.work) hok₁).choose gP₁).val) I₁).hist.work =
          I₁.hist.work := rfl
      have hw2 : (P21.Transport.part (P21.Path.replayAt (plan hd Q ε h) p x ∅ ((hfac (blockOfWorkG I₂.hist.work) hok₂).choose gP₂).val) I₂).hist.work =
          I₂.hist.work := rfl
      exact congrArg blockOfWorkG (hw1.symm.trans ((congrArg (fun J : Part d x.t => J.hist.work) hpart_eq).trans hw2))
    have hidx0_eq : ((hfac (blockOfWorkG I₁.hist.work) hok₁).choose gP₁).val =
        ((hfac (blockOfWorkG I₂.hist.work) hok₂).choose gP₂).val := congrArg Prod.fst heq
    have hgP_eq : gP₁.val = gP₂.val := by
      have hheq : HEq gP₁ gP₂ := by
        have h1 : HEq ((hfac (blockOfWorkG I₁.hist.work) hok₁).choose gP₁)
            ((hfac (blockOfWorkG I₂.hist.work) hok₂).choose gP₂) := by
          have : ∀ {b₁ b₂ : D4.Block d} (hb : b₁ = b₂)
              (x₁ : P21.Slice.Grouped (plan hd Q ε h) p x ∅ [b₁]) (x₂ : P21.Slice.Grouped (plan hd Q ε h) p x ∅ [b₂]),
              x₁.val = x₂.val → HEq x₁ x₂ := by
            rintro b₁ _ rfl x₁ x₂ h'; exact heq_of_eq (Subtype.ext h')
          exact this hbw_eq _ _ hidx0_eq
        have h2 : ∀ {b₁ b₂ : D4.Block d} (hb : b₁ = b₂) (hb₁ : OkBlock b₁) (hb₂ : OkBlock b₂)
            (y₁ : P21.Slice.Grouped (plan hd Q ε h) p x P [b₁]) (y₂ : P21.Slice.Grouped (plan hd Q ε h) p x P [b₂]),
            HEq ((hfac b₁ hb₁).choose y₁) ((hfac b₂ hb₂).choose y₂) → HEq y₁ y₂ := by
          rintro b₁ _ rfl hb₁ hb₂ y₁ y₂ hh
          exact heq_of_eq ((hfac b₁ hb₁).choose.injective (eq_of_heq hh))
        exact h2 hbw_eq hok₁ hok₂ gP₁ gP₂ h1
      have hval : ∀ {b₁ b₂ : D4.Block d} (hb : b₁ = b₂)
          (y₁ : P21.Slice.Grouped (plan hd Q ε h) p x P [b₁]) (y₂ : P21.Slice.Grouped (plan hd Q ε h) p x P [b₂]),
          HEq y₁ y₂ → y₁.val = y₂.val := by
        rintro b₁ _ rfl y₁ y₂ hh; exact congrArg Subtype.val (eq_of_heq hh)
      exact hval hbw_eq gP₁ gP₂ hheq
    have hhist_eq : I₁.hist = I₂.hist := by
      rw [hhist₁, hhist₂, hgP_eq, hbw_eq]
    have hI_eq : I₁ = I₂ := by
      have htp : ∀ (u1 u2 : Replay d x.t) (A B : Part d x.t),
          P21.Transport.part u1 A = P21.Transport.part u2 B → A.hist = B.hist → A = B := by
        intro u1 u2 A B hp hh
        have hrest := congrArg (fun J => { J with hist := A.hist }) hp
        change A = { B with hist := A.hist } at hrest
        rw [hh] at hrest
        exact hrest
      exact htp _ _ I₁ I₂ hpart_eq hhist_eq
    exact Subtype.ext (Subtype.ext (Prod.ext (hgP₁.symm.trans (hgP_eq.trans hgP₂))
      (hI₁.trans ((congrArg (fun J => [J]) hI_eq).trans hI₂.symm))))
  -- Step 3: Push sum onto `S_im := (n16EOptComps).attach.image (fun γ => Φ γ.1 γ.2)` and
  -- decompose by `(j : Fin x.t, s : Fin d, r < D4.depth x w j.val s)`!
  set S_im : Finset (P21.Path.Index d x.t × Part d x.t) :=
    (n16EOptComps hd Q ε h p x w).attach.image fun γ => Φ γ.1 γ.2
  have hS_im_mem : ∀ xI ∈ S_im,
      xI.1 ∈ P21.Path.indices (plan hd Q ε h) p x ∅ ∧
      [xI.2] ∈ split (plan hd Q ε h) p x (P21.Path.replayAt (plan hd Q ε h) p x ∅ xI.1) ∧
      [xI.2] ∈ D4.decorate (plan hd Q ε h) p x w [xI.2.hist] ∧
      isOptForePart (plan hd Q ε h) p x xI.2 ∧
      ¬ isPredPart (plan hd Q ε h) p x xI.2 := by
    intro xI hxI
    obtain ⟨γ, _, rfl⟩ := mem_image.mp hxI
    have hs := hΦ_spec γ.1 γ.2
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1⟩
  have hpush : ∑ γ ∈ n16EOptComps hd Q ε h p x w, Real.exp (δ * ((footprint' (plan hd Q ε h) x γ.1.1.2).card : ℝ)) * ‖cutOptW hd Q ε h p x w η a u zv v θ γ‖ ≤
      ((d : ℝ) - 1) * ∑ xI ∈ S_im, Real.exp (δ * ((footprint' (plan hd Q ε h) x [xI.2]).card : ℝ)) * ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ := by
    rw [← Finset.sum_attach (n16EOptComps hd Q ε h p x w), Finset.mul_sum,
      Finset.sum_image (fun a _ b _ he => Subtype.ext (hΦ_inj a.1 a.2 b.1 b.2 he))]
    refine sum_le_sum fun γ _ => ?_
    have he : footprint' (plan hd Q ε h) x γ.1.1.1.2 =
        footprint' (plan hd Q ε h) x [(Φ γ.1 γ.2).2] := by
      rw [(hγ_data γ.1 γ.2).choose_spec.choose_spec.1]
      rfl
    rw [he, mul_left_comm ((d : ℝ) - 1)]
    exact mul_le_mul_of_nonneg_left (hΦ_spec γ.1 γ.2).2.2.2.2.2 (Real.exp_pos _).le
  -- Cover `S_im` by `(j, s, r)` with `t_back = .n16E r` (`r < D4.depth x w j.val s`)
  have hcov_im : S_im ⊆ (univ : Finset (Fin x.t)).biUnion fun j =>
      (univ : Finset (Fin d)).biUnion fun s =>
        (range (D4.depth x w j.val s)).biUnion fun r =>
          S_im.filter fun xI =>
            xI.2.recd.base.tmark = j.val ∧ xI.2.recd.base.tslot = s ∧
            xI.2.recd.base.rows.getLast?.map RowD.term = some (.n16E r) := by
    intro xI hxI
    obtain ⟨hidx, hsp, hdec, hof, hnotPred⟩ := hS_im_mem xI hxI
    obtain ⟨_, _, _, j0, front, q_back, _, _, _, _, _, _, hj0t, htm0, _, hrows, hfa, hqb, hIeq⟩ :=
      optFore_part_structure hd (plan hd Q ε h) p x hr hg w hidx hsp hdec hof
    set j : Fin x.t := ⟨j0, hj0t⟩
    set s : Fin d := xI.2.recd.base.tslot
    have hrl : xI.2.recd.base.rows = front.map Prod.fst ++ [q_back.1] := by
      rw [hIeq, emit_nil_recd]; simp [D4.project]
    have hfront_pred : ∀ q ∈ front, isPredRow q := fun q hq => by
      obtain ⟨ij, _, hi, rfl⟩ := forall2_mem_left'' hfa hq
      exact ⟨rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩
    rcases hqb with rfl | ⟨r, _, rfl⟩ | ⟨r, hr_lt, rfl⟩
    · exfalso; apply hnotPred; refine ⟨hof.1, fun q hq => ?_⟩
      rw [hrows] at hq
      rcases List.mem_append.mp hq with h1 | h2
      · exact hfront_pred q h1
      · rcases List.mem_singleton.mp h2 with rfl; exact ⟨rfl, rfl, Or.inl ⟨rfl, Or.inl rfl⟩⟩
    · exfalso; apply hnotPred; refine ⟨hof.1, fun q hq => ?_⟩
      rw [hrows] at hq
      rcases List.mem_append.mp hq with h1 | h2
      · exact hfront_pred q h1
      · rcases List.mem_singleton.mp h2 with rfl; exact ⟨rfl, rfl, Or.inl ⟨rfl, Or.inr ⟨r, rfl⟩⟩⟩
    · refine mem_biUnion.mpr ⟨j, mem_univ _, mem_biUnion.mpr ⟨s, mem_univ _,
        mem_biUnion.mpr ⟨r, mem_range.mpr hr_lt, mem_filter.mpr ⟨hxI, htm0, rfl, ?_⟩⟩⟩⟩
      rw [hrl, List.getLast?_append_of_ne_nil _ (by simp)]; rfl
  have hsum_im : ∑ xI ∈ S_im, Real.exp (δ * ((footprint' (plan hd Q ε h) x [xI.2]).card : ℝ)) * ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ ≤
      C * (plan hd Q ε h).K.ρu * Real.exp (D0.tube hd ε h) *
        ∑ j : Fin x.t, ∑ s : Fin d, ∑ r ∈ range (D4.depth x w j.val s),
          Real.exp ((D0.stops hd ε h).κ'' * (r : ℝ)) *
            |D6.incrementE x w (plan hd Q ε h) (D6.observed x (plan hd Q ε h) p η) (.inr (j.castSucc, s)) r| := by
    have h1 : ∑ xI ∈ S_im, Real.exp (δ * ((footprint' (plan hd Q ε h) x [xI.2]).card : ℝ)) * ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ ≤
        ∑ j : Fin x.t, ∑ s : Fin d, ∑ r ∈ range (D4.depth x w j.val s),
          ∑ xI ∈ S_im.filter (fun xI =>
            xI.2.recd.base.tmark = j.val ∧ xI.2.recd.base.tslot = s ∧
            xI.2.recd.base.rows.getLast?.map RowD.term = some (.n16E r)),
            Real.exp (δ * ((footprint' (plan hd Q ε h) x [xI.2]).card : ℝ)) * ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ := by
      have h1a := sum_le_sum_filter_of_exists S_im (univ : Finset (Fin x.t))
        (fun j xI => xI.2.recd.base.tmark = j.val) (fun xI => Real.exp (δ * ((footprint' (plan hd Q ε h) x [xI.2]).card : ℝ)) * ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖)
        (fun _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) fun xI hxI => by
          obtain ⟨j, _, hj⟩ := mem_biUnion.mp (hcov_im hxI)
          obtain ⟨s, _, hs⟩ := mem_biUnion.mp hj
          obtain ⟨r, _, hr⟩ := mem_biUnion.mp hs
          exact ⟨j, mem_univ _, (mem_filter.mp hr).2.1⟩
      refine h1a.trans (sum_le_sum fun j _ => ?_)
      have h1b := sum_le_sum_filter_of_exists
        (S_im.filter (fun xI => xI.2.recd.base.tmark = j.val)) (univ : Finset (Fin d))
        (fun s xI => xI.2.recd.base.tslot = s) (fun xI => Real.exp (δ * ((footprint' (plan hd Q ε h) x [xI.2]).card : ℝ)) * ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖)
        (fun _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) fun xI hxI =>
          ⟨xI.2.recd.base.tslot, mem_univ _, rfl⟩
      refine h1b.trans (sum_le_sum fun s _ => ?_)
      have h1c := sum_le_sum_filter_of_exists
        ((S_im.filter (fun xI => xI.2.recd.base.tmark = j.val)).filter
          (fun xI => xI.2.recd.base.tslot = s))
        (range (D4.depth x w j.val s))
        (fun r xI => xI.2.recd.base.rows.getLast?.map RowD.term = some (.n16E r))
        (fun xI => Real.exp (δ * ((footprint' (plan hd Q ε h) x [xI.2]).card : ℝ)) * ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖)
        (fun _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) fun xI hxI => by
          obtain ⟨hxJ, hts⟩ := mem_filter.mp hxI
          obtain ⟨hxIm, htm⟩ := mem_filter.mp hxJ
          obtain ⟨j', _, hj'⟩ := mem_biUnion.mp (hcov_im hxIm)
          obtain ⟨s', _, hs'⟩ := mem_biUnion.mp hj'
          obtain ⟨r, hr, hrf⟩ := mem_biUnion.mp hs'
          obtain ⟨_, htm', hts', htb⟩ := mem_filter.mp hrf
          have hj_eq : j' = j := Fin.ext (htm'.symm.trans htm)
          have hs_eq : s' = s := hts'.symm.trans hts
          subst hj_eq; subst hs_eq
          exact ⟨r, hr, htb⟩
      refine h1c.trans (sum_le_sum fun r _ => le_of_eq (sum_congr ?_ fun _ _ => rfl))
      ext xI
      simp only [mem_filter, and_assoc]
    refine h1.trans ?_
    rw [Finset.mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [Finset.mul_sum]
    refine sum_le_sum fun s _ => ?_
    rw [Finset.mul_sum]
    refine sum_le_sum fun r _ => ?_
    have hbd := hslot j s (.n16E r)
      (S_im.filter fun xI => xI.2.recd.base.tmark = j.val ∧ xI.2.recd.base.tslot = s ∧
        xI.2.recd.base.rows.getLast?.map RowD.term = some (.n16E r))
      (fun xI hxI => by
        obtain ⟨hxIm, htm, hts, htb⟩ := mem_filter.mp hxI
        obtain ⟨hidx, hsp, hdec, hof, _⟩ := hS_im_mem xI hxIm
        exact ⟨hidx, hsp, hdec, hof, htm, hts, htb⟩)
    dsimp only at hbd
    refine hbd.trans ?_
    have hexp_le : Real.exp (D0.tube hd ε h * (foreTermKappa (.n16E r) : ℝ)) ≤
        Real.exp (D0.tube hd ε h) * Real.exp ((D0.stops hd ε h).κ'' * (r : ℝ)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have ht_le := tube_le_kappa''_half hd ε h
      have hκ : 0 < (D0.stops hd ε h).κ'' := by
        change 0 < D0.levelRate hd / 4
        exact div_pos (D0.levelRate_pos hd) (by norm_num)
      simp only [foreTermKappa, Nat.cast_add, Nat.cast_one]
      rw [mul_add, mul_one]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (ht_le.trans (div_le_self hκ.le (by norm_num))) (Nat.cast_nonneg r))
    have hft_eq : altAgy.foreTerm x (plan hd Q ε h) w (D6.observed x (plan hd Q ε h) p η) (.inr (j.castSucc, s))
        { D4.vacant j.val s .fore with term := .n16E r } =
        D6.incrementE x w (plan hd Q ε h) (D6.observed x (plan hd Q ε h) p η) (.inr (j.castSucc, s)) r := rfl
    rw [hft_eq]
    have hnn := mul_nonneg (hC) (D0.tube_pos hd ε h).le
    calc C * (plan hd Q ε h).K.ρu * Real.exp (D0.tube hd ε h * (foreTermKappa (.n16E r) : ℝ)) *
            |D6.incrementE x w (plan hd Q ε h) (D6.observed x (plan hd Q ε h) p η) (.inr (j.castSucc, s)) r|
        ≤ C * (plan hd Q ε h).K.ρu *
            (Real.exp (D0.tube hd ε h) * Real.exp ((D0.stops hd ε h).κ'' * (r : ℝ))) *
            |D6.incrementE x w (plan hd Q ε h) (D6.observed x (plan hd Q ε h) p η) (.inr (j.castSucc, s)) r| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hnn) (abs_nonneg _)
      _ = _ := by ring
  have hscore := sum_dir_incrementE_le_scoreE hd Q ε h p x w hbr η a
  dsimp only at hscore
  calc ∑ γ ∈ n16EOptComps hd Q ε h p x w, Real.exp (δ * ((footprint' (plan hd Q ε h) x γ.1.1.2).card : ℝ)) * ‖cutOptW hd Q ε h p x w η a u zv v θ γ‖
      ≤ ((d : ℝ) - 1) * ∑ xI ∈ S_im, Real.exp (δ * ((footprint' (plan hd Q ε h) x [xI.2]).card : ℝ)) * ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ := hpush
    _ ≤ ((d : ℝ) - 1) * (C * (plan hd Q ε h).K.ρu * Real.exp (D0.tube hd ε h) *
          ∑ j : Fin x.t, ∑ s : Fin d, ∑ r ∈ range (D4.depth x w j.val s),
            Real.exp ((D0.stops hd ε h).κ'' * (r : ℝ)) *
              |D6.incrementE x w (plan hd Q ε h) (D6.observed x (plan hd Q ε h) p η) (.inr (j.castSucc, s)) r|) :=
        mul_le_mul_of_nonneg_left hsum_im (by linarith)
    _ ≤ ((d : ℝ) - 1) * (C * (plan hd Q ε h).K.ρu * Real.exp (D0.tube hd ε h) *
          P16K.scoreE hd Q ε h p x w η a) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hscore
          (mul_nonneg (mul_nonneg (hC) (D0.tube_pos hd ε h).le)
            (Real.exp_pos _).le)) (by linarith)
    _ = ((d : ℝ) - 1) * C * Real.exp (D0.tube hd ε h) * (plan hd Q ε h).K.ρu * P16K.scoreE hd Q ε h p x w η a := by
        ring

/-- **Bucket 2 bound (`n16EOptComps`)**:
`∑ γ ∈ n16EOptComps, ‖cutOptW γ‖ ≤ C_n16E * ρu * scoreE`. -/
theorem n16EOptComps_sum_le (p : Par) (x : Instc d)
    (hx : OK (plan hd Q ε h).K ε p x) (ht : (plan hd Q ε h).block.g + 1 < x.t)
    (w : Word d x.t) (hw : x.P.live w)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    {u : U3} (hu : ∀ i, ‖u i‖ ≤ (plan hd Q ε h).K.ρu)
    {zv : ℂ} (hzv : ‖zv‖ ≤ Real.exp (plan hd Q ε h).K.ν) (v : ℂ) (θ : Fin x.t → Fin m)
    (hTube : D0.tube hd ε h * optDegBase hd ε h ≤ 1 / 2) :
    let L₀ := plan hd Q ε h
    ∑ γ ∈ n16EOptComps hd Q ε h p x w, ‖cutOptW hd Q ε h p x w η a u zv v θ γ‖ ≤
      C_n16E hd ε h * L₀.K.ρu * P16K.scoreE hd Q ε h p x w η a := by
  have hslot := optFore_sum_at_term_le hd Q ε h p x hx.1 ht w η a hu hzv hTube
  have hmain := n16EOptComps_sum_of_slot hd Q ε h 0 (optSeriesConst hd ε h)
    (optSeriesConst_nonneg hd ε h) p x hx ht w hw η a hu hzv v θ
    (by simpa only [zero_mul, Real.exp_zero, one_mul] using hslot)
  simpa only [C_n16E, zero_mul, Real.exp_zero, one_mul] using hmain

end Bucket2N16E

end CritFPTAS.CA1V2J.P16.altAgy
end
