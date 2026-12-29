import CritFPTAS.ScaleDampCycle

/-!
# SCALE-U helpers: the order-independent damping (scale.md §6, (11)–(12))

Source: `proof/scale.md` §6 "Order-independent damping" (definitions (11), the exponential moment
`E e^{aR_T} + E max U^{-a} ≤ C`, and (12)); `paper/parts/products.tex` eq:balanceU (level moments
of `D/U`).

All statements here are on one directed problem `P`, with the hypotheses of `scale_damping`
unfolded (`FarOne`, `MomentMax`, `DampSandwich`), so that `ScaleMain.scale_damping` is a direct
assembly (`ScaleDampProof.lean`). Names carry the prefix `sdl_`.

* `sdl_charge_unif`: the damping charges `a_s = D⁺(v_s) + J^b_s` have expected remaining sum
  `≤ M = C_cyc + 1 + (r_b+1) d^{r_b+1}` from every prefix, using `bareCycle_unif_proof`
  (walks.md (14) for the bare walk), `D⁺ ≤ D + 1/(n+1)` with at most `|S| ≤ n` live rows, and
  `bareClose_sum` (live rows are bare-live, `live_bare`).
* `sdl_expmom`: `E e^{θ R_t} ≤ 2` for `θ = 1/(2M)` (`ordered_moments`).
* `sdl_Dw_bounds`: `|log D_t| ≤ log Cb · R_t` on live histories: the table factor lies in
  `[Cb⁻¹, Cb]`, equals one on far rows, and a close row (`J_N = 1`) has `J^b_{r_b+1} = 1`
  (`close_le_bareClose`, `r_b ≥ N`).
* (12) pointwise for `b ≥ 2 log Cb`: `U ≤ e^{-bR/2} ≤ min(D, D⁻¹)`, so `UA ≤ DA` and
  `UA^∨ ≤ A^∨/D` (`sdl_UA_le`); no Hölder inequality is needed.
* `sdl_conj2_pt`, `sdl_conj3_pt`: `e^{aR} + U^{-a} ≤ 2e^{θR}` and `(D/U)^a ≤ e^{θR}` on live
  histories for `a = θ/(1 + b log 2 + log Cb)` (`U ≥ 2^{-bR}`, `dampU_bounds`).
-/

namespace CritFPTAS

open Finset DeletionTree

theorem sdl_nomE_mono {d : ℕ} {F G : Fn d} (n : ℕ) (h : ∀ w : Word d n, F n w ≤ G n w) :
    nomE F n ≤ nomE G n := by
  unfold nomE
  exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h w) (by unfold mass; positivity)

theorem sdl_nomE_smul {d : ℕ} (F : Fn d) (c : ℝ) (n : ℕ) :
    nomE (fun t w => c * F t w) n = c * nomE F n := by
  unfold nomE
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => by ring

/-- `cumSum` of a nonnegative charge is nonnegative. -/
theorem sdl_cumSum_nonneg {d : ℕ} (live : LiveP d) (a : Fn d) (ha : ∀ t w, 0 ≤ a t w) :
    ∀ (t : ℕ) (w : Word d t), 0 ≤ cumSum live a t w
  | 0, _ => le_rfl
  | t + 1, w => by
    simp only [cumSum]
    refine add_nonneg (sdl_cumSum_nonneg live a ha t _) ?_
    split_ifs
    · exact ha _ _
    · exact le_rfl

open Classical in
/-- `cumSum` of a nonnegative charge is nondecreasing along extensions. -/
theorem sdl_cumSum_mono {d : ℕ} (live : LiveP d) (a : Fn d) (ha : ∀ t w, 0 ≤ a t w) {t : ℕ}
    (w : Word d t) (ℓ : Letter d) : cumSum live a t w ≤ cumSum live a (t + 1) (ext w ℓ) := by
  have e : cumSum live a (t + 1) (ext w ℓ) = cumSum live a t w + (if live t w then a t w else 0) := by
    simp only [cumSum, s1_ext_tail]
  rw [e]
  refine le_add_of_nonneg_right ?_
  split_ifs
  · exact ha _ _
  · exact le_rfl

namespace DeletionTree

variable {d N : ℕ} (T : DeletionTree d N)

theorem sdl_Aw_nonneg (hd : 2 ≤ d) : ∀ (t : ℕ) (w : Word d t), T.live w → 0 ≤ T.Aw t w
  | 0, w, _ => by simp [Aw]
  | t + 1, w, hw => by
    have hw' : T.live (Fin.tail w) :=
      T.live_of_ext (Fin.tail w) (w 0) (by rwa [s1_ext_self])
    have hq := qd_pos hd
    simp only [Aw]
    refine mul_nonneg (mul_nonneg (sdl_Aw_nonneg hd t _ hw') (div_nonneg (T.z_pos _ hw').le hq.le)) ?_
    exact Finset.prod_nonneg fun j _ => div_nonneg (T.zc_pos _ _ _).le hq.le

theorem sdl_Avee_nonneg (hd : 2 ≤ d) : ∀ (t : ℕ) (w : Word d t), 0 ≤ T.Avee t w
  | 0, w => by simp [Avee]
  | t + 1, w => by
    simp only [Avee]
    exact mul_nonneg (sdl_Avee_nonneg hd t _) (T.istab_Bw_pos hd _ _ _).le

end DeletionTree

namespace DirectedProblem

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

theorem sdl_live_tail {t : ℕ} (w : Word d (t + 1)) (hw : P.live w) : P.live (Fin.tail w) :=
  P.live_of_ext (Fin.tail w) (w 0) (by rwa [s1_ext_self])

/-- Live histories are shorter than `|S|`. -/
theorem sdl_live_lt (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (hw : P.live w) : t < P.S.card := by
  by_contra h
  exact (P.toTree hd).not_live_of_le (not_lt.1 h) w hw

/-- Live rows are bare-live. -/
theorem sdl_bareLive_of_live {t : ℕ} (w : Word d t) (hw : P.live w) : P.bareLiveP t w := by
  obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 (show (P.run w).isSome = true from hw)
  obtain ⟨bs, hbs, -⟩ := P.live_bare w st hst
  show (P.bareRun w).isSome = true
  rw [hbs]; rfl

/-- Remaining sums over live rows are at most the remaining sums over bare-live rows. -/
theorem sdl_remSum_le_bare (e : Fn d) (he : ∀ t w, 0 ≤ e t w) :
    ∀ (k t : ℕ) (w : Word d t), remSum P.liveP e k t w ≤ remSum P.bareLiveP e k t w
  | 0, _, _ => le_rfl
  | k + 1, t, w => by
    by_cases hw : P.liveP t w
    · have hb : P.bareLiveP t w := P.sdl_bareLive_of_live w hw
      simp only [remSum, if_pos hw, if_pos hb]
      exact add_le_add le_rfl (am_avgL_mono fun ℓ => sdl_remSum_le_bare e he k (t + 1) (ext w ℓ))
    · rw [s1_remSum_dead P.liveP e w hw (k + 1)]
      exact s1_remSum_nonneg P.bareLiveP (fun t w _ => he t w) (k + 1) t w

/-- The number of live rows among the next `k` rows of a live history of length `t` is at most
`|S| - t`. -/
theorem sdl_remSum_one_live (hd : 2 ≤ d) : ∀ (k t : ℕ) (w : Word d t), P.live w →
    remSum P.liveP (fun _ _ => (1 : ℝ)) k t w ≤ (P.S.card : ℝ) - t
  | 0, t, w, hw => by
    have := P.sdl_live_lt hd w hw
    show (0 : ℝ) ≤ _
    have : (t : ℝ) < P.S.card := by exact_mod_cast this
    linarith
  | k + 1, t, w, hw => by
    have hlt := P.sdl_live_lt hd w hw
    have hlt' : ((t : ℝ) + 1) ≤ P.S.card := by exact_mod_cast hlt
    have hpw : P.liveP t w := hw
    simp only [remSum, if_pos hpw]
    have hstep : ∀ ℓ : Letter d, remSum P.liveP (fun _ _ => (1 : ℝ)) k (t + 1) (ext w ℓ) ≤
        (P.S.card : ℝ) - (t + 1) := by
      intro ℓ
      by_cases hl : P.live (ext w ℓ)
      · have := sdl_remSum_one_live hd k (t + 1) (ext w ℓ) hl
        push_cast at this; exact this
      · rw [s1_remSum_dead P.liveP _ (ext w ℓ) hl k]
        linarith
    have := am_avgL_mono hstep
    rw [am_avgL_const hd] at this
    linarith

theorem sdl_remSum_one (hd : 2 ≤ d) (k t : ℕ) (w : Word d t) :
    remSum P.liveP (fun _ _ => (1 : ℝ)) k t w ≤ P.S.card := by
  by_cases hw : P.live w
  · have := P.sdl_remSum_one_live hd k t w hw
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  · rw [s1_remSum_dead P.liveP _ w hw k]
    exact Nat.cast_nonneg _

section Damping

variable [Fintype V]

omit [Fintype V] in
/-- The damping charges are nonnegative when `D⁺ ≥ 0`. -/
theorem sdl_charge_nonneg (Dp : V → ℝ) (hDp0 : ∀ v, 0 ≤ Dp v) (rb : ℕ) (t : ℕ) (w : Word d t) :
    0 ≤ P.chargeD Dp t w + P.bareCloseInd (rb + 1) t w := by
  refine add_nonneg ?_ ?_
  · unfold chargeD
    cases P.run w with
    | none => exact le_rfl
    | some st => exact hDp0 _
  · unfold bareCloseInd
    split_ifs
    · exact zero_le_one
    · exact le_rfl

theorem sdl_sandwich_bounds {Dp : V → ℝ} {n : ℕ} (hs : P.DampSandwich Dp n) (v : V) :
    0 ≤ Dp v ∧ Dp v ≤ 1 :=
  ⟨le_trans (bdc_cycleSum_nonneg _ _ _) (hs v).1, le_trans (hs v).2 (min_le_left _ _)⟩

/-- **Remaining damping charge.** -/
theorem sdl_charge_unif (hd : 2 ≤ d) {Ccyc : ℝ} (hcyc : UnifRem P.bareLiveP P.bareCycleCharge Ccyc)
    {Dp : V → ℝ} {n : ℕ} (hn : P.S.card ≤ n) (hs : P.DampSandwich Dp n) (rb : ℕ) (k t : ℕ)
    (w : Word d t) :
    remSum P.liveP (fun t w => P.chargeD Dp t w + P.bareCloseInd (rb + 1) t w) k t w ≤
      Ccyc + 1 + ((rb + 1 : ℕ) : ℝ) * (d : ℝ) ^ (rb + 1) := by
  rw [s1_remSum_add]
  have hJ : remSum P.liveP (P.bareCloseInd (rb + 1)) k t w ≤
      ((rb + 1 : ℕ) : ℝ) * (d : ℝ) ^ (rb + 1) := by
    refine le_trans (P.sdl_remSum_le_bare _ (fun t w => ?_) k t w) (P.bareClose_sum hd (rb + 1) k t w)
    unfold bareCloseInd; split_ifs
    · exact zero_le_one
    · exact le_rfl
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set c : ℝ := 1 / ((n : ℝ) + 1) with hc
  have hc0 : 0 ≤ c := by positivity
  have hD : remSum P.liveP (P.chargeD Dp) k t w ≤
      remSum P.liveP (fun t w => P.bareCycleCharge t w + c * 1) k t w := by
    refine s1_remSum_mono P.liveP 0 (fun t _ w hw => ?_) k t w (Nat.zero_le _)
    obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 (show (P.run w).isSome = true from hw)
    obtain ⟨bs, hbs, hcur, -⟩ := P.live_bare w st hst
    have e1 : P.chargeD Dp t w = Dp st.cur := by unfold chargeD; rw [hst]
    have e2 : P.bareCycleCharge t w = cycleSum P.GS d st.cur := by
      unfold bareCycleCharge; rw [hbs]; simp only [hcur]
    rw [e1, e2, mul_one]
    exact le_trans (hs st.cur).2 (min_le_right _ _)
  rw [s1_remSum_add, s1_remSum_smul] at hD
  have h1 := P.sdl_remSum_one hd k t w
  have hcS : c * remSum P.liveP (fun _ _ => (1 : ℝ)) k t w ≤ 1 := by
    have hcn : c * (n : ℝ) ≤ 1 := by
      rw [hc, div_mul_eq_mul_div, one_mul, div_le_one hn1]; linarith
    have hSn : (P.S.card : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hcyc' := le_trans (P.sdl_remSum_le_bare _ (fun t w => ?_) k t w) (hcyc k t w)
  · linarith
  · unfold bareCycleCharge
    cases P.bareRun w with
    | none => exact le_rfl
    | some bs => exact bdc_cycleSum_nonneg _ _ _

/-- **Exponential moment of the damping charge** (`ordered_moments`). -/
theorem sdl_expmom (hd : 2 ≤ d) {Ccyc : ℝ} (hcyc : UnifRem P.bareLiveP P.bareCycleCharge Ccyc)
    {Dp : V → ℝ} {n : ℕ} (hn : P.S.card ≤ n) (hs : P.DampSandwich Dp n) (rb : ℕ) {M : ℝ}
    (hM : Ccyc + 1 + ((rb + 1 : ℕ) : ℝ) * (d : ℝ) ^ (rb + 1) ≤ M) (hM0 : 0 < M) (n' : ℕ) :
    nomE (fun t w => Real.exp (1 / (2 * M) * P.dampCharge Dp rb t w)) n' ≤ 2 := by
  have h := ordered_moments P.liveP (fun t w ℓ h => P.live_of_ext w ℓ h)
    (fun t w => P.chargeD Dp t w + P.bareCloseInd (rb + 1) t w)
    (P.sdl_charge_nonneg Dp (fun v => (P.sdl_sandwich_bounds hs v).1) rb)
    (M := M) (θ := 1 / (2 * M))
    (fun k t w => le_trans (P.sdl_charge_unif hd hcyc hn hs rb k t w) hM) (by positivity)
    (by field_simp; norm_num) n'
  have e : 1 / (1 - 1 / (2 * M) * M) = 2 := by field_simp; norm_num
  rw [e] at h
  exact h

omit [Fintype V] in
/-- **`|log D_t| ≤ log Cb · R_t`** on live histories, for a table factor bounded by `Cb`, equal to
one on far rows, and a window `r_b ≥ N`. -/
theorem sdl_Dw_bounds (hd : 2 ≤ d) {r Nf : ℕ} (tab : LocalTable d r) {Cb : ℝ} (hCb : 1 ≤ Cb)
    (htab : TableBounded tab Cb)
    (hfar : ∀ t (w : Word d t) ℓ, P.live w → (P.toTree hd).FullR Nf w → P.tableFactor tab t w ℓ = 1)
    (Dp : V → ℝ) (hDp0 : ∀ v, 0 ≤ Dp v) {rb : ℕ} (hrb : Nf ≤ rb) :
    ∀ (t : ℕ) (w : Word d t), P.live w →
      Real.exp (-(Real.log Cb) * P.dampCharge Dp rb t w) ≤ Dw (P.tableFactor tab) t w ∧
        Dw (P.tableFactor tab) t w ≤ Real.exp (Real.log Cb * P.dampCharge Dp rb t w) := by
  classical
  have hCb0 : 0 < Cb := by linarith
  have hlog : 0 ≤ Real.log Cb := Real.log_nonneg hCb
  intro t
  induction t with
  | zero =>
    intro w _
    have hR : P.dampCharge Dp rb 0 w = 0 := rfl
    have hD : Dw (P.tableFactor tab) 0 w = 1 := rfl
    rw [hR, hD]; simp
  | succ t ih =>
    intro w hw
    have hw' := P.sdl_live_tail w hw
    obtain ⟨il, iu⟩ := ih (Fin.tail w) hw'
    set R := P.dampCharge Dp rb t (Fin.tail w) with hRdef
    set c := P.chargeD Dp t (Fin.tail w) + P.bareCloseInd (rb + 1) t (Fin.tail w) with hcdef
    set β := P.tableFactor tab t (Fin.tail w) (w 0) with hβ
    have hc0 : 0 ≤ c := P.sdl_charge_nonneg Dp hDp0 rb t _
    have hRs : P.dampCharge Dp rb (t + 1) w = R + c := by
      show cumSum P.liveP _ t (Fin.tail w) + (if P.liveP t (Fin.tail w) then _ else 0) = _
      rw [if_pos (show P.liveP t (Fin.tail w) from hw')]; rfl
    have hDs : Dw (P.tableFactor tab) (t + 1) w = Dw (P.tableFactor tab) t (Fin.tail w) * β := rfl
    -- the factor lies in `[Cb⁻¹, Cb]`
    have hβb : Cb⁻¹ ≤ β ∧ β ≤ Cb := by
      rw [hβ]; unfold tableFactor
      cases P.run (Fin.tail w) with
      | none => exact ⟨inv_le_one_of_one_le₀ hCb, hCb⟩
      | some st =>
        dsimp only
        split_ifs
        · exact htab _ _
        · exact ⟨inv_le_one_of_one_le₀ hCb, hCb⟩
    have hβ0 : 0 < β := lt_of_lt_of_le (inv_pos.2 hCb0) hβb.1
    -- the one-step bound `exp(-log Cb · c) ≤ β ≤ exp(log Cb · c)`
    have hstep : Real.exp (-(Real.log Cb) * c) ≤ β ∧ β ≤ Real.exp (Real.log Cb * c) := by
      by_cases hfull : (P.toTree hd).FullR Nf (Fin.tail w)
      · have h1 : β = 1 := hfar t (Fin.tail w) (w 0) hw' hfull
        rw [h1]
        constructor
        · rw [Real.exp_le_one_iff]; nlinarith
        · rw [Real.one_le_exp_iff]; positivity
      · have hbc := P.close_le_bareClose hd Nf (Fin.tail w) hw' hfull
        have hbc' : P.bareClose (rb + 1) (Fin.tail w) := by
          intro hall
          apply hbc
          have e : rb + 1 = (Nf + 1) + (rb - Nf) := by omega
          rw [e] at hall
          exact allLive_mono P.bareLiveP (Nf + 1) (rb - Nf) t _ hall
        have hJ : P.bareCloseInd (rb + 1) t (Fin.tail w) = 1 := by
          unfold bareCloseInd; rw [if_pos hbc']
        have hcd : 0 ≤ P.chargeD Dp t (Fin.tail w) := by
          unfold chargeD
          cases P.run (Fin.tail w) with
          | none => exact le_rfl
          | some st => exact hDp0 _
        have hc1 : 1 ≤ c := by rw [hcdef, hJ]; linarith
        have hl1 : Real.log β ≤ Real.log Cb := Real.log_le_log hβ0 hβb.2
        have hl2 : -Real.log Cb ≤ Real.log β := by
          have := Real.log_le_log (inv_pos.2 hCb0) hβb.1
          rw [Real.log_inv] at this; exact this
        constructor
        · rw [← Real.exp_log hβ0]
          exact Real.exp_le_exp.2 (by nlinarith)
        · rw [← Real.exp_log hβ0]
          exact Real.exp_le_exp.2 (by nlinarith)
    have hD0 : 0 < Dw (P.tableFactor tab) t (Fin.tail w) := lt_of_lt_of_le (Real.exp_pos _) il
    rw [hRs, hDs]
    constructor
    · calc Real.exp (-(Real.log Cb) * (R + c))
          = Real.exp (-(Real.log Cb) * R) * Real.exp (-(Real.log Cb) * c) := by
            rw [← Real.exp_add]; ring_nf
        _ ≤ Dw (P.tableFactor tab) t (Fin.tail w) * β :=
            mul_le_mul il hstep.1 (Real.exp_pos _).le hD0.le
    · calc Dw (P.tableFactor tab) t (Fin.tail w) * β
          ≤ Real.exp (Real.log Cb * R) * Real.exp (Real.log Cb * c) :=
            mul_le_mul iu hstep.2 hβ0.le (Real.exp_pos _).le
        _ = Real.exp (Real.log Cb * (R + c)) := by rw [← Real.exp_add]; ring_nf

omit [Fintype V] in
/-- The table factor is positive. -/
theorem sdl_tableFactor_pos {r : ℕ} (tab : LocalTable d r) {Cb : ℝ} (hCb : 1 ≤ Cb)
    (htab : TableBounded tab Cb) (t : ℕ) (w : Word d t) (ℓ : Letter d) :
    0 < P.tableFactor tab t w ℓ := by
  have hCb0 : 0 < Cb := by linarith
  unfold tableFactor
  cases P.run w with
  | none => exact one_pos
  | some st =>
    dsimp only
    split_ifs
    · exact lt_of_lt_of_le (inv_pos.2 hCb0) (htab _ _).1
    · exact one_pos

/-- **(12) pointwise.** For `b ≥ 2 log Cb`: `UA ≤ DA` and `UA^∨ ≤ A^∨/D` on live histories. -/
theorem sdl_UA_le (hd : 2 ≤ d) {r Nf : ℕ} (tab : LocalTable d r) {Cb : ℝ} (hCb : 1 ≤ Cb)
    (htab : TableBounded tab Cb)
    (hfar : ∀ t (w : Word d t) ℓ, P.live w → (P.toTree hd).FullR Nf w → P.tableFactor tab t w ℓ = 1)
    {Dp : V → ℝ} {n : ℕ} (hs : P.DampSandwich Dp n) {rb : ℕ} (hrb : Nf ≤ rb) {bexp : ℕ}
    (hb : 2 * Real.log Cb ≤ bexp) {t : ℕ} (w : Word d t) (hw : P.live w) :
    (0 ≤ P.dampU Dp rb bexp t w * (P.toTree hd).Aw t w ∧
      P.dampU Dp rb bexp t w * (P.toTree hd).Aw t w ≤ (P.toTree hd).exactA (P.tableFactor tab) t w) ∧
    (0 ≤ P.dampU Dp rb bexp t w * (P.toTree hd).Avee t w ∧
      P.dampU Dp rb bexp t w * (P.toTree hd).Avee t w ≤ (P.toTree hd).W (P.tableFactor tab) t w) := by
  have hDp := P.sdl_sandwich_bounds hs
  obtain ⟨hUl, hUu⟩ := P.dampU_bounds Dp hDp rb bexp w hw
  obtain ⟨hDl, hDu⟩ := P.sdl_Dw_bounds hd tab hCb htab hfar Dp (fun v => (hDp v).1) hrb t w hw
  set R := P.dampCharge Dp rb t w
  set U := P.dampU Dp rb bexp t w
  set D := Dw (P.tableFactor tab) t w
  have hR0 : 0 ≤ R := sdl_cumSum_nonneg _ _ (P.sdl_charge_nonneg Dp (fun v => (hDp v).1) rb) t w
  have hU0 : 0 ≤ U := le_trans (Real.rpow_nonneg (by norm_num) _) hUl
  have hD0 : 0 < D := lt_of_lt_of_le (Real.exp_pos _) hDl
  have hA0 := (P.toTree hd).sdl_Aw_nonneg hd t w hw
  have hV0 := (P.toTree hd).sdl_Avee_nonneg hd t w
  have hexp : Real.exp (-(bexp : ℝ) * R / 2) ≤ Real.exp (-(Real.log Cb) * R) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hUD : U ≤ D := le_trans hUu (le_trans hexp hDl)
  have hUD' : U * D ≤ 1 := by
    have := mul_le_mul (le_trans hUu hexp) hDu hD0.le (Real.exp_pos _).le
    rw [← Real.exp_add] at this
    have e : -(Real.log Cb) * R + Real.log Cb * R = 0 := by ring
    rw [e, Real.exp_zero] at this; exact this
  refine ⟨⟨mul_nonneg hU0 hA0, ?_⟩, ⟨mul_nonneg hU0 hV0, ?_⟩⟩
  · show U * _ ≤ D * _
    exact mul_le_mul_of_nonneg_right hUD hA0
  · rw [(P.toTree hd).W_eq_Avee_div_Dw _ (P.sdl_tableFactor_pos tab hCb htab) t w]
    rw [le_div_iff₀ hD0]
    calc U * (P.toTree hd).Avee t w * D = (U * D) * (P.toTree hd).Avee t w := by ring
      _ ≤ 1 * (P.toTree hd).Avee t w := mul_le_mul_of_nonneg_right hUD' hV0
      _ = _ := one_mul _

/-- **Exponential moments pointwise.** With `κ = 1 + b log 2 + log Cb` and `a κ ≤ θ`:
`e^{aR} + U^{-a} ≤ 2 e^{θR}` on live histories. -/
theorem sdl_conj2_pt {Dp : V → ℝ} {n : ℕ} (hs : P.DampSandwich Dp n) (rb bexp : ℕ) {Cb a θ : ℝ}
    (hCb : 1 ≤ Cb) (ha : 0 < a) (haθ : a * (1 + bexp * Real.log 2 + Real.log Cb) ≤ θ)
    {t : ℕ} (w : Word d t) (hw : P.live w) :
    Real.exp (a * P.dampCharge Dp rb t w) + P.dampU Dp rb bexp t w ^ (-a) ≤
      2 * Real.exp (θ * P.dampCharge Dp rb t w) := by
  have hDp := P.sdl_sandwich_bounds hs
  obtain ⟨hUl, -⟩ := P.dampU_bounds Dp hDp rb bexp w hw
  set R := P.dampCharge Dp rb t w
  set U := P.dampU Dp rb bexp t w
  have hR0 : 0 ≤ R := sdl_cumSum_nonneg _ _ (P.sdl_charge_nonneg Dp (fun v => (hDp v).1) rb) t w
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlC : 0 ≤ Real.log Cb := Real.log_nonneg hCb
  have hb0 : (0 : ℝ) ≤ bexp := Nat.cast_nonneg _
  have hpow0 : 0 < ((1 : ℝ) / 2) ^ ((bexp : ℝ) * R) := Real.rpow_pos_of_pos (by norm_num) _
  have hU0 : 0 < U := lt_of_lt_of_le hpow0 hUl
  have hlogU : -((bexp : ℝ) * R * Real.log 2) ≤ Real.log U := by
    have := Real.log_le_log hpow0 hUl
    rw [Real.log_rpow (by norm_num), one_div, Real.log_inv] at this
    linarith
  have h1 : Real.exp (a * R) ≤ Real.exp (θ * R) := by
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ hR0)
    have : a * 1 ≤ a * (1 + bexp * Real.log 2 + Real.log Cb) :=
      mul_le_mul_of_nonneg_left (by nlinarith) ha.le
    linarith
  have h2 : U ^ (-a) ≤ Real.exp (θ * R) := by
    rw [Real.rpow_def_of_pos hU0]
    refine Real.exp_le_exp.2 ?_
    have : a * ((bexp : ℝ) * Real.log 2) ≤ θ := by
      have : a * ((bexp : ℝ) * Real.log 2) ≤ a * (1 + bexp * Real.log 2 + Real.log Cb) :=
        mul_le_mul_of_nonneg_left (by linarith) ha.le
      linarith
    nlinarith
  linarith

/-- **Level moments of `D/U` pointwise.** `(D/U)^a ≤ e^{θR}` on live histories. -/
theorem sdl_conj3_pt (hd : 2 ≤ d) {r Nf : ℕ} (tab : LocalTable d r) {Cb : ℝ} (hCb : 1 ≤ Cb)
    (htab : TableBounded tab Cb)
    (hfar : ∀ t (w : Word d t) ℓ, P.live w → (P.toTree hd).FullR Nf w → P.tableFactor tab t w ℓ = 1)
    {Dp : V → ℝ} {n : ℕ} (hs : P.DampSandwich Dp n) {rb : ℕ} (hrb : Nf ≤ rb) (bexp : ℕ)
    {a θ : ℝ} (ha : 0 < a) (haθ : a * (1 + bexp * Real.log 2 + Real.log Cb) ≤ θ)
    {t : ℕ} (w : Word d t) (hw : P.live w) :
    (Dw (P.tableFactor tab) t w / P.dampU Dp rb bexp t w) ^ a ≤
      Real.exp (θ * P.dampCharge Dp rb t w) := by
  have hDp := P.sdl_sandwich_bounds hs
  obtain ⟨hUl, -⟩ := P.dampU_bounds Dp hDp rb bexp w hw
  obtain ⟨hDl, hDu⟩ := P.sdl_Dw_bounds hd tab hCb htab hfar Dp (fun v => (hDp v).1) hrb t w hw
  set R := P.dampCharge Dp rb t w
  set U := P.dampU Dp rb bexp t w
  set D := Dw (P.tableFactor tab) t w
  have hR0 : 0 ≤ R := sdl_cumSum_nonneg _ _ (P.sdl_charge_nonneg Dp (fun v => (hDp v).1) rb) t w
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlC : 0 ≤ Real.log Cb := Real.log_nonneg hCb
  have hpow0 : 0 < ((1 : ℝ) / 2) ^ ((bexp : ℝ) * R) := Real.rpow_pos_of_pos (by norm_num) _
  have hU0 : 0 < U := lt_of_lt_of_le hpow0 hUl
  have hD0 : 0 < D := lt_of_lt_of_le (Real.exp_pos _) hDl
  have hlogU : -((bexp : ℝ) * R * Real.log 2) ≤ Real.log U := by
    have := Real.log_le_log hpow0 hUl
    rw [Real.log_rpow (by norm_num), one_div, Real.log_inv] at this
    linarith
  have hlogD : Real.log D ≤ Real.log Cb * R := by
    have := Real.log_le_log hD0 hDu
    rwa [Real.log_exp] at this
  rw [Real.rpow_def_of_pos (div_pos hD0 hU0), Real.log_div hD0.ne' hU0.ne']
  refine Real.exp_le_exp.2 ?_
  have hκ : Real.log D - Real.log U ≤ (1 + bexp * Real.log 2 + Real.log Cb) * R := by nlinarith
  calc (Real.log D - Real.log U) * a ≤ (1 + bexp * Real.log 2 + Real.log Cb) * R * a :=
        mul_le_mul_of_nonneg_right hκ ha.le
    _ = (a * (1 + bexp * Real.log 2 + Real.log Cb)) * R := by ring
    _ ≤ θ * R := mul_le_mul_of_nonneg_right haθ hR0

end Damping

end DirectedProblem

end CritFPTAS
