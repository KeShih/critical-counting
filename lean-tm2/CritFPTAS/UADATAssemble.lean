import CritFPTAS.UADATConst
import CritFPTAS.UADATComp
import CritFPTAS.UADATShift

/-!
# UA-DA-T, part 10: the assembly (algorithm.md §3)

This file proves `ua_to_da_T_assembled`, whose statement is the frozen statement of `UADAT.lean`
with the two definitions `InGaugeL`, `TableRes` replaced by their definitional copies `InGaugeLA`,
`TableResA` (so `UADAT.ua_to_da_T` is `exact ua_to_da_T_assembled hd hHYPM hAH`).  All the
mathematics is in the sub-lemmas (UADA-design.md §3); this file only chooses the constants, builds
the tables and the predictions, and checks the resources, the gauges and the errors.

**Tables** (`uadaTable`): with `𝔄_t` the table of the approximation hypothesis at level `t` and the
shrunk accuracy `s'`, and `β` the ball read of radius `R + 1`,
`tabs t = (𝔄_t ⊕ β) ⊕ (((𝔄_{t+1} ⊕ shift 𝔄_{t+1}) ⊕ β) ⊕ β)`.

**Predictions** (level `t ≥ 1`; level `0` uses the exact scalars, "At time zero the two unknowns are
just scalars"):
* `a_t = f_t · m` on `𝔄_t ⊕ β` (TENSOR of the hypothesis' approximant `f_t` of `UA` with the cut
  multiplier `m`, MULT);
* `v_t = q Cb · f_{t+1}(ext w ℓ*) · c₁(w) m(ext w ℓ*) + (1+λ)⁻¹ f_t · c₂ m`, with `ℓ* = (firstLive, 0)`,
  `c₁ = 1{live child}/(Cb b(w, ℓ*))`, `c₂ = 1{no live child}` (SHIFT, MULT-CHILD, MULT-FINAL, TENSOR).

**Errors**: `‖a_t - DA‖ ≤ e^{G₀} s' + s/(2C_v) = s/C_v` (ERR, CUT, `cut_const`, `uadaAcc_facts`), and
`‖v_t - DAz‖² ≤ (q Cb)² d! d (s/C_v)² + (s/C_v)² = s²` (COMP).
-/

namespace CritFPTAS

open Finset

section Table

variable {V : Type*} [DecidableEq V] [Fintype V] {d : ℕ}

/-- **The level tables of UA-DA-T.** -/
noncomputable def uadaTable (P : DirectedProblem V d) (𝔄 : ℕ → PublicTable V d) (R t : ℕ) :
    PublicTable V d :=
  ((𝔄 t).append (PublicTable.ballRead P (R + 1))).append
    ((((𝔄 (t + 1)).append (PublicTable.shiftTable P (𝔄 (t + 1)))).append
      (PublicTable.ballRead P (R + 1))).append (PublicTable.ballRead P (R + 1)))

/-- The row/column bound of the ball-read majorant of radius `R + 1`. -/
noncomputable def uadaBβ (d R : ℕ) (a : ℝ) : ℝ :=
  Real.exp (a * ((d + 2) ^ (R + 1) : ℕ)) * ((d + 2) ^ (R + 1) : ℕ)

/-- The row/column bound of the (A2) majorant of `uadaTable`. -/
noncomputable def uadaCJ (d R : ℕ) (a CJA : ℝ) : ℝ :=
  (CJA + uadaBβ d R a) + (((CJA + nL d * (d + 1) * CJA) + uadaBβ d R a) + uadaBβ d R a)

/-- **Resources of the level tables** (algorithm.md §2, "A bounded number of products can use
independent sets of trials, adding the majorants"; §3, "routing (A2) through a single adjacency
matrix"): trials add, sizes take maxima, (A2) majorants add. -/
theorem uadaTable_res (P : DirectedProblem V d) (𝔄 : ℕ → PublicTable V d) (R : ℕ)
    {CA aA CJA : ℝ} {mA NA BA : ℕ} (hk : ∀ t, ((𝔄 t).k : ℝ) ≤ CA)
    (hm : ∀ t, (𝔄 t).TupleLenLE mA) (hN : ∀ t, (𝔄 t).SuppCardLE NA) (hN1 : 1 ≤ NA)
    (hB : ∀ t, (𝔄 t).LawBitsLE BA) (haA : 0 ≤ aA)
    (hJ : ∀ t, ∃ J : V → V → ℝ, RowColBounded J CJA ∧ (𝔄 t).A2 aA J) (t : ℕ) :
    ((uadaTable P 𝔄 R t).k : ℝ) ≤ (2 + nL d) * CA + 3 ∧
      (uadaTable P 𝔄 R t).TupleLenLE (max mA ((d + 2) ^ (R + 1))) ∧
      (uadaTable P 𝔄 R t).SuppCardLE NA ∧ (uadaTable P 𝔄 R t).LawBitsLE BA ∧
      ∃ J : V → V → ℝ, RowColBounded J (uadaCJ d R aA CJA) ∧ (uadaTable P 𝔄 R t).A2 aA J := by
  set β := PublicTable.ballRead P (R + 1) with hβ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h1 := hk t
    have h2 := hk (t + 1)
    have hL : (0 : ℝ) ≤ nL d := Nat.cast_nonneg _
    simp only [uadaTable, PublicTable.append_k, PublicTable.shiftTable_k, PublicTable.ballRead_k,
      Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    nlinarith [mul_le_mul_of_nonneg_left h2 hL]
  · have hβm : β.TupleLenLE (max mA ((d + 2) ^ (R + 1))) :=
      (PublicTable.ballRead_TupleLenLE P (R + 1)).mono (le_max_right _ _)
    have hAm : ∀ t, (𝔄 t).TupleLenLE (max mA ((d + 2) ^ (R + 1))) :=
      fun t => (hm t).mono (le_max_left _ _)
    have hsh := PublicTable.shiftTable_TupleLenLE P (𝔄 (t + 1)) (hAm (t + 1))
    have := ((PublicTable.TupleLenLE_append _ _ (hAm t) hβm)).mono (le_of_eq (max_self _))
    have h2 := (((PublicTable.TupleLenLE_append _ _
      ((PublicTable.TupleLenLE_append _ _ (hAm (t + 1)) hsh).mono (le_of_eq (max_self _))) hβm).mono
        (le_of_eq (max_self _))).mono (le_refl _))
    have h3 := (PublicTable.TupleLenLE_append _ _ h2 hβm).mono (le_of_eq (max_self _))
    exact (PublicTable.TupleLenLE_append _ _ this h3).mono (le_of_eq (max_self _))
  · have hβN : β.SuppCardLE NA := (PublicTable.ballRead_SuppCardLE P (R + 1)).mono hN1
    have hsh := PublicTable.shiftTable_SuppCardLE P (𝔄 (t + 1)) (hN (t + 1)) hN1
    have h1 := (PublicTable.SuppCardLE_append _ _ (hN t) hβN).mono (le_of_eq (max_self _))
    have h2 := (PublicTable.SuppCardLE_append _ _
      ((PublicTable.SuppCardLE_append _ _ (hN (t + 1)) hsh).mono (le_of_eq (max_self _))) hβN).mono
        (le_of_eq (max_self _))
    have h3 := (PublicTable.SuppCardLE_append _ _ h2 hβN).mono (le_of_eq (max_self _))
    exact (PublicTable.SuppCardLE_append _ _ h1 h3).mono (le_of_eq (max_self _))
  · have hβB : β.LawBitsLE BA := (PublicTable.ballRead_LawBitsLE P (R + 1)).mono (Nat.zero_le _)
    have hsh := PublicTable.shiftTable_LawBitsLE P (𝔄 (t + 1)) (hB (t + 1))
    have h1 := (PublicTable.LawBitsLE_append _ _ (hB t) hβB).mono (le_of_eq (max_self _))
    have h2 := (PublicTable.LawBitsLE_append _ _
      ((PublicTable.LawBitsLE_append _ _ (hB (t + 1)) hsh).mono (le_of_eq (max_self _))) hβB).mono
        (le_of_eq (max_self _))
    have h3 := (PublicTable.LawBitsLE_append _ _ h2 hβB).mono (le_of_eq (max_self _))
    exact (PublicTable.LawBitsLE_append _ _ h1 h3).mono (le_of_eq (max_self _))
  · obtain ⟨J₀, hJ₀, hA₀⟩ := hJ t
    obtain ⟨J₁, hJ₁, hA₁⟩ := hJ (t + 1)
    obtain ⟨J₂, hJ₂, hA₂⟩ := PublicTable.shiftTable_A2 P (𝔄 (t + 1)) hJ₁ hA₁
    have hβJ := PublicTable.ballReadJ_rowColBounded P (R + 1) aA
    have hβA := PublicTable.ballRead_A2 P (R + 1) haA
    refine ⟨_, RowColBounded_add (RowColBounded_add hJ₀ hβJ)
      (RowColBounded_add (RowColBounded_add (RowColBounded_add hJ₁ hJ₂) hβJ) hβJ),
      PublicTable.A2_append _ _ (PublicTable.A2_append _ _ hA₀ hβA)
        (PublicTable.A2_append _ _ (PublicTable.A2_append _ _ (PublicTable.A2_append _ _ hA₁ hA₂) hβA)
          hβA)⟩

end Table

/-- **UA-DA-T, assembled** (the frozen statement of `UADAT.lean` with `InGaugeL`, `TableRes`
spelled `InGaugeLA`, `TableResA`). -/
theorem ua_to_da_T_assembled {d : ℕ} (hd : 2 ≤ d) (hHYPM : HYPM d hd) (hAH : ApproxHypT d hd) :
    ∃ (r : ℕ) (tab : LocalTable d r) (K C a CJ : ℝ)
      (tabs : ∀ {V : Type} [Fintype V] [DecidableEq V],
        DirectedProblem V d → (V → ℚ) → ℕ → ℝ → ℕ → PublicTable V d),
      1 ≤ K ∧ 0 ≤ C ∧ 0 < a ∧ 0 ≤ CJ ∧
      (∀ (V : Type) [DecidableEq V] (P : DirectedProblem V d),
        MomentBound (P.toTree hd) K (P.tableFactor tab)) ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ)
        (n : ℕ) (s : ℝ), 0 < s → s < 1 / 2 → P.S.card ≤ n →
        P.DampSandwich (fun v => (Dp v : ℝ)) n →
        (∀ t, TableResA C a CJ n s (tabs P Dp n s t)) ∧
        ∃ av vv : Fn d, av 0 (hroot d) = 1 ∧
          InGaugeLA P (tabs P Dp n s) (gaugeExp C n s) av ∧
          InGaugeLA P (tabs P Dp n s) (gaugeExp C n s) vv ∧
          LevelApprox (P.toTree hd) (P.tableFactor tab) av vv s := by
  classical
  obtain ⟨r, Nf, tab, Cb, p₀, C₀, -, hCb, hp₀, htab, hthm, hdamp⟩ := hHYPM
  obtain ⟨rb₀, hAH'⟩ := hAH
  obtain ⟨bexp₀, hb₀⟩ := hdamp (max rb₀ Nf) (le_max_right _ _)
  obtain ⟨bexp₁, hb₁⟩ := hAH' (max rb₀ Nf) (le_max_left _ _)
  obtain ⟨aM, CM, haM, hDM⟩ := hb₀ (max (max bexp₀ bexp₁) ⌈Cb⌉₊)
    (le_trans (le_max_left _ _) (le_max_left _ _))
  obtain ⟨CA, aA, CJA, tabA, hCA, haA, hCJA, hAHt⟩ := hb₁ (max (max bexp₀ bexp₁) ⌈Cb⌉₊)
    (le_trans (le_max_right _ _) (le_max_left _ _))
  -- the damping window and exponent
  obtain ⟨rb, hrb⟩ : ∃ rb : ℕ, rb = max rb₀ Nf := ⟨_, rfl⟩
  obtain ⟨bexp, hbexp⟩ : ∃ bexp : ℕ, bexp = max (max bexp₀ bexp₁) ⌈Cb⌉₊ := ⟨_, rfl⟩
  rw [← hrb, ← hbexp] at hDM
  rw [← hrb, ← hbexp] at hAHt
  have hNfrb : Nf ≤ rb := hrb ▸ le_max_right _ _
  have hCb2 : Cb ≤ 2 ^ bexp := by
    have h1 : Cb ≤ (⌈Cb⌉₊ : ℝ) := Nat.le_ceil Cb
    have h2 : (⌈Cb⌉₊ : ℝ) ≤ bexp := by exact_mod_cast (hbexp ▸ le_max_right _ _)
    have h3 : (bexp : ℝ) ≤ 2 ^ bexp := by exact_mod_cast (Nat.lt_two_pow_self).le
    linarith
  -- constants, all fixed before the graph
  have hCbpos : 0 < Cb := by linarith
  set C₁ : ℝ := Real.log Cb + bexp * Real.log 2 with hC₁def
  have hC₁ : 0 ≤ C₁ := by
    have := Real.log_nonneg hCb
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  set Cv : ℝ := Real.sqrt ((qd d * Cb) ^ 2 * ((d.factorial * d : ℕ) : ℝ) + 1) with hCvdef
  have hCv2 : Cv ^ 2 = (qd d * Cb) ^ 2 * ((d.factorial * d : ℕ) : ℝ) + 1 := by
    rw [hCvdef, Real.sq_sqrt (by positivity)]
  have hCv : 1 ≤ Cv := by
    rw [hCvdef, Real.one_le_sqrt]
    have : 0 ≤ (qd d * Cb) ^ 2 * ((d.factorial * d : ℕ) : ℝ) := by positivity
    linarith
  have hθ : 0 < 1 - 2 / p₀ := by
    have : 2 / p₀ < 1 := (div_lt_one (by linarith)).2 hp₀
    linarith
  obtain ⟨CH, hCH, hcutc⟩ := cut_const (A := max C₀ 0 ^ (2 / p₀) * max CM 0 ^ (1 - 2 / p₀))
    (c := aM * (1 - 2 / p₀)) (B := 2 * Cv)
    (mul_nonneg (Real.rpow_nonneg (le_max_right _ _) _) (Real.rpow_nonneg (le_max_right _ _) _))
    (mul_pos haM hθ) (by linarith)
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = max (max (r + 1) 2) (rb + 2) := ⟨_, rfl⟩
  have hR1 : r + 1 ≤ R := by omega
  have hR2 : 2 ≤ R := by omega
  have hR3 : rb + 2 ≤ R := by omega
  have hq0 : 0 ≤ qd d := (qd_pos hd).le
  obtain ⟨C, hC0, hCk, hCg⟩ := uada_gauge_const (CA := CA) (C₁ := C₁) (CH := CH) (Cv := Cv)
    (K₀ := qd d * Cb + 1) (M₀ := (((d + 2) ^ (R + 1) : ℕ) : ℝ)) (Ck := (2 + nL d) * CA + 3)
    hCA hC₁ hCH hCv (by positivity) (Nat.cast_nonneg _)
  obtain ⟨hK1, hMB⟩ := momentBound_of_parts hd tab hCb hp₀ htab (fun V _ P => (hthm V P).2)
  refine ⟨r, tab, max Cb (1 + |C₀|), C, aA, uadaCJ d R aA CJA,
    fun {V} _ _ P Dp n s => uadaTable P (fun t => tabA P Dp n t (uadaAcc Cv C₁ CH n s)) R,
    hK1, hC0, haA, ?_, hMB, ?_⟩
  · unfold uadaCJ uadaBβ
    have : (0 : ℝ) ≤ nL d := Nat.cast_nonneg _
    positivity
  intro V _ _ P Dp n s hs hs2 hn hsand
  -- the problem data
  have hDp : ∀ v, 0 ≤ (Dp v : ℝ) ∧ (Dp v : ℝ) ≤ 1 := P.sdl_sandwich_bounds hsand
  obtain ⟨hs'0, hs'2, hG0, hGs, -⟩ := uadaAcc_facts hCv hC₁ hCH n hs hs2
  obtain ⟨hgC, hgL, hgM⟩ := hCg n s hs hs2
  have hL1 : 1 ≤ scaleL n s := one_le_scaleL n hs hs2
  have hAt := fun t => hAHt V P Dp n t (uadaAcc Cv C₁ CH n s) hs'0 hs'2 hn hsand
  have hgA1 : 1 ≤ gaugeExp CA n (uadaAcc Cv C₁ CH n s) := by
    unfold gaugeExp
    refine Real.one_le_exp (mul_nonneg hCA ?_)
    have := one_le_scaleL n hs'0 hs'2
    linarith
  have hgAC : gaugeExp CA n (uadaAcc Cv C₁ CH n s) ≤ gaugeExp C n s :=
    Real.exp_le_exp.2 hgL
  have hgC1 : 1 ≤ gaugeExp C n s := Real.one_le_exp (by positivity)
  refine ⟨fun t => ?_, ?_⟩
  · ------------------------------------------------------------------ resources
    have hres := uadaTable_res P (fun t => tabA P Dp n t (uadaAcc Cv C₁ CH n s)) R
      (fun t => (hAt t).1.1) (fun t => (hAt t).1.2.1) (fun t => (hAt t).1.2.2.1)
      (Nat.one_le_floor_iff _ |>.2 hgA1) (fun t => (hAt t).1.2.2.2.1) haA.le
      (fun t => (hAt t).1.2.2.2.2) t
    obtain ⟨hk, hm, hN, hB, hJ⟩ := hres
    refine ⟨hk.trans hCk, hm.mono ?_, hN.mono (Nat.floor_le_floor hgAC),
      hB.mono (Nat.floor_le_floor hgAC), hJ⟩
    refine max_le (Nat.floor_le_floor hgL) ?_
    exact Nat.le_floor hgM
  · ------------------------------------------------------------------ predictions
    -- the approximants of `UA` given by the hypothesis, one per level
    choose fa hfaG hfaE using fun t => (hAt t).2
    -- the factors and the multiplier
    have hbinv : ∀ t w ℓ, Cb⁻¹ ≤ P.tableFactor tab t w ℓ := tableFactor_ge_inv P tab hCb htab
    have hbpos : ∀ t w ℓ, 0 < P.tableFactor tab t w ℓ :=
      fun t w ℓ => lt_of_lt_of_le (inv_pos.2 hCbpos) (hbinv t w ℓ)
    have hgpos : ∀ t w ℓ, 0 < P.dampStep (fun v => (Dp v : ℝ)) rb bexp t w ℓ :=
      fun t w ℓ => P.dampStep_pos _ hDp rb bexp t w ℓ
    have hρ1 : ∀ t w ℓ, 1 ≤ dampRatio (P.tableFactor tab)
        (P.dampStep (fun v => (Dp v : ℝ)) rb bexp) t w ℓ :=
      P.dampRatio_one_le hd tab hCb htab (hthm V P).1 _ hDp hNfrb hCb2
    have hρloc : P.BallLocal R (dampRatio (P.tableFactor tab)
        (P.dampStep (fun v => (Dp v : ℝ)) rb bexp)) := P.ballLocal_dampRatio tab _ hR1 hR2 hR3
    have hℓ : P.BallLocalW R (fun t w => ((P.firstLive hd w, pos0 hd) : Letter d)) :=
      (DirectedProblem.ballLocal_firstLive (P := P) hd hR2).map (fun _ π => (π, pos0 hd))
    have hlc := DirectedProblem.ballLocal_liveChild (P := P) hR2
    have hbℓ := (DirectedProblem.ballLocal_tableFactor (P := P) tab hR1 hR2).compW hℓ
    have hc₁ : P.BallLocalW R (fun t w =>
        if decide (∃ ℓ, (P.run (ext w ℓ)).isSome = true) = true then
          (Cb * P.tableFactor tab t w (P.firstLive hd w, pos0 hd))⁻¹ else 0) :=
      hlc.map₂ hbℓ (fun _ l x => if l = true then (Cb * x)⁻¹ else 0)
    have hc₂ : P.BallLocalW R (fun t w =>
        if decide (∃ ℓ, (P.run (ext w ℓ)).isSome = true) = true then (0 : ℝ) else 1) :=
      hlc.map (fun _ l => if l = true then (0 : ℝ) else 1)
    have hc₁01 : ∀ t (w : Word d t), P.live w →
        0 ≤ (if decide (∃ ℓ, (P.run (ext w ℓ)).isSome = true) = true then
          (Cb * P.tableFactor tab t w (P.firstLive hd w, pos0 hd))⁻¹ else 0) ∧
        (if decide (∃ ℓ, (P.run (ext w ℓ)).isSome = true) = true then
          (Cb * P.tableFactor tab t w (P.firstLive hd w, pos0 hd))⁻¹ else 0) ≤ 1 := by
      intro t w _
      split_ifs
      · have h1 : 1 ≤ Cb * P.tableFactor tab t w (P.firstLive hd w, pos0 hd) := by
          have := mul_le_mul_of_nonneg_left (hbinv t w (P.firstLive hd w, pos0 hd)) hCbpos.le
          rwa [mul_inv_cancel₀ hCbpos.ne'] at this
        exact ⟨inv_nonneg.2 (by linarith), inv_le_one_of_one_le₀ h1⟩
      · exact ⟨le_rfl, zero_le_one⟩
    have hc₂01 : ∀ t (w : Word d t), P.live w →
        0 ≤ (if decide (∃ ℓ, (P.run (ext w ℓ)).isSome = true) = true then (0 : ℝ) else 1) ∧
        (if decide (∃ ℓ, (P.run (ext w ℓ)).isSome = true) = true then (0 : ℝ) else 1) ≤ 1 := by
      intro t w _
      split_ifs <;> norm_num
    obtain ⟨fm, hfmG, hfmV⟩ := P.mult_plain hρ1 hρloc n hG0
    choose fsh hfshG hfshV using fun t => InGaugeT.shift (hfaG (t + 1)) hℓ t
    choose fc hfcG hfcV using fun t => P.mult_child hρ1 hρloc hℓ hc₁ hc₁01 n hG0 t
    choose fn hfnG hfnV using fun t => P.mult_final hρ1 hρloc hc₂ hc₂01 n hG0 t
    have hΓ1 : 1 ≤ multGauge n (uadaG0 C₁ CH n s) := one_le_multGauge n hG0
    have hNΓ : 0 ≤ gaugeExp CA n (uadaAcc Cv C₁ CH n s) * multGauge n (uadaG0 C₁ CH n s) := by
      positivity
    have hK₀ : 1 ≤ qd d * Cb + 1 := by nlinarith
    have hgauge : gaugeExp CA n (uadaAcc Cv C₁ CH n s) * multGauge n (uadaG0 C₁ CH n s) ≤
        gaugeExp C n s := by nlinarith
    -- the predictions
    refine ⟨fun t w => if t = 0 then 1 else fa t t w * fm t w,
      fun t w => if t = 0 then (P.toTree hd).z w else
        qd d * Cb * (fsh t t w * fc t t w) + (1 + lamc d)⁻¹ * (fa t t w * fn t t w),
      by simp, ?_, ?_, ?_⟩
    · ---------------------------------------------------------------- gauge of `a`
      intro t
      by_cases ht : t = 0
      · subst ht
        refine ⟨fun _ _ => 1, (inGaugeT_const P _ 1).mono ?_, fun w => by simp⟩
        rw [abs_one]
        exact hgC1
      · have hprod := ((hfaG t).mul_mono hfmG).lift_left
          (𝔗₂ := (((tabA P Dp n (t + 1) (uadaAcc Cv C₁ CH n s)).append
            (PublicTable.shiftTable P (tabA P Dp n (t + 1) (uadaAcc Cv C₁ CH n s)))).append
              (PublicTable.ballRead P (R + 1))).append (PublicTable.ballRead P (R + 1)))
        exact ⟨_, hprod.mono hgauge, fun w => by simp [ht]⟩
    · ---------------------------------------------------------------- gauge of `v`
      intro t
      by_cases ht : t = 0
      · subst ht
        refine ⟨fun _ _ => (P.toTree hd).z (hroot d), (inGaugeT_const P _ _).mono ?_, fun w => ?_⟩
        · have h1 := (P.toTree hd).z_pos (hroot d) (P.toTree hd).live_root
          have h2 := (P.toTree hd).z_le_one (hroot d) (P.toTree hd).live_root
          rw [abs_of_pos h1]
          linarith
        · have : w = hroot d := Subsingleton.elim _ _
          subst this
          simp
      · have h1 := (((hfshG t).mul_mono (hfcG t)).smul (qd d * Cb)).lift_right
          (𝔗₁ := (tabA P Dp n t (uadaAcc Cv C₁ CH n s)).append (PublicTable.ballRead P (R + 1)))
        have h2 := (((hfaG t).mul_mono (hfnG t)).smul ((1 + lamc d)⁻¹)).lift_left
          (𝔗₂ := (((tabA P Dp n (t + 1) (uadaAcc Cv C₁ CH n s)).append
            (PublicTable.shiftTable P (tabA P Dp n (t + 1) (uadaAcc Cv C₁ CH n s)))).append
              (PublicTable.ballRead P (R + 1))).append (PublicTable.ballRead P (R + 1)))
        refine ⟨_, (h2.add h1).mono ?_, fun w => ?_⟩
        · have hl : 0 < 1 + lamc d := by linarith [lamc_pos hd]
          have hl1 : (1 + lamc d)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [lamc_pos hd])
          have hqC : 0 ≤ qd d * Cb := by positivity
          rw [abs_of_pos (inv_pos.2 hl), abs_of_nonneg hqC]
          have h3 : (1 + lamc d)⁻¹ * (gaugeExp CA n (uadaAcc Cv C₁ CH n s) *
              multGauge n (uadaG0 C₁ CH n s)) ≤ 1 * (gaugeExp CA n (uadaAcc Cv C₁ CH n s) *
              multGauge n (uadaG0 C₁ CH n s)) := mul_le_mul_of_nonneg_right hl1 hNΓ
          linarith
        · simp only [if_neg ht]
          ring
    · ---------------------------------------------------------------- errors
      -- the error of `a` at every level `t ≥ 1`
      have avErr : ∀ t, t ≠ 0 → (P.toTree hd).levelNormSq
          ((fun t w => if t = 0 then 1 else fa t t w * fm t w) -
            (P.toTree hd).exactA (P.tableFactor tab)) t ≤ (s / Cv) ^ 2 := by
        intro t ht
        rw [(P.toTree hd).levelNormSq_congr (g := fun tt w =>
          fm tt w * fa t tt w - (P.toTree hd).exactA (P.tableFactor tab) tt w)
          (fun w _ => by simp [ht, mul_comm])]
        have hlive : ∀ w : Word d t, (P.toTree hd).live w →
            (P.toTree hd).exactA (P.tableFactor tab) t w =
              Dw (dampRatio (P.tableFactor tab) (P.dampStep (fun v => (Dp v : ℝ)) rb bexp)) t w *
                (P.toTree hd).exactA (P.dampStep (fun v => (Dp v : ℝ)) rb bexp) t w ∧
            0 ≤ (P.toTree hd).exactA (P.dampStep (fun v => (Dp v : ℝ)) rb bexp) t w ∧
            0 ≤ fm t w ∧
            fm t w ≤ Dw (dampRatio (P.tableFactor tab) (P.dampStep (fun v => (Dp v : ℝ)) rb bexp)) t w ∧
            fm t w ≤ Real.exp (uadaG0 C₁ CH n s) ∧
            (P.dampCharge (fun v => (Dp v : ℝ)) rb t w ≤ CH * scaleL n s → fm t w =
              Dw (dampRatio (P.tableFactor tab) (P.dampStep (fun v => (Dp v : ℝ)) rb bexp)) t w) := by
          intro w hw
          have hDg := Dw_pos _ hgpos t w
          obtain ⟨hm0, hm1, hm2, hm3⟩ := cutMult_bounds hρ1 n hG0 t w
          rw [hfmV t w hw]
          refine ⟨?_, mul_nonneg hDg.le ((P.toTree hd).Aw_nonneg hd t w hw), hm0, hm1, hm2, ?_⟩
          · simp only [DeletionTree.exactA, Dw_dampRatio]
            field_simp
          · intro hRH
            refine hm3 ((P.sdl_live_lt hd w hw).le.trans hn) ?_
            have hlog := P.log_Dw_dampRatio_le hd tab hCb htab (hthm V P).1 _ hDp hNfrb bexp t w hw
            have : C₁ * P.dampCharge (fun v => (Dp v : ℝ)) rb t w ≤ C₁ * (CH * scaleL n s) :=
              mul_le_mul_of_nonneg_left hRH hC₁
            unfold uadaG0
            linarith
        have hX : ∀ w : Word d t, (P.toTree hd).live w →
            0 ≤ (P.toTree hd).exactA (P.tableFactor tab) t w :=
          fun w hw => mul_nonneg (Dw_pos _ hbpos t w).le ((P.toTree hd).Aw_nonneg hd t w hw)
        have hmom := (P.toTree hd).momentMax_level hd _ hbpos (hthm V P).2 t
        have hexp := dampedMoments_expLevel hd P (P.tableFactor tab) _ hDp rb bexp
          (hDM V P n _ hn hsand) t
        have hcut := ((P.toTree hd).cut_holder t ((P.toTree hd).exactA (P.tableFactor tab))
          (P.dampCharge (fun v => (Dp v : ℝ)) rb) (C₀ := max C₀ 0) (C' := max CM 0)
          (H₀ := CH * scaleL n s) hp₀ haM hX (hmom.trans (le_max_left _ _))
          (hexp.trans (le_max_left _ _))).trans (hcutc n s hs hs2)
        have herr := (P.toTree hd).err_mult t fm (fa t)
          ((P.toTree hd).exactA (P.dampStep (fun v => (Dp v : ℝ)) rb bexp))
          ((P.toTree hd).exactA (P.tableFactor tab))
          (Dw (dampRatio (P.tableFactor tab) (P.dampStep (fun v => (Dp v : ℝ)) rb bexp)))
          (P.dampCharge (fun v => (Dp v : ℝ)) rb) (Real.exp_pos _).le hs'0.le (by positivity)
          hlive (hfaE t) hcut
        refine herr.trans (le_of_eq ?_)
        rw [hGs]
        ring
      have hsCv : (s / Cv) ^ 2 ≤ s ^ 2 :=
        pow_le_pow_left₀ (by positivity) (div_le_self hs.le hCv) 2
      intro t _
      by_cases h0 : t = 0
      · subst h0
        refine ⟨?_, ?_⟩
        · rw [(P.toTree hd).levelNormSq_eq_zero (fun w _ => ?_)]
          · positivity
          · simp [DeletionTree.exactA, Dw, DeletionTree.Aw]
        · rw [(P.toTree hd).levelNormSq_eq_zero (fun w _ => ?_)]
          · positivity
          · simp [DeletionTree.exactV, Dw, DeletionTree.Aw]
      · refine ⟨(avErr t h0).trans hsCv, ?_⟩
        have hcomp := (P.toTree hd).companion_err hd (P.tableFactor tab) hCbpos hbinv t
          (fun w => P.firstLive hd w) (fun w _ h => DirectedProblem.live_firstLive hd w h)
          (fun t w => if t = 0 then 1 else fa t t w * fm t w)
          (fun t w => if t = 0 then (P.toTree hd).z w else
            qd d * Cb * (fsh t t w * fc t t w) + (1 + lamc d)⁻¹ * (fa t t w * fn t t w)) ?_
        · refine hcomp.trans ?_
          have e1 := avErr (t + 1) (Nat.succ_ne_zero t)
          have e2 := avErr t h0
          have hD : (0 : ℝ) ≤ (qd d * Cb) ^ 2 * ((d.factorial * d : ℕ) : ℝ) := by positivity
          calc _ ≤ (qd d * Cb) ^ 2 * ((d.factorial * d : ℕ) : ℝ) * (s / Cv) ^ 2 + (s / Cv) ^ 2 :=
                add_le_add (mul_le_mul_of_nonneg_left e1 hD) e2
            _ = Cv ^ 2 * (s / Cv) ^ 2 := by rw [hCv2]; ring
            _ = s ^ 2 := by
                have : Cv ≠ 0 := by linarith
                field_simp
        · intro w hw
          have hsh := hfshV t w hw
          have hcv := hfcV t w hw
          have hnv := hfnV t w hw
          simp only [if_neg h0]
          by_cases hlc : ∃ ℓ, P.live (ext w ℓ)
          · have hlcT : ∃ ℓ, (P.toTree hd).live (ext w ℓ) := hlc
            have hlc' : ∃ ℓ, (P.run (ext w ℓ)).isSome = true := hlc
            have hext := DirectedProblem.live_firstLive hd w hlc
            rw [if_pos hlcT, hsh, hcv, hnv, if_pos (decide_eq_true hlc'),
              if_pos (decide_eq_true hlc'), if_neg (Nat.succ_ne_zero t),
              hfmV (t + 1) _ hext]
            have hb0 := (hbpos t w (P.firstLive hd w, pos0 hd)).ne'
            field_simp
            ring
          · have hlcT : ¬ ∃ ℓ, (P.toTree hd).live (ext w ℓ) := hlc
            have hlc' : ¬ ∃ ℓ, (P.run (ext w ℓ)).isSome = true := hlc
            rw [if_neg hlcT, hcv, hnv, if_neg (by simpa using hlc'), if_neg (by simpa using hlc'),
              hfmV t w hw]
            ring

end CritFPTAS
