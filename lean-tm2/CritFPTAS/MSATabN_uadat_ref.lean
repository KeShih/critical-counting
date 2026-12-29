import CritFPTAS.MSATabDefs
import CritFPTAS.MSATabN_kOf_ge
import CritFPTAS.MSATabN_kOf_le

/-! Node `uadat_ref` (`MSATabNodes.lean:63`), proof (`UADATAssemble.lean:114` at `ŝ = sHat n (kOf tp n q)`). -/

set_option linter.unusedSectionVars false

namespace CritFPTAS.MSATab

open Finset
open CritFPTAS.MSA (TabParams)

private theorem sHat_pos (n k : ℕ) : 0 < sHat n k := by
  unfold sHat
  positivity

private theorem scaleL_sHat (n k : ℕ) : scaleL n (sHat n k) = (k : ℝ) := by
  unfold scaleL sHat
  have h2 : (0 : ℝ) < 2 * (n : ℝ) + 2 := by positivity
  have hdiv : (2 * (n : ℝ) + 2) / ((2 * (n : ℝ) + 2) * Real.exp (-(k : ℝ))) = Real.exp (k : ℝ) := by
    rw [div_mul_eq_div_div, div_self h2.ne', one_div, ← Real.exp_neg, neg_neg]
  rw [hdiv, Real.log_exp]

private theorem cutL_sHat (C n k : ℕ) : AH.cutL (C : ℝ) n (sHat n k) = C * k := by
  unfold AH.cutL
  rw [scaleL_sHat, ← Nat.cast_mul, Nat.ceil_natCast]

private theorem sHat_le_uadaAcc {Cvreal C₁ CHcut : ℝ} (hCvreal : 1 ≤ Cvreal) (hC₁ : 0 ≤ C₁)
    (hCHcut : 0 ≤ CHcut) (tp : TabParams) (hX : 1 + C₁ * CHcut ≤ (tp.X : ℝ))
    (hCv : Real.log (2 * Cvreal) + 1 ≤ (tp.Cv : ℝ)) (n : ℕ) {q : ℚ} (hq : 0 < q) (hq2 : q < 1 / 2) :
    sHat n (kOf tp n q) ≤ uadaAcc Cvreal C₁ CHcut n (q : ℝ) := by
  have hs : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hs2 : (q : ℝ) < 1 / 2 := by
    rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num]
    exact_mod_cast hq2
  obtain ⟨hs'0, -, -, -, hL'⟩ := uadaAcc_facts hCvreal hC₁ hCHcut n hs hs2
  have hL0 : 0 ≤ scaleL n (q : ℝ) := le_trans zero_le_one (one_le_scaleL n hs hs2)
  have hkge := kOf_ge_proof tp n hq
  have hscale : scaleL n (uadaAcc Cvreal C₁ CHcut n (q : ℝ)) ≤ (kOf tp n q : ℝ) := by
    have hrew : scaleL n (q : ℝ) +
        (Real.log (2 * Cvreal) + (C₁ * (CHcut * scaleL n (q : ℝ)) + 1)) =
        (1 + C₁ * CHcut) * scaleL n (q : ℝ) + (Real.log (2 * Cvreal) + 1) := by ring
    rw [hL', uadaG0, hrew]
    have h1 : (1 + C₁ * CHcut) * scaleL n (q : ℝ) ≤ (tp.X : ℝ) * scaleL n (q : ℝ) :=
      mul_le_mul_of_nonneg_right hX hL0
    linarith
  have hexp := exp_neg_scaleL n hs'0
  have h2 : (0 : ℝ) < 2 * (n : ℝ) + 2 := by positivity
  have hs'_eq : uadaAcc Cvreal C₁ CHcut n (q : ℝ) =
      (2 * (n : ℝ) + 2) * Real.exp (-scaleL n (uadaAcc Cvreal C₁ CHcut n (q : ℝ))) := by
    rw [hexp]
    field_simp
  rw [hs'_eq, sHat]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg hscale)) h2.le

/-- **TC-3 (UADAT-Q) for the reference family** (`UADATAssemble.lean:114` at `ŝ = sHat n (kOf tp n q)`). -/
theorem uadat_ref_proof {d : ℕ} (hd : 2 ≤ d) (hHYPM : HYPM d hd) (hAR : ApproxReadNat d hd) :
    ∃ (r : ℕ) (tab : LocalTable d r) (Km C a : ℝ) (tp : TabParams),
      ParamOK d tp a ∧ UADATGaugeVQ hd tab Km C (tabQN (d := d)) tp := by
  classical
  obtain ⟨r, Nf, tab, Cb, p₀, C₀, -, hCb, hp₀, htab, hthm, hdamp⟩ := hHYPM
  obtain ⟨rb₀, hAR'⟩ := hAR
  obtain ⟨bexp₀, hb₀⟩ := hdamp (max rb₀ Nf) (le_max_right _ _)
  obtain ⟨bexp₁, hb₁⟩ := hAR' (max rb₀ Nf) (le_max_left _ _)
  obtain ⟨aM, CM, haM, hDM⟩ := hb₀ (max (max bexp₀ bexp₁) ⌈Cb⌉₊)
    (le_trans (le_max_left _ _) (le_max_left _ _))
  obtain ⟨CA, aA, κ, c, B, CHr, CQr, r₁, hCA, hRP, hARt⟩ := hb₁ (max (max bexp₀ bexp₁) ⌈Cb⌉₊)
    (le_trans (le_max_right _ _) (le_max_left _ _))
  obtain ⟨rb, hrb⟩ : ∃ rb : ℕ, rb = max rb₀ Nf := ⟨_, rfl⟩
  obtain ⟨bexp, hbexp⟩ : ∃ bexp : ℕ, bexp = max (max bexp₀ bexp₁) ⌈Cb⌉₊ := ⟨_, rfl⟩
  rw [← hrb, ← hbexp] at hDM
  rw [← hrb, ← hbexp] at hARt
  have hNfrb : Nf ≤ rb := hrb ▸ le_max_right _ _
  have hCb2 : Cb ≤ 2 ^ bexp := by
    have h1 : Cb ≤ (⌈Cb⌉₊ : ℝ) := Nat.le_ceil Cb
    have h2 : (⌈Cb⌉₊ : ℝ) ≤ bexp := by exact_mod_cast (hbexp ▸ le_max_right _ _)
    have h3 : (bexp : ℝ) ≤ 2 ^ bexp := by exact_mod_cast (Nat.lt_two_pow_self).le
    linarith
  have hCbpos : 0 < Cb := by linarith
  set C₁ : ℝ := Real.log Cb + bexp * Real.log 2 with hC₁def
  have hC₁ : 0 ≤ C₁ := by
    have := Real.log_nonneg hCb
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  set Cvreal : ℝ := Real.sqrt ((qd d * Cb) ^ 2 * ((d.factorial * d : ℕ) : ℝ) + 1) with hCvdef
  have hCv2 : Cvreal ^ 2 = (qd d * Cb) ^ 2 * ((d.factorial * d : ℕ) : ℝ) + 1 := by
    rw [hCvdef, Real.sq_sqrt (by positivity)]
  have hCvreal : 1 ≤ Cvreal := by
    rw [hCvdef, Real.one_le_sqrt]
    have : 0 ≤ (qd d * Cb) ^ 2 * ((d.factorial * d : ℕ) : ℝ) := by positivity
    linarith
  have hθ : 0 < 1 - 2 / p₀ := by
    have : 2 / p₀ < 1 := (div_lt_one (by linarith)).2 hp₀
    linarith
  obtain ⟨CHcut, hCHcut, hcutc⟩ := cut_const
    (A := max C₀ 0 ^ (2 / p₀) * max CM 0 ^ (1 - 2 / p₀))
    (c := aM * (1 - 2 / p₀)) (B := 2 * Cvreal)
    (mul_nonneg (Real.rpow_nonneg (le_max_right _ _) _) (Real.rpow_nonneg (le_max_right _ _) _))
    (mul_pos haM hθ) (by linarith)
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = max (max (r + 1) 2) (rb + 2) := ⟨_, rfl⟩
  have hR1 : r + 1 ≤ R := by omega
  have hR2 : 2 ≤ R := by omega
  have hR3 : rb + 2 ≤ R := by omega
  have hq0 : 0 ≤ qd d := (qd_pos hd).le
  obtain ⟨tp, htp⟩ : ∃ tp : TabParams,
      tp = ⟨κ, c, B, r₁, R, CHr, CQr, ⌈Real.log (2 * Cvreal) + 1⌉₊, ⌈1 + C₁ * CHcut⌉₊, [], []⟩ :=
    ⟨_, rfl⟩
  have htp_κ : tp.κ = κ := by rw [htp]
  have htp_c : tp.c = c := by rw [htp]
  have htp_B : tp.B = B := by rw [htp]
  have htp_r₁ : tp.r₁ = r₁ := by rw [htp]
  have htp_R : tp.R = R := by rw [htp]
  have htp_CH : tp.CH = CHr := by rw [htp]
  have htp_CQ : tp.CQ = CQr := by rw [htp]
  have hRP_tp : ParamOK d tp aA := by rw [ParamOK, htp_κ, htp_c, htp_B]; exact hRP
  have hX : 1 + C₁ * CHcut ≤ (tp.X : ℝ) := by rw [htp]; exact Nat.le_ceil _
  have hCv : Real.log (2 * Cvreal) + 1 ≤ (tp.Cv : ℝ) := by rw [htp]; exact Nat.le_ceil _
  obtain ⟨Cbase, hCbase0, -, hCg⟩ := uada_gauge_const (CA := 0) (C₁ := C₁) (CH := CHcut)
    (Cv := Cvreal) (K₀ := qd d * Cb + 1) (M₀ := 0) (Ck := 0)
    le_rfl hC₁ hCHcut hCvreal (by positivity) le_rfl
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = CA * ((5 * tp.X + tp.Cv : ℕ) : ℝ) + Cbase := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hCdef]; positivity
  obtain ⟨hK1, hMB⟩ := momentBound_of_parts hd tab hCb hp₀ htab (fun V _ P => (hthm V P).2)
  refine ⟨r, tab, max Cb (1 + |C₀|), C, aA, tp, hRP_tp, hK1, hC0, hMB, ?_⟩
  intro V _ _ P Dp q hq hq2 hsand
  obtain ⟨n, hn_def⟩ : ∃ n : ℕ, n = Fintype.card V := ⟨_, rfl⟩
  have hn : P.S.card ≤ n := hn_def ▸ Finset.card_le_univ P.S
  have hs : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hs2 : (q : ℝ) < 1 / 2 := by
    rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num]
    exact_mod_cast hq2
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = (q : ℝ) := ⟨_, rfl⟩
  rw [← hs_def] at hs hs2 ⊢
  obtain ⟨k, hk_def⟩ : ∃ k : ℕ, k = kOf tp n q := ⟨_, rfl⟩
  obtain ⟨sh, hsh_def⟩ : ∃ sh : ℝ, sh = sHat n k := ⟨_, rfl⟩
  have hDp : ∀ v, 0 ≤ (Dp v : ℝ) ∧ (Dp v : ℝ) ≤ 1 := P.sdl_sandwich_bounds hsand
  obtain ⟨hs'0, hs'2, hG0, hGs, -⟩ := uadaAcc_facts hCvreal hC₁ hCHcut n hs hs2
  have hsh0 : 0 < sh := hsh_def ▸ sHat_pos n k
  have hsh_le : sh ≤ uadaAcc Cvreal C₁ CHcut n s := by
    rw [hsh_def, hk_def, hs_def]
    exact sHat_le_uadaAcc hCvreal hC₁ hCHcut tp hX hCv n hq hq2
  have hsh2 : sh < 1 / 2 := lt_of_le_of_lt hsh_le hs'2
  have hL1 : 1 ≤ scaleL n s := one_le_scaleL n hs hs2
  have hgC1 : 1 ≤ gaugeExp C n s := Real.one_le_exp (mul_nonneg hC0 (le_trans zero_le_one hL1))
  have hsand_n : P.DampSandwich (fun v => (Dp v : ℝ)) n := hn_def ▸ hsand
  have hAt := fun t => hARt V P Dp n t sh hsh0 hsh2 hn (by rw [hn_def]) hsand_n
  choose fa hfaG' hfaE' using hAt
  obtain ⟨𝔗₀, h𝔗₀⟩ : ∃ 𝔗₀ : PublicTable V d,
      𝔗₀ = AH.readTable P (CHr * k) κ c B (CQr * k) r₁ := ⟨_, rfl⟩
  have htab_eq : AH.readTable P (AH.cutL (CHr : ℝ) n sh) κ c B (AH.cutL (CQr : ℝ) n sh) r₁ = 𝔗₀ := by
    rw [h𝔗₀, hsh_def, cutL_sHat, cutL_sHat]
  have hfaG : ∀ t, InGaugeT P 𝔗₀ (gaugeExp CA n sh) (fa t) := fun t => htab_eq ▸ hfaG' t
  have htabQN : (fun t => tabQN tp V P Dp (Fintype.card V) q t) = uadaTable P (fun _ => 𝔗₀) R := by
    funext t
    show uadaTable P (fun _ => AH.readTable P (tp.CH * kOf tp (Fintype.card V) q) tp.κ tp.c tp.B
      (tp.CQ * kOf tp (Fintype.card V) q) tp.r₁) tp.R t = uadaTable P (fun _ => 𝔗₀) R t
    rw [htp_CH, htp_CQ, htp_κ, htp_c, htp_B, htp_r₁, htp_R, ← hn_def, ← hk_def, ← h𝔗₀]
  have hfaE : ∀ t, (P.toTree hd).levelNormSq
      (fun tt w => fa t tt w -
        (P.toTree hd).exactA (P.dampStep (fun v => (Dp v : ℝ)) rb bexp) tt w) t ≤
      uadaAcc Cvreal C₁ CHcut n s ^ 2 :=
    fun t => (hfaE' t).trans (pow_le_pow_left₀ hsh0.le hsh_le 2)
  have hbase' : (qd d * Cb + 1) * multGauge n (uadaG0 C₁ CHcut n s) ≤ gaugeExp Cbase n s := by
    have h0 : gaugeExp 0 n (uadaAcc Cvreal C₁ CHcut n s) = 1 := by simp [gaugeExp]
    simpa [h0] using (hCg n s hs hs2).1
  have hkle : (k : ℝ) ≤ ((5 * tp.X + tp.Cv : ℕ) : ℝ) * scaleL n s := by
    rw [hk_def, hs_def]
    exact kOf_le_proof tp n hq hq2
  have hshG : gaugeExp CA n sh ≤ Real.exp (CA * ((5 * tp.X + tp.Cv : ℕ) : ℝ) * scaleL n s) := by
    unfold gaugeExp
    rw [hsh_def, scaleL_sHat]
    exact Real.exp_le_exp.2 (by
      calc CA * (k : ℝ) ≤ CA * (((5 * tp.X + tp.Cv : ℕ) : ℝ) * scaleL n s) :=
            mul_le_mul_of_nonneg_left hkle hCA
        _ = CA * ((5 * tp.X + tp.Cv : ℕ) : ℝ) * scaleL n s := by ring)
  have hK0_nonneg : 0 ≤ (qd d * Cb + 1) * multGauge n (uadaG0 C₁ CHcut n s) := by
    unfold multGauge; positivity
  have hgC : (qd d * Cb + 1) * (gaugeExp CA n sh * multGauge n (uadaG0 C₁ CHcut n s)) ≤
      gaugeExp C n s := by
    calc (qd d * Cb + 1) * (gaugeExp CA n sh * multGauge n (uadaG0 C₁ CHcut n s))
        = gaugeExp CA n sh * ((qd d * Cb + 1) * multGauge n (uadaG0 C₁ CHcut n s)) := by ring
      _ ≤ Real.exp (CA * ((5 * tp.X + tp.Cv : ℕ) : ℝ) * scaleL n s) * gaugeExp Cbase n s :=
          mul_le_mul hshG hbase' hK0_nonneg (Real.exp_pos _).le
      _ = gaugeExp C n s := by
          unfold gaugeExp
          rw [← Real.exp_add, hCdef]
          congr 1; ring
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
      exact ⟨inv_nonneg.2 (by linarith only [h1]), inv_le_one_of_one_le₀ h1⟩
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
  have hNΓ : 0 ≤ gaugeExp CA n sh * multGauge n (uadaG0 C₁ CHcut n s) := by
    unfold gaugeExp multGauge; positivity
  have hK₀ : 1 ≤ qd d * Cb + 1 := by linarith only [mul_nonneg hq0 hCbpos.le]
  have hgauge : gaugeExp CA n sh * multGauge n (uadaG0 C₁ CHcut n s) ≤ gaugeExp C n s :=
    (le_mul_of_one_le_left hNΓ hK₀).trans hgC
  rw [htabQN, ← hn_def]
  refine ⟨fun t w => if t = 0 then 1 else fa t t w * fm t w,
    fun t w => if t = 0 then (P.toTree hd).z w else
      qd d * Cb * (fsh t t w * fc t t w) + (1 + lamc d)⁻¹ * (fa t t w * fn t t w),
    by simp, ?_, ?_, ?_⟩
  · -- gauge of `a`
    intro t
    by_cases ht : t = 0
    · subst ht
      refine ⟨fun _ _ => 1, (inGaugeT_const P _ 1).mono ?_, fun w => by simp⟩
      rw [abs_one]
      exact hgC1
    · have hprod := ((hfaG t).mul_mono hfmG).lift_left
        (𝔗₂ := (((𝔗₀.append (PublicTable.shiftTable P 𝔗₀)).append
          (PublicTable.ballRead P (R + 1))).append (PublicTable.ballRead P (R + 1))))
      exact ⟨_, hprod.mono hgauge, fun w => by simp [ht]⟩
  · -- gauge of `v`
    intro t
    by_cases ht : t = 0
    · subst ht
      refine ⟨fun _ _ => (P.toTree hd).z (hroot d), (inGaugeT_const P _ _).mono ?_, fun w => ?_⟩
      · have h1 := (P.toTree hd).z_pos (hroot d) (P.toTree hd).live_root
        have h2 := (P.toTree hd).z_le_one (hroot d) (P.toTree hd).live_root
        rw [abs_of_pos h1]
        linarith only [h2, hgC1]
      · have : w = hroot d := Subsingleton.elim _ _
        subst this
        simp
    · have h1 := (((hfshG t).mul_mono (hfcG t)).smul (qd d * Cb)).lift_right
        (𝔗₁ := 𝔗₀.append (PublicTable.ballRead P (R + 1)))
      have h2 := (((hfaG t).mul_mono (hfnG t)).smul ((1 + lamc d)⁻¹)).lift_left
        (𝔗₂ := (((𝔗₀.append (PublicTable.shiftTable P 𝔗₀)).append
          (PublicTable.ballRead P (R + 1))).append (PublicTable.ballRead P (R + 1))))
      refine ⟨_, (h2.add h1).mono ?_, fun w => ?_⟩
      · have hl : 0 < 1 + lamc d := by linarith only [lamc_pos hd]
        have hl1 : (1 + lamc d)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [lamc_pos hd])
        have hqC : 0 ≤ qd d * Cb := by positivity
        rw [abs_of_pos (inv_pos.2 hl), abs_of_nonneg hqC]
        have h3 : (1 + lamc d)⁻¹ * (gaugeExp CA n sh * multGauge n (uadaG0 C₁ CHcut n s)) ≤
            1 * (gaugeExp CA n sh * multGauge n (uadaG0 C₁ CHcut n s)) :=
          mul_le_mul_of_nonneg_right hl1 hNΓ
        have hgC' : qd d * Cb * (gaugeExp CA n sh * multGauge n (uadaG0 C₁ CHcut n s)) +
            1 * (gaugeExp CA n sh * multGauge n (uadaG0 C₁ CHcut n s)) ≤ gaugeExp C n s := by
          rwa [← add_mul]
        linarith only [h3, hgC']
      · simp only [if_neg ht]
        ring
  · -- errors
    have avErr : ∀ t, t ≠ 0 → (P.toTree hd).levelNormSq
        ((fun t w => if t = 0 then 1 else fa t t w * fm t w) -
          (P.toTree hd).exactA (P.tableFactor tab)) t ≤ (s / Cvreal) ^ 2 := by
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
          fm t w ≤ Real.exp (uadaG0 C₁ CHcut n s) ∧
          (P.dampCharge (fun v => (Dp v : ℝ)) rb t w ≤ CHcut * scaleL n s → fm t w =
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
          have : C₁ * P.dampCharge (fun v => (Dp v : ℝ)) rb t w ≤ C₁ * (CHcut * scaleL n s) :=
            mul_le_mul_of_nonneg_left hRH hC₁
          unfold uadaG0
          linarith only [hlog, this]
      have hX0 : ∀ w : Word d t, (P.toTree hd).live w →
          0 ≤ (P.toTree hd).exactA (P.tableFactor tab) t w :=
        fun w hw => mul_nonneg (Dw_pos _ hbpos t w).le ((P.toTree hd).Aw_nonneg hd t w hw)
      have hmom := (P.toTree hd).momentMax_level hd _ hbpos (hthm V P).2 t
      have hexp := dampedMoments_expLevel hd P (P.tableFactor tab) _ hDp rb bexp
        (hDM V P n _ hn hsand_n) t
      have hcut := ((P.toTree hd).cut_holder t ((P.toTree hd).exactA (P.tableFactor tab))
        (P.dampCharge (fun v => (Dp v : ℝ)) rb) (C₀ := max C₀ 0) (C' := max CM 0)
        (H₀ := CHcut * scaleL n s) hp₀ haM hX0 (hmom.trans (le_max_left _ _))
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
    have hsCv : (s / Cvreal) ^ 2 ≤ s ^ 2 :=
      pow_le_pow_left₀ (by positivity) (div_le_self hs.le hCvreal) 2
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
        calc _ ≤ (qd d * Cb) ^ 2 * ((d.factorial * d : ℕ) : ℝ) * (s / Cvreal) ^ 2 +
              (s / Cvreal) ^ 2 :=
              add_le_add (mul_le_mul_of_nonneg_left e1 hD) e2
          _ = Cvreal ^ 2 * (s / Cvreal) ^ 2 := by rw [hCv2]; ring
          _ = s ^ 2 := by
              have : Cvreal ≠ 0 := by linarith only [hCvreal]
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

end CritFPTAS.MSATab
