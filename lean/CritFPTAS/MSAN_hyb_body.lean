import CritFPTAS.MSADefs

/-!
# MS-A node N4 `hyb_body` (proof)

Frozen statement: `MSANodes.lean` (N4). At a real `s ∈ (0, 1/2)` the hybrid table is the
computable table at `q = qOf s ∈ (s/2, s]`; `L(q) ≤ L(s) + log 2 ≤ 2 L(s)` because
`(2n+2)/s > 4`, so resources and gauges at `q` with exponent `C` are within those at `s` with
exponent `2C`, and the error `q ≤ s`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.MSA.N

open Finset
open CritFPTAS.MSA

theorem qOf_spec {s : ℝ} (hs : 0 < s) : s / 2 < (qOf s : ℝ) ∧ (qOf s : ℝ) ≤ s := by
  classical
  unfold qOf
  split_ifs with h h'
  · have := h.choose_spec
    rw [this]
    constructor <;> linarith
  · exact ⟨h'.choose_spec.1, h'.choose_spec.2.le⟩
  · exfalso
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show s / 2 < s by linarith)
    exact h' ⟨q, hq1, hq2⟩

theorem scaleL_le_two {n : ℕ} {s q : ℝ} (hs : 0 < s) (hs2 : s < 1 / 2) (hq1 : s / 2 < q) :
    scaleL n q ≤ 2 * scaleL n s := by
  unfold scaleL
  have hq0 : 0 < q := by linarith
  have hN : (0 : ℝ) < 2 * (n : ℝ) + 2 := by positivity
  have hx : (4 : ℝ) < (2 * (n : ℝ) + 2) / s := by
    rw [lt_div_iff₀ hs]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have h1 : (2 * (n : ℝ) + 2) / q ≤ 2 * ((2 * (n : ℝ) + 2) / s) := by
    rw [div_le_iff₀ hq0]
    have : 2 * ((2 * (n : ℝ) + 2) / s) * q = (2 * (n : ℝ) + 2) * (2 * q / s) := by
      field_simp
    rw [this]
    have h2q : 1 ≤ 2 * q / s := by rw [le_div_iff₀ hs]; linarith
    nlinarith
  have hpos : 0 < (2 * (n : ℝ) + 2) / q := by positivity
  calc Real.log ((2 * (n : ℝ) + 2) / q) ≤ Real.log (2 * ((2 * (n : ℝ) + 2) / s)) :=
        Real.log_le_log hpos h1
    _ = Real.log 2 + Real.log ((2 * (n : ℝ) + 2) / s) :=
        Real.log_mul (by norm_num) (ne_of_gt (by positivity : (0 : ℝ) < (2 * (n : ℝ) + 2) / s))
    _ ≤ Real.log ((2 * (n : ℝ) + 2) / s) + Real.log ((2 * (n : ℝ) + 2) / s) := by
        have : Real.log 2 ≤ Real.log ((2 * (n : ℝ) + 2) / s) :=
          Real.log_le_log (by norm_num) (by linarith)
        linarith
    _ = 2 * Real.log ((2 * (n : ℝ) + 2) / s) := by ring

theorem hyb_body {d : ℕ} (hd : 2 ≤ d) {r : ℕ} (tab : LocalTable d r) {Km C a CJ : ℝ}
    (T : TabFamE d) (tp : TabParams) (h : UADATBodyVQ hd tab Km C a CJ T tp) :
    UADATBodyV hd tab Km (2 * C) a CJ (tabsH T tp) := by
  obtain ⟨hK, hC, ha, hCJ, hMB, hU⟩ := h
  refine ⟨hK, by linarith, ha, hCJ, hMB, fun V _ _ P Dp s hs hs2 hD => ?_⟩
  obtain ⟨hq1, hq2⟩ := qOf_spec hs
  set q := qOf s with hqdef
  have hq0 : (0 : ℝ) < q := by linarith
  have hq0' : (0 : ℚ) < q := by exact_mod_cast hq0
  have hq12 : (q : ℚ) < 1 / 2 := by
    have : (q : ℝ) < 1 / 2 := lt_of_le_of_lt hq2 hs2
    rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num] at this
    exact_mod_cast this
  obtain ⟨hres, av, vv, hav0, hia, hiv, hLA⟩ := hU V P Dp q hq0' hq12 hD
  set n := Fintype.card V
  have hL : C * scaleL n (q : ℝ) ≤ 2 * C * scaleL n s := by
    have := scaleL_le_two (n := n) hs hs2 hq1
    nlinarith
  have hG : gaugeExp C n (q : ℝ) ≤ gaugeExp (2 * C) n s := by
    unfold gaugeExp
    exact Real.exp_le_exp.mpr hL
  refine ⟨fun t => ?_, av, vv, hav0, ?_, ?_, ?_⟩
  · obtain ⟨hk, hlen, hsupp, hbits, hA2⟩ := hres t
    change TableRes (2 * C) a CJ n s (T tp V P Dp n q t).tab
    refine ⟨by linarith, hlen.mono (Nat.floor_le_floor hL), hsupp.mono (Nat.floor_le_floor hG),
      hbits.mono (Nat.floor_le_floor hG), hA2⟩
  · exact hia.mono hG
  · exact hiv.mono hG
  · intro t ht
    obtain ⟨h1, h2⟩ := hLA t ht
    have hsq : ((q : ℝ)) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hq0.le hq2 2
    exact ⟨h1.trans hsq, h2.trans hsq⟩

end CritFPTAS.MSA.N
