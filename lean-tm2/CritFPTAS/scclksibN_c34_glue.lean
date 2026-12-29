import CritFPTAS.SCClkSibBasic
import CritFPTAS.SCClkSibN_class_max
import CritFPTAS.ScaleLemma1
import CritFPTAS.sngreenN_residue_comp_ineq
import CritFPTAS.sngreenN_residue_class_lower
import CritFPTAS.SCForestCoreBase

/-!
# scclksib node `c34_glue` ([C34-GLUE]): proof (sorry-free)

Frozen statement: `SCClkSibNodes.lean` (`N.c34_glue`, frozen v1, file sha256 `4d4ff376…c424d0`),
conclusion `C34Stmt d` (`SCClkSibDefs.lean`, sha256 `a5f540fc…40b794d`). The `may_assume` inputs are
explicit hypotheses copied verbatim from the frozen signature: `H_dgt : DgtLeStmt d` (proved:
`dgt_le`), `H_c35 : C35Stmt d` (open node `c35_path`), `H_class : ClassMaxStmt d` (proved:
`NP.class_max`), `H_amgm : AmgmStmt d` (proved: `amgm_preMax`). `NP.c34_glue` and `NP.c34_glue_proof`
both have the frozen type verbatim.

Source (clocks.md §9): "The `h=0` term is at most `D(v_l)`. For each `1≤h≤R` and a prescribed large
`θ`, take `M` so large that `2θY_l≤1`. Since `e^{-x}≤1-x/2` on `[0,1]`,
`E[e^{θμ_{l,h}-2θY_{l+h}} | 𝓕_l] ≤ e^{θμ_{l,h}}(1-θμ_{l,h}) ≤ 1`. … There are only `Σ_{h=1}^R h`
such classes in total. Hölder therefore bounds the expectation of the maximum of the products with
exponent `AC_R` in place of `θ`, provided `θ ≥ 2AC_R max(1,Σ_{h=1}^R h)`. Finally
`Σ_{l<u}Y_{l+h} ≤ Σ_{l<u}D(v_l)+Ch` for `u≤T`. This proves (C34) by (C35), with `r=R+M`".

Proof (report §5.2, §13.c34_glue). Given `a, A`: `K` from (C35) (enlarged to `K' = K + 1 > 0`);
the classes are the pairs `(h, c)` with range `ℓ = h + 1 ∈ [1, a]` and residue `c < ℓ + 1`
(`b = Σ_{h<a}(h+2)` of them, SC-GREEN's modulus `ℓ + 1`); the reward bound is `Mb` with
`2AK'·Mb = 1/(2b)`; `M` is so large that `C_Y/M ≤ Mb` ([DGT]); `r = a + M`.
* Per class: rewards `X = −Y/Mb`, compensators `A_s = −(μ_{s,ℓ}/2)/Mb` (`μ_{s,ℓ} = E[Y_{s+ℓ}|𝓕_s]`);
  the hypothesis of [CLASS-MAX] is exactly SC-GREEN's `residue_class_lower_step` (chord of `e^{-y}`
  and linearity of `condE`) at `c = 1/2 ≤ 1 − e^{-1}`.
* Pathwise (`c34g_path`): `Σ_{l<u} μ_{l,ℓ} ≤ 2Mb·compSum_ℓ + 2(Σ_{l<u} D(v_l) + Mb) + ℓ·Mb`
  (`cumSum_eq_sum`, the split of the starts into `s + ℓ ≤ u` and the last `ℓ`, the shift
  `Σ Y_{s+ℓ} ≤ Σ_{u'≤u} Y_{u'}`, and `Y ≤ D` on live prefixes, `Y = 0` on dead ones), and
  `compSum_ℓ = Σ_c classSum_{ℓ,c}` (`residue_comp_ineq_split`).
* With (C35) and the `h = 0` term `μ_{l,0} = Y_l ≤ D(v_l)`:
  `A Σ ballD − C·𝓡_r ≤ K₀ + Σ_{(h,c)} (classSum_{h,c}/2)/b` for `C ≥ AK'(1+2a)`.
* `exp` of the right side is `e^{K₀} ∏_{(h,c)} (e^{classSum/2})^{1/b}`; [AMGM] with [CLASS-MAX]
  gives `E max ≤ 2e^{K₀} ≤ C`. The case `a = 0` has no class: `A Σ ballD − C𝓡_r ≤ AK` directly.

Reused (root): `SCGreen.residue_class_lower_step`, `SCGreen.residue_comp_ineq_split`,
`SCGreen.compSum`, `SCGreen.classSum`, `SCGreen.preVal`, `SCForest.N.core_of_f10_aux.cumSum_eq_sum`,
`s1_condE_mono`, `s1_condE_zero`, `s1_condE_const`, `sdl_cumSum_nonneg`,
`DirectedProblem.GS_degree_le`; CLOCKS-SIB (`SCClkSibBasic`, `SCClkSibN_class_max`):
`cumSum_le_cumSum'`, `cumSum_add'`, `preMax_le`, `le_preMax`, `nomE_mono`, `sibR_nonneg`,
`bareCycleCharge_nonneg'`, `bareCloseInd_nonneg'`, `NP.class_max_sum_mass`. Mathlib:
`Real.exp_neg_one_lt_half`, `Real.exp_sum`, `Real.exp_mul`, `Finset.sum_sigma`, `Finset.card_sigma`,
`Finset.sum_range_succ'`, `Finset.sum_filter`, `Finset.sum_image`, `Nat.card_Ico`, `Nat.le_ceil`.
New (prefixed `c34g_`): `cumSum` over a finite sum, `preVal` monotonicity, the two sum lemmas.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkSib
namespace NP

open Finset

variable {d : ℕ}

/-! ## 1. `cumSum`, `preVal`, `condE` -/

open Classical in
/-- `cumSum` commutes with finite sums of summands. -/
theorem c34g_cumSum_sum (live : LiveP d) {ι : Type*} (s : Finset ι) (F : ι → Fn d) :
    ∀ (t : ℕ) (w : Word d t),
      cumSum live (fun t w => ∑ i ∈ s, F i t w) t w = ∑ i ∈ s, cumSum live (F i) t w
  | 0, _ => by simp [cumSum]
  | t + 1, w => by
    simp only [cumSum]
    rw [c34g_cumSum_sum live s F t, sum_add_distrib]
    split_ifs <;> simp

theorem c34g_condE_nonneg {Y : Fn d} (hY : ∀ t w, 0 ≤ Y t w) (k t : ℕ) (w : Word d t) :
    0 ≤ condE Y k t w := by
  have h := s1_condE_mono (F := fun _ _ => (0 : ℝ)) (G := Y) 0 (fun t _ w => hY t w) k t w
    (Nat.zero_le _)
  rwa [s1_condE_zero] at h

theorem c34g_condE_le (hd : 2 ≤ d) {Y : Fn d} {B : ℝ} (hY : ∀ t w, Y t w ≤ B) (k t : ℕ)
    (w : Word d t) : condE Y k t w ≤ B := by
  have h := s1_condE_mono (F := Y) (G := fun _ _ => B) 0 (fun t _ w => hY t w) k t w
    (Nat.zero_le _)
  rwa [s1_condE_const hd] at h

theorem c34g_preVal_nonneg {F : Fn d} (hF : ∀ t w, 0 ≤ F t w) {N : ℕ} (w : Word d N) (j : ℕ) :
    0 ≤ SCGreen.preVal F w j := by
  unfold SCGreen.preVal
  split_ifs
  · exact hF _ _
  · exact le_rfl

theorem c34g_preVal_le {F : Fn d} {B : ℝ} (hB : 0 ≤ B) (hF : ∀ t w, F t w ≤ B) {N : ℕ}
    (w : Word d N) (j : ℕ) : SCGreen.preVal F w j ≤ B := by
  unfold SCGreen.preVal
  split_ifs
  · exact hF _ _
  · exact hB

theorem c34g_preVal_mono {F G : Fn d} (h : ∀ t w, F t w ≤ G t w) {N : ℕ} (w : Word d N)
    (j : ℕ) : SCGreen.preVal F w j ≤ SCGreen.preVal G w j := by
  unfold SCGreen.preVal
  split_ifs
  · exact h _ _
  · exact le_rfl

/-! ## 2. Two sum lemmas over the starts `s ≤ t` -/

/-- Split the starts into `s + ℓ ≤ t` and the last `ℓ` ones; shift the rewards
(`Σ_{s+ℓ≤t} g(s+ℓ) ≤ Σ_{u≤t} g(u)`). -/
theorem c34g_sum_split (f g : ℕ → ℝ) {Mb : ℝ} (hf0 : ∀ s, 0 ≤ f s) (hfM : ∀ s, f s ≤ Mb)
    (hg0 : ∀ u, 0 ≤ g u) (t ℓ : ℕ) :
    ∑ s ∈ range (t + 1), f s ≤
      ∑ s ∈ range (t + 1), (if s + ℓ ≤ t then f s - 2 * g (s + ℓ) else 0) +
        2 * ∑ u ∈ range (t + 1), g u + ℓ * Mb := by
  have hMb : 0 ≤ Mb := (hf0 0).trans (hfM 0)
  have e : ∑ s ∈ range (t + 1), f s =
      ∑ s ∈ range (t + 1), (if s + ℓ ≤ t then f s - 2 * g (s + ℓ) else 0) +
        2 * ∑ s ∈ range (t + 1), (if s + ℓ ≤ t then g (s + ℓ) else 0) +
          ∑ s ∈ range (t + 1), (if s + ℓ ≤ t then 0 else f s) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun s _ => by split_ifs <;> ring
  have hshift : ∑ s ∈ range (t + 1), (if s + ℓ ≤ t then g (s + ℓ) else 0) ≤
      ∑ u ∈ range (t + 1), g u := by
    rw [← sum_filter, ← sum_image (g := fun s => s + ℓ) (fun x _ y _ h => by simpa using h)]
    refine sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) (fun u _ _ => hg0 u)
    simp only [mem_image, mem_filter, mem_range] at hu ⊢
    obtain ⟨x, ⟨_, hx⟩, rfl⟩ := hu
    omega
  have hcard : ((range (t + 1)).filter (fun s => t < s + ℓ)).card ≤ ℓ := by
    calc ((range (t + 1)).filter (fun s => t < s + ℓ)).card
        ≤ (Ico (t + 1 - ℓ) (t + 1)).card := card_le_card (fun s hs => by
          simp only [mem_filter, mem_range, mem_Ico] at hs ⊢; omega)
      _ = t + 1 - (t + 1 - ℓ) := Nat.card_Ico _ _
      _ ≤ ℓ := by omega
  have htail : ∑ s ∈ range (t + 1), (if s + ℓ ≤ t then 0 else f s) ≤ ℓ * Mb := by
    calc ∑ s ∈ range (t + 1), (if s + ℓ ≤ t then 0 else f s)
        ≤ ∑ s ∈ range (t + 1), (if t < s + ℓ then Mb else 0) := sum_le_sum fun s _ => by
          split_ifs with h1 h2 h2
          · exact hMb
          · exact le_rfl
          · exact hfM s
          · omega
      _ = (((range (t + 1)).filter (fun s => t < s + ℓ)).card : ℝ) * Mb := by
          rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ ℓ * Mb := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hMb
  linarith

/-- The compensated sum of one range `ℓ` with rewards `−Y/Mb` and compensators `−(μ/2)/Mb`. -/
theorem c34g_compSum_eq (Y μ : Fn d) (ℓ : ℕ) {Mb : ℝ} (hMb : 0 < Mb) (t : ℕ) (w : Word d t) :
    2 * Mb * SCGreen.compSum ℓ (fun m w' => -Y m w' / Mb) (fun s w' => -(1 / 2 * μ s w') / Mb) t w =
      ∑ s ∈ range (t + 1),
        (if s + ℓ ≤ t then SCGreen.preVal μ w s - 2 * SCGreen.preVal Y w (s + ℓ) else 0) := by
  unfold SCGreen.compSum
  rw [mul_sum]
  refine sum_congr rfl fun s _ => ?_
  split_ifs with h
  · have eX : SCGreen.preVal (fun m w' => -Y m w' / Mb) w (s + ℓ) =
        -SCGreen.preVal Y w (s + ℓ) / Mb := by
      unfold SCGreen.preVal; split_ifs; simp
    have eA : SCGreen.preVal (fun s w' => -(1 / 2 * μ s w') / Mb) w s =
        -(1 / 2 * SCGreen.preVal μ w s) / Mb := by
      unfold SCGreen.preVal; split_ifs <;> simp
    rw [eX, eA]
    field_simp
    ring
  · ring

/-! ## 3. One range `ℓ`: the class hypothesis and the pathwise compensator bound -/

/-- The hypothesis of [CLASS-MAX] for one range `ℓ` (clocks.md §9: "Since `e^{-x}≤1-x/2` on `[0,1]`,
`E[e^{θμ_{l,h}-2θY_{l+h}} | 𝓕_l] ≤ … ≤ 1`"): SC-GREEN's `residue_class_lower_step` at `c = 1/2`. -/
theorem c34g_class_step (hd : 2 ≤ d) (Y : Fn d) (ℓ : ℕ) {Mb : ℝ} (hMb : 0 < Mb)
    (hY0 : ∀ t w, 0 ≤ Y t w) (hYM : ∀ t w, Y t w ≤ Mb) (s : ℕ) (w : Word d s) :
    condE (fun m w' => Real.exp (-Y m w' / Mb)) ℓ s w ≤
      Real.exp (-(1 / 2 * condE Y ℓ s w) / Mb) := by
  have hc : (1 : ℝ) / 2 ≤ 1 - Real.exp (-1) := by
    have := Real.exp_neg_one_lt_half; linarith
  exact SCGreen.residue_class_lower_step hd ℓ hMb Y (fun s w => condE Y ℓ s w)
    (fun m w => hY0 m w) (fun m w => hYM m w) (fun s w => c34g_condE_nonneg hY0 ℓ s w)
    (fun s w => le_rfl) hc s w

open Classical in
/-- **Pathwise compensator bound** for one range `ℓ` (clocks.md §9: "Finally
`Σ_{l<u}Y_{l+h} ≤ Σ_{l<u}D(v_l)+Ch` for `u≤T`"): along every word,
`Σ_{l<t, live} μ_{l,ℓ} ≤ 2Mb·compSum_ℓ + 2(Σ_{l<t, live} D_l + Mb) + ℓ·Mb`. -/
theorem c34g_path (hd : 2 ≤ d) (live : LiveP d) (Y D : Fn d) (ℓ : ℕ) {Mb : ℝ} (hMb : 0 < Mb)
    (hY0 : ∀ t w, 0 ≤ Y t w) (hYM : ∀ t w, Y t w ≤ Mb)
    (hYD : ∀ t (w : Word d t), Y t w ≤ if live t w then D t w else 0) (t : ℕ) (w : Word d t) :
    cumSum live (fun t w => condE Y ℓ t w) t w ≤
      2 * Mb * SCGreen.compSum ℓ (fun m w' => -Y m w' / Mb)
          (fun s w' => -(1 / 2 * condE Y ℓ s w') / Mb) t w +
        2 * (cumSum live D t w + Mb) + ℓ * Mb := by
  have hμ0 : ∀ t w, 0 ≤ condE Y ℓ t w := fun t w => c34g_condE_nonneg hY0 ℓ t w
  have hμM : ∀ t w, condE Y ℓ t w ≤ Mb := fun t w => c34g_condE_le hd hYM ℓ t w
  have h1 : cumSum live (fun t w => condE Y ℓ t w) t w ≤
      ∑ s ∈ range (t + 1), SCGreen.preVal (fun t w => condE Y ℓ t w) w s := by
    rw [SCForest.N.core_of_f10_aux.cumSum_eq_sum, sum_range_succ]
    refine le_add_of_le_of_nonneg (sum_le_sum fun s _ => c34g_preVal_mono (fun t' w' => ?_) w s)
      (c34g_preVal_nonneg hμ0 w t)
    split_ifs
    · exact le_rfl
    · exact hμ0 t' w'
  have h2 := c34g_sum_split (fun s => SCGreen.preVal (fun t w => condE Y ℓ t w) w s)
    (fun u => SCGreen.preVal Y w u) (fun s => c34g_preVal_nonneg hμ0 w s)
    (fun s => c34g_preVal_le hMb.le hμM w s) (fun u => c34g_preVal_nonneg hY0 w u) t ℓ
  have h3 := c34g_compSum_eq Y (fun t w => condE Y ℓ t w) ℓ hMb t w
  have h4 : ∑ u ∈ range (t + 1), SCGreen.preVal Y w u ≤ cumSum live D t w + Mb := by
    rw [sum_range_succ, SCForest.N.core_of_f10_aux.cumSum_eq_sum]
    exact add_le_add (sum_le_sum fun u _ => c34g_preVal_mono (fun t' w' => hYD t' w') w u)
      (c34g_preVal_le hMb.le hYM w t)
  beta_reduce at h2 h3
  linarith

/-! ## 4. `Y_l = 1_{l<T} D_{>M}(v_l)` along the bare walk -/

theorem c34g_Ygt_facts {V : Type*} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    {M : ℕ} {CY : ℝ} (hCY : 0 ≤ CY)
    (hdgt : ∀ v, 0 ≤ Dgt P.GS d M v ∧ Dgt P.GS d M v ≤ cycleSum P.GS d v ∧
      Dgt P.GS d M v ≤ CY / M) (t : ℕ) (w : Word d t) :
    0 ≤ Ygt P M t w ∧ Ygt P M t w ≤ CY / M ∧ Ygt P M t w ≤ P.bareCycleCharge t w ∧
      (¬ P.bareLiveP t w → Ygt P M t w = 0) := by
  rcases hb : P.bareRun w with _ | bs
  · have e1 : Ygt P M t w = 0 := by simp only [Ygt, hb]
    have e2 : P.bareCycleCharge t w = 0 := by
      simp only [DirectedProblem.bareCycleCharge, hb]
    rw [e1, e2]
    exact ⟨le_rfl, div_nonneg hCY (Nat.cast_nonneg _), le_rfl, fun _ => rfl⟩
  · have e1 : Ygt P M t w = Dgt P.GS d M bs.cur := by simp only [Ygt, hb]
    have e2 : P.bareCycleCharge t w = cycleSum P.GS d bs.cur := by
      simp only [DirectedProblem.bareCycleCharge, hb]
    have hl : P.bareLiveP t w := by simp [DirectedProblem.bareLiveP, hb]
    rw [e1, e2]
    exact ⟨(hdgt _).1, (hdgt _).2.2, (hdgt _).2.1, fun h => absurd hl h⟩

/-! ## 5. [C34-GLUE] -/

/-- **[C34-GLUE]** (frozen `N.c34_glue`; signature verbatim). -/
theorem c34_glue {d : ℕ} (hd : 2 ≤ d) (H_dgt : DgtLeStmt d) (H_c35 : C35Stmt d)
    (H_class : ClassMaxStmt d) (H_amgm : AmgmStmt d) : C34Stmt d := by
  intro a A hA
  obtain ⟨K, hK, h35⟩ := H_c35 a
  obtain ⟨CY, hCY, hdgt⟩ := H_dgt
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · -- `a = 0`: no class; `A Σ ballD − C 𝓡 ≤ A K`
    refine ⟨0 + 1, max (A * K) (Real.exp (A * K)),
      (Real.exp_pos _).le.trans (le_max_right _ _), fun V _ _ P N => ?_⟩
    have hdg := fun v => hdgt 1 le_rfl V P.GS (fun v => P.GS_degree_le v) v
    have hpt : ∀ t (w : Word d t), Real.exp (A * cumSum P.bareLiveP (ballD P 0) t w -
        max (A * K) (Real.exp (A * K)) * sibR P (0 + 1) t w) ≤ Real.exp (A * K) := by
      intro t w
      apply Real.exp_le_exp.2
      have h1 := h35 1 le_rfl V P t w
      have h2 : cumSum P.bareLiveP (fun t w' => P.bareCloseInd (0 + 1) t w' +
          ∑ h ∈ range (0 + 1), condE (Ygt P 1) h t w') t w ≤ sibR P (0 + 1) t w := by
        unfold sibR
        refine cumSum_le_cumSum' _ (fun t w' => ?_) t w
        have hY := (c34g_Ygt_facts P hCY hdg t w').2.2.1
        have e : ∑ h ∈ range (0 + 1), condE (Ygt P 1) h t w' = Ygt P 1 t w' := by
          simp only [zero_add, sum_range_one]; rfl
        rw [e]
        linarith
      have h3 := sibR_nonneg P (0 + 1) t w
      have h4 : A * K ≤ max (A * K) (Real.exp (A * K)) := le_max_left _ _
      have e1 := mul_le_mul_of_nonneg_left h1 hA.le
      have e2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hA.le hK)
      have e3 := mul_le_mul_of_nonneg_right h4 h3
      nlinarith
    calc nomE (preMax (fun t w => Real.exp (A * cumSum P.bareLiveP (ballD P 0) t w -
          max (A * K) (Real.exp (A * K)) * sibR P (0 + 1) t w))) N
        ≤ nomE (fun _ _ => Real.exp (A * K)) N :=
          nomE_mono N fun w => preMax_le _ w fun m _ => hpt m _
      _ = Real.exp (A * K) := by
          unfold nomE; rw [← sum_mul, class_max_sum_mass hd N, one_mul]
      _ ≤ max (A * K) (Real.exp (A * K)) := le_max_right _ _
  · -- `a ≥ 1`: the classes `(h, c)`, range `h + 1`, residue `c < h + 2`
    set s : Finset (Σ _ : ℕ, ℕ) := (range a).sigma (fun h => range (h + 1 + 1)) with hs
    have hsne : s.Nonempty :=
      ⟨⟨0, 0⟩, by rw [hs, mem_sigma]; exact ⟨mem_range.2 ha, mem_range.2 (by simp)⟩⟩
    have hbpos : (0 : ℝ) < s.card := by exact_mod_cast hsne.card_pos
    obtain ⟨K', hK'pos, hKK'⟩ : ∃ K' : ℝ, 0 < K' ∧ K ≤ K' := ⟨K + 1, by linarith, by linarith⟩
    have hAK : 0 < A * K' := mul_pos hA hK'pos
    obtain ⟨Mb, hMbpos, hMbeq⟩ : ∃ Mb : ℝ, 0 < Mb ∧ 2 * (A * K') * Mb = 1 / (2 * s.card) :=
      ⟨1 / (4 * s.card * (A * K')), by positivity, by field_simp; ring⟩
    obtain ⟨M, hM1, hCYM⟩ : ∃ M : ℕ, 1 ≤ M ∧ CY / M ≤ Mb := by
      refine ⟨Nat.ceil (CY / Mb) + 1, Nat.le_add_left 1 _, ?_⟩
      have hMpos : (0 : ℝ) < ((Nat.ceil (CY / Mb) + 1 : ℕ) : ℝ) := by positivity
      rw [div_le_iff₀ hMpos]
      have h1 : CY / Mb ≤ (Nat.ceil (CY / Mb) : ℝ) := Nat.le_ceil _
      have h2 : CY = Mb * (CY / Mb) := by field_simp
      push_cast
      nlinarith
    set K0 : ℝ := A * K' + a * (A * K' * ((a : ℝ) + 2) * Mb) with hK0
    set C : ℝ := max (A * K' * (1 + 2 * a)) (2 * Real.exp K0) with hC
    have hC1 : A * K' * (1 + 2 * a) ≤ C := le_max_left _ _
    have hC2 : 2 * Real.exp K0 ≤ C := le_max_right _ _
    refine ⟨a + M, C, (by positivity : (0 : ℝ) ≤ 2 * Real.exp K0).trans hC2,
      fun V _ _ P N => ?_⟩
    have hdg := fun v => hdgt M hM1 V P.GS (fun v => P.GS_degree_le v) v
    have hYf := c34g_Ygt_facts P hCY hdg
    have hY0 : ∀ t w, 0 ≤ Ygt P M t w := fun t w => (hYf t w).1
    have hYM : ∀ t w, Ygt P M t w ≤ Mb := fun t w => (hYf t w).2.1.trans hCYM
    -- the class products and their maxima ([CLASS-MAX], [AMGM])
    have hAM := H_amgm s (fun i t w => Real.exp (SCGreen.classSum (i.1 + 1) i.2
        (fun m w' => -Ygt P M m w' / Mb)
        (fun s w' => -(1 / 2 * condE (Ygt P M) (i.1 + 1) s w') / Mb) t w / 2))
      hsne (fun i t w => (Real.exp_pos _).le) N 2
      (fun i _ => H_class (i.1 + 1) i.2 _ _
        (fun s w => c34g_class_step hd (Ygt P M) (i.1 + 1) hMbpos hY0 hYM s w) N)
    -- the pointwise bound
    have hpt : ∀ t (w : Word d t),
        A * cumSum P.bareLiveP (ballD P a) t w - C * sibR P (a + M) t w ≤
          K0 + ∑ i ∈ s, SCGreen.classSum (i.1 + 1) i.2 (fun m w' => -Ygt P M m w' / Mb)
            (fun s w' => -(1 / 2 * condE (Ygt P M) (i.1 + 1) s w') / Mb) t w / 2 *
              (1 / s.card) := by
      intro t w
      set SD := cumSum P.bareLiveP P.bareCycleCharge t w with hSD
      set SJ := cumSum P.bareLiveP (P.bareCloseInd (a + M)) t w with hSJ
      have hSD0 : 0 ≤ SD := sdl_cumSum_nonneg P.bareLiveP _ (bareCycleCharge_nonneg' P) t w
      have hSJ0 : 0 ≤ SJ := sdl_cumSum_nonneg P.bareLiveP _ (bareCloseInd_nonneg' P _) t w
      have hR : sibR P (a + M) t w = SD + SJ := by
        unfold sibR; rw [cumSum_add']
      -- (C35)
      have h1 := h35 M hM1 V P t w
      have hX0 : 0 ≤ cumSum P.bareLiveP (fun t w' => P.bareCloseInd (a + M) t w' +
          ∑ h ∈ range (a + 1), condE (Ygt P M) h t w') t w :=
        sdl_cumSum_nonneg P.bareLiveP _ (fun t w' => add_nonneg (bareCloseInd_nonneg' P _ t w')
          (sum_nonneg fun h _ => c34g_condE_nonneg hY0 h t w')) t w
      have hsplit : cumSum P.bareLiveP (fun t w' => P.bareCloseInd (a + M) t w' +
          ∑ h ∈ range (a + 1), condE (Ygt P M) h t w') t w =
          SJ + (∑ h ∈ range a, cumSum P.bareLiveP (fun t w' => condE (Ygt P M) (h + 1) t w') t w +
            cumSum P.bareLiveP (fun t w' => condE (Ygt P M) 0 t w') t w) := by
        rw [cumSum_add', c34g_cumSum_sum, sum_range_succ']
      -- the `h = 0` term
      have h0 : cumSum P.bareLiveP (fun t w' => condE (Ygt P M) 0 t w') t w ≤ SD :=
        cumSum_le_cumSum' _ (fun t w' => (hYf t w').2.2.1) t w
      -- the ranges `h + 1`
      have hμ : ∀ h ∈ range a,
          A * K' * cumSum P.bareLiveP (fun t w' => condE (Ygt P M) (h + 1) t w') t w ≤
            1 / (2 * s.card) * SCGreen.compSum (h + 1) (fun m w' => -Ygt P M m w' / Mb)
              (fun s w' => -(1 / 2 * condE (Ygt P M) (h + 1) s w') / Mb) t w +
              (2 * (A * K') * SD + A * K' * ((a : ℝ) + 2) * Mb) := by
        intro h hh
        have hp := c34g_path hd P.bareLiveP (Ygt P M) P.bareCycleCharge (h + 1) hMbpos hY0 hYM
          (fun t' w' => by
            split_ifs with hl
            · exact (hYf t' w').2.2.1
            · rw [(hYf t' w').2.2.2 hl]) t w
        have hha : ((h + 1 : ℕ) : ℝ) ≤ a := by exact_mod_cast (mem_range.1 hh)
        have f1 := mul_le_mul_of_nonneg_left hp hAK.le
        have f2 : A * K' * (((h + 1 : ℕ) : ℝ) * Mb) ≤ A * K' * ((a : ℝ) * Mb) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hha hMbpos.le) hAK.le
        have e1 : A * K' * (2 * Mb * SCGreen.compSum (h + 1) (fun m w' => -Ygt P M m w' / Mb)
            (fun s w' => -(1 / 2 * condE (Ygt P M) (h + 1) s w') / Mb) t w) =
            1 / (2 * s.card) * SCGreen.compSum (h + 1) (fun m w' => -Ygt P M m w' / Mb)
              (fun s w' => -(1 / 2 * condE (Ygt P M) (h + 1) s w') / Mb) t w := by
          rw [← hMbeq]; ring
        nlinarith
      have hsum : A * K' * ∑ h ∈ range a,
          cumSum P.bareLiveP (fun t w' => condE (Ygt P M) (h + 1) t w') t w ≤
          ∑ h ∈ range a, 1 / (2 * s.card) * SCGreen.compSum (h + 1)
              (fun m w' => -Ygt P M m w' / Mb)
              (fun s w' => -(1 / 2 * condE (Ygt P M) (h + 1) s w') / Mb) t w +
            a * (2 * (A * K') * SD + A * K' * ((a : ℝ) + 2) * Mb) := by
        rw [mul_sum]
        refine (sum_le_sum hμ).trans (le_of_eq ?_)
        rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      -- the classes
      have hcls : ∑ h ∈ range a, 1 / (2 * s.card) * SCGreen.compSum (h + 1)
            (fun m w' => -Ygt P M m w' / Mb)
            (fun s w' => -(1 / 2 * condE (Ygt P M) (h + 1) s w') / Mb) t w =
          ∑ i ∈ s, SCGreen.classSum (i.1 + 1) i.2 (fun m w' => -Ygt P M m w' / Mb)
            (fun s w' => -(1 / 2 * condE (Ygt P M) (i.1 + 1) s w') / Mb) t w / 2 *
              (1 / s.card) := by
        rw [hs, sum_sigma]
        refine sum_congr rfl fun h _ => ?_
        rw [SCGreen.residue_comp_ineq_split, mul_sum]
        refine sum_congr rfl fun c _ => ?_
        ring
      have g1 : A * cumSum P.bareLiveP (ballD P a) t w ≤ A * (K' + K' *
          cumSum P.bareLiveP (fun t w' => P.bareCloseInd (a + M) t w' +
            ∑ h ∈ range (a + 1), condE (Ygt P M) h t w') t w) := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) hA.le
        have := mul_le_mul_of_nonneg_right hKK' hX0
        linarith
      rw [hsplit] at g1
      have g3 := mul_le_mul_of_nonneg_left h0 hAK.le
      have g4 : A * K' * (1 + 2 * a) * SD ≤ C * SD := mul_le_mul_of_nonneg_right hC1 hSD0
      have g5 : A * K' * SJ ≤ C * SJ := by
        refine mul_le_mul_of_nonneg_right (le_trans ?_ hC1) hSJ0
        have : (0 : ℝ) ≤ A * K' * (2 * a) := by positivity
        linarith
      rw [hR, ← hcls]
      nlinarith
    -- conclusion
    have hprod : ∀ t (w : Word d t),
        Real.exp (A * cumSum P.bareLiveP (ballD P a) t w - C * sibR P (a + M) t w) ≤
          Real.exp K0 * ∏ i ∈ s, Real.exp (SCGreen.classSum (i.1 + 1) i.2
            (fun m w' => -Ygt P M m w' / Mb)
            (fun s w' => -(1 / 2 * condE (Ygt P M) (i.1 + 1) s w') / Mb) t w / 2) ^
              ((1 : ℝ) / s.card) := by
      intro t w
      have e : ∏ i ∈ s, Real.exp (SCGreen.classSum (i.1 + 1) i.2
            (fun m w' => -Ygt P M m w' / Mb)
            (fun s w' => -(1 / 2 * condE (Ygt P M) (i.1 + 1) s w') / Mb) t w / 2) ^
              ((1 : ℝ) / s.card) =
          Real.exp (∑ i ∈ s, SCGreen.classSum (i.1 + 1) i.2 (fun m w' => -Ygt P M m w' / Mb)
            (fun s w' => -(1 / 2 * condE (Ygt P M) (i.1 + 1) s w') / Mb) t w / 2 *
              (1 / s.card)) := by
        rw [Real.exp_sum]
        exact prod_congr rfl fun i _ => (Real.exp_mul _ _).symm
      rw [e, ← Real.exp_add]
      exact Real.exp_le_exp.2 (hpt t w)
    calc nomE (preMax (fun t w => Real.exp (A * cumSum P.bareLiveP (ballD P a) t w -
          C * sibR P (a + M) t w))) N
        ≤ nomE (fun t w => Real.exp K0 * preMax (fun t w => ∏ i ∈ s,
            Real.exp (SCGreen.classSum (i.1 + 1) i.2 (fun m w' => -Ygt P M m w' / Mb)
              (fun s w' => -(1 / 2 * condE (Ygt P M) (i.1 + 1) s w') / Mb) t w / 2) ^
                ((1 : ℝ) / s.card)) t w) N :=
          nomE_mono N fun w => preMax_le _ w fun m hm => (hprod m _).trans
            (mul_le_mul_of_nonneg_left (le_preMax (fun t w => ∏ i ∈ s,
              Real.exp (SCGreen.classSum (i.1 + 1) i.2 (fun m w' => -Ygt P M m w' / Mb)
                (fun s w' => -(1 / 2 * condE (Ygt P M) (i.1 + 1) s w') / Mb) t w / 2) ^
                  ((1 : ℝ) / s.card)) w m hm) (Real.exp_pos _).le)
      _ = Real.exp K0 * nomE (preMax (fun t w => ∏ i ∈ s,
            Real.exp (SCGreen.classSum (i.1 + 1) i.2 (fun m w' => -Ygt P M m w' / Mb)
              (fun s w' => -(1 / 2 * condE (Ygt P M) (i.1 + 1) s w') / Mb) t w / 2) ^
                ((1 : ℝ) / s.card))) N := by
          unfold nomE; rw [mul_sum]; exact sum_congr rfl fun w _ => by ring
      _ ≤ Real.exp K0 * 2 := mul_le_mul_of_nonneg_left hAM (Real.exp_pos _).le
      _ ≤ C := by linarith

/-- **[C34-GLUE]** under the name of the parallel proving plan (frozen `N.c34_glue`, signature
verbatim). -/
theorem c34_glue_proof {d : ℕ} (hd : 2 ≤ d) (H_dgt : DgtLeStmt d) (H_c35 : C35Stmt d)
    (H_class : ClassMaxStmt d) (H_amgm : AmgmStmt d) : C34Stmt d :=
  c34_glue hd H_dgt H_c35 H_class H_amgm

end NP
end SCClkSib
end CritFPTAS

#print axioms CritFPTAS.SCClkSib.NP.c34_glue
#print axioms CritFPTAS.SCClkSib.NP.c34_glue_proof
