import CritFPTAS.SCLevelsN1518N_n12_ann_post
import CritFPTAS.SCLevelsN1518N_n11_d_decomp
import CritFPTAS.SCLevelsN1518N_n13_weight_sum
import CritFPTAS.SCLevelsN1518N_n15_low_bridge
import CritFPTAS.SCLevelsN1518N_n18_from_n13
import CritFPTAS.SCLevelsN1518N_n15_high_bridge
import CritFPTAS.SCProjFinal
import CritFPTAS.SCProjK6Bal

/-!
# SC-LEVELS F3a/F3b: target assembly (`SCLevelsN1518`, sorry-free, review round v1)

Design report `reports/LVN1518-design.md` (ID `lvn1518`). This file imports **no** skeleton: it uses the six
proved quick nodes (`N.*_proof` of `SCLevelsN1518N_*.lean`), the root theorems (`SCLevelsFinal`,
`SCN10Final`, `SCPositiveFinal`, `SCCutsPreFinal`, `SCProjFinal`, `Probe3LEVELSRecord`) and the sorry-free
non-root module `SCProjK6Bal.lean`. The five open nodes (3, 4, 5, 6, 8) enter as the single explicit
hypothesis `hO : OpenNodes d` (statements verbatim in `SCLevelsN1518Defs.lean`, LOCAL_WORKFLOW §4c);
once they are proved, `⟨N.n11_herbst_sep_proof hd, N.n11_piece_tour_proof, N.n11_tree_norm_proof hd,
N.n11_piece_tail_proof hd, N.n14_prob_proof hd⟩ : OpenNodes d` closes every target.

## Named hypotheses (`LOCAL_WORKFLOW.md` §2.6)
* `hO : OpenNodes d` (owner SC-LEVELS; OPEN) — every target below except §0.
* `hCA1 : CA1SlotRowsIface hd S` (owner CA-1; INTERFACE-PENDING) — `tgtRows_at_slot` only.

## Targets
* §0 `k3iface_nonroot`, `lvn15_nonroot`, `treeAt_exists`, `treeAt_C2tLV` (no hypotheses).
* `lv_n11`, `lv_n13`, `lv_n14`, `lv_n18` (`levels.md:147–263`), from `hO`.
* `perLevelN15_gen`, `perLevelN18_gen`, `slotBound_of_nodes : SlotBoundStmt …` (F3a + F3b at every
  directed problem), from `hO`.
* `repSpec4_at_slot` (`ConcreteD4.RepSpec4` at the named thresholds `deltaLV`, `N1LV`) and
  **`tgtRows_at_slot`** (`ConcreteCA1.TgtRows hd S`), from `hO` and `CA1SlotRowsIface`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Real

namespace CritFPTAS.SCLevelsN1518

open CritFPTAS.AH CritFPTAS.ReadoutAsm CritFPTAS.ConcreteD CritFPTAS.ConcreteD4
open CritFPTAS.ConcreteCA1 CritFPTAS.SCLevels

/-! ## 0. Upstream root + `SCProjK6Bal` discharges -/

theorem k3graph_root : K3GraphProp := by
  intro n hd L b hL hb V _ _ G _ u T0 stopped hS st R ω hω
  exact SC.Proj.k3_graph hd hL hb G u T0 stopped hS st R ω hω

theorem k3omit_root : K3COmitProp := by
  intro n L T isReg ov σu σ z hz b
  exact SC.Proj.k3C_omit L T isReg ov σu σ z hz b

theorem k6bal_nonroot : K6FirstBalProp := by
  intro n hd K α hα
  exact SC.Proj.N.k6_first_bal hd (SC.Proj.lemmaT hd) K α hα

/-- `K3Iface d` from root `SCLevels.lv_k3`, `SC.Proj.k3_graph/k3C_omit/lemmaT`, and `SCProjK6Bal`. -/
theorem k3iface_nonroot {d : ℕ} (hd : 2 ≤ d) : K3Iface d :=
  SCLevels.lv_k3 hd k3graph_root k3omit_root k6bal_nonroot

/-- `LVN15Stmt d` from root `SCLevels.lv_n15`, `SCCutsPre.{p4, cut_markov}`, and `SCProjK6Bal`. -/
theorem lvn15_nonroot {d : ℕ} (hd : 2 ≤ d) : LVN15Stmt d :=
  SCLevels.lv_n15 hd (SCCutsPre.p4 hd) (k3iface_nonroot hd) (SCCutsPre.cut_markov hd)

/-- Existence of the `(N8)` walk-length multiplier `C2t` with `TreeAt`. -/
theorem treeAt_exists {d : ℕ} (hd : 2 ≤ d) (K : ℕ) (ct C0 C1 : ℝ) (hct : 0 < ct) :
    ∃ C2t : ℕ, TreeAt d K C2t ct C0 C1 :=
  SCLevels.N.tree hd (k3iface_nonroot hd) (SCCutsPre.cut_markov hd) K ct C0 C1 hct

/-- **`TreeAt` at the named multiplier `C2tLV`** (review round P3: discharged here, not by CA-1). -/
theorem treeAt_C2tLV {d : ℕ} (hd : 2 ≤ d) (K : ℕ) (ct C0 C1 : ℝ) (hct : 0 < ct) :
    TreeAt d K (C2tLV d K ct C0 C1) ct C0 C1 :=
  C2tLV_spec (treeAt_exists hd K ct C0 C1 hct)

/-! ## 1. Elementary helpers for the assembly -/

/-- `x * exp(-c * l) ≤ b` for all sufficiently large `l` (`c > 0`, `b > 0`). -/
private theorem exists_exp_decay_le {x c b : ℝ} (hc : 0 < c) (hb : 0 < b) :
    ∃ r0 : ℕ, ∀ l : ℕ, r0 ≤ l → x * Real.exp (-c * l) ≤ b := by
  by_cases hx : x ≤ 0
  · refine ⟨0, fun l _ => le_trans ?_ hb.le⟩
    exact mul_nonpos_of_nonpos_of_nonneg hx (Real.exp_pos _).le
  · push Not at hx
    refine ⟨⌈Real.log (x / b) / c⌉₊, fun l hl => ?_⟩
    have hl' : Real.log (x / b) / c ≤ (l : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hl)
    have h1 : Real.log (x / b) ≤ c * (l : ℝ) := by
      rwa [div_le_iff₀ hc, mul_comm] at hl'
    have h2 : x / b ≤ Real.exp (c * l) := by
      calc x / b = Real.exp (Real.log (x / b)) := (Real.exp_log (div_pos hx hb)).symm
        _ ≤ Real.exp (c * l) := Real.exp_le_exp.2 h1
    have h3 : x ≤ b * Real.exp (c * l) := by
      have := (div_le_iff₀ hb).1 h2; linarith
    calc x * Real.exp (-c * l) ≤ (b * Real.exp (c * l)) * Real.exp (-c * l) :=
          mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ = b * (Real.exp (c * l) * Real.exp (-c * l)) := by ring
      _ = b * Real.exp (c * l + -c * l) := by rw [← Real.exp_add]
      _ = b := by simp

/-- `exp(-c * l) ≤ 1/2` for all sufficiently large `l` (`c > 0`). -/
private theorem exists_exp_le_half {c : ℝ} (hc : 0 < c) :
    ∃ r0 : ℕ, ∀ l : ℕ, r0 ≤ l → Real.exp (-c * l) ≤ 1 / 2 := by
  obtain ⟨r0, hr0⟩ := exists_exp_decay_le (x := 1) hc (by norm_num : (0 : ℝ) < 1 / 2)
  exact ⟨r0, fun l hl => by simpa using hr0 l hl⟩

/-- `b * l ≤ exp(c * l) / 2` for all sufficiently large `l` (`c > 0`, `b ≥ 0`). -/
private theorem exists_lin_le_half_exp {b c : ℝ} (hb : 0 ≤ b) (hc : 0 < c) :
    ∃ r0 : ℕ, ∀ l : ℕ, r0 ≤ l → b * (l : ℝ) ≤ Real.exp (c * l) / 2 := by
  -- `c * l ≤ exp(c * l / 2) * ...`: use `exp(c*l) = exp((c/2)*l) * exp((c/2)*l) ≥ ((c/2)*l) * exp((c/2)*l)`
  obtain ⟨r0, hr0⟩ := exists_exp_decay_le (x := 4 * b / c) (c := c / 2) (b := 1)
    (by positivity) one_pos
  refine ⟨r0, fun l hl => ?_⟩
  have h1 : 1 + (c / 2) * (l : ℝ) ≤ Real.exp ((c / 2) * l) := by
    have := Real.add_one_le_exp ((c / 2) * l); linarith
  have h2 : (c / 2) * (l : ℝ) ≤ Real.exp ((c / 2) * l) := by linarith
  have h3 := hr0 l hl
  have h4 : 4 * b / c ≤ Real.exp ((c / 2) * l) := by
    have hex : Real.exp (-(c / 2) * l) = (Real.exp ((c / 2) * l))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hex, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at h3
    exact h3
  have hprod : (4 * b / c) * ((c / 2) * (l : ℝ)) ≤ Real.exp ((c / 2) * l) * Real.exp ((c / 2) * l) :=
    mul_le_mul h4 h2 (by positivity) (Real.exp_pos _).le
  have hlhs : (4 * b / c) * ((c / 2) * (l : ℝ)) = 2 * (b * (l : ℝ)) := by field_simp; ring
  have hrhs : Real.exp ((c / 2) * l) * Real.exp ((c / 2) * l) = Real.exp (c * l) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hlhs, hrhs] at hprod
  linarith

/-- Sum of `exp(-R)` over any finite set of naturals is at most `2`. -/
private theorem sum_exp_neg_le_two (S : Finset ℕ) : ∑ R ∈ S, Real.exp (-(R : ℝ)) ≤ 2 := by
  by_cases hne : S.Nonempty
  · set M := S.sup id + 1
    have hsub : S ⊆ range M := fun R hR =>
      mem_range.2 (Nat.lt_succ_of_le (le_sup (f := id) hR))
    have hq0 : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
    have hq1 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      have := Real.add_one_le_exp (1 : ℝ); norm_num; linarith
    calc ∑ R ∈ S, Real.exp (-(R : ℝ))
        ≤ ∑ R ∈ range M, Real.exp (-(R : ℝ)) :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le
      _ = ∑ R ∈ range M, (Real.exp (-1)) ^ R :=
          sum_congr rfl fun R _ => by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ ∑ R ∈ range M, (1 / 2 : ℝ) ^ R :=
          sum_le_sum fun R _ => pow_le_pow_left₀ hq0 hq1 R
      _ ≤ 2 := by
          have := Probe3LEVELS.geom_partial_le (q := (1 / 2 : ℝ)) (by norm_num) (by norm_num) M
          norm_num at this; exact this
  · rw [not_nonempty_iff_eq_empty.1 hne, sum_empty]; norm_num

/-- Polynomial absorption `(1 + A * r) * (r + 1) ≤ Cp * exp(δ * r)` for all `r : ℕ`. -/
private theorem poly_absorb_quad {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ) :
    ∃ Cp : ℝ, 0 ≤ Cp ∧ ∀ r : ℕ, (1 + A * r) * (r + 1) ≤ Cp * Real.exp (δ * r) := by
  refine ⟨(1 + A) * (2 * Real.exp δ / δ ^ 2), by positivity, fun r => ?_⟩
  have h1 : 1 + A * (r : ℝ) ≤ (1 + A) * ((r : ℝ) + 1) := by
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg r; nlinarith
  have h2 : (1 + A * (r : ℝ)) * ((r : ℝ) + 1) ≤ (1 + A) * ((r : ℝ) + 1) ^ 2 := by
    have : 0 ≤ (r : ℝ) + 1 := by positivity
    nlinarith
  have hx : 0 ≤ δ * ((r : ℝ) + 1) := by positivity
  have h3 := Real.pow_div_factorial_le_exp (δ * ((r : ℝ) + 1)) hx 2
  have hfac : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num
  rw [hfac, mul_pow, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)] at h3
  have hex : Real.exp (δ * ((r : ℝ) + 1)) = Real.exp δ * Real.exp (δ * r) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hex] at h3
  have h4 : ((r : ℝ) + 1) ^ 2 ≤ (2 * Real.exp δ / δ ^ 2) * Real.exp (δ * r) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hδ)]
    linarith
  calc (1 + A * (r : ℝ)) * ((r : ℝ) + 1)
      ≤ (1 + A) * ((r : ℝ) + 1) ^ 2 := h2
    _ ≤ (1 + A) * ((2 * Real.exp δ / δ ^ 2) * Real.exp (δ * r)) :=
        mul_le_mul_of_nonneg_left h4 (by linarith)
    _ = (1 + A) * (2 * Real.exp δ / δ ^ 2) * Real.exp (δ * r) := by ring

/-! ## 2. Target `lv_n11` (`levels.md:147–192`) -/

/-- **Target `lv_n11`**: `(N11)` common exponential moment for large components and short cuts. -/
theorem lv_n11 {d : ℕ} (hd : 2 ≤ d) (hO : OpenNodes d) : LVN11Stmt d := by
  intro P C2t hP hTree
  have hLpos : 0 < Real.log d := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
  have hct1 : 1 / 4 ≤ P.ct := hP.1
  have hct2 : P.ct ≤ 1 / 2 := hP.2.1
  have hct0 : 0 < P.ct := by linarith
  have hC0 : 0 ≤ P.C0 := hP.2.2.1
  have hC1 : 1 ≤ P.C1 := hP.2.2.2.1
  refine ⟨P.ct * Real.log d / (64 * ((bN10 d : ℝ) + 1)), by positivity, ?_⟩
  intro B0 δ hB0 hδ hδmax
  set ε : ℝ := min (P.ct * Real.log d / 16) (δ / 4) with hεdef
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hε1 : ε ≤ P.ct * Real.log d / 16 := min_le_left _ _
  have hε2 : ε ≤ δ / 4 := min_le_right _ _
  obtain ⟨Ce, hCe, htr⟩ := hTree ε hε
  obtain ⟨rtail, Ctail, hrtail, hCtail, htail⟩ :=
    hO.2.2.2.1 hO.2.1 hO.2.2.1 P C2t hP hTree B0 δ hB0 hδ hδmax
      Ce hCe htr
  obtain ⟨Crow, Ccol, Cop, Cpc, hCrow, hCcol, hCop, hCpc, hnorm⟩ :=
    hO.2.2.1 P C2t hP Ce ε hCe hε
  obtain ⟨Cind, hCind, hind⟩ :=
    SCLevels.N.ind hd P.K C2t P.ct P.C0 P.C1 Ce hct0 hct2 hC0 hC1 hCe ε hε
  -- Large-`l` thresholds for `t ≤ 1/2` and `ε_α + λ_c t ∑ L ≤ a/4`
  obtain ⟨r1, hr1⟩ := exists_exp_le_half (c := 8 * δ) (by positivity)
  have hc1low : c1N9 d P.ct ε / 2 - δ > 0 := by
    unfold c1N9
    have hb1 : (1 : ℝ) ≤ (bN10 d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (bN10 d)]
    have hδle : δ ≤ P.ct * Real.log d / 64 := by
      refine hδmax.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  obtain ⟨r2, hr2⟩ := exists_exp_decay_le (x := Real.sqrt Cind) (c := c1N9 d P.ct ε / 2 - δ)
    (b := 1 / 8) hc1low (by norm_num)
  obtain ⟨r3, hr3⟩ := exists_exp_decay_le (x := lamc d * Crow) (c := (13 / 2) * δ)
    (b := 1 / 8) (by positivity) (by norm_num)
  set r0 := max (max rtail r1) (max r2 r3) with hr0def
  have hr01 : 1 ≤ r0 := le_trans hrtail (le_trans (le_max_left _ _) (le_max_left _ _))
  have hcN10 : 0 < cN10 d := cN10_pos hd
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set cs : ℝ := min (Real.log 2 / (512 * (Ccol + 1))) (1 / (4096 * cN10 d * (Cop + 1) ^ 2)) with hcsdef
  have hcs : 0 < cs := lt_min (by positivity) (by positivity)
  refine ⟨r0, cs, 48 * Ctail, hr01, hcs, by positivity, ?_⟩
  intro V _ _ G _ hdeg l hl Zc hZc Λ _ _ L hLok s hs0 hsle
  have hl1 : 1 ≤ l := le_trans hr01 hl
  have hl_tail : rtail ≤ l := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hl
  have hl_r1 : r1 ≤ l := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hl
  have hl_r2 : r2 ≤ l := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hl
  have hl_r3 : r3 ≤ l := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hl
  -- Extract `(N7)/(N8)` per label
  have hrep : ∀ α : Λ, ∃ (cz : V → (V → Bool) → ℝ) (ξ : (V → Bool) → ℝ),
      (∀ σ, 0 < SCCutsPre.muC G d σ →
        nestS G d (L.aPre α) (L.T₁ α) (L.T₂ α) σ =
          ∑ z, cz z σ * SCProb.hbRes (SCCutsPre.muC G d) z σ + ξ σ) ∧
      (∀ z σ, cz z (SCProb.flipAt σ z) = cz z σ) ∧
      (∀ z σ, 0 < SCCutsPre.muC G d σ →
        |cz z σ| ≤ Ce * Real.exp (ε * l) * lW G d (L.aPre α) (L.T₁ α) (L.T₂ α) (C2t * l) z) ∧
      (∀ σ, 0 < SCCutsPre.muC G d σ → |ξ σ| ≤ Ce * Real.exp (ε * l) * xiW d (L.T₁ α)) ∧
      (∀ z σ, 0 < SCCutsPre.muC G d σ → 0 < SCCutsPre.muC G d (SCProb.flipAt σ z) →
        |nestS G d (L.aPre α) (L.T₁ α) (L.T₂ α) σ -
            nestS G d (L.aPre α) (L.T₁ α) (L.T₂ α) (SCProb.flipAt σ z)| ≤
          Ce * Real.exp (ε * l) * qW d (L.aPre α) (L.T₁ α) (L.T₂ α) z) :=
    fun α => htr V G hdeg (L.aPre α) (L.T₁ α) (L.T₂ α) l hl1 (hLok.2.2.2.1 α)
  choose cz ξ hrepr homit hcz hξ hflip using hrep
  have hsgn : ∀ α : Λ, |L.sgn α| = 1 := fun α => by
    rcases hLok.1 α with h | h <;> simp [h]
  set a := Real.exp (-δ * l) with hadef
  set t := Real.exp (-8 * δ * l) with htdef
  set Lm : Λ → V → ℝ := fun α z =>
    Ce * Real.exp (ε * l) * lW G d (L.aPre α) (L.T₁ α) (L.T₂ α) (C2t * l) z with hLmdef
  set Bm : Λ → V → ℝ := fun α z =>
    Ce * Real.exp (ε * l) * qW d (L.aPre α) (L.T₁ α) (L.T₂ α) z with hBmdef
  set ML : ℝ := (Ccol + 1) * Real.exp (2 * ε * l) with hMLdef
  set MB : ℝ := (Cop + 1) * Real.exp (2 * ε * l) with hMBdef
  set bd : ℝ := Ctail * ∑ j ∈ range P.nList, ∑ R ∈ L.slabs, (L.slabCnt j R : ℝ) * Real.exp (-B0 * R)
    with hbddef
  have hbd0 : 0 ≤ bd := mul_nonneg hCtail (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity)
  obtain ⟨hrowL, _, hcolL, hopB, _, _⟩ := hnorm V G hdeg l hl1 Zc hZc L hLok
  obtain ⟨hD', hD''⟩ := htail V G hdeg l hl_tail Zc hZc L hLok
  have ht_half : t ≤ 1 / 2 := by
    have := hr1 l hl_r1
    rwa [show -(8 * δ) * (l : ℝ) = -8 * δ * l by ring] at this
  have hsmall : ∀ α : Λ, Ce * Real.exp (ε * l) * xiW d (L.T₁ α) + lamc d * t * ∑ z, Lm α z ≤ a / 4 := by
    intro α
    have hxi0 : 0 ≤ Ce * Real.exp (ε * l) * xiW d (L.T₁ α) :=
      mul_nonneg (mul_nonneg hCe (Real.exp_pos _).le) (xiW_nonneg _ _)
    have hi := hind V G hdeg (L.aPre α) (L.T₁ α) (L.T₂ α) l hl1 (hLok.2.2.2.1 α)
    have hsq : (Ce * Real.exp (ε * l) * xiW d (L.T₁ α)) ^ 2 ≤ Cind * Real.exp (-c1N9 d P.ct ε * l) := by
      have h1 : 0 ≤ ∑ z, Lm α z * Bm α z :=
        sum_nonneg fun z _ => mul_nonneg (mul_nonneg (by positivity) (lW_nonneg _ _ _ _ _ _ _))
          (mul_nonneg (by positivity) (qW_nonneg _ _ _ _ _))
      linarith
    have hxi : Ce * Real.exp (ε * l) * xiW d (L.T₁ α) ≤
        Real.sqrt Cind * Real.exp (-(c1N9 d P.ct ε / 2) * l) := by
      have hrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq hxi0, Real.sqrt_mul hCind] at hrt
      have hrexp : Real.sqrt (Real.exp (-c1N9 d P.ct ε * l)) =
          Real.exp (-(c1N9 d P.ct ε / 2) * l) := by
        rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
      rwa [hrexp] at hrt
    have hterm1 : Ce * Real.exp (ε * l) * xiW d (L.T₁ α) ≤ a / 8 := by
      have h2 := hr2 l hl_r2
      calc Ce * Real.exp (ε * l) * xiW d (L.T₁ α)
          ≤ Real.sqrt Cind * Real.exp (-(c1N9 d P.ct ε / 2) * l) := hxi
        _ = (Real.sqrt Cind * Real.exp (-(c1N9 d P.ct ε / 2 - δ) * l)) * a := by
            rw [hadef, mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ (1 / 8) * a := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ = a / 8 := by ring
    have hterm2 : lamc d * t * ∑ z, Lm α z ≤ a / 8 := by
      have h3 := hr3 l hl_r3
      have hLle := hrowL α
      have hlt0 : 0 ≤ lamc d * t := mul_nonneg (lamc_pos hd).le (Real.exp_pos _).le
      have hex : t * Real.exp (2 * ε * l) ≤ Real.exp (-(13 / 2 * δ) * l) * a := by
        rw [htdef, hadef, ← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.2
        have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
        nlinarith
      calc lamc d * t * ∑ z, Lm α z
          ≤ lamc d * t * (Crow * Real.exp (2 * ε * l)) := mul_le_mul_of_nonneg_left hLle hlt0
        _ = lamc d * Crow * (t * Real.exp (2 * ε * l)) := by ring
        _ ≤ lamc d * Crow * (Real.exp (-(13 / 2 * δ) * l) * a) :=
            mul_le_mul_of_nonneg_left hex (mul_nonneg (lamc_pos hd).le hCrow)
        _ = (lamc d * Crow * Real.exp (-(13 / 2 * δ) * l)) * a := by ring
        _ ≤ (1 / 8) * a := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
        _ = a / 8 := by ring
    linarith
  have hs1 : 32 * s ≤ Real.log 2 * a / (16 * ML) := by
    have hcs1 : cs ≤ Real.log 2 / (512 * (Ccol + 1)) := min_le_left _ _
    have hex : Real.exp (-(b1N11 d : ℝ) * δ * l) ≤ Real.exp (-(δ + 2 * ε) * l) := by
      apply Real.exp_le_exp.2
      have hb1 : (3 : ℝ) ≤ (b1N11 d : ℝ) := by unfold b1N11; exact_mod_cast (by omega : 3 ≤ 8 * bN10 d + 3)
      have hdl : 0 ≤ δ * (l : ℝ) := mul_nonneg hδ.le (Nat.cast_nonneg l)
      have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      nlinarith
    have h32 : 32 * s ≤ 32 * (cs * Real.exp (-(b1N11 d : ℝ) * δ * l)) := by linarith
    refine h32.trans ?_
    have hstep : 32 * (cs * Real.exp (-(b1N11 d : ℝ) * δ * l)) ≤
        32 * (Real.log 2 / (512 * (Ccol + 1)) * Real.exp (-(δ + 2 * ε) * l)) := by gcongr
    refine hstep.trans_eq ?_
    have hsplit : Real.exp (-(δ + 2 * ε) * l) = a * (Real.exp (2 * ε * l))⁻¹ := by
      rw [hadef, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    rw [hsplit, hMLdef]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hs2 : 32 * s ≤ a ^ 2 / (128 * cN10 d * t ^ (-(bN10 d : ℤ)) * MB ^ 2) := by
    have hcs2 : cs ≤ 1 / (4096 * cN10 d * (Cop + 1) ^ 2) := min_le_right _ _
    have hb1 : (b1N11 d : ℝ) = 8 * (bN10 d : ℝ) + 3 := by unfold b1N11; push_cast; ring
    have hex : Real.exp (-(b1N11 d : ℝ) * δ * l) ≤
        Real.exp (-(2 * δ + 8 * (bN10 d : ℝ) * δ + 4 * ε) * l) := by
      apply Real.exp_le_exp.2
      rw [hb1]
      have h1 : 2 * δ + 8 * (bN10 d : ℝ) * δ + 4 * ε ≤ (8 * (bN10 d : ℝ) + 3) * δ := by
        linarith [hε2]
      have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg l)
      linarith
    have htz : t ^ (-(bN10 d : ℤ)) = Real.exp (8 * (bN10 d : ℝ) * δ * l) := by
      have haux : ∀ B : ℕ, t ^ (-(B : ℤ)) = Real.exp (8 * (B : ℝ) * δ * l) := fun B => by
        rw [htdef, zpow_neg, zpow_natCast, ← Real.exp_nat_mul, ← Real.exp_neg]
        congr 1; ring
      exact haux (bN10 d)
    have ha2 : a ^ 2 = Real.exp (-2 * δ * l) := by
      rw [hadef, sq, ← Real.exp_add]; congr 1; ring
    have hMB2 : MB ^ 2 = (Cop + 1) ^ 2 * Real.exp (4 * ε * l) := by
      rw [hMBdef, mul_pow, sq (Real.exp _), ← Real.exp_add]; congr 2; ring
    have h32 : 32 * s ≤ 32 * (cs * Real.exp (-(b1N11 d : ℝ) * δ * l)) := by linarith
    refine h32.trans ?_
    have hstep : 32 * (cs * Real.exp (-(b1N11 d : ℝ) * δ * l)) ≤
        32 * (1 / (4096 * cN10 d * (Cop + 1) ^ 2) *
          Real.exp (-(2 * δ + 8 * (bN10 d : ℝ) * δ + 4 * ε) * l)) := by gcongr
    refine hstep.trans_eq ?_
    have hsplit : ∀ B : ℝ, Real.exp (-(2 * δ + 8 * B * δ + 4 * ε) * l) =
        Real.exp (-2 * δ * l) * (Real.exp (8 * B * δ * l))⁻¹ * (Real.exp (4 * ε * l))⁻¹ := fun B => by
      rw [← Real.exp_neg, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    rw [htz, ha2, hMB2, hsplit (bN10 d : ℝ)]
    have halg : ∀ X Y Z W : ℝ,
        32 * (1 / (4096 * X * Y ^ 2) * (Real.exp (-2 * δ * l) * Z⁻¹ * W⁻¹)) =
          Real.exp (-2 * δ * l) / (128 * X * Z * (Y ^ 2 * W)) := fun X Y Z W => by
      simp only [div_eq_mul_inv, mul_inv]; ring
    exact halg (cN10 d) (Cop + 1) (Real.exp (8 * (bN10 d : ℝ) * δ * l)) (Real.exp (4 * ε * l))
  have hsep := hO.1 (N.n12_ann_post_proof hd) N.n11_d_decomp_proof G hdeg
    (L.prox G P.K0 l) (L.mR P.c0 l) (fun _ _ h => L.mR_eq_of_prox G P.K0 l P.c0 h)
    a t MB ML bd (Real.exp_pos _) (Real.exp_pos _) ht_half (by positivity) (by positivity) hbd0
    (L.S G) (fun α σ => L.sgn α * ξ α σ) (fun α z σ => L.sgn α * cz α z σ) Lm Bm
    (fun α => Ce * Real.exp (ε * l) * xiW d (L.T₁ α))
    (fun α z => mul_nonneg (mul_nonneg hCe (Real.exp_pos _).le) (lW_nonneg _ _ _ _ _ _ _))
    (fun α z => mul_nonneg (mul_nonneg hCe (Real.exp_pos _).le) (qW_nonneg _ _ _ _ _))
    (fun α => mul_nonneg (mul_nonneg hCe (Real.exp_pos _).le) (xiW_nonneg _ _))
    (fun α σ hσ => by
      show L.sgn α * nestS G d (L.aPre α) (L.T₁ α) (L.T₂ α) σ = _
      rw [hrepr α σ hσ, mul_add, mul_sum]
      congr 1; exact sum_congr rfl fun z _ => by ring)
    (fun α z σ => by rw [homit α z σ])
    (fun α z σ hσ => by rw [abs_mul, hsgn, one_mul]; exact hcz α z σ hσ)
    (fun α σ hσ => by rw [abs_mul, hsgn, one_mul]; exact hξ α σ hσ)
    (fun α z σ h1 h2 => by
      show |L.sgn α * nestS G d (L.aPre α) (L.T₁ α) (L.T₂ α) σ -
          L.sgn α * nestS G d (L.aPre α) (L.T₁ α) (L.T₂ α) (SCProb.flipAt σ z)| ≤ _
      rw [← mul_sub, abs_mul, hsgn, one_mul]; exact hflip α z σ h1 h2)
    hsmall
    (fun y => (hopB y).trans (mul_le_mul_of_nonneg_right (by
      have h1 : Cop * Real.exp (2 * ε * l) ≤ MB := by
        rw [hMBdef]; exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_pos _).le
      exact pow_le_pow_left₀ (by positivity) h1 2) (sum_nonneg fun _ _ => sq_nonneg _)))
    (fun z => (hcolL z).trans (by
      rw [hMLdef]; exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_pos _).le))
    hD'' s hs0 hs1 hs2
  calc Real.log (∑ σ, SCCutsPre.muC G d σ *
          Real.exp (s * markCount (L.prox G P.K0 l) (L.mR P.c0 l) a (L.S G) σ))
      ≤ 16 * s * (∑ θ, bernLaw V (2 * t) θ *
          dFunc (L.prox G P.K0 l) (L.mR P.c0 l) (uPrime a Lm θ)) + 32 * s * bd := hsep
    _ ≤ 16 * s * bd + 32 * s * bd := by linarith [mul_le_mul_of_nonneg_left hD' (by positivity : (0 : ℝ) ≤ 16 * s)]
    _ = 48 * Ctail * s * ∑ j ∈ range P.nList, ∑ R ∈ L.slabs, (L.slabCnt j R : ℝ) * Real.exp (-B0 * R) := by
        rw [hbddef]; ring

/-! ## 3. Target `lv_n13` (`levels.md:203–207`) -/

/-- The total size of recorded components through depth `r` is bounded by the sum of `markCount`
over `l ∈ [N₁, r]`. -/
private theorem recSz_le_sum_markCount {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (P : LabGeom) (N1 r : ℕ) (δ : ℝ)
    (Λ : ℕ → Type) [∀ l, Fintype (Λ l)] [∀ l, DecidableEq (Λ l)]
    (Ls : ∀ l, LabLevel V d (Λ l)) (σ : V → Bool) :
    recSz (recSet G P N1 r δ Λ Ls σ) ≤
      ∑ l ∈ range (r + 1), if N1 ≤ l then
        markCount ((Ls l).prox G P.K0 l) ((Ls l).mR P.c0 l) (Real.exp (-δ * l)) ((Ls l).S G) σ
      else 0 := by
  classical
  -- Partition `recSet` by `S.1.1.val ∈ range (r + 1)`
  unfold recSz
  have hpart : ∑ S ∈ recSet G P N1 r δ Λ Ls σ, recItemSz S =
      ∑ l ∈ range (r + 1), ∑ S ∈ (recSet G P N1 r δ Λ Ls σ).filter (fun S => S.1.1.val = l),
        recItemSz S := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun S => S.1.1.val)
      (fun S _ => mem_range.2 S.1.1.isLt)]
  rw [hpart]
  refine sum_le_sum fun l hl => ?_
  by_cases hlN : N1 ≤ l
  · rw [if_pos hlN]
    set flt := (recSet G P N1 r δ Λ Ls σ).filter (fun S => S.1.1.val = l)
    set H := (Ls l).prox G P.K0 l
    set mR := (Ls l).mR P.c0 l
    set a := Real.exp (-δ * l)
    set mSet := markedSet a ((Ls l).S G) σ
    -- Map each `S ∈ flt` to the finset `C ⊆ Λ l` (since `S.1.1 = ⟨l, _⟩`)
    have hlt : l < r + 1 := mem_range.1 hl
    let proj : RecItem G d P N1 r Λ Ls → Finset (Λ l) := fun S =>
      if h : S.1.1.val = l then h ▸ S.1.2 else ∅
    have hcard_eq : ∀ S ∈ flt, (proj S).card = S.1.2.card := by
      intro S hS
      have hEq : S.1.1.val = l := (mem_filter.1 hS).2
      dsimp [proj]; rw [dif_pos hEq]
      cases hEq; rfl
    have hdisj : (flt : Set (RecItem G d P N1 r Λ Ls)).PairwiseDisjoint proj := by
      intro S₁ hS₁ S₂ hS₂ hne
      have h1 := mem_filter.1 hS₁
      have h2 := mem_filter.1 hS₂
      have hrec1 := (mem_filter.1 h1.1).2
      have hrec2 := (mem_filter.1 h2.1).2
      have heq1 : S₁.1.1.val = l := h1.2
      have heq2 : S₂.1.1.val = l := h2.2
      have hfinEq : S₁.1.1 = S₂.1.1 := Fin.ext (heq1.trans heq2.symm)
      -- distinct items at the same level `l` have distinct sets `C₁ ≠ C₂`
      have hproj_ne : proj S₁ ≠ proj S₂ := by
        intro hpeq
        apply hne
        apply Subtype.ext
        cases S₁ with
        | mk p₁ hp₁ =>
          cases S₂ with
          | mk p₂ hp₂ =>
            cases p₁ with
            | mk l₁ C₁ =>
              cases p₂ with
              | mk l₂ C₂ =>
                dsimp at heq1 heq2 hfinEq
                subst hfinEq
                dsimp [proj] at hpeq
                rw [dif_pos heq1, dif_pos heq1] at hpeq
                cases heq1
                simp at hpeq
                subst hpeq; rfl
      -- Both `proj S₁` and `proj S₂` are components of `mSet`
      have hcomp : ∀ S ∈ flt, ∃ α ∈ mSet, proj S = compOf H mSet α := by
        intro S hS
        have hS' := mem_filter.1 hS
        have hEq : S.1.1.val = l := hS'.2
        obtain ⟨α, hαS, hScomp⟩ := (mem_filter.1 hS'.1).2
        cases S with
        | mk p hp =>
          cases p with
          | mk l' C =>
            dsimp at hEq hαS hScomp
            cases hEq
            have hαm : α ∈ mSet := compOf_subset H mSet α (hScomp ▸ hαS)
            exact ⟨α, hαm, by simp [proj, hScomp, H, mSet, a]⟩
      obtain ⟨α₁, hα₁, hp₁⟩ := hcomp S₁ hS₁
      obtain ⟨α₂, hα₂, hp₂⟩ := hcomp S₂ hS₂
      show Disjoint (proj S₁) (proj S₂)
      rw [hp₁, hp₂] at hproj_ne ⊢
      exact (compOf_disjoint_or_eq hα₁ hα₂).resolve_left hproj_ne
    have hsub : flt.biUnion proj ⊆ univ.filter (fun α => isRetained H mR a ((Ls l).S G) α σ) := by
      intro β hβ
      rw [mem_biUnion] at hβ
      obtain ⟨S, hS, hβS⟩ := hβ
      have hS' := mem_filter.1 hS
      have hEq : S.1.1.val = l := hS'.2
      obtain ⟨α, hαS, hScomp⟩ := (mem_filter.1 hS'.1).2
      cases S with
      | mk p hp =>
        cases p with
        | mk l' C =>
          dsimp at hEq hαS hScomp hp
          cases hEq
          simp only [proj, ↓reduceDIte] at hβS
          have hαm : α ∈ mSet := compOf_subset H mSet α (hScomp ▸ hαS)
          have hβcomp : β ∈ compOf H mSet α := hScomp ▸ hβS
          have hβm : β ∈ mSet := compOf_subset H mSet α hβcomp
          rw [mem_filter]
          refine ⟨mem_univ _, (mem_filter.1 hβm).2, ?_⟩
          rw [compOf_eq_of_mem hαm hβcomp, ← hScomp]
          exact hp.2.2 β hβS
    have hsumcard : ∑ S ∈ flt, (S.1.2.card : ℝ) = ((flt.biUnion proj).card : ℝ) := by
      rw [Finset.card_biUnion hdisj, Nat.cast_sum]
      exact sum_congr rfl fun S hS => by exact_mod_cast (hcard_eq S hS).symm
    have hmc : markCount H mR a ((Ls l).S G) σ =
        ((univ.filter (fun α => isRetained H mR a ((Ls l).S G) α σ)).card : ℝ) := by
      unfold markCount
      have e : ∀ α, Probe3LEVELS.ind (isRetained H mR a ((Ls l).S G) α σ) =
          if isRetained H mR a ((Ls l).S G) α σ then (1 : ℝ) else 0 := fun α => by
        unfold Probe3LEVELS.ind; split_ifs <;> simp_all
      rw [sum_congr rfl fun α _ => e α, Finset.sum_boole]
    rw [hmc]
    calc ∑ S ∈ flt, recItemSz S = ∑ S ∈ flt, (S.1.2.card : ℝ) := rfl
      _ = ((flt.biUnion proj).card : ℝ) := hsumcard
      _ ≤ ((univ.filter (fun α => isRetained H mR a ((Ls l).S G) α σ)).card : ℝ) := by
          exact_mod_cast card_le_card hsub
  · rw [if_neg hlN]
    have hempty : (recSet G P N1 r δ Λ Ls σ).filter (fun S => S.1.1.val = l) = ∅ := by
      rw [filter_eq_empty_iff]
      intro S _ hEq
      exact hlN (hEq ▸ S.2.1)
    rw [hempty, sum_empty]

/-- **Target `lv_n13`**: `(N13)` record size plus Shannon entropy (`levels.md:203–207`), from
`lv_n11`, `N.n13_weight_sum`, and root `Probe3LEVELS.n13_hyp`. -/
theorem lv_n13 {d : ℕ} (hd : 2 ≤ d) (hO : OpenNodes d) : LVN13Stmt d := by
  classical
  intro P C2t hP hTree
  obtain ⟨δmax, hδmax, h11⟩ := lv_n11 hd hO P C2t hP hTree
  obtain ⟨A, CW, hA, hCW, hW⟩ := N.n13_weight_sum_proof hd hO.2.1 P C2t hP
  refine ⟨δmax, hδmax, fun δ hδ hδle => ?_⟩
  have hB0 : 0 < P.bcnt + 1 := by linarith [hP.2.2.2.2.2.2.2.2.2.2.2.1]
  obtain ⟨r0, cs, C11, hr0, hcs, hC11, h11'⟩ := h11 (P.bcnt + 1) δ hB0 hδ hδle
  obtain ⟨Cp, hCp, hpoly⟩ := poly_absorb_quad hA hδ
  set CQ : ℝ := C11 * (P.nList : ℝ) * (4 * P.Ccnt) with hCQdef
  have hCQ : 0 ≤ CQ := by
    have := hP.2.2.2.2.2.2.2.2.2.2.1
    positivity
  refine ⟨r0, CW + Cp * CQ + Cp / cs, hr0, by positivity, ?_⟩
  intro N1 hN1 V _ _ G _ hdeg Zc hZc Λ _ _ Ls hLs r hr ν hν hν1 hac
  have hN1_1 : 1 ≤ N1 := le_trans hr0 hN1
  have hμ0 := SCLevels.muC_nonneg G hd
  have hμ1 := SCLevels.muC_sum G hd
  let N_fn : ℕ → (V → Bool) → ℝ := fun l σ =>
    if N1 ≤ l then
      markCount ((Ls l).prox G P.K0 l) ((Ls l).mR P.c0 l) (Real.exp (-δ * l)) ((Ls l).S G) σ
    else 0
  let Ql : ℕ → ℝ := fun l =>
    if N1 ≤ l then
      C11 * ∑ j ∈ range P.nList, ∑ R ∈ (Ls l).slabs,
        ((Ls l).slabCnt j R : ℝ) * Real.exp (-(P.bcnt + 1) * R)
    else 0
  have hN11_l : ∀ l ∈ range (r + 1),
      Real.log (∑ σ, SCCutsPre.muC G d σ *
          Real.exp ((cs * Real.exp (-((b1N11 d : ℝ) * δ) * l)) * N_fn l σ)) ≤
        (cs * Real.exp (-((b1N11 d : ℝ) * δ) * l)) * Ql l := by
    intro l _
    dsimp [N_fn, Ql]
    by_cases hl : N1 ≤ l
    · simp only [if_pos hl]
      have h := h11' V G hdeg l (le_trans hN1 hl) Zc hZc (Ls l) (hLs l hl)
        (cs * Real.exp (-((b1N11 d : ℝ) * δ) * l)) (by positivity)
        (le_of_eq (by congr 1; ring))
      calc Real.log _ ≤ C11 * (cs * Real.exp (-((b1N11 d : ℝ) * δ) * l)) * _ := h
        _ = _ := by ring
    · simp only [if_neg hl]; simp [hμ1]
  have hQ_l : ∀ l ∈ range (r + 1), Ql l ≤ CQ * Zc := by
    intro l _
    dsimp [Ql]
    by_cases hl : N1 ≤ l
    · rw [if_pos hl]
      have hLok := hLs l hl
      have hcnt : ∀ j R, ((Ls l).slabCnt j R : ℝ) ≤ 2 * P.Ccnt * Real.exp (P.bcnt * R) * Zc := by
        intro j R
        have hsplit : (univ.filter (fun α : Λ l => (Ls l).lst α = j ∧ (Ls l).slab α = R)) =
            (univ.filter (fun α : Λ l => (Ls l).lst α = j ∧ (Ls l).slab α = R ∧ (Ls l).sh α = true)) ∪
            (univ.filter (fun α : Λ l => (Ls l).lst α = j ∧ (Ls l).slab α = R ∧ (Ls l).sh α = false)) := by
          ext α; simp only [mem_filter, mem_union, mem_univ, true_and]
          cases (Ls l).sh α <;> simp
        have hle : ((Ls l).slabCnt j R : ℝ) ≤
            ((univ.filter (fun α : Λ l => (Ls l).lst α = j ∧ (Ls l).slab α = R ∧ (Ls l).sh α = true)).card : ℝ) +
            ((univ.filter (fun α : Λ l => (Ls l).lst α = j ∧ (Ls l).slab α = R ∧ (Ls l).sh α = false)).card : ℝ) := by
          unfold LabLevel.slabCnt
          rw [hsplit]
          exact_mod_cast card_union_le _ _
        have h1 := hLok.2.2.2.2.2.2.2.2.2 j R true
        have h2 := hLok.2.2.2.2.2.2.2.2.2 j R false
        linarith
      have hinner : ∀ j, ∑ R ∈ (Ls l).slabs, ((Ls l).slabCnt j R : ℝ) * Real.exp (-(P.bcnt + 1) * R) ≤
          4 * P.Ccnt * Zc := by
        intro j
        calc ∑ R ∈ (Ls l).slabs, ((Ls l).slabCnt j R : ℝ) * Real.exp (-(P.bcnt + 1) * R)
            ≤ ∑ R ∈ (Ls l).slabs, (2 * P.Ccnt * Real.exp (P.bcnt * R) * Zc) *
                Real.exp (-(P.bcnt + 1) * R) :=
              sum_le_sum fun R _ => mul_le_mul_of_nonneg_right (hcnt j R) (Real.exp_pos _).le
          _ = 2 * P.Ccnt * Zc * ∑ R ∈ (Ls l).slabs, Real.exp (-(R : ℝ)) := by
              rw [mul_sum]
              refine sum_congr rfl fun R _ => ?_
              have : Real.exp (P.bcnt * R) * Real.exp (-(P.bcnt + 1) * R) = Real.exp (-(R : ℝ)) := by
                rw [← Real.exp_add]; congr 1; ring
              calc (2 * P.Ccnt * Real.exp (P.bcnt * R) * Zc) * Real.exp (-(P.bcnt + 1) * R)
                  = 2 * P.Ccnt * Zc * (Real.exp (P.bcnt * R) * Real.exp (-(P.bcnt + 1) * R)) := by ring
                _ = 2 * P.Ccnt * Zc * Real.exp (-(R : ℝ)) := by rw [this]
          _ ≤ 2 * P.Ccnt * Zc * 2 :=
              mul_le_mul_of_nonneg_left (sum_exp_neg_le_two _)
                (mul_nonneg (mul_nonneg (by norm_num) hP.2.2.2.2.2.2.2.2.2.2.1) (by linarith))
          _ = 4 * P.Ccnt * Zc := by ring
      calc C11 * ∑ j ∈ range P.nList, ∑ R ∈ (Ls l).slabs,
              ((Ls l).slabCnt j R : ℝ) * Real.exp (-(P.bcnt + 1) * R)
          ≤ C11 * ∑ _j ∈ range P.nList, (4 * P.Ccnt * Zc) :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => hinner j) hC11
        _ = CQ * Zc := by
            rw [sum_const, card_range, nsmul_eq_mul, hCQdef]; ring
    · rw [if_neg hl]; exact mul_nonneg hCQ (by linarith)
  have h13 := Probe3LEVELS.n13_hyp (SCCutsPre.muC G d) ν hμ0 hμ1 hν hν1 hac
    (recSet G P N1 r δ Λ Ls) recItemSz recLev r N_fn Ql
    hA hcs (by positivity) hδ.le hCQ hCW hCp (by linarith) (fun _ => Nat.cast_nonneg _)
    (fun σ => recSz_le_sum_markCount G P N1 r δ Λ Ls σ)
    (fun _ S _ => by unfold recLev; exact_mod_cast Nat.lt_succ_iff.1 S.1.1.isLt)
    hN11_l hQ_l (hW V G hdeg N1 r hN1_1 Zc hZc Λ Ls hLs) (hpoly r)
  have hexp : ((b1N11 d : ℝ) * δ + δ) * r = (b2N13 d : ℝ) * δ * r := by
    unfold b2N13; push_cast; ring
  rw [hexp] at h13
  exact h13

/-! ## 4. Target `lv_n14` (`levels.md:209–215`) -/

/-- **Target `lv_n14`**: `(N14)` expected count of unretained marks on deterministic candidate sets,
from `N.n14_prob` and root `Probe3LEVELS.n14_hyp`, `n14_rows_of_labels`. -/
theorem lv_n14 {d : ℕ} (hd : 2 ≤ d) (hO : OpenNodes d) : LVN14Stmt d := by
  classical
  intro P C2t hP hTree
  obtain ⟨δmax, hδmax, hprob⟩ := hO.2.2.2.2 hO.2.2.1 P C2t hP hTree
  refine ⟨δmax, hδmax, fun δ hδ hδle => ?_⟩
  obtain ⟨r0p, c14, hr0p, hc14, hP14⟩ := hprob δ hδ hδle
  refine ⟨c14, hc14, fun Ccand bcand m_lab hCcand hbcand hm_lab => ?_⟩
  obtain ⟨r0l, hr0l⟩ := exists_lin_le_half_exp hbcand hc14
  refine ⟨max r0p r0l, (P.nList : ℝ) * (m_lab : ℝ) * (2 * max 1 Ccand),
    le_trans hr0p (le_max_left _ _), by positivity, ?_⟩
  intro V _ _ G _ hdeg l hl Zc hZc Λ χ _ _ _ _ L lab hLok hmult ν hν hν1 hac I hI
  have hμ0 := SCLevels.muC_nonneg G hd
  have hμ1 := SCLevels.muC_sum G hd
  set U : Λ → (V → Bool) → Prop := fun α σ =>
    isUnretained (L.prox G P.K0 l) (L.mR P.c0 l) (Real.exp (-δ * l)) (L.S G) α σ
  -- Partition `I` by list `j ∈ range P.nList`
  have hpart : ∀ σ, ∑ x ∈ I, Probe3LEVELS.ind (U (lab x) σ) =
      ∑ j ∈ range P.nList, ∑ x ∈ I.filter (fun x => L.lst (lab x) = j),
        Probe3LEVELS.ind (U (lab x) σ) := by
    intro σ
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x => L.lst (lab x))
      (fun x _ => mem_range.2 (hLok.2.1 (lab x)))]
  have hswap : ∑ σ, ν σ * ∑ x ∈ I, Probe3LEVELS.ind (U (lab x) σ) =
      ∑ j ∈ range P.nList, ∑ σ, ν σ *
        ∑ x ∈ I.filter (fun x => L.lst (lab x) = j), Probe3LEVELS.ind (U (lab x) σ) := by
    simp_rw [hpart, mul_sum]; rw [sum_comm]
  rw [hswap]
  have hlist : ∀ j ∈ range P.nList,
      ∑ σ, ν σ * ∑ x ∈ I.filter (fun x => L.lst (lab x) = j), Probe3LEVELS.ind (U (lab x) σ) ≤
        (m_lab : ℝ) * (2 * max 1 Ccand) * Real.exp (-c14 * l) *
          (Zc + SCProb.kl ν (SCCutsPre.muC G d)) := by
    intro j _
    set Ij := I.filter (fun x => L.lst (lab x) = j)
    have hlab : ∑ σ, ν σ * ∑ x ∈ Ij, Probe3LEVELS.ind (U (lab x) σ) ≤
        (m_lab : ℝ) * ∑ σ, ν σ * ∑ α ∈ Ij.image lab, Probe3LEVELS.ind (U α σ) :=
      Probe3LEVELS.n14_rows_of_labels ν hν Ij lab U fun α => by
        exact_mod_cast le_trans (card_le_card (filter_subset_filter _ (subset_univ _))) (hmult α)
    have hcard : ((Ij.image lab).card : ℝ) ≤ Ccand * Real.exp (bcand * l) * Zc := by
      have h1 : (Ij.image lab).card ≤ I.card :=
        le_trans card_image_le (card_le_card (filter_subset _ _))
      exact le_trans (by exact_mod_cast h1) hI
    have hn14 := Probe3LEVELS.n14_hyp (SCCutsPre.muC G d) ν hμ0 hμ1 hν hν1 hac
      (Ij.image lab) U l hCcand (by linarith) hcard (hr0l l (le_trans (le_max_right _ _) hl))
      (fun J hJ => hP14 V G hdeg l (le_trans (le_max_left _ _) hl) Zc hZc L hLok j J fun α hα => by
        obtain ⟨x, hx, rfl⟩ := mem_image.1 (mem_powerset.1 hJ hα)
        exact (mem_filter.1 hx).2)
    calc ∑ σ, ν σ * ∑ x ∈ Ij, Probe3LEVELS.ind (U (lab x) σ)
        ≤ (m_lab : ℝ) * ∑ σ, ν σ * ∑ α ∈ Ij.image lab, Probe3LEVELS.ind (U α σ) := hlab
      _ ≤ (m_lab : ℝ) * ((2 * max 1 Ccand) * Real.exp (-c14 * l) *
            (Zc + SCProb.kl ν (SCCutsPre.muC G d))) :=
          mul_le_mul_of_nonneg_left hn14 (Nat.cast_nonneg _)
      _ = _ := by ring
  calc ∑ j ∈ range P.nList, ∑ σ, ν σ *
          ∑ x ∈ I.filter (fun x => L.lst (lab x) = j), Probe3LEVELS.ind (U (lab x) σ)
      ≤ ∑ _j ∈ range P.nList, (m_lab : ℝ) * (2 * max 1 Ccand) * Real.exp (-c14 * l) *
          (Zc + SCProb.kl ν (SCCutsPre.muC G d)) := sum_le_sum hlist
    _ = (P.nList : ℝ) * (m_lab : ℝ) * (2 * max 1 Ccand) * Real.exp (-c14 * l) *
          (Zc + SCProb.kl ν (SCCutsPre.muC G d)) := by
        rw [sum_const, card_range, nsmul_eq_mul]; ring

/-! ## 5. Target `lv_n18` (`levels.md:259–263`) -/

/-- **Target `lv_n18`**: the probabilistic `(N18)` bound at general `(G, v, t, rp)`. -/
theorem lv_n18 {d : ℕ} (hd : 2 ≤ d) (hO : OpenNodes d) : LVN18Stmt d :=
  N.n18_from_n13_proof hd (lv_n13 hd hO)

/-! ## 6. F3a (`PerLevelN15`) and F3b (`PerLevelN18`) at a general CA-1 slot `S`, in `RepSpec4` form -/

/-- Monotonicity of `PerLevelN15` in the prefactor `C15`. -/
theorem perLevelN15_mono_C {V : Type} [Fintype V] [DecidableEq V] {d t co nR : ℕ} (hd : 2 ≤ d)
    {P : DirectedProblem V d} {C C' κ : ℝ} (hCC' : C ≤ C') {w : Word d t}
    {rp : RowRep V d t co nR} {Cm Cp : ℕ} (h : PerLevelN15 (P := P) C κ w rp Cm Cp) :
    PerLevelN15 (P := P) C' κ w rp Cm Cp := by
  intro ν hν hν1 hac m₁ o₁ r
  have h1 := h ν hν hν1 hac m₁ o₁ r
  have hZ : 0 ≤ zN5 P.GS d (bbList (bbOf P w) t) :=
    le_trans zero_le_one (SCLevels.zN5_ge_one P.GS hd P.GS_degree_le _)
  have hK : 0 ≤ SCProb.kl ν (SCCutsPre.muC P.GS d) :=
    SCProb.kl_nonneg_of_le ν _ hν (SCLevels.muC_nonneg P.GS hd) hac
      (by rw [SCLevels.muC_sum P.GS hd, hν1])
  refine h1.trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hCC' (Real.exp_pos _).le) (add_nonneg hZ hK)

/-- Monotonicity of `PerLevelN18` in `C` (`0 ≤ C ≤ C'`). -/
theorem perLevelN18_mono_C {V : Type} [Fintype V] [DecidableEq V] {d t co nR : ℕ} (hd : 2 ≤ d)
    {P : DirectedProblem V d} {C C' : ℝ} (hC : 0 ≤ C) (hCC' : C ≤ C') {w : Word d t}
    {rp : RowRep V d t co nR} (h : PerLevelN18 P C w rp) :
    PerLevelN18 P C' w rp := by
  intro ν hν hν1 hac m₁ o₁ r
  have h1 := h ν hν hν1 hac m₁ o₁ r
  have hZ : 0 ≤ zN5 P.GS d (bbList (bbOf P w) t) :=
    le_trans zero_le_one (SCLevels.zN5_ge_one P.GS hd P.GS_degree_le _)
  have hK : 0 ≤ SCProb.kl ν (SCCutsPre.muC P.GS d) :=
    SCProb.kl_nonneg_of_le ν _ hν (SCLevels.muC_nonneg P.GS hd) hac
      (by rw [SCLevels.muC_sum P.GS hd, hν1])
  refine h1.trans ?_
  have hex : Real.exp (C * r) ≤ Real.exp (C' * r) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hCC' (Nat.cast_nonneg r))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hCC' hex (Real.exp_pos _).le (le_trans hC hCC')) (add_nonneg hZ hK)

/-- **F3a (`PerLevelN15`) at every directed problem** (all `r : ℕ`; high levels from node 11, low levels
from node 9), from `hO`. -/
theorem perLevelN15_gen {d : ℕ} (hd : 2 ≤ d) (hO : OpenNodes d)
    (rc : RowCst) (P : LabGeom) (C2t m_lab : ℕ)
    (hCmCp : CmCpOK d rc) (hmult : 0 ≤ rc.mult) (hm_lab : 1 ≤ m_lab)
    (hP : P.Ok C2t) (hTree : TreeAt d P.K C2t P.ct P.C0 P.C1) :
    ∃ δmax : ℝ, 0 < δmax ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ δmax →
      ∃ N1min : ℕ, 1 ≤ N1min ∧
      ∀ N1 : ℕ, N1min ≤ N1 →
        ∃ (C15 κ : ℝ), 0 < C15 ∧ 0 < κ ∧
        ∀ {V : Type} [Fintype V] [DecidableEq V] (Pd : DirectedProblem V d) {t : ℕ} (w : Word d t),
          (Pd.bareRun w).isSome → ∀ rp : RowRep V d t rc.co rc.nR, RepOK (P := Pd) rc w rp →
          RowRecAt Pd.GS d t (bbOf Pd w) rc P C2t m_lab N1 δ rp →
          PerLevelN15 (P := Pd) C15 κ w rp rc.Cm rc.Cp := by
  have hCm3 : 3 ≤ rc.Cm := hCmCp.1
  have hCp3 : 3 ≤ rc.Cp := hCmCp.2.1
  obtain ⟨δmax, hδmax, hhi⟩ :=
    N.n15_high_bridge_proof hd (lvn15_nonroot hd) (lv_n13 hd hO) (lv_n14 hd hO)
      rc P C2t m_lab hCmCp hmult hm_lab hP hTree
  refine ⟨δmax, hδmax, fun δ hδ hδle => ?_⟩
  obtain ⟨N1min, Chi, κ, hN1min, hChi, hκ, hhi'⟩ := hhi δ hδ hδle
  refine ⟨N1min, hN1min, fun N1 hN1 => ?_⟩
  obtain ⟨Clow, hClow, hlow⟩ :=
    N.n15_low_bridge_proof hd (SCLevels.lv_n5 hd (SCCutsPre.p4 hd)) rc N1 κ
      (by omega) (by omega) hmult hκ.le
  refine ⟨max Chi Clow, κ, lt_of_lt_of_le hChi (le_max_left _ _), hκ, ?_⟩
  intro V _ _ Pd t w hw rp hok hrec ν hν hν1 hac m₁ o₁ r
  have hbb := bbOf_isBackbone Pd w hw
  have hZ : 0 ≤ zN5 Pd.GS d (bbList (bbOf Pd w) t) :=
    le_trans zero_le_one (SCLevels.zN5_ge_one Pd.GS hd Pd.GS_degree_le _)
  have hK : 0 ≤ SCProb.kl ν (SCCutsPre.muC Pd.GS d) :=
    SCProb.kl_nonneg_of_le ν _ hν (SCLevels.muC_nonneg Pd.GS hd) hac
      (by rw [SCLevels.muC_sum Pd.GS hd, hν1])
  by_cases hr : N1 ≤ r
  · have h := hhi' N1 hN1 V Pd.GS Pd.GS_degree_le (bbOf Pd w) t hbb rp
      hok.1 hok.2.2.1 hrec ν hν hν1 hac m₁ o₁ r hr
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left Chi Clow) (Real.exp_pos _).le) (add_nonneg hZ hK))
  · have hr' : r < N1 := Nat.lt_of_not_ge hr
    obtain ⟨Λ, _, _, Ls, lab, _, hLow, _, _, _, _⟩ := hrec m₁ o₁
    have h := hlow V Pd.GS Pd.GS_degree_le (bbOf Pd w) t hbb rp
      (fun i hi => (hok.1 i hi).pos_le) hok.2.2.1 m₁ o₁ r hr'
      (fun i hi σ hR => hLow i hi σ r hr' hR) ν hν hν1 hac
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right Chi Clow) (Real.exp_pos _).le) (add_nonneg hZ hK))

/-- **F3b (`PerLevelN18`) at every directed problem** (all `r : ℕ`), from `hO`. -/
theorem perLevelN18_gen {d : ℕ} (hd : 2 ≤ d) (hO : OpenNodes d)
    (rc : RowCst) (P : LabGeom) (C2t m_lab : ℕ)
    (hm_lab : 1 ≤ m_lab) (hP : P.Ok C2t) (hTree : TreeAt d P.K C2t P.ct P.C0 P.C1) :
    ∃ δmax : ℝ, 0 < δmax ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ δmax →
      ∃ (N1min : ℕ) (C18 : ℝ), 1 ≤ N1min ∧ 0 < C18 ∧
      ∀ N1 : ℕ, N1min ≤ N1 →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (Pd : DirectedProblem V d) {t : ℕ} (w : Word d t),
          (Pd.bareRun w).isSome → ∀ rp : RowRep V d t rc.co rc.nR,
          RowRecAt Pd.GS d t (bbOf Pd w) rc P C2t m_lab N1 δ rp →
          PerLevelN18 Pd C18 w rp := by
  obtain ⟨δmax, hδmax, h18⟩ := lv_n18 hd hO rc P C2t m_lab hm_lab hP hTree
  refine ⟨δmax, hδmax, fun δ hδ hδle => ?_⟩
  obtain ⟨r0, C18, hr0, hC18, h18'⟩ := h18 δ hδ hδle
  refine ⟨r0, C18, hr0, hC18, fun N1 hN1 V _ _ Pd t w hw rp hRec => ?_⟩
  exact h18' N1 hN1 V Pd.GS Pd.GS_degree_le (bbOf Pd w) t (bbOf_isBackbone Pd w hw) rp hRec

/-- **`SlotBoundStmt` from the nodes**: F3a and F3b at one shared positive prefactor and rate. -/
theorem slotBound_of_nodes {d : ℕ} (hd : 2 ≤ d) (hO : OpenNodes d)
    (rc : RowCst) (P : LabGeom) (C2t m_lab : ℕ)
    (hCmCp : CmCpOK d rc) (hmult : 0 ≤ rc.mult) (hm_lab : 1 ≤ m_lab)
    (hP : P.Ok C2t) (hTree : TreeAt d P.K C2t P.ct P.C0 P.C1) :
    SlotBoundStmt d rc P C2t m_lab := by
  obtain ⟨δ1, hδ1, h15⟩ := perLevelN15_gen hd hO rc P C2t m_lab hCmCp hmult hm_lab hP hTree
  obtain ⟨δ2, hδ2, h18⟩ := perLevelN18_gen hd hO rc P C2t m_lab hm_lab hP hTree
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun δ hδ hδle => ?_⟩
  obtain ⟨N1a, hN1a, h15'⟩ := h15 δ hδ (le_trans hδle (min_le_left _ _))
  obtain ⟨N1b, C18, hN1b, hC18, h18'⟩ := h18 δ hδ (le_trans hδle (min_le_right _ _))
  refine ⟨max N1a N1b, le_trans hN1a (le_max_left _ _), fun N1 hN1 => ?_⟩
  obtain ⟨C15, κ, hC15, hκ, h15''⟩ := h15' N1 (le_trans (le_max_left _ _) hN1)
  refine ⟨max C15 C18, κ, lt_of_lt_of_le hC15 (le_max_left _ _), hκ, ?_⟩
  intro V _ _ Pd t w hw rp hOK hRec
  exact ⟨perLevelN15_mono_C hd (le_max_left C15 C18) (h15'' Pd w hw rp hOK hRec),
    perLevelN18_mono_C hd hC18.le (le_max_right C15 C18)
      (h18' N1 (le_trans (le_max_right _ _) hN1) Pd w hw rp hRec)⟩

/-- **Exact `RepSpec4` assembly at the named thresholds** (review round P2): at one `(δ, N₁)` with
`0 < δ ≤ deltaLV` and `N1LV δ ≤ N₁`, rows with `RepOK4`, `EnvDom4` and `RowRecAt` at `(N₁, δ)` satisfy
`ConcreteD4.RepSpec4` verbatim at `{ rc₀ with C15, κ }`. -/
theorem repSpec4_at_slot {d m : ℕ} {Qd : Quadrature d m} (hd : 2 ≤ d) (hO : OpenNodes d)
    (rc₀ : RowCst) (P : LabGeom) (m_lab : ℕ)
    (hCmCp : CmCpOK d rc₀) (hmult : 0 ≤ rc₀.mult) (hm_lab : 1 ≤ m_lab)
    (hP : P.Ok (C2tLV d P.K P.ct P.C0 P.C1))
    {δ : ℝ} (hδ : 0 < δ) (hδle : δ ≤ deltaLV d rc₀ P m_lab)
    {N1 : ℕ} (hN1 : N1LV d rc₀ P m_lab δ ≤ N1) :
    ∃ (C1518 κ : ℝ), 0 < C1518 ∧ 0 < κ ∧
      ∀ (S : Slot d m) (p : Par) (x : Instc d)
        (rep : Word d x.t → StopsDat ((famA (Qd := Qd) hd S).instA p x).K
            ((famA (Qd := Qd) hd S).instA p x).X.toV2 →
            AtomA ((famA (Qd := Qd) hd S).instA p x) → RowRep x.V d x.t rc₀.co rc₀.nR),
        (∀ w, (x.P.bareRun w).isSome → ∀ dat a, RepOK4 (P := x.P) rc₀ w (rep w dat a)) →
        EnvDom4 ((famA (Qd := Qd) hd S).instA p x) rc₀.Cm rc₀.Cp rep →
        (∀ w, (x.P.bareRun w).isSome → ∀ dat a,
          RowRecAt x.P.GS d x.t (bbOf x.P w) rc₀ P (C2tLV d P.K P.ct P.C0 P.C1) m_lab N1 δ
            (rep w dat a)) →
        RepSpec4 (famA (Qd := Qd) hd S) { rc₀ with C15 := C1518, κ := κ } p x rep := by
  have hTree := treeAt_C2tLV hd P.K P.ct P.C0 P.C1 (by linarith [hP.1])
  have hSB := slotBound_of_nodes hd hO rc₀ P _ m_lab hCmCp hmult hm_lab hP hTree
  obtain ⟨C, κ, hC, hκ, hgen⟩ := thr_spec hSB hδ hδle hN1
  refine ⟨C, κ, hC, hκ, fun S p x rep hOK4 hEnv hRec => ?_⟩
  exact ⟨hOK4,
    fun w hw dat a => (hgen x.P w hw (rep w dat a) (hOK4 w hw dat a).1 (hRec w hw dat a)).1,
    fun w hw dat a => (hgen x.P w hw (rep w dat a) (hOK4 w hw dat a).1 (hRec w hw dat a)).2, hEnv⟩

/-- **`ConcreteCA1.TgtRows` discharge** (`RowsIface4 (famA hd S) 1` verbatim) at any CA-1 slot `S`
satisfying `CA1SlotRowsIface`, from the open nodes `hO`. -/
theorem tgtRows_at_slot {d m : ℕ} {Qd : Quadrature d m} (hd : 2 ≤ d) (hO : OpenNodes d) (S : Slot d m)
    (hCA1 : CA1SlotRowsIface (Qd := Qd) hd S) :
    TgtRows (Qd := Qd) hd S := by
  obtain ⟨rc₀, P, m_lab, δ, N1, hCmCp, hZ3, hmult, hco, hm_lab, hP, hδ, hδle, hN1, hrows⟩ := hCA1
  obtain ⟨C, κ, hC, hκ, hspec⟩ :=
    repSpec4_at_slot (Qd := Qd) hd hO rc₀ P m_lab hCmCp hmult hm_lab hP hδ hδle hN1
  refine ⟨{ rc₀ with C15 := C, κ := κ }, hCmCp.1, hCmCp.2.1, hZ3, hmult, hC, hκ, hco, ?_⟩
  intro p x hx
  obtain ⟨rep, hOK4, hEnv, hRec⟩ := hrows p x hx
  exact ⟨rep, hspec S p x rep hOK4 hEnv hRec⟩

end CritFPTAS.SCLevelsN1518
