import CritFPTAS.SCClkSibMajN_bad_ll_fin

/-!
# SIB-MAJ node `bad_ll` ([BAD-L]): proof

Frozen statement: `SCClkSibMajNodes.lean` (`N.bad_ll`), conclusion `BadLLStmt d`
(`SCClkSibMajDefs.lean` §5): the rest `L⁺ − L^{+,gg}` of the long–long majorant is in the two-norm
class. Source: pathpairs.tex, proof of Lemma `pairmajor`, "A failed test" (with "the remaining
case") and the last paragraph; design report `SIBMAJ-design.md` §4 "BAD-T/S/L".

Proof (helper files `SCClkSibMajN_bad_ll_*.lean`):
* `badll_Q_bounds` (`_arm`): `0 ≤ L⁺ − L^{+,gg} ≤ Σ (F₁^b K₂ + K₁ F₂^b)` over matched arm pairs.
* `badll_pair` (`_pair`): on one exterior and grid, the sum splits into the bounded remainder `q`
  (bounded scales and prefixes: a bounded walk from `i` to `i'`, `badll_R0s_walk`), the tails
  (two-case decay, `_reg`), the long prefixes (prefix moments), and the remaining case (AM–GM with
  (armbad)/(armmax) on the small side, `_r1`, and (C13) for the positive large-row majorant on the
  other, `badll_c13`, `_tj`), all against the test-failure cost `Φ` (`_phi`).
* Here: the grid-independent majorant `W* = sup_j 𝖳_{j+1}V'` (`badll_Wstar`), the two norms of
  `Φ` (ARM-COST, `badll_Phi_pot`, `badll_Phi_unifRem`) and of `W*` (`potLe_ball`, `costNorm_pot`),
  the cutoffs `θ`, `Q₁`, `Q₂`, `L` chosen in this order, and the bounded remainder through
  `sib_bounded_remainder` (`H_cyc`).

Reused: ARM-BAD/ARM-MAX/ARM-COST/SibCycle (hypotheses of the frozen statement), `rd_col_le`,
`rdAt_action`, `rd_time_kernel`, `rdn_lls_prefix_le`, `rdn_lls_Bt_eq`, `rdn_lls_j0`,
`sib_chainK_eq`, `sib_chainK_walk`, `sib_bounded_remainder`, `sib_extV_subset`,
`armGood_add_bad`, `c12_GT`, `c12_act_stmt`, `intW_sq_le`, `potLe_ball`, `costNorm_pot`,
`c12_approx_prod_mono`, `tlim_approx_le_of_potLe`, `s1_remSum_add`, `s1_remSum_smul`.
AI work, not human-reviewed.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace CritFPTAS
namespace SCClkSib
namespace SM
namespace N

open Finset SimpleGraph SCClkRows SCClkRows.NP

/-- [BAD-L] the long–long rest (small-row gain `C_J w^{-J}`, (C13) on the large side). -/
theorem bad_ll_proof {d : ℕ} (hd : 2 ≤ d) (H_bad : ArmBadStmt d) (H_max : ArmMaxStmt d)
    (H_cost : ArmCostStmt d) (H_cyc : SibCycleStmt d) : BadLLStmt d := by
  have hd1 : 1 ≤ d := by omega
  intro c hc
  obtain ⟨cb, D₁, hcb, C₁₀, hB⟩ := H_bad
  obtain ⟨cm, Cm, hcm, hCm, hM⟩ := H_max
  refine ⟨C₁₀, fun C₁ hC₁ => ?_⟩
  obtain ⟨D₀, hB⟩ := hB C₁ hC₁
  refine ⟨D₀, fun D hD => ?_⟩
  obtain ⟨D'₀, hB⟩ := hB D hD
  refine ⟨D'₀, fun D' hD' => ?_⟩
  obtain ⟨D₂, s₀, Cb, hs₀, hCb, hB⟩ := hB D' hD'
  obtain ⟨D₄, Cc, hCc, hcost⟩ := H_cost C₁ D D'
  refine ⟨min s₀ 1, lt_min hs₀ one_pos, fun δ hδ0 hδs => ?_⟩
  have hδs₀ : δ ≤ s₀ := hδs.trans (min_le_left _ _)
  have hδ1 : δ ≤ 1 := hδs.trans (min_le_right _ _)
  have hBδ := hB δ hδ0 hδs₀
  refine ⟨min (1 / 4) (1 / (2 * (((D₁ + (D₂ + (D₄ + 3)) + 1 : ℕ) : ℝ) + 1))), by positivity,
    fun α hα hαα₀ => ?_⟩
  have hα4 : α ≤ 1 / 4 := hαα₀.trans (min_le_left _ _)
  have hαD : α * (((D₁ + (D₂ + (D₄ + 3)) + 1 : ℕ) : ℝ) + 1) ≤ 1 / 2 := by
    have h := hαα₀.trans (min_le_right _ _)
    have hpos : (0 : ℝ) < 2 * (((D₁ + (D₂ + (D₄ + 3)) + 1 : ℕ) : ℝ) + 1) := by positivity
    rw [le_div_iff₀ hpos] at h; linarith
  obtain ⟨cI, CI, hcI, hCI, hI⟩ := SCClkRows.intW_sq_le hd
  have hCq : (0 : ℝ) ≤ 2 * rdCA d ^ 2 * CI := by positivity
  obtain ⟨CT, hCT, hT⟩ := SCClkRows.c12_GT hd hα (by linarith) hδ0 hδ1 hCq
  refine ⟨max (2 * (((D₂ + (D₄ + 3)) + 3 : ℕ) : ℝ) / α) (((D₂ + (D₄ + 3) : ℕ) : ℝ) + 2),
    fun J hJ => ?_⟩
  have hJ1 : (((D₂ + (D₄ + 3)) + 3 : ℕ) : ℝ) ≤ α * J / 2 := by
    have h := (le_max_left _ _).trans hJ
    rw [div_le_iff₀ hα] at h; linarith
  have hJ2 : (((D₂ + (D₄ + 3) : ℕ)) : ℝ) + 2 ≤ J := (le_max_right _ _).trans hJ
  intro A M' C11 CJ hOut
  obtain ⟨hA, hM', hC11, hCJ, hV, happ, hblk⟩ := hOut
  obtain ⟨Cb1, hCb1, hball⟩ := SCClkRows.NP.potLe_ball hd 1
  have hC13 : 0 ≤ C11 * (16 / c) := by positivity
  intro ε hε
  -- the cutoffs: `θ`, then `Q₁` and `Q₂`, then `L`
  set X := rdCR d ^ 2 * (C11 * (16 / c)) * (Cb1 * (CT * CJ)) with hX
  have hX0 : 0 ≤ X := by positivity
  set θ := X / ε + 1 with hθ
  have hθ0 : 0 < θ := by positivity
  set κ₂ := rdCR d ^ 2 / 2 * (C11 * (16 / c)) / θ with hκ₂
  have hκ₂0 : 0 ≤ κ₂ := by positivity
  have hκ₂ε : κ₂ * (Cb1 * (CT * CJ)) ≤ ε / 2 := by
    have h1 : X ≤ θ * ε := by rw [hθ, add_mul, div_mul_cancel₀ _ hε.ne']; linarith
    have e : κ₂ * (Cb1 * (CT * CJ)) = X / (2 * θ) := by rw [hκ₂, hX]; field_simp
    rw [e, div_le_iff₀ (by positivity)]; linarith only [h1]
  set A1 := badllA1 d Cb cb Cm cm c CJ J θ D₁ (D₂ + (D₄ + 3)) with hA1def
  have hA1 : 0 ≤ A1 := badllA1_nonneg d hCb hcb hCm hcm hc hθ0.le D₁ _
  have hζ : 0 ≤ badllZeta := tsum_nonneg fun n => by positivity
  set Kc := Cc * badllZeta with hKcdef
  have hKc : 0 ≤ Kc := mul_nonneg hCc hζ
  obtain ⟨Q₁, hQ₁⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (4 * (A1 * Kc + 1)) by positivity)
    (show (1 : ℝ) / 2 < 1 by norm_num)
  set Q₂ := Q₁ + ⌈2 * ((Q₁ : ℝ) + 1) / α⌉₊ with hQ₂
  have hQ : 2 * ((Q₁ : ℝ) + 1) ≤ α * ((Q₂ : ℝ) + 1) := by
    have h1 : 2 * ((Q₁ : ℝ) + 1) / α ≤ ⌈2 * ((Q₁ : ℝ) + 1) / α⌉₊ := Nat.le_ceil _
    have h2 : (⌈2 * ((Q₁ : ℝ) + 1) / α⌉₊ : ℝ) ≤ (Q₂ : ℝ) + 1 := by
      rw [hQ₂]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) Q₁]
    rw [div_le_iff₀ hα] at h1
    linarith only [h1, mul_le_mul_of_nonneg_right h2 hα.le]
  set Z := badllZ d Cb Cm D₁ (D₂ + (D₄ + 3)) Q₁ Q₂ with hZdef
  have hZ : 0 ≤ Z := badllZ_nonneg d hCb hCm D₁ _ Q₁ Q₂
  set L := ⌈4 * Z * Kc / ε⌉₊ + 1 with hLdef
  have hL1 : 1 ≤ L := by omega
  set κ := badllKappa d Cb cb Cm cm c CJ J θ D₁ (D₂ + (D₄ + 3)) Q₁ Q₂ L with hκdef
  have hκ0 : 0 ≤ κ := badllKappa_nonneg d hCb hcb hCm hcm hc hθ0.le D₁ _ Q₁ Q₂ L
  have hκε : κ * Kc ≤ ε / 2 := by
    rw [hκdef, badllKappa_eq]
    have h1 : A1 * ((1 : ℝ) / 2) ^ Q₁ * Kc ≤ ε / 4 := by
      have hq : ((1 : ℝ) / 2) ^ Q₁ * (4 * (A1 * Kc + 1)) ≤ ε := by
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (A1 * Kc + 1))).mp hQ₁
        linarith
      have h0 : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ Q₁ := by positivity
      linarith only [hq, h0]
    have h2 : Z / (L : ℝ) * Kc ≤ ε / 4 := by
      have hL' : (4 * Z * Kc / ε : ℝ) ≤ L := by
        have := Nat.le_ceil (4 * Z * Kc / ε)
        rw [hLdef]; push_cast; linarith
      have hLpos : (0 : ℝ) < L := by positivity
      rw [div_le_iff₀ hε] at hL'
      rw [div_mul_eq_mul_div, div_le_iff₀ hLpos]
      linarith only [hL']
    linarith only [h1, h2]
  set K := badllKb d Cb Cm D₁ (D₂ + (D₄ + 3)) Q₁ Q₂ with hKdef
  have hK : 0 ≤ K := badllKb_nonneg d hCb hCm D₁ _ Q₁ Q₂
  set Lw := 2 * L + 2 ^ (Q₁ + 1) + 2 ^ (Q₂ + 1) with hLw
  obtain ⟨cL, hcL, hrem⟩ := sib_bounded_remainder H_cyc Lw
  -- the instance bound
  have hinst : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (T : Finset V) (b : V → ℝ), SibAdm d T (rootsOf G T) b →
      (∀ x ∈ T, 0 < b x) → ∀ i i' : V, i ≠ i' → i' ∈ T → ∀ η : ℝ, 0 < η → ∃ j₀ : ℕ,
        ∀ j : ℕ, j₀ ≤ j →
        ∃ q, 0 ≤ q ∧ q ≤ K ∧ (q ≠ 0 → ∃ w : (restr G T).Walk i i', w.length ≤ Lw) ∧
          |sibMajL G T b α δ d A M' j i i' - sibMajLgg G T b α δ d A M' j C₁ D D' i i'| ≤
            q + κ * (badllPhi G T d C₁ D D' (D₄ + 3) i + badllPhi G T d C₁ D D' (D₄ + 3) i') +
              κ₂ * badllW G d α δ (2 * rdCA d ^ 2 * CI) A M' i' + η := by
    intro V _ _ G _ hdeg T b hadm hpos i i' hne hi' η hη
    have hb := hadm.1
    obtain ⟨j₁, hj₁⟩ := hBδ V G hdeg T b hadm hpos i
    obtain ⟨j₂, hj₂⟩ := hBδ V G hdeg T b hadm hpos i'
    obtain ⟨Cn, hCn⟩ := badll_c13 (T := T) hd SCClkRows.N.c12_act_stmt hcI hCI hI hc hM' hC11 hblk hα hδ0 hδ1
      hT hdeg hb i'
    obtain ⟨hV0, hVpot⟩ := hV V G hdeg
    obtain ⟨hW0, hWle, hWpot⟩ := badll_Wstar hα hδ0 hCq hV0 hVpot hCT (hT V G hdeg)
    set Cr := rdCR d ^ 2 / 2 * |Cn| / θ with hCr
    have hCr0 : 0 ≤ Cr := by positivity
    refine ⟨max (max j₁ j₂) (max ((Fintype.card V + 1) ^ ⌈1 / α⌉₊) ⌈Cr / η⌉₊), fun j hj => ?_⟩
    have hj1 : j₁ ≤ j := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hj
    have hj2 : j₂ ≤ j := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hj
    have hj3 : (Fintype.card V + 1) ^ ⌈1 / α⌉₊ ≤ j :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hj
    have hj4 : ⌈Cr / η⌉₊ ≤ j := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hj
    have hk0 : ∀ q, ¬ badllChi α δ j (Fintype.card V) 0 q := by
      rintro q ⟨m, hm, hcut⟩
      have h1 := rdn_lls_j0 hα hδ0 hδ1 (Fintype.card V + 1) j hj3
      have h2 := (badll_mem_blk.mp hm).1
      omega
    have hY : badllI2 G T b α δ d j
        (badllU G T b α δ d j (fun m w => IsLargeRow G d A M' (Nat.log 2 m) w) i') ≤
        C11 * (16 / c) * badllW G d α δ (2 * rdCA d ^ 2 * CI) A M' i' + Cn / ((j : ℝ) + 1) := by
      rw [badll_I2_eq]
      refine (hCn j).trans ?_
      have := mul_le_mul_of_nonneg_left (hWle j i') hC13
      linarith
    have hBi : ∀ x ∈ ({i, i'} : Finset V), ∀ k : ℕ, k ≤ j + 1 → ∀ σ : List (ℕ × ℕ),
        ShapeOK k σ → ∀ (s : ℕ) (keep : ℕ → V → Prop),
        ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
            ∑ z, ∑ m ∈ (range (Fintype.card V + 1)).filter (fun m => dyScale m = s),
              armBadOne G T b δ d j C₁ D D' (keep m) σ m r x z ≤
          armFac Cb D₁ σ * Real.exp (-(cb * SCClock.gridT (epsJ δ (j + 1)) k * s)) *
            ((armSz σ s : ℕ) : ℝ) ^ D₂ * armCost G T d C₁ D D' x (armSz σ s) := by
      intro x hx
      rw [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hj₁ j hj1
      · exact hj₂ j hj2
    obtain ⟨hQ0, q, hq0, hqK, hqW, hQle⟩ := badll_pair (A := A) (M' := M') (C₁ := C₁) (D := D)
      (D' := D') hd hdeg hb hδ0 hδ1 hα hα4 hCb hcb hCm hcm hc hCJ (by omega : 3 ≤ D₄ + 3) hθ0 hαD
      hJ1 hJ2 hBi
      (fun x k hk σ s r hr keep z => (hM V G hdeg T b hb δ hδ0.le hδ1 j k hk σ s r hr keep x z).1)
      (fun x k hk σ s r hr keep z hkeep =>
        (hM V G hdeg T b hb δ hδ0.le hδ1 j k hk σ s r hr keep x z).2 A M' CJ c J hCJ hc
          (fun κ y hκ k' hk' => by
            have := hblk V G hdeg κ y hκ k'
            rwa [if_neg hk'] at this) hkeep)
      hk0 hQ hL1 hY
    refine ⟨q, hq0, hqK, hqW, ?_⟩
    rw [abs_of_nonneg hQ0]
    refine hQle.trans ?_
    have hη' : rdCR d ^ 2 / 2 * (Cn / ((j : ℝ) + 1)) / θ ≤ η := by
      have hjpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have hc1 : Cr / η ≤ j := le_trans (Nat.le_ceil _) (by exact_mod_cast hj4)
      have hc2 : Cr ≤ η * ((j : ℝ) + 1) := by
        rw [div_le_iff₀ hη] at hc1; linarith only [hc1, hη]
      have hc3 : rdCR d ^ 2 / 2 * (Cn / ((j : ℝ) + 1)) / θ ≤ Cr / ((j : ℝ) + 1) := by
        have e1 : rdCR d ^ 2 / 2 * (Cn / ((j : ℝ) + 1)) / θ =
            (rdCR d ^ 2 / 2 * Cn / θ) / ((j : ℝ) + 1) := by ring
        rw [e1]
        refine div_le_div_of_nonneg_right ?_ hjpos.le
        rw [hCr]
        refine div_le_div_of_nonneg_right ?_ hθ0.le
        exact mul_le_mul_of_nonneg_left (le_abs_self Cn) (by positivity)
      refine hc3.trans ?_
      rw [div_le_iff₀ hjpos]; linarith only [hc2]
    have e : rdCR d ^ 2 / 2 * ((C11 * (16 / c) * badllW G d α δ (2 * rdCA d ^ 2 * CI) A M' i' +
        Cn / ((j : ℝ) + 1)) / θ) =
        κ₂ * badllW G d α δ (2 * rdCA d ^ 2 * CI) A M' i' +
          rdCR d ^ 2 / 2 * (Cn / ((j : ℝ) + 1)) / θ := by
      rw [hκ₂]; field_simp
    rw [e]
    linarith only [hη']
  refine ⟨0, max K 0 / cL, by positivity, ?_, ?_⟩
  · -- the single-pivot exterior, potential norm
    intro V _ _ G _ hdeg
    obtain ⟨hV0, hVpot⟩ := hV V G hdeg
    obtain ⟨hW0, hWle, hWpot⟩ := badll_Wstar hα hδ0 hCq hV0 hVpot hCT (hT V G hdeg)
    set W := badllW G d α δ (2 * rdCA d ^ 2 * CI) A M' with hWdef
    have hΦpot := badll_Phi_pot hd1 C₁ D D' D₄ hCc G hdeg (fun S hS => (hcost S hS).1 V G hdeg)
    have hWb := hball V G hdeg W hW0 (CT * CJ) hWpot
    refine ⟨fun v => κ * badllPhiV G d C₁ D D' (D₄ + 3) v + κ₂ * ballSum G W 1 v,
      fun v => ?_, fun x => ?_, ?_⟩
    · exact add_nonneg (mul_nonneg hκ0 (badll_PhiV_nonneg hd1 G hdeg C₁ D D' _ v))
        (mul_nonneg hκ₂0 (badll_ballSum_nonneg hW0 1 v))
    · have h1 := hΦpot x
      have h2 := hWb x
      have e : ∑ y, Walks.greenFn G d x y * (κ * badllPhiV G d C₁ D D' (D₄ + 3) y +
          κ₂ * ballSum G W 1 y) =
          κ * ∑ y, Walks.greenFn G d x y * badllPhiV G d C₁ D D' (D₄ + 3) y +
            κ₂ * ∑ y, Walks.greenFn G d x y * ballSum G W 1 y := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun y _ => by ring
      rw [e]
      have m1 := mul_le_mul_of_nonneg_left h1 hκ0
      have m2 := mul_le_mul_of_nonneg_left h2 hκ₂0
      have e2 : κ * (Cc * badllZeta) = κ * Kc := rfl
      linarith only [m1, m2, hκε, hκ₂ε, e2]
    · intro v b hadm hpos i i' hne hvi hvi' η hη
      have hi' : i' ∈ univ.erase v := mem_erase.mpr ⟨(G.ne_of_adj hvi').symm, mem_univ _⟩
      obtain ⟨j₀, hj₀⟩ := hinst V G hdeg (univ.erase v) b (badll_adm_single G hadm) hpos i i' hne
        hi' η hη
      refine ⟨j₀, fun j hj => ?_⟩
      obtain ⟨q, hq0, hqK, hqW, hbd⟩ := hj₀ j hj
      have hq := hrem V G v i i' hne hvi hvi' (univ.erase v) subset_rfl q K hqK hqW
      have hcyc := sib_cycleSum_le_ballSum G d 0 v
      have hΦ2 : badllPhi G (univ.erase v) d C₁ D D' (D₄ + 3) i +
          badllPhi G (univ.erase v) d C₁ D D' (D₄ + 3) i' ≤ badllPhiV G d C₁ D D' (D₄ + 3) v := by
        unfold badllPhiV
        exact badll_two_le_sum (s := univ.filter (G.Adj v))
          (f := fun x => badllPhi G (univ.erase v) d C₁ D D' (D₄ + 3) x)
          (fun x => badll_Phi_nonneg hd1 G hdeg _ C₁ D D' _ x) hne
          (mem_filter.mpr ⟨mem_univ _, hvi⟩) (mem_filter.mpr ⟨mem_univ _, hvi'⟩)
      have hW2 := badll_le_ballSum1 hW0 hvi'
      have hm1 := mul_le_mul_of_nonneg_left hΦ2 hκ0
      have hm2 := mul_le_mul_of_nonneg_left hW2 hκ₂0
      have hm3 := mul_le_mul_of_nonneg_left hcyc (show 0 ≤ max K 0 / cL by positivity)
      show _ ≤ max K 0 / cL * ballSum G (cycleSum G d) 0 v +
        (κ * badllPhiV G d C₁ D D' (D₄ + 3) v + κ₂ * ballSum G W 1 v) + η
      linarith only [hbd, hq, hm1, hm2, hm3]
  · -- the changing exterior, cost norm
    intro V _ _ P
    have hdeg : ∀ v, P.GS.degree v ≤ d + 1 := fun v => P.GS_degree_le v
    obtain ⟨hV0, hVpot⟩ := hV V P.GS hdeg
    obtain ⟨hW0, hWle, hWpot⟩ := badll_Wstar hα hδ0 hCq hV0 hVpot hCT (hT V P.GS hdeg)
    set W := badllW P.GS d α δ (2 * rdCA d ^ 2 * CI) A M' with hWdef
    have hΦu := badll_Phi_unifRem hd1 C₁ D D' D₄ hCc P (fun S hS => (hcost S hS).2 V P)
    have hWb := hball V P.GS hdeg W hW0 (CT * CJ) hWpot
    have hWu := SCClkRows.N.costNorm_pot hd P (ballSum P.GS W 1) (badll_ballSum_nonneg hW0 1) hWb
    have hcv0 : ∀ t (w : Word d t), 0 ≤ curVal P (ballSum P.GS W 1) t w := by
      intro t w; unfold curVal; split
      · exact badll_ballSum_nonneg hW0 1 _
      · exact le_rfl
    refine ⟨fun t w => κ * badllPhiCur P C₁ D D' (D₄ + 3) t w +
      κ₂ * curVal P (ballSum P.GS W 1) t w, fun t w => ?_, fun k t w => ?_, ?_⟩
    · exact add_nonneg (mul_nonneg hκ0 (badll_PhiCur_nonneg hd1 P C₁ D D' _ t w))
        (mul_nonneg hκ₂0 (hcv0 t w))
    · rw [s1_remSum_add, s1_remSum_smul, s1_remSum_smul]
      have m1 := mul_le_mul_of_nonneg_left (hΦu k t w) hκ0
      have m2 := mul_le_mul_of_nonneg_left (hWu k t w) hκ₂0
      have e2 : κ * (Cc * badllZeta) = κ * Kc := rfl
      linarith only [m1, m2, hκε, hκ₂ε, e2]
    · intro t w bs hbs b hadm hpos i hi i' hi' hne h1 h2 η hη
      obtain ⟨j₀, hj₀⟩ := hinst V P.GS hdeg _ b (badll_adm_cur P _ hadm) hpos i i' hne hi' η hη
      refine ⟨j₀, fun j hj => ?_⟩
      obtain ⟨q, hq0, hqK, hqW, hbd⟩ := hj₀ j hj
      have hq := hrem V P.GS bs.cur i i' hne h1 h2 _ (sib_extV_subset P w bs hbs) q K hqK hqW
      have hball0 : ballD P 0 t w = ballSum P.GS (cycleSum P.GS d) 0 bs.cur := by
        simp only [ballD, curVal, hbs]
      have hcyc := sib_cycleSum_le_ballSum P.GS d 0 bs.cur
      have hΦc : badllPhiCur P C₁ D D' (D₄ + 3) t w =
          ∑ x ∈ (extV P (SCGreen.barePath P w)).filter (P.GS.Adj bs.cur),
            badllPhi P.GS (extV P (SCGreen.barePath P w)) d C₁ D D' (D₄ + 3) x := by
        simp only [badllPhiCur, hbs]
      have hcv : curVal P (ballSum P.GS W 1) t w = ballSum P.GS W 1 bs.cur := by
        simp only [curVal, hbs]
      have hΦ2 := badll_two_le_sum (s := (extV P (SCGreen.barePath P w)).filter (P.GS.Adj bs.cur))
        (f := fun x => badllPhi P.GS (extV P (SCGreen.barePath P w)) d C₁ D D' (D₄ + 3) x)
        (fun x => badll_Phi_nonneg hd1 P.GS hdeg (extV P (SCGreen.barePath P w)) C₁ D D' (D₄ + 3) x)
        hne (mem_filter.mpr ⟨hi, h1⟩) (mem_filter.mpr ⟨hi', h2⟩)
      have hW2 := badll_le_ballSum1 hW0 h2
      have hm1 := mul_le_mul_of_nonneg_left hΦ2 hκ0
      have hm2 := mul_le_mul_of_nonneg_left hW2 hκ₂0
      have hm3 := mul_le_mul_of_nonneg_left hcyc (show 0 ≤ max K 0 / cL by positivity)
      show _ ≤ max K 0 / cL * ballD P 0 t w +
        (κ * badllPhiCur P C₁ D D' (D₄ + 3) t w + κ₂ * curVal P (ballSum P.GS W 1) t w) + η
      rw [hball0, hΦc, hcv]
      linarith only [hbd, hq, hm1, hm2, hm3]

end N
end SM
end SCClkSib
end CritFPTAS
