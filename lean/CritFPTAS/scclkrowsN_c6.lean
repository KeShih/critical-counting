import CritFPTAS.SCClkRowsDefsStmt
import CritFPTAS.WalksPaths
import CritFPTAS.sngreenFinal
import CritFPTAS.CycleSumBound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# scclkrows node `c6` ((C6), exterior.tex Lemma `detrows`): proof (sorry-free)

Frozen statement: `SCClkRowsNodes.lean` v1, line 362 (`N.c6`), signature copied verbatim from
`frozen/scclkrows/plan/PlanSigs.lean` (node-file convention, design report §11.2), with the
`may_assume` hypotheses `H_c7 : C7Stmt d`, `H_c8 : C8Stmt d`, `H_gPs_le : GPsStmt d`,
`H_qs_bddAbove : QsBddStmt d` appended. `hA` and `H_qs_bddAbove` are not needed (kept for the
frozen signature and the generated assembly): the argument works for every real `A`, and the
suprema `q_s` are bounded directly (`c6_qs_le_unif`, `Real.sSup_le`).

Source (SCClkRowsNodes.lean docstring of `c6`): clocks.md (C6): "For arbitrarily large `A` there is
`M < ∞` such that `V_s(x) = q_s(x) 1{q_s(x) ≥ M s^{-A}}`, `V = Σ_s V_s`, `‖V‖_G ≤ C_A`" and the
refinement "Then `V` is approximable by cycles".

Proof (`s = 2^k`; constants chosen in the order `η, C₇` (c7), `C₈` (c8), `C_g` (gPs_le), `B`
(bubble), `C_D` (cycle charge), `S = Σ_m (m+1)d^{-m}`, `K_a ≥ sup_k d^{-s/2}s^A`, `Q_s` (uniform
bound of `q_s`), `θ`, `B₀`, `M`, `C`; then, for approximability, `ε`, `B(ε)`, `k₀(ε)`):
1. **Fixed scales** (`c6_qs_le_unif`): on graphs of maximum degree `≤ d+1`,
   `q_s(x) ≤ s^{-1}(Σ_{s≤l<2s} e^{|h|l}(d+1)^l)²` (at most `(d+1)^l` descent paths of length `l`,
   `c6_opathsN_count`; entries `≤ e^{|h|l}`, `c6_mrow_le`). `M > Q_1` and `M 2^{-A} > Q_2` give
   `V_1 = V_2 = 0`.
2. **Absorption with margin 1/4** (`c6_absorb`): from (C7) at `B` with `C₇B^{-η}·16·4^A ≤ 1`
   (the part of `q_{s/4}` below `M(s/4)^{-A} = 4^A M s^{-A}`, `Σ_y P_s(x,y) ≤ 4` by
   `c6_Ps_rowsum`) and `C₇B²C₈ d^{-s/2}s^A ≤ M/4` (the identical paths of (C8)):
   `V_s ≤ 2C₇B² u_s^≠ + 2C₇B^{-η} P_s V_{s/4}`, `u^≠ = u − u_Id ≥ 0` (`c6_uId_le_us`).
   With `B₀` this holds at every scale (`K_a`, from `d^{-s/2}s^A → 0`, `c6_ak_tendsto`).
3. **Potential** (`hpot`): sum over `2 ≤ k < |V|+2`, multiply by `G(x,·)`, `G P_s ≤ C_g G`
   (`c6_pot_PV`), `Σ_k V_{s/4} ≤ V` (`c6_shift_le`); the `u^≠` part by (C8), the splice
   `G G_m ≤ (m+1)B G` (`SCGreen.splice_green_le`) and `‖D‖_G ≤ C_D` (`c6_pot_Y`); `2C₇B₀^{-η}C_g ≤
   1/2` absorbs the `V` term: `‖V‖_G ≤ 4C₇B₀²C₈ B C_D S`.
4. **Approximability**: the right side of (C8) is approximable (`c6_ac_Y`: lengths `m < R` are
   bounded by `2R Σ_{dist ≤ R} D`, the tail `m ≥ R` has potential `≤ B C_D Σ_{m≥R}(m+1)d^{-m}`,
   small by `Summable.vanishing`); each fixed `V_s` by induction on `k` (`c6_ac_Ps`: `P_s` has range
   `2s`, row sums `≤ 4`, `G P_s ≤ C_g G`); the scales `k ≥ k₀(B)` at a large `B = B(ε)` by step 2,
   their `P_sV_{s/4}` part has potential `≤ 2C₇B^{-η}C_g‖V‖_G ≤ ε/2` (`c6_ac_of_small`).
   Closure lemmas: `c6_ac_mono`, `c6_ac_add`, `c6_ac_smul`, `c6_ac_sum`, `c6_ac_zero`,
   `c6_ac_ball`, `c6_ac_of_small`.

Reused: `Walks.sum_path_eq_sum_live`, `Walks.Ssurv`, `Walks.sum_Ssurv`, `Walks.survLen_le_one`,
`Walks.mem_liveSet`, `Walks.liveWt`, `Walks.greenFn_nonneg`, `Walks.greenTail_nonneg`,
`Walks.green_square_sum` (WalksPaths, WalksModel, WalksDefs, Walks); `SCGreen.splice_green_le`
(sngreenFinal); `green_cycle_bound`, `cycleSum` (ScaleLocal); `SCGen.opathsN`, `SCGen.opaths`,
`SCGen.kids`, `SCGen.length_kids`, `SCGen.occf`, `SCGen.Zf`, `SCGen.one_le_Zf`,
`SCGen.IsSlotOrder` (SCGenOrdPath). Copied with prefix `c6_` (node files do not import each other):
`gn_greenLen_symm`, `gn_greenLen_le_Ssurv` (`SCTransportN_greenLen_le_nbMat.lean`, not in the root),
`qs_bddAbove_occf_mem`, `qs_bddAbove_angProd` and the `hterm` step of `qs_bddAbove_mrow`
(`scclkrowsN_qs_bddAbove.lean`). Mathlib: `Finset.sum_sq_le_sq_sum_of_nonneg`,
`Finset.sum_fiberwise_of_maps_to`, `Finset.sum_Ico_eq_sum_range`, `Finset.sum_range_add_sum_Ico`,
`Finset.sum_filter_add_sum_filter_not`, `Finset.exists_ne_zero_of_sum_ne_zero`, `Real.sSup_le`,
`Real.sSup_nonneg`, `Summable.vanishing`, `Summable.sum_le_tsum`,
`summable_pow_mul_geometric_of_norm_lt_one`, `summable_geometric_of_lt_one`,
`tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero`, `tendsto_rpow_neg_atTop`,
`tendsto_pow_atTop_atTop_of_one_lt`, `tendsto_of_tendsto_of_tendsto_of_le_of_le'`,
`Filter.Tendsto.eventually_le_const`, `Real.exp_nat_mul`, `Real.mul_rpow`, `Real.rpow_add`,
`Real.rpow_neg`, `Nat.lt_two_pow_self`.

AI work, Lean-checked in a private farm; not human-reviewed.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkRows
namespace NP

open Finset SimpleGraph

/-! ## Green-function helpers -/

section c6green

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

lemma c6_greenLen_nonneg (l : ℕ) (x y : V) : 0 ≤ Walks.greenLen G d l x y :=
  Finset.sum_nonneg fun _ _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _

/-- Reversal of paths: `G_l(x,y) = G_l(y,x)` (adapted from `SCGreen.greenLe_symm`). -/
lemma c6_greenLen_symm (l : ℕ) (x y : V) :
    Walks.greenLen G d l x y = Walks.greenLen G d l y x := by
  unfold Walks.greenLen
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Fintype.sum_equiv
    ⟨SimpleGraph.Path.reverse, SimpleGraph.Path.reverse, fun p => by ext1; simp,
      fun p => by ext1; simp⟩ _ _ ?_
  intro p
  simp [SimpleGraph.Path.reverse]

/-- Simple paths of length `j` are live prefixes: `G_j(y,x) ≤ ((d+1)/d) S_j(x,y)` (adapted from
`SCTransport.gn_greenLen_le_Ssurv`). -/
lemma c6_greenLen_le_Ssurv (hd : 1 ≤ d) (j : ℕ) (x y : V) :
    Walks.greenLen G d j y x ≤ ((d : ℝ) + 1) / d * Walks.Ssurv G d j x y := by
  have hpath := Walks.sum_path_eq_sum_live G
    (fun n => if n = j then ((d : ℝ)⁻¹) ^ n else 0) y x
  have hL : Walks.greenLen G d j y x =
      ∑ p : G.Path y x, (if p.1.length = j then ((d : ℝ)⁻¹) ^ p.1.length else 0) := by
    unfold Walks.greenLen; rw [Finset.sum_filter]
  rw [hL, hpath]
  unfold Walks.Ssurv
  rw [Finset.sum_filter, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl => ?_
  have hlive := (Walks.mem_liveSet G).1 hl
  have hne : l ≠ [] := by
    rintro rfl
    simp [Walks.IsLive] at hlive
  have hpos : 1 ≤ l.length := List.length_pos_iff.2 hne
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  by_cases hh : l.head? = some y
  · by_cases hj : l.length = j + 1
    · have hlj : l.length - 1 = j := by omega
      rw [if_pos hh, if_pos hlj, if_pos ⟨hj, hh⟩, hlj]
      unfold Walks.liveWt
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · rw [if_pos (by omega), pow_zero, mul_one, le_div_iff₀ hdpos, one_mul]
        linarith
      · rw [if_neg (by omega)]
        obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
        have hk : l.length - 2 = k := by omega
        rw [hk]
        refine le_of_eq ?_
        have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
        have hd0 : (d : ℝ) ≠ 0 := hdpos.ne'
        rw [pow_succ]
        field_simp
    · have hlj : ¬ l.length - 1 = j := by omega
      rw [if_pos hh, if_neg hlj, if_neg (fun h => hj h.1), mul_zero]
  · rw [if_neg hh, if_neg (fun h => hh h.2), mul_zero]

/-- Row sums of the fixed-length Green function: `Σ_y G_l(x,y) ≤ 2` (Kraft, `Walks.survLen_le_one`). -/
lemma c6_rowsum_greenLen (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (l : ℕ) (x : V) :
    ∑ y, Walks.greenLen G d l x y ≤ 2 := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : ∑ y, Walks.greenLen G d l x y ≤ ((d : ℝ) + 1) / d * ∑ y, Walks.Ssurv G d l x y := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [c6_greenLen_symm]
    exact c6_greenLen_le_Ssurv G d hd l x y
  rw [Walks.sum_Ssurv] at h1
  have h2 := Walks.survLen_le_one (G := G) (d := d) hd hdeg x (l + 1)
  have h3 : ((d : ℝ) + 1) / d ≤ 2 := by
    rw [div_le_iff₀ hdpos]
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h4 : 0 ≤ ((d : ℝ) + 1) / d := by positivity
  calc _ ≤ ((d : ℝ) + 1) / d * Walks.survLen G d x (l + 1) := h1
    _ ≤ ((d : ℝ) + 1) / d * 1 := mul_le_mul_of_nonneg_left h2 h4
    _ ≤ 2 := by linarith

lemma c6_greenLen_le_two (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (l : ℕ) (x y : V) :
    Walks.greenLen G d l x y ≤ 2 :=
  (Finset.single_le_sum (fun z _ => c6_greenLen_nonneg G d l x z) (Finset.mem_univ y)).trans
    (c6_rowsum_greenLen G d hd hdeg l x)

lemma c6_greenLen_walk {l : ℕ} {x y : V} (h : Walks.greenLen G d l x y ≠ 0) :
    ∃ p : G.Walk x y, p.length = l := by
  unfold Walks.greenLen at h
  obtain ⟨p, hp, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨p.1, (Finset.mem_filter.1 hp).2⟩

lemma c6_greenLen_eq_zero {l : ℕ} (hl : Fintype.card V ≤ l) (x y : V) :
    Walks.greenLen G d l x y = 0 := by
  unfold Walks.greenLen
  refine Finset.sum_eq_zero fun p hp => ?_
  exfalso
  have h1 := (Finset.mem_filter.1 hp).2
  have h2 : p.1.support.length ≤ Fintype.card V := p.2.support_nodup.length_le_card
  rw [SimpleGraph.Walk.length_support] at h2
  omega

lemma c6_greenLen_le_greenLe (l : ℕ) (x y : V) :
    Walks.greenLen G d l x y ≤ SCGreen.greenLe G d l x y :=
  Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => by
      simp only [Finset.mem_filter] at hp ⊢; exact ⟨hp.1, le_of_eq hp.2⟩)
    fun _ _ _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _

lemma c6_greenIco_nonneg (a b : ℕ) (x y : V) : 0 ≤ greenIco G d a b x y :=
  Finset.sum_nonneg fun l _ => c6_greenLen_nonneg G d l x y

/-- `G_{[a,b)}(x,y)` as one sum over the simple paths with length in `[a,b)`. -/
lemma c6_greenIco_eq (a b : ℕ) (x y : V) : greenIco G d a b x y =
    ∑ p ∈ (univ : Finset (G.Path x y)).filter (fun p => a ≤ p.1.length ∧ p.1.length < b),
      ((d : ℝ)⁻¹) ^ p.1.length := by
  have hmaps : ∀ p ∈ (univ : Finset (G.Path x y)).filter
      (fun p => a ≤ p.1.length ∧ p.1.length < b), (fun p : G.Path x y => p.1.length) p ∈ Ico a b :=
    fun p hp => Finset.mem_Ico.2 (Finset.mem_filter.1 hp).2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun p => ((d : ℝ)⁻¹) ^ p.1.length)]
  unfold greenIco Walks.greenLen
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Finset.filter_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext p
  have hl' := Finset.mem_Ico.1 hl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h; exact ⟨⟨h ▸ hl'.1, h ▸ hl'.2⟩, h⟩
  · intro h; exact h.2

lemma c6_uId_nonneg (s : ℕ) (x : V) : 0 ≤ uId G d s x := by
  unfold uId
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun p _ => ?_)
  positivity

/-- The identical-path part is a sub-sum: `uId ≤ us`, so `u^≠ = us − uId ≥ 0`. -/
lemma c6_uId_le_us (s : ℕ) (x : V) : uId G d s x ≤ us G d s x := by
  unfold uId us
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum fun y _ => ?_
  rw [c6_greenIco_eq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg
    (fun p _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _)

lemma c6_us_eq_zero {s : ℕ} (hs : Fintype.card V ≤ s / 2) (x : V) : us G d s x = 0 := by
  have h : ∀ y, greenIco G d (s / 2) (2 * s) x y = 0 := fun y =>
    Finset.sum_eq_zero fun l hl =>
      c6_greenLen_eq_zero G d (le_trans hs (Finset.mem_Ico.1 hl).1) x y
  unfold us
  simp [h]

lemma c6_Ps_nonneg (s : ℕ) (x y : V) : 0 ≤ Ps G d s x y :=
  div_nonneg (c6_greenIco_nonneg G d _ _ x y) (Nat.cast_nonneg _)

lemma c6_Ps_rowsum (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {s : ℕ} (hs : 1 ≤ s) (x : V) :
    ∑ y, Ps G d s x y ≤ 4 := by
  unfold Ps
  rw [← Finset.sum_div]
  have hspos : (0 : ℝ) < s := by exact_mod_cast hs
  rw [div_le_iff₀ hspos]
  unfold greenIco
  rw [Finset.sum_comm]
  have hc : ((2 * s - s / 2 : ℕ) : ℝ) ≤ 2 * s := by
    have h : 2 * s - s / 2 ≤ 2 * s := Nat.sub_le _ _
    exact_mod_cast h
  calc ∑ l ∈ Ico (s / 2) (2 * s), ∑ y, Walks.greenLen G d l x y
      ≤ ∑ l ∈ Ico (s / 2) (2 * s), (2 : ℝ) :=
        Finset.sum_le_sum fun l _ => c6_rowsum_greenLen G d hd hdeg l x
    _ = ((2 * s - s / 2 : ℕ) : ℝ) * 2 := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ ≤ 4 * s := by linarith

lemma c6_Ps_walk {s : ℕ} {x y : V} (h : Ps G d s x y ≠ 0) :
    ∃ p : G.Walk x y, p.length ≤ 2 * s := by
  unfold Ps at h
  have h1 : greenIco G d (s / 2) (2 * s) x y ≠ 0 := fun h0 => h (by rw [h0, zero_div])
  unfold greenIco at h1
  obtain ⟨l, hl, hl0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  obtain ⟨p, hp⟩ := c6_greenLen_walk G d hl0
  exact ⟨p, by rw [hp]; exact (Finset.mem_Ico.1 hl).2.le⟩

lemma c6_mem_ballG {x y : V} {r : ℕ} : y ∈ ballG G x r ↔ ∃ p : G.Walk x y, p.length ≤ r := by
  unfold ballG
  simp

lemma c6_ballG_trans {x y : V} {r R : ℕ} (hy : ∃ p : G.Walk x y, p.length ≤ r) :
    ballG G y R ⊆ ballG G x (r + R) := by
  intro z hz
  rw [c6_mem_ballG] at hz ⊢
  obtain ⟨p, hp⟩ := hy
  obtain ⟨q, hq⟩ := hz
  exact ⟨p.append q, by rw [SimpleGraph.Walk.length_append]; omega⟩

lemma c6_ballG_mono {x : V} {r R : ℕ} (h : r ≤ R) : ballG G x r ⊆ ballG G x R := by
  intro z hz
  rw [c6_mem_ballG] at hz ⊢
  obtain ⟨p, hp⟩ := hz
  exact ⟨p, hp.trans h⟩

lemma c6_cycleSum_nonneg (y : V) : 0 ≤ cycleSum G d y := by
  unfold cycleSum
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ =>
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Walks.greenTail_nonneg G d 2 u y))

lemma c6_ballSum_nonneg (x : V) (R : ℕ) : 0 ≤ ∑ z ∈ ballG G x R, cycleSum G d z :=
  Finset.sum_nonneg fun z _ => c6_cycleSum_nonneg G d z

lemma c6_ballSum_mono (x : V) {R R' : ℕ} (h : R ≤ R') :
    ∑ z ∈ ballG G x R, cycleSum G d z ≤ ∑ z ∈ ballG G x R', cycleSum G d z :=
  Finset.sum_le_sum_of_subset_of_nonneg (c6_ballG_mono G h) fun z _ _ => c6_cycleSum_nonneg G d z

/-- `C · Σ_{ball R} D ≤ max C 0 · Σ_{ball R'} D` for `R ≤ R'`. -/
lemma c6_ball_scale (x : V) (C : ℝ) {R R' : ℕ} (h : R ≤ R') :
    C * ∑ z ∈ ballG G x R, cycleSum G d z ≤ max C 0 * ∑ z ∈ ballG G x R', cycleSum G d z :=
  (mul_le_mul_of_nonneg_right (le_max_left C 0) (c6_ballSum_nonneg G d x R)).trans
    (mul_le_mul_of_nonneg_left (c6_ballSum_mono G d x h) (le_max_right C 0))

lemma c6_blockSq_nonneg (κ : DescCfg V) (x : V) (s : ℕ) : 0 ≤ blockSq G d κ x s :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma c6_qs_nonneg (s : ℕ) (x : V) : 0 ≤ qs G d s x := by
  unfold qs
  refine mul_nonneg (by positivity) (Real.sSup_nonneg ?_)
  rintro _ ⟨κ, _, rfl⟩
  exact c6_blockSq_nonneg G d κ x s

lemma c6_Vs_nonneg (A M : ℝ) (s : ℕ) (x : V) : 0 ≤ Vs G d A M s x := by
  unfold Vs
  split_ifs
  · exact c6_qs_nonneg G d s x
  · exact le_rfl

lemma c6_Vfun_nonneg (A M : ℝ) (x : V) : 0 ≤ Vfun G d A M x :=
  Finset.sum_nonneg fun _ _ => c6_Vs_nonneg G d A M _ x

/-- The splice step: `Σ_y G(x,y) Σ_z G_m(y,z) D(z) ≤ (m+1) B C`. -/
lemma c6_pot_Gm {B Cc : ℝ} (hB : ∀ x, ∑ y, Walks.greenFn G d x y ^ 2 ≤ B) (hB0 : 0 ≤ B)
    (hcyc : ∀ a, ∑ v, Walks.greenFn G d a v * cycleSum G d v ≤ Cc) (m : ℕ) (x : V) :
    ∑ y, Walks.greenFn G d x y * ∑ z, Walks.greenLen G d m y z * cycleSum G d z ≤
      ((m : ℝ) + 1) * B * max Cc 0 := by
  have h1 : ∑ y, Walks.greenFn G d x y * ∑ z, Walks.greenLen G d m y z * cycleSum G d z =
      ∑ z, (∑ y, Walks.greenFn G d x y * Walks.greenLen G d m y z) * cycleSum G d z := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => by ring
  rw [h1]
  have hmB : 0 ≤ ((m : ℝ) + 1) * B := by positivity
  calc ∑ z, (∑ y, Walks.greenFn G d x y * Walks.greenLen G d m y z) * cycleSum G d z
      ≤ ∑ z, (((m : ℝ) + 1) * B * Walks.greenFn G d x z) * cycleSum G d z := by
        refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right ?_ (c6_cycleSum_nonneg G d z)
        refine le_trans (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
          (c6_greenLen_le_greenLe G d m y z) (Walks.greenFn_nonneg G d x y)) ?_
        exact SCGreen.splice_green_le hB m x z
    _ = ((m : ℝ) + 1) * B * ∑ z, Walks.greenFn G d x z * cycleSum G d z := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => by ring
    _ ≤ ((m : ℝ) + 1) * B * max Cc 0 :=
        mul_le_mul_of_nonneg_left ((hcyc x).trans (le_max_left _ _)) hmB

/-- `‖Σ_{m∈S} d^{-m} G_m D‖_G ≤ B C Σ_{m∈S} (m+1) d^{-m}`. -/
lemma c6_pot_Y {B Cc : ℝ} (hB : ∀ x, ∑ y, Walks.greenFn G d x y ^ 2 ≤ B) (hB0 : 0 ≤ B)
    (hcyc : ∀ a, ∑ v, Walks.greenFn G d a v * cycleSum G d v ≤ Cc) (S : Finset ℕ) (x : V) :
    ∑ y, Walks.greenFn G d x y *
        ∑ m ∈ S, ((d : ℝ)⁻¹) ^ m * ∑ z, Walks.greenLen G d m y z * cycleSum G d z ≤
      B * max Cc 0 * ∑ m ∈ S, ((m : ℝ) + 1) * ((d : ℝ)⁻¹) ^ m := by
  have h1 : ∑ y, Walks.greenFn G d x y *
        ∑ m ∈ S, ((d : ℝ)⁻¹) ^ m * ∑ z, Walks.greenLen G d m y z * cycleSum G d z =
      ∑ m ∈ S, ((d : ℝ)⁻¹) ^ m *
        ∑ y, Walks.greenFn G d x y * ∑ z, Walks.greenLen G d m y z * cycleSum G d z := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun z _ => by ring
  rw [h1, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  have hr : 0 ≤ ((d : ℝ)⁻¹) ^ m := pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) m
  calc ((d : ℝ)⁻¹) ^ m * ∑ y, Walks.greenFn G d x y * ∑ z, Walks.greenLen G d m y z * cycleSum G d z
      ≤ ((d : ℝ)⁻¹) ^ m * (((m : ℝ) + 1) * B * max Cc 0) :=
        mul_le_mul_of_nonneg_left (c6_pot_Gm G d hB hB0 hcyc m x) hr
    _ = B * max Cc 0 * (((m : ℝ) + 1) * ((d : ℝ)⁻¹) ^ m) := by ring

/-- A head term of `Σ_m d^{-m} G_m D` is bounded by a ball sum: `d^{-m} G_m D (x) ≤ 2 Σ_{ball R} D`
for `m ≤ R`. -/
lemma c6_GmD_le_ball (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {m R : ℕ} (hmR : m ≤ R) (x : V) :
    ((d : ℝ)⁻¹) ^ m * ∑ z, Walks.greenLen G d m x z * cycleSum G d z ≤
      2 * ∑ z ∈ ballG G x R, cycleSum G d z := by
  have hdpos : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hr0 : 0 ≤ ((d : ℝ)⁻¹) ^ m := pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) m
  have hr1 : ((d : ℝ)⁻¹) ^ m ≤ 1 := pow_le_one₀ (inv_nonneg.2 (Nat.cast_nonneg _)) (inv_le_one_of_one_le₀ hdpos)
  have hsub : ∑ z ∈ ballG G x R, Walks.greenLen G d m x z * cycleSum G d z =
      ∑ z, Walks.greenLen G d m x z * cycleSum G d z := by
    refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
    by_contra hne
    have h0 : Walks.greenLen G d m x z ≠ 0 := fun h => hne (by rw [h, zero_mul])
    obtain ⟨p, hp⟩ := c6_greenLen_walk G d h0
    exact hz ((c6_mem_ballG G).2 ⟨p, hp ▸ hmR⟩)
  have hS : 0 ≤ ∑ z, Walks.greenLen G d m x z * cycleSum G d z :=
    Finset.sum_nonneg fun z _ => mul_nonneg (c6_greenLen_nonneg G d m x z) (c6_cycleSum_nonneg G d z)
  calc ((d : ℝ)⁻¹) ^ m * ∑ z, Walks.greenLen G d m x z * cycleSum G d z
      ≤ 1 * ∑ z, Walks.greenLen G d m x z * cycleSum G d z := mul_le_mul_of_nonneg_right hr1 hS
    _ = ∑ z ∈ ballG G x R, Walks.greenLen G d m x z * cycleSum G d z := by rw [one_mul, hsub]
    _ ≤ ∑ z ∈ ballG G x R, 2 * cycleSum G d z :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right
          (c6_greenLen_le_two G d hd hdeg m x z) (c6_cycleSum_nonneg G d z)
    _ = 2 * ∑ z ∈ ballG G x R, cycleSum G d z := by rw [Finset.mul_sum]

end c6green

/-! ## Descent paths: a uniform bound on `q_1`, `q_2` (any fixed scale) -/

section c6desc

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Occupancies at nonnegative activities lie in `[0, 1]` (as `NP.qs_bddAbove_occf_mem`). -/
lemma c6_occf_mem {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T : Finset V) (j : V) :
    0 ≤ SCGen.occf G b T j ∧ SCGen.occf G b T j ≤ 1 := by
  have hZ : 1 ≤ SCGen.Zf G b T := SCGen.one_le_Zf (G := G) hb T
  have hnum0 : 0 ≤ ∑ J ∈ (indepSets G T).filter (fun J => j ∈ J), ∏ v ∈ J, b v :=
    sum_nonneg fun J _ => prod_nonneg fun v _ => hb v
  have hnum1 : ∑ J ∈ (indepSets G T).filter (fun J => j ∈ J), ∏ v ∈ J, b v ≤ SCGen.Zf G b T :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun J _ _ => prod_nonneg fun v _ => hb v
  unfold SCGen.occf
  exact ⟨div_nonneg hnum0 (by linarith), (div_le_one (by linarith)).2 hnum1⟩

/-- The angular product lies in `[0, d^{|Γ|}]` (as `NP.qs_bddAbove_angProd`). -/
lemma c6_angProd (d : ℕ) {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) :
    ∀ (Γ : List (Finset V × V)) (p0 : ℝ), 0 ≤ p0 → p0 ≤ 1 →
      0 ≤ angProd G d b p0 Γ ∧ angProd G d b p0 Γ ≤ (d : ℝ) ^ Γ.length := by
  intro Γ
  induction Γ with
  | nil => intro p0 _ _; simp [angProd]
  | cons q Γ ih =>
    intro p0 h0 h1
    obtain ⟨hq0, hq1⟩ := c6_occf_mem G hb q.1 q.2
    obtain ⟨hA0, hA1⟩ := ih _ hq0 hq1
    have hs0 : 0 ≤ Real.sqrt (p0 * SCGen.occf G b q.1 q.2) := Real.sqrt_nonneg _
    have hs1 : Real.sqrt (p0 * SCGen.occf G b q.1 q.2) ≤ 1 := by
      have hp : p0 * SCGen.occf G b q.1 q.2 ≤ 1 := by nlinarith
      calc Real.sqrt (p0 * SCGen.occf G b q.1 q.2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hp
        _ = 1 := Real.sqrt_one
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    simp only [angProd, List.length_cons, pow_succ]
    refine ⟨mul_nonneg (mul_nonneg hd0 hs0) hA0, ?_⟩
    calc (d : ℝ) * Real.sqrt (p0 * SCGen.occf G b q.1 q.2) *
          angProd G d b (SCGen.occf G b q.1 q.2) Γ ≤ (d : ℝ) * 1 * (d : ℝ) ^ Γ.length := by
          gcongr
      _ = (d : ℝ) ^ Γ.length * d := by ring

lemma c6_lsum_fsum {α : Type*} [Fintype V] (L : List α) (g : α → V → ℕ) :
    ∑ z, (L.map (fun p => g p z)).sum = (L.map (fun p => ∑ z, g p z)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [Finset.sum_add_distrib, ih]

lemma c6_len_filter_flatMap {β : Type*} (L : List β) (Q : β → List (List β)) (l : ℕ) :
    ((L.flatMap (fun p => (Q p).map (fun γ => p :: γ))).filter
        (fun Γ => Γ.length = l + 1)).length =
      (L.map (fun p => ((Q p).filter (fun γ => γ.length = l)).length)).sum := by
  rw [List.filter_flatMap, List.length_flatMap]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  rw [List.filter_map, List.length_map]
  congr 2
  funext γ
  simp

lemma c6_len_filter_flatMap_zero {β : Type*} (L : List β) (Q : β → List (List β)) :
    ((L.flatMap (fun p => (Q p).map (fun γ => p :: γ))).filter
        (fun Γ => Γ.length = 0)).length = 0 := by
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro Γ hΓ
  rw [List.mem_flatMap] at hΓ
  obtain ⟨p, _, hΓ⟩ := hΓ
  rw [List.mem_map] at hΓ
  obtain ⟨γ, _, rfl⟩ := hΓ
  simp

/-- At most `D^l` ordered paths of length `l` (summed over all endpoints) when every slot list has
at most `D` entries. -/
lemma c6_opathsN_count [Fintype V] {ord : Finset V → V → List V} {D : ℕ}
    (hord : ∀ T v, (ord T v).length ≤ D) :
    ∀ (n : ℕ) (T : Finset V) (i : V) (l : ℕ),
      ∑ z, ((SCGen.opathsN ord n T i z).filter (fun Γ => Γ.length = l)).length ≤ D ^ l := by
  intro n
  induction n with
  | zero => intro T i l; simp [SCGen.opathsN]
  | succ n ih =>
    intro T i l
    cases l with
    | zero =>
      have h : ∀ z, ((SCGen.opathsN ord (n + 1) T i z).filter (fun Γ => Γ.length = 0)).length =
          if i = z then 1 else 0 := by
        intro z
        simp only [SCGen.opathsN]
        split_ifs with hiz
        · simp
        · exact c6_len_filter_flatMap_zero _ _
      simp only [h]
      rw [Finset.sum_ite_eq]
      simp
    | succ l =>
      have h : ∀ z, ((SCGen.opathsN ord (n + 1) T i z).filter
            (fun Γ => Γ.length = l + 1)).length ≤
          ((SCGen.kids (T.erase i) (ord T i)).map (fun p =>
            ((SCGen.opathsN ord n p.1 p.2 z).filter (fun γ => γ.length = l)).length)).sum := by
        intro z
        simp only [SCGen.opathsN]
        split_ifs with hiz
        · simp
        · rw [c6_len_filter_flatMap]
      have h2 := List.sum_le_card_nsmul ((SCGen.kids (T.erase i) (ord T i)).map (fun p =>
            ∑ z, ((SCGen.opathsN ord n p.1 p.2 z).filter (fun γ => γ.length = l)).length))
          (D ^ l) (by
            intro y hy
            obtain ⟨p, -, rfl⟩ := List.mem_map.1 hy
            exact ih _ _ _)
      rw [List.length_map, SCGen.length_kids, smul_eq_mul] at h2
      calc ∑ z, ((SCGen.opathsN ord (n + 1) T i z).filter (fun Γ => Γ.length = l + 1)).length
          ≤ ∑ z, ((SCGen.kids (T.erase i) (ord T i)).map (fun p =>
              ((SCGen.opathsN ord n p.1 p.2 z).filter (fun γ => γ.length = l)).length)).sum :=
            Finset.sum_le_sum fun z _ => h z
        _ = ((SCGen.kids (T.erase i) (ord T i)).map (fun p =>
              ∑ z, ((SCGen.opathsN ord n p.1 p.2 z).filter (fun γ => γ.length = l)).length)).sum :=
            c6_lsum_fsum _ _
        _ ≤ (ord T i).length * D ^ l := h2
        _ ≤ D * D ^ l := Nat.mul_le_mul_right _ (hord T i)
        _ = D ^ (l + 1) := by rw [pow_succ, mul_comm]

/-- `M_l(x,z) ≤ e^{|h| l}·#{descent paths x → z of length l}`. -/
lemma c6_mrow_le [Fintype V] {d : ℕ} (hd : 1 ≤ d) {κ : DescCfg V} {x : V}
    (hκ : κ.Valid G d x) (l : ℕ) (z : V) :
    0 ≤ Mrow G d κ.b κ.τ κ.ord κ.T x l z ∧
      Mrow G d κ.b κ.τ κ.ord κ.T x l z ≤ Real.exp (|SCAng.scH d| * l) *
        ((((SCGen.opaths κ.ord κ.T x z).filter (fun Γ => Γ.length = l)).length : ℕ) : ℝ) := by
  obtain ⟨_, hbκ, hτ, _⟩ := hκ
  set b' : V → ℝ := bDisc κ.b κ.τ with hb'def
  have hb' : ∀ v, 0 ≤ b' v := fun v => mul_nonneg (hbκ v).1 (Real.exp_pos _).le
  obtain ⟨hp0, hp1⟩ := c6_occf_mem G hb' κ.T x
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hm0 : 0 ≤ min κ.τ 1 := le_min hτ zero_le_one
  have hm1 : min κ.τ 1 ≤ 1 := min_le_right _ _
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hE : Real.exp (SCAng.scH d * min κ.τ 1 * l) ≤ Real.exp (|SCAng.scH d| * l) := by
    apply Real.exp_le_exp.2
    have h1 : SCAng.scH d * min κ.τ 1 ≤ |SCAng.scH d| * 1 :=
      mul_le_mul (le_abs_self _) hm1 hm0 (abs_nonneg _)
    calc SCAng.scH d * min κ.τ 1 * l ≤ |SCAng.scH d| * 1 * l :=
          mul_le_mul_of_nonneg_right h1 hl0
      _ = |SCAng.scH d| * l := by ring
  have hterm : ∀ Γ ∈ (SCGen.opaths κ.ord κ.T x z).filter (fun Γ => Γ.length = l),
      0 ≤ ((d : ℝ)⁻¹) ^ l * Real.exp (SCAng.scH d * min κ.τ 1 * l) *
          angProd G d b' (SCGen.occf G b' κ.T x) Γ ∧
        ((d : ℝ)⁻¹) ^ l * Real.exp (SCAng.scH d * min κ.τ 1 * l) *
          angProd G d b' (SCGen.occf G b' κ.T x) Γ ≤ Real.exp (|SCAng.scH d| * l) := by
    intro Γ hΓ
    have hlen : Γ.length = l := of_decide_eq_true (List.mem_filter.1 hΓ).2
    obtain ⟨hA0, hA1⟩ := c6_angProd G d hb' Γ _ hp0 hp1
    rw [hlen] at hA1
    have hinv0 : 0 ≤ ((d : ℝ)⁻¹) ^ l := pow_nonneg (inv_nonneg.2 hdpos.le) l
    have hexp0 : 0 ≤ Real.exp (SCAng.scH d * min κ.τ 1 * l) := (Real.exp_pos _).le
    refine ⟨mul_nonneg (mul_nonneg hinv0 hexp0) hA0, ?_⟩
    have hcancel : ((d : ℝ)⁻¹) ^ l * (d : ℝ) ^ l = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hdpos.ne', one_pow]
    calc ((d : ℝ)⁻¹) ^ l * Real.exp (SCAng.scH d * min κ.τ 1 * l) *
          angProd G d b' (SCGen.occf G b' κ.T x) Γ
        ≤ ((d : ℝ)⁻¹) ^ l * Real.exp (SCAng.scH d * min κ.τ 1 * l) * (d : ℝ) ^ l :=
          mul_le_mul_of_nonneg_left hA1 (mul_nonneg hinv0 hexp0)
      _ = Real.exp (SCAng.scH d * min κ.τ 1 * l) * (((d : ℝ)⁻¹) ^ l * (d : ℝ) ^ l) := by ring
      _ = Real.exp (SCAng.scH d * min κ.τ 1 * l) := by rw [hcancel, mul_one]
      _ ≤ Real.exp (|SCAng.scH d| * l) := hE
  unfold Mrow
  rw [← hb'def]
  refine ⟨List.sum_nonneg ?_, ?_⟩
  · intro y hy
    obtain ⟨Γ, hΓ, rfl⟩ := List.mem_map.1 hy
    exact (hterm Γ hΓ).1
  · have h := List.sum_le_card_nsmul (((SCGen.opaths κ.ord κ.T x z).filter
        (fun Γ => Γ.length = l)).map (fun Γ =>
          ((d : ℝ)⁻¹) ^ l * Real.exp (SCAng.scH d * min κ.τ 1 * l) *
            angProd G d b' (SCGen.occf G b' κ.T x) Γ))
        (Real.exp (|SCAng.scH d| * l)) (by
          intro y hy
          obtain ⟨Γ, hΓ, rfl⟩ := List.mem_map.1 hy
          exact (hterm Γ hΓ).2)
    rw [List.length_map, nsmul_eq_mul] at h
    linarith

/-- The block row norm is bounded uniformly over graphs of maximum degree `≤ d+1`:
`‖Σ_{s≤l<2s} M_l(x,·)‖² ≤ (Σ_{s≤l<2s} e^{|h|l}(d+1)^l)²`. -/
lemma c6_blockSq_le [Fintype V] {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {κ : DescCfg V} {x : V} (hκ : κ.Valid G d x) (s : ℕ) :
    blockSq G d κ x s ≤
      (∑ l ∈ Ico s (2 * s), Real.exp (|SCAng.scH d| * l) * ((d : ℝ) + 1) ^ l) ^ 2 := by
  have hord : ∀ T v, (κ.ord T v).length ≤ d + 1 := by
    intro T v
    obtain ⟨hnd, hmem⟩ := hκ.2.2.2 T v
    rw [← List.toFinset_card_of_nodup hnd]
    refine (Finset.card_le_card ?_).trans ((card_neighborFinset_eq_degree G v).le.trans (hdeg v))
    intro u hu
    rw [List.mem_toFinset, hmem] at hu
    exact (mem_neighborFinset G v u).2 hu.2.2
  have hM := fun l z => c6_mrow_le G hd hκ l z
  have hrow0 : ∀ z, 0 ≤ ∑ l ∈ Ico s (2 * s), Mrow G d κ.b κ.τ κ.ord κ.T x l z :=
    fun z => sum_nonneg fun l _ => (hM l z).1
  unfold blockSq
  refine (Finset.sum_sq_le_sq_sum_of_nonneg fun z _ => hrow0 z).trans ?_
  apply pow_le_pow_left₀ (sum_nonneg fun z _ => hrow0 z)
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun l _ => ?_
  have hcnt := c6_opathsN_count (V := V) hord (κ.T.card + 1) κ.T x l
  have hcnt' : ((∑ z, ((SCGen.opaths κ.ord κ.T x z).filter (fun Γ => Γ.length = l)).length : ℕ) : ℝ)
      ≤ ((d : ℝ) + 1) ^ l := by
    unfold SCGen.opaths
    exact_mod_cast hcnt
  calc ∑ z, Mrow G d κ.b κ.τ κ.ord κ.T x l z
      ≤ ∑ z, Real.exp (|SCAng.scH d| * l) *
          ((((SCGen.opaths κ.ord κ.T x z).filter (fun Γ => Γ.length = l)).length : ℕ) : ℝ) :=
        sum_le_sum fun z _ => (hM l z).2
    _ = Real.exp (|SCAng.scH d| * l) *
          ((∑ z, ((SCGen.opaths κ.ord κ.T x z).filter (fun Γ => Γ.length = l)).length : ℕ) : ℝ) := by
        rw [← Finset.mul_sum]; push_cast; rfl
    _ ≤ Real.exp (|SCAng.scH d| * l) * ((d : ℝ) + 1) ^ l :=
        mul_le_mul_of_nonneg_left hcnt' (Real.exp_pos _).le

/-- `q_s(x) ≤ s^{-1}(Σ_{s≤l<2s} e^{|h|l}(d+1)^l)²`, uniformly over graphs of maximum degree `≤ d+1`. -/
lemma c6_qs_le_unif [Fintype V] {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (s : ℕ)
    (x : V) : qs G d s x ≤ (1 / (s : ℝ)) *
      (∑ l ∈ Ico s (2 * s), Real.exp (|SCAng.scH d| * l) * ((d : ℝ) + 1) ^ l) ^ 2 := by
  unfold qs
  refine mul_le_mul_of_nonneg_left (Real.sSup_le ?_ (sq_nonneg _)) (by positivity)
  rintro _ ⟨κ, hκ, rfl⟩
  exact c6_blockSq_le G hd hdeg hκ s

end c6desc

/-! ## Approximation by cycles: closure properties (`ApproxCyc`, index `Unit`) -/

section c6ac

/-- The families of vertex functions used below (index `Unit`). -/
abbrev C6Fam : Type 1 :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Unit → V → ℝ

variable {d : ℕ}

lemma c6_ac_mono {f g : C6Fam} (hg : ApproxCyc d g)
    (hfg : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ x, f V G () x ≤ g V G () x) : ApproxCyc d f := by
  intro ε hε
  obtain ⟨Cε, R, hR⟩ := hg ε hε
  refine ⟨Cε, R, fun V _ _ G _ hdeg i => ?_⟩
  cases i
  obtain ⟨e, he0, heP, hle⟩ := hR V G hdeg ()
  exact ⟨e, he0, heP, fun x => (hfg V G hdeg x).trans (hle x)⟩

lemma c6_ac_zero : ApproxCyc (ι := Unit) d (fun _ _ _ _ _ _ _ => (0 : ℝ)) := by
  intro ε hε
  refine ⟨0, 0, fun V _ _ G _ _ _ => ⟨fun _ => 0, fun _ => le_rfl, ?_, ?_⟩⟩
  · intro x
    simp [hε.le]
  · intro x
    simp

lemma c6_ac_ball (c : ℝ) (R : ℕ) :
    ApproxCyc (ι := Unit) d (fun _V _ _ G _ _ x => c * ∑ z ∈ ballG G x R, cycleSum G d z) := by
  intro ε hε
  refine ⟨c, R, fun V _ _ G _ _ _ => ⟨fun _ => 0, fun _ => le_rfl, ?_, ?_⟩⟩
  · intro x
    simp [hε.le]
  · intro x
    simp

/-- Approximable up to an arbitrarily small potential: if for every `ε > 0` the family is below an
approximable family plus a nonnegative error of potential `≤ ε`, it is approximable. -/
lemma c6_ac_of_small {f : C6Fam}
    (h : ∀ ε : ℝ, 0 < ε → ∃ g : C6Fam, ApproxCyc d g ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∃ e : V → ℝ, (∀ x, 0 ≤ e x) ∧ PotLe G d e ε ∧
          ∀ x, f V G () x ≤ g V G () x + e x) : ApproxCyc d f := by
  intro ε hε
  obtain ⟨g, hg, hfg⟩ := h (ε / 2) (by positivity)
  obtain ⟨Cε, R, hR⟩ := hg (ε / 2) (by positivity)
  refine ⟨Cε, R, fun V _ _ G _ hdeg i => ?_⟩
  cases i
  obtain ⟨e₁, he₁0, he₁P, hle₁⟩ := hR V G hdeg ()
  obtain ⟨e₂, he₂0, he₂P, hle₂⟩ := hfg V G hdeg
  refine ⟨fun x => e₁ x + e₂ x, fun x => add_nonneg (he₁0 x) (he₂0 x), ?_, ?_⟩
  · intro x
    have h1 := he₁P x
    have h2 := he₂P x
    simp only [mul_add, Finset.sum_add_distrib]
    linarith
  · intro x
    have h1 := hle₁ x
    have h2 := hle₂ x
    simp only
    linarith

lemma c6_ac_add {f g : C6Fam} (hf : ApproxCyc d f) (hg : ApproxCyc d g) :
    ApproxCyc d (fun V _ _ G _ i x => f V G i x + g V G i x) := by
  intro ε hε
  obtain ⟨C₁, R₁, h₁⟩ := hf (ε / 2) (by positivity)
  obtain ⟨C₂, R₂, h₂⟩ := hg (ε / 2) (by positivity)
  refine ⟨max C₁ 0 + max C₂ 0, max R₁ R₂, fun V _ _ G _ hdeg i => ?_⟩
  obtain ⟨e₁, he₁0, he₁P, hle₁⟩ := h₁ V G hdeg i
  obtain ⟨e₂, he₂0, he₂P, hle₂⟩ := h₂ V G hdeg i
  refine ⟨fun x => e₁ x + e₂ x, fun x => add_nonneg (he₁0 x) (he₂0 x), ?_, ?_⟩
  · intro x
    have h1 := he₁P x
    have h2 := he₂P x
    simp only [mul_add, Finset.sum_add_distrib]
    linarith
  · intro x
    have k₁ := c6_ball_scale G d x C₁ (le_max_left R₁ R₂)
    have k₂ := c6_ball_scale G d x C₂ (le_max_right R₁ R₂)
    have h1 := hle₁ x
    have h2 := hle₂ x
    simp only
    linarith

lemma c6_ac_smul {f : C6Fam} {c : ℝ} (hc : 0 ≤ c) (hf : ApproxCyc d f) :
    ApproxCyc d (fun V _ _ G _ i x => c * f V G i x) := by
  intro ε hε
  obtain ⟨C₁, R₁, h₁⟩ := hf (ε / (c + 1)) (by positivity)
  refine ⟨c * C₁, R₁, fun V _ _ G _ hdeg i => ?_⟩
  obtain ⟨e₁, he₁0, he₁P, hle₁⟩ := h₁ V G hdeg i
  refine ⟨fun x => c * e₁ x, fun x => mul_nonneg hc (he₁0 x), ?_, ?_⟩
  · intro x
    have h1 := he₁P x
    have hc1 : (0 : ℝ) < c + 1 := by linarith
    calc ∑ y, Walks.greenFn G d x y * (c * e₁ y) = c * ∑ y, Walks.greenFn G d x y * e₁ y := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by ring
      _ ≤ c * (ε / (c + 1)) := mul_le_mul_of_nonneg_left h1 hc
      _ ≤ ε := by
          rw [← mul_div_assoc, div_le_iff₀ hc1]
          nlinarith
  · intro x
    have h1 := mul_le_mul_of_nonneg_left (hle₁ x) hc
    simp only
    calc c * f V G i x ≤ c * (C₁ * ∑ y ∈ ballG G x R₁, cycleSum G d y + e₁ x) := h1
      _ = c * C₁ * ∑ y ∈ ballG G x R₁, cycleSum G d y + c * e₁ x := by ring

lemma c6_ac_sum (f : ℕ → C6Fam) :
    ∀ n : ℕ, (∀ k < n, ApproxCyc d (f k)) →
      ApproxCyc d (fun V _ _ G _ i x => ∑ k ∈ range n, f k V G i x) := by
  intro n
  induction n with
  | zero =>
    intro _
    refine c6_ac_mono c6_ac_zero ?_
    intro V _ _ G _ _ x
    simp
  | succ n ih =>
    intro hf
    refine c6_ac_mono (c6_ac_add (ih fun k hk => hf k (by omega)) (hf n (by omega))) ?_
    intro V _ _ G _ _ x
    rw [Finset.sum_range_succ]

/-- Applying `P_s` (`s = 2^k`) preserves approximability (finite range `2s` of `P_s`, row sums
`≤ 4`, and `G P_s ≤ C_g G` for the error). -/
lemma c6_ac_Ps (hd : 1 ≤ d) {Cg : ℝ} (hCg : 0 ≤ Cg) (k : ℕ)
    (hgps : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (x z : V),
        ∑ y, Walks.greenFn G d x y * Ps G d (2 ^ k) y z ≤ Cg * Walks.greenFn G d x z)
    {f : C6Fam} (hf : ApproxCyc d f) :
    ApproxCyc d (fun V _ _ G _ i x => ∑ y, Ps G d (2 ^ k) x y * f V G i y) := by
  intro ε hε
  obtain ⟨C₁, R₁, h₁⟩ := hf (ε / (Cg + 1)) (by positivity)
  refine ⟨4 * max C₁ 0, 2 * 2 ^ k + R₁, fun V _ _ G _ hdeg i => ?_⟩
  obtain ⟨e₁, he₁0, he₁P, hle₁⟩ := h₁ V G hdeg i
  refine ⟨fun x => ∑ y, Ps G d (2 ^ k) x y * e₁ y,
    fun x => sum_nonneg fun y _ => mul_nonneg (c6_Ps_nonneg G d _ x y) (he₁0 y), ?_, ?_⟩
  · intro x
    have hc1 : (0 : ℝ) < Cg + 1 := by linarith
    calc ∑ y, Walks.greenFn G d x y * ∑ z, Ps G d (2 ^ k) y z * e₁ z
        = ∑ z, (∑ y, Walks.greenFn G d x y * Ps G d (2 ^ k) y z) * e₁ z := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => by ring
      _ ≤ ∑ z, (Cg * Walks.greenFn G d x z) * e₁ z :=
          sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hgps V G hdeg x z) (he₁0 z)
      _ = Cg * ∑ z, Walks.greenFn G d x z * e₁ z := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun z _ => by ring
      _ ≤ Cg * (ε / (Cg + 1)) := mul_le_mul_of_nonneg_left (he₁P x) hCg
      _ ≤ ε := by
          rw [← mul_div_assoc, div_le_iff₀ hc1]
          nlinarith
  · intro x
    simp only
    set S : ℝ := ∑ z ∈ ballG G x (2 * 2 ^ k + R₁), cycleSum G d z with hSdef
    have hS : ∀ y, Ps G d (2 ^ k) x y * f V G i y ≤
        Ps G d (2 ^ k) x y * (max C₁ 0 * S) + Ps G d (2 ^ k) x y * e₁ y := by
      intro y
      by_cases hP : Ps G d (2 ^ k) x y = 0
      · rw [hP]; simp
      · obtain ⟨p, hp⟩ := c6_Ps_walk G d hP
        have hsub := c6_ballG_trans G ⟨p, hp⟩ (R := R₁)
        have hb1 : C₁ * ∑ z ∈ ballG G y R₁, cycleSum G d z ≤
            max C₁ 0 * ∑ z ∈ ballG G y R₁, cycleSum G d z :=
          mul_le_mul_of_nonneg_right (le_max_left C₁ 0) (c6_ballSum_nonneg G d y R₁)
        have hb2 : ∑ z ∈ ballG G y R₁, cycleSum G d z ≤ S :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => c6_cycleSum_nonneg G d z
        have hb3 : max C₁ 0 * ∑ z ∈ ballG G y R₁, cycleSum G d z ≤ max C₁ 0 * S :=
          mul_le_mul_of_nonneg_left hb2 (le_max_right C₁ 0)
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (c6_Ps_nonneg G d _ x y)
        have := hle₁ y
        linarith
    have hrow := c6_Ps_rowsum G d hd hdeg (s := 2 ^ k) Nat.one_le_two_pow x
    have hMS : 0 ≤ max C₁ 0 * S := mul_nonneg (le_max_right C₁ 0) (c6_ballSum_nonneg G d x _)
    calc ∑ y, Ps G d (2 ^ k) x y * f V G i y
        ≤ ∑ y, (Ps G d (2 ^ k) x y * (max C₁ 0 * S) + Ps G d (2 ^ k) x y * e₁ y) :=
          sum_le_sum fun y _ => hS y
      _ = (∑ y, Ps G d (2 ^ k) x y) * (max C₁ 0 * S) + ∑ y, Ps G d (2 ^ k) x y * e₁ y := by
          rw [Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ 4 * (max C₁ 0 * S) + ∑ y, Ps G d (2 ^ k) x y * e₁ y := by
          have := mul_le_mul_of_nonneg_right hrow hMS
          linarith
      _ = 4 * max C₁ 0 * S + ∑ y, Ps G d (2 ^ k) x y * e₁ y := by ring

end c6ac

/-! ## Scalar facts: geometric tails, the identical-path decay, the choice of `B` -/

section c6real

lemma c6_summable_geo {d : ℕ} (hd : 2 ≤ d) :
    Summable (fun m : ℕ => ((m : ℝ) + 1) * ((d : ℝ)⁻¹) ^ m) := by
  have hr0 : 0 ≤ (d : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have hr1 : (d : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < d by omega))
  have h1 : Summable (fun m : ℕ => (m : ℝ) ^ 1 * ((d : ℝ)⁻¹) ^ m) :=
    summable_pow_mul_geometric_of_norm_lt_one 1
      (by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1)
  have h2 : Summable (fun m : ℕ => ((d : ℝ)⁻¹) ^ m) := summable_geometric_of_lt_one hr0 hr1
  refine (h1.add h2).congr fun m => ?_
  simp only [pow_one]
  ring

/-- `d^{-⌊s/2⌋} s^A → 0` along `s = 2^k` (the identical-path term of (C8) against `M s^{-A}`). -/
lemma c6_ak_tendsto {d : ℕ} (hd : 2 ≤ d) (A : ℝ) :
    Filter.Tendsto (fun k : ℕ => ((d : ℝ)⁻¹) ^ (2 ^ k / 2) * (((2 ^ k : ℕ) : ℝ)) ^ A)
      Filter.atTop (nhds 0) := by
  have hr0 : 0 ≤ (d : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have hr1 : (d : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hd)
  have hb : (0 : ℝ) < Real.log 2 / 2 := by
    have := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    positivity
  have hg : Filter.Tendsto (fun k : ℕ => ((2 : ℝ) ^ k) ^ A * Real.exp (-(Real.log 2 / 2) * (2 : ℝ) ^ k))
      Filter.atTop (nhds 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero A _ hb).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg ?_ ?_
  · exact Filter.Eventually.of_forall fun k => by positivity
  · rw [Filter.eventually_atTop]
    refine ⟨1, fun k hk => ?_⟩
    have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have hdiv : 2 ^ k / 2 = 2 ^ (k - 1) := by rw [h2k, Nat.mul_div_cancel_left _ two_pos]
    have hcast : (((2 ^ k : ℕ) : ℝ)) = (2 : ℝ) ^ k := by push_cast; ring
    have hexp : ((2 : ℝ)⁻¹) ^ (2 ^ (k - 1)) = Real.exp (-(Real.log 2 / 2) * (2 : ℝ) ^ k) := by
      have h1 : Real.exp (-(Real.log 2 / 2) * (2 : ℝ) ^ k) =
          Real.exp (((2 ^ (k - 1) : ℕ) : ℝ) * (-Real.log 2)) := by
        congr 1
        have : (2 : ℝ) ^ k = 2 * 2 ^ (k - 1) := by exact_mod_cast h2k
        push_cast
        rw [this]
        ring
      rw [h1, Real.exp_nat_mul, Real.exp_neg, Real.exp_log two_pos]
    show ((d : ℝ)⁻¹) ^ (2 ^ k / 2) * (((2 ^ k : ℕ) : ℝ)) ^ A ≤
      ((2 : ℝ) ^ k) ^ A * Real.exp (-(Real.log 2 / 2) * (2 : ℝ) ^ k)
    rw [hdiv, hcast]
    calc ((d : ℝ)⁻¹) ^ (2 ^ (k - 1)) * ((2 : ℝ) ^ k) ^ A
        ≤ ((2 : ℝ)⁻¹) ^ (2 ^ (k - 1)) * ((2 : ℝ) ^ k) ^ A :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr0 hr1 _) (by positivity)
      _ = ((2 : ℝ) ^ k) ^ A * Real.exp (-(Real.log 2 / 2) * (2 : ℝ) ^ k) := by
          rw [hexp, mul_comm]

/-- For every `θ > 0` there is `B ≥ 1` with `C B^{-η} ≤ θ`. -/
lemma c6_B_choice {C η : ℝ} (hη : 0 < η) {θ : ℝ} (hθ : 0 < θ) :
    ∃ B : ℝ, 1 ≤ B ∧ C * B ^ (-η) ≤ θ := by
  have h := (tendsto_rpow_neg_atTop hη).const_mul C
  rw [mul_zero] at h
  obtain ⟨B₁, hB₁⟩ := Filter.eventually_atTop.1 (h.eventually_le_const hθ)
  exact ⟨max B₁ 1, le_max_right _ _, hB₁ _ (le_max_left _ _)⟩

end c6real

/-! ## The absorption step (clocks.md (C6): "absorb with margin `1/4`") -/

/-- **Absorption.** At a scale `s = 2^k ≥ 4`, if `C₇B^{-η}·16·4^A ≤ 1` (small part of `q_{s/4}`
below its threshold) and `C₇B²C₈ d^{-s/2} ≤ (M/4)s^{-A}` (identical paths), then (C7) gives
`V_s ≤ 2C₇B² u_s^≠ + 2C₇B^{-η} P_s V_{s/4}`. -/
lemma c6_absorb {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {A M C₇ C₈ η B θ : ℝ} (hM : 0 < M)
    (hC₇ : 0 ≤ C₇) (hθ : θ ≤ 1 / (16 * 4 ^ A)) (hB : 0 < B) (hBθ : C₇ * B ^ (-η) ≤ θ) {k : ℕ}
    (hk : 2 ≤ k)
    (hId : C₇ * B ^ 2 * C₈ * (((d : ℝ)⁻¹) ^ (2 ^ k / 2) * (((2 ^ k : ℕ) : ℝ)) ^ A) ≤ M / 4)
    (x : V)
    (hc7 : qs G d (2 ^ k) x ≤ C₇ * B ^ 2 * us G d (2 ^ k) x +
      C₇ * B ^ (-η) * ∑ y, Ps G d (2 ^ k) x y * qs G d (2 ^ (k - 2)) y)
    (hu : uId G d (2 ^ k) x ≤ C₈ * ((d : ℝ)⁻¹) ^ (2 ^ k / 2)) :
    Vs G d A M (2 ^ k) x ≤ 2 * C₇ * B ^ 2 * (us G d (2 ^ k) x - uId G d (2 ^ k) x) +
      2 * C₇ * B ^ (-η) * ∑ y, Ps G d (2 ^ k) x y * Vs G d A M (2 ^ (k - 2)) y := by
  have hsR : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℝ, τ = (((2 ^ k : ℕ) : ℝ)) ^ (-A) := ⟨_, rfl⟩
  have hτ : 0 < τ := by rw [hτdef]; exact Real.rpow_pos_of_pos hsR _
  have h4A : (0 : ℝ) < 4 ^ A := Real.rpow_pos_of_pos (by norm_num) _
  have hτ' : (((2 ^ (k - 2) : ℕ) : ℝ)) ^ (-A) = 4 ^ A * τ := by
    have h1 : (((2 ^ k : ℕ) : ℝ)) = (((2 ^ (k - 2) : ℕ) : ℝ)) * 4 := by
      have : 2 ^ k = 2 ^ (k - 2) * 4 := by
        rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add, Nat.sub_add_cancel hk]
      rw [this]
      push_cast
      ring
    rw [hτdef, h1, Real.mul_rpow (by positivity) (by norm_num),
      Real.rpow_neg (show (0 : ℝ) ≤ 4 by norm_num), mul_left_comm, mul_inv_cancel₀ h4A.ne',
      mul_one]
  have hra : ((d : ℝ)⁻¹) ^ (2 ^ k / 2) =
      (((d : ℝ)⁻¹) ^ (2 ^ k / 2) * (((2 ^ k : ℕ) : ℝ)) ^ A) * τ := by
    rw [hτdef, mul_assoc, ← Real.rpow_add hsR, add_neg_cancel, Real.rpow_zero, mul_one]
  have hP0 := c6_Ps_nonneg G d (2 ^ k) x
  have hP1 := c6_Ps_rowsum G d hd hdeg (s := 2 ^ k) Nat.one_le_two_pow x
  have hY0 : 0 ≤ C₇ * B ^ (-η) := mul_nonneg hC₇ (Real.rpow_pos_of_pos hB _).le
  have hX0 : 0 ≤ C₇ * B ^ 2 := by positivity
  have hMτ4 : 0 ≤ M * (4 ^ A * τ) := by positivity
  have hq' : ∀ y, qs G d (2 ^ (k - 2)) y ≤ Vs G d A M (2 ^ (k - 2)) y + M * (4 ^ A * τ) := by
    intro y
    unfold Vs
    rw [hτ']
    split_ifs with h
    · linarith
    · rw [not_le] at h
      linarith
  have hsum : ∑ y, Ps G d (2 ^ k) x y * qs G d (2 ^ (k - 2)) y ≤
      ∑ y, Ps G d (2 ^ k) x y * Vs G d A M (2 ^ (k - 2)) y + M * (4 ^ A * τ) * 4 := by
    calc ∑ y, Ps G d (2 ^ k) x y * qs G d (2 ^ (k - 2)) y
        ≤ ∑ y, (Ps G d (2 ^ k) x y * Vs G d A M (2 ^ (k - 2)) y +
            Ps G d (2 ^ k) x y * (M * (4 ^ A * τ))) :=
          Finset.sum_le_sum fun y _ => by
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left (hq' y) (hP0 y)
      _ = ∑ y, Ps G d (2 ^ k) x y * Vs G d A M (2 ^ (k - 2)) y +
            (∑ y, Ps G d (2 ^ k) x y) * (M * (4 ^ A * τ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ ∑ y, Ps G d (2 ^ k) x y * Vs G d A M (2 ^ (k - 2)) y + M * (4 ^ A * τ) * 4 := by
          have := mul_le_mul_of_nonneg_right hP1 hMτ4
          linarith
  have h3 : C₇ * B ^ (-η) * (M * (4 ^ A * τ) * 4) ≤ M * τ / 4 := by
    have h16 : (0 : ℝ) < 16 * 4 ^ A := by positivity
    have hθ' : C₇ * B ^ (-η) * (16 * 4 ^ A) ≤ 1 := by
      calc C₇ * B ^ (-η) * (16 * 4 ^ A) ≤ θ * (16 * 4 ^ A) := mul_le_mul_of_nonneg_right hBθ h16.le
        _ ≤ 1 / (16 * 4 ^ A) * (16 * 4 ^ A) := mul_le_mul_of_nonneg_right hθ h16.le
        _ = 1 := by field_simp
    have hMτ : 0 ≤ M * τ := by positivity
    calc C₇ * B ^ (-η) * (M * (4 ^ A * τ) * 4) = (C₇ * B ^ (-η) * (16 * 4 ^ A)) * (M * τ) / 4 := by
          ring
      _ ≤ 1 * (M * τ) / 4 := by gcongr
      _ = M * τ / 4 := by ring
  have h4 : C₇ * B ^ 2 * uId G d (2 ^ k) x ≤ M * τ / 4 := by
    calc C₇ * B ^ 2 * uId G d (2 ^ k) x ≤ C₇ * B ^ 2 * (C₈ * ((d : ℝ)⁻¹) ^ (2 ^ k / 2)) :=
          mul_le_mul_of_nonneg_left hu hX0
      _ = C₇ * B ^ 2 * C₈ * ((d : ℝ)⁻¹) ^ (2 ^ k / 2) := by ring
      _ = C₇ * B ^ 2 * C₈ * ((((d : ℝ)⁻¹) ^ (2 ^ k / 2) * (((2 ^ k : ℕ) : ℝ)) ^ A) * τ) := by
          rw [← hra]
      _ = (C₇ * B ^ 2 * C₈ * (((d : ℝ)⁻¹) ^ (2 ^ k / 2) * (((2 ^ k : ℕ) : ℝ)) ^ A)) * τ := by ring
      _ ≤ (M / 4) * τ := mul_le_mul_of_nonneg_right hId hτ.le
      _ = M * τ / 4 := by ring
  by_cases hset : M * τ ≤ qs G d (2 ^ k) x
  · have hV : Vs G d A M (2 ^ k) x = qs G d (2 ^ k) x := by
      unfold Vs
      rw [if_pos (by rw [← hτdef]; exact hset)]
    rw [hV]
    have h2 : C₇ * B ^ (-η) * ∑ y, Ps G d (2 ^ k) x y * qs G d (2 ^ (k - 2)) y ≤
        C₇ * B ^ (-η) * ∑ y, Ps G d (2 ^ k) x y * Vs G d A M (2 ^ (k - 2)) y +
          C₇ * B ^ (-η) * (M * (4 ^ A * τ) * 4) := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left hsum hY0
    have h5 : C₇ * B ^ 2 * us G d (2 ^ k) x =
        C₇ * B ^ 2 * (us G d (2 ^ k) x - uId G d (2 ^ k) x) + C₇ * B ^ 2 * uId G d (2 ^ k) x := by
      ring
    linarith
  · have hV : Vs G d A M (2 ^ k) x = 0 := by
      unfold Vs
      rw [if_neg (by rw [← hτdef]; exact hset)]
    rw [hV]
    have hw := sub_nonneg.2 (c6_uId_le_us G d (2 ^ k) x)
    have hPV : 0 ≤ ∑ y, Ps G d (2 ^ k) x y * Vs G d A M (2 ^ (k - 2)) y :=
      Finset.sum_nonneg fun y _ => mul_nonneg (hP0 y) (c6_Vs_nonneg G d A M _ y)
    have e1 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hX0) hw
    have e2 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hY0) hPV
    linarith

/-! ## The potential of the delayed sums -/

lemma c6_shift_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (A M : ℝ) (S : Finset ℕ) (hS : S ⊆ Ico 2 (Fintype.card V + 2)) (z : V) :
    ∑ k ∈ S, Vs G d A M (2 ^ (k - 2)) z ≤ Vfun G d A M z := by
  calc ∑ k ∈ S, Vs G d A M (2 ^ (k - 2)) z
      ≤ ∑ k ∈ Ico 2 (Fintype.card V + 2), Vs G d A M (2 ^ (k - 2)) z :=
        Finset.sum_le_sum_of_subset_of_nonneg hS fun k _ _ => c6_Vs_nonneg G d A M _ z
    _ = ∑ j ∈ range (Fintype.card V), Vs G d A M (2 ^ j) z := by
        rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
        exact Finset.sum_congr rfl fun j _ => by rw [Nat.add_sub_cancel_left]
    _ ≤ Vfun G d A M z :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (Nat.le_succ _))
          fun j _ _ => c6_Vs_nonneg G d A M _ z

lemma c6_pot_PV {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hgps : ∀ (k : ℕ) (x z : V),
      ∑ y, Walks.greenFn G d x y * Ps G d (2 ^ k) y z ≤ Cg * Walks.greenFn G d x z)
    (A M : ℝ) (S : Finset ℕ) (hS : S ⊆ Ico 2 (Fintype.card V + 2)) (x : V) :
    ∑ y, Walks.greenFn G d x y * ∑ k ∈ S, ∑ z, Ps G d (2 ^ k) y z * Vs G d A M (2 ^ (k - 2)) z ≤
      Cg * ∑ z, Walks.greenFn G d x z * Vfun G d A M z := by
  have h1 : ∑ y, Walks.greenFn G d x y *
        ∑ k ∈ S, ∑ z, Ps G d (2 ^ k) y z * Vs G d A M (2 ^ (k - 2)) z =
      ∑ k ∈ S, ∑ z, (∑ y, Walks.greenFn G d x y * Ps G d (2 ^ k) y z) *
        Vs G d A M (2 ^ (k - 2)) z := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => by ring
  rw [h1]
  calc ∑ k ∈ S, ∑ z, (∑ y, Walks.greenFn G d x y * Ps G d (2 ^ k) y z) *
        Vs G d A M (2 ^ (k - 2)) z
      ≤ ∑ k ∈ S, ∑ z, (Cg * Walks.greenFn G d x z) * Vs G d A M (2 ^ (k - 2)) z :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_right (hgps k x z) (c6_Vs_nonneg G d A M _ z)
    _ = Cg * ∑ z, Walks.greenFn G d x z * ∑ k ∈ S, Vs G d A M (2 ^ (k - 2)) z := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ Cg * ∑ z, Walks.greenFn G d x z * Vfun G d A M z :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
          (c6_shift_le G d A M S hS z) (Walks.greenFn_nonneg G d x z)) hCg

/-! ## Approximability of the right side of (C8) -/

lemma c6_ac_Y {d : ℕ} (hd : 2 ≤ d) :
    ApproxCyc d (fun V _ _ G _ (_ : Unit) x => ∑ m ∈ range (Fintype.card V),
      ((d : ℝ)⁻¹) ^ m * ∑ z, Walks.greenLen G d m x z * cycleSum G d z) := by
  obtain ⟨B₀, hB₀⟩ := Walks.green_square_sum.{0} d hd
  obtain ⟨Cc, hCc⟩ := green_cycle_bound hd
  have hd1 : 1 ≤ d := by omega
  have hsum := c6_summable_geo hd
  refine c6_ac_of_small fun ε hε => ?_
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = max B₀ 0 * max Cc 0 + 1 := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  obtain ⟨S₀, hS₀⟩ := hsum.vanishing (Iio_mem_nhds (show (0 : ℝ) < ε / K by positivity))
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = S₀.sup id + 1 := ⟨_, rfl⟩
  refine ⟨fun V _ _ G _ _ x => (2 * (R : ℝ)) * ∑ z ∈ ballG G x R, cycleSum G d z,
    c6_ac_ball _ _, ?_⟩
  intro V _ _ G _ hdeg
  have hB : ∀ x, ∑ y, Walks.greenFn G d x y ^ 2 ≤ max B₀ 0 :=
    fun x => (hB₀ V G hdeg x).trans (le_max_left _ _)
  refine ⟨fun x => ∑ m ∈ (range (Fintype.card V)).filter (fun m => R ≤ m),
      ((d : ℝ)⁻¹) ^ m * ∑ z, Walks.greenLen G d m x z * cycleSum G d z, ?_, ?_, ?_⟩
  · intro x
    exact Finset.sum_nonneg fun m _ => mul_nonneg (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _)
      (Finset.sum_nonneg fun z _ => mul_nonneg (c6_greenLen_nonneg G d m x z)
        (c6_cycleSum_nonneg G d z))
  · intro x
    have h1 := c6_pot_Y G d hB (le_max_right _ _) (hCc V G hdeg)
      ((range (Fintype.card V)).filter (fun m => R ≤ m)) x
    have hdisj : Disjoint ((range (Fintype.card V)).filter (fun m => R ≤ m)) S₀ := by
      rw [Finset.disjoint_left]
      intro m hm hm0
      have e1 := (Finset.mem_filter.1 hm).2
      have e2 : id m ≤ S₀.sup id := Finset.le_sup hm0
      simp only [id] at e2
      omega
    have h2 := hS₀ _ hdisj
    rw [Set.mem_Iio] at h2
    have h3 : 0 ≤ ∑ m ∈ (range (Fintype.card V)).filter (fun m => R ≤ m),
        ((m : ℝ) + 1) * ((d : ℝ)⁻¹) ^ m := Finset.sum_nonneg fun m _ => by positivity
    have h4 : max B₀ 0 * max Cc 0 ≤ K := by rw [hK]; linarith
    calc _ ≤ max B₀ 0 * max Cc 0 * ∑ m ∈ (range (Fintype.card V)).filter (fun m => R ≤ m),
          ((m : ℝ) + 1) * ((d : ℝ)⁻¹) ^ m := h1
      _ ≤ K * (ε / K) := mul_le_mul h4 h2.le h3 hK0.le
      _ = ε := by field_simp
  · intro x
    rw [← Finset.sum_filter_add_sum_filter_not (range (Fintype.card V)) (fun m => R ≤ m)]
    have hball0 := c6_ballSum_nonneg G d x R
    have hhead : ∑ m ∈ (range (Fintype.card V)).filter (fun m => ¬ R ≤ m),
        ((d : ℝ)⁻¹) ^ m * ∑ z, Walks.greenLen G d m x z * cycleSum G d z ≤
          2 * (R : ℝ) * ∑ z ∈ ballG G x R, cycleSum G d z := by
      have hcard : ((range (Fintype.card V)).filter (fun m => ¬ R ≤ m)).card ≤ R := by
        calc _ ≤ (range R).card := Finset.card_le_card (fun m hm => by
                simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢; omega)
          _ = R := Finset.card_range R
      have hcard' : ((((range (Fintype.card V)).filter (fun m => ¬ R ≤ m)).card : ℕ) : ℝ) ≤ R := by
        exact_mod_cast hcard
      calc _ ≤ ∑ m ∈ (range (Fintype.card V)).filter (fun m => ¬ R ≤ m),
            2 * ∑ z ∈ ballG G x R, cycleSum G d z :=
            Finset.sum_le_sum fun m hm => c6_GmD_le_ball G d hd1 hdeg
              (by have := (Finset.mem_filter.1 hm).2; omega) x
        _ = ((((range (Fintype.card V)).filter (fun m => ¬ R ≤ m)).card : ℕ) : ℝ) *
              (2 * ∑ z ∈ ballG G x R, cycleSum G d z) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (R : ℝ) * (2 * ∑ z ∈ ballG G x R, cycleSum G d z) :=
            mul_le_mul_of_nonneg_right hcard' (by positivity)
        _ = 2 * (R : ℝ) * ∑ z ∈ ballG G x R, cycleSum G d z := by ring
    linarith

/-! ## The node `c6` -/

/-- **[C6]** (frozen `N.c6`, `SCClkRowsNodes.lean` v1 line 362; signature verbatim, `may_assume`
hypotheses appended). clocks.md (C6): "For arbitrarily large `A` there is `M < ∞` such that
`V_s(x) = q_s(x) 1{q_s(x) ≥ M s^{-A}}`, `V = Σ_s V_s`, `‖V‖_G ≤ C_A`" and "Then `V` is approximable
by cycles". -/
theorem c6 {d : ℕ} (hd : 2 ≤ d) (A : ℝ) (hA : 0 < A)
    (H_c7 : C7Stmt d)
    (H_c8 : C8Stmt d)
    (H_gPs_le : GPsStmt d)
    (H_qs_bddAbove : QsBddStmt d) : ∃ M C : ℝ, 0 < M ∧ 0 ≤ C ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → (∀ x, 0 ≤ Vfun G d A M x) ∧ PotLe G d (Vfun G d A M) C) ∧
    ApproxCyc d (fun _V _ _ G _ (_ : Unit) => Vfun G d A M) := by
  -- Neither `hA` nor `H_qs_bddAbove` is needed: the argument works for every real `A` (the
  -- identical-path decay `d^{-s/2} s^A → 0` holds for all `A`), and the suprema `q_s` are bounded
  -- directly (`c6_qs_le_unif`, `Real.sSup_le`) rather than through `BddAbove`.
  have _ : 0 < A := hA
  have _ : QsBddStmt d := H_qs_bddAbove
  obtain ⟨η, C₇, hη, hC₇, hc7⟩ := H_c7
  obtain ⟨C₈, hC₈, hc8⟩ := H_c8
  obtain ⟨Cg, hCg, hgps⟩ := H_gPs_le
  have hd1 : 1 ≤ d := by omega
  -- the bubble and the cycle charge (GREEN-AUX, F:WALKS)
  obtain ⟨Bsq, hBsq0, hBsq⟩ : ∃ B : ℝ, 0 ≤ B ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ x : V, ∑ y, Walks.greenFn G d x y ^ 2 ≤ B := by
    obtain ⟨B₀, hB₀⟩ := Walks.green_square_sum.{0} d hd
    exact ⟨max B₀ 0, le_max_right _ _, fun V _ _ G _ hdeg x =>
      (hB₀ V G hdeg x).trans (le_max_left _ _)⟩
  obtain ⟨Ccyc, hCcyc0, hcyc⟩ : ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ a : V, ∑ v, Walks.greenFn G d a v * cycleSum G d v ≤ C := by
    obtain ⟨C₀, hC₀⟩ := green_cycle_bound hd
    exact ⟨max C₀ 0, le_max_right _ _, fun V _ _ G _ hdeg a =>
      (hC₀ V G hdeg a).trans (le_max_left _ _)⟩
  obtain ⟨Sg, hSg0, hSg⟩ : ∃ S : ℝ, 0 ≤ S ∧
      ∀ T : Finset ℕ, ∑ m ∈ T, ((m : ℝ) + 1) * ((d : ℝ)⁻¹) ^ m ≤ S := by
    have hsum := c6_summable_geo hd
    exact ⟨_, tsum_nonneg fun m => by positivity,
      fun T => hsum.sum_le_tsum T (fun m _ => by positivity)⟩
  -- the identical-path decay `a_k = d^{-s/2} s^A → 0`, `s = 2^k`
  have hatend := c6_ak_tendsto hd A
  obtain ⟨Ka, hKa0, hKa⟩ : ∃ Ka : ℝ, 0 ≤ Ka ∧
      ∀ k : ℕ, ((d : ℝ)⁻¹) ^ (2 ^ k / 2) * (((2 ^ k : ℕ) : ℝ)) ^ A ≤ Ka := by
    obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.1 (hatend.eventually_le_const one_pos)
    have hnn : ∀ k : ℕ, 0 ≤ ((d : ℝ)⁻¹) ^ (2 ^ k / 2) * (((2 ^ k : ℕ) : ℝ)) ^ A :=
      fun k => by positivity
    refine ⟨1 + ∑ k ∈ range K₁, ((d : ℝ)⁻¹) ^ (2 ^ k / 2) * (((2 ^ k : ℕ) : ℝ)) ^ A,
      by have := Finset.sum_nonneg fun k (_ : k ∈ range K₁) => hnn k; linarith, fun k => ?_⟩
    have hS := Finset.sum_nonneg fun k (_ : k ∈ range K₁) => hnn k
    by_cases hk : K₁ ≤ k
    · have := hK₁ k hk
      linarith
    · have := Finset.single_le_sum
        (f := fun k => ((d : ℝ)⁻¹) ^ (2 ^ k / 2) * (((2 ^ k : ℕ) : ℝ)) ^ A)
        (fun k _ => hnn k) (Finset.mem_range.2 (by omega : k < K₁))
      linarith
  -- uniform bounds on `q_s` at fixed scales
  obtain ⟨Qf, hQf0, hQf⟩ : ∃ Qf : ℕ → ℝ, (∀ s, 0 ≤ Qf s) ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (s : ℕ) (x : V), qs G d s x ≤ Qf s :=
    ⟨fun s => (1 / (s : ℝ)) *
        (∑ l ∈ Ico s (2 * s), Real.exp (|SCAng.scH d| * l) * ((d : ℝ) + 1) ^ l) ^ 2,
      fun s => by positivity, fun V _ _ G _ hdeg s x => c6_qs_le_unif G hd1 hdeg s x⟩
  -- the choice of `B₀` (margin `1/4` for the small part, `G P_s ≤ C_g G` absorbed with `1/2`)
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = min (1 / (16 * 4 ^ A)) (1 / (4 * (Cg + 1))) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθdef]; exact lt_min (by positivity) (by positivity)
  have hθ1 : θ ≤ 1 / (16 * 4 ^ A) := by rw [hθdef]; exact min_le_left _ _
  have hθ2 : θ ≤ 1 / (4 * (Cg + 1)) := by rw [hθdef]; exact min_le_right _ _
  obtain ⟨B₀, hB₀1, hB₀θ⟩ := c6_B_choice (C := C₇) hη hθ0
  have hB₀0 : 0 < B₀ := by linarith
  -- the threshold `M` (absorbs the identical paths at every scale; `V_1 = V_2 = 0`)
  have h2A : (0 : ℝ) < 2 ^ A := by positivity
  have hQ0 := hQf0 (2 ^ 0)
  have hQ1 := hQf0 (2 ^ 1)
  have hQ1' : 0 ≤ 2 ^ A * Qf (2 ^ 1) := mul_nonneg h2A.le hQ1
  have hMt : 0 ≤ 4 * C₇ * B₀ ^ 2 * C₈ * Ka := by positivity
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = 4 * C₇ * B₀ ^ 2 * C₈ * Ka + Qf (2 ^ 0) + 2 ^ A * Qf (2 ^ 1) + 1 :=
    ⟨_, rfl⟩
  have hM : 0 < M := by rw [hMdef]; linarith
  have hV0 : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ x : V, Vs G d A M (2 ^ 0) x = 0 := by
    intro V _ _ G _ hdeg x
    have hq := hQf V G hdeg (2 ^ 0) x
    have hlt : ¬ (M * (((2 ^ 0 : ℕ) : ℝ)) ^ (-A) ≤ qs G d (2 ^ 0) x) := by
      rw [not_le]
      have : (((2 ^ 0 : ℕ) : ℝ)) ^ (-A) = 1 := by simp
      rw [this, mul_one, hMdef]
      linarith
    unfold Vs
    rw [if_neg hlt]
  have hV1 : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ x : V, Vs G d A M (2 ^ 1) x = 0 := by
    intro V _ _ G _ hdeg x
    have hq := hQf V G hdeg (2 ^ 1) x
    have hlt : ¬ (M * (((2 ^ 1 : ℕ) : ℝ)) ^ (-A) ≤ qs G d (2 ^ 1) x) := by
      rw [not_le]
      have : (((2 ^ 1 : ℕ) : ℝ)) ^ (-A) = (2 ^ A)⁻¹ := by
        rw [pow_one, Nat.cast_ofNat, Real.rpow_neg (by norm_num)]
      rw [this, ← div_eq_mul_inv, lt_div_iff₀ h2A]
      have : Qf (2 ^ 1) * 2 ^ A < M := by rw [hMdef]; linarith
      nlinarith
    unfold Vs
    rw [if_neg hlt]
  -- the scale step from (C7), (C8)
  have hstep : ∀ B : ℝ, 1 ≤ B → C₇ * B ^ (-η) ≤ θ → ∀ k : ℕ, 2 ≤ k →
      C₇ * B ^ 2 * C₈ * (((d : ℝ)⁻¹) ^ (2 ^ k / 2) * (((2 ^ k : ℕ) : ℝ)) ^ A) ≤ M / 4 →
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ x : V,
          Vs G d A M (2 ^ k) x ≤ 2 * C₇ * B ^ 2 * (us G d (2 ^ k) x - uId G d (2 ^ k) x) +
            2 * C₇ * B ^ (-η) * ∑ y, Ps G d (2 ^ k) x y * Vs G d A M (2 ^ (k - 2)) y := by
    intro B hB hBθ k hk hId V _ _ G _ hdeg x
    exact c6_absorb G hd1 hdeg hM hC₇ hθ1 (by linarith) hBθ hk hId x
      (hc7 B hB V G hdeg k hk x) ((hc8 V G hdeg x).1 k hk)
  have hId₀ : ∀ k : ℕ,
      C₇ * B₀ ^ 2 * C₈ * (((d : ℝ)⁻¹) ^ (2 ^ k / 2) * (((2 ^ k : ℕ) : ℝ)) ^ A) ≤ M / 4 := by
    intro k
    have h1 : 0 ≤ C₇ * B₀ ^ 2 * C₈ := by positivity
    have h2 := mul_le_mul_of_nonneg_left (hKa k) h1
    linarith
  -- `u_s^≠ ≤ W = Σ_{2 ≤ k < |V|+2} u^≠_{2^k}` at every scale `k ≥ 2`
  have hwW : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ∀ k : ℕ, 2 ≤ k → ∀ x : V,
        us G d (2 ^ k) x - uId G d (2 ^ k) x ≤
          ∑ k' ∈ Ico 2 (Fintype.card V + 2), (us G d (2 ^ k') x - uId G d (2 ^ k') x) := by
    intro V _ _ G _ k hk x
    have hnn : ∀ k' ∈ Ico 2 (Fintype.card V + 2), 0 ≤ us G d (2 ^ k') x - uId G d (2 ^ k') x :=
      fun k' _ => sub_nonneg.2 (c6_uId_le_us G d _ x)
    by_cases hkN : k < Fintype.card V + 2
    · exact Finset.single_le_sum hnn (Finset.mem_Ico.2 ⟨hk, hkN⟩)
    · have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      have hdiv : 2 ^ k / 2 = 2 ^ (k - 1) := by rw [h2k, Nat.mul_div_cancel_left _ two_pos]
      have hlt : k - 1 < 2 ^ (k - 1) := Nat.lt_two_pow_self
      have hcard : Fintype.card V ≤ 2 ^ k / 2 := by rw [hdiv]; omega
      rw [c6_us_eq_zero G d hcard x]
      have := c6_uId_nonneg G d (2 ^ k) x
      have := Finset.sum_nonneg hnn
      linarith
  -- the potential of `W` (C8 and the splice)
  have hWpot : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ x : V,
        ∑ y, Walks.greenFn G d x y *
            ∑ k ∈ Ico 2 (Fintype.card V + 2), (us G d (2 ^ k) y - uId G d (2 ^ k) y) ≤
          C₈ * (Bsq * Ccyc * Sg) := by
    intro V _ _ G _ hdeg x
    have h1 := c6_pot_Y G d (hBsq V G hdeg) hBsq0 (hcyc V G hdeg) (range (Fintype.card V)) x
    rw [max_eq_left hCcyc0] at h1
    calc ∑ y, Walks.greenFn G d x y *
            ∑ k ∈ Ico 2 (Fintype.card V + 2), (us G d (2 ^ k) y - uId G d (2 ^ k) y)
        ≤ ∑ y, Walks.greenFn G d x y * (C₈ * ∑ m ∈ range (Fintype.card V),
            ((d : ℝ)⁻¹) ^ m * ∑ z, Walks.greenLen G d m y z * cycleSum G d z) :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ((hc8 V G hdeg y).2)
            (Walks.greenFn_nonneg G d x y)
      _ = C₈ * ∑ y, Walks.greenFn G d x y * ∑ m ∈ range (Fintype.card V),
            ((d : ℝ)⁻¹) ^ m * ∑ z, Walks.greenLen G d m y z * cycleSum G d z := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by ring
      _ ≤ C₈ * (Bsq * Ccyc * Sg) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left (hSg _)
            (by positivity))) hC₈
  -- the potential bound `‖V‖_G ≤ C`
  obtain ⟨Cpot, hCpot⟩ : ∃ C : ℝ, C = 2 * (2 * C₇ * B₀ ^ 2 * (C₈ * (Bsq * Ccyc * Sg))) :=
    ⟨_, rfl⟩
  have hCpot0 : 0 ≤ Cpot := by rw [hCpot]; positivity
  have hb₀ : 2 * C₇ * B₀ ^ (-η) * Cg ≤ 1 / 2 := by
    have hY0 : 0 ≤ C₇ * B₀ ^ (-η) := mul_nonneg hC₇ (Real.rpow_pos_of_pos hB₀0 _).le
    have h1 : C₇ * B₀ ^ (-η) * (4 * (Cg + 1)) ≤ 1 := by
      have := hB₀θ.trans hθ2
      rwa [le_div_iff₀ (by positivity)] at this
    nlinarith
  have hpot : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → PotLe G d (Vfun G d A M) Cpot := by
    intro V _ _ G _ hdeg x
    have hle : ∀ y, Vfun G d A M y ≤
        2 * C₇ * B₀ ^ 2 * ∑ k ∈ Ico 2 (Fintype.card V + 2), (us G d (2 ^ k) y - uId G d (2 ^ k) y) +
        2 * C₇ * B₀ ^ (-η) * ∑ k ∈ Ico 2 (Fintype.card V + 2),
          ∑ z, Ps G d (2 ^ k) y z * Vs G d A M (2 ^ (k - 2)) z := by
      intro y
      have h1 : Vfun G d A M y ≤ ∑ k ∈ range (Fintype.card V + 2), Vs G d A M (2 ^ k) y :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
          fun k _ _ => c6_Vs_nonneg G d A M _ y
      have h2 : ∑ k ∈ range (Fintype.card V + 2), Vs G d A M (2 ^ k) y =
          ∑ k ∈ Ico 2 (Fintype.card V + 2), Vs G d A M (2 ^ k) y := by
        rw [← Finset.sum_range_add_sum_Ico _ (show 2 ≤ Fintype.card V + 2 by omega),
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, hV0 V G hdeg y,
          hV1 V G hdeg y]
        ring
      have h3 : ∑ k ∈ Ico 2 (Fintype.card V + 2), Vs G d A M (2 ^ k) y ≤
          ∑ k ∈ Ico 2 (Fintype.card V + 2),
            (2 * C₇ * B₀ ^ 2 * (us G d (2 ^ k) y - uId G d (2 ^ k) y) +
              2 * C₇ * B₀ ^ (-η) * ∑ z, Ps G d (2 ^ k) y z * Vs G d A M (2 ^ (k - 2)) z) :=
        Finset.sum_le_sum fun k hk =>
          hstep B₀ hB₀1 hB₀θ k (Finset.mem_Ico.1 hk).1 (hId₀ k) V G hdeg y
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h3
      linarith
    have hΦ0 : 0 ≤ ∑ y, Walks.greenFn G d x y * Vfun G d A M y :=
      Finset.sum_nonneg fun y _ => mul_nonneg (Walks.greenFn_nonneg G d x y)
        (c6_Vfun_nonneg G d A M y)
    have h1 : ∑ y, Walks.greenFn G d x y * Vfun G d A M y ≤
        2 * C₇ * B₀ ^ 2 * ∑ y, Walks.greenFn G d x y *
          ∑ k ∈ Ico 2 (Fintype.card V + 2), (us G d (2 ^ k) y - uId G d (2 ^ k) y) +
        2 * C₇ * B₀ ^ (-η) * ∑ y, Walks.greenFn G d x y * ∑ k ∈ Ico 2 (Fintype.card V + 2),
          ∑ z, Ps G d (2 ^ k) y z * Vs G d A M (2 ^ (k - 2)) z := by
      calc ∑ y, Walks.greenFn G d x y * Vfun G d A M y
          ≤ ∑ y, Walks.greenFn G d x y * (2 * C₇ * B₀ ^ 2 *
              ∑ k ∈ Ico 2 (Fintype.card V + 2), (us G d (2 ^ k) y - uId G d (2 ^ k) y) +
              2 * C₇ * B₀ ^ (-η) * ∑ k ∈ Ico 2 (Fintype.card V + 2),
                ∑ z, Ps G d (2 ^ k) y z * Vs G d A M (2 ^ (k - 2)) z) :=
            Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hle y)
              (Walks.greenFn_nonneg G d x y)
        _ = _ := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun y _ => by ring
    have h2 := c6_pot_PV G hCg (fun k x z => hgps V G hdeg k x z) A M
      (Ico 2 (Fintype.card V + 2)) (subset_refl _) x
    have h3 := hWpot V G hdeg x
    have hY0 : 0 ≤ 2 * C₇ * B₀ ^ (-η) := by
      have := Real.rpow_pos_of_pos hB₀0 (-η)
      positivity
    have h4 := mul_le_mul_of_nonneg_left h2 hY0
    have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * C₇ * B₀ ^ 2 by positivity)
    have h6 : 2 * C₇ * B₀ ^ (-η) * (Cg * ∑ y, Walks.greenFn G d x y * Vfun G d A M y) ≤
        1 / 2 * ∑ y, Walks.greenFn G d x y * Vfun G d A M y := by
      calc _ = (2 * C₇ * B₀ ^ (-η) * Cg) * ∑ y, Walks.greenFn G d x y * Vfun G d A M y := by ring
        _ ≤ 1 / 2 * ∑ y, Walks.greenFn G d x y * Vfun G d A M y :=
            mul_le_mul_of_nonneg_right hb₀ hΦ0
    rw [hCpot]
    linarith
  refine ⟨M, Cpot, hM, hCpot0, fun V _ _ G _ hdeg =>
    ⟨fun x => c6_Vfun_nonneg G d A M x, hpot V G hdeg⟩, ?_⟩
  -- approximation by cycles: the right side of (C8)
  have hAC_W : ApproxCyc d (fun V _ _ G _ (_ : Unit) x =>
      ∑ k ∈ Ico 2 (Fintype.card V + 2), (us G d (2 ^ k) x - uId G d (2 ^ k) x)) := by
    refine c6_ac_mono (c6_ac_smul hC₈ (c6_ac_Y hd)) ?_
    intro V _ _ G _ hdeg x
    exact (hc8 V G hdeg x).2
  -- each fixed scale (induction; `P_s` has finite range)
  have hAC_Vk : ∀ k : ℕ, ApproxCyc d (fun V _ _ G _ (_ : Unit) x => Vs G d A M (2 ^ k) x) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with rfl | rfl | hk
      · refine c6_ac_mono c6_ac_zero ?_
        intro V _ _ G _ hdeg x
        exact (hV0 V G hdeg x).le
      · refine c6_ac_mono c6_ac_zero ?_
        intro V _ _ G _ hdeg x
        exact (hV1 V G hdeg x).le
      · have hprev := ih (k - 2) (by omega)
        have hc1 : 0 ≤ 2 * C₇ * B₀ ^ 2 := by positivity
        have hc2 : 0 ≤ 2 * C₇ * B₀ ^ (-η) := by
          have := Real.rpow_pos_of_pos hB₀0 (-η)
          positivity
        refine c6_ac_mono (c6_ac_add (c6_ac_smul hc1 hAC_W)
          (c6_ac_smul hc2 (c6_ac_Ps hd1 hCg k (fun V _ _ G _ hdeg x z => hgps V G hdeg k x z)
            hprev))) ?_
        intro V _ _ G _ hdeg x
        have h1 := hstep B₀ hB₀1 hB₀θ k hk (hId₀ k) V G hdeg x
        have h2 := mul_le_mul_of_nonneg_left (hwW V G k hk x) hc1
        linarith
  -- the tail scales: a larger `B`, and `‖Σ P_s V_{s/4}‖_G ≤ C_g ‖V‖_G`
  refine c6_ac_of_small fun ε hε => ?_
  have hθε : 0 < min θ (ε / (4 * (Cg * Cpot + 1))) := lt_min hθ0 (by positivity)
  obtain ⟨B, hB1, hBθε⟩ := c6_B_choice (C := C₇) hη hθε
  have hB0 : 0 < B := by linarith
  have hBθ : C₇ * B ^ (-η) ≤ θ := hBθε.trans (min_le_left _ _)
  have hBε : C₇ * B ^ (-η) ≤ ε / (4 * (Cg * Cpot + 1)) := hBθε.trans (min_le_right _ _)
  have hδ : 0 < M / (4 * (C₇ * B ^ 2 * C₈ + 1)) := by positivity
  obtain ⟨k₁, hk₁⟩ := Filter.eventually_atTop.1 (hatend.eventually_le_const hδ)
  have hIdB : ∀ k : ℕ, k₁ ≤ k →
      C₇ * B ^ 2 * C₈ * (((d : ℝ)⁻¹) ^ (2 ^ k / 2) * (((2 ^ k : ℕ) : ℝ)) ^ A) ≤ M / 4 := by
    intro k hk
    have h1 : ((d : ℝ)⁻¹) ^ (2 ^ k / 2) * (((2 ^ k : ℕ) : ℝ)) ^ A ≤
        M / (4 * (C₇ * B ^ 2 * C₈ + 1)) := hk₁ k hk
    have h0 : 0 ≤ C₇ * B ^ 2 * C₈ := by positivity
    have h2 := mul_le_mul_of_nonneg_left h1 h0
    have h3 : C₇ * B ^ 2 * C₈ * (M / (4 * (C₇ * B ^ 2 * C₈ + 1))) ≤ M / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  obtain ⟨k0, hk0⟩ : ∃ k0 : ℕ, k0 = max k₁ 2 := ⟨_, rfl⟩
  have hc1 : 0 ≤ 2 * C₇ * B ^ 2 := by positivity
  have hY0 : 0 ≤ C₇ * B ^ (-η) := mul_nonneg hC₇ (Real.rpow_pos_of_pos hB0 _).le
  refine ⟨fun V _ _ G _ _ x => (∑ k ∈ range k0, Vs G d A M (2 ^ k) x) +
      2 * C₇ * B ^ 2 * ∑ k ∈ Ico 2 (Fintype.card V + 2), (us G d (2 ^ k) x - uId G d (2 ^ k) x),
    c6_ac_add (c6_ac_sum (fun k => fun V _ _ G _ (_ : Unit) x => Vs G d A M (2 ^ k) x) k0
      fun k _ => hAC_Vk k) (c6_ac_smul hc1 hAC_W), ?_⟩
  intro V _ _ G _ hdeg
  refine ⟨fun x => 2 * C₇ * B ^ (-η) * ∑ k ∈ Ico k0 (Fintype.card V + 1),
      ∑ y, Ps G d (2 ^ k) x y * Vs G d A M (2 ^ (k - 2)) y, ?_, ?_, ?_⟩
  · intro x
    exact mul_nonneg (by linarith) (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (c6_Ps_nonneg G d _ x y) (c6_Vs_nonneg G d A M _ y))
  · intro x
    have hS : Ico k0 (Fintype.card V + 1) ⊆ Ico 2 (Fintype.card V + 2) := fun k hk => by
      simp only [Finset.mem_Ico] at hk ⊢
      omega
    have h1 := c6_pot_PV G hCg (fun k x z => hgps V G hdeg k x z) A M
      (Ico k0 (Fintype.card V + 1)) hS x
    have h2 := hpot V G hdeg x
    have hε' : C₇ * B ^ (-η) * (4 * (Cg * Cpot + 1)) ≤ ε := by
      rwa [le_div_iff₀ (by positivity)] at hBε
    have hP : 0 ≤ C₇ * B ^ (-η) * (Cg * Cpot) := by positivity
    calc ∑ y, Walks.greenFn G d x y * (2 * C₇ * B ^ (-η) * ∑ k ∈ Ico k0 (Fintype.card V + 1),
            ∑ z, Ps G d (2 ^ k) y z * Vs G d A M (2 ^ (k - 2)) z)
        = 2 * C₇ * B ^ (-η) * ∑ y, Walks.greenFn G d x y * ∑ k ∈ Ico k0 (Fintype.card V + 1),
            ∑ z, Ps G d (2 ^ k) y z * Vs G d A M (2 ^ (k - 2)) z := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by ring
      _ ≤ 2 * C₇ * B ^ (-η) * (Cg * Cpot) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hCg)) (by linarith)
      _ ≤ ε := by nlinarith
  · intro x
    have hsplit : Vfun G d A M x ≤ ∑ k ∈ range k0, Vs G d A M (2 ^ k) x +
        ∑ k ∈ Ico k0 (Fintype.card V + 1), Vs G d A M (2 ^ k) x := by
      unfold Vfun
      by_cases hk : k0 ≤ Fintype.card V + 1
      · rw [Finset.sum_range_add_sum_Ico _ hk]
      · have h1 : ∑ k ∈ range (Fintype.card V + 1), Vs G d A M (2 ^ k) x ≤
            ∑ k ∈ range k0, Vs G d A M (2 ^ k) x :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
            fun k _ _ => c6_Vs_nonneg G d A M _ x
        have h2 : ∑ k ∈ Ico k0 (Fintype.card V + 1), Vs G d A M (2 ^ k) x = 0 := by
          rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty]
        linarith
    have htail : ∑ k ∈ Ico k0 (Fintype.card V + 1), Vs G d A M (2 ^ k) x ≤
        2 * C₇ * B ^ 2 * ∑ k ∈ Ico k0 (Fintype.card V + 1), (us G d (2 ^ k) x - uId G d (2 ^ k) x) +
        2 * C₇ * B ^ (-η) * ∑ k ∈ Ico k0 (Fintype.card V + 1),
          ∑ y, Ps G d (2 ^ k) x y * Vs G d A M (2 ^ (k - 2)) y := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk' := Finset.mem_Ico.1 hk
      exact hstep B hB1 hBθ k (by omega) (hIdB k (by omega)) V G hdeg x
    have hWsub : ∑ k ∈ Ico k0 (Fintype.card V + 1), (us G d (2 ^ k) x - uId G d (2 ^ k) x) ≤
        ∑ k ∈ Ico 2 (Fintype.card V + 2), (us G d (2 ^ k) x - uId G d (2 ^ k) x) :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => by
          simp only [Finset.mem_Ico] at hk ⊢
          omega) fun k _ _ => sub_nonneg.2 (c6_uId_le_us G d _ x)
    have := mul_le_mul_of_nonneg_left hWsub hc1
    linarith

/-- The name requested by the prover task (same signature as `c6`). -/
theorem c6_proof {d : ℕ} (hd : 2 ≤ d) (A : ℝ) (hA : 0 < A)
    (H_c7 : C7Stmt d)
    (H_c8 : C8Stmt d)
    (H_gPs_le : GPsStmt d)
    (H_qs_bddAbove : QsBddStmt d) : ∃ M C : ℝ, 0 < M ∧ 0 ≤ C ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → (∀ x, 0 ≤ Vfun G d A M x) ∧ PotLe G d (Vfun G d A M) C) ∧
    ApproxCyc d (fun _V _ _ G _ (_ : Unit) => Vfun G d A M) :=
  c6 hd A hA H_c7 H_c8 H_gPs_le H_qs_bddAbove

/-- Bridge check: the node as its `Stmt` proposition (`C6Stmt`, SCClkRowsDefsStmt), from the
`may_assume` propositions. -/
theorem c6_asStmt {d : ℕ} (hd : 2 ≤ d) (H_c7 : C7Stmt d) (H_c8 : C8Stmt d) (H_gPs_le : GPsStmt d)
    (H_qs_bddAbove : QsBddStmt d) : C6Stmt d :=
  fun A hA => c6 hd A hA H_c7 H_c8 H_gPs_le H_qs_bddAbove

end NP
end SCClkRows
end CritFPTAS
