import CritFPTAS.CA1V2_P16_alt_agyR2_Peel
import CritFPTAS.CompT11

/-!
# CA-1 v2, P16 (`altAgyR2`). All-channel row bounds, class-1 envelopes, and unified continuation rate

Connects every concrete `D8` row channel (`altAgy.entryTotal`) to the name-indexed Schur
framework (`altNamed.Wone`, `altNamed.Paid1`, `altNamed.kernel`):

1. **`.fore` non-`stat` → `altNamed.Wone`** (`Wpr_le_Wfam`, `Wfam_le_Wone`,
   `entryTotal_fore_nonstat_le_Wone`): dominates every non-`stat` non-`.z4` `.fore` entry
   by `(d - 1) * n16_bonus * exp(D0.small * len / 2) * altNamed.Wone (Fin.rev piv)`.
2. **`.fore` `stat` explicit `Paid1` class-1 envelope** (`bStat`, `bStat_paid1`,
   `entryTotal_fore_stat_le_bStat`): explicitly constructs the span-discounted `stat`
   envelope paid by `zWord ≤ euStatic ≤ scoreB26` via `altAgy.stat_fore_bound`.
3. **`.fore` `.z4` sharp energy decay** (`z4DO_f_energy_le`, `entryTotal_fore_z4_energy_le`):
   proves `‖z4DO_f ... v‖ ≤ 6 * √(P8.energy ...)` unconditionally on `dom L₀` from
   `P8.descend` + `P8.ang_lip` (no `Z5DiskStmt` / `τ_Z6` needed).
4. **`.phys` / `.aux` / `.mat` non-`.z4` `(K6)` exponential decay at `η.1 ∈ indepSets`**
   (`tfeas_of_realize_indep`, `heatCoef_none_le_k6`, `arm_length_eq`,
   `entryTotal_short_nonz4_le_k6`): invokes `D0.proj6 hd ε h` (`K6All`, `C6 ≤ D0.reserve`)
   and `altAgy.outputConst d` to bound every short non-`.z4` entry with exponential decay
   `dpow (d - 1) (alphaK5T d (small hd ε) * (leg.length - 2))`.
5. **Unified continuation rate `thetaR2`** (`link_norm_early`, `thetaR2_lt_one`,
   `contPrice_le_thetaR2`, `stopRate_le_thetaR2`, `k6Rate_le_thetaR2`): shows
   `thetaR2 = max (altNamed.contPrice hd ε) (d⁻¹ * exp (D0.early hd ε)) < 1` simultaneously
   dominates W3 continuations, K5 `.stop` links (for ALL `ε > 0`, fixing the large-`ε`
   gap in `ε / 128` and the large-`d` gap `d^{-63/64} > thetaW d`), and K6 projection arms!
6. **Class-1 `Paid1` combinator** (`paid1_combine_three`): combines `bStat`, demand-row
   `bDemand`, and `.z4`-change `bZ4` into a single `Paid1` envelope `b`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgyR2
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words Predict P16 altNamed altAgy
open private P8.descend P8.active_nil from CritFPTAS.CA1V2_P8_Tree
open private P8.ang_lip from CritFPTAS.CA1V2_P8_Step
open private P8.sparse_energy P8.len_pos P8.depth_pos from CritFPTAS.CA1V2_P8

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-! ## 1. `.fore` non-`stat` bridge to `altNamed.Wone` -/

section ForeToWone
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "S_c" => (D0.stops hd ε h)

lemma statusAt_eq_observed (η : D6.Sample L₀ p x) :
    altNamed.statusAt hd Q ε h p x η = (D6.observed x L₀ p η).status := rfl

lemma Wpr_nonneg (w : Word d x.t) (η : D6.Sample L₀ p x)
    (i : (altAgy.auxSrc hd Q ε h x w (altNamed.statusAt hd Q ε h p x η)).ι) :
    0 ≤ (altAgy.auxSys hd Q ε h x w (altNamed.statusAt hd Q ε h p x η)).Wpr d
      (S_c).Kw (S_c).Cb (S_c).δW i (η.1, η.2.1) := by
  have hKw : 0 ≤ (S_c).Kw := zero_le_one.trans (D0.words hd ε).choose_spec.1
  have hCb : 0 ≤ (S_c).Cb := (D0.reserve_pos hd h).le
  unfold SCStops.Sys.Wpr
  refine add_nonneg (add_nonneg (mul_nonneg hKw ?_) (mul_nonneg hCb (abs_nonneg _))) (abs_nonneg _)
  refine add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) ?_
  exact sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (add_nonneg (abs_nonneg _) (abs_nonneg _))

lemma Wfam_nonneg (w : Word d x.t) (η : D6.Sample L₀ p x)
    (pv : Fin (x.t + 1)) (k : altAgy.AuxKey x.t) :
    0 ≤ (altAgy.auxSys hd Q ε h x w (altNamed.statusAt hd Q ε h p x η)).Wfam d
      (S_c).Kw (S_c).Cb (S_c).δW pv k (η.1, η.2.1) :=
  sum_nonneg fun i _ => Wpr_nonneg hd Q ε h p x w η i

/-- Every non-`stat` auxiliary slot price `Wpr` is bounded by its family sum `Wfam`. -/
theorem Wpr_le_Wfam (w : Word d x.t) (η : D6.Sample L₀ p x)
    (i : (altAgy.auxSrc hd Q ε h x w (altNamed.statusAt hd Q ε h p x η)).ι) :
    let X := altAgy.auxSys hd Q ε h x w (altNamed.statusAt hd Q ε h p x η)
    X.Wpr d (S_c).Kw (S_c).Cb (S_c).δW i (η.1, η.2.1) ≤
      X.Wfam d (S_c).Kw (S_c).Cb (S_c).δW (X.piv i) (X.win i) (η.1, η.2.1) := by
  dsimp only
  unfold SCStops.Sys.Wfam
  exact single_le_sum (fun j _ => Wpr_nonneg hd Q ε h p x w η j)
    (mem_filter.mpr ⟨mem_univ i, rfl, rfl⟩)

/-- Every family sum `Wfam` at name `j : Fin x.t` and window key `k` is bounded by
`exp(D0.small * len / 2) * altNamed.Wone j`. -/
theorem Wfam_le_Wone (w : Word d x.t) (η : D6.Sample L₀ p x)
    (j : Fin x.t) (k : altAgy.AuxKey x.t) :
    (altAgy.auxSys hd Q ε h x w (altNamed.statusAt hd Q ε h p x η)).Wfam d
        (S_c).Kw (S_c).Cb (S_c).δW (Fin.rev j).castSucc k (η.1, η.2.1) ≤
      Real.exp (D0.small hd ε * (k.1.1.val : ℝ) / 2) *
        altNamed.Wone hd Q ε h p x w η j := by
  set W := (altAgy.auxSys hd Q ε h x w (altNamed.statusAt hd Q ε h p x η)).Wfam d
    (S_c).Kw (S_c).Cb (S_c).δW (Fin.rev j).castSucc k (η.1, η.2.1)
  have hW0 : 0 ≤ W := Wfam_nonneg hd Q ε h p x w η _ k
  have hterm : Real.exp (-(D0.small hd ε * (k.1.1.val : ℝ))) * W ^ 2 ≤
      altNamed.envSq hd Q ε h p x w η (Fin.rev j).castSucc :=
    single_le_sum (f := fun k' : altAgy.AuxKey x.t =>
      Real.exp (-(D0.small hd ε * (k'.1.1.val : ℝ))) *
        (altAgy.auxSys hd Q ε h x w (altNamed.statusAt hd Q ε h p x η)).Wfam d
          (S_c).Kw (S_c).Cb (S_c).δW (Fin.rev j).castSucc k' (η.1, η.2.1) ^ 2)
      (fun _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (mem_univ k)
  have hsq : W ^ 2 ≤ Real.exp (D0.small hd ε * (k.1.1.val : ℝ)) *
      altNamed.envSq hd Q ε h p x w η (Fin.rev j).castSucc := by
    have hmul := mul_le_mul_of_nonneg_left hterm (Real.exp_pos (D0.small hd ε * (k.1.1.val : ℝ))).le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
    exact hmul
  have hrhs_sq : (Real.exp (D0.small hd ε * (k.1.1.val : ℝ) / 2) *
      altNamed.Wone hd Q ε h p x w η j) ^ 2 =
      Real.exp (D0.small hd ε * (k.1.1.val : ℝ)) *
        altNamed.envSq hd Q ε h p x w η (Fin.rev j).castSucc := by
    rw [mul_pow, ← Real.exp_nat_mul, altNamed.Wone,
      Real.sq_sqrt (altNamed.envSq_nonneg hd Q ε h p x w η _)]
    congr 2
    ring
  have hle_sq : W ^ 2 ≤ (Real.exp (D0.small hd ε * (k.1.1.val : ℝ) / 2) *
      altNamed.Wone hd Q ε h p x w η j) ^ 2 := hrhs_sq ▸ hsq
  have hrhs0 : 0 ≤ Real.exp (D0.small hd ε * (k.1.1.val : ℝ) / 2) *
      altNamed.Wone hd Q ε h p x w η j :=
    mul_nonneg (Real.exp_pos _).le (altNamed.Wone_nonneg hd Q ε h p x w η j)
  nlinarith [sq_nonneg (W - Real.exp (D0.small hd ε * (k.1.1.val : ℝ) / 2) *
    altNamed.Wone hd Q ε h p x w η j)]

/-- Direct link from any non-`stat` non-`.z4` `.fore` `entryTotal` to `altNamed.Wone`. -/
theorem entryTotal_fore_nonstat_le_Wone (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (c : List (Part d x.t)) (η : D6.Sample L₀ p x) (v : ℂ) (B : P7.Occ x c → D8.Mask d)
    (occ : P7.Occ x c)
    (hch : ((P7.ordered x c).get occ).2.1.ch = .fore)
    (hz : ((P7.ordered x c).get occ).2.1.term ≠ .z4)
    {i : D6.Index d x.t}
    (hi : D6.index x ((P7.ordered x c).get occ).1 ((P7.ordered x c).get occ).2 = some i)
    (hiL : i ∈ ConcreteD.rowsL (D6.auxiliary x w L₀ (D6.observed x L₀ p η).status))
    {j : Fin x.t}
    (hpiv : (D6.auxiliary x w L₀ (D6.observed x L₀ p η).status).F.pos i = (Fin.rev j).val) :
    ‖altAgy.entryTotal L₀ p x w c hd η v B occ‖ ≤
      ((d : ℝ) - 1) *
        (match ((P7.ordered x c).get occ).2.1.term with
          | .n16A r => Real.exp (-((S_c).δW * r))
          | .n16E r => Real.exp (-((S_c).δW * r))
          | _ => 1) *
        Real.exp (D0.small hd ε * (i.len : ℝ) / 2) *
        altNamed.Wone hd Q ε h p x w η j := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 := altAgy.entryTotal_fore_nonstat_le hd Q ε h p x w hw c η v B occ hch hz hi hiL
  dsimp only at h1
  let ii : (altAgy.auxSrc hd Q ε h x w (altNamed.statusAt hd Q ε h p x η)).ι := ⟨i, hiL⟩
  have h2 := Wpr_le_Wfam hd Q ε h p x w η ii
  dsimp only at h2
  have hpv_eq : (altAgy.auxSys hd Q ε h x w (altNamed.statusAt hd Q ε h p x η)).piv ii =
      (Fin.rev j).castSucc := by
    apply Fin.ext
    change min x.t ((D6.auxiliary x w L₀ (D6.observed x L₀ p η).status).F.pos i) = (Fin.rev j).val
    rw [hpiv, min_eq_right (Fin.rev j).isLt.le]
  rw [hpv_eq] at h2
  have h3 := Wfam_le_Wone hd Q ε h p x w η j
    ((altAgy.auxSys hd Q ε h x w (altNamed.statusAt hd Q ε h p x η)).win ii)
  have hlen_eq :
      ((altAgy.auxSys hd Q ε h x w (altNamed.statusAt hd Q ε h p x η)).win ii).1.1.val = i.len := rfl
  rw [hlen_eq] at h3
  have hfac_nn : 0 ≤ ((d : ℝ) - 1) *
      (match ((P7.ordered x c).get occ).2.1.term with
        | .n16A r => Real.exp (-((S_c).δW * r))
        | .n16E r => Real.exp (-((S_c).δW * r))
        | _ => 1) := by
    refine mul_nonneg (by linarith) ?_
    cases ((P7.ordered x c).get occ).2.1.term <;> positivity
  calc ‖altAgy.entryTotal L₀ p x w c hd η v B occ‖
      ≤ ((d : ℝ) - 1) * _ *
          (altAgy.auxSys hd Q ε h x w (D6.observed x L₀ p η).status).Wpr d
            (S_c).Kw (S_c).Cb (S_c).δW ii (η.1, η.2.1) := h1
    _ ≤ ((d : ℝ) - 1) * _ *
          (Real.exp (D0.small hd ε * (i.len : ℝ) / 2) * altNamed.Wone hd Q ε h p x w η j) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) hfac_nn
    _ = _ := by rw [← mul_assoc]; rfl

end ForeToWone

/-! ## 2. Explicit `Paid1` class-1 envelope for `stat` `.fore` rows -/

section StatClass1
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "K₀" => (D6.Grid L₀ p x)
local notation "X₀" => (D6.hidden x L₀ p)
local notation "C₀" => (D0.obstacle hd ε)
local notation "f₀" => (altAgy.euStatic hd Q ε h p x)

lemma zWord_le_euStatic (w : Word d x.t) (a : D7.Cover L₀ p x)
    (q : Score.View hd Q ε h p x) :
    Probe2A5.zWord x.P (D0.path hd ε) w ≤ f₀ w a q := by
  unfold altAgy.euStatic SCStops.Sys.EU SCStops.Sys.n17score
  dsimp only
  let s := D6.statusOf x X₀ q.1.1
  let X := altAgy.auxSys hd Q ε h x w s
  have h1 : 0 ≤ Probe2A5.biasBare x.P w := Probe2A5.biasBare_nonneg x.P w
  have h2 : 0 ≤ ∑ i, Real.exp (-((D0.stops hd ε h).δ' * (X.spanK (X.win i) : ℝ))) *
      (X.dsc (D0.stops hd ε h).CB (D0.stops hd ε h).M (D0.stops hd ε h).Nst
        (D0.stops hd ε h).β (D0.stops hd ε h).κ (D0.stops hd ε h).κ₁ i (q.2.1, q.2.2) ^ 2 +
      ∑ g ∈ X.gaps i,
        X.Tsq (ConcreteEU4.u7m3_at (D0.stops hd ε h) (D0.stops_side hd h)).choose i g (q.2.1, q.2.2) +
      X.bstar i ^ 2 + X.extra i ^ 2) := by
    refine sum_nonneg fun i _ => mul_nonneg (Real.exp_pos _).le ?_
    refine add_nonneg (add_nonneg (add_nonneg (sq_nonneg _) ?_) (sq_nonneg _)) (sq_nonneg _)
    exact sum_nonneg fun g _ => sum_nonneg fun r _ =>
      mul_nonneg (Real.exp_pos _).le (Real.iSup_nonneg fun _ => sq_nonneg _)
  have h3 : 0 ≤ ∑ i, Real.exp (-((D0.stops hd ε h).ε' * (X.mW i : ℝ))) *
      (X.Bn d i (q.2.1, q.2.2) ^ 2 + X.Jn d i (q.2.1, q.2.2) ^ 2 +
       ∑ r ∈ range (X.R i),
         Real.exp ((D0.stops hd ε h).κ'' * r) *
           (X.An i r (q.2.1, q.2.2) ^ 2 + |X.En i r (q.2.1, q.2.2)|)) := by
    refine sum_nonneg fun i _ => mul_nonneg (Real.exp_pos _).le ?_
    exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (sum_nonneg fun r _ => mul_nonneg (Real.exp_pos _).le (add_nonneg (sq_nonneg _) (abs_nonneg _)))
  change Probe2A5.zWord x.P (D0.path hd ε) w ≤
    Probe2A5.zWord x.P (D0.path hd ε) w + Probe2A5.biasBare x.P w + _ + _
  linarith

theorem zWord_le_scoreB26 (w : Word d x.t) (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x) :
    Probe2A5.zWord x.P (D0.path hd ε) w ≤
      scoreB26 K₀ x.P X₀ (pay hd Q ε h p x f₀) C₀ w η a :=
  (zWord_le_euStatic hd Q ε h p x w a (Score.view hd Q ε h p x η)).trans
    (altNamed.euStatic_le_score hd Q ε h p x w η a)

/-- Normalization constant for the span-discounted `stat` class-1 envelope. -/
def statConst : ℝ :=
  D0.reserve hd ε h / (1 - Real.exp (-(D0.small hd ε))) ^ 2

theorem statConst_pos : 0 < statConst hd ε h := by
  have h1 : Real.exp (-(D0.small hd ε)) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (D0.small_pos hd h))
  have h2 : 0 < 1 - Real.exp (-(D0.small hd ε)) := by linarith
  have h3 := D0.reserve_pos hd h
  unfold statConst
  positivity

open Classical in
/-- Count of auxiliary `stat` rows at window `(m₁, o₁)` whose pivot is `(Fin.rev j).val`. -/
def statCount (w : Word d x.t) (η : D6.Sample L₀ p x) (j : Fin x.t) (m₁ o₁ : ℕ) : ℕ :=
  ((ConcreteD.rowsV d x.t 1 (D0.roles d)).filter fun i =>
    (D6.auxiliary x w L₀ (D6.observed x L₀ p η).status).stat i = true ∧
    i.len = m₁ ∧ i.off = o₁ ∧
    (D6.auxiliary x w L₀ (D6.observed x L₀ p η).status).F.pos i = (Fin.rev j).val).card

/-- Explicit class-1 envelope paying every span-discounted `stat` `.fore` row. -/
def bStat (w : Word d x.t) (η : D6.Sample L₀ p x) (j : Fin x.t) : ℝ :=
  Real.sqrt ((statConst hd ε h)⁻¹ *
    ∑ m₁ ∈ range (x.t + 2), ∑ o₁ ∈ range (m₁ + 1),
      Real.exp (-(2 * D0.small hd ε * (m₁ : ℝ))) * (statCount hd Q ε h p x w η j m₁ o₁ : ℝ))

lemma bStat_nonneg (w : Word d x.t) (η : D6.Sample L₀ p x) (j : Fin x.t) :
    0 ≤ bStat hd Q ε h p x w η j := Real.sqrt_nonneg _

/-- **`bStat` is a genuine `altNamed.Paid1` class-1 envelope** (its square sum is paid
directly by `zWord ≤ scoreB26` via `altAgy.stat_fore_bound`). -/
theorem bStat_paid1 (ht : 1 ≤ x.t) (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x) :
    altNamed.Paid1 hd Q ε h p x w η a (bStat hd Q ε h p x w η) := by
  classical
  refine ⟨bStat_nonneg hd Q ε h p x w η, ?_⟩
  have hCpos := statConst_pos hd ε h
  have hsq (j : Fin x.t) : bStat hd Q ε h p x w η j ^ 2 =
      (statConst hd ε h)⁻¹ * ∑ m₁ ∈ range (x.t + 2), ∑ o₁ ∈ range (m₁ + 1),
        Real.exp (-(2 * D0.small hd ε * (m₁ : ℝ))) * (statCount hd Q ε h p x w η j m₁ o₁ : ℝ) :=
    Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hCpos.le)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)))
  simp_rw [hsq]
  rw [← Finset.mul_sum]
  have hcard_sum (m₁ o₁ : ℕ) :
      (∑ j : Fin x.t, (statCount hd Q ε h p x w η j m₁ o₁ : ℝ)) ≤
        (((ConcreteD.rowsV d x.t 1 (D0.roles d)).filter fun i =>
          (D6.auxiliary x w L₀ (D6.observed x L₀ p η).status).stat i = true ∧
          i.len = m₁ ∧ i.off = o₁).card : ℝ) := by
    let S := (ConcreteD.rowsV d x.t 1 (D0.roles d)).filter fun i =>
      (D6.auxiliary x w L₀ (D6.observed x L₀ p η).status).stat i = true ∧
      i.len = m₁ ∧ i.off = o₁
    have hnat : ∑ j : Fin x.t, statCount hd Q ε h p x w η j m₁ o₁ ≤ S.card := by
      have hdisj : ((univ : Finset (Fin x.t)) : Set (Fin x.t)).PairwiseDisjoint fun j =>
          S.filter fun i =>
            (D6.auxiliary x w L₀ (D6.observed x L₀ p η).status).F.pos i = (Fin.rev j).val := by
        intro j₁ _ j₂ _ hne
        refine disjoint_left.mpr fun i hi₁ hi₂ => hne ?_
        have h1 := (mem_filter.mp hi₁).2
        have h2 := (mem_filter.mp hi₂).2
        exact Fin.rev_injective (Fin.ext (h1.symm.trans h2))
      have hsub : (univ : Finset (Fin x.t)).biUnion (fun j =>
          S.filter fun i =>
            (D6.auxiliary x w L₀ (D6.observed x L₀ p η).status).F.pos i = (Fin.rev j).val) ⊆ S :=
        biUnion_subset.mpr fun j _ => filter_subset _ _
      have heq (j : Fin x.t) : statCount hd Q ε h p x w η j m₁ o₁ =
          (S.filter fun i =>
            (D6.auxiliary x w L₀ (D6.observed x L₀ p η).status).F.pos i = (Fin.rev j).val).card := by
        unfold statCount
        congr 1
        ext i
        simp only [S, mem_filter]
        tauto
      simp_rw [heq]
      rw [← card_biUnion hdisj]
      exact card_le_card hsub
    exact_mod_cast hnat
  have hswap :
      (∑ j : Fin x.t, ∑ m₁ ∈ range (x.t + 2), ∑ o₁ ∈ range (m₁ + 1),
        Real.exp (-(2 * D0.small hd ε * (m₁ : ℝ))) * (statCount hd Q ε h p x w η j m₁ o₁ : ℝ)) =
      ∑ m₁ ∈ range (x.t + 2), ∑ o₁ ∈ range (m₁ + 1),
        Real.exp (-(2 * D0.small hd ε * (m₁ : ℝ))) *
          ∑ j : Fin x.t, (statCount hd Q ε h p x w η j m₁ o₁ : ℝ) := by
    rw [Finset.sum_comm]
    refine sum_congr rfl fun m₁ _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun o₁ _ => ?_
    rw [Finset.mul_sum]
  rw [hswap]
  set Z := Probe2A5.zWord x.P (D0.path hd ε) w
  have hZ0 : 0 ≤ Z := Score.z_nonneg hd ε x w
  have hbound :
      (∑ m₁ ∈ range (x.t + 2), ∑ o₁ ∈ range (m₁ + 1),
        Real.exp (-(2 * D0.small hd ε * (m₁ : ℝ))) *
          ∑ j : Fin x.t, (statCount hd Q ε h p x w η j m₁ o₁ : ℝ)) ≤
      D0.reserve hd ε h * Z *
        ∑ m₁ ∈ range (x.t + 2), ((m₁ : ℝ) + 1) * Real.exp (-(D0.small hd ε)) ^ m₁ := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun m₁ _ => ?_
    have hinner :
        (∑ o₁ ∈ range (m₁ + 1), Real.exp (-(2 * D0.small hd ε * (m₁ : ℝ))) *
          ∑ j : Fin x.t, (statCount hd Q ε h p x w η j m₁ o₁ : ℝ)) ≤
        ∑ _o₁ ∈ range (m₁ + 1), Real.exp (-(2 * D0.small hd ε * (m₁ : ℝ))) *
          (D0.reserve hd ε h * Real.exp (D0.small hd ε * (m₁ : ℝ)) * Z) := by
      refine sum_le_sum fun o₁ _ => mul_le_mul_of_nonneg_left
        ((hcard_sum m₁ o₁).trans (altAgy.stat_fore_bound hd Q ε h x ht w hw
          (D6.observed x L₀ p η) m₁ o₁).2) (Real.exp_pos _).le
    refine hinner.trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul, ← Real.exp_nat_mul]
    have hexp : Real.exp (-(2 * D0.small hd ε * (m₁ : ℝ))) *
        Real.exp (D0.small hd ε * (m₁ : ℝ)) = Real.exp ((m₁ : ℝ) * -(D0.small hd ε)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    push_cast
    calc ((m₁ : ℝ) + 1) * (Real.exp (-(2 * D0.small hd ε * (m₁ : ℝ))) *
            (D0.reserve hd ε h * Real.exp (D0.small hd ε * (m₁ : ℝ)) * Z))
        = D0.reserve hd ε h * Z * (((m₁ : ℝ) + 1) *
            (Real.exp (-(2 * D0.small hd ε * (m₁ : ℝ))) * Real.exp (D0.small hd ε * (m₁ : ℝ)))) := by ring
      _ = D0.reserve hd ε h * Z * (((m₁ : ℝ) + 1) * Real.exp ((m₁ : ℝ) * -(D0.small hd ε))) := by rw [hexp]
  have hgeom : ∑ m₁ ∈ range (x.t + 2), ((m₁ : ℝ) + 1) * Real.exp (-(D0.small hd ε)) ^ m₁ ≤
      1 / (1 - Real.exp (-(D0.small hd ε))) ^ 2 :=
    altNamed.sum_succ_pow_le (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (D0.small_pos hd h))) (x.t + 2)
  have htotal : (statConst hd ε h)⁻¹ *
      (∑ m₁ ∈ range (x.t + 2), ∑ o₁ ∈ range (m₁ + 1),
        Real.exp (-(2 * D0.small hd ε * (m₁ : ℝ))) *
          ∑ j : Fin x.t, (statCount hd Q ε h p x w η j m₁ o₁ : ℝ)) ≤ Z := by
    calc (statConst hd ε h)⁻¹ * _
        ≤ (statConst hd ε h)⁻¹ * (D0.reserve hd ε h * Z *
            (1 / (1 - Real.exp (-(D0.small hd ε))) ^ 2)) :=
          mul_le_mul_of_nonneg_left (hbound.trans (mul_le_mul_of_nonneg_left hgeom
            (mul_nonneg (D0.reserve_pos hd h).le hZ0))) (inv_nonneg.mpr hCpos.le)
      _ = (statConst hd ε h)⁻¹ * statConst hd ε h * Z := by
          unfold statConst; ring
      _ = Z := by rw [inv_mul_cancel₀ hCpos.ne', one_mul]
  exact htotal.trans (zWord_le_scoreB26 hd Q ε h p x w η a)

/-- Every span-discounted `stat` `.fore` `entryTotal` is bounded by
`(d - 1) * √(statConst) * bStat j`. -/
theorem entryTotal_fore_stat_le_bStat (ht : 1 ≤ x.t) (w : Word d x.t)
    (hw : (x.P.bareRun w).isSome) (c : List (Part d x.t)) (η : D6.Sample L₀ p x)
    (v : ℂ) (B : P7.Occ x c → D8.Mask d) (occ : P7.Occ x c)
    (hch : ((P7.ordered x c).get occ).2.1.ch = .fore)
    (hz : ((P7.ordered x c).get occ).2.1.term ≠ .z4)
    {i : D6.Index d x.t}
    (hi : D6.index x ((P7.ordered x c).get occ).1 ((P7.ordered x c).get occ).2 = some i)
    (hiV : i ∈ ConcreteD.rowsV d x.t 1 (D0.roles d))
    (hst_act : (D6.actual x w L₀ (D6.observed x L₀ p η).status).stat i = true)
    (hst_aux : (D6.auxiliary x w L₀ (D6.observed x L₀ p η).status).stat i = true)
    {j : Fin x.t}
    (hpiv : (D6.auxiliary x w L₀ (D6.observed x L₀ p η).status).F.pos i = (Fin.rev j).val) :
    Real.exp (-(D0.small hd ε * (i.len : ℝ))) *
        ‖altAgy.entryTotal L₀ p x w c hd η v B occ‖ ≤
      ((d : ℝ) - 1) * Real.sqrt (statConst hd ε h) * bStat hd Q ε h p x w η j := by
  classical
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 := altAgy.entryTotal_fore_stat_le hd Q ε h p x ht w hw c η v B occ hch hz hi hst_act
  have hlen : i.len < x.t + 2 := altAgy.index_len_lt hiV
  have hoff : i.off < i.len + 1 := altAgy.index_off_lt hiV
  have hcnt : 1 ≤ statCount hd Q ε h p x w η j i.len i.off :=
    card_pos.mpr ⟨i, mem_filter.mpr ⟨hiV, hst_aux, rfl, rfl, hpiv⟩⟩
  have hterm : Real.exp (-(2 * D0.small hd ε * (i.len : ℝ))) ≤
      ∑ m₁ ∈ range (x.t + 2), ∑ o₁ ∈ range (m₁ + 1),
        Real.exp (-(2 * D0.small hd ε * (m₁ : ℝ))) * (statCount hd Q ε h p x w η j m₁ o₁ : ℝ) := by
    have hinner : Real.exp (-(2 * D0.small hd ε * (i.len : ℝ))) ≤
        ∑ o₁ ∈ range (i.len + 1),
          Real.exp (-(2 * D0.small hd ε * (i.len : ℝ))) *
            (statCount hd Q ε h p x w η j i.len o₁ : ℝ) := by
      have hge1 : (1 : ℝ) ≤ (statCount hd Q ε h p x w η j i.len i.off : ℝ) := by exact_mod_cast hcnt
      calc Real.exp (-(2 * D0.small hd ε * (i.len : ℝ)))
          ≤ Real.exp (-(2 * D0.small hd ε * (i.len : ℝ))) *
              (statCount hd Q ε h p x w η j i.len i.off : ℝ) :=
            le_mul_of_one_le_right (Real.exp_pos _).le hge1
        _ ≤ _ := single_le_sum
            (f := fun o₁ => Real.exp (-(2 * D0.small hd ε * (i.len : ℝ))) *
              (statCount hd Q ε h p x w η j i.len o₁ : ℝ))
            (fun _ _ => mul_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _))
            (mem_range.mpr hoff)
    exact hinner.trans (single_le_sum (f := fun m₁ => ∑ o₁ ∈ range (m₁ + 1),
      Real.exp (-(2 * D0.small hd ε * (m₁ : ℝ))) * (statCount hd Q ε h p x w η j m₁ o₁ : ℝ))
      (fun _ _ => sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _))
      (mem_range.mpr hlen))
  have hCpos := statConst_pos hd ε h
  have hexp_le : Real.exp (-(D0.small hd ε * (i.len : ℝ))) ≤
      Real.sqrt (statConst hd ε h) * bStat hd Q ε h p x w η j := by
    have hsq_eq : Real.exp (-(D0.small hd ε * (i.len : ℝ))) ^ 2 =
        Real.exp (-(2 * D0.small hd ε * (i.len : ℝ))) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hrhs_sq : (Real.sqrt (statConst hd ε h) * bStat hd Q ε h p x w η j) ^ 2 =
        ∑ m₁ ∈ range (x.t + 2), ∑ o₁ ∈ range (m₁ + 1),
          Real.exp (-(2 * D0.small hd ε * (m₁ : ℝ))) *
            (statCount hd Q ε h p x w η j m₁ o₁ : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hCpos.le, bStat,
        Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hCpos.le)
          (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
            mul_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _))),
        ← mul_assoc, mul_inv_cancel₀ hCpos.ne', one_mul]
    have hrhs0 : 0 ≤ Real.sqrt (statConst hd ε h) * bStat hd Q ε h p x w η j :=
      mul_nonneg (Real.sqrt_nonneg _) (bStat_nonneg hd Q ε h p x w η j)
    nlinarith [sq_nonneg (Real.exp (-(D0.small hd ε * (i.len : ℝ))) -
      Real.sqrt (statConst hd ε h) * bStat hd Q ε h p x w η j)]
  calc Real.exp (-(D0.small hd ε * (i.len : ℝ))) * ‖altAgy.entryTotal L₀ p x w c hd η v B occ‖
      ≤ Real.exp (-(D0.small hd ε * (i.len : ℝ))) * ((d : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ ≤ (Real.sqrt (statConst hd ε h) * bStat hd Q ε h p x w η j) * ((d : ℝ) - 1) :=
        mul_le_mul_of_nonneg_right hexp_le (by linarith)
    _ = ((d : ℝ) - 1) * Real.sqrt (statConst hd ε h) * bStat hd Q ε h p x w η j := by ring

end StatClass1

/-! ## 3. Sharp `.fore` `.z4` energy decay on `dom L₀` (no `Z5DiskStmt`) -/

section ForeZ4Energy
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

private lemma regRootsT0_empty_of_nil_not_mem {n L b : ℕ} (T : Probe2Layout.PTree n)
    (h0 : ([] : SC.Proj.Pos n) ∉ SCShort.regRootsT0 L b T) :
    SCShort.regRootsT0 L b T = ∅ := by
  have hcond : ¬ (1 ≤ L ∧ L + b + 2 ≤ T.mn) := by
    intro ⟨hL, hmn⟩
    apply h0
    simp only [SCShort.regRootsT0, List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq]
    refine ⟨([], Probe2Layout.PieceKind.regular), ⟨?_, rfl⟩, rfl⟩
    unfold SC.Phi.Layout2.layoutT0
    cases hm : T.mx with
    | zero =>
      have := Probe2Layout.PTree.mn_le_mx T
      omega
    | succ f =>
      unfold SC.Phi.Layout2.layoutAux
      rw [if_pos ⟨hL, hmn⟩]
      exact List.mem_cons_self ..
  apply eq_empty_of_forall_notMem
  intro v hv
  simp only [SCShort.regRootsT0, List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq] at hv
  obtain ⟨⟨u, pk⟩, ⟨hu, hpk⟩, _⟩ := hv
  subst hpk
  unfold SC.Phi.Layout2.layoutT0 at hu
  cases hm : T.mx with
  | zero =>
    rw [hm] at hu
    simp only [SC.Phi.Layout2.layoutAux, List.mem_singleton, Prod.mk.injEq,
      SC.Phi.Layout2.blockKind] at hu
    split_ifs at hu with hmn
    · have := Probe2Layout.PTree.mn_le_mx T
      omega
    · exact absurd hu.2 (by decide)
  | succ f =>
    rw [hm] at hu
    unfold SC.Phi.Layout2.layoutAux at hu
    rw [if_neg hcond] at hu
    simp at hu

private lemma shortAt_false_rows {n : ℕ} (b : ℕ) :
    ∀ (T : Probe2Layout.PTree n), SC.Proj.shortAt b T (fun _ => false) = T
  | .leaf => rfl
  | .node c => by
      simp only [SC.Proj.shortAt, Bool.false_eq_true, ↓reduceIte]
      congr 1; funext i; exact shortAt_false_rows b (c i)

private lemma tv_mem01_rows {d : ℕ} (hd : 2 ≤ d) (T : Probe2Layout.PTree (d - 1))
    (σ : SC.Proj.Pos (d - 1) → Bool) (v : SC.Proj.Pos (d - 1)) :
    0 ≤ SC.Proj.tv T σ v ∧ SC.Proj.tv T σ v ≤ 1 := by
  have hd' : 2 ≤ d - 1 + 1 := by omega
  have hs : ∀ r, 0 ≤ SC.Proj.sp σ r ∧ SC.Proj.sp σ r ≤ 1 := fun r => by
    unfold SC.Proj.sp SC.Proj.bv; split <;> norm_num
  exact SC.Proj.Bridge.occ_mem hd' T hs v

/-- **Sharp unconditional `.fore` `.z4` energy bound on `dom L₀`**:
`‖z4DO_f ... v‖ ≤ 6 * √(P8.energy (D8.decay L₀) (stopSet ...) [])` for EVERY sparse stop
mask `U` and EVERY `v ∈ dom L₀` (requiring neither `Z5DiskStmt` nor `τ_Z6`). -/
theorem z4DO_f_energy_le (a : D8.Request x) (U : D8.Mask d)
    (hs : P8.Sparse L₀ x a (D8.stopped L₀ x a U))
    (st σ : D8.Stops d) {v : ℂ} (hv : v ∈ dom L₀) :
    let L := (L₀).block.Lblk
    let b := (L₀).block.bblk
    let T := D8.T0D (D8.tree x a)
    let W : SC.Proj.Pos (d - 1) → ℝ := fun z => if z ∈ U then 1 else 0
    let θ : SC.Proj.Pos (d - 1) → ℝ := fun _ => 1
    ‖SCShort.z4DO_f L b T (D8.stopped L₀ x a U) st σ v‖ ≤
      6 * Real.sqrt (P8.energy (D8.decay L₀) (SCShort.stopSet L b T W θ) []) := by
  dsimp only
  let L := (L₀).block.Lblk
  let b := (L₀).block.bblk
  let T := D8.T0D (D8.tree x a)
  let W : SC.Proj.Pos (d - 1) → ℝ := fun z => if z ∈ U then 1 else 0
  let θ : SC.Proj.Pos (d - 1) → ℝ := fun _ => 1
  let f := SCShort.stoppedFn L b T W θ
  have hf : f = D8.stopped L₀ x a U := rfl
  rw [← hf]
  unfold SCShort.z4DO_f
  set E := P8.energy (D8.decay L₀) (SCShort.stopSet L b T W θ) []
  have hE0 : 0 ≤ E := P8.energy_nn _ _ _
  by_cases hreg : SC.Proj.isRegOf L b T f [] = true
  · obtain ⟨B, hr, hc, ht⟩ := P8.plan_budget hd Q ε h
    obtain ⟨t, hclose⟩ := ht v hv
    have hn : SCShort.OvOK L b T f none := by intro _ _ he; cases he
    have henergy := P8.sparse_energy x hd a U hs
    obtain ⟨y, hy⟩ := (P8.descend B (D8.decay L₀) hr (P8.len_pos hd Q ε h)
      (P8.depth_pos hd Q ε h) hc T W θ st σ none henergy hn hclose [] hreg
      (P8.active_nil (P8.len_pos hd Q ε h) T W θ none hn)).1
    have hsc : P8.scale B y ≤ 2 := by
      unfold P8.scale
      have hy0 := hy.real.1
      have hy1 := hy.real.2
      have hsq : Real.sqrt (y + B.s ^ 2) ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]
        nlinarith [B.hs, B.hs1]
      nlinarith [Real.sqrt_nonneg (y + B.s ^ 2)]
    have herr : ‖SCShort.z4f L b T f st none σ v [] - (y : ℂ)‖ ≤ 2 * Real.sqrt E := by
      refine hy.err.trans ?_
      rw [one_mul]
      have h1 : B.s * Real.sqrt E ≤ Real.sqrt E :=
        mul_le_of_le_one_left (Real.sqrt_nonneg E) B.hs1
      nlinarith [P8.scale_nn B hy.real, Real.sqrt_nonneg E, B.hs]
    have hang : |P8.angle y - P8.angle (SC.Proj.tf (SC.Proj.promAt T st) σ none [])| ≤
        2 * Real.sqrt E := by
      have hsq : (P8.angle y - P8.angle (SC.Proj.tf (SC.Proj.promAt T st) σ none [])) ^ 2 ≤
          (2 * Real.sqrt E) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hE0]
        norm_num
        exact hy.ang
      exact abs_le_of_sq_le_sq hsq (by positivity)
    have hdiff : ‖(y : ℂ) - (SC.Proj.tf (SC.Proj.promAt T st) σ none [] : ℂ)‖ ≤
        4 * Real.sqrt E := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact (P8.ang_lip hy.real hy.orig).trans (by linarith)
    calc ‖SCShort.z4f L b T f st none σ v [] - (SC.Proj.tf (SC.Proj.promAt T st) σ none [] : ℂ)‖
        = ‖(SCShort.z4f L b T f st none σ v [] - (y : ℂ)) +
            ((y : ℂ) - (SC.Proj.tf (SC.Proj.promAt T st) σ none [] : ℂ))‖ := by ring_nf
      _ ≤ ‖SCShort.z4f L b T f st none σ v [] - (y : ℂ)‖ +
            ‖(y : ℂ) - (SC.Proj.tf (SC.Proj.promAt T st) σ none [] : ℂ)‖ := norm_add_le _ _
      _ ≤ 2 * Real.sqrt E + 4 * Real.sqrt E := add_le_add herr hdiff
      _ = 6 * Real.sqrt E := by ring
  · have hval : SCShort.z4f L b T f st none σ v [] =
        (SC.Proj.tf (SC.Proj.actT b T f st) σ none [] : ℂ) := by
      simp only [SCShort.z4f, SCShort.z4fAux, hreg, Bool.false_eq_true, if_false]
    rw [hval, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    by_cases hst0 : ([] : SC.Proj.Pos (d - 1)) ∈ SCShort.stopSet L b T W θ
    · have hE1 : 1 ≤ E := P8.energy_stop (D8.decay L₀) (SCShort.stopSet L b T W θ) hst0
      have hsq1 : 1 ≤ Real.sqrt E := Real.one_le_sqrt.mpr hE1
      have h1 := tv_mem01_rows hd (SC.Proj.actT b T f st) σ []
      have h2 := tv_mem01_rows hd (SC.Proj.promAt T st) σ []
      simp only [SC.Proj.tf]
      have habs : |SC.Proj.tv (SC.Proj.actT b T f st) σ [] - SC.Proj.tv (SC.Proj.promAt T st) σ []| ≤ 1 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    · -- If `[] ∉ stopSet` and `isRegOf L b T f [] = false`, then `[] ∉ regRootsT0`, hence
      -- `regRootsT0 = ∅`, `stopSet = ∅`, `f = false`, and `actT = promAt`, so the difference is `0`.
      have hnil_not_reg : ([] : SC.Proj.Pos (d - 1)) ∉ SCShort.regRootsT0 L b T := by
        intro hmem
        apply hreg
        unfold SC.Proj.isRegOf
        rw [decide_eq_true_eq]
        have hlay : ([], Probe2Layout.PieceKind.regular) ∈ SC.Phi.Layout2.layoutT0 L b T := by
          simp only [SCShort.regRootsT0, List.mem_toFinset, List.mem_map, List.mem_filter,
            beq_iff_eq] at hmem
          obtain ⟨⟨u, pk⟩, ⟨hu, hpk⟩, rfl⟩ := hmem
          subst hpk; exact hu
        have hf0 : f [] = false := by simp [f, SCShort.stoppedFn, hst0]
        simp only [SC.Phi.Layout2.inheritLayout, List.mem_map, List.mem_filter]
        refine ⟨([], Probe2Layout.PieceKind.regular), ⟨hlay, ?_⟩, ?_⟩
        · simp only [Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq,
            not_and]
          intro r _ ⟨_, hpref⟩ heq
          exact heq (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hpref.length_le))
        · simp [hf0]
      have hrr : SCShort.regRootsT0 L b T = ∅ := regRootsT0_empty_of_nil_not_mem T hnil_not_reg
      have hf_false : f = fun _ => false := by
        funext z
        simp [f, SCShort.stoppedFn, SCShort.stopSet, hrr]
      rw [hf_false, SC.Proj.actT, shortAt_false_rows, sub_self, abs_zero]
      positivity

/-- Sharp energy bound on every `.fore` `.z4` `entryTotal` on `InterpLog.tube (L₀).K.rv`. -/
theorem entryTotal_fore_z4_energy_le (w : Word d x.t) (c : List (Part d x.t))
    (η : D6.Sample L₀ p x) {v : ℂ} (hv : v ∈ InterpLog.tube (L₀).K.rv)
    (B : P7.Occ x c → D8.Mask d) (j : P7.Occ x c)
    (hB : Readers.Concrete x w c hd Q ε h j (B j))
    (hch : ((P7.ordered x c).get j).2.1.ch = .fore)
    (hz : ((P7.ordered x c).get j).2.1.term = .z4) :
    let a := P7.reader x w c hd j
    let T := D8.T0D (D8.tree x a)
    let W : SC.Proj.Pos (d - 1) → ℝ := fun z => if z ∈ B j then 1 else 0
    ‖altAgy.entryTotal L₀ p x w c hd η v B j‖ ≤
      6 * ((d : ℝ) - 1) *
        Real.sqrt (P8.energy (D8.decay L₀)
          (SCShort.stopSet (L₀).block.Lblk (L₀).block.bblk T W (fun _ => 1)) []) := by
  dsimp only
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold altAgy.entryTotal
  rw [norm_mul]
  have hf := altAgy.unitFixedRow_z4_norm_le hd Q ε h p x w η ((P7.ordered x c).get j) hz
  split_ifs
  · have hchg : ‖altAgy.unitChange L₀ p x η (P7.reader x w c hd j) (B j) v‖ ≤
        6 * Real.sqrt (P8.energy (D8.decay L₀)
          (SCShort.stopSet (L₀).block.Lblk (L₀).block.bblk
            (D8.T0D (D8.tree x (P7.reader x w c hd j)))
            (fun z => if z ∈ B j then 1 else 0) (fun _ => 1)) []) := by
      have hch_r : (P7.reader x w c hd j).inc.1.ch = .fore := hch
      unfold altAgy.unitChange altAgy.unitAtDepth
      rw [hch_r]
      dsimp only
      by_cases hst : (D6.actual x (P7.reader x w c hd j).path L₀
          (D6.observed x L₀ p η).status).stat (P7.reader x w c hd j).idx = true
      · simp only [hst, ↓reduceIte, sub_self, norm_zero]
        positivity
      · simp only [hst, Bool.false_eq_true, ↓reduceIte]
        rw [mul_sub, sub_sub_cancel_left, norm_neg, norm_mul]
        have hvac := altAgy.vacancy_norm_le L₀ p x (P7.reader x w c hd j).path
          (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) (P7.reader x w c hd j).inc.1.pos
        exact (mul_le_mul hvac
          (z4DO_f_energy_le hd Q ε h x (P7.reader x w c hd j) (B j) hB.2.2 _ _
            ((P8.dom_tube hd Q ε h).2 hv)) (norm_nonneg _) zero_le_one).trans (by linarith)
    calc ‖altAgy.unitFixedRow L₀ p x w hd η ((P7.ordered x c).get j)‖ *
          ‖altAgy.unitChange L₀ p x η (P7.reader x w c hd j) (B j) v‖
        ≤ ((d : ℝ) - 1) * (6 * Real.sqrt _) :=
          mul_le_mul hf hchg (norm_nonneg _) (by linarith)
      _ = _ := by ring
  · rw [norm_one, mul_one]
    have h0 : altAgy.unitFixedRow L₀ p x w hd η ((P7.ordered x c).get j) = 0 := by
      classical
      unfold altAgy.unitFixedRow
      cases hi : D6.index x ((P7.ordered x c).get j).1 ((P7.ordered x c).get j).2 with
      | none => rfl
      | some idx =>
        simp only [hz, ↓reduceIte]
        rw [if_neg]
        · exact mul_zero _
        · intro hact
          rename_i hna
          exact hna (mem_filter.mpr ⟨mem_univ j, hact⟩)
    rw [h0, norm_zero]
    have : 0 ≤ (d : ℝ) - 1 := by linarith
    positivity

end ForeZ4Energy

/-! ## 4. `.phys` / `.aux` / `.mat` non-`.z4` `(K6)` exponential decay at `η.1 ∈ indepSets` -/

section ShortK6
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "K₀" => (D6.Grid L₀ p x)

lemma nodes_promAt_subset {n : ℕ} :
    ∀ (T : Probe2Layout.PTree n) (st : SC.Proj.Pos n → Bool),
      SC.Proj.nodes (SC.Proj.promAt T st) ⊆ SC.Proj.nodes T
  | .leaf, _ => Subset.rfl
  | .node c, st => by
      unfold SC.Proj.promAt
      split_ifs
      · exact empty_subset _
      · intro z hz
        simp only [SC.Proj.nodes, mem_insert, mem_biUnion, mem_univ, true_and, mem_image] at hz ⊢
        rcases hz with rfl | ⟨i, y, hy, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨i, y, nodes_promAt_subset (c i) (fun δ => st (i :: δ)) hy, rfl⟩

/-- Any graph independent set `σ ∈ indepSets x.P.G x.P.S` pulls back to a feasible tree
spin assignment `SC.Proj.TFeas (promAt (T0D D) st) (decide (D.u ∈ σ)) (sigTD D σ)` on every
realized slot tree `D`. -/
theorem tfeas_of_realize_indep (D : D8.SlotD x.V d)
    (hR : CompT11.IsRealize x.P.GS D.u (D8.T0D D) (CompT11.layLab D.c))
    (st : SC.Proj.Pos (d - 1) → Bool)
    {σ : Finset x.V} (hσ : σ ∈ indepSets x.P.G x.P.S) :
    SC.Proj.TFeas (SC.Proj.promAt (D8.T0D D) st) (decide (D.u ∈ σ)) (D8.sigTD D σ) := by
  have hind : IsIndep x.P.G σ := (mem_filter.mp hσ).2
  have hgs_adj {a b : x.V} (hab : x.P.GS.Adj a b) : x.P.G.Adj a b := hab.1
  constructor
  · intro hu
    have hu' : D.u ∈ σ := of_decide_eq_true hu
    unfold D8.sigTD SC.Proj.pullS
    cases hl : CompT11.layLab D.c [] with
    | none => rfl
    | some v =>
      have hadj : x.P.G.Adj D.u v := hgs_adj (hR.2.1 v hl)
      exact decide_eq_false fun hv => hind D.u hu' v hv hadj
  · intro γ hγ i hγ_occ
    have hγT : γ ∈ SC.Proj.nodes (D8.T0D D) := nodes_promAt_subset (D8.T0D D) st hγ
    unfold D8.sigTD SC.Proj.pullS at hγ_occ ⊢
    cases hl1 : CompT11.layLab D.c γ with
    | none => simp [hl1] at hγ_occ
    | some v =>
      rw [hl1] at hγ_occ
      have hv : v ∈ σ := of_decide_eq_true hγ_occ
      cases hl2 : CompT11.layLab D.c (γ ++ [i]) with
      | none => rfl
      | some w =>
        have hadj : x.P.G.Adj v w := hgs_adj (hR.2.2.1 γ hγT i v w hl1 hl2)
        exact decide_eq_false fun hw => hind v hv w hw hadj

lemma proj6_const_le_reserve : (D0.proj6 hd ε h).choose ≤ D0.reserve hd ε h := by
  have hd2 : (1 : ℝ) ≤ (d : ℝ) + 2 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hpow : (1 : ℝ) ≤ ((d : ℝ) + 2) ^ D0.padding hd ε := one_le_pow₀ hd2
  have hs := D0.small_pos hd h
  have h1 : (D0.proj6 hd ε h).choose ≤
      1 + |D0.proj5 hd ε| + |(D0.proj6 hd ε h).choose| + |(D0.layout hd ε).BZ12| +
      |(D0.words hd ε).choose| + |D0.coeff3 hd (D0.small hd ε)| + 1 / D0.small hd ε := by
    linarith [le_abs_self (D0.proj6 hd ε h).choose, abs_nonneg (D0.proj5 hd ε),
      abs_nonneg (D0.layout hd ε).BZ12, abs_nonneg (D0.words hd ε).choose,
      abs_nonneg (D0.coeff3 hd (D0.small hd ε)), one_div_nonneg.mpr hs.le]
  unfold D0.reserve
  exact h1.trans (le_mul_of_one_le_right (by linarith [(D0.proj6 hd ε h).choose_spec.1]) hpow)

/-- `(K6)` exponential decay on `altAgy.heatCoef` at `s = none` for every balanced realized
slot tree and every `σ ∈ indepSets x.P.G x.P.S`, with constant `D0.reserve hd ε h`. -/
theorem heatCoef_none_le_k6 (D : D8.SlotD x.V d)
    (hbal : Probe2Layout.PTree.Balanced 4 (D8.T0D D))
    (hR : CompT11.IsRealize x.P.GS D.u (D8.T0D D) (CompT11.layLab D.c))
    (pins : D8.Mask d) {σ : Finset x.V} (hσ : σ ∈ indepSets x.P.G x.P.S)
    (g : Option ℕ) (z : SC.Proj.Pos (d - 1)) (pm : D8.Dart x → Bool) :
    ‖altAgy.heatCoef hd Q ε h p x D none pins σ g z pm‖ ≤
      D0.reserve hd ε h * SC.Proj.dpow (d - 1) (ConcreteCA1.L.alphaK5T d (D0.small hd ε) * z.length) := by
  have hk6 := (D0.proj6 hd ε h).choose_spec.2
  have hC6 : (D0.proj6 hd ε h).choose ≤ D0.reserve hd ε h := proj6_const_le_reserve hd ε h
  have hStop : SC.Proj.StopOK (K₀).Lblk (K₀).bblk (D8.T0D D) (fun _ => false) := by
    intro r hr; simp at hr
  let st := D8.marks x D (pins ∪ D8.terminals x K₀ D none)
    (fun e => if e.2 = D8.zVD D z then false else pm e)
  have hfeas : SC.Proj.TFeas (SC.Proj.actT (K₀).bblk (D8.T0D D) (fun _ => false) st)
      (decide (D.u ∈ σ)) (D8.sigTD D σ) := by
    rw [SC.Proj.actT, shortAt_false_rows]
    exact tfeas_of_realize_indep x D hR st hσ
  have hL_eq : (K₀).Lblk = D0.len d (D0.small hd ε) := rfl
  have hb_eq : (K₀).bblk = ConcreteCA1.L.bblkT d (D0.small hd ε) := rfl
  unfold altAgy.heatCoef
  dsimp only [SCShort.z4KOrig]
  cases g with
  | none =>
    rw [Complex.norm_real, Real.norm_eq_abs]
    have h1 := hk6.1 (D8.T0D D) hbal (fun _ => false) hStop st (decide (D.u ∈ σ))
      (D8.sigTD D σ) hfeas z
    simp only [SC.Proj.actT, shortAt_false_rows, hL_eq, hb_eq] at h1 ⊢
    exact h1.trans (mul_le_mul_of_nonneg_right hC6 (SC.Proj.dpow_nonneg _ _))
  | some g0 =>
    rw [Complex.norm_real, Real.norm_eq_abs]
    unfold SC.Proj.k4C
    have hfalse : (fun _ : SC.Proj.Pos (d - 1) => (false : Bool) = true) = fun _ => False := by
      funext _; simp
    cases hc : SC.Phi.K4.k4case2 (K₀).Lblk (K₀).bblk (K₀).Bbuf (K₀).omegaK4 g0
        (D8.T0D D) D.J (fun _ => False) with
    | a =>
      simp only [abs_zero]
      exact mul_nonneg (D0.reserve_pos hd h).le (SC.Proj.dpow_nonneg _ _)
    | b | d =>
      have h1 := hk6.1 (D8.T0D D) hbal (fun _ => false) hStop st (decide (D.u ∈ σ))
        (D8.sigTD D σ) hfeas z
      simp only [SC.Proj.actT, shortAt_false_rows, hL_eq, hb_eq] at h1 ⊢
      exact h1.trans (mul_le_mul_of_nonneg_right hC6 (SC.Proj.dpow_nonneg _ _))
    | c =>
      have h1 := (hk6.2.2.1 (D8.T0D D) hbal (fun _ => false) hStop st (decide (D.u ∈ σ))
        (D8.sigTD D σ) hfeas (K₀).Bbuf (K₀).omegaK4 g0 D.J
        (by rw [hfalse]; exact hc) z).1
      simp only [SC.Proj.actT, shortAt_false_rows, hL_eq, hb_eq] at h1 ⊢
      exact h1.trans (mul_le_mul_of_nonneg_right hC6 (SC.Proj.dpow_nonneg _ _))

/-- Every tree position `z` matching `D8.arm x D z = some leg` has depth `z.length = leg.length - 2`. -/
theorem arm_length_eq (D : D8.SlotD x.V d) {z : SC.Proj.Pos (d - 1)} {leg : List ℕ}
    (h : D8.arm x D z = some leg) :
    leg.length = z.length + 2 := by
  unfold D8.arm at h
  obtain ⟨A, hA, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [List.length_map]
  unfold SCShort.armOf at hA
  dsimp only at hA
  cases hm : ((List.range (z.length + 1)).map (fun k => CompT11.layLab D.c (z.take k))).mapM id with
  | none => simp [hm] at hA
  | some vs =>
    simp only [hm, Option.some.injEq] at hA
    subst hA
    have hlen : ∀ (l : List (Option x.V)) (ys : List x.V), l.mapM id = some ys → ys.length = l.length := by
      intro l
      induction l with
      | nil => intro ys h0; simp at h0; subst h0; rfl
      | cons a l ih =>
        intro ys h0
        rw [List.mapM_cons] at h0
        cases a with
        | none => simp at h0
        | some v =>
          obtain ⟨v', h1, h2⟩ := Option.bind_eq_some_iff.mp h0
          simp only [Option.pure_def] at h2
          obtain ⟨vs', h3, h4⟩ := Option.bind_eq_some_iff.mp h2
          simp only [Option.some.injEq] at h4
          subst h4
          simp [ih vs' h3]
    have hvl := hlen _ vs hm
    simp only [List.length_map, List.length_range] at hvl
    simp [hvl]

/-- Complete `(K6)` exponential decay bound on any non-`.z4` `.phys`, `.aux`, or `.mat`
`entryTotal` at `η.1 ∈ indepSets x.P.G x.P.S`, exposing the exact constant
`4 * (d - 1) * outputConst d * D0.reserve hd ε h` and decay `dpow (d - 1) (alphaK5T * (leg.length - 2))`. -/
theorem entryTotal_short_nonz4_le_k6 (w : Word d x.t) (c : List (Part d x.t))
    (η : D6.Sample L₀ p x) (hη : η.1 ∈ indepSets x.P.G x.P.S)
    (v : ℂ) (B : P7.Occ x c → D8.Mask d) (occ : P7.Occ x c)
    (hch : ((P7.ordered x c).get occ).2.1.ch = .phys ∨
      ((P7.ordered x c).get occ).2.1.ch = .aux ∨
      ((P7.ordered x c).get occ).2.1.ch = .mat)
    (hz : ((P7.ordered x c).get occ).2.1.term ≠ .z4)
    {i : D6.Index d x.t}
    (hi : D6.index x ((P7.ordered x c).get occ).1 ((P7.ordered x c).get occ).2 = some i)
    (hbal : ∀ n, Probe2Layout.PTree.Balanced 4 (D8.T0D (D8.slot x w i n)))
    (hR : ∀ n, CompT11.IsRealize x.P.GS (D8.slot x w i n).u
      (D8.T0D (D8.slot x w i n)) (CompT11.layLab (D8.slot x w i n).c))
    {Narm : ℕ}
    (hcard : ∀ n, ((SC.Proj.nodes (D8.T0D (D8.slot x w i n))).filter
      fun z => D8.arm x (D8.slot x w i n) z =
        some (D4.mainLeg ((P7.ordered x c).get occ).2.1)).card ≤ Narm) :
    let e := (P7.ordered x c).get occ
    ‖altAgy.entryTotal L₀ p x w c hd η v B occ‖ ≤
      4 * ((d : ℝ) - 1) * (Narm : ℝ) * altAgy.outputConst d * D0.reserve hd ε h *
        SC.Proj.dpow (d - 1) (ConcreteCA1.L.alphaK5T d (D0.small hd ε) *
          ((D4.mainLeg e.2.1).length - 2 : ℕ)) := by
  dsimp only
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hna : occ ∉ P7.activeReaders L₀ p x w c hd
      (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) := by
    intro hm
    classical
    exact hz (mem_filter.mp hm).2.2.1
  rw [altAgy.entryTotal, if_neg hna, mul_one]
  set r := ((P7.ordered x c).get occ).2.1
  set M_k6 : ℝ := D0.reserve hd ε h *
    SC.Proj.dpow (d - 1) (ConcreteCA1.L.alphaK5T d (D0.small hd ε) *
      ((D4.mainLeg r).length - 2 : ℕ))
  have hM_nn : 0 ≤ M_k6 := mul_nonneg (D0.reserve_pos hd h).le (SC.Proj.dpow_nonneg _ _)
  have hA (n : ℕ) :
      ‖altAgy.unitAtDepth L₀ p x w η ((P7.ordered x c).get occ).1 r i n none‖ ≤
        (Narm : ℝ) * (2 * (altAgy.outputConst d * M_k6)) := by
    have h1 := altAgy.unitAtDepth_short_norm_le hd Q ε h p x w η
      ((P7.ordered x c).get occ).1 r hch i n none hM_nn (fun z _ hzA g pm => ?_)
    · dsimp only at h1
      have hcard_r : (((SC.Proj.nodes (D8.layout x K₀ (D8.slot x w i n) none)).filter
          fun z => D8.arm x (D8.slot x w i n) z = some (D4.mainLeg r)).card : ℝ) ≤ (Narm : ℝ) := by
        exact_mod_cast hcard n
      have halt : (if r.alt.isSome then (2 : ℝ) else 1) ≤ 2 := by split_ifs <;> norm_num
      refine h1.trans (mul_le_mul hcard_r (mul_le_mul_of_nonneg_right halt
        (mul_nonneg (altAgy.outputConst_nonneg d) hM_nn))
        (mul_nonneg (by split_ifs <;> norm_num) (mul_nonneg (altAgy.outputConst_nonneg d) hM_nn))
        (Nat.cast_nonneg _))
    · have hzlen : z.length = (D4.mainLeg r).length - 2 := by
        have := arm_length_eq x (D8.slot x w i n) hzA
        omega
      change ‖altAgy.heatCoef hd Q ε h p x (D8.slot x w i n) none _ η.1 g z pm‖ ≤ M_k6
      simpa only [M_k6, hzlen] using
        heatCoef_none_le_k6 hd Q ε h p x (D8.slot x w i n) (hbal n) (hR n) _ hη g z pm
  have hfix := altAgy.unitFixedRow_short_norm_le hd Q ε h p x w η
    ((P7.ordered x c).get occ) hch hz hi
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num)
      (mul_nonneg (altAgy.outputConst_nonneg d) hM_nn))) hA
  have hst : (if r.term = .static then (1 : ℝ) else 2) ≤ 2 := by split_ifs <;> norm_num
  have hfix' : ‖altAgy.unitFixedRow L₀ p x w hd η ((P7.ordered x c).get occ)‖ ≤
      ((d : ℝ) - 1) * ((if r.term = .static then (1 : ℝ) else 2) *
        ((Narm : ℝ) * (2 * (altAgy.outputConst d * M_k6)))) := hfix
  have hstep : ((d : ℝ) - 1) * ((if r.term = .static then (1 : ℝ) else 2) *
      ((Narm : ℝ) * (2 * (altAgy.outputConst d * M_k6)))) ≤
      ((d : ℝ) - 1) * (2 * ((Narm : ℝ) * (2 * (altAgy.outputConst d * M_k6)))) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hst (mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (by norm_num) (mul_nonneg (altAgy.outputConst_nonneg d) hM_nn))))
      (by linarith)
  exact hfix'.trans (hstep.trans (le_of_eq (by dsimp only [M_k6]; ring)))

end ShortK6

/-! ## 5. Unified continuation price `thetaR2` covering W3, K5 `.stop`, and K6 arms -/

section UnifiedContinuation
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

/-- Refined `P12.link_norm` using `D0.early hd ε` (valid uniformly for ALL `ε > 0`, even large
`ε`, because `D0.projection_loss` bounds the exponent loss by `D0.early ≤ log d / 64`). -/
theorem link_norm_early (D : D8.SlotD x.V d) (st : D8.Stops d) (σ : Finset x.V) (g : ℕ) :
    ‖D8.link x (D6.Grid L₀ p x) D none st σ g‖ ≤
      |D0.proj5 hd ε| * ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ g := by
  let α := ConcreteCA1.L.alphaK5T d (D0.small hd ε)
  let ω := ConcreteCA1.L.omegaT d (D0.early hd ε)
  let K := D6.Grid L₀ p x
  have hω : ω < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h5 := ConcreteCA1.L.blocks_spec_k5 hd (D0.small_pos hd h) K.Lblk (le_max_right _ _)
    K.bblk le_rfl K.Bbuf ω (ConcreteCA1.L.omegaT_pos hd (D0.early_pos hd h)).le hω
    g (D8.T0D D) (fun _ => false) (fun _ h' => by simp at h')
    st D.J (decide (D.u ∈ σ)) (D8.sigTD D σ)
  have hh : ‖D8.link x K D none st σ g‖ ≤
      D0.proj5 hd ε * (d : ℝ) ^ (-(α * (1 - ω) * g)) := by
    simp only [D8.link, SCShort.z4UOrig, Complex.norm_real, Real.norm_eq_abs]
    simp only [Bool.false_eq_true, SC.Proj.actT, shortAt_false_rows, SC.Proj.dpow,
      show d - 1 + 1 = d by omega] at h5
    exact h5
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hpow : ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ g =
      Real.exp ((-(Real.log d) + D0.early hd ε) * g) := by
    rw [mul_pow, ← Real.exp_nat_mul, ← Real.rpow_natCast (d : ℝ)⁻¹ g,
      Real.rpow_def_of_pos (inv_pos.mpr hd0), Real.log_inv, ← Real.exp_add]
    congr 1; ring
  rw [hpow]
  refine hh.trans (mul_le_mul (le_abs_self _) ?_ (by positivity) (abs_nonneg _))
  rw [Real.rpow_def_of_pos hd0, Real.exp_le_exp]
  have hloss := D0.projection_loss hd h
  have hmul := mul_le_mul_of_nonneg_right hloss (Nat.cast_nonneg (α := ℝ) g)
  dsimp only [α, ω]
  nlinarith

/-- Unified `< 1` continuation price dominating W3 continuations (`contPrice`), K5 `.stop`
links (`d⁻¹ * exp (D0.early)`), and K6 projection arms (`d^{-alphaK5T}`) for ALL `d ≥ 2`, `ε > 0`. -/
def thetaR2 : ℝ := max (altNamed.contPrice hd ε) ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε))

theorem thetaR2_pos : 0 < thetaR2 hd ε :=
  lt_of_lt_of_le (altNamed.contPrice_pos hd ε) (le_max_left _ _)

theorem stopBase_lt_one : (d : ℝ)⁻¹ * Real.exp (D0.early hd ε) < 1 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hlog : 0 < Real.log d := Real.log_pos (by linarith)
  have hearly : D0.early hd ε ≤ Real.log d / 64 :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hexp : Real.exp (D0.early hd ε) < d := by
    calc Real.exp (D0.early hd ε)
        ≤ Real.exp (Real.log d / 64) := Real.exp_le_exp.mpr hearly
      _ < Real.exp (Real.log d) := Real.exp_lt_exp.mpr (by linarith)
      _ = d := Real.exp_log hd0
  rw [inv_mul_eq_div, div_lt_one hd0]
  exact hexp

include h in
theorem thetaR2_lt_one : thetaR2 hd ε < 1 :=
  max_lt (altNamed.contPrice_lt_one hd ε h) (stopBase_lt_one hd ε)

theorem contPrice_le_thetaR2 : altNamed.contPrice hd ε ≤ thetaR2 hd ε :=
  le_max_left _ _

theorem stopBase_le_thetaR2 : (d : ℝ)⁻¹ * Real.exp (D0.early hd ε) ≤ thetaR2 hd ε :=
  le_max_right _ _

include h in
/-- Every `(K6)` arm decay `dpow (d - 1) (alphaK5T d (small hd ε) * m)` is dominated by
`thetaR2 ^ m`. -/
theorem k6Rate_le_thetaR2 (m : ℕ) :
    SC.Proj.dpow (d - 1) (ConcreteCA1.L.alphaK5T d (D0.small hd ε) * m) ≤
      thetaR2 hd ε ^ m := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hlog : 0 < Real.log d := Real.log_pos (by exact_mod_cast (show 1 < d by omega))
  have h1 : SC.Proj.dpow (d - 1) (ConcreteCA1.L.alphaK5T d (D0.small hd ε) * m) ≤
      ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ m := by
    have hpow : ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ m =
        Real.exp ((-(Real.log d) + D0.early hd ε) * m) := by
      rw [mul_pow, ← Real.exp_nat_mul, ← Real.rpow_natCast (d : ℝ)⁻¹ m,
        Real.rpow_def_of_pos (inv_pos.mpr hd0), Real.log_inv, ← Real.exp_add]
      congr 1; ring
    rw [SC.Proj.dpow, show d - 1 + 1 = d by omega, Real.rpow_def_of_pos hd0, hpow, Real.exp_le_exp]
    have hloss := D0.projection_loss hd h
    have hα0 : 0 ≤ ConcreteCA1.L.alphaK5T d (D0.small hd ε) := by
      unfold ConcreteCA1.L.alphaK5T
      have hs : D0.small hd ε ≤ Real.log d / 64 :=
        (D0.small_le_early hd h).trans ((min_le_left _ _).trans (min_le_right _ _))
      have : D0.small hd ε / (4 * Real.log d) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      linarith
    have hω0 : 0 ≤ ConcreteCA1.L.omegaT d (D0.early hd ε) :=
      (ConcreteCA1.L.omegaT_pos hd (D0.early_pos hd h)).le
    have hα_ge : ConcreteCA1.L.alphaK5T d (D0.small hd ε) *
        (1 - ConcreteCA1.L.omegaT d (D0.early hd ε)) ≤
        ConcreteCA1.L.alphaK5T d (D0.small hd ε) := by nlinarith
    have h2 : (1 - ConcreteCA1.L.alphaK5T d (D0.small hd ε)) * Real.log d ≤ D0.early hd ε := by
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) m)]
  exact h1.trans (pow_le_pow_left₀ (by positivity) (stopBase_le_thetaR2 hd ε) m)

/-- Every non-`.z4` `.stop` `entryTotal` is bounded by
`2 * (d - 1) * |D0.proj5 hd ε| * thetaR2 ^ g`, uniformly for ALL `ε > 0`. -/
theorem entryTotal_stop_nonz4_le_thetaR2 (w : Word d x.t) (c : List (Part d x.t))
    (η : D6.Sample L₀ p x) (v : ℂ) (B : P7.Occ x c → D8.Mask d) (occ : P7.Occ x c)
    (hch : ((P7.ordered x c).get occ).2.1.ch = .stop)
    (hz : ((P7.ordered x c).get occ).2.1.term ≠ .z4) :
    let e := (P7.ordered x c).get occ
    let g := D5.stopGap e.1.base e.2.1.pos
    ‖altAgy.entryTotal L₀ p x w c hd η v B occ‖ ≤
      2 * ((d : ℝ) - 1) * |D0.proj5 hd ε| * thetaR2 hd ε ^ g := by
  dsimp only
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hna : occ ∉ P7.activeReaders L₀ p x w c hd
      (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) := by
    intro hm
    classical
    exact hz (mem_filter.mp hm).2.2.1
  rw [altAgy.entryTotal, if_neg hna, mul_one]
  set e := (P7.ordered x c).get occ
  set g := D5.stopGap e.1.base e.2.1.pos
  have hRHS : 0 ≤ 2 * ((d : ℝ) - 1) * |D0.proj5 hd ε| * thetaR2 hd ε ^ g := by
    have : 0 ≤ (d : ℝ) - 1 := by linarith
    have := (thetaR2_pos hd ε).le
    positivity
  unfold altAgy.unitFixedRow
  cases hi : D6.index x e.1 e.2 with
  | none => simpa only [norm_zero] using hRHS
  | some i =>
    simp only [hz, if_false, norm_mul]
    have hm : ‖D8.multiplier x w e.2‖ ≤ (d : ℝ) - 1 := by
      unfold D8.multiplier
      split_ifs
      · rw [show (1 : ℂ) - (d : ℂ) = ((1 - (d : ℝ) : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
        linarith
      · simp; linarith
    have hA (n : ℕ) : ‖altAgy.unitAtDepth L₀ p x w η e.1 e.2.1 i n none‖ ≤
        |D0.proj5 hd ε| * thetaR2 hd ε ^ g := by
      unfold altAgy.unitAtDepth
      simp only [hch]
      exact (link_norm_early hd Q ε h p x _ _ _ g).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (stopBase_le_thetaR2 hd ε) g) (abs_nonneg _))
    have hnn : 0 ≤ |D0.proj5 hd ε| * thetaR2 hd ε ^ g :=
      mul_nonneg (abs_nonneg _) (pow_nonneg (thetaR2_pos hd ε).le g)
    have hB : ‖altAgy.unitBefore L₀ p x w η e.1 e.2.1 i‖ ≤
        2 * (|D0.proj5 hd ε| * thetaR2 hd ε ^ g) := by
      unfold altAgy.unitBefore
      simp only [hch]
      cases ht : e.2.1.term with
      | static =>
        simp only [SC.KID.RowSplitKind.termVal]
        exact (hA _).trans (by linarith)
      | u4E h' j =>
        dsimp only
        split_ifs
        · simp only [SC.KID.RowSplitKind.termVal]
          split_ifs with h1 h2 h2
          · simp only [sub_self, norm_zero]; linarith
          · rw [sub_zero]; exact (norm_sub_le _ _).trans (by linarith [hA j, hA (j + 1)])
          · rw [zero_sub, norm_neg]; exact (norm_sub_le _ _).trans (by linarith [hA j, hA (j + 1)])
          · simp only [sub_self, norm_zero]; linarith
        · rw [norm_zero]; linarith
      | shortJ | n16A _ | n16E _ | u2lo | u2hi _ | z4 =>
        rw [norm_zero]; linarith
    calc ‖D8.multiplier x w e.2‖ * ‖altAgy.unitBefore L₀ p x w η e.1 e.2.1 i‖
        ≤ ((d : ℝ) - 1) * (2 * (|D0.proj5 hd ε| * thetaR2 hd ε ^ g)) :=
          mul_le_mul hm hB (norm_nonneg _) (by linarith)
      _ = _ := by ring

end UnifiedContinuation

/-! ## 6. Class-1 `Paid1` combinator (combining `stat`, demand rows, and `.z4` changes) -/

section Class1Combine
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

/-- Combines three class-1 `Paid1` envelopes (`bStat`, `.phys`/`.aux`/`.mat` demand envelope,
and `.z4`-change envelope) into a single `Paid1` envelope `b`, losing only a factor `√3`. -/
theorem paid1_combine_three (w : Word d x.t) (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x)
    {b₁ b₂ b₃ : Fin x.t → ℝ}
    (h1 : altNamed.Paid1 hd Q ε h p x w η a b₁)
    (h2 : altNamed.Paid1 hd Q ε h p x w η a b₂)
    (h3 : altNamed.Paid1 hd Q ε h p x w η a b₃) :
    ∃ b : Fin x.t → ℝ, altNamed.Paid1 hd Q ε h p x w η a b ∧
      (∀ j, b₁ j ≤ Real.sqrt 3 * b j) ∧
      (∀ j, b₂ j ≤ Real.sqrt 3 * b j) ∧
      (∀ j, b₃ j ≤ Real.sqrt 3 * b j) := by
  let b : Fin x.t → ℝ := fun j => Real.sqrt ((b₁ j ^ 2 + b₂ j ^ 2 + b₃ j ^ 2) / 3)
  have hnn (j : Fin x.t) : 0 ≤ (b₁ j ^ 2 + b₂ j ^ 2 + b₃ j ^ 2) / 3 := by positivity
  refine ⟨b, ⟨fun j => Real.sqrt_nonneg _, ?_⟩, fun j => ?_, fun j => ?_, fun j => ?_⟩
  · have hsq (j : Fin x.t) : b j ^ 2 = (b₁ j ^ 2 + b₂ j ^ 2 + b₃ j ^ 2) / 3 :=
      Real.sq_sqrt (hnn j)
    simp_rw [hsq]
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib]
    linarith [h1.2, h2.2, h3.2]
  · have : b₁ j ^ 2 ≤ (Real.sqrt 3 * b j) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sq_sqrt (hnn j)]
      nlinarith [sq_nonneg (b₂ j), sq_nonneg (b₃ j)]
    have hr0 : 0 ≤ Real.sqrt 3 * b j := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith [h1.1 j, sq_nonneg (b₁ j - Real.sqrt 3 * b j)]
  · have : b₂ j ^ 2 ≤ (Real.sqrt 3 * b j) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sq_sqrt (hnn j)]
      nlinarith [sq_nonneg (b₁ j), sq_nonneg (b₃ j)]
    have hr0 : 0 ≤ Real.sqrt 3 * b j := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith [h2.1 j, sq_nonneg (b₂ j - Real.sqrt 3 * b j)]
  · have : b₃ j ^ 2 ≤ (Real.sqrt 3 * b j) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sq_sqrt (hnn j)]
      nlinarith [sq_nonneg (b₁ j), sq_nonneg (b₂ j)]
    have hr0 : 0 ≤ Real.sqrt 3 * b j := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith [h3.1 j, sq_nonneg (b₃ j - Real.sqrt 3 * b j)]

end Class1Combine

end CritFPTAS.CA1V2J.P16.altAgyR2
end
