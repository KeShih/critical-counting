import CritFPTAS.SCClkSibDefs
import CritFPTAS.ScaleDampLemmas
import CritFPTAS.SCForestN_mid_charged

/-!
# CLOCKS-SIB (obligation `scclksib`): proved lemmas and proved nodes (sorry-free)

Design report: `formalization/reports/SCCLKSIB-design.md`. Everything here is proved (no `sorry`):

* boundedness of `|N|` (`abs_ncov_le_one`), hence `B^*` is a genuine supremum (`le_Bsup`,
  `Bsup_le`, `Bsup_nonneg`, `Bsup_le_one`): no `sSup` junk value can arise (P16 rule 4);
* running maxima over prefixes (`le_preMax`, `le_preMax_self`, `preMax_le`, `preMax_nonneg`) and
  `cumSum` algebra (`cumSum_add'`, `cumSum_smul'`);
* **[SIB-C9]** `sib_c9_pair`: the discrete (C9) at a pair of distinct sites (from CLOCKS-ROWS's
  `NP.rd_model_c9`, `NP.rd_lhs`);
* **[SIB-LARGE2]** `sib_large2`: the two-large-row part is at most the mean of the two (C13) factors;
* **[AMGM]** `amgm_preMax : AmgmStmt d`;
* **[DGT]** `dgt_le : DgtLeStmt d`;
* **[C40-GLUE]** `c40_of_exportSib` ((C40) from EXPORT-SIB, `potLe_ball`, `green_cycle_bound`) and
  **[C40-COST]** `c40cost_of_c40`;
* **[C3-GLUE]** `c3_of_parts` ((C3) from EXPORT-SIB and (C34): pathpairs.tex proof of Theorem
  `covpair`, with Cauchy–Schwarz replaced by `√(xy) ≤ (x+y)/2`).
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkSib

open Finset SimpleGraph SCClkRows

/-! ## `|N| ≤ 1` and the supremum `B^*` -/

section bstar

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `|N(x,y)| ≤ 1` for nonnegative activities: `N = (Z_{xy}Z − Z_xZ_y)/Z²` with
`0 ≤ Z_{xy}, Z_x, Z_y ≤ Z` and `Z ≥ 1`. -/
theorem abs_ncov_le_one {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T : Finset V) (x y : V) :
    |ncov G b T x y| ≤ 1 := by
  unfold ncov
  by_cases h : x ∈ T ∧ y ∈ T ∧ x ≠ y
  · rw [if_pos h]
    set Z := SCClock.Zw G b T with hZdef
    have hZ1 : 1 ≤ Z := SCClock.one_le_Zw (G := G) hb T
    have hZ0 : 0 < Z := by linarith
    set Zxy : ℝ := (if G.Adj x y then (0 : ℝ) else SCClock.Zw G b (delN G (delN G T x) y))
      with hZxy
    have hxy0 : 0 ≤ Zxy := by
      by_cases hadj : G.Adj x y
      · simp [hZxy, hadj]
      · simp only [hZxy, hadj, if_false]
        exact zero_le_one.trans (SCClock.one_le_Zw (G := G) hb _)
    have hxyZ : Zxy ≤ Z := by
      by_cases hadj : G.Adj x y
      · simp only [hZxy, hadj, if_true]; exact hZ0.le
      · simp only [hZxy, hadj, if_false]
        exact NP.rd_Zw_mono G hb ((SCGen.delN_subset (G := G)).trans (SCGen.delN_subset (G := G)))
    have hx0 : 0 ≤ SCClock.Zw G b (delN G T x) :=
      zero_le_one.trans (SCClock.one_le_Zw (G := G) hb _)
    have hxZ : SCClock.Zw G b (delN G T x) ≤ Z :=
      NP.rd_Zw_mono G hb (SCGen.delN_subset (G := G))
    have hy0 : 0 ≤ SCClock.Zw G b (delN G T y) :=
      zero_le_one.trans (SCClock.one_le_Zw (G := G) hb _)
    have hyZ : SCClock.Zw G b (delN G T y) ≤ Z :=
      NP.rd_Zw_mono G hb (SCGen.delN_subset (G := G))
    have hZ2 : 0 < Z ^ 2 := by positivity
    rw [abs_div, abs_of_pos hZ2, div_le_one hZ2, abs_le]
    have h1 : Zxy * Z ≤ Z ^ 2 := by nlinarith
    have h2 : SCClock.Zw G b (delN G T x) * SCClock.Zw G b (delN G T y) ≤ Z ^ 2 := by
      nlinarith
    have h3 : 0 ≤ Zxy * Z := mul_nonneg hxy0 hZ0.le
    have h4 : 0 ≤ SCClock.Zw G b (delN G T x) * SCClock.Zw G b (delN G T y) := mul_nonneg hx0 hy0
    constructor <;> linarith
  · rw [if_neg h, abs_zero]; exact zero_le_one

variable {G} {d : ℕ} {T X : Finset V} {v : V}

theorem sibVals_nonneg : ∀ s ∈ sibVals G d T X v, 0 ≤ s := by
  rintro s ⟨b, -, i, -, i', -, -, -, -, rfl⟩
  exact abs_nonneg _

theorem sibVals_le_one : ∀ s ∈ sibVals G d T X v, s ≤ 1 := by
  rintro s ⟨b, hb, i, -, i', -, -, -, -, rfl⟩
  exact abs_ncov_le_one G (fun x => (hb.1 x).1) T i i'

theorem sibVals_bddAbove : BddAbove (sibVals G d T X v) := ⟨1, fun _ hs => sibVals_le_one _ hs⟩

theorem Bsup_nonneg : 0 ≤ Bsup G d T X v := Real.sSup_nonneg sibVals_nonneg

theorem Bsup_le_one : Bsup G d T X v ≤ 1 := Real.sSup_le sibVals_le_one zero_le_one

/-- Every admissible value is at most `B^*` ("changing labels on other children … is bounded by
`λB_j^*`", priority.tex: the consumer's use). -/
theorem le_Bsup {b : V → ℝ} (hb : SibAdm d T X b) {i i' : V} (hi : i ∈ T) (hi' : i' ∈ T)
    (hne : i ≠ i') (hvi : G.Adj v i) (hvi' : G.Adj v i') : |ncov G b T i i'| ≤ Bsup G d T X v :=
  le_csSup sibVals_bddAbove ⟨b, hb, i, hi, i', hi', hne, hvi, hvi', rfl⟩

theorem Bsup_le {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ b, SibAdm d T X b → ∀ i ∈ T, ∀ i' ∈ T, i ≠ i' → G.Adj v i → G.Adj v i' →
      |ncov G b T i i'| ≤ K) : Bsup G d T X v ≤ K := by
  refine Real.sSup_le ?_ hK
  rintro s ⟨b, hb, i, hi, i', hi', hne, h1, h2, rfl⟩
  exact h b hb i hi i' hi' hne h1 h2

variable (G d)

theorem hStar_nonneg (v : V) : 0 ≤ hStar G d v := Bsup_nonneg

theorem hStar_le_one (v : V) : hStar G d v ≤ 1 := Bsup_le_one

/-- `0 ≤ c_G` (v1, review P5: the root lemma `bdc_cycleSum_nonneg` of `ScaleDampCycle`). -/
theorem sib_cycleSum_nonneg (v : V) : 0 ≤ cycleSum G d v := bdc_cycleSum_nonneg G d v

theorem sib_ballSum_nonneg {f : V → ℝ} (hf : ∀ y, 0 ≤ f y) (r : ℕ) (x : V) :
    0 ≤ ballSum G f r x := sum_nonneg fun y _ => hf y

end bstar

section pathval

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

theorem sibB_nonneg (t : ℕ) (w : Word d t) : 0 ≤ sibB P t w := by
  unfold sibB
  split
  · exact Bsup_nonneg
  · exact le_rfl

theorem sibB_dead {t : ℕ} {w : Word d t} (hw : ¬ P.bareLiveP t w) : sibB P t w = 0 := by
  have h : P.bareRun w = none := by
    simpa [DirectedProblem.bareLiveP, Option.isSome_iff_ne_none] using hw
  unfold sibB; rw [h]

theorem ballD_nonneg (a : ℕ) (t : ℕ) (w : Word d t) : 0 ≤ ballD P a t w := by
  unfold ballD curVal
  split
  · exact sib_ballSum_nonneg P.GS (sib_cycleSum_nonneg P.GS d) a _
  · exact le_rfl

theorem ballD_dead (a : ℕ) {t : ℕ} {w : Word d t} (hw : ¬ P.bareLiveP t w) :
    ballD P a t w = 0 := by
  have h : P.bareRun w = none := by
    simpa [DirectedProblem.bareLiveP, Option.isSome_iff_ne_none] using hw
  unfold ballD curVal; rw [h]

theorem bareCycleCharge_nonneg' (t : ℕ) (w : Word d t) : 0 ≤ P.bareCycleCharge t w := by
  unfold DirectedProblem.bareCycleCharge
  split
  · exact sib_cycleSum_nonneg P.GS d _
  · exact le_rfl

theorem bareCloseInd_nonneg' (r : ℕ) (t : ℕ) (w : Word d t) : 0 ≤ P.bareCloseInd r t w := by
  unfold DirectedProblem.bareCloseInd
  split_ifs <;> norm_num

theorem sibR_nonneg (r : ℕ) (t : ℕ) (w : Word d t) : 0 ≤ sibR P r t w :=
  sdl_cumSum_nonneg P.bareLiveP _ (fun t w => add_nonneg (bareCycleCharge_nonneg' P t w)
    (bareCloseInd_nonneg' P r t w)) t w

end pathval

/-! ## Running maxima and `cumSum` algebra -/

section premax

variable {d : ℕ}

theorem le_preMax (F : Fn d) {N : ℕ} (w : Word d N) (m : ℕ) (hm : m ≤ N) :
    F m (SCGreen.wpre w m hm) ≤ preMax F N w := by
  unfold preMax
  have e : SCGreen.preVal F w m = F m (SCGreen.wpre w m hm) := by
    unfold SCGreen.preVal; rw [dif_pos hm]
  rw [← e]
  exact le_sup' (fun m => SCGreen.preVal F w m) (mem_range.2 (Nat.lt_succ_of_le hm))

theorem le_preMax_self (F : Fn d) {N : ℕ} (w : Word d N) : F N w ≤ preMax F N w := by
  have h := le_preMax F w N le_rfl
  rwa [SCGreen.class_supermart_wpre_self] at h

theorem preMax_le (F : Fn d) {N : ℕ} (w : Word d N) {c : ℝ}
    (h : ∀ m (hm : m ≤ N), F m (SCGreen.wpre w m hm) ≤ c) : preMax F N w ≤ c := by
  unfold preMax
  refine sup'_le _ _ (fun m hm => ?_)
  have hm' : m ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hm)
  unfold SCGreen.preVal
  rw [dif_pos hm']
  exact h m hm'

theorem preMax_nonneg (F : Fn d) (hF : ∀ t w, 0 ≤ F t w) {N : ℕ} (w : Word d N) :
    0 ≤ preMax F N w :=
  (hF N w).trans (le_preMax_self F w)

open Classical in
/-- `cumSum` is monotone in the summand (copy of `AH.va_cumSum_le_cumSum`, AHM1Asm, to avoid the
import). -/
theorem cumSum_le_cumSum' (live : LiveP d) {a b : Fn d} (hab : ∀ t w, a t w ≤ b t w) :
    ∀ (t : ℕ) (w : Word d t), cumSum live a t w ≤ cumSum live b t w
  | 0, _ => le_rfl
  | t + 1, w => by
    simp only [cumSum]
    refine add_le_add (cumSum_le_cumSum' live hab t _) ?_
    split_ifs
    · exact hab _ _
    · exact le_rfl

open Classical in
theorem cumSum_add' (live : LiveP d) (a b : Fn d) : ∀ (t : ℕ) (w : Word d t),
    cumSum live (fun t w => a t w + b t w) t w = cumSum live a t w + cumSum live b t w
  | 0, _ => by simp [cumSum]
  | t + 1, w => by
    simp only [cumSum]
    rw [cumSum_add' live a b t]
    split_ifs <;> ring

open Classical in
theorem cumSum_smul' (live : LiveP d) (c : ℝ) (a : Fn d) : ∀ (t : ℕ) (w : Word d t),
    cumSum live (fun t w => c * a t w) t w = c * cumSum live a t w
  | 0, _ => by simp [cumSum]
  | t + 1, w => by
    simp only [cumSum]
    rw [cumSum_smul' live c a t]
    split_ifs <;> ring

/-- Monotonicity of `nomE` (v1, review P5: the root lemma `sdl_nomE_mono` of `ScaleDampLemmas`). -/
theorem nomE_mono {F G : Fn d} (N : ℕ) (h : ∀ w : Word d N, F N w ≤ G N w) :
    nomE F N ≤ nomE G N := sdl_nomE_mono N h

theorem nomE_add_half (F G : Fn d) (N : ℕ) :
    nomE (fun t w => (F t w + G t w) / 2) N = (nomE F N + nomE G N) / 2 := by
  unfold nomE
  rw [← sum_add_distrib, sum_div]
  exact sum_congr rfl fun w _ => by ring

/-- `exp((x+y)/2) ≤ (e^x + e^y)/2`. -/
theorem exp_half_add_le (x y : ℝ) : Real.exp ((x + y) / 2) ≤ (Real.exp x + Real.exp y) / 2 := by
  have e1 : Real.exp ((x + y) / 2) = Real.exp (x / 2) * Real.exp (y / 2) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp x = Real.exp (x / 2) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
  have e3 : Real.exp y = Real.exp (y / 2) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
  rw [e1, e2, e3]
  nlinarith [sq_nonneg (Real.exp (x / 2) - Real.exp (y / 2))]

/-- **[AMGM]** (proved). -/
theorem amgm_preMax : AmgmStmt d := by
  intro ι s F hs hF N K hK
  set n : ℝ := (s.card : ℝ) with hn_def
  have hn : 0 < n := by rw [hn_def]; exact_mod_cast hs.card_pos
  have hw0 : ∀ i ∈ s, (0 : ℝ) ≤ 1 / n := fun _ _ => by positivity
  have hw1 : ∑ _i ∈ s, (1 : ℝ) / n = 1 := by
    rw [sum_const, nsmul_eq_mul, ← hn_def]; field_simp
  have hpt : ∀ w : Word d N, preMax (fun t w => ∏ i ∈ s, F i t w ^ ((1 : ℝ) / s.card)) N w ≤
      ∑ i ∈ s, (1 / n) * preMax (F i) N w := by
    intro w
    refine preMax_le _ w (fun m hm => ?_)
    calc ∏ i ∈ s, F i m (SCGreen.wpre w m hm) ^ ((1 : ℝ) / s.card)
        ≤ ∏ i ∈ s, preMax (F i) N w ^ ((1 : ℝ) / n) := by
          refine prod_le_prod₀ (fun i _ => Real.rpow_nonneg (hF i _ _) _) (fun i _ => ?_)
          exact Real.rpow_le_rpow (hF i _ _) (le_preMax (F i) w m hm) (by positivity)
      _ ≤ ∑ i ∈ s, (1 / n) * preMax (F i) N w :=
          Real.geom_mean_le_arith_mean_weighted s (fun _ => 1 / n) (fun i => preMax (F i) N w)
            hw0 hw1 (fun i _ => preMax_nonneg (F i) (hF i) w)
  calc nomE (preMax (fun t w => ∏ i ∈ s, F i t w ^ ((1 : ℝ) / s.card))) N
      ≤ nomE (fun t w => ∑ i ∈ s, (1 / n) * preMax (F i) t w) N := nomE_mono N hpt
    _ = ∑ i ∈ s, (1 / n) * nomE (preMax (F i)) N := by
        unfold nomE
        simp_rw [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun w _ => by ring
    _ ≤ ∑ i ∈ s, (1 / n) * K := sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (hK i hi) (hw0 i hi)
    _ = K := by rw [← sum_mul, hw1, one_mul]

end premax

/-! ## [SIB-C9] and [SIB-LARGE2] -/

section pair

open Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {T : Finset V} {b : V → ℝ}

/-- **[SIB-C9]** The discrete (C9) at a pair of distinct sites (clocks.md §8: "Apply (C9) at each pair
of distinct matching starts `i,j`"; §4 (C9)): `N(i,i') = Y_0(i,i')` equals terminal − short–short +
long–long up to the instance error `C_n/(j+1)`. -/
theorem sib_c9_pair {d : ℕ} (hb : ∀ v, 0 ≤ b v) (hbl : ∀ v, b v ≤ lamc d)
    (hbT : ∀ x ∈ T, 0 < b x) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (α : ℝ) {i i' : V}
    (hi : i ∈ T) (hii' : i' ≠ i) :
    ∃ Cn : ℝ, 0 ≤ Cn ∧ ∀ j : ℕ, 2 * (T.card : ℝ) * epsJ δ (j + 1) ≤ 1 →
      |ncov G b T i i' - (NP.rdTerm G T b α δ j i i' - NP.rdSS G T b α δ j i i' +
        NP.rdLL G T b α δ j i i')| ≤ Cn / ((j : ℝ) + 1) := by
  obtain ⟨C0, hC0, hc9⟩ := NP.rd_model_c9 (G := G) (d := d) hb hbl hbT hδ0 hδ1 (NP.rdOrd G) α
  refine ⟨C0, hC0, fun j hεn => ?_⟩
  have hlhs := NP.rd_lhs (G := G) hb hbT hδ0 j hi hii'
  have he := hc9 j hεn i i'
  rw [NP.rd_sum_sub] at he
  have he' : |NP.rdTerm G T b α δ j i i' - SCClock.C9.Ymat (NP.rdM G T b δ j) ∅ 0 i i' -
      (NP.rdSS G T b α δ j i i' - NP.rdLL G T b α δ j i i')| ≤ C0 / ((j : ℝ) + 1) := he
  rw [hlhs]
  have e : SCClock.C9.Ymat (NP.rdM G T b δ j) ∅ 0 i i' -
      (NP.rdTerm G T b α δ j i i' - NP.rdSS G T b α δ j i i' + NP.rdLL G T b α δ j i i') =
      -(NP.rdTerm G T b α δ j i i' - SCClock.C9.Ymat (NP.rdM G T b δ j) ∅ 0 i i' -
        (NP.rdSS G T b α δ j i i' - NP.rdLL G T b α δ j i i')) := by ring
  rw [e, abs_neg]
  exact he'

/-- **[SIB-LARGE2]** The two-large-row part is at most the mean of the two (C13) factors (clocks.md
(C13): "In particular the part of a matched entry having two large long rows is bounded by
`C√((TV')(v)(TV')(x))`"; termwise `|ab| ≤ (a²+b²)/2`). -/
theorem sib_large2 (hb : ∀ v, 0 ≤ b v) {α δ : ℝ} (hδ : 0 ≤ δ) (d : ℕ) (A M' : ℝ) (j : ℕ)
    (v x : V) :
    |rdLLpp G T b α δ d A M' j v x| ≤
      (rdLargeSq G T b α δ d A M' j v + rdLargeSq G T b α δ d A M' j x) / 2 := by
  have hM : (NP.rdM G T b δ j).Valid := NP.rdM_valid hb hδ j
  have hε : 0 ≤ (NP.rdM G T b δ j).ε := (NP.rd_eps_facts hδ j).2.1
  unfold rdLLpp rdLargeSq
  rw [← sum_add_distrib, sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [← sum_add_distrib, sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
  have hp := SCClock.ClockData.recordProb_nonneg hM r
  set B := NP.rdBm G T b α δ j r
  set R := NP.rdRlp G T b α δ d A M' j r
  set ε := (NP.rdM G T b δ j).ε
  have hmat : (ε • (B * (R * Rᵀ) * Bᵀ)) v x = ε * ∑ z, (B * R) v z * (B * R) x z := by
    rw [Matrix.smul_apply, smul_eq_mul]
    congr 1
    have e : B * (R * Rᵀ) * Bᵀ = (B * R) * (B * R)ᵀ := by
      rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    rw [e, Matrix.mul_apply]
    rfl
  rw [hmat, abs_mul, abs_of_nonneg hp, abs_mul, abs_of_nonneg hε]
  have key : |∑ z, (B * R) v z * (B * R) x z| ≤
      (∑ z, ((B * R) v z) ^ 2 + ∑ z, ((B * R) x z) ^ 2) / 2 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← sum_add_distrib, sum_div]
    refine sum_le_sum fun z _ => ?_
    rw [abs_mul]
    nlinarith [sq_nonneg (|(B * R) v z| - |(B * R) x z|), sq_abs ((B * R) v z),
      sq_abs ((B * R) x z)]
  calc (NP.rdM G T b δ j).recordProb r * (ε * |∑ z, (B * R) v z * (B * R) x z|)
      ≤ (NP.rdM G T b δ j).recordProb r *
          (ε * ((∑ z, ((B * R) v z) ^ 2 + ∑ z, ((B * R) x z) ^ 2) / 2)) := by
        gcongr
    _ = ((NP.rdM G T b δ j).recordProb r * ε * ∑ z, ((B * R) v z) ^ 2 +
          (NP.rdM G T b δ j).recordProb r * ε * ∑ z, ((B * R) x z) ^ 2) / 2 := by ring

end pair


/-! ## [SIB-CONT] (proved; adapted from CLOCKS-ROWS `NP.row_cont_proof`) -/

section cont

open Filter Topology

/-- `Z_S` along a continuous path of activity vectors is continuous (copy of
`SCClkRows.NP.row_cont_Zw_continuous`, `scclkrowsN_row_cont.lean`). -/
theorem sib_cont_Zw_continuous {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : ℝ → V → ℝ) (hf : ∀ u, Continuous fun s => f s u) (S : Finset V) :
    Continuous fun s => SCClock.Zw G (f s) S := by
  unfold SCClock.Zw
  exact continuous_finsetSum _ fun J _ => continuous_finsetProd _ fun u _ => hf u

/-- `N(x,y)` along a continuous path of activity vectors is continuous where `Z_T ≠ 0` (copy of
`SCClkRows.NP.row_cont_ncov_continuousAt`). -/
theorem sib_cont_ncov_continuousAt {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : ℝ → V → ℝ) (hf : ∀ u, Continuous fun s => f s u) (T : Finset V)
    (x y : V) (s₀ : ℝ) (hZ : SCClock.Zw G (f s₀) T ≠ 0) :
    ContinuousAt (fun s => ncov G (f s) T x y) s₀ := by
  have hZw := fun S => (sib_cont_Zw_continuous G f hf S).continuousAt (x := s₀)
  by_cases h : x ∈ T ∧ y ∈ T ∧ x ≠ y
  · simp only [ncov, if_pos h]
    by_cases ha : G.Adj x y
    · simp only [if_pos ha]
      exact ((continuousAt_const.mul (hZw T)).sub ((hZw _).mul (hZw _))).div ((hZw T).pow 2)
        (pow_ne_zero 2 hZ)
    · simp only [if_neg ha]
      exact (((hZw _).mul (hZw T)).sub ((hZw _).mul (hZw _))).div ((hZw T).pow 2)
        (pow_ne_zero 2 hZ)
  · simp only [ncov, if_neg h]
    exact continuousAt_const

/-- **[SIB-CONT]** (proved): zero activities by continuity inside the admissible class, along
`b_s = (1 − s) b + s λ_c` (which keeps `λ_c` on `T ∖ X` and is positive for `s > 0`). -/
theorem sib_cont {d : ℕ} (hd : 2 ≤ d) : SibContStmt d := by
  intro V _ _ G _ T X i i' K b hb h
  have hL : 0 < lamc d := lamc_pos hd
  set f : ℝ → V → ℝ := fun s u => (1 - s) * b u + s * lamc d with hfdef
  have hf : ∀ u, Continuous fun s => f s u := fun u => by
    simp only [hfdef]
    exact ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  have hf0 : f 0 = b := by
    funext u
    simp [hfdef]
  have hZ : SCClock.Zw G (f 0) T ≠ 0 := by
    rw [hf0]
    exact (SCClock.Zw_pos (G := G) (fun u => (hb.1 u).1) T).ne'
  have hcont : ContinuousAt (fun s => |ncov G (f s) T i i'|) 0 :=
    continuous_abs.continuousAt.comp (sib_cont_ncov_continuousAt G f hf T i i' 0 hZ)
  have hlim : Tendsto (fun s => |ncov G (f s) T i i'|) (𝓝[>] (0 : ℝ))
      (𝓝 (|ncov G b T i i'|)) := by
    have h1 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa only [hf0] using h1
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
  obtain ⟨hs0, hs1⟩ := hs
  apply h
  · refine ⟨fun u => ?_, fun u hu hX => ?_⟩
    · obtain ⟨hb0, hb1⟩ := hb.1 u
      simp only [hfdef]
      constructor
      · have : 0 ≤ (1 - s) * b u := mul_nonneg (by linarith) hb0
        have : 0 ≤ s * lamc d := mul_nonneg hs0.le hL.le
        linarith
      · have : (1 - s) * b u ≤ (1 - s) * lamc d := mul_le_mul_of_nonneg_left hb1 (by linarith)
        linarith
    · simp only [hfdef, hb.2 u hu hX]
      ring
  · intro u _
    simp only [hfdef]
    have : 0 ≤ (1 - s) * b u := mul_nonneg (by linarith) (hb.1 u).1
    have : 0 < s * lamc d := mul_pos hs0 hL
    linarith

end cont

/-! ## [DGT] -/

section dgt

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem sib_greenTail_anti (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) {l l' : ℕ}
    (h : l' ≤ l) (x y : V) : Walks.greenTail G d l x y ≤ Walks.greenTail G d l' x y := by
  unfold Walks.greenTail
  refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_)
    (fun _ _ _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _)
  simp only [mem_filter] at hp ⊢
  exact ⟨hp.1, h.trans hp.2⟩

/-- **[DGT]** (proved; clocks.md §9 "Its supremum is `O(1/M)`"): from `Walks.green_tail_bound`
(`l · G_{≥l} ≤ C`) at `l = max 2 M`, at most `d + 1` neighbours. -/
theorem dgt_le {d : ℕ} (hd : 2 ≤ d) : DgtLeStmt d := by
  obtain ⟨C₀, hC₀⟩ := Walks.green_tail_bound.{0} d hd
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  refine ⟨((d : ℝ) + 1) * (d : ℝ)⁻¹ * max C₀ 0 / 2, by positivity,
    fun M hM V _ _ G _ hdeg v => ?_⟩
  have hterm0 : ∀ u, 0 ≤ (d : ℝ)⁻¹ * Walks.greenTail G d (max 2 M) u v := fun u =>
    mul_nonneg (inv_nonneg.2 hdpos.le) (Walks.greenTail_nonneg G d _ u v)
  refine ⟨?_, ?_, ?_⟩
  · unfold Dgt
    exact mul_nonneg (by norm_num) (sum_nonneg fun u _ => hterm0 u)
  · unfold Dgt cycleSum
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => ?_) (by norm_num)
    exact mul_le_mul_of_nonneg_left (sib_greenTail_anti G d (le_max_left 2 M) u v)
      (inv_nonneg.2 hdpos.le)
  · have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    have hlM : (M : ℝ) ≤ ((max 2 M : ℕ) : ℝ) := by exact_mod_cast le_max_right 2 M
    have htail : ∀ u, Walks.greenTail G d (max 2 M) u v ≤ max C₀ 0 / M := by
      intro u
      have h1 := hC₀ V G hdeg (max 2 M) u v
      have h0 := Walks.greenTail_nonneg G d (max 2 M) u v
      rw [le_div_iff₀ hMpos]
      calc Walks.greenTail G d (max 2 M) u v * M
          ≤ Walks.greenTail G d (max 2 M) u v * ((max 2 M : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hlM h0
        _ ≤ max C₀ 0 := by rw [mul_comm]; exact h1.trans (le_max_left _ _)
    have hcard : ((univ.filter (G.Adj v)).card : ℝ) ≤ (d : ℝ) + 1 := by
      have : (univ.filter (G.Adj v)).card = G.degree v := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
      rw [this]; exact_mod_cast hdeg v
    unfold Dgt
    calc (1 / 2) * ∑ u ∈ univ.filter (G.Adj v), (d : ℝ)⁻¹ * Walks.greenTail G d (max 2 M) u v
        ≤ (1 / 2) * ∑ _u ∈ univ.filter (G.Adj v), (d : ℝ)⁻¹ * (max C₀ 0 / M) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => ?_) (by norm_num)
          exact mul_le_mul_of_nonneg_left (htail u) (inv_nonneg.2 hdpos.le)
      _ = (1 / 2) * (((univ.filter (G.Adj v)).card : ℝ) * ((d : ℝ)⁻¹ * (max C₀ 0 / M))) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (1 / 2) * (((d : ℝ) + 1) * ((d : ℝ)⁻¹ * (max C₀ 0 / M))) := by
          gcongr
      _ = ((d : ℝ) + 1) * (d : ℝ)⁻¹ * max C₀ 0 / 2 / M := by ring

end dgt

/-! ## [C40-GLUE], [C40-COST], [C3-GLUE] -/

section glue

/-- **[C40-GLUE]** (proved; pathpairs.tex: "In the single-pivot case use (bubble) and (neighbors) to
get (star)"): `Gh ≤ C_ε G(Σ_{dist ≤ a} c_G) + G E ≤ C_ε C_a C_D + 1` with EXPORT-SIB at `ε = 1`,
`potLe_ball` (INTERFACE) and `green_cycle_bound` (WALKS-14, root). -/
theorem c40_of_exportSib {d : ℕ} (hd : 2 ≤ d) (H_ball : PotLeBallStmt d) (H : ExportSibStmt d) :
    C40Stmt d := by
  obtain ⟨a, Cε, hCε, hpot, -⟩ := H 1 one_pos
  obtain ⟨Ca, hCa, hball⟩ := H_ball a
  obtain ⟨CD, hCD⟩ := green_cycle_bound hd
  refine ⟨Cε * (Ca * max CD 0) + 1, by positivity, fun V _ _ G _ hdeg => ?_⟩
  obtain ⟨E, -, hEpot, hle⟩ := hpot V G hdeg
  have hDpot : PotLe G d (cycleSum G d) (max CD 0) := fun x =>
    (hCD V G hdeg x).trans (le_max_left _ _)
  have hB := hball V G hdeg (cycleSum G d) (sib_cycleSum_nonneg G d) (max CD 0) hDpot
  intro x
  calc ∑ y, Walks.greenFn G d x y * hStar G d y
      ≤ ∑ y, Walks.greenFn G d x y * (Cε * ballSum G (cycleSum G d) a y + E y) :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hle y) (Walks.greenFn_nonneg G d x y)
    _ = Cε * ∑ y, Walks.greenFn G d x y * ballSum G (cycleSum G d) a y +
          ∑ y, Walks.greenFn G d x y * E y := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun y _ => by ring
    _ ≤ Cε * (Ca * max CD 0) + 1 := add_le_add (mul_le_mul_of_nonneg_left (hB x) hCε) (hEpot x)

/-- **[C40-COST]** (proved; static.md (Y2)'s use; exterior.tex §`forecast` "`‖f(v_j)‖_* ≤ ‖f‖_G`"):
(C40) along the bare path from `costNorm_pot` (INTERFACE, CLOCKS-ROWS `CostPotStmt`). -/
theorem c40cost_of_c40 {d : ℕ} (H_cost : CostPotStmt d) (H : C40Stmt d) : C40CostStmt d := by
  obtain ⟨C, hC, h⟩ := H
  exact ⟨C, hC, fun V _ _ P =>
    H_cost P (hStar P.GS d) (hStar_nonneg P.GS d) (h V P.GS (fun v => P.GS_degree_le v))⟩

/-- **[C3-GLUE]** (proved; exterior.tex proof of Theorem `covpair`: "For (pair) choose `ε` there so
small that `2Aε ≤ 1/2`. The remainders along the changing exterior are known on arrival. Thus
(ordered) bounds the exponential moment of their sum at parameter `2A`. Apply Cauchy–Schwarz with
(neighbordamp) at parameter `2AC_ε`"; clocks.md last paragraph of §9). Here EXPORT-SIB at
`ε = 1/(4A)`, (C34) at `A' = 2AC_ε + 1`, `ordered_moments` (Khas'minskii, ScaleDefs) and
`exp((x+y)/2) ≤ (e^x+e^y)/2` in place of Cauchy–Schwarz; constant `C = C' + 2`. -/
theorem c3_of_parts {d : ℕ} (H_sib : ExportSibStmt d) (H_c34 : C34Stmt d) : C3Stmt d := by
  intro A hA
  obtain ⟨a, Cε, hCε, -, hpath⟩ := H_sib (1 / (4 * A)) (by positivity)
  obtain ⟨r, C', hC', h34⟩ := H_c34 a (2 * A * Cε + 1) (by positivity)
  refine ⟨r, C' + 2, by linarith, fun V _ _ P N => ?_⟩
  obtain ⟨E, hE0, hEu, hle⟩ := hpath V P
  set F34 : Fn d := fun t w => Real.exp ((2 * A * Cε + 1) * cumSum P.bareLiveP (ballD P a) t w -
    C' * sibR P r t w) with hF34
  have hle' : ∀ t (w : Word d t), sibB P t w ≤ Cε * ballD P a t w + E t w := by
    intro t w
    by_cases hw : P.bareLiveP t w
    · exact hle t w hw
    · rw [sibB_dead P hw, ballD_dead P a hw, mul_zero, zero_add]; exact hE0 t w
  have hcs : ∀ t (w : Word d t), cumSum P.bareLiveP (sibB P) t w ≤
      Cε * cumSum P.bareLiveP (ballD P a) t w + cumSum P.bareLiveP E t w := by
    intro t w
    have h := cumSum_le_cumSum' P.bareLiveP
      (b := fun t w => Cε * ballD P a t w + E t w) hle' t w
    rw [cumSum_add', cumSum_smul'] at h
    exact h
  have hpt : ∀ w : Word d N, preMax (fun t w => Real.exp (A * cumSum P.bareLiveP (sibB P) t w -
      (C' + 2) * sibR P r t w)) N w ≤
        (Real.exp (2 * A * cumSum P.bareLiveP E N w) + preMax F34 N w) / 2 := by
    intro w
    refine preMax_le _ w (fun m hm => ?_)
    set u := SCGreen.wpre w m hm
    have h1 := hcs m u
    have h2 := SCForest.N.mc_cumSum_pre P.bareLiveP E hE0 N w m hm
    have h3 := sdl_cumSum_nonneg P.bareLiveP (ballD P a) (ballD_nonneg P a) m u
    have h4 := sibR_nonneg P r m u
    have h5 : A * cumSum P.bareLiveP (sibB P) m u - (C' + 2) * sibR P r m u ≤
        (2 * A * cumSum P.bareLiveP E N w +
          ((2 * A * Cε + 1) * cumSum P.bareLiveP (ballD P a) m u - C' * sibR P r m u)) / 2 := by
      have h6 : A * cumSum P.bareLiveP (sibB P) m u ≤
          A * (Cε * cumSum P.bareLiveP (ballD P a) m u + cumSum P.bareLiveP E N w) :=
        mul_le_mul_of_nonneg_left (h1.trans (by linarith)) hA.le
      nlinarith
    calc Real.exp (A * cumSum P.bareLiveP (sibB P) m u - (C' + 2) * sibR P r m u)
        ≤ Real.exp ((2 * A * cumSum P.bareLiveP E N w +
            ((2 * A * Cε + 1) * cumSum P.bareLiveP (ballD P a) m u - C' * sibR P r m u)) / 2) :=
          Real.exp_le_exp.2 h5
      _ ≤ (Real.exp (2 * A * cumSum P.bareLiveP E N w) + F34 m u) / 2 := exp_half_add_le _ _
      _ ≤ (Real.exp (2 * A * cumSum P.bareLiveP E N w) + preMax F34 N w) / 2 := by
          gcongr; exact le_preMax F34 w m hm
  have hX : nomE (fun t w => Real.exp (2 * A * cumSum P.bareLiveP E t w)) N ≤ 2 := by
    have h := ordered_moments P.bareLiveP (fun t w ℓ => P.bareLive_closed t w ℓ) E hE0 hEu
      (θ := 2 * A) (by positivity) (by field_simp; norm_num) N
    have e : 1 / (1 - 2 * A * (1 / (4 * A))) = 2 := by field_simp; norm_num
    rw [e] at h; exact h
  calc nomE (preMax (fun t w => Real.exp (A * cumSum P.bareLiveP (sibB P) t w -
        (C' + 2) * sibR P r t w))) N
      ≤ nomE (fun t w => (Real.exp (2 * A * cumSum P.bareLiveP E t w) + preMax F34 t w) / 2) N :=
        nomE_mono N hpt
    _ = (nomE (fun t w => Real.exp (2 * A * cumSum P.bareLiveP E t w)) N +
          nomE (preMax F34) N) / 2 := nomE_add_half _ _ N
    _ ≤ (2 + C') / 2 := by have := h34 V P N; gcongr
    _ ≤ C' + 2 := by linarith

end glue

end SCClkSib
end CritFPTAS
