import CritFPTAS.SCClkSibMajDefs
import CritFPTAS.scclkrowsN_intW_sq_le
import CritFPTAS.scclkrowsN_c7
import CritFPTAS.SCClkHardN_nonsep_count
import CritFPTAS.SCGreenSplice
import CritFPTAS.WalksPaths

/-!
# SIB-MAJ node [ARM-BAD] `arm_bad`: proof of `ArmBadStmt d`

Source: `paper/parts/pathpairs.tex:47-60,168-181` (Lemma `arm`, (armbad), (distanceviol));
`proof/clocks.md:366-369,407-410` ((C29) second line). Frozen statement:
`SCClkSibMajNodes.lean:83` (`SCClkSibMajDefs.lean:1915`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace CritFPTAS
namespace SCClkSib
namespace SM
namespace N

open Finset SimpleGraph SCClkRows SCClkRows.NP

section aux

/-! ## §1. Arithmetic, record marginalization, Cauchy–Schwarz, and cost helpers -/

/-- `(d : ℝ) ^ (armR C₁ S + 1) ≤ (S : ℝ) ^ ((Nat.log 2 d + 1) * (2 * C₁ + 1))` for `d, S ≥ 2`. -/
private lemma arm_bad_pow_d_armR_le {d : ℕ} (hd : 2 ≤ d) (C₁ S : ℕ) (hS : 2 ≤ S) :
    (d : ℝ) ^ (armR C₁ S + 1) ≤ (S : ℝ) ^ ((Nat.log 2 d + 1) * (2 * C₁ + 1)) := by
  have hnat : d ^ (armR C₁ S + 1) ≤ S ^ ((Nat.log 2 d + 1) * (2 * C₁ + 1)) := by
    set kd := Nat.log 2 d + 1
    have hd_le_2 : d ≤ 2 ^ kd := (Nat.lt_pow_succ_log_self (by norm_num) d).le
    have hd_le_S : d ≤ S ^ kd := hd_le_2.trans (Nat.pow_le_pow_left hS kd)
    have hlogS : 2 ^ Nat.log 2 S ≤ S := Nat.pow_log_le_self 2 (by omega)
    have h1 : d ^ (C₁ * Nat.log 2 S) ≤ S ^ (kd * C₁) := calc
      d ^ (C₁ * Nat.log 2 S)
          ≤ (2 ^ kd) ^ (C₁ * Nat.log 2 S) := Nat.pow_le_pow_left hd_le_2 _
      _ = (2 ^ Nat.log 2 S) ^ (kd * C₁) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
      _ ≤ S ^ (kd * C₁) := Nat.pow_le_pow_left hlogS _
    have h2 : d ^ (C₁ + 1) ≤ S ^ (kd * (C₁ + 1)) := calc
      d ^ (C₁ + 1) ≤ (S ^ kd) ^ (C₁ + 1) := Nat.pow_le_pow_left hd_le_S _
      _ = S ^ (kd * (C₁ + 1)) := by rw [← pow_mul]
    have hexp : armR C₁ S + 1 = C₁ * Nat.log 2 S + (C₁ + 1) := by unfold armR; ring
    rw [hexp, pow_add]
    calc d ^ (C₁ * Nat.log 2 S) * d ^ (C₁ + 1)
        ≤ S ^ (kd * C₁) * S ^ (kd * (C₁ + 1)) := Nat.mul_le_mul h1 h2
      _ = S ^ (kd * C₁ + kd * (C₁ + 1)) := by rw [← pow_add]
      _ = S ^ (kd * (2 * C₁ + 1)) := by congr 1; ring
  exact_mod_cast hnat

/-- Elementary bounds from `dyScale m = s`. -/
private lemma arm_bad_dyScale_bounds {m s : ℕ} (h : dyScale m = s) :
    1 ≤ s ∧ m < 2 * s ∧ s ≤ m + 1 := by
  unfold dyScale at h
  have hs1 : 1 ≤ s := by rw [← h]; exact Nat.one_le_pow _ _ (by norm_num)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.log_zero_right, pow_zero] at h
    omega
  · have hlo : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 (by omega)
    have hhi : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
    rw [pow_succ, mul_comm, h] at hhi
    rw [h] at hlo
    omega

/-- `armLen σ m ≤ armSz σ s` whenever `dyScale m = s`. -/
private lemma arm_bad_armLen_le_armSz (σ : List (ℕ × ℕ)) {m s : ℕ} (h : dyScale m = s) :
    armLen σ m ≤ armSz σ s := by
  have ⟨_, hm, _⟩ := arm_bad_dyScale_bounds h
  unfold armLen armSz; omega

/-- At most `armSz σ s` values of `m` have `dyScale m = s`. -/
private lemma arm_bad_card_dyScale_le (N : ℕ) (σ : List (ℕ × ℕ)) (s : ℕ) :
    ((range (N + 1)).filter (fun m => dyScale m = s)).card ≤ armSz σ s := by
  have hsub : (range (N + 1)).filter (fun m => dyScale m = s) ⊆ range (2 * s) := by
    intro m hm
    rw [mem_filter] at hm
    rw [mem_range]
    exact (arm_bad_dyScale_bounds hm.2).2.1
  calc ((range (N + 1)).filter (fun m => dyScale m = s)).card
      ≤ (range (2 * s)).card := Finset.card_le_card hsub
    _ = 2 * s := Finset.card_range _
    _ ≤ armSz σ s := by unfold armSz; omega

/-- Marginalization of the clock record law onto an earlier horizon `k' ≤ k`. -/
private lemma arm_bad_sum_recs_recPre {V : Type} [Fintype V] [DecidableEq V]
    {M : SCClock.ClockData V} (hM : M.Valid) {k' k : ℕ} (hk : k' ≤ k)
    (F : List (Finset V) → ℝ) :
    ∑ r ∈ M.recs k, M.recordProb r * F (recPre r k') =
      ∑ r ∈ M.recs k', M.recordProb r * F r := by
  induction k with
  | zero =>
    have hk0 : k' = 0 := Nat.le_zero.mp hk
    subst hk0
    refine sum_congr rfl fun r hr => ?_
    have hl := SCClock.ClockData.length_of_mem_recs hr
    simp [recPre, hl]
  | succ k ih =>
    rcases hk.eq_or_lt with rfl | hlt
    · refine sum_congr rfl fun r hr => ?_
      have hl := SCClock.ClockData.length_of_mem_recs hr
      simp [recPre, hl]
    · have hk' : k' ≤ k := Nat.lt_succ_iff.mp hlt
      rw [SCClock.ClockData.sum_recs_succ hM k, ← ih hk']
      refine sum_congr rfl fun r hr => ?_
      have hl := SCClock.ClockData.length_of_mem_recs hr
      have hdrop : ∀ N, recPre (N :: r) k' = recPre r k' := fun N => by
        unfold recPre
        rw [List.length_cons, hl, show k + 1 - k' = (k - k') + 1 by omega, List.drop_succ_cons]
      simp_rw [hdrop, ← sum_mul]
      by_cases h0 : M.recordProb r = 0
      · simp [h0]
      · rw [SCClock.ClockData.sum_transProb_aux hM (SCClock.ClockData.annSet_valid_aux h0).1 k,
          one_mul]

/-- Cauchy–Schwarz over clock records. -/
private lemma arm_bad_cs_recs {V : Type*} [Fintype V] [DecidableEq V]
    {M : SCClock.ClockData V} (hM : M.Valid) (k : ℕ) (X Y : List (Finset V) → ℝ) :
    ∑ r ∈ M.recs k, M.recordProb r * (X r * Y r) ≤
      Real.sqrt (∑ r ∈ M.recs k, M.recordProb r * X r ^ 2) *
        Real.sqrt (∑ r ∈ M.recs k, M.recordProb r * Y r ^ 2) := by
  have hp : ∀ r ∈ M.recs k, 0 ≤ M.recordProb r := fun r _ => SCClock.ClockData.recordProb_nonneg hM r
  have e1 : ∑ r ∈ M.recs k, M.recordProb r * (X r * Y r) =
      ∑ r ∈ M.recs k, (Real.sqrt (M.recordProb r) * X r) * (Real.sqrt (M.recordProb r) * Y r) := by
    refine sum_congr rfl fun r hr => ?_
    have hs : Real.sqrt (M.recordProb r) * Real.sqrt (M.recordProb r) = M.recordProb r :=
      Real.mul_self_sqrt (hp r hr)
    calc M.recordProb r * (X r * Y r)
        = (Real.sqrt (M.recordProb r) * Real.sqrt (M.recordProb r)) * (X r * Y r) := by rw [hs]
      _ = _ := by ring
  have e2 : ∀ W : List (Finset V) → ℝ,
      ∑ r ∈ M.recs k, (Real.sqrt (M.recordProb r) * W r) ^ 2 =
        ∑ r ∈ M.recs k, M.recordProb r * W r ^ 2 := fun W =>
    sum_congr rfl fun r hr => by rw [mul_pow, Real.sq_sqrt (hp r hr)]
  rw [e1, ← e2 X, ← e2 Y]
  exact Real.sum_mul_le_sqrt_mul_sqrt (M.recs k) _ _

/-- `E[X] ≤ √(E[X²])` under the record probability measure. -/
private lemma arm_bad_l1_le_sqrt_l2 {V : Type*} [Fintype V] [DecidableEq V]
    {M : SCClock.ClockData V} (hM : M.Valid) (k : ℕ) (X : List (Finset V) → ℝ) :
    ∑ r ∈ M.recs k, M.recordProb r * X r ≤
      Real.sqrt (∑ r ∈ M.recs k, M.recordProb r * X r ^ 2) := by
  have h := arm_bad_cs_recs hM k X (fun _ => 1)
  simp only [mul_one, one_pow, SCClock.ClockData.sum_recordProb hM k, Real.sqrt_one] at h
  exact h

/-- `0 ≤ bFail G d h x`. -/
private lemma arm_bad_bFail_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (h : ℕ) (x : V) : 0 ≤ bFail G d h x := by
  unfold bFail
  exact sum_nonneg fun l hl => Walks.disp_nonneg x hd hdeg (mem_filter.1 hl).1

/-- `0 ≤ armCost`. -/
private lemma arm_bad_armCost_nonneg {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (T : Finset V) {d : ℕ} (hd : 1 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (C₁ D D' : ℕ) (i : V) (S : ℕ) :
    0 ≤ armCost G T d C₁ D D' i S := by
  unfold armCost
  refine add_nonneg (sum_nonneg fun x _ => mul_nonneg (SCGreen.greenLe_nonneg _ _ _ _ _) ?_)
    (sum_nonneg fun x _ => mul_nonneg (SCGreen.greenLe_nonneg _ _ _ _ _)
      (arm_bad_bFail_nonneg hd hdeg _ x))
  split_ifs <;> norm_num

/-- `1 ≤ armCost` when the initial vertex `i` fails `armPass`. -/
private lemma arm_bad_one_le_armCost_of_not_pass {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (T : Finset V) {d : ℕ} (hd : 1 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (C₁ D D' : ℕ) (i : V) (S : ℕ)
    (hfail : ¬ armPass G T d i S D D' i) :
    1 ≤ armCost G T d C₁ D D' i S := by
  classical
  unfold armCost
  have h1 : 1 ≤ SCGreen.greenLe (restr G T) d S i i := by
    have h0 : 1 ≤ SCGreen.greenLe (restr G T) d 0 i i := by
      have := SCClkHard.N.pow_le_greenLe hd (restr G T)
        (SimpleGraph.Walk.nil : (restr G T).Walk i i) (h := 0) le_rfl
      simpa using this
    exact h0.trans (SCGreen.greenLe_mono (restr G T) d (Nat.zero_le S) i i)
  have h2 : SCGreen.greenLe (restr G T) d S i i *
      (if armPass G T d i S D D' i then (0 : ℝ) else 1) ≤
      ∑ x, SCGreen.greenLe (restr G T) d S i x *
        (if armPass G T d i S D D' x then 0 else 1) :=
    single_le_sum (f := fun x => SCGreen.greenLe (restr G T) d S i x *
        (if armPass G T d i S D D' x then (0 : ℝ) else 1))
      (fun x _ => mul_nonneg (SCGreen.greenLe_nonneg _ _ _ _ _) (by split_ifs <;> norm_num))
      (mem_univ i)
  have h3 : 0 ≤ ∑ x, SCGreen.greenLe G d S i x * bFail G d (S + armR C₁ S) x :=
    sum_nonneg fun x _ => mul_nonneg (SCGreen.greenLe_nonneg _ _ _ _ _)
      (arm_bad_bFail_nonneg hd hdeg _ x)
  rw [if_neg hfail, mul_one] at h2
  exact le_add_of_le_of_nonneg (h1.trans h2) h3

/-- `bFail G d (S + armR C₁ S) i ≤ armCost G T d C₁ D D' i S`. -/
private lemma arm_bad_bFail_le_armCost {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (T : Finset V) {d : ℕ} (hd : 1 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (C₁ D D' : ℕ) (i : V) (S : ℕ) :
    bFail G d (S + armR C₁ S) i ≤ armCost G T d C₁ D D' i S := by
  classical
  unfold armCost
  have h1 : 1 ≤ SCGreen.greenLe G d S i i := by
    have h0 : 1 ≤ SCGreen.greenLe G d 0 i i := by
      have := SCClkHard.N.pow_le_greenLe hd G (SimpleGraph.Walk.nil : G.Walk i i) (h := 0) le_rfl
      simpa using this
    exact h0.trans (SCGreen.greenLe_mono G d (Nat.zero_le S) i i)
  have hb0 := arm_bad_bFail_nonneg hd hdeg (S + armR C₁ S) i
  have h1b : bFail G d (S + armR C₁ S) i ≤
      SCGreen.greenLe G d S i i * bFail G d (S + armR C₁ S) i :=
    le_mul_of_one_le_left hb0 h1
  have h2 : SCGreen.greenLe G d S i i * bFail G d (S + armR C₁ S) i ≤
      ∑ x, SCGreen.greenLe G d S i x * bFail G d (S + armR C₁ S) x :=
    single_le_sum (f := fun x => SCGreen.greenLe G d S i x * bFail G d (S + armR C₁ S) x)
      (fun x _ => mul_nonneg (SCGreen.greenLe_nonneg _ _ _ _ _)
        (arm_bad_bFail_nonneg hd hdeg _ x)) (mem_univ i)
  have h3 : 0 ≤ ∑ x, SCGreen.greenLe (restr G T) d S i x *
      (if armPass G T d i S D D' x then (0 : ℝ) else 1) :=
    sum_nonneg fun x _ => mul_nonneg (SCGreen.greenLe_nonneg _ _ _ _ _) (by split_ifs <;> norm_num)
  exact le_add_of_nonneg_of_le h3 (h1b.trans h2)

/-- Monotonicity of `armFac` under taking a prefix of `σ`, for `1 ≤ C`. -/
private lemma arm_bad_armFac_take_le {C : ℝ} (hC : 1 ≤ C) (D₁ : ℕ) (σ : List (ℕ × ℕ)) (q : ℕ) :
    armFac C D₁ (σ.take q) ≤ armFac C D₁ σ := by
  unfold armFac
  have hlen : (σ.take q).length ≤ σ.length := by simp
  have hpow : C ^ ((σ.take q).length + 1) ≤ C ^ (σ.length + 1) :=
    pow_le_pow_right₀ hC (by omega)
  have hprod : ((σ.take q).map (fun p => ((p.2 : ℝ) + 1) ^ D₁)).prod ≤
      (σ.map (fun p => ((p.2 : ℝ) + 1) ^ D₁)).prod := by
    conv_rhs => rw [← List.take_append_drop q σ]
    rw [List.map_append, List.prod_append]
    refine le_mul_of_one_le_right (rdn_lls_prod_nonneg _ (fun _ => by positivity) _) ?_
    exact rdn_lls_one_le_prod _ (fun p => one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) p.2])) _
  exact mul_le_mul hpow hprod (rdn_lls_prod_nonneg _ (fun _ => by positivity) _) (by positivity)

/-- Product of `armFac` for `σ.take (q - 1)` and `[]` when `1 ≤ q ≤ σ.length` and `1 ≤ C`. -/
private lemma arm_bad_armFac_split_le {C : ℝ} (hC : 1 ≤ C) (D₁ : ℕ) (σ : List (ℕ × ℕ))
    {q : ℕ} (hq1 : 1 ≤ q) (hq2 : q ≤ σ.length) :
    armFac C D₁ (σ.take (q - 1)) * armFac C D₁ [] ≤ armFac C D₁ σ := by
  unfold armFac
  simp only [List.length_nil, zero_add, pow_one, List.map_nil, List.prod_nil, mul_one]
  have hlen : (σ.take (q - 1)).length = q - 1 := List.length_take_of_le (by omega)
  rw [hlen, mul_right_comm, ← pow_succ]
  have hpow : C ^ (q - 1 + 1 + 1) ≤ C ^ (σ.length + 1) := pow_le_pow_right₀ hC (by omega)
  have hprod : ((σ.take (q - 1)).map (fun p => ((p.2 : ℝ) + 1) ^ D₁)).prod ≤
      (σ.map (fun p => ((p.2 : ℝ) + 1) ^ D₁)).prod := by
    conv_rhs => rw [← List.take_append_drop (q - 1) σ]
    rw [List.map_append, List.prod_append]
    refine le_mul_of_one_le_right (rdn_lls_prod_nonneg _ (fun _ => by positivity) _) ?_
    exact rdn_lls_one_le_prod _ (fun p => one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) p.2])) _
  exact mul_le_mul hpow hprod (rdn_lls_prod_nonneg _ (fun _ => by positivity) _) (by positivity)

/-! ## §2. Fixed-length piece and chain row sums with exponential decay -/

/-- Fixed-length row sum of a piece with exponential decay from `intW_sq_le`. -/
private lemma arm_bad_piece_rowsum_exp {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) {cI CI : ℝ} (hCI : 0 ≤ CI)
    (hI : ∀ (κ : DescCfg V) (x : V), κ.Valid G d x → ∀ (l : ℕ) (f : V → ℝ),
      (∑ z, intRow G d κ x l z * f z) ^ 2 ≤
        CI * Real.exp (-(cI * min κ.τ 1 * l)) * ∑ z, Walks.greenLen G d l x z * f z ^ 2)
    {κ : DescCfg V} (hκ : RdnLGood G d κ) (l : ℕ) (y : V) :
    ∑ z, rdIntRowT G d κ l y z ≤
      Real.sqrt (2 * CI) * Real.exp (-(cI / 2 * min κ.τ 1 * l)) := by
  unfold rdIntRowT
  by_cases hy : y ∈ κ.T
  · simp only [if_pos hy]
    have h0 : 0 ≤ ∑ z, intRow G d κ y l z := sum_nonneg fun z _ =>
      rd_intRow_nonneg (fun v => (hκ.1 v).1) κ rfl y l z
    have h1 := hI κ y (rdn_lls_good_valid hκ hy) l (fun _ => 1)
    simp only [mul_one, one_pow] at h1
    have hg := rdn_lls_sum_greenLen_le_two G d hd hdeg l y
    have h2 : (∑ z, intRow G d κ y l z) ^ 2 ≤
        (2 * CI) * Real.exp (-(cI * min κ.τ 1 * l)) := by
      calc _ ≤ _ := h1
        _ ≤ CI * Real.exp (-(cI * min κ.τ 1 * l)) * 2 :=
            mul_le_mul_of_nonneg_left hg (by positivity)
        _ = (2 * CI) * Real.exp (-(cI * min κ.τ 1 * l)) := by ring
    calc ∑ z, intRow G d κ y l z = Real.sqrt ((∑ z, intRow G d κ y l z) ^ 2) :=
          (Real.sqrt_sq h0).symm
      _ ≤ Real.sqrt ((2 * CI) * Real.exp (-(cI * min κ.τ 1 * l))) := Real.sqrt_le_sqrt h2
      _ = Real.sqrt (2 * CI) * Real.sqrt (Real.exp (-(cI * min κ.τ 1 * l))) :=
          Real.sqrt_mul (by positivity) _
      _ = Real.sqrt (2 * CI) * Real.exp (-(cI / 2 * min κ.τ 1 * l)) := by
          rw [rd_sqrt_exp]; congr 2; ring
  · simp only [if_neg hy, sum_const_zero]
    positivity

/-- Row sum of `L ++ [last]` when `L` has per-piece bound `R` and `last` has bound `R_last`. -/
private lemma arm_bad_chain_append_rowsum {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {R R_last : ℝ} (hR : 0 ≤ R)
    (hRl : 0 ≤ R_last) (L : List (DescCfg V × ℕ)) (last : DescCfg V × ℕ)
    (hL : ∀ q ∈ L, RdnLGood G d q.1) (hlast : RdnLGood G d last.1)
    (hRL : ∀ q ∈ L, ∀ y, ∑ z, rdIntRowT G d q.1 q.2 y z ≤ R)
    (hRlast : ∀ y, ∑ z, rdIntRowT G d last.1 last.2 y z ≤ R_last) (y : V) :
    ∑ z, rdChainK G d (L ++ [last]) y z ≤ R ^ L.length * R_last := by
  simp_rw [rdn_lls_chainK_append_single, Matrix.mul_apply]
  rw [Finset.sum_comm]
  calc ∑ u, ∑ z, rdChainK G d L y u * rdIntRowT G d last.1 last.2 u z
      = ∑ u, rdChainK G d L y u * ∑ z, rdIntRowT G d last.1 last.2 u z :=
        sum_congr rfl fun u _ => (mul_sum _ _ _).symm
    _ ≤ ∑ u, rdChainK G d L y u * R_last :=
        sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hRlast u) (rdn_lls_chain_nonneg L hL y u)
    _ = (∑ u, rdChainK G d L y u) * R_last := (sum_mul _ _ _).symm
    _ ≤ R ^ L.length * R_last :=
        mul_le_mul_of_nonneg_right (rdn_lls_chain_rowsum hR L hL hRL y) hRl

/-! ## §3. Splitting descent paths (`opaths`) and arm chains (`armPaths`) -/

/-- `0 ≤ SCGen.occf G c S v ≤ 1` when `0 ≤ c`. -/
private lemma arm_bad_occf_bounds {V : Type} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {c : V → ℝ} (hc : ∀ v, 0 ≤ c v) (S : Finset V) (v : V) :
    0 ≤ SCGen.occf G c S v ∧ SCGen.occf G c S v ≤ 1 := by
  have hZpos : 0 < SCGen.Zf G c S := by linarith [SCGen.one_le_Zf (G := G) hc S]
  rw [SCGen.occf_eq_sum]
  constructor
  · refine div_nonneg (sum_nonneg fun J _ => mul_nonneg (prod_nonneg fun u _ => hc u) ?_) hZpos.le
    split_ifs <;> norm_num
  · rw [div_le_one hZpos]
    unfold SCGen.Zf
    refine sum_le_sum fun J _ => ?_
    have hp : 0 ≤ ∏ u ∈ J, c u := prod_nonneg fun u _ => hc u
    split_ifs <;> linarith

/-- Splitting `intW` across a single edge `e`: `intW (Γ₁ ++ e :: Γ₂) ≤ d² · intW Γ₁ · d⁻¹ · intW Γ₂`. -/
private lemma arm_bad_intW_split_le {V : Type} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d) {c : V → ℝ} (hc : ∀ v, 0 ≤ c v)
    (Γ₁ : List (Finset V × V)) (e : Finset V × V) (Γ₂ : List (Finset V × V)) :
    intW G d c (Γ₁ ++ e :: Γ₂) ≤ (d : ℝ) ^ 2 * intW G d c Γ₁ * (d : ℝ)⁻¹ * intW G d c Γ₂ := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hfac : ∀ q : Finset V × V, 0 ≤ (d : ℝ) * SCGen.occf G c q.1 q.2 ∧
      (d : ℝ) * SCGen.occf G c q.1 q.2 ≤ d := fun q => by
    have hb := arm_bad_occf_bounds (G := G) hc q.1 q.2
    exact ⟨mul_nonneg hd0.le hb.1, by nlinarith⟩
  have hprod_nn : ∀ L : List (Finset V × V),
      0 ≤ (L.map (fun q => (d : ℝ) * SCGen.occf G c q.1 q.2)).prod := fun L =>
    List.prod_nonneg fun x hx => by
      rw [List.mem_map] at hx; obtain ⟨q, -, rfl⟩ := hx; exact (hfac q).1
  have hdropLast_le : ∀ L : List (Finset V × V),
      (L.map (fun q => (d : ℝ) * SCGen.occf G c q.1 q.2)).prod ≤
        (d : ℝ) * (L.dropLast.map (fun q => (d : ℝ) * SCGen.occf G c q.1 q.2)).prod := by
    intro L
    cases L using List.reverseRecOn with
    | nil => simp; linarith
    | append_singleton L' q =>
      rw [List.dropLast_append_of_ne_nil (by simp : [q] ≠ []), List.dropLast_singleton,
        List.append_nil, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, mul_comm]
      exact mul_le_mul_of_nonneg_right (hfac q).2 (hprod_nn L')
  unfold intW
  have hlen : (Γ₁ ++ e :: Γ₂).length = Γ₁.length + 1 + Γ₂.length := by simp; omega
  rw [hlen, pow_add, pow_add, pow_one]
  cases Γ₂ with
  | nil =>
    have hdl : (Γ₁ ++ [e]).dropLast = Γ₁ := by
      rw [List.dropLast_append_of_ne_nil (by simp : [e] ≠ []), List.dropLast_singleton,
        List.append_nil]
    rw [hdl]
    simp only [List.length_nil, pow_zero, List.dropLast_nil, List.map_nil, List.prod_nil, mul_one]
    have h1 := hdropLast_le Γ₁
    have h2 : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    have hp1 := hprod_nn Γ₁.dropLast
    have hinv : 0 ≤ ((d : ℝ)⁻¹) ^ Γ₁.length * (d : ℝ)⁻¹ := by positivity
    calc ((d : ℝ)⁻¹) ^ Γ₁.length * (d : ℝ)⁻¹ *
          (Γ₁.map (fun q => (d : ℝ) * SCGen.occf G c q.1 q.2)).prod
        ≤ ((d : ℝ)⁻¹) ^ Γ₁.length * (d : ℝ)⁻¹ *
            ((d : ℝ) * (Γ₁.dropLast.map (fun q => (d : ℝ) * SCGen.occf G c q.1 q.2)).prod) :=
          mul_le_mul_of_nonneg_left h1 hinv
      _ ≤ ((d : ℝ)⁻¹) ^ Γ₁.length * (d : ℝ)⁻¹ *
            ((d : ℝ) ^ 2 * (Γ₁.dropLast.map (fun q => (d : ℝ) * SCGen.occf G c q.1 q.2)).prod) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hp1) hinv
      _ = _ := by ring
  | cons q₂ Γ₂' =>
    have hdl : (Γ₁ ++ e :: q₂ :: Γ₂').dropLast = Γ₁ ++ e :: (q₂ :: Γ₂').dropLast := by
      rw [List.dropLast_append_of_ne_nil (by simp : e :: q₂ :: Γ₂' ≠ []),
        List.dropLast_cons_of_ne_nil (by simp)]
    rw [hdl, List.map_append, List.prod_append, List.map_cons, List.prod_cons]
    have h1 := hdropLast_le Γ₁
    have h2 := (hfac e).2
    have hp1 := hprod_nn Γ₁.dropLast
    have hp2 := hprod_nn (q₂ :: Γ₂').dropLast
    have hinv : 0 ≤ ((d : ℝ)⁻¹) ^ Γ₁.length * (d : ℝ)⁻¹ * ((d : ℝ)⁻¹) ^ (q₂ :: Γ₂').length := by
      positivity
    have hmul : (Γ₁.map (fun q => (d : ℝ) * SCGen.occf G c q.1 q.2)).prod *
        (((d : ℝ) * SCGen.occf G c e.1 e.2) *
          ((q₂ :: Γ₂').dropLast.map (fun q => (d : ℝ) * SCGen.occf G c q.1 q.2)).prod) ≤
        ((d : ℝ) * (Γ₁.dropLast.map (fun q => (d : ℝ) * SCGen.occf G c q.1 q.2)).prod) *
          ((d : ℝ) * ((q₂ :: Γ₂').dropLast.map (fun q => (d : ℝ) * SCGen.occf G c q.1 q.2)).prod) :=
      mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 hp2)
        (mul_nonneg (hfac e).1 hp2) (mul_nonneg hd0.le hp1)
    calc ((d : ℝ)⁻¹) ^ Γ₁.length * (d : ℝ)⁻¹ * ((d : ℝ)⁻¹) ^ (q₂ :: Γ₂').length * _
        ≤ ((d : ℝ)⁻¹) ^ Γ₁.length * (d : ℝ)⁻¹ * ((d : ℝ)⁻¹) ^ (q₂ :: Γ₂').length *
            (((d : ℝ) * (Γ₁.dropLast.map (fun q => (d : ℝ) * SCGen.occf G c q.1 q.2)).prod) *
              ((d : ℝ) * ((q₂ :: Γ₂').dropLast.map (fun q => (d : ℝ) * SCGen.occf G c q.1 q.2)).prod)) :=
          mul_le_mul_of_nonneg_left hmul hinv
      _ = _ := by ring

/-- Fuel independence of `opathsN` for `n ≥ T.card + 1`. -/
private lemma arm_bad_opathsN_eq_opaths {V : Type} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord)
    {T : Finset V} {x z : V} (hx : x ∈ T) :
    ∀ {n : ℕ}, T.card + 1 ≤ n → SCGen.opathsN ord n T x z = SCGen.opaths ord T x z := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = T.card + 1 + k := ⟨n - (T.card + 1), by omega⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih (by omega), show T.card + 1 + (k + 1) = (T.card + 1 + k) + 1 by omega]
    exact c7_opathsN_fuel hord z (T.card + 1 + k) T x hx (by omega)

/-- Every descent path `Γ ∈ opathsN ord n T x z` (`x ∈ T`) split at an internal step
`Γ = Γ₁ ++ e :: Γ₂` produces a valid prefix `Γ₁`, child step `e`, and suffix `Γ₂`. -/
private lemma arm_bad_opathsN_split {V : Type} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord) (z : V) :
    ∀ (n : ℕ) (T : Finset V) (x : V) (Γ₁ : List (Finset V × V)) (e : Finset V × V)
      (Γ₂ : List (Finset V × V)),
      x ∈ T → T.card + 1 ≤ n → Γ₁ ++ e :: Γ₂ ∈ SCGen.opathsN ord n T x z →
      let last := Γ₁.getLastD (T, x)
      last.2 = pieceEnd x Γ₁ ∧ last.2 ∈ last.1 ∧ last.1 ⊆ T ∧
        e ∈ SCGen.kids (last.1.erase last.2) (ord last.1 last.2) ∧
        e.2 ∈ e.1 ∧ e.1 ⊆ T ∧ G.Adj last.2 e.2 ∧
        Γ₁ ∈ SCGen.opaths ord T x last.2 ∧
        Γ₂ ∈ SCGen.opaths ord e.1 e.2 z := by
  intro n
  induction n with
  | zero => intro T x _ _ _ _ hn; omega
  | succ n ih =>
    intro T x Γ₁ e Γ₂ hx hn hmem
    rw [intW_sq_le_opathsN_succ] at hmem
    by_cases hxz : x = z
    · rw [if_pos hxz, List.mem_singleton] at hmem
      have : (Γ₁ ++ e :: Γ₂).length = 0 := by rw [hmem]; rfl
      simp at this
    · rw [if_neg hxz, List.mem_flatMap] at hmem
      obtain ⟨p, hp, hmap⟩ := hmem
      rw [List.mem_map] at hmap
      obtain ⟨γ, hγ, heq⟩ := hmap
      have hpk := SCGen.mem_kids hp
      have hp_ord := ((hord T x).2 p.2).1 hpk.2
      have hp_sub : p.1 ⊆ T := hpk.1.trans (erase_subset x T)
      have hp_mem : p.2 ∈ p.1 := SCGen.kids_root_mem (fun u hu => by
          have := ((hord T x).2 u).1 hu; exact mem_erase.2 ⟨this.2.1, this.1⟩) (hord T x).1 hp
      have hp_card : p.1.card + 1 ≤ n := by
        have h1 := card_le_card hpk.1
        rw [card_erase_of_mem hx] at h1
        have h2 := card_pos.2 ⟨x, hx⟩
        omega
      cases Γ₁ with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        dsimp only
        simp only [List.getLastD_nil]
        refine ⟨rfl, hx, Subset.rfl, hp, hp_mem, hp_sub, hp_ord.2.2, ?_, ?_⟩
        · unfold SCGen.opaths
          rw [intW_sq_le_opathsN_succ, if_pos rfl]
          exact List.mem_singleton_self _
        · rwa [← arm_bad_opathsN_eq_opaths hord hp_mem hp_card]
      | cons q Γ₁' =>
        simp only [List.cons_append, List.cons.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        have hrec := ih p.1 p.2 Γ₁' e Γ₂ hp_mem hp_card hγ
        have hlast_eq : (p :: Γ₁').getLastD (T, x) = Γ₁'.getLastD p := by
          cases Γ₁' <;> simp [List.getLastD]
        have hpe_eq : pieceEnd x (p :: Γ₁') = pieceEnd p.2 Γ₁' := by
          cases Γ₁' <;> simp [pieceEnd, List.getLastD]
        dsimp only at hrec ⊢
        rw [hlast_eq, hpe_eq]
        refine ⟨hrec.1, hrec.2.1, hrec.2.2.1.trans hp_sub, hrec.2.2.2.1, hrec.2.2.2.2.1,
          hrec.2.2.2.2.2.1.trans hp_sub, hrec.2.2.2.2.2.2.1, ?_, hrec.2.2.2.2.2.2.2.2⟩
        -- show `p :: Γ₁' ∈ SCGen.opaths ord T x (Γ₁'.getLastD p).2`
        have hprops := intW_sq_le_path_props hord z n p.1 p.2 (Γ₁' ++ e :: Γ₂) hγ
        have hlast_mem : (Γ₁'.getLastD p).2 ∈ p.2 :: (Γ₁' ++ e :: Γ₂).map Prod.snd := by
          cases Γ₁' with
          | nil => simp [List.getLastD]
          | cons r Γ₁'' =>
            have hgl : (r :: Γ₁'').getLastD p ∈ r :: Γ₁'' := by
              cases Γ₁'' with
              | nil => simp [List.getLastD]
              | cons s t =>
                simp only [List.getLastD]
                right
                exact List.getLast_mem (l := s :: t) (by simp)
            right
            rw [List.map_append]
            exact List.mem_append.2 (Or.inl (List.mem_map.2 ⟨_, hgl, rfl⟩))
        have hne_x : x ≠ (Γ₁'.getLastD p).2 := by
          intro he
          have hmem_p : (Γ₁'.getLastD p).2 ∈ p.1 := by
            rcases List.mem_cons.1 hlast_mem with h | h
            · rw [h]; exact hp_mem
            · exact (hprops.1 _ h).1
          rw [← he] at hmem_p
          exact (mem_erase.1 (hpk.1 hmem_p)).1 rfl
        unfold SCGen.opaths
        rw [intW_sq_le_opathsN_succ, if_neg hne_x, List.mem_flatMap]
        refine ⟨p, hp, List.mem_map.2 ⟨Γ₁', ?_, rfl⟩⟩
        have hcard_p : p.1.card + 1 ≤ T.card := by
          have h1 := card_le_card hpk.1
          rw [card_erase_of_mem hx] at h1
          have h2 := card_pos.2 ⟨x, hx⟩
          omega
        rw [arm_bad_opathsN_eq_opaths hord hp_mem hcard_p]
        exact hrec.2.2.2.2.2.2.2.1

/-- `Γ` in `opaths` with `a < Γ.length` is uniquely determined by `(Γ.take a, Γ[a].2, Γ.drop (a+1))`. -/
private lemma arm_bad_opaths_split_inj {V : Type} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord)
    {T : Finset V} {x z : V} (hx : x ∈ T) {a : ℕ}
    {Γ Γ' : List (Finset V × V)}
    (hΓ : Γ ∈ SCGen.opaths ord T x z) (hΓ' : Γ' ∈ SCGen.opaths ord T x z)
    (ha : a < Γ.length) (ha' : a < Γ'.length)
    (h1 : Γ.take a = Γ'.take a) (h2 : (Γ[a]'ha).2 = (Γ'[a]'ha').2)
    (h3 : Γ.drop (a + 1) = Γ'.drop (a + 1)) : Γ = Γ' := by
  have heq : Γ = Γ.take a ++ (Γ[a]'ha) :: Γ.drop (a + 1) := by
    have := (List.take_append_drop a Γ).symm
    rw [List.drop_eq_getElem_cons ha] at this
    exact this
  have heq' : Γ' = Γ'.take a ++ (Γ'[a]'ha') :: Γ'.drop (a + 1) := by
    have := (List.take_append_drop a Γ').symm
    rw [List.drop_eq_getElem_cons ha'] at this
    exact this
  have hs := arm_bad_opathsN_split hord z (T.card + 1) T x (Γ.take a) (Γ[a]'ha) (Γ.drop (a + 1))
    hx le_rfl (heq ▸ hΓ)
  have hs' := arm_bad_opathsN_split hord z (T.card + 1) T x (Γ'.take a) (Γ'[a]'ha')
    (Γ'.drop (a + 1)) hx le_rfl (heq' ▸ hΓ')
  rw [← h1] at hs'
  set last := (Γ.take a).getLastD (T, x)
  have hnd : ((SCGen.kids (last.1.erase last.2) (ord last.1 last.2)).map Prod.snd).Nodup := by
    rw [intW_sq_le_kids_snd]; exact (hord last.1 last.2).1
  have he : Γ[a]'ha = Γ'[a]'ha' :=
    List.inj_on_of_nodup_map hnd hs.2.2.2.1 hs'.2.2.2.1 h2
  rw [heq, heq', h1, he, h3]

/-- Splitting a fixed-length descent sum across step `a` (bounding the suffix of length `b` by
its uniform fixed-length row sum with exponential decay). -/
private lemma arm_bad_opaths_split_sum {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) {cI CI : ℝ} (hCI : 0 ≤ CI)
    (hI : ∀ (κ : DescCfg V) (x : V), κ.Valid G d x → ∀ (l : ℕ) (f : V → ℝ),
      (∑ z, intRow G d κ x l z * f z) ^ 2 ≤
        CI * Real.exp (-(cI * min κ.τ 1 * l)) * ∑ z, Walks.greenLen G d l x z * f z ^ 2)
    {T : Finset V} {κ : DescCfg V} (hκT : κ.T ⊆ T) (hκ : RdnLGood G d κ)
    {x₀ : V} (hx₀ : x₀ ∈ κ.T) (a b : ℕ) (P : List (Finset V × V) → V → Prop)
    [∀ γ w, Decidable (P γ w)] :
    ∑ z, (((SCGen.opaths κ.ord κ.T x₀ z).filter (fun Γ =>
        Γ.length = a + 1 + b ∧ if h : a < Γ.length then P (Γ.take a) (Γ[a]'h).2 else False)).map
      (intW G d (bDisc κ.b κ.τ))).sum ≤
      (d : ℝ) ^ 2 * (d : ℝ)⁻¹ *
        (Real.sqrt (2 * CI) * Real.exp (-(cI / 2 * min κ.τ 1 * b))) *
        ∑ y, ∑ w, if (restr G T).Adj y w then
          (((SCGen.opaths κ.ord κ.T x₀ y).filter (fun Γ₁ => Γ₁.length = a ∧ P Γ₁ w)).map
            (intW G d (bDisc κ.b κ.τ))).sum
        else 0 := by
  classical
  set c := bDisc κ.b κ.τ
  have hc0 : ∀ v, 0 ≤ c v := fun v => mul_nonneg (hκ.1 v).1 (Real.exp_pos _).le
  set B := Real.sqrt (2 * CI) * Real.exp (-(cI / 2 * min κ.τ 1 * b))
  have hB0 : 0 ≤ B := by positivity
  -- convert each `z`-sum to a Finset sum via `Nodup`
  let S : V → Finset (List (Finset V × V)) := fun z =>
    ((SCGen.opaths κ.ord κ.T x₀ z).filter (fun Γ =>
      Γ.length = a + 1 + b ∧ if h : a < Γ.length then P (Γ.take a) (Γ[a]'h).2 else False)).toFinset
  have hSnd : ∀ z, ((SCGen.opaths κ.ord κ.T x₀ z).filter (fun Γ =>
      Γ.length = a + 1 + b ∧ if h : a < Γ.length then P (Γ.take a) (Γ[a]'h).2 else False)).Nodup :=
    fun z => (intW_sq_le_paths_nodup hκ.2.2 z _ _ _).filter _
  have hLHS : ∑ z, (((SCGen.opaths κ.ord κ.T x₀ z).filter (fun Γ =>
        Γ.length = a + 1 + b ∧ if h : a < Γ.length then P (Γ.take a) (Γ[a]'h).2 else False)).map
      (intW G d c)).sum =
      ∑ p ∈ (univ : Finset V).sigma S, intW G d c p.2 := by
    rw [Finset.sum_sigma]
    exact sum_congr rfl fun z _ => (List.sum_toFinset _ (hSnd z)).symm
  -- fiber the sigma-finset by `(y, w, Γ₁)` where `Γ₁ = Γ.take a`, `w = Γ[a].2`, `y = pieceEnd x₀ Γ₁`
  let Lpre : V → V → Finset (List (Finset V × V)) := fun y w =>
    if (restr G T).Adj y w then
      ((SCGen.opaths κ.ord κ.T x₀ y).filter (fun Γ₁ => Γ₁.length = a ∧ P Γ₁ w)).toFinset
    else ∅
  have hPreNd : ∀ y w, ((SCGen.opaths κ.ord κ.T x₀ y).filter
      (fun Γ₁ => Γ₁.length = a ∧ P Γ₁ w)).Nodup :=
    fun y w => (intW_sq_le_paths_nodup hκ.2.2 y _ _ _).filter _
  -- for each `(y, w, Γ₁)` define the candidate next node `e` (if unique in `kids`), and bound the fiber
  let key : (Σ _ : V, List (Finset V × V)) → V × V × List (Finset V × V) := fun p =>
    let Γ₁ := p.2.take a
    let w := (p.2.getD a (κ.T, x₀)).2
    (pieceEnd x₀ Γ₁, w, Γ₁)
  let Tkeys : Finset (V × V × List (Finset V × V)) :=
    ((univ : Finset V) ×ˢ (univ : Finset V)).biUnion fun yw =>
      (Lpre yw.1 yw.2).image fun Γ₁ => (yw.1, yw.2, Γ₁)
  have hmaps : ∀ p ∈ (univ : Finset V).sigma S, key p ∈ Tkeys := by
    intro p hp
    rw [Finset.mem_sigma] at hp
    have hmem : p.2 ∈ (SCGen.opaths κ.ord κ.T x₀ p.1).filter (fun Γ =>
        Γ.length = a + 1 + b ∧ if h : a < Γ.length then P (Γ.take a) (Γ[a]'h).2 else False) :=
      List.mem_toFinset.1 hp.2
    rw [List.mem_filter] at hmem
    have hlen : p.2.length = a + 1 + b := (of_decide_eq_true hmem.2).1
    have ha : a < p.2.length := by omega
    have hP : P (p.2.take a) (p.2[a]'ha).2 := by
      have h2 := (of_decide_eq_true hmem.2).2
      simpa [ha] using h2
    have heq : p.2 = p.2.take a ++ (p.2[a]'ha) :: p.2.drop (a + 1) := by
      have := (List.take_append_drop a p.2).symm
      rw [List.drop_eq_getElem_cons ha] at this
      exact this
    have hsp := arm_bad_opathsN_split hκ.2.2 p.1 (κ.T.card + 1) κ.T x₀ (p.2.take a) (p.2[a]'ha)
      (p.2.drop (a + 1)) hx₀ le_rfl (heq ▸ hmem.1)
    dsimp only at hsp
    have hgetD : p.2.getD a (κ.T, x₀) = p.2[a]'ha := by simp [List.getD_eq_getElem?_getD, ha]
    have hadj : (restr G T).Adj (pieceEnd x₀ (p.2.take a)) (p.2[a]'ha).2 := by
      rw [← hsp.1]
      exact ⟨hsp.2.2.2.2.2.2.1, hκT (hsp.2.2.1 hsp.2.1), hκT (hsp.2.2.2.2.2.1 hsp.2.2.2.2.1)⟩
    simp only [Tkeys, Finset.mem_biUnion, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_image, key, hgetD]
    refine ⟨(pieceEnd x₀ (p.2.take a), (p.2[a]'ha).2), p.2.take a, ?_, rfl⟩
    simp only [Lpre, if_pos hadj, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨hsp.1 ▸ hsp.2.2.2.2.2.2.2.1, List.length_take_of_le (by omega), hP⟩
  -- bound each fiber `k = (y, w, Γ₁) ∈ Tkeys`
  have hfiber : ∀ k ∈ Tkeys,
      ∑ p ∈ ((univ : Finset V).sigma S).filter (fun p => key p = k), intW G d c p.2 ≤
        (d : ℝ) ^ 2 * (d : ℝ)⁻¹ * B * intW G d c k.2.2 := by
    intro k hk
    rcases k with ⟨y, w, Γ₁⟩
    set F := ((univ : Finset V).sigma S).filter (fun p => key p = (y, w, Γ₁))
    by_cases hFne : F.Nonempty
    · obtain ⟨p₀, hp₀⟩ := hFne
      have hp₀' := Finset.mem_filter.1 hp₀
      have hp₀_mem := List.mem_toFinset.1 (Finset.mem_sigma.1 hp₀'.1).2
      rw [List.mem_filter] at hp₀_mem
      have hlen₀ : p₀.2.length = a + 1 + b := (of_decide_eq_true hp₀_mem.2).1
      have ha₀ : a < p₀.2.length := by omega
      have heq₀ : p₀.2 = p₀.2.take a ++ (p₀.2[a]'ha₀) :: p₀.2.drop (a + 1) := by
        have := (List.take_append_drop a p₀.2).symm
        rw [List.drop_eq_getElem_cons ha₀] at this
        exact this
      have hk₀ := hp₀'.2
      simp only [key, Prod.mk.injEq] at hk₀
      have hΓ₁₀ : p₀.2.take a = Γ₁ := hk₀.2.2
      set e₀ := p₀.2[a]'ha₀
      have hsp₀ := arm_bad_opathsN_split hκ.2.2 p₀.1 (κ.T.card + 1) κ.T x₀ (p₀.2.take a) e₀
        (p₀.2.drop (a + 1)) hx₀ le_rfl (heq₀ ▸ hp₀_mem.1)
      dsimp only at hsp₀
      have he₀_snd : e₀.2 = w := by
        have hget : p₀.2.getD a (κ.T, x₀) = e₀ := by simp [List.getD_eq_getElem?_getD, ha₀, e₀]
        rw [← hk₀.2.1, hget]
      -- every `p ∈ F` splits with the SAME `e₀` and maps injectively into `(p.1, p.2.drop (a + 1))`
      let S₂ : V → Finset (List (Finset V × V)) := fun z =>
        ((SCGen.opaths κ.ord e₀.1 e₀.2 z).filter (fun Γ₂ => Γ₂.length = b)).toFinset
      have hS₂nd : ∀ z, ((SCGen.opaths κ.ord e₀.1 e₀.2 z).filter (fun Γ₂ => Γ₂.length = b)).Nodup :=
        fun z => (intW_sq_le_paths_nodup hκ.2.2 z _ _ _).filter _
      let g : (Σ _ : V, List (Finset V × V)) → (Σ _ : V, List (Finset V × V)) :=
        fun p => ⟨p.1, p.2.drop (a + 1)⟩
      have hg_mem : ∀ p ∈ F, g p ∈ (univ : Finset V).sigma S₂ := by
        intro p hp
        have hp' := Finset.mem_filter.1 hp
        have hp_mem := List.mem_toFinset.1 (Finset.mem_sigma.1 hp'.1).2
        rw [List.mem_filter] at hp_mem
        have hlen : p.2.length = a + 1 + b := (of_decide_eq_true hp_mem.2).1
        have ha : a < p.2.length := by omega
        have heq : p.2 = p.2.take a ++ (p.2[a]'ha) :: p.2.drop (a + 1) := by
          have := (List.take_append_drop a p.2).symm
          rw [List.drop_eq_getElem_cons ha] at this
          exact this
        have hkp := hp'.2
        simp only [key, Prod.mk.injEq] at hkp
        have hsp := arm_bad_opathsN_split hκ.2.2 p.1 (κ.T.card + 1) κ.T x₀ (p.2.take a) (p.2[a]'ha)
          (p.2.drop (a + 1)) hx₀ le_rfl (heq ▸ hp_mem.1)
        dsimp only at hsp
        have hget : p.2.getD a (κ.T, x₀) = p.2[a]'ha := by simp [List.getD_eq_getElem?_getD, ha]
        have hsnd : (p.2[a]'ha).2 = e₀.2 := by rw [he₀_snd, ← hkp.2.1, hget]
        have htake_eq : p.2.take a = p₀.2.take a := hkp.2.2.trans hΓ₁₀.symm
        rw [htake_eq] at hsp
        set last := (p₀.2.take a).getLastD (κ.T, x₀)
        have hnd : ((SCGen.kids (last.1.erase last.2) (κ.ord last.1 last.2)).map Prod.snd).Nodup := by
          rw [intW_sq_le_kids_snd]; exact (hκ.2.2 last.1 last.2).1
        have he_eq : p.2[a]'ha = e₀ :=
          List.inj_on_of_nodup_map hnd hsp.2.2.2.1 hsp₀.2.2.2.1 hsnd
        rw [Finset.mem_sigma]
        refine ⟨mem_univ _, ?_⟩
        simp only [S₂, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        exact ⟨he_eq ▸ hsp.2.2.2.2.2.2.2.2, by rw [List.length_drop]; omega⟩
      have hg_inj : Set.InjOn g F := by
        intro p₁ hp₁ p₂ hp₂ hgp
        have hp₁' := Finset.mem_filter.1 hp₁
        have hp₂' := Finset.mem_filter.1 hp₂
        have hz : p₁.1 = p₂.1 := by simpa [g] using congrArg Sigma.fst hgp
        have hdrop : p₁.2.drop (a + 1) = p₂.2.drop (a + 1) := by
          have := congrArg Sigma.snd hgp
          simpa [g] using this
        have hmem₁ := List.mem_toFinset.1 (Finset.mem_sigma.1 hp₁'.1).2
        have hmem₂ := List.mem_toFinset.1 (Finset.mem_sigma.1 hp₂'.1).2
        rw [List.mem_filter] at hmem₁ hmem₂
        have ha₁ : a < p₁.2.length := by have := (of_decide_eq_true hmem₁.2).1; omega
        have ha₂ : a < p₂.2.length := by have := (of_decide_eq_true hmem₂.2).1; omega
        have hk₁ := hp₁'.2; have hk₂ := hp₂'.2
        simp only [key, Prod.mk.injEq] at hk₁ hk₂
        have hget₁ : p₁.2.getD a (κ.T, x₀) = p₁.2[a]'ha₁ := by simp [List.getD_eq_getElem?_getD, ha₁]
        have hget₂ : p₂.2.getD a (κ.T, x₀) = p₂.2[a]'ha₂ := by simp [List.getD_eq_getElem?_getD, ha₂]
        have hΓeq : p₁.2 = p₂.2 := arm_bad_opaths_split_inj hκ.2.2 hx₀ (hz ▸ hmem₁.1) hmem₂.1
          ha₁ ha₂ (hk₁.2.2.trans hk₂.2.2.symm)
          (by rw [← hget₁, hk₁.2.1, ← hk₂.2.1, hget₂]) hdrop
        cases p₁; cases p₂; simp only at hz hΓeq; subst hz; subst hΓeq; rfl
      have hterm : ∀ p ∈ F, intW G d c p.2 ≤
          (d : ℝ) ^ 2 * intW G d c Γ₁ * (d : ℝ)⁻¹ * intW G d c (g p).2 := by
        intro p hp
        have hp' := Finset.mem_filter.1 hp
        have hmem := List.mem_toFinset.1 (Finset.mem_sigma.1 hp'.1).2
        rw [List.mem_filter] at hmem
        have ha : a < p.2.length := by have := (of_decide_eq_true hmem.2).1; omega
        have heq : p.2 = p.2.take a ++ (p.2[a]'ha) :: p.2.drop (a + 1) := by
          have := (List.take_append_drop a p.2).symm
          rw [List.drop_eq_getElem_cons ha] at this
          exact this
        have hkp := hp'.2
        simp only [key, Prod.mk.injEq] at hkp
        conv_lhs => rw [heq, hkp.2.2]
        exact arm_bad_intW_split_le hd hc0 Γ₁ (p.2[a]'ha) (p.2.drop (a + 1))
      -- sum over `S₂` is `∑ z, intRow κ' e₀.2 b z ≤ B`
      let κ' : DescCfg V := ⟨e₀.1, κ.b, κ.τ, κ.ord⟩
      have hκ' : RdnLGood G d κ' := hκ
      have hsumS₂ : ∑ q ∈ (univ : Finset V).sigma S₂, intW G d c q.2 ≤ B := by
        rw [Finset.sum_sigma]
        have heq_row : ∀ z, ∑ Γ₂ ∈ S₂ z, intW G d c Γ₂ = rdIntRowT G d κ' b e₀.2 z := fun z => by
          rw [List.sum_toFinset _ (hS₂nd z)]
          unfold rdIntRowT intRow
          rw [if_pos hsp₀.2.2.2.2.1]
        simp_rw [heq_row]
        exact arm_bad_piece_rowsum_exp hd hdeg hCI hI hκ' b e₀.2
      calc ∑ p ∈ F, intW G d c p.2
          ≤ ∑ p ∈ F, ((d : ℝ) ^ 2 * intW G d c Γ₁ * (d : ℝ)⁻¹ * intW G d c (g p).2) :=
            sum_le_sum hterm
        _ = (d : ℝ) ^ 2 * intW G d c Γ₁ * (d : ℝ)⁻¹ * ∑ p ∈ F, intW G d c (g p).2 := by
            rw [mul_sum]
        _ = (d : ℝ) ^ 2 * intW G d c Γ₁ * (d : ℝ)⁻¹ *
              ∑ q ∈ F.image g, intW G d c q.2 := by
            rw [Finset.sum_image (fun a ha b hb hab => hg_inj ha hb hab)]
        _ ≤ (d : ℝ) ^ 2 * intW G d c Γ₁ * (d : ℝ)⁻¹ *
              ∑ q ∈ (univ : Finset V).sigma S₂, intW G d c q.2 := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (by positivity)
              (rd_intW_nonneg d hc0 Γ₁)) (by positivity))
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun q _ _ => rd_intW_nonneg d hc0 q.2)
            intro q hq
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
            exact hg_mem p hp
        _ ≤ (d : ℝ) ^ 2 * intW G d c Γ₁ * (d : ℝ)⁻¹ * B :=
            mul_le_mul_of_nonneg_left hsumS₂ (mul_nonneg (mul_nonneg (by positivity)
              (rd_intW_nonneg d hc0 Γ₁)) (by positivity))
        _ = (d : ℝ) ^ 2 * (d : ℝ)⁻¹ * B * intW G d c Γ₁ := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.1 hFne, Finset.sum_empty]
      exact mul_nonneg (mul_nonneg (by positivity) hB0) (rd_intW_nonneg d hc0 Γ₁)
  -- put the fiber bounds together
  rw [hLHS, ← Finset.sum_fiberwise_of_maps_to hmaps]
  calc ∑ k ∈ Tkeys, ∑ p ∈ ((univ : Finset V).sigma S).filter (fun p => key p = k), intW G d c p.2
      ≤ ∑ k ∈ Tkeys, ((d : ℝ) ^ 2 * (d : ℝ)⁻¹ * B * intW G d c k.2.2) := sum_le_sum hfiber
    _ = (d : ℝ) ^ 2 * (d : ℝ)⁻¹ * B * ∑ k ∈ Tkeys, intW G d c k.2.2 := by rw [mul_sum]
    _ = (d : ℝ) ^ 2 * (d : ℝ)⁻¹ * B *
          ∑ y, ∑ w, if (restr G T).Adj y w then
            (((SCGen.opaths κ.ord κ.T x₀ y).filter (fun Γ₁ => Γ₁.length = a ∧ P Γ₁ w)).map
              (intW G d c)).sum
          else 0 := by
        congr 1
        have hdisj : Set.PairwiseDisjoint (↑((univ : Finset V) ×ˢ (univ : Finset V)))
            (fun yw : V × V => (Lpre yw.1 yw.2).image fun Γ₁ => (yw.1, yw.2, Γ₁)) := by
          intro a _ b _ hab
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro x hx₁ hx₂
          obtain ⟨Γ₁, -, rfl⟩ := Finset.mem_image.1 hx₁
          obtain ⟨Γ₂, -, he⟩ := Finset.mem_image.1 hx₂
          simp only [Prod.mk.injEq] at he
          exact hab (Prod.ext he.1.symm he.2.1.symm)
        rw [Finset.sum_biUnion hdisj, Finset.sum_product]
        refine sum_congr rfl fun y _ => sum_congr rfl fun w _ => ?_
        rw [Finset.sum_image (fun _ _ _ _ h => by simpa using h)]
        by_cases hadj : (restr G T).Adj y w
        · simp only [Lpre, if_pos hadj]
          exact List.sum_toFinset _ (hPreNd y w)
        · simp only [Lpre, if_neg hadj, Finset.sum_empty]

/-- Splitting `armPaths (L₁ ++ L₂)` as a nested sum over intermediate vertices. -/
private lemma arm_bad_armPaths_append_sum {V : Type} [Fintype V] [DecidableEq V] :
    ∀ (L₁ L₂ : List (DescCfg V × ℕ)) (x z : V) (F : List (List (Finset V × V)) → ℝ),
      ((armPaths (L₁ ++ L₂) x z).map F).sum =
        ∑ u : V, ((armPaths L₁ x u).map fun ps₁ =>
          ((armPaths L₂ u z).map fun ps₂ => F (ps₁ ++ ps₂)).sum).sum
  | [], L₂, x, z, F => by
    simp only [List.nil_append, armPaths]
    have h : ∀ u : V, ((if x = u then [[]] else ([] : List (List (List (Finset V × V))))).map
        fun ps₁ => ((armPaths L₂ u z).map fun ps₂ => F (ps₁ ++ ps₂)).sum).sum =
        if x = u then ((armPaths L₂ u z).map F).sum else 0 := fun u => by
      split_ifs <;> simp
    simp_rw [h]
    simp
  | q :: L₁, L₂, x, z, F => by
    simp only [List.cons_append, armPaths]
    by_cases hx : x ∈ q.1.T
    · rw [if_pos hx, rdn_term_sum_flatMap, Finset.sum_map_toList]
      simp_rw [if_pos hx, rdn_term_sum_flatMap, Finset.sum_map_toList]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [intW_sq_le_sum_comm]
      congr 1
      refine List.map_congr_left fun Γ _ => ?_
      rw [List.map_map]
      simp_rw [List.map_map]
      exact arm_bad_armPaths_append_sum L₁ L₂ y z (fun ps => F (Γ :: ps))
    · simp [hx]

/-- `armWt` of an appended chain, when `ps₁.length = L₁.length`. -/
private lemma arm_bad_armWt_append {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) :
    ∀ (L₁ L₂ : List (DescCfg V × ℕ)) (ps₁ ps₂ : List (List (Finset V × V))),
      ps₁.length = L₁.length →
      armWt G d (L₁ ++ L₂) (ps₁ ++ ps₂) = armWt G d L₁ ps₁ * armWt G d L₂ ps₂
  | [], _, [], _, _ => by simp [armWt]
  | [], _, _ :: _, _, h => by simp at h
  | _ :: _, _, [], _, h => by simp at h
  | q :: L₁, L₂, Γ :: ps₁, ps₂, h => by
    simp only [List.cons_append, armWt]
    rw [arm_bad_armWt_append G d L₁ L₂ ps₁ ps₂ (by simp at h; omega)]
    ring

/-- Basic structural properties of `ps ∈ armPaths L x z`. -/
private lemma arm_bad_armPaths_props {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (T : Finset V) :
    ∀ (L : List (DescCfg V × ℕ)), (∀ q ∈ L, q.1.T ⊆ T ∧ SCGen.IsSlotOrder G q.1.ord) →
      ∀ (x z : V) (ps : List (List (Finset V × V))), ps ∈ armPaths L x z →
        ps.map List.length = L.map Prod.snd ∧ armEnd x ps = z ∧
          (∀ p ∈ armPieces x ps, p.Nodup ∧ p.IsChain (restr G T).Adj ∧ ∀ y ∈ p, y ∈ T) ∧
          (armVerts x ps).IsChain (restr G T).Adj
  | [], _, x, z, ps, hps => by
    simp only [armPaths] at hps
    split_ifs at hps with hxz
    · subst hxz
      rw [List.mem_singleton] at hps; subst hps
      simp [armEnd, armPieces, armVerts]
    · simp at hps
  | q :: L, hL, x, z, ps, hps => by
    simp only [armPaths] at hps
    split_ifs at hps with hx
    · rw [List.mem_flatMap] at hps
      obtain ⟨y, -, hy⟩ := hps
      rw [List.mem_flatMap] at hy
      obtain ⟨Γ, hΓ, hrest⟩ := hy
      rw [List.mem_filter] at hΓ
      rw [List.mem_map] at hrest
      obtain ⟨ps', hps', rfl⟩ := hrest
      obtain ⟨hqT, hqo⟩ := hL q List.mem_cons_self
      have hpr := intW_sq_le_path_props hqo y (q.1.T.card + 1) q.1.T x Γ hΓ.1
      have hpe : pieceEnd x Γ = y := by
        unfold pieceEnd
        have hlast := hpr.2.2.2
        cases hΓm : Γ.map Prod.snd with
        | nil =>
          rw [hΓm] at hlast; simp at hlast; simpa [List.getLastD] using hlast
        | cons a t =>
          rw [hΓm, List.getLast?_cons_cons] at hlast
          have hget : (a :: t).getLast (by simp) = y := by
            rw [List.getLast?_eq_some_getLast (by simp)] at hlast
            exact Option.some.inj hlast
          rw [← hget]
          cases t <;> simp [List.getLastD]
      have ih := arm_bad_armPaths_props T L (fun q' hq' => hL q' (List.mem_cons_of_mem q hq'))
        y z ps' hps'
      have hmemT : ∀ u ∈ x :: Γ.map Prod.snd, u ∈ T := by
        intro u hu
        rcases List.mem_cons.1 hu with rfl | hu
        · exact hqT hx
        · exact hqT (hpr.1 u hu).1
      have hch_restr : (x :: Γ.map Prod.snd).IsChain (restr G T).Adj := by
        have hsub : ∀ {l : List V}, l.IsChain G.Adj → (∀ u ∈ l, u ∈ T) → l.IsChain (restr G T).Adj := by
          intro l; induction l with
          | nil => intros; simp
          | cons a t ih_l =>
            cases t with
            | nil => intros; simp
            | cons b t' =>
              intro hc hm
              rw [List.isChain_cons_cons] at hc ⊢
              exact ⟨⟨hc.1, hm a List.mem_cons_self, hm b (List.mem_cons_of_mem _ List.mem_cons_self)⟩,
                ih_l hc.2 (fun u hu => hm u (List.mem_cons_of_mem _ hu))⟩
        exact hsub hpr.2.2.1 hmemT
      have hverts_ch : (armVerts x (Γ :: ps')).IsChain (restr G T).Adj := by
        have hch2 := ih.2.2.2
        unfold armVerts at hch2 ⊢
        simp only [List.flatMap_cons]
        have hpaste : ∀ (l₁ l₂ : List V) (a b : V),
            (a :: l₁).IsChain (restr G T).Adj → (b :: l₂).IsChain (restr G T).Adj →
            (a :: l₁).getLast? = some b → (a :: (l₁ ++ l₂)).IsChain (restr G T).Adj := by
          intro l₁
          induction l₁ with
          | nil =>
            intro l₂ a b _ h2 hl
            simp only [List.getLast?_singleton, Option.some.injEq] at hl
            subst hl; simpa using h2
          | cons c l₁' ih₁ =>
            intro l₂ a b h1 h2 hl
            rw [List.isChain_cons_cons] at h1
            rw [List.getLast?_cons_cons] at hl
            simp only [List.cons_append]
            exact List.IsChain.cons_cons h1.1 (ih₁ l₂ c b h1.2 h2 hl)
        exact hpaste (Γ.map Prod.snd) (ps'.flatMap fun γ => γ.map Prod.snd) x y hch_restr hch2
          hpr.2.2.2
      refine ⟨?_, ?_, ?_, hverts_ch⟩
      · simp only [List.map_cons, List.cons.injEq]
        exact ⟨of_decide_eq_true hΓ.2, ih.1⟩
      · simp only [armEnd, hpe, ih.2.1]
      · intro p hp
        simp only [armPieces, hpe, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact ⟨hpr.2.1, hch_restr, hmemT⟩
        · exact ih.2.2.1 p hp
    · simp at hps

/-! ## §4. Regularity, reduced paths, repeats, and `(distanceviol)` -/

/-- The distance + simplicity part of `ArmRegular`. -/
private def DistReg {V : Type} (G : SimpleGraph V) (R : ℕ) (p : List V) : Prop :=
  p.Nodup ∧ ∀ (a b : ℕ) (ha : a < p.length) (hb : b < p.length), a < b →
    ∀ q : G.Walk p[a] p[b], min (b - a) R ≤ q.length

private lemma arm_bad_armRegular_iff {V : Type} {G : SimpleGraph V} {pass : V → Prop} {R : ℕ}
    {p : List V} :
    ArmRegular G pass R p ↔ (∀ x ∈ p, pass x) ∧ DistReg G R p := by
  unfold ArmRegular DistReg; tauto

private lemma arm_bad_distReg_drop {V : Type} {G : SimpleGraph V} {R : ℕ} {p : List V}
    (h : DistReg G R p) (k : ℕ) : DistReg G R (p.drop k) := by
  refine ⟨h.1.sublist (List.drop_sublist k p), fun a b ha hb hab q => ?_⟩
  have ha' : k + a < p.length := by simp at ha; omega
  have hb' : k + b < p.length := by simp at hb; omega
  have ea : (p.drop k)[a] = p[k + a] := List.getElem_drop
  have eb : (p.drop k)[b] = p[k + b] := List.getElem_drop
  have h1 := h.2 (k + a) (k + b) ha' hb' (by omega) (q.copy ea eb)
  simpa [show k + b - (k + a) = b - a by omega] using h1

private lemma arm_bad_distReg_suffix {V : Type} {G : SimpleGraph V} {R : ℕ} {l₁ l₂ : List V}
    (h : DistReg G R l₂) (hs : l₁ <:+ l₂) : DistReg G R l₁ := by
  obtain ⟨pre, rfl⟩ := hs
  simpa using arm_bad_distReg_drop h pre.length

private lemma arm_bad_armRegular_tail {V : Type} {G : SimpleGraph V} {pass : V → Prop} {R : ℕ}
    {p : List V} (h : ArmRegular G pass R p) : ArmRegular G pass R p.tail := by
  rw [arm_bad_armRegular_iff] at h ⊢
  refine ⟨fun x hx => h.1 x (List.mem_of_mem_tail hx), ?_⟩
  have htd : p.tail = p.drop 1 := by cases p <;> rfl
  rw [htd]
  exact arm_bad_distReg_drop h.2 1

private lemma arm_bad_distReg_reverse {V : Type} {G : SimpleGraph V} {R : ℕ} {p : List V}
    (h : DistReg G R p) : DistReg G R p.reverse := by
  refine ⟨List.nodup_reverse.2 h.1, fun a b ha hb hab q => ?_⟩
  have hlen : p.reverse.length = p.length := List.length_reverse
  have ha' : p.length - 1 - a < p.length := by omega
  have hb' : p.length - 1 - b < p.length := by omega
  have ea : p.reverse[a] = p[p.length - 1 - a] := List.getElem_reverse ha
  have eb : p.reverse[b] = p[p.length - 1 - b] := List.getElem_reverse hb
  have h1 := h.2 (p.length - 1 - b) (p.length - 1 - a) hb' ha' (by omega) (q.reverse.copy eb ea)
  have hsub : p.length - 1 - a - (p.length - 1 - b) = b - a := by omega
  simpa [hsub] using h1

private lemma arm_bad_armRegular_reverse {V : Type} {G : SimpleGraph V} {pass : V → Prop} {R : ℕ}
    {p : List V} (h : ArmRegular G pass R p) : ArmRegular G pass R p.reverse := by
  rw [arm_bad_armRegular_iff] at h ⊢
  exact ⟨fun x hx => h.1 x (List.mem_reverse.1 hx), arm_bad_distReg_reverse h.2⟩

private lemma arm_bad_armRegular_singleton {V : Type} {G : SimpleGraph V} {pass : V → Prop}
    {R : ℕ} {x : V} : ArmRegular G pass R [x] ↔ pass x := by
  unfold ArmRegular
  constructor
  · intro h; exact h.2.1 x List.mem_cons_self
  · intro hx; refine ⟨List.nodup_singleton x, by simp [hx], fun a b ha hb hab => by simp at ha hb; omega⟩

/-- One step of `redStep`: preserves nonemptiness, last vertex, adjacency chain, and sets head to `y`. -/
private lemma arm_bad_redStep_props {V : Type} [DecidableEq V] {H : SimpleGraph V}
    {l : List V} {x y : V} (hhead : l.head? = some x) (hch : l.IsChain H.Adj) (hadj : H.Adj x y) :
    (redStep l y).head? = some y ∧ (redStep l y).getLast? = l.getLast? ∧
      (redStep l y).IsChain H.Adj ∧ (redStep l y).length ≤ l.length + 1 := by
  match l, hhead, hch with
  | [], hhead, _ => simp at hhead
  | [a], hhead, _ =>
    simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
    simp [redStep, hadj.symm]
  | a :: b :: rest, hhead, hch =>
    simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
    rw [List.isChain_cons_cons] at hch
    simp only [redStep]
    split_ifs with hyb
    · subst hyb
      refine ⟨rfl, ?_, hch.2, by simp⟩
      rw [List.getLast?_cons_cons]
    · refine ⟨rfl, ?_, List.IsChain.cons_cons hadj.symm (List.IsChain.cons_cons hch.1 hch.2),
        by simp⟩
      rw [List.getLast?_cons_cons]

/-- Structural properties of `foldl redStep` along a `H`-chain. -/
private lemma arm_bad_foldl_redStep_props {V : Type} [DecidableEq V] {H : SimpleGraph V} :
    ∀ (q l : List V) (x : V), l.head? = some x → l.IsChain H.Adj → (x :: q).IsChain H.Adj →
      (q.foldl redStep l).head? = some (q.getLastD x) ∧
        (q.foldl redStep l).getLast? = l.getLast? ∧
        (q.foldl redStep l).IsChain H.Adj ∧
        (q.foldl redStep l).length ≤ l.length + q.length
  | [], l, x, hh, hch, _ => by simp [hh, hch, List.getLastD]
  | y :: q, l, x, hh, hch, hxq => by
    rw [List.isChain_cons_cons] at hxq
    have h1 := arm_bad_redStep_props hh hch hxq.1
    have ih := arm_bad_foldl_redStep_props q (redStep l y) y h1.1 h1.2.2.1 hxq.2
    rw [List.foldl_cons]
    refine ⟨?_, ih.2.1.trans h1.2.1, ih.2.2.1, ?_⟩
    · have : (y :: q).getLastD x = q.getLastD y := by cases q <;> simp [List.getLastD]
      rw [this]; exact ih.1
    · simp only [List.length_cons]; omega

/-- Structural properties of `redPath (x :: q)` along a `H`-chain. -/
private lemma arm_bad_redPath_props {V : Type} [DecidableEq V] {H : SimpleGraph V}
    (x : V) (q : List V) (hch : (x :: q).IsChain H.Adj) :
    (redPath (x :: q)).head? = some (q.getLastD x) ∧
      (redPath (x :: q)).getLast? = some x ∧
      (redPath (x :: q)).IsChain H.Adj ∧
      (redPath (x :: q)).length ≤ (x :: q).length := by
  have h := arm_bad_foldl_redStep_props q [x] x rfl (by simp) hch
  simpa [redPath, add_comm] using h

/-- `redPath` on a nonempty simple list is just `reverse`. -/
private lemma arm_bad_redPath_of_nodup {V : Type} [DecidableEq V] :
    ∀ (x : V) (q : List V), (x :: q).Nodup → redPath (x :: q) = (x :: q).reverse
  | x, [], _ => by simp [redPath]
  | x, y :: q, hnd => by
    simp only [redPath, List.foldl_cons]
    have hstep : redStep [x] y = [y, x] := rfl
    rw [hstep, foldl_redStep_push q y x [] (by
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnd ⊢
      exact ⟨⟨hnd.1.1, hnd.1.2⟩, hnd.2.1, hnd.2.2⟩)]
    simp

/-- `redPath (l ++ [w]) = redStep (redPath l) w` for nonempty `l`. -/
private lemma arm_bad_redPath_append_singleton {V : Type} [DecidableEq V] {l : List V} (hl : l ≠ [])
    (w : V) : redPath (l ++ [w]) = redStep (redPath l) w := by
  cases l with
  | nil => exact absurd rfl hl
  | cons x rest => simp [redPath]

/-- If `ρ` is regular and `redStep ρ w` is not regular, `redStep ρ w` cannot cancel, so
`redStep ρ w = w :: ρ` and `w` does not reverse the last edge of `ρ`. -/
private lemma arm_bad_redStep_no_cancel {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {pass : V → Prop} {R : ℕ} {ρ : List V} {w : V}
    (hreg : ArmRegular G pass R ρ) (hbad : ¬ ArmRegular G pass R (redStep ρ w)) :
    redStep ρ w = w :: ρ ∧ ∀ a b rest, ρ = a :: b :: rest → w ≠ b := by
  match ρ, hreg, hbad with
  | [], _, _ => exact ⟨rfl, fun _ _ _ h => by simp at h⟩
  | [a], _, _ => exact ⟨rfl, fun _ _ _ h => by simp at h⟩
  | a :: b :: rest, hreg, hbad =>
    have hwb : w ≠ b := by
      intro e; subst e
      have hst : redStep (a :: w :: rest) w = (a :: w :: rest).tail := by simp [redStep]
      rw [hst] at hbad
      exact hbad (arm_bad_armRegular_tail hreg)
    refine ⟨by simp [redStep, hwb], fun a' b' rest' h => ?_⟩
    simp only [List.cons.injEq] at h
    rw [← h.2.1]; exact hwb

/-- Summing `d^{-(|ρ|-1)}` over `H`-live prefixes from `x` with head `y` and length `≤ S + 1`
equals `SCGreen.greenLe H d S x y`. -/
private lemma arm_bad_sum_live_eq_greenLe {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (d S : ℕ) (x y : V) :
    ∑ ρ ∈ (Walks.liveSet H x).filter (fun ρ => ρ.head? = some y ∧ ρ.length ≤ S + 1),
      ((d : ℝ)⁻¹) ^ (ρ.length - 1) = SCGreen.greenLe H d S x y := by
  rw [SCGreen.greenLe_symm]
  unfold SCGreen.greenLe
  conv_rhs => rw [Finset.sum_filter]
  rw [Walks.sum_path_eq_sum_live H (fun n => if n ≤ S then ((d : ℝ)⁻¹) ^ n else 0) y x]
  rw [Finset.sum_filter, Finset.sum_filter]
  refine sum_congr rfl fun ρ hρ => ?_
  have hne : ρ ≠ [] := Walks.live_ne_nil ((Walks.mem_liveSet H).1 hρ)
  have hpos : 1 ≤ ρ.length := List.length_pos_iff.2 hne
  by_cases hh : ρ.head? = some y
  · by_cases hl : ρ.length ≤ S + 1
    · rw [if_pos ⟨hh, hl⟩, if_pos hh, if_pos (by omega)]
    · rw [if_neg (fun h => hl h.2), if_pos hh, if_neg (by omega)]
  · rw [if_neg (fun h => hh h.1), if_neg hh]

/-- Bound on nominal weight of immediate-repeat continuations via `Walks.disp_ge_backs`. -/
private lemma arm_bad_repeats_bound {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V) (S R : ℕ) :
    ∑ ρ ∈ (Walks.liveSet G x).filter (fun ρ => ρ.length ≤ S),
      ∑ _w ∈ Walks.backs G ρ, ((d : ℝ)⁻¹) ^ ρ.length ≤
        2 * bFail G d (S + R) x := by
  have hd1 : 1 ≤ d := by omega
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  calc ∑ ρ ∈ (Walks.liveSet G x).filter (fun ρ => ρ.length ≤ S),
        ∑ _w ∈ Walks.backs G ρ, ((d : ℝ)⁻¹) ^ ρ.length
      ≤ ∑ ρ ∈ (Walks.liveSet G x).filter (fun ρ => ρ.length ≤ S),
          2 * Walks.disp G d ρ := by
        refine sum_le_sum fun ρ hρ => ?_
        have hlive : Walks.IsLive G x ρ := (Walks.mem_liveSet G).1 (mem_filter.1 hρ).1
        rw [Finset.sum_const, nsmul_eq_mul]
        by_cases hlen : ρ.length ≤ 1
        · have hbe : Walks.backs G ρ = ∅ := by
            cases ρ with
            | nil => rfl
            | cons a t => cases t with | nil => rfl | cons _ _ => simp at hlen
          rw [hbe, Finset.card_empty, Nat.cast_zero, zero_mul]
          exact mul_nonneg zero_le_two (Walks.disp_nonneg x hd1 hdeg (mem_filter.1 hρ).1)
        · have hge2 : 2 ≤ ρ.length := by omega
          have hwt : ((d : ℝ)⁻¹) ^ ρ.length =
              (((d : ℝ) + 1) / d) * (Walks.liveWt d ρ / d) := by
            unfold Walks.liveWt
            rw [if_neg hlen]
            have hexp : ρ.length = (ρ.length - 2) + 2 := by omega
            conv_lhs => rw [hexp, pow_add, sq]
            have hdne : (d : ℝ) ≠ 0 := hdpos.ne'
            have hd1ne : (d : ℝ) + 1 ≠ 0 := by linarith
            field_simp
          have hrat : ((d : ℝ) + 1) / d ≤ 2 := by
            rw [div_le_iff₀ hdpos]; linarith
          have hdb := Walks.disp_ge_backs hd1 hdeg hlive
          calc ((Walks.backs G ρ).card : ℝ) * ((d : ℝ)⁻¹) ^ ρ.length
              = (((d : ℝ) + 1) / d) * (Walks.liveWt d ρ * (Walks.backs G ρ).card / d) := by
                rw [hwt]; ring
            _ ≤ 2 * Walks.disp G d ρ :=
                mul_le_mul hrat hdb
                  (div_nonneg (mul_nonneg (Walks.liveWt_nonneg d ρ) (Nat.cast_nonneg _)) hdpos.le)
                  zero_le_two
    _ = 2 * ∑ ρ ∈ (Walks.liveSet G x).filter (fun ρ => ρ.length ≤ S), Walks.disp G d ρ := by
        rw [← mul_sum]
    _ = 2 * bFail G d S x := rfl
    _ ≤ 2 * bFail G d (S + R) x := by
        refine mul_le_mul_of_nonneg_left ?_ zero_le_two
        unfold bFail
        rw [Walks.sum_disp_len, Walks.sum_disp_len]
        exact Walks.failProb_mono hd1 hdeg x (Nat.le_add_right S R)

/-- Set of first-step distance-violating simple prefixes from `x` of length `2 ≤ |τ| ≤ S`. -/
private noncomputable def distViolSet {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (S R : ℕ) : Finset (List V) := by
  classical
  exact (Walks.liveSet G x).filter (fun τ =>
    2 ≤ τ.length ∧ τ.length ≤ S ∧ DistReg G R τ.tail ∧ ¬ DistReg G R τ)

/-- `distViolSet` is an antichain under the suffix relation `<:+`. -/
private lemma arm_bad_distViolSet_antichain {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : V} {S R : ℕ}
    {τ₁ τ₂ : List V} (h₁ : τ₁ ∈ distViolSet G x S R) (h₂ : τ₂ ∈ distViolSet G x S R)
    (hsuf : τ₁ <:+ τ₂) : τ₁ = τ₂ := by
  classical
  simp only [distViolSet, mem_filter] at h₁ h₂
  by_contra hne
  obtain ⟨pre, hpre⟩ := hsuf
  have hpre_ne : pre ≠ [] := by intro e; subst e; exact hne hpre
  cases pre with
  | nil => exact hpre_ne rfl
  | cons a pre' =>
    have hsuf_tail : τ₁ <:+ τ₂.tail := by
      refine ⟨pre', ?_⟩
      have := congrArg List.tail hpre
      simpa using this
    exact h₁.2.2.2.2 (arm_bad_distReg_suffix h₂.2.2.2.1 hsuf_tail)

/-- Helper: building a `G.Walk` from a nonempty `IsChain G.Adj` list preserves length. -/
private lemma arm_bad_walk_of_chain {V : Type} {G : SimpleGraph V}
    (l : List V) (hl : l ≠ []) (hch : l.IsChain G.Adj) :
    ∃ q : G.Walk (l.head hl) (l.getLast hl), q.length = l.length - 1 := by
  let q := SimpleGraph.Walk.ofSupport l hl hch
  refine ⟨q, ?_⟩
  have h1 := SimpleGraph.Walk.length_support q
  have h2 := SimpleGraph.Walk.support_ofSupport hl hch
  rw [h2] at h1
  omega

/-- Helper: pasting two `IsChain` lists sharing the junction element. -/
private lemma arm_bad_isChain_append {V : Type} {R : V → V → Prop} :
    ∀ (l₁ l₂ : List V) (a : V), (l₁ ++ [a]).IsChain R → (a :: l₂).IsChain R →
      (l₁ ++ a :: l₂).IsChain R
  | [], l₂, a, _, h2 => h2
  | [x], l₂, a, h1, h2 => by
    simp only [List.singleton_append, List.isChain_cons_cons] at h1 ⊢
    exact ⟨h1.1, h2⟩
  | x :: y :: t, l₂, a, h1, h2 => by
    simp only [List.cons_append, List.isChain_cons_cons] at h1 ⊢
    exact ⟨h1.1, arm_bad_isChain_append (y :: t) l₂ a h1.2 h2⟩

/-- For each `τ ∈ distViolSet G x S R`, there is an extension `ext ∈ liveSet G x` with `τ <:+ ext`,
`ext.length ≤ S + R`, `liveWt d τ ≤ d^(R+1) * disp G d ext`. -/
private lemma arm_bad_distViol_ext {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) {x : V} {S R : ℕ} {τ : List V}
    (hτ : τ ∈ distViolSet G x S R) :
    ∃ ext ∈ (Walks.liveSet G x).filter (fun l => l.length ≤ S + R),
      τ <:+ ext ∧ Walks.liveWt d τ ≤ (d : ℝ) ^ (R + 1) * Walks.disp G d ext := by
  classical
  simp only [distViolSet, mem_filter, Walks.mem_liveSet] at hτ
  obtain ⟨hlive, hlen2, hlenS, hreg_tail, hnotreg⟩ := hτ
  have hτ0 : 0 < τ.length := by omega
  -- Extract a distance violation from index `0` to some `b` (`1 ≤ b < τ.length`)
  have hex : ∃ r : ℕ, ∃ (b : ℕ) (hb : b < τ.length), 1 ≤ b ∧ r < min b R ∧
      ∃ q : G.Walk (τ[0]'hτ0) (τ[b]'hb), q.length = r := by
    by_contra hnone
    push Not at hnone
    apply hnotreg
    refine ⟨hlive.2.1, fun a b ha hb hab q => ?_⟩
    cases a with
    | zero =>
      by_contra hlt
      push Not at hlt
      exact hnone q.length b hb (by omega) hlt q rfl
    | succ a' =>
      have ha1 : a' < τ.tail.length := by simp; omega
      have hb1 : b - 1 < τ.tail.length := by simp; omega
      have ea : τ.tail[a'] = τ[a' + 1] := by simp [List.getElem_tail]
      have eb : τ.tail[b - 1] = τ[b] := by
        rw [List.getElem_tail]; congr 1; omega
      have h1 := hreg_tail.2 a' (b - 1) ha1 hb1 (by omega) (q.copy ea.symm eb.symm)
      simpa [show b - 1 - a' = b - (a' + 1) by omega] using h1
  -- Take minimal length `r`
  set r := Nat.find hex
  have hr_spec := Nat.find_spec hex
  have hr_min : ∀ r' < r, ¬ ∃ (b : ℕ) (hb : b < τ.length), 1 ≤ b ∧ r' < min b R ∧
      ∃ q : G.Walk (τ[0]'hτ0) (τ[b]'hb), q.length = r' :=
    fun r' hr' => Nat.find_min hex hr'
  obtain ⟨b, hblt, hb1, hr_lt, q0, hq0_len⟩ := hr_spec
  change r < min b R at hr_lt
  change q0.length = r at hq0_len
  -- Replace `q0` by its bypass path `p`, which still has length `r` by minimality
  let p : G.Walk (τ[0]'hτ0) (τ[b]'hblt) := q0.toPath.1
  have hp_path : p.IsPath := q0.toPath.2
  have hp_le : p.length ≤ r := (SimpleGraph.Walk.length_bypass_le_length q0).trans hq0_len.le
  have hp_len : p.length = r := by
    by_contra hne
    have hlt : p.length < r := lt_of_le_of_ne hp_le hne
    exact hr_min p.length hlt ⟨b, hblt, hb1, lt_trans hlt hr_lt, p, rfl⟩
  have hr_pos : 1 ≤ r := by
    by_contra hr0
    have hr0' : r = 0 := by omega
    have hplen0 : p.length = 0 := hp_len.trans hr0'
    have heq : τ[0]'hτ0 = τ[b]'hblt := SimpleGraph.Walk.eq_of_length_eq_zero hplen0
    have h0b := (List.Nodup.getElem_inj_iff hlive.2.1).1 heq
    omega
  have hr_lt_R : r < R := lt_of_lt_of_le hr_lt (min_le_right b R)
  have hr_lt_b : r < b := lt_of_lt_of_le hr_lt (min_le_left b R)
  -- Support `L = p.support` has length `r + 1`, starts at `τ[0]`, ends at `τ[b]`, is `Nodup` and `IsChain G.Adj`
  set L := p.support
  have hL_len : L.length = r + 1 := by simp [L, hp_len]
  have hL_nd : L.Nodup := hp_path.support_nodup
  have hL_ch : L.IsChain G.Adj := p.isChain_adj_support
  have hL_0 : L[0]'(by omega) = τ[0]'hτ0 := by
    have := p.head_support
    rw [← List.head_eq_getElem_zero]
    exact this
  have hL_r : L[r]'(by omega) = τ[b]'hblt := by
    have hne : L ≠ [] := p.support_ne_nil
    have hlast : L.getLast hne = τ[b]'hblt := p.getLast_support
    rw [← hlast, List.getLast_eq_getElem]
    congr 1; omega
  -- No interior vertex `L[j]` (`1 ≤ j < r`) lies in `τ`
  have hint_notMem : ∀ j (hj1 : 1 ≤ j) (hjr : j < r), L[j]'(by omega) ∉ τ := by
    intro j hj1 hjr hmem
    obtain ⟨b', hb'lt, hb'eq⟩ := List.getElem_of_mem hmem
    by_cases hb'0 : b' = 0
    · subst hb'0
      have h0j : L[j]'(by omega) = L[0]'(by omega) := hb'eq.symm.trans hL_0.symm
      have := (List.Nodup.getElem_inj_iff hL_nd).1 h0j
      omega
    by_cases hb'b : b' = b
    · subst hb'b
      have hrb : L[j]'(by omega) = L[r]'(by omega) := hb'eq.symm.trans hL_r.symm
      have := (List.Nodup.getElem_inj_iff hL_nd).1 hrb
      omega
    -- Build prefix walk `p₁ : τ[0] → τ[b']` of length `j` and suffix walk `p₂ : τ[b'] → τ[b]` of length `r - j`
    have htake_ne : L.take (j + 1) ≠ [] := by
      intro e; have h1 := congrArg List.length e
      rw [List.length_take, List.length_nil] at h1; omega
    have htake_ch : (L.take (j + 1)).IsChain G.Adj := hL_ch.take (j + 1)
    obtain ⟨p₁0, hp₁0_len⟩ := arm_bad_walk_of_chain (L.take (j + 1)) htake_ne htake_ch
    have hp₁_start : (L.take (j + 1)).head htake_ne = τ[0]'hτ0 := by
      rw [List.head_eq_getElem_zero, List.getElem_take]; exact hL_0
    have hp₁_end : (L.take (j + 1)).getLast htake_ne = τ[b']'hb'lt := by
      rw [List.getLast_eq_getElem]
      have htl : (L.take (j + 1)).length = j + 1 := List.length_take_of_le (by omega)
      simp only [htl, add_tsub_cancel_right, List.getElem_take]
      exact hb'eq.symm
    let p₁ : G.Walk (τ[0]'hτ0) (τ[b']'hb'lt) := p₁0.copy hp₁_start hp₁_end
    have hp₁_len : p₁.length = j := by
      simp only [p₁, SimpleGraph.Walk.length_copy, hp₁0_len]
      have htl : (L.take (j + 1)).length = j + 1 := List.length_take_of_le (by omega)
      omega
    by_cases hjb' : j < b'
    · exact hr_min j hjr ⟨b', hb'lt, by omega, lt_min hjb' (lt_trans hjr hr_lt_R), p₁, hp₁_len⟩
    · -- `b' ≤ j < r < b`, so use `p₂` and `DistReg G R τ.tail`
      have hdrop_ne : L.drop j ≠ [] := by
        intro e; have := congrArg List.length e; simp [hL_len] at this; omega
      have hdrop_ch : (L.drop j).IsChain G.Adj := hL_ch.drop j
      obtain ⟨p₂0, hp₂0_len⟩ := arm_bad_walk_of_chain (L.drop j) hdrop_ne hdrop_ch
      have hp₂_start : (L.drop j).head hdrop_ne = τ[b']'hb'lt := by
        rw [List.head_eq_getElem_zero, List.getElem_drop]
        simpa using hb'eq.symm
      have hp₂_end : (L.drop j).getLast hdrop_ne = τ[b]'hblt := by
        rw [List.getLast_eq_getElem, List.getElem_drop]
        have hidx : j + ((L.drop j).length - 1) = r := by simp [hL_len]; omega
        calc L[j + ((L.drop j).length - 1)]'(by omega) = L[r]'(by omega) := by congr 1
          _ = τ[b]'hblt := hL_r
      let p₂ : G.Walk (τ[b']'hb'lt) (τ[b]'hblt) := p₂0.copy hp₂_start hp₂_end
      have hp₂_len : p₂.length = r - j := by
        simp only [p₂, SimpleGraph.Walk.length_copy, hp₂0_len, List.length_drop, hL_len]
        omega
      have ha1 : b' - 1 < τ.tail.length := by simp; omega
      have hb1' : b - 1 < τ.tail.length := by simp; omega
      have ea : τ.tail[b' - 1] = τ[b'] := by rw [List.getElem_tail]; congr 1; omega
      have eb : τ.tail[b - 1] = τ[b] := by rw [List.getElem_tail]; congr 1; omega
      have hdist := hreg_tail.2 (b' - 1) (b - 1) ha1 hb1' (by omega) (p₂.copy ea.symm eb.symm)
      rw [SimpleGraph.Walk.length_copy, hp₂_len] at hdist
      have hsub : b - 1 - (b' - 1) = b - b' := by omega
      rw [hsub] at hdist
      have hmin : b - b' ≤ r - j := by
        rcases min_cases (b - b') R with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm] at hdist; exact hdist
        · rw [hm] at hdist; omega
      omega
  -- Define `ext := (L.tail.dropLast).reverse ++ τ`
  let mid := L.tail.dropLast
  have hmid_len : mid.length = r - 1 := by simp [mid, hL_len]
  have hmid_get : ∀ i (hi : i < mid.length), mid[i]'hi = L[i + 1]'(by omega) := by
    intro i hi
    simp only [mid, List.getElem_dropLast, List.getElem_tail]
  have hmid_disj : ∀ u ∈ mid.reverse, u ∉ τ := by
    intro u hu
    rw [List.mem_reverse] at hu
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    rw [hmid_get i hi]
    exact hint_notMem (i + 1) (by omega) (by omega)
  let ext := mid.reverse ++ τ
  have hext_nd : ext.Nodup := by
    rw [List.nodup_append]
    refine ⟨List.nodup_reverse.2 ((hL_nd.sublist (List.tail_sublist L)).sublist
      (List.dropLast_sublist _)), hlive.2.1, fun u hu v hv he => hmid_disj u hu (he ▸ hv)⟩
  have hext_last : ext.getLast? = some x := by
    rw [List.getLast?_append_of_ne_nil _ (Walks.live_ne_nil hlive)]
    exact hlive.1
  have hext_ch : ext.IsChain G.Adj := by
    have hL_dl : L.dropLast = (τ[0]'hτ0) :: mid := by
      cases hLeq : L with
      | nil => rw [hLeq] at hL_len; simp at hL_len
      | cons a t =>
        have ht_ne : t ≠ [] := by
          intro e; subst e; rw [hLeq] at hL_len; simp at hL_len; omega
        rw [List.dropLast_cons_of_ne_nil ht_ne]
        have ha_eq : a = τ[0]'hτ0 := by
          have := hL_0; simp only [hLeq, List.getElem_cons_zero] at this; exact this
        rw [ha_eq]
        simp [mid, hLeq]
    have hrev_ch : (mid.reverse ++ [τ[0]'hτ0]).IsChain G.Adj := by
      have h2 := List.isChain_reverse.2 ((hL_ch.take r).imp fun _ _ h => h.symm)
      have htake_eq : L.take r = L.dropLast := by
        rw [List.dropLast_eq_take, hL_len]; simp
      rw [htake_eq, hL_dl, List.reverse_cons] at h2
      exact h2
    have hτ_eq : τ = (τ[0]'hτ0) :: τ.tail := by
      have hτ_ne : τ ≠ [] := by intro e; simp [e] at hτ0
      rw [← List.head_eq_getElem_zero]
      exact (List.cons_head_tail hτ_ne).symm
    have hτ_ch : ((τ[0]'hτ0) :: τ.tail).IsChain G.Adj := hτ_eq ▸ hlive.2.2
    have hext_eq : ext = mid.reverse ++ (τ[0]'hτ0) :: τ.tail := by
      change mid.reverse ++ τ = _; rw [← hτ_eq]
    rw [hext_eq]
    exact arm_bad_isChain_append mid.reverse τ.tail (τ[0]'hτ0) hrev_ch hτ_ch
  have hext_live : Walks.IsLive G x ext := ⟨hext_last, hext_nd, hext_ch⟩
  have hext_len : ext.length = r - 1 + τ.length := by simp [ext, hmid_len]
  have hext_le : ext.length ≤ S + R := by omega
  -- Show `τ[b] ∈ Walks.backs G ext`
  have hback : τ[b]'hblt ∈ Walks.backs G ext := by
    have hadj_last : G.Adj (L[r - 1]'(by omega)) (τ[b]'hblt) := by
      have := List.isChain_iff_getElem.1 hL_ch (r - 1) (by omega)
      simpa [show r - 1 + 1 = r by omega, hL_r] using this
    have hext_ge2 : 2 ≤ ext.length := by omega
    have h_ex : ∃ h h' rest, ext = h :: h' :: rest := by
      cases h1 : ext with
      | nil => rw [h1] at hext_ge2; simp at hext_ge2
      | cons a t =>
        cases t with
        | nil => rw [h1] at hext_ge2; simp at hext_ge2
        | cons b' r' => exact ⟨a, b', r', rfl⟩
    obtain ⟨h, h', rest, h_ext⟩ := h_ex
    have hget_ext : ∀ k (hk : k < ext.length), ext[k]'hk = (h :: h' :: rest)[k]'(h_ext ▸ hk) := by
      have hgen : ∀ (l₁ l₂ : List V) (he : l₁ = l₂) (k : ℕ) (hk : k < l₁.length),
          l₁[k]'hk = l₂[k]'(he ▸ hk) := by
        intro l₁ l₂ he; subst he; intros; rfl
      exact hgen ext (h :: h' :: rest) h_ext
    have hh_eq : h = L[r - 1]'(by omega) := by
      have h0 : ext[0]'(by omega) = h := by rw [hget_ext]; rfl
      rw [← h0]
      rcases Nat.eq_or_lt_of_le hr_pos with hr1 | hr2
      · have hm0 : mid = [] := List.eq_nil_of_length_eq_zero (by omega)
        simp only [ext, hm0, List.reverse_nil, List.nil_append, ← hr1, Nat.sub_self]
        exact hL_0.symm
      · have hml : 0 < mid.reverse.length := by rw [List.length_reverse, hmid_len]; omega
        simp only [ext, List.getElem_append_left hml, List.getElem_reverse hml, hmid_get]
        congr 1; omega
    have hmem_rest : τ[b]'hblt ∈ rest := by
      have hrest_len : rest.length + 2 = ext.length := by
        have := congrArg List.length h_ext; simp at this; omega
      have hb_ext : ext[r - 1 + b]'(by omega) = τ[b]'hblt := by
        have hlt_app : r - 1 + b < (mid.reverse ++ τ).length := by
          simpa [ext] using (by omega : r - 1 + b < ext.length)
        change (mid.reverse ++ τ)[r - 1 + b]'hlt_app = τ[b]'hblt
        rw [List.getElem_append_right (by rw [List.length_reverse, hmid_len]; omega)]
        simp [hmid_len]
      have hidx : r - 1 + b = (r - 1 + b - 2) + 2 := by omega
      have hr_mem : rest[r - 1 + b - 2]'(by omega) = ext[r - 1 + b]'(by omega) := by
        rw [hget_ext]
        have hcons : (h :: h' :: rest)[(r - 1 + b - 2) + 2]'(by
            simp only [List.length_cons]; omega) = rest[r - 1 + b - 2]'(by omega) := rfl
        rw [← hcons]
        congr 1
        omega
      rw [← hb_ext, ← hr_mem]
      exact List.getElem_mem _
    rw [h_ext]
    simp only [Walks.backs, mem_filter, SimpleGraph.mem_neighborFinset, hh_eq]
    exact ⟨hadj_last, hmem_rest⟩
  -- Compare `liveWt d τ` with `d^(R+1) * disp G d ext`
  have hd1 : 1 ≤ d := by omega
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hdisp := Walks.disp_ge_backs hd1 hdeg hext_live
  have hcard1 : (1 : ℝ) ≤ ((Walks.backs G ext).card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 ⟨τ[b]'hblt, hback⟩
  have hwt_rel : Walks.liveWt d τ = (d : ℝ) ^ (r - 1) * Walks.liveWt d ext := by
    unfold Walks.liveWt
    rw [if_neg (by omega), if_neg (by omega)]
    have he2 : ext.length - 2 = (τ.length - 2) + (r - 1) := by omega
    rw [he2, pow_add]
    have hdne : (d : ℝ) ≠ 0 := hdpos.ne'
    have hcancel : (d : ℝ) ^ (r - 1) * ((d : ℝ)⁻¹) ^ (r - 1) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hdne, one_pow]
    calc ((d : ℝ) + 1)⁻¹ * ((d : ℝ)⁻¹) ^ (τ.length - 2)
        = ((d : ℝ) + 1)⁻¹ * ((d : ℝ)⁻¹) ^ (τ.length - 2) *
            ((d : ℝ) ^ (r - 1) * ((d : ℝ)⁻¹) ^ (r - 1)) := by rw [hcancel, mul_one]
      _ = _ := by ring
  have hpow_le : (d : ℝ) ^ r ≤ (d : ℝ) ^ (R + 1) := pow_le_pow_right₀ hd_ge1 (by omega)
  refine ⟨ext, mem_filter.2 ⟨(Walks.mem_liveSet G).2 hext_live, hext_le⟩, ⟨mid.reverse, rfl⟩, ?_⟩
  have hwt_nn := Walks.liveWt_nonneg d ext
  have hstep : Walks.liveWt d ext ≤ (d : ℝ) * Walks.disp G d ext := by
    have h1 : Walks.liveWt d ext * 1 / d ≤ Walks.liveWt d ext * (Walks.backs G ext).card / d :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcard1 hwt_nn) hdpos.le
    rw [mul_one] at h1
    have h2 : Walks.liveWt d ext / d ≤ Walks.disp G d ext := h1.trans hdisp
    rwa [div_le_iff₀ hdpos, mul_comm] at h2
  calc Walks.liveWt d τ
      = (d : ℝ) ^ (r - 1) * Walks.liveWt d ext := hwt_rel
    _ ≤ (d : ℝ) ^ (r - 1) * ((d : ℝ) * Walks.disp G d ext) :=
        mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = (d : ℝ) ^ r * Walks.disp G d ext := by
        rw [← mul_assoc, ← pow_succ, show r - 1 + 1 = r by omega]
    _ ≤ (d : ℝ) ^ (R + 1) * Walks.disp G d ext :=
        mul_le_mul_of_nonneg_right hpow_le
          (Walks.disp_nonneg x hd1 hdeg ((Walks.mem_liveSet G).2 hext_live))

/-- **`(distanceviol)`** (`pathpairs.tex:55–60`): total nominal weight of simple prefixes from `x`
of length `2 ≤ |τ| ≤ S` first violating the distance condition on their final step is at most
`2 d^{R+1} b_{S+R}(x)`. -/
private lemma arm_bad_distviol_bound {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V) (S R : ℕ) :
    ∑ τ ∈ distViolSet G x S R, ((d : ℝ)⁻¹) ^ (τ.length - 1) ≤
      2 * (d : ℝ) ^ (R + 1) * bFail G d (S + R) x := by
  classical
  have hd1 : 1 ≤ d := by omega
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  -- Choose an extension `f τ` for every `τ ∈ distViolSet G x S R`
  let f : List V → List V := fun τ =>
    if h : τ ∈ distViolSet G x S R then
      Classical.choose (arm_bad_distViol_ext hd hdeg h)
    else []
  have hf_spec : ∀ τ (h : τ ∈ distViolSet G x S R),
      f τ ∈ (Walks.liveSet G x).filter (fun l => l.length ≤ S + R) ∧
      τ <:+ f τ ∧ Walks.liveWt d τ ≤ (d : ℝ) ^ (R + 1) * Walks.disp G d (f τ) := fun τ h => by
    simp only [f, dif_pos h]
    exact Classical.choose_spec (arm_bad_distViol_ext hd hdeg h)
  -- `f` is injective on `distViolSet G x S R` because `distViolSet` is an antichain under `<:+`
  have hf_inj : Set.InjOn f (distViolSet G x S R) := by
    intro τ₁ h₁ τ₂ h₂ heq
    have hs₁ := (hf_spec τ₁ h₁).2.1
    have hs₂ := (hf_spec τ₂ h₂).2.1
    rw [heq] at hs₁
    rcases List.suffix_or_suffix_of_suffix hs₁ hs₂ with h | h
    · exact arm_bad_distViolSet_antichain h₁ h₂ h
    · exact (arm_bad_distViolSet_antichain h₂ h₁ h).symm
  -- Compare `d^{-(|τ|-1)}` with `2 * liveWt d τ`
  have hterm : ∀ τ ∈ distViolSet G x S R,
      ((d : ℝ)⁻¹) ^ (τ.length - 1) ≤ 2 * (d : ℝ) ^ (R + 1) * Walks.disp G d (f τ) := by
    intro τ hτ
    have hlen2 : 2 ≤ τ.length := (mem_filter.1 hτ).2.1
    have hwt : ((d : ℝ)⁻¹) ^ (τ.length - 1) = (((d : ℝ) + 1) / d) * Walks.liveWt d τ := by
      unfold Walks.liveWt
      rw [if_neg (by omega)]
      have he : τ.length - 1 = (τ.length - 2) + 1 := by omega
      rw [he, pow_succ]
      have hdne : (d : ℝ) ≠ 0 := hdpos.ne'
      have hd1ne : (d : ℝ) + 1 ≠ 0 := by linarith
      field_simp
    have hrat : ((d : ℝ) + 1) / d ≤ 2 := by rw [div_le_iff₀ hdpos]; linarith
    calc ((d : ℝ)⁻¹) ^ (τ.length - 1)
        = (((d : ℝ) + 1) / d) * Walks.liveWt d τ := hwt
      _ ≤ 2 * Walks.liveWt d τ := mul_le_mul_of_nonneg_right hrat (Walks.liveWt_nonneg d τ)
      _ ≤ 2 * ((d : ℝ) ^ (R + 1) * Walks.disp G d (f τ)) :=
          mul_le_mul_of_nonneg_left (hf_spec τ hτ).2.2 zero_le_two
      _ = 2 * (d : ℝ) ^ (R + 1) * Walks.disp G d (f τ) := by ring
  calc ∑ τ ∈ distViolSet G x S R, ((d : ℝ)⁻¹) ^ (τ.length - 1)
      ≤ ∑ τ ∈ distViolSet G x S R, (2 * (d : ℝ) ^ (R + 1) * Walks.disp G d (f τ)) :=
        sum_le_sum hterm
    _ = 2 * (d : ℝ) ^ (R + 1) * ∑ τ ∈ distViolSet G x S R, Walks.disp G d (f τ) := by
        rw [mul_sum]
    _ = 2 * (d : ℝ) ^ (R + 1) * ∑ l ∈ (distViolSet G x S R).image f, Walks.disp G d l := by
        rw [Finset.sum_image (fun a ha b hb hab => hf_inj ha hb hab)]
    _ ≤ 2 * (d : ℝ) ^ (R + 1) * bFail G d (S + R) x := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        unfold bFail
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_
          (fun l hl _ => Walks.disp_nonneg x hd1 hdeg (mem_filter.1 hl).1)
        intro l hl
        obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hl
        exact (hf_spec τ hτ).1

open Classical in
/-- Case 1 nominal sum: summing `d^{-|ρ|}` over all regular `H`-live prefixes `ρ` from `i` of
length `< S` and `H`-steps `y → w` causing `redStep ρ w` to fail regularity is at most
`5 d^{R+1} armCost`. -/
private lemma arm_bad_case1_nominal {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (T : Finset V) {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (C₁ D D' : ℕ) (i : V) (S : ℕ) :
    let pass := armPass G T d i S D D'
    let R := armR C₁ S
    ∑ ρ ∈ (Walks.liveSet (restr G T) i).filter (fun ρ => ρ.length + 1 ≤ S ∧ ArmRegular G pass R ρ),
      ∑ w ∈ (univ : Finset V).filter (fun w =>
          (restr G T).Adj (ρ.headD i) w ∧ ¬ ArmRegular G pass R (redStep ρ w)),
        ((d : ℝ)⁻¹) ^ ρ.length ≤
      5 * (d : ℝ) ^ (R + 1) * armCost G T d C₁ D D' i S := by
  classical
  intro pass R
  have hd1 : 1 ≤ d := by omega
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hpow1 : (1 : ℝ) ≤ (d : ℝ) ^ (R + 1) := one_le_pow₀ hd_ge1
  set P := (Walks.liveSet (restr G T) i).filter (fun ρ => ρ.length + 1 ≤ S ∧ ArmRegular G pass R ρ)
  let Q : List V → Finset V := fun ρ =>
    (univ : Finset V).filter (fun w =>
      (restr G T).Adj (ρ.headD i) w ∧ ¬ ArmRegular G pass R (redStep ρ w))
  -- Split each `(ρ, w)` into three disjoint cases: (a) `¬ pass w`, (b) `w ∈ ρ`, (c) `pass w ∧ w ∉ ρ`
  have hsplit : ∑ ρ ∈ P, ∑ w ∈ Q ρ, ((d : ℝ)⁻¹) ^ ρ.length ≤
      (∑ ρ ∈ P, ∑ w ∈ (Q ρ).filter (fun w => ¬ pass w), ((d : ℝ)⁻¹) ^ ρ.length) +
      (∑ ρ ∈ P, ∑ w ∈ (Q ρ).filter (fun w => pass w ∧ w ∈ ρ), ((d : ℝ)⁻¹) ^ ρ.length) +
      (∑ ρ ∈ P, ∑ w ∈ (Q ρ).filter (fun w => pass w ∧ w ∉ ρ), ((d : ℝ)⁻¹) ^ ρ.length) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun ρ _ => ?_
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine sum_le_sum fun w _ => ?_
    by_cases h1 : pass w <;> by_cases h2 : w ∈ ρ <;> simp [h1, h2]
  -- Helper: `ρ ∈ P → ρ ∈ Walks.liveSet G i`
  have hlive_G : ∀ {ρ}, ρ ∈ Walks.liveSet (restr G T) i → ρ ∈ Walks.liveSet G i := fun hρ => by
    rw [Walks.mem_liveSet] at hρ ⊢
    exact ⟨hρ.1, hρ.2.1, hρ.2.2.imp fun _ _ h => h.1⟩
  -- Part (a): `¬ pass w` ⇒ `w :: ρ ∈ liveSet (restr G T) i`, length `≤ S`, head `w`
  have hA : ∑ ρ ∈ P, ∑ w ∈ (Q ρ).filter (fun w => ¬ pass w), ((d : ℝ)⁻¹) ^ ρ.length ≤
      ∑ w, SCGreen.greenLe (restr G T) d S i w * (if pass w then 0 else 1) := by
    let PairsA := P.sigma (fun ρ => (Q ρ).filter (fun w => ¬ pass w))
    have hsumA : ∑ ρ ∈ P, ∑ _w ∈ (Q ρ).filter (fun w => ¬ pass w), ((d : ℝ)⁻¹) ^ ρ.length =
        ∑ p ∈ PairsA, ((d : ℝ)⁻¹) ^ p.1.length :=
      (Finset.sum_sigma P (fun ρ => (Q ρ).filter (fun w => ¬ pass w))
        (fun p => ((d : ℝ)⁻¹) ^ p.1.length)).symm
    rw [hsumA]
    have hmapA : ∀ p ∈ PairsA,
        (p.2 :: p.1) ∈ (Walks.liveSet (restr G T) i).filter
          (fun l => l.length ≤ S ∧ ¬ pass (l.headD i)) := by
      intro p hp
      obtain ⟨hρP, hwQ⟩ := Finset.mem_sigma.1 hp
      obtain ⟨hρL, hρlen, hρreg⟩ := mem_filter.1 hρP
      obtain ⟨hwQ', hnp⟩ := mem_filter.1 hwQ
      obtain ⟨_, hadj, _⟩ := mem_filter.1 hwQ'
      have hliveH := (Walks.mem_liveSet (restr G T)).1 hρL
      have hne : p.1 ≠ [] := Walks.live_ne_nil hliveH
      have hw_nmem : p.2 ∉ p.1 := fun hm => hnp (hρreg.2.1 p.2 hm)
      have hch : (p.2 :: p.1).IsChain (restr G T).Adj := by
        cases h1 : p.1 with
        | nil => exact absurd h1 hne
        | cons a t =>
          rw [h1] at hadj hliveH
          exact List.IsChain.cons_cons hadj.symm hliveH.2.2
      have hlast : (p.2 :: p.1).getLast? = some i := by
        rw [List.getLast?_cons_of_ne_nil hne]; exact hliveH.1
      rw [mem_filter, Walks.mem_liveSet]
      exact ⟨⟨hlast, List.nodup_cons.2 ⟨hw_nmem, hliveH.2.1⟩, hch⟩,
        by simp; omega, by simpa using hnp⟩
    have hinjA : Set.InjOn (fun p : Σ _ : List V, V => p.2 :: p.1) PairsA := by
      intro p₁ _ p₂ _ h
      simp only [List.cons.injEq] at h
      cases p₁; cases p₂; simp only at h; obtain ⟨rfl, rfl⟩ := h; rfl
    calc ∑ p ∈ PairsA, ((d : ℝ)⁻¹) ^ p.1.length
        = ∑ p ∈ PairsA, ((d : ℝ)⁻¹) ^ ((p.2 :: p.1).length - 1) := by simp
      _ = ∑ l ∈ PairsA.image (fun p => p.2 :: p.1), ((d : ℝ)⁻¹) ^ (l.length - 1) := by
          rw [Finset.sum_image (fun a ha b hb hab => hinjA ha hb hab)]
      _ ≤ ∑ l ∈ (Walks.liveSet (restr G T) i).filter (fun l => l.length ≤ S ∧ ¬ pass (l.headD i)),
            ((d : ℝ)⁻¹) ^ (l.length - 1) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro l hl
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hl
          exact hmapA p hp
      _ = ∑ w, ∑ l ∈ ((Walks.liveSet (restr G T) i).filter
              (fun l => l.length ≤ S ∧ ¬ pass (l.headD i))).filter (fun l => l.headD i = w),
            ((d : ℝ)⁻¹) ^ (l.length - 1) := by
          rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => mem_univ _)]
      _ ≤ ∑ w, SCGreen.greenLe (restr G T) d S i w * (if pass w then 0 else 1) := by
          refine sum_le_sum fun w _ => ?_
          by_cases hw : pass w
          · rw [if_pos hw, mul_zero]
            refine le_of_eq (Finset.sum_eq_zero fun l hl => ?_)
            simp only [mem_filter] at hl
            exact absurd (hl.2.symm ▸ hw) hl.1.2.2
          · rw [if_neg hw, mul_one, ← arm_bad_sum_live_eq_greenLe (restr G T) d S i w]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro l hl
            simp only [mem_filter] at hl ⊢
            have hne := Walks.live_ne_nil ((Walks.mem_liveSet (restr G T)).1 hl.1.1)
            refine ⟨hl.1.1, ?_, by omega⟩
            cases l with
            | nil => exact absurd rfl hne
            | cons a t => simpa using hl.2
  -- Part (b): `w ∈ ρ` ⇒ `w ∈ Walks.backs G ρ`
  have hB : ∑ ρ ∈ P, ∑ w ∈ (Q ρ).filter (fun w => pass w ∧ w ∈ ρ), ((d : ℝ)⁻¹) ^ ρ.length ≤
      2 * bFail G d (S + R) i := by
    calc ∑ ρ ∈ P, ∑ w ∈ (Q ρ).filter (fun w => pass w ∧ w ∈ ρ), ((d : ℝ)⁻¹) ^ ρ.length
        ≤ ∑ ρ ∈ P, ∑ _w ∈ Walks.backs G ρ, ((d : ℝ)⁻¹) ^ ρ.length := by
          refine sum_le_sum fun ρ hρ => Finset.sum_le_sum_of_subset_of_nonneg ?_
            (fun _ _ _ => by positivity)
          intro w hw
          obtain ⟨hρL, _, hρreg⟩ := mem_filter.1 hρ
          obtain ⟨hwQ, _, hwmem⟩ := mem_filter.1 hw
          obtain ⟨_, hadj, hbad⟩ := mem_filter.1 hwQ
          have hnc := (arm_bad_redStep_no_cancel hρreg hbad).2
          have hliveH := (Walks.mem_liveSet (restr G T)).1 hρL
          match ρ, hliveH, hadj, hwmem, hnc with
          | [], hl, _, _, _ => exact absurd hl.1 (by simp)
          | [a], _, hadj, hwmem, _ =>
            simp only [List.headD_cons, List.mem_singleton] at hadj hwmem
            exact absurd hwmem (G.ne_of_adj hadj.1).symm
          | a :: b :: rest, _, hadj, hwmem, hnc =>
            simp only [List.headD_cons] at hadj
            simp only [List.mem_cons] at hwmem
            have hwa : w ≠ a := (G.ne_of_adj hadj.1).symm
            have hwb : w ≠ b := hnc a b rest rfl
            have hwrest : w ∈ rest := by tauto
            simp only [Walks.backs, mem_filter, SimpleGraph.mem_neighborFinset]
            exact ⟨hadj.1, hwrest⟩
      _ ≤ ∑ ρ ∈ (Walks.liveSet G i).filter (fun ρ => ρ.length ≤ S),
            ∑ _w ∈ Walks.backs G ρ, ((d : ℝ)⁻¹) ^ ρ.length := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_
            (fun _ _ _ => sum_nonneg fun _ _ => by positivity)
          intro ρ hρ
          obtain ⟨hρL, hρlen, _⟩ := mem_filter.1 hρ
          exact mem_filter.2 ⟨hlive_G hρL, by omega⟩
      _ ≤ 2 * bFail G d (S + R) i := arm_bad_repeats_bound hd hdeg i S R
  -- Part (c): `pass w ∧ w ∉ ρ` ⇒ `w :: ρ ∈ distViolSet G i S R`
  have hC : ∑ ρ ∈ P, ∑ w ∈ (Q ρ).filter (fun w => pass w ∧ w ∉ ρ), ((d : ℝ)⁻¹) ^ ρ.length ≤
      2 * (d : ℝ) ^ (R + 1) * bFail G d (S + R) i := by
    let PairsC := P.sigma (fun ρ => (Q ρ).filter (fun w => pass w ∧ w ∉ ρ))
    have hsumC : ∑ ρ ∈ P, ∑ _w ∈ (Q ρ).filter (fun w => pass w ∧ w ∉ ρ), ((d : ℝ)⁻¹) ^ ρ.length =
        ∑ p ∈ PairsC, ((d : ℝ)⁻¹) ^ p.1.length :=
      (Finset.sum_sigma P (fun ρ => (Q ρ).filter (fun w => pass w ∧ w ∉ ρ))
        (fun p => ((d : ℝ)⁻¹) ^ p.1.length)).symm
    rw [hsumC]
    have hmapC : ∀ p ∈ PairsC, (p.2 :: p.1) ∈ distViolSet G i S R := by
      intro p hp
      obtain ⟨hρP, hwQ⟩ := Finset.mem_sigma.1 hp
      obtain ⟨hρL, hρlen, hρreg⟩ := mem_filter.1 hρP
      obtain ⟨hwQ', hpw, hwnm⟩ := mem_filter.1 hwQ
      obtain ⟨_, hadj, hbad⟩ := mem_filter.1 hwQ'
      have hliveG := (Walks.mem_liveSet G).1 (hlive_G hρL)
      have hne : p.1 ≠ [] := Walks.live_ne_nil hliveG
      have hpos : 1 ≤ p.1.length := List.length_pos_iff.2 hne
      have hch : (p.2 :: p.1).IsChain G.Adj := by
        cases h1 : p.1 with
        | nil => exact absurd h1 hne
        | cons a t =>
          rw [h1] at hadj hliveG
          exact List.IsChain.cons_cons hadj.1.symm hliveG.2.2
      have hlast : (p.2 :: p.1).getLast? = some i := by
        rw [List.getLast?_cons_of_ne_nil hne]; exact hliveG.1
      have hnc := (arm_bad_redStep_no_cancel hρreg hbad).1
      rw [hnc, arm_bad_armRegular_iff] at hbad
      have hall_pass : ∀ v ∈ p.2 :: p.1, pass v := fun v hv => by
        rcases List.mem_cons.1 hv with rfl | hv
        · exact hpw
        · exact hρreg.2.1 v hv
      have hnot_dist : ¬ DistReg G R (p.2 :: p.1) := fun hd' => hbad ⟨hall_pass, hd'⟩
      simp only [distViolSet, mem_filter, Walks.mem_liveSet]
      exact ⟨⟨hlast, List.nodup_cons.2 ⟨hwnm, hliveG.2.1⟩, hch⟩, by simp; omega, by simp; omega,
        (arm_bad_armRegular_iff.1 hρreg).2, hnot_dist⟩
    have hinjC : Set.InjOn (fun p : Σ _ : List V, V => p.2 :: p.1) PairsC := by
      intro p₁ _ p₂ _ h
      simp only [List.cons.injEq] at h
      cases p₁; cases p₂; simp only at h; obtain ⟨rfl, rfl⟩ := h; rfl
    calc ∑ p ∈ PairsC, ((d : ℝ)⁻¹) ^ p.1.length
        = ∑ p ∈ PairsC, ((d : ℝ)⁻¹) ^ ((p.2 :: p.1).length - 1) := by simp
      _ = ∑ τ ∈ PairsC.image (fun p => p.2 :: p.1), ((d : ℝ)⁻¹) ^ (τ.length - 1) := by
          rw [Finset.sum_image (fun a ha b hb hab => hinjC ha hb hab)]
      _ ≤ ∑ τ ∈ distViolSet G i S R, ((d : ℝ)⁻¹) ^ (τ.length - 1) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro τ hτ
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hτ
          exact hmapC p hp
      _ ≤ 2 * (d : ℝ) ^ (R + 1) * bFail G d (S + R) i := arm_bad_distviol_bound hd hdeg i S R
  -- Combine parts (a), (b), (c) into `armCost`
  have hA_cost : ∑ w, SCGreen.greenLe (restr G T) d S i w * (if pass w then 0 else 1) ≤
      armCost G T d C₁ D D' i S := by
    unfold armCost
    have h2 : 0 ≤ ∑ x, SCGreen.greenLe G d S i x * bFail G d (S + R) x :=
      sum_nonneg fun x _ => mul_nonneg (SCGreen.greenLe_nonneg _ _ _ _ _)
        (arm_bad_bFail_nonneg hd1 hdeg _ x)
    linarith
  have hbf_cost : bFail G d (S + R) i ≤ armCost G T d C₁ D D' i S :=
    arm_bad_bFail_le_armCost T hd1 hdeg C₁ D D' i S
  have hcost0 := arm_bad_armCost_nonneg T hd1 hdeg C₁ D D' i S
  have hbf0 := arm_bad_bFail_nonneg hd1 hdeg (S + R) i
  nlinarith

/-! ## §5. First-violation decomposition of `¬ ArmGood` -/

/-- `armEnd` over appended piece lists. -/
private lemma arm_bad_armEnd_append {V : Type} :
    ∀ (x : V) (ps₁ ps₂ : List (List (Finset V × V))),
      armEnd x (ps₁ ++ ps₂) = armEnd (armEnd x ps₁) ps₂
  | _, [], _ => rfl
  | x, Γ :: ps₁, ps₂ => by simp [armEnd, arm_bad_armEnd_append (pieceEnd x Γ) ps₁ ps₂]

/-- `armPieces` over appended piece lists. -/
private lemma arm_bad_armPieces_append {V : Type} :
    ∀ (x : V) (ps₁ ps₂ : List (List (Finset V × V))),
      armPieces x (ps₁ ++ ps₂) = armPieces x ps₁ ++ armPieces (armEnd x ps₁) ps₂
  | _, [], _ => rfl
  | x, Γ :: ps₁, ps₂ => by simp [armPieces, armEnd, arm_bad_armPieces_append (pieceEnd x Γ) ps₁ ps₂]

/-- `armVerts` over appended piece lists. -/
private lemma arm_bad_armVerts_append {V : Type} (x : V)
    (ps₁ ps₂ : List (List (Finset V × V))) :
    armVerts x (ps₁ ++ ps₂) = armVerts x ps₁ ++ ps₂.flatMap (fun Γ => Γ.map Prod.snd) := by
  simp [armVerts, List.flatMap_append]

/-- Length of `armVerts x ps`. -/
private lemma arm_bad_armVerts_length {V : Type} (x : V) (ps : List (List (Finset V × V))) :
    (armVerts x ps).length = 1 + (ps.map List.length).sum := by
  unfold armVerts
  suffices h : (ps.flatMap (fun Γ => Γ.map Prod.snd)).length = (ps.map List.length).sum by
    simp [h]; omega
  induction ps with
  | nil => simp
  | cons Γ ps ih => simp [ih]

/-- `getLast?` of `armVerts x ps` is `some (armEnd x ps)`. -/
private lemma arm_bad_armVerts_getLast? {V : Type} (x : V) (ps : List (List (Finset V × V))) :
    (armVerts x ps).getLast? = some (armEnd x ps) := by
  induction ps using List.reverseRecOn with
  | nil => simp [armVerts, armEnd]
  | append_singleton ps' Γ ih =>
    rw [arm_bad_armVerts_append, arm_bad_armEnd_append]
    simp only [List.flatMap_singleton, armEnd]
    cases hΓ : Γ.map Prod.snd with
    | nil =>
      simp only [List.append_nil, pieceEnd, hΓ, List.getLastD_nil]
      exact ih
    | cons a t =>
      rw [List.getLast?_append_of_ne_nil _ (by simp)]
      simp only [pieceEnd, hΓ]
      cases t with
      | nil => simp [List.getLastD]
      | cons b u =>
        rw [List.getLast?_cons_of_ne_nil (by simp), List.getLast?_eq_some_getLast (by simp)]
        simp [List.getLastD]

/-- The last vertex of `armVerts x ps` is `armEnd x ps`. -/
private lemma arm_bad_armVerts_getLast {V : Type} (x : V) (ps : List (List (Finset V × V))) :
    (armVerts x ps).getLast (by simp [armVerts]) = armEnd x ps := by
  have h := arm_bad_armVerts_getLast? x ps
  rw [List.getLast?_eq_some_getLast (by simp [armVerts])] at h
  exact Option.some.inj h

/-- Length of `armPieces x ps`. -/
private lemma arm_bad_armPieces_length {V : Type} :
    ∀ (x : V) (ps : List (List (Finset V × V))), (armPieces x ps).length = ps.length
  | _, [] => rfl
  | x, Γ :: ps => by simp [armPieces, arm_bad_armPieces_length (pieceEnd x Γ) ps]

/-- The `q`-th element of `armPieces x ps` is `armEnd x (ps.take q) :: ps[q].map Prod.snd`. -/
private lemma arm_bad_armPieces_getElem {V : Type} :
    ∀ (x : V) (ps : List (List (Finset V × V))) (q : ℕ) (hq : q < ps.length),
      (armPieces x ps)[q]'(by rw [arm_bad_armPieces_length]; exact hq) =
        armEnd x (ps.take q) :: (ps[q]'hq).map Prod.snd
  | _, [], _, hq => by simp at hq
  | x, Γ :: ps, 0, _ => by simp [armPieces, armEnd]
  | x, Γ :: ps, q + 1, hq => by
    simp only [armPieces, armEnd, List.take_succ_cons, List.getElem_cons_succ]
    exact arm_bad_armPieces_getElem (pieceEnd x Γ) ps q (by simp at hq; omega)

/-- A single simple regular piece forms an `ArmGood` one-piece arm. -/
private lemma arm_bad_armGood_singleton {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {pass : V → Prop} {R : ℕ} {x : V} {Γ : List (Finset V × V)}
    (hreg : ArmRegular G pass R (x :: Γ.map Prod.snd)) :
    ArmGood G pass R x [Γ] := by
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [armPieces, List.mem_singleton] at hp
    rwa [hp]
  · intro k hk1 hklen
    have hverts : armVerts x [Γ] = x :: Γ.map Prod.snd := by simp [armVerts]
    rw [hverts] at hklen ⊢
    have htreg := armRegular_take hreg k
    cases htake : (x :: Γ.map Prod.snd).take k with
    | nil =>
      have h1 := congrArg List.length htake
      rw [List.length_take, List.length_nil] at h1
      omega
    | cons a t =>
      rw [htake] at htreg
      rw [arm_bad_redPath_of_nodup a t htreg.1]
      exact arm_bad_armRegular_reverse htreg

/-- `w` is always a member of `redStep l w`. -/
private lemma arm_bad_mem_redStep {V : Type} [DecidableEq V] (l : List V) (w : V) :
    w ∈ redStep l w := by
  match l with
  | [] => simp [redStep]
  | [_] => simp [redStep]
  | _ :: u :: _ =>
    simp only [redStep]
    split_ifs with h
    · subst h; exact List.mem_cons_self
    · exact List.mem_cons_self

/-- Taking `(1 + startIdx ps q + a)` elements of `armVerts i ps` gives `armVerts i (ps.take q ++ [ps[q].take a])`. -/
private lemma arm_bad_armVerts_take_split {V : Type} (i : V) (ps : List (List (Finset V × V)))
    {q : ℕ} (hq : q < ps.length) {a : ℕ} (ha : a ≤ (ps[q]'hq).length) :
    (armVerts i ps).take (1 + ((ps.take q).map List.length).sum + a) =
      armVerts i (ps.take q ++ [(ps[q]'hq).take a]) := by
  have hps_eq : ps = ps.take q ++ (ps[q]'hq) :: ps.drop (q + 1) := by
    have := (List.take_append_drop q ps).symm
    rwa [List.drop_eq_getElem_cons hq] at this
  have hlen1 : (armVerts i (ps.take q)).length = 1 + ((ps.take q).map List.length).sum :=
    arm_bad_armVerts_length i (ps.take q)
  have h1 : armVerts i ps =
      armVerts i (ps.take q) ++ ((ps[q]'hq) :: ps.drop (q + 1)).flatMap (fun Γ => Γ.map Prod.snd) := by
    conv_lhs => rw [hps_eq]
    exact arm_bad_armVerts_append i _ _
  rw [h1, arm_bad_armVerts_append, List.take_append, hlen1,
    List.take_of_length_le (by rw [hlen1]; omega)]
  congr 1
  have hsub : 1 + ((ps.take q).map List.length).sum + a - (1 + ((ps.take q).map List.length).sum) = a := by
    omega
  rw [hsub, List.flatMap_cons, List.flatMap_singleton, List.take_append_of_le_length (by simp; omega),
    List.map_take]

/-- Taking `(1 + startIdx ps q + a + 1)` elements of `armVerts i ps` appends `(ps[q][a]).2`. -/
private lemma arm_bad_armVerts_take_succ {V : Type} (i : V) (ps : List (List (Finset V × V)))
    {q : ℕ} (hq : q < ps.length) {a : ℕ} (ha : a < (ps[q]'hq).length) :
    (armVerts i ps).take (1 + ((ps.take q).map List.length).sum + a + 1) =
      armVerts i (ps.take q ++ [(ps[q]'hq).take a]) ++ [((ps[q]'hq)[a]'ha).2] := by
  have h1 := arm_bad_armVerts_take_split i ps hq (a := a + 1) (by omega)
  rw [show 1 + ((ps.take q).map List.length).sum + (a + 1) =
      1 + ((ps.take q).map List.length).sum + a + 1 by omega] at h1
  rw [h1, arm_bad_armVerts_append, arm_bad_armVerts_append]
  simp only [List.flatMap_singleton, List.take_succ_eq_append_getElem ha, List.map_append,
    List.map_singleton, List.append_assoc]

/-- Finding the piece index `q` and offset `a` for a positive step `1 ≤ t ≤ ∑ l_j`. -/
private lemma arm_bad_locate_step {α : Type*} :
    ∀ (ps : List (List α)) (t : ℕ), 1 ≤ t → t ≤ (ps.map List.length).sum →
      ∃ (q : ℕ) (hq : q < ps.length) (a : ℕ), a < (ps[q]'hq).length ∧
        t = ((ps.take q).map List.length).sum + a + 1
  | [], t, ht1, ht2 => by simp at ht2; omega
  | Γ :: ps, t, ht1, ht2 => by
    simp only [List.map_cons, List.sum_cons] at ht2
    by_cases hle : t ≤ Γ.length
    · refine ⟨0, by simp, t - 1, by simp; omega, by simp; omega⟩
    · obtain ⟨q, hq, a, ha, heq⟩ := arm_bad_locate_step ps (t - Γ.length) (by omega) (by omega)
      refine ⟨q + 1, by simp; omega, a, by simpa using ha, ?_⟩
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
      omega

/-- Prefix sums of piece lengths are monotone. -/
private lemma arm_bad_sum_take_mono {α : Type*} (ps : List (List α)) {q₁ q₂ : ℕ} (h : q₁ ≤ q₂) :
    ((ps.take q₁).map List.length).sum ≤ ((ps.take q₂).map List.length).sum := by
  have hsplit : ps.take q₂ = ps.take q₁ ++ (ps.take q₂).drop q₁ := by
    have := (List.take_append_drop q₁ (ps.take q₂)).symm
    rw [List.take_take, min_eq_left h] at this
    exact this
  rw [hsplit, List.map_append, List.sum_append]
  omega

/-- If `q < q'`, then `startIdx ps q + ps[q].length ≤ startIdx ps q'`. -/
private lemma arm_bad_sum_take_succ_le {α : Type*} (ps : List (List α)) {q q' : ℕ}
    (hq : q < ps.length) (hqq' : q < q') :
    ((ps.take q).map List.length).sum + (ps[q]'hq).length ≤ ((ps.take q').map List.length).sum := by
  have h1 : ((ps.take (q + 1)).map List.length).sum =
      ((ps.take q).map List.length).sum + (ps[q]'hq).length := by
    rw [List.take_succ_eq_append_getElem hq, List.map_append, List.sum_append]
    simp
  rw [← h1]
  exact arm_bad_sum_take_mono ps (by omega)

/-- **First-violation decomposition**: if `pass i` holds and `ps` fails `ArmGood`, then at the
first failing step `(q, a)` either the reduced path fails (Case 1) or the reduced path passes
(so `pass w` holds) and the current piece fails (Case 2). -/
private lemma arm_bad_first_viol {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {pass : V → Prop} {R : ℕ} {i : V} (hpass_i : pass i)
    {ps : List (List (Finset V × V))} (hnot : ¬ ArmGood G pass R i ps) :
    ∃ (q : ℕ) (hq : q < ps.length) (a : ℕ) (ha : a < (ps[q]'hq).length),
      let ps₁ := ps.take q
      let Γ_pre := (ps[q]'hq).take a
      let w := ((ps[q]'hq)[a]'ha).2
      let ps_pre := ps₁ ++ [Γ_pre]
      (ArmGood G pass R i ps_pre ∧ ¬ ArmRegular G pass R (redStep (redPath (armVerts i ps_pre)) w)) ∨
      (ArmGood G pass R i ps₁ ∧ ArmGood G pass R (armEnd i ps₁) [Γ_pre] ∧ pass w ∧
        ¬ ArmRegular G pass R (armEnd i ps₁ :: ((ps[q]'hq).take (a + 1)).map Prod.snd)) := by
  classical
  let total := (ps.map List.length).sum
  let GoodUpTo : ℕ → Prop := fun t =>
    (∀ k', 1 ≤ k' → k' ≤ t + 1 → ArmRegular G pass R (redPath ((armVerts i ps).take k'))) ∧
    (∀ (q' : ℕ) (hq' : q' < ps.length) (u' : ℕ), u' ≤ (ps[q']'hq').length →
      ((ps.take q').map List.length).sum + u' ≤ t →
        ArmRegular G pass R (armEnd i (ps.take q') :: ((ps[q']'hq').take u').map Prod.snd))
  -- `GoodUpTo 0` holds from `pass i`
  have hG0 : GoodUpTo 0 := by
    refine ⟨?_, ?_⟩
    · intro k' hk1 hk2
      have hk : k' = 1 := by omega
      subst hk
      have ht1 : (armVerts i ps).take 1 = [i] := by simp [armVerts]
      rw [ht1]
      exact arm_bad_armRegular_singleton.2 hpass_i
    · intro q' hq' u' _ hle
      have hu0 : u' = 0 := by omega
      have hs0 : ((ps.take q').map List.length).sum = 0 := by omega
      subst hu0
      have hv_len : (armVerts i (ps.take q')).length = 1 := by
        rw [arm_bad_armVerts_length, hs0]
      have hv_eq : armVerts i (ps.take q') = [i] := by
        cases h : armVerts i (ps.take q') with
        | nil => simp [armVerts] at h
        | cons a t =>
          have ha : a = i := by simp [armVerts] at h; exact h.1.symm
          have ht : t = [] := by rw [h] at hv_len; simpa using hv_len
          rw [ha, ht]
      have hend : armEnd i (ps.take q') = i := by
        rw [← arm_bad_armVerts_getLast i (ps.take q')]
        simp [hv_eq]
      rw [hend]
      simpa using arm_bad_armRegular_singleton.2 hpass_i
  -- `GoodUpTo total` implies `ArmGood G pass R i ps`
  have hnot_tot : ¬ GoodUpTo total := by
    intro hGt
    apply hnot
    refine ⟨?_, ?_⟩
    · intro p hp
      obtain ⟨q', hq'len, rfl⟩ := List.getElem_of_mem hp
      have hq' : q' < ps.length := by rwa [arm_bad_armPieces_length] at hq'len
      rw [arm_bad_armPieces_getElem i ps q' hq']
      have hle : ((ps.take q').map List.length).sum + (ps[q']'hq').length ≤ total := by
        have h1 : ((ps.take (q' + 1)).map List.length).sum =
            ((ps.take q').map List.length).sum + (ps[q']'hq').length := by
          rw [List.take_succ_eq_append_getElem hq', List.map_append, List.sum_append]; simp
        rw [← h1]
        have h2 := arm_bad_sum_take_mono ps (q₁ := q' + 1) (q₂ := ps.length) (by omega)
        simpa [total] using h2
      simpa using hGt.2 q' hq' (ps[q']'hq').length le_rfl hle
    · intro k' hk1 hklen
      rw [arm_bad_armVerts_length] at hklen
      exact hGt.1 k' hk1 (by omega)
  -- Take least `t` with `¬ GoodUpTo t`
  have hex : ∃ t, ¬ GoodUpTo t := ⟨total, hnot_tot⟩
  set t := Nat.find hex
  have ht_bad : ¬ GoodUpTo t := by simpa [t] using Nat.find_spec hex
  have ht_pos : 1 ≤ t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    rw [ht0] at ht_bad
    exact ht_bad hG0
  have ht_le : t ≤ total := Nat.find_min' hex hnot_tot
  have hGprev : GoodUpTo (t - 1) := by
    by_contra hnb
    exact Nat.find_min hex (by omega : t - 1 < t) hnb
  -- Locate `(q, a)` with `t = startIdx ps q + a + 1`
  obtain ⟨q, hq, a, ha, ht_eq⟩ := arm_bad_locate_step ps t ht_pos ht_le
  let ps₁ := ps.take q
  let Γ_pre := (ps[q]'hq).take a
  let w := ((ps[q]'hq)[a]'ha).2
  let ps_pre := ps₁ ++ [Γ_pre]
  -- Prove `ArmGood G pass R i ps_pre` from `hGprev`
  have hgood_pre : ArmGood G pass R i ps_pre := by
    refine ⟨?_, ?_⟩
    · intro p hp
      rw [arm_bad_armPieces_append, List.mem_append] at hp
      rcases hp with hp1 | hp2
      · obtain ⟨q', hq'l, rfl⟩ := List.getElem_of_mem hp1
        have hq'1 : q' < ps₁.length := by rwa [arm_bad_armPieces_length] at hq'l
        have hq'lt : q' < q := by simp [ps₁] at hq'1; omega
        have hq' : q' < ps.length := by omega
        rw [arm_bad_armPieces_getElem i ps₁ q' hq'1]
        have htk : ps₁.take q' = ps.take q' := by rw [List.take_take, min_eq_left (by omega)]
        have hget : ps₁[q']'hq'1 = ps[q']'hq' := List.getElem_take
        rw [htk, hget]
        have hle : ((ps.take q').map List.length).sum + (ps[q']'hq').length ≤ t - 1 := by
          have := arm_bad_sum_take_succ_le ps hq' hq'lt; omega
        simpa using hGprev.2 q' hq' (ps[q']'hq').length le_rfl hle
      · simp only [armPieces, List.mem_singleton] at hp2
        rw [hp2]
        exact hGprev.2 q hq a (by omega) (by omega)
    · intro k' hk1 hklen
      have hv_eq : armVerts i ps_pre = (armVerts i ps).take t := by
        have := arm_bad_armVerts_take_split i ps hq (a := a) (by omega)
        rw [show 1 + ((ps.take q).map List.length).sum + a = t by omega] at this
        exact this.symm
      rw [hv_eq, List.take_take]
      have hklen' : k' ≤ t := by
        rw [hv_eq, List.length_take, arm_bad_armVerts_length] at hklen; omega
      rw [min_eq_left hklen']
      exact hGprev.1 k' hk1 (by omega)
  -- Prove `ArmGood G pass R i ps₁` from `hGprev`
  have hgood_ps1 : ArmGood G pass R i ps₁ := by
    refine ⟨?_, ?_⟩
    · intro p hp
      have hp' : p ∈ armPieces i ps_pre := by
        rw [arm_bad_armPieces_append, List.mem_append]; exact Or.inl hp
      exact hgood_pre.1 p hp'
    · intro k' hk1 hklen
      have hv_eq : armVerts i ps₁ = (armVerts i ps).take (1 + ((ps.take q).map List.length).sum) := by
        have := arm_bad_armVerts_take_split i ps hq (a := 0) (Nat.zero_le _)
        simpa [armVerts] using this.symm
      rw [hv_eq, List.take_take]
      have hklen' : k' ≤ 1 + ((ps.take q).map List.length).sum := by
        rw [arm_bad_armVerts_length] at hklen; exact hklen
      rw [min_eq_left hklen']
      exact hGprev.1 k' hk1 (by omega)
  -- Prove `ArmGood G pass R (armEnd i ps₁) [Γ_pre]` from `hGprev`
  have hgood_cur : ArmGood G pass R (armEnd i ps₁) [Γ_pre] :=
    arm_bad_armGood_singleton (hGprev.2 q hq a (by omega) (by omega))
  -- Split on whether `redStep (redPath (armVerts i ps_pre)) w` is regular
  refine ⟨q, hq, a, ha, ?_⟩
  by_cases hred : ArmRegular G pass R (redStep (redPath (armVerts i ps_pre)) w)
  · right
    have hpw : pass w := hred.2.1 w (arm_bad_mem_redStep _ w)
    refine ⟨hgood_ps1, hgood_cur, hpw, ?_⟩
    intro hpiece_ok
    apply ht_bad
    refine ⟨?_, ?_⟩
    · intro k' hk1 hk2
      rcases Nat.lt_or_eq_of_le hk2 with hlt | rfl
      · exact hGprev.1 k' hk1 (by omega)
      · have hsucc := arm_bad_armVerts_take_succ i ps hq ha
        rw [show 1 + ((ps.take q).map List.length).sum + a + 1 = t + 1 by omega] at hsucc
        rw [hsucc, arm_bad_redPath_append_singleton (by simp [armVerts])]
        exact hred
    · intro q' hq' u' hu' hle
      rcases Nat.lt_or_eq_of_le hle with hlt | heq
      · exact hGprev.2 q' hq' u' hu' (by omega)
      · rcases lt_trichotomy q' q with hltq | rfl | hgtq
        · have := arm_bad_sum_take_succ_le ps hq' hltq; omega
        · have hu_eq : u' = a + 1 := by omega
          rw [hu_eq]; exact hpiece_ok
        · have hge := arm_bad_sum_take_succ_le ps hq hgtq
          have hu0 : u' = 0 := by omega
          have hs_eq : ((ps.take q').map List.length).sum = t := by omega
          subst hu0
          have hv_eq : armVerts i (ps.take q') = (armVerts i ps).take (t + 1) := by
            have h1 := arm_bad_armVerts_take_split i ps hq' (a := 0) (Nat.zero_le _)
            simp only [add_zero, List.take_zero, armVerts, List.flatMap_append,
              List.flatMap_singleton, List.map_nil, List.append_nil] at h1
            rw [hs_eq, show 1 + t = t + 1 by omega] at h1
            exact h1.symm
          have hsucc := arm_bad_armVerts_take_succ i ps hq ha
          rw [show 1 + ((ps.take q).map List.length).sum + a + 1 = t + 1 by omega] at hsucc
          have hend : armEnd i (ps.take q') = w := by
            rw [← arm_bad_armVerts_getLast i (ps.take q')]
            have hgl : (armVerts i (ps.take q')).getLast? = some w := by
              rw [hv_eq, hsucc, List.getLast?_append_of_ne_nil _ (by simp)]
              rfl
            rw [List.getLast?_eq_some_getLast (by simp [armVerts])] at hgl
            exact Option.some.inj hgl
          rw [hend]
          simpa using arm_bad_armRegular_singleton.2 hpw
  · left
    exact ⟨hgood_pre, hred⟩

/-! ## §6. Case 0, Case 1, Case 2 bounds and `arm_bad_proof` -/

/-- `ShapeOK` passes to prefixes `σ.take q` with horizon `σ[q].1`. -/
private lemma arm_bad_shapeOK_take {k : ℕ} {σ : List (ℕ × ℕ)} (hσ : ShapeOK k σ)
    {q : ℕ} (hq : q < σ.length) : ShapeOK (σ[q]'hq).1 (σ.take q) := by
  refine ⟨?_, (hσ.2.sublist ((List.take_sublist q σ).map Prod.fst))⟩
  intro p hp
  obtain ⟨r, hr_lt, hr_eq⟩ := List.getElem_of_mem hp
  have hr_q : r < q := by simp only [List.length_take] at hr_lt; omega
  have hr_len : r < σ.length := by omega
  have hp_eq : p = σ[r]'hr_len := by
    rw [← hr_eq]; exact List.getElem_take
  rw [hp_eq]
  have hpw := List.pairwise_iff_getElem.1 hσ.2 r q (by simp; omega) (by simp; omega) hr_q
  simpa using hpw

/-- Prefix of `rdnLCh r σ` agrees with `rdnLCh (recPre r k_q) (σ.take q)` when `k_q = σ[q].1`. -/
private lemma arm_bad_rdnLCh_take_eq {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset V} {b : V → ℝ} {δ : ℝ} {j k : ℕ}
    {σ : List (ℕ × ℕ)} (hσ : ShapeOK k σ) {r : List (Finset V)} (hr : r.length = k)
    {q : ℕ} (hq : q < σ.length) :
    (rdnLCh G T b δ j r σ).take q =
      rdnLCh G T b δ j (recPre r (σ[q]'hq).1) (σ.take q) := by
  have hk_lt : (σ[q]'hq).1 < k := hσ.1 (σ[q]'hq) (List.getElem_mem hq)
  unfold rdnLCh
  rw [← List.map_take]
  refine List.map_congr_left fun p hp => ?_
  have hp_lt : p.1 < (σ[q]'hq).1 := (arm_bad_shapeOK_take hσ hq).1 p hp
  congr 1
  unfold rdnLKap recPre
  have hlen : (r.drop (r.length - (σ[q]'hq).1)).length = (σ[q]'hq).1 := by
    rw [List.length_drop, hr]; omega
  change rdKappa G T b δ j (rdOrd G) (r.drop (r.length - p.1)) =
    rdKappa G T b δ j (rdOrd G) ((r.drop (r.length - (σ[q]'hq).1)).drop ((r.drop (r.length - (σ[q]'hq).1)).length - p.1))
  congr 1
  rw [List.drop_drop, hlen, hr]
  congr 1; omega

/-- Chain prefix equality for `armChain σ r m` cut inside piece `q ≤ σ.length` at length `a`. -/
private lemma arm_bad_armChain_take_append {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset V} {b : V → ℝ} {δ : ℝ} {j k : ℕ}
    {σ : List (ℕ × ℕ)} (hσ : ShapeOK k σ) {m : ℕ} {r : List (Finset V)} (hr : r.length = k)
    {q : ℕ} (hq : q < σ.length + 1) (a : ℕ) :
    let L := armChain G T b δ j σ r m
    let σ_pre := if q < σ.length then σ.take q else σ
    let k_q := if h : q < σ.length then (σ[q]'h).1 else k
    L.take q ++ [((L[q]'(by simp [L, armChain, rdnLCh]; omega)).1, a)] =
      armChain G T b δ j σ_pre (recPre r k_q) a := by
  intro L σ_pre k_q
  by_cases hqlt : q < σ.length
  · have htake : L.take q = (rdnLCh G T b δ j r σ).take q := by
      dsimp only [L]; unfold armChain
      rw [List.take_append_of_le_length (by simp [rdnLCh]; omega)]
    have hget : (L[q]'(by simp [L, armChain, rdnLCh]; omega)).1 =
        rdKappa G T b δ j (rdOrd G) (recPre r (σ[q]'hqlt).1) := by
      simp only [L, armChain, List.getElem_append_left (by simp [rdnLCh]; omega : q < (rdnLCh G T b δ j r σ).length)]
      simp only [rdnLCh, List.getElem_map, rdnLKap, recPre]
    simp only [σ_pre, k_q, if_pos hqlt, dif_pos hqlt, htake, hget, armChain]
    rw [arm_bad_rdnLCh_take_eq hσ hr hqlt]
  · have hqeq : q = σ.length := by omega
    subst hqeq
    have htake : L.take σ.length = rdnLCh G T b δ j r σ := by
      dsimp only [L]; unfold armChain
      rw [List.take_left' (by simp [rdnLCh] : (rdnLCh G T b δ j r σ).length = σ.length)]
    have hget : (L[σ.length]'(by simp [L, armChain, rdnLCh])).1 = rdKappa G T b δ j (rdOrd G) r := by
      simp only [L, armChain, List.getElem_append_right (by simp [rdnLCh] : (rdnLCh G T b δ j r σ).length ≤ σ.length)]
      simp [rdnLCh]
    have hrec : recPre r k = r := by unfold recPre; rw [hr, Nat.sub_self, List.drop_zero]
    simp only [σ_pre, k_q, if_neg hqlt, dif_neg hqlt, htake, hget, hrec, armChain]

/-- For `1 ≤ q ≤ σ.length`, `(armChain σ r m).take q = armChain (σ.take (q-1)) (recPre r k_{q-1}) l_{q-1}`. -/
private lemma arm_bad_armChain_take_pred {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset V} {b : V → ℝ} {δ : ℝ} {j k : ℕ}
    {σ : List (ℕ × ℕ)} (hσ : ShapeOK k σ) {m : ℕ} {r : List (Finset V)} (hr : r.length = k)
    {q : ℕ} (hq1 : 1 ≤ q) (hq2 : q ≤ σ.length) :
    have hqm : q - 1 < σ.length := by omega
    (armChain G T b δ j σ r m).take q =
      armChain G T b δ j (σ.take (q - 1)) (recPre r (σ[q - 1]'hqm).1) (σ[q - 1]'hqm).2 := by
  intro hqm
  have h1 := arm_bad_armChain_take_append (G := G) (T := T) (b := b) (δ := δ) (j := j) (m := m)
    hσ hr (q := q - 1) (by omega) (σ[q - 1]'hqm).2
  dsimp only at h1
  simp only [if_pos hqm, dif_pos hqm] at h1
  rw [← h1]
  have hlen : q - 1 < (armChain G T b δ j σ r m).length := by simp [armChain, rdnLCh]; omega
  conv_lhs => rw [show q = (q - 1) + 1 by omega]
  rw [List.take_succ_eq_append_getElem hlen]
  congr 2
  have hget : (armChain G T b δ j σ r m)[q - 1]'hlen =
      (rdnLKap G T b δ j r (σ[q - 1]'hqm).1, (σ[q - 1]'hqm).2) := by
    simp only [armChain, List.getElem_append_left (by simp [rdnLCh]; omega : q - 1 < (rdnLCh G T b δ j r σ).length)]
    simp [rdnLCh]
  rw [hget]

/-- `armLen` bound for any prefix cut `q ≤ σ.length`, `a < l_q`. -/
private lemma arm_bad_armLen_cut_le (σ : List (ℕ × ℕ)) (m q a : ℕ)
    (hq : q < σ.length + 1) (ha : a < if h : q < σ.length then (σ[q]'h).2 else m) :
    armLen (if q < σ.length then σ.take q else σ) a ≤ armLen σ m := by
  unfold armLen
  by_cases hqlt : q < σ.length
  · simp only [if_pos hqlt, dif_pos hqlt] at ha ⊢
    have hsum : ((σ.take q).map Prod.snd).sum + (σ[q]'hqlt).2 ≤ (σ.map Prod.snd).sum := by
      have h1 : ((σ.take (q + 1)).map Prod.snd).sum =
          ((σ.take q).map Prod.snd).sum + (σ[q]'hqlt).2 := by
        rw [List.take_succ_eq_append_getElem hqlt, List.map_append, List.sum_append]; simp
      rw [← h1]
      conv_rhs => rw [← List.take_append_drop (q + 1) σ]
      rw [List.map_append, List.sum_append]; omega
    have hlen : (σ.take q).length ≤ σ.length := by simp
    omega
  · simp only [if_neg hqlt, dif_neg hqlt] at ha ⊢
    omega

/-- `armLen (σ.take (q - 1)) l_{q-1} ≤ armLen σ m` for `1 ≤ q ≤ σ.length`. -/
private lemma arm_bad_armLen_pred_le (σ : List (ℕ × ℕ)) (m : ℕ) {q : ℕ}
    (hq1 : 1 ≤ q) (hq2 : q ≤ σ.length) :
    armLen (σ.take (q - 1)) (σ[q - 1]'(by omega)).2 ≤ armLen σ m := by
  unfold armLen
  have hqm : q - 1 < σ.length := by omega
  have hsum : ((σ.take (q - 1)).map Prod.snd).sum + (σ[q - 1]'hqm).2 ≤ (σ.map Prod.snd).sum := by
    have h1 : ((σ.take q).map Prod.snd).sum =
        ((σ.take (q - 1)).map Prod.snd).sum + (σ[q - 1]'hqm).2 := by
      conv_lhs => rw [show q = (q - 1) + 1 by omega]
      rw [List.take_succ_eq_append_getElem hqm, List.map_append, List.sum_append]; simp
    rw [← h1]
    conv_rhs => rw [← List.take_append_drop q σ]
    rw [List.map_append, List.sum_append]; omega
  have hlen : (σ.take (q - 1)).length ≤ σ.length := by simp
  omega

/-- All pieces of `armChain σ r m` have vertex sets inside `T` and slot order `rdOrd G`. -/
private lemma arm_bad_armChain_sub_ord {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset V} {b : V → ℝ} {δ : ℝ} {j : ℕ}
    (σ : List (ℕ × ℕ)) (r : List (Finset V)) (m : ℕ) :
    ∀ p ∈ armChain G T b δ j σ r m, p.1.T ⊆ T ∧ SCGen.IsSlotOrder G p.1.ord := by
  intro p hp
  simp only [armChain, List.mem_append, List.mem_singleton] at hp
  rcases hp with h | rfl
  · unfold rdnLCh at h
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 h
    exact ⟨rdn_lls_kappa_sub _, rdOrd_isSlotOrder G⟩
  · exact ⟨rdn_lls_kappa_sub _, rdOrd_isSlotOrder G⟩

/-- All pieces of `armChain σ r m` are `RdnLGood`. -/
private lemma arm_bad_armChain_good {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset V} {b : V → ℝ}
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) {δ : ℝ} (hδ0 : 0 ≤ δ) (j : ℕ)
    (σ : List (ℕ × ℕ)) (r : List (Finset V)) (m : ℕ) :
    ∀ p ∈ armChain G T b δ j σ r m, RdnLGood G d p.1 := by
  intro p hp
  simp only [armChain, List.mem_append, List.mem_singleton] at hp
  rcases hp with h | rfl
  · exact rdn_lls_ch_good hb hδ0 r σ p h
  · exact rdn_lls_kappa_good hb hδ0 r

/-- Commuting a `Finset` sum with a `List.map` sum. -/
private lemma arm_bad_finset_sum_list_map {α ι : Type*} (s : Finset ι) (L : List α)
    (f : ι → α → ℝ) :
    ∑ x ∈ s, (L.map (fun a => f x a)).sum = (L.map (fun a => ∑ x ∈ s, f x a)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.sum_cons, Finset.sum_add_distrib, ih]

/-- Adding two `List.map` sums. -/
private lemma arm_bad_list_map_add {α : Type*} (L : List α) (f g : α → ℝ) :
    (L.map f).sum + (L.map g).sum = (L.map fun a => f a + g a).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons]; linarith

/-- Pulling a nonnegative scalar into a `List.map` sum. -/
private lemma arm_bad_mul_list_map {α : Type*} (c : ℝ) (L : List α) (f : α → ℝ) :
    c * (L.map f).sum = (L.map fun a => c * f a).sum :=
  (List.sum_map_mul_left L f c).symm

/-- Rewrite a filtered list sum to a mapped `if`-sum with any `Decidable` instance. -/
private lemma arm_bad_sum_filter_any {α : Type*} (L : List α) (P : α → Prop)
    (inst₁ inst₂ : DecidablePred P) (g : α → ℝ) :
    ((L.filter (fun a => @decide (P a) (inst₁ a))).map g).sum =
      (L.map (fun a => @ite _ (P a) (inst₂ a) (g a) 0)).sum := by
  rw [@intW_sq_le_sum_filter α L P inst₁ g]
  refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
  by_cases h : P a <;> simp [h]

/-- Rewrite `armSumK` as a mapped `if`-sum regardless of `Decidable` instance. -/
private lemma arm_bad_armSumK_eq {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (P : List (List (Finset V × V)) → Prop) [DecidablePred P]
    (L : List (DescCfg V × ℕ)) (x z : V) :
    armSumK G d P L x z =
      ((armPaths L x z).map fun ps => if P ps then armWt G d L ps else 0).sum := by
  unfold armSumK
  exact arm_bad_sum_filter_any _ _ _ _ _

/-- Rewrite `armSumB` as a mapped `if`-sum regardless of `Decidable` instance. -/
private lemma arm_bad_armSumB_eq {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (pass : V → Prop) (R : ℕ) (L : List (DescCfg V × ℕ)) (x z : V)
    [DecidablePred fun ps => ¬ ArmGood G pass R x ps] :
    armSumB G d pass R L x z =
      ((armPaths L x z).map fun ps => if ¬ ArmGood G pass R x ps then armWt G d L ps else 0).sum := by
  unfold armSumB
  exact arm_bad_sum_filter_any (armPaths L x z) (fun ps => ¬ ArmGood G pass R x ps)
    (fun ps => @instDecidableNot _ (Classical.propDecidable _)) (fun _ => inferInstance)
    (armWt G d L)

/-- Rewriting a single-piece `armPaths` sum as an `opaths` sum. -/
private lemma arm_bad_armPaths_singleton_sum {V : Type} [Fintype V] [DecidableEq V]
    (κ : DescCfg V) (l : ℕ) (x y : V) (F : List (List (Finset V × V)) → ℝ) :
    ((armPaths [(κ, l)] x y).map F).sum =
      if x ∈ κ.T then
        (((SCGen.opaths κ.ord κ.T x y).filter (fun Γ => Γ.length = l)).map fun Γ => F [Γ]).sum
      else 0 := by
  simp only [armPaths]
  split_ifs with hx
  · rw [rdn_term_sum_flatMap, Finset.sum_map_toList]
    have hterm : ∀ u : V,
        ((((SCGen.opaths κ.ord κ.T x u).filter (fun Γ => Γ.length = l)).flatMap
            (fun Γ => (if u = y then [[]] else []).map (fun ps => Γ :: ps))).map F).sum =
          if u = y then
            (((SCGen.opaths κ.ord κ.T x u).filter (fun Γ => Γ.length = l)).map fun Γ => F [Γ]).sum
          else 0 := fun u => by
      by_cases huy : u = y
      · subst huy
        rw [if_pos rfl, rdn_term_sum_flatMap]
        simp only [↓reduceIte, List.map_singleton, List.sum_singleton]
      · rw [if_neg huy, rdn_term_sum_flatMap]
        simp only [if_neg huy, List.map_nil, List.sum_nil]
        exact List.sum_eq_zero fun v hv => by
          obtain ⟨_, -, rfl⟩ := List.mem_map.1 hv; rfl
    simp_rw [hterm]
    simp
  · simp

/-- Uniform row-sum bound on `(armChain σ r m).drop (q + 1)`. -/
private lemma arm_bad_after_rowsum {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) {T : Finset V} {b : V → ℝ}
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {cI CI : ℝ} (hcI : 0 < cI) (hCI : 0 ≤ CI)
    (hI : ∀ (κ : DescCfg V) (x : V), κ.Valid G d x → ∀ (l : ℕ) (f : V → ℝ),
      (∑ z, intRow G d κ x l z * f z) ^ 2 ≤
        CI * Real.exp (-(cI * min κ.τ 1 * l)) * ∑ z, Walks.greenLen G d l x z * f z ^ 2)
    {j k : ℕ} (hk : k ≤ j + 1) (σ : List (ℕ × ℕ)) (m : ℕ)
    {r : List (Finset V)} (hr : r.length = k) {q : ℕ} (hq : q < σ.length + 1) (y : V) :
    let C_I' := max 1 (Real.sqrt (2 * CI))
    ∑ z, rdChainK G d ((armChain G T b δ j σ r m).drop (q + 1)) y z ≤
      if q < σ.length then
        C_I' ^ (σ.length - q) * Real.exp (-(cI / 2 * SCClock.gridT (epsJ δ (j + 1)) k * m))
      else 1 := by
  intro C_I'
  have hC1 : 1 ≤ C_I' := le_max_left _ _
  have hCIr : Real.sqrt (2 * CI) ≤ C_I' := le_max_right _ _
  have htk_le : SCClock.gridT (epsJ δ (j + 1)) k ≤ 1 := (rd_gridT_le hδ0 j k hk).trans hδ1
  have hκ_good : RdnLGood G d (rdKappa G T b δ j (rdOrd G) r) := rdn_lls_kappa_good hb hδ0 r
  have hch_good : ∀ p ∈ rdnLCh G T b δ j r σ, RdnLGood G d p.1 := rdn_lls_ch_good hb hδ0 r σ
  by_cases hqlt : q < σ.length
  · rw [if_pos hqlt]
    have hdrop : (armChain G T b δ j σ r m).drop (q + 1) =
        (rdnLCh G T b δ j r σ).drop (q + 1) ++ [(rdKappa G T b δ j (rdOrd G) r, m)] := by
      unfold armChain
      rw [List.drop_append_of_le_length (by simp [rdnLCh]; omega)]
    rw [hdrop]
    have hbd := arm_bad_chain_append_rowsum
      (R := C_I') (R_last := C_I' * Real.exp (-(cI / 2 * SCClock.gridT (epsJ δ (j + 1)) k * m)))
      (by linarith) (by positivity)
      ((rdnLCh G T b δ j r σ).drop (q + 1)) (rdKappa G T b δ j (rdOrd G) r, m)
      (fun p hp => hch_good p (List.mem_of_mem_drop hp)) hκ_good
      (fun p hp u => (rdn_lls_piece_rowsum hd hdeg hcI hCI hI
        (hch_good p (List.mem_of_mem_drop hp)) p.2 u).trans hCIr)
      (fun u => by
        have h1 := arm_bad_piece_rowsum_exp hd hdeg hCI hI hκ_good m u
        have hτ : (rdKappa G T b δ j (rdOrd G) r).τ = SCClock.gridT (epsJ δ (j + 1)) k := by
          simp [rdKappa, rdM, hr]
        rw [hτ, min_eq_left htk_le] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right hCIr (Real.exp_pos _).le)) y
    have hdl : ((rdnLCh G T b δ j r σ).drop (q + 1)).length + 1 = σ.length - q := by
      simp [rdnLCh]; omega
    calc ∑ z, rdChainK G d _ y z
        ≤ C_I' ^ ((rdnLCh G T b δ j r σ).drop (q + 1)).length *
            (C_I' * Real.exp (-(cI / 2 * SCClock.gridT (epsJ δ (j + 1)) k * m))) := hbd
      _ = C_I' ^ (((rdnLCh G T b δ j r σ).drop (q + 1)).length + 1) *
            Real.exp (-(cI / 2 * SCClock.gridT (epsJ δ (j + 1)) k * m)) := by rw [pow_succ]; ring
      _ = C_I' ^ (σ.length - q) *
            Real.exp (-(cI / 2 * SCClock.gridT (epsJ δ (j + 1)) k * m)) := by rw [hdl]
  · rw [if_neg hqlt]
    have hdrop : (armChain G T b δ j σ r m).drop (q + 1) = [] :=
      List.drop_of_length_le (by simp [armChain, rdnLCh]; omega)
    rw [hdrop]
    simp [rdChainK, Matrix.one_apply]

/-- Product of `B_suf` and `B_after` is at most `C_I'^{k+1} exp(-(cI/2 * t_k * m_dec))`. -/
private lemma arm_bad_suf_mul_after_le {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {T : Finset V} {b : V → ℝ}
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {cI CI : ℝ} (hcI : 0 < cI) (hCI : 0 ≤ CI)
    {j k : ℕ} (hk : k ≤ j + 1) (σ : List (ℕ × ℕ)) (m : ℕ)
    {r : List (Finset V)} (hr : r.length = k) {q : ℕ} (hq : q < σ.length + 1) (a : ℕ) :
    let L := armChain G T b δ j σ r m
    let p_q := L[q]'(by simp [L, armChain, rdnLCh]; omega)
    let C_I' := max 1 (Real.sqrt (2 * CI))
    let B_suf := Real.sqrt (2 * CI) * Real.exp (-(cI / 2 * min p_q.1.τ 1 * (p_q.2 - 1 - a : ℕ)))
    let B_after := if q < σ.length then
      C_I' ^ (σ.length - q) * Real.exp (-(cI / 2 * SCClock.gridT (epsJ δ (j + 1)) k * m)) else 1
    let m_dec := if q < σ.length then m else m - 1 - a
    B_suf * B_after ≤
      C_I' ^ (σ.length + 1) * Real.exp (-(cI / 2 * SCClock.gridT (epsJ δ (j + 1)) k * m_dec)) := by
  intro L p_q C_I' B_suf B_after m_dec
  have hC1 : 1 ≤ C_I' := le_max_left _ _
  have hCIr : Real.sqrt (2 * CI) ≤ C_I' := le_max_right _ _
  have htk_le : SCClock.gridT (epsJ δ (j + 1)) k ≤ 1 := (rd_gridT_le hδ0 j k hk).trans hδ1
  have hpq_good : RdnLGood G d p_q.1 := arm_bad_armChain_good hb hδ0 j σ r m p_q (List.getElem_mem _)
  by_cases hqlt : q < σ.length
  · simp only [B_after, m_dec, if_pos hqlt]
    have hexp1 : Real.exp (-(cI / 2 * min p_q.1.τ 1 * (p_q.2 - 1 - a : ℕ))) ≤ 1 :=
      rdn_lls_exp_le_one (by linarith) hpq_good.2.1 _ (Nat.cast_nonneg _)
    have hsuf_le : B_suf ≤ C_I' := by
      calc B_suf ≤ Real.sqrt (2 * CI) * 1 := mul_le_mul_of_nonneg_left hexp1 (Real.sqrt_nonneg _)
        _ ≤ C_I' := by rw [mul_one]; exact hCIr
    have hpow : C_I' * C_I' ^ (σ.length - q) ≤ C_I' ^ (σ.length + 1) := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ hC1 (by omega)
    calc B_suf * (C_I' ^ (σ.length - q) *
            Real.exp (-(cI / 2 * SCClock.gridT (epsJ δ (j + 1)) k * m)))
        ≤ C_I' * (C_I' ^ (σ.length - q) *
            Real.exp (-(cI / 2 * SCClock.gridT (epsJ δ (j + 1)) k * m))) :=
          mul_le_mul_of_nonneg_right hsuf_le (by positivity)
      _ = (C_I' * C_I' ^ (σ.length - q)) *
            Real.exp (-(cI / 2 * SCClock.gridT (epsJ δ (j + 1)) k * m)) := by ring
      _ ≤ C_I' ^ (σ.length + 1) *
            Real.exp (-(cI / 2 * SCClock.gridT (epsJ δ (j + 1)) k * m)) :=
          mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
  · simp only [B_after, m_dec, if_neg hqlt, mul_one]
    have hqeq : q = σ.length := by omega
    have hpq_eq : p_q = (rdKappa G T b δ j (rdOrd G) r, m) := by
      simp only [p_q, L, armChain, hqeq, List.getElem_append_right
        (by simp [rdnLCh] : (rdnLCh G T b δ j r σ).length ≤ σ.length)]
      simp [rdnLCh]
    have hτeq : p_q.1.τ = SCClock.gridT (epsJ δ (j + 1)) k := by
      rw [hpq_eq]; simp [rdKappa, rdM, hr]
    have h2eq : p_q.2 = m := by rw [hpq_eq]
    have hpow : Real.sqrt (2 * CI) ≤ C_I' ^ (σ.length + 1) :=
      hCIr.trans (by calc C_I' = C_I' ^ 1 := (pow_one _).symm
        _ ≤ C_I' ^ (σ.length + 1) := pow_le_pow_right₀ hC1 (by omega))
    simp only [B_suf, hτeq, h2eq, min_eq_left htk_le]
    exact mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le

section case12
open Classical

/-- Piece length of piece `q` in `armChain σ r m`. -/
private def arm_bad_lOf (σ : List (ℕ × ℕ)) (m q : ℕ) : ℕ :=
  if h : q < σ.length then (σ[q]'h).2 else m

/-- Sum of `arm_bad_lOf σ m q` over `q < σ.length` equals `(σ.map Prod.snd).sum`. -/
private lemma arm_bad_sum_lOf_pref (σ : List (ℕ × ℕ)) (m : ℕ) :
    ∑ q ∈ range σ.length, arm_bad_lOf σ m q = (σ.map Prod.snd).sum := by
  induction σ with
  | nil => simp
  | cons p σ' ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    have h0 : arm_bad_lOf (p :: σ') m 0 = p.2 := by simp [arm_bad_lOf]
    have hs : ∀ q ∈ range σ'.length, arm_bad_lOf (p :: σ') m (q + 1) = arm_bad_lOf σ' m q := by
      intro q hq
      have hql : q < σ'.length := mem_range.1 hq
      simp [arm_bad_lOf, hql]
    rw [h0, sum_congr rfl hs, ih, List.map_cons, List.sum_cons]
    omega

/-- The `q`-th entry of `armChain σ r m` has length `arm_bad_lOf σ m q`. -/
private lemma arm_bad_armChain_getElem_snd {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset V} {b : V → ℝ} {δ : ℝ} {j : ℕ}
    (σ : List (ℕ × ℕ)) (m : ℕ) (r : List (Finset V)) {q : ℕ} (hq : q < σ.length + 1) :
    ((armChain G T b δ j σ r m)[q]'(by simp [armChain, rdnLCh]; omega)).2 = arm_bad_lOf σ m q := by
  by_cases hqlt : q < σ.length
  · unfold arm_bad_lOf armChain
    rw [dif_pos hqlt, List.getElem_append_left (by simp [rdnLCh]; omega)]
    simp [rdnLCh]
  · have hqeq : q = σ.length := by omega
    subst hqeq
    unfold arm_bad_lOf armChain
    rw [dif_neg hqlt, List.getElem_append_right (by simp [rdnLCh])]
    simp [rdnLCh]

/-- The `q`-th entry of `armChain σ r m` has config `rdKappa (recPre r k_q)`. -/
private lemma arm_bad_armChain_getElem_fst {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset V} {b : V → ℝ} {δ : ℝ} {j k : ℕ}
    (σ : List (ℕ × ℕ)) (m : ℕ) {r : List (Finset V)} (hr : r.length = k)
    {q : ℕ} (hq : q < σ.length + 1) :
    ((armChain G T b δ j σ r m)[q]'(by simp [armChain, rdnLCh]; omega)).1 =
      rdKappa G T b δ j (rdOrd G) (recPre r (if h : q < σ.length then (σ[q]'h).1 else k)) := by
  by_cases hqlt : q < σ.length
  · unfold armChain
    rw [dif_pos hqlt, List.getElem_append_left (by simp [rdnLCh]; omega)]
    simp [rdnLCh, rdnLKap, recPre]
  · have hqeq : q = σ.length := by omega
    have hrec : recPre r k = r := by unfold recPre; rw [hr, Nat.sub_self, List.drop_zero]
    rw [dif_neg hqlt, hrec]
    subst hqeq
    unfold armChain
    rw [List.getElem_append_right (by simp [rdnLCh])]
    simp [rdnLCh]

/-- Case-1 first-violation predicate at piece `q`, step `a` (reduced path fails). -/
private def arm_bad_pred1 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (pass : V → Prop) (R : ℕ) (i : V) (q a : ℕ) (ps : List (List (Finset V × V))) : Prop :=
  ∃ (hq : q < ps.length) (ha : a < (ps[q]'hq).length),
    let ps_pre := ps.take q ++ [(ps[q]'hq).take a]
    ArmGood G pass R i ps_pre ∧
      ¬ ArmRegular G pass R (redStep (redPath (armVerts i ps_pre)) (((ps[q]'hq)[a]'ha).2))

/-- Case-2 first-violation predicate at piece `q`, step `a` (current piece fails). -/
private def arm_bad_pred2 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (pass : V → Prop) (R : ℕ) (i : V) (q a : ℕ) (ps : List (List (Finset V × V))) : Prop :=
  ∃ (hq : q < ps.length) (ha : a < (ps[q]'hq).length),
    let ps₁ := ps.take q
    let Γ_pre := (ps[q]'hq).take a
    let w := ((ps[q]'hq)[a]'ha).2
    ArmGood G pass R i ps₁ ∧ ArmGood G pass R (armEnd i ps₁) [Γ_pre] ∧ pass w ∧
      ¬ ArmRegular G pass R (armEnd i ps₁ :: ((ps[q]'hq).take (a + 1)).map Prod.snd)

/-- Case-1 row sum at `(r, q, a)`. -/
private noncomputable def arm_bad_T1 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (b : V → ℝ) (δ : ℝ) (d j : ℕ)
    (pass : V → Prop) (R : ℕ) (σ : List (ℕ × ℕ)) (m : ℕ) (i : V)
    (r : List (Finset V)) (q a : ℕ) : ℝ :=
  ∑ z, armSumK G d (arm_bad_pred1 G pass R i q a) (armChain G T b δ j σ r m) i z

/-- Case-2 row sum at `(r, q, a)`. -/
private noncomputable def arm_bad_T2 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (b : V → ℝ) (δ : ℝ) (d j : ℕ)
    (pass : V → Prop) (R : ℕ) (σ : List (ℕ × ℕ)) (m : ℕ) (i : V)
    (r : List (Finset V)) (q a : ℕ) : ℝ :=
  ∑ z, armSumK G d (arm_bad_pred2 G pass R i q a) (armChain G T b δ j σ r m) i z

/-- Pointwise decomposition of `∑ z, armSumB` into `∑ q, ∑ a, (T1 + T2)` when `pass i`. -/
private lemma arm_bad_decomp_r {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {T : Finset V} {b : V → ℝ}
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) {δ : ℝ} (hδ0 : 0 ≤ δ) (j : ℕ)
    (pass : V → Prop) (R : ℕ) (σ : List (ℕ × ℕ)) (m : ℕ) (i : V)
    (hpass_i : pass i) (r : List (Finset V)) :
    ∑ z, armSumB G d pass R (armChain G T b δ j σ r m) i z ≤
      ∑ q ∈ range (σ.length + 1), ∑ a ∈ range (arm_bad_lOf σ m q),
        (arm_bad_T1 G T b δ d j pass R σ m i r q a +
          arm_bad_T2 G T b δ d j pass R σ m i r q a) := by
  set L := armChain G T b δ j σ r m
  have hL_len : L.length = σ.length + 1 := by simp [L, armChain, rdnLCh]
  have hL_sub : ∀ p ∈ L, p.1.T ⊆ T ∧ SCGen.IsSlotOrder G p.1.ord :=
    arm_bad_armChain_sub_ord σ r m
  have hwt_nn : ∀ ps, 0 ≤ armWt G d L ps := fun ps =>
    armWt_nonneg G d L (fun p hp v => (arm_bad_armChain_good hb hδ0 j σ r m p hp).1 v |>.1) ps
  have hrhs_swap : ∑ q ∈ range (σ.length + 1), ∑ a ∈ range (arm_bad_lOf σ m q),
        (arm_bad_T1 G T b δ d j pass R σ m i r q a +
          arm_bad_T2 G T b δ d j pass R σ m i r q a) =
      ∑ z, ∑ q ∈ range (σ.length + 1), ∑ a ∈ range (arm_bad_lOf σ m q),
        (armSumK G d (arm_bad_pred1 G pass R i q a) L i z +
          armSumK G d (arm_bad_pred2 G pass R i q a) L i z) := by
    simp_rw [arm_bad_T1, arm_bad_T2, ← Finset.sum_add_distrib]
    have h1 : ∀ q ∈ range (σ.length + 1),
        ∑ a ∈ range (arm_bad_lOf σ m q), ∑ z,
          (armSumK G d (arm_bad_pred1 G pass R i q a) L i z +
            armSumK G d (arm_bad_pred2 G pass R i q a) L i z) =
        ∑ z, ∑ a ∈ range (arm_bad_lOf σ m q),
          (armSumK G d (arm_bad_pred1 G pass R i q a) L i z +
            armSumK G d (arm_bad_pred2 G pass R i q a) L i z) := fun _ _ => Finset.sum_comm
    rw [sum_congr rfl h1, Finset.sum_comm]
  rw [hrhs_swap]
  refine sum_le_sum fun z _ => ?_
  simp_rw [arm_bad_armSumB_eq, arm_bad_armSumK_eq, arm_bad_list_map_add, arm_bad_finset_sum_list_map]
  refine List.sum_le_sum fun ps hps => ?_
  have hps_props := arm_bad_armPaths_props T L hL_sub i z ps hps
  have hps_len : ps.length = σ.length + 1 := by
    have := congrArg List.length hps_props.1; simp [hL_len] at this; exact this
  have hps_getlen : ∀ (q : ℕ) (hq : q < ps.length), (ps[q]'hq).length = arm_bad_lOf σ m q :=
    fun q hq => by
      have h1 : (ps.map List.length)[q]'(by simp; exact hq) =
          (L.map Prod.snd)[q]'(by simp [hL_len]; omega) := by
        congr 1; exact hps_props.1
      simp only [List.getElem_map] at h1
      exact h1.trans (arm_bad_armChain_getElem_snd σ m r (by omega))
  by_cases hgood : ArmGood G pass R i ps
  · rw [if_neg (not_not.2 hgood)]
    refine sum_nonneg fun q _ => sum_nonneg fun a _ => add_nonneg ?_ ?_ <;>
      · split_ifs
        · exact hwt_nn ps
        · exact le_rfl
  · rw [if_pos hgood]
    obtain ⟨q, hq, a, ha, hcase⟩ := arm_bad_first_viol hpass_i hgood
    have hq_mem : q ∈ range (σ.length + 1) := mem_range.2 (by omega)
    have ha_mem : a ∈ range (arm_bad_lOf σ m q) :=
      mem_range.2 (by rw [← hps_getlen q hq]; exact ha)
    refine le_trans ?_ (single_le_sum (fun q' _ => sum_nonneg fun a' _ =>
      add_nonneg (by split_ifs <;> [exact hwt_nn ps; exact le_rfl])
        (by split_ifs <;> [exact hwt_nn ps; exact le_rfl])) hq_mem)
    refine le_trans ?_ (single_le_sum (fun a' _ =>
      add_nonneg (by split_ifs <;> [exact hwt_nn ps; exact le_rfl])
        (by split_ifs <;> [exact hwt_nn ps; exact le_rfl])) ha_mem)
    rcases hcase with h1 | h2
    · have hc1 : arm_bad_pred1 G pass R i q a ps := ⟨hq, ha, h1⟩
      rw [if_pos hc1]
      exact le_add_of_nonneg_right (by split_ifs <;> [exact hwt_nn ps; exact le_rfl])
    · have hc2 : arm_bad_pred2 G pass R i q a ps := ⟨hq, ha, h2⟩
      rw [if_pos hc2]
      exact le_add_of_nonneg_left (by split_ifs <;> [exact hwt_nn ps; exact le_rfl])

/-- Step 1 for `arm_bad_T1`: peel off the tail `L.drop (q + 1)` using `arm_bad_after_rowsum`. -/
private lemma arm_bad_T1_step1 {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd1 : 1 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) {T : Finset V} {b : V → ℝ}
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {cI CI : ℝ} (hcI : 0 < cI) (hCI : 0 ≤ CI)
    (hI : ∀ (κ : DescCfg V) (x : V), κ.Valid G d x → ∀ (l : ℕ) (f : V → ℝ),
      (∑ z, intRow G d κ x l z * f z) ^ 2 ≤
        CI * Real.exp (-(cI * min κ.τ 1 * l)) * ∑ z, Walks.greenLen G d l x z * f z ^ 2)
    {j k : ℕ} (hk : k ≤ j + 1) (pass : V → Prop) (R : ℕ) (σ : List (ℕ × ℕ)) (m : ℕ) (i : V)
    {r : List (Finset V)} (hlen_r : r.length = k)
    {q : ℕ} (hq : q < σ.length + 1) {a : ℕ} (ha : a < arm_bad_lOf σ m q) :
    let L := armChain G T b δ j σ r m
    let L_before := L.take q
    let p_q := L[q]'(by simp [L, armChain, rdnLCh]; omega)
    let C_I' := max 1 (Real.sqrt (2 * CI))
    let B_after := if q < σ.length then
      C_I' ^ (σ.length - q) * Real.exp (-(cI / 2 * SCClock.gridT (epsJ δ (j + 1)) k * m)) else 1
    arm_bad_T1 G T b δ d j pass R σ m i r q a ≤ B_after * ∑ x_q,
      ((armPaths L_before i x_q).map fun ps₁ =>
        armWt G d L_before ps₁ *
        (if x_q ∈ p_q.1.T then
          ∑ x_next, (((SCGen.opaths p_q.1.ord p_q.1.T x_q x_next).filter (fun Γ =>
            Γ.length = a + 1 + (p_q.2 - 1 - a) ∧
            if h : a < Γ.length then
              ArmGood G pass R i (ps₁ ++ [Γ.take a]) ∧
                ¬ ArmRegular G pass R (redStep (redPath (armVerts i (ps₁ ++ [Γ.take a]))) (Γ[a]'h).2)
            else False)).map (intW G d (bDisc p_q.1.b p_q.1.τ))).sum
        else 0)).sum := by
  intro L L_before p_q C_I' B_after
  have hqL : q < L.length := by simp [L, armChain, rdnLCh]; omega
  set L_after := L.drop (q + 1)
  have hL_split : L = L_before ++ p_q :: L_after := by
    have := (List.take_append_drop q L).symm
    rwa [List.drop_eq_getElem_cons hqL] at this
  have hLb_len : L_before.length = q := List.length_take_of_le (by omega)
  have hpq_len : p_q.2 = arm_bad_lOf σ m q := arm_bad_armChain_getElem_snd σ m r hq
  have hL_sub : ∀ p ∈ L, p.1.T ⊆ T ∧ SCGen.IsSlotOrder G p.1.ord :=
    arm_bad_armChain_sub_ord σ r m
  have hL_good : ∀ p ∈ L, RdnLGood G d p.1 := arm_bad_armChain_good hb hδ0 j σ r m
  have hpq_good : RdnLGood G d p_q.1 := hL_good p_q (List.getElem_mem hqL)
  have hLb_sub : ∀ p ∈ L_before, p.1.T ⊆ T ∧ SCGen.IsSlotOrder G p.1.ord :=
    fun p hp => hL_sub p (List.mem_of_mem_take hp)
  have hLb_wt_nn : ∀ ps₁, 0 ≤ armWt G d L_before ps₁ := fun ps₁ =>
    armWt_nonneg G d L_before (fun p hp v => (hL_good p (List.mem_of_mem_take hp)).1 v |>.1) ps₁
  unfold arm_bad_T1
  change ∑ z, armSumK G d (arm_bad_pred1 G pass R i q a) L i z ≤ _
  simp_rw [arm_bad_armSumK_eq]
  have h1 : ∀ z, ((armPaths L i z).map fun ps =>
      if arm_bad_pred1 G pass R i q a ps then armWt G d L ps else 0).sum =
    ∑ x_q, ((armPaths L_before i x_q).map fun ps₁ =>
      ((armPaths (p_q :: L_after) x_q z).map fun ps₂ =>
        if arm_bad_pred1 G pass R i q a (ps₁ ++ ps₂) then armWt G d L (ps₁ ++ ps₂) else 0).sum).sum :=
    fun z => by
      conv_lhs => arg 1; arg 2; rw [hL_split]
      exact arm_bad_armPaths_append_sum L_before (p_q :: L_after) i z _
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine sum_le_sum fun x_q _ => ?_
  rw [intW_sq_le_sum_comm, arm_bad_mul_list_map]
  refine List.sum_le_sum fun ps₁ hps₁ => ?_
  have hps1_len : ps₁.length = q := by
    have hpr := (arm_bad_armPaths_props T L_before hLb_sub i x_q ps₁ hps₁).1
    have := congrArg List.length hpr; simp [hLb_len] at this; exact this
  simp only [armPaths]
  by_cases hx_q : x_q ∈ p_q.1.T
  · simp_rw [if_pos hx_q]
    simp_rw [rdn_term_sum_flatMap, Finset.sum_map_toList]
    rw [Finset.sum_comm, ← mul_assoc, Finset.mul_sum]
    refine sum_le_sum fun x_next _ => ?_
    rw [intW_sq_le_sum_comm, arm_bad_mul_list_map, intW_sq_le_sum_filter, intW_sq_le_sum_filter]
    refine List.sum_le_sum fun Γ _ => ?_
    by_cases hΓlen : Γ.length = p_q.2
    · have haΓ : a < Γ.length := by omega
      have hΓlen' : Γ.length = a + 1 + (p_q.2 - 1 - a) := by omega
      rw [if_pos hΓlen]
      simp only [dif_pos haΓ]
      simp only [hΓlen', true_and]
      have hpred_eq : ∀ ps_after : List (List (Finset V × V)),
          arm_bad_pred1 G pass R i q a (ps₁ ++ Γ :: ps_after) ↔
          (ArmGood G pass R i (ps₁ ++ [Γ.take a]) ∧
            ¬ ArmRegular G pass R (redStep (redPath (armVerts i (ps₁ ++ [Γ.take a]))) (Γ[a]'haΓ).2)) :=
        fun ps_after => by
          unfold arm_bad_pred1
          have htk : (ps₁ ++ Γ :: ps_after).take q = ps₁ := List.take_left' hps1_len
          have hlt : q < (ps₁ ++ Γ :: ps_after).length := by simp [hps1_len]
          have hgt : (ps₁ ++ Γ :: ps_after)[q]'hlt = Γ := by
            rw [List.getElem_append_right (by omega)]; simp [hps1_len]
          constructor
          · rintro ⟨_, _, h1', h2'⟩; simpa only [htk, hgt] using And.intro h1' h2'
          · intro h'; exact ⟨hlt, by simpa only [hgt] using haΓ, by simpa only [htk, hgt] using h'⟩
      have hwt_eq : ∀ ps_after : List (List (Finset V × V)),
          armWt G d L (ps₁ ++ Γ :: ps_after) =
            armWt G d L_before ps₁ * (intW G d (bDisc p_q.1.b p_q.1.τ) Γ *
              armWt G d L_after ps_after) := fun ps_after => by
        rw [hL_split, arm_bad_armWt_append G d L_before (p_q :: L_after) ps₁ (Γ :: ps_after)
          (hps1_len.trans hLb_len.symm)]
        rfl
      by_cases hcond : ArmGood G pass R i (ps₁ ++ [Γ.take a]) ∧
          ¬ ArmRegular G pass R (redStep (redPath (armVerts i (ps₁ ++ [Γ.take a]))) (Γ[a]'haΓ).2)
      · rw [if_pos hcond]
        have hmap_eq : ∀ z, ((armPaths L_after x_next z).map fun ps_after =>
            if arm_bad_pred1 G pass R i q a (ps₁ ++ Γ :: ps_after)
            then armWt G d L (ps₁ ++ Γ :: ps_after) else 0).sum =
          armWt G d L_before ps₁ * intW G d (bDisc p_q.1.b p_q.1.τ) Γ *
            rdChainK G d L_after x_next z := fun z => by
          rw [sib_chainK_eq, arm_bad_mul_list_map]
          refine congrArg List.sum (List.map_congr_left fun ps_after _ => ?_)
          rw [if_pos ((hpred_eq ps_after).2 hcond), hwt_eq ps_after]; ring
        simp_rw [List.map_map, Function.comp_def, hmap_eq, ← Finset.mul_sum]
        have hrow := arm_bad_after_rowsum (T := T) hd1 hdeg hb hδ0 hδ1 hcI hCI hI hk σ m hlen_r hq x_next
        have hnn_fac : 0 ≤ armWt G d L_before ps₁ * intW G d (bDisc p_q.1.b p_q.1.τ) Γ :=
          mul_nonneg (hLb_wt_nn ps₁) (rd_intW_nonneg d (fun v =>
            mul_nonneg (hpq_good.1 v).1 (Real.exp_pos _).le) Γ)
        calc armWt G d L_before ps₁ * intW G d (bDisc p_q.1.b p_q.1.τ) Γ *
              ∑ z, rdChainK G d L_after x_next z
            ≤ armWt G d L_before ps₁ * intW G d (bDisc p_q.1.b p_q.1.τ) Γ * B_after :=
              mul_le_mul_of_nonneg_left hrow hnn_fac
          _ = _ := by ring
      · rw [if_neg hcond]
        have hzero : ∀ z, ((armPaths L_after x_next z).map fun ps_after =>
            if arm_bad_pred1 G pass R i q a (ps₁ ++ Γ :: ps_after)
            then armWt G d L (ps₁ ++ Γ :: ps_after) else 0).sum = 0 := fun z => by
          refine List.sum_eq_zero fun y hy => ?_
          obtain ⟨ps_after, -, rfl⟩ := List.mem_map.1 hy
          rw [if_neg (fun h => hcond ((hpred_eq ps_after).1 h))]
        simp_rw [List.map_map, Function.comp_def, hzero, Finset.sum_const_zero]
        exact le_rfl
    · have hΓlen_ne : ¬ Γ.length = a + 1 + (p_q.2 - 1 - a) := by omega
      simp only [if_neg hΓlen, hΓlen_ne, false_and, ↓reduceIte, le_refl]
  · simp [hx_q]

/-- Pointwise-in-`r` bound on `arm_bad_T1`: peel suffix, split piece `q` at `a`, partition by `ρ ∈ P1`. -/
private lemma arm_bad_T1_pointwise {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd1 : 1 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) {T : Finset V} {b : V → ℝ}
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {cI CI : ℝ} (hcI : 0 < cI) (hCI : 0 ≤ CI)
    (hI : ∀ (κ : DescCfg V) (x : V), κ.Valid G d x → ∀ (l : ℕ) (f : V → ℝ),
      (∑ z, intRow G d κ x l z * f z) ^ 2 ≤
        CI * Real.exp (-(cI * min κ.τ 1 * l)) * ∑ z, Walks.greenLen G d l x z * f z ^ 2)
    {j k : ℕ} (hk : k ≤ j + 1) {σ : List (ℕ × ℕ)} (hσ : ShapeOK k σ) (m : ℕ)
    (pass : V → Prop) (R S : ℕ) (i : V)
    {r : List (Finset V)} (hlen_r : r.length = k)
    {q : ℕ} (hq : q < σ.length + 1) {a : ℕ} (ha : a < arm_bad_lOf σ m q)
    (harmLen_pre : armLen (if q < σ.length then σ.take q else σ) a ≤ S) :
    let C_I' := max 1 (Real.sqrt (2 * CI))
    let t_k := SCClock.gridT (epsJ δ (j + 1)) k
    let σ_pre := if q < σ.length then σ.take q else σ
    let k_q := if h : q < σ.length then (σ[q]'h).1 else k
    let m_dec := if q < σ.length then m else m - 1 - a
    let P1 := (Walks.liveSet (restr G T) i).filter (fun ρ => ρ.length + 1 ≤ S ∧ ArmRegular G pass R ρ)
    let Q1 : List V → Finset V := fun ρ =>
      (univ : Finset V).filter (fun w =>
        (restr G T).Adj (ρ.headD i) w ∧ ¬ ArmRegular G pass R (redStep ρ w))
    arm_bad_T1 G T b δ d j pass R σ m i r q a ≤
      (d : ℝ) ^ 2 * (d : ℝ)⁻¹ * (C_I' ^ (σ.length + 1) * Real.exp (-(cI / 2 * t_k * m_dec))) *
        ∑ ρ ∈ P1, ∑ _w ∈ Q1 ρ,
          armSumK G d (fun ps_pre => ArmGood G pass R i ps_pre ∧ redPath (armVerts i ps_pre) = ρ)
            (armChain G T b δ j σ_pre (recPre r k_q) a) i (ρ.headD i) := by
  intro C_I' t_k σ_pre k_q m_dec P1 Q1
  set L := armChain G T b δ j σ r m
  have hqL : q < L.length := by simp [L, armChain, rdnLCh]; omega
  set L_before := L.take q
  set p_q := L[q]'hqL
  have hL_sub : ∀ p ∈ L, p.1.T ⊆ T ∧ SCGen.IsSlotOrder G p.1.ord :=
    arm_bad_armChain_sub_ord σ r m
  have hL_good : ∀ p ∈ L, RdnLGood G d p.1 := arm_bad_armChain_good hb hδ0 j σ r m
  have hpq_sub : p_q.1.T ⊆ T := (hL_sub p_q (List.getElem_mem hqL)).1
  have hpq_good : RdnLGood G d p_q.1 := hL_good p_q (List.getElem_mem hqL)
  have hLb_sub : ∀ p ∈ L_before, p.1.T ⊆ T ∧ SCGen.IsSlotOrder G p.1.ord :=
    fun p hp => hL_sub p (List.mem_of_mem_take hp)
  have hLb_wt_nn : ∀ ps₁, 0 ≤ armWt G d L_before ps₁ := fun ps₁ =>
    armWt_nonneg G d L_before (fun p hp v => (hL_good p (List.mem_of_mem_take hp)).1 v |>.1) ps₁
  set B_after := if q < σ.length then
    C_I' ^ (σ.length - q) * Real.exp (-(cI / 2 * t_k * m)) else 1
  have hBa_nn : 0 ≤ B_after := by unfold B_after; split_ifs <;> positivity
  set B_suf := Real.sqrt (2 * CI) * Real.exp (-(cI / 2 * min p_q.1.τ 1 * (p_q.2 - 1 - a : ℕ)))
  have hBs_nn : 0 ≤ B_suf := by positivity
  have hprod_le : B_suf * B_after ≤ C_I' ^ (σ.length + 1) * Real.exp (-(cI / 2 * t_k * m_dec)) :=
    arm_bad_suf_mul_after_le hb hδ0 hδ1 hcI hCI hk σ m hlen_r hq a
  have hT1_step1 := arm_bad_T1_step1 (T := T) hd1 hdeg hb hδ0 hδ1 hcI hCI hI hk pass R σ m i hlen_r hq ha
  -- Step 2: apply `arm_bad_opaths_split_sum` and reassemble `L_before ++ [(p_q.1, a)]`
  have hT1_step2 : arm_bad_T1 G T b δ d j pass R σ m i r q a ≤
      (d : ℝ) ^ 2 * (d : ℝ)⁻¹ * (B_suf * B_after) *
        ∑ y, ∑ w, if (restr G T).Adj y w then
          armSumK G d (fun ps_pre => ArmGood G pass R i ps_pre ∧
            ¬ ArmRegular G pass R (redStep (redPath (armVerts i ps_pre)) w))
            (L_before ++ [(p_q.1, a)]) i y
        else 0 := by
    refine hT1_step1.trans ?_
    have hinner : ∀ x_q, ((armPaths L_before i x_q).map fun ps₁ =>
        armWt G d L_before ps₁ *
        (if x_q ∈ p_q.1.T then
          ∑ x_next, (((SCGen.opaths p_q.1.ord p_q.1.T x_q x_next).filter (fun Γ =>
            Γ.length = a + 1 + (p_q.2 - 1 - a) ∧
            if h : a < Γ.length then
              ArmGood G pass R i (ps₁ ++ [Γ.take a]) ∧
                ¬ ArmRegular G pass R (redStep (redPath (armVerts i (ps₁ ++ [Γ.take a]))) (Γ[a]'h).2)
            else False)).map (intW G d (bDisc p_q.1.b p_q.1.τ))).sum
        else 0)).sum ≤
        (d : ℝ) ^ 2 * (d : ℝ)⁻¹ * B_suf *
          ((armPaths L_before i x_q).map fun ps₁ =>
            armWt G d L_before ps₁ *
            (if x_q ∈ p_q.1.T then
              ∑ y, ∑ w, if (restr G T).Adj y w then
                (((SCGen.opaths p_q.1.ord p_q.1.T x_q y).filter (fun Γ₁ =>
                  Γ₁.length = a ∧ ArmGood G pass R i (ps₁ ++ [Γ₁]) ∧
                    ¬ ArmRegular G pass R (redStep (redPath (armVerts i (ps₁ ++ [Γ₁]))) w))).map
                  (intW G d (bDisc p_q.1.b p_q.1.τ))).sum
              else 0
            else 0)).sum := fun x_q => by
      rw [arm_bad_mul_list_map]
      refine List.sum_le_sum fun ps₁ _ => ?_
      by_cases hx_q : x_q ∈ p_q.1.T
      · rw [if_pos hx_q, if_pos hx_q]
        have hsp := arm_bad_opaths_split_sum hd1 hdeg hCI hI hpq_sub hpq_good hx_q a
          (p_q.2 - 1 - a) (fun Γ₁ w => ArmGood G pass R i (ps₁ ++ [Γ₁]) ∧
            ¬ ArmRegular G pass R (redStep (redPath (armVerts i (ps₁ ++ [Γ₁]))) w))
        calc armWt G d L_before ps₁ * _
            ≤ armWt G d L_before ps₁ * ((d : ℝ) ^ 2 * (d : ℝ)⁻¹ * B_suf * _) :=
              mul_le_mul_of_nonneg_left hsp (hLb_wt_nn ps₁)
          _ = _ := by ring
      · simp [hx_q]
    have hreass : ∑ x_q, ((armPaths L_before i x_q).map fun ps₁ =>
          armWt G d L_before ps₁ *
          (if x_q ∈ p_q.1.T then
            ∑ y, ∑ w, if (restr G T).Adj y w then
              (((SCGen.opaths p_q.1.ord p_q.1.T x_q y).filter (fun Γ₁ =>
                Γ₁.length = a ∧ ArmGood G pass R i (ps₁ ++ [Γ₁]) ∧
                  ¬ ArmRegular G pass R (redStep (redPath (armVerts i (ps₁ ++ [Γ₁]))) w))).map
                (intW G d (bDisc p_q.1.b p_q.1.τ))).sum
            else 0
          else 0)).sum =
        ∑ y, ∑ w, if (restr G T).Adj y w then
          armSumK G d (fun ps_pre => ArmGood G pass R i ps_pre ∧
            ¬ ArmRegular G pass R (redStep (redPath (armVerts i ps_pre)) w))
            (L_before ++ [(p_q.1, a)]) i y
        else 0 := by
      have hpull : ∀ y w, (if (restr G T).Adj y w then
          armSumK G d (fun ps_pre => ArmGood G pass R i ps_pre ∧
            ¬ ArmRegular G pass R (redStep (redPath (armVerts i ps_pre)) w))
            (L_before ++ [(p_q.1, a)]) i y else 0) =
          ∑ x_q, ((armPaths L_before i x_q).map fun ps₁ =>
            armWt G d L_before ps₁ *
            (if x_q ∈ p_q.1.T then
              if (restr G T).Adj y w then
                (((SCGen.opaths p_q.1.ord p_q.1.T x_q y).filter (fun Γ₁ =>
                  Γ₁.length = a ∧ ArmGood G pass R i (ps₁ ++ [Γ₁]) ∧
                    ¬ ArmRegular G pass R (redStep (redPath (armVerts i (ps₁ ++ [Γ₁]))) w))).map
                  (intW G d (bDisc p_q.1.b p_q.1.τ))).sum
              else 0
            else 0)).sum := fun y w => by
        by_cases hadj : (restr G T).Adj y w
        · rw [if_pos hadj, arm_bad_armSumK_eq, arm_bad_armPaths_append_sum L_before [(p_q.1, a)] i y]
          refine sum_congr rfl fun x_q _ => congrArg List.sum (List.map_congr_left fun ps₁ hps₁ => ?_)
          have hps1_len : ps₁.length = L_before.length := by
            have := congrArg List.length (arm_bad_armPaths_props T L_before hLb_sub i x_q ps₁ hps₁).1
            simpa using this
          rw [arm_bad_armPaths_singleton_sum]
          by_cases hx_q : x_q ∈ p_q.1.T
          · rw [if_pos hx_q, if_pos hx_q, if_pos hadj, intW_sq_le_sum_filter,
              intW_sq_le_sum_filter, arm_bad_mul_list_map]
            refine congrArg List.sum (List.map_congr_left fun Γ₁ _ => ?_)
            by_cases hl1 : Γ₁.length = a
            · rw [if_pos hl1]
              by_cases hc1 : ArmGood G pass R i (ps₁ ++ [Γ₁]) ∧
                  ¬ ArmRegular G pass R (redStep (redPath (armVerts i (ps₁ ++ [Γ₁]))) w)
              · rw [if_pos hc1, if_pos ⟨hl1, hc1⟩,
                  arm_bad_armWt_append G d L_before [(p_q.1, a)] ps₁ [Γ₁] hps1_len]
                simp [armWt]
              · rw [if_neg hc1, if_neg (fun h => hc1 h.2), mul_zero]
            · rw [if_neg hl1, if_neg (fun h => hl1 h.1), mul_zero]
          · simp [hx_q]
        · rw [if_neg hadj]
          symm
          refine Finset.sum_eq_zero fun x_q _ => List.sum_eq_zero fun v hv => ?_
          obtain ⟨ps₁, -, rfl⟩ := List.mem_map.1 hv
          simp [hadj]
      simp_rw [hpull]
      have hsw2 : ∀ x_q, ∑ y, ∑ w, ((armPaths L_before i x_q).map fun ps₁ =>
            armWt G d L_before ps₁ * (if x_q ∈ p_q.1.T then if (restr G T).Adj y w then
              (((SCGen.opaths p_q.1.ord p_q.1.T x_q y).filter (fun Γ₁ =>
                Γ₁.length = a ∧ ArmGood G pass R i (ps₁ ++ [Γ₁]) ∧
                  ¬ ArmRegular G pass R (redStep (redPath (armVerts i (ps₁ ++ [Γ₁]))) w))).map
                (intW G d (bDisc p_q.1.b p_q.1.τ))).sum else 0 else 0)).sum =
          ((armPaths L_before i x_q).map fun ps₁ =>
            armWt G d L_before ps₁ * (if x_q ∈ p_q.1.T then
              ∑ y, ∑ w, if (restr G T).Adj y w then
                (((SCGen.opaths p_q.1.ord p_q.1.T x_q y).filter (fun Γ₁ =>
                  Γ₁.length = a ∧ ArmGood G pass R i (ps₁ ++ [Γ₁]) ∧
                    ¬ ArmRegular G pass R (redStep (redPath (armVerts i (ps₁ ++ [Γ₁]))) w))).map
                  (intW G d (bDisc p_q.1.b p_q.1.τ))).sum else 0 else 0)).sum := fun x_q => by
        simp_rw [arm_bad_finset_sum_list_map]
        refine congrArg List.sum (List.map_congr_left fun ps₁ _ => ?_)
        by_cases hx_q : x_q ∈ p_q.1.T
        · simp only [if_pos hx_q, ← Finset.mul_sum]
        · simp [hx_q]
      have h3 : ∑ y, ∑ w, ∑ x_q, ((armPaths L_before i x_q).map fun ps₁ =>
            armWt G d L_before ps₁ * (if x_q ∈ p_q.1.T then if (restr G T).Adj y w then
              (((SCGen.opaths p_q.1.ord p_q.1.T x_q y).filter (fun Γ₁ =>
                Γ₁.length = a ∧ ArmGood G pass R i (ps₁ ++ [Γ₁]) ∧
                  ¬ ArmRegular G pass R (redStep (redPath (armVerts i (ps₁ ++ [Γ₁]))) w))).map
                (intW G d (bDisc p_q.1.b p_q.1.τ))).sum else 0 else 0)).sum =
          ∑ x_q, ∑ y, ∑ w, ((armPaths L_before i x_q).map fun ps₁ =>
            armWt G d L_before ps₁ * (if x_q ∈ p_q.1.T then if (restr G T).Adj y w then
              (((SCGen.opaths p_q.1.ord p_q.1.T x_q y).filter (fun Γ₁ =>
                Γ₁.length = a ∧ ArmGood G pass R i (ps₁ ++ [Γ₁]) ∧
                  ¬ ArmRegular G pass R (redStep (redPath (armVerts i (ps₁ ++ [Γ₁]))) w))).map
                (intW G d (bDisc p_q.1.b p_q.1.τ))).sum else 0 else 0)).sum := by
        calc ∑ y, ∑ w, ∑ x_q, _ = ∑ y, ∑ x_q, ∑ w, _ := sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ x_q, ∑ y, ∑ w, _ := Finset.sum_comm
      rw [h3]
      exact (sum_congr rfl fun x_q _ => hsw2 x_q).symm
    let F_inner : V → ℝ := fun x_q =>
      ((armPaths L_before i x_q).map fun ps₁ =>
        armWt G d L_before ps₁ *
        (if x_q ∈ p_q.1.T then
          ∑ y, ∑ w, if (restr G T).Adj y w then
            (((SCGen.opaths p_q.1.ord p_q.1.T x_q y).filter (fun Γ₁ =>
              Γ₁.length = a ∧ ArmGood G pass R i (ps₁ ++ [Γ₁]) ∧
                ¬ ArmRegular G pass R (redStep (redPath (armVerts i (ps₁ ++ [Γ₁]))) w))).map
              (intW G d (bDisc p_q.1.b p_q.1.τ))).sum
          else 0
        else 0)).sum
    calc B_after * ∑ x_q, _
        ≤ B_after * ∑ x_q, ((d : ℝ) ^ 2 * (d : ℝ)⁻¹ * B_suf * F_inner x_q) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun x_q _ => hinner x_q) hBa_nn
      _ = (d : ℝ) ^ 2 * (d : ℝ)⁻¹ * (B_suf * B_after) * ∑ x_q, F_inner x_q := by
          rw [← Finset.mul_sum]; ring
      _ = _ := by rw [hreass]
  -- Step 3: identify `L_before ++ [(p_q.1, a)] = L_pre` and partition by `ρ ∈ P1`
  have hLpre_eq : L_before ++ [(p_q.1, a)] = armChain G T b δ j σ_pre (recPre r k_q) a :=
    arm_bad_armChain_take_append hσ hlen_r hq a
  set L_pre := armChain G T b δ j σ_pre (recPre r k_q) a
  have hLpre_sub : ∀ p ∈ L_pre, p.1.T ⊆ T ∧ SCGen.IsSlotOrder G p.1.ord :=
    arm_bad_armChain_sub_ord σ_pre (recPre r k_q) a
  have hLpre_wt_nn : ∀ ps, 0 ≤ armWt G d L_pre ps := fun ps =>
    armWt_nonneg G d L_pre (fun p hp v => (arm_bad_armChain_good hb hδ0 j σ_pre (recPre r k_q) a p hp).1 v |>.1) ps
  have hpart_ρ : ∑ y, ∑ w, (if (restr G T).Adj y w then
        armSumK G d (fun ps_pre => ArmGood G pass R i ps_pre ∧
          ¬ ArmRegular G pass R (redStep (redPath (armVerts i ps_pre)) w)) L_pre i y
        else 0) ≤
      ∑ ρ ∈ P1, ∑ _w ∈ Q1 ρ,
        armSumK G d (fun ps_pre => ArmGood G pass R i ps_pre ∧ redPath (armVerts i ps_pre) = ρ)
          L_pre i (ρ.headD i) := by
    have hbound_y : ∀ y w, (if (restr G T).Adj y w then
        armSumK G d (fun ps_pre => ArmGood G pass R i ps_pre ∧
          ¬ ArmRegular G pass R (redStep (redPath (armVerts i ps_pre)) w)) L_pre i y
        else 0) ≤
        ∑ ρ ∈ P1, if ρ.headD i = y ∧ w ∈ Q1 ρ then
          armSumK G d (fun ps_pre => ArmGood G pass R i ps_pre ∧ redPath (armVerts i ps_pre) = ρ)
            L_pre i (ρ.headD i) else 0 := fun y w => by
      by_cases hadj : (restr G T).Adj y w
      · rw [if_pos hadj]
        simp_rw [arm_bad_armSumK_eq]
        have hite : ∀ ρ, (if ρ.headD i = y ∧ w ∈ Q1 ρ then
            ((armPaths L_pre i (ρ.headD i)).map fun ps_pre =>
              if ArmGood G pass R i ps_pre ∧ redPath (armVerts i ps_pre) = ρ
              then armWt G d L_pre ps_pre else 0).sum else 0) =
            ((armPaths L_pre i y).map fun ps_pre =>
              if ρ.headD i = y ∧ w ∈ Q1 ρ ∧ ArmGood G pass R i ps_pre ∧
                redPath (armVerts i ps_pre) = ρ
              then armWt G d L_pre ps_pre else 0).sum := fun ρ => by
          by_cases hcond : ρ.headD i = y ∧ w ∈ Q1 ρ
          · rw [if_pos hcond]
            conv_lhs => rw [hcond.1]
            refine congrArg List.sum (List.map_congr_left fun ps_pre _ => ?_)
            by_cases hp : ArmGood G pass R i ps_pre ∧ redPath (armVerts i ps_pre) = ρ
            · rw [if_pos hp, if_pos ⟨hcond.1, hcond.2, hp⟩]
            · rw [if_neg hp, if_neg (fun h => hp h.2.2)]
          · rw [if_neg hcond]
            symm; refine List.sum_eq_zero fun v hv => ?_
            obtain ⟨ps_pre, -, rfl⟩ := List.mem_map.1 hv
            rw [if_neg (fun h => hcond ⟨h.1, h.2.1⟩)]
        simp_rw [hite, arm_bad_finset_sum_list_map]
        refine List.sum_le_sum fun ps_pre hps_pre => ?_
        by_cases hgood : ArmGood G pass R i ps_pre ∧
            ¬ ArmRegular G pass R (redStep (redPath (armVerts i ps_pre)) w)
        · rw [if_pos hgood]
          set ρ := redPath (armVerts i ps_pre)
          have hpr := arm_bad_armPaths_props T L_pre hLpre_sub i y ps_pre hps_pre
          have hvp := arm_bad_redPath_props i (ps_pre.flatMap fun Γ => Γ.map Prod.snd) hpr.2.2.2
          have hρ_reg : ArmRegular G pass R ρ := by
            have := hgood.1.2 (armVerts i ps_pre).length (by simp [armVerts]) le_rfl
            simpa [ρ] using this
          have hρ_head : ρ.head? = some y := by
            have hgl : (ps_pre.flatMap fun Γ => Γ.map Prod.snd).getLast?.getD i = y := by
              have h1 := arm_bad_armVerts_getLast? i ps_pre
              rw [hpr.2.1] at h1
              unfold armVerts at h1
              cases hfl : ps_pre.flatMap (fun Γ => Γ.map Prod.snd) with
              | nil => rw [hfl] at h1; simpa using h1
              | cons a t =>
                rw [hfl, List.getLast?_cons_of_ne_nil (by simp)] at h1
                simp [h1]
            simpa [ρ, armVerts, hgl] using hvp.1
          have hρ_headD : ρ.headD i = y := by
            cases hρc : ρ with
            | nil => rw [hρc] at hρ_head; simp at hρ_head
            | cons a t => rw [hρc] at hρ_head; simpa using hρ_head
          have hρ_len : ρ.length + 1 ≤ S := by
            have h1 : (armVerts i ps_pre).length = 1 + (L_pre.map Prod.snd).sum := by
              rw [arm_bad_armVerts_length, hpr.1]
            have h2 : (L_pre.map Prod.snd).sum = (σ_pre.map Prod.snd).sum + a := by
              simp [L_pre, armChain, rdnLCh, List.map_map, Function.comp_def]
            have h3 : ρ.length ≤ (armVerts i ps_pre).length := hvp.2.2.2
            change armLen σ_pre a ≤ S at harmLen_pre
            unfold armLen at harmLen_pre
            omega
          have hρ_mem : ρ ∈ P1 := by
            rw [mem_filter, Walks.mem_liveSet]
            exact ⟨⟨hvp.2.1, hρ_reg.1, hvp.2.2.1⟩, hρ_len, hρ_reg⟩
          have hw_mem : w ∈ Q1 ρ := by
            simp only [Q1, mem_filter, mem_univ, true_and, hρ_headD]
            exact ⟨hadj, hgood.2⟩
          refine le_trans ?_ (single_le_sum (fun ρ' _ => by
            split_ifs <;> [exact hLpre_wt_nn ps_pre; exact le_rfl]) hρ_mem)
          rw [if_pos ⟨hρ_headD, hw_mem, hgood.1, rfl⟩]
        · rw [if_neg hgood]
          exact sum_nonneg fun ρ' _ => by split_ifs <;> [exact hLpre_wt_nn ps_pre; exact le_rfl]
      · rw [if_neg hadj]
        exact sum_nonneg fun ρ' _ => by
          split_ifs
          · unfold armSumK
            exact List.sum_nonneg fun v hv => by
              obtain ⟨ps, -, rfl⟩ := List.mem_map.1 hv; exact hLpre_wt_nn ps
          · exact le_rfl
    calc ∑ y, ∑ w, (if (restr G T).Adj y w then _ else 0)
        ≤ ∑ y, ∑ w, ∑ ρ ∈ P1, (if ρ.headD i = y ∧ w ∈ Q1 ρ then
            armSumK G d (fun ps_pre => ArmGood G pass R i ps_pre ∧ redPath (armVerts i ps_pre) = ρ)
              L_pre i (ρ.headD i) else 0) :=
          sum_le_sum fun y _ => sum_le_sum fun w _ => hbound_y y w
      _ = ∑ ρ ∈ P1, ∑ w, ∑ y, (if ρ.headD i = y ∧ w ∈ Q1 ρ then
            armSumK G d (fun ps_pre => ArmGood G pass R i ps_pre ∧ redPath (armVerts i ps_pre) = ρ)
              L_pre i (ρ.headD i) else 0) := by
          calc ∑ y, ∑ w, ∑ ρ ∈ P1, _ = ∑ y, ∑ ρ ∈ P1, ∑ w, _ :=
                sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ ρ ∈ P1, ∑ y, ∑ w, _ := Finset.sum_comm
            _ = ∑ ρ ∈ P1, ∑ w, ∑ y, _ := sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ ρ ∈ P1, ∑ _w ∈ Q1 ρ,
            armSumK G d (fun ps_pre => ArmGood G pass R i ps_pre ∧ redPath (armVerts i ps_pre) = ρ)
              L_pre i (ρ.headD i) := by
          refine sum_congr rfl fun ρ _ => ?_
          rw [Finset.sum_filter]
          refine sum_congr rfl fun w _ => ?_
          simp only [ite_and, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Q1, mem_filter, true_and]
  refine hT1_step2.trans ?_
  rw [hLpre_eq]
  have hsum_nn : 0 ≤ ∑ ρ ∈ P1, ∑ _w ∈ Q1 ρ,
      armSumK G d (fun ps_pre => ArmGood G pass R i ps_pre ∧ redPath (armVerts i ps_pre) = ρ)
        L_pre i (ρ.headD i) :=
    sum_nonneg fun ρ _ => sum_nonneg fun _ _ => List.sum_nonneg fun v hv => by
      obtain ⟨ps, -, rfl⟩ := List.mem_map.1 hv; exact hLpre_wt_nn ps
  calc (d : ℝ) ^ 2 * (d : ℝ)⁻¹ * (B_suf * B_after) * _
      ≤ (d : ℝ) ^ 2 * (d : ℝ)⁻¹ * (B_suf * B_after) *
          ∑ ρ ∈ P1, ∑ _w ∈ Q1 ρ,
            armSumK G d (fun ps_pre => ArmGood G pass R i ps_pre ∧ redPath (armVerts i ps_pre) = ρ)
              L_pre i (ρ.headD i) :=
        mul_le_mul_of_nonneg_left hpart_ρ (mul_nonneg (by positivity) (mul_nonneg hBs_nn hBa_nn))
    _ ≤ (d : ℝ) ^ 2 * (d : ℝ)⁻¹ * (C_I' ^ (σ.length + 1) * Real.exp (-(cI / 2 * t_k * m_dec))) * _ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_le (by positivity)) hsum_nn

/-- Averaged Case-1 bound over `r ∈ (rdM G T b δ j).recs k`. -/
private lemma arm_bad_T1_avg {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) {T : Finset V} {b : V → ℝ}
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {cI CI : ℝ} (hcI : 0 < cI) (hCI : 0 ≤ CI)
    (hI : ∀ (κ : DescCfg V) (x : V), κ.Valid G d x → ∀ (l : ℕ) (f : V → ℝ),
      (∑ z, intRow G d κ x l z * f z) ^ 2 ≤
        CI * Real.exp (-(cI * min κ.τ 1 * l)) * ∑ z, Walks.greenLen G d l x z * f z ^ 2)
    {c c_p C_p s₀ : ℝ} {D₁ C₁ D D' : ℕ} (hC_p : 0 ≤ C_p)
    {j k : ℕ} (hk : k ≤ j + 1) {σ : List (ℕ × ℕ)} (hσ : ShapeOK k σ) (m s S : ℕ) (i : V)
    {q : ℕ} (hq : q < σ.length + 1) {a : ℕ} (ha : a < arm_bad_lOf σ m q)
    (harmLen_pre : armLen (if q < σ.length then σ.take q else σ) a ≤ S)
    (hcomb_exp :
      let t_k := SCClock.gridT (epsJ δ (j + 1)) k
      let k_q := if h : q < σ.length then (σ[q]'h).1 else k
      let m_dec := if q < σ.length then m else m - 1 - a
      Real.exp (-(cI / 2 * t_k * (m_dec : ℝ))) *
        Real.exp (-(c_p * SCClock.gridT (epsJ δ (j + 1)) k_q * (a : ℝ))) ≤
        Real.exp (2 * c * s₀) * Real.exp (-(c * t_k * s)))
    (hpre_j : ∀ k' : ℕ, k' ≤ j + 1 → ∀ σ' : List (ℕ × ℕ), ShapeOK k' σ' →
      ∀ (m' S' : ℕ), armLen σ' m' ≤ S' → ∀ (x z : V) (ρ : List V),
        ∑ r ∈ (rdM G T b δ j).recs k', (rdM G T b δ j).recordProb r *
            armSumK G d (fun ps => ArmGood G (armPass G T d i S' D D') (armR C₁ S') x ps ∧
              redPath (armVerts x ps) = ρ) (armChain G T b δ j σ' r m') x z ^ 2 ≤
          (armFac C_p D₁ σ' * Real.exp (-(c_p * SCClock.gridT (epsJ δ (j + 1)) k' * m')) *
            ((d : ℝ)⁻¹) ^ (ρ.length - 1)) ^ 2) :
    let M := rdM G T b δ j
    let C_I' := max 1 (Real.sqrt (2 * CI))
    let C_p' := max 1 C_p
    let t_k := SCClock.gridT (epsJ δ (j + 1)) k
    let pass := armPass G T d i S D D'
    let R := armR C₁ S
    ∑ r ∈ M.recs k, M.recordProb r * arm_bad_T1 G T b δ d j pass R σ m i r q a ≤
      5 * (d : ℝ) ^ 2 * Real.exp (2 * c * s₀) * (armFac C_p' D₁ σ * C_I' ^ (σ.length + 1)) *
        Real.exp (-(c * t_k * s)) * (d : ℝ) ^ (R + 1) * armCost G T d C₁ D D' i S := by
  intro M C_I' C_p' t_k pass R
  have hd1 : 1 ≤ d := by omega
  have hM : M.Valid := rdM_valid (fun v => (hb v).1) hδ0 j
  have hCp'1 : 1 ≤ C_p' := le_max_left _ _
  let σ_pre := if q < σ.length then σ.take q else σ
  let k_q := if h : q < σ.length then (σ[q]'h).1 else k
  let m_dec := if q < σ.length then m else m - 1 - a
  have hk_q_le_k : k_q ≤ k := by
    by_cases hqlt : q < σ.length
    · simp only [k_q, dif_pos hqlt]; exact (hσ.1 _ (List.getElem_mem hqlt)).le
    · simp only [k_q, dif_neg hqlt]; exact le_rfl
  have hk_q_le : k_q ≤ j + 1 := hk_q_le_k.trans hk
  have hσ_pre_ok : ShapeOK k_q σ_pre := by
    by_cases hqlt : q < σ.length
    · simp only [σ_pre, k_q, if_pos hqlt, dif_pos hqlt]; exact arm_bad_shapeOK_take hσ hqlt
    · simp only [σ_pre, k_q, if_neg hqlt, dif_neg hqlt]; exact hσ
  set P1 := (Walks.liveSet (restr G T) i).filter (fun ρ => ρ.length + 1 ≤ S ∧ ArmRegular G pass R ρ)
  let Q1 : List V → Finset V := fun ρ =>
    (univ : Finset V).filter (fun w =>
      (restr G T).Adj (ρ.headD i) w ∧ ¬ ArmRegular G pass R (redStep ρ w))
  have hT1_r : ∀ r ∈ M.recs k, arm_bad_T1 G T b δ d j pass R σ m i r q a ≤
      (d : ℝ) ^ 2 * (d : ℝ)⁻¹ * (C_I' ^ (σ.length + 1) * Real.exp (-(cI / 2 * t_k * m_dec))) *
        ∑ ρ ∈ P1, ∑ _w ∈ Q1 ρ,
          armSumK G d (fun ps_pre => ArmGood G pass R i ps_pre ∧ redPath (armVerts i ps_pre) = ρ)
            (armChain G T b δ j σ_pre (recPre r k_q) a) i (ρ.headD i) := fun r hr =>
    arm_bad_T1_pointwise hd1 hdeg hb hδ0 hδ1 hcI hCI hI hk hσ m pass R S i
      (SCClock.ClockData.length_of_mem_recs hr) hq ha harmLen_pre
  have h1 : ∑ r ∈ M.recs k, M.recordProb r * arm_bad_T1 G T b δ d j pass R σ m i r q a ≤
      (d : ℝ) ^ 2 * (d : ℝ)⁻¹ * (C_I' ^ (σ.length + 1) * Real.exp (-(cI / 2 * t_k * m_dec))) *
        ∑ ρ ∈ P1, ∑ _w ∈ Q1 ρ,
          ∑ r ∈ M.recs k, M.recordProb r *
            armSumK G d (fun ps_pre => ArmGood G pass R i ps_pre ∧ redPath (armVerts i ps_pre) = ρ)
              (armChain G T b δ j σ_pre (recPre r k_q) a) i (ρ.headD i) := by
    have hre : ∀ (c₀ : ℝ) (f : List (Finset V) → List V → V → ℝ),
        ∑ r ∈ M.recs k, M.recordProb r * (c₀ * ∑ ρ ∈ P1, ∑ w ∈ Q1 ρ, f r ρ w) =
        c₀ * ∑ ρ ∈ P1, ∑ w ∈ Q1 ρ, ∑ r ∈ M.recs k, M.recordProb r * f r ρ w := by
      intro c₀ f
      have hterm : ∀ r, M.recordProb r * (c₀ * ∑ ρ ∈ P1, ∑ w ∈ Q1 ρ, f r ρ w) =
          c₀ * ∑ ρ ∈ P1, ∑ w ∈ Q1 ρ, M.recordProb r * f r ρ w := fun r => by
        rw [mul_left_comm]; congr 1; simp_rw [Finset.mul_sum]
      simp_rw [hterm]
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      exact sum_congr rfl fun ρ _ => Finset.sum_comm
    calc ∑ r ∈ M.recs k, M.recordProb r * arm_bad_T1 G T b δ d j pass R σ m i r q a
        ≤ ∑ r ∈ M.recs k, M.recordProb r * ((d : ℝ) ^ 2 * (d : ℝ)⁻¹ *
            (C_I' ^ (σ.length + 1) * Real.exp (-(cI / 2 * t_k * m_dec))) *
            ∑ ρ ∈ P1, ∑ _w ∈ Q1 ρ, armSumK G d (fun ps_pre => ArmGood G pass R i ps_pre ∧
              redPath (armVerts i ps_pre) = ρ) (armChain G T b δ j σ_pre (recPre r k_q) a) i (ρ.headD i)) :=
          sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (hT1_r r hr)
            (SCClock.ClockData.recordProb_nonneg hM r)
      _ = _ := hre _ _
  have hper_ρ : ∀ ρ ∈ P1,
      ∑ r ∈ M.recs k, M.recordProb r *
        armSumK G d (fun ps_pre => ArmGood G pass R i ps_pre ∧ redPath (armVerts i ps_pre) = ρ)
          (armChain G T b δ j σ_pre (recPre r k_q) a) i (ρ.headD i) ≤
        armFac C_p' D₁ σ * Real.exp (-(c_p * SCClock.gridT (epsJ δ (j + 1)) k_q * a)) *
          ((d : ℝ)⁻¹) ^ (ρ.length - 1) := by
    intro ρ hρ
    refine (arm_bad_l1_le_sqrt_l2 hM k _).trans ?_
    rw [arm_bad_sum_recs_recPre hM hk_q_le_k (fun r' =>
      armSumK G d (fun ps_pre => ArmGood G pass R i ps_pre ∧ redPath (armVerts i ps_pre) = ρ)
        (armChain G T b δ j σ_pre r' a) i (ρ.headD i) ^ 2)]
    have hpre := hpre_j k_q hk_q_le σ_pre hσ_pre_ok a S harmLen_pre i (ρ.headD i) ρ
    have hfac_mono : armFac C_p D₁ σ_pre ≤ armFac C_p' D₁ σ := by
      calc armFac C_p D₁ σ_pre
          ≤ armFac C_p' D₁ σ_pre := by
            unfold armFac
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ hC_p (le_max_right 1 C_p) _)
              (rdn_lls_prod_nonneg _ (fun _ => by positivity) _)
        _ ≤ armFac C_p' D₁ σ := by
            by_cases hqlt : q < σ.length
            · simp only [σ_pre, if_pos hqlt]; exact arm_bad_armFac_take_le hCp'1 D₁ σ q
            · simp only [σ_pre, if_neg hqlt]; exact le_rfl
    calc Real.sqrt _ ≤ Real.sqrt ((armFac C_p D₁ σ_pre *
            Real.exp (-(c_p * SCClock.gridT (epsJ δ (j + 1)) k_q * a)) *
            ((d : ℝ)⁻¹) ^ (ρ.length - 1)) ^ 2) := Real.sqrt_le_sqrt hpre
      _ = armFac C_p D₁ σ_pre *
            Real.exp (-(c_p * SCClock.gridT (epsJ δ (j + 1)) k_q * a)) *
            ((d : ℝ)⁻¹) ^ (ρ.length - 1) := Real.sqrt_sq (by
              unfold armFac
              exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hC_p _)
                (rdn_lls_prod_nonneg _ (fun _ => by positivity) _)) (Real.exp_pos _).le)
                (by positivity))
      _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hfac_mono (Real.exp_pos _).le) (by positivity)
  have hsum_P1 : (d : ℝ)⁻¹ * ∑ ρ ∈ P1, ∑ _w ∈ Q1 ρ, ((d : ℝ)⁻¹) ^ (ρ.length - 1) ≤
      5 * (d : ℝ) ^ (R + 1) * armCost G T d C₁ D D' i S := by
    rw [Finset.mul_sum]
    have hpow_eq : ∀ ρ ∈ P1,
        (d : ℝ)⁻¹ * ∑ _w ∈ Q1 ρ, ((d : ℝ)⁻¹) ^ (ρ.length - 1) =
          ∑ _w ∈ Q1 ρ, ((d : ℝ)⁻¹) ^ ρ.length := fun ρ hρ => by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun _ _ => ?_
      have hne : ρ ≠ [] := Walks.live_ne_nil ((Walks.mem_liveSet (restr G T)).1 (mem_filter.1 hρ).1)
      have hpos : 1 ≤ ρ.length := List.length_pos_iff.2 hne
      rw [← pow_succ', show ρ.length - 1 + 1 = ρ.length by omega]
    rw [sum_congr rfl hpow_eq]
    exact arm_bad_case1_nominal T hd hdeg C₁ D D' i S
  have hfac_nn : 0 ≤ armFac C_p' D₁ σ := by
    unfold armFac; exact mul_nonneg (by positivity) (rdn_lls_prod_nonneg _ (fun _ => by positivity) _)
  refine h1.trans ?_
  calc (d : ℝ) ^ 2 * (d : ℝ)⁻¹ * (C_I' ^ (σ.length + 1) * Real.exp (-(cI / 2 * t_k * m_dec))) *
        ∑ ρ ∈ P1, ∑ _w ∈ Q1 ρ, _
      ≤ (d : ℝ) ^ 2 * (d : ℝ)⁻¹ * (C_I' ^ (σ.length + 1) * Real.exp (-(cI / 2 * t_k * m_dec))) *
          ∑ ρ ∈ P1, ∑ _w ∈ Q1 ρ, (armFac C_p' D₁ σ *
            Real.exp (-(c_p * SCClock.gridT (epsJ δ (j + 1)) k_q * a)) *
            ((d : ℝ)⁻¹) ^ (ρ.length - 1)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun ρ hρ => sum_le_sum fun _ _ => hper_ρ ρ hρ)
          (by positivity)
    _ = (d : ℝ) ^ 2 * (armFac C_p' D₁ σ * C_I' ^ (σ.length + 1)) *
          (Real.exp (-(cI / 2 * t_k * m_dec)) *
            Real.exp (-(c_p * SCClock.gridT (epsJ δ (j + 1)) k_q * a))) *
          ((d : ℝ)⁻¹ * ∑ ρ ∈ P1, ∑ _w ∈ Q1 ρ, ((d : ℝ)⁻¹) ^ (ρ.length - 1)) := by
        simp_rw [← Finset.mul_sum]; ring
    _ ≤ (d : ℝ) ^ 2 * (armFac C_p' D₁ σ * C_I' ^ (σ.length + 1)) *
          (Real.exp (2 * c * s₀) * Real.exp (-(c * t_k * s))) *
          (5 * (d : ℝ) ^ (R + 1) * armCost G T d C₁ D D' i S) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hcomb_exp (by positivity)) hsum_P1
          (mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity))
          (by positivity)
    _ = _ := by ring

/-- Step 1 for `arm_bad_T2`: peel off the tail `L.drop (q + 1)` preserving piece `Nodup`. -/
private lemma arm_bad_T2_step1 {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd1 : 1 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) {T : Finset V} {b : V → ℝ}
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {cI CI : ℝ} (hcI : 0 < cI) (hCI : 0 ≤ CI)
    (hI : ∀ (κ : DescCfg V) (x : V), κ.Valid G d x → ∀ (l : ℕ) (f : V → ℝ),
      (∑ z, intRow G d κ x l z * f z) ^ 2 ≤
        CI * Real.exp (-(cI * min κ.τ 1 * l)) * ∑ z, Walks.greenLen G d l x z * f z ^ 2)
    {j k : ℕ} (hk : k ≤ j + 1) (pass : V → Prop) (R : ℕ) (σ : List (ℕ × ℕ)) (m : ℕ) (i : V)
    {r : List (Finset V)} (hlen_r : r.length = k)
    {q : ℕ} (hq : q < σ.length + 1) {a : ℕ} (ha : a < arm_bad_lOf σ m q) :
    let L := armChain G T b δ j σ r m
    let L_before := L.take q
    let p_q := L[q]'(by simp [L, armChain, rdnLCh]; omega)
    let C_I' := max 1 (Real.sqrt (2 * CI))
    let B_after := if q < σ.length then
      C_I' ^ (σ.length - q) * Real.exp (-(cI / 2 * SCClock.gridT (epsJ δ (j + 1)) k * m)) else 1
    arm_bad_T2 G T b δ d j pass R σ m i r q a ≤ B_after * ∑ x_q,
      armSumK G d (fun ps₁ => ArmGood G pass R i ps₁) L_before i x_q *
      (if x_q ∈ p_q.1.T then
        ∑ x_next, (((SCGen.opaths p_q.1.ord p_q.1.T x_q x_next).filter (fun Γ =>
          Γ.length = a + 1 + (p_q.2 - 1 - a) ∧
          if h : a < Γ.length then
            ArmGood G pass R x_q [Γ.take a] ∧ pass (Γ[a]'h).2 ∧
            (x_q :: (Γ.take a).map Prod.snd ++ [(Γ[a]'h).2]).Nodup ∧
            ¬ ArmRegular G pass R (x_q :: (Γ.take a).map Prod.snd ++ [(Γ[a]'h).2])
          else False)).map (intW G d (bDisc p_q.1.b p_q.1.τ))).sum
      else 0) := by
  intro L L_before p_q C_I' B_after
  have hqL : q < L.length := by simp [L, armChain, rdnLCh]; omega
  set L_after := L.drop (q + 1)
  have hL_split : L = L_before ++ p_q :: L_after := by
    have := (List.take_append_drop q L).symm
    rwa [List.drop_eq_getElem_cons hqL] at this
  have hLb_len : L_before.length = q := List.length_take_of_le (by omega)
  have hpq_len : p_q.2 = arm_bad_lOf σ m q := arm_bad_armChain_getElem_snd σ m r hq
  have hL_sub : ∀ p ∈ L, p.1.T ⊆ T ∧ SCGen.IsSlotOrder G p.1.ord :=
    arm_bad_armChain_sub_ord σ r m
  have hL_good : ∀ p ∈ L, RdnLGood G d p.1 := arm_bad_armChain_good hb hδ0 j σ r m
  have hpq_good : RdnLGood G d p_q.1 := hL_good p_q (List.getElem_mem hqL)
  have hLb_sub : ∀ p ∈ L_before, p.1.T ⊆ T ∧ SCGen.IsSlotOrder G p.1.ord :=
    fun p hp => hL_sub p (List.mem_of_mem_take hp)
  have hLb_wt_nn : ∀ ps₁, 0 ≤ armWt G d L_before ps₁ := fun ps₁ =>
    armWt_nonneg G d L_before (fun p hp v => (hL_good p (List.mem_of_mem_take hp)).1 v |>.1) ps₁
  unfold arm_bad_T2
  change ∑ z, armSumK G d (arm_bad_pred2 G pass R i q a) L i z ≤ _
  simp_rw [arm_bad_armSumK_eq]
  have h1 : ∀ z, ((armPaths L i z).map fun ps =>
      if arm_bad_pred2 G pass R i q a ps then armWt G d L ps else 0).sum =
    ∑ x_q, ((armPaths L_before i x_q).map fun ps₁ =>
      ((armPaths (p_q :: L_after) x_q z).map fun ps₂ =>
        if arm_bad_pred2 G pass R i q a (ps₁ ++ ps₂) then armWt G d L (ps₁ ++ ps₂) else 0).sum).sum :=
    fun z => by
      conv_lhs => arg 1; arg 2; rw [hL_split]
      exact arm_bad_armPaths_append_sum L_before (p_q :: L_after) i z _
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine sum_le_sum fun x_q _ => ?_
  rw [intW_sq_le_sum_comm, ← List.sum_map_mul_right, arm_bad_mul_list_map]
  refine List.sum_le_sum fun ps₁ hps₁ => ?_
  have hpr1 := arm_bad_armPaths_props T L_before hLb_sub i x_q ps₁ hps₁
  have hps1_len : ps₁.length = q := by
    have := congrArg List.length hpr1.1; simp [hLb_len] at this; exact this
  have hps1_end : armEnd i ps₁ = x_q := hpr1.2.1
  by_cases hgood1 : ArmGood G pass R i ps₁
  · rw [if_pos hgood1]
    simp only [armPaths]
    by_cases hx_q : x_q ∈ p_q.1.T
    · simp_rw [if_pos hx_q]
      simp_rw [rdn_term_sum_flatMap, Finset.sum_map_toList]
      rw [Finset.sum_comm, ← mul_assoc, Finset.mul_sum]
      refine sum_le_sum fun x_next _ => ?_
      rw [intW_sq_le_sum_comm, arm_bad_mul_list_map, intW_sq_le_sum_filter, intW_sq_le_sum_filter]
      refine List.sum_le_sum fun Γ hΓ => ?_
      by_cases hΓlen : Γ.length = p_q.2
      · have haΓ : a < Γ.length := by omega
        have hΓlen' : Γ.length = a + 1 + (p_q.2 - 1 - a) := by omega
        have hΓnd : (x_q :: (Γ.take a).map Prod.snd ++ [(Γ[a]'haΓ).2]).Nodup := by
          have hnd_all := (intW_sq_le_path_props hpq_good.2.2 x_next (p_q.1.T.card + 1)
            p_q.1.T x_q Γ hΓ).2.1
          have hsub : (x_q :: (Γ.take a).map Prod.snd ++ [(Γ[a]'haΓ).2]) =
              (x_q :: Γ.map Prod.snd).take (a + 2) := by
            rw [List.take_succ_cons, ← List.map_take, List.take_succ_eq_append_getElem haΓ,
              List.map_append, List.map_singleton, List.cons_append]
          rw [hsub]
          exact hnd_all.sublist (List.take_sublist _ _)
        have htk_eq : (Γ.take (a + 1)).map Prod.snd =
            (Γ.take a).map Prod.snd ++ [(Γ[a]'haΓ).2] := by
          rw [List.take_succ_eq_append_getElem haΓ, List.map_append, List.map_singleton]
        rw [if_pos hΓlen]
        simp only [dif_pos haΓ]
        simp only [hΓlen', true_and]
        have hpred_eq : ∀ ps_after : List (List (Finset V × V)),
            arm_bad_pred2 G pass R i q a (ps₁ ++ Γ :: ps_after) ↔
            (ArmGood G pass R x_q [Γ.take a] ∧ pass (Γ[a]'haΓ).2 ∧
              ¬ ArmRegular G pass R (x_q :: (Γ.take a).map Prod.snd ++ [(Γ[a]'haΓ).2])) :=
          fun ps_after => by
            unfold arm_bad_pred2
            have htk : (ps₁ ++ Γ :: ps_after).take q = ps₁ := List.take_left' hps1_len
            have hlt : q < (ps₁ ++ Γ :: ps_after).length := by simp [hps1_len]
            have hgt : (ps₁ ++ Γ :: ps_after)[q]'hlt = Γ := by
              rw [List.getElem_append_right (by omega)]; simp [hps1_len]
            constructor
            · rintro ⟨_, _, _, h2', h3', h4'⟩
              simp only [htk, hgt, hps1_end, htk_eq] at h2' h3' h4'
              exact ⟨h2', h3', h4'⟩
            · intro ⟨h2', h3', h4'⟩
              refine ⟨hlt, by simpa only [hgt] using haΓ, ?_⟩
              simp only [htk, hgt, hps1_end, htk_eq]
              exact ⟨hgood1, h2', h3', h4'⟩
        have hwt_eq : ∀ ps_after : List (List (Finset V × V)),
            armWt G d L (ps₁ ++ Γ :: ps_after) =
              armWt G d L_before ps₁ * (intW G d (bDisc p_q.1.b p_q.1.τ) Γ *
                armWt G d L_after ps_after) := fun ps_after => by
          rw [hL_split, arm_bad_armWt_append G d L_before (p_q :: L_after) ps₁ (Γ :: ps_after)
            (hps1_len.trans hLb_len.symm)]
          rfl
        by_cases hcond : ArmGood G pass R x_q [Γ.take a] ∧ pass (Γ[a]'haΓ).2 ∧
            ¬ ArmRegular G pass R (x_q :: (Γ.take a).map Prod.snd ++ [(Γ[a]'haΓ).2])
        · rw [if_pos ⟨hcond.1, hcond.2.1, hΓnd, hcond.2.2⟩]
          have hmap_eq : ∀ z, ((armPaths L_after x_next z).map fun ps_after =>
              if arm_bad_pred2 G pass R i q a (ps₁ ++ Γ :: ps_after)
              then armWt G d L (ps₁ ++ Γ :: ps_after) else 0).sum =
            armWt G d L_before ps₁ * intW G d (bDisc p_q.1.b p_q.1.τ) Γ *
              rdChainK G d L_after x_next z := fun z => by
            rw [sib_chainK_eq, arm_bad_mul_list_map]
            refine congrArg List.sum (List.map_congr_left fun ps_after _ => ?_)
            rw [if_pos ((hpred_eq ps_after).2 hcond), hwt_eq ps_after]; ring
          simp_rw [List.map_map, Function.comp_def, hmap_eq, ← Finset.mul_sum]
          have hrow := arm_bad_after_rowsum (T := T) hd1 hdeg hb hδ0 hδ1 hcI hCI hI hk σ m hlen_r hq x_next
          have hnn_fac : 0 ≤ armWt G d L_before ps₁ * intW G d (bDisc p_q.1.b p_q.1.τ) Γ :=
            mul_nonneg (hLb_wt_nn ps₁) (rd_intW_nonneg d (fun v =>
              mul_nonneg (hpq_good.1 v).1 (Real.exp_pos _).le) Γ)
          calc armWt G d L_before ps₁ * intW G d (bDisc p_q.1.b p_q.1.τ) Γ *
                ∑ z, rdChainK G d L_after x_next z
              ≤ armWt G d L_before ps₁ * intW G d (bDisc p_q.1.b p_q.1.τ) Γ * B_after :=
                mul_le_mul_of_nonneg_left hrow hnn_fac
            _ = _ := by ring
        · rw [if_neg (fun h => hcond ⟨h.1, h.2.1, h.2.2.2⟩)]
          have hzero : ∀ z, ((armPaths L_after x_next z).map fun ps_after =>
              if arm_bad_pred2 G pass R i q a (ps₁ ++ Γ :: ps_after)
              then armWt G d L (ps₁ ++ Γ :: ps_after) else 0).sum = 0 := fun z => by
            refine List.sum_eq_zero fun y hy => ?_
            obtain ⟨ps_after, -, rfl⟩ := List.mem_map.1 hy
            rw [if_neg (fun h => hcond ((hpred_eq ps_after).1 h))]
          simp_rw [List.map_map, Function.comp_def, hzero, Finset.sum_const_zero]
          exact le_rfl
      · have hΓlen_ne : ¬ Γ.length = a + 1 + (p_q.2 - 1 - a) := by omega
        simp only [if_neg hΓlen, hΓlen_ne, false_and, ↓reduceIte, le_refl]
    · simp [hx_q]
  · rw [if_neg hgood1, zero_mul, mul_zero]
    have hzero : ∀ z, ((armPaths (p_q :: L_after) x_q z).map fun ps₂ =>
        if arm_bad_pred2 G pass R i q a (ps₁ ++ ps₂) then armWt G d L (ps₁ ++ ps₂) else 0).sum = 0 :=
      fun z => by
        refine List.sum_eq_zero fun y hy => ?_
        obtain ⟨ps₂, -, rfl⟩ := List.mem_map.1 hy
        rw [if_neg (by
          rintro ⟨_, _, h1', _, _, _⟩
          rw [List.take_left' hps1_len] at h1'
          exact hgood1 h1')]
    simp_rw [hzero, Finset.sum_const_zero]
    exact le_rfl

/-- Step 2 for `arm_bad_T2`: split piece `q` at `a` and group `(y, w, Γ₁)` by `τ ∈ distViolSet`. -/
private lemma arm_bad_T2_piece_bd {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd1 : 1 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) {T : Finset V}
    {cI CI : ℝ} (hCI : 0 ≤ CI)
    (hI : ∀ (κ : DescCfg V) (x : V), κ.Valid G d x → ∀ (l : ℕ) (f : V → ℝ),
      (∑ z, intRow G d κ x l z * f z) ^ 2 ≤
        CI * Real.exp (-(cI * min κ.τ 1 * l)) * ∑ z, Walks.greenLen G d l x z * f z ^ 2)
    {κ : DescCfg V} (hκ_sub : κ.T ⊆ T) (hκ_good : RdnLGood G d κ)
    (pass : V → Prop) (R S a b_len : ℕ) (haS : a + 2 ≤ S) (x_q : V) :
    (if x_q ∈ κ.T then
      ∑ x_next, (((SCGen.opaths κ.ord κ.T x_q x_next).filter (fun Γ =>
        Γ.length = a + 1 + b_len ∧
        if h : a < Γ.length then
          ArmGood G pass R x_q [Γ.take a] ∧ pass (Γ[a]'h).2 ∧
          (x_q :: (Γ.take a).map Prod.snd ++ [(Γ[a]'h).2]).Nodup ∧
          ¬ ArmRegular G pass R (x_q :: (Γ.take a).map Prod.snd ++ [(Γ[a]'h).2])
        else False)).map (intW G d (bDisc κ.b κ.τ))).sum
      else 0) ≤
    (d : ℝ) ^ 2 * (d : ℝ)⁻¹ * (Real.sqrt (2 * CI) * Real.exp (-(cI / 2 * min κ.τ 1 * (b_len : ℕ)))) *
      ∑ τ ∈ distViolSet G x_q S R,
        armSumK G d (fun ps₂ => ArmGood G pass R x_q ps₂ ∧ redPath (armVerts x_q ps₂) = τ.tail)
          [(κ, a)] x_q (τ.tail.headD x_q) := by
  have hc_nn : ∀ v, 0 ≤ bDisc κ.b κ.τ v := fun v =>
    mul_nonneg (hκ_good.1 v).1 (Real.exp_pos _).le
  by_cases hx_q : x_q ∈ κ.T
  · rw [if_pos hx_q]
    have hsp := arm_bad_opaths_split_sum hd1 hdeg hCI hI hκ_sub hκ_good hx_q a b_len
      (fun Γ₁ w => ArmGood G pass R x_q [Γ₁] ∧ pass w ∧
        (x_q :: Γ₁.map Prod.snd ++ [w]).Nodup ∧
        ¬ ArmRegular G pass R (x_q :: Γ₁.map Prod.snd ++ [w]))
    refine hsp.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hby_yw : ∀ y w, (if (restr G T).Adj y w then
        (((SCGen.opaths κ.ord κ.T x_q y).filter (fun Γ₁ =>
          Γ₁.length = a ∧ ArmGood G pass R x_q [Γ₁] ∧ pass w ∧
          (x_q :: Γ₁.map Prod.snd ++ [w]).Nodup ∧
          ¬ ArmRegular G pass R (x_q :: Γ₁.map Prod.snd ++ [w]))).map
          (intW G d (bDisc κ.b κ.τ))).sum else 0) ≤
        ∑ τ ∈ distViolSet G x_q S R,
          if τ.headD x_q = w ∧ τ.tail.headD x_q = y then
            armSumK G d (fun ps₂ => ArmGood G pass R x_q ps₂ ∧ redPath (armVerts x_q ps₂) = τ.tail)
              [(κ, a)] x_q (τ.tail.headD x_q) else 0 := fun y w => by
      by_cases hadj : (restr G T).Adj y w
      · rw [if_pos hadj]
        have hrhs_eq : ∀ τ ∈ distViolSet G x_q S R,
            (if τ.headD x_q = w ∧ τ.tail.headD x_q = y then
              armSumK G d (fun ps₂ => ArmGood G pass R x_q ps₂ ∧ redPath (armVerts x_q ps₂) = τ.tail)
                [(κ, a)] x_q (τ.tail.headD x_q) else 0) =
            ((SCGen.opaths κ.ord κ.T x_q y).map fun Γ₁ =>
              if τ.headD x_q = w ∧ τ.tail.headD x_q = y ∧ Γ₁.length = a ∧
                ArmGood G pass R x_q [Γ₁] ∧ redPath (armVerts x_q [Γ₁]) = τ.tail
              then intW G d (bDisc κ.b κ.τ) Γ₁ else 0).sum := fun τ _ => by
          by_cases htw : τ.headD x_q = w ∧ τ.tail.headD x_q = y
          · rw [if_pos htw]
            conv_lhs => rw [htw.2]
            rw [arm_bad_armSumK_eq, arm_bad_armPaths_singleton_sum, if_pos hx_q,
              intW_sq_le_sum_filter]
            refine congrArg List.sum (List.map_congr_left fun Γ₁ _ => ?_)
            by_cases hl1 : Γ₁.length = a
            · rw [if_pos hl1]
              by_cases hc : ArmGood G pass R x_q [Γ₁] ∧ redPath (armVerts x_q [Γ₁]) = τ.tail
              · rw [if_pos hc, if_pos ⟨htw.1, htw.2, hl1, hc⟩]; simp [armWt]
              · rw [if_neg hc, if_neg (fun h => hc h.2.2.2)]
            · rw [if_neg hl1, if_neg (fun h => hl1 h.2.2.1)]
          · rw [if_neg htw]
            symm; refine List.sum_eq_zero fun v hv => ?_
            obtain ⟨Γ₁, -, rfl⟩ := List.mem_map.1 hv
            rw [if_neg (fun h => htw ⟨h.1, h.2.1⟩)]
        rw [sum_congr rfl hrhs_eq, arm_bad_finset_sum_list_map, intW_sq_le_sum_filter]
        refine List.sum_le_sum fun Γ₁ hΓ₁ => ?_
        by_cases hcond : Γ₁.length = a ∧ ArmGood G pass R x_q [Γ₁] ∧ pass w ∧
            (x_q :: Γ₁.map Prod.snd ++ [w]).Nodup ∧
            ¬ ArmRegular G pass R (x_q :: Γ₁.map Prod.snd ++ [w])
        · rw [if_pos hcond]
          obtain ⟨hΓlen, hgood_cur, hpw, hnd_w, hnot_reg⟩ := hcond
          have hpr := intW_sq_le_path_props hκ_good.2.2 y (κ.T.card + 1) κ.T x_q Γ₁ hΓ₁
          set τ := (x_q :: Γ₁.map Prod.snd ++ [w]).reverse
          have hτ_cons : τ = w :: (x_q :: Γ₁.map Prod.snd).reverse := by
            simp [τ, List.reverse_append]
          have hτ_tail : τ.tail = (x_q :: Γ₁.map Prod.snd).reverse := by rw [hτ_cons]; rfl
          have hred_eq : redPath (armVerts x_q [Γ₁]) = τ.tail := by
            have hv : armVerts x_q [Γ₁] = x_q :: Γ₁.map Prod.snd := by simp [armVerts]
            rw [hv, hτ_tail]
            exact arm_bad_redPath_of_nodup x_q (Γ₁.map Prod.snd) hpr.2.1
          have hτ_headD : τ.headD x_q = w := by rw [hτ_cons]; rfl
          have hgl : (x_q :: Γ₁.map Prod.snd).getLast (by simp) = y := by
            have := hpr.2.2.2
            rw [List.getLast?_eq_some_getLast (by simp)] at this
            exact Option.some.inj this
          have hτ_tail_headD : τ.tail.headD x_q = y := by
            rw [hτ_tail]
            have hhd : (x_q :: Γ₁.map Prod.snd).reverse.head? = some y := by
              rw [List.head?_reverse]; exact hpr.2.2.2
            cases hrc : (x_q :: Γ₁.map Prod.snd).reverse with
            | nil => rw [hrc] at hhd; simp at hhd
            | cons u t => rw [hrc] at hhd; simpa using hhd
          have hτ_mem : τ ∈ distViolSet G x_q S R := by
            have hlast : τ.getLast? = some x_q := by
              dsimp only [τ]
              rw [List.getLast?_reverse]; rfl
            have hch_fwd : (x_q :: Γ₁.map Prod.snd ++ [w]).IsChain G.Adj := by
              have hcons_eq : x_q :: Γ₁.map Prod.snd =
                  (x_q :: Γ₁.map Prod.snd).dropLast ++ [y] := by
                rw [← hgl]; exact (List.dropLast_append_getLast (by simp)).symm
              have h1 : ((x_q :: Γ₁.map Prod.snd).dropLast ++ [y]).IsChain G.Adj :=
                hcons_eq ▸ hpr.2.2.1
              have h2 : [y, w].IsChain G.Adj := by simp [hadj.1]
              have h3 := arm_bad_isChain_append (x_q :: Γ₁.map Prod.snd).dropLast [w] y h1 h2
              have h4 : (x_q :: Γ₁.map Prod.snd).dropLast ++ y :: [w] = x_q :: (Γ₁.map Prod.snd ++ [w]) := by
                rw [show y :: [w] = [y] ++ [w] from rfl, ← List.append_assoc, ← hcons_eq, List.cons_append]
              rwa [h4] at h3
            have hch_rev : τ.IsChain G.Adj :=
              List.isChain_reverse.2 (hch_fwd.imp fun _ _ h => h.symm)
            have hτ_len : τ.length = a + 2 := by simp [τ, hΓlen]
            have hreg_tail : ArmRegular G pass R τ.tail := by
              have := hgood_cur.1 (x_q :: Γ₁.map Prod.snd) (by simp [armPieces])
              rw [hτ_tail]
              exact arm_bad_armRegular_reverse this
            have hnot_dist : ¬ DistReg G R τ := by
              intro hd_τ
              have hall_pass : ∀ v ∈ τ, pass v := fun v hv => by
                rw [hτ_cons, List.mem_cons] at hv
                rcases hv with rfl | hv
                · exact hpw
                · exact hreg_tail.2.1 v (hτ_tail ▸ hv)
              have hreg_τ : ArmRegular G pass R τ := arm_bad_armRegular_iff.2 ⟨hall_pass, hd_τ⟩
              have hreg_fwd := arm_bad_armRegular_reverse hreg_τ
              simp only [τ, List.reverse_reverse] at hreg_fwd
              exact hnot_reg hreg_fwd
            simp only [distViolSet, mem_filter, Walks.mem_liveSet]
            exact ⟨⟨hlast, List.nodup_reverse.2 hnd_w, hch_rev⟩, by omega, by omega,
              (arm_bad_armRegular_iff.1 hreg_tail).2, hnot_dist⟩
          refine le_trans ?_ (single_le_sum (fun τ' _ => by
            split_ifs <;> [exact rd_intW_nonneg d hc_nn Γ₁; exact le_rfl]) hτ_mem)
          rw [if_pos ⟨hτ_headD, hτ_tail_headD, hΓlen, hgood_cur, hred_eq⟩]
        · rw [if_neg hcond]
          exact sum_nonneg fun _ _ => by split_ifs <;> [exact rd_intW_nonneg d hc_nn Γ₁; exact le_rfl]
      · rw [if_neg hadj]
        exact sum_nonneg fun τ _ => by
          split_ifs
          · unfold armSumK
            exact List.sum_nonneg fun v hv => by
              obtain ⟨ps, -, rfl⟩ := List.mem_map.1 hv
              exact armWt_nonneg G d [(κ, a)]
                (fun p hp v => by simp at hp; rw [hp]; exact (hκ_good.1 v).1) ps
          · exact le_rfl
    calc ∑ y, ∑ w, (if (restr G T).Adj y w then _ else 0)
        ≤ ∑ y, ∑ w, ∑ τ ∈ distViolSet G x_q S R,
            (if τ.headD x_q = w ∧ τ.tail.headD x_q = y then
              armSumK G d (fun ps₂ => ArmGood G pass R x_q ps₂ ∧ redPath (armVerts x_q ps₂) = τ.tail)
                [(κ, a)] x_q (τ.tail.headD x_q) else 0) :=
          sum_le_sum fun y _ => sum_le_sum fun w _ => hby_yw y w
      _ = ∑ τ ∈ distViolSet G x_q S R, ∑ w, ∑ y,
            (if τ.headD x_q = w ∧ τ.tail.headD x_q = y then
              armSumK G d (fun ps₂ => ArmGood G pass R x_q ps₂ ∧ redPath (armVerts x_q ps₂) = τ.tail)
                [(κ, a)] x_q (τ.tail.headD x_q) else 0) := by
          calc ∑ y, ∑ w, ∑ τ ∈ distViolSet G x_q S R, _
              = ∑ y, ∑ τ ∈ distViolSet G x_q S R, ∑ w, _ :=
                sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ τ ∈ distViolSet G x_q S R, ∑ y, ∑ w, _ := Finset.sum_comm
            _ = ∑ τ ∈ distViolSet G x_q S R, ∑ w, ∑ y, _ :=
                sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ τ ∈ distViolSet G x_q S R,
            armSumK G d (fun ps₂ => ArmGood G pass R x_q ps₂ ∧ redPath (armVerts x_q ps₂) = τ.tail)
              [(κ, a)] x_q (τ.tail.headD x_q) := by
          refine sum_congr rfl fun τ _ => ?_
          simp_rw [ite_and]; simp
  · rw [if_neg hx_q]
    refine mul_nonneg (by positivity) (sum_nonneg fun τ _ => List.sum_nonneg fun v hv => ?_)
    obtain ⟨ps, -, rfl⟩ := List.mem_map.1 hv
    exact armWt_nonneg G d [(κ, a)]
      (fun p hp v => by simp at hp; rw [hp]; exact (hκ_good.1 v).1) ps

/-- Pointwise-in-`r` bound on `arm_bad_T2`. -/
private lemma arm_bad_T2_pointwise {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd1 : 1 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) {T : Finset V} {b : V → ℝ}
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {cI CI : ℝ} (hcI : 0 < cI) (hCI : 0 ≤ CI)
    (hI : ∀ (κ : DescCfg V) (x : V), κ.Valid G d x → ∀ (l : ℕ) (f : V → ℝ),
      (∑ z, intRow G d κ x l z * f z) ^ 2 ≤
        CI * Real.exp (-(cI * min κ.τ 1 * l)) * ∑ z, Walks.greenLen G d l x z * f z ^ 2)
    {j k : ℕ} (hk : k ≤ j + 1) (σ : List (ℕ × ℕ)) (m : ℕ)
    (pass : V → Prop) (R S : ℕ) (i : V)
    {r : List (Finset V)} (hlen_r : r.length = k)
    {q : ℕ} (hq : q < σ.length + 1) {a : ℕ} (ha : a < arm_bad_lOf σ m q)
    (haS : a + 2 ≤ S) :
    let C_I' := max 1 (Real.sqrt (2 * CI))
    let t_k := SCClock.gridT (epsJ δ (j + 1)) k
    let k_q := if h : q < σ.length then (σ[q]'h).1 else k
    let m_dec := if q < σ.length then m else m - 1 - a
    arm_bad_T2 G T b δ d j pass R σ m i r q a ≤
      (d : ℝ) ^ 2 * (d : ℝ)⁻¹ * (C_I' ^ (σ.length + 1) * Real.exp (-(cI / 2 * t_k * m_dec))) *
        ∑ x_q,
          armSumK G d (fun ps₁ => ArmGood G pass R i ps₁) ((armChain G T b δ j σ r m).take q) i x_q *
          ∑ τ ∈ distViolSet G x_q S R,
            armSumK G d (fun ps₂ => ArmGood G pass R x_q ps₂ ∧ redPath (armVerts x_q ps₂) = τ.tail)
              (armChain G T b δ j [] (recPre r k_q) a) x_q (τ.tail.headD x_q) := by
  intro C_I' t_k k_q m_dec
  set L := armChain G T b δ j σ r m
  have hqL : q < L.length := by simp [L, armChain, rdnLCh]; omega
  set L_before := L.take q
  set p_q := L[q]'hqL
  have hL_sub : ∀ p ∈ L, p.1.T ⊆ T ∧ SCGen.IsSlotOrder G p.1.ord :=
    arm_bad_armChain_sub_ord σ r m
  have hL_good : ∀ p ∈ L, RdnLGood G d p.1 := arm_bad_armChain_good hb hδ0 j σ r m
  have hpq_sub : p_q.1.T ⊆ T := (hL_sub p_q (List.getElem_mem hqL)).1
  have hpq_good : RdnLGood G d p_q.1 := hL_good p_q (List.getElem_mem hqL)
  have hLb_wt_nn : ∀ ps₁, 0 ≤ armWt G d L_before ps₁ := fun ps₁ =>
    armWt_nonneg G d L_before (fun p hp v => (hL_good p (List.mem_of_mem_take hp)).1 v |>.1) ps₁
  set B_after := if q < σ.length then
    C_I' ^ (σ.length - q) * Real.exp (-(cI / 2 * t_k * m)) else 1
  have hBa_nn : 0 ≤ B_after := by unfold B_after; split_ifs <;> positivity
  set B_suf := Real.sqrt (2 * CI) * Real.exp (-(cI / 2 * min p_q.1.τ 1 * (p_q.2 - 1 - a : ℕ)))
  have hprod_le : B_suf * B_after ≤ C_I' ^ (σ.length + 1) * Real.exp (-(cI / 2 * t_k * m_dec)) :=
    arm_bad_suf_mul_after_le hb hδ0 hδ1 hcI hCI hk σ m hlen_r hq a
  have hpq_kap : p_q.1 = rdKappa G T b δ j (rdOrd G) (recPre r k_q) :=
    arm_bad_armChain_getElem_fst σ m hlen_r hq
  have hLcur_eq : [(p_q.1, a)] = armChain G T b δ j [] (recPre r k_q) a := by
    simp [armChain, rdnLCh, hpq_kap]
  have hT2_step1 := arm_bad_T2_step1 (T := T) hd1 hdeg hb hδ0 hδ1 hcI hCI hI hk pass R σ m i hlen_r hq ha
  have hsum_nn_before : ∀ x_q, 0 ≤ armSumK G d (fun ps₁ => ArmGood G pass R i ps₁) L_before i x_q :=
    fun x_q => List.sum_nonneg fun v hv => by
      obtain ⟨ps₁, -, rfl⟩ := List.mem_map.1 hv; exact hLb_wt_nn ps₁
  let G_inner : V → ℝ := fun x_q =>
    armSumK G d (fun ps₁ => ArmGood G pass R i ps₁) L_before i x_q *
      ∑ τ ∈ distViolSet G x_q S R,
        armSumK G d (fun ps₂ => ArmGood G pass R x_q ps₂ ∧ redPath (armVerts x_q ps₂) = τ.tail)
          (armChain G T b δ j [] (recPre r k_q) a) x_q (τ.tail.headD x_q)
  have hsum_nn_tot : 0 ≤ ∑ x_q, G_inner x_q :=
    sum_nonneg fun x_q _ => mul_nonneg (hsum_nn_before x_q) (sum_nonneg fun τ _ =>
      List.sum_nonneg fun v hv => by
        obtain ⟨ps₂, -, rfl⟩ := List.mem_map.1 hv
        exact armWt_nonneg G d _ (fun p hp v =>
          (arm_bad_armChain_good hb hδ0 j [] (recPre r k_q) a p hp).1 v |>.1) ps₂)
  refine hT2_step1.trans ?_
  have hrew : ∀ x_q, armSumK G d (fun ps₁ => ArmGood G pass R i ps₁) L_before i x_q *
        ((d : ℝ) ^ 2 * (d : ℝ)⁻¹ * B_suf *
          ∑ τ ∈ distViolSet G x_q S R,
            armSumK G d (fun ps₂ => ArmGood G pass R x_q ps₂ ∧ redPath (armVerts x_q ps₂) = τ.tail)
              (armChain G T b δ j [] (recPre r k_q) a) x_q (τ.tail.headD x_q)) =
      (d : ℝ) ^ 2 * (d : ℝ)⁻¹ * B_suf * G_inner x_q := fun x_q => by
    dsimp only [G_inner]; ring
  calc B_after * ∑ x_q, _
      ≤ B_after * ∑ x_q, ((d : ℝ) ^ 2 * (d : ℝ)⁻¹ * B_suf * G_inner x_q) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun x_q _ => ?_) hBa_nn
        rw [← hrew x_q]
        refine mul_le_mul_of_nonneg_left ?_ (hsum_nn_before x_q)
        have hpb := arm_bad_T2_piece_bd hd1 hdeg hCI hI hpq_sub hpq_good pass R S a (p_q.2 - 1 - a) haS x_q
        rwa [hLcur_eq] at hpb
    _ = (d : ℝ) ^ 2 * (d : ℝ)⁻¹ * (B_suf * B_after) * ∑ x_q, G_inner x_q := by
        rw [← Finset.mul_sum]; ring
    _ ≤ (d : ℝ) ^ 2 * (d : ℝ)⁻¹ * (C_I' ^ (σ.length + 1) * Real.exp (-(cI / 2 * t_k * m_dec))) *
          ∑ x_q, G_inner x_q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_le (by positivity)) hsum_nn_tot

/-- Partitioning `armSumK (ArmGood)` over `L.take q` (`1 ≤ q ≤ σ.length`) by its reduced path `ρ₁`. -/
private lemma arm_bad_part_before {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {T : Finset V} {b : V → ℝ}
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) {δ : ℝ} (hδ0 : 0 ≤ δ)
    {j k : ℕ} {σ : List (ℕ × ℕ)} (hσ : ShapeOK k σ) (m : ℕ)
    (pass : V → Prop) (R S : ℕ) (i : V)
    {r : List (Finset V)} (hlen_r : r.length = k)
    {q : ℕ} (hq1 : 1 ≤ q) (hq2 : q ≤ σ.length)
    (harmLen_prev : armLen (σ.take (q - 1)) (σ[q - 1]'(by omega)).2 ≤ S) (x_q : V) :
    have hqm : q - 1 < σ.length := by omega
    let k_prev := (σ[q - 1]'hqm).1
    let l_prev := (σ[q - 1]'hqm).2
    let R1 := (Walks.liveSet (restr G T) i).filter (fun ρ => ρ.head? = some x_q ∧ ρ.length ≤ S + 1)
    armSumK G d (fun ps₁ => ArmGood G pass R i ps₁) ((armChain G T b δ j σ r m).take q) i x_q ≤
      ∑ ρ₁ ∈ R1,
        armSumK G d (fun ps₁ => ArmGood G pass R i ps₁ ∧ redPath (armVerts i ps₁) = ρ₁)
          (armChain G T b δ j (σ.take (q - 1)) (recPre r k_prev) l_prev) i x_q := by
  intro hqm k_prev l_prev R1
  rw [arm_bad_armChain_take_pred hσ hlen_r hq1 hq2]
  set L1 := armChain G T b δ j (σ.take (q - 1)) (recPre r k_prev) l_prev
  have hL1_sub : ∀ p ∈ L1, p.1.T ⊆ T ∧ SCGen.IsSlotOrder G p.1.ord :=
    arm_bad_armChain_sub_ord _ _ _
  have hL1_wt_nn : ∀ ps, 0 ≤ armWt G d L1 ps := fun ps =>
    armWt_nonneg G d L1 (fun p hp v => (arm_bad_armChain_good hb hδ0 j _ _ _ p hp).1 v |>.1) ps
  simp_rw [arm_bad_armSumK_eq]
  rw [arm_bad_finset_sum_list_map]
  refine List.sum_le_sum fun ps₁ hps₁ => ?_
  by_cases hgood1 : ArmGood G pass R i ps₁
  · rw [if_pos hgood1]
    set ρ₁ := redPath (armVerts i ps₁)
    have hpr := arm_bad_armPaths_props T L1 hL1_sub i x_q ps₁ hps₁
    have hvp := arm_bad_redPath_props i (ps₁.flatMap fun Γ => Γ.map Prod.snd) hpr.2.2.2
    have hρ_reg : ArmRegular G pass R ρ₁ := by
      have := hgood1.2 (armVerts i ps₁).length (by simp [armVerts]) le_rfl
      simpa [ρ₁] using this
    have hρ_head : ρ₁.head? = some x_q := by
      have hgl : (ps₁.flatMap fun Γ => Γ.map Prod.snd).getLast?.getD i = x_q := by
        have h1 := arm_bad_armVerts_getLast? i ps₁
        rw [hpr.2.1] at h1
        unfold armVerts at h1
        cases hfl : ps₁.flatMap (fun Γ => Γ.map Prod.snd) with
        | nil => rw [hfl] at h1; simpa using h1
        | cons a t =>
          rw [hfl, List.getLast?_cons_of_ne_nil (by simp)] at h1
          simp [h1]
      simpa [ρ₁, armVerts, hgl] using hvp.1
    have hρ_len : ρ₁.length ≤ S + 1 := by
      have h1 : (armVerts i ps₁).length = 1 + (L1.map Prod.snd).sum := by
        rw [arm_bad_armVerts_length, hpr.1]
      have h2 : (L1.map Prod.snd).sum = ((σ.take (q - 1)).map Prod.snd).sum + l_prev := by
        simp [L1, armChain, rdnLCh, List.map_map, Function.comp_def]
      have h3 : ρ₁.length ≤ (armVerts i ps₁).length := hvp.2.2.2
      unfold armLen at harmLen_prev
      omega
    have hρ_mem : ρ₁ ∈ R1 := by
      rw [mem_filter, Walks.mem_liveSet]
      exact ⟨⟨hvp.2.1, hρ_reg.1, hvp.2.2.1⟩, hρ_head, hρ_len⟩
    refine le_trans ?_ (single_le_sum (fun ρ' _ => by
      split_ifs <;> [exact hL1_wt_nn ps₁; exact le_rfl]) hρ_mem)
    rw [if_pos ⟨hgood1, rfl⟩]
  · rw [if_neg hgood1]
    exact sum_nonneg fun _ _ => by split_ifs <;> [exact hL1_wt_nn ps₁; exact le_rfl]

/-- Averaged Case-2 bound over `r ∈ (rdM G T b δ j).recs k` (handles `q = 0` and `1 ≤ q ≤ σ.length`). -/
private lemma arm_bad_T2_avg {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) {T : Finset V} {b : V → ℝ}
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {cI CI : ℝ} (hcI : 0 < cI) (hCI : 0 ≤ CI)
    (hI : ∀ (κ : DescCfg V) (x : V), κ.Valid G d x → ∀ (l : ℕ) (f : V → ℝ),
      (∑ z, intRow G d κ x l z * f z) ^ 2 ≤
        CI * Real.exp (-(cI * min κ.τ 1 * l)) * ∑ z, Walks.greenLen G d l x z * f z ^ 2)
    {c c_p C_p s₀ : ℝ} {D₁ C₁ D D' : ℕ} (hc_p : 0 < c_p) (hC_p : 0 ≤ C_p)
    {j k : ℕ} (hk : k ≤ j + 1) {σ : List (ℕ × ℕ)} (hσ : ShapeOK k σ) (m s S : ℕ) (i : V)
    {q : ℕ} (hq : q < σ.length + 1) {a : ℕ} (ha : a < arm_bad_lOf σ m q)
    (harmLen_le : armLen σ m ≤ S) (haS : a + 2 ≤ S)
    (hcomb_exp :
      let t_k := SCClock.gridT (epsJ δ (j + 1)) k
      let k_q := if h : q < σ.length then (σ[q]'h).1 else k
      let m_dec := if q < σ.length then m else m - 1 - a
      Real.exp (-(cI / 2 * t_k * (m_dec : ℝ))) *
        Real.exp (-(c_p * SCClock.gridT (epsJ δ (j + 1)) k_q * (a : ℝ))) ≤
        Real.exp (2 * c * s₀) * Real.exp (-(c * t_k * s)))
    (hpre_j : ∀ k' : ℕ, k' ≤ j + 1 → ∀ σ' : List (ℕ × ℕ), ShapeOK k' σ' →
      ∀ (m' S' : ℕ), armLen σ' m' ≤ S' → ∀ (x z : V) (ρ : List V),
        ∑ r ∈ (rdM G T b δ j).recs k', (rdM G T b δ j).recordProb r *
            armSumK G d (fun ps => ArmGood G (armPass G T d i S' D D') (armR C₁ S') x ps ∧
              redPath (armVerts x ps) = ρ) (armChain G T b δ j σ' r m') x z ^ 2 ≤
          (armFac C_p D₁ σ' * Real.exp (-(c_p * SCClock.gridT (epsJ δ (j + 1)) k' * m')) *
            ((d : ℝ)⁻¹) ^ (ρ.length - 1)) ^ 2) :
    let M := rdM G T b δ j
    let C_I' := max 1 (Real.sqrt (2 * CI))
    let C_p' := max 1 C_p
    let t_k := SCClock.gridT (epsJ δ (j + 1)) k
    let pass := armPass G T d i S D D'
    let R := armR C₁ S
    ∑ r ∈ M.recs k, M.recordProb r * arm_bad_T2 G T b δ d j pass R σ m i r q a ≤
      2 * (d : ℝ) ^ 2 * Real.exp (2 * c * s₀) * (armFac C_p' D₁ σ * C_I' ^ (σ.length + 1)) *
        Real.exp (-(c * t_k * s)) * (d : ℝ) ^ (R + 1) * armCost G T d C₁ D D' i S := by
  intro M C_I' C_p' t_k pass R
  have hd1 : 1 ≤ d := by omega
  have hM : M.Valid := rdM_valid (fun v => (hb v).1) hδ0 j
  have hCp'1 : 1 ≤ C_p' := le_max_left _ _
  let k_q := if h : q < σ.length then (σ[q]'h).1 else k
  let m_dec := if q < σ.length then m else m - 1 - a
  have hk_q_le_k : k_q ≤ k := by
    by_cases hqlt : q < σ.length
    · simp only [k_q, dif_pos hqlt]; exact (hσ.1 _ (List.getElem_mem hqlt)).le
    · simp only [k_q, dif_neg hqlt]; exact le_rfl
  have hk_q_le : k_q ≤ j + 1 := hk_q_le_k.trans hk
  have harmLen_nil : armLen [] a ≤ S := by
    unfold armLen; simp only [List.length_nil, List.map_nil, List.sum_nil]; omega
  have hT2_r : ∀ r ∈ M.recs k, arm_bad_T2 G T b δ d j pass R σ m i r q a ≤
      (d : ℝ) ^ 2 * (d : ℝ)⁻¹ * (C_I' ^ (σ.length + 1) * Real.exp (-(cI / 2 * t_k * m_dec))) *
        ∑ x_q,
          armSumK G d (fun ps₁ => ArmGood G pass R i ps₁) ((armChain G T b δ j σ r m).take q) i x_q *
          ∑ τ ∈ distViolSet G x_q S R,
            armSumK G d (fun ps₂ => ArmGood G pass R x_q ps₂ ∧ redPath (armVerts x_q ps₂) = τ.tail)
              (armChain G T b δ j [] (recPre r k_q) a) x_q (τ.tail.headD x_q) := fun r hr =>
    arm_bad_T2_pointwise hd1 hdeg hb hδ0 hδ1 hcI hCI hI hk σ m pass R S i
      (SCClock.ClockData.length_of_mem_recs hr) hq ha haS
  have hpre_nil_bd : ∀ (x_q : V) (τ : List V), τ ∈ distViolSet G x_q S R →
      Real.sqrt (∑ r ∈ M.recs k, M.recordProb r *
        armSumK G d (fun ps₂ => ArmGood G pass R x_q ps₂ ∧ redPath (armVerts x_q ps₂) = τ.tail)
          (armChain G T b δ j [] (recPre r k_q) a) x_q (τ.tail.headD x_q) ^ 2) ≤
        armFac C_p' D₁ [] * Real.exp (-(c_p * SCClock.gridT (epsJ δ (j + 1)) k_q * a)) *
          ((d : ℝ)⁻¹) ^ (τ.tail.length - 1) := fun x_q τ _ => by
    rw [arm_bad_sum_recs_recPre hM hk_q_le_k (fun r' =>
      armSumK G d (fun ps₂ => ArmGood G pass R x_q ps₂ ∧ redPath (armVerts x_q ps₂) = τ.tail)
        (armChain G T b δ j [] r' a) x_q (τ.tail.headD x_q) ^ 2)]
    have hpre := hpre_j k_q hk_q_le [] ⟨by simp, by simp⟩ a S harmLen_nil x_q (τ.tail.headD x_q) τ.tail
    have hfac_nil : armFac C_p D₁ [] ≤ armFac C_p' D₁ [] := by unfold armFac; simp [C_p']
    calc Real.sqrt _ ≤ Real.sqrt ((armFac C_p D₁ [] *
            Real.exp (-(c_p * SCClock.gridT (epsJ δ (j + 1)) k_q * a)) *
            ((d : ℝ)⁻¹) ^ (τ.tail.length - 1)) ^ 2) := Real.sqrt_le_sqrt hpre
      _ = armFac C_p D₁ [] *
            Real.exp (-(c_p * SCClock.gridT (epsJ δ (j + 1)) k_q * a)) *
            ((d : ℝ)⁻¹) ^ (τ.tail.length - 1) :=
          Real.sqrt_sq (by unfold armFac; simp; positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hfac_nil (Real.exp_pos _).le) (by positivity)
  have hpow_tail : ∀ (x_q : V) (τ : List V), τ ∈ distViolSet G x_q S R →
      (d : ℝ)⁻¹ * ((d : ℝ)⁻¹) ^ (τ.tail.length - 1) = ((d : ℝ)⁻¹) ^ (τ.length - 1) := fun x_q τ hτ => by
    have hlen2 : 2 ≤ τ.length := (mem_filter.1 hτ).2.1
    have htlen : τ.tail.length = τ.length - 1 := List.length_tail
    rw [htlen, ← pow_succ', show τ.length - 1 - 1 + 1 = τ.length - 1 by omega]
  have hfac_nn : 0 ≤ armFac C_p' D₁ σ := by
    unfold armFac; exact mul_nonneg (by positivity) (rdn_lls_prod_nonneg _ (fun _ => by positivity) _)
  rcases Nat.eq_zero_or_pos q with rfl | hq_pos
  · -- Subcase `q = 0`: `L_before = []`, only `x_q = i` contributes
    have htake0 : ∀ r (x_q : V),
        armSumK G d (fun ps₁ => ArmGood G pass R i ps₁) ((armChain G T b δ j σ r m).take 0) i x_q ≤
          if x_q = i then 1 else 0 := fun r x_q => by
      rw [List.take_zero, arm_bad_armSumK_eq]
      simp only [armPaths]
      by_cases hx : x_q = i
      · rw [if_pos hx, if_pos hx.symm, List.map_singleton, List.sum_singleton]
        split_ifs <;> simp [armWt]
      · rw [if_neg hx, if_neg (Ne.symm hx), List.map_nil, List.sum_nil]
    have hT2_0 : ∀ r ∈ M.recs k, arm_bad_T2 G T b δ d j pass R σ m i r 0 a ≤
        (d : ℝ) ^ 2 * (d : ℝ)⁻¹ * (C_I' ^ (σ.length + 1) * Real.exp (-(cI / 2 * t_k * m_dec))) *
          ∑ τ ∈ distViolSet G i S R,
            armSumK G d (fun ps₂ => ArmGood G pass R i ps₂ ∧ redPath (armVerts i ps₂) = τ.tail)
              (armChain G T b δ j [] (recPre r k_q) a) i (τ.tail.headD i) := fun r hr => by
      refine (hT2_r r hr).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      calc ∑ x_q, armSumK G d (fun ps₁ => ArmGood G pass R i ps₁) ((armChain G T b δ j σ r m).take 0) i x_q *
            ∑ τ ∈ distViolSet G x_q S R, _
          ≤ ∑ x_q, (if x_q = i then (1 : ℝ) else 0) * ∑ τ ∈ distViolSet G x_q S R, _ :=
            sum_le_sum fun x_q _ => mul_le_mul_of_nonneg_right (htake0 r x_q)
              (sum_nonneg fun τ _ => List.sum_nonneg fun v hv => by
                obtain ⟨ps₂, -, rfl⟩ := List.mem_map.1 hv
                exact armWt_nonneg G d _ (fun p hp v =>
                  (arm_bad_armChain_good hb hδ0 j [] (recPre r k_q) a p hp).1 v |>.1) ps₂)
        _ = ∑ τ ∈ distViolSet G i S R,
              armSumK G d (fun ps₂ => ArmGood G pass R i ps₂ ∧ redPath (armVerts i ps₂) = τ.tail)
                (armChain G T b δ j [] (recPre r k_q) a) i (τ.tail.headD i) := by
            simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            rfl
    have hre0 : ∀ (c₀ : ℝ) (f : List (Finset V) → List V → ℝ),
        ∑ r ∈ M.recs k, M.recordProb r * (c₀ * ∑ τ ∈ distViolSet G i S R, f r τ) =
        c₀ * ∑ τ ∈ distViolSet G i S R, ∑ r ∈ M.recs k, M.recordProb r * f r τ := by
      intro c₀ f
      have hterm : ∀ r, M.recordProb r * (c₀ * ∑ τ ∈ distViolSet G i S R, f r τ) =
          c₀ * ∑ τ ∈ distViolSet G i S R, M.recordProb r * f r τ := fun r => by
        rw [mul_left_comm]; congr 1; exact Finset.mul_sum _ _ _
      simp_rw [hterm]
      rw [← Finset.mul_sum]
      congr 1; exact Finset.sum_comm
    have havg : ∑ r ∈ M.recs k, M.recordProb r * arm_bad_T2 G T b δ d j pass R σ m i r 0 a ≤
        (d : ℝ) ^ 2 * (d : ℝ)⁻¹ * (C_I' ^ (σ.length + 1) * Real.exp (-(cI / 2 * t_k * m_dec))) *
          ∑ τ ∈ distViolSet G i S R,
            ∑ r ∈ M.recs k, M.recordProb r *
              armSumK G d (fun ps₂ => ArmGood G pass R i ps₂ ∧ redPath (armVerts i ps₂) = τ.tail)
                (armChain G T b δ j [] (recPre r k_q) a) i (τ.tail.headD i) := by
      calc ∑ r ∈ M.recs k, M.recordProb r * arm_bad_T2 G T b δ d j pass R σ m i r 0 a
          ≤ ∑ r ∈ M.recs k, M.recordProb r * ((d : ℝ) ^ 2 * (d : ℝ)⁻¹ *
              (C_I' ^ (σ.length + 1) * Real.exp (-(cI / 2 * t_k * m_dec))) *
              ∑ τ ∈ distViolSet G i S R, _) :=
            sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (hT2_0 r hr)
              (SCClock.ClockData.recordProb_nonneg hM r)
        _ = _ := hre0 _ _
    have hfac_0 : armFac C_p' D₁ [] ≤ armFac C_p' D₁ σ := by
      simpa using arm_bad_armFac_take_le hCp'1 D₁ σ 0
    have hdv_i : (d : ℝ)⁻¹ * ∑ τ ∈ distViolSet G i S R, ((d : ℝ)⁻¹) ^ (τ.tail.length - 1) ≤
        2 * (d : ℝ) ^ (R + 1) * armCost G T d C₁ D D' i S := by
      rw [Finset.mul_sum, sum_congr rfl (fun τ hτ => hpow_tail i τ hτ)]
      exact (arm_bad_distviol_bound hd hdeg i S R).trans
        (mul_le_mul_of_nonneg_left (arm_bad_bFail_le_armCost T hd1 hdeg C₁ D D' i S) (by positivity))
    refine havg.trans ?_
    calc (d : ℝ) ^ 2 * (d : ℝ)⁻¹ * (C_I' ^ (σ.length + 1) * Real.exp (-(cI / 2 * t_k * m_dec))) *
          ∑ τ ∈ distViolSet G i S R, _
        ≤ (d : ℝ) ^ 2 * (d : ℝ)⁻¹ * (C_I' ^ (σ.length + 1) * Real.exp (-(cI / 2 * t_k * m_dec))) *
            ∑ τ ∈ distViolSet G i S R, (armFac C_p' D₁ σ *
              Real.exp (-(c_p * SCClock.gridT (epsJ δ (j + 1)) k_q * a)) *
              ((d : ℝ)⁻¹) ^ (τ.tail.length - 1)) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun τ hτ =>
            (arm_bad_l1_le_sqrt_l2 hM k _).trans ((hpre_nil_bd i τ hτ).trans
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac_0 (Real.exp_pos _).le)
                (by positivity)))) (by positivity)
      _ = (d : ℝ) ^ 2 * (armFac C_p' D₁ σ * C_I' ^ (σ.length + 1)) *
            (Real.exp (-(cI / 2 * t_k * m_dec)) *
              Real.exp (-(c_p * SCClock.gridT (epsJ δ (j + 1)) k_q * a))) *
            ((d : ℝ)⁻¹ * ∑ τ ∈ distViolSet G i S R, ((d : ℝ)⁻¹) ^ (τ.tail.length - 1)) := by
          simp_rw [← Finset.mul_sum]; ring
      _ ≤ (d : ℝ) ^ 2 * (armFac C_p' D₁ σ * C_I' ^ (σ.length + 1)) *
            (Real.exp (2 * c * s₀) * Real.exp (-(c * t_k * s))) *
            (2 * (d : ℝ) ^ (R + 1) * armCost G T d C₁ D D' i S) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hcomb_exp (by positivity)) hdv_i
            (mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)) (by positivity)
      _ = _ := by ring
  · -- Subcase `1 ≤ q ≤ σ.length`: Cauchy–Schwarz over `r` with `H_pre` on both portions
    have hq1 : 1 ≤ q := hq_pos
    have hq2 : q ≤ σ.length := by omega
    have hqm : q - 1 < σ.length := by omega
    set k_prev := (σ[q - 1]'hqm).1
    set l_prev := (σ[q - 1]'hqm).2
    have hk_prev_le_k : k_prev ≤ k := (hσ.1 _ (List.getElem_mem hqm)).le
    have hk_prev_le : k_prev ≤ j + 1 := hk_prev_le_k.trans hk
    have hσ_prev_ok : ShapeOK k_prev (σ.take (q - 1)) := arm_bad_shapeOK_take hσ hqm
    have harmLen_prev : armLen (σ.take (q - 1)) l_prev ≤ S :=
      (arm_bad_armLen_pred_le σ m hq1 hq2).trans harmLen_le
    let R1 : V → Finset (List V) := fun x_q =>
      (Walks.liveSet (restr G T) i).filter (fun ρ => ρ.head? = some x_q ∧ ρ.length ≤ S + 1)
    have hpre_prev_bd : ∀ (x_q : V) (ρ₁ : List V),
        Real.sqrt (∑ r ∈ M.recs k, M.recordProb r *
          armSumK G d (fun ps₁ => ArmGood G pass R i ps₁ ∧ redPath (armVerts i ps₁) = ρ₁)
            (armChain G T b δ j (σ.take (q - 1)) (recPre r k_prev) l_prev) i x_q ^ 2) ≤
          armFac C_p' D₁ (σ.take (q - 1)) * ((d : ℝ)⁻¹) ^ (ρ₁.length - 1) := fun x_q ρ₁ => by
      rw [arm_bad_sum_recs_recPre hM hk_prev_le_k (fun r' =>
        armSumK G d (fun ps₁ => ArmGood G pass R i ps₁ ∧ redPath (armVerts i ps₁) = ρ₁)
          (armChain G T b δ j (σ.take (q - 1)) r' l_prev) i x_q ^ 2)]
      have hpre := hpre_j k_prev hk_prev_le (σ.take (q - 1)) hσ_prev_ok l_prev S harmLen_prev i x_q ρ₁
      have hexp1 : Real.exp (-(c_p * SCClock.gridT (epsJ δ (j + 1)) k_prev * (l_prev : ℝ))) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have := rd_gridT_nonneg hδ0 j k_prev
        nlinarith [mul_nonneg hc_p.le this, Nat.cast_nonneg (α := ℝ) l_prev]
      have hfac_mono : armFac C_p D₁ (σ.take (q - 1)) ≤ armFac C_p' D₁ (σ.take (q - 1)) := by
        unfold armFac
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hC_p (le_max_right 1 C_p) _)
          (rdn_lls_prod_nonneg _ (fun _ => by positivity) _)
      calc Real.sqrt _ ≤ Real.sqrt ((armFac C_p D₁ (σ.take (q - 1)) *
              Real.exp (-(c_p * SCClock.gridT (epsJ δ (j + 1)) k_prev * l_prev)) *
              ((d : ℝ)⁻¹) ^ (ρ₁.length - 1)) ^ 2) := Real.sqrt_le_sqrt hpre
        _ = armFac C_p D₁ (σ.take (q - 1)) *
              Real.exp (-(c_p * SCClock.gridT (epsJ δ (j + 1)) k_prev * l_prev)) *
              ((d : ℝ)⁻¹) ^ (ρ₁.length - 1) :=
            Real.sqrt_sq (by
              unfold armFac
              exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hC_p _)
                (rdn_lls_prod_nonneg _ (fun _ => by positivity) _)) (Real.exp_pos _).le)
                (by positivity))
        _ ≤ armFac C_p' D₁ (σ.take (q - 1)) * 1 * ((d : ℝ)⁻¹) ^ (ρ₁.length - 1) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hfac_mono hexp1 (Real.exp_pos _).le (by
                unfold armFac; exact mul_nonneg (by positivity)
                  (rdn_lls_prod_nonneg _ (fun _ => by positivity) _))) (by positivity)
        _ = armFac C_p' D₁ (σ.take (q - 1)) * ((d : ℝ)⁻¹) ^ (ρ₁.length - 1) := by rw [mul_one]
    have hre_pos : ∀ (c₀ : ℝ) (f : List (Finset V) → V → List V → List V → ℝ),
        ∑ r ∈ M.recs k, M.recordProb r *
          (c₀ * ∑ x_q, ∑ ρ₁ ∈ R1 x_q, ∑ τ ∈ distViolSet G x_q S R, f r x_q ρ₁ τ) =
        c₀ * ∑ x_q, ∑ ρ₁ ∈ R1 x_q, ∑ τ ∈ distViolSet G x_q S R,
          ∑ r ∈ M.recs k, M.recordProb r * f r x_q ρ₁ τ := by
      intro c₀ f
      have hterm : ∀ r, M.recordProb r *
            (c₀ * ∑ x_q, ∑ ρ₁ ∈ R1 x_q, ∑ τ ∈ distViolSet G x_q S R, f r x_q ρ₁ τ) =
          c₀ * ∑ x_q, ∑ ρ₁ ∈ R1 x_q, ∑ τ ∈ distViolSet G x_q S R, M.recordProb r * f r x_q ρ₁ τ :=
        fun r => by rw [mul_left_comm]; congr 1; simp_rw [Finset.mul_sum]
      simp_rw [hterm]
      rw [← Finset.mul_sum]; congr 1
      rw [Finset.sum_comm]
      refine sum_congr rfl fun x_q _ => ?_
      rw [Finset.sum_comm]
      exact sum_congr rfl fun ρ₁ _ => Finset.sum_comm
    have havg : ∑ r ∈ M.recs k, M.recordProb r * arm_bad_T2 G T b δ d j pass R σ m i r q a ≤
        (d : ℝ) ^ 2 * (d : ℝ)⁻¹ * (C_I' ^ (σ.length + 1) * Real.exp (-(cI / 2 * t_k * m_dec))) *
          ∑ x_q, ∑ ρ₁ ∈ R1 x_q, ∑ τ ∈ distViolSet G x_q S R,
            ∑ r ∈ M.recs k, M.recordProb r *
              (armSumK G d (fun ps₁ => ArmGood G pass R i ps₁ ∧ redPath (armVerts i ps₁) = ρ₁)
                  (armChain G T b δ j (σ.take (q - 1)) (recPre r k_prev) l_prev) i x_q *
               armSumK G d (fun ps₂ => ArmGood G pass R x_q ps₂ ∧ redPath (armVerts x_q ps₂) = τ.tail)
                  (armChain G T b δ j [] (recPre r k_q) a) x_q (τ.tail.headD x_q)) := by
      calc ∑ r ∈ M.recs k, M.recordProb r * arm_bad_T2 G T b δ d j pass R σ m i r q a
          ≤ ∑ r ∈ M.recs k, M.recordProb r * ((d : ℝ) ^ 2 * (d : ℝ)⁻¹ *
              (C_I' ^ (σ.length + 1) * Real.exp (-(cI / 2 * t_k * m_dec))) *
              ∑ x_q, (∑ ρ₁ ∈ R1 x_q, armSumK G d (fun ps₁ => ArmGood G pass R i ps₁ ∧
                  redPath (armVerts i ps₁) = ρ₁)
                  (armChain G T b δ j (σ.take (q - 1)) (recPre r k_prev) l_prev) i x_q) *
                (∑ τ ∈ distViolSet G x_q S R, armSumK G d (fun ps₂ => ArmGood G pass R x_q ps₂ ∧
                  redPath (armVerts x_q ps₂) = τ.tail)
                  (armChain G T b δ j [] (recPre r k_q) a) x_q (τ.tail.headD x_q))) := by
            refine sum_le_sum fun r hr => mul_le_mul_of_nonneg_left ?_
              (SCClock.ClockData.recordProb_nonneg hM r)
            refine (hT2_r r hr).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
            refine sum_le_sum fun x_q _ => mul_le_mul_of_nonneg_right
              (arm_bad_part_before hb hδ0 hσ m pass R S i
                (SCClock.ClockData.length_of_mem_recs hr) hq1 hq2 harmLen_prev x_q) ?_
            exact sum_nonneg fun τ _ => List.sum_nonneg fun v hv => by
              obtain ⟨ps₂, -, rfl⟩ := List.mem_map.1 hv
              exact armWt_nonneg G d _ (fun p hp v =>
                (arm_bad_armChain_good hb hδ0 j [] (recPre r k_q) a p hp).1 v |>.1) ps₂
        _ = ∑ r ∈ M.recs k, M.recordProb r * ((d : ℝ) ^ 2 * (d : ℝ)⁻¹ *
              (C_I' ^ (σ.length + 1) * Real.exp (-(cI / 2 * t_k * m_dec))) *
              ∑ x_q, ∑ ρ₁ ∈ R1 x_q, ∑ τ ∈ distViolSet G x_q S R,
                (armSumK G d (fun ps₁ => ArmGood G pass R i ps₁ ∧ redPath (armVerts i ps₁) = ρ₁)
                    (armChain G T b δ j (σ.take (q - 1)) (recPre r k_prev) l_prev) i x_q *
                 armSumK G d (fun ps₂ => ArmGood G pass R x_q ps₂ ∧ redPath (armVerts x_q ps₂) = τ.tail)
                    (armChain G T b δ j [] (recPre r k_q) a) x_q (τ.tail.headD x_q))) := by
            simp_rw [Finset.sum_mul_sum]
        _ = _ := hre_pos _ _
    have hnom_sum : (d : ℝ)⁻¹ * ∑ x_q, ∑ ρ₁ ∈ R1 x_q, ∑ τ ∈ distViolSet G x_q S R,
        ((d : ℝ)⁻¹) ^ (ρ₁.length - 1) * ((d : ℝ)⁻¹) ^ (τ.tail.length - 1) ≤
        2 * (d : ℝ) ^ (R + 1) * armCost G T d C₁ D D' i S := by
      have hre : (d : ℝ)⁻¹ * ∑ x_q, ∑ ρ₁ ∈ R1 x_q, ∑ τ ∈ distViolSet G x_q S R,
          ((d : ℝ)⁻¹) ^ (ρ₁.length - 1) * ((d : ℝ)⁻¹) ^ (τ.tail.length - 1) =
          ∑ x_q, (∑ ρ₁ ∈ R1 x_q, ((d : ℝ)⁻¹) ^ (ρ₁.length - 1)) *
            (∑ τ ∈ distViolSet G x_q S R, ((d : ℝ)⁻¹) ^ (τ.length - 1)) := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun x_q _ => ?_
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine sum_congr rfl fun ρ₁ _ => ?_
        rw [Finset.mul_sum]
        refine sum_congr rfl fun τ hτ => ?_
        rw [← hpow_tail x_q τ hτ]; ring
      rw [hre]
      calc ∑ x_q, (∑ ρ₁ ∈ R1 x_q, ((d : ℝ)⁻¹) ^ (ρ₁.length - 1)) *
            (∑ τ ∈ distViolSet G x_q S R, ((d : ℝ)⁻¹) ^ (τ.length - 1))
          = ∑ x_q, SCGreen.greenLe (restr G T) d S i x_q *
              (∑ τ ∈ distViolSet G x_q S R, ((d : ℝ)⁻¹) ^ (τ.length - 1)) :=
            sum_congr rfl fun x_q _ => by rw [arm_bad_sum_live_eq_greenLe]
        _ ≤ ∑ x_q, SCGreen.greenLe G d S i x_q *
              (2 * (d : ℝ) ^ (R + 1) * bFail G d (S + R) x_q) :=
            sum_le_sum fun x_q _ => mul_le_mul
              (SCGreen.greenLe_mono_graph (restr_le G T) S i x_q)
              (arm_bad_distviol_bound hd hdeg x_q S R)
              (sum_nonneg fun _ _ => by positivity) (SCGreen.greenLe_nonneg _ _ _ _ _)
        _ = 2 * (d : ℝ) ^ (R + 1) * ∑ x_q, SCGreen.greenLe G d S i x_q * bFail G d (S + R) x_q := by
            rw [Finset.mul_sum]; exact sum_congr rfl fun _ _ => by ring
        _ ≤ 2 * (d : ℝ) ^ (R + 1) * armCost G T d C₁ D D' i S := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            unfold armCost
            have h1 : 0 ≤ ∑ x, SCGreen.greenLe (restr G T) d S i x *
                (if armPass G T d i S D D' x then 0 else 1) :=
              sum_nonneg fun x _ => mul_nonneg (SCGreen.greenLe_nonneg _ _ _ _ _)
                (by split_ifs <;> norm_num)
            linarith
    have hfac_split : armFac C_p' D₁ (σ.take (q - 1)) * armFac C_p' D₁ [] ≤ armFac C_p' D₁ σ :=
      arm_bad_armFac_split_le hCp'1 D₁ σ hq1 hq2
    have hcs_term : ∀ x_q, ∀ ρ₁ ∈ R1 x_q, ∀ τ ∈ distViolSet G x_q S R,
        ∑ r ∈ M.recs k, M.recordProb r *
          (armSumK G d (fun ps₁ => ArmGood G pass R i ps₁ ∧ redPath (armVerts i ps₁) = ρ₁)
              (armChain G T b δ j (σ.take (q - 1)) (recPre r k_prev) l_prev) i x_q *
           armSumK G d (fun ps₂ => ArmGood G pass R x_q ps₂ ∧ redPath (armVerts x_q ps₂) = τ.tail)
              (armChain G T b δ j [] (recPre r k_q) a) x_q (τ.tail.headD x_q)) ≤
        armFac C_p' D₁ σ * Real.exp (-(c_p * SCClock.gridT (epsJ δ (j + 1)) k_q * a)) *
          (((d : ℝ)⁻¹) ^ (ρ₁.length - 1) * ((d : ℝ)⁻¹) ^ (τ.tail.length - 1)) := by
      intro x_q ρ₁ _ τ hτ
      refine (arm_bad_cs_recs hM k _ _).trans ?_
      have h1 := hpre_prev_bd x_q ρ₁
      have h2 := hpre_nil_bd x_q τ hτ
      calc Real.sqrt _ * Real.sqrt _
          ≤ (armFac C_p' D₁ (σ.take (q - 1)) * ((d : ℝ)⁻¹) ^ (ρ₁.length - 1)) *
            (armFac C_p' D₁ [] * Real.exp (-(c_p * SCClock.gridT (epsJ δ (j + 1)) k_q * a)) *
              ((d : ℝ)⁻¹) ^ (τ.tail.length - 1)) :=
            mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by
              unfold armFac; exact mul_nonneg (mul_nonneg (by positivity)
                (rdn_lls_prod_nonneg _ (fun _ => by positivity) _)) (by positivity))
        _ = (armFac C_p' D₁ (σ.take (q - 1)) * armFac C_p' D₁ []) *
              Real.exp (-(c_p * SCClock.gridT (epsJ δ (j + 1)) k_q * a)) *
              (((d : ℝ)⁻¹) ^ (ρ₁.length - 1) * ((d : ℝ)⁻¹) ^ (τ.tail.length - 1)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hfac_split (Real.exp_pos _).le) (by positivity)
    refine havg.trans ?_
    calc (d : ℝ) ^ 2 * (d : ℝ)⁻¹ * (C_I' ^ (σ.length + 1) * Real.exp (-(cI / 2 * t_k * m_dec))) *
          ∑ x_q, ∑ ρ₁ ∈ R1 x_q, ∑ τ ∈ distViolSet G x_q S R, _
        ≤ (d : ℝ) ^ 2 * (d : ℝ)⁻¹ * (C_I' ^ (σ.length + 1) * Real.exp (-(cI / 2 * t_k * m_dec))) *
            ∑ x_q, ∑ ρ₁ ∈ R1 x_q, ∑ τ ∈ distViolSet G x_q S R,
              (armFac C_p' D₁ σ * Real.exp (-(c_p * SCClock.gridT (epsJ δ (j + 1)) k_q * a)) *
                (((d : ℝ)⁻¹) ^ (ρ₁.length - 1) * ((d : ℝ)⁻¹) ^ (τ.tail.length - 1))) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun x_q _ => sum_le_sum fun ρ₁ hρ₁ =>
            sum_le_sum fun τ hτ => hcs_term x_q ρ₁ hρ₁ τ hτ) (by positivity)
      _ = (d : ℝ) ^ 2 * (armFac C_p' D₁ σ * C_I' ^ (σ.length + 1)) *
            (Real.exp (-(cI / 2 * t_k * m_dec)) *
              Real.exp (-(c_p * SCClock.gridT (epsJ δ (j + 1)) k_q * a))) *
            ((d : ℝ)⁻¹ * ∑ x_q, ∑ ρ₁ ∈ R1 x_q, ∑ τ ∈ distViolSet G x_q S R,
              ((d : ℝ)⁻¹) ^ (ρ₁.length - 1) * ((d : ℝ)⁻¹) ^ (τ.tail.length - 1)) := by
          simp_rw [← Finset.mul_sum]; ring
      _ ≤ (d : ℝ) ^ 2 * (armFac C_p' D₁ σ * C_I' ^ (σ.length + 1)) *
            (Real.exp (2 * c * s₀) * Real.exp (-(c * t_k * s))) *
            (2 * (d : ℝ) ^ (R + 1) * armCost G T d C₁ D D' i S) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hcomb_exp (by positivity)) hnom_sum
            (mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
              sum_nonneg fun _ _ => by positivity)) (by positivity)
      _ = _ := by ring

end case12

/-- Case 0 (`¬ pass i`): `1 ≤ armCost`, bound expected total row sum directly. -/
private lemma arm_bad_case0 {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) {T : Finset V} {b : V → ℝ}
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {cI CI : ℝ} (hcI : 0 < cI) (hCI : 0 ≤ CI)
    (hI : ∀ (κ : DescCfg V) (x : V), κ.Valid G d x → ∀ (l : ℕ) (f : V → ℝ),
      (∑ z, intRow G d κ x l z * f z) ^ 2 ≤
        CI * Real.exp (-(cI * min κ.τ 1 * l)) * ∑ z, Walks.greenLen G d l x z * f z ^ 2)
    {c C_p s₀ C : ℝ} {D₁ C₁ D D' : ℕ} (hc_le_cI : c ≤ cI / 2) (hC_nn : 0 ≤ C)
    {j k : ℕ} (hk : k ≤ j + 1) (σ : List (ℕ × ℕ)) (m s S : ℕ) (hS1 : (1 : ℝ) ≤ S) (i : V)
    (hpass_i : ¬ armPass G T d i S D D' i)
    (hexp_slack_m : Real.exp (-(c * SCClock.gridT (epsJ δ (j + 1)) k * (m : ℝ))) ≤
      Real.exp (2 * c * s₀) * Real.exp (-(c * SCClock.gridT (epsJ δ (j + 1)) k * s)))
    (harmFac_absorb :
      (7 * (d : ℝ) ^ 2 * Real.exp (2 * c * s₀)) *
        (armFac (max 1 C_p) D₁ σ * (max 1 (Real.sqrt (2 * CI))) ^ (σ.length + 1)) ≤
        armFac C D₁ σ) :
    let M := rdM G T b δ j
    let t_k := SCClock.gridT (epsJ δ (j + 1)) k
    let pass := armPass G T d i S D D'
    let R := armR C₁ S
    ∑ r ∈ M.recs k, M.recordProb r * ∑ z, armSumB G d pass R (armChain G T b δ j σ r m) i z ≤
      armFac C D₁ σ * Real.exp (-(c * t_k * s)) *
        ((S : ℝ) ^ ((Nat.log 2 d + 1) * (2 * C₁ + 1) + 1)) * armCost G T d C₁ D D' i S := by
  classical
  intro M t_k pass R
  have hd1 : 1 ≤ d := by omega
  have hM : M.Valid := rdM_valid (fun v => (hb v).1) hδ0 j
  set C_I' := max 1 (Real.sqrt (2 * CI))
  set C_p' := max 1 C_p
  set K_const := 7 * (d : ℝ) ^ 2 * Real.exp (2 * c * s₀)
  have hCp'1 : 1 ≤ C_p' := le_max_left _ _
  have htk_nn : 0 ≤ t_k := rd_gridT_nonneg hδ0 j k
  have htk_le_1 : t_k ≤ 1 := (rd_gridT_le hδ0 j k hk).trans hδ1
  have h1cost : 1 ≤ armCost G T d C₁ D D' i S :=
    arm_bad_one_le_armCost_of_not_pass T hd1 hdeg C₁ D D' i S hpass_i
  have hrow_r : ∀ r ∈ M.recs k,
      ∑ z, armSumB G d pass R (armChain G T b δ j σ r m) i z ≤
        C_I' ^ (σ.length + 1) * Real.exp (-(cI / 2 * t_k * m)) := by
    intro r hr
    have hlen_r : r.length = k := SCClock.ClockData.length_of_mem_recs hr
    have hle_K : ∑ z, armSumB G d pass R (armChain G T b δ j σ r m) i z ≤
        ∑ z, rdChainK G d (armChain G T b δ j σ r m) i z := by
      refine sum_le_sum fun z _ => ?_
      rw [sib_chainK_split G d pass R]
      linarith [armSumG_nonneg G d pass R (armChain G T b δ j σ r m)
        (fun p hp v => (arm_bad_armChain_good hb hδ0 j σ r m p hp).1 v |>.1) i z]
    refine hle_K.trans ?_
    have hch_good := rdn_lls_ch_good (G := G) (T := T) (j := j) hb hδ0 r σ
    have hκ_good := rdn_lls_kappa_good (G := G) (T := T) (j := j) hb hδ0 r
    have hlast_bd : ∀ y, ∑ z, rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) m y z ≤
        C_I' * Real.exp (-(cI / 2 * t_k * m)) := fun y => by
      have h1 := arm_bad_piece_rowsum_exp hd1 hdeg hCI hI hκ_good m y
      have hτ : (rdKappa G T b δ j (rdOrd G) r).τ = t_k := by simp [rdKappa, rdM, hlen_r, t_k]
      rw [hτ, min_eq_left htk_le_1] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
    have hbd := arm_bad_chain_append_rowsum
      (R := C_I') (R_last := C_I' * Real.exp (-(cI / 2 * t_k * m)))
      (by linarith [le_max_left 1 (Real.sqrt (2 * CI))]) (by positivity)
      (rdnLCh G T b δ j r σ) (rdKappa G T b δ j (rdOrd G) r, m) hch_good hκ_good
      (fun p hp y => (rdn_lls_piece_rowsum hd1 hdeg hcI hCI hI (hch_good p hp) p.2 y).trans
        (le_max_right _ _)) hlast_bd i
    have hlen_ch : (rdnLCh G T b δ j r σ).length = σ.length := by simp [rdnLCh]
    rw [hlen_ch] at hbd
    calc ∑ z, rdChainK G d (armChain G T b δ j σ r m) i z
        ≤ C_I' ^ σ.length * (C_I' * Real.exp (-(cI / 2 * t_k * m))) := hbd
      _ = C_I' ^ (σ.length + 1) * Real.exp (-(cI / 2 * t_k * m)) := by ring
  have hexp_c : Real.exp (-(cI / 2 * t_k * m)) ≤ Real.exp (-(c * t_k * m)) := by
    rw [Real.exp_le_exp]
    have : 0 ≤ t_k * (m : ℝ) := mul_nonneg htk_nn (Nat.cast_nonneg m)
    nlinarith [hc_le_cI]
  have h1fac : 1 ≤ armFac C_p' D₁ σ := by
    unfold armFac
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hCp'1)
      (rdn_lls_one_le_prod _ (fun p => one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) p.2])) _)
  have hK_exp : Real.exp (2 * c * s₀) ≤ K_const := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have h7 : (1 : ℝ) ≤ 7 * (d : ℝ) ^ 2 := by nlinarith
    have he0 := (Real.exp_pos (2 * c * s₀)).le
    dsimp only [K_const]; nlinarith
  have hK_nn : 0 ≤ K_const := by positivity
  calc ∑ r ∈ M.recs k, M.recordProb r *
        ∑ z, armSumB G d pass R (armChain G T b δ j σ r m) i z
      ≤ ∑ r ∈ M.recs k, M.recordProb r *
          (C_I' ^ (σ.length + 1) * Real.exp (-(cI / 2 * t_k * m))) :=
        sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (hrow_r r hr)
          (SCClock.ClockData.recordProb_nonneg hM r)
    _ = (∑ r ∈ M.recs k, M.recordProb r) *
          (C_I' ^ (σ.length + 1) * Real.exp (-(cI / 2 * t_k * m))) := (sum_mul _ _ _).symm
    _ = C_I' ^ (σ.length + 1) * Real.exp (-(cI / 2 * t_k * m)) := by
        rw [SCClock.ClockData.sum_recordProb hM k, one_mul]
    _ ≤ C_I' ^ (σ.length + 1) * (Real.exp (2 * c * s₀) * Real.exp (-(c * t_k * s))) :=
        mul_le_mul_of_nonneg_left (hexp_c.trans hexp_slack_m) (by positivity)
    _ ≤ (K_const * (armFac C_p' D₁ σ * C_I' ^ (σ.length + 1))) * Real.exp (-(c * t_k * s)) := by
        have hA : Real.exp (2 * c * s₀) * C_I' ^ (σ.length + 1) ≤
            K_const * (armFac C_p' D₁ σ * C_I' ^ (σ.length + 1)) := by
          calc Real.exp (2 * c * s₀) * C_I' ^ (σ.length + 1)
              ≤ K_const * C_I' ^ (σ.length + 1) :=
                mul_le_mul_of_nonneg_right hK_exp (by positivity)
            _ ≤ K_const * (armFac C_p' D₁ σ * C_I' ^ (σ.length + 1)) :=
                mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) h1fac) hK_nn
        calc C_I' ^ (σ.length + 1) * (Real.exp (2 * c * s₀) * Real.exp (-(c * t_k * s)))
            = (Real.exp (2 * c * s₀) * C_I' ^ (σ.length + 1)) * Real.exp (-(c * t_k * s)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le
    _ ≤ armFac C D₁ σ * Real.exp (-(c * t_k * s)) :=
        mul_le_mul_of_nonneg_right harmFac_absorb (Real.exp_pos _).le
    _ ≤ armFac C D₁ σ * Real.exp (-(c * t_k * s)) *
          ((S : ℝ) ^ ((Nat.log 2 d + 1) * (2 * C₁ + 1) + 1)) * armCost G T d C₁ D D' i S := by
        have h1S : (1 : ℝ) ≤ (S : ℝ) ^ ((Nat.log 2 d + 1) * (2 * C₁ + 1) + 1) := one_le_pow₀ hS1
        have h1mul : (1 : ℝ) ≤ (S : ℝ) ^ ((Nat.log 2 d + 1) * (2 * C₁ + 1) + 1) *
            armCost G T d C₁ D D' i S := one_le_mul_of_one_le_of_one_le h1S h1cost
        have hfac_nn : 0 ≤ armFac C D₁ σ * Real.exp (-(c * t_k * s)) := by
          unfold armFac
          exact mul_nonneg (mul_nonneg (pow_nonneg hC_nn _)
            (rdn_lls_prod_nonneg _ (fun _ => by positivity) _)) (Real.exp_pos _).le
        calc armFac C D₁ σ * Real.exp (-(c * t_k * s))
            ≤ armFac C D₁ σ * Real.exp (-(c * t_k * s)) *
                ((S : ℝ) ^ ((Nat.log 2 d + 1) * (2 * C₁ + 1) + 1) * armCost G T d C₁ D D' i S) :=
              le_mul_of_one_le_right hfac_nn h1mul
          _ = _ := by ring

/-- **[ARM-BAD]** pathpairs.tex Lemma `arm` (armbad), (distanceviol); clocks.md (C29) second line. -/
theorem arm_bad_proof {d : ℕ} (hd : 2 ≤ d) (H_pre : ArmPrefixStmt d) : ArmBadStmt d := by
  classical
  have hd1 : 1 ≤ d := by omega
  obtain ⟨cI, CI, hcI, hCI, hI_all⟩ := intW_sq_le_proof hd
  obtain ⟨c_p, D₁, hc_p, C₁₀, hH_pre⟩ := H_pre
  set c := min c_p (cI / 2)
  have hc_pos : 0 < c := lt_min hc_p (by linarith)
  have hc_le_cp : c ≤ c_p := min_le_left _ _
  have hc_le_cI : c ≤ cI / 2 := min_le_right _ _
  refine ⟨c, D₁, hc_pos, C₁₀, fun C₁ hC₁ => ?_⟩
  obtain ⟨D₀, hH_pre⟩ := hH_pre C₁ hC₁
  refine ⟨D₀, fun D hD => ?_⟩
  obtain ⟨D'₀, hH_pre⟩ := hH_pre D hD
  refine ⟨D'₀, fun D' hD' => ?_⟩
  obtain ⟨s₀_p, C_p, hs₀_p, hC_p, hH_pre⟩ := hH_pre D' hD'
  set s₀ := min s₀_p 1
  have hs₀_pos : 0 < s₀ := lt_min hs₀_p zero_lt_one
  have hs₀_le_p : s₀ ≤ s₀_p := min_le_left _ _
  have hs₀_le_1 : s₀ ≤ 1 := min_le_right _ _
  set C_I' := max 1 (Real.sqrt (2 * CI))
  set C_p' := max 1 C_p
  set K_const := 7 * (d : ℝ) ^ 2 * Real.exp (2 * c * s₀)
  have hK1 : 1 ≤ K_const := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have he1 : 1 ≤ Real.exp (2 * c * s₀) := Real.one_le_exp_iff.2 (by positivity)
    dsimp only [K_const]; nlinarith
  set C := C_p' * C_I' * K_const
  have hC_nn : 0 ≤ C := by positivity
  set D₂ := (Nat.log 2 d + 1) * (2 * C₁ + 1) + 2
  refine ⟨D₂, s₀, C, hs₀_pos, hC_nn, fun δ hδ0 hδs₀ => ?_⟩
  have hδ1 : δ ≤ 1 := hδs₀.trans hs₀_le_1
  have hδp : δ ≤ s₀_p := hδs₀.trans hs₀_le_p
  intro V _ _ G _ hdeg T b hadm hbT i
  have hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d := hadm.1
  have hI := hI_all V G hdeg
  obtain ⟨j₀, hj₀⟩ := hH_pre δ hδ0 hδp V G hdeg T b hadm hbT i
  refine ⟨j₀, fun j hj k hk σ hσ s keep => ?_⟩
  set M := rdM G T b δ j
  have hM : M.Valid := rdM_valid (fun v => (hb v).1) hδ0.le j
  set S := armSz σ s
  have hS2 : 2 ≤ S := by unfold S armSz; omega
  have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast (by omega : 1 ≤ S)
  set R := armR C₁ S
  set pass := armPass G T d i S D D'
  set t_k := SCClock.gridT (epsJ δ (j + 1)) k
  have htk_nn : 0 ≤ t_k := rd_gridT_nonneg hδ0.le j k
  have htk_le_s0 : t_k ≤ s₀ := (rd_gridT_le hδ0.le j k hk).trans hδs₀
  have hcost_nn : 0 ≤ armCost G T d C₁ D D' i S := arm_bad_armCost_nonneg T hd1 hdeg C₁ D D' i S
  have hpow_dR : (d : ℝ) ^ (R + 1) ≤ (S : ℝ) ^ ((Nat.log 2 d + 1) * (2 * C₁ + 1)) :=
    arm_bad_pow_d_armR_le hd C₁ S hS2
  have harmFac_absorb : K_const * (armFac C_p' D₁ σ * C_I' ^ (σ.length + 1)) ≤ armFac C D₁ σ := by
    unfold armFac
    have hKpow : K_const ≤ K_const ^ (σ.length + 1) := by
      calc K_const = K_const ^ 1 := (pow_one _).symm
        _ ≤ K_const ^ (σ.length + 1) := pow_le_pow_right₀ hK1 (by omega)
    have hprod_nn : 0 ≤ (σ.map (fun p => ((p.2 : ℝ) + 1) ^ D₁)).prod :=
      rdn_lls_prod_nonneg _ (fun _ => by positivity) _
    calc K_const * (C_p' ^ (σ.length + 1) * (σ.map (fun p => ((p.2 : ℝ) + 1) ^ D₁)).prod *
            C_I' ^ (σ.length + 1))
        = (K_const * C_p' ^ (σ.length + 1) * C_I' ^ (σ.length + 1)) *
            (σ.map (fun p => ((p.2 : ℝ) + 1) ^ D₁)).prod := by ring
      _ ≤ (K_const ^ (σ.length + 1) * C_p' ^ (σ.length + 1) * C_I' ^ (σ.length + 1)) *
            (σ.map (fun p => ((p.2 : ℝ) + 1) ^ D₁)).prod :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hKpow (by positivity)) (by positivity)) hprod_nn
      _ = (C_p' * C_I' * K_const) ^ (σ.length + 1) *
            (σ.map (fun p => ((p.2 : ℝ) + 1) ^ D₁)).prod := by
          rw [mul_pow, mul_pow]; ring
  set Ms := (range (Fintype.card V + 1)).filter (fun m => dyScale m = s)
  have hper_m : ∀ m ∈ Ms,
      ∑ r ∈ M.recs k, M.recordProb r * ∑ z, armBadOne G T b δ d j C₁ D D' (keep m) σ m r i z ≤
        armFac C D₁ σ * Real.exp (-(c * t_k * s)) *
          ((S : ℝ) ^ ((Nat.log 2 d + 1) * (2 * C₁ + 1) + 1)) * armCost G T d C₁ D D' i S := by
    intro m hm
    have hdy : dyScale m = s := (mem_filter.1 hm).2
    obtain ⟨hs1, hm_lt, hs_le⟩ := arm_bad_dyScale_bounds hdy
    have harmLen_le : armLen σ m ≤ S := arm_bad_armLen_le_armSz σ hdy
    have hdrop_keep : ∀ r z, armBadOne G T b δ d j C₁ D D' (keep m) σ m r i z ≤
        armSumB G d pass R (armChain G T b δ j σ r m) i z := fun r z => by
      unfold armBadOne
      rw [hdy, arm_bad_armSumK_eq, arm_bad_armSumB_eq]
      refine List.sum_le_sum fun ps _ => ?_
      by_cases h1 : keep m (mainStart i ps) ∧ ¬ ArmGood G pass R i ps
      · rw [if_pos h1, if_pos h1.2]
      · rw [if_neg h1]
        by_cases h2 : ¬ ArmGood G pass R i ps
        · rw [if_pos h2]
          exact armWt_nonneg G d _ (fun p hp v => (arm_bad_armChain_good hb hδ0.le j σ r m p hp).1 v |>.1) ps
        · rw [if_neg h2]
    refine (sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
      (sum_le_sum fun z _ => hdrop_keep r z) (SCClock.ClockData.recordProb_nonneg hM r)).trans ?_
    have hexp_slack : ∀ n : ℕ, s ≤ n + 2 →
        Real.exp (-(c * t_k * (n : ℝ))) ≤ Real.exp (2 * c * s₀) * Real.exp (-(c * t_k * s)) := by
      intro n hn
      rw [← Real.exp_add, Real.exp_le_exp]
      have hn' : (s : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast hn
      have hct0 : 0 ≤ c * t_k := mul_nonneg hc_pos.le htk_nn
      have h1 : c * t_k * s ≤ c * t_k * n + 2 * (c * t_k) := by nlinarith
      have h2 : c * t_k ≤ c * s₀ := mul_le_mul_of_nonneg_left htk_le_s0 hc_pos.le
      linarith
    by_cases hpass_i : pass i
    · -- Cases 1 & 2 (`pass i` holds)
      have hsum_lOf : ∑ q ∈ range (σ.length + 1), arm_bad_lOf σ m q ≤ S := by
        rw [Finset.sum_range_succ, arm_bad_sum_lOf_pref]
        have hlast : arm_bad_lOf σ m σ.length = m := by simp [arm_bad_lOf]
        rw [hlast]
        unfold S armSz; omega
      have hpair_bd : ∀ q ∈ range (σ.length + 1), ∀ a ∈ range (arm_bad_lOf σ m q),
          ∑ r ∈ M.recs k, M.recordProb r *
            (arm_bad_T1 G T b δ d j pass R σ m i r q a +
              arm_bad_T2 G T b δ d j pass R σ m i r q a) ≤
            armFac C D₁ σ * Real.exp (-(c * t_k * s)) *
              ((S : ℝ) ^ ((Nat.log 2 d + 1) * (2 * C₁ + 1))) * armCost G T d C₁ D D' i S := by
        intro q hq_mem a ha_mem
        have hq : q < σ.length + 1 := mem_range.1 hq_mem
        have ha : a < arm_bad_lOf σ m q := mem_range.1 ha_mem
        have harmLen_pre : armLen (if q < σ.length then σ.take q else σ) a ≤ S :=
          (arm_bad_armLen_cut_le σ m q a hq ha).trans harmLen_le
        have haS : a + 2 ≤ S := by
          have h1 : a ≤ m ∨ a ≤ (σ.map Prod.snd).sum := by
            by_cases hqlt : q < σ.length
            · right
              have : (σ[q]'hqlt).2 ≤ (σ.map Prod.snd).sum :=
                List.le_sum_of_mem (List.mem_map.2 ⟨_, List.getElem_mem hqlt, rfl⟩)
              simp only [arm_bad_lOf, dif_pos hqlt] at ha; omega
            · left; simp only [arm_bad_lOf, dif_neg hqlt] at ha; omega
          unfold S armSz; rcases h1 with h1 | h1 <;> omega
        let k_q := if h : q < σ.length then (σ[q]'h).1 else k
        let m_dec := if q < σ.length then m else m - 1 - a
        let a_dec := if q < σ.length then 0 else a
        have hm_dec_sum : s ≤ m_dec + a_dec + 2 := by
          by_cases hqlt : q < σ.length
          · simp only [m_dec, a_dec, if_pos hqlt]; omega
          · simp only [m_dec, a_dec, if_neg hqlt]
            have ham : a < m := by simp only [arm_bad_lOf, dif_neg hqlt] at ha; exact ha
            omega
        have ha_exp_le : Real.exp (-(c_p * SCClock.gridT (epsJ δ (j + 1)) k_q * (a : ℝ))) ≤
            Real.exp (-(c * t_k * (a_dec : ℝ))) := by
          rw [Real.exp_le_exp]
          by_cases hqlt : q < σ.length
          · simp only [a_dec, if_pos hqlt, Nat.cast_zero, mul_zero, neg_zero]
            have : 0 ≤ SCClock.gridT (epsJ δ (j + 1)) k_q := rd_gridT_nonneg hδ0.le j k_q
            nlinarith [mul_nonneg hc_p.le this, Nat.cast_nonneg (α := ℝ) a]
          · simp only [a_dec, k_q, if_neg hqlt, dif_neg hqlt]
            have : 0 ≤ t_k * (a : ℝ) := mul_nonneg htk_nn (Nat.cast_nonneg a)
            nlinarith [hc_le_cp]
        have hm_exp_le : Real.exp (-(cI / 2 * t_k * (m_dec : ℝ))) ≤
            Real.exp (-(c * t_k * (m_dec : ℝ))) := by
          rw [Real.exp_le_exp]
          have : 0 ≤ t_k * (m_dec : ℝ) := mul_nonneg htk_nn (Nat.cast_nonneg m_dec)
          nlinarith [hc_le_cI]
        have hcomb_exp : Real.exp (-(cI / 2 * t_k * (m_dec : ℝ))) *
            Real.exp (-(c_p * SCClock.gridT (epsJ δ (j + 1)) k_q * (a : ℝ))) ≤
            Real.exp (2 * c * s₀) * Real.exp (-(c * t_k * s)) := by
          calc Real.exp (-(cI / 2 * t_k * (m_dec : ℝ))) *
                Real.exp (-(c_p * SCClock.gridT (epsJ δ (j + 1)) k_q * (a : ℝ)))
              ≤ Real.exp (-(c * t_k * (m_dec : ℝ))) * Real.exp (-(c * t_k * (a_dec : ℝ))) :=
                mul_le_mul hm_exp_le ha_exp_le (Real.exp_pos _).le (Real.exp_pos _).le
            _ = Real.exp (-(c * t_k * ((m_dec + a_dec : ℕ) : ℝ))) := by
                rw [← Real.exp_add]; congr 1; push_cast; ring
            _ ≤ Real.exp (2 * c * s₀) * Real.exp (-(c * t_k * s)) := hexp_slack (m_dec + a_dec) hm_dec_sum
        have hET1 := arm_bad_T1_avg hd hdeg hb hδ0.le hδ1 hcI hCI hI hC_p hk hσ m s S i hq ha
          harmLen_pre hcomb_exp (hj₀ j hj)
        have hET2 := arm_bad_T2_avg hd hdeg hb hδ0.le hδ1 hcI hCI hI hc_p hC_p hk hσ m s S i hq ha
          harmLen_le haS hcomb_exp (hj₀ j hj)
        have hadd : ∑ r ∈ M.recs k, M.recordProb r *
              (arm_bad_T1 G T b δ d j pass R σ m i r q a +
                arm_bad_T2 G T b δ d j pass R σ m i r q a) =
            (∑ r ∈ M.recs k, M.recordProb r * arm_bad_T1 G T b δ d j pass R σ m i r q a) +
            (∑ r ∈ M.recs k, M.recordProb r * arm_bad_T2 G T b δ d j pass R σ m i r q a) := by
          rw [← Finset.sum_add_distrib]; exact sum_congr rfl fun _ _ => mul_add _ _ _
        rw [hadd]
        have hsum12 : (∑ r ∈ M.recs k, M.recordProb r * arm_bad_T1 G T b δ d j pass R σ m i r q a) +
            (∑ r ∈ M.recs k, M.recordProb r * arm_bad_T2 G T b δ d j pass R σ m i r q a) ≤
            K_const * (armFac C_p' D₁ σ * C_I' ^ (σ.length + 1)) * Real.exp (-(c * t_k * s)) *
              (d : ℝ) ^ (R + 1) * armCost G T d C₁ D D' i S := by
          refine (add_le_add hET1 hET2).trans (le_of_eq ?_)
          dsimp only [K_const]; ring
        have hfac_C_nn : 0 ≤ armFac C D₁ σ := by
          unfold armFac
          exact mul_nonneg (pow_nonneg hC_nn _) (rdn_lls_prod_nonneg _ (fun _ => by positivity) _)
        calc _ ≤ K_const * (armFac C_p' D₁ σ * C_I' ^ (σ.length + 1)) * Real.exp (-(c * t_k * s)) *
                (d : ℝ) ^ (R + 1) * armCost G T d C₁ D D' i S := hsum12
          _ ≤ armFac C D₁ σ * Real.exp (-(c * t_k * s)) *
                (d : ℝ) ^ (R + 1) * armCost G T d C₁ D D' i S :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right harmFac_absorb (Real.exp_pos _).le) (by positivity)) hcost_nn
          _ ≤ armFac C D₁ σ * Real.exp (-(c * t_k * s)) *
                ((S : ℝ) ^ ((Nat.log 2 d + 1) * (2 * C₁ + 1))) * armCost G T d C₁ D D' i S :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_dR
                (mul_nonneg hfac_C_nn (Real.exp_pos _).le)) hcost_nn
      have hrearr_qa : ∑ r ∈ M.recs k, M.recordProb r *
            ∑ q ∈ range (σ.length + 1), ∑ a ∈ range (arm_bad_lOf σ m q),
              (arm_bad_T1 G T b δ d j pass R σ m i r q a +
                arm_bad_T2 G T b δ d j pass R σ m i r q a) =
          ∑ q ∈ range (σ.length + 1), ∑ a ∈ range (arm_bad_lOf σ m q),
            ∑ r ∈ M.recs k, M.recordProb r *
              (arm_bad_T1 G T b δ d j pass R σ m i r q a +
                arm_bad_T2 G T b δ d j pass R σ m i r q a) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact sum_congr rfl fun q _ => Finset.sum_comm
      have hsum_lOf_R : (∑ q ∈ range (σ.length + 1), (arm_bad_lOf σ m q : ℝ)) ≤ (S : ℝ) := by
        rw [← Nat.cast_sum]; exact_mod_cast hsum_lOf
      have hfac_C_nn : 0 ≤ armFac C D₁ σ * Real.exp (-(c * t_k * s)) *
          ((S : ℝ) ^ ((Nat.log 2 d + 1) * (2 * C₁ + 1))) * armCost G T d C₁ D D' i S := by
        unfold armFac
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hC_nn _)
          (rdn_lls_prod_nonneg _ (fun _ => by positivity) _)) (Real.exp_pos _).le) (by positivity))
          hcost_nn
      calc ∑ r ∈ M.recs k, M.recordProb r *
            ∑ z, armSumB G d pass R (armChain G T b δ j σ r m) i z
          ≤ ∑ r ∈ M.recs k, M.recordProb r *
              ∑ q ∈ range (σ.length + 1), ∑ a ∈ range (arm_bad_lOf σ m q),
                (arm_bad_T1 G T b δ d j pass R σ m i r q a +
                  arm_bad_T2 G T b δ d j pass R σ m i r q a) :=
            sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
              (arm_bad_decomp_r hb hδ0.le j pass R σ m i hpass_i r)
              (SCClock.ClockData.recordProb_nonneg hM r)
        _ = ∑ q ∈ range (σ.length + 1), ∑ a ∈ range (arm_bad_lOf σ m q),
              ∑ r ∈ M.recs k, M.recordProb r *
                (arm_bad_T1 G T b δ d j pass R σ m i r q a +
                  arm_bad_T2 G T b δ d j pass R σ m i r q a) := hrearr_qa
        _ ≤ ∑ q ∈ range (σ.length + 1), ∑ _a ∈ range (arm_bad_lOf σ m q),
              (armFac C D₁ σ * Real.exp (-(c * t_k * s)) *
                ((S : ℝ) ^ ((Nat.log 2 d + 1) * (2 * C₁ + 1))) * armCost G T d C₁ D D' i S) :=
            sum_le_sum fun q hq => sum_le_sum fun a ha => hpair_bd q hq a ha
        _ = (∑ q ∈ range (σ.length + 1), (arm_bad_lOf σ m q : ℝ)) *
              (armFac C D₁ σ * Real.exp (-(c * t_k * s)) *
                ((S : ℝ) ^ ((Nat.log 2 d + 1) * (2 * C₁ + 1))) * armCost G T d C₁ D D' i S) := by
            simp_rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul]
        _ ≤ (S : ℝ) * (armFac C D₁ σ * Real.exp (-(c * t_k * s)) *
              ((S : ℝ) ^ ((Nat.log 2 d + 1) * (2 * C₁ + 1))) * armCost G T d C₁ D D' i S) :=
            mul_le_mul_of_nonneg_right hsum_lOf_R hfac_C_nn
        _ = armFac C D₁ σ * Real.exp (-(c * t_k * s)) *
              ((S : ℝ) ^ ((Nat.log 2 d + 1) * (2 * C₁ + 1) + 1)) * armCost G T d C₁ D D' i S := by
            rw [pow_succ]; ring
    · -- Case 0 (`¬ pass i`)
      exact arm_bad_case0 hd hdeg hb hδ0.le hδ1 hcI hCI hI hc_le_cI hC_nn hk σ m s S hS1 i
        hpass_i (hexp_slack m (by omega)) harmFac_absorb
  have hrearr : ∑ r ∈ M.recs k, M.recordProb r *
        ∑ z, ∑ m ∈ Ms, armBadOne G T b δ d j C₁ D D' (keep m) σ m r i z =
      ∑ m ∈ Ms, ∑ r ∈ M.recs k, M.recordProb r *
        ∑ z, armBadOne G T b δ d j C₁ D D' (keep m) σ m r i z := by
    have h1 : ∀ r, ∑ z, ∑ m ∈ Ms, armBadOne G T b δ d j C₁ D D' (keep m) σ m r i z =
        ∑ m ∈ Ms, ∑ z, armBadOne G T b δ d j C₁ D D' (keep m) σ m r i z := fun r => Finset.sum_comm
    simp_rw [h1, mul_sum]
    exact Finset.sum_comm
  rw [hrearr]
  have hcard_Ms : (Ms.card : ℝ) ≤ (S : ℝ) := by
    exact_mod_cast arm_bad_card_dyScale_le (Fintype.card V) σ s
  have hfac_nn : 0 ≤ armFac C D₁ σ * Real.exp (-(c * t_k * s)) *
      ((S : ℝ) ^ ((Nat.log 2 d + 1) * (2 * C₁ + 1) + 1)) * armCost G T d C₁ D D' i S := by
    unfold armFac
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hC_nn _)
      (rdn_lls_prod_nonneg _ (fun _ => by positivity) _)) (Real.exp_pos _).le) (by positivity))
      hcost_nn
  calc ∑ m ∈ Ms, ∑ r ∈ M.recs k, M.recordProb r *
        ∑ z, armBadOne G T b δ d j C₁ D D' (keep m) σ m r i z
      ≤ ∑ _m ∈ Ms, (armFac C D₁ σ * Real.exp (-(c * t_k * s)) *
          ((S : ℝ) ^ ((Nat.log 2 d + 1) * (2 * C₁ + 1) + 1)) * armCost G T d C₁ D D' i S) :=
        sum_le_sum hper_m
    _ = (Ms.card : ℝ) * (armFac C D₁ σ * Real.exp (-(c * t_k * s)) *
          ((S : ℝ) ^ ((Nat.log 2 d + 1) * (2 * C₁ + 1) + 1)) * armCost G T d C₁ D D' i S) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (S : ℝ) * (armFac C D₁ σ * Real.exp (-(c * t_k * s)) *
          ((S : ℝ) ^ ((Nat.log 2 d + 1) * (2 * C₁ + 1) + 1)) * armCost G T d C₁ D D' i S) :=
        mul_le_mul_of_nonneg_right hcard_Ms hfac_nn
    _ = armFac C D₁ σ * Real.exp (-(c * t_k * s)) * (S : ℝ) ^ D₂ * armCost G T d C₁ D D' i S := by
        rw [show D₂ = ((Nat.log 2 d + 1) * (2 * C₁ + 1) + 1) + 1 by omega, pow_succ]
        ring

end aux

end N
end SM
end SCClkSib
end CritFPTAS
