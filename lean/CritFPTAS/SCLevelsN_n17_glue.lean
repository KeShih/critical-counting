import CritFPTAS.SCLevelsStmts
import CritFPTAS.SCLevelsBasic
import CritFPTAS.Probe2A5Core
import CritFPTAS.SCCutsPreFinal
import CritFPTAS.SCTransportFinal

/-!
# SC-LEVELS node `n17_glue`: score decomposition and moment assembly

Status: **proved** (complete).  The split of `n17Score` into its static and level parts
(`score_eq_static_add_level`), the (N16) telescope of a row at its actual cap (`row_n16`, from
`Probe3LEVELS.n16_telescope`), the weighted Cauchy-Schwarz in `r` (`long_static_sq_le`, from
`Probe3LEVELS.n17_row_cs`), the reduction of the static score to the actual caps plus the level score
(`staticScore_le_cap_add_level`), the identification of a cap forecast with `s_{ax} − F_i` of (P2)
(`rowT_eq_sub_Frow`), the window regrouping of the level score with the (N15) hypothesis
(`level_entropy`), and the actual-cap entropy bound `capE`: per window `(m₁, o₁)`, (P2)
(`P2Iface` at `(K₂, C₂, ⌈(d+1)mult⌉)`, slot multiplicity by `slot_card_le`) on the completed cuts of
the non-pin rows, transferred to the actual-cap trees by `FrowFwdIface`, Donsker-Varadhan
(`SCProb.dv_gibbs`), the price by `N3SumStmt` at `η = b₀/2`; pin rows are paid by
`V_i ≥ d^{-2}/(C_adm+1)` (`vAct_pin_lb`); the bias by `yBias`; the windows are summed by
`window_regroup` (`Probe3LEVELS.window_weight_sum`).  The output cost is `Z = Z_{P2} + Z₃ + Z_{N5}`,
with `Z_{N5} = pcN1a + (1 + Σ_{A} V₀)` a path cost dominating `zN5` (`zN5_dom`: `SCPathCount.n1a`,
`SCTransport.pc_V0`, `SCCutsPre.p4_charge`).  The premise `LVN5Stmt` is not used.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Real

namespace CritFPTAS.SCLevels.N

open CritFPTAS.SCLevels

private def staticScore {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} {ι : Type} [Fintype ι]
    (v : ℕ → V) (N Cm Cp : ℕ) (F : LvRows V d ι) (m : ι → ℕ) (short : ι → Bool)
    (ell : ι → (V → Bool) → ℕ) (b₀ : ℝ) (σ : V → Bool) : ℝ :=
  ∑ i, Real.exp (-(b₀ * m i)) * (if short i then
    ((1 : ℝ) / d - rowT G v F i (SC.Phi.Geo3.rhoN4 G v (F.R i) Cm Cp N (F.pos i)) σ) ^ 2
    else ((1 : ℝ) / d - rowT G v F i (ell i σ) σ) ^ 2)

private def levelScore {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} {ι : Type} [Fintype ι]
    (v : ℕ → V) (N Cm Cp : ℕ) (F : LvRows V d ι) (m : ι → ℕ) (short : ι → Bool)
    (ell : ι → (V → Bool) → ℕ) (b₀ κ' : ℝ) (σ : V → Bool) : ℝ :=
  ∑ i, Real.exp (-(b₀ * m i)) * (if short i then 0 else
    ∑ r ∈ range (F.R i), Real.exp (κ' * r) *
      (rowA G v Cm F r ell i σ ^ 2 + |rowE G v N Cm Cp F r i σ|))

/-- The frozen score splits into its static and level parts (`levels.md:248-251`). -/
private theorem score_eq_static_add_level {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} {ι : Type} [Fintype ι]
    (v : ℕ → V) (N Cm Cp : ℕ) (F : LvRows V d ι) (m : ι → ℕ) (short : ι → Bool)
    (ell : ι → (V → Bool) → ℕ) (b₀ κ' : ℝ) (σ : V → Bool) :
    n17Score G v N Cm Cp F m short ell b₀ κ' σ =
      staticScore G v N Cm Cp F m short ell b₀ σ +
        levelScore G v N Cm Cp F m short ell b₀ κ' σ := by
  unfold n17Score staticScore levelScore
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : short i <;> simp [hi] <;> ring

/-- The concrete level value is the forecast difference (`levels.md:69`). -/
private theorem dlev_rowS {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} {ι : Type} [Fintype ι]
    (v : ℕ → V) (F : LvRows V d ι) (r : ℕ) (i : ι) (σ : V → Bool) :
    Probe3LEVELS.Dlev (rowS G v F r) i σ = rowT G v F i r σ - rowT G v F i (r + 1) σ := by
  simpa [Probe3LEVELS.Dlev, rowS, rowT] using
    chg3_sum G d (F.apre v i) (F.T i) (F.y i) (F.pm i) r σ

/-- The concrete rows satisfy the telescope identity `(N16)` (`levels.md:242-245`). -/
private theorem row_n16 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} {ι : Type} [Fintype ι]
    (v : ℕ → V) (N Cm Cp : ℕ) (F : LvRows V d ι)
    (ell : ι → (V → Bool) → ℕ) (i : ι) (σ : V → Bool) (hell : ell i σ ≤ F.R i) :
    (1 : ℝ) / d - rowT G v F i (SC.Phi.Geo3.rhoN4 G v (F.R i) Cm Cp N (F.pos i)) σ =
      ((1 : ℝ) / d - rowT G v F i (ell i σ) σ) +
        ∑ r ∈ range (F.R i), (rowA G v Cm F r ell i σ + rowE G v N Cm Cp F r i σ) := by
  have h := Probe3LEVELS.n16_telescope (fun r => rowT G v F i r σ) (1 / (d : ℝ))
    (SC.Phi.Geo3.capHi G v Cm (F.pos i)) (SC.Phi.Geo3.capFi G v Cp N (F.pos i)) hell
  rw [show SC.Phi.Geo3.rhoN4 G v (F.R i) Cm Cp N (F.pos i) =
    Probe3LEVELS.rhoCap (F.R i) (SC.Phi.Geo3.capHi G v Cm (F.pos i))
      (SC.Phi.Geo3.capFi G v Cp N (F.pos i)) from rfl]
  calc
    _ = ((1 : ℝ) / d - rowT G v F i (ell i σ) σ) + ∑ r ∈ range (F.R i),
        ((Probe3LEVELS.ind (ell i σ ≤ r) -
            Probe3LEVELS.ind (SC.Phi.Geo3.capHi G v Cm (F.pos i) ≤ (r : ℕ∞))) *
            (rowT G v F i r σ - rowT G v F i (r + 1) σ) +
          -(Probe3LEVELS.ind (SC.Phi.Geo3.capFi G v Cp N (F.pos i) ≤ (r : ℕ∞) ∧
            (r : ℕ∞) < SC.Phi.Geo3.capHi G v Cm (F.pos i)) *
            (rowT G v F i r σ - rowT G v F i (r + 1) σ))) := h
    _ = _ := by
      congr 1
      refine sum_congr rfl fun r hr => ?_
      rw [← dlev_rowS]
      simp [rowA, rowE, Probe3LEVELS.Aval, Probe3LEVELS.Eval, Probe3LEVELS.ind, mem_range.1 hr]

/-- A long-row static square is bounded by the actual-cap square and `(N15)` (`levels.md:255`). -/
private theorem long_static_sq_le {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    {ι : Type} [Fintype ι] (v : ℕ → V) (N Cm Cp : ℕ) (F : LvRows V d ι)
    (ell : ι → (V → Bool) → ℕ) {κ' : ℝ} (hκ' : 0 < κ')
    (i : ι) (σ : V → Bool) (hell : ell i σ ≤ F.R i) :
    ((1 : ℝ) / d - rowT G v F i (ell i σ) σ) ^ 2 ≤
      2 * ((1 : ℝ) / d -
        rowT G v F i (SC.Phi.Geo3.rhoN4 G v (F.R i) Cm Cp N (F.pos i)) σ) ^ 2 +
      4 / (1 - Real.exp (-κ')) * ∑ r ∈ range (F.R i), Real.exp (κ' * r) *
        (rowA G v Cm F r ell i σ ^ 2 + |rowE G v N Cm Cp F r i σ|) := by
  apply Probe3LEVELS.n17_row_cs _ _ _ hκ' _ _ _ (row_n16 G v N Cm Cp F ell i σ hell)
  intro r
  have h0 := SCLevels.fcCut_mem G hd (F.apre v i)
    (treeP (F.T i) (F.y i) (F.pm i) r) σ
  have h1 := SCLevels.fcCut_mem G hd (F.apre v i)
    (treeP (F.T i) (F.y i) (F.pm i) (r + 1)) σ
  have hD : |rowT G v F i r σ - rowT G v F i (r + 1) σ| ≤ 1 := by
    rw [abs_le]
    constructor <;> dsimp [rowT] <;> linarith
  unfold rowE Probe3LEVELS.Eval
  rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg (Probe3LEVELS.ind_nonneg _),
    abs_of_nonneg (Probe3LEVELS.ind_nonneg _)]
  calc
    Probe3LEVELS.ind (r < F.R i) *
        Probe3LEVELS.ind (SC.Phi.Geo3.capFi G v Cp N (F.pos i) ≤ (r : ℕ∞) ∧
          (r : ℕ∞) < SC.Phi.Geo3.capHi G v Cm (F.pos i)) *
        |Probe3LEVELS.Dlev (rowS G v F r) i σ| ≤
      1 * 1 * 1 := by
        apply mul_le_mul
        · apply mul_le_mul
          · exact Probe3LEVELS.ind_le_one _
          · exact Probe3LEVELS.ind_le_one _
          · exact Probe3LEVELS.ind_nonneg _
          · norm_num
        · rw [dlev_rowS]
          exact hD
        · exact abs_nonneg _
        · positivity
    _ = 1 := by norm_num

private def capScore {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} {ι : Type} [Fintype ι]
    (v : ℕ → V) (N Cm Cp : ℕ) (F : LvRows V d ι) (m : ι → ℕ) (b₀ : ℝ)
    (σ : V → Bool) : ℝ :=
  ∑ i, Real.exp (-(b₀ * m i)) *
    ((1 : ℝ) / d - rowT G v F i (SC.Phi.Geo3.rhoN4 G v (F.R i) Cm Cp N (F.pos i)) σ) ^ 2

/-- The prescribed vertex is the root of the row's cut at every cap (`levels.md:69`). -/
private theorem treeP_lab_nil {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (T : SCCutsPre.Cut V d) (y : Wd d) (pm : V → V → Bool) (r : ℕ) :
    (treeP T y pm r).lab [] = T.lab y := by
  simp [treeP, promCut, treeU, subCut, truncCut]

/-- The forecast at a cap is `s_{a x} − F_i` of (P2) on the same cut (`cuts.md:17`). -/
private theorem rowT_eq_sub_Frow {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} {ι : Type} [Fintype ι]
    (v : ℕ → V) (F : LvRows V d ι) (i : ι) (r : ℕ) (σ : V → Bool) :
    rowT G v F i r σ =
      SCCutsPre.sRow (SCCutsPre.muC G d) (F.apre v i) ((F.T i).lab (F.y i)) -
        SCCutsPre.Frow (SCCutsPre.muC G d) (F.apre v i) ((F.T i).lab (F.y i))
          (treeP (F.T i) (F.y i) (F.pm i) r) σ := by
  unfold rowT fcCut SCCutsPre.Frow
  rw [treeP_lab_nil]
  ring

/-- The static bias of the rows at their **prescribed** vertices (`levels.md:255`). -/
private def biasScore {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} {ι : Type} [Fintype ι]
    (v : ℕ → V) (F : LvRows V d ι) (m : ι → ℕ) (b₀ : ℝ) : ℝ :=
  ∑ i, Real.exp (-(b₀ * m i)) *
    (SCCutsPre.sRow (SCCutsPre.muC G d) (F.apre v i) ((F.T i).lab (F.y i)) - 1 / d) ^ 2

/-- The (P2) observables `F_i` of the rows at their actual caps (`cuts.md:17`). -/
private def frowScore {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} {ι : Type} [Fintype ι]
    (v : ℕ → V) (N Cm Cp : ℕ) (F : LvRows V d ι) (m : ι → ℕ) (b₀ : ℝ) (σ : V → Bool) : ℝ :=
  ∑ i, Real.exp (-(b₀ * m i)) *
    SCCutsPre.Frow (SCCutsPre.muC G d) (F.apre v i) ((F.T i).lab (F.y i))
      (treeP (F.T i) (F.y i) (F.pm i)
        (SC.Phi.Geo3.rhoN4 G v (F.R i) Cm Cp N (F.pos i))) σ ^ 2

private theorem sq_sub_le (e p s f : ℝ) (he : 0 ≤ e) :
    e * (p - (s - f)) ^ 2 ≤ 2 * (e * (s - p) ^ 2) + 2 * (e * f ^ 2) := by
  nlinarith [mul_nonneg he (sq_nonneg (s - p + f))]

/-- The actual-cap score splits into the static bias and the (P2) observables
(`levels.md:255`: "The change from `s_{v_ix}` to `p` costs `C𝒴`"). -/
private theorem capScore_le_bias_add_frow {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} {ι : Type} [Fintype ι]
    (v : ℕ → V) (N Cm Cp : ℕ) (F : LvRows V d ι) (m : ι → ℕ) (b₀ : ℝ) (σ : V → Bool) :
    capScore G v N Cm Cp F m b₀ σ ≤
      2 * biasScore G v F m b₀ + 2 * frowScore G v N Cm Cp F m b₀ σ := by
  unfold capScore biasScore frowScore
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [rowT_eq_sub_Frow]
  exact sq_sub_le _ _ _ _ (Real.exp_pos _).le

/-- The static score reduces to actual caps and the level score (`levels.md:253-255`). -/
private theorem staticScore_le_cap_add_level {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    {ι : Type} [Fintype ι] (v : ℕ → V) (N Cm Cp : ℕ) (F : LvRows V d ι)
    (m : ι → ℕ) (short : ι → Bool) (ell : ι → (V → Bool) → ℕ) {b₀ κ' : ℝ}
    (hκ' : 0 < κ') (hell : ∀ i σ, ell i σ ≤ F.R i) (σ : V → Bool) :
    staticScore G v N Cm Cp F m short ell b₀ σ ≤
      2 * capScore G v N Cm Cp F m b₀ σ +
        (4 / (1 - Real.exp (-κ'))) * levelScore G v N Cm Cp F m short ell b₀ κ' σ := by
  unfold staticScore capScore levelScore
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hw : 0 ≤ Real.exp (-(b₀ * m i)) := (Real.exp_pos _).le
  by_cases hi : short i
  · simp only [hi, if_true]
    nlinarith [mul_nonneg hw (sq_nonneg ((1 : ℝ) / d -
      rowT G v F i (SC.Phi.Geo3.rhoN4 G v (F.R i) Cm Cp N (F.pos i)) σ))]
  · simp only [hi, Bool.false_eq_true, if_false]
    calc
      _ ≤ Real.exp (-(b₀ * m i)) *
          (2 * ((1 : ℝ) / d -
            rowT G v F i (SC.Phi.Geo3.rhoN4 G v (F.R i) Cm Cp N (F.pos i)) σ) ^ 2 +
          4 / (1 - Real.exp (-κ')) * ∑ r ∈ range (F.R i), Real.exp (κ' * r) *
            (rowA G v Cm F r ell i σ ^ 2 + |rowE G v N Cm Cp F r i σ|)) :=
        mul_le_mul_of_nonneg_left (long_static_sq_le G hd v N Cm Cp F ell hκ' i σ (hell i σ)) hw
      _ = _ := by ring

/-- Entropy bounds for two score parts give their exponential moment (`levels.md:253-255`). -/
private theorem moment_of_static_level {Ω : Type} [Fintype Ω]
    (μ score static level : Ω → ℝ) (hμ : ∀ σ, 0 ≤ μ σ) (hμ1 : ∑ σ, μ σ = 1)
    {Z Y Cs Cl : ℝ} (hCs : 0 < Cs) (hCl : 0 < Cl)
    (hscore : ∀ σ, score σ ≤ static σ + level σ)
    (hstatic : ∀ ν, Probe2A5.ProbAC ν μ →
      ∑ σ, ν σ * static σ ≤ Cs * (SCProb.kl ν μ + Z + Y))
    (hlevel : ∀ ν, Probe2A5.ProbAC ν μ →
      ∑ σ, ν σ * level σ ≤ Cl * (SCProb.kl ν μ + Z + Y)) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∑ σ, μ σ * Real.exp (c * score σ) ≤ Real.exp (C * (Z + Y)) := by
  let C₁ := Cs + Cl
  let c := (2 * C₁)⁻¹
  have hC₁ : 0 < C₁ := add_pos hCs hCl
  have hc : 0 < c := by dsimp [c]; positivity
  have hcC : c * C₁ < 1 := by
    dsimp [c]
    rw [show (2 * C₁)⁻¹ * C₁ = 1 / 2 by field_simp]
    norm_num
  refine ⟨c, c * C₁, hc, mul_nonneg hc.le hC₁.le, ?_⟩
  apply Probe2A5.condMoment_of_entropy μ score hμ hμ1 hc hcC
  intro ν hν
  calc
    ∑ σ, ν σ * score σ ≤ ∑ σ, ν σ * (static σ + level σ) :=
      sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hscore σ) (hν.1 σ)
    _ = (∑ σ, ν σ * static σ) + ∑ σ, ν σ * level σ := by
      simp only [mul_add, sum_add_distrib]
    _ ≤ Cs * (SCProb.kl ν μ + Z + Y) + Cl * (SCProb.kl ν μ + Z + Y) :=
      add_le_add (hstatic ν hν) (hlevel ν hν)
    _ = C₁ * (SCProb.kl ν μ + (Z + Y)) := by dsimp [C₁]; ring

/-- Fibres over bounded window coordinates regroup a finite row sum (`levels.md:253-255`). -/
private theorem sum_by_window {ι : Type} [Fintype ι] [DecidableEq ι]
    (m o : ι → ℕ) (M co : ℕ) (hm : ∀ i, m i < M) (ho : ∀ i, o i < M + co)
    (f : ι → ℝ) :
    ∑ i, f i = ∑ mo ∈ range M ×ˢ range (M + co),
      ∑ i ∈ univ.filter (fun i => (m i, o i) = mo), f i := by
  symm
  apply sum_fiberwise_of_maps_to
  intro i _
  exact mem_product.2 ⟨mem_range.2 (hm i), mem_range.2 (ho i)⟩

/-- Empty larger-offset fibres reduce the rectangular window sum (`levels.md:253-255`). -/
private theorem sum_windows_eq (X : ℕ → ℕ → ℝ) (M co : ℕ)
    (hX : ∀ m o, m + co ≤ o → X m o = 0) :
    ∑ m ∈ range M, ∑ o ∈ range (M + co), X m o =
      ∑ m ∈ range M, ∑ o ∈ range (m + co), X m o := by
  refine sum_congr rfl fun m hm => ?_
  symm
  apply sum_subset (range_mono (by have := mem_range.1 hm; omega))
  intro o ho hno
  exact hX m o (by simp only [mem_range, not_lt] at hno; exact hno)

private def levelConst (b₀ κ κ' C15 : ℝ) (co : ℕ) : ℝ :=
  (Real.exp (-b₀) / (1 - Real.exp (-b₀)) ^ 2 + co / (1 - Real.exp (-b₀))) *
    (C15 * (1 / (1 - Real.exp (-(κ - κ'))))) + 1

private theorem levelConst_pos {b₀ κ κ' C15 : ℝ} (co : ℕ)
    (hb₀ : 0 < b₀) (hκκ : κ' < κ) (hC15 : 0 < C15) : 0 < levelConst b₀ κ κ' C15 co := by
  have hq : Real.exp (-(κ - κ')) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hb : Real.exp (-b₀) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hq0 : 0 < Real.exp (-(κ - κ')) := Real.exp_pos _
  have hb0 : 0 < Real.exp (-b₀) := Real.exp_pos _
  unfold levelConst
  positivity

/-- The per-window level hypothesis gives the full level entropy bound (`levels.md:253-255`). -/
private theorem level_entropy {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (v : ℕ → V) (N Cm Cp : ℕ) (F : LvRows V d ι) (m o : ι → ℕ) (short : ι → Bool)
    (ell : ι → (V → Bool) → ℕ) {b₀ κ κ' C15 Z Y : ℝ}
    (hb₀ : 0 < b₀) (hκκ : κ' < κ) (hC15 : 0 < C15) (hZ : 0 ≤ Z) (hY : 0 ≤ Y)
    (hoff : ∀ i, o i < m i + co)
    (hlev : ∀ ν, Probe2A5.ProbAC ν (SCCutsPre.muC G d) → ∀ (m₁ o₁ r : ℕ),
      ∑ σ, ν σ * ∑ i ∈ univ.filter (fun i => m i = m₁ ∧ o i = o₁ ∧ short i = false),
          (rowA G v Cm F r ell i σ ^ 2 + |rowE G v N Cm Cp F r i σ|) ≤
        C15 * Real.exp (-κ * r) * (Z + SCProb.kl ν (SCCutsPre.muC G d))) :
    ∀ ν, Probe2A5.ProbAC ν (SCCutsPre.muC G d) →
      ∑ σ, ν σ * levelScore G v N Cm Cp F m short ell b₀ κ' σ ≤
        levelConst b₀ κ κ' C15 co * (SCProb.kl ν (SCCutsPre.muC G d) + Z + Y) := by
  classical
  let M := (univ.sup m) + 1
  let Rmax := (univ.sup fun i => F.R i) + 1
  have hm : ∀ i, m i < M := by
    intro i
    exact Nat.lt_succ_of_le (le_sup (f := m) (mem_univ i))
  have hR : ∀ i, F.R i < Rmax := by
    intro i
    exact Nat.lt_succ_of_le (le_sup (f := fun i => F.R i) (mem_univ i))
  have ho : ∀ i, o i < M + co := by
    intro i
    have hmi := hm i
    have hoi := hoff i
    omega
  let X : ι → ℕ → (V → Bool) → ℝ := fun i r σ =>
    rowA G v Cm F r ell i σ ^ 2 + |rowE G v N Cm Cp F r i σ|
  have hext (i : ι) (σ : V → Bool) :
      (if short i then 0 else ∑ r ∈ range (F.R i), Real.exp (κ' * r) * X i r σ) =
        ∑ r ∈ range Rmax, if r < F.R i ∧ short i = false then Real.exp (κ' * r) * X i r σ else 0 := by
    by_cases hi : short i
    · simp [hi]
    · simp only [hi, Bool.false_eq_true, if_false, and_true]
      rw [← sum_filter]
      congr 1
      ext r
      simp only [mem_filter, mem_range]
      exact ⟨fun h => ⟨lt_trans h (hR i), h⟩, And.right⟩
  have hdecomp (σ : V → Bool) : levelScore G v N Cm Cp F m short ell b₀ κ' σ =
      ∑ m₁ ∈ range M, ∑ o₁ ∈ range (M + co), Real.exp (-(b₀ * m₁)) *
        ∑ r ∈ range Rmax, Real.exp (κ' * r) *
          ∑ i ∈ univ.filter (fun i => m i = m₁ ∧ o i = o₁ ∧ r < F.R i ∧ short i = false), X i r σ := by
    unfold levelScore
    change (∑ i, Real.exp (-(b₀ * m i)) * (if short i then 0 else
      ∑ r ∈ range (F.R i), Real.exp (κ' * r) * X i r σ)) = _
    simp_rw [hext]
    rw [sum_by_window m o M co hm ho, sum_product]
    refine sum_congr rfl fun m₁ _ => sum_congr rfl fun o₁ _ => ?_
    rw [mul_sum]
    simp_rw [mul_sum, mul_ite, mul_zero]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    rw [← sum_filter]
    have hf : (univ.filter (fun i => (m i, o i) = (m₁, o₁))).filter
        (fun i => r < F.R i ∧ short i = false) =
        univ.filter (fun i => m i = m₁ ∧ o i = o₁ ∧ r < F.R i ∧ short i = false) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq]
      tauto
    rw [hf]
    refine sum_congr rfl fun i hi => ?_
    have hmi : m i = m₁ := (mem_filter.1 hi).2.1
    have hri : r < F.R i := (mem_filter.1 hi).2.2.2.1
    have hsi : short i = false := (mem_filter.1 hi).2.2.2.2
    simp [hmi, hri, hsi]
  let q := Real.exp (-(κ - κ'))
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by
    dsimp [q]
    rw [show -(κ - κ') = -κ + κ' by ring]
    exact Real.exp_lt_one_iff.2 (by linarith)
  let Gc := 1 / (1 - q)
  let Wb := Real.exp (-b₀) / (1 - Real.exp (-b₀)) ^ 2 + co / (1 - Real.exp (-b₀))
  have hGc : 0 < Gc := by dsimp [Gc]; positivity
  have hb₀q : Real.exp (-b₀) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hWb : 0 < Wb := by
    dsimp [Wb]
    have h0 : 0 < Real.exp (-b₀) := Real.exp_pos _
    have h1 : 0 < 1 - Real.exp (-b₀) := by linarith
    positivity
  intro ν hν
  let Wc : ℕ → ℕ → ℕ → ℝ := fun m₁ o₁ r =>
    ∑ σ, ν σ * ∑ i ∈ univ.filter (fun i =>
      m i = m₁ ∧ o i = o₁ ∧ r < F.R i ∧ short i = false), X i r σ
  let W : ℕ → ℕ → ℕ → ℝ := fun m₁ o₁ r =>
    ∑ σ, ν σ * ∑ i ∈ univ.filter (fun i => m i = m₁ ∧ o i = o₁ ∧ short i = false), X i r σ
  let Xc : ℕ → ℕ → ℝ := fun m₁ o₁ => ∑ r ∈ range Rmax, Real.exp (κ' * r) * Wc m₁ o₁ r
  let Xwin : ℕ → ℕ → ℝ := fun m₁ o₁ => ∑ r ∈ range Rmax, Real.exp (κ' * r) * W m₁ o₁ r
  have hμ : ∀ σ, 0 ≤ SCCutsPre.muC G d σ :=
    (SCProb.hcMu_prob G (fun _ => lamc d) (fun _ => (lamc_pos hd).le)).1
  have hμ1 : ∑ σ, SCCutsPre.muC G d σ = 1 :=
    (SCProb.hcMu_prob G (fun _ => lamc d) (fun _ => (lamc_pos hd).le)).2
  have hkl : 0 ≤ SCProb.kl ν (SCCutsPre.muC G d) := by
    apply SCProb.kl_nonneg_of_le ν _ hν.1 hμ hν.2.2
    rw [hν.2.1, hμ1]
  have hZkl : 0 ≤ Z + SCProb.kl ν (SCCutsPre.muC G d) := add_nonneg hZ hkl
  have hWc_le (m₁ o₁ r : ℕ) : Wc m₁ o₁ r ≤ W m₁ o₁ r := by
    unfold Wc W
    refine sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left ?_ (hν.1 σ)
    refine sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro i hi
      simp only [mem_filter] at hi ⊢
      tauto
    · intro i _ _
      exact add_nonneg (sq_nonneg _) (abs_nonneg _)
  have hW_le (m₁ o₁ r : ℕ) : W m₁ o₁ r ≤
      C15 * Real.exp (-κ * r) * (Z + SCProb.kl ν (SCCutsPre.muC G d)) := by
    simpa [W, X] using hlev ν hν m₁ o₁ r
  have hrewrite : ∑ σ, ν σ * levelScore G v N Cm Cp F m short ell b₀ κ' σ =
      ∑ m₁ ∈ range M, ∑ o₁ ∈ range (M + co), Real.exp (-(b₀ * m₁)) * Xc m₁ o₁ := by
    simp_rw [hdecomp]
    unfold Xc Wc
    simp only [mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun m₁ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun o₁ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    refine sum_congr rfl fun σ _ => ?_
    ring
  have hcap : ∑ m₁ ∈ range M, ∑ o₁ ∈ range (M + co), Real.exp (-(b₀ * m₁)) * Xc m₁ o₁ ≤
      ∑ m₁ ∈ range M, ∑ o₁ ∈ range (M + co), Real.exp (-(b₀ * m₁)) * Xwin m₁ o₁ := by
    refine sum_le_sum fun m₁ _ => sum_le_sum fun o₁ _ => ?_
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    unfold Xc Xwin
    refine sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hWc_le m₁ o₁ r) (Real.exp_pos _).le
  have hXwin (m₁ o₁ : ℕ) : Xwin m₁ o₁ ≤ C15 * Gc * (Z + SCProb.kl ν (SCCutsPre.muC G d)) := by
    calc
      Xwin m₁ o₁ ≤ ∑ r ∈ range Rmax, Real.exp (κ' * r) *
          (C15 * Real.exp (-κ * r) * (Z + SCProb.kl ν (SCCutsPre.muC G d))) := by
        unfold Xwin
        exact sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hW_le m₁ o₁ r) (Real.exp_pos _).le
      _ = ∑ r ∈ range Rmax, C15 * q ^ r * (Z + SCProb.kl ν (SCCutsPre.muC G d)) := by
        refine sum_congr rfl fun r _ => ?_
        calc
          _ = C15 * (Real.exp (κ' * r) * Real.exp (-κ * r)) *
              (Z + SCProb.kl ν (SCCutsPre.muC G d)) := by ring
          _ = _ := by
            rw [show Real.exp (κ' * r) * Real.exp (-κ * r) = q ^ r by
              simpa [q] using Probe3LEVELS.exp_level κ κ' r]
      _ = C15 * (∑ r ∈ range Rmax, q ^ r) * (Z + SCProb.kl ν (SCCutsPre.muC G d)) := by
        rw [mul_sum, sum_mul]
      _ ≤ C15 * Gc * (Z + SCProb.kl ν (SCCutsPre.muC G d)) := by
        apply mul_le_mul_of_nonneg_right _ hZkl
        apply mul_le_mul_of_nonneg_left _ hC15.le
        exact Probe3LEVELS.geom_partial_le hq0.le hq1 Rmax
  have hwindow := Probe3LEVELS.window_weight_sum Xwin M co hb₀
    (mul_nonneg (mul_nonneg hC15.le hGc.le) hZkl) hXwin
  have hzero (m₁ o₁ : ℕ) (ho₁ : m₁ + co ≤ o₁) : Xwin m₁ o₁ = 0 := by
    have hfilter : univ.filter (fun i => m i = m₁ ∧ o i = o₁ ∧ short i = false) = ∅ := by
      ext i
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro hi
        have hoi := hoff i
        have hoo : o i = o₁ := hi.2.1
        omega
      · intro hi
        exact (notMem_empty i hi).elim
    unfold Xwin W
    simp [hfilter]
  have hwindow' : ∑ m₁ ∈ range M, ∑ o₁ ∈ range (M + co),
      Real.exp (-(b₀ * m₁)) * Xwin m₁ o₁ ≤
      (C15 * Gc * (Z + SCProb.kl ν (SCCutsPre.muC G d))) *
        (Real.exp (-b₀) / (1 - Real.exp (-b₀)) ^ 2 + co / (1 - Real.exp (-b₀))) := by
    calc
      _ = ∑ m₁ ∈ range M, ∑ o₁ ∈ range (m₁ + co), Real.exp (-(b₀ * m₁)) * Xwin m₁ o₁ := by
        apply sum_windows_eq
        intro m₁ o₁ ho₁
        simp [hzero m₁ o₁ ho₁]
      _ ≤ _ := by simpa only [neg_mul] using hwindow
  calc
    ∑ σ, ν σ * levelScore G v N Cm Cp F m short ell b₀ κ' σ =
        ∑ m₁ ∈ range M, ∑ o₁ ∈ range (M + co), Real.exp (-(b₀ * m₁)) * Xc m₁ o₁ := hrewrite
    _ ≤ ∑ m₁ ∈ range M, ∑ o₁ ∈ range (M + co), Real.exp (-(b₀ * m₁)) * Xwin m₁ o₁ := hcap
    _ ≤ (C15 * Gc * (Z + SCProb.kl ν (SCCutsPre.muC G d))) *
        (Real.exp (-b₀) / (1 - Real.exp (-b₀)) ^ 2 + co / (1 - Real.exp (-b₀))) := hwindow'
    _ = (Wb * (C15 * Gc)) * (Z + SCProb.kl ν (SCCutsPre.muC G d)) := by ring
    _ ≤ (Wb * (C15 * Gc)) * (SCProb.kl ν (SCCutsPre.muC G d) + Z + Y) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hWb.le (mul_nonneg hC15.le hGc.le))
      linarith
    _ ≤ (Wb * (C15 * Gc) + 1) * (SCProb.kl ν (SCCutsPre.muC G d) + Z + Y) := by
      nlinarith [add_nonneg hkl (add_nonneg hZ hY)]

/-- A (Q1) path cost dominating `zN5` (`levels.md:55-57`; `SCPathCount.n1a`, `SCTransport.pc_V0`). -/
private theorem zN5_dom {d : ℕ} (hd : 2 ≤ d) : ∃ Z : SCTransport.PathFam, SCTransport.IsPathCost d Z ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ P : List V, zN5 G d P ≤ Z V G P := by
  obtain ⟨Ch, hCh, hP4⟩ := SCCutsPre.p4_charge hd
  have hV := SCTransport.pc_V0 hd Ch (fun V _ _ G _ => SCCutsPre.cutCharge G d)
    (fun V _ _ G _ hdeg => (hP4 V G hdeg).1) (fun V _ _ G _ hdeg => (hP4 V G hdeg).2.1)
  refine ⟨_, SCTransport.isPathCost_add (SCPathCount.n1a hd) hV, fun V _ _ G _ hdeg P => ?_⟩
  have h0 : ∀ x, 0 ≤ SCCutsPre.V0c G d x := fun x => V0c_nonneg G hd hdeg x
  have hsub : ∑ x ∈ P.toFinset, SCCutsPre.V0c G d x ≤
      ∑ x ∈ SCTransport.setA G P, SCCutsPre.V0c G d x :=
    sum_le_sum_of_subset_of_nonneg subset_union_left (fun x _ _ => h0 x)
  change SCPathCount.pcN1a d V G P + ∑ x ∈ P.toFinset, SCCutsPre.V0c G d x ≤
    SCPathCount.pcN1a d V G P + (1 + ∑ x ∈ SCTransport.setA G P, SCCutsPre.V0c G d x)
  linarith

/-- An unshifted actual tree is the explicit pin only at cap `≤ 1` or below a real depth-one leaf
(`levels.md:69`; `projection.md:104`). -/
private theorem pin_cases {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (T : SCCutsPre.Cut V d)
    (pm : V → V → Bool) (r : ℕ) (hroot : ([] : Wd d) ∈ T.S)
    (h : ([] : Wd d) ∉ (treeP T [] pm r).S) : r ≤ 1 ∨ ∃ γ ∈ T.P, γ.length = 1 := by
  by_contra hc
  push Not at hc
  obtain ⟨hr, hP⟩ := hc
  apply h
  simp only [treeP, promCut, treeU, subCut, truncCut, promPar, List.drop_zero, List.nil_prefix,
    mem_filter, List.length_nil, List.prefix_nil]
  refine ⟨mem_image.2 ⟨[], by simp [hroot]; omega, rfl⟩, fun q hq hq0 => ?_⟩
  obtain ⟨γ, hγ, rfl⟩ := mem_image.1 hq
  simp only [mem_filter, mem_image, mem_union, and_true, List.nil_append] at hγ
  obtain ⟨⟨γ', hγ', rfl⟩, hne, -⟩ := hγ
  have hlen : γ'.length = 1 := by
    have h1 : γ'.dropLast.length = 0 := by rw [hq0]; rfl
    rw [List.length_dropLast] at h1
    have h2 : γ'.length ≠ 0 := by simpa using hne
    omega
  rcases hγ' with h' | h'
  · exact hP γ' h'.1 hlen
  · have := h'.2
    omega

section VAct

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
  {ι : Type} [Fintype ι]

private theorem dinv_le_one (hd : 2 ≤ d) : (d : ℝ)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ d))

private theorem vAct_nonneg (v : ℕ → V) (N Cm Cp : ℕ) (F : LvRows V d ι) (i : ι) :
    0 ≤ vAct G v N Cm Cp F i :=
  le_trans (by positivity) (le_max_right _ _)

private theorem vAct_le_one (hd : 2 ≤ d) (v : ℕ → V) (N K Cadm CB g Cm Cp : ℕ) (F : LvRows V d ι)
    (i : ι) (hrow : RowOK G d v N K Cadm CB g F i) : vAct G v N Cm Cp F i ≤ 1 :=
  max_le hrow.whi (pow_le_one₀ (by positivity) (dinv_le_one hd))

private theorem V0c_le_vAct (v : ℕ → V) (N K Cadm CB g Cm Cp : ℕ) (F : LvRows V d ι)
    (i : ι) (hrow : RowOK G d v N K Cadm CB g F i) :
    SCCutsPre.V0c G d (F.x i) ≤ vAct G v N Cm Cp F i :=
  hrow.wlo.trans (le_max_left _ _)

/-- On a pin row `V_i ≥ d^{-2}/(C_adm+1)` (`levels.md:253`; (P1) leaf mass at a depth-one leaf). -/
private theorem vAct_pin_lb (hd : 2 ≤ d) (v : ℕ → V) (N K Cadm CB g Cm Cp : ℕ) (F : LvRows V d ι)
    (i : ι) (hrow : RowOK G d v N K Cadm CB g F i) (hy : F.y i = [])
    (hpin : ([] : Wd d) ∉ (treeP (F.T i) (F.y i) (F.pm i)
      (SC.Phi.Geo3.rhoN4 G v (F.R i) Cm Cp N (F.pos i))).S) :
    ((d : ℝ)⁻¹) ^ 2 / ((Cadm : ℝ) + 1) ≤ vAct G v N Cm Cp F i := by
  rw [hy] at hpin
  have hd0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := by positivity
  have hC1 : (1 : ℝ) ≤ (Cadm : ℝ) + 1 := by linarith [(Nat.cast_nonneg Cadm : (0 : ℝ) ≤ Cadm)]
  rcases pin_cases (F.T i) (F.pm i) _ hrow.adm.cut.root_mem hpin with hr | ⟨γ, hγ, hlen⟩
  · refine le_trans (div_le_self (by positivity) hC1) (le_trans ?_ (le_max_right _ _))
    exact pow_le_pow_of_le_one hd0 (dinv_le_one hd) (by omega)
  · refine le_trans ?_ (le_max_left _ _)
    have hmass := hrow.adm.mass
    have hlm : ((d : ℝ)⁻¹) ^ 2 ≤ SCCutsPre.leafMass d (some (v (F.pos i))) (F.T i) := by
      unfold SCCutsPre.leafMass
      have h1 : ((d : ℝ)⁻¹) ^ (2 * γ.length) ≤ ∑ γ ∈ (F.T i).P, ((d : ℝ)⁻¹) ^ (2 * γ.length) :=
        single_le_sum (f := fun γ : Wd d => ((d : ℝ)⁻¹) ^ (2 * γ.length))
          (fun _ _ => by positivity) hγ
      have h2 : 0 ≤ ∑ γ ∈ (F.T i).S, (SCCutsPre.missing d (some (v (F.pos i))) (F.T i) γ : ℝ) *
          ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1)) := sum_nonneg fun _ _ => by positivity
      rw [hlen] at h1
      linarith
    have hpos : 0 < ((d : ℝ)⁻¹) ^ 2 := by
      have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
      positivity
    have hCW : ((d : ℝ)⁻¹) ^ 2 ≤ (Cadm : ℝ) * F.W i := hlm.trans hmass
    have hC0 : (0 : ℝ) ≤ Cadm := Nat.cast_nonneg _
    have hW0 : 0 ≤ F.W i := by
      by_contra hW
      push Not at hW
      nlinarith
    rw [div_le_iff₀ (by linarith)]
    nlinarith

end VAct

/-- Rows of one window at a common slot root: at most `(d+1)·mult` (distinct pivots, degree `≤ d+1`;
`cuts.md:5`, multiplicity of (P2)). -/
private theorem slot_card_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) (v : ℕ → V) (N : ℕ)
    (hbb : IsBackbone G v N) {ι : Type} [Fintype ι] (F : LvRows V d ι) (s : Finset ι)
    (mult : ℝ) (hmult : 0 ≤ mult) (hpos : ∀ i ∈ s, F.pos i ≤ N)
    (hadj : ∀ i ∈ s, G.Adj (v (F.pos i)) (F.x i))
    (hm : ∀ p, ∑ i ∈ s, Probe3LEVELS.ind (F.pos i = p) ≤ mult) (z : V) :
    ((s.filter (fun i => F.x i = z)).card : ℝ) ≤ ((d : ℝ) + 1) * mult := by
  classical
  set Pz := (range (N + 1)).filter (fun p => G.Adj (v p) z) with hPz
  have hPzc : (Pz.card : ℝ) ≤ (d : ℝ) + 1 := by
    have h1 : Pz.card ≤ (G.neighborFinset z).card := by
      refine card_le_card_of_injOn v (fun p hp => ?_) (fun p hp q hq hpq => ?_)
      · rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset]
        exact ((mem_filter.1 hp).2).symm
      · exact hbb.2 p q (Nat.lt_succ_iff.1 (mem_range.1 (mem_filter.1 hp).1))
          (Nat.lt_succ_iff.1 (mem_range.1 (mem_filter.1 hq).1)) hpq
    rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
    exact_mod_cast h1.trans (hdeg z)
  calc ((s.filter (fun i => F.x i = z)).card : ℝ)
      = ∑ i ∈ s.filter (fun i => F.x i = z), (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ s.filter (fun i => F.x i = z), ∑ p ∈ Pz, Probe3LEVELS.ind (F.pos i = p) := by
      refine sum_le_sum fun i hi => ?_
      have hi' := mem_filter.1 hi
      have hmem : F.pos i ∈ Pz := mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le (hpos i hi'.1)),
        by rw [← hi'.2]; exact hadj i hi'.1⟩
      have := single_le_sum (f := fun p => Probe3LEVELS.ind (F.pos i = p))
        (fun p _ => Probe3LEVELS.ind_nonneg _) hmem
      simpa [Probe3LEVELS.ind] using this
    _ = ∑ p ∈ Pz, ∑ i ∈ s.filter (fun i => F.x i = z), Probe3LEVELS.ind (F.pos i = p) := sum_comm
    _ ≤ ∑ p ∈ Pz, mult := by
      refine sum_le_sum fun p _ => le_trans ?_ (hm p)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => Probe3LEVELS.ind_nonneg _)
    _ = (Pz.card : ℝ) * mult := by simp
    _ ≤ ((d : ℝ) + 1) * mult := mul_le_mul_of_nonneg_right hPzc hmult

/-- A window-wise bound `e^{-b m₁} Σ_{window} g ≤ e^{-η m₁} B` sums to `B·W(η)` over all windows
(`levels.md:255` "Sum with `η < b₀` over all `m` with at most `m+O(1)` offsets"). -/
private theorem window_regroup {ι : Type} [Fintype ι] [DecidableEq ι] (m o : ι → ℕ) (co : ℕ)
    (hoff : ∀ i, o i < m i + co) (g : ι → ℝ) {b η Bd : ℝ} (hη : 0 < η) (hB : 0 ≤ Bd)
    (hwin : ∀ m₁ o₁ : ℕ, Real.exp (-(b * m₁)) *
      ∑ i ∈ univ.filter (fun i => m i = m₁ ∧ o i = o₁), g i ≤ Real.exp (-(η * m₁)) * Bd) :
    ∑ i, Real.exp (-(b * m i)) * g i ≤
      Bd * (Real.exp (-η) / (1 - Real.exp (-η)) ^ 2 + co / (1 - Real.exp (-η))) := by
  let M := (univ.sup m) + 1
  have hm : ∀ i, m i < M := fun i => Nat.lt_succ_of_le (le_sup (f := m) (mem_univ i))
  have ho : ∀ i, o i < M + co := fun i => by have := hm i; have := hoff i; omega
  let X : ℕ → ℕ → ℝ := fun m₁ o₁ =>
    Real.exp (-(b * m₁)) * ∑ i ∈ univ.filter (fun i => m i = m₁ ∧ o i = o₁), g i
  have hfib (m₁ o₁ : ℕ) : ∑ i ∈ univ.filter (fun i => (m i, o i) = (m₁, o₁)),
      Real.exp (-(b * m i)) * g i = X m₁ o₁ := by
    have hf : univ.filter (fun i => (m i, o i) = (m₁, o₁)) =
        univ.filter (fun i => m i = m₁ ∧ o i = o₁) := by
      ext i; simp
    rw [hf]
    show _ = Real.exp (-(b * m₁)) * _
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [(mem_filter.1 hi).2.1]
  calc ∑ i, Real.exp (-(b * m i)) * g i
      = ∑ m₁ ∈ range M, ∑ o₁ ∈ range (M + co), X m₁ o₁ := by
        rw [sum_by_window m o M co hm ho, sum_product]
        exact sum_congr rfl fun m₁ _ => sum_congr rfl fun o₁ _ => hfib m₁ o₁
    _ = ∑ m₁ ∈ range M, ∑ o₁ ∈ range (m₁ + co), X m₁ o₁ := by
        apply sum_windows_eq
        intro m₁ o₁ ho₁
        have : univ.filter (fun i => m i = m₁ ∧ o i = o₁) = ∅ := by
          ext i
          simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
          intro h1 h2
          have := hoff i
          omega
        simp [X, this]
    _ ≤ ∑ m₁ ∈ range M, ∑ o₁ ∈ range (m₁ + co), Real.exp (-η * m₁) * Bd := by
        refine sum_le_sum fun m₁ _ => sum_le_sum fun o₁ _ => ?_
        rw [neg_mul]
        exact hwin m₁ o₁
    _ ≤ _ := Probe3LEVELS.window_weight_sum (fun _ _ => Bd) M co hη hB (fun _ _ => le_rfl)

/-- **The actual-cap entropy bound** (`levels.md:253-255`): per window, (P2) at the completed cuts
(`hP2`, `hFF`) and the summed price (`hN3`); pin rows by `vAct_pin_lb`; the bias by `yBias`. -/
private theorem capE {d : ℕ} (hd : 2 ≤ d) (hP2 : P2Iface d) (hFF : FrowFwdIface d)
    (hN3 : N3SumStmt d) (K Cadm CB co Cm Cp : ℕ) (hCm : 3 ≤ Cm) (hCp : 3 ≤ Cp) (K₂ C₂ : ℕ)
    (Z₃ : SCTransport.PathFam) (hZ₃ : SCTransport.IsPathCost d Z₃) (C₃ : ℝ → ℝ)
    (mult : ℝ) (hmult : 0 ≤ mult) :
    ∃ Z : SCTransport.PathFam, SCTransport.IsPathCost d Z ∧
        (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
          (∀ v, G.degree v ≤ d + 1) → ∀ P : List V, zN5 G d P ≤ Z V G P) ∧
        ∀ b₀ : ℝ, 0 < b₀ → ∃ Ccap : ℝ, 0 ≤ Ccap ∧
          ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
            (∀ x, G.degree x ≤ d + 1) → ∀ (v : ℕ → V) (N : ℕ), IsBackbone G v N →
            ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (F : LvRows V d ι) (m o : ι → ℕ),
              (∀ i, RowOK G d v N K Cadm CB 1 F i) → (∀ i, F.y i = []) →
              (∀ i, o i < m i + co) →
              (∀ m₁ o₁ p, ∑ i ∈ univ.filter (fun i => m i = m₁ ∧ o i = o₁),
                Probe3LEVELS.ind (F.pos i = p) ≤ mult) →
              (∀ η : ℝ, 0 < η → ∀ m₁ o₁ : ℕ,
                ∑ i ∈ univ.filter (fun i => m i = m₁ ∧ o i = o₁), F.W i ≤
                  C₃ η * Real.exp (η * m₁) * Z₃ V G (bbList v N)) →
              (∀ i, ([] : Wd d) ∈ (treeP (F.T i) (F.y i) (F.pm i)
                  (SC.Phi.Geo3.rhoN4 G v (F.R i) Cm Cp N (F.pos i))).S → ∃ Tc : SCCutsPre.Cut V d,
                SCCutsPre.IsAdmCut G d G K₂ C₂ (F.x i) none
                  (SCTransport.rIdx d (vAct G v N Cm Cp F i)) (vAct G v N Cm Cp F i) Tc ∧
                SCCutsPre.CutEq d (SCCutsPre.fwdPart d Tc (v (F.pos i)))
                  (treeP (F.T i) (F.y i) (F.pm i)
                    (SC.Phi.Geo3.rhoN4 G v (F.R i) Cm Cp N (F.pos i)))) →
              ∀ ν : (V → Bool) → ℝ, Probe2A5.ProbAC ν (SCCutsPre.muC G d) →
                ∑ σ, ν σ * capScore G v N Cm Cp F m b₀ σ ≤
                  Ccap * (SCProb.kl ν (SCCutsPre.muC G d) + Z V G (bbList v N) +
                    yBias G v F) := by
  obtain ⟨Zp, cp, Cq, hZp, hcp, hCq, HP2⟩ := hP2 K₂ C₂ ⌈((d : ℝ) + 1) * mult⌉₊
  obtain ⟨ZN, hZN, hZNge⟩ := zN5_dom hd
  have hZp1 := hZp
  obtain ⟨_, _, _, HZp⟩ := hZp1
  have hZ31 := hZ₃
  obtain ⟨_, _, _, HZ3⟩ := hZ31
  have hZN1 := hZN
  obtain ⟨_, _, _, HZN⟩ := hZN1
  refine ⟨fun V _ _ G _ P => Zp V G P + Z₃ V G P + ZN V G P,
    SCTransport.isPathCost_add (SCTransport.isPathCost_add hZp hZ₃) hZN, ?_, ?_⟩
  · intro V _ _ G _ hdeg P
    have h1 := (HZp V G hdeg).1 P
    have h2 := (HZ3 V G hdeg).1 P
    have h3 := hZNge V G hdeg P
    show zN5 G d P ≤ Zp V G P + Z₃ V G P + ZN V G P
    linarith
  intro b₀ hb₀
  obtain ⟨CN, hCN, HN3⟩ := hN3 K Cadm CB 1 Cm Cp mult hCm hCp hmult
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = b₀ / 2 := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηdef]; positivity
  obtain ⟨c₀, hc₀def⟩ : ∃ c₀ : ℝ, c₀ = ((d : ℝ)⁻¹) ^ 2 / ((Cadm : ℝ) + 1) := ⟨_, rfl⟩
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hc₀ : 0 < c₀ := by rw [hc₀def]; positivity
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = 2 * max (C₃ η) 0 + CN := ⟨_, rfl⟩
  have hA : 0 ≤ A := by rw [hAdef]; have := le_max_right (C₃ η) 0; linarith
  obtain ⟨Y1, hY1def⟩ : ∃ Y1 : ℝ, Y1 = 2 * Cq / cp + 1 / c₀ := ⟨_, rfl⟩
  have hY1 : 0 ≤ Y1 := by rw [hY1def]; positivity
  obtain ⟨K1, hK1def⟩ : ∃ K1 : ℝ, K1 = Y1 * A + 2 / cp + 2 * Cq / cp := ⟨_, rfl⟩
  have hK1 : 0 ≤ K1 := by rw [hK1def]; positivity
  obtain ⟨Wη, hWdef⟩ : ∃ Wη : ℝ,
      Wη = Real.exp (-η) / (1 - Real.exp (-η)) ^ 2 + co / (1 - Real.exp (-η)) := ⟨_, rfl⟩
  have hq1 : Real.exp (-η) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hWη : 0 ≤ Wη := by
    have h1 : 0 < 1 - Real.exp (-η) := by linarith
    have h2 := Real.exp_pos (-η)
    rw [hWdef]; positivity
  refine ⟨2 + Wη * K1, by positivity, ?_⟩
  intro V _ _ G _ hdeg v N hbb ι _ _ F m o hrow hy0 hoff hmult' hN3w hcomp ν hν
  classical
  have hμ0 : ∀ σ, 0 ≤ SCCutsPre.muC G d σ := muC_nonneg G hd
  have hμ1 : ∑ σ, SCCutsPre.muC G d σ = 1 :=
    (SCProb.hcMu_prob G (fun _ => lamc d) (fun _ => (lamc_pos hd).le)).2
  have hkl : 0 ≤ SCProb.kl ν (SCCutsPre.muC G d) :=
    SCProb.kl_nonneg_of_le ν _ hν.1 hμ0 hν.2.2 (by rw [hν.2.1, hμ1])
  have hY : 0 ≤ yBias G v F := sum_nonneg fun i _ => sq_nonneg _
  have hZp0 : 1 ≤ Zp V G (bbList v N) := (HZp V G hdeg).1 _
  have hZ30 : 1 ≤ Z₃ V G (bbList v N) := (HZ3 V G hdeg).1 _
  have hZN0 : 1 ≤ ZN V G (bbList v N) := (HZN V G hdeg).1 _
  have hzN5 : zN5 G d (bbList v N) ≤ ZN V G (bbList v N) := hZNge V G hdeg _
  have hC3 : 0 ≤ C₃ η := by
    have h := hN3w η hη 0 co
    have hempty : univ.filter (fun i => m i = 0 ∧ o i = co) = ∅ := by
      ext i
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
      intro h1 h2
      have := hoff i
      omega
    rw [hempty, sum_empty] at h
    simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at h
    by_contra hc
    push Not at hc
    have := mul_neg_of_neg_of_pos hc (by linarith only [hZ30] : (0 : ℝ) < Z₃ V G (bbList v N))
    linarith only [this, h]
  -- the completed cuts
  let np : ι → Prop := fun i => ([] : Wd d) ∈ (treeP (F.T i) (F.y i) (F.pm i)
      (SC.Phi.Geo3.rhoN4 G v (F.R i) Cm Cp N (F.pos i))).S
  let Tc : ι → SCCutsPre.Cut V d := fun i =>
    if h : np i then Classical.choose (hcomp i h) else F.T i
  have hTc : ∀ i (h : np i), SCCutsPre.IsAdmCut G d G K₂ C₂ (F.x i) none
      (SCTransport.rIdx d (vAct G v N Cm Cp F i)) (vAct G v N Cm Cp F i) (Tc i) ∧
      SCCutsPre.CutEq d (SCCutsPre.fwdPart d (Tc i) (v (F.pos i)))
        (treeP (F.T i) (F.y i) (F.pm i) (SC.Phi.Geo3.rhoN4 G v (F.R i) Cm Cp N (F.pos i))) := by
    intro i h
    simp only [Tc, dif_pos h]
    exact Classical.choose_spec (hcomp i h)
  let Fc : ι → (V → Bool) → ℝ := fun i σ =>
    SCCutsPre.Frow (SCCutsPre.muC G d) (v (F.pos i)) (F.x i) (Tc i) σ
  let g0 : ι → (V → Bool) → ℝ := fun i σ =>
    if np i then 2 * Fc i σ ^ 2 else vAct G v N Cm Cp F i / c₀
  let g : ι → ℝ := fun i =>
    if np i then 2 * ∑ σ, ν σ * Fc i σ ^ 2 else vAct G v N Cm Cp F i / c₀
  -- pointwise bound of one row at its actual cap
  have hrowpt : ∀ i σ, 0 < SCCutsPre.muC G d σ → Real.exp (-(b₀ * m i)) *
      ((1 : ℝ) / d - rowT G v F i (SC.Phi.Geo3.rhoN4 G v (F.R i) Cm Cp N (F.pos i)) σ) ^ 2 ≤
      2 * (SCCutsPre.sRow (SCCutsPre.muC G d) (v (F.pos i)) (F.x i) - 1 / d) ^ 2 +
        Real.exp (-(b₀ * m i)) * g0 i σ := by
    intro i σ hσ
    have he0 : 0 ≤ Real.exp (-(b₀ * m i)) := (Real.exp_pos _).le
    have he1 : Real.exp (-(b₀ * m i)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : (0 : ℝ) ≤ m i := Nat.cast_nonneg _
      nlinarith)
    have hb0 : 0 ≤ (SCCutsPre.sRow (SCCutsPre.muC G d) (v (F.pos i)) (F.x i) - 1 / d) ^ 2 :=
      sq_nonneg _
    by_cases hi : np i
    · have hg : g0 i σ = 2 * Fc i σ ^ 2 := if_pos hi
      rw [hg]
      have hF := hFF.2 V G (v (F.pos i)) (F.x i) (Tc i) _ (hrow i).adj (hTc i hi).1.cut
        (hTc i hi).2 σ hσ
      have hap : F.apre v i = v (F.pos i) := by simp [LvRows.apre, hy0 i]
      have hlab : (F.T i).lab (F.y i) = F.x i := by rw [hy0 i]; rfl
      rw [rowT_eq_sub_Frow, hap, hlab, ← hF]
      have h1 := sq_sub_le (Real.exp (-(b₀ * m i))) (1 / d)
        (SCCutsPre.sRow (SCCutsPre.muC G d) (v (F.pos i)) (F.x i))
        (SCCutsPre.Frow (SCCutsPre.muC G d) (v (F.pos i)) (F.x i) (Tc i) σ) he0
      have h2 : Real.exp (-(b₀ * m i)) *
          (SCCutsPre.sRow (SCCutsPre.muC G d) (v (F.pos i)) (F.x i) - 1 / d) ^ 2 ≤
          (SCCutsPre.sRow (SCCutsPre.muC G d) (v (F.pos i)) (F.x i) - 1 / d) ^ 2 :=
        mul_le_of_le_one_left hb0 he1
      show _ ≤ _ + Real.exp (-(b₀ * m i)) *
        (2 * SCCutsPre.Frow (SCCutsPre.muC G d) (v (F.pos i)) (F.x i) (Tc i) σ ^ 2)
      linarith
    · have hg : g0 i σ = vAct G v N Cm Cp F i / c₀ := if_neg hi
      rw [hg]
      have hpin := vAct_pin_lb G hd v N K Cadm CB 1 Cm Cp F i (hrow i) (hy0 i) hi
      have hT := SCLevels.fcCut_mem G hd (F.apre v i) (treeP (F.T i) (F.y i) (F.pm i)
        (SC.Phi.Geo3.rhoN4 G v (F.R i) Cm Cp N (F.pos i))) σ
      have hdi : (1 : ℝ) / d ≤ 1 := by rw [one_div]; exact dinv_le_one hd
      have hdi0 : 0 ≤ (1 : ℝ) / d := by positivity
      have hsq : ((1 : ℝ) / d -
          rowT G v F i (SC.Phi.Geo3.rhoN4 G v (F.R i) Cm Cp N (F.pos i)) σ) ^ 2 ≤ 1 := by
        unfold rowT
        nlinarith [hT.1, hT.2]
      have h1 : 1 ≤ vAct G v N Cm Cp F i / c₀ := by
        rw [le_div_iff₀ hc₀, one_mul, hc₀def]; exact hpin
      have h2 : Real.exp (-(b₀ * m i)) *
          ((1 : ℝ) / d - rowT G v F i (SC.Phi.Geo3.rhoN4 G v (F.R i) Cm Cp N (F.pos i)) σ) ^ 2 ≤
          Real.exp (-(b₀ * m i)) * (vAct G v N Cm Cp F i / c₀) :=
        mul_le_mul_of_nonneg_left (hsq.trans h1) he0
      linarith
  -- the score under `ν`: bias plus row weights
  have hpt : ∀ σ, 0 < SCCutsPre.muC G d σ → capScore G v N Cm Cp F m b₀ σ ≤
      2 * yBias G v F + ∑ i, Real.exp (-(b₀ * m i)) * g0 i σ := by
    intro σ hσ
    unfold capScore yBias
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i _ => hrowpt i σ hσ
  have hg : ∀ i, ∑ σ, ν σ * g0 i σ = g i := by
    intro i
    by_cases hi : np i
    · simp only [g0, g, if_pos hi, mul_sum]
      exact sum_congr rfl fun σ _ => by ring
    · simp only [g0, g, if_neg hi]
      rw [← sum_mul, hν.2.1, one_mul]
  have hE : ∑ σ, ν σ * capScore G v N Cm Cp F m b₀ σ ≤
      2 * yBias G v F + ∑ i, Real.exp (-(b₀ * m i)) * g i := by
    calc ∑ σ, ν σ * capScore G v N Cm Cp F m b₀ σ
        ≤ ∑ σ, ν σ * (2 * yBias G v F + ∑ i, Real.exp (-(b₀ * m i)) * g0 i σ) := by
          refine sum_le_sum fun σ _ => ?_
          rcases (hμ0 σ).lt_or_eq with hσ | hσ
          · exact mul_le_mul_of_nonneg_left (hpt σ hσ) (hν.1 σ)
          · rw [hν.2.2 σ hσ.symm, zero_mul, zero_mul]
      _ = 2 * yBias G v F + ∑ i, Real.exp (-(b₀ * m i)) * g i := by
          simp only [mul_add, sum_add_distrib, mul_sum]
          rw [← sum_mul, hν.2.1, one_mul, sum_comm]
          congr 1
          refine sum_congr rfl fun i _ => ?_
          rw [← hg i, mul_sum]
          exact sum_congr rfl fun σ _ => by ring
  -- one window at a time: (P2) at the completed cuts and the summed price (N3-SUM)
  have hsetA : ∀ i, F.x i ∈ SCTransport.setA G (bbList v N) := by
    intro i
    unfold SCTransport.setA
    refine mem_union_right _ (mem_biUnion.2 ⟨v (F.pos i), ?_, ?_⟩)
    · exact List.mem_toFinset.2 (List.mem_map.2
        ⟨F.pos i, List.mem_range.2 (Nat.lt_succ_of_le (hrow i).pos_le), rfl⟩)
    · exact (SimpleGraph.mem_neighborFinset _ _ _).2 (hrow i).adj
  obtain ⟨KL, hKL⟩ : ∃ KL : ℝ, KL = SCProb.kl ν (SCCutsPre.muC G d) := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = Z₃ V G (bbList v N) + zN5 G d (bbList v N) := ⟨_, rfl⟩
  have hzN50 : 0 ≤ zN5 G d (bbList v N) := by
    unfold zN5
    exact add_nonneg (le_trans zero_le_one (pcN1a_ge_one G hd hdeg _))
      (sum_nonneg fun x _ => V0c_nonneg G hd hdeg x)
  have hB0 : 0 ≤ B := by rw [hBdef]; linarith
  obtain ⟨X0, hX0def⟩ : ∃ X0 : ℝ, X0 = 2 / cp * (KL + Cq * Zp V G (bbList v N)) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X0 := by rw [hX0def]; have : 0 ≤ KL := hKL ▸ hkl; positivity
  obtain ⟨Bd, hBddef⟩ : ∃ Bd : ℝ, Bd = X0 + Y1 * A * B := ⟨_, rfl⟩
  have hBd : 0 ≤ Bd := by rw [hBddef]; positivity
  have hwin : ∀ m₁ o₁ : ℕ, Real.exp (-(b₀ * m₁)) *
      ∑ i ∈ univ.filter (fun i => m i = m₁ ∧ o i = o₁), g i ≤ Real.exp (-(η * m₁)) * Bd := by
    intro m₁ o₁
    set s := univ.filter (fun i => m i = m₁ ∧ o i = o₁) with hs
    set s' := s.filter np with hs'
    have hQ := HN3 V G hdeg v N hbb F m o m₁ o₁ η (C₃ η) (Z₃ V G (bbList v N)) hη hC3
      (by linarith) hrow (hmult' m₁ o₁) (hN3w η hη m₁ o₁)
    have hcard : ∀ z, (univ.filter (fun j : {i // i ∈ s'} => F.x j.1 = z)).card ≤
        ⌈((d : ℝ) + 1) * mult⌉₊ := by
      intro z
      have h1 : (univ.filter (fun j : {i // i ∈ s'} => F.x j.1 = z)).card ≤
          (s'.filter (fun i => F.x i = z)).card := by
        refine card_le_card_of_injOn Subtype.val (fun j hj => ?_) Subtype.val_injective.injOn
        rw [Finset.mem_coe, mem_filter] at hj ⊢
        exact ⟨j.2, hj.2⟩
      have h2 := slot_card_le G hdeg v N hbb F s' mult hmult (fun i _ => (hrow i).pos_le)
        (fun i _ => (hrow i).adj) (fun p => le_trans (sum_le_sum_of_subset_of_nonneg
          (filter_subset _ _) (fun _ _ _ => Probe3LEVELS.ind_nonneg _)) (hmult' m₁ o₁ p)) z
      have h3 := Nat.le_ceil (((d : ℝ) + 1) * mult)
      exact h1.trans (by exact_mod_cast h2.trans h3)
    have HPw : SCPositive.logMGF (SCCutsPre.muC G d)
        (fun σ => cp * ∑ j : {i // i ∈ s'}, Fc j.1 σ ^ 2) ≤
        Cq * (Zp V G (bbList v N) + ∑ j : {i // i ∈ s'}, vAct G v N Cm Cp F j.1) :=
      HP2 V G hdeg (bbList v N) (ι := {i // i ∈ s'}) (fun j => v (F.pos j.1)) (fun j => F.x j.1)
        (fun j => vAct G v N Cm Cp F j.1) (fun j => Tc j.1) (fun j => (hrow j.1).adj)
        (fun j => hsetA j.1) hcard (fun j => V0c_le_vAct G v N K Cadm CB 1 Cm Cp F j.1 (hrow j.1))
        (fun j => vAct_le_one G hd v N K Cadm CB 1 Cm Cp F j.1 (hrow j.1))
        (fun j => (hTc j.1 (mem_filter.1 j.2).2).1)
    have hDV : ∑ σ, ν σ * (cp * ∑ j : {i // i ∈ s'}, Fc j.1 σ ^ 2) ≤
        SCProb.kl ν (SCCutsPre.muC G d) + SCPositive.logMGF (SCCutsPre.muC G d)
          (fun σ => cp * ∑ j : {i // i ∈ s'}, Fc j.1 σ ^ 2) :=
      SCProb.dv_gibbs _ _ _ hν.1 hν.2.1 hμ0 hν.2.2
    have e1 : ∑ σ, ν σ * (cp * ∑ j : {i // i ∈ s'}, Fc j.1 σ ^ 2) =
        cp * ∑ i ∈ s', ∑ σ, ν σ * Fc i σ ^ 2 := by
      calc ∑ σ, ν σ * (cp * ∑ j : {i // i ∈ s'}, Fc j.1 σ ^ 2)
          = ∑ σ, ∑ i ∈ s', cp * (ν σ * Fc i σ ^ 2) := sum_congr rfl fun σ _ => by
            rw [Finset.sum_coe_sort s' (fun i => Fc i σ ^ 2), mul_sum, mul_sum]
            exact sum_congr rfl fun i _ => by ring
        _ = ∑ i ∈ s', ∑ σ, cp * (ν σ * Fc i σ ^ 2) := sum_comm
        _ = _ := by
            rw [mul_sum]
            exact sum_congr rfl fun i _ => by rw [mul_sum]
    have e2 : ∑ j : {i // i ∈ s'}, vAct G v N Cm Cp F j.1 = ∑ i ∈ s', vAct G v N Cm Cp F i :=
      Finset.sum_coe_sort s' (fun i => vAct G v N Cm Cp F i)
    have hR : cp * ∑ i ∈ s', ∑ σ, ν σ * Fc i σ ^ 2 ≤
        KL + Cq * (Zp V G (bbList v N) + ∑ i ∈ s', vAct G v N Cm Cp F i) := by
      rw [← e1, ← e2, hKL]
      exact hDV.trans (by linarith)
    have hvn : ∀ i, 0 ≤ vAct G v N Cm Cp F i := fun i => vAct_nonneg G v N Cm Cp F i
    have hQ' : ∑ i ∈ s', vAct G v N Cm Cp F i ≤ ∑ i ∈ s, vAct G v N Cm Cp F i :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => hvn i)
    have hsplit : ∑ i ∈ s, g i ≤ 2 * ∑ i ∈ s', ∑ σ, ν σ * Fc i σ ^ 2 +
        (∑ i ∈ s, vAct G v N Cm Cp F i) / c₀ := by
      calc ∑ i ∈ s, g i ≤ ∑ i ∈ s, ((if np i then 2 * ∑ σ, ν σ * Fc i σ ^ 2 else 0) +
            vAct G v N Cm Cp F i / c₀) := by
            refine sum_le_sum fun i _ => ?_
            have h0 : 0 ≤ vAct G v N Cm Cp F i / c₀ := div_nonneg (hvn i) hc₀.le
            by_cases hi : np i
            · simp only [g, if_pos hi]; linarith
            · simp only [g, if_neg hi]; linarith
        _ = _ := by
            rw [sum_add_distrib, ← sum_filter, ← mul_sum, sum_div]
    obtain ⟨E1, hE1⟩ : ∃ E1 : ℝ, E1 = Real.exp (-(η * m₁)) := ⟨_, rfl⟩
    obtain ⟨E2, hE2⟩ : ∃ E2 : ℝ, E2 = Real.exp (η * m₁) := ⟨_, rfl⟩
    have hE1E2 : E1 * E2 = 1 := by rw [hE1, hE2, ← Real.exp_add]; simp
    have hEb : Real.exp (-(b₀ * m₁)) = E1 * E1 := by
      rw [hE1, ← Real.exp_add]; congr 1; rw [hηdef]; ring
    have hE10 : 0 ≤ E1 := hE1 ▸ (Real.exp_pos _).le
    have hE11 : E1 ≤ 1 := by
      rw [hE1]
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hη.le (Nat.cast_nonneg _)))
    have hAQ : ∑ i ∈ s, vAct G v N Cm Cp F i ≤ A * E2 * B := by
      rw [hE2, hBdef]
      have hZB : 0 ≤ Z₃ V G (bbList v N) + zN5 G d (bbList v N) := by
        linarith only [hZ30, hzN50]
      have hAA : 2 * C₃ η + CN ≤ A := by
        rw [hAdef]
        have := le_max_left (C₃ η) 0
        linarith only [this]
      exact hQ.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hAA (Real.exp_pos _).le) hZB)
    have hsg : ∑ i ∈ s, g i ≤ X0 + Y1 * (A * E2 * B) := by
      have h2R : 2 * ∑ i ∈ s', ∑ σ, ν σ * Fc i σ ^ 2 =
          2 / cp * (cp * ∑ i ∈ s', ∑ σ, ν σ * Fc i σ ^ 2) := by
        field_simp
      have h3 : 2 / cp * (cp * ∑ i ∈ s', ∑ σ, ν σ * Fc i σ ^ 2) ≤
          2 / cp * (KL + Cq * (Zp V G (bbList v N) + ∑ i ∈ s', vAct G v N Cm Cp F i)) :=
        mul_le_mul_of_nonneg_left hR (by positivity)
      have h4 : Cq * ∑ i ∈ s', vAct G v N Cm Cp F i ≤ Cq * ∑ i ∈ s, vAct G v N Cm Cp F i :=
        mul_le_mul_of_nonneg_left hQ' hCq
      have h5 : 2 / cp * (KL + Cq * (Zp V G (bbList v N) + ∑ i ∈ s', vAct G v N Cm Cp F i)) ≤
          X0 + 2 * Cq / cp * ∑ i ∈ s, vAct G v N Cm Cp F i := by
        rw [hX0def]
        have h6 : 2 / cp * (Cq * ∑ i ∈ s', vAct G v N Cm Cp F i) ≤
            2 / cp * (Cq * ∑ i ∈ s, vAct G v N Cm Cp F i) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
        have h7 : 2 * Cq / cp * ∑ i ∈ s, vAct G v N Cm Cp F i =
            2 / cp * (Cq * ∑ i ∈ s, vAct G v N Cm Cp F i) := by ring
        rw [h7]
        linarith only [h6]
      have h8 : Y1 * ∑ i ∈ s, vAct G v N Cm Cp F i ≤ Y1 * (A * E2 * B) :=
        mul_le_mul_of_nonneg_left hAQ hY1
      have h9 : (∑ i ∈ s, vAct G v N Cm Cp F i) / c₀ + 2 * Cq / cp * ∑ i ∈ s, vAct G v N Cm Cp F i =
          Y1 * ∑ i ∈ s, vAct G v N Cm Cp F i := by
        rw [hY1def]; ring
      have h10 : ∑ i ∈ s, g i ≤ 2 * ∑ i ∈ s', ∑ σ, ν σ * Fc i σ ^ 2 +
          (∑ i ∈ s, vAct G v N Cm Cp F i) / c₀ := hsplit
      linarith only [h10, h2R, h3, h5, h8, h9]
    rw [hEb, ← hE1, hBddef]
    calc E1 * E1 * ∑ i ∈ s, g i ≤ E1 * E1 * (X0 + Y1 * (A * E2 * B)) :=
          mul_le_mul_of_nonneg_left hsg (mul_nonneg hE10 hE10)
      _ = E1 * (E1 * X0) + E1 * (Y1 * A * B) * (E1 * E2) := by ring
      _ ≤ E1 * X0 + E1 * (Y1 * A * B) := by
          rw [hE1E2, mul_one]
          have : E1 * X0 ≤ X0 := mul_le_of_le_one_left hX0 hE11
          have h11 := mul_le_mul_of_nonneg_left this hE10
          linarith only [h11]
      _ = E1 * (X0 + Y1 * A * B) := by ring
  -- sum over the windows, then collect the constants
  have hW := window_regroup m o co hoff g hη hBd hwin
  rw [← hWdef] at hW
  show _ ≤ (2 + Wη * K1) * (SCProb.kl ν (SCCutsPre.muC G d) +
    (Zp V G (bbList v N) + Z₃ V G (bbList v N) + ZN V G (bbList v N)) + yBias G v F)
  rw [← hKL]
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = KL + (Zp V G (bbList v N) + Z₃ V G (bbList v N) +
      ZN V G (bbList v N)) + yBias G v F := ⟨_, rfl⟩
  rw [← hX]
  have hKL0 : 0 ≤ KL := hKL ▸ hkl
  have hXKL : KL ≤ X := by rw [hX]; linarith
  have hXZp : Zp V G (bbList v N) ≤ X := by rw [hX]; linarith
  have hXB : B ≤ X := by rw [hX, hBdef]; linarith
  have hXY : yBias G v F ≤ X := by rw [hX]; linarith
  have hBdK : Bd ≤ K1 * X := by
    rw [hBddef, hX0def, hK1def]
    have h1 : 2 / cp * KL ≤ 2 / cp * X := mul_le_mul_of_nonneg_left hXKL (by positivity)
    have h2 : 2 * Cq / cp * Zp V G (bbList v N) ≤ 2 * Cq / cp * X :=
      mul_le_mul_of_nonneg_left hXZp (by positivity)
    have h3 : Y1 * A * B ≤ Y1 * A * X := mul_le_mul_of_nonneg_left hXB (mul_nonneg hY1 hA)
    have h4 : 2 / cp * (KL + Cq * Zp V G (bbList v N)) =
        2 / cp * KL + 2 * Cq / cp * Zp V G (bbList v N) := by ring
    rw [h4]
    linarith only [h1, h2, h3]
  have hWB : Bd * Wη ≤ Wη * (K1 * X) := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hBdK hWη
  calc ∑ σ, ν σ * capScore G v N Cm Cp F m b₀ σ
      ≤ 2 * yBias G v F + ∑ i, Real.exp (-(b₀ * m i)) * g i := hE
    _ ≤ 2 * X + Wη * (K1 * X) := by linarith only [hW, hWB, hXY]
    _ = (2 + Wη * K1) * X := by ring

/-- **[N17-GLUE]** (`levels.md:253-255`; `N17GlueStmt`, re-frozen 2026-12-25 noon): the score split,
the (N16) telescope and Cauchy-Schwarz, the level sum (`level_entropy`), the actual caps (`capE`),
and entropy duality. -/
theorem n17_glue_proof {d : ℕ} (hd : 2 ≤ d) : N17GlueStmt d := by
  intro hP2 hFF hN3 hN5
  intro K Cadm A0 CB co hA0 Cm Cp hCm hCp K₂ C₂ Z₃ hZ₃ C₃ C15 κ mult hC15 hκ hmult
  -- The actual-cap part (`levels.md:253-255`): `capE` (P2 per window at the completed cuts,
  -- N3-SUM for the price, pin rows by `vAct_pin_lb`, the bias by `yBias`).
  obtain ⟨Z, hZpc, hZge, hcapE⟩ :
      ∃ Z : SCTransport.PathFam, SCTransport.IsPathCost d Z ∧
        (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
          (∀ v, G.degree v ≤ d + 1) → ∀ P : List V, zN5 G d P ≤ Z V G P) ∧
        ∀ b₀ : ℝ, 0 < b₀ → ∃ Ccap : ℝ, 0 ≤ Ccap ∧
          ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
            (∀ x, G.degree x ≤ d + 1) → ∀ (v : ℕ → V) (N : ℕ), IsBackbone G v N →
            ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (F : LvRows V d ι) (m o : ι → ℕ),
              (∀ i, RowOK G d v N K Cadm CB 1 F i) → (∀ i, F.y i = []) →
              (∀ i, o i < m i + co) →
              (∀ m₁ o₁ p, ∑ i ∈ univ.filter (fun i => m i = m₁ ∧ o i = o₁),
                Probe3LEVELS.ind (F.pos i = p) ≤ mult) →
              (∀ η : ℝ, 0 < η → ∀ m₁ o₁ : ℕ,
                ∑ i ∈ univ.filter (fun i => m i = m₁ ∧ o i = o₁), F.W i ≤
                  C₃ η * Real.exp (η * m₁) * Z₃ V G (bbList v N)) →
              (∀ i, ([] : Wd d) ∈ (treeP (F.T i) (F.y i) (F.pm i)
                  (SC.Phi.Geo3.rhoN4 G v (F.R i) Cm Cp N (F.pos i))).S → ∃ Tc : SCCutsPre.Cut V d,
                SCCutsPre.IsAdmCut G d G K₂ C₂ (F.x i) none
                  (SCTransport.rIdx d (vAct G v N Cm Cp F i)) (vAct G v N Cm Cp F i) Tc ∧
                SCCutsPre.CutEq d (SCCutsPre.fwdPart d Tc (v (F.pos i)))
                  (treeP (F.T i) (F.y i) (F.pm i)
                    (SC.Phi.Geo3.rhoN4 G v (F.R i) Cm Cp N (F.pos i)))) →
              ∀ ν : (V → Bool) → ℝ, Probe2A5.ProbAC ν (SCCutsPre.muC G d) →
                ∑ σ, ν σ * capScore G v N Cm Cp F m b₀ σ ≤
                  Ccap * (SCProb.kl ν (SCCutsPre.muC G d) + Z V G (bbList v N) +
                    yBias G v F) :=
    capE hd hP2 hFF hN3 K Cadm CB co Cm Cp hCm hCp K₂ C₂ Z₃ hZ₃ C₃ mult hmult
  refine ⟨Z, hZpc, hZge, ?_⟩
  intro b₀ hb₀ κ' hκ' hκκ
  obtain ⟨Ccap, hCcap, hcapE⟩ := hcapE b₀ hb₀
  have hκ1 : 0 < 1 - Real.exp (-κ') := by
    have : Real.exp (-κ') < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  have hfac : 0 < 4 / (1 - Real.exp (-κ')) := div_pos (by norm_num) hκ1
  let Cl := levelConst b₀ κ κ' C15 co
  let Ctot := 2 * Ccap + (4 / (1 - Real.exp (-κ')) + 1) * Cl
  have hCl : 0 < Cl := levelConst_pos co hb₀ hκκ hC15
  have hCtot : 0 < Ctot := by
    have hprod : 0 < (4 / (1 - Real.exp (-κ')) + 1) * Cl := mul_pos (by linarith) hCl
    have he : Ctot = 2 * Ccap + (4 / (1 - Real.exp (-κ')) + 1) * Cl := rfl
    rw [he]; linarith
  let c := (2 * Ctot)⁻¹
  have hc : 0 < c := by
    have he : c = (2 * Ctot)⁻¹ := rfl
    rw [he]; exact inv_pos.2 (by linarith)
  have hcC : c * Ctot < 1 := by
    have he : c = (2 * Ctot)⁻¹ := rfl
    rw [he, inv_mul_eq_div, div_lt_one (by linarith)]
    linarith
  refine ⟨c, c * Ctot, hc, mul_nonneg hc.le hCtot.le, ?_⟩
  intro V _ _ G _ hdeg v N hbb ι _ _ F m o short ell hrow hy0 hoff hmult' hell hN3w hcomp hlev
  have hZ : 0 ≤ zN5 G d (bbList v N) := by
    unfold zN5
    apply add_nonneg
    · exact le_trans zero_le_one (pcN1a_ge_one G hd hdeg _)
    · exact sum_nonneg fun x _ => V0c_nonneg G hd hdeg x
  have hZZ : zN5 G d (bbList v N) ≤ Z V G (bbList v N) := hZge V G hdeg _
  have hY : 0 ≤ yBias G v F := sum_nonneg fun i _ => sq_nonneg _
  have hlevel : ∀ ν, Probe2A5.ProbAC ν (SCCutsPre.muC G d) →
      ∑ σ, ν σ * levelScore G v N Cm Cp F m short ell b₀ κ' σ ≤
        Cl * (SCProb.kl ν (SCCutsPre.muC G d) + zN5 G d (bbList v N) + yBias G v F) := by
    intro ν hν
    refine level_entropy G hd v N Cm Cp F m o short ell hb₀ hκκ hC15 hZ hY hoff ?_ ν hν
    intro ν' hν' m₁ o₁ r
    exact hlev ν' hν'.1 hν'.2.1 hν'.2.2 m₁ o₁ r
  have hcap := hcapE V G hdeg v N hbb ι F m o hrow hy0 hoff hmult' hN3w hcomp
  have hpt : ∀ σ, n17Score G v N Cm Cp F m short ell b₀ κ' σ ≤
      2 * capScore G v N Cm Cp F m b₀ σ +
        (4 / (1 - Real.exp (-κ')) + 1) * levelScore G v N Cm Cp F m short ell b₀ κ' σ := by
    intro σ
    have h1 := score_eq_static_add_level G v N Cm Cp F m short ell b₀ κ' σ
    have h2 := staticScore_le_cap_add_level (b₀ := b₀) G hd v N Cm Cp F m short ell hκ' hell σ
    have h3 : (4 / (1 - Real.exp (-κ')) + 1) *
          levelScore G v N Cm Cp F m short ell b₀ κ' σ =
        4 / (1 - Real.exp (-κ')) * levelScore G v N Cm Cp F m short ell b₀ κ' σ +
          levelScore G v N Cm Cp F m short ell b₀ κ' σ := by ring
    rw [h1, h3]
    linarith
  have hμ : ∀ σ, 0 ≤ SCCutsPre.muC G d σ := SCLevels.muC_nonneg G hd
  have hμ1 : ∑ σ, SCCutsPre.muC G d σ = 1 :=
    (SCProb.hcMu_prob G (fun _ => lamc d) (fun _ => (lamc_pos hd).le)).2
  apply Probe2A5.condMoment_of_entropy (SCCutsPre.muC G d)
    (n17Score G v N Cm Cp F m short ell b₀ κ') hμ hμ1 hc hcC
  intro ν hν
  have hlevelZ : ∑ σ, ν σ * levelScore G v N Cm Cp F m short ell b₀ κ' σ ≤
      Cl * (SCProb.kl ν (SCCutsPre.muC G d) + Z V G (bbList v N) + yBias G v F) :=
    le_trans (hlevel ν hν) (mul_le_mul_of_nonneg_left (by linarith) hCl.le)
  calc
    ∑ σ, ν σ * n17Score G v N Cm Cp F m short ell b₀ κ' σ ≤
        ∑ σ, ν σ * (2 * capScore G v N Cm Cp F m b₀ σ +
          (4 / (1 - Real.exp (-κ')) + 1) *
            levelScore G v N Cm Cp F m short ell b₀ κ' σ) :=
      sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hpt σ) (hν.1 σ)
    _ = 2 * (∑ σ, ν σ * capScore G v N Cm Cp F m b₀ σ) +
        (4 / (1 - Real.exp (-κ')) + 1) *
          ∑ σ, ν σ * levelScore G v N Cm Cp F m short ell b₀ κ' σ := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun σ _ => by ring
    _ ≤ 2 * (Ccap * (SCProb.kl ν (SCCutsPre.muC G d) + Z V G (bbList v N) + yBias G v F)) +
        (4 / (1 - Real.exp (-κ')) + 1) *
          (Cl * (SCProb.kl ν (SCCutsPre.muC G d) + Z V G (bbList v N) + yBias G v F)) :=
      add_le_add (mul_le_mul_of_nonneg_left (hcap ν hν) (by norm_num))
        (mul_le_mul_of_nonneg_left hlevelZ (by linarith))
    _ = Ctot * (SCProb.kl ν (SCCutsPre.muC G d) +
        (Z V G (bbList v N) + yBias G v F)) := by
      have he : Ctot = 2 * Ccap + (4 / (1 - Real.exp (-κ')) + 1) * Cl := rfl
      rw [he]; ring

end CritFPTAS.SCLevels.N
