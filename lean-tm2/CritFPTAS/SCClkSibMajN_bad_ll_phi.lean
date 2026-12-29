import CritFPTAS.SCClkSibMajDefs
import CritFPTAS.scclkrowsFinal

/-!
# BAD-L helper (private split of `bad_ll`): the test-failure cost `Φ` in the two norms

All arm sizes `S ≥ 2` are collected into one grid-independent cost
`Φ_T(i) = Σ_{S ≥ 2} S^{-N₃} armCost(T, i, S)` (pathpairs.tex "Use the two norm bounds on `Z_i(S)` for
the arm with a failed test"), so that `armCost(i,S) ≤ S^{N₃} Φ_T(i)` (`badll_cost_le_Phi`); with
`N₃ = D₄ + 3` the ARM-COST bounds `C S^{D₄}` sum to bounds for `Φ` in the two norms
(`badll_Phi_pot`, `badll_Phi_unifRem`). Also: the crude bound `armCost ≤ 2(S+1)(d+1)/d`, and the
roots of the two exteriors (SIBMAJ-design.md §2 decision 4). AI work, not human-reviewed.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace CritFPTAS
namespace SCClkSib
namespace SM

open Finset SimpleGraph SCClkRows SCClkRows.NP

section phi

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## Roots of the exteriors -/

theorem badll_adm_single (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} {v : V} {b : V → ℝ}
    (h : SibAdm d (univ.erase v) (univ.filter (G.Adj v)) b) :
    SibAdm d (univ.erase v) (rootsOf G (univ.erase v)) b := by
  refine ⟨h.1, fun x hx hxr => h.2 x hx fun hxX => hxr ?_⟩
  have hvx : G.Adj v x := (mem_filter.mp hxX).2
  simp only [rootsOf, Finset.mem_filter]
  exact ⟨hx, v, by simp, hvx.symm⟩

theorem badll_adm_cur {d : ℕ} (P : DirectedProblem V d) (l : List V) {b : V → ℝ}
    (h : SibAdm d (extV P l) (SCForest.exX P l) b) :
    SibAdm d (extV P l) (rootsOf P.GS (extV P l)) b := by
  refine ⟨h.1, fun x hx hxr => h.2 x hx fun hxX => hxr ?_⟩
  have hxX' := hxX
  simp only [SCForest.exX, SCForest.extRoots, mem_filter, mem_univ, true_and] at hxX'
  obtain ⟨-, u, hu, hux⟩ := hxX'
  simp only [rootsOf, Finset.mem_filter]
  refine ⟨hx, u, ?_, hux.symm⟩
  simp only [extV, mem_sdiff, not_and, not_not]
  exact fun _ => hu

/-! ## The crude bound -/

theorem badll_bFail_le_one (G : SimpleGraph V) [DecidableRel G.Adj] (d h : ℕ) (x : V) :
    bFail G d h x ≤ 1 := by
  rw [bFail_eq_failProb]
  unfold Walks.failProb
  have h0 : 0 ≤ ∑ l ∈ (Walks.liveSet G x).filter (fun l => l.length = h + 1),
      Walks.liveWt d l := Finset.sum_nonneg fun l _ => Walks.liveWt_nonneg d l
  linarith

theorem badll_bFail_nonneg {d : ℕ} (hd : 1 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) (h : ℕ) (x : V) : 0 ≤ bFail G d h x := by
  unfold bFail
  exact sum_nonneg fun l hl => Walks.disp_nonneg (G := G) x hd hdeg (mem_filter.mp hl).1

theorem badll_sum_greenLe_le {d : ℕ} (hd : 1 ≤ d) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hdeg : ∀ v, H.degree v ≤ d + 1) (S : ℕ) (i : V) :
    ∑ x, SCGreen.greenLe H d S i x ≤ ((S : ℝ) + 1) * (((d : ℝ) + 1) / d) := by
  simp_rw [c12_GT_greenLe_eq_sum]
  rw [sum_comm]
  calc ∑ k ∈ range (S + 1), ∑ x, Walks.greenLen H d k i x
      ≤ ∑ k ∈ range (S + 1), (((d : ℝ) + 1) / d) :=
        sum_le_sum fun k _ => rdn_lls_sum_greenLen_le H d hd hdeg k i
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

theorem badll_armCost_nonneg {d : ℕ} (hd : 1 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) (T : Finset V)
    (C₁ D D' : ℕ) (i : V) (S : ℕ) : 0 ≤ armCost G T d C₁ D D' i S := by
  classical
  unfold armCost
  refine add_nonneg (sum_nonneg fun x _ => mul_nonneg (SCGreen.greenLe_nonneg _ _ _ _ _) ?_)
    (sum_nonneg fun x _ => mul_nonneg (SCGreen.greenLe_nonneg _ _ _ _ _)
      (badll_bFail_nonneg hd G hdeg _ x))
  split_ifs <;> norm_num

/-- **The crude bound** `armCost ≤ 2(S+1)(d+1)/d` (row sums of `G_{≤S}`, `b ≤ 1`, indicators). -/
theorem badll_armCost_crude {d : ℕ} (hd : 1 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) (T : Finset V) (C₁ D D' : ℕ) (i : V) (S : ℕ) :
    armCost G T d C₁ D D' i S ≤ 2 * ((S : ℝ) + 1) * (((d : ℝ) + 1) / d) := by
  classical
  have hdegT : ∀ x, (restr G T).degree x ≤ d + 1 := fun x =>
    (degree_le_of_le (restr_le G T)).trans (hdeg x)
  unfold armCost
  have h1 : ∑ x, SCGreen.greenLe (restr G T) d S i x *
      (if armPass G T d i S D D' x then 0 else 1) ≤ ∑ x, SCGreen.greenLe (restr G T) d S i x :=
    sum_le_sum fun x _ => by
      have := SCGreen.greenLe_nonneg (restr G T) d S i x
      split_ifs <;> nlinarith
  have h2 : ∑ x, SCGreen.greenLe G d S i x * bFail G d (S + armR C₁ S) x ≤
      ∑ x, SCGreen.greenLe G d S i x :=
    sum_le_sum fun x _ => by
      have := SCGreen.greenLe_nonneg G d S i x
      have := badll_bFail_le_one G d (S + armR C₁ S) x
      nlinarith
  have h3 := badll_sum_greenLe_le hd (restr G T) hdegT S i
  have h4 := badll_sum_greenLe_le hd G hdeg S i
  linarith

/-! ## `Φ` -/

/-- The weight `S^{-N₃}` of the arm size `S = n + 2`. -/
def badllWt (N₃ n : ℕ) : ℝ := ((((n : ℝ) + 2)) ^ N₃)⁻¹

theorem badllWt_nonneg (N₃ n : ℕ) : 0 ≤ badllWt N₃ n := by unfold badllWt; positivity

/-- `Φ_T(i) = Σ_{S ≥ 2} S^{-N₃} armCost(T, i, S)`. -/
def badllPhi (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (d C₁ D D' N₃ : ℕ) (i : V) :
    ℝ := ∑' n : ℕ, badllWt N₃ n * armCost G T d C₁ D D' i (n + 2)

theorem badll_summable_wt (N₃ : ℕ) (hN : 3 ≤ N₃) :
    Summable (fun n : ℕ => (((n : ℝ) + 2) ^ (N₃ - 1))⁻¹) := by
  have h : Summable (fun n : ℕ => (((n : ℝ)) ^ (N₃ - 1))⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by omega)
  have h2 := (summable_nat_add_iff 2).mpr h
  refine h2.congr fun n => ?_
  push_cast; ring_nf

theorem badll_wt_crude (N₃ : ℕ) (hN : 3 ≤ N₃) (n : ℕ) :
    badllWt N₃ n * (2 * (((n + 2 : ℕ) : ℝ) + 1)) ≤ 4 * (((n : ℝ) + 2) ^ (N₃ - 1))⁻¹ := by
  unfold badllWt
  have hp : (0 : ℝ) < ((n : ℝ) + 2) ^ (N₃ - 1) := by positivity
  have he : ((n : ℝ) + 2) ^ N₃ = ((n : ℝ) + 2) ^ (N₃ - 1) * ((n : ℝ) + 2) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ N₃)]
  rw [he]
  push_cast
  have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have h3 : ((n : ℝ) + 2)⁻¹ * (2 * ((n : ℝ) + 2 + 1)) ≤ 4 := by
    rw [inv_mul_le_iff₀ h2]; nlinarith
  calc (((n : ℝ) + 2) ^ (N₃ - 1) * ((n : ℝ) + 2))⁻¹ * (2 * ((n : ℝ) + 2 + 1))
      = (((n : ℝ) + 2) ^ (N₃ - 1))⁻¹ * (((n : ℝ) + 2)⁻¹ * (2 * ((n : ℝ) + 2 + 1))) := by
        rw [mul_inv]; ring
    _ ≤ (((n : ℝ) + 2) ^ (N₃ - 1))⁻¹ * 4 := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

theorem badll_phi_summable {d : ℕ} (hd : 1 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) (T : Finset V) (C₁ D D' N₃ : ℕ) (hN : 3 ≤ N₃) (i : V) :
    Summable (fun n : ℕ => badllWt N₃ n * armCost G T d C₁ D D' i (n + 2)) := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (badllWt_nonneg N₃ n)
    (badll_armCost_nonneg hd G hdeg T C₁ D D' i _)) (fun n => ?_)
    ((badll_summable_wt N₃ hN).mul_left (4 * (((d : ℝ) + 1) / d)))
  have h1 := badll_armCost_crude hd G hdeg T C₁ D D' i (n + 2)
  have h2 := badll_wt_crude N₃ hN n
  have hw := badllWt_nonneg N₃ n
  calc badllWt N₃ n * armCost G T d C₁ D D' i (n + 2)
      ≤ badllWt N₃ n * (2 * (((n + 2 : ℕ) : ℝ) + 1) * (((d : ℝ) + 1) / d)) :=
        mul_le_mul_of_nonneg_left h1 hw
    _ = badllWt N₃ n * (2 * (((n + 2 : ℕ) : ℝ) + 1)) * (((d : ℝ) + 1) / d) := by ring
    _ ≤ 4 * (((n : ℝ) + 2) ^ (N₃ - 1))⁻¹ * (((d : ℝ) + 1) / d) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by ring

theorem badll_Phi_nonneg {d : ℕ} (hd : 1 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) (T : Finset V)
    (C₁ D D' N₃ : ℕ) (i : V) : 0 ≤ badllPhi G T d C₁ D D' N₃ i :=
  tsum_nonneg fun n => mul_nonneg (badllWt_nonneg N₃ n)
    (badll_armCost_nonneg hd G hdeg T C₁ D D' i _)

/-- `armCost(i, S) ≤ S^{N₃} Φ_T(i)` for every arm size `S ≥ 2`. -/
theorem badll_cost_le_Phi {d : ℕ} (hd : 1 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) (T : Finset V) (C₁ D D' N₃ : ℕ) (hN : 3 ≤ N₃) (i : V)
    {S : ℕ} (hS : 2 ≤ S) :
    armCost G T d C₁ D D' i S ≤ (S : ℝ) ^ N₃ * badllPhi G T d C₁ D D' N₃ i := by
  obtain ⟨n, rfl⟩ : ∃ n, S = n + 2 := ⟨S - 2, by omega⟩
  have h := (badll_phi_summable hd G hdeg T C₁ D D' N₃ hN i).le_tsum n (fun m _ =>
    mul_nonneg (badllWt_nonneg N₃ m) (badll_armCost_nonneg hd G hdeg T C₁ D D' i _))
  have hp : (0 : ℝ) < (((n + 2 : ℕ) : ℝ)) ^ N₃ := by positivity
  unfold badllPhi
  calc armCost G T d C₁ D D' i (n + 2)
      = (((n + 2 : ℕ) : ℝ)) ^ N₃ * (badllWt N₃ n * armCost G T d C₁ D D' i (n + 2)) := by
        unfold badllWt; push_cast; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h hp.le

/-! ## `Φ` in the two norms -/

/-- `Σ_{i ∈ N(v)} Φ_{V∖{v}}(i)` (single pivot). -/
def badllPhiV (G : SimpleGraph V) [DecidableRel G.Adj] (d C₁ D D' N₃ : ℕ) (v : V) : ℝ :=
  ∑ i ∈ univ.filter (G.Adj v), badllPhi G (univ.erase v) d C₁ D D' N₃ i

/-- `Σ_{i ∈ curRoots} Φ_{extV}(i)` along the bare path (changing exterior). -/
def badllPhiCur {d : ℕ} (P : DirectedProblem V d) (C₁ D D' N₃ : ℕ) : Fn d := fun _ w =>
  match P.bareRun w with
  | some bs => ∑ i ∈ (extV P (SCGreen.barePath P w)).filter (P.GS.Adj bs.cur),
      badllPhi P.GS (extV P (SCGreen.barePath P w)) d C₁ D D' N₃ i
  | none => 0

theorem badll_PhiV_nonneg {d : ℕ} (hd : 1 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) (C₁ D D' N₃ : ℕ) (v : V) :
    0 ≤ badllPhiV G d C₁ D D' N₃ v :=
  sum_nonneg fun i _ => badll_Phi_nonneg hd G hdeg _ C₁ D D' N₃ i

theorem badll_PhiCur_nonneg {d : ℕ} (hd : 1 ≤ d) (P : DirectedProblem V d) (C₁ D D' N₃ : ℕ)
    (t : ℕ) (w : Word d t) : 0 ≤ badllPhiCur P C₁ D D' N₃ t w := by
  unfold badllPhiCur
  split
  · exact sum_nonneg fun i _ => badll_Phi_nonneg hd _ (fun v => P.GS_degree_le v) _ C₁ D D' N₃ i
  · exact le_rfl

/-- The constant `Σ_{S ≥ 2} S^{-3}`. -/
def badllZeta : ℝ := ∑' n : ℕ, (((n : ℝ) + 2) ^ 3)⁻¹

theorem badll_zeta_hasSum : HasSum (fun n : ℕ => (((n : ℝ) + 2) ^ 3)⁻¹) badllZeta :=
  (badll_summable_wt 4 (by norm_num)).hasSum

theorem badll_wt_pow (D₄ n : ℕ) :
    badllWt (D₄ + 3) n * (((n + 2 : ℕ) : ℝ)) ^ D₄ = (((n : ℝ) + 2) ^ 3)⁻¹ := by
  unfold badllWt
  push_cast
  have h : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  rw [pow_add]
  field_simp

theorem badll_hasSum_phi {d : ℕ} (hd : 1 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) (T : Finset V) (C₁ D D' N₃ : ℕ) (hN : 3 ≤ N₃) (i : V) :
    HasSum (fun n : ℕ => badllWt N₃ n * armCost G T d C₁ D D' i (n + 2))
      (badllPhi G T d C₁ D D' N₃ i) :=
  (badll_phi_summable hd G hdeg T C₁ D D' N₃ hN i).hasSum

/-- **`‖Φ‖_G` (single pivot)** from ARM-COST: `≤ C ζ` with `N₃ = D₄ + 3`. -/
theorem badll_Phi_pot {d : ℕ} (hd : 1 ≤ d) (C₁ D D' D₄ : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hcost : ∀ S : ℕ, 2 ≤ S → PotLe G d
      (fun v => ∑ i ∈ univ.filter (G.Adj v), armCost G (univ.erase v) d C₁ D D' i S)
      (C * (S : ℝ) ^ D₄)) :
    PotLe G d (badllPhiV G d C₁ D D' (D₄ + 3)) (C * badllZeta) := by
  intro x
  have hS : ∀ y, HasSum (fun n : ℕ => badllWt (D₄ + 3) n *
      ∑ i ∈ univ.filter (G.Adj y), armCost G (univ.erase y) d C₁ D D' i (n + 2))
      (badllPhiV G d C₁ D D' (D₄ + 3) y) := by
    intro y
    unfold badllPhiV
    simp_rw [mul_sum]
    exact hasSum_sum fun i _ => badll_hasSum_phi hd G hdeg _ C₁ D D' (D₄ + 3) (by omega) i
  have hT : HasSum (fun n : ℕ => ∑ y, Walks.greenFn G d x y * (badllWt (D₄ + 3) n *
      ∑ i ∈ univ.filter (G.Adj y), armCost G (univ.erase y) d C₁ D D' i (n + 2)))
      (∑ y, Walks.greenFn G d x y * badllPhiV G d C₁ D D' (D₄ + 3) y) :=
    hasSum_sum fun y _ => (hS y).mul_left _
  refine hasSum_le (fun n => ?_) hT (badll_zeta_hasSum.mul_left C)
  have h1 := hcost (n + 2) (by omega) x
  have e : ∑ y, Walks.greenFn G d x y * (badllWt (D₄ + 3) n *
      ∑ i ∈ univ.filter (G.Adj y), armCost G (univ.erase y) d C₁ D D' i (n + 2)) =
      badllWt (D₄ + 3) n * ∑ y, Walks.greenFn G d x y *
        ∑ i ∈ univ.filter (G.Adj y), armCost G (univ.erase y) d C₁ D D' i (n + 2) := by
    rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
  rw [e]
  calc badllWt (D₄ + 3) n * ∑ y, Walks.greenFn G d x y *
        ∑ i ∈ univ.filter (G.Adj y), armCost G (univ.erase y) d C₁ D D' i (n + 2)
      ≤ badllWt (D₄ + 3) n * (C * (((n + 2 : ℕ) : ℝ)) ^ D₄) :=
        mul_le_mul_of_nonneg_left h1 (badllWt_nonneg _ n)
    _ = C * (((n : ℝ) + 2) ^ 3)⁻¹ := by rw [← badll_wt_pow D₄ n]; ring

theorem badll_remSum_hasSum {d : ℕ} (live : LiveP d) (f : ℕ → Fn d) (F : Fn d)
    (hf : ∀ t w, HasSum (fun n => f n t w) (F t w)) :
    ∀ k t (w : Word d t), HasSum (fun n => remSum live (f n) k t w) (remSum live F k t w)
  | 0, t, w => by simp only [remSum]; exact hasSum_zero
  | k + 1, t, w => by
    simp only [remSum]
    by_cases hl : live t w
    · simp only [if_pos hl]
      refine (hf t w).add ?_
      unfold DeletionTree.avgL
      exact (hasSum_sum fun ℓ _ => badll_remSum_hasSum live f F hf k (t + 1) (ext w ℓ)).mul_left _
    · simp only [if_neg hl]; exact hasSum_zero

/-- **`‖Φ‖_*` (changing exterior)** from ARM-COST: `≤ C ζ` with `N₃ = D₄ + 3`. -/
theorem badll_Phi_unifRem {d : ℕ} (hd : 1 ≤ d) (C₁ D D' D₄ : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (P : DirectedProblem V d)
    (hcost : ∀ S : ℕ, 2 ≤ S → UnifRem P.bareLiveP (armCostCur P C₁ D D' S) (C * (S : ℝ) ^ D₄)) :
    UnifRem P.bareLiveP (badllPhiCur P C₁ D D' (D₄ + 3)) (C * badllZeta) := by
  have hdeg : ∀ v, P.GS.degree v ≤ d + 1 := fun v => P.GS_degree_le v
  have hS : ∀ t (w : Word d t), HasSum (fun n : ℕ => badllWt (D₄ + 3) n *
      armCostCur P C₁ D D' (n + 2) t w) (badllPhiCur P C₁ D D' (D₄ + 3) t w) := by
    intro t w
    unfold badllPhiCur armCostCur
    cases h : P.bareRun w with
    | none => simp only [mul_zero]; exact hasSum_zero
    | some bs =>
      simp only []
      simp_rw [mul_sum]
      exact hasSum_sum fun i _ => badll_hasSum_phi hd P.GS hdeg _ C₁ D D' (D₄ + 3) (by omega) i
  intro k t w
  have hR := badll_remSum_hasSum P.bareLiveP _ _ hS k t w
  refine hasSum_le (fun n => ?_) hR (badll_zeta_hasSum.mul_left C)
  rw [s1_remSum_smul]
  calc badllWt (D₄ + 3) n * remSum P.bareLiveP (armCostCur P C₁ D D' (n + 2)) k t w
      ≤ badllWt (D₄ + 3) n * (C * (((n + 2 : ℕ) : ℝ)) ^ D₄) :=
        mul_le_mul_of_nonneg_left (hcost (n + 2) (by omega) k t w) (badllWt_nonneg _ n)
    _ = C * (((n : ℝ) + 2) ^ 3)⁻¹ := by rw [← badll_wt_pow D₄ n]; ring

end phi

end SM
end SCClkSib
end CritFPTAS
