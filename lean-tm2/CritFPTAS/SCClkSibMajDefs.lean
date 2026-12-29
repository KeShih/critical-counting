import CritFPTAS.SCClkSibBasic
import CritFPTAS.scclkrowsN_rdn_term
import CritFPTAS.scclkrowsN_rdn_ss
import CritFPTAS.scclkrowsN_rdn_lls
import CritFPTAS.InterWalk
import Mathlib.Data.Set.Finite.List

/-!
# SIB-MAJ (sub-line of CLOCKS-SIB `sib_rest`): definitions and statement propositions (sorry-free)

Design report: `formalization/reports/SIBMAJ-design.md`. Target: the one `sorry` of
`scclksibN_sib_rest.lean` (sha256 `457ea453…6c58d75`), the proposition `NP.SibMajNodeStmt d` (§6
there), copied here verbatim as `SM.SibMajStmtCopy d` (checked in scratch:
`example : SM.SibMajStmtCopy d ↔ NP.SibMajNodeStmt d := Iff.rfl`). Sources: `proof/clocks.md`
§§6–8; `paper/parts/prescribed.tex` (Proposition `prescribed`, Lemmas `truncdrift`,
`treesigndrift`); `paper/parts/pathpairs.tex` (Lemmas `armtests`, `armneutral`, `armremove`, `arm`,
`pairmajor`).

`scclksibN_sib_rest.lean` cannot be imported (it contains the `sorry`, LOCAL_WORKFLOW §4c), so
§0 below is a **verbatim copy** of its sorry-free §§1–5 (lines 91–1177: the two-norm class, the arm
majorants `sibMajT/S/L`, arm path data, reduced paths, tests, the bounded remainder, summation
inputs), in the namespace `CritFPTAS.SCClkSib.SM` instead of `…NP`, so that every SIB-MAJ prover can
use those helpers. At integration the coordinator may delete either copy.

## New here (no `sorry`)

* §1 `SibMajStmtCopy` (verbatim `SibMajNodeStmt`).
* §2 Arm objects: `rootsOf` (the roots of `restr G T`), `armPass` (armtests), `dyScale`, `armSz`
  (`S = 2+k+L+2r`), `armChain` (prefix chain `rdnLCh r σ` then the main piece), `armEnd`,
  `mainStart`, `armSumK` (arm path data filtered by any predicate), `armGoodOne`, `armBadOne`,
  `armCost` (the two costs of (armcost)), `armCostCur`, `armFac`, `armGreenI`, `ShapeOK`; the
  proved split `armGood_add_bad` (`F^g + F^b` = restricted arm sum).
* §3 The good–good parts `sibMajTgg`, `sibMajSgg`, `sibMajLgg` of the three majorants (the same
  sums with every arm kernel replaced by the arm path data passing all tests).
* §4 Prescribed-product objects on the discrete clocks: `BallTree`, `PresList`, `presM`, `presK`, `presOcc`,
  `recPre`, `presY`, `segCount`, `presR0`, `PrescGeom`, `PrescSeg`, `KtSeg`, `PrescDefect`,
  `presOcc0`, `PrescNeutral`, `PrescHyp`; the compensated generator `presAct`, `presP`, `presPv`,
  `presU`, `presUR`, `presJ`, `presTerm`, `presDrift` ((C18)), the assignment `presNearest`,
  `presAssigned`, the bulk predicate `IsBulk`.
* §4b Retained intervals: the tagged reduced path `redStepT`, `armTagSeq`, `armRedT` (proved:
  `armRedT_fst`, forgetting tags gives `redPath`), the retained pivot list `retPos`, `retList`,
  `retKt`, `retMain`, `armLen`, and the shape hypotheses `RetOK`.
* §5 Statement propositions of the nodes (see `SCClkSibMajNodes.lean`).
* §6 The rooted `d`-ary tree `DTree`/`dTreeG`/`dRay` (proved: no cycles, degrees) and
  `isBulk_witness` (non-vacuity of `IsBulk`; the instance of PRESC-SIGN).

Review round 1 (2026-12-25): `PrescState` gained `b(x_n) = λ_c`; PRESC-U split into
`PrescURowStmt`/`PrescUTailStmt`; `PrescTruncStmt` for exponents in `{1,2}` with a tree clause;
ARM-GOOD's core split into `ArmRetStmt`, `ArmClosedStmt`, `ArmPrefixStmt` (design report, "Review
round").
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace CritFPTAS
namespace SCClkSib
namespace SM

open Finset SimpleGraph SCClkRows SCClkRows.NP
open scoped Matrix

/-! ## §0. Verbatim copy of `scclksibN_sib_rest.lean` lines 91–1177 (sorry-free) -/

/-! ## §1. The two-norm rest class -/

/-- A pair functional of the experiment: graph, vertex set of the exterior, activities, grid index,
pair of sites. -/
abbrev SibPairFn : Type 1 :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Finset V → (V → ℝ) → ℕ → V → V → ℝ

/-- **A pair quantity "in the two norms"** (pathpairs.tex: "an estimate in the two norms means a
bound … in `‖·‖_G` on vertices `v` with `P={v}` and in `‖·‖_*` at the current `v=v_j` with
`P=P_j`. Use the same convention for pairs and for additional suprema over fields"): the shape of
`SibRestStmt` with `Q` in place of `sibRest`. -/
def SibTwoNorm (d : ℕ) (Q : SibPairFn) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (a : ℕ) (Cε : ℝ), 0 ≤ Cε ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) →
        ∃ E : V → ℝ, (∀ v, 0 ≤ E v) ∧ PotLe G d E ε ∧
          ∀ (v : V) (b : V → ℝ), SibAdm d (univ.erase v) (univ.filter (G.Adj v)) b →
            (∀ x ∈ univ.erase v, 0 < b x) → ∀ i i' : V, i ≠ i' → G.Adj v i → G.Adj v i' →
              ∀ η : ℝ, 0 < η → ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j →
                |Q V G (univ.erase v) b j i i'| ≤
                  Cε * ballSum G (cycleSum G d) a v + E v + η) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d),
        ∃ E : Fn d, (∀ t w, 0 ≤ E t w) ∧ UnifRem P.bareLiveP E ε ∧
          ∀ (t : ℕ) (w : Word d t) (bs : BareState V), P.bareRun w = some bs →
            ∀ b : V → ℝ, SibAdm d (extV P (SCGreen.barePath P w))
                (SCForest.exX P (SCGreen.barePath P w)) b →
              (∀ x ∈ extV P (SCGreen.barePath P w), 0 < b x) →
              ∀ i ∈ extV P (SCGreen.barePath P w), ∀ i' ∈ extV P (SCGreen.barePath P w),
                i ≠ i' → P.GS.Adj bs.cur i → P.GS.Adj bs.cur i' →
                ∀ η : ℝ, 0 < η → ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j →
                  |Q V P.GS (extV P (SCGreen.barePath P w)) b j i i'| ≤
                    Cε * ballD P a t w + E t w + η)

/-- `SibRestStmt` is the two-norm bound of the rest itself. -/
theorem sibRestStmt_iff (d : ℕ) (α δ A M' : ℝ) :
    SibRestStmt d α δ A M' ↔
      SibTwoNorm d (fun _V _ _ G _ T b j i i' => sibRest G T b α δ d A M' j i i') :=
  Iff.rfl

section helpers

variable {V : Type} [Fintype V] [DecidableEq V]

theorem sib_potLe_add {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {E₁ E₂ : V → ℝ}
    {K₁ K₂ : ℝ} (h₁ : PotLe G d E₁ K₁) (h₂ : PotLe G d E₂ K₂) :
    PotLe G d (fun v => E₁ v + E₂ v) (K₁ + K₂) := by
  intro x
  have e : ∑ y, Walks.greenFn G d x y * (E₁ y + E₂ y) =
      ∑ y, Walks.greenFn G d x y * E₁ y + ∑ y, Walks.greenFn G d x y * E₂ y := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun y _ => mul_add _ _ _
  rw [e]
  exact add_le_add (h₁ x) (h₂ x)

theorem sib_unifRem_add {d : ℕ} {live : LiveP d} {E₁ E₂ : Fn d} {K₁ K₂ : ℝ}
    (h₁ : UnifRem live E₁ K₁) (h₂ : UnifRem live E₂ K₂) :
    UnifRem live (fun t w => E₁ t w + E₂ t w) (K₁ + K₂) := fun k t w => by
  rw [s1_remSum_add]
  exact add_le_add (h₁ k t w) (h₂ k t w)

theorem sib_ballSum_mono (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) {a a' : ℕ}
    (h : a ≤ a') (v : V) : ballSum G (cycleSum G d) a v ≤ ballSum G (cycleSum G d) a' v := by
  unfold ballSum
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun y _ _ => bdc_cycleSum_nonneg G d y)
  intro y hy
  simp only [ballG, mem_filter, mem_univ, true_and] at hy ⊢
  obtain ⟨p, hp⟩ := hy
  exact ⟨p, hp.trans h⟩

theorem sib_ballD_mono {d : ℕ} (P : DirectedProblem V d) {a a' : ℕ} (h : a ≤ a') (t : ℕ)
    (w : Word d t) : ballD P a t w ≤ ballD P a' t w := by
  simp only [ballD, curVal]
  split
  · exact sib_ballSum_mono P.GS d h _
  · exact le_rfl

end helpers

/-- **Domination by the sum of two two-norm quantities** (triangle inequality inside the two
norms: remainders add, `ε/2` and `η/2` each, the larger radius, the sum of the constants). -/
theorem sibTwoNorm_le_add {d : ℕ} {Q Q₁ Q₂ : SibPairFn} (h₁ : SibTwoNorm d Q₁)
    (h₂ : SibTwoNorm d Q₂)
    (hle : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (T : Finset V) (b : V → ℝ), (∀ x, 0 ≤ b x ∧ b x ≤ lamc d) →
        (∀ x ∈ T, 0 < b x) → ∀ i i' : V, i ≠ i' → ∀ j : ℕ,
          |Q V G T b j i i'| ≤ |Q₁ V G T b j i i'| + |Q₂ V G T b j i i'|) :
    SibTwoNorm d Q := by
  intro ε hε
  obtain ⟨a₁, C₁, hC₁, hA₁, hB₁⟩ := h₁ (ε / 2) (by linarith)
  obtain ⟨a₂, C₂, hC₂, hA₂, hB₂⟩ := h₂ (ε / 2) (by linarith)
  refine ⟨max a₁ a₂, C₁ + C₂, add_nonneg hC₁ hC₂, ?_, ?_⟩
  · intro V _ _ G _ hdeg
    obtain ⟨E₁, hE₁0, hE₁, hb₁⟩ := hA₁ V G hdeg
    obtain ⟨E₂, hE₂0, hE₂, hb₂⟩ := hA₂ V G hdeg
    refine ⟨fun v => E₁ v + E₂ v, fun v => add_nonneg (hE₁0 v) (hE₂0 v), ?_, ?_⟩
    · have h := sib_potLe_add hE₁ hE₂
      rwa [add_halves] at h
    · intro v b hadm hpos i i' hne hi hi' η hη
      obtain ⟨j₁, hj₁⟩ := hb₁ v b hadm hpos i i' hne hi hi' (η / 2) (by linarith)
      obtain ⟨j₂, hj₂⟩ := hb₂ v b hadm hpos i i' hne hi hi' (η / 2) (by linarith)
      refine ⟨max j₁ j₂, fun j hj => ?_⟩
      have e1 := hj₁ j (le_of_max_le_left hj)
      have e2 := hj₂ j (le_of_max_le_right hj)
      have hm1 := mul_le_mul_of_nonneg_left (sib_ballSum_mono G d (le_max_left a₁ a₂) v) hC₁
      have hm2 := mul_le_mul_of_nonneg_left (sib_ballSum_mono G d (le_max_right a₁ a₂) v) hC₂
      have h0 := hle V G hdeg (univ.erase v) b hadm.1 hpos i i' hne j
      have e : (C₁ + C₂) * ballSum G (cycleSum G d) (max a₁ a₂) v =
          C₁ * ballSum G (cycleSum G d) (max a₁ a₂) v +
            C₂ * ballSum G (cycleSum G d) (max a₁ a₂) v := add_mul _ _ _
      rw [e]
      linarith
  · intro V _ _ P
    obtain ⟨E₁, hE₁0, hE₁, hb₁⟩ := hB₁ V P
    obtain ⟨E₂, hE₂0, hE₂, hb₂⟩ := hB₂ V P
    refine ⟨fun t w => E₁ t w + E₂ t w, fun t w => add_nonneg (hE₁0 t w) (hE₂0 t w), ?_, ?_⟩
    · have h := sib_unifRem_add hE₁ hE₂
      rwa [add_halves] at h
    · intro t w bs hbs b hadm hpos i hi i' hi' hne h1 h2 η hη
      obtain ⟨j₁, hj₁⟩ := hb₁ t w bs hbs b hadm hpos i hi i' hi' hne h1 h2 (η / 2) (by linarith)
      obtain ⟨j₂, hj₂⟩ := hb₂ t w bs hbs b hadm hpos i hi i' hi' hne h1 h2 (η / 2) (by linarith)
      refine ⟨max j₁ j₂, fun j hj => ?_⟩
      have e1 := hj₁ j (le_of_max_le_left hj)
      have e2 := hj₂ j (le_of_max_le_right hj)
      have hm1 := mul_le_mul_of_nonneg_left (sib_ballD_mono P (le_max_left a₁ a₂) t w) hC₁
      have hm2 := mul_le_mul_of_nonneg_left (sib_ballD_mono P (le_max_right a₁ a₂) t w) hC₂
      have h0 := hle V P.GS (fun v => P.GS_degree_le v) _ b hadm.1 hpos i i' hne j
      have e : (C₁ + C₂) * ballD P (max a₁ a₂) t w =
          C₁ * ballD P (max a₁ a₂) t w + C₂ * ballD P (max a₁ a₂) t w := add_mul _ _ _
      rw [e]
      linarith

/-- The two norms are symmetric in the pair. -/
theorem sibTwoNorm_swap {d : ℕ} {Q : SibPairFn} (h : SibTwoNorm d Q) :
    SibTwoNorm d (fun V _ _ G _ T b j i i' => Q V G T b j i' i) := by
  intro ε hε
  obtain ⟨a, C, hC, hA, hB⟩ := h ε hε
  refine ⟨a, C, hC, ?_, ?_⟩
  · intro V _ _ G _ hdeg
    obtain ⟨E, hE0, hE, hb⟩ := hA V G hdeg
    exact ⟨E, hE0, hE, fun v b hadm hpos i i' hne hi hi' =>
      hb v b hadm hpos i' i hne.symm hi' hi⟩
  · intro V _ _ P
    obtain ⟨E, hE0, hE, hb⟩ := hB V P
    exact ⟨E, hE0, hE, fun t w bs hbs b hadm hpos i hi i' hi' hne h1 h2 =>
      hb t w bs hbs b hadm hpos i' hi' i hi hne.symm h2 h1⟩

/-- `c_G(v) ≤ Σ_{dist(v,y) ≤ a} c_G(y)`. -/
theorem sib_cycleSum_le_ballSum {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d a : ℕ) (v : V) : cycleSum G d v ≤ ballSum G (cycleSum G d) a v := by
  unfold ballSum
  refine single_le_sum (f := cycleSum G d) (fun y _ => bdc_cycleSum_nonneg G d y) ?_
  simp only [ballG, mem_filter, mem_univ, true_and]
  exact ⟨SimpleGraph.Walk.nil, by simp⟩

theorem sib_remSum_zero {d : ℕ} (live : LiveP d) :
    ∀ (k t : ℕ) (w : Word d t), remSum live (fun _ _ => (0 : ℝ)) k t w = 0
  | 0, _, _ => rfl
  | k + 1, t, w => by
    simp only [remSum]
    split_ifs
    · have e : (fun ℓ => remSum live (fun _ _ => (0 : ℝ)) k (t + 1) (ext w ℓ)) = fun _ => 0 := by
        funext ℓ; exact sib_remSum_zero live k _ _
      rw [e, zero_add]
      unfold DeletionTree.avgL
      simp
    · rfl

/-- **A quantity bounded by `C c_G(v)` is in the two-norm class** with zero remainder and radius
`0` (pathpairs.tex: "this gives a bound `C c_G(v)`"; "Hence it is at most `C_ε c_G(v)`"): the
form in which the good–good part ((C31) + (rootcycle), `sib_splice_cycle`) and the bounded remainder
(`sib_bounded_remainder`) enter REST-ASM, combined with the small tails by `sibTwoNorm_le_add`. -/
theorem sibTwoNorm_of_cycle {d : ℕ} {Q : SibPairFn} (C : ℝ) (hC : 0 ≤ C)
    (h1 : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (v : V) (b : V → ℝ),
        SibAdm d (univ.erase v) (univ.filter (G.Adj v)) b → (∀ x ∈ univ.erase v, 0 < b x) →
          ∀ i i' : V, i ≠ i' → G.Adj v i → G.Adj v i' → ∀ η : ℝ, 0 < η → ∃ j₀ : ℕ, ∀ j : ℕ,
            j₀ ≤ j → |Q V G (univ.erase v) b j i i'| ≤ C * cycleSum G d v + η)
    (h2 : ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (t : ℕ)
      (w : Word d t) (bs : BareState V), P.bareRun w = some bs →
        ∀ b : V → ℝ, SibAdm d (extV P (SCGreen.barePath P w))
            (SCForest.exX P (SCGreen.barePath P w)) b →
          (∀ x ∈ extV P (SCGreen.barePath P w), 0 < b x) →
          ∀ i ∈ extV P (SCGreen.barePath P w), ∀ i' ∈ extV P (SCGreen.barePath P w),
            i ≠ i' → P.GS.Adj bs.cur i → P.GS.Adj bs.cur i' →
            ∀ η : ℝ, 0 < η → ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j →
              |Q V P.GS (extV P (SCGreen.barePath P w)) b j i i'| ≤
                C * cycleSum P.GS d bs.cur + η) :
    SibTwoNorm d Q := by
  intro ε hε
  refine ⟨0, C, hC, ?_, ?_⟩
  · intro V _ _ G _ hdeg
    refine ⟨fun _ => 0, fun _ => le_rfl, fun x => by simp [hε.le], ?_⟩
    intro v b hadm hpos i i' hne hi hi' η hη
    obtain ⟨j₀, hj⟩ := h1 V G hdeg v b hadm hpos i i' hne hi hi' η hη
    refine ⟨j₀, fun j hj' => (hj j hj').trans ?_⟩
    have := mul_le_mul_of_nonneg_left (sib_cycleSum_le_ballSum G d 0 v) hC
    linarith
  · intro V _ _ P
    refine ⟨fun _ _ => 0, fun _ _ => le_rfl, fun k t w => by
      rw [sib_remSum_zero]; exact hε.le, ?_⟩
    intro t w bs hbs b hadm hpos i hi i' hi' hne hci hci' η hη
    obtain ⟨j₀, hj⟩ := h2 V P t w bs hbs b hadm hpos i hi i' hi' hne hci hci' η hη
    refine ⟨j₀, fun j hj' => (hj j hj').trans ?_⟩
    have hball : ballD P 0 t w = ballSum P.GS (cycleSum P.GS d) 0 bs.cur := by
      simp only [ballD, curVal, hbs]
    have := mul_le_mul_of_nonneg_left (sib_cycleSum_le_ballSum P.GS d 0 bs.cur) hC
    rw [hball]
    linarith

/-! ## §2. (a) The arm majorant of the rest -/

section maj

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (T : Finset V) (b : V → ℝ) (α δ : ℝ) (d : ℕ) (A M' : ℝ) (j : ℕ)

/-- `F₁`: the (C10) majorant of the small-source long rows `R^l − R^{l,+}` (the long ordered paths
whose source row is small at their dyadic scale), `rdn_lls_Rm_le`. -/
def sibF1 (r : List (Finset V)) : Matrix V V ℝ := fun w z =>
  rdCR d * ∑ m ∈ range (Fintype.card V + 1),
    if cutL α δ (j + 1) r.length < m ∧ ¬ IsLargeRow G d A M' (Nat.log 2 m) w then
      rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) m w z else 0

/-- `F₂`: the (C10) majorant of all long rows `R^l`, `rdn_lls_Rl_le`. -/
def sibF2 (r : List (Finset V)) : Matrix V V ℝ := fun w z =>
  rdCR d * ∑ m ∈ range (Fintype.card V + 1),
    if cutL α δ (j + 1) r.length < m then
      rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) m w z else 0

/-- The prefix majorant `B̃_r = ∏(1 + εÃ)` of the long–long term (`rdB_abs_le`, `rd_abs_A_le_At`). -/
def sibBt (r : List (Finset V)) : Matrix V V ℝ := rdB (rdM G T b δ j) (rdAt G T b α δ d j) r

/-- **`L⁺(v,x)`**: the long–long majorant with a small source row on the first arm,
`Σ_k Σ_r P(r) ε Σ_z (B̃_rF₁_r)(v,z)(B̃_rF₂_r)(x,z)` (pathpairs.tex: "In the long product, all terms
in which both main pieces start on large rows" are removed; what remains has a small starting row
on at least one side). -/
def sibMajL (v x : V) : ℝ :=
  ∑ k ∈ range (j + 1), ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
    ((rdM G T b δ j).ε * ∑ z, (sibBt G T b α δ d j r * sibF1 G T b α δ d A M' j r) v z *
      (sibBt G T b α δ d j r * sibF2 G T b α δ d j r) x z)

/-- The short–short arm majorant `Q_r = Π_r C_R P_r` (`rdn_ss_pair_le`). -/
def sibQ (r : List (Finset V)) : Matrix V V ℝ :=
  rdn_ss_Pi G T b α δ d j r * (rdn_ss_CR d • rdn_ss_Pt G T b α δ d j r)

/-- **`S⁺(v,x)`**: the short–short majorant `Σ_k Σ_r P(r) ε λ' Σ_z Q_r(v,z)Q_r(x,z)`. -/
def sibMajS (v x : V) : ℝ :=
  ∑ k ∈ range (j + 1), ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
    ((rdM G T b δ j).ε *
      (rdn_ss_Lam d * ∑ z, sibQ G T b α δ d j r v z * sibQ G T b α δ d j r x z))

/-- The terminal prefix majorant `B̃_r` (`rdn_term_B_major`). -/
def sibBtT (r : List (Finset V)) : Matrix V V ℝ :=
  rdn_term_Bt G T b α δ d j (fun _ => max 1 (lamc d) * (epsJ δ (j + 1) * rdn_term_CA d)) r

/-- **`T⁺(v,x)`**: the terminal majorant `Σ_r P(r) β^{2(j+1)} d Σ_m (B̃_r IW^δ_m B̃_rᵀ)(v,x)` (clocks.md
§5 "In the terminal term the sole `Y_δ` supplies one main piece and the other is trivial";
`rdn_term_term_rec`). -/
def sibMajT (v x : V) : ℝ :=
  ∑ r ∈ (rdM G T b δ j).recs (j + 1), (rdM G T b δ j).recordProb r *
    ((1 + epsJ δ (j + 1) * rdCA d) ^ (2 * (j + 1)) * d *
      ∑ m ∈ range (Fintype.card V + 1),
        (sibBtT G T b α δ d j r * rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) m *
          (sibBtT G T b α δ d j r)ᵀ) v x)

variable {G T b α δ d A M' j}

/-- `(B W Bᵀ)(v,x) = (B Wᵀ Bᵀ)(x,v)`. -/
theorem sib_entry_swap (B W : Matrix V V ℝ) (v x : V) :
    (B * W * Bᵀ) v x = (B * Wᵀ * Bᵀ) x v := by
  rw [rdn_term_mul3_apply, rdn_term_mul3_apply, Finset.sum_comm]
  refine sum_congr rfl fun w _ => sum_congr rfl fun w' _ => ?_
  rw [Matrix.transpose_apply]
  ring

theorem sib_F1_nonneg (hb : ∀ v, 0 ≤ b v) (r : List (Finset V)) (w z : V) :
    0 ≤ sibF1 G T b α δ d A M' j r w z :=
  mul_nonneg (rdCR_nonneg d) (rdn_lls_sumIRT_nonneg hb j r _ w z)

theorem sib_F1_le_F2 (hb : ∀ v, 0 ≤ b v) (r : List (Finset V)) (w z : V) :
    sibF1 G T b α δ d A M' j r w z ≤ sibF2 G T b α δ d j r w z := by
  unfold sibF1 sibF2
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun m _ => ?_) (rdCR_nonneg d)
  by_cases h1 : cutL α δ (j + 1) r.length < m
  · rw [if_pos h1]
    split_ifs
    · exact le_rfl
    · exact rdn_lls_rdIntRowT_nonneg hb _ rfl m w z
  · rw [if_neg (fun h => h1 h.1), if_neg h1]

theorem sib_Rlp_le (hd : 0 < d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ : 0 ≤ δ) (r : List (Finset V)) (hr : r.length < j + 1)
    (w z : V) :
    |rdRlp G T b α δ d A M' j r w z| ≤ 2 * sibF2 G T b α δ d j r w z := by
  have h1 := rdn_lls_Rl_le (T := T) hd hdeg hb hδ α j r hr w z
  have h2 := rdn_lls_Rm_le (T := T) hd hdeg hb hδ α A M' j r hr w z
  have h3 := sib_F1_le_F2 (G := G) (T := T) (α := α) (δ := δ) (d := d) (A := A) (M' := M') (j := j)
    (fun v => (hb v).1) r w z
  have e : rdRlp G T b α δ d A M' j r w z =
      rdRl G T b α δ j r w z - (rdRl G T b α δ j r w z - rdRlp G T b α δ d A M' j r w z) := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  change _ ≤ 2 * sibF2 G T b α δ d j r w z
  have h1' : |rdRl G T b α δ j r w z| ≤ sibF2 G T b α δ d j r w z := h1
  have h2' : |rdRl G T b α δ j r w z - rdRlp G T b α δ d A M' j r w z| ≤
      sibF1 G T b α δ d A M' j r w z := h2
  linarith

theorem sib_hB (hd : 0 < d) (hdeg : ∀ v, G.degree v ≤ d + 1) (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d)
    (hδ : 0 ≤ δ) (r : List (Finset V)) (u w : V) :
    |rdBm G T b α δ j r u w| ≤ sibBt G T b α δ d j r u w :=
  rdB_abs_le (rdM G T b δ j) (rd_eps_facts hδ j).2.1 _ _
    (fun r' y w => rd_abs_A_le_At hd hdeg hb hδ α j r' y w) r u w

/-- One record of the long–long rest, first arm small: `|(B(R^l−R^{l,+})R^{lᵀ}Bᵀ)(v,x)| ≤
Σ_z (B̃F₁)(v,z)(B̃F₂)(x,z)`. -/
theorem sib_rec_ls (hd : 0 < d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ : 0 ≤ δ) (r : List (Finset V)) (hr : r.length < j + 1)
    (v x : V) :
    |(rdBm G T b α δ j r * ((rdRl G T b α δ j r - rdRlp G T b α δ d A M' j r) *
        (rdRl G T b α δ j r)ᵀ) * (rdBm G T b α δ j r)ᵀ) v x| ≤
      ∑ z, (sibBt G T b α δ d j r * sibF1 G T b α δ d A M' j r) v z *
        (sibBt G T b α δ d j r * sibF2 G T b α δ d j r) x z := by
  refine (rdn_lls_entry_le _ (sibBt G T b α δ d j r) _ _ (sibF1 G T b α δ d A M' j r)
    (sibF2 G T b α δ d j r) (sib_hB hd hdeg hb hδ r)
    (fun w z => by rw [Matrix.sub_apply]; exact rdn_lls_Rm_le hd hdeg hb hδ α A M' j r hr w z)
    (fun w z => rdn_lls_Rl_le hd hdeg hb hδ α j r hr w z) v x).trans (le_of_eq ?_)
  simp only [Matrix.mul_apply]

/-- One record of the transposed part: `|(B R^{l,+}(R^l−R^{l,+})ᵀBᵀ)(v,x)| ≤
2 Σ_z (B̃F₁)(x,z)(B̃F₂)(v,z)`. -/
theorem sib_rec_sl (hd : 0 < d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ : 0 ≤ δ) (r : List (Finset V)) (hr : r.length < j + 1)
    (v x : V) :
    |(rdBm G T b α δ j r * (rdRlp G T b α δ d A M' j r *
        (rdRl G T b α δ j r - rdRlp G T b α δ d A M' j r)ᵀ) * (rdBm G T b α δ j r)ᵀ) v x| ≤
      2 * ∑ z, (sibBt G T b α δ d j r * sibF1 G T b α δ d A M' j r) x z *
        (sibBt G T b α δ d j r * sibF2 G T b α δ d j r) v z := by
  rw [sib_entry_swap, Matrix.transpose_mul, Matrix.transpose_transpose]
  refine (rdn_lls_entry_le _ (sibBt G T b α δ d j r) _ _ (sibF1 G T b α δ d A M' j r)
    ((2 : ℝ) • sibF2 G T b α δ d j r) (sib_hB hd hdeg hb hδ r)
    (fun w z => by rw [Matrix.sub_apply]; exact rdn_lls_Rm_le hd hdeg hb hδ α A M' j r hr w z)
    (fun w z => by rw [Matrix.smul_apply, smul_eq_mul]; exact sib_Rlp_le hd hdeg hb hδ r hr w z)
    x v).trans (le_of_eq ?_)
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  have e : ∑ w, sibBt G T b α δ d j r v w * (2 * sibF2 G T b α δ d j r w z) =
      2 * ∑ w, sibBt G T b α δ d j r v w * sibF2 G T b α δ d j r w z := by
    rw [mul_sum]; exact sum_congr rfl fun w _ => by ring
  rw [e]
  ring

/-- `|rdLL − rdLLp| ≤ L⁺` at `(v,x)`. -/
theorem sib_LL_le (hd : 0 < d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ : 0 ≤ δ) (v x : V) :
    |rdLL G T b α δ j v x - rdLLp G T b α δ d A M' j v x| ≤
      sibMajL G T b α δ d A M' j v x := by
  have hM : (rdM G T b δ j).Valid := rdM_valid (fun v => (hb v).1) hδ j
  have hε : 0 ≤ (rdM G T b δ j).ε := (rd_eps_facts hδ j).2.1
  unfold rdLL rdLLp sibMajL
  rw [← rd_sum_sub]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr => ?_)
  have hlen : r.length = k := SCClock.ClockData.length_of_mem_recs hr
  have hk' : r.length < j + 1 := by rw [hlen]; exact mem_range.mp hk
  rw [abs_mul, abs_of_nonneg (SCClock.ClockData.recordProb_nonneg hM r)]
  refine mul_le_mul_of_nonneg_left ?_ (SCClock.ClockData.recordProb_nonneg hM r)
  rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hε, ← Matrix.sub_mul]
  exact mul_le_mul_of_nonneg_left (sib_rec_ls hd hdeg hb hδ r hk' v x) hε

/-- `|rdLLp − rdLLpp| ≤ 2 L⁺` at the exchanged pair `(x,v)`. -/
theorem sib_LLpp_le (hd : 0 < d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ : 0 ≤ δ) (v x : V) :
    |rdLLp G T b α δ d A M' j v x - rdLLpp G T b α δ d A M' j v x| ≤
      2 * sibMajL G T b α δ d A M' j x v := by
  have hM : (rdM G T b δ j).Valid := rdM_valid (fun v => (hb v).1) hδ j
  have hε : 0 ≤ (rdM G T b δ j).ε := (rd_eps_facts hδ j).2.1
  unfold rdLLp rdLLpp sibMajL
  rw [← rd_sum_sub, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr => ?_)
  have hlen : r.length = k := SCClock.ClockData.length_of_mem_recs hr
  have hk' : r.length < j + 1 := by rw [hlen]; exact mem_range.mp hk
  have hP := SCClock.ClockData.recordProb_nonneg hM r
  rw [abs_mul, abs_of_nonneg hP]
  rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hε]
  have e : rdRlp G T b α δ d A M' j r * (rdRl G T b α δ j r)ᵀ -
      rdRlp G T b α δ d A M' j r * (rdRlp G T b α δ d A M' j r)ᵀ =
      rdRlp G T b α δ d A M' j r *
        (rdRl G T b α δ j r - rdRlp G T b α δ d A M' j r)ᵀ := by
    rw [Matrix.transpose_sub, Matrix.mul_sub]
  rw [e]
  have h := mul_le_mul_of_nonneg_left
    (sib_rec_sl (T := T) (α := α) (A := A) (M' := M') hd hdeg hb hδ r hk' v x) hε
  calc (rdM G T b δ j).recordProb r * ((rdM G T b δ j).ε * _)
      ≤ (rdM G T b δ j).recordProb r * ((rdM G T b δ j).ε * (2 * _)) :=
        mul_le_mul_of_nonneg_left h hP
    _ = _ := by ring

/-- `|rdSS| ≤ S⁺` off the diagonal. -/
theorem sib_SS_le (hd : 0 < d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hbT : ∀ x ∈ T, 0 < b x) (hδ : 0 ≤ δ) {v x : V}
    (hvx : v ≠ x) :
    |rdSS G T b α δ j v x| ≤ sibMajS G T b α δ d j v x := by
  have hM : (rdM G T b δ j).Valid := rdM_valid (fun v => (hb v).1) hδ j
  have hε : 0 ≤ (rdM G T b δ j).ε := (rd_eps_facts hδ j).2.1
  unfold rdSS sibMajS
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr => ?_)
  have hP := SCClock.ClockData.recordProb_nonneg hM r
  rw [abs_mul, abs_of_nonneg hP]
  refine mul_le_mul_of_nonneg_left ?_ hP
  rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hε]
  exact mul_le_mul_of_nonneg_left (rdn_ss_pair_le hd hdeg hb hbT hδ α j r hvx) hε

/-- `|rdTerm| ≤ T⁺` off the diagonal. -/
theorem sib_Term_le (hd : 0 < d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hbT : ∀ x ∈ T, 0 < b x) (hδ : 0 ≤ δ) {v x : V}
    (hvx : v ≠ x) :
    |rdTerm G T b α δ j v x| ≤ sibMajT G T b α δ d j v x := by
  have hM : (rdM G T b δ j).Valid := rdM_valid (fun v => (hb v).1) hδ j
  unfold rdTerm sibMajT
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr => ?_)
  have hP := SCClock.ClockData.recordProb_nonneg hM r
  rw [abs_mul, abs_of_nonneg hP]
  by_cases hP0 : (rdM G T b δ j).recordProb r = 0
  · rw [hP0, zero_mul, zero_mul]
  refine mul_le_mul_of_nonneg_left ?_ hP
  exact rdn_term_term_rec hd hdeg hb hbT hδ r (SCClock.ClockData.length_of_mem_recs hr) hP0 hvx

/-- **(a) The arm majorant of the rest** at a pair of distinct sites. -/
theorem sib_rest_le_maj (hd : 0 < d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hbT : ∀ x ∈ T, 0 < b x) (hδ : 0 ≤ δ) {i i' : V}
    (hii : i ≠ i') :
    |sibRest G T b α δ d A M' j i i'| ≤
      sibMajT G T b α δ d j i i' + sibMajS G T b α δ d j i i' +
        sibMajL G T b α δ d A M' j i i' + 2 * sibMajL G T b α δ d A M' j i' i := by
  have h1 := sib_Term_le (α := α) (j := j) hd hdeg hb hbT hδ hii
  have h2 := sib_SS_le (α := α) (j := j) hd hdeg hb hbT hδ hii
  have h3 := sib_LL_le (T := T) (α := α) (A := A) (M' := M') (j := j) hd hdeg hb hδ i i'
  have h4 := sib_LLpp_le (T := T) (α := α) (A := A) (M' := M') (j := j) hd hdeg hb hδ i i'
  have e : sibRest G T b α δ d A M' j i i' =
      rdTerm G T b α δ j i i' - rdSS G T b α δ j i i' +
        (rdLL G T b α δ j i i' - rdLLp G T b α δ d A M' j i i') +
        (rdLLp G T b α δ d A M' j i i' - rdLLpp G T b α δ d A M' j i i') := by
    unfold sibRest; ring
  rw [e]
  have k1 := abs_add_le (rdTerm G T b α δ j i i' - rdSS G T b α δ j i i' +
    (rdLL G T b α δ j i i' - rdLLp G T b α δ d A M' j i i'))
    (rdLLp G T b α δ d A M' j i i' - rdLLpp G T b α δ d A M' j i i')
  have k2 := abs_add_le (rdTerm G T b α δ j i i' - rdSS G T b α δ j i i')
    (rdLL G T b α δ j i i' - rdLLp G T b α δ d A M' j i i')
  have k3 := abs_sub (rdTerm G T b α δ j i i') (rdSS G T b α δ j i i')
  linarith

end maj

/-! ## §3. (b) Arm path data, the reduced path and the regularity tests

The arms of §2 are matched products of chain kernels `rdChainK` of interior-weight pieces
`IW_l^κ = rdIntRowT`. Here a chain kernel entry is expanded into its **arm path data** (one descent
path per piece, `sib_chainK_eq`), and the tests of pathpairs.tex §`armtests`/§`armcancel` are
defined on the vertex sequence of an arm. -/

section armpaths

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- **Arm path data** of a chain of pieces `L = [(κ₁,l₁),…,(κ_n,l_n)]` from `x` to `z` (clocks.md
§7 "Fix `k` ordered prefix pieces from §4 of lengths `l_j` at times `t_j ≤ t`, followed by a main
piece"; pathpairs.tex §`armcancel` "Each piece starts a new descent in the available graph at its
own time"): the lists `[Γ₁,…,Γ_n]`, `Γ_q` a descent path of `κ_q` of length `l_q` from the end of
`Γ_{q−1}` (from `x` for `q = 1`), started at a vertex of `κ_q.T`. -/
def armPaths : List (DescCfg V × ℕ) → V → V → List (List (List (Finset V × V)))
  | [], x, z => if x = z then [[]] else []
  | q :: L, x, z =>
    if x ∈ q.1.T then
      univ.toList.flatMap fun y =>
        ((SCGen.opaths q.1.ord q.1.T x y).filter (fun Γ => Γ.length = q.2)).flatMap fun Γ =>
          (armPaths L y z).map (fun ps => Γ :: ps)
    else []

/-- The positive weight of arm path data: the product of the interior weights `intW` of its pieces
(clocks.md (C10): "`W` is `d^{-m}` times the product of `d p_j` over interior cavity sites only"). -/
def armWt : List (DescCfg V × ℕ) → List (List (Finset V × V)) → ℝ
  | [], _ => 1
  | _ :: _, [] => 0
  | q :: L, Γ :: ps => intW G d (bDisc q.1.b q.1.τ) Γ * armWt L ps

/-- **A chain kernel entry is the sum of the weights of its arm path data.** -/
theorem sib_chainK_eq : ∀ (L : List (DescCfg V × ℕ)) (x z : V),
    rdChainK G d L x z = ((armPaths L x z).map (armWt G d L)).sum
  | [], x, z => by
    simp only [rdChainK, List.map_nil, List.prod_nil, armPaths]
    rw [Matrix.one_apply]
    split_ifs <;> simp [armWt]
  | q :: L, x, z => by
    have hK : rdChainK G d (q :: L) = rdIntRowT G d q.1 q.2 * rdChainK G d L := by
      simp only [rdChainK, List.map_cons, List.prod_cons]
    rw [hK, Matrix.mul_apply]
    simp only [armPaths]
    by_cases hx : x ∈ q.1.T
    · rw [if_pos hx, rdn_term_sum_flatMap, Finset.sum_map_toList]
      refine sum_congr rfl fun y _ => ?_
      rw [rdn_term_sum_flatMap, sib_chainK_eq L y z]
      unfold rdIntRowT intRow
      rw [if_pos hx, ← List.sum_map_mul_right]
      congr 1
      refine List.map_congr_left fun Γ _ => ?_
      rw [List.map_map, ← List.sum_map_mul_left]
      congr 1
    · rw [if_neg hx]
      unfold rdIntRowT
      simp [hx]

/-- The end vertex of a piece started at `x`. -/
def pieceEnd (x : V) (Γ : List (Finset V × V)) : V := (Γ.map Prod.snd).getLastD x

/-- The vertex lists of the pieces of an arm, each with its start vertex (pathpairs.tex: "The first
is the current piece so far"). -/
def armPieces : V → List (List (Finset V × V)) → List (List V)
  | _, [] => []
  | x, Γ :: ps => (x :: Γ.map Prod.snd) :: armPieces (pieceEnd x Γ) ps

/-- The vertex sequence of an arm (the concatenated walk). -/
def armVerts (x : V) (ps : List (List (Finset V × V))) : List V :=
  x :: ps.flatMap (fun Γ => Γ.map Prod.snd)

end armpaths

section reduced

variable {V : Type} [DecidableEq V]

/-- **One reading step of the reduced path**, stored reversed (current end first) (pathpairs.tex
§`armcancel`: "on reading a new edge cancel the last edge of the current reduced path if the new
edge reverses it, and append the new edge otherwise"). -/
def redStep : List V → V → List V
  | x :: u :: rest, y => if y = u then u :: rest else y :: x :: u :: rest
  | l, y => y :: l

/-- **The reduced path** of a vertex sequence `x₀ x₁ … x_m` ("the whole path so far after
repeatedly canceling consecutive opposite traversals of the same edge"), reversed (end first). -/
def redPath : List V → List V
  | [] => []
  | x :: rest => rest.foldl redStep [x]

/-- No immediate reversal (`l[k] ≠ l[k+2]`): the reduced words. -/
def NoBacktrack (l : List V) : Prop := ∀ k (h : k + 2 < l.length), l[k] ≠ l[k + 2]

theorem noBacktrack_of_cons {a : V} {l : List V} (h : NoBacktrack (a :: l)) : NoBacktrack l :=
  fun k hk => by
    have := h (k + 1) (by simp; omega)
    simpa using this

theorem noBacktrack_short {l : List V} (h : l.length ≤ 2) : NoBacktrack l :=
  fun k hk => absurd hk (by omega)

theorem redStep_noBacktrack {l : List V} (hl : NoBacktrack l) (y : V) :
    NoBacktrack (redStep l y) := by
  match l, hl with
  | [], _ => exact noBacktrack_short (by simp [redStep])
  | [x], _ => exact noBacktrack_short (by simp [redStep])
  | x :: u :: rest, hl =>
    simp only [redStep]
    split_ifs with hy
    · exact noBacktrack_of_cons hl
    · intro k hk
      cases k with
      | zero => simpa using hy
      | succ k =>
        have := hl k (by simp at hk ⊢; omega)
        simpa using this

theorem foldl_redStep_noBacktrack : ∀ (q : List V) {l : List V}, NoBacktrack l →
    NoBacktrack (q.foldl redStep l)
  | [], _, hl => hl
  | y :: q, _, hl => foldl_redStep_noBacktrack q (redStep_noBacktrack hl y)

/-- The reduced path is reduced. -/
theorem redPath_noBacktrack (p : List V) : NoBacktrack (redPath p) := by
  cases p with
  | nil => exact noBacktrack_short (by simp [redPath])
  | cons x rest => exact foldl_redStep_noBacktrack rest (noBacktrack_short (by simp))

/-- **Reuse bridge to `IntersectionBound.IsNBW`** (root `InterWalk`): a nonempty vertex list with
consecutive vertices adjacent and no immediate reversal is a nonbacktracking walk, so the counting
of `InterWalk` (`nbr`, `nbF`, at most `d^m` continuations) applies to reduced paths. -/
theorem isNBW_of_noBacktrack {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ∀ (l : List V), l ≠ [] → l.IsChain G.Adj → NoBacktrack l →
      IntersectionBound.IsNBW G l
  | [], h, _, _ => absurd rfl h
  | [_], _, _, _ => trivial
  | [a, b], _, hc, _ => by
    simpa [IntersectionBound.IsNBW] using hc
  | a :: b :: c :: l, _, hc, hnb => by
    rw [List.isChain_cons_cons] at hc
    refine ⟨hc.1, ?_, isNBW_of_noBacktrack G (b :: c :: l) (by simp) hc.2 (noBacktrack_of_cons hnb)⟩
    simpa using hnb 0 (by simp)

/-- The pushing phase: on top of two consecutive vertices `a, b` of a simple piece, the rest of the
piece is appended without cancellation. -/
theorem foldl_redStep_push : ∀ (q : List V) (a b : V) (s : List V), (b :: a :: q).Nodup →
    q.foldl redStep (a :: b :: s) = q.reverse ++ (a :: b :: s)
  | [], _, _, _, _ => by simp
  | y :: q, a, b, s, h => by
    have hyb : y ≠ b := by
      intro e; subst e; simp at h
    rw [List.foldl_cons]
    have hs : redStep (a :: b :: s) y = y :: a :: b :: s := by
      simp only [redStep, if_neg hyb]
    rw [hs, foldl_redStep_push q y a (b :: s) (List.Nodup.sublist (by simp) h)]
    simp

/-- **Appending a simple piece cancels only an initial run** (pathpairs.tex §`armcancel`: "Since
each piece is simple, it first cancels an initial run of its edges against the preceding reduced
path and then only adds edges until it ends"; clocks.md §7 "Each piece is simple, hence cancels
first a run of edges of the preceding reduced path, then adds edges until its end"): for a reversed
word `w` with end `x` and a piece `x :: q` without repeated vertices there is `c ≤ |q|`, `c < |w|`,
such that the first `c` steps of the piece retrace `w` and
`foldl redStep w q = (q.drop c).reverse ++ w.drop c`. In particular the retained part of the piece
is one interval (its suffix `q.drop c`). -/
theorem redFold_simple : ∀ (q : List V) (w : List V) (x : V), w.head? = some x →
    (x :: q).Nodup →
      ∃ c, c ≤ q.length ∧ c < w.length ∧ q.take c = w.tail.take c ∧
        q.foldl redStep w = (q.drop c).reverse ++ w.drop c
  | [], w, x, hw, _ => ⟨0, le_rfl, by cases w <;> simp_all, by simp, by simp⟩
  | y :: q, w, x, hw, hq => by
    match w, hw with
    | [x'], hw =>
      simp only [List.head?_cons, Option.some.injEq] at hw
      subst hw
      refine ⟨0, by simp, by simp, by simp, ?_⟩
      rw [List.foldl_cons]
      have hs : redStep [x'] y = [y, x'] := rfl
      rw [hs, foldl_redStep_push q y x' [] (by
        have := hq; simp only [List.nodup_cons, List.mem_cons, not_or] at this ⊢; tauto)]
      simp
    | x' :: u :: rest, hw =>
      simp only [List.head?_cons, Option.some.injEq] at hw
      subst hw
      by_cases hyu : y = u
      · subst hyu
        have hs : redStep (x' :: y :: rest) y = y :: rest := by simp [redStep]
        obtain ⟨c, hc1, hc2, hc3, hc4⟩ :=
          redFold_simple q (y :: rest) y rfl (List.Nodup.sublist (by simp) hq)
        refine ⟨c + 1, by simp; omega, by simp at hc2 ⊢; omega, ?_, ?_⟩
        · simp only [List.take_succ_cons, List.tail_cons]
          rw [hc3]
          simp
        · rw [List.foldl_cons, hs, hc4]
          simp
      · have hs : redStep (x' :: u :: rest) y = y :: x' :: u :: rest := by
          simp [redStep, hyu]
        refine ⟨0, by simp, by simp, by simp, ?_⟩
        rw [List.foldl_cons, hs, foldl_redStep_push q y x' (u :: rest) hq]
        simp

end reduced

section tests

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **(armtests) at a vertex** `x` for the source `i` (pathpairs.tex §`armtests`: "For an arm from
`i` test each vertex `x` by `b_{2N}(x) ≤ S^{-D'}`, `Σ_{y∈X∖{i}} G^H_{≤N}(x,y) ≤ S^{-D'}`"), with
`N = S^D`; `G` the original graph, `H` the exterior before any observations, `X` its roots. -/
def ArmVtxPass (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph V) [DecidableRel H.Adj]
    (d : ℕ) (X : Finset V) (i : V) (S D D' : ℕ) (x : V) : Prop :=
  bFail G d (2 * S ^ D) x ≤ ((S : ℝ) ^ D')⁻¹ ∧
    ∑ y ∈ X.erase i, SCGreen.greenLe H d (S ^ D) x y ≤ ((S : ℝ) ^ D')⁻¹

/-- **A regular path** (pathpairs.tex §`armtests`: "A path in `H` is called regular here if it is
simple, all its vertices pass (armtests), and vertices `h` steps apart along it are at distance at
least `min(h,R)` in `G`"; clocks.md §7), for a vertex test `pass` (`ArmVtxPass …`) and the radius
`R` (`armR C₁ S`). Distances in `G` are walk lengths. -/
def ArmRegular (G : SimpleGraph V) (pass : V → Prop) (R : ℕ) (p : List V) : Prop :=
  p.Nodup ∧ (∀ x ∈ p, pass x) ∧
    ∀ (a b : ℕ) (ha : a < p.length) (hb : b < p.length), a < b →
      ∀ q : G.Walk p[a] p[b], min (b - a) R ≤ q.length

/-- Regularity is inherited by prefixes ("all its vertices pass" and the separation rule are
conditions on pairs of earlier vertices). -/
theorem armRegular_take {G : SimpleGraph V} {pass : V → Prop} {R : ℕ} {p : List V}
    (h : ArmRegular G pass R p) (k : ℕ) : ArmRegular G pass R (p.take k) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1.sublist (List.take_sublist k p), fun x hx => h2 x (List.mem_of_mem_take hx), ?_⟩
  intro a b ha hb hab q
  have ha' : a < p.length := lt_of_lt_of_le ha (by simp)
  have hb' : b < p.length := lt_of_lt_of_le hb (by simp)
  have ea : (p.take k)[a] = p[a] := List.getElem_take
  have eb : (p.take k)[b] = p[b] := List.getElem_take
  have := h3 a b ha' hb' hab (q.copy ea eb)
  simpa using this

/-- **All tests pass** along an arm (pathpairs.tex §`armcancel`: "Test the initial vertex and then
at each step test two paths for regularity. The first is the current piece so far. The second is the
whole path so far after repeatedly canceling consecutive opposite traversals of the same edge"):
every piece is regular (then so is each of its prefixes, `armRegular_take`) and the reduced path of
every nonempty prefix of the vertex sequence is regular. -/
def ArmGood (G : SimpleGraph V) (pass : V → Prop) (R : ℕ) (x : V)
    (ps : List (List (Finset V × V))) : Prop :=
  (∀ p ∈ armPieces x ps, ArmRegular G pass R p) ∧
    ∀ k, 1 ≤ k → k ≤ (armVerts x ps).length →
      ArmRegular G pass R (redPath ((armVerts x ps).take k))

variable (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

open Classical in
/-- **`F^g(x,z)`** (clocks.md §7 "Let `F^g(i,z), F^b(i,z)` be the two weight sums to `z`, according
as all tests pass or some test fails"): the weight of the arm path data of the chain `L` passing all
tests. -/
def armSumG (pass : V → Prop) (R : ℕ) (L : List (DescCfg V × ℕ)) (x z : V) : ℝ :=
  (((armPaths L x z).filter (fun ps => ArmGood G pass R x ps)).map (armWt G d L)).sum

open Classical in
/-- **`F^b(x,z)`**: the weight of the arm path data failing some test. -/
def armSumB (pass : V → Prop) (R : ℕ) (L : List (DescCfg V × ℕ)) (x z : V) : ℝ :=
  (((armPaths L x z).filter (fun ps => ¬ ArmGood G pass R x ps)).map (armWt G d L)).sum

/-- **`F = F^g + F^b`** for every chain kernel entry. -/
theorem sib_chainK_split (pass : V → Prop) (R : ℕ) (L : List (DescCfg V × ℕ)) (x z : V) :
    rdChainK G d L x z = armSumG G d pass R L x z + armSumB G d pass R L x z := by
  classical
  rw [sib_chainK_eq, armSumG, armSumB]
  exact rdn_lls_list_split _ (fun ps => ArmGood G pass R x ps) _

end tests

/-! ## §4. (f) The bounded remainder: nonzero matched arms of bounded length give a cycle

pathpairs.tex, last paragraph of the proof of Lemma `pairmajor`: "All remaining nonzero products
require a walk of bounded length in `H` from `i` to `i'`. Removing loops and adjoining the two edges
to `v` gives a bounded-length simple cycle through `v`. Their total is bounded by a constant
depending on the cutoffs by the fixed-length row bounds. Hence it is at most `C_ε c_G(v)`." The
first sentence is `sib_matched_walk` (a nonzero matched entry of two chain kernels inside `T` gives
a walk of the total length in `restr G T`); the second is `H_cyc` part 2; together
`sib_bounded_remainder`. -/

section remainder

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem sib_restr_mono {T T' : Finset V} (h : T ⊆ T') : restr G T ≤ restr G T' :=
  fun _ _ hxy => ⟨hxy.1, h hxy.2.1, h hxy.2.2⟩

/-- A descent path of a slot order traces a walk of its length in the restriction to its set. -/
theorem sib_opath_walk {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord) (z : V) :
    ∀ (n : ℕ) (R : Finset V) (x : V) (Γ : List (Finset V × V)), Γ ∈ SCGen.opathsN ord n R x z →
      x ∈ R → ∃ p : (restr G R).Walk x z, p.length = Γ.length := by
  intro n
  induction n with
  | zero => intro R x Γ h; simp [SCGen.opathsN] at h
  | succ n ih =>
    intro R x Γ h hx
    change Γ ∈ (if x = z then [[]] else (SCGen.kids (R.erase x) (ord R x)).flatMap
      (fun p => (SCGen.opathsN ord n p.1 p.2 z).map (fun γ => p :: γ))) at h
    by_cases hxz : x = z
    · subst hxz
      rw [if_pos rfl, List.mem_singleton] at h
      subst h
      exact ⟨SimpleGraph.Walk.nil, rfl⟩
    · rw [if_neg hxz, List.mem_flatMap] at h
      obtain ⟨p, hp, hΓ⟩ := h
      rw [List.mem_map] at hΓ
      obtain ⟨γ, hγ, rfl⟩ := hΓ
      have hpk := SCGen.mem_kids hp
      have hpR : p.1 ⊆ R := hpk.1.trans (erase_subset x R)
      have hord' := (hord R x).2 p.2
      have hp2 : p.2 ∈ R ∧ p.2 ≠ x ∧ G.Adj x p.2 := hord'.1 hpk.2
      have hpp : p.2 ∈ p.1 := by
        refine SCGen.kids_root_mem (fun y hy => ?_) (hord R x).1 hp
        rw [(hord R x).2] at hy
        exact mem_erase.2 ⟨hy.2.1, hy.1⟩
      obtain ⟨w, hw⟩ := ih p.1 p.2 γ hγ hpp
      have hadj : (restr G R).Adj x p.2 := ⟨hp2.2.2, hx, hp2.1⟩
      refine ⟨SimpleGraph.Walk.cons hadj (w.mapLe (sib_restr_mono hpR)), ?_⟩
      simp [hw]

/-- Arm path data of a chain inside `T` (slot orders) trace walks of the total length in
`restr G T`. -/
theorem sib_armPaths_walk (T : Finset V) (d : ℕ) :
    ∀ (L : List (DescCfg V × ℕ)), (∀ q ∈ L, q.1.T ⊆ T ∧ SCGen.IsSlotOrder G q.1.ord) →
      ∀ (x z : V) (ps : List (List (Finset V × V))), ps ∈ armPaths L x z →
        ∃ p : (restr G T).Walk x z, p.length = (L.map Prod.snd).sum
  | [], _, x, z, ps, hps => by
    simp only [armPaths] at hps
    split_ifs at hps with hxz
    · subst hxz; exact ⟨SimpleGraph.Walk.nil, by simp⟩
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
      obtain ⟨ps', hps', -⟩ := hrest
      obtain ⟨hqT, hqo⟩ := hL q List.mem_cons_self
      obtain ⟨p₁, hp₁⟩ := sib_opath_walk hqo y _ _ x Γ hΓ.1 hx
      obtain ⟨p₂, hp₂⟩ := sib_armPaths_walk T d L (fun q' hq' => hL q' (List.mem_cons_of_mem q hq'))
        y z ps' hps'
      refine ⟨(p₁.mapLe (sib_restr_mono hqT)).append p₂, ?_⟩
      have hl : Γ.length = q.2 := by simpa using hΓ.2
      simp [hp₁, hp₂, hl]
    · simp at hps

/-- A nonzero chain kernel entry (pieces inside `T`) gives a walk of the total length. -/
theorem sib_chainK_walk (T : Finset V) (d : ℕ) (L : List (DescCfg V × ℕ))
    (hL : ∀ q ∈ L, q.1.T ⊆ T ∧ SCGen.IsSlotOrder G q.1.ord) (x z : V)
    (h : rdChainK G d L x z ≠ 0) : ∃ p : (restr G T).Walk x z, p.length = (L.map Prod.snd).sum := by
  rw [sib_chainK_eq] at h
  obtain ⟨ps, hps⟩ : ∃ ps, ps ∈ armPaths L x z := by
    by_contra hne
    push Not at hne
    have : armPaths L x z = [] := List.eq_nil_iff_forall_not_mem.mpr hne
    rw [this] at h
    simp at h
  exact sib_armPaths_walk T d L hL x z ps hps

/-- **"All remaining nonzero products require a walk of bounded length in `H` from `i` to `i'`"**:
a nonzero matched entry `Σ_z K_{L₁}(i,z)K_{L₂}(i',z)` of two chains inside `T` gives a walk
`i → i'` in `restr G T` of length `Σ l` over both chains. -/
theorem sib_matched_walk (T : Finset V) (d : ℕ) (L₁ L₂ : List (DescCfg V × ℕ))
    (hL₁ : ∀ q ∈ L₁, q.1.T ⊆ T ∧ SCGen.IsSlotOrder G q.1.ord)
    (hL₂ : ∀ q ∈ L₂, q.1.T ⊆ T ∧ SCGen.IsSlotOrder G q.1.ord) (i i' : V)
    (h : ∑ z, rdChainK G d L₁ i z * rdChainK G d L₂ i' z ≠ 0) :
    ∃ p : (restr G T).Walk i i', p.length = (L₁.map Prod.snd).sum + (L₂.map Prod.snd).sum := by
  obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨p₁, hp₁⟩ := sib_chainK_walk T d L₁ hL₁ i z (left_ne_zero_of_mul hz)
  obtain ⟨p₂, hp₂⟩ := sib_chainK_walk T d L₂ hL₂ i' z (right_ne_zero_of_mul hz)
  exact ⟨p₁.append p₂.reverse, by simp [hp₁, hp₂]⟩

end remainder

/-- **The bounded remainder** (pathpairs.tex: "Removing loops and adjoining the two edges to `v`
gives a bounded-length simple cycle through `v`. … Hence it is at most `C_ε c_G(v)`"), from
`H_cyc` part 2: for each length bound `L` there is `c_L > 0` such that every quantity `0 ≤ q ≤ K`
that is nonzero only when a walk of length `≤ L` joins the distinct neighbours `i, i'` of `v` in an
exterior `restr G T`, `T ⊆ V ∖ {v}`, is at most `(K/c_L) c_G(v)`. -/
theorem sib_bounded_remainder {d : ℕ} (H_cyc : SibCycleStmt d) (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (v i i' : V), i ≠ i' → G.Adj v i → G.Adj v i' →
        ∀ T : Finset V, T ⊆ univ.erase v → ∀ q K : ℝ, q ≤ K →
          (q ≠ 0 → ∃ p : (restr G T).Walk i i', p.length ≤ L) →
            q ≤ max K 0 / c * cycleSum G d v := by
  obtain ⟨c, hc, hcyc⟩ := H_cyc.2 L
  refine ⟨c, hc, fun V _ _ G _ v i i' hii hvi hvi' T hT q K hqK hw => ?_⟩
  have hD := bdc_cycleSum_nonneg G d v
  by_cases hq : q = 0
  · rw [hq]; exact mul_nonneg (div_nonneg (le_max_right _ _) hc.le) hD
  obtain ⟨p, hp⟩ := hw hq
  have hle := hcyc V G v i i' hii hvi hvi' (p.mapLe (sib_restr_mono hT)) (by simpa using hp)
  calc q ≤ max K 0 := hqK.trans (le_max_left _ _)
    _ = max K 0 / c * c := by field_simp
    _ ≤ max K 0 / c * cycleSum G d v :=
        mul_le_mul_of_nonneg_left hle (div_nonneg (le_max_right _ _) hc.le)

/-- The current vertex of a bare-live word lies on its bare path, so the changing exterior avoids
it: `extV P (barePath P w) ⊆ V ∖ {v_t}` (the setting of `sib_bounded_remainder` along the path). -/
theorem sib_extV_subset {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d) :
    ∀ {t : ℕ} (w : Word d t) (bs : BareState V), P.bareRun w = some bs →
      extV P (SCGreen.barePath P w) ⊆ univ.erase bs.cur := by
  intro t w bs h x hx
  have hcur : bs.cur ∈ SCGreen.barePath P w := by
    cases t with
    | zero =>
      simp only [DirectedProblem.bareRun, Option.some.injEq] at h
      subst h
      simp [SCGreen.barePath]
    | succ t =>
      simp only [SCGreen.barePath, h]
      exact List.mem_cons_self
  rw [mem_erase]
  refine ⟨fun e => ?_, mem_univ x⟩
  subst e
  simp only [extV, mem_sdiff, List.mem_toFinset] at hx
  exact hx.2 hcur

/-! ## §5. Inputs of the summation: (C31) with (rootcycle), the good/bad split, the CLOCKS-ROWS term
form of `L⁺` -/

/-- **(C31) with (rootcycle)** (pathpairs.tex: "After summing over main scales we may thus use
(armsplice) `Σ_{z,h,h'} G^H_h(i,z)G^H_{h'}(i',z)/(1+h+h') ≤ C G^H(i,i')` … By (rootcycle), or the
same cycle completion in `G−P`, this gives a bound `C c_G(v)`"; clocks.md §9 "Thus (C31) costs at
most `C D(v_j)`"): for every exterior `H = restr G T` with `T ⊆ V ∖ {v}` (single pivot:
`T = V ∖ {v}`; changing exterior: `sib_extV_subset`) and distinct neighbours `i, i'` of `v`. -/
theorem sib_splice_cycle {d : ℕ} (H_splice : SibSpliceStmt d) (H_cyc : SibCycleStmt d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) → ∀ (v i i' : V), i ≠ i' → G.Adj v i →
        G.Adj v i' → ∀ T : Finset V, T ⊆ univ.erase v →
          ∑ z, ∑ h ∈ range (Fintype.card V), ∑ h' ∈ range (Fintype.card V),
              Walks.greenLen (restr G T) d h i z * Walks.greenLen (restr G T) d h' i' z /
                ((h : ℝ) + h' + 1) ≤
            C * cycleSum G d v := by
  obtain ⟨Cs, hCs, hs⟩ := H_splice
  obtain ⟨Cc, hCc, hc⟩ := H_cyc.1
  refine ⟨Cs * Cc, mul_nonneg hCs hCc, fun V _ _ G _ hdeg v i i' hii hvi hvi' T hT => ?_⟩
  have hdegT : ∀ x, (restr G T).degree x ≤ d + 1 := fun x =>
    (degree_le_of_le (restr_le G T)).trans (hdeg x)
  have h1 := hs V (restr G T) hdegT i i'
  have h2 : Walks.greenFn (restr G T) d i i' ≤ Walks.greenFn (restr G (univ.erase v)) d i i' :=
    SCGreen.greenFn_mono_graph (sib_restr_mono hT) i i'
  have h3 := hc V G v i i' hii hvi hvi'
  calc _ ≤ Cs * Walks.greenFn (restr G T) d i i' := h1
    _ ≤ Cs * (Cc * cycleSum G d v) := mul_le_mul_of_nonneg_left (h2.trans h3) hCs
    _ = Cs * Cc * cycleSum G d v := by ring

/-- **The main time sum of two good arms** (pathpairs.tex: "With prefix times fixed, enlarge the
main time range to `[0,δ]` after making these estimates. The time integral of `e^{-cs(r+r')}` is at
most `C/(1+r+r')`"), on the clock grid `t_k = gridT ε k` (from `SCClock.riemann_exp`): for main
scales with `r + r' ≥ 1`, `Σ_{k<K} ε e^{-c(r+r')t_k} ≤ ε + 2/(c(1+r+r'))`. The `ε` (the step at time
`0`) is an instance error that vanishes as the grid is refined (`SibRestStmt`'s `η`). -/
theorem sib_time_sum {c ε : ℝ} (hc : 0 < c) (hε0 : 0 < ε) (hε1 : ε < 1) (K : ℕ) {r r' : ℝ}
    (hr : 0 ≤ r) (hr' : 0 ≤ r') (h1 : 1 ≤ r + r') :
    ∑ k ∈ range K, ε * Real.exp (-(c * (r + r') * SCClock.gridT ε k)) ≤
      ε + 2 / (c * (1 + r + r')) := by
  have hcr : 0 < c * (r + r') := mul_pos hc (by linarith)
  have h := SCClock.riemann_exp hcr hε0 hε1 K
  have h2 : 1 / (c * (r + r')) ≤ 2 / (c * (1 + r + r')) := by
    rw [div_le_div_iff₀ hcr (by positivity)]
    nlinarith
  linarith

section goodbad

/-- **Good and bad parts of a matched pair of nonnegative arms**: `(g₁+b₁)(g₂+b₂) ≤ g₁g₂ +
b₁(g₂+b₂) + (g₁+b₁)b₂` (pathpairs.tex: "Two arms passing all tests" for `g₁g₂`; "A failed test" for
the rest, "Use the expected row sum (armbad) on an arm failing a test and the pointwise maximum
(armmax) on the other"). -/
theorem sib_pair_split {g₁ b₁ g₂ b₂ : ℝ} (hg₁ : 0 ≤ g₁) (hb₁ : 0 ≤ b₁) (hg₂ : 0 ≤ g₂)
    (hb₂ : 0 ≤ b₂) :
    (g₁ + b₁) * (g₂ + b₂) ≤ g₁ * g₂ + b₁ * (g₂ + b₂) + (g₁ + b₁) * b₂ := by
  nlinarith [mul_nonneg hb₁ hb₂]

/-- "Use the expected row sum (armbad) on an arm failing a test and the pointwise maximum (armmax)
on the other": `Σ_z f(z)a(z) ≤ (Σ_z f(z)) · max a`. -/
theorem sib_sum_le_rowsum_max {ι : Type*} (s : Finset ι) {f a : ι → ℝ} {M : ℝ}
    (hf : ∀ z ∈ s, 0 ≤ f z) (ha : ∀ z ∈ s, a z ≤ M) :
    ∑ z ∈ s, f z * a z ≤ (∑ z ∈ s, f z) * M := by
  rw [sum_mul]
  exact sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (ha z hz) (hf z hz)

/-- "Sum over the common endpoint `z` after applying Cauchy–Schwarz in the observation law and
(armgood) on each arm": `E Σ_z X(z)Y(z) ≤ Σ_z (E X(z)²)^{1/2} (E Y(z)²)^{1/2}` over a weighted
finite set of records. -/
theorem sib_cs_records {ρ ι : Type*} (R : Finset ρ) (Z : Finset ι) (p : ρ → ℝ)
    (hp : ∀ r ∈ R, 0 ≤ p r) (X Y : ρ → ι → ℝ) :
    ∑ r ∈ R, p r * ∑ z ∈ Z, X r z * Y r z ≤
      ∑ z ∈ Z, √(∑ r ∈ R, p r * X r z ^ 2) * √(∑ r ∈ R, p r * Y r z ^ 2) := by
  have e1 : ∑ r ∈ R, p r * ∑ z ∈ Z, X r z * Y r z =
      ∑ z ∈ Z, ∑ r ∈ R, (√(p r) * X r z) * (√(p r) * Y r z) := by
    simp_rw [mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun z _ => sum_congr rfl fun r hr => ?_
    have hs : √(p r) * √(p r) = p r := Real.mul_self_sqrt (hp r hr)
    calc p r * (X r z * Y r z) = (√(p r) * √(p r)) * (X r z * Y r z) := by rw [hs]
      _ = _ := by ring
  rw [e1]
  refine sum_le_sum fun z _ => ?_
  have e2 : ∀ W : ρ → ι → ℝ, ∑ r ∈ R, (√(p r) * W r z) ^ 2 = ∑ r ∈ R, p r * W r z ^ 2 :=
    fun W => sum_congr rfl fun r hr => by rw [mul_pow, Real.sq_sqrt (hp r hr)]
  refine (Real.sum_mul_le_sqrt_mul_sqrt R _ _).trans (le_of_eq ?_)
  rw [e2 X, e2 Y]

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

theorem armWt_nonneg : ∀ (L : List (DescCfg V × ℕ)), (∀ q ∈ L, ∀ v, 0 ≤ q.1.b v) →
    ∀ ps, 0 ≤ armWt G d L ps
  | [], _, _ => by simp [armWt]
  | q :: L, _, [] => by simp [armWt]
  | q :: L, h, Γ :: ps => by
    simp only [armWt]
    refine mul_nonneg (rd_intW_nonneg d (fun v => ?_) Γ)
      (armWt_nonneg L (fun q' hq' => h q' (List.mem_cons_of_mem q hq')) ps)
    unfold bDisc
    exact mul_nonneg (h q List.mem_cons_self v) (Real.exp_pos _).le

theorem armSumG_nonneg (pass : V → Prop) (R : ℕ) (L : List (DescCfg V × ℕ))
    (hL : ∀ q ∈ L, ∀ v, 0 ≤ q.1.b v) (x z : V) : 0 ≤ armSumG G d pass R L x z := by
  unfold armSumG
  refine List.sum_nonneg fun y hy => ?_
  rw [List.mem_map] at hy
  obtain ⟨ps, -, rfl⟩ := hy
  exact armWt_nonneg G d L hL ps

theorem armSumB_nonneg (pass : V → Prop) (R : ℕ) (L : List (DescCfg V × ℕ))
    (hL : ∀ q ∈ L, ∀ v, 0 ≤ q.1.b v) (x z : V) : 0 ≤ armSumB G d pass R L x z := by
  unfold armSumB
  refine List.sum_nonneg fun y hy => ?_
  rw [List.mem_map] at hy
  obtain ⟨ps, -, rfl⟩ := hy
  exact armWt_nonneg G d L hL ps

/-- **The good/bad split of a matched pair of chain kernels** (all pieces with nonnegative
activities): `Σ_z K₁(i,z)K₂(i',z) ≤ Σ_z F₁^g F₂^g + Σ_z F₁^b K₂ + Σ_z K₁ F₂^b`, the tests of the two
arms taken for their own sources (`pass₁`, `pass₂`: (armtests) for source `i` resp. `i'`). -/
theorem sib_matched_split (pass₁ pass₂ : V → Prop) (R : ℕ) (L₁ L₂ : List (DescCfg V × ℕ))
    (hL₁ : ∀ q ∈ L₁, ∀ v, 0 ≤ q.1.b v) (hL₂ : ∀ q ∈ L₂, ∀ v, 0 ≤ q.1.b v) (i i' : V) :
    ∑ z, rdChainK G d L₁ i z * rdChainK G d L₂ i' z ≤
      ∑ z, armSumG G d pass₁ R L₁ i z * armSumG G d pass₂ R L₂ i' z +
        ∑ z, armSumB G d pass₁ R L₁ i z * rdChainK G d L₂ i' z +
        ∑ z, rdChainK G d L₁ i z * armSumB G d pass₂ R L₂ i' z := by
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  rw [sib_chainK_split G d pass₁ R L₁ i z, sib_chainK_split G d pass₂ R L₂ i' z]
  exact sib_pair_split (armSumG_nonneg G d _ R L₁ hL₁ i z) (armSumB_nonneg G d _ R L₁ hL₁ i z)
    (armSumG_nonneg G d _ R L₂ hL₂ i' z) (armSumB_nonneg G d _ R L₂ hL₂ i' z)

end goodbad

section majrec

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {T : Finset V} {b : V → ℝ} {α δ : ℝ} {d : ℕ} {A M' : ℝ} {j : ℕ}

/-- **`L⁺` per record is CLOCKS-ROWS's matched-chain term sum** (clocks.md §5 "For the rest expand
both prefix series"): for a record of length `≤ j`,
`Σ_z (B̃F₁)(v,z)(B̃F₂)(x,z) = rdnLRec(v,x,r) = C_R² Σ_{σ₁,m₁,σ₂,m₂} (εC_A)^{|σ₁|+|σ₂|} X(σ₁,m₁,σ₂,m₂)`,
the matched entries `X = Σ_z U₁U₂` of a small-source arm (prefix chain `σ₁`, main length `m₁`) and a
long arm, so the per-term bounds of `scclkrowsN_rdn_lls.lean` (`rdn_lls_X_chain`, `rdn_lls_X_row`)
apply to `L⁺` as they stand. (The equality is the last step of `rdn_lls_rec_le`, restated.) -/
theorem sib_majL_rec (r : List (Finset V)) (hr : r.length ≤ j) (v x : V) :
    ∑ z, (sibBt G T b α δ d j r * sibF1 G T b α δ d A M' j r) v z *
        (sibBt G T b α δ d j r * sibF2 G T b α δ d j r) x z =
      rdnLRec G T b α δ d A M' j v x r := by
  have hBt := rdn_lls_Bt_eq (G := G) (T := T) (b := b) (δ := δ) (α := α) (d := d) r hr
  set Bt := sibBt G T b α δ d j r with hBt_def
  set c := (rdM G T b δ j).ε * rdCA d
  set S := rdnLSel (rdnLF δ j α) r.length
  have hexp : ∀ (y : V) (Q : ℕ → V → Prop) [∀ m w, Decidable (Q m w)] (z : V),
      ∑ w, Bt y w * (rdCR d * ∑ m ∈ range (Fintype.card V + 1),
        if Q m w then rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) m w z else 0) =
      rdCR d * ∑ σ ∈ S, ∑ m ∈ range (Fintype.card V + 1), c ^ σ.length *
        ∑ w, rdChainK G d (rdnLCh G T b δ j r σ) y w *
          (if Q m w then rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) m w z else 0) := by
    intro y Q _ z
    have hBy : ∀ w, Bt y w = ∑ σ ∈ S, c ^ σ.length * rdChainK G d (rdnLCh G T b δ j r σ) y w := by
      intro w
      change rdB (rdM G T b δ j) (rdAt G T b α δ d j) r y w = _
      rw [hBt, Matrix.sum_apply]
      rfl
    simp_rw [hBy, sum_mul, mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun m _ => ?_
    refine sum_congr rfl fun w _ => ?_
    ring
  simp only [Matrix.mul_apply, sibF1, sibF2]
  simp_rw [hexp]
  rw [rdn_lls_rearr]
  unfold rdnLRec rdnLX rdnLU1 rdnLU2
  rfl

/-- **`L⁺` as the record-weighted CLOCKS-ROWS term sums.** -/
theorem sibMajL_eq_rec (v x : V) :
    sibMajL G T b α δ d A M' j v x =
      ∑ k ∈ range (j + 1), ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
        ((rdM G T b δ j).ε * rdnLRec G T b α δ d A M' j v x r) := by
  unfold sibMajL
  refine sum_congr rfl fun k hk => sum_congr rfl fun r hr => ?_
  have hlen : r.length = k := SCClock.ClockData.length_of_mem_recs hr
  have hk' : r.length ≤ j := by rw [hlen]; exact Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [sib_majL_rec r hk' v x]

/-- **`S⁺`'s arm as weighted chains** (reuse of `rdn_ss_Arm_eq`): `Q_r = Σ_{(w,c)} w · K_c`, the
prefix chains of the record followed by one short main piece, so `S⁺` is a record-weighted sum of
matched chain pairs (to which `sib_matched_split`, `sib_matched_walk` apply). -/
theorem sibQ_eq_arms (r : List (Finset V)) :
    sibQ G T b α δ d j r = rdn_ss_Mat G d (rdn_ss_Arm G T b α δ d j r) :=
  rdn_ss_Arm_eq r

/-- **`T⁺`'s prefix majorant as weighted chains** (reuse of `rdn_term_Bt_eq_chs`). -/
theorem sibBtT_eq_chs (r : List (Finset V)) :
    sibBtT G T b α δ d j r =
      ((rdn_term_Chs (rdn_term_Slots G T b α δ j r)).map (fun c =>
        (c.map (fun _ => max 1 (lamc d) * (epsJ δ (j + 1) * rdn_term_CA d))).prod •
          rdChainK G d c)).sum :=
  rdn_term_Bt_eq_chs G T b α δ d j _ r

end majrec

/-! ## §1. The target, verbatim -/

/-- **[SIB-MAJ] target** (verbatim copy of `NP.SibMajNodeStmt`, `scclksibN_sib_rest.lean:1187`, with
the names of §0; scratch check `SM.SibMajStmtCopy d ↔ NP.SibMajNodeStmt d` by `Iff.rfl`). -/
def SibMajStmtCopy (d : ℕ) : Prop :=
  ∀ c : ℝ, 0 < c → ∃ α δ J : ℝ, 0 < α ∧ α < 1 / 2 ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < J ∧
    ∀ A M' C11 CJ : ℝ, 0 < A → 0 < M' → 0 ≤ C11 → 0 ≤ CJ →
      (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → (∀ x, 0 ≤ V'fun G d A M' x) ∧ PotLe G d (V'fun G d A M') CJ) →
      ApproxCyc d (fun _V _ _ G _ (_ : Unit) => V'fun G d A M') →
      (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (κ : DescCfg V) (x : V), κ.Valid G d x → ∀ k : ℕ,
          blockInt G d κ x k ≤
            if IsLargeRow G d A M' k x then
              C11 * Real.exp (-(c * min κ.τ 1 * 2 ^ k)) * 2 ^ k * V'r G d A M' k x
            else CJ * Real.exp (-(c * min κ.τ 1 * 2 ^ k)) * ((2 : ℝ) ^ k) ^ (-(2 * J))) →
      SibTwoNorm d (fun _V _ _ G _ T b j i i' => sibMajT G T b α δ d j i i') ∧
      SibTwoNorm d (fun _V _ _ G _ T b j i i' => sibMajS G T b α δ d j i i') ∧
      SibTwoNorm d (fun _V _ _ G _ T b j i i' => sibMajL G T b α δ d A M' j i i')

/-! ## §2. Arm objects

An arm of a majorant at a record `r ∈ recs k` is the chain `armChain σ r m`: the prefix pieces
`rdnLCh r σ` (shape `σ`: increasing steps `< k` with lengths, configuration of the piece at step `i`
= the record after `i` steps, `rdnLKap`) followed by the main piece `(rdKappa r, m)` at step `k`
(clocks.md §7 "Fix `k` ordered prefix pieces … followed by a main piece at `t`"). All three
majorants of §0 are record-weighted sums of matched pairs of such arms (`sibBtT_eq_chs`,
`sibQ_eq_arms`, `sibMajL_eq_rec`; the terminal arm without main piece is `armChain σ r 0`, since the
common endpoint lies in `rdKappa r`). The tests (`armPass`, `armR`) of an arm use its size
`S = armSz σ s = 2 + k + L + 2s` (pathpairs.tex §`armcancel`), `s = dyScale m` the dyadic scale. -/

section armobj

variable {V : Type} [Fintype V] [DecidableEq V]

open Classical in
/-- **The roots of the exterior `restr G T`**: the vertices of `T` with a `G`-neighbour outside `T`
(single pivot `T = V ∖ {v}`: `N(v)`; changing exterior `T = extV P l` in `P.GS`: `exX P l`). -/
def rootsOf (G : SimpleGraph V) (T : Finset V) : Finset V :=
  T.filter (fun x => ∃ y, y ∉ T ∧ G.Adj x y)

/-- **(armtests) for the source `i` at size `S`** on the exterior `H = restr G T` with roots
`rootsOf G T`, `N = S^D` (pathpairs.tex (armtests)). -/
def armPass (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (d : ℕ) (i : V)
    (S D D' : ℕ) : V → Prop :=
  ArmVtxPass G (restr G T) d (rootsOf G T) i S D D'

/-- The dyadic scale `r` of a main length `m`: `r ≤ m < 2r`, and `r = 1` for `m = 0`
(pathpairs.tex §`armcancel`: "a main piece of length `m` in a dyadic block `r ≤ m < 2r`, allowing
instead the zero length block at `r = 1`"). -/
def dyScale (m : ℕ) : ℕ := 2 ^ Nat.log 2 m

/-- The arm size `S = 2 + k + L + 2r` (pathpairs.tex: "`L = Σ_j l_j`, `S = 2+k+L+2r`"). -/
def armSz (σ : List (ℕ × ℕ)) (s : ℕ) : ℕ := 2 + σ.length + (σ.map Prod.snd).sum + 2 * s

/-- A shape of prefix pieces before step `k`: strictly increasing steps, all `< k` (the shapes of
`rdnLSel`). -/
def ShapeOK (k : ℕ) (σ : List (ℕ × ℕ)) : Prop :=
  (∀ q ∈ σ, q.1 < k) ∧ (σ.map Prod.fst).Pairwise (· < ·)

/-- **The arm chain**: the prefix chain of the shape `σ` at the record `r`, then the main piece of
length `m` at the record's own time. -/
def armChain (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (b : V → ℝ) (δ : ℝ) (j : ℕ)
    (σ : List (ℕ × ℕ)) (r : List (Finset V)) (m : ℕ) : List (DescCfg V × ℕ) :=
  rdnLCh G T b δ j r σ ++ [(rdKappa G T b δ j (rdOrd G) r, m)]

/-- The end vertex of arm path data started at `x`. -/
def armEnd : V → List (List (Finset V × V)) → V
  | x, [] => x
  | x, Γ :: ps => armEnd (pieceEnd x Γ) ps

/-- The start vertex of the last (main) piece of arm path data started at `x`. -/
def mainStart (x : V) (ps : List (List (Finset V × V))) : V := armEnd x ps.dropLast

open Classical in
/-- The weight of the arm path data of the chain `L` from `x` to `z` satisfying `P`. -/
def armSumK (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (P : List (List (Finset V × V)) → Prop) (L : List (DescCfg V × ℕ)) (x z : V) : ℝ :=
  (((armPaths L x z).filter (fun ps => P ps)).map (armWt G d L)).sum

/-- **`F^g` of one arm** (clocks.md §7: "Let `F^g(i,z)` … be the weight sum to `z` … as all tests
pass"; "Allow arbitrary restrictions on the block, including its deterministic large or small
test"): arm path data of `armChain σ r m` from `i` to `z` whose main piece starts at a vertex
satisfying `keep` and passing all tests at size `armSz σ (dyScale m)`. -/
def armGoodOne (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (b : V → ℝ) (δ : ℝ)
    (d j C₁ D D' : ℕ) (keep : V → Prop) (σ : List (ℕ × ℕ)) (m : ℕ) (r : List (Finset V))
    (i z : V) : ℝ :=
  armSumK G d (fun ps => keep (mainStart i ps) ∧
      ArmGood G (armPass G T d i (armSz σ (dyScale m)) D D') (armR C₁ (armSz σ (dyScale m))) i ps)
    (armChain G T b δ j σ r m) i z

/-- **`F^b` of one arm**: the same with some test failing. -/
def armBadOne (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (b : V → ℝ) (δ : ℝ)
    (d j C₁ D D' : ℕ) (keep : V → Prop) (σ : List (ℕ × ℕ)) (m : ℕ) (r : List (Finset V))
    (i z : V) : ℝ :=
  armSumK G d (fun ps => keep (mainStart i ps) ∧
      ¬ ArmGood G (armPass G T d i (armSz σ (dyScale m)) D D') (armR C₁ (armSz σ (dyScale m))) i ps)
    (armChain G T b δ j σ r m) i z

open Classical in
/-- **The two costs of (armcost)** for the source `i` at size `S` (pathpairs.tex (armcost):
`Σ_x G^H_{≤S}(i,x) 1{x ∈ 𝒟_i}` and `Σ_x G_{≤S}(i,x) b_{S+R}(x)`; `𝒟_i` the vertices failing
(armtests)). -/
def armCost (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (d C₁ D D' : ℕ) (i : V)
    (S : ℕ) : ℝ :=
  ∑ x, SCGreen.greenLe (restr G T) d S i x * (if armPass G T d i S D D' x then 0 else 1) +
    ∑ x, SCGreen.greenLe G d S i x * bFail G d (S + armR C₁ S) x

/-- `armCost` summed over the children of the current pivot along the bare path (the changing
exterior `T = extV P (barePath P w)`); `0` on bare-dead words. -/
def armCostCur {d : ℕ} (P : DirectedProblem V d) (C₁ D D' S : ℕ) : Fn d := fun _ w =>
  match P.bareRun w with
  | some bs => ∑ i ∈ (extV P (SCGreen.barePath P w)).filter (P.GS.Adj bs.cur),
      armCost P.GS (extV P (SCGreen.barePath P w)) d C₁ D D' i S
  | none => 0

/-- The prefix factor `C^{k+1} ∏_j (1+l_j)^{D₁}` of (armgood)/(armbad). -/
def armFac (C : ℝ) (D₁ : ℕ) (σ : List (ℕ × ℕ)) : ℝ :=
  C ^ (σ.length + 1) * (σ.map (fun q => ((q.2 : ℝ) + 1) ^ D₁)).prod

/-- `Σ_{h ∈ I(s,L)} G^H_h(i,z)`, `I(s,L) = {h : dist(h,[s,2s]) ≤ L+1}` (simple paths have length
`< |V|`). -/
def armGreenI (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (d s L : ℕ) (i z : V) : ℝ :=
  ∑ h ∈ (range (Fintype.card V)).filter (fun h => s ≤ h + (L + 1) ∧ h ≤ 2 * s + (L + 1)),
    Walks.greenLen (restr G T) d h i z

/-- **The good/bad split of one arm is exhaustive**: `F^g + F^b` is the restricted arm sum
(clocks.md §7 "`F = F^g + F^b`"; checked in scratch `DegenCheck.lean`). -/
theorem armGood_add_bad (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (b : V → ℝ)
    (δ : ℝ) (d j C₁ D D' : ℕ) (keep : V → Prop) (σ : List (ℕ × ℕ)) (m : ℕ) (r : List (Finset V))
    (i z : V) :
    armGoodOne G T b δ d j C₁ D D' keep σ m r i z + armBadOne G T b δ d j C₁ D D' keep σ m r i z =
      armSumK G d (fun ps => keep (mainStart i ps)) (armChain G T b δ j σ r m) i z := by
  classical
  unfold armGoodOne armBadOne armSumK
  rw [rdn_lls_list_split (armWt G d _) (fun ps => ArmGood G
      (armPass G T d i (armSz σ (dyScale m)) D D') (armR C₁ (armSz σ (dyScale m))) i ps)
      ((armPaths (armChain G T b δ j σ r m) i z).filter (fun ps => keep (mainStart i ps)))]
  congr 2 <;> rw [List.filter_filter] <;> congr 1 <;>
    exact List.filter_congr (fun ps _ => by
      by_cases h1 : keep (mainStart i ps) <;>
        by_cases h2 : ArmGood G (armPass G T d i (armSz σ (dyScale m)) D D')
          (armR C₁ (armSz σ (dyScale m))) i ps <;> simp [h1, h2])

end armobj

/-! ## §3. The good–good parts of the three majorants

Each is the majorant of §0 written as a record-weighted sum of matched arm pairs (`armChain`) with
both arm kernels replaced by `armGoodOne` (pathpairs.tex: "**Two arms passing all tests.**"). The
rest `Q − Q^{gg}` consists of the pairs with a failed test on at least one arm ("**A failed
test.**", and the last paragraph). -/

section ggparts

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (T : Finset V) (b : V → ℝ) (α δ : ℝ) (d : ℕ) (A M' : ℝ) (j C₁ D D' : ℕ)

/-- **`T^{+,gg}`**: `sibMajT` with `B̃_r = Σ_σ ω^{|σ|} K_{rdnLCh r σ}` (`sibBtT_eq_chs`), arm 1 the
prefix chain then the main piece of length `m`, arm 2 the prefix chain (main length `0`), both
passing all tests. -/
def sibMajTgg (v x : V) : ℝ :=
  ∑ r ∈ (rdM G T b δ j).recs (j + 1), (rdM G T b δ j).recordProb r *
    ((1 + epsJ δ (j + 1) * rdCA d) ^ (2 * (j + 1)) * d *
      ∑ m ∈ range (Fintype.card V + 1),
        ∑ σ₁ ∈ rdnLSel (rdnLF δ j α) (j + 1), ∑ σ₂ ∈ rdnLSel (rdnLF δ j α) (j + 1),
          (max 1 (lamc d) * (epsJ δ (j + 1) * rdn_term_CA d)) ^ σ₁.length *
            (max 1 (lamc d) * (epsJ δ (j + 1) * rdn_term_CA d)) ^ σ₂.length *
            ∑ z, armGoodOne G T b δ d j C₁ D D' (fun _ => True) σ₁ m r v z *
              armGoodOne G T b δ d j C₁ D D' (fun _ => True) σ₂ 0 r x z)

/-- **`S^{+,gg}`**: `sibMajS` with `Q_r = Σ_σ C_R (εC_B)^{|σ|} Σ_{m ≤ cutL} K_{armChain σ r m}`
(`sibQ_eq_arms`, `rdn_ss_Arm`), both arms passing all tests. -/
def sibMajSgg (v x : V) : ℝ :=
  ∑ k ∈ range (j + 1), ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
    ((rdM G T b δ j).ε * (rdn_ss_Lam d * rdn_ss_CR d ^ 2 *
      ∑ σ₁ ∈ rdnLSel (rdnLF δ j α) k, ∑ σ₂ ∈ rdnLSel (rdnLF δ j α) k,
        ((rdM G T b δ j).ε * rdn_ss_CB d) ^ σ₁.length * ((rdM G T b δ j).ε * rdn_ss_CB d) ^ σ₂.length *
          ∑ m₁ ∈ range (cutL α δ (j + 1) k + 1), ∑ m₂ ∈ range (cutL α δ (j + 1) k + 1),
            ∑ z, armGoodOne G T b δ d j C₁ D D' (fun _ => True) σ₁ m₁ r v z *
              armGoodOne G T b δ d j C₁ D D' (fun _ => True) σ₂ m₂ r x z))

/-- **`L^{+,gg}`**: `sibMajL` in the CLOCKS-ROWS term form (`sibMajL_eq_rec`, `rdnLRec`), arm 1 a
long main piece on a small source row, arm 2 a long main piece, both passing all tests. -/
def sibMajLgg (v x : V) : ℝ :=
  ∑ k ∈ range (j + 1), ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
    ((rdM G T b δ j).ε * (rdCR d ^ 2 *
      ∑ σ₁ ∈ rdnLSel (rdnLF δ j α) k, ∑ m₁ ∈ range (Fintype.card V + 1),
        ∑ σ₂ ∈ rdnLSel (rdnLF δ j α) k, ∑ m₂ ∈ range (Fintype.card V + 1),
          ((rdM G T b δ j).ε * rdCA d) ^ σ₁.length * ((rdM G T b δ j).ε * rdCA d) ^ σ₂.length *
            ∑ z, armGoodOne G T b δ d j C₁ D D'
                (fun w => cutL α δ (j + 1) k < m₁ ∧ ¬ IsLargeRow G d A M' (Nat.log 2 m₁) w) σ₁ m₁ r v z *
              armGoodOne G T b δ d j C₁ D D' (fun _ => cutL α δ (j + 1) k < m₂) σ₂ m₂ r x z))

end ggparts

/-! ## §4. Prescribed products on the discrete clocks (clocks.md §6; prescribed.tex)

The experiment is CLOCKS-ROWS's `rdM G T b δ j = presM G T b (epsJ δ (j+1))` (definitionally): the
hard-core law of `G[T]` at activities `b`, every site clocked. A **pivot list** `L` gives pivots
`x n` (`n < N`), the prescribed excluded neighbour `u n` (`none`: no exclusion), segment starts and
exponents `a_n` (`2` in (C17); `1` at the ends of the ray product of Lemma `treesigndrift`). The
observation steps `kt n` are a separate argument. The occupancy of a pivot at the posterior state
`(A, k)` (announced set, step) is `π_n = P_{(H_k − N[A]) − u_n}(σ_{x n} = 1)` at the discounted
activities `actK k = b e^{-t_k}` (`presOcc`, zero at unavailable pivots); the product stopped at the
own times is `presY`. The compensated relative drift (C18) at `(A, k)` is `presDrift … none`, its
`R`-truncation `presDrift … (some R)`. -/

section presc

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The ball of radius `ρ` about `x` is a tree**: every cycle of `H` leaves the ball (i.e. the
subgraph induced on the ball is acyclic). -/
def BallTree (H : SimpleGraph V) (x : V) (ρ : ℕ) : Prop :=
  ∀ (y : V) (c : H.Walk y y), c.IsCycle → ∃ w ∈ c.support, (ρ : ℕ∞) < H.edist x w

/-- Pivot list data (prescribed.tex §`prescribedstatement`; §`localdrift` "we also allow powers
`a_v ∈ {1,2}` … and no exclusion at a segment start"). -/
structure PresList (V : Type) where
  N : ℕ
  x : ℕ → V
  u : ℕ → Option V
  start : ℕ → Bool
  ex : ℕ → ℕ

/-- The clock experiment on `G[T]` at activities `b` with step `ε` (`rdM G T b δ j` is
`presM G T b (epsJ δ (j+1))`). -/
def presM (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (b : V → ℝ) (ε : ℝ) :
    SCClock.ClockData V where
  G := G
  decAdj := inferInstance
  S := T
  B := T
  a := rdA T b
  ε := ε

/-- The number `g` of segments. -/
def segCount (L : PresList V) : ℕ := ((range L.N).filter (fun n => L.start n = true)).card

/-- `R_0 = ⌈200 log_d(2S)⌉`, rounded up to `200(⌊log_d(2S)⌋+1)` (prescribed.tex). -/
def presR0 (d S : ℕ) : ℕ := 200 * (Nat.log d (2 * S) + 1)

/-- The cavity graph `K_n = H_k − N[A] − u_n` of pivot `n` at the announced set `A`. -/
def presK (M : SCClock.ClockData V) (L : PresList V) (n : ℕ) (A : Finset V) : Finset V :=
  match L.u n with
  | some y => (M.avail A).erase y
  | none => M.avail A

/-- **`π_n`** at the posterior state `(A, k)`: the occupancy of `x n` in `K_n` at activities
`actK k` (zero if `x n ∉ K_n`). -/
def presOcc (M : SCClock.ClockData V) (L : PresList V) (n : ℕ) (A : Finset V) (k : ℕ) : ℝ :=
  SCGen.occf M.G (M.actK k) (presK M L n A) (L.x n)

/-- The record after `q` steps (records are newest first). -/
def recPre (r : List (Finset V)) (q : ℕ) : List (Finset V) := r.drop (r.length - q)

/-- **The product stopped at the own times**: `∏_n (d π_n(t_{kt n}))^{a_n}` at the record `r`
(prescribed.tex: "`Y_s = ∏_v (d π_v(min(s,t_v)))²`"). -/
def presY (d : ℕ) (M : SCClock.ClockData V) (L : PresList V) (kt : ℕ → ℕ)
    (r : List (Finset V)) : ℝ :=
  ∏ n ∈ range L.N, ((d : ℝ) * presOcc M L n (SCClock.annSet (recPre r (min r.length (kt n))))
    (min r.length (kt n))) ^ L.ex n

variable (d : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (b : V → ℝ)

/-- Hypotheses 1 (tree balls) and 2 (separation) of the prescribed estimate, with `N ≤ S` and
distinct pivots in `T` (prescribed.tex: "The balls in `H` of radius `8R_0` around the listed sites
are trees"; "`dist_H(x_i,x_j) ≥ min(|i−j|, 8R_0)`"). -/
def PrescGeom (S : ℕ) (L : PresList V) : Prop :=
  2 ≤ S ∧ L.N ≤ S ∧ (∀ n < L.N, L.x n ∈ T) ∧
    (∀ n₁ < L.N, ∀ n₂ < L.N, L.x n₁ = L.x n₂ → n₁ = n₂) ∧
    (∀ n < L.N, BallTree (restr G T) (L.x n) (8 * presR0 d S)) ∧
    ∀ n₁ < L.N, ∀ n₂ < L.N,
      ((min (n₁ - n₂ + (n₂ - n₁)) (8 * presR0 d S) : ℕ) : ℕ∞) ≤ (restr G T).edist (L.x n₁) (L.x n₂)

/-- The segment structure (prescribed.tex: "Divide the list into `g` consecutive segments, with
successive sites adjacent inside a segment. For each site `v` specify a neighbor `u_v` equal to its
predecessor except at the starts of segments"), exponents `2`. -/
def PrescSeg (L : PresList V) : Prop :=
  (0 < L.N → L.start 0 = true) ∧
    ∀ n < L.N, L.ex n = 2 ∧
      (L.start n = false → 1 ≤ n ∧ L.u n = some (L.x (n - 1)) ∧ (restr G T).Adj (L.x (n - 1)) (L.x n)) ∧
      (L.start n = true → ∃ y, L.u n = some y ∧ (restr G T).Adj y (L.x n))

/-- Observation steps constant on segments. -/
def KtSeg (L : PresList V) (kt : ℕ → ℕ) : Prop :=
  ∀ n < L.N, L.start n = false → kt n = kt (n - 1)

/-- The exceptional set (prescribed.tex: "Throughout their union every vertex has degree `d+1` and
activity `λ` except on a set `F` of bounded size disjoint from the list"). -/
def PrescDefect (S f₀ : ℕ) (L : PresList V) (F : Finset V) : Prop :=
  F.card ≤ f₀ ∧ (∀ n < L.N, L.x n ∉ F) ∧
    ∀ n < L.N, ∀ y, (restr G T).edist (L.x n) y ≤ ((8 * presR0 d S : ℕ) : ℕ∞) → y ∉ F →
      (restr G T).degree y = d + 1 ∧ b y = lamc d

/-- `π_n(0)`: the occupancy of `x n` in `G[T] − u_n` at activities `b`. -/
def presOcc0 (L : PresList V) (n : ℕ) : ℝ :=
  SCGen.occf G b (match L.u n with | some y => T.erase y | none => T) (L.x n)

/-- Hypothesis 3 (prescribed.tex (initneutral)): `Σ_v |π_v(0) − 1/d| ≤ C_0`. -/
def PrescNeutral (C₀ : ℝ) (L : PresList V) : Prop :=
  ∑ n ∈ range L.N, |presOcc0 G T b L n - 1 / (d : ℝ)| ≤ C₀

/-- **All hypotheses of Proposition `prescribed`** (with `|F| ≤ f₀`, neutrality constant `C₀`). -/
def PrescHyp (S f₀ : ℕ) (C₀ : ℝ) (L : PresList V) (F : Finset V) : Prop :=
  PrescGeom d G T S L ∧ PrescSeg G T L ∧ PrescDefect d G T b S f₀ L F ∧ PrescNeutral d G T b C₀ L

end presc

section drift

variable {V : Type} [Fintype V] [DecidableEq V] (M : SCClock.ClockData V) (L : PresList V)
  (kt : ℕ → ℕ)

/-- The active pivots at step `k` (`k < t_v`). -/
def presAct (k : ℕ) : Finset ℕ := (range L.N).filter (fun n => k < kt n)

/-- `p_s(z)`: the available occupancy at `(A, k)` (zero off the available set). -/
def presP (A : Finset V) (k : ℕ) (z : V) : ℝ := SCGen.occf M.G (M.actK k) (M.avail A) z

/-- `p_z^v`: the occupancy of `z` in the cavity graph `K_n`. -/
def presPv (n : ℕ) (A : Finset V) (k : ℕ) (z : V) : ℝ :=
  SCGen.occf M.G (M.actK k) (presK M L n A) z

/-- **`U_v(z) = Cov_{K_v}(σ_v,σ_z)/(π_v p_z^v)`** on `K_v`, zero outside. -/
def presU (n : ℕ) (A : Finset V) (k : ℕ) (z : V) : ℝ :=
  if z ∈ presK M L n A then
    SCGen.covf M.G (M.actK k) (presK M L n A) (L.x n) z / (presOcc M L n A k * presPv M L n A k z)
  else 0

open Classical in
/-- `U_v(z)`, truncated to `dist_H(v,z) ≤ R` when `R = some R` (prescribed.tex: "`𝓛_s^{(R)}` …
with `U_v(z)` set to zero at distances greater than `R`"); `H = restr M.G M.S`. -/
def presUR (R : Option ℕ) (n : ℕ) (A : Finset V) (k : ℕ) (z : V) : ℝ :=
  match R with
  | none => presU M L n A k z
  | some R => if (restr M.G M.S).edist (L.x n) z ≤ (R : ℕ∞) then presU M L n A k z else 0

open Classical in
/-- **`J_z`**: `0` within distance one of an active pivot (killing, unchanged by truncation),
`∏_v (1 + U_v(z))^{a_v}` otherwise. -/
def presJ (R : Option ℕ) (A : Finset V) (k : ℕ) (z : V) : ℝ :=
  if ∃ n ∈ presAct L kt k, (restr M.G M.S).edist (L.x n) z ≤ 1 then 0
  else ∏ n ∈ presAct L kt k, (1 + presUR M L R n A k z) ^ L.ex n

/-- The contribution of the site `z` to (localdrift):
`p(z)(J_z − 1 − Σ_v a_v U_v(z)) + Σ_v a_v (p(z) − p_z^v) U_v(z)`. -/
def presTerm (R : Option ℕ) (A : Finset V) (k : ℕ) (z : V) : ℝ :=
  presP M A k z * (presJ M L kt R A k z - 1 -
      ∑ n ∈ presAct L kt k, (L.ex n : ℝ) * presUR M L R n A k z) +
    ∑ n ∈ presAct L kt k, (L.ex n : ℝ) * (presP M A k z - presPv M L n A k z) * presUR M L R n A k z

/-- **The compensated relative drift (C18)/(localdrift)** at `(A, k)`. -/
def presDrift (R : Option ℕ) (A : Finset V) (k : ℕ) : ℝ := ∑ z, presTerm M L kt R A k z

/-- `n` is the nearest active pivot of `z`, within distance `R`, ties broken by list order
(prescribed.tex §`treesigndrift`: "Assign each site contributing to `𝓛_s^{(R)}` to its nearest
active site, breaking ties by list order"). -/
def presNearest (R k : ℕ) (z : V) (n : ℕ) : Prop :=
  n ∈ presAct L kt k ∧ (restr M.G M.S).edist (L.x n) z ≤ (R : ℕ∞) ∧
    ∀ n' ∈ presAct L kt k, (restr M.G M.S).edist (L.x n) z < (restr M.G M.S).edist (L.x n') z ∨
      ((restr M.G M.S).edist (L.x n) z = (restr M.G M.S).edist (L.x n') z ∧ n ≤ n')

open Classical in
/-- **The assigned truncated sum** of the active pivot `n`. -/
def presAssigned (R : ℕ) (A : Finset V) (k n : ℕ) : ℝ :=
  ∑ z, if presNearest M L kt R k z n then presTerm M L kt (some R) A k z else 0

/-- **A bulk pivot** (prescribed.tex proof of Proposition `prescribed`, the three conditions:
"more than `2R+2` places from both ends of its segment", "its ball in `H` of radius `D` misses `F`",
"there has been no announcement within distance `D+1` of it"), written locally: the window
`|n' − n| ≤ 2R+2` lies in one active segment with exponents `2`, consecutive adjacent distinct
pivots with the preceding pivot excluded; active pivots outside the window are at distance
`> 2R+2`; the `H`-ball of radius `D` is a tree with every vertex of degree `d+1` and activity
`λ_c`; no announced site within distance `D+1`. -/
def IsBulk (d R D : ℕ) (A : Finset V) (k n : ℕ) : Prop :=
  n ∈ presAct L kt k ∧ L.x n ∈ M.avail A ∧ 2 * R + 2 ≤ n ∧ n + 2 * R + 2 < L.N ∧
    (∀ n', n ≤ n' + (2 * R + 2) → n' ≤ n + (2 * R + 2) → kt n' = kt n ∧ L.ex n' = 2) ∧
    (∀ n', n < n' + (2 * R + 2) → n' ≤ n + (2 * R + 2) →
      L.start n' = false ∧ L.u n' = some (L.x (n' - 1)) ∧
        (restr M.G M.S).Adj (L.x (n' - 1)) (L.x n')) ∧
    (∀ n₁ n₂, n ≤ n₁ + (2 * R + 2) → n₁ ≤ n + (2 * R + 2) → n ≤ n₂ + (2 * R + 2) →
      n₂ ≤ n + (2 * R + 2) → L.x n₁ = L.x n₂ → n₁ = n₂) ∧
    (∀ n' ∈ presAct L kt k, (n' + (2 * R + 2) < n ∨ n + (2 * R + 2) < n') →
      ((2 * R + 2 : ℕ) : ℕ∞) < (restr M.G M.S).edist (L.x n) (L.x n')) ∧
    BallTree (restr M.G M.S) (L.x n) D ∧
    (∀ y, (restr M.G M.S).edist (L.x n) y ≤ (D : ℕ∞) →
      (restr M.G M.S).degree y = d + 1 ∧ M.a y = lamc d) ∧
    ∀ y ∈ A, ((D + 1 : ℕ) : ℕ∞) < (restr M.G M.S).edist (L.x n) y

end drift

/-! ## §4b. Retained intervals of an arm (pathpairs.tex §`armcancel`, "Which intervals remain")

The reduced path is computed with a **tag** on every vertex: the index of the piece that appended
it (`0` for the start vertex, `q+1` for piece `q`, the main piece of `armChain σ r m` being
`σ.length + 1`). `armRedT_fst`: forgetting the tags gives `redPath`. For a tagged reduced path `ρT`
(reversed, end first, as `redPath`) the **retained interior sites** are the vertices whose
successor along the forward path carries the same tag, `i` omitted (pathpairs.tex: "For every
interior site of a retained interval …"; Lemma `armneutral` "Omit `i` if present"). They form the
pivot list `retList` (segments = runs, predecessor = previous vertex of the path), observed at the
step `retKt` of their piece; `retMain` is the number `m₁` of main edges retained. -/

section retained

variable {V : Type} [DecidableEq V]

/-- One reading step of the tagged reduced path (`redStep` comparing vertices only). -/
def redStepT : List (V × ℕ) → V × ℕ → List (V × ℕ)
  | x :: u :: rest, y => if y.1 = u.1 then u :: rest else y :: x :: u :: rest
  | l, y => y :: l

theorem redStepT_fst : ∀ (l : List (V × ℕ)) (y : V × ℕ),
    (redStepT l y).map Prod.fst = redStep (l.map Prod.fst) y.1
  | [], _ => rfl
  | [_], _ => rfl
  | x :: u :: rest, y => by
    simp only [redStepT, redStep, List.map_cons]
    split_ifs <;> simp

theorem foldl_redStepT_fst : ∀ (q l : List (V × ℕ)),
    (q.foldl redStepT l).map Prod.fst = (q.map Prod.fst).foldl redStep (l.map Prod.fst)
  | [], _ => rfl
  | y :: q, l => by
    simp only [List.foldl_cons, List.map_cons]
    rw [foldl_redStepT_fst q, redStepT_fst]

/-- The tagged vertex sequence of arm path data after its start (piece `q` gets tag `q+1`). -/
def armTagSeq : ℕ → List (List (Finset V × V)) → List (V × ℕ)
  | _, [] => []
  | q, Γ :: ps => Γ.map (fun e => (e.2, q + 1)) ++ armTagSeq (q + 1) ps

theorem armTagSeq_fst : ∀ (q : ℕ) (ps : List (List (Finset V × V))),
    (armTagSeq q ps).map Prod.fst = ps.flatMap (fun Γ => Γ.map Prod.snd)
  | _, [] => rfl
  | q, Γ :: ps => by
    simp only [armTagSeq, List.map_append, List.map_map, List.flatMap_cons, armTagSeq_fst (q + 1) ps]
    rfl

/-- **The tagged reduced path** of arm path data started at `x` (reversed, end first). -/
def armRedT (x : V) (ps : List (List (Finset V × V))) : List (V × ℕ) :=
  (armTagSeq 0 ps).foldl redStepT [(x, 0)]

/-- Forgetting the tags gives the reduced path of the vertex sequence. -/
theorem armRedT_fst (x : V) (ps : List (List (Finset V × V))) :
    (armRedT x ps).map Prod.fst = redPath (armVerts x ps) := by
  simp only [armRedT, armVerts, redPath, foldl_redStepT_fst, armTagSeq_fst]
  rfl

/-- The positions (along the forward path `ρT.reverse`) of the retained interior sites: the
successor has the same tag, and the vertex is not `i`. -/
def retPos (i : V) (ρT : List (V × ℕ)) : List ℕ :=
  (List.range ρT.length).filter (fun p => decide (p + 1 < ρT.length ∧
    (ρT.reverse.getD p (i, 0)).2 = (ρT.reverse.getD (p + 1) (i, 0)).2 ∧
      (ρT.reverse.getD p (i, 0)).1 ≠ i))

/-- **The retained pivot list** with exponents `e`: the retained interior sites in path order,
predecessor = the previous vertex of the path, a new segment wherever the previous position is not
a pivot. -/
def retList (e : ℕ) (i : V) (ρT : List (V × ℕ)) : PresList V where
  N := (retPos i ρT).length
  x n := (ρT.reverse.getD ((retPos i ρT).getD n 0) (i, 0)).1
  u n := some (ρT.reverse.getD ((retPos i ρT).getD n 0 - 1) (i, 0)).1
  start n := decide (n = 0 ∨ (retPos i ρT).getD (n - 1) 0 + 1 ≠ (retPos i ρT).getD n 0)
  ex _ := e

/-- The observation step of a retained pivot: the step `σ_q.1` of its prefix piece `q`, or `k`
for the main piece. -/
def retKt (σ : List (ℕ × ℕ)) (k : ℕ) (i : V) (ρT : List (V × ℕ)) : ℕ → ℕ := fun n =>
  if 1 ≤ (ρT.reverse.getD ((retPos i ρT).getD n 0) (i, 0)).2 ∧
      (ρT.reverse.getD ((retPos i ρT).getD n 0) (i, 0)).2 ≤ σ.length then
    (σ.getD ((ρT.reverse.getD ((retPos i ρT).getD n 0) (i, 0)).2 - 1) (0, 0)).1
  else k

/-- `m₁`: the number of retained main edges (vertices tagged by the main piece). -/
def retMain (σ : List (ℕ × ℕ)) (ρT : List (V × ℕ)) : ℕ :=
  (ρT.filter (fun e => decide (e.2 = σ.length + 1))).length

/-- The vertex bound of an arm with shape `σ` and main length `m`: `2 + k + L + m`. -/
def armLen (σ : List (ℕ × ℕ)) (m : ℕ) : ℕ := 2 + σ.length + (σ.map Prod.snd).sum + m

/-- **The shape hypotheses of a tagged reduced path** (what the reduced path of arm path data
passing all tests at size `S` satisfies): it starts at `x` with tag `0`, the other tags lie in
`[1, σ.length+1]` and increase along the path, and the path is regular (tests for the source `i`
at size `S`), a walk in `H = G[T]` with at most `S` vertices. -/
def RetOK {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) (d : ℕ) (i : V) (S D D' C₁ : ℕ) (σ : List (ℕ × ℕ)) (x : V)
    (ρT : List (V × ℕ)) : Prop :=
  ρT.getLast? = some (x, 0) ∧ (∀ e ∈ ρT.dropLast, 1 ≤ e.2 ∧ e.2 ≤ σ.length + 1) ∧
    (ρT.map Prod.snd).Pairwise (· ≥ ·) ∧
    ArmRegular G (armPass G T d i S D D') (armR C₁ S) (ρT.map Prod.fst) ∧
    (ρT.map Prod.fst).IsChain (restr G T).Adj ∧ (ρT.map Prod.fst).length ≤ S ∧
    ∀ y ∈ ρT.map Prod.fst, y ∈ T

end retained

/-! ## §5. Statement propositions of the SIB-MAJ nodes

Order of constants everywhere (pathpairs.tex: "Fix `A` …, and choose large constants `C_1,D,D'` in
this order"; "We choose `δ ≤ s_0` …, then `α` small and the power `J` for classifying rows large"):
fixed exponents and rates first, then the test constants `C₁, D, D'` (each "every larger value
works"), then the time horizon `δ ≤ s₀`, then `α ≤ α₀`, then `J ≥ J₀`, then the outputs of `c11`,
then the graph. Discrete clocks: the grid refinement `j ≥ j₀` (instance-dependent) comes after the
graph, as in `SibTwoNorm`. -/

section stmts

/-! ### PRESCRIBED-DISC -/

/-- **[PRESC] (C17), discrete** (prescribed.tex Proposition `prescribed`; clocks.md (C17)): for every
`C₀`, `f₀` there are `s₀, c, C` such that on every graph of maximum degree `≤ d+1` with activities in
`(0, λ_c]` on `T`, for all grids fine enough (`ε ≤ ε₀`, depending on the graph only), every pivot
list satisfying the hypotheses and every choice of observation steps constant on segments with
times `≤ s₀`: `E ∏_v (d π_v(t_v))² ≤ C^{g+1} e^{−c Σ_v t_v}`. -/
def PrescStmt (d : ℕ) : Prop :=
  ∀ (C₀ : ℝ) (f₀ : ℕ), ∃ s₀ c C : ℝ, 0 < s₀ ∧ 0 < c ∧ 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (T : Finset V) (b : V → ℝ), (∀ x ∈ T, 0 < b x ∧ b x ≤ lamc d) →
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (S : ℕ) (L : PresList V) (F : Finset V), PrescHyp d G T b S f₀ C₀ L F →
          ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ (kt : ℕ → ℕ) (K : ℕ), KtSeg L kt →
            (∀ n < L.N, kt n ≤ K ∧ SCClock.gridT ε (kt n) ≤ s₀) →
            ∑ r ∈ (presM G T b ε).recs K, (presM G T b ε).recordProb r * presY d (presM G T b ε) L kt r ≤
              C ^ (segCount L + 1) * Real.exp (-(c * ∑ n ∈ range L.N, SCClock.gridT ε (kt n)))

/-- **[PRESC-EXP] The discrete generator** (clocks.md §6.1 (C18); prescribed.tex §`localdrift`: "If
an announcement at `z` preserves the product, it multiplies `π_v` by `1+U_v(z)` … Between jumps the
relative derivative of `π_v` is `−Σ_z p_z^v U_v(z)`"): one step of the experiment changes the stopped
product by the factor `1 + ε 𝓛 + O(ε²)`, the `O(ε²)` uniform over steps with `t_k ≤ 1`, records and
observation steps (instance constant `K₀`). The excluded neighbour `u_n` must be a neighbour of the
pivot ("An announcement at the excluded neighbor itself would kill the product"), and every
exponent `≥ 1` (so that the killing rule of `J_z` is exact). -/
def PrescDriftExpStmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) (b : V → ℝ), (∀ x ∈ T, 0 < b x) → ∀ L : PresList V,
      (∀ n < L.N, L.x n ∈ T ∧ 1 ≤ L.ex n ∧ ∀ y, L.u n = some y → G.Adj y (L.x n)) →
      ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ (kt : ℕ → ℕ) (k : ℕ),
        SCClock.gridT ε k ≤ 1 → ∀ r ∈ (presM G T b ε).recs k, (presM G T b ε).recordProb r ≠ 0 →
          |∑ N ∈ T.powerset, (presM G T b ε).transProb (SCClock.annSet r) k N *
                presY d (presM G T b ε) L kt (N :: r) -
              presY d (presM G T b ε) L kt r *
                (1 + ε * presDrift (presM G T b ε) L kt none (SCClock.annSet r) k)| ≤
            ε ^ 2 * K₀ * presY d (presM G T b ε) L kt r

/-- The common hypotheses of the local drift bounds at a posterior state: geometry, critical
activity at the listed sites (prescribed.tex hypothesis 1, "activity `λ`"; used in Lemma
`truncdrift`: "`π_v(s)` bounded below by a fixed positive constant"), an independent announced set,
`t_k ≤ 1`, every active pivot still in its cavity graph. (Review round 1: the activity clause was
missing, and `PrescUBoundsStmt` was refutable at `b(x_n) → 0`.) -/
def PrescState (d : ℕ) {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (T : Finset V) (b : V → ℝ) (S : ℕ) (L : PresList V) (ε : ℝ)
    (kt : ℕ → ℕ) (A : Finset V) (k : ℕ) : Prop :=
  PrescGeom d G T S L ∧ (∀ n < L.N, b (L.x n) = lamc d) ∧ 0 < ε ∧ ε < 1 ∧
    SCClock.gridT ε k ≤ 1 ∧ A ∈ indepSets G T ∧
    ∀ n ∈ presAct L kt k, L.x n ∈ presK (presM G T b ε) L n A

/-- **The tree case** (prescribed.tex Lemma `treesigndrift`: "there is at most one simple path
between any two vertices. The count of listed sites within `h` of any vertex is at most `2h+1` for
all `h`"): `H = G[T]` has no cycle and the list is separated at all scales. -/
def PrescTreeCase {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (T : Finset V)
    (L : PresList V) : Prop :=
  (∀ (y : V) (c : (restr G T).Walk y y), ¬ c.IsCycle) ∧
    ∀ n₁ < L.N, ∀ n₂ < L.N, ((n₁ - n₂ + (n₂ - n₁) : ℕ) : ℕ∞) ≤ (restr G T).edist (L.x n₁) (L.x n₂)

/-- **[PRESC-U-ROW] (C19) and the uniform bounds** (clocks.md §6.1; prescribed.tex Lemma
`truncdrift`, (uvrow), "`sup_z A_z ≤ C` even at time zero", "For `s<S^{-6}` we have `‖A‖_2 ≤ Cm`"):
`‖U_v‖₂² + ‖p − p^v‖₂² ≤ C`, `sup_z A_z ≤ C`, `‖A‖₂² ≤ C m²`, uniformly for `t_k ≤ 1`.
`A_z = Σ_v |U_v(z)|`, `m` active pivots. -/
def PrescURowStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (T : Finset V) (b : V → ℝ), (∀ x ∈ T, 0 < b x ∧ b x ≤ lamc d) →
      ∀ (S : ℕ) (L : PresList V) (ε : ℝ) (kt : ℕ → ℕ) (A : Finset V) (k : ℕ),
        PrescState d G T b S L ε kt A k →
        (∀ n ∈ presAct L kt k,
          ∑ z, presU (presM G T b ε) L n A k z ^ 2 ≤ C ∧
          ∑ z, (presP (presM G T b ε) A k z - presPv (presM G T b ε) L n A k z) ^ 2 ≤ C) ∧
        (∀ z, ∑ n ∈ presAct L kt k, |presU (presM G T b ε) L n A k z| ≤ C) ∧
        ∑ z, (∑ n ∈ presAct L kt k, |presU (presM G T b ε) L n A k z|) ^ 2 ≤
          C * ((presAct L kt k).card : ℝ) ^ 2

/-- **[PRESC-U-TAIL] (C20)–(C21) and the tree tails** (clocks.md §6.1; prescribed.tex (uvtails):
"When `s ≥ S^{-6}`, `‖A‖_2 ≤ C√m`, `‖T‖_2 ≤ C√m(e^{-cR}+S^{-10})` … This proof applies to any
subset of the active sites, in particular to just one"; Lemma `treesigndrift`: "use the proof of
Lemma `truncdrift` with the short-path bounds at all lengths"): for `s ≥ S^{-6}` and
`1 ≤ R < R_0`, `‖A‖₂² ≤ C m` and the tails beyond distance `R` have
`‖T‖₂² ≤ C m (e^{-cR}+S^{-10})²`, the same with one pivot; in the tree case at time zero with
nothing announced, for every `R ≥ 1`, `‖T‖₂² ≤ C m e^{-2cR}` and the same with one pivot. -/
def PrescUTailStmt (d : ℕ) : Prop :=
  ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (T : Finset V) (b : V → ℝ), (∀ x ∈ T, 0 < b x ∧ b x ≤ lamc d) →
      ∀ (S : ℕ) (L : PresList V) (ε : ℝ) (kt : ℕ → ℕ) (A : Finset V) (k : ℕ),
        PrescState d G T b S L ε kt A k →
        (((S : ℝ) ^ 6)⁻¹ ≤ SCClock.gridT ε k →
          ∑ z, (∑ n ∈ presAct L kt k, |presU (presM G T b ε) L n A k z|) ^ 2 ≤
            C * ((presAct L kt k).card : ℝ)) ∧
        (((S : ℝ) ^ 6)⁻¹ ≤ SCClock.gridT ε k → ∀ R : ℕ, 1 ≤ R → R < presR0 d S →
          ∑ z, (∑ n ∈ presAct L kt k,
              if (R : ℕ∞) < (restr G T).edist (L.x n) z then |presU (presM G T b ε) L n A k z| else 0) ^ 2 ≤
            C * ((presAct L kt k).card : ℝ) * (Real.exp (-(c * R)) + ((S : ℝ) ^ 10)⁻¹) ^ 2 ∧
          ∀ n ∈ presAct L kt k, ∑ z,
              (if (R : ℕ∞) < (restr G T).edist (L.x n) z then presU (presM G T b ε) L n A k z else 0) ^ 2 ≤
            C * (Real.exp (-(c * R)) + ((S : ℝ) ^ 10)⁻¹) ^ 2) ∧
        (PrescTreeCase G T L → k = 0 → A = ∅ → ∀ R : ℕ, 1 ≤ R →
          ∑ z, (∑ n ∈ presAct L kt k,
              if (R : ℕ∞) < (restr G T).edist (L.x n) z then |presU (presM G T b ε) L n A k z| else 0) ^ 2 ≤
            C * ((presAct L kt k).card : ℝ) * Real.exp (-(c * R)) ^ 2 ∧
          ∀ n ∈ presAct L kt k, ∑ z,
              (if (R : ℕ∞) < (restr G T).edist (L.x n) z then presU (presM G T b ε) L n A k z else 0) ^ 2 ≤
            C * Real.exp (-(c * R)) ^ 2)

/-- **[PRESC-U] (C19)–(C21)**: the two halves (the input of PRESC-TRUNC). -/
def PrescUBoundsStmt (d : ℕ) : Prop := PrescURowStmt d ∧ PrescUTailStmt d

/-- **[PRESC-TRUNC] (C22) and the uniform bounds** (prescribed.tex Lemma `truncdrift`: "`J_z ≤ C`
and `|𝓛_s| ≤ C(m²+m)`. … If `1 ≤ R < R_0` and `s ≥ S^{-6}`, then
`|𝓛_s − 𝓛_s^{(R)}| ≤ Cm(e^{-cR}+S^{-10})`"; §`treesigndrift`: "Each assigned sum is bounded by a
constant depending on `d,R`"; "At time zero in this tree, truncating at `R` costs at most
`C n e^{-cR}`"), for exponents `a_v ∈ {1,2}` (§`localdrift`: "we also allow powers `a_v ∈ {1,2}`"). -/
def PrescTruncStmt (d : ℕ) : Prop :=
  ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (T : Finset V) (b : V → ℝ), (∀ x ∈ T, 0 < b x ∧ b x ≤ lamc d) →
      ∀ (S : ℕ) (L : PresList V) (ε : ℝ) (kt : ℕ → ℕ) (A : Finset V) (k : ℕ),
        PrescState d G T b S L ε kt A k → (∀ n < L.N, 1 ≤ L.ex n ∧ L.ex n ≤ 2) →
        (∀ z, presJ (presM G T b ε) L kt none A k z ≤ C) ∧
        |presDrift (presM G T b ε) L kt none A k| ≤
          C * (((presAct L kt k).card : ℝ) ^ 2 + (presAct L kt k).card) ∧
        (((S : ℝ) ^ 6)⁻¹ ≤ SCClock.gridT ε k → ∀ R : ℕ, 1 ≤ R → R < presR0 d S →
          |presDrift (presM G T b ε) L kt none A k - presDrift (presM G T b ε) L kt (some R) A k| ≤
            C * (presAct L kt k).card * (Real.exp (-(c * R)) + ((S : ℝ) ^ 10)⁻¹)) ∧
        (PrescTreeCase G T L → k = 0 → A = ∅ → ∀ R : ℕ, 1 ≤ R →
          |presDrift (presM G T b ε) L kt none A k - presDrift (presM G T b ε) L kt (some R) A k| ≤
            C * (presAct L kt k).card * Real.exp (-(c * R)))) ∧
    ∀ R : ℕ, 1 ≤ R → ∃ CR : ℝ, 0 ≤ CR ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (T : Finset V) (b : V → ℝ), (∀ x ∈ T, 0 < b x ∧ b x ≤ lamc d) →
        ∀ (S : ℕ) (L : PresList V) (ε : ℝ) (kt : ℕ → ℕ) (A : Finset V) (k : ℕ),
          PrescState d G T b S L ε kt A k → (∀ n < L.N, 1 ≤ L.ex n ∧ L.ex n ≤ 2) → R < presR0 d S →
          ∀ n ∈ presAct L kt k, |presAssigned (presM G T b ε) L kt R A k n| ≤ CR

/-- **`b_R` characterizes the bulk**: every bulk pivot of every instance (radius `D`, times
`≤ s₀`) has assigned truncated sum within `η` of `bR` (prescribed.tex proof of Proposition
`prescribed`: "the assigned truncated sum at an active site differs from `b_R` by at most `c_*/8`
when …"). -/
def BulkValue (d R : ℕ) (bR : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ (D : ℕ) (s₀ : ℝ), 0 < s₀ ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (T : Finset V) (b : V → ℝ), (∀ x ∈ T, 0 < b x ∧ b x ≤ lamc d) →
      ∀ (L : PresList V) (kt : ℕ → ℕ) (ε : ℝ), 0 < ε → ε < 1 → ∀ (A : Finset V) (k n : ℕ),
        A ∈ indepSets G T → SCClock.gridT ε k ≤ s₀ →
        IsBulk (presM G T b ε) L kt d R D A k n →
        |presAssigned (presM G T b ε) L kt R A k n - bR| ≤ η

/-- **[PRESC-BULK] Local comparison** (prescribed.tex proof of Proposition `prescribed`: "At `s=0`
the conditional probabilities in any fixed inner ball are uniformly close to the regular tree values
when `D` is large, for arbitrary feasible boundary spins … After choosing `D`, use continuity …
to choose `s_0`"): for every `R ≥ 1` the bulk value `b_R` exists. -/
def PrescBulkStmt (d : ℕ) : Prop := ∀ R : ℕ, 1 ≤ R → ∃ bR : ℝ, BulkValue d R bR

/-- **[PRESC-SIGN] (C23)** (prescribed.tex Lemma `treesigndrift`: "For some `c_*>0` depending only
on `d` and all sufficiently large fixed `R`, `b_R ≤ −c_*`"): every bulk value is `≤ −c_*`. -/
def PrescTreeSignStmt (d : ℕ) : Prop :=
  ∃ cs : ℝ, 0 < cs ∧ ∃ R₁ : ℕ, ∀ R : ℕ, R₁ ≤ R → ∀ bR : ℝ, BulkValue d R bR → bR ≤ -cs

/-! ### Arms -/

/-- **[ARM-NEUTRAL]** (pathpairs.tex Lemma `armneutral`): pivots taken in path order on a regular
path (at most `S` vertices, inside `T`), in segments of consecutive path vertices with the preceding
vertex excluded and any neighbour at a segment start, `i` omitted, satisfy all hypotheses of
Proposition `prescribed` with `F = {i}` and a uniform `C₀`. -/
def ArmNeutralStmt (d : ℕ) : Prop :=
  ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∃ C₁₀ : ℕ, ∀ C₁ : ℕ, C₁₀ ≤ C₁ → ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
    ∃ D'₀ : ℕ, ∀ D' : ℕ, D'₀ ≤ D' →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (T : Finset V) (b : V → ℝ), SibAdm d T (rootsOf G T) b →
      (∀ x ∈ T, 0 < b x) → ∀ (i : V) (S : ℕ), 2 ≤ S →
      ∀ p : List V, p.length ≤ S → (∀ y ∈ p, y ∈ T) → p.IsChain (restr G T).Adj →
        ArmRegular G (armPass G T d i S D D') (armR C₁ S) p →
      ∀ (L : PresList V) (pos : ℕ → ℕ),
        (∀ n < L.N, pos n < p.length ∧ p[pos n]? = some (L.x n) ∧ L.x n ≠ i) →
        (∀ n, n + 1 < L.N → pos n < pos (n + 1)) →
        (∀ n < L.N, L.start n = false → pos n = pos (n - 1) + 1) →
        PrescSeg G T L →
        PrescHyp d G T b S 1 C₀ L {i}

/-- **[ARM-REMOVE]** (pathpairs.tex Lemma `armremove`; clocks.md §7 "replace its occupancy in the
ordered descent of that segment by the one with only the preceding vertex excluded"): at a node of a
descent in any available subgraph of `T` at time `τ ≤ 1`, on a prefix regular through it with at
most `S` vertices, the descent occupancy is at most `e^{C₂/S}` times the occupancy with only the
predecessor removed. -/
def ArmRemoveStmt (d : ℕ) : Prop :=
  ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∃ C₁₀ : ℕ, ∀ C₁ : ℕ, C₁₀ ≤ C₁ → ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
    ∃ D'₀ : ℕ, ∀ D' : ℕ, D'₀ ≤ D' →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (T : Finset V) (b : V → ℝ), SibAdm d T (rootsOf G T) b →
      (∀ x ∈ T, 0 < b x) → ∀ (i : V) (S : ℕ), 2 ≤ S →
      ∀ κ : DescCfg V, κ.T ⊆ T → κ.b = b → 0 ≤ κ.τ → κ.τ ≤ 1 → SCGen.IsSlotOrder G κ.ord →
      ∀ (x₀ z : V) (Γ₁ : List (Finset V × V)) (q : Finset V × V) (Γ₂ : List (Finset V × V)),
        Γ₁ ++ q :: Γ₂ ∈ SCGen.opaths κ.ord κ.T x₀ z → Γ₁.length + 2 ≤ S →
        ArmRegular G (armPass G T d i S D D') (armR C₁ S) (x₀ :: (Γ₁ ++ [q]).map Prod.snd) →
        SCGen.occf G (bDisc b κ.τ) q.1 q.2 ≤
          Real.exp (C₂ / S) *
            SCGen.occf G (bDisc b κ.τ) (κ.T.erase ((x₀ :: Γ₁.map Prod.snd).getLast (by simp))) q.2

/-- **[ARM-RET] (retained)** (pathpairs.tex §`armcancel` "Replacing occupancies in retained
intervals": "Take their interiors in order and apply Lemma `armneutral` and Proposition
`prescribed`. Each interval has one observation time. Omitting `i` if present costs a bounded
factor, and the number of segments is at most `k+2`. If `m_1` main edges remain, at least `m_1−2`
of their sites are used at time `s`"): for a tagged reduced path with the shape hypotheses, the
second moment of the retained product (exponents `2`) is `≤ C^{k+1} e^{-c t_k m₁}`. -/
def ArmRetStmt (d : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ C₁₀ : ℕ, ∀ C₁ : ℕ, C₁₀ ≤ C₁ → ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
    ∃ D'₀ : ℕ, ∀ D' : ℕ, D'₀ ≤ D' → ∃ s₀ C : ℝ, 0 < s₀ ∧ 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ s₀ →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (T : Finset V) (b : V → ℝ), SibAdm d T (rootsOf G T) b →
      (∀ x ∈ T, 0 < b x) → ∀ i : V, ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j → ∀ k : ℕ, k ≤ j + 1 →
      ∀ σ : List (ℕ × ℕ), ShapeOK k σ → ∀ (S : ℕ), 2 ≤ S → ∀ (x : V) (ρT : List (V × ℕ)),
        RetOK G T d i S D D' C₁ σ x ρT →
        ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
            presY d (rdM G T b δ j) (retList 2 i ρT) (retKt σ k i ρT) r ≤
          C ^ (σ.length + 1) *
            Real.exp (-(c * SCClock.gridT (epsJ δ (j + 1)) k * (retMain σ ρT : ℝ)))

/-- **[ARM-CLOSED] cutting, replacement and the closed portions** (pathpairs.tex §`armcancel`:
"Cut the pieces at the interval endpoints … The omitted internal factors `d p_j` at the cuts cost
at most a fixed factor per cut. For every interior site of a retained interval replace the
occupation probability by the one with just its predecessor removed. Lemma `armremove` permits
this"; "The closed portions": "a closed portion has weight sum bounded by the product of the
operator bounds of its pieces … The closed portions thus cost at most `C^{k+1}e^{-cs(m-m_1)}`"),
pointwise in the record: the weight of the arm path data from `x` passing all tests (source `i`,
size `S`) with tagged reduced path `ρT` is at most `C^{k+1}∏(1+l_j)^{D₁} e^{-c t_k (m-m₁)}`
times the nominal weight `d^{-h}` of `ρT` times the retained product (exponents `1`). -/
def ArmClosedStmt (d : ℕ) : Prop :=
  ∃ (c : ℝ) (D₁ : ℕ), 0 < c ∧ ∃ C₁₀ : ℕ, ∀ C₁ : ℕ, C₁₀ ≤ C₁ → ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
    ∃ D'₀ : ℕ, ∀ D' : ℕ, D'₀ ≤ D' → ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (T : Finset V) (b : V → ℝ), SibAdm d T (rootsOf G T) b →
      (∀ x ∈ T, 0 < b x) → ∀ i : V, ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j → ∀ k : ℕ, k ≤ j + 1 →
      ∀ σ : List (ℕ × ℕ), ShapeOK k σ → ∀ (m S : ℕ), armLen σ m ≤ S →
      ∀ r ∈ (rdM G T b δ j).recs k, ∀ (x z : V) (ρT : List (V × ℕ)),
        armSumK G d (fun ps => ArmGood G (armPass G T d i S D D') (armR C₁ S) x ps ∧
            armRedT x ps = ρT) (armChain G T b δ j σ r m) x z ≤
          armFac C D₁ σ *
            Real.exp (-(c * SCClock.gridT (epsJ δ (j + 1)) k * ((m : ℝ) - (retMain σ ρT : ℝ)))) *
            ((d : ℝ)⁻¹) ^ (ρT.length - 1) *
            presY d (rdM G T b δ j) (retList 1 i ρT) (retKt σ k i ρT) r

/-- **[ARM-PREFIX] the good arm bound per reduced path at a fixed main length** (pathpairs.tex
§`armcancel`: "Multiply by (retained). The triangle inequality in the second moment norm over the
records of intervals …"; "Stopping at the first violation": "The prefix up to just before the
violating edge is treated by the preceding estimates. They apply at fixed lengths with factor
`e^{-csm'}` when `m'` main edges have been read. In fact the argument up to (retained) and for
closed portions used only the tests at size `S` and the bound of `S` on the number of vertices"):
for any start `x`, size `S ≥ 2+k+L+m` and reduced path `ρ` (reversed, as `redPath`), the record
second moment of the weight of the arm path data of `armChain σ r m` passing all tests with reduced
path `ρ` is `≤ (C^{k+1}∏(1+l_j)^{D₁} e^{-c t_k m} d^{-h})²`, `h = |ρ|−1`. The common input of
ARM-GOOD and ARM-BAD. -/
def ArmPrefixStmt (d : ℕ) : Prop :=
  ∃ (c : ℝ) (D₁ : ℕ), 0 < c ∧ ∃ C₁₀ : ℕ, ∀ C₁ : ℕ, C₁₀ ≤ C₁ → ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
    ∃ D'₀ : ℕ, ∀ D' : ℕ, D'₀ ≤ D' → ∃ s₀ C : ℝ, 0 < s₀ ∧ 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ s₀ →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (T : Finset V) (b : V → ℝ), SibAdm d T (rootsOf G T) b →
      (∀ x ∈ T, 0 < b x) → ∀ i : V, ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j → ∀ k : ℕ, k ≤ j + 1 →
      ∀ σ : List (ℕ × ℕ), ShapeOK k σ → ∀ (m S : ℕ), armLen σ m ≤ S → ∀ (x z : V) (ρ : List V),
        ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
            armSumK G d (fun ps => ArmGood G (armPass G T d i S D D') (armR C₁ S) x ps ∧
              redPath (armVerts x ps) = ρ) (armChain G T b δ j σ r m) x z ^ 2 ≤
          (armFac C D₁ σ * Real.exp (-(c * SCClock.gridT (epsJ δ (j + 1)) k * m)) *
            ((d : ℝ)⁻¹) ^ (ρ.length - 1)) ^ 2

/-- **[ARM-GOOD] (armgood)/(C29) first line** (pathpairs.tex Lemma `arm`): for a shape `σ` before
step `k`, the dyadic block `s` of the main piece and any restriction `keep` of its start, the
record second moment of the good arm sum is at most
`(C^{k+1} e^{-c t_k s} ∏(1+l_j)^{D₁} Σ_{h∈I(s,L)} G^H_h(i,z))²`. -/
def ArmGoodStmt (d : ℕ) : Prop :=
  ∃ (c : ℝ) (D₁ : ℕ), 0 < c ∧ ∃ C₁₀ : ℕ, ∀ C₁ : ℕ, C₁₀ ≤ C₁ → ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
    ∃ D'₀ : ℕ, ∀ D' : ℕ, D'₀ ≤ D' → ∃ s₀ C : ℝ, 0 < s₀ ∧ 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ s₀ →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (T : Finset V) (b : V → ℝ), SibAdm d T (rootsOf G T) b →
      (∀ x ∈ T, 0 < b x) → ∀ i : V, ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j → ∀ k : ℕ, k ≤ j + 1 →
      ∀ σ : List (ℕ × ℕ), ShapeOK k σ → ∀ (s : ℕ) (keep : ℕ → V → Prop) (z : V),
        ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
            (∑ m ∈ (range (Fintype.card V + 1)).filter (fun m => dyScale m = s),
              armGoodOne G T b δ d j C₁ D D' (keep m) σ m r i z) ^ 2 ≤
          (armFac C D₁ σ * Real.exp (-(c * SCClock.gridT (epsJ δ (j + 1)) k * s)) *
            armGreenI G T d s (σ.map Prod.snd).sum i z) ^ 2

/-- **[ARM-BAD] (armbad)/(C29) second line** (pathpairs.tex Lemma `arm`): the expected row sum of
the bad arm sum is at most `C^{k+1} e^{-c t_k s} ∏(1+l_j)^{D₁} S^{D₂} Z_i(S)`, `Z_i(S)` the two costs
of (armcost) at `S = armSz σ s`. -/
def ArmBadStmt (d : ℕ) : Prop :=
  ∃ (c : ℝ) (D₁ : ℕ), 0 < c ∧ ∃ C₁₀ : ℕ, ∀ C₁ : ℕ, C₁₀ ≤ C₁ → ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
    ∃ D'₀ : ℕ, ∀ D' : ℕ, D'₀ ≤ D' → ∃ (D₂ : ℕ) (s₀ C : ℝ), 0 < s₀ ∧ 0 ≤ C ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ s₀ →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (T : Finset V) (b : V → ℝ), SibAdm d T (rootsOf G T) b →
      (∀ x ∈ T, 0 < b x) → ∀ i : V, ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j → ∀ k : ℕ, k ≤ j + 1 →
      ∀ σ : List (ℕ × ℕ), ShapeOK k σ → ∀ (s : ℕ) (keep : ℕ → V → Prop),
        ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
            ∑ z, ∑ m ∈ (range (Fintype.card V + 1)).filter (fun m => dyScale m = s),
              armBadOne G T b δ d j C₁ D D' (keep m) σ m r i z ≤
          armFac C D₁ σ * Real.exp (-(c * SCClock.gridT (epsJ δ (j + 1)) k * s)) *
            ((armSz σ s : ℕ) : ℝ) ^ D₂ * armCost G T d C₁ D D' i (armSz σ s)

open Classical in
/-- **[ARM-MAX] (armmax)/(C30)** (pathpairs.tex Lemma `arm`: "For every record,
`max_z F(i,z) ≤ C^{k+1}e^{-csr}·(C_J r^{-J}` if the main block is restricted to small starting rows,
`r` in general`)`"; "use the prefix row sums at fixed lengths, then the fixed-length row sums or
(blockrows) on the main block"), pointwise in the record, with the block bound of `c11` on small
rows as hypothesis. -/
def ArmMaxStmt (d : ℕ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (T : Finset V) (b : V → ℝ), (∀ x, 0 ≤ b x ∧ b x ≤ lamc d) →
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → ∀ (j k : ℕ), k ≤ j + 1 → ∀ (σ : List (ℕ × ℕ)) (s : ℕ)
        (r : List (Finset V)), r ∈ (rdM G T b δ j).recs k → ∀ (keep : ℕ → V → Prop) (i z : V),
        (∑ m ∈ (range (Fintype.card V + 1)).filter (fun m => dyScale m = s), ∑ w,
            rdChainK G d (rdnLCh G T b δ j r σ) i w *
              (if keep m w then rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) m w z else 0) ≤
          C ^ (σ.length + 1) * Real.exp (-(c * SCClock.gridT (epsJ δ (j + 1)) k * s)) * s) ∧
        ∀ (A M' CJ c' J : ℝ), 0 ≤ CJ → 0 < c' →
          (∀ (κ : DescCfg V) (x : V), κ.Valid G d x → ∀ k' : ℕ, ¬ IsLargeRow G d A M' k' x →
            blockInt G d κ x k' ≤
              CJ * Real.exp (-(c' * min κ.τ 1 * 2 ^ k')) * ((2 : ℝ) ^ k') ^ (-(2 * J))) →
          (∀ m w, keep m w → 1 ≤ m ∧ ¬ IsLargeRow G d A M' (Nat.log 2 m) w) →
          ∑ m ∈ (range (Fintype.card V + 1)).filter (fun m => dyScale m = s), ∑ w,
              rdChainK G d (rdnLCh G T b δ j r σ) i w *
                (if keep m w then rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) m w z else 0) ≤
            C ^ (σ.length + 1) * √CJ *
              Real.exp (-(c' / 2 * SCClock.gridT (epsJ δ (j + 1)) k * s)) * (s : ℝ) ^ (-J)

/-- **[ARM-COST] (armcost) in the two norms** (pathpairs.tex: "By Lemma `rootcost` each of the
following is bounded by `C S^C` in the two norms"): the sum over the children of the pivot of
`armCost` has potential norm (single pivot) resp. cost norm (changing exterior) `≤ C S^{D₄}`. -/
def ArmCostStmt (d : ℕ) : Prop :=
  ∀ C₁ D D' : ℕ, ∃ (D₄ : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ S : ℕ, 2 ≤ S →
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) →
        PotLe G d (fun v => ∑ i ∈ univ.filter (G.Adj v), armCost G (univ.erase v) d C₁ D D' i S)
          (C * (S : ℝ) ^ D₄)) ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d),
      UnifRem P.bareLiveP (armCostCur P C₁ D D' S) (C * (S : ℝ) ^ D₄)

/-! ### Summation over the matching -/

/-- **The cycle form** (`sibTwoNorm_of_cycle`'s hypotheses): `|Q| ≤ C c_G(v) + η` for all large
grids, single pivot and changing exterior. -/
def SibCycleForm (d : ℕ) (C : ℝ) (Q : SibPairFn) : Prop :=
  (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (v : V) (b : V → ℝ),
        SibAdm d (univ.erase v) (univ.filter (G.Adj v)) b → (∀ x ∈ univ.erase v, 0 < b x) →
          ∀ i i' : V, i ≠ i' → G.Adj v i → G.Adj v i' → ∀ η : ℝ, 0 < η → ∃ j₀ : ℕ, ∀ j : ℕ,
            j₀ ≤ j → |Q V G (univ.erase v) b j i i'| ≤ C * cycleSum G d v + η) ∧
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (t : ℕ)
    (w : Word d t) (bs : BareState V), P.bareRun w = some bs →
      ∀ b : V → ℝ, SibAdm d (extV P (SCGreen.barePath P w))
          (SCForest.exX P (SCGreen.barePath P w)) b →
        (∀ x ∈ extV P (SCGreen.barePath P w), 0 < b x) →
        ∀ i ∈ extV P (SCGreen.barePath P w), ∀ i' ∈ extV P (SCGreen.barePath P w),
          i ≠ i' → P.GS.Adj bs.cur i → P.GS.Adj bs.cur i' →
          ∀ η : ℝ, 0 < η → ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j →
            |Q V P.GS (extV P (SCGreen.barePath P w)) b j i i'| ≤
              C * cycleSum P.GS d bs.cur + η

/-- **[GG-T]** (pathpairs.tex "Two arms passing all tests" … "For the terminal term one main length
is zero and `e^{-cδr} ≤ C_δ/(1+r)` on the other side"): the good–good part of `T⁺` is
`≤ C c_G(v) + η`. -/
def GGTermStmt (d : ℕ) : Prop :=
  ∃ C₁₀ : ℕ, ∀ C₁ : ℕ, C₁₀ ≤ C₁ → ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D → ∃ D'₀ : ℕ, ∀ D' : ℕ, D'₀ ≤ D' →
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ s₀ → ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ →
      ∃ C : ℝ, 0 ≤ C ∧
        SibCycleForm d C (fun _V _ _ G _ T b j i i' => sibMajTgg G T b α δ d j C₁ D D' i i')

/-- **[GG-S]** the good–good part of `S⁺` is `≤ C c_G(v) + η`. -/
def GGSSStmt (d : ℕ) : Prop :=
  ∃ C₁₀ : ℕ, ∀ C₁ : ℕ, C₁₀ ≤ C₁ → ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D → ∃ D'₀ : ℕ, ∀ D' : ℕ, D'₀ ≤ D' →
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ s₀ → ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ →
      ∃ C : ℝ, 0 ≤ C ∧
        SibCycleForm d C (fun _V _ _ G _ T b j i i' => sibMajSgg G T b α δ d j C₁ D D' i i')

/-- **[GG-L]** the good–good part of `L⁺` is `≤ C c_G(v) + η` (for every `A, M'`). -/
def GGLLStmt (d : ℕ) : Prop :=
  ∃ C₁₀ : ℕ, ∀ C₁ : ℕ, C₁₀ ≤ C₁ → ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D → ∃ D'₀ : ℕ, ∀ D' : ℕ, D'₀ ≤ D' →
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ s₀ → ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ →
      ∀ A M' : ℝ, ∃ C : ℝ, 0 ≤ C ∧
        SibCycleForm d C (fun _V _ _ G _ T b j i i' => sibMajLgg G T b α δ d A M' j C₁ D D' i i')

/-- **[BAD-T]** (pathpairs.tex "A failed test" … "At time `δ` the bound decays exponentially in `b`"
and the last paragraph): the rest `T⁺ − T^{+,gg}` is in the two-norm class. -/
def BadTermStmt (d : ℕ) : Prop :=
  ∀ c : ℝ, 0 < c → ∃ C₁₀ : ℕ, ∀ C₁ : ℕ, C₁₀ ≤ C₁ → ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
    ∃ D'₀ : ℕ, ∀ D' : ℕ, D'₀ ≤ D' → ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ s₀ →
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ → ∃ J₀ : ℝ, ∀ J : ℝ, J₀ ≤ J →
      ∀ A M' C11 CJ : ℝ, RdC11Out d c J A M' C11 CJ →
        SibTwoNorm d (fun _V _ _ G _ T b j i i' =>
          sibMajT G T b α δ d j i i' - sibMajTgg G T b α δ d j C₁ D D' i i')

/-- **[BAD-S]** ("In the short product for `b>1` we have `s ≤ b^{-1/α}`, so require
`1/α > D_3+4`"): the rest `S⁺ − S^{+,gg}` is in the two-norm class. -/
def BadSSStmt (d : ℕ) : Prop :=
  ∀ c : ℝ, 0 < c → ∃ C₁₀ : ℕ, ∀ C₁ : ℕ, C₁₀ ≤ C₁ → ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
    ∃ D'₀ : ℕ, ∀ D' : ℕ, D'₀ ≤ D' → ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ s₀ →
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ → ∃ J₀ : ℝ, ∀ J : ℝ, J₀ ≤ J →
      ∀ A M' C11 CJ : ℝ, RdC11Out d c J A M' C11 CJ →
        SibTwoNorm d (fun _V _ _ G _ T b j i i' =>
          sibMajS G T b α δ d j i i' - sibMajSgg G T b α δ d j C₁ D D' i i')

/-- **[BAD-L]** ("In the long product, if `a_1 < b^{α/2}/2` then `bs ≥ √b` … Otherwise there is a
small starting row … The remaining case has a failed test only on the side with a small starting
row … Taking `J` sufficiently large after `α`"): the rest `L⁺ − L^{+,gg}` is in the two-norm
class. -/
def BadLLStmt (d : ℕ) : Prop :=
  ∀ c : ℝ, 0 < c → ∃ C₁₀ : ℕ, ∀ C₁ : ℕ, C₁₀ ≤ C₁ → ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
    ∃ D'₀ : ℕ, ∀ D' : ℕ, D'₀ ≤ D' → ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ s₀ →
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ → ∃ J₀ : ℝ, ∀ J : ℝ, J₀ ≤ J →
      ∀ A M' C11 CJ : ℝ, RdC11Out d c J A M' C11 CJ →
        SibTwoNorm d (fun _V _ _ G _ T b j i i' =>
          sibMajL G T b α δ d A M' j i i' - sibMajLgg G T b α δ d A M' j C₁ D D' i i')

end stmts

/-! ## §6. The rooted `d`-ary tree (non-vacuity of `IsBulk`; the instance of PRESC-SIGN)

prescribed.tex Lemma `treesigndrift`: "Use a finite rooted `d`-ary tree of depth `2n` … Take the
first `n ≥ 2` sites down one fixed ray, starting at the root". `DTree d H` are the words of length
`≤ H` over `Fin d` (`c :: w` a child of `w`); `dTreeG_noCycle` (no cycles, by a height function),
`dTreeG_degree_le` (degree `≤ d+1`), `dTreeG_degree_eq` (degree `d+1` strictly inside), `dRay` (the
ray `0^{a+n}` with the parent excluded). `isBulk_witness`: for every `R, D` the instance with
`H = 2D+4R+6`, activity `λ_c`, time `0`, `A = ∅` has a bulk pivot, so `BulkValue d R bR` pins `bR`
down and PRESC-SIGN is not vacuously false (design report §5). -/

section dtree

/-- **No cycles under a height function** with a unique lower neighbour. -/
theorem noCycle_of_height {W : Type} [DecidableEq W] (H : SimpleGraph W) (f : W → ℕ)
    (h1 : ∀ u v, H.Adj u v → f u = f v + 1 ∨ f v = f u + 1)
    (h2 : ∀ w a b, H.Adj w a → H.Adj w b → f a + 1 = f w → f b + 1 = f w → a = b) :
    ∀ (y : W) (c : H.Walk y y), ¬ c.IsCycle := by
  intro y c hc
  obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image c.support.toFinset f
    ⟨y, by simp [SimpleGraph.Walk.start_mem_support]⟩
  rw [List.mem_toFinset] at hw
  have hc' := hc.rotate hw
  set c' := c.rotate w hw
  have hnil : ¬ c'.Nil := hc'.not_nil
  have ha := c'.adj_snd hnil
  have hb := (c'.adj_penultimate hnil).symm
  have hma : f c'.snd ≤ f w := hmax _ (by
    rw [List.mem_toFinset, ← SimpleGraph.Walk.mem_support_rotate_iff c w hw]
    exact c'.getVert_mem_support 1)
  have hmb : f c'.penultimate ≤ f w := hmax _ (by
    rw [List.mem_toFinset, ← SimpleGraph.Walk.mem_support_rotate_iff c w hw]
    exact c'.getVert_mem_support _)
  have ea : f c'.snd + 1 = f w := by rcases h1 _ _ ha with h | h <;> omega
  have eb : f c'.penultimate + 1 = f w := by rcases h1 _ _ hb with h | h <;> omega
  exact hc'.snd_ne_penultimate (h2 w _ _ ha hb ea eb)

/-- Vertices of the rooted `d`-ary tree of depth `H`: words of length `≤ H`. -/
abbrev DTree (d H : ℕ) : Type := {w : List (Fin d) // w.length ≤ H}

noncomputable instance (d H : ℕ) : Fintype (DTree d H) :=
  (List.finite_length_le (α := Fin d) (n := H)).fintype

/-- The tree graph: `u ∼ v` iff one is a child of the other. -/
def dTreeG (d H : ℕ) : SimpleGraph (DTree d H) where
  Adj u v := (u.1 ≠ [] ∧ u.1.tail = v.1) ∨ (v.1 ≠ [] ∧ v.1.tail = u.1)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by
    have key : ∀ l : List (Fin d), l ≠ [] → l.tail ≠ l := fun l hl e => by
      have := congrArg List.length e
      cases l with
      | nil => exact hl rfl
      | cons a t => simp at this
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact key _ h1 h2⟩

instance (d H : ℕ) : DecidableRel (dTreeG d H).Adj := fun u v =>
  inferInstanceAs (Decidable ((u.1 ≠ [] ∧ u.1.tail = v.1) ∨ (v.1 ≠ [] ∧ v.1.tail = u.1)))

theorem dTreeG_len {d H : ℕ} {u v : DTree d H} (h : (dTreeG d H).Adj u v) :
    u.1.length = v.1.length + 1 ∨ v.1.length = u.1.length + 1 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; rw [← h2, List.length_tail]; have := List.length_pos_iff.2 h1; omega
  · right; rw [← h2, List.length_tail]; have := List.length_pos_iff.2 h1; omega

/-- The tree has no cycle. -/
theorem dTreeG_noCycle (d H : ℕ) :
    ∀ (y : DTree d H) (c : (dTreeG d H).Walk y y), ¬ c.IsCycle :=
  noCycle_of_height _ (fun w => w.1.length) (fun _ _ h => dTreeG_len h) (by
    intro w a b ha hb ea eb
    have pa : w.1 ≠ [] ∧ w.1.tail = a.1 := by
      rcases ha with h | ⟨h1, h2⟩
      · exact h
      · exfalso; rw [← h2, List.length_tail] at ea; have := List.length_pos_iff.2 h1; omega
    have pb : w.1 ≠ [] ∧ w.1.tail = b.1 := by
      rcases hb with h | ⟨h1, h2⟩
      · exact h
      · exfalso; rw [← h2, List.length_tail] at eb; have := List.length_pos_iff.2 h1; omega
    exact Subtype.ext (pa.2.symm.trans pb.2))

/-- The parent of a word. -/
def dPar {d H : ℕ} (w : DTree d H) : DTree d H := ⟨w.1.tail, by simp; have := w.2; omega⟩

/-- The child `c :: w` of a word above the bottom layer. -/
def dChild {d H : ℕ} (w : DTree d H) (hw : w.1.length < H) (c : Fin d) : DTree d H :=
  ⟨c :: w.1, by simp; omega⟩

/-- The tree has maximum degree `≤ d+1`. -/
theorem dTreeG_degree_le (d H : ℕ) (w : DTree d H) : (dTreeG d H).degree w ≤ d + 1 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have key : (Finset.univ : Finset (Option (Fin d))).card = d + 1 := by simp
  rw [← key]
  refine Finset.card_le_card_of_injOn
    (fun v => if h : v.1.length = w.1.length + 1 then some (v.1.head (by
      intro e; rw [e] at h; simp at h)) else none) (fun _ _ => Finset.mem_univ _) ?_
  intro u hu v hv huv
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_coe] at hu hv
  by_cases h1 : u.1.length = w.1.length + 1
  · by_cases h2 : v.1.length = w.1.length + 1
    · simp only [h1, h2, dite_true, Option.some.injEq] at huv
      have tu : u.1.tail = w.1 := by
        rcases hu with ⟨_, e⟩ | ⟨_, e⟩
        · exfalso; rw [← e, List.length_tail] at h1; omega
        · exact e
      have tv : v.1.tail = w.1 := by
        rcases hv with ⟨_, e⟩ | ⟨_, e⟩
        · exfalso; rw [← e, List.length_tail] at h2; omega
        · exact e
      apply Subtype.ext
      have hu0 : u.1 ≠ [] := by intro e; rw [e] at h1; simp at h1
      have hv0 : v.1 ≠ [] := by intro e; rw [e] at h2; simp at h2
      rw [← List.cons_head_tail hu0, ← List.cons_head_tail hv0, huv, tu, tv]
    · simp [h1, h2] at huv
  · by_cases h2 : v.1.length = w.1.length + 1
    · simp [h1, h2] at huv
    · have pu : u = dPar w := by
        rcases hu with ⟨_, e⟩ | ⟨h0, e⟩
        · exact Subtype.ext e.symm
        · exfalso; apply h1; rw [← e, List.length_tail]; have := List.length_pos_iff.2 h0; omega
      have pv : v = dPar w := by
        rcases hv with ⟨_, e⟩ | ⟨h0, e⟩
        · exact Subtype.ext e.symm
        · exfalso; apply h2; rw [← e, List.length_tail]; have := List.length_pos_iff.2 h0; omega
      rw [pu, pv]

/-- Interior vertices (`1 ≤ |w| < H`) have degree exactly `d+1`. -/
theorem dTreeG_degree_eq (d H : ℕ) (w : DTree d H) (h0 : 1 ≤ w.1.length) (hH : w.1.length < H) :
    (dTreeG d H).degree w = d + 1 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hne : w.1 ≠ [] := by intro e; rw [e] at h0; simp at h0
  have hN : (dTreeG d H).neighborFinset w =
      insert (dPar w) (Finset.univ.image (dChild w hH)) := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro (⟨_, e⟩ | ⟨h1, e⟩)
      · left; exact Subtype.ext e.symm
      · right; refine ⟨v.1.head h1, Subtype.ext ?_⟩
        show v.1.head h1 :: w.1 = v.1
        rw [← e]; exact List.cons_head_tail h1
    · rintro (e | ⟨c, e⟩)
      · subst e; left; exact ⟨hne, rfl⟩
      · subst e; right; exact ⟨by simp [dChild], rfl⟩
  rw [hN, Finset.card_insert_of_notMem, Finset.card_image_of_injective, Finset.card_univ,
    Fintype.card_fin]
  · intro a b e
    have := congrArg (fun v : DTree d H => v.1.head?) e
    simpa [dChild] using this
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro c e
    have := congrArg (fun v : DTree d H => v.1.length) e
    simp [dChild, dPar] at this
    omega

/-- Heights change by one per step. -/
theorem dTreeG_len_walk {d H : ℕ} : ∀ {u v : DTree d H} (p : (dTreeG d H).Walk u v),
    u.1.length ≤ v.1.length + p.length ∧ v.1.length ≤ u.1.length + p.length
  | _, _, .nil => by simp
  | _, _, .cons h p => by
    have := dTreeG_len h
    have ih := dTreeG_len_walk p
    simp only [SimpleGraph.Walk.length_cons]
    omega

/-- `edist ≥ |height difference|`. -/
theorem dTreeG_len_of_edist {d H : ℕ} {u v : DTree d H} {D : ℕ}
    (h : (dTreeG d H).edist u v ≤ (D : ℕ∞)) :
    u.1.length ≤ v.1.length + D ∧ v.1.length ≤ u.1.length + D := by
  have hne : (dTreeG d H).edist u v ≠ ⊤ := ne_top_of_le_ne_top (by simp) h
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
  rw [← hp] at h
  have hl : p.length ≤ D := by exact_mod_cast h
  have := dTreeG_len_walk p
  omega

/-- `restr G univ = G`. -/
theorem restr_univ_eq {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) :
    restr G univ = G := by
  ext x y; simp [restr]

/-- The degree in `restr G univ` is the degree in `G`. -/
theorem restr_univ_degree {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (v : W) : (restr G univ).degree v = G.degree v := by
  simp only [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  congr 1
  ext y; simp [restr]

/-- The word `0^j` (the root if `j > H`). -/
def dRep (d H : ℕ) (hd : 0 < d) (j : ℕ) : DTree d H :=
  if h : j ≤ H then (⟨List.replicate j ⟨0, hd⟩, by simpa using h⟩ : DTree d H)
  else (⟨[], by simp⟩ : DTree d H)

theorem dRep_val {d H : ℕ} (hd : 0 < d) {j : ℕ} (h : j ≤ H) :
    (dRep d H hd j).1 = List.replicate j ⟨0, hd⟩ := by
  simp only [dRep, dif_pos h]

/-- **The ray** `x_n = 0^{a+n}` (`n < N`) down the tree, `u_n` the parent (none at `n = 0`),
a single segment, exponents `e`. -/
def dRay (d H : ℕ) (hd : 0 < d) (a N : ℕ) (e : ℕ → ℕ) : PresList (DTree d H) where
  N := N
  x n := dRep d H hd (a + n)
  u n := if n = 0 then none else some (dRep d H hd (a + (n - 1)))
  start n := decide (n = 0)
  ex := e

/-- **Non-vacuity of `IsBulk`** (design report §5): for every `d ≥ 2`, `R`, `D` the ray pivot
`n = 2R+2` of the depth-`2D+4R+6` tree (activity `λ_c`, time `0`, nothing announced) is bulk, and
the instance is admissible for `BulkValue` (degree `≤ d+1`, activities in `(0, λ_c]`, `∅`
independent). -/
theorem isBulk_witness {d : ℕ} (hd : 2 ≤ d) (R D : ℕ) :
    (∀ v, (dTreeG d (2 * D + 4 * R + 6)).degree v ≤ d + 1) ∧
    (∀ x ∈ (univ : Finset (DTree d (2 * D + 4 * R + 6))),
      0 < (fun _ => lamc d) x ∧ (fun _ => lamc d) x ≤ lamc d) ∧
    (∅ : Finset (DTree d (2 * D + 4 * R + 6))) ∈ indepSets (dTreeG d (2 * D + 4 * R + 6)) univ ∧
    IsBulk (presM (dTreeG d (2 * D + 4 * R + 6)) univ (fun _ => lamc d) (1 / 2))
      (dRay d (2 * D + 4 * R + 6) (by omega) (D + 1) (4 * R + 5) (fun _ => 2)) (fun _ => 1)
      d R D ∅ 0 (2 * R + 2) := by
  set H := 2 * D + 4 * R + 6 with hH
  have hd0 : 0 < d := by omega
  have hl := CritFPTAS.lamc_pos hd
  have hG : restr (presM (dTreeG d H) univ (fun _ => lamc d) (1 / 2)).G
      (presM (dTreeG d H) univ (fun _ => lamc d) (1 / 2)).S = dTreeG d H := restr_univ_eq _
  have hx : ∀ n, n ≤ 4 * R + 4 → ((dRay d H hd0 (D + 1) (4 * R + 5) (fun _ => 2)).x n).1 =
      List.replicate (D + 1 + n) ⟨0, hd0⟩ := by
    intro n hn
    exact dRep_val hd0 (by omega)
  refine ⟨dTreeG_degree_le d H, fun _ _ => ⟨hl, le_rfl⟩, by simp [indepSets, IsIndep], ?_⟩
  refine ⟨?_, ?_, by omega, show _ < 4 * R + 5 by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [presAct, dRay]; omega
  · simp [SCClock.ClockData.avail, presM]
  · intro n' _ _; exact ⟨rfl, rfl⟩
  · intro n' h1 h2
    have hn1 : n' ≠ 0 := by omega
    refine ⟨by simp [dRay, hn1], ?_, ?_⟩
    · simp only [dRay, if_neg hn1]
    · rw [hG]
      right
      rw [hx n' (by omega), hx (n' - 1) (by omega)]
      refine ⟨by simp, ?_⟩
      rw [show D + 1 + n' = (D + 1 + (n' - 1)) + 1 by omega, List.replicate_succ]
      rfl
  · intro n₁ n₂ h1 h2 h3 h4 e
    have := congrArg (fun v : DTree d H => v.1.length) e
    rw [hx n₁ (by omega), hx n₂ (by omega)] at this
    simp at this; omega
  · intro n' hn' h
    simp [presAct, dRay] at hn'
    omega
  · rw [hG]; intro y c hc; exact absurd hc (dTreeG_noCycle d H y c)
  · intro y hy
    rw [hG] at hy
    change (restr (dTreeG d H) univ).degree y = d + 1 ∧ _
    rw [restr_univ_degree]
    have hlen := dTreeG_len_of_edist hy
    rw [hx (2 * R + 2) (by omega)] at hlen
    simp only [List.length_replicate] at hlen
    refine ⟨dTreeG_degree_eq d H y (by omega) (by omega), ?_⟩
    simp [presM, rdA]
  · intro y hy; simp at hy

end dtree

end SM
end SCClkSib
end CritFPTAS
