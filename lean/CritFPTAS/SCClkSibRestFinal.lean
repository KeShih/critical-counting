import CritFPTAS.SCClkSibBasic
import CritFPTAS.scclkrowsN_rdn_term
import CritFPTAS.scclkrowsN_rdn_ss
import CritFPTAS.scclkrowsN_rdn_lls
import CritFPTAS.InterWalk
import CritFPTAS.SCClkSibMajFinal

/-!
# SIB-REST, sorry-free (2026-12-25, coordinator): a copy of `scclksibN_sib_rest.lean` §§1–6 (all its
sorry-free declarations) with its one `sorry` replaced by the SIB-MAJ target (`sib_rest_proof` at the end).
The text below is the original module docstring of `scclksibN_sib_rest.lean`.

# scclksib node `sib_rest` ([SIB-REST], DEEP): round-1 structured partial progress

Frozen statement: `SCClkSibNodes.lean:65` (`N.sib_rest`, v1 file sha256 `4d4ff376…c424d0`),
conclusion `SibRestNodeStmt d` (`SCClkSibDefs.lean:333`) wrapping `SibRestStmt` (`:307`, v1 with
the `η`-form instance error, review P4). `NP.sib_rest_proof` (§6) has that signature verbatim
(checked: `example : type_of% @N.sib_rest = type_of% @NP.sib_rest_proof := rfl`, scratch
`SigCheck.lean`). Its body is `sib_rest_of_maj hd sorry`: the one `sorry` of this file stands for
the intermediate proposition `SibMajNodeStmt d` (§6), stated on fixed positive majorants. Every other
declaration is sorry-free, with axioms within `[propext, Classical.choice, Quot.sound]`. The five
`may_assume` hypotheses are in the signature; this round uses `H_splice` and `H_cyc` in proved
helper lemmas (`sib_splice_cycle`, `sib_bounded_remainder`), not yet in the main theorem's body.
AI work, Lean-checked in a private farm; not human-reviewed.

Source (pathpairs.tex, proof of Lemma `pairmajor`): "Use (clockbasis) at `i,i'` with the chosen
fields. Both arms use the same observations in each product. … **Two arms passing all tests.** …
**Two large rows.** In the long product, all terms in which both main pieces start on large rows
cost at most `C((TV')(i)+(TV')(i'))` … We may thus take out all such terms … **A failed test.** …
All remaining nonzero products require a walk of bounded length in `H` from `i` to `i'`. Removing
loops and adjoining the two edges to `v` gives a bounded-length simple cycle through `v`. … Hence it
is at most `C_ε c_G(v)`"; clocks.md §4 (C10) "We may use absolute products with activity factors
removed for off-diagonal bounds", §5 "For the rest expand both prefix series", §7 "Use the positive
weights of (C10) with activity factors removed and a fixed constant per piece", §§8–9.

## Contents (all proved except the body of `sib_rest_proof`)

* §1 **The two-norm class** `SibTwoNorm d Q` of a pair functional `Q` (the shape of `SibRestStmt`;
  `sibRestStmt_iff : SibRestStmt d α δ A M' ↔ SibTwoNorm d sibRest` is `Iff.rfl`), closed under
  domination by a sum (`sibTwoNorm_le_add`: `ε/2`, `η/2`, the larger radius, summed constants) and
  under exchange of the pair (`sibTwoNorm_swap`); a quantity `≤ C c_G(v) + η` is in the class with
  zero remainder (`sibTwoNorm_of_cycle`).
* §2 **(a) The arm majorant of the rest**: for `i ≠ i'` at positive admissible activities,
  `|sibRest(i,i')| ≤ T⁺(i,i') + S⁺(i,i') + L⁺(i,i') + 2 L⁺(i',i)` (`sib_rest_le_maj`), with the fixed
  majorants `sibMajT` (terminal), `sibMajS` (short–short), `sibMajL` (long–long, small source row on
  the first arm). The two-large-row part `rdLLpp` is exactly what is removed. New step:
  `rdLLp − rdLLpp = Σ E[ε B R^{l,+}(R^l − R^{l,+})ᵀBᵀ]` read at `(i',i)` (`sib_entry_swap`) with
  `|R^{l,+}| ≤ 2F₂` (`sib_Rlp_le`). The (C10) entry bounds, activity cancellations and prefix
  majorants are CLOCKS-ROWS's (`rdn_term_term_rec`, `rdn_ss_pair_le`, `rdn_lls_Rm_le`,
  `rdn_lls_Rl_le`, `rdn_lls_entry_le`, `rdB_abs_le`, `rd_abs_A_le_At`).
* §3 **(b) Arms, reduced path, tests**: arm path data `armPaths` (one descent path per piece) with
  weights `armWt` and the expansion `rdChainK = Σ armWt` (`sib_chainK_eq`); vertex lists
  `armPieces`, `armVerts`; the reduced path `redStep`/`redPath` (reduced: `redPath_noBacktrack`;
  a nonbacktracking walk in the sense of the root `InterWalk` when adjacent: `isNBW_of_noBacktrack`;
  a simple piece cancels only an initial run and its retained part is one interval:
  `redFold_simple`); the tests `ArmVtxPass` ((armtests), `N = S^D`), `ArmRegular` (simple, all
  vertices pass, `dist_G ≥ min(h,R)`; hereditary to prefixes, `armRegular_take`), `ArmGood` (every
  piece and the reduced path of every prefix regular); `F^g = armSumG`, `F^b = armSumB`,
  `F = F^g + F^b` (`sib_chainK_split`).
* §4 **(f) The bounded remainder**: descent paths and arm path data trace walks
  (`sib_opath_walk`, `sib_armPaths_walk`, `sib_chainK_walk`); a nonzero matched entry of two chains
  inside `T` gives a walk `i → i'` in `restr G T` of the total length (`sib_matched_walk`); with
  `H_cyc` part 2, `0 ≤ q ≤ K` vanishing unless such a walk of length `≤ L` exists, `T ⊆ V∖{v}`,
  gives `q ≤ (K/c_L) c_G(v)` (`sib_bounded_remainder`); the changing exterior satisfies
  `extV ⊆ V∖{v_t}` (`sib_extV_subset`).
* §5 **Summation inputs**: (C31) with (rootcycle) on every exterior `T ⊆ V∖{v}` from `H_splice`,
  `H_cyc` part 1 (`sib_splice_cycle`); the main time sum `≤ ε + 2/(c(1+r+r'))` (`sib_time_sum`); the good/bad split of matched arms
  (`sib_pair_split`, `sib_matched_split`), row sum × maximum (`sib_sum_le_rowsum_max`),
  Cauchy–Schwarz over records (`sib_cs_records`); `L⁺` per record equals CLOCKS-ROWS's matched-chain
  term sum `rdnLRec` (`sib_majL_rec`, `sibMajL_eq_rec`), so `rdn_lls_X_chain`/`rdn_lls_X_row` apply
  to it unchanged; the arms of `S⁺` and `T⁺` as weighted chains (`sibQ_eq_arms`, `sibBtT_eq_chs`).
* §6 **The reduction** `sib_rest_of_maj : SibMajNodeStmt d → SibRestNodeStmt d` (same order of
  constants and the same `c11` output hypotheses), and `sib_rest_proof`.

## What remains (the `sorry`): `SibMajNodeStmt d`

The three majorant bounds in the two norms: the prescribed product (C17) on the discrete clocks, the
arm lemma (C29)–(C30) for the majorant arms of §2 with the tests of §3 (inputs `H_far`, `H_rfp`,
`H_rcp`, CLOCKS-ROWS `rootFailCur_unifRem`/`rootContactCur_unifRem`), the good–good sum by §5 and
(C31) (`sib_splice_cycle`), (C32) for the bad parts, and REST-ASM (tails of the main scales and of
`k+L` small in both norms, the bounded part by §4). Report: `reports/SCCLKSIB-design.md` §13.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace CritFPTAS
namespace SCClkSib
namespace NP

open Finset SimpleGraph SCClkRows SCClkRows.NP
open scoped Matrix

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

/-! ## §6. The reduction of `sib_rest` to the three majorant bounds -/

/-- **[SIB-MAJ] The arm majorants in the two norms, with the order of constants of
`SibRestNodeStmt`** (proposed sub-node; pathpairs.tex proof of Lemma `pairmajor`, paragraphs
"Two arms passing all tests", "A failed test" and the last paragraph, applied to the positive
majorants: "Sum the positive bounds of Section clocks, that is, (interior) with a fixed factor for
each piece, and a constant for each length-zero piece"; clocks.md §§7–8). Not frozen: a candidate
for the round-2 statement review. -/
def SibMajNodeStmt (d : ℕ) : Prop :=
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

/-- **The reduction**: the three majorant bounds give `SibRestNodeStmt` (same constants). -/
theorem sib_rest_of_maj {d : ℕ} (hd : 2 ≤ d) (H : SibMajNodeStmt d) : SibRestNodeStmt d := by
  intro c hc
  obtain ⟨α, δ, J, hα, hα2, hδ, hδ1, hJ, H'⟩ := H c hc
  refine ⟨α, δ, J, hα, hα2, hδ, hδ1, hJ, ?_⟩
  intro A M' C11 CJ hA hM hC11 hCJ h1 h2 h3
  obtain ⟨hT, hS, hL⟩ := H' A M' C11 CJ hA hM hC11 hCJ h1 h2 h3
  have hd0 : 0 < d := by omega
  have hTS : SibTwoNorm d (fun _V _ _ G _ T b j i i' =>
      sibMajT G T b α δ d j i i' + sibMajS G T b α δ d j i i') :=
    sibTwoNorm_le_add hT hS (fun V _ _ G _ _ T b _ _ i i' _ j => abs_add_le _ _)
  have hTSL : SibTwoNorm d (fun _V _ _ G _ T b j i i' =>
      sibMajT G T b α δ d j i i' + sibMajS G T b α δ d j i i' +
        sibMajL G T b α δ d A M' j i i') :=
    sibTwoNorm_le_add hTS hL (fun V _ _ G _ _ T b _ _ i i' _ j => abs_add_le _ _)
  have hLs := sibTwoNorm_swap hL
  have hLs2 : SibTwoNorm d (fun _V _ _ G _ T b j i i' => 2 * sibMajL G T b α δ d A M' j i' i) :=
    sibTwoNorm_le_add hLs hLs (fun V _ _ G _ _ T b _ _ i i' _ j => by
      rw [abs_mul, abs_two]; linarith)
  rw [sibRestStmt_iff]
  refine sibTwoNorm_le_add hTSL hLs2 (fun V _ _ G _ hdeg T b hb hbT i i' hii j => ?_)
  have h := sib_rest_le_maj (α := α) (A := A) (M' := M') (j := j) hd0 hdeg hb hbT hδ.le hii
  refine h.trans ?_
  exact add_le_add (le_abs_self _) (le_abs_self _)

/-- **[SIB-REST]**, signature verbatim from the frozen template `SCClkSibNodes.lean:65`: the
reduction `sib_rest_of_maj` (above, copied from `scclksibN_sib_rest.lean`) applied to the SIB-MAJ
target `SM.sibMaj` (`SCClkSibMajFinal.lean:248`), whose conclusion `SibMajStmtCopy d` is
`SibMajNodeStmt d` by definition. -/
theorem sib_rest_proof {d : ℕ} (hd : 2 ≤ d) (H_rfp : RootFailPotStmt d)
    (H_rcp : RootContactPotStmt d) (H_splice : SibSpliceStmt d) (H_cyc : SibCycleStmt d)
    (H_far : ArmFarStmt d) : SibRestNodeStmt d :=
  sib_rest_of_maj hd (SM.sibMaj hd H_rfp H_rcp H_splice H_cyc H_far)

end NP
end SCClkSib
end CritFPTAS
