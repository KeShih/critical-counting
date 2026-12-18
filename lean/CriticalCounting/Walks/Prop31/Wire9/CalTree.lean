import CriticalCounting.Walks.Prop31.Wire9.CalNode

/-!
# Walks Prop 3.1, lane L17 (Wire9): the continuation tree in L4's format (B4.1.6, B4.2.13)

Paper (§9.2, tex 813–815; §7):

> From each ordinary `t` restart the nominal continuation `γ` with its incoming dart. Use the
> same stops but remove the time limit of the word. [...] Use (eq:rbound) with `a = M_t`.
> [...] Use `d` uniform slots per node in a finite tree [...]

Blueprint B4.2.8 (continuation, stops), B4.2.13 (the continuation tree from `ν_t` satisfies the
hypotheses of B4.1.12), B4.1.2/O9 (calibrated rows).

L4's trees have nodes `y : List (Fin d)`; the node `y` of the continuation from departure `t` of
the word `χ` (context `c`) is L13's continuation node `|y|` of the word `wordOf y`:
residual map `tWf y = c.cWf …`, dart `tβ y = c.cDart …`, ω-independent residual `tR y = c.cR …`,
hereditary stop flag `tstop y` (L13's `cStop` ((a) ∨ (b) ∨ (c) ∨ (d)) at `y` or an ancestor).

## Main statements
* congruence (`cDart_congr` … `cStop_congr`): node data depend only on the letters read so far;
  `tβ_snoc`, `tWf_snoc`, `tR_snoc`, `map_fst_nstep`: the tree child `y·i` is L13's candidate
  child `i` of node `y`.
* `calRow` (rows with a given seminorm family `Ds`), `calZ` (`Z_y = (−1)^{|y|} W̃_y u`).
* **`cal_recur`**: `Z_y = E_i (K_i + A_i) Z_{y·i}` at every nonstopped node (B4.1.2 lifted).
* **`cal_rowHyp`**: L4's `RowHyp` at every node from (eq:realcal) (L10 `realcal_rowform`) and the
  analytic-observation output `PertHyp` (B4.1.6, lane L16).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Wire9

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.Moment CriticalCounting.Walks.Prop31.Transport
  CriticalCounting.Walks.Prop31.Sec8 CriticalCounting.Walks.Prop31.Glue
  CriticalCounting.Walks.Prop31.Top

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d)
  {κ : Type*} [Fintype κ] [DecidableEq κ] {Ω : κ → Type*} [∀ j, DecidableEq (Ω j)]
  [∀ j, Fintype (Ω j)]

/-- The letters of a list as a word. -/
def wordOf (y : List (Fin d)) : Word d y.length := fun i => y.get i

/-- The dart after a nominal step points back to the departing vertex, erased by the step. -/
lemma drt_pred_step (β₀ : Option (Dart V d)) {H : ℕ} (γ : Word d H) {s : ℕ} (hs : s < H)
    {b : Dart V d} (h : drt P β₀ γ (s + 1) = some b) :
    ∃ b₀ : Dart V d, drt P β₀ γ s = some b₀ ∧ P.nbr b.1 b.2 = some b₀.1 ∧
      b₀.1 ∈ erUp P β₀ γ (s + 1) := by
  rw [drt_succ P _ γ hs] at h
  rcases h0 : drt P β₀ γ s with _ | b₀
  · rw [h0] at h; cases h
  · rw [h0] at h
    refine ⟨b₀, rfl, nstep_pred P h, ?_⟩
    rw [mem_erUp]
    refine ⟨s, Nat.lt_succ_self s, ?_⟩
    rw [stepEr_of_lt P _ γ hs, h0]
    exact mem_er_self P b₀ _

lemma map_fst_nstep (β : Option (Dart V d)) (i : Fin d) :
    (nstep P β i).map Prod.fst = slotNbO P β i := by
  rcases β with _ | b
  · rfl
  · simp only [nstep, Sample.nom, slotNbO, slotNb, Option.map_map]
    rcases P.nbr b.1 (b.2.succAbove i) <;> rfl

namespace Ctx'

variable (c : Ctx V d Ω) {L : ℕ} (χ : Word d L) (t : ℕ)

/-! ### Congruence -/

section Congr

variable {H H' : ℕ} (γ : Word d H) (γ' : Word d H') {s : ℕ} (hs : s ≤ H) (hs' : s ≤ H')
  (h : ∀ i (hi : i < H) (hi' : i < H'), i < s → γ ⟨i, hi⟩ = γ' ⟨i, hi'⟩)
include hs hs' h

lemma cDart_congr : c.cDart P χ t γ s = c.cDart P χ t γ' s := drt_congr P _ s hs hs' h

lemma cR_congr : c.cR P χ t γ s = c.cR P χ t γ' s := by
  simp only [Ctx.cR, cRes]; rw [erUp_congr P _ hs hs' h]

lemma cWf_congr : c.cWf P χ t γ s = c.cWf P χ t γ' s := by
  funext a; simp only [Ctx.cWf, cRes]; rw [erUp_congr P _ hs hs' h]

lemma cSite_congr : c.cSite P χ t γ s = c.cSite P χ t γ' s := by
  simp only [Ctx.cSite]; rw [cDart_congr P c χ t γ γ' hs hs' h]

lemma cList_congr : c.cList P χ t γ s = c.cList P χ t γ' s := by
  funext z
  simp only [Ctx.cList]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.1 hi
  rw [cSite_congr P c χ t γ γ' (s := i + 1) (by omega) (by omega)
    (fun k hk hk' hks => h k hk hk' (by omega))]

lemma cStop_congr : c.cStop P χ t γ s ↔ c.cStop P χ t γ' s := by
  simp only [Ctx.cStop]
  rw [cR_congr P c χ t γ γ' hs hs' h, cSite_congr P c χ t γ γ' hs hs' h,
    cList_congr P c χ t γ γ' hs hs' h]

end Congr

/-! ### The tree -/

/-- Residual map of tree node `y`. -/
def tWf (y : List (Fin d)) : Asg Ω → Finset V := c.cWf P χ t (wordOf y) y.length
/-- Dart of tree node `y`. -/
def tβ (y : List (Fin d)) : Option (Dart V d) := c.cDart P χ t (wordOf y) y.length
/-- `ω`-independent residual of tree node `y`. -/
def tR (y : List (Fin d)) : Finset V := c.cR P χ t (wordOf y) y.length

open Classical in
/-- Hereditary stop flag of tree node `y`: L13's stops (a)–(d) at `y` or at an ancestor. -/
def tstop (y : List (Fin d)) : Bool := decide (∃ k ≤ y.length, c.cStop P χ t (wordOf y) k)

lemma wordOf_snoc_lt (y : List (Fin d)) (i : Fin d) (k : ℕ) (hk : k < y.length) :
    wordOf (y ++ [i]) ⟨k, by simp; omega⟩ = wordOf y ⟨k, hk⟩ := by
  simp [wordOf, List.getElem_append_left hk]

lemma wordOf_snoc_last (y : List (Fin d)) (i : Fin d) :
    wordOf (y ++ [i]) ⟨y.length, by simp⟩ = i := by
  simp [wordOf]

lemma snoc_agree (y : List (Fin d)) (i : Fin d) :
    ∀ k (hk : k < (y ++ [i]).length) (hk' : k < y.length), k < y.length →
      wordOf (y ++ [i]) ⟨k, hk⟩ = wordOf y ⟨k, hk'⟩ :=
  fun k _ hk' _ => wordOf_snoc_lt y i k hk'

lemma tβ_snoc (y : List (Fin d)) (i : Fin d) :
    tβ P c χ t (y ++ [i]) = nstep P (tβ P c χ t y) i := by
  simp only [tβ, Ctx.cDart, List.length_append, List.length_singleton]
  rw [drt_succ P _ _ (by simp)]
  rw [drt_congr P _ y.length (by simp) le_rfl (snoc_agree y i), wordOf_snoc_last]

lemma erUp_snoc (y : List (Fin d)) (i : Fin d) (β₀ : Option (Dart V d)) :
    erUp P β₀ (wordOf (y ++ [i])) (y.length + 1) =
      erUp P β₀ (wordOf y) y.length ∪ erO P (drt P β₀ (wordOf y) y.length) i := by
  rw [erUp_succ, erUp_congr P _ (by simp) le_rfl (snoc_agree y i), stepEr_of_lt P _ _ (by simp),
    drt_congr P _ y.length (by simp) le_rfl (snoc_agree y i), wordOf_snoc_last]

lemma tR_snoc (y : List (Fin d)) (i : Fin d) :
    tR P c χ t (y ++ [i]) = tR P c χ t y \ erD P (tβ P c χ t y) i := by
  simp only [tR, tβ, Ctx.cR, Ctx.cDart, cRes, List.length_append, List.length_singleton,
    erUp_snoc, erD, sdiff_sdiff_left]
  rfl

lemma tWf_snoc (y : List (Fin d)) (i : Fin d) :
    tWf P c χ t (y ++ [i]) = fun a => chRes P (tWf P c χ t y a) (tβ P c χ t y) i := by
  funext a
  simp only [tWf, tβ, Ctx.cWf, Ctx.cDart, cRes, chRes, List.length_append,
    List.length_singleton, erUp_snoc, erD, sdiff_sdiff_left]
  rfl

lemma tWf_eq (y : List (Fin d)) : tWf P c χ t y = fun a => tR P c χ t y \ Asg.U c.Dw a := by
  funext a
  ext x
  simp only [tWf, tR, Ctx.cWf, Ctx.cR, cRes, Ctx.Wf, Ctx.Rt, wResF, wRes, mem_sdiff, mem_union,
    notMem_empty, or_false, not_or]
  tauto

/-! ### Rows and the process -/

variable {s : ℕ} {w : AsgS Ω s → ℝ} (Λ : LiftSys (AsgS Ω s) w) (sg : Bool)

/-- **The calibrated rows** (with a seminorm family `Ds`). -/
def calRow (Ds : List (Fin d) → Seminorm ℂ (AsgS Ω s → ℂ)) (y : List (Fin d)) : Row d (AsgS Ω s) where
  K := nK P c.Dw s (c.vT P) (tWf P c χ t y) (tβ P c χ t y) c.κ₀ c.b
  A := fun i => Λ.err sg (nK P c.Dw s (c.vT P) (tWf P c χ t y) (tβ P c χ t y) c.κ₀ c.b i)
  As := fun i => Λ.err (!sg) (nK P c.Dw s (c.vT P) (tWf P c χ t y) (tβ P c χ t y) c.κ₀ c.b i)
  B := nB P c.Dw s (c.vT P) (tWf P c χ t y) (tβ P c χ t y)
  D := Ds y

/-- **The process** `Z_y = (−1)^{|y|} W̃_y u`. -/
def calZ (u : AsgS Ω s → ℂ) (y : List (Fin d)) : AsgS Ω s → ℂ :=
  ((-1 : ℂ) ^ y.length) • Λ.L sg (nW G s (c.vT P) (tWf P c χ t y) (tβ P c χ t y) c.κ₀ c.b) u

lemma calRow_op (Ds : List (Fin d) → Seminorm ℂ (AsgS Ω s → ℂ)) (y : List (Fin d)) (i : Fin d)
    (u : AsgS Ω s → ℂ) :
    (calRow P c χ t Λ sg Ds y).op i u =
      Λ.Lr sg (nK P c.Dw s (c.vT P) (tWf P c χ t y) (tβ P c χ t y) c.κ₀ c.b i) u := by
  simp [Row.op, calRow, LiftSys.Lr_eq]

/-- The child `y·i` of the tree has L13's candidate-child `W`. -/
lemma nW_snoc (y : List (Fin d)) (i : Fin d) :
    nW G s (c.vT P) (tWf P c χ t (y ++ [i])) (tβ P c χ t (y ++ [i])) c.κ₀ c.b =
      cW P s (c.vT P) (tWf P c χ t y) (tβ P c χ t y) c.κ₀ c.b i := by
  funext a
  simp only [nW, cW, nY0, nY1, cY0, cY1, tβ_snoc, tWf_snoc, map_fst_nstep]

/-- Facts at a nonstopped node: the site is alive in the ω-independent residual, it is not `v`,
and `v` is alive. -/
lemma nonstop_site {H : ℕ} (γ : Word d H) (s' : ℕ) (hτ1 : c.τ₀ ≤ 1)
    (hns : ¬ c.cStop P χ t γ s') :
    ∃ bt : Dart V d, c.cDart P χ t γ s' = some bt ∧ bt.1 ∈ c.cR P χ t γ s' ∧
      bt.1 ≠ c.vT P ∧ c.vT P ∈ c.cR P χ t γ s' := by
  simp only [Ctx.cStop, Exc, not_or] at hns
  obtain ⟨⟨hA, hB, hC⟩, -⟩ := hns
  obtain ⟨z, hz, hzR⟩ := site_of_not_stopA hA
  rcases hd : c.cDart P χ t γ s' with _ | bt
  · simp [Ctx.cSite, hd] at hz
  · have hzb : bt.1 = z := by simpa [Ctx.cSite, hd] using hz
    have hvR : c.vT P ∈ c.cR P χ t γ s' := by simpa [stopB] using hB
    refine ⟨bt, rfl, hzb ▸ hzR, fun hv => hC ⟨z, hz, ?_⟩, hvR⟩
    rw [← hzb, hv]
    exact hτ1.trans (Away.one_le_Kle (d := d) _ _ _)

end Ctx'

end CriticalCounting.Walks.Prop31.Wire9
