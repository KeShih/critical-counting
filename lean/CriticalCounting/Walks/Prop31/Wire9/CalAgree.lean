import CriticalCounting.Walks.Prop31.Wire9.CalTHyp

/-!
# Walks Prop 3.1, lane L17 (Wire9): the rows agree with L12's (eq:trial) families

Blueprint B4.3.1 ("the continuation subtree below `ν` is a subtree of the (eq:trial) tree from
start `ν` with prior `A` (resp. `A ∪ {v}`), and the angle at a node equals the (eq:trial) angle
with prior `A` plus the emissions between `ν` and the node"); L16's device for B4.0.1: a residual
`R` is the start `⟨S_* ∖ {u₀}, y, ι⟩` with prior `univ ∖ R`.

The (eq:trial) families on the list tree of the continuation root `st₀ = ⟨S_* ∖ {u₀}, a_t, ι_t⟩`
(`u₀` the predecessor of `a_t`) are L12's `Yfam` with priors `D₁ = univ ∖ R₀`,
`D₂ = univ ∖ (R₀ ∖ {v})` (`R₀` the ω-independent residual of the word node `t`) and `Jfam`.

## Main statements
* `setId`: `((S' ∖ E) ∖ F) ∖ ((univ ∖ (R₀ ∖ X)) ∪ U) = (((R₀ ∖ E) ∖ U) ∖ F) ∖ X` for `R₀ ⊆ S'`.
* `runL_of_nonstop`: a nonstopped tree node is live from `st₀`, with state
  `⟨S' ∖ erUp, its dart⟩`.
* **`agree_of`**: `Agree` for `Yfam D₁`, `Yfam D₂`, `Jfam` when the cutoff `keep` keeps every
  nonstopped row and its children.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Wire9

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.Transport CriticalCounting.Walks.Prop31.Glue
  CriticalCounting.Walks.Prop31.Sec8

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d)

lemma setId {S' R₀ E F X U : Finset V} (h : R₀ ⊆ S') :
    ((S' \ E) \ F) \ ((univ \ (R₀ \ X)) ∪ U) = (((R₀ \ E) \ U) \ F) \ X := by
  ext z
  simp only [mem_sdiff, mem_union, mem_univ, true_and, not_or, not_not]
  constructor
  · rintro ⟨⟨⟨-, hE⟩, hF⟩, ⟨hR, hX⟩, hU⟩
    exact ⟨⟨⟨⟨hR, hE⟩, hU⟩, hF⟩, hX⟩
  · rintro ⟨⟨⟨⟨hR, hE⟩, hU⟩, hF⟩, hX⟩
    exact ⟨⟨⟨h hR, hE⟩, hF⟩, ⟨hR, hX⟩, hU⟩

/-- The angle of the child of a live list node through slot `i`, with a vacancy set `E'`, is
`angO` of any residual `T = (S ∖ er) ∖ E'` at the slot neighbour. -/
lemma angL_child (st₀ : HState V d) (p : List (Fin d)) (S : Finset V) (b : Dart V d) (i : Fin d)
    (E' T : Finset V) (hrun : runL P st₀ p = some ⟨S, b.1, b.2⟩)
    (hT : T = (S \ er P b i) \ E') :
    angL P st₀ (p ++ [i]) E' = angO G d T (slotNbO P (some b) i) := by
  unfold angL
  rw [runL_append, hrun, Option.bind_some, runL_cons, child_eq P ⟨S, b.1, b.2⟩ i]
  simp only [slotNbO, slotNb]
  rcases P.nbr b.1 (b.2.succAbove i) with _ | c'
  · rfl
  · simp only [Option.bind_some]
    split_ifs with h
    · simp [runL, angO, hT]
    · simp only [Option.bind_none, angO, hT, hcAngle]
      rw [if_neg]
      intro h'; exact h (mem_sdiff.1 h').1

namespace Ctx'

variable {m : ℕ} {ℓ : Fin m → ℕ} {σw : Fin m → Dart V d} {qw : Fin m → V}
  {ρ : Anova.PW (fun j => Word d (ℓ j))} {Sst : Finset V}
  (c : Ctx V d (Supp ρ)) {L : ℕ} (χ : Word d L) (t : ℕ)

lemma ofFn_wordOf (y : List (Fin d)) : List.ofFn (wordOf y) = y := List.ofFn_getElem

lemma tR_eq (y : List (Fin d)) {bt₀ : Dart V d} (h0 : tβ P c χ t [] = some bt₀) :
    tR P c χ t y = tR P c χ t [] \ erUp P (some bt₀) (wordOf y) y.length := by
  have hw : wDart P c.σ₀ χ t = some bt₀ := h0
  show c.Rt P χ t \ erUp P (wDart P c.σ₀ χ t) (wordOf y) y.length =
    (c.Rt P χ t \ erUp P (wDart P c.σ₀ χ t) (wordOf []) 0) \ erUp P (some bt₀) (wordOf y) y.length
  rw [hw, erUp_zero, sdiff_empty]

/-- **A nonstopped node is live from the continuation root**, with its state. -/
lemma runL_of_nonstop (hτ1 : c.τ₀ ≤ 1) {bt₀ : Dart V d} (h0 : tβ P c χ t [] = some bt₀) {u₀ : V}
    (hR : tR P c χ t [] ⊆ Sst.erase u₀) (y : List (Fin d)) (hns : tstop P c χ t y = false) :
    ∃ b : Dart V d, tβ P c χ t y = some b ∧
      runL P ⟨Sst.erase u₀, bt₀.1, bt₀.2⟩ y =
        some ⟨Sst.erase u₀ \ erUp P (some bt₀) (wordOf y) y.length, b.1, b.2⟩ := by
  have hns' : tstop P c χ t ([] ++ List.ofFn (wordOf y)) = false := by
    rw [List.nil_append, ofFn_wordOf]; exact hns
  have hL := (live_below P c χ t hτ1 [] h0 (wordOf y) hns').mono P hR
  have hrun := runF_of_live P hL
  have hd : tβ P c χ t y = drt P (some bt₀) (wordOf y) y.length := by
    have hw : wDart P c.σ₀ χ t = some bt₀ := h0
    simp [tβ, Ctx.cDart, hw]
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (Live.drt_isSome P hL y.length)
  refine ⟨b, hd.trans hb, ?_⟩
  conv_lhs => rw [← ofFn_wordOf y]
  rw [runL_ofFn, hrun, hb]
  rfl

variable (Dw : ∀ j, Supp ρ j → Finset V) (s : ℕ)

/-- **Agreement with L12's (eq:trial) families.** -/
theorem agree_of (hτ1 : c.τ₀ ≤ 1) (hDw : c.Dw = Dw) {bt₀ : Dart V d}
    (h0 : tβ P c χ t [] = some bt₀) {u₀ : V} (hR : tR P c χ t [] ⊆ Sst.erase u₀)
    (keep : List (Fin d) → Bool)
    (hkeep : ∀ y, tstop P c χ t y = false → keep y = true ∧ ∀ i, keep (y ++ [i]) = true) :
    Agree P c χ t
      (Yfam P Dw ⟨Sst.erase u₀, bt₀.1, bt₀.2⟩ (univ \ tR P c χ t []) keep s)
      (Yfam P Dw ⟨Sst.erase u₀, bt₀.1, bt₀.2⟩ (univ \ (tR P c χ t [] \ {c.vT P})) keep s)
      (Jfam P Dw ⟨Sst.erase u₀, bt₀.1, bt₀.2⟩ ∅ keep s) := by
  intro y hns
  obtain ⟨b, hb, hrun⟩ := runL_of_nonstop P c χ t hτ1 h0 hR y hns
  obtain ⟨hky, hkc⟩ := hkeep y hns
  have hR' := tR_eq P c χ t y h0
  set E := erUp P (some bt₀) (wordOf y) y.length
  set R₀ := tR P c χ t []
  have hW : ∀ a, tWf P c χ t y a = tR P c χ t y \ Asg.U c.Dw a := fun a => by rw [tWf_eq]
  have hchild : ∀ i, runL P ⟨Sst.erase u₀, bt₀.1, bt₀.2⟩ (y ++ [i]) =
      P.child ⟨Sst.erase u₀ \ E, b.1, b.2⟩ i := by
    intro i
    rw [runL_append, hrun, Option.bind_some, runL_cons]
    rcases P.child ⟨Sst.erase u₀ \ E, b.1, b.2⟩ i with _ | c' <;> rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext a
    simp only [Yfam, hky, if_true, angL, hrun, nY0, hb, Option.map_some, angO, hW, hR', hDw]
    congr 1
    have := setId (S' := Sst.erase u₀) (R₀ := R₀) (E := E) (F := ∅) (X := ∅) (U := Asg.U Dw a.1) hR
    simp only [sdiff_empty] at this
    exact this.symm
  · funext a
    simp only [Yfam, hky, if_true, angL, hrun, nY1, hb, Option.map_some, angO, hW, hR', hDw]
    congr 1
    have := setId (S' := Sst.erase u₀) (R₀ := R₀) (E := E) (F := ∅) (X := {c.vT P})
      (U := Asg.U Dw a.1) hR
    rw [sdiff_empty, sdiff_empty] at this
    rw [← sdiff_singleton_eq_erase]
    exact this.symm
  · intro i
    funext a
    simp only [Yfam, hkc i, if_true]
    rw [angL_child P _ y _ b i _ _ hrun rfl]
    simp only [cY0, hb]
    congr 1
    have hs := setId (S' := Sst.erase u₀) (R₀ := R₀) (E := E) (F := er P b i) (X := ∅)
      (U := Asg.U Dw a.1) hR
    rw [sdiff_empty, sdiff_empty] at hs
    rw [hs]
    simp only [chRes, erD, erO, hW, hR', hDw]
  · intro i
    funext a
    simp only [Yfam, hkc i, if_true]
    rw [angL_child P _ y _ b i _ _ hrun rfl]
    simp only [cY1, hb]
    congr 1
    have hs := setId (S' := Sst.erase u₀) (R₀ := R₀) (E := E) (F := er P b i) (X := {c.vT P})
      (U := Asg.U Dw a.1) hR
    rw [hs, sdiff_singleton_eq_erase]
    simp only [chRes, erD, erO, hW, hR', hDw]
  · funext a
    simp only [Jfam, hky, if_true, hrun, maskS, nJ, hb, empty_union, hDw]

end Ctx'

end CriticalCounting.Walks.Prop31.Wire9
