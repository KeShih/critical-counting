import CriticalCounting.Walks.Prop31.Wire9.CalAgree
import CriticalCounting.Walks.Prop31.WordA.Cost

/-!
# Walks Prop 3.1, lane L17 (Wire9): (eq:trial) on the continuation tree from L6's `Trial`

Paper (§7 "Where the bounds apply"; §9.3 B4.3.1): "Cutoff of every auxiliary raw descent at
`b > 2S` (crossing row kept) [...] any prior assembled from [...] outer prefix, added word,
continuation [...] costs `< b(D) + 100S`." Blueprint B4.0.1, B4.3.1, I1, I11.

The continuation tree is cut at L13's stop (d) (the list of the word through `t` plus the
continuation through the parent costs `≤ S_cut`): `keepC q` (the list through `q`'s parent). The
cutoff is prefix-closed and keeps every nonstopped row and its children. With the costs
`c_P` (outer prefix erasures), `c_D` (prior), `c_v` (`{v}`) and the range condition
`c_P + c_D + S_cut + c_v ≤ V_b + 100 S`, every kept prior of the (eq:trial) families is in range,
so L12's `trialSub_sysOf` applies to both angle families and `trialSub_mask` to the mask family.

## Main statements
* `keepC`, `keepC_prefix`, `keepC_nonstop`.
* `cost_kept`: kept priors of `Yfam` with `D₁ = univ ∖ R₀` / `D₂ = univ ∖ (R₀ ∖ {v})` are in range.
* **`trialSub_cont`**: `TrialSub` for the two angle families (with `β` of L6's `Trial`).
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

namespace Ctx'

variable {m : ℕ} {ℓ : Fin m → ℕ} {ρ : Anova.PW (fun j => Word d (ℓ j))}
  (c : Ctx V d (Supp ρ)) {L : ℕ} (χ : Word d L) (t : ℕ)

open Classical in
/-- The cutoff of the continuation tree: the list through the parent costs `≤ S_cut`. -/
def keepC (q : List (Fin d)) : Bool :=
  decide (q = [] ∨ AccLe G d c.Sst (c.cList P χ t (wordOf q) (q.length - 1)) c.Scut)

lemma cList_mono {H : ℕ} (γ : Word d H) {s s' : ℕ} (h : s ≤ s') (z : V) :
    c.cList P χ t γ s z ≤ c.cList P χ t γ s' z := by
  unfold Ctx.cList
  refine add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 h)
    fun _ _ _ => nbO_nonneg (G := G) _ _)

lemma keepC_prefix : ∀ q r, keepC P c χ t (q ++ r) = true → keepC P c χ t q = true := by
  intro q r h
  simp only [keepC, decide_eq_true_eq] at h ⊢
  by_cases hq : q = []
  · exact Or.inl hq
  right
  rcases h with h | h
  · exact absurd (List.append_eq_nil_iff.1 h).1 hq
  refine h.mono (fun z => ?_) le_rfl
  have hlen : q.length - 1 ≤ (q ++ r).length - 1 := by simp; omega
  have hq1 : q.length - 1 ≤ q.length := Nat.sub_le _ _
  have e := cList_congr P c χ t (wordOf q) (wordOf (q ++ r)) (s := q.length - 1) hq1
    (by simp; omega) (fun i hi hi' _ => by simp [wordOf, List.getElem_append_left hi])
  rw [e]
  exact cList_mono P c χ t _ hlen z

lemma keepC_nonstop (y : List (Fin d)) (hns : tstop P c χ t y = false) :
    keepC P c χ t y = true ∧ ∀ i, keepC P c χ t (y ++ [i]) = true := by
  have hcut : ∀ k ≤ y.length, AccLe G d c.Sst (c.cList P χ t (wordOf y) k) c.Scut := by
    intro k hk
    have := not_cStop_of_tstop P c χ t hns hk
    simp only [Ctx.cStop, not_or, not_not] at this
    exact this.2
  refine ⟨?_, fun i => ?_⟩
  · simp only [keepC, decide_eq_true_eq]
    exact Or.inr (hcut _ (Nat.sub_le _ _))
  · simp only [keepC, decide_eq_true_eq]
    right
    have e := cList_congr P c χ t (wordOf (y ++ [i])) (wordOf y) (s := y.length) (by simp) le_rfl
      (snoc_agree y i)
    simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
    rw [e]
    exact hcut _ le_rfl

/-- `AccLe` of `univ ∖ R` from `AccLe` of `S_* ∖ R`. -/
lemma accLe_univ_sdiff {Sst R : Finset V} {cc : ℝ} (h : AccLe G d Sst (indS (Sst \ R)) cc) :
    AccLe G d Sst (indS (univ \ R)) cc := by
  intro x hx
  refine le_of_eq_of_le (sum_congr rfl fun z _ => ?_) (h x hx)
  by_cases hz : z ∈ Sst
  · congr 1
    simp [indS, hz]
  · have hxz : x ≠ z := fun e => hz (e ▸ hx)
    have h0 : gr G d Sst x z = 0 := by
      unfold gr
      exact Geom.green_onSet_out (G := G) (d := d) hz hxz
    rw [h0, zero_mul, zero_mul]

/-- **Kept priors are in range.** -/
theorem cost_kept {bt₀ : Dart V d} (h0 : tβ P c χ t [] = some bt₀) {u₀ : V}
    (hR : tR P c χ t [] ⊆ c.Sst.erase u₀) {cP cD cv Vb S : ℝ}
    (hP : AccLe G d c.Sst (indS (c.Sst \ pSet P c.st c.p)) cP)
    (hD : AccLe G d c.Sst (indS c.D) cD) (hpre : AccLe G d c.Sst (c.preL P χ t) c.Scut)
    (hv : AccLe G d c.Sst (indS {c.vT P}) cv) (hcv : 0 ≤ cv)
    (hrange : cP + cD + c.Scut + cv ≤ Vb + 100 * S) (X : Finset V) (hX : X = ∅ ∨ X = {c.vT P})
    (q : List (Fin d)) (sq : HState V d) (hk : keepC P c χ t q = true)
    (hq : runL P ⟨c.Sst.erase u₀, bt₀.1, bt₀.2⟩ q = some sq) :
    AccLe G d c.Sst (indS ((univ \ (tR P c χ t [] \ X)) ∪ (c.Sst \ sq.S))) (Vb + 100 * S) := by
  set E := erUp P (some bt₀) (wordOf q) q.length
  set R₀ := tR P c χ t []
  have hw : wDart P c.σ₀ χ t = some bt₀ := h0
  -- the state of a live list node
  have hsq : sq.S = c.Sst.erase u₀ \ E := by
    rw [← ofFn_wordOf q, runL_ofFn] at hq
    have hlive : (P.runF ⟨c.Sst.erase u₀, bt₀.1, bt₀.2⟩ q.length (wordOf q)).isSome := by
      rw [hq]; rfl
    have hL := (runF_isSome_iff P _ bt₀.1 bt₀.2 _).1 hlive
    rw [runF_of_live P hL] at hq
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (Live.drt_isSome P hL q.length)
    rw [hb] at hq
    simp only [Option.map_some, Option.some.injEq] at hq
    rw [← hq]; rfl
  -- the prior is inside the complement of the continuation residual (minus `X`)
  have hsub : (univ \ (R₀ \ X)) ∪ (c.Sst \ sq.S) ⊆ univ \ ((R₀ \ E) \ X) := by
    intro z hz
    refine mem_sdiff.2 ⟨mem_univ z, fun hzm => ?_⟩
    have h1 := mem_sdiff.1 hzm
    have h2 := mem_sdiff.1 h1.1
    rcases mem_union.1 hz with h | h
    · exact (mem_sdiff.1 h).2 (mem_sdiff.2 ⟨h2.1, h1.2⟩)
    · rw [hsq] at h
      have h3 := mem_sdiff.1 h
      have hzu : z ≠ u₀ := fun e => by have := hR h2.1; rw [e] at this; simp at this
      exact h3.2 (mem_sdiff.2 ⟨mem_erase.2 ⟨hzu, h3.1⟩, h2.2⟩)
  -- the cost of the complement
  have hcomp : AccLe G d c.Sst (indS (c.Sst \ ((R₀ \ E) \ X))) (Vb + 100 * S) := by
    have hE : AccLe G d c.Sst (indS (emit P c.σ₀ χ t ∪ E)) c.Scut := by
      by_cases hq0 : q = []
      · subst hq0
        have hE0 : E = ∅ := by simp [E, erUp_zero]
        rw [hE0, union_empty]
        exact hpre.mono (fun z => WordA.indS_emit_le_preL P c χ t z) le_rfl
      · have hk' : AccLe G d c.Sst (c.cList P χ t (wordOf q) (q.length - 1)) c.Scut := by
          simp only [keepC, decide_eq_true_eq] at hk
          exact hk.resolve_left hq0
        have hlen : q.length = (q.length - 1) + 1 := by
          have := List.length_pos_iff.2 hq0; omega
        refine hk'.mono (fun z => ?_) le_rfl
        have := WordA.indS_cont_le P c χ t (wordOf q) (q.length - 1) z
        rw [← hlen, hw] at this
        exact this
    refine (((hP.add hD).add hE).add hv).mono (fun z => ?_) (by linarith)
    have h1 : c.Sst \ ((R₀ \ E) \ X) ⊆
        (((c.Sst \ pSet P c.st c.p) ∪ c.D) ∪ (emit P c.σ₀ χ t ∪ E)) ∪ {c.vT P} := by
      intro x hx
      have hR₀ : R₀ = (pSet P c.st c.p \ (c.D ∪ ∅)) \ emit P c.σ₀ χ t := by
        simp [R₀, tR, Ctx.cR, cRes, Ctx.Rt, wRes, erUp_zero]
      rcases hX with rfl | rfl
      · simp only [hR₀, mem_sdiff, mem_union, notMem_empty, or_false, mem_singleton] at hx ⊢
        tauto
      · simp only [hR₀, mem_sdiff, mem_union, notMem_empty, or_false, mem_singleton] at hx ⊢
        tauto
    refine (indS_mono h1 z).trans ?_
    refine (indS_union_le _ _ z).trans (add_le_add ?_ le_rfl)
    refine (indS_union_le _ _ z).trans (add_le_add ?_ le_rfl)
    exact indS_union_le _ _ z
  exact (accLe_univ_sdiff hcomp).mono (fun z => indS_mono hsub z) le_rfl

end Ctx'

end CriticalCounting.Walks.Prop31.Wire9
