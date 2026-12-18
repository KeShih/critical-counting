import CriticalCounting.Walks.Prop31.Top.ScaleTail
import CriticalCounting.Walks.Prop31.Top.Comp

/-!
# Walks/Prop31/Top/Ident: the components as inclusion–exclusion of conditional expectations

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §4,
"The projections" (`paper/critical-counting-walks.tex`, l. 377–379); blueprint
`blueprint/B1-sec4.md`, "I-L1":

> For a dyadic interval `I` of at least two steps, let `E_I` integrate out the strict interior
> given all other states under the nominal law. … Pad to a power of two by repeating the terminal
> state without further erasures.

This file identifies the objects in `ScaleTail` with the blueprint's formulation, in which `E_I`
is the conditional expectation given the darts outside the strict interior (no letter
resampling, no operator algebra).

* `condS R g`: the conditional expectation of `g` given the states at the positions of `R`
  (uniform words); `condD a b = condS (a, b)ᶜ` (`condD_eq_condS`).
* `act_prod_eq_condS`: for a function `g` of the states, the product of the interval projections
  over any subset `S` of a laminar family is `condS (⋃_{i ∈ S} (lo i, hi i))ᶜ g`.
* `act_comp_eq_condS`: hence the component with active set `B ⊆ 𝓙` is the inclusion–exclusion
  `∑_{C ⊆ B} (−1)^{|C|} condS (⋃_{i ∈ C ∪ (𝓙 \ B)} (lo i, hi i))ᶜ g`.
* `tailMass_eq_condS`: the quantity bounded in `ScaleTail`, written in this form.
* Padding: `relD_clamp` (the nominal chain is clamped at `t`, so conditioning sets that agree
  below `t` and both contain a position `≥ t` give the same conditional expectation);
  `relD_pad`, `relD_pad_ge`: for a padded dyadic interval `[l, r]`, conditioning outside
  `(l, r)` is conditioning outside the truncated `(l, min r t)`, and on all darts if `l ≥ t`
  (then `E_I` is the identity on functions of the darts, `condS_univ`).  Together with
  `relD_clamp` for unions of interiors this identifies the blueprint's padded one-scale
  decomposition with the truncated one used here: padded intervals with `l ≥ t` or with empty
  truncated interior only add positions `≥ t`, so they act as the identity and every component
  active on one of them vanishes.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Prop31.Top

open Finset CriticalCounting CriticalCounting.Walks.HardCore
open scoped IsMulCommutative

/-- Characterization of the average: an `r`-invariant `h` with the same integrals as `g` against
every `r`-invariant test function is the average of `g`. -/
lemma avg_char {Ω : Type*} [Fintype Ω] {r : Ω → Ω → Prop} [DecidableRel r]
    (hr : Equivalence r) {g h : Ω → ℂ} (hinv : ∀ w v, r w v → h v = h w)
    (hsum : ∀ k : Ω → ℂ, (∀ w v, r w v → k v = k w) → ∑ w, k w * h w = ∑ w, k w * g w) :
    h = avg r g := by
  funext w
  have hk := hsum (fun v => if r w v then 1 else 0) (by
    intro u v huv
    have : r w v ↔ r w u := ⟨fun h' => hr.trans h' (hr.symm huv), fun h' => hr.trans h' huv⟩
    simp only [this])
  simp only [ite_mul, one_mul, zero_mul] at hk
  rw [← sum_filter, ← sum_filter] at hk
  have hconst : ∑ v ∈ univ.filter (r w), h v = #(univ.filter (r w)) * h w := by
    rw [sum_congr rfl fun v hv => hinv w v (mem_filter.1 hv).2, sum_const, nsmul_eq_mul]
  have hne := card_cls_ne hr w
  unfold cls at hne
  unfold avg cls
  rw [← hk, hconst]
  field_simp

/-- The Möbius expansion of the active factors, applied to a function. -/
lemma CommFam.act_prod_one_sub {ι Ω : Type*} [Fintype Ω] [DecidableEq ι] (F : CommFam ι Ω)
    (B : Finset ι) (y : F.Alg) (g : Ω → ℂ) :
    F.act ((∏ i ∈ B, (1 - F.el i)) * y) g
      = ∑ C ∈ B.powerset, ((-1 : ℂ) ^ #C) • F.act ((∏ i ∈ C, F.el i) * y) g := by
  induction B using Finset.induction_on generalizing y with
  | empty => simp
  | insert J B hJB ih =>
    have e1 : (∏ i ∈ insert J B, (1 - F.el i)) * y
        = (∏ i ∈ B, (1 - F.el i)) * y - (∏ i ∈ B, (1 - F.el i)) * (F.el J * y) := by
      rw [prod_insert hJB]; ring
    rw [e1, CommFam.act_sub, ih, ih, sum_powerset_insert hJB, sub_eq_add_neg,
      ← sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun C hC => ?_
    have hJC : J ∉ C := fun h => hJB (mem_powerset.1 hC h)
    have e2 : (∏ i ∈ insert J C, F.el i) * y = (∏ i ∈ C, F.el i) * (F.el J * y) := by
      rw [prod_insert hJC]; ring
    rw [e2, card_insert_of_notMem hJC, pow_succ, mul_neg_one, neg_smul]

namespace Driven

variable {α β ι : Type*} [Fintype α] [DecidableEq α] [DecidableEq β] [DecidableEq ι] {t : ℕ}
  (D : Driven α β t) {lo hi : ι → ℕ} (hle : ∀ i, lo i ≤ hi i)
  (hlam : ∀ i j, Lam (lo i) (hi i) (lo j) (hi j))

/-- The conditional expectation given the states at the positions of `R` (uniform words). -/
def condS (R : Set ℕ) (g : (Fin t → α) → ℂ) : (Fin t → α) → ℂ :=
  @avg _ _ (D.relD R) (Classical.decRel _) g

lemma condD_eq_condS (a b : ℕ) : D.condD a b = D.condS (Set.Ioo a b)ᶜ := rfl

/-- Conditioning on all states fixes functions of the states. -/
lemma condS_univ {g : (Fin t → α) → ℂ} (hg : D.DepOn Set.univ g) : D.condS Set.univ g = g :=
  @avg_of_inv _ _ _ (Classical.decRel _) (D.relD_equiv _) _ fun w v hwv =>
    hg v w fun j _ => hwv j trivial

/-- **Products of interval projections are conditional expectations** (on functions of the
states). -/
theorem act_prod_eq_condS (S : Finset ι) {g : (Fin t → α) → ℂ} (hg : D.DepOn Set.univ g) :
    (D.fam lo hi hle hlam).act (∏ i ∈ S, (D.fam lo hi hle hlam).el i) g
      = D.condS (Uni lo hi S)ᶜ g := by
  set F := D.fam lo hi hle hlam with hF
  have hdep := D.dep_prod_el hle hlam S (R₀ := Set.univ) (fun _ _ => ⟨trivial, trivial⟩) hg
  have key : ∀ (S : Finset ι) (k : (Fin t → α) → ℂ), D.DepOn (Uni lo hi S)ᶜ k →
      ∑ w, k w * F.act (∏ i ∈ S, F.el i) g w = ∑ w, k w * g w := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro k _; simp
    | insert J S hJS ih =>
      intro k hk
      rw [prod_insert hJS, CommFam.act_mul, CommFam.act_el]
      show ∑ w, k w * D.E (lo J) (hi J) _ w = _
      have hkJ : D.E (lo J) (hi J) k = k := D.E_fix hk fun j hj => by
        by_contra hcon
        exact hj ⟨J, mem_insert_self _ _, by omega, by omega⟩
      have hsym := sum_avg_mul (D.rel_equiv (lo J) (hi J)) k (F.act (∏ i ∈ S, F.el i) g)
      rw [E_apply, ← hsym, ← E_apply, hkJ]
      refine ih k (hk.mono fun j hj hj' => hj ?_)
      obtain ⟨K, hK, h⟩ := hj'
      exact ⟨K, mem_insert_of_mem hK, h⟩
  unfold condS
  apply @avg_char _ _ _ (Classical.decRel _) (D.relD_equiv _)
  · intro w v hwv
    exact hdep v w fun j hj => hwv j hj.2
  · intro k hk
    exact key S k fun w v hwv => (hk w v fun j hj => (hwv j hj).symm).symm

/-- **The component as inclusion–exclusion of conditional expectations.** -/
theorem act_comp_eq_condS (𝓙 B : Finset ι) {g : (Fin t → α) → ℂ}
    (hg : D.DepOn Set.univ g) :
    (D.fam lo hi hle hlam).act ((D.fam lo hi hle hlam).comp 𝓙 B) g
      = ∑ C ∈ B.powerset, ((-1 : ℂ) ^ #C) • D.condS (Uni lo hi (C ∪ (𝓙 \ B)))ᶜ g := by
  unfold CommFam.comp
  rw [CommFam.act_prod_one_sub]
  refine sum_congr rfl fun C hC => ?_
  have hdis : Disjoint C (𝓙 \ B) := by
    rw [disjoint_left]
    intro x hxC hxJ
    exact (mem_sdiff.1 hxJ).2 (mem_powerset.1 hC hxC)
  rw [← prod_union hdis, D.act_prod_eq_condS hle hlam _ hg]

end Driven

/-! ### The interface quantity in conditional-expectation form -/

section Readout

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (st : HState V d)

/-- The quantity of `ScaleTail` with the blueprint's `E_I` (conditional expectations given the
darts outside the strict interiors). -/
theorem tailMass_eq_condS (hP : PortInj P) (t m Pa : ℕ) (f : (Fin d → ℂ) → ℂ) :
    tailMass P st t m Pa (rd P st t f) =
      nsq (∑ B ∈ (scale t m).powerset.filter (fun B => Pa < #B),
        ∑ C ∈ B.powerset, ((-1 : ℂ) ^ #C) •
          (nomChain P st t).condS (Driven.Uni (lo t) (hi t) (C ∪ (scale t m \ B)))ᶜ (rd P st t f))
        / (d : ℝ) ^ t := by
  rw [tailMass_eq]
  congr 2
  refine sum_congr rfl fun B _ => ?_
  exact (nomChain P st t).act_comp_eq_condS (lo_le_hi t) (lam t) _ _
    ((rd_dep P st hP f).mono (Set.subset_univ _))

/-! ### Padding by repeating the terminal state -/

variable {t : ℕ}

lemma ndart_clamp (w : Word d t) {j : ℕ} (hj : t ≤ j) : ndart P st w j = ndart P st w t := by
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j hj ih => rw [ndart_succ_of_ge P st w j hj, ih]

/-- Conditioning sets that agree below `t` and both contain a position `≥ t` give the same
relation (all positions `≥ t` carry the terminal dart). -/
lemma relD_clamp {R R' : Set ℕ} (h1 : ∀ j < t, j ∈ R ↔ j ∈ R') (h2 : ∃ j ∈ R, t ≤ j)
    (h3 : ∃ j ∈ R', t ≤ j) (w v : Word d t) :
    (nomChain P st t).relD R w v ↔ (nomChain P st t).relD R' w v := by
  have side : ∀ {R R' : Set ℕ}, (∀ j < t, j ∈ R ↔ j ∈ R') → (∃ j ∈ R, t ≤ j) →
      (nomChain P st t).relD R w v → (nomChain P st t).relD R' w v := by
    intro R R' h1 h2 h j hj
    simp only [nomChain_X] at h ⊢
    rcases Nat.lt_or_ge j t with hjt | hjt
    · exact h j ((h1 j hjt).2 hj)
    · obtain ⟨j₀, hj₀, ht₀⟩ := h2
      have := h j₀ hj₀
      simp only [nomChain_X] at this
      rw [ndart_clamp P st v hjt, ndart_clamp P st w hjt, ← ndart_clamp P st v ht₀,
        ← ndart_clamp P st w ht₀]
      exact this
  exact ⟨side h1 h2, side (fun j hj => (h1 j hj).symm) h3⟩

/-- A padded interval `[l, r]`: conditioning outside `(l, r)` is conditioning outside the truncated
interior `(l, min r t)` (the blueprint's padding `â_j = a_{min(j,t)}` is `ndart`). -/
lemma relD_pad (l r : ℕ) (w v : Word d t) :
    (nomChain P st t).relD (Set.Ioo l r)ᶜ w v ↔
      (nomChain P st t).relD (Set.Ioo l (min r t))ᶜ w v := by
  apply relD_clamp P st
  · intro j hj
    simp only [Set.mem_compl_iff, Set.mem_Ioo]
    constructor <;> intro h h' <;> apply h <;> constructor <;> omega
  · exact ⟨max r t, fun h => by simp only [Set.mem_Ioo] at h; omega, le_max_right _ _⟩
  · exact ⟨t, fun h => by simp only [Set.mem_Ioo] at h; omega, le_rfl⟩

/-- A padded interval `[l, r]` with `l ≥ t`: conditioning outside `(l, r)` is conditioning on all
darts (so `E_I` is the identity on functions of the darts, `condS_univ`). -/
lemma relD_pad_ge {l r : ℕ} (hl : t ≤ l) (w v : Word d t) :
    (nomChain P st t).relD (Set.Ioo l r)ᶜ w v ↔ (nomChain P st t).relD Set.univ w v := by
  apply relD_clamp P st
  · intro j hj
    simp only [Set.mem_compl_iff, Set.mem_Ioo, Set.mem_univ, iff_true]
    omega
  · exact ⟨l, fun h => by simp only [Set.mem_Ioo] at h; omega, hl⟩
  · exact ⟨t, trivial, le_rfl⟩

end Readout

end CriticalCounting.Walks.Prop31.Top
