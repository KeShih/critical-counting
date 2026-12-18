import CriticalCounting.Walks.Prop31.Join.Emit

/-!
# Join/JoinBound: (eq:join) and its weighted form (paper §8; B3 S8.29–S8.30)

Paper (`critical-counting-walks.tex`, §8, "Joining two paths"):

> For a prefix `p : x → v` let `U_p` be the lifted change at a fixed directed site `y` from deleting
> `v`, retaining the earlier emissions of `p` and any common fixed restrictions. We obtain
> `Σ_v Σ_{p : x → v} P(p) ‖U_p u‖² ⪯ (G(x,y) + nδ) ‖u‖²`                               (eq:join)
> Indeed put `A_p = ‖U_p u‖²/(h_p + δ)` with `h_p` the residual Green entry as in Lemma 8.1. For
> good prefixes the individual bound controls the `δ` terms since each length has mass at most
> one. Expand `h_p` into paths from `v` to `y`. Joining one to `p` gives a vertex-simple word …
> For a fixed word the sum of `A_p` over its admitted splits is bounded by (eq:sharing). … On
> exceptional words use the individual bound and at most `n` splits, and on exceptional prefixes
> use the crude bound. This proves (eq:join). In the expanded sum one may multiply the split sum by
> any common nonnegative function of the joined word, with the same exceptional estimates for
> factors of size `e^{O(L²)}`.

Blueprint B3 **S8.29** (proof (i) bad prefixes: crude bound; (ii) good prefixes, `δ`-part:
individual bound and mass `≤ 1` per length; (iii) `h_p`-part: S8.28 and Lemma 8.1 on good joined
words, individual bound and `≤ n` splits on bad ones) and **S8.30** (weighted split sum).

## Lean

Setting: port numbering `P` with `PortInj P`, start state `s₀` (blueprint `⟨univ, x, ι⟩`), common
fixed prior `D₀`, fixed directed site `y`. `Uf D z` is the squared norm `‖(Ỹ^{D∪{z}}_y − Ỹ^D_y)u‖²`
(abstract; see `Emit.lean`), so `‖U_p u‖² = Uf (V ∖ (S_p ∖ D₀)) v_p`. Hypotheses, all explicit:

* `Lemma81Hyp G d Uf GoodI GoodW (D₀ ∪ (V ∖ s₀.S)) y δ ε CI M` (Lemma 8.1 + individual bound);
* `hcr : ∀ D z, Uf D z ≤ Ccr` — the crude bound (I-Lift(d): `Ccr = (2A₀e^{CL²})²‖u‖²`);
* `hbadP`: raw mass of tree words that are not `GoodI` is `≤ εP` (I-51(b): `≤ n e^{-10L⁴}`);
* `hbadW`: `Σ_{ω ∈ SP(x,y), ¬GoodW} d^{-|ω|} ≤ εW` (I-51(b), I-52);
* `0 < δ`, `ε ≤ δ` (`e^{-10L⁴} ≤ e^{-L²}`), `0 ≤ CI`, `0 ≤ M`, `Uf ≥ 0`.

Results:

* **`join_bound`** (S8.29, explicit error terms):
  `Σ_{p ∈ T} d^{-|p|} ‖U_p u‖² ≤ M·G(x,y) + Ccr·εP + |V|·CI·(εW + δ)`.
* **`join_bound_paper`** ((eq:join) in the paper's form): if moreover `Ccr·εP ≤ δ` and `CI·εW ≤ δ`,
  `Σ_{p ∈ T} d^{-|p|} ‖U_p u‖² ≤ M·G(x,y) + (|V|+1)(1+CI)·δ`; with `M = P₈‖u‖²`,
  `CI = C_I‖u‖²` this is `⪯ (G(x,y) + nδ)‖u‖²`.
* **`join_weighted`** (S8.30): for `0 ≤ φ ≤ Φ` on joined words,
  `Σ_{p good} d^{-|p|} A_p Σ_π d^{-|π|} φ(p·π) ≤ M Σ_{ω good} d^{-|ω|} φ(ω) + Φ·|V|·CI·εW`.
* `sum_tree_wt_le`: `Σ_{p ∈ T} d^{-|p|} ≤ |V|` (each length has mass at most one).

## Deviations

* `|V|` (number of vertices of the current graph) in place of the paper's `n`, and `(|V|+1)δ`
  terms in `join_bound_paper` (B3 states `(n+2)δ`).
* All operator facts (lift, crude bound, Lemma 8.1) are hypotheses on the abstract `Uf`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Prop31.Join

open Finset CriticalCounting CriticalCounting.Walks.HardCore
open CriticalCounting.HardCore.Walk CriticalCounting.HardCore.Geometry

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} {P : PortNumbering G d} {s₀ : HState V d}

/-- Each length has mass at most one: `Σ_{p ∈ T} d^{-|p|} ≤ |V|`. -/
lemma sum_tree_wt_le : ∑ p ∈ tree P s₀, ((d : ℝ) ^ p.1)⁻¹ ≤ Fintype.card V := by
  rw [tree, sum_sigma]
  calc ∑ t ∈ range (Fintype.card V), ∑ _w ∈ univ.filter (Live P s₀ t), ((d : ℝ) ^ t)⁻¹
      ≤ ∑ _t ∈ range (Fintype.card V), (1 : ℝ) := by
        refine sum_le_sum fun t _ => ?_
        calc ∑ _w ∈ univ.filter (Live P s₀ t), ((d : ℝ) ^ t)⁻¹
            ≤ ∑ _w : Word d t, ((d : ℝ) ^ t)⁻¹ :=
              sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
          _ = (d : ℝ) ^ t * ((d : ℝ) ^ t)⁻¹ := by simp
          _ ≤ 1 := by
              rcases eq_or_ne ((d : ℝ) ^ t) 0 with h | h
              · rw [h]; simp
              · rw [mul_inv_cancel₀ h]
    _ = Fintype.card V := by simp

variable {D₀ : Finset V} {y : V} {Uf : Finset V → V → ℝ} {GoodI GoodW : List V → Prop}
  [DecidablePred GoodI] [DecidablePred GoodW] {δ ε CI M : ℝ}

/-- The individual bound gives `A_p ≤ CI` at good tree words (`ε ≤ δ`). -/
lemma A_le_CI (hinj : PortInj P)
    (hH : Lemma81Hyp G d Uf GoodI GoodW (D₀ ∪ (univ \ s₀.S)) y δ ε CI M)
    (hδ : 0 < δ) (hεδ : ε ≤ δ) (hCI : 0 ≤ CI)
    {p : Σ t, Word d t} (hp : p ∈ tree P s₀) (hg : GoodI (vlist P s₀ p.1 p.2).reverse) :
    Uf (univ \ resSet P s₀ D₀ p) (vx P s₀ p) / (resG G d (resSet P s₀ D₀ p) (vx P s₀ p) y + δ)
      ≤ CI := by
  have hpos : 0 < resG G d (resSet P s₀ D₀ p) (vx P s₀ p) y + δ := by
    have := resG_nonneg (G := G) (d := d) (resSet P s₀ D₀ p) (vx P s₀ p) y; linarith
  rw [div_le_iff₀ hpos]
  refine (individual_tree hinj hH hp hg).trans ?_
  exact mul_le_mul_of_nonneg_left (by linarith) hCI

/-- The split sum restricted to good prefixes, at one joined word. -/
lemma split_sum_le (hinj : PortInj P)
    (hH : Lemma81Hyp G d Uf GoodI GoodW (D₀ ∪ (univ \ s₀.S)) y δ ε CI M)
    (hδ : 0 < δ) (hεδ : ε ≤ δ) (hCI : 0 ≤ CI)
    {ω : List V} (hω : ω ∈ pathsIn G univ s₀.x y) :
    ∑ p ∈ splits P s₀ D₀ ω, (if GoodI (vlist P s₀ p.1 p.2).reverse then
        Uf (univ \ resSet P s₀ D₀ p) (vx P s₀ p) / (resG G d (resSet P s₀ D₀ p) (vx P s₀ p) y + δ)
        else 0)
      ≤ if GoodW ω.reverse then M else Fintype.card V * CI := by
  rw [← sum_filter (fun p : Σ t, Word d t => GoodI (vlist P s₀ p.1 p.2).reverse)]
  split_ifs with hg
  · exact sharing_splits hinj hH hω hg _
  · calc _ ≤ ∑ _p ∈ (splits P s₀ D₀ ω).filter (fun p => GoodI (vlist P s₀ p.1 p.2).reverse), CI := by
          refine sum_le_sum fun p hp => ?_
          obtain ⟨hps, hpg⟩ := mem_filter.mp hp
          exact A_le_CI hinj hH hδ hεδ hCI (split_mem hω hps).1 hpg
      _ ≤ Fintype.card V * CI := by
          rw [sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ hCI
          have h1 := (card_filter_le (splits P s₀ D₀ ω)
            (fun p : Σ t, Word d t => GoodI (vlist P s₀ p.1 p.2).reverse)).trans
            (card_splits_le (D₀ := D₀) (s₀ := s₀) hinj ω)
          have h2 := (mem_SP.mp (mem_pathsIn.mp hω).1).2.1.length_le_card
          exact_mod_cast h1.trans h2

/-- **S8.29 ((eq:join)) with explicit error terms**:
`Σ_{p ∈ T} d^{-|p|} ‖U_p u‖² ≤ M·G(x,y) + Ccr·εP + |V|·CI·(εW + δ)`. -/
theorem join_bound (hinj : PortInj P)
    (hH : Lemma81Hyp G d Uf GoodI GoodW (D₀ ∪ (univ \ s₀.S)) y δ ε CI M)
    (hδ : 0 < δ) (hεδ : ε ≤ δ) (hCI : 0 ≤ CI) (hM : 0 ≤ M)
    (hU0 : ∀ D z, 0 ≤ Uf D z) {Ccr εP εW : ℝ} (hcr : ∀ D z, Uf D z ≤ Ccr)
    (hbadP : ∑ p ∈ (tree P s₀).filter (fun p => ¬ GoodI (vlist P s₀ p.1 p.2).reverse),
      ((d : ℝ) ^ p.1)⁻¹ ≤ εP)
    (hbadW : ∑ ω ∈ (pathsIn G univ s₀.x y).filter (fun ω => ¬ GoodW ω.reverse), wt d ω ≤ εW) :
    ∑ p ∈ tree P s₀, ((d : ℝ) ^ p.1)⁻¹ * Uf (univ \ resSet P s₀ D₀ p) (vx P s₀ p)
      ≤ M * green G d s₀.x y + Ccr * εP + Fintype.card V * CI * (εW + δ) := by
  set N : ℝ := (Fintype.card V : ℝ)
  have hCcr : 0 ≤ Ccr := (hU0 ∅ s₀.x).trans (hcr ∅ s₀.x)
  -- notation
  set a : (Σ t, Word d t) → ℝ := fun p => Uf (univ \ resSet P s₀ D₀ p) (vx P s₀ p) with ha
  set h : (Σ t, Word d t) → ℝ := fun p => resG G d (resSet P s₀ D₀ p) (vx P s₀ p) y with hh
  set g : (Σ t, Word d t) → Prop := fun p => GoodI (vlist P s₀ p.1 p.2).reverse with hg
  set A : (Σ t, Word d t) → ℝ := fun p => if g p then a p / (h p + δ) else 0 with hA
  have hpos : ∀ p, 0 < h p + δ := fun p => by
    have := resG_nonneg (G := G) (d := d) (resSet P s₀ D₀ p) (vx P s₀ p) y; simp only [hh]; linarith
  -- (i) bad prefixes
  have hbad : ∑ p ∈ (tree P s₀).filter (fun p => ¬ g p), ((d : ℝ) ^ p.1)⁻¹ * a p ≤ Ccr * εP := by
    calc _ ≤ ∑ p ∈ (tree P s₀).filter (fun p => ¬ g p), ((d : ℝ) ^ p.1)⁻¹ * Ccr :=
          sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hcr _ _) (by positivity)
      _ = Ccr * ∑ p ∈ (tree P s₀).filter (fun p => ¬ g p), ((d : ℝ) ^ p.1)⁻¹ := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => mul_comm _ _
      _ ≤ Ccr * εP := mul_le_mul_of_nonneg_left hbadP hCcr
  -- good prefixes: a = A (h + δ)
  have hsplitA : ∀ p ∈ (tree P s₀).filter g,
      ((d : ℝ) ^ p.1)⁻¹ * a p = ((d : ℝ) ^ p.1)⁻¹ * A p * h p + ((d : ℝ) ^ p.1)⁻¹ * A p * δ := by
    intro p hp
    have hgp := (mem_filter.mp hp).2
    simp only [hA, if_pos hgp]
    field_simp [(hpos p).ne']
  -- (ii) δ-part
  have hAle : ∀ p ∈ tree P s₀, A p ≤ CI := by
    intro p hp
    simp only [hA]
    split_ifs with hgp
    · exact A_le_CI hinj hH hδ hεδ hCI hp hgp
    · exact hCI
  have hA0 : ∀ p, 0 ≤ A p := by
    intro p; simp only [hA]; split_ifs
    · exact div_nonneg (hU0 _ _) (hpos p).le
    · exact le_rfl
  have hdelta : ∑ p ∈ (tree P s₀).filter g, ((d : ℝ) ^ p.1)⁻¹ * A p * δ ≤ N * CI * δ := by
    calc _ ≤ ∑ p ∈ tree P s₀, ((d : ℝ) ^ p.1)⁻¹ * CI * δ := by
          refine (sum_le_sum_of_subset_of_nonneg (filter_subset g (tree P s₀))
            fun p _ _ => ?_).trans' ?_
          · exact mul_nonneg (mul_nonneg (by positivity) hCI) hδ.le
          · refine sum_le_sum fun p hp => ?_
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (hAle p (mem_filter.mp hp).1) (by positivity)) hδ.le
      _ = (∑ p ∈ tree P s₀, ((d : ℝ) ^ p.1)⁻¹) * (CI * δ) := by
          rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring
      _ ≤ N * (CI * δ) := mul_le_mul_of_nonneg_right sum_tree_wt_le (mul_nonneg hCI hδ.le)
      _ = N * CI * δ := by ring
  -- (iii) h-part via the join identity and Lemma 8.1
  have hjoin : ∑ p ∈ (tree P s₀).filter g, ((d : ℝ) ^ p.1)⁻¹ * A p * h p
      ≤ M * green G d s₀.x y + N * CI * εW := by
    have e1 : ∑ p ∈ (tree P s₀).filter g, ((d : ℝ) ^ p.1)⁻¹ * A p * h p
        = ∑ p ∈ tree P s₀, ((d : ℝ) ^ p.1)⁻¹ * A p * h p := by
      rw [sum_filter]
      refine sum_congr rfl fun p _ => ?_
      split_ifs with hgp
      · rfl
      · have : A p = 0 := by simp only [hA]; exact if_neg hgp
        rw [this]; ring
    rw [e1, join_identity_one (D₀ := D₀) y A]
    calc _ ≤ ∑ ω ∈ pathsIn G univ s₀.x y, wt d ω * (if GoodW ω.reverse then M else N * CI) :=
          sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left
            (split_sum_le hinj hH hδ hεδ hCI hω) (wt_nonneg d ω)
      _ = M * ∑ ω ∈ (pathsIn G univ s₀.x y).filter (fun ω => GoodW ω.reverse), wt d ω
          + N * CI * ∑ ω ∈ (pathsIn G univ s₀.x y).filter (fun ω => ¬ GoodW ω.reverse), wt d ω := by
          rw [mul_sum, mul_sum, sum_filter, sum_filter, ← sum_add_distrib]
          refine sum_congr rfl fun ω _ => ?_
          split_ifs <;> ring
      _ ≤ M * green G d s₀.x y + N * CI * εW := by
          refine add_le_add (mul_le_mul_of_nonneg_left ?_ hM)
            (mul_le_mul_of_nonneg_left hbadW (mul_nonneg (by positivity) hCI))
          rw [← sum_pathsIn_univ]
          exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun ω _ _ => wt_nonneg d ω
  -- assemble
  rw [← sum_filter_add_sum_filter_not (tree P s₀) g]
  have hgood : ∑ p ∈ (tree P s₀).filter g, ((d : ℝ) ^ p.1)⁻¹ * a p
      = ∑ p ∈ (tree P s₀).filter g, ((d : ℝ) ^ p.1)⁻¹ * A p * h p
        + ∑ p ∈ (tree P s₀).filter g, ((d : ℝ) ^ p.1)⁻¹ * A p * δ := by
    rw [← sum_add_distrib]; exact sum_congr rfl hsplitA
  have : ∑ p ∈ (tree P s₀).filter g, ((d : ℝ) ^ p.1)⁻¹ * a p
      + ∑ p ∈ (tree P s₀).filter (fun p => ¬ g p), ((d : ℝ) ^ p.1)⁻¹ * a p
      ≤ M * green G d s₀.x y + Ccr * εP + N * CI * (εW + δ) := by
    rw [hgood]; nlinarith [hjoin, hdelta, hbad]
  exact this

/-- **(eq:join) in the paper's form**: if moreover the exceptional masses satisfy
`Ccr·εP ≤ δ` and `CI·εW ≤ δ`, then
`Σ_{p ∈ T} d^{-|p|} ‖U_p u‖² ≤ M·G(x,y) + (|V|+1)(1+CI)·δ`. -/
theorem join_bound_paper (hinj : PortInj P)
    (hH : Lemma81Hyp G d Uf GoodI GoodW (D₀ ∪ (univ \ s₀.S)) y δ ε CI M)
    (hδ : 0 < δ) (hεδ : ε ≤ δ) (hCI : 0 ≤ CI) (hM : 0 ≤ M)
    (hU0 : ∀ D z, 0 ≤ Uf D z) {Ccr εP εW : ℝ} (hcr : ∀ D z, Uf D z ≤ Ccr)
    (hbadP : ∑ p ∈ (tree P s₀).filter (fun p => ¬ GoodI (vlist P s₀ p.1 p.2).reverse),
      ((d : ℝ) ^ p.1)⁻¹ ≤ εP)
    (hbadW : ∑ ω ∈ (pathsIn G univ s₀.x y).filter (fun ω => ¬ GoodW ω.reverse), wt d ω ≤ εW)
    (hP : Ccr * εP ≤ δ) (hW : CI * εW ≤ δ) :
    ∑ p ∈ tree P s₀, ((d : ℝ) ^ p.1)⁻¹ * Uf (univ \ resSet P s₀ D₀ p) (vx P s₀ p)
      ≤ M * green G d s₀.x y + (Fintype.card V + 1) * (1 + CI) * δ := by
  refine (join_bound hinj hH hδ hεδ hCI hM hU0 hcr hbadP hbadW).trans ?_
  have hN : (0 : ℝ) ≤ Fintype.card V := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hW hN, mul_nonneg hN (mul_nonneg hCI hδ.le),
    mul_nonneg hCI hδ.le]

/-- **S8.30 (weighted split sum)**: for `0 ≤ φ ≤ Φ` on joined words,
`Σ_{p good} d^{-|p|} A_p Σ_{π} d^{-|π|} φ(p·π) ≤ M Σ_{ω good} d^{-|ω|} φ(ω) + Φ·|V|·CI·εW`. -/
theorem join_weighted (hinj : PortInj P)
    (hH : Lemma81Hyp G d Uf GoodI GoodW (D₀ ∪ (univ \ s₀.S)) y δ ε CI M)
    (hδ : 0 < δ) (hεδ : ε ≤ δ) (hCI : 0 ≤ CI) {εW : ℝ}
    (hbadW : ∑ ω ∈ (pathsIn G univ s₀.x y).filter (fun ω => ¬ GoodW ω.reverse), wt d ω ≤ εW)
    (φ : List V → ℝ) {Φ : ℝ} (hφ0 : ∀ ω, 0 ≤ φ ω) (hφ : ∀ ω, φ ω ≤ Φ) :
    ∑ p ∈ (tree P s₀).filter (fun p => GoodI (vlist P s₀ p.1 p.2).reverse),
        ((d : ℝ) ^ p.1)⁻¹ * (Uf (univ \ resSet P s₀ D₀ p) (vx P s₀ p)
          / (resG G d (resSet P s₀ D₀ p) (vx P s₀ p) y + δ)) *
        ∑ π ∈ pathsIn G (resSet P s₀ D₀ p) (vx P s₀ p) y, wt d π * φ (joinW P s₀ p π)
      ≤ M * ∑ ω ∈ (pathsIn G univ s₀.x y).filter (fun ω => GoodW ω.reverse), wt d ω * φ ω
        + Φ * Fintype.card V * CI * εW := by
  set N : ℝ := (Fintype.card V : ℝ)
  have hΦ : 0 ≤ Φ := (hφ0 []).trans (hφ [])
  set A : (Σ t, Word d t) → ℝ := fun p => if GoodI (vlist P s₀ p.1 p.2).reverse then
      Uf (univ \ resSet P s₀ D₀ p) (vx P s₀ p) / (resG G d (resSet P s₀ D₀ p) (vx P s₀ p) y + δ)
      else 0 with hA
  have e1 : ∑ p ∈ (tree P s₀).filter (fun p => GoodI (vlist P s₀ p.1 p.2).reverse),
        ((d : ℝ) ^ p.1)⁻¹ * (Uf (univ \ resSet P s₀ D₀ p) (vx P s₀ p)
          / (resG G d (resSet P s₀ D₀ p) (vx P s₀ p) y + δ)) *
        ∑ π ∈ pathsIn G (resSet P s₀ D₀ p) (vx P s₀ p) y, wt d π * φ (joinW P s₀ p π)
      = ∑ p ∈ tree P s₀, ((d : ℝ) ^ p.1)⁻¹ * A p *
        ∑ π ∈ pathsIn G (resSet P s₀ D₀ p) (vx P s₀ p) y, wt d π * φ (joinW P s₀ p π) := by
    rw [sum_filter]
    refine sum_congr rfl fun p _ => ?_
    split_ifs with hgp
    · simp only [hA, if_pos hgp]
    · simp [hA, hgp]
  rw [e1, join_identity y A φ]
  calc _ ≤ ∑ ω ∈ pathsIn G univ s₀.x y,
          wt d ω * φ ω * (if GoodW ω.reverse then M else N * CI) :=
        sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left
          (split_sum_le hinj hH hδ hεδ hCI hω) (mul_nonneg (wt_nonneg d ω) (hφ0 ω))
    _ = M * ∑ ω ∈ (pathsIn G univ s₀.x y).filter (fun ω => GoodW ω.reverse), wt d ω * φ ω
        + N * CI * ∑ ω ∈ (pathsIn G univ s₀.x y).filter (fun ω => ¬ GoodW ω.reverse),
            wt d ω * φ ω := by
        rw [mul_sum, mul_sum, sum_filter, sum_filter, ← sum_add_distrib]
        refine sum_congr rfl fun ω _ => ?_
        split_ifs <;> ring
    _ ≤ _ := by
        refine add_le_add le_rfl ?_
        calc N * CI * ∑ ω ∈ (pathsIn G univ s₀.x y).filter (fun ω => ¬ GoodW ω.reverse),
              wt d ω * φ ω
            ≤ N * CI * ∑ ω ∈ (pathsIn G univ s₀.x y).filter (fun ω => ¬ GoodW ω.reverse),
              wt d ω * Φ :=
              mul_le_mul_of_nonneg_left (sum_le_sum fun ω _ =>
                mul_le_mul_of_nonneg_left (hφ ω) (wt_nonneg d ω)) (mul_nonneg (by positivity) hCI)
          _ = Φ * N * CI * ∑ ω ∈ (pathsIn G univ s₀.x y).filter (fun ω => ¬ GoodW ω.reverse),
              wt d ω := by rw [← sum_mul]; ring
          _ ≤ Φ * N * CI * εW :=
              mul_le_mul_of_nonneg_left hbadW (mul_nonneg (mul_nonneg hΦ (by positivity)) hCI)

end CriticalCounting.Walks.Prop31.Join
