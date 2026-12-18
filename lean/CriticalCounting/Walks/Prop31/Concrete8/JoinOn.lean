import CriticalCounting.Walks.Prop31.Concrete8.L81
import CriticalCounting.Walks.Prop31.Lift.Crude

/-!
# Concrete8/JoinOn: (eq:join) with the Green function of the current graph

Lane L15. Paper (§8, "Joining two paths", tex 683–692):

> Joining one to `p` gives a vertex-simple word, since every earlier pivot has been erased. …
> `Σ_p d^{-|p|} ‖U_p u‖² ⪯ G(x, y) + n δ` (eq:join).

L9's `Join.join_bound` bounds the joined words by `G(x,y)` of the whole graph `G`. In the walks
paper `G` is the path matrix of the **current** graph `G[S_*]` (§4, `gr G d S_*`, the form of
Prop 6.1's (W2) and of L13's `hJoin`). Every joined word `p·π` lies in `{x} ∪ S(s₀)` (tree vertices
are alive at the start, `π` lies in the residual set), so the join identity only sees simple paths
inside any `W ⊇ {x} ∪ S(s₀)`; here we redo L9's S8.29 argument with this restriction.

## Statements
* `split_sub`: a joined word with an admitted split lies in `insert x S(s₀)`.
* **`join_bound_on`** (S8.29 with explicit error terms, restricted Green function):
  `Σ_{p∈T} d^{-|p|} Uf(V∖(S_p∖D₀), v_p) ≤ M·G_W(x,y) + Ccr·εP + |V|·CI·(εW + δ)` for every
  `W ⊇ insert x S(s₀)`; **`join_bound_on_paper`**: `≤ M·G_W(x,y) + (|V|+1)(1+CI)δ`.
* `UfC_le_crude`: the crude bound `Uf ≤ 16 (8(m+1))^s ‖u‖²` (L6 `lift_crude`, angles `≤ 2`).

## Deviations
None (L9's proof, with the path sum restricted to `W`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalCounting.Walks.Prop31.Concrete8

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Scale
open CriticalCounting.Walks.Prop31.Glue CriticalCounting.Walks.Prop31.Lift
open CriticalCounting.Walks.Prop31.Join
open CriticalCounting.HardCore.Walk CriticalCounting.HardCore.Geometry

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} {P : PortNumbering G d} {s₀ : HState V d}

/-- Every vertex of a tree word is alive at the start or is the start vertex. -/
lemma vlist_sub {t : ℕ} {w : HardCore.Word d t} (h : Live P s₀ t w) :
    ∀ v ∈ vlist P s₀ t w, v ∈ insert s₀.x s₀.S := by
  intro v hv
  have hlen := length_vlist (P := P) (s₀ := s₀) t w
  rw [← List.take_append_drop t (vlist P s₀ t w), List.mem_append] at hv
  rcases hv with hv | hv
  · exact mem_insert_of_mem (take_vlist_mem h v hv)
  · have h1 : ((vlist P s₀ t w).drop t).length = 1 := by rw [List.length_drop, hlen]; omega
    obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp h1
    have h2 := vlist_getLast (P := P) (s₀ := s₀) t w
    rw [← List.take_append_drop t (vlist P s₀ t w), hc,
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at h2
    rw [hc, List.mem_singleton] at hv
    simp only [List.getLast?_singleton, Option.some.injEq] at h2
    rw [hv, h2]; exact mem_insert_self _ _

/-- A joined word with an admitted split lies in `insert x S(s₀)`. -/
lemma split_sub {D₀ : Finset V} {y : V} {ω : List V} (hω : ω ∈ pathsIn G univ s₀.x y)
    {p : Σ t, HardCore.Word d t} (hp : p ∈ splits P s₀ D₀ ω) :
    ∀ v ∈ ω, v ∈ insert s₀.x s₀.S := by
  obtain ⟨hpt, hπ, hj⟩ := split_mem hω hp
  intro v hv
  rw [← hj, joinW, List.mem_append] at hv
  rcases hv with hv | hv
  · have := (mem_pathsIn.mp hπ).2.2.2 v hv
    unfold resSet at this
    exact mem_insert_of_mem (stOf_sub (mem_tree.mp hpt) (mem_sdiff.mp this).1)
  · exact vlist_sub (mem_tree.mp hpt) v (List.mem_of_mem_tail hv)

variable {D₀ : Finset V} {y : V} {Uf : Finset V → V → ℝ} {GoodI GoodW : List V → Prop}
  {δ ε CI M : ℝ}

/-- **S8.29 (eq:join) with the Green function of `G[W]`**, `W ⊇ insert x S(s₀)`. -/
theorem join_bound_on (hinj : PortInj P)
    (hH : Lemma81Hyp G d Uf GoodI GoodW (D₀ ∪ (univ \ s₀.S)) y δ ε CI M)
    (hδ : 0 < δ) (hεδ : ε ≤ δ) (hCI : 0 ≤ CI) (hM : 0 ≤ M)
    (hU0 : ∀ D z, 0 ≤ Uf D z) {Ccr εP εW : ℝ} (hcr : ∀ D z, Uf D z ≤ Ccr)
    (hbadP : ∑ p ∈ (tree P s₀).filter (fun p => ¬ GoodI (vlist P s₀ p.1 p.2).reverse),
      ((d : ℝ) ^ p.1)⁻¹ ≤ εP)
    (hbadW : ∑ ω ∈ (pathsIn G univ s₀.x y).filter (fun ω => ¬ GoodW ω.reverse), wt d ω ≤ εW)
    {W : Finset V} (hW : insert s₀.x s₀.S ⊆ W) :
    ∑ p ∈ tree P s₀, ((d : ℝ) ^ p.1)⁻¹ * Uf (univ \ resSet P s₀ D₀ p) (vx P s₀ p)
      ≤ M * resG G d W s₀.x y + Ccr * εP + Fintype.card V * CI * (εW + δ) := by
  set N : ℝ := (Fintype.card V : ℝ)
  have hCcr : 0 ≤ Ccr := (hU0 ∅ s₀.x).trans (hcr ∅ s₀.x)
  set a : (Σ t, HardCore.Word d t) → ℝ := fun p => Uf (univ \ resSet P s₀ D₀ p) (vx P s₀ p)
    with ha
  set h : (Σ t, HardCore.Word d t) → ℝ := fun p => resG G d (resSet P s₀ D₀ p) (vx P s₀ p) y
    with hh
  set g : (Σ t, HardCore.Word d t) → Prop := fun p => GoodI (vlist P s₀ p.1 p.2).reverse with hg
  set A : (Σ t, HardCore.Word d t) → ℝ := fun p => if g p then a p / (h p + δ) else 0 with hA
  have hpos : ∀ p, 0 < h p + δ := fun p => by
    have := resG_nonneg (G := G) (d := d) (resSet P s₀ D₀ p) (vx P s₀ p) y; simp only [hh]; linarith
  -- (i) bad prefixes
  have hbad : ∑ p ∈ (tree P s₀).filter (fun p => ¬ g p), ((d : ℝ) ^ p.1)⁻¹ * a p ≤ Ccr * εP := by
    calc _ ≤ ∑ p ∈ (tree P s₀).filter (fun p => ¬ g p), ((d : ℝ) ^ p.1)⁻¹ * Ccr :=
          sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hcr _ _) (by positivity)
      _ = Ccr * ∑ p ∈ (tree P s₀).filter (fun p => ¬ g p), ((d : ℝ) ^ p.1)⁻¹ := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => mul_comm _ _
      _ ≤ Ccr * εP := mul_le_mul_of_nonneg_left hbadP hCcr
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
  -- (iii) h-part via the join identity, restricted to `W`
  have hjoin : ∑ p ∈ (tree P s₀).filter g, ((d : ℝ) ^ p.1)⁻¹ * A p * h p
      ≤ M * resG G d W s₀.x y + N * CI * εW := by
    have e1 : ∑ p ∈ (tree P s₀).filter g, ((d : ℝ) ^ p.1)⁻¹ * A p * h p
        = ∑ p ∈ tree P s₀, ((d : ℝ) ^ p.1)⁻¹ * A p * h p := by
      rw [sum_filter]
      refine sum_congr rfl fun p _ => ?_
      split_ifs with hgp
      · rfl
      · have : A p = 0 := by simp only [hA]; exact if_neg hgp
        rw [this]; ring
    rw [e1, join_identity_one (D₀ := D₀) y A]
    have hsubW : pathsIn G W s₀.x y ⊆ pathsIn G univ s₀.x y := fun ω hω => by
      obtain ⟨h1, h2, h3, -⟩ := mem_pathsIn.mp hω
      exact mem_pathsIn.mpr ⟨h1, h2, h3, fun _ _ => mem_univ _⟩
    have erestr : ∑ ω ∈ pathsIn G univ s₀.x y, wt d ω * ∑ p ∈ splits P s₀ D₀ ω, A p =
        ∑ ω ∈ pathsIn G W s₀.x y, wt d ω * ∑ p ∈ splits P s₀ D₀ ω, A p := by
      refine (sum_subset hsubW fun ω hω hωW => ?_).symm
      have hspl : splits P s₀ D₀ ω = ∅ := by
        refine eq_empty_of_forall_notMem fun p hp => hωW ?_
        obtain ⟨h1, h2, h3, -⟩ := mem_pathsIn.mp hω
        exact mem_pathsIn.mpr ⟨h1, h2, h3, fun v hv => hW (split_sub hω hp v hv)⟩
      rw [hspl, sum_empty, mul_zero]
    rw [erestr]
    calc _ ≤ ∑ ω ∈ pathsIn G W s₀.x y, wt d ω * (if GoodW ω.reverse then M else N * CI) :=
          sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left
            (split_sum_le hinj hH hδ hεδ hCI (hsubW hω)) (wt_nonneg d ω)
      _ = M * ∑ ω ∈ (pathsIn G W s₀.x y).filter (fun ω => GoodW ω.reverse), wt d ω
          + N * CI * ∑ ω ∈ (pathsIn G W s₀.x y).filter (fun ω => ¬ GoodW ω.reverse), wt d ω := by
          rw [mul_sum, mul_sum, sum_filter, sum_filter, ← sum_add_distrib]
          refine sum_congr rfl fun ω _ => ?_
          split_ifs <;> ring
      _ ≤ M * resG G d W s₀.x y + N * CI * εW := by
          refine add_le_add (mul_le_mul_of_nonneg_left ?_ hM)
            (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity) hCI))
          · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ω _ _ => wt_nonneg d ω
          · refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hsubW)
              fun ω _ _ => wt_nonneg d ω) hbadW
  -- assemble
  rw [← sum_filter_add_sum_filter_not (tree P s₀) g]
  have hgood : ∑ p ∈ (tree P s₀).filter g, ((d : ℝ) ^ p.1)⁻¹ * a p
      = ∑ p ∈ (tree P s₀).filter g, ((d : ℝ) ^ p.1)⁻¹ * A p * h p
        + ∑ p ∈ (tree P s₀).filter g, ((d : ℝ) ^ p.1)⁻¹ * A p * δ := by
    rw [← sum_add_distrib]; exact sum_congr rfl hsplitA
  have : ∑ p ∈ (tree P s₀).filter g, ((d : ℝ) ^ p.1)⁻¹ * a p
      + ∑ p ∈ (tree P s₀).filter (fun p => ¬ g p), ((d : ℝ) ^ p.1)⁻¹ * a p
      ≤ M * resG G d W s₀.x y + Ccr * εP + N * CI * (εW + δ) := by
    rw [hgood]; nlinarith [hjoin, hdelta, hbad]
  exact this

/-- **(eq:join) in the paper's form, current-graph Green function**: if `Ccr·εP ≤ δ` and
`CI·εW ≤ δ`, then `Σ_{p ∈ T} d^{-|p|} ‖U_p u‖² ≤ M·G_W(x,y) + (|V|+1)(1+CI)·δ`. -/
theorem join_bound_on_paper (hinj : PortInj P)
    (hH : Lemma81Hyp G d Uf GoodI GoodW (D₀ ∪ (univ \ s₀.S)) y δ ε CI M)
    (hδ : 0 < δ) (hεδ : ε ≤ δ) (hCI : 0 ≤ CI) (hM : 0 ≤ M)
    (hU0 : ∀ D z, 0 ≤ Uf D z) {Ccr εP εW : ℝ} (hcr : ∀ D z, Uf D z ≤ Ccr)
    (hbadP : ∑ p ∈ (tree P s₀).filter (fun p => ¬ GoodI (vlist P s₀ p.1 p.2).reverse),
      ((d : ℝ) ^ p.1)⁻¹ ≤ εP)
    (hbadW : ∑ ω ∈ (pathsIn G univ s₀.x y).filter (fun ω => ¬ GoodW ω.reverse), wt d ω ≤ εW)
    (hP : Ccr * εP ≤ δ) (hW' : CI * εW ≤ δ) {W : Finset V} (hW : insert s₀.x s₀.S ⊆ W) :
    ∑ p ∈ tree P s₀, ((d : ℝ) ^ p.1)⁻¹ * Uf (univ \ resSet P s₀ D₀ p) (vx P s₀ p)
      ≤ M * resG G d W s₀.x y + (Fintype.card V + 1) * (1 + CI) * δ := by
  refine (join_bound_on hinj hH hδ hεδ hCI hM hU0 hcr hbadP hbadW hW).trans ?_
  have hN : (0 : ℝ) ≤ Fintype.card V := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hW' hN, mul_nonneg hN (mul_nonneg hCI hδ.le),
    mul_nonneg hCI hδ.le]

/-! ### The crude bound for the concrete `Uf` -/

section Crude

variable (P) {κ : Type} [Fintype κ] [DecidableEq κ] {Ω : κ → Type} [∀ j, DecidableEq (Ω j)]
  [∀ j, Fintype (Ω j)] (Dw : ∀ j, Ω j → Finset V) (st : HState V d)

lemma norm_rootAng_le (hd : 2 ≤ d) (D : Finset V) (a : Lift.Asg Ω) : ‖rootAng P Dw st D a‖ ≤ 2 := by
  unfold rootAng angL
  simp only [runL_nil]
  have h := hcAngle_mem (G := G) hd (st.S \ (D ∪ Lift.Asg.U Dw a)) st.x
  have h2 := A0_lt_two hd
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h.1]
  linarith [h.2]

/-- **Crude bound** (I-Lift(d)): `Uf D z ≤ 16 (8(m+1))^s ‖u‖²`. -/
theorem UfC_le_crude (hd : 2 ≤ d) (ρ : ∀ j, Ω j → ℝ) (hρ : ∀ j ω, 0 < ρ j ω)
    (hρ1 : ∀ j, ∑ ω, ρ j ω ≤ 1) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (sl : ℕ) (σ : Sgn)
    (u : Lift.Asg Ω → ℂ) (D : Finset V) (zz : V) :
    UfC P Dw st ρ α sl σ u D zz ≤ 16 * (8 * ((Fintype.card κ : ℝ) + 1)) ^ sl * nrm2 ρ sl u := by
  have hw0 : ∀ a, 0 ≤ piW ρ sl a := fun a => (piW_pos hρ sl a).le
  have hc := fun D' => lift_crude hρ hρ1 hα hα1 sl σ (rootAng P Dw st D') (by norm_num : (0 : ℝ) ≤ 2)
    (fun a _ => norm_rootAng_le P Dw st hd D' a) u
  unfold UfC
  rw [nrm2_eq hρ]
  have e : res sl (fun a => lift ρ α sl σ (rootAng P Dw st (insert zz D)) u a -
      lift ρ α sl σ (rootAng P Dw st D) u a) =
      res sl (lift ρ α sl σ (rootAng P Dw st (insert zz D)) u) -
        res sl (lift ρ α sl σ (rootAng P Dw st D) u) := rfl
  rw [e]
  refine (Transport.nsq_sub_le hw0 _ _).trans ?_
  rw [← nrm2_eq hρ, ← nrm2_eq hρ]
  have h1 := hc (insert zz D); have h2 := hc D
  nlinarith

end Crude

end CriticalCounting.Walks.Prop31.Concrete8
