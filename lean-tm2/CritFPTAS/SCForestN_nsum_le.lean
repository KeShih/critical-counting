import CritFPTAS.SCForestDefsNodes
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# SC-FOREST node [NSUM] `nsum_le` (obligation `scforest`, leaf, deterministic)

Frozen statement: `lean/CritFPTAS/SCForestNodes.lean:307` (v2, sha256
`6005caab99ed8b21fa952415ff9160879c7a110907d3e8b8242833a15d51fcdb`), theorem
`CritFPTAS.SCForest.nsum_le`; the definitions `NMat`, `signedE`, `treeRoot`, `IsBFSForest`, `exH`,
`exX` are in `SCForestDefs.lean` (sha256
`224dad5ad3d56969fc9ec2daddb78a6893655fbacc63532f02433858c6a7cf9d`). Proved here as `N.nsum_le`
(plan convention, report §11.2) and `N.nsum_le_proof`, both with the verbatim frozen type. No
hypotheses (`may_assume` is empty).

Source (sparse.md (S1), (S2)): "`|Σ_{ij}N_{ij}| ≤ CZ` … For this chapter the number of exceptional
roots is included in `Z`"; interpolation.md:161. The frozen docstring: "Deterministic:
`Σ_{i,j∈Y} N_{ij} = κ(2·Σ_{E°} a^{r(x)+r(y)+1} − (chords touching a tree of `X ∖ Y`))`, and the
chords touching one tree have total weight at most `C_d`".

## Proof

Write `ρ = treeRoot`, `σ(x,y) = (-1/d)^{r(x)+r(y)+1}`, `κ = (d² p₀ (1-p₀))⁻¹` and let `c(x,y)` say that
`s(x,y)` is a chord. All sums are over ordered pairs `(x,y) : V × V`.

1. `nsum_le_treeRoot_mem` (BFS property, induction on depth): a rooted vertex has `ρ x ∈ X`.
2. `nsum_le_NMat_sum` (no hypotheses): `Σ_{i,j∈Y} N_{ij} = κ Σ_{xy} [c ∧ ρx ∈ Y ∧ ρy ∈ Y ∧ ρx ≠ ρy] σ`.
3. `nsum_le_two_signed`: `Σ_{xy} [c ∧ ρx ≠ ρy] σ = 2 · signedE` (each chord has the two orientations
   `(a,b)`, `(b,a)`, `a ≠ b`; `DiffTree s(a,b) ↔ ρa ≠ ρb`).
4. `nsum_le_level_card`: the vertices of the tree of `i` at depth `r` number at most `D^r`, where
   `D = d+1` bounds the degree of `H` (`GS_degree_le`); parent map one level down.
5. `nsum_le_tree_wt`: `Σ_{x : ρx = i} d^{-2r(x)} ≤ 1/(1-q)`, `q = D d^{-2} < 1` (geometric sum).
6. `nsum_le_row`: one tree carries ordered-chord weight `Σ_{c ∧ ρx = i} |σ| ≤ D/(1-q) = C_r`, since
   `|σ(x,y)| ≤ d^{-2r(x)}` (`r(x) ≤ r(y) + 1` along the edge) and `x` has at most `D` neighbours.
7. `nsum_le_generic`: by 1, for `Y ⊆ X` the terms of 2 and 3 differ only on pairs with `ρx ∉ Y` or
   `ρy ∉ Y`, so `|Σ_{i,j∈Y} N| ≤ κ(2|signedE| + 2|X∖Y| C_r)` (rows by 6; columns by the swap
   `(x,y) ↦ (y,x)`).
8. `nsum_le`: `C = 2κ(1 + C_r)` with `D = d+1`; the degree bound of `exH P l` is `GS_degree_le`.

The constant depends on `d` only (frozen order: `C` before `V`, `P`, `l`, `par`, `Y`).

Reused: root `DirectedProblem.GS_degree_le` (`ScaleLocal.lean`); the level-counting pattern of
`DirectedProblem.gsBall_card_le` (`PublicTableBall.lean`); the walk-depth argument of
`SCForest.exists_parent` (`SCForestCharge.lean`). Mathlib: `Nat.sInf_mem`, `Nat.sInf_le`,
`SimpleGraph.Walk.eq_of_length_eq_zero`, `SimpleGraph.Adj.reachable`, `Function.iterate_succ_apply`,
`Finset.card_biUnion_le_card_mul`, `Finset.sum_ite_eq`, `Finset.sum_comm`, `Finset.sum_fiberwise_of_maps_to`,
`Finset.sum_pair`, `Finset.single_le_sum`, `Finset.sum_le_card_nsmul`, `Fintype.sum_prod_type`,
`Fintype.sum_equiv` (`Equiv.prodComm`), `Finset.abs_sum_le_sum_abs`, `geom_sum_Ico_le_of_lt_one`,
`Sym2.eq_iff`, `Sym2.eq_swap`, `SimpleGraph.mem_edgeSet`, `SimpleGraph.mem_neighborFinset`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCForest
namespace N

open Finset Walks SimpleGraph SCGreen

/-! ### Constants (depending on `d` and the degree bound `D` only) -/

/-- `κ = (d² p₀ (1 - p₀))⁻¹`, `p₀ = 1/(d+1)`: the prefactor of `NMat`. -/
noncomputable def nsum_le_kappa (d : ℕ) : ℝ :=
  ((d : ℝ) ^ 2 * (1 / ((d : ℝ) + 1)) * (1 - 1 / ((d : ℝ) + 1)))⁻¹

/-- `C_r = D/(1-q)`, `q = D d^{-2}`: the chord weight carried by one tree. -/
noncomputable def nsum_le_Cr (D d : ℕ) : ℝ := (D : ℝ) * (1 / (1 - (D : ℝ) * ((d : ℝ)⁻¹) ^ 2))

lemma nsum_le_kappa_nonneg (d : ℕ) : 0 ≤ nsum_le_kappa d := by
  unfold nsum_le_kappa
  have h1 : 1 / ((d : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have : 0 ≤ (d : ℝ) ^ 2 * (1 / ((d : ℝ) + 1)) * (1 - 1 / ((d : ℝ) + 1)) :=
    mul_nonneg (by positivity) (by linarith)
  exact inv_nonneg.2 this

lemma nsum_le_Cr_nonneg {D d : ℕ} (hq : (D : ℝ) * ((d : ℝ)⁻¹) ^ 2 < 1) : 0 ≤ nsum_le_Cr D d := by
  unfold nsum_le_Cr
  have : 0 < 1 - (D : ℝ) * ((d : ℝ)⁻¹) ^ 2 := by linarith
  positivity

section generic

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (X : Finset V)

/-! ### Depths and tree roots -/

/-- A rooted vertex attains its depth by a walk to a root. -/
lemma nsum_le_depth_spec {x : V} (hx : Rooted H X x) :
    ∃ i ∈ X, ∃ p : H.Walk x i, p.length = depth H X x := by
  obtain ⟨i₀, hi₀, hr⟩ := hx
  have hne : {r : ℕ | ∃ i ∈ X, ∃ p : H.Walk x i, p.length = r}.Nonempty :=
    ⟨_, i₀, hi₀, hr.some, rfl⟩
  exact Nat.sInf_mem hne

/-- Roots have depth zero. -/
lemma nsum_le_depth_root {x : V} (hx : x ∈ X) : depth H X x = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨x, hx, Walk.nil, rfl⟩)

/-- A rooted vertex of depth zero is a root. -/
lemma nsum_le_mem_of_depth_zero {x : V} (hx : Rooted H X x) (h0 : depth H X x = 0) : x ∈ X := by
  obtain ⟨i, hi, p, hp⟩ := nsum_le_depth_spec H X hx
  rw [h0] at hp
  rw [Walk.eq_of_length_eq_zero hp]
  exact hi

/-- Depths change by at most one along an edge (towards a rooted vertex). -/
lemma nsum_le_depth_le_of_adj {x y : V} (hxy : H.Adj x y) (hy : Rooted H X y) :
    depth H X x ≤ depth H X y + 1 := by
  obtain ⟨i, hi, q, hq⟩ := nsum_le_depth_spec H X hy
  exact Nat.sInf_le ⟨i, hi, Walk.cons hxy q, by rw [Walk.length_cons, hq]⟩

/-- Neighbours of rooted vertices are rooted. -/
lemma nsum_le_rooted_of_adj {x y : V} (hx : Rooted H X x) (hxy : H.Adj x y) : Rooted H X y := by
  obtain ⟨i, hi, hr⟩ := hx
  exact ⟨i, hi, hxy.symm.reachable.trans hr⟩

variable {X} in
/-- The tree root does not change along a parent step one level down. -/
lemma nsum_le_treeRoot_step (par : V → Option V) {x y : V} (hp : par x = some y)
    (hd : depth H X y + 1 = depth H X x) : treeRoot H X par x = treeRoot H X par y := by
  unfold treeRoot
  rw [← hd, Function.iterate_succ_apply]
  simp [hp]

/-- **The tree root of a rooted vertex is a root** (induction on the depth, BFS property). -/
lemma nsum_le_treeRoot_mem {par : V → Option V} (hpar : IsBFSForest H X par) :
    ∀ (n : ℕ) (x : V), depth H X x = n → Rooted H X x → treeRoot H X par x ∈ X := by
  intro n
  induction n with
  | zero =>
    intro x h0 hx
    have hxX := nsum_le_mem_of_depth_zero H X hx h0
    have : treeRoot H X par x = x := by simp [treeRoot, h0]
    rw [this]
    exact hxX
  | succ n ih =>
    intro x hn hx
    have hxX : x ∉ X := fun h => by rw [nsum_le_depth_root H X h] at hn; omega
    obtain ⟨y, hy, hadj, hdy⟩ := (hpar x).1 ⟨hx, hxX⟩
    rw [nsum_le_treeRoot_step H par hy hdy]
    exact ih y (by omega) (nsum_le_rooted_of_adj H X hx hadj)

/-- The endpoints of a chord are adjacent in `H` and rooted. -/
lemma nsum_le_chord_facts {par : V → Option V} {x y : V} (h : s(x, y) ∈ chords H X par) :
    H.Adj x y ∧ Rooted H X x ∧ Rooted H X y := by
  classical
  unfold chords at h
  obtain ⟨-, he, hr, -⟩ := Finset.mem_filter.1 h
  exact ⟨(SimpleGraph.mem_edgeSet H).1 he, hr x (Sym2.mem_mk_left x y),
    hr y (Sym2.mem_mk_right x y)⟩

/-- Chords are unordered. -/
lemma nsum_le_chord_swap (par : V → Option V) (x y : V) :
    s(y, x) ∈ chords H X par ↔ s(x, y) ∈ chords H X par := by
  rw [Sym2.eq_swap]

/-! ### Level counting and the weight of one tree -/

/-- **Levels of one tree**: at most `D^r` vertices of the tree of `i` lie at depth `r`, when every
vertex has at most `D` neighbours in `H`. -/
lemma nsum_le_level_card {par : V → Option V} (hpar : IsBFSForest H X par) {D : ℕ}
    (hdeg : ∀ (x : V) (s : Finset V), (∀ y ∈ s, H.Adj x y) → s.card ≤ D) (i : V) :
    ∀ (r : ℕ) (s : Finset V),
      (∀ x ∈ s, Rooted H X x ∧ treeRoot H X par x = i ∧ depth H X x = r) → s.card ≤ D ^ r := by
  classical
  intro r
  induction r with
  | zero =>
    intro s hs
    have hsub : s ⊆ {i} := by
      intro x hx
      obtain ⟨-, hroot, h0⟩ := hs x hx
      have : treeRoot H X par x = x := by simp [treeRoot, h0]
      rw [Finset.mem_singleton, ← hroot, this]
    simpa using Finset.card_le_card hsub
  | succ r ih =>
    intro s hs
    have hL : ((univ : Finset V).filter
        (fun x => Rooted H X x ∧ treeRoot H X par x = i ∧ depth H X x = r)).card ≤ D ^ r :=
      ih _ (fun x hx => (Finset.mem_filter.1 hx).2)
    have hsub : s ⊆ ((univ : Finset V).filter
        (fun x => Rooted H X x ∧ treeRoot H X par x = i ∧ depth H X x = r)).biUnion
          (fun y => (univ : Finset V).filter (fun x => H.Adj y x)) := by
      intro x hx
      obtain ⟨hR, hroot, hdep⟩ := hs x hx
      have hxX : x ∉ X := fun h => by rw [nsum_le_depth_root H X h] at hdep; omega
      obtain ⟨y, hy, hadj, hdy⟩ := (hpar x).1 ⟨hR, hxX⟩
      refine Finset.mem_biUnion.2 ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        nsum_le_rooted_of_adj H X hR hadj, ?_, by omega⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj.symm⟩⟩
      rw [← nsum_le_treeRoot_step H par hy hdy, hroot]
    calc s.card ≤ _ := Finset.card_le_card hsub
      _ ≤ ((univ : Finset V).filter
          (fun x => Rooted H X x ∧ treeRoot H X par x = i ∧ depth H X x = r)).card * D :=
          Finset.card_biUnion_le_card_mul _ _ _
            (fun y _ => hdeg y _ (fun x hx => (Finset.mem_filter.1 hx).2))
      _ ≤ D ^ r * D := Nat.mul_le_mul_right _ hL
      _ = D ^ (r + 1) := (pow_succ D r).symm

open Classical in
/-- The weight `d^{-2 r(x)}` of a vertex `x` of the tree of `i` (`0` off that tree). -/
noncomputable def nsum_le_tw (par : V → Option V) (d : ℕ) (i x : V) : ℝ :=
  if Rooted H X x ∧ treeRoot H X par x = i then ((d : ℝ)⁻¹) ^ (2 * depth H X x) else 0

lemma nsum_le_tw_nonneg (par : V → Option V) (d : ℕ) (i x : V) : 0 ≤ nsum_le_tw H X par d i x := by
  unfold nsum_le_tw; split_ifs <;> positivity

/-- **The weight of one tree**: `Σ_{x : ρx = i} d^{-2 r(x)} ≤ 1/(1-q)`, `q = D d^{-2} < 1`. -/
lemma nsum_le_tree_wt {par : V → Option V} (hpar : IsBFSForest H X par) {D d : ℕ}
    (hdeg : ∀ (x : V) (s : Finset V), (∀ y ∈ s, H.Adj x y) → s.card ≤ D)
    (hq : (D : ℝ) * ((d : ℝ)⁻¹) ^ 2 < 1) (i : V) :
    ∑ x : V, nsum_le_tw H X par d i x ≤ 1 / (1 - (D : ℝ) * ((d : ℝ)⁻¹) ^ 2) := by
  classical
  have hq0 : 0 ≤ (D : ℝ) * ((d : ℝ)⁻¹) ^ 2 := by positivity
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ x : V, depth H X x < M :=
    ⟨(univ : Finset V).sup (depth H X) + 1,
      fun x => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ x))⟩
  have h1 : ∀ x : V, nsum_le_tw H X par d i x =
      ∑ r ∈ range M, (if depth H X x = r then nsum_le_tw H X par d i x else 0) := by
    intro x
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (hM x))]
  rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_comm]
  have h2 : ∀ r : ℕ, ∑ x : V, (if depth H X x = r then nsum_le_tw H X par d i x else 0) ≤
      ((D : ℝ) * ((d : ℝ)⁻¹) ^ 2) ^ r := by
    intro r
    have hs := nsum_le_level_card H X hpar hdeg i r ((univ : Finset V).filter
      (fun x => Rooted H X x ∧ treeRoot H X par x = i ∧ depth H X x = r))
      (fun x hx => (Finset.mem_filter.1 hx).2)
    have he : ∑ x : V, (if depth H X x = r then nsum_le_tw H X par d i x else 0) =
        ∑ x ∈ (univ : Finset V).filter
          (fun x => Rooted H X x ∧ treeRoot H X par x = i ∧ depth H X x = r),
            ((d : ℝ)⁻¹) ^ (2 * r) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold nsum_le_tw
      by_cases ha : depth H X x = r <;> by_cases hR : Rooted H X x <;>
        by_cases hρ : treeRoot H X par x = i <;> simp [ha, hR, hρ]
    rw [he, Finset.sum_const, nsmul_eq_mul]
    have hs' : ((((univ : Finset V).filter
        (fun x => Rooted H X x ∧ treeRoot H X par x = i ∧ depth H X x = r)).card : ℕ) : ℝ) ≤
        (D : ℝ) ^ r := by exact_mod_cast hs
    calc _ ≤ (D : ℝ) ^ r * ((d : ℝ)⁻¹) ^ (2 * r) :=
          mul_le_mul_of_nonneg_right hs' (by positivity)
      _ = ((D : ℝ) * ((d : ℝ)⁻¹) ^ 2) ^ r := by rw [mul_pow, pow_mul]
  calc _ ≤ ∑ r ∈ range M, ((D : ℝ) * ((d : ℝ)⁻¹) ^ 2) ^ r := Finset.sum_le_sum fun r _ => h2 r
    _ ≤ ((D : ℝ) * ((d : ℝ)⁻¹) ^ 2) ^ 0 / (1 - (D : ℝ) * ((d : ℝ)⁻¹) ^ 2) := by
        rw [Finset.range_eq_Ico]; exact geom_sum_Ico_le_of_lt_one hq0 hq
    _ = 1 / (1 - (D : ℝ) * ((d : ℝ)⁻¹) ^ 2) := by rw [pow_zero]

/-! ### Ordered chord sums -/

/-- `σ(x,y) = (-1/d)^{r(x)+r(y)+1}`. -/
noncomputable def nsum_le_sig (d : ℕ) (xy : V × V) : ℝ :=
  (-(d : ℝ)⁻¹) ^ (depth H X xy.1 + depth H X xy.2 + 1)

lemma nsum_le_sig_swap (d : ℕ) (x y : V) : nsum_le_sig H X d (y, x) = nsum_le_sig H X d (x, y) := by
  show (-(d : ℝ)⁻¹) ^ (depth H X y + depth H X x + 1) =
    (-(d : ℝ)⁻¹) ^ (depth H X x + depth H X y + 1)
  rw [Nat.add_comm (depth H X y) (depth H X x)]

/-- `|σ(x,y)| ≤ d^{-2 r(x)}` along an edge with `y` rooted. -/
lemma nsum_le_abs_sig {d : ℕ} (hd : 1 ≤ d) {x y : V} (hxy : H.Adj x y) (hy : Rooted H X y) :
    |nsum_le_sig H X d (x, y)| ≤ ((d : ℝ)⁻¹) ^ (2 * depth H X x) := by
  have hdi0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have hdi : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hd)
  show |(-(d : ℝ)⁻¹) ^ (depth H X x + depth H X y + 1)| ≤ _
  rw [abs_pow, abs_neg, abs_inv, Nat.abs_cast]
  refine pow_le_pow_of_le_one hdi0 hdi ?_
  have := nsum_le_depth_le_of_adj H X hxy hy
  omega

open Classical in
/-- The ordered chord term with both tree roots in `Y` and different (`N` restricted to `Y`). -/
noncomputable def nsum_le_aY (d : ℕ) (par : V → Option V) (Y : Finset V) (xy : V × V) : ℝ :=
  if s(xy.1, xy.2) ∈ chords H X par ∧ treeRoot H X par xy.1 ∈ Y ∧ treeRoot H X par xy.2 ∈ Y ∧
    treeRoot H X par xy.1 ≠ treeRoot H X par xy.2 then nsum_le_sig H X d xy else 0

open Classical in
/-- The ordered chord term with different tree roots (`2·signedE`). -/
noncomputable def nsum_le_b (d : ℕ) (par : V → Option V) (xy : V × V) : ℝ :=
  if s(xy.1, xy.2) ∈ chords H X par ∧ treeRoot H X par xy.1 ≠ treeRoot H X par xy.2 then
    nsum_le_sig H X d xy else 0

open Classical in
/-- The ordered chord weight whose first tree root is `i` (row `i`). -/
noncomputable def nsum_le_rowT (d : ℕ) (par : V → Option V) (i : V) (xy : V × V) : ℝ :=
  if s(xy.1, xy.2) ∈ chords H X par ∧ treeRoot H X par xy.1 = i then |nsum_le_sig H X d xy| else 0

open Classical in
/-- The ordered chord weight whose first tree root is outside `Y`. -/
noncomputable def nsum_le_r1 (d : ℕ) (par : V → Option V) (Y : Finset V) (xy : V × V) : ℝ :=
  if s(xy.1, xy.2) ∈ chords H X par ∧ treeRoot H X par xy.1 ∉ Y then |nsum_le_sig H X d xy| else 0

open Classical in
/-- The ordered chord weight whose second tree root is outside `Y`. -/
noncomputable def nsum_le_r2 (d : ℕ) (par : V → Option V) (Y : Finset V) (xy : V × V) : ℝ :=
  if s(xy.1, xy.2) ∈ chords H X par ∧ treeRoot H X par xy.2 ∉ Y then |nsum_le_sig H X d xy| else 0

/-- **One tree carries bounded chord weight** (ordered pairs with `ρx = i`): at most
`C_r = D/(1-q)`. -/
lemma nsum_le_row {par : V → Option V} (hpar : IsBFSForest H X par) {D d : ℕ} (hd : 1 ≤ d)
    (hdeg : ∀ (x : V) (s : Finset V), (∀ y ∈ s, H.Adj x y) → s.card ≤ D)
    (hq : (D : ℝ) * ((d : ℝ)⁻¹) ^ 2 < 1) (i : V) :
    ∑ xy : V × V, nsum_le_rowT H X d par i xy ≤ nsum_le_Cr D d := by
  classical
  have hpt : ∀ xy : V × V, nsum_le_rowT H X d par i xy ≤
      if H.Adj xy.1 xy.2 then nsum_le_tw H X par d i xy.1 else 0 := by
    rintro ⟨x, y⟩
    unfold nsum_le_rowT
    dsimp only
    by_cases h1 : s(x, y) ∈ chords H X par ∧ treeRoot H X par x = i
    · obtain ⟨hadj, hx, hy⟩ := nsum_le_chord_facts H X h1.1
      rw [if_pos h1, if_pos hadj]
      unfold nsum_le_tw
      rw [if_pos (And.intro hx h1.2)]
      exact nsum_le_abs_sig H X hd hadj hy
    · rw [if_neg h1]
      split_ifs
      · exact nsum_le_tw_nonneg H X par d i x
      · exact le_rfl
  have hrow : ∀ x : V, ∑ y : V, (if H.Adj x y then nsum_le_tw H X par d i x else 0) ≤
      (D : ℝ) * nsum_le_tw H X par d i x := by
    intro x
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc := hdeg x ((univ : Finset V).filter (fun y => H.Adj x y))
      (fun y hy => (Finset.mem_filter.1 hy).2)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (nsum_le_tw_nonneg H X par d i x)
  calc _ ≤ ∑ xy : V × V, (if H.Adj xy.1 xy.2 then nsum_le_tw H X par d i xy.1 else 0) :=
        Finset.sum_le_sum fun xy _ => hpt xy
    _ = ∑ x : V, ∑ y : V, (if H.Adj x y then nsum_le_tw H X par d i x else 0) :=
        Fintype.sum_prod_type _
    _ ≤ ∑ x : V, (D : ℝ) * nsum_le_tw H X par d i x := Finset.sum_le_sum fun x _ => hrow x
    _ = (D : ℝ) * ∑ x : V, nsum_le_tw H X par d i x := by rw [Finset.mul_sum]
    _ ≤ (D : ℝ) * (1 / (1 - (D : ℝ) * ((d : ℝ)⁻¹) ^ 2)) :=
        mul_le_mul_of_nonneg_left (nsum_le_tree_wt H X hpar hdeg hq i) (Nat.cast_nonneg _)
    _ = nsum_le_Cr D d := rfl

/-! ### The sums of `N` and the signed sum -/

/-- **The `Y × Y` sum of `N`** as one sum over ordered chords (no hypotheses). -/
lemma nsum_le_NMat_sum (d : ℕ) (par : V → Option V) (Y : Finset V) :
    ∑ i ∈ Y, ∑ j ∈ Y, NMat H X d par i j =
      nsum_le_kappa d * ∑ xy : V × V, nsum_le_aY H X d par Y xy := by
  classical
  have hN : ∀ i j, NMat H X d par i j = nsum_le_kappa d * ∑ xy : V × V,
      (if treeRoot H X par xy.2 = j then (if treeRoot H X par xy.1 = i then
        (if s(xy.1, xy.2) ∈ chords H X par ∧ treeRoot H X par xy.1 ≠ treeRoot H X par xy.2 then
          nsum_le_sig H X d xy else 0) else 0) else 0) := by
    intro i j
    unfold NMat nsum_le_kappa
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      symm
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun xy _ => ?_)
      by_cases h2 : treeRoot H X par xy.2 = i <;> by_cases h1 : treeRoot H X par xy.1 = i <;>
        simp [h1, h2]
    · rw [if_neg hij, Finset.sum_filter]
      congr 1
      refine Finset.sum_congr rfl fun xy _ => ?_
      by_cases h2 : treeRoot H X par xy.2 = j <;> by_cases h1 : treeRoot H X par xy.1 = i <;>
        by_cases hc : s(xy.1, xy.2) ∈ chords H X par <;> simp [h1, h2, hc, hij, nsum_le_sig]
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hN i j))]
  simp_rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_comm), Finset.sum_comm]
  refine Finset.sum_congr rfl fun xy _ => ?_
  simp only [Finset.sum_ite_eq]
  unfold nsum_le_aY
  by_cases hy : treeRoot H X par xy.2 ∈ Y
  · simp only [if_pos hy]
    rw [Finset.sum_ite_eq]
    by_cases hx : treeRoot H X par xy.1 ∈ Y <;> by_cases hc : s(xy.1, xy.2) ∈ chords H X par <;>
      simp [hx, hy, hc]
  · simp [hy]

/-- **Each chord joining two trees is counted in both orientations**: the ordered sum is
`2 · signedE`. -/
lemma nsum_le_two_signed (d : ℕ) (par : V → Option V) :
    ∑ xy : V × V, nsum_le_b H X d par xy = 2 * signedE H X d par := by
  classical
  have hL : ∑ xy : V × V, nsum_le_b H X d par xy =
      ∑ xy ∈ (univ : Finset (V × V)).filter (fun xy => s(xy.1, xy.2) ∈ chords H X par),
        (if treeRoot H X par xy.1 ≠ treeRoot H X par xy.2 then nsum_le_sig H X d xy else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun xy _ => ?_
    unfold nsum_le_b
    by_cases hc : s(xy.1, xy.2) ∈ chords H X par <;>
      by_cases hne : treeRoot H X par xy.1 = treeRoot H X par xy.2 <;> simp [hc, hne]
  have hS : ∀ xy ∈ (univ : Finset (V × V)).filter (fun xy => s(xy.1, xy.2) ∈ chords H X par),
      s(xy.1, xy.2) ∈ chords H X par := fun xy hxy => (Finset.mem_filter.1 hxy).2
  rw [hL, ← Finset.sum_fiberwise_of_maps_to hS]
  unfold signedE
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨a, b⟩ := e
  have hab : a ≠ b := (nsum_le_chord_facts H X he).1.ne
  have hfib : ((univ : Finset (V × V)).filter (fun xy => s(xy.1, xy.2) ∈ chords H X par)).filter
      (fun xy => s(xy.1, xy.2) = s(a, b)) = {(a, b), (b, a)} := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨-, h⟩
      exact Sym2.eq_iff.1 h
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨he, rfl⟩
      · exact ⟨by rw [Sym2.eq_swap]; exact he, Sym2.eq_swap⟩
  have hne2 : (a, b) ≠ (b, a) := fun h => hab (congrArg Prod.fst h)
  refine (Finset.sum_congr hfib fun _ _ => rfl).trans ?_
  rw [Finset.sum_pair hne2]
  have hdt : DiffTree H X par s(a, b) ↔ treeRoot H X par a ≠ treeRoot H X par b := by
    constructor
    · rintro ⟨x, y, hxy, hne⟩
      rcases Sym2.eq_iff.1 hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne
      · exact fun h => hne h.symm
    · intro h
      exact ⟨a, b, rfl, h⟩
  have hes : edgeSign H X d s(a, b) = nsum_le_sig H X d (a, b) := rfl
  by_cases h : treeRoot H X par a = treeRoot H X par b
  · have hn : ¬ DiffTree H X par s(a, b) := fun h' => hdt.1 h' h
    simp [h, hn]
  · rw [if_pos (show treeRoot H X par (a, b).1 ≠ treeRoot H X par (a, b).2 from h),
      if_pos (show treeRoot H X par (b, a).1 ≠ treeRoot H X par (b, a).2 from Ne.symm h),
      if_pos (hdt.2 h), hes, nsum_le_sig_swap]
    ring

/-! ### The generic estimate -/

/-- **The generic estimate**: for every `Y ⊆ X`,
`|Σ_{i,j∈Y} N_{ij}| ≤ κ (2|signedE| + 2|X∖Y| · C_r)`. -/
theorem nsum_le_generic {par : V → Option V} (hpar : IsBFSForest H X par) {D d : ℕ} (hd : 1 ≤ d)
    (hdeg : ∀ (x : V) (s : Finset V), (∀ y ∈ s, H.Adj x y) → s.card ≤ D)
    (hq : (D : ℝ) * ((d : ℝ)⁻¹) ^ 2 < 1) (Y : Finset V) :
    |∑ i ∈ Y, ∑ j ∈ Y, NMat H X d par i j| ≤
      nsum_le_kappa d * (2 * |signedE H X d par| + 2 * (((X \ Y).card : ℝ) * nsum_le_Cr D d)) := by
  classical
  have hmemX : ∀ x : V, Rooted H X x → treeRoot H X par x ∈ X := fun x hx =>
    nsum_le_treeRoot_mem H X hpar _ x rfl hx
  have hA := nsum_le_NMat_sum H X d par Y
  have hB := nsum_le_two_signed H X d par
  -- pointwise comparison
  have hpt : ∀ xy : V × V, |nsum_le_aY H X d par Y xy - nsum_le_b H X d par xy| ≤
      nsum_le_r1 H X d par Y xy + nsum_le_r2 H X d par Y xy := by
    rintro ⟨x, y⟩
    unfold nsum_le_aY nsum_le_b nsum_le_r1 nsum_le_r2
    dsimp only
    have h0 : 0 ≤ |nsum_le_sig H X d (x, y)| := abs_nonneg _
    by_cases hc : s(x, y) ∈ chords H X par
    · by_cases hxY : treeRoot H X par x ∈ Y <;> by_cases hyY : treeRoot H X par y ∈ Y <;>
        by_cases hne : treeRoot H X par x = treeRoot H X par y <;>
        simp [hc, hxY, hyY, hne, h0]
    · simp [hc]
  -- rows of `X ∖ Y`
  have hrow1 : ∑ xy : V × V, nsum_le_r1 H X d par Y xy ≤
      ((X \ Y).card : ℝ) * nsum_le_Cr D d := by
    have hle : ∀ xy : V × V, nsum_le_r1 H X d par Y xy ≤
        ∑ i ∈ X \ Y, nsum_le_rowT H X d par i xy := by
      rintro ⟨x, y⟩
      have hnn : ∀ i ∈ X \ Y, 0 ≤ nsum_le_rowT H X d par i (x, y) := fun i _ => by
        unfold nsum_le_rowT; split_ifs <;> positivity
      unfold nsum_le_r1
      dsimp only
      by_cases h : s(x, y) ∈ chords H X par ∧ treeRoot H X par x ∉ Y
      · rw [if_pos h]
        have hmem : treeRoot H X par x ∈ X \ Y :=
          Finset.mem_sdiff.2 ⟨hmemX x (nsum_le_chord_facts H X h.1).2.1, h.2⟩
        have h1 := Finset.single_le_sum hnn hmem
        have h2 : nsum_le_rowT H X d par (treeRoot H X par x) (x, y) =
            |nsum_le_sig H X d (x, y)| := by
          unfold nsum_le_rowT
          rw [if_pos (And.intro h.1 rfl)]
        rw [← h2]
        exact h1
      · rw [if_neg h]
        exact Finset.sum_nonneg hnn
    calc ∑ xy : V × V, nsum_le_r1 H X d par Y xy ≤
          ∑ xy : V × V, ∑ i ∈ X \ Y, nsum_le_rowT H X d par i xy :=
          Finset.sum_le_sum fun xy _ => hle xy
      _ = ∑ i ∈ X \ Y, ∑ xy : V × V, nsum_le_rowT H X d par i xy := Finset.sum_comm
      _ ≤ ∑ _i ∈ X \ Y, nsum_le_Cr D d :=
          Finset.sum_le_sum fun i _ => nsum_le_row H X hpar hd hdeg hq i
      _ = ((X \ Y).card : ℝ) * nsum_le_Cr D d := by rw [Finset.sum_const, nsmul_eq_mul]
  have hrow2 : ∑ xy : V × V, nsum_le_r2 H X d par Y xy = ∑ xy : V × V, nsum_le_r1 H X d par Y xy := by
    refine Fintype.sum_equiv (Equiv.prodComm V V) _ _ fun xy => ?_
    obtain ⟨x, y⟩ := xy
    unfold nsum_le_r1 nsum_le_r2
    simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, nsum_le_sig_swap,
      nsum_le_chord_swap H X par x y]
  -- assemble
  have hdiff : |∑ xy : V × V, nsum_le_aY H X d par Y xy - ∑ xy : V × V, nsum_le_b H X d par xy| ≤
      2 * (((X \ Y).card : ℝ) * nsum_le_Cr D d) := by
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ xy : V × V, |nsum_le_aY H X d par Y xy - nsum_le_b H X d par xy| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ xy : V × V, (nsum_le_r1 H X d par Y xy + nsum_le_r2 H X d par Y xy) :=
          Finset.sum_le_sum fun xy _ => hpt xy
      _ = ∑ xy : V × V, nsum_le_r1 H X d par Y xy + ∑ xy : V × V, nsum_le_r2 H X d par Y xy :=
          Finset.sum_add_distrib
      _ ≤ _ := by rw [hrow2]; linarith
  have habs : |∑ xy : V × V, nsum_le_aY H X d par Y xy| ≤
      2 * |signedE H X d par| + 2 * (((X \ Y).card : ℝ) * nsum_le_Cr D d) := by
    have h1 := abs_sub_abs_le_abs_sub (∑ xy : V × V, nsum_le_aY H X d par Y xy)
      (∑ xy : V × V, nsum_le_b H X d par xy)
    rw [hB, abs_mul, abs_two] at h1
    rw [hB] at hdiff
    linarith
  rw [hA, abs_mul, abs_of_nonneg (nsum_le_kappa_nonneg d)]
  exact mul_le_mul_of_nonneg_left habs (nsum_le_kappa_nonneg d)

end generic

/-! ### The node -/

/-- The degree bound of the exterior graph (`GS_degree_le`). -/
lemma nsum_le_exH_deg {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)
    (l : List V) (x : V) (s : Finset V) (hs : ∀ y ∈ s, (exH P l).Adj x y) : s.card ≤ d + 1 := by
  have hsub : s ⊆ P.GS.neighborFinset x := fun y hy =>
    (SimpleGraph.mem_neighborFinset _ _ _).2 (hs y hy).1
  calc s.card ≤ (P.GS.neighborFinset x).card := Finset.card_le_card hsub
    _ = P.GS.degree x := SimpleGraph.card_neighborFinset_eq_degree _ _
    _ ≤ d + 1 := P.GS_degree_le x

/-- `q = (d+1) d^{-2} < 1` for `d ≥ 2`. -/
lemma nsum_le_q_lt {d : ℕ} (hd : 2 ≤ d) : ((d + 1 : ℕ) : ℝ) * ((d : ℝ)⁻¹) ^ 2 < 1 := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
  rw [inv_pow, ← div_eq_mul_inv, div_lt_one hdpos]
  push_cast
  nlinarith

/-- **[NSUM] The ordinary-root sum of `N`** (sparse.md (S1), (S2): "`|Σ_{ij}N_{ij}| ≤ CZ` … For this
chapter the number of exceptional roots is included in `Z`"; interpolation.md:161). Deterministic:
`Σ_{i,j∈Y} N_{ij} = κ(2·Σ_{E°} a^{r(x)+r(y)+1} − (chords touching a tree of `X ∖ Y`))`, and the
chords touching one tree have total weight at most `C_d` (each tree has at most `d^r` vertices at
depth `r`: a root has a pivot neighbour, so at most `d` exterior neighbours). -/
theorem nsum_le {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (l : List V)
      (par : V → Option V), IsBFSForest (exH P l) (exX P l) par →
      ∀ Y ⊆ exX P l, |∑ i ∈ Y, ∑ j ∈ Y, NMat (exH P l) (exX P l) d par i j| ≤
        C * (|signedE (exH P l) (exX P l) d par| + ((exX P l \ Y).card : ℝ)) := by
  have hq := nsum_le_q_lt hd
  have hκ0 := nsum_le_kappa_nonneg d
  have hCr0 : 0 ≤ nsum_le_Cr (d + 1) d := nsum_le_Cr_nonneg hq
  refine ⟨2 * nsum_le_kappa d * (1 + nsum_le_Cr (d + 1) d), by positivity, ?_⟩
  intro V _ _ P l par hpar Y _
  have h := nsum_le_generic (exH P l) (exX P l) hpar (D := d + 1) (d := d) (by omega)
    (nsum_le_exH_deg P l) hq Y
  have hs0 : 0 ≤ |signedE (exH P l) (exX P l) d par| := abs_nonneg _
  have hc0 : (0 : ℝ) ≤ ((exX P l \ Y).card : ℝ) := Nat.cast_nonneg _
  refine h.trans ?_
  have : 2 * |signedE (exH P l) (exX P l) d par| +
      2 * (((exX P l \ Y).card : ℝ) * nsum_le_Cr (d + 1) d) ≤
      2 * (1 + nsum_le_Cr (d + 1) d) *
        (|signedE (exH P l) (exX P l) d par| + ((exX P l \ Y).card : ℝ)) := by
    nlinarith [mul_nonneg hCr0 hs0]
  calc _ ≤ nsum_le_kappa d * (2 * (1 + nsum_le_Cr (d + 1) d) *
        (|signedE (exH P l) (exX P l) d par| + ((exX P l \ Y).card : ℝ))) :=
        mul_le_mul_of_nonneg_left this hκ0
    _ = _ := by ring

/-- The frozen statement under the name requested by the prover task. -/
theorem nsum_le_proof {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (l : List V)
      (par : V → Option V), IsBFSForest (exH P l) (exX P l) par →
      ∀ Y ⊆ exX P l, |∑ i ∈ Y, ∑ j ∈ Y, NMat (exH P l) (exX P l) d par i j| ≤
        C * (|signedE (exH P l) (exX P l) d par| + ((exX P l \ Y).card : ℝ)) :=
  nsum_le hd

end N
end SCForest
end CritFPTAS
