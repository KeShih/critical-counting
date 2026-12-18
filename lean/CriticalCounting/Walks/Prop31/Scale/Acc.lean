import CriticalCounting.Walks.Prop31.Scale.Darts
import CriticalCounting.Walks.Prop31.Geom.Green
import CriticalCounting.Walks.Prop31.Anova.All

/-!
# Walks/Prop31/Scale/Acc: accessibility, neighbourhood lists, directed sites

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §4
(`paper/critical-counting-walks.tex`, "The estimate on erasures"):

> For a vertex list or nonnegative weight `D` measure its accessibility by
> `b(D) = max_x (G D)(x)`. [...] Its list `A_j` comprises the closed neighborhoods of its
> vertices, including the predecessor and last vertex. Lists count multiplicities.

Blueprint `B1-sec4.md` §1.2, §1.3 (readout sites) and §1.6 (lists).

## Objects

* `gr G d S x z = 𝒢_S(x, z)`: the path matrix of the current graph `G[S]` (L3's `Geom.onSet`;
  `HardCore.Walk.green` = sum of `d^{-j}` over vertex-simple paths of length `j`).
* `AccLe G d S A c`: `b_S(A) ≤ c`, i.e. `(𝒢_S A)(x) ≤ c` for every `x ∈ S` (B1 takes the max over
  `x ∈ S_*`; only statements `b(·) ≤ c` occur, so the predicate form avoids empty maxima; for
  `c ≥ 0` it is L3's `bAcc G d S A ≤ c`).
* `indS D`: indicator weight of a set.  `nbhdList P β v`: the list `A` of the word `v` from the
  dart `β`: `𝟙_{N[pred β]} + Σ_{i=0}^{ℓ} 𝟙_{N[x_i]}` (multiplicities counted; dummy darts and a
  missing predecessor contribute nothing — totalized as in review R-B1, MINOR 1).  On words with all
  darts present it is L3's `nbW G (nomPath …)` (`Path.lean`).
* `siteAng G S site X`: the angle tuple of `d` directed sites `(c_i, X_i)` (absent site: `0`) at
  the erasure set `X`; `sitesOf P β`: the sites of a terminal dart, `angTuple_eq_siteAng`.

## Deviations
None.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Prop31.Scale

open Finset CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Top
open CriticalCounting.HardCore.Walk CriticalCounting.HardCore.Geometry

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Accessibility -/

section Acc

variable (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- The path matrix of the current graph `G[S]`. -/
def gr (S : Finset V) (x z : V) : ℝ := green (Geom.onSet G S) d x z

lemma gr_nonneg (S : Finset V) (x z : V) : 0 ≤ gr G d S x z := green_nonneg _ _

/-- `b_S(A) ≤ c`: `(𝒢_S A)(x) ≤ c` for every `x ∈ S`. -/
def AccLe (S : Finset V) (A : V → ℝ) (c : ℝ) : Prop := ∀ x ∈ S, ∑ z, gr G d S x z * A z ≤ c

variable {G d}

lemma AccLe.mono {S : Finset V} {A A' : V → ℝ} {c c' : ℝ} (h : AccLe G d S A' c)
    (hA : ∀ z, A z ≤ A' z) (hc : c ≤ c') : AccLe G d S A c' := fun x hx =>
  (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hA z) (gr_nonneg G d S x z)).trans
    ((h x hx).trans hc)

lemma AccLe.add {S : Finset V} {A A' : V → ℝ} {c c' : ℝ} (h : AccLe G d S A c)
    (h' : AccLe G d S A' c') : AccLe G d S (fun z => A z + A' z) (c + c') := fun x hx => by
  simp only [mul_add, sum_add_distrib]
  exact add_le_add (h x hx) (h' x hx)

end Acc

/-- Indicator weight of a set. -/
def indS (D : Finset V) : V → ℝ := fun z => if z ∈ D then 1 else 0

lemma indS_nonneg (D : Finset V) (z : V) : 0 ≤ indS D z := by unfold indS; split_ifs <;> norm_num

lemma indS_le_one (D : Finset V) (z : V) : indS D z ≤ 1 := by unfold indS; split_ifs <;> norm_num

lemma indS_union_le (D D' : Finset V) (z : V) : indS (D ∪ D') z ≤ indS D z + indS D' z := by
  unfold indS
  by_cases h : z ∈ D <;> by_cases h' : z ∈ D' <;> simp [h, h']

lemma indS_biUnion_le {κ : Type*} (s : Finset κ) (D : κ → Finset V) (z : V) :
    indS (s.biUnion D) z ≤ ∑ a ∈ s, indS (D a) z := by
  classical
  by_cases h : z ∈ s.biUnion D
  · obtain ⟨a, ha, hz⟩ := mem_biUnion.1 h
    rw [show indS (s.biUnion D) z = 1 by simp [indS, h]]
    calc (1 : ℝ) = indS (D a) z := by simp [indS, hz]
      _ ≤ _ := single_le_sum (fun b _ => indS_nonneg (D b) z) ha
  · rw [show indS (s.biUnion D) z = 0 by simp [indS, h]]
    exact sum_nonneg fun b _ => indS_nonneg _ _

lemma indS_le_of_subset {D : Finset V} {A : V → ℝ} (hA : ∀ z, 0 ≤ A z) (h : ∀ z ∈ D, 1 ≤ A z)
    (z : V) : indS D z ≤ A z := by
  unfold indS
  split_ifs with hz
  · exact h z hz
  · exact hA z

lemma indS_mono {D D' : Finset V} (h : D ⊆ D') (z : V) : indS D z ≤ indS D' z := by
  unfold indS
  by_cases hz : z ∈ D
  · simp [hz, h hz]
  · simp only [hz, if_false]; split_ifs <;> norm_num

/-! ### Neighbourhood lists -/

section Lists

variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (P : PortNumbering G d)

variable (G) in
/-- `𝟙_{N[y]}` for an optional vertex (`0` for none). -/
def nbO : Option V → V → ℝ
  | none, _ => 0
  | some y, z => indS (nbhd G y) z

lemma nbO_nonneg (y : Option V) (z : V) : 0 ≤ nbO G y z := by
  rcases y with _ | y
  · exact le_rfl
  · exact indS_nonneg _ _

/-- The list of the word `v` from the dart `β`: the closed neighbourhoods of the predecessor and
of the vertices at positions `0, …, ℓ` (multiplicities counted; dummy darts contribute nothing). -/
def nbhdList (β : Dart V d) {ℓ : ℕ} (v : Word d ℓ) : V → ℝ := fun z =>
  nbO G (P.nbr β.1 β.2) z + ∑ i ∈ range (ℓ + 1), nbO G ((drt P (some β) v i).map Prod.fst) z

/-- The list of a word from an optional dart (`0` from the dummy). -/
def nbhdListO : Option (Dart V d) → {ℓ : ℕ} → Word d ℓ → V → ℝ
  | none, _, _, _ => 0
  | some β, _, v, z => nbhdList P β v z

lemma nbhdList_nonneg (β : Dart V d) {ℓ : ℕ} (v : Word d ℓ) (z : V) : 0 ≤ nbhdList P β v z :=
  add_nonneg (nbO_nonneg (G := G) _ _) (sum_nonneg fun _ _ => nbO_nonneg (G := G) _ _)

lemma nbhdListO_nonneg (β : Option (Dart V d)) {ℓ : ℕ} (v : Word d ℓ) (z : V) :
    0 ≤ nbhdListO P β v z := by
  rcases β with _ | β
  · exact le_rfl
  · exact nbhdList_nonneg P β v z

/-- Erasures lie in the closed neighbourhood of the departing vertex. -/
lemma er_subset_nbhd (β : Dart V d) (k : Fin d) : er P β k ⊆ nbhd G β.1 := by
  intro y hy
  rcases (mem_er P).1 hy with rfl | ⟨k', -, hk'⟩
  · exact mem_insert_self _ _
  · refine mem_insert_of_mem ?_
    rw [SimpleGraph.mem_neighborFinset]
    exact (P.adj_iff _ _).2 ⟨_, hk'⟩

/-- Every erased vertex is counted by the list. -/
lemma one_le_nbhdList_of_mem_wErase (β : Dart V d) {ℓ : ℕ} (v : Word d ℓ) {z : V}
    (hz : z ∈ wErase P (some β) v) : 1 ≤ nbhdList P β v z := by
  obtain ⟨i, hi, hz⟩ := (mem_erUp P).1 hz
  rw [stepEr_of_lt P _ v hi] at hz
  rcases hd : drt P (some β) v i with _ | y
  · rw [hd] at hz; simp [erO] at hz
  · rw [hd] at hz
    have hzN : z ∈ nbhd G y.1 := er_subset_nbhd P y _ hz
    have h1 : nbO G ((drt P (some β) v i).map Prod.fst) z = 1 := by
      rw [hd]; simp [nbO, indS, hzN]
    have h2 : 1 ≤ ∑ i ∈ range (ℓ + 1), nbO G ((drt P (some β) v i).map Prod.fst) z := by
      rw [← h1]
      exact single_le_sum (f := fun j => nbO G ((drt P (some β) v j).map Prod.fst) z)
        (fun j _ => nbO_nonneg (G := G) _ _) (mem_range.2 (show i < ℓ + 1 by omega))
    unfold nbhdList
    linarith [nbO_nonneg (G := G) (P.nbr β.1 β.2) z]

/-- The erasures of a word are dominated by its list. -/
lemma indS_wErase_le (β : Dart V d) {ℓ : ℕ} (v : Word d ℓ) (z : V) :
    indS (wErase P (some β) v) z ≤ nbhdList P β v z :=
  indS_le_of_subset (nbhdList_nonneg P β v) (fun _ hz => one_le_nbhdList_of_mem_wErase P β v hz) z

end Lists

/-! ### Directed sites -/

section Sites

variable (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}

/-- The angle tuple of `d` directed sites at the erasure set `X`: site `i = (c_i, X_i)` carries
the angle of `c_i` in `S \ (X ∪ X_i)`; an absent site carries `0`. -/
def siteAng (S : Finset V) (site : Fin d → Option (V × Finset V)) (X : Finset V) : Fin d → ℝ :=
  fun i => match site i with
    | none => 0
    | some cX => hcAngle G (lamC d) (S \ (X ∪ cX.2)) cX.1

variable {G} (P : PortNumbering G d)

/-- The directed sites of a terminal dart: the prospective children through the `d` slots, with
their extra deletions `er β i` (which contain the predecessor `β.1`). -/
def sitesOf (β : Dart V d) : Fin d → Option (V × Finset V) :=
  fun i => (P.nbr β.1 (β.2.succAbove i)).map fun c => (c, er P β i)

lemma angTuple_eq_siteAng (S X : Finset V) (β : Dart V d) :
    angTuple P S X β = siteAng G S (sitesOf P β) X := by
  funext i
  unfold angTuple siteAng sitesOf
  rcases P.nbr β.1 (β.2.succAbove i) with _ | c <;> rfl

lemma sitesOf_spec (β : Dart V d) (i : Fin d) (c : V) (X : Finset V)
    (h : sitesOf P β i = some (c, X)) : X.card ≤ d ∧ ∃ y ∈ X, G.Adj c y := by
  unfold sitesOf at h
  rcases hc : P.nbr β.1 (β.2.succAbove i) with _ | c'
  · rw [hc] at h; cases h
  · rw [hc] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨card_er_le P β i, β.1, mem_er_self P β i, ((P.adj_iff _ _).2 ⟨_, hc⟩).symm⟩

end Sites

end CriticalCounting.Walks.Prop31.Scale
