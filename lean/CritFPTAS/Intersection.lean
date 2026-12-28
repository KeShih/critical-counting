import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.FieldTheory.Finiteness
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.List.Infix
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Group.Conj
import Mathlib.Tactic.Group
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# The combinatorial core of the path intersection theorem

Sources: `intersection.md` §3 (Lemma 3), `paper/parts/intersection.tex` (Lemma `lem:switch`, paragraphs
"Counting circuits" and "Outputs and recovery"), `formalization/reports/C1-intersection.md` (Lemma T and
Proposition R), and its reference implementation `formalization/checks/C1/switchlib.py`.

## Part I. The circuit identity (Traldi, arXiv:0903.4405, Thm. 4, connected case)

A double occurrence word `D : DOW k` is an Euler circuit `Γ` of a 4-regular graph on `k` vertices,
recorded as the positions `vis i false < vis i true` of the two visits of each vertex. Its arcs are
`Fin (2k)` (arc `s` runs from visit `s` to visit `s+1 mod 2k`). At every vertex a transition
`t i : Trans` (follow / cross = orientation-consistent / flip = orientation-inconsistent) glues the four
arc-ends; `DOW.numCircuits` counts the resulting closed circuits (components of the gluing graph).
`DOW.numCircuits_eq`: for `k ≥ 1`, `#circuits = 1 + ν(I[S,S] + Diag(1_{flip}))`, `S` = non-follow
vertices, `I` = interlace matrix over `𝔽₂`, `ν` = nullity. Proof: the increment bijection of
`C1-intersection.md` §2.2.

## Part II. Path pairs: the switch and third-pairing counts

`Skel k` is the skeleton of a path pair with `k` marks (`π` = rank along `P` of the marks indexed in
`Q`-order; `opp` = opposite directions). Ports `(c, n)` are the `2k+2` arm/link positions along each
path; the pairings `ω/σ/τ` (`PTrans.orig/switch/third`) are defined physically on arms `(mark, end, path)`
exactly as in `C1-intersection.md` §2.1 / `switchlib.pairs_at`. `Skel.M` is the matrix (8) /
`eq:interlace`. Proved: `numCircuits_switch` (switching `S` gives `1 + dim ker M[S,S]` circuits),
`numCircuits_third` (`1 + a`, `a = dim ker (M + I)`), the mixed form, and
`numCircuits_switch_eq_one_iff` (single circuit ⟺ `det M[S,S] = 1`, so there are `N(M)` such `S`).

## Part III. Proposition R (recovery multiplicity)

`DPair` is a path pair given by its decomposition at the marks (`DPair.Valid` characterises the
decompositions of pairs of vertex-simple paths at their maximal common segments; `exists_decomp`
proves that every pair of vertex-simple paths, given as vertex lists, has one). `DPair.Φ` is the
forward map `(P, Q, S) ↦ (A, B, ε)` of `C1-intersection.md` §2.3 (checked against `switchlib.phi`):
trace the single circuit of the switch set `S` from the tail of `L1`, restore the marks, cut at the
links. `SwitchTriple` packages `(P, Q, S)` with `P, Q` vertex lists and the chosen decomposition
`decomp P Q`; `SwitchTriple.Good` is `(P, Q, S) ∈ 𝒯` (`good_iff`: `P, Q` vertex-simple and a single
circuit, equivalently `det M[S,S] = 1`).

* `propR` / `propR_simple`: for every output `O`, all preimages have the same `a = dim ker (M + I)`
  and `|Φ⁻¹(O)| ≤ 2^a` (the fibre is finite).
* `output_edges_perm`, `output_length`: the output uses exactly the edges of `P` and `Q`, so
  `|A| + |B| = |P| + |Q|` (the weight identity of Corollary 9).

The proof follows `C1-intersection.md` §2.5: the output determines its cut points (`tokens_unique`:
doubled edges = mark edges, `doubled_iff`), the third-pairing graph `theta` of the output has
`1 + a` components (`DPair.card_theta`, via `numCircuits_third`), the colouring of the output pieces
by the path containing them is a proper colouring forced at `L1` (`chi_proper`), it determines
`P` and `Q` (`join_eq_of_chi`: a vertex-simple path is determined by an end and its edge set) and
`S` (`switch_eq`), and there are at most `2^(c-1)` such colourings (`card_proper_le`).
-/

namespace CritFPTAS.Intersection

open Finset

/-! ## Labelings constant on components -/

section Components

variable {α : Type*} (G : SimpleGraph α)

/-- Binary labelings that are constant along every edge of `G`. -/
def constLabels : Set (α → ZMod 2) := {f | ∀ a b, G.Adj a b → f a = f b}

/-- `constLabels G` is in bijection with the labelings of the connected components. -/
theorem constLabels_walk (f : constLabels G) {v w : α} (p : G.Walk v w) : f.1 v = f.1 w := by
  induction p with
  | nil => rfl
  | cons h p ih => exact (f.2 _ _ h).trans ih

def constLabelsEquiv : constLabels G ≃ (G.ConnectedComponent → ZMod 2) where
  toFun f := fun C => C.lift f.1 (fun v w p _ => constLabels_walk G f p)
  invFun g := ⟨fun v => g (G.connectedComponentMk v), fun a b h => by
    simp only [SimpleGraph.ConnectedComponent.sound h.reachable]⟩
  left_inv f := by
    ext v
    simp
  right_inv g := by
    funext C
    induction C using SimpleGraph.ConnectedComponent.ind with
    | h v => simp

theorem natCard_constLabels [Finite α] :
    Nat.card (constLabels G) = 2 ^ Nat.card G.ConnectedComponent := by
  rw [Nat.card_congr (constLabelsEquiv G), Nat.card_fun, Nat.card_zmod]

end Components

/-! ## Double occurrence words -/

/-- Cyclic predecessor on `Fin n`. -/
def prev {n : ℕ} (s : Fin n) : Fin n :=
  ⟨(s.val + n - 1) % n, Nat.mod_lt _ (by have := s.isLt; omega)⟩

theorem prev_val_of_pos {n : ℕ} (s : Fin n) (h : 0 < s.val) : (prev s).val = s.val - 1 := by
  unfold prev
  simp only
  have := s.isLt
  rw [show s.val + n - 1 = (s.val - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem prev_val_of_zero {n : ℕ} (s : Fin n) (h : s.val = 0) : (prev s).val = n - 1 := by
  unfold prev
  simp only
  have := s.isLt
  rw [h, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]

/-- The three transitions at a 4-valent vertex `i` of an Euler circuit, relative to the
orientation of the circuit. If the circuit visits `i` at positions `u < v`, the four arc-ends at
`i` are `in₁ = β_{u-1}`, `out₁ = β_u`, `in₂ = β_{v-1}`, `out₂ = β_v`. -/
inductive Trans
  /-- `in₁–out₁`, `in₂–out₂`: the transition of the circuit itself. -/
  | follow
  /-- `in₁–out₂`, `in₂–out₁`: the orientation-consistent other transition. -/
  | cross
  /-- `in₁–in₂`, `out₁–out₂`: the orientation-inconsistent transition. -/
  | flip
  deriving DecidableEq

/-- `Trans.Joins t in₁ out₁ in₂ out₂ a b`: the transition `t` joins the arc-end `a` to `b`. -/
def Trans.Joins {X : Type*} : Trans → X → X → X → X → X → X → Prop
  | .follow, in₁, out₁, in₂, out₂, a, b => (a = in₁ ∧ b = out₁) ∨ (a = in₂ ∧ b = out₂)
  | .cross, in₁, out₁, in₂, out₂, a, b => (a = in₁ ∧ b = out₂) ∨ (a = in₂ ∧ b = out₁)
  | .flip, in₁, out₁, in₂, out₂, a, b => (a = in₁ ∧ b = in₂) ∨ (a = out₁ ∧ b = out₂)

/-- A double occurrence word on the letters `Fin k`: a cyclic word of length `2k` in which every
letter occurs exactly twice, given by the positions `vis i false < vis i true` of the two visits of
letter `i`. Position `s` of the word is a visit of an Euler circuit `Γ` of a 4-regular graph to the
vertex `i`; the arc `β_s` of `Γ` runs from visit `s` to visit `s + 1 (mod 2k)`. -/
structure DOW (k : ℕ) where
  vis : Fin k → Bool → Fin (2 * k)
  vis_inj : Function.Injective (fun p : Fin k × Bool => vis p.1 p.2)
  vis_lt : ∀ i, vis i false < vis i true

namespace DOW

variable {k : ℕ} (D : DOW k)

/-- Arcs `a, b` (indexed by `Fin (2k)`) are joined at some letter by the transitions `t`. -/
def joined (t : Fin k → Trans) (a b : Fin (2 * k)) : Prop :=
  ∃ i, (t i).Joins (prev (D.vis i false)) (D.vis i false) (prev (D.vis i true)) (D.vis i true) a b

/-- The graph on arcs whose components are the closed circuits obtained by using the
transitions `t`. -/
def circuitGraph (t : Fin k → Trans) : SimpleGraph (Fin (2 * k)) :=
  SimpleGraph.fromRel (D.joined t)

/-- The number of circuits obtained from the transitions `t`. -/
noncomputable def numCircuits (t : Fin k → Trans) : ℕ :=
  Nat.card (D.circuitGraph t).ConnectedComponent

/-- Interlacement over `𝔽₂`: the parity of the number of visits of `j` strictly between the two
visits of `i`. (It vanishes for `j = i`, and is symmetric.) -/
def interlace (i j : Fin k) : ZMod 2 :=
  ∑ b : Bool, if D.vis i false < D.vis j b ∧ D.vis j b < D.vis i true then 1 else 0

/-- The interlace matrix of the word, with zero diagonal. -/
def interlaceMatrix : Matrix (Fin k) (Fin k) (ZMod 2) := fun i j => D.interlace i j

end DOW

/-- Nullity over `𝔽₂`. -/
noncomputable def nullity {ι : Type*} [Fintype ι] (A : Matrix ι ι (ZMod 2)) : ℕ :=
  Module.finrank (ZMod 2) (LinearMap.ker A.mulVecLin)

/-- Traldi's matrix `I_P` for the transition system `t`: rows and columns of the letters where `t`
follows the circuit are deleted; the diagonal is `1` exactly at the orientation-inconsistent
transitions. -/
def traldiMatrix {k : ℕ} (D : DOW k) (t : Fin k → Trans) :
    Matrix {i // t i ≠ .follow} {i // t i ≠ .follow} (ZMod 2) :=
  D.interlaceMatrix.submatrix Subtype.val Subtype.val +
    Matrix.diagonal (fun i => if t i.1 = .flip then 1 else 0)


/-! ### Proof of the circuit identity -/

theorem zmod2_neg (a : ZMod 2) : -a = a := by fin_cases a <;> rfl

theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl

/-- Telescoping along the linear order between two positions. -/
theorem tele {n : ℕ} (f : Fin n → ZMod 2) (u : Fin n) :
    ∀ (m : ℕ) (v : Fin n), v.val = u.val + 1 + m →
      f (prev v) - f u = ∑ s ∈ Ioo u v, (f s - f (prev s)) := by
  intro m
  induction m with
  | zero =>
    intro v hv
    have hp : prev v = u := Fin.ext (by rw [prev_val_of_pos v (by omega)]; omega)
    have hI : Ioo u v = ∅ := by
      ext s; simp only [mem_Ioo, Fin.lt_def, notMem_empty, iff_false]; omega
    rw [hp, hI, sum_empty, sub_self]
  | succ m ih =>
    intro v hv
    have hpv : (prev v).val = u.val + 1 + m := by rw [prev_val_of_pos v (by omega)]; omega
    have h1 := ih (prev v) hpv
    have hI : Ioo u v = insert (prev v) (Ioo u (prev v)) := by
      ext s
      simp only [mem_Ioo, mem_insert, Fin.lt_def, Fin.ext_iff]
      rw [prev_val_of_pos v (by omega)]; omega
    have hnot : prev v ∉ Ioo u (prev v) := by simp
    rw [hI, sum_insert hnot, ← h1]
    ring

theorem tele' {n : ℕ} (f : Fin n → ZMod 2) {u v : Fin n} (h : u < v) :
    f (prev v) - f u = ∑ s ∈ Ioo u v, (f s - f (prev s)) :=
  tele f u (v.val - u.val - 1) v (by rw [Fin.lt_def] at h; omega)

/-- `f` is constant on the two pairs of arc-ends joined by the transition. -/
def Trans.Respects {X : Type*} (f : X → ZMod 2) : Trans → X → X → X → X → Prop
  | .follow, a, b, c, d => f a = f b ∧ f c = f d
  | .cross, a, b, c, d => f a = f d ∧ f c = f b
  | .flip, a, b, c, d => f a = f c ∧ f b = f d

theorem Trans.joins_iff_respects {X : Type*} (t : Trans) (f : X → ZMod 2) (a b c d : X) :
    (∀ x y, t.Joins a b c d x y → f x = f y) ↔ t.Respects f a b c d := by
  cases t <;> simp only [Trans.Joins, Trans.Respects] <;> constructor
  all_goals first
    | (intro h; exact ⟨h _ _ (Or.inl ⟨rfl, rfl⟩), h _ _ (Or.inr ⟨rfl, rfl⟩)⟩)
    | (rintro ⟨h1, h2⟩ x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> assumption)

namespace DOW

variable {k : ℕ} (D : DOW k)

theorem vis_bijective : Function.Bijective (fun p : Fin k × Bool => D.vis p.1 p.2) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨D.vis_inj, by simp [mul_comm]⟩

/-- Positions of the word are exactly the visits. -/
noncomputable def visEquiv : Fin k × Bool ≃ Fin (2 * k) := Equiv.ofBijective _ D.vis_bijective

/-- The letter visited at a position. -/
noncomputable def letter (s : Fin (2 * k)) : Fin k := (D.visEquiv.symm s).1

theorem vis_letter (s : Fin (2 * k)) : D.vis (D.letter s) (D.visEquiv.symm s).2 = s :=
  D.visEquiv.apply_symm_apply s

theorem letter_vis (i : Fin k) (b : Bool) : D.letter (D.vis i b) = i := by
  have : D.visEquiv (i, b) = D.vis i b := rfl
  rw [letter, ← this, Equiv.symm_apply_apply]

theorem sum_Ioo_letter (g : Fin k → ZMod 2) (i : Fin k) :
    ∑ s ∈ Ioo (D.vis i false) (D.vis i true), g (D.letter s) = ∑ j, g j * D.interlace i j := by
  have hsplit : ∑ s ∈ Ioo (D.vis i false) (D.vis i true), g (D.letter s) =
      ∑ s, if s ∈ Ioo (D.vis i false) (D.vis i true) then g (D.letter s) else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hsplit, ← D.visEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [interlace, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  have : D.visEquiv (j, b) = D.vis j b := rfl
  simp only [this, letter_vis, mem_Ioo]

theorem mem_constLabels_iff (t : Fin k → Trans) (f : Fin (2 * k) → ZMod 2) :
    f ∈ constLabels (D.circuitGraph t) ↔
      ∀ i, (t i).Respects f (prev (D.vis i false)) (D.vis i false) (prev (D.vis i true))
        (D.vis i true) := by
  constructor
  · intro hf i
    rw [← Trans.joins_iff_respects]
    intro x y hxy
    by_cases hne : x = y
    · rw [hne]
    · exact hf x y ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hne, Or.inl ⟨i, hxy⟩⟩)
  · intro h a b hab
    rw [circuitGraph, SimpleGraph.fromRel_adj] at hab
    rcases hab.2 with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact ((Trans.joins_iff_respects _ _ _ _ _ _).2 (h i)) a b hi
    · exact (((Trans.joins_iff_respects _ _ _ _ _ _).2 (h i)) b a hi).symm

/-- Extension by zero of a vector indexed by the non-`follow` letters. -/
def ext (t : Fin k → Trans) (x : {i // t i ≠ .follow} → ZMod 2) (j : Fin k) : ZMod 2 :=
  if h : t j = .follow then 0 else x ⟨j, h⟩

theorem mulVec_traldi (t : Fin k → Trans) (x : {i // t i ≠ .follow} → ZMod 2)
    (i : {i // t i ≠ .follow}) :
    (traldiMatrix D t).mulVec x i =
      (∑ j, ext t x j * D.interlace i.1 j) + (if t i.1 = .flip then x i else 0) := by
  simp only [traldiMatrix, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal]
  congr 1
  · simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, interlaceMatrix]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun j => t j ≠ .follow)]
    have h2 : ∑ j : {j // ¬ (t j ≠ .follow)}, ext t x j.1 * D.interlace i.1 j.1 = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      simp [ext, not_not.mp j.2]
    rw [h2, add_zero]
    apply Finset.sum_congr rfl
    intro j _
    simp [ext, j.2, mul_comm]
  · split_ifs <;> simp

/-- The increment at the first visit of each non-`follow` letter. -/
def xOf (t : Fin k → Trans) (f : Fin (2 * k) → ZMod 2) : {i // t i ≠ .follow} → ZMod 2 :=
  fun i => f (D.vis i.1 false) - f (prev (D.vis i.1 false))

theorem incr_vis (t : Fin k → Trans) (f : Fin (2 * k) → ZMod 2)
    (hf : f ∈ constLabels (D.circuitGraph t)) (j : Fin k) (b : Bool) :
    f (D.vis j b) - f (prev (D.vis j b)) = ext t (D.xOf t f) j := by
  have hr := (D.mem_constLabels_iff t f).1 hf j
  cases b <;> cases h : t j <;> rw [h] at hr <;> simp only [Trans.Respects] at hr <;>
    simp only [ext, xOf, h, reduceCtorEq, dite_true, dite_false]
  · rw [hr.1, sub_self]
  · rw [hr.2, sub_self]
  · rw [← hr.1, hr.2, ← zmod2_neg (f (D.vis j false) - f (prev (D.vis j false)))]; ring
  · rw [hr.1, hr.2]

theorem incr_eq (t : Fin k → Trans) (f : Fin (2 * k) → ZMod 2)
    (hf : f ∈ constLabels (D.circuitGraph t)) (s : Fin (2 * k)) :
    f s - f (prev s) = ext t (D.xOf t f) (D.letter s) := by
  have := D.incr_vis t f hf (D.letter s) (D.visEquiv.symm s).2
  rwa [D.vis_letter] at this

theorem sigma_eq (t : Fin k → Trans) (f : Fin (2 * k) → ZMod 2) (g : Fin k → ZMod 2)
    (hg : ∀ s, f s - f (prev s) = g (D.letter s)) (i : Fin k) :
    f (prev (D.vis i true)) - f (D.vis i false) = ∑ j, g j * D.interlace i j := by
  rw [tele' f (D.vis_lt i), ← D.sum_Ioo_letter]
  exact Finset.sum_congr rfl (fun s _ => hg s)

theorem sum_letter (g : Fin k → ZMod 2) : ∑ s, g (D.letter s) = 0 := by
  rw [← D.visEquiv.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro j _
  have h1 : ∀ b, D.letter (D.visEquiv (j, b)) = j := fun b => D.letter_vis j b
  simp only [h1, Fintype.sum_bool, zmod2_add_self]

/-- The labelings constant on circuits are in bijection with `𝔽₂ × ker (I_P)`. -/
theorem card_constLabels (t : Fin k → Trans) (hk : 0 < k) :
    Nat.card (constLabels (D.circuitGraph t)) = 2 * 2 ^ nullity (traldiMatrix D t) := by
  set A := traldiMatrix D t
  let z : Fin (2 * k) := ⟨0, by omega⟩
  have hker : ∀ f : constLabels (D.circuitGraph t), D.xOf t f.1 ∈ LinearMap.ker A.mulVecLin := by
    intro f
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext i
    rw [D.mulVec_traldi, Pi.zero_apply]
    have hs := D.sigma_eq t f.1 (ext t (D.xOf t f.1)) (D.incr_eq t f.1 f.2) i.1
    rw [← hs]
    have hr := (D.mem_constLabels_iff t f.1).1 f.2 i.1
    have hi := i.2
    cases h : t i.1
    · exact absurd h hi
    · rw [h] at hr
      simp only [Trans.Respects] at hr
      rw [hr.2]; simp
    · rw [h] at hr
      simp only [Trans.Respects] at hr
      simp only [if_true, xOf]
      rw [← hr.1]
      ring
  let Ψ : constLabels (D.circuitGraph t) → ZMod 2 × LinearMap.ker A.mulVecLin :=
    fun f => (f.1 z, ⟨D.xOf t f.1, hker f⟩)
  have hbij : Function.Bijective Ψ := by
    constructor
    · intro f f' hff'
      simp only [Ψ, Prod.mk.injEq, Subtype.mk.injEq] at hff'
      obtain ⟨h0, hx⟩ := hff'
      have hinc : ∀ s, f.1 s - f.1 (prev s) = f'.1 s - f'.1 (prev s) := by
        intro s
        rw [D.incr_eq t f.1 f.2, D.incr_eq t f'.1 f'.2, hx]
      apply Subtype.ext
      funext s
      obtain ⟨n, hn⟩ := s
      induction n with
      | zero => exact h0
      | succ n ih =>
        have hp : prev (⟨n + 1, hn⟩ : Fin (2 * k)) = ⟨n, by omega⟩ :=
          Fin.ext (by rw [prev_val_of_pos _ (by simp)]; simp)
        have := hinc ⟨n + 1, hn⟩
        rw [hp, ih (by omega)] at this
        exact sub_left_injective this
    · rintro ⟨c, ⟨x, hx⟩⟩
      set g := ext t x with hg_def
      let δ : Fin (2 * k) → ZMod 2 := fun s => g (D.letter s)
      let f : Fin (2 * k) → ZMod 2 := fun s => c + ∑ r ∈ Ioc z s, δ r
      have hf0 : f z = c := by simp [f]
      have hinc : ∀ s, f s - f (prev s) = δ s := by
        intro s
        by_cases hs : 0 < s.val
        · have hI : Ioc z s = insert s (Ioc z (prev s)) := by
            ext r
            simp only [mem_Ioc, mem_insert, Fin.le_def, Fin.lt_def, Fin.ext_iff, z]
            rw [prev_val_of_pos s hs]; omega
          have hnot : s ∉ Ioc z (prev s) := by
            simp only [mem_Ioc, Fin.le_def, Fin.lt_def, z]
            rw [prev_val_of_pos s hs]; omega
          simp only [f]
          rw [hI, sum_insert hnot]; ring
        · have hsz : s = z := Fin.ext (by simp [z]; omega)
          have hall : (Finset.univ : Finset (Fin (2 * k))) = insert z (Ioc z (prev z)) := by
            ext r
            simp only [mem_univ, mem_insert, mem_Ioc, Fin.le_def, Fin.lt_def, Fin.ext_iff, true_iff]
            rw [prev_val_of_zero z rfl]; have := r.isLt; simp only [z]; omega
          have hnot : z ∉ Ioc z (prev z) := by simp
          have htot := D.sum_letter g
          rw [hall, sum_insert hnot] at htot
          rw [hsz]
          simp only [f, Ioc_self, sum_empty]
          have : ∑ r ∈ Ioc z (prev z), δ r = δ z := by
            have h2 : δ z + ∑ r ∈ Ioc z (prev z), δ r = 0 := htot
            rw [← zmod2_neg (δ z)]; exact eq_neg_of_add_eq_zero_right h2
          rw [this]
          have h2 := zmod2_add_self (δ z)
          linear_combination -h2
      have hmem : f ∈ constLabels (D.circuitGraph t) := by
        rw [D.mem_constLabels_iff]
        intro i
        have hs := D.sigma_eq t f g hinc i
        have hu := hinc (D.vis i false)
        have hv := hinc (D.vis i true)
        simp only [δ, letter_vis] at hu hv
        cases h : t i
        · simp only [Trans.Respects]
          have hgi : g i = 0 := by simp [hg_def, ext, h]
          rw [hgi] at hu hv
          exact ⟨(sub_eq_zero.1 hu).symm, (sub_eq_zero.1 hv).symm⟩
        · have hAi := congrFun hx ⟨i, by simp [h]⟩
          rw [Matrix.mulVecLin_apply, D.mulVec_traldi, Pi.zero_apply] at hAi
          simp only [h, reduceCtorEq, if_false, add_zero] at hAi
          rw [← hs] at hAi
          simp only [Trans.Respects]
          constructor
          · have : f (D.vis i true) - f (prev (D.vis i false)) =
                (f (D.vis i true) - f (prev (D.vis i true))) +
                (f (prev (D.vis i true)) - f (D.vis i false)) +
                (f (D.vis i false) - f (prev (D.vis i false))) := by ring
            rw [hu, hv, hAi, add_zero, zmod2_add_self] at this
            exact (sub_eq_zero.1 this).symm
          · exact (sub_eq_zero.1 hAi)
        · have hAi := congrFun hx ⟨i, by simp [h]⟩
          rw [Matrix.mulVecLin_apply, D.mulVec_traldi, Pi.zero_apply] at hAi
          simp only [h, if_true] at hAi
          have hgi : g i = x ⟨i, by simp [h]⟩ := by simp [hg_def, ext, h]
          rw [← hs, ← hgi] at hAi
          simp only [Trans.Respects]
          constructor
          · have : f (prev (D.vis i true)) - f (prev (D.vis i false)) =
                (f (prev (D.vis i true)) - f (D.vis i false)) +
                (f (D.vis i false) - f (prev (D.vis i false))) := by ring
            rw [hu, hAi] at this
            exact (sub_eq_zero.1 this).symm
          · have : f (D.vis i true) - f (D.vis i false) =
                (f (D.vis i true) - f (prev (D.vis i true))) +
                (f (prev (D.vis i true)) - f (D.vis i false)) := by ring
            rw [hv, add_comm, hAi] at this
            exact (sub_eq_zero.1 this).symm
      refine ⟨⟨f, hmem⟩, ?_⟩
      simp only [Ψ, Prod.mk.injEq, Subtype.mk.injEq]
      refine ⟨hf0, ?_⟩
      funext i
      have := hinc (D.vis i.1 false)
      simp only [δ, letter_vis] at this
      simp only [xOf, this, hg_def, ext, i.2, dite_false]
  rw [Nat.card_congr (Equiv.ofBijective Ψ hbij), Nat.card_prod, Nat.card_zmod,
    Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, nullity]

/-- **Circuit identity** (connected case of Traldi's extended Cohn–Lempel equality,
arXiv:0903.4405, Thm. 4): the transitions `t` produce `1 + ν(I_P)` circuits. -/
theorem numCircuits_eq (t : Fin k → Trans) (hk : 0 < k) :
    D.numCircuits t = 1 + nullity (traldiMatrix D t) := by
  have h1 := natCard_constLabels (D.circuitGraph t)
  rw [D.card_constLabels t hk] at h1
  apply Nat.pow_right_injective (le_refl 2)
  simp only [numCircuits]
  rw [← h1, pow_add, pow_one]

end DOW


theorem natCard_ker_eq {ι : Type*} [Fintype ι] (A : Matrix ι ι (ZMod 2)) :
    Nat.card (LinearMap.ker A.mulVecLin) = 2 ^ nullity A := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, nullity]

theorem nullity_submatrix_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι'] (A : Matrix ι ι (ZMod 2))
    (e : ι' ≃ ι) : nullity (A.submatrix e e) = nullity A := by
  apply Nat.pow_right_injective (le_refl 2)
  simp only [← natCard_ker_eq]
  apply Nat.card_congr
  refine {
    toFun := fun x => ⟨x.1 ∘ e.symm, ?_⟩
    invFun := fun y => ⟨y.1 ∘ e, ?_⟩
    left_inv := fun x => by ext i; simp
    right_inv := fun y => by ext i; simp }
  · have hx := x.2
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.submatrix_mulVec_equiv] at hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext i
    have := congrFun hx (e.symm i)
    simpa using this
  · have hy := y.2
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hy
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.submatrix_mulVec_equiv]
    funext i
    simp only [Function.comp_apply, Pi.zero_apply]
    have : y.1 ∘ e ∘ e.symm = y.1 := by ext j; simp
    rw [Function.comp_assoc, this, hy]; rfl

theorem nullity_eq_zero_iff_det {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι (ZMod 2)) :
    nullity A = 0 ↔ A.det = 1 := by
  have hz2 : ∀ d : ZMod 2, d = 0 ∨ d = 1 := by decide
  have hdet : A.det = 0 ∨ A.det = 1 := hz2 _
  rw [nullity, Submodule.finrank_eq_zero]
  constructor
  · intro h
    rcases hdet with hd | hd
    · obtain ⟨v, hv, hAv⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := A)).2 hd
      exfalso
      have : v ∈ LinearMap.ker A.mulVecLin := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hAv
      rw [h] at this
      exact hv ((Submodule.mem_bot _).1 this)
    · exact hd
  · intro h
    rw [eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    rw [Submodule.mem_bot]
    by_contra hne
    have := (Matrix.exists_mulVec_eq_zero_iff (M := A)).1 ⟨v, hne, hv⟩
    rw [h] at this; exact one_ne_zero this

theorem nullity_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι] (A : Matrix ι ι (ZMod 2)) :
    nullity A = 0 := by
  rw [nullity]
  apply Module.finrank_zero_of_subsingleton

theorem DOW.interlace_self {k : ℕ} (D : DOW k) (i : Fin k) : D.interlace i i = 0 := by
  have := D.vis_lt i
  simp only [DOW.interlace, Fintype.sum_bool]
  rw [if_neg (by intro h; exact lt_irrefl _ h.2), if_neg (by intro h; exact lt_irrefl _ h.1)]
  simp

/-! ## Part II: path pairs and the port model -/

/-- The skeleton of a path pair `(P, Q)` with `k` marks. Marks are indexed `0, …, k-1` in their
order along `Q`; `π i` is the rank of mark `i` along `P`, and `opp i` records that `Q` traverses
mark `i` in the direction opposite to `P`. -/
structure Skel (k : ℕ) where
  π : Equiv.Perm (Fin k)
  opp : Fin k → Bool

/-- Ports. `(c, n)` is the `n`-th port along path `c` (`false` = `P`, `true` = `Q`),
`n ∈ {0, …, 2k+1}`: port `0` is the link end at the start of the path, port `2k+1` the link end at
its end, and ports `2j+1, 2j+2` are the arms through which the path enters and leaves its `j`-th
mark. The `j`-th piece of path `c` (the subwalk between consecutive marks, or between a path end and
a mark) runs from port `(c, 2j)` to port `(c, 2j+1)`. Concretely `(P,0)` is the head of `L2`
(start of `P`), `(P,2k+1)` the tail of `L1` (end of `P`), `(Q,0)` the head of `L1` (start of
`Q`) and `(Q,2k+1)` the tail of `L2` (end of `Q`). -/
abbrev Port (k : ℕ) := Bool × Fin (2 * k + 2)

/-- The other end of the piece at a port: `(c, n) ↦ (c, n xor 1)`. -/
def pieceMate {k : ℕ} (p : Port k) : Port k :=
  (p.1, ⟨if p.2.val % 2 = 0 then p.2.val + 1 else p.2.val - 1, by
    have := p.2.isLt; split_ifs <;> omega⟩)

/-- The other end of the artificial link at a link port: `L1 = (P,2k+1)–(Q,0)`,
`L2 = (Q,2k+1)–(P,0)`. -/
def linkMate {k : ℕ} (p : Port k) : Port k :=
  (!p.1, if p.2.val = 0 then ⟨2 * k + 1, by omega⟩ else ⟨0, by omega⟩)

namespace Skel

variable {k : ℕ} (sk : Skel k)

/-- The arm `(i, e, c)`: the half-edge of path `c` at the physical end `e` of mark `i`
(`e = false`: the end `x_i` at which `P` enters the mark; `e = true`: the end `y_i` at which `P`
leaves it), as a port. -/
def armPort (i : Fin k) (e c : Bool) : Port k :=
  match c with
  | true => (true, ⟨2 * i.val + 1 + (xor (sk.opp i) e).toNat, by
      have := i.isLt; have := Bool.toNat_le (xor (sk.opp i) e); omega⟩)
  | false => (false, ⟨2 * (sk.π i).val + 1 + e.toNat, by
      have := (sk.π i).isLt; have := Bool.toNat_le e; omega⟩)

/-- The arm at a port, if the port is not a link end. -/
def portArm (p : Port k) : Option (Fin k × Bool × Bool) :=
  if h : 0 < p.2.val ∧ p.2.val < 2 * k + 1 then
    match p.1 with
    | true =>
      some (⟨(p.2.val - 1) / 2, by omega⟩,
        xor (sk.opp ⟨(p.2.val - 1) / 2, by omega⟩) (decide ((p.2.val - 1) % 2 = 1)), true)
    | false =>
      some (sk.π.symm ⟨(p.2.val - 1) / 2, by omega⟩, decide ((p.2.val - 1) % 2 = 1), false)
  else none

end Skel

/-- The three pairings of the four arms at a mark (`intersection.tex`, proof of `lem:switch`):
`orig` (`ω`) joins the two arms of the same path, across the mark; `switch` (`σ`) joins arms of
different paths at different physical ends, across the mark; `third` (`τ`) joins the two arms at
the same physical end, bypassing the mark. -/
inductive PTrans
  | orig
  | switch
  | third
  deriving DecidableEq

/-- The partner `(e', c')` of the arm `(e, c)` (physical end, path) under a pairing. -/
def PTrans.partner : PTrans → Bool → Bool → Bool × Bool
  | .orig, e, c => (!e, c)
  | .switch, e, c => (!e, !c)
  | .third, e, c => (e, !c)

namespace Skel

variable {k : ℕ} (sk : Skel k)

/-- The pairing involution on ports: at each mark the pairing `t i`; the two links at link ends. -/
def pair (t : Fin k → PTrans) (p : Port k) : Port k :=
  match sk.portArm p with
  | some (i, e, c) => sk.armPort i ((t i).partner e c).1 ((t i).partner e c).2
  | none => linkMate p

/-- The 2-regular structure on ports: pieces (and links) glued by the pairings `t`. Its connected
components are the closed circuits. -/
def portGraph (t : Fin k → PTrans) : SimpleGraph (Port k) :=
  SimpleGraph.fromRel (fun p q => q = pieceMate p ∨ q = sk.pair t p)

/-- The number of circuits obtained by the pairings `t`. -/
noncomputable def numCircuits (t : Fin k → PTrans) : ℕ :=
  Nat.card (sk.portGraph t).ConnectedComponent

/-- The interlace matrix (8) of `intersection.md` (= `eq:interlace` of `intersection.tex`):
`M_ij = 1{π_i < π_j}` for `i < j` (symmetrically extended) and `M_ii = 1{opposite directions}`. -/
def M : Matrix (Fin k) (Fin k) (ZMod 2) := fun i j =>
  if i = j then (if sk.opp i then 1 else 0)
  else if i < j then (if sk.π i < sk.π j then 1 else 0)
  else (if sk.π j < sk.π i then 1 else 0)

end Skel

/-- Switching on the marks of `S`, keeping the original pairing elsewhere. -/
def switchT {k : ℕ} (S : Finset (Fin k)) : Fin k → PTrans :=
  fun i => if i ∈ S then .switch else .orig

/-- `a = dim ker_{𝔽₂} (M + I)` (`eq:surplus`). -/
noncomputable def Skel.a {k : ℕ} (sk : Skel k) : ℕ := nullity (sk.M + 1)

namespace Skel

variable {k : ℕ} (sk : Skel k)

theorem portArm_pos (c : Bool) (j : Fin k) (b : Bool) (h : 2 * j.val + 1 + b.toNat < 2 * k + 2) :
    sk.portArm (c, ⟨2 * j.val + 1 + b.toNat, h⟩) =
      match c with
      | true => some (j, xor (sk.opp j) b, true)
      | false => some (sk.π.symm j, b, false) := by
  have hj : (⟨(2 * j.val + 1 + b.toNat - 1) / 2, by have := j.isLt; cases b <;> simp <;> omega⟩ :
      Fin k) = j := Fin.ext (by cases b <;> simp <;> omega)
  have hb : decide ((2 * j.val + 1 + b.toNat - 1) % 2 = 1) = b := by
    cases b <;> simp <;> omega
  have hpos : 0 < 2 * j.val + 1 + b.toNat ∧ 2 * j.val + 1 + b.toNat < 2 * k + 1 := by
    have := j.isLt; cases b <;> simp <;> omega
  unfold portArm
  rw [dif_pos hpos]
  cases c <;> simp only [hj, hb]

theorem portArm_armPort (i : Fin k) (e c : Bool) : sk.portArm (sk.armPort i e c) = some (i, e, c) := by
  cases c
  · simp only [armPort]
    rw [sk.portArm_pos false (sk.π i) e]
    simp
  · simp only [armPort]
    rw [sk.portArm_pos true i (xor (sk.opp i) e)]
    simp

theorem pos_decomp (n : ℕ) (h1 : 0 < n) (h2 : n < 2 * k + 1) :
    ∃ (j : Fin k) (b : Bool), n = 2 * j.val + 1 + b.toNat := by
  refine ⟨⟨(n - 1) / 2, by omega⟩, decide ((n - 1) % 2 = 1), ?_⟩
  rcases Nat.mod_two_eq_zero_or_one (n - 1) with hm | hm <;> simp [hm] <;> omega

theorem portArm_eq_none_iff (p : Port k) :
    sk.portArm p = none ↔ (p.2.val = 0 ∨ p.2.val = 2 * k + 1) := by
  have := p.2.isLt
  unfold portArm
  split_ifs with h1
  · constructor
    · intro h; cases hp : p.1 <;> simp [hp] at h
    · intro h; omega
  · simp only [true_iff]; omega

theorem armPort_of_portArm {p : Port k} {i : Fin k} {e c : Bool}
    (h : sk.portArm p = some (i, e, c)) : sk.armPort i e c = p := by
  obtain ⟨c', n⟩ := p
  have hn := n.isLt
  have hnn : ¬ (n.val = 0 ∨ n.val = 2 * k + 1) := by
    intro h'
    have := (sk.portArm_eq_none_iff (c', n)).2 h'
    rw [this] at h; simp at h
  obtain ⟨j, b, hjb⟩ := pos_decomp (k := k) n.val (by omega) (by omega)
  have hn' : n = ⟨2 * j.val + 1 + b.toNat, by omega⟩ := Fin.ext hjb
  rw [hn'] at h ⊢
  rw [sk.portArm_pos] at h
  cases c' <;> simp only [Option.some.injEq, Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl, rfl⟩ := h
  · simp [armPort]
  · simp only [armPort, Prod.mk.injEq, true_and, Fin.mk.injEq]
    cases sk.opp j <;> cases b <;> simp

theorem pair_armPort (t : Fin k → PTrans) (i : Fin k) (e c : Bool) :
    sk.pair t (sk.armPort i e c) =
      sk.armPort i ((t i).partner e c).1 ((t i).partner e c).2 := by
  simp only [pair, portArm_armPort]

theorem pair_of_none (t : Fin k → PTrans) {p : Port k} (h : sk.portArm p = none) :
    sk.pair t p = linkMate p := by
  simp only [pair, h]

theorem port_cases (p : Port k) :
    (∃ i e c, p = sk.armPort i e c) ∨ (p.2.val = 0 ∨ p.2.val = 2 * k + 1) := by
  cases h : sk.portArm p with
  | none => exact Or.inr ((sk.portArm_eq_none_iff p).1 h)
  | some a =>
    obtain ⟨i, e, c⟩ := a
    exact Or.inl ⟨i, e, c, (sk.armPort_of_portArm h).symm⟩

end Skel

theorem pieceMate_pieceMate {k : ℕ} (p : Port k) : pieceMate (pieceMate p) = p := by
  obtain ⟨c, n⟩ := p
  simp only [pieceMate, Prod.mk.injEq, true_and, Fin.ext_iff]
  split_ifs with h1 h2 h2 <;> omega

theorem pieceMate_ne {k : ℕ} (p : Port k) : pieceMate p ≠ p := by
  obtain ⟨c, n⟩ := p
  simp only [pieceMate, ne_eq, Prod.mk.injEq, true_and, Fin.ext_iff]
  split_ifs <;> omega

theorem linkMate_linkMate {k : ℕ} (p : Port k) (h : p.2.val = 0 ∨ p.2.val = 2 * k + 1) :
    linkMate (linkMate p) = p := by
  obtain ⟨c, n⟩ := p
  simp only [linkMate, Bool.not_not, Prod.mk.injEq, true_and, Fin.ext_iff]
  simp only at h
  split_ifs <;> simp_all <;> omega

namespace Skel

variable {k : ℕ} (sk : Skel k)

/-- The double occurrence word of the circuit `P · L1 · Q · L2`: the marks in `P`-order (mark `i`
at position `π i`), then in `Q`-order (mark `i` at position `k + i`). -/
def dow : DOW k where
  vis i b := match b with
    | true => ⟨k + i.val, by omega⟩
    | false => ⟨(sk.π i).val, by have := (sk.π i).isLt; omega⟩
  vis_inj := by
    rintro ⟨i, b⟩ ⟨j, c⟩ h
    cases b <;> cases c <;> simp only [Fin.mk.injEq, Prod.mk.injEq] at h ⊢
    · exact ⟨sk.π.injective (Fin.ext h), trivial⟩
    · have := (sk.π i).isLt; omega
    · have := (sk.π j).isLt; omega
    · exact ⟨Fin.ext (by omega), trivial⟩
  vis_lt i := by simp only [Fin.mk_lt_mk]; have := (sk.π i).isLt; omega

/-- The pairing at mark `i`, relative to the orientation of `P · L1 · Q · L2`. -/
def toTrans (t : Fin k → PTrans) (i : Fin k) : Trans :=
  match t i, sk.opp i with
  | .orig, _ => .follow
  | .switch, false => .cross
  | .switch, true => .flip
  | .third, false => .flip
  | .third, true => .cross

/-- The arc of `P · L1 · Q · L2` containing a port. -/
def arcOf (hk : 0 < k) (p : Port k) : Fin (2 * k) :=
  ⟨(p.1.toNat * k + p.2.val / 2 + 2 * k - 1) % (2 * k), Nat.mod_lt _ (by omega)⟩

/-- A port on each arc (the arm leaving the visit that starts the arc). -/
def rep (s : Fin (2 * k)) : Port k :=
  if h : s.val < k then (false, ⟨2 * s.val + 2, by omega⟩)
  else (true, ⟨2 * (s.val - k) + 2, by omega⟩)

theorem arcOf_rep (hk : 0 < k) (s : Fin (2 * k)) : arcOf hk (rep s) = s := by
  apply Fin.ext
  unfold rep arcOf
  have := s.isLt
  split_ifs with h
  · simp only [Bool.toNat_false, zero_mul, zero_add]
    rw [show (2 * s.val + 2) / 2 + 2 * k - 1 = s.val + 2 * k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · simp only [Bool.toNat_true, one_mul]
    rw [show k + (2 * (s.val - k) + 2) / 2 + 2 * k - 1 = s.val + 2 * k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]

theorem arcOf_pieceMate (hk : 0 < k) (p : Port k) : arcOf hk (pieceMate p) = arcOf hk p := by
  apply Fin.ext
  simp only [arcOf, pieceMate]
  congr 1
  split_ifs <;> omega

theorem arcOf_linkMate (hk : 0 < k) (p : Port k) (h : p.2.val = 0 ∨ p.2.val = 2 * k + 1) :
    arcOf hk (linkMate p) = arcOf hk p := by
  apply Fin.ext
  obtain ⟨c, n⟩ := p
  simp only at h
  simp only [arcOf, linkMate]
  rcases h with h | h <;> cases c <;> simp [h]
  · rw [show k + (2 * k + 1) / 2 + 2 * k - 1 = (2 * k - 1) + 2 * k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · rw [show (2 * k + 1) / 2 + 2 * k - 1 = (k - 1) + 2 * k by omega, Nat.add_mod_right,
      show k + 2 * k - 1 = (k - 1) + 2 * k by omega, Nat.add_mod_right]
  · rw [show k + 2 * k - 1 = (k - 1) + 2 * k by omega, Nat.add_mod_right,
      show (2 * k + 1) / 2 + 2 * k - 1 = (k - 1) + 2 * k by omega, Nat.add_mod_right]
  · rw [show k + (2 * k + 1) / 2 + 2 * k - 1 = (2 * k - 1) + 2 * k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]

theorem arcOf_armPort_P (hk : 0 < k) (i : Fin k) (e : Bool) :
    arcOf hk (sk.armPort i e false) =
      match e with
      | true => sk.dow.vis i false
      | false => prev (sk.dow.vis i false) := by
  apply Fin.ext
  have := (sk.π i).isLt
  cases e <;> simp only [arcOf, armPort, dow, prev, Bool.toNat_false, Bool.toNat_true, zero_mul,
    zero_add]
  · congr 1; omega
  · rw [show (2 * (sk.π i).val + 1 + 1) / 2 + 2 * k - 1 = (sk.π i).val + 2 * k by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem arcOf_armPort_Q (hk : 0 < k) (i : Fin k) (e : Bool) :
    arcOf hk (sk.armPort i e true) =
      match xor (sk.opp i) e with
      | true => sk.dow.vis i true
      | false => prev (sk.dow.vis i true) := by
  apply Fin.ext
  have := i.isLt
  cases h : xor (sk.opp i) e <;> simp only [arcOf, armPort, dow, prev, h, Bool.toNat_false,
    Bool.toNat_true, one_mul]
  · congr 1; omega
  · rw [show k + (2 * i.val + 1 + 1) / 2 + 2 * k - 1 = (k + i.val) + 2 * k by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem mem_portLabels_iff (t : Fin k → PTrans) (f : Port k → ZMod 2) :
    f ∈ constLabels (sk.portGraph t) ↔
      (∀ p, f (pieceMate p) = f p) ∧ (∀ p, f (sk.pair t p) = f p) := by
  constructor
  · intro hf
    refine ⟨fun p => (hf p _ ?_).symm, fun p => ?_⟩
    · rw [portGraph, SimpleGraph.fromRel_adj]
      exact ⟨(pieceMate_ne p).symm, Or.inl (Or.inl rfl)⟩
    · by_cases hp : sk.pair t p = p
      · rw [hp]
      · refine (hf p _ ?_).symm
        rw [portGraph, SimpleGraph.fromRel_adj]
        exact ⟨Ne.symm hp, Or.inl (Or.inr rfl)⟩
  · rintro ⟨h1, h2⟩ p q hpq
    rw [portGraph, SimpleGraph.fromRel_adj] at hpq
    rcases hpq.2 with (rfl | rfl) | (rfl | rfl)
    · exact (h1 p).symm
    · exact (h2 p).symm
    · exact h1 q
    · exact h2 q

theorem portLabel_rep (hk : 0 < k) (t : Fin k → PTrans) (f : Port k → ZMod 2)
    (hf : f ∈ constLabels (sk.portGraph t)) (p : Port k) : f (rep (arcOf hk p)) = f p := by
  rw [sk.mem_portLabels_iff] at hf
  obtain ⟨h1, h2⟩ := hf
  -- reduce to even positions `2 ≤ n ≤ 2k`, where `rep (arcOf p) = p`
  have heven : ∀ (c : Bool) (n : ℕ) (hn : n < 2 * k + 2), n % 2 = 0 → 2 ≤ n → n ≤ 2 * k →
      rep (arcOf hk (c, ⟨n, hn⟩)) = (c, ⟨n, hn⟩) := by
    intro c n hn he h2 h3
    have hs : arcOf hk (c, ⟨n, hn⟩) = ⟨c.toNat * k + (n / 2 - 1), by cases c <;> simp <;> omega⟩ := by
      apply Fin.ext
      simp only [arcOf]
      rw [show c.toNat * k + n / 2 + 2 * k - 1 = (c.toNat * k + (n / 2 - 1)) + 2 * k by
        cases c <;> simp <;> omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by cases c <;> simp <;> omega)]
    rw [hs]
    unfold rep
    cases c
    · rw [dif_pos (by simp; omega)]
      simp only [Prod.mk.injEq, true_and, Fin.mk.injEq]; simp; omega
    · rw [dif_neg (by simp)]
      simp only [Prod.mk.injEq, true_and, Fin.mk.injEq]; simp; omega
  have hodd : ∀ (c : Bool) (n : ℕ) (hn : n < 2 * k + 2), n % 2 = 1 → 3 ≤ n →
      f (rep (arcOf hk (c, ⟨n, hn⟩))) = f (c, ⟨n, hn⟩) := by
    intro c n hn ho h3
    have hpm : pieceMate (c, (⟨n, hn⟩ : Fin (2 * k + 2))) = (c, ⟨n - 1, by omega⟩) := by
      simp only [pieceMate, Prod.mk.injEq, true_and, Fin.mk.injEq]; split_ifs <;> omega
    rw [← arcOf_pieceMate hk, hpm, heven c (n - 1) (by omega) (by omega) (by omega) (by omega),
      ← hpm, h1]
  have hzero : ∀ (c : Bool) (hn : 0 < 2 * k + 2),
      f (rep (arcOf hk (c, ⟨0, hn⟩))) = f (c, ⟨0, hn⟩) := by
    intro c hn
    have hnone : sk.portArm (c, ⟨0, hn⟩) = none := (sk.portArm_eq_none_iff _).2 (Or.inl rfl)
    have hpair := sk.pair_of_none t hnone
    have hq : linkMate (c, (⟨0, hn⟩ : Fin (2 * k + 2))) = (!c, ⟨2 * k + 1, by omega⟩) := by
      simp [linkMate]
    rw [← arcOf_linkMate hk _ (Or.inl rfl), hq, hodd (!c) (2 * k + 1) (by omega) (by omega)
      (by omega), ← hq, ← hpair, h2]
  obtain ⟨c, n, hn⟩ := p
  by_cases h0 : n = 0
  · subst h0; exact hzero c hn
  by_cases h1' : n = 1
  · subst h1'
    have hpm : pieceMate (c, (⟨1, hn⟩ : Fin (2 * k + 2))) = (c, ⟨0, by omega⟩) := by
      simp [pieceMate]
    rw [← arcOf_pieceMate hk, hpm, hzero c (by omega), ← hpm, h1]
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · exact congrArg f (heven c n hn he (by omega) (by omega))
  · exact hodd c n hn ho (by omega)

theorem card_portLabels (hk : 0 < k) (t : Fin k → PTrans) :
    Nat.card (constLabels (sk.portGraph t)) =
      Nat.card (constLabels (sk.dow.circuitGraph (sk.toTrans t))) := by
  symm
  apply Nat.card_congr
  refine {
    toFun := fun g => ⟨g.1 ∘ arcOf hk, ?_⟩
    invFun := fun f => ⟨f.1 ∘ rep, ?_⟩
    left_inv := fun g => by ext s; simp [arcOf_rep]
    right_inv := fun f => by ext p; exact sk.portLabel_rep hk t f.1 f.2 p }
  · rw [sk.mem_portLabels_iff]
    refine ⟨fun p => by simp [arcOf_pieceMate], fun p => ?_⟩
    rcases sk.port_cases p with ⟨i, e, c, rfl⟩ | hl
    · have hr := ((sk.dow).mem_constLabels_iff (sk.toTrans t) g.1).1 g.2 i
      simp only [Function.comp_apply, pair_armPort]
      rcases ht : t i <;> rcases ho : sk.opp i <;> cases e <;> cases c <;>
        simp only [toTrans, ht, ho, PTrans.partner, Trans.Respects, arcOf_armPort_P,
          arcOf_armPort_Q, Bool.not_false, Bool.not_true, Bool.xor_false, Bool.xor_true,
          Bool.false_xor, Bool.true_xor] at hr ⊢ <;>
        first | rfl | exact hr.1 | exact hr.1.symm | exact hr.2 | exact hr.2.symm
    · have hnone := (sk.portArm_eq_none_iff p).2 hl
      simp only [Function.comp_apply, sk.pair_of_none t hnone, arcOf_linkMate hk p hl]
  · rw [DOW.mem_constLabels_iff]
    intro i
    have hf := (sk.mem_portLabels_iff t f.1).1 f.2
    have R : ∀ p, (f.1 ∘ rep) (arcOf hk p) = f.1 p := fun p => sk.portLabel_rep hk t f.1 f.2 p
    have e1 : prev (sk.dow.vis i false) = arcOf hk (sk.armPort i false false) := by
      rw [arcOf_armPort_P]
    have e2 : sk.dow.vis i false = arcOf hk (sk.armPort i true false) := by
      rw [arcOf_armPort_P]
    have e3 : prev (sk.dow.vis i true) = arcOf hk (sk.armPort i (sk.opp i) true) := by
      rw [arcOf_armPort_Q]; simp
    have e4 : sk.dow.vis i true = arcOf hk (sk.armPort i (!sk.opp i) true) := by
      rw [arcOf_armPort_Q]; simp
    rw [e1, e2, e3, e4]
    have hp : ∀ e c, f.1 (sk.armPort i ((t i).partner e c).1 ((t i).partner e c).2) =
        f.1 (sk.armPort i e c) := fun e c => by rw [← pair_armPort]; exact hf.2 _
    rcases ht : t i <;> rcases ho : sk.opp i <;>
      simp only [toTrans, ht, ho, Trans.Respects, R, PTrans.partner] at hp ⊢ <;>
      refine ⟨?_, ?_⟩ <;>
      first
        | (simpa using hp false false) | (simpa using (hp false false).symm)
        | (simpa using hp true false) | (simpa using (hp true false).symm)
        | (simpa using hp false true) | (simpa using (hp false true).symm)
        | (simpa using hp true true) | (simpa using (hp true true).symm)

theorem dow_interlace (i j : Fin k) (hij : i ≠ j) : sk.dow.interlace i j = sk.M i j := by
  have hpi := (sk.π i).isLt
  have hpj := (sk.π j).isLt
  have hne : sk.π i ≠ sk.π j := fun h => hij (sk.π.injective h)
  have hne' : (sk.π i).val ≠ (sk.π j).val := fun h => hne (Fin.ext h)
  simp only [DOW.interlace, dow, Fintype.sum_bool, M, hij, if_false, Fin.lt_def]
  have h1 : (sk.π j).val < k + i.val := by omega
  have h2 : (sk.π i).val < k + j.val := by omega
  simp only [h1, h2, and_true, true_and]
  have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
  by_cases hlt : i.val < j.val
  · simp only [show ¬ (k + j.val < k + i.val) by omega, if_false, hlt, if_true]; simp
  · simp only [show k + j.val < k + i.val by omega, if_true, hlt, if_false]
    by_cases hp : (sk.π i).val < (sk.π j).val
    · simp only [hp, if_true, show ¬ (sk.π j).val < (sk.π i).val by omega, if_false]; rfl
    · simp only [hp, if_false, show (sk.π j).val < (sk.π i).val by omega, if_true]; simp

/-- **Mixed circuit count.** With `S = {i : t i ≠ ω}` and `S₃ = {i : t i = τ}`, the pairings `t`
give `1 + ν(M[S,S] + Diag(1_{S₃}))` circuits. -/
theorem numCircuits_mixed (t : Fin k → PTrans) :
    sk.numCircuits t = 1 + nullity
      (sk.M.submatrix (Subtype.val : {i // t i ≠ .orig} → Fin k)
        (Subtype.val : {i // t i ≠ .orig} → Fin k) +
        Matrix.diagonal (fun i => if t i.1 = .third then 1 else 0)) := by
  rcases Nat.eq_zero_or_pos k with hk0 | hk
  · subst hk0
    have : IsEmpty {i : Fin 0 // t i ≠ .orig} := ⟨fun i => Fin.elim0 i.1⟩
    rw [nullity_of_isEmpty]
    apply Nat.pow_right_injective (le_refl 2)
    simp only [numCircuits]
    rw [← natCard_constLabels]
    simp only [add_zero, pow_one]
    refine (Nat.card_congr (β := ZMod 2) ?_).trans (Nat.card_zmod 2)
    refine {
      toFun := fun f => f.1 (false, 0)
      invFun := fun c => ⟨fun _ => c, by rw [sk.mem_portLabels_iff]; simp⟩
      left_inv := ?_
      right_inv := fun c => rfl }
    intro f
    have hf := (sk.mem_portLabels_iff t f.1).1 f.2
    apply Subtype.ext
    funext p
    have hP1 : f.1 (false, 1) = f.1 (false, 0) := hf.1 (false, 0)
    have hQ1 : f.1 (true, 1) = f.1 (false, 0) := by
      have := hf.2 (false, 0)
      rwa [sk.pair_of_none t ((sk.portArm_eq_none_iff _).2 (Or.inl rfl))] at this
    have hQ0 : f.1 (true, 0) = f.1 (false, 0) := by rw [← hQ1]; exact hf.1 (true, 1)
    obtain ⟨c, n⟩ := p
    fin_cases n <;> cases c <;> simp [hP1, hQ1, hQ0]
  · have hcard := sk.card_portLabels hk t
    rw [natCard_constLabels, natCard_constLabels] at hcard
    have h1 : sk.numCircuits t = sk.dow.numCircuits (sk.toTrans t) :=
      Nat.pow_right_injective (le_refl 2) hcard
    rw [h1, sk.dow.numCircuits_eq _ hk]
    congr 1
    have hiff : ∀ i, sk.toTrans t i ≠ .follow ↔ t i ≠ .orig := by
      intro i; rcases ht : t i <;> rcases ho : sk.opp i <;> simp [toTrans, ht, ho]
    let e : {i // sk.toTrans t i ≠ .follow} ≃ {i // t i ≠ .orig} := Equiv.subtypeEquivRight hiff
    rw [← nullity_submatrix_equiv _ e]
    congr 1
    ext i j
    simp only [traldiMatrix, Matrix.add_apply, Matrix.submatrix_apply, DOW.interlaceMatrix,
      Matrix.diagonal_apply]
    have hej : ∀ x, (e x).1 = x.1 := fun x => rfl
    by_cases hij : i = j
    · subst hij
      simp only [if_true, DOW.interlace_self, zero_add, hej, M]
      have hi := i.2
      rcases ht : t i.1 <;> rcases ho : sk.opp i.1 <;> simp [toTrans, ht, ho] at hi ⊢
      decide
    · have hij' : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
      have hej' : e i ≠ e j := fun h => hij (e.injective h)
      simp only [hij, if_false, add_zero, hej', hej]
      exact sk.dow_interlace i.1 j.1 hij'

theorem numCircuits_switch (S : Finset (Fin k)) :
    sk.numCircuits (switchT S) =
      1 + nullity (sk.M.submatrix (Subtype.val : S → Fin k) (Subtype.val : S → Fin k)) := by
  rw [sk.numCircuits_mixed]
  congr 1
  have hiff : ∀ i, switchT S i ≠ .orig ↔ i ∈ S := by
    intro i; by_cases h : i ∈ S <;> simp [switchT, h]
  let e : {i // switchT S i ≠ .orig} ≃ S := Equiv.subtypeEquivRight hiff
  rw [← nullity_submatrix_equiv _ e]
  congr 1
  ext i j
  have hnt : switchT S i.1 ≠ .third := by by_cases h : i.1 ∈ S <;> simp [switchT, h]
  simp [Matrix.diagonal_apply, hnt, e]

theorem numCircuits_third : sk.numCircuits (fun _ => .third) = 1 + sk.a := by
  rw [sk.numCircuits_mixed, Skel.a]
  congr 1
  let e : {i : Fin k // (PTrans.third : PTrans) ≠ .orig} ≃ Fin k :=
    Equiv.subtypeUnivEquiv (fun _ => by decide)
  rw [← nullity_submatrix_equiv _ e]
  congr 1
  ext i j
  simp [Matrix.diagonal_apply, Matrix.one_apply, e, Subtype.ext_iff]

theorem numCircuits_switch_eq_one_iff (S : Finset (Fin k)) :
    sk.numCircuits (switchT S) = 1 ↔
      Matrix.det (sk.M.submatrix (Subtype.val : S → Fin k) (Subtype.val : S → Fin k)) = 1 := by
  rw [sk.numCircuits_switch, ← nullity_eq_zero_iff_det]
  omega

end Skel

/-! ## Part III: decomposed path pairs, the forward map `Φ` and recovery -/

section Lists

variable {V : Type*}

def edgesL (w : List V) : List (Sym2 V) := List.zipWith (fun a b => s(a, b)) w w.tail

def glue : List (List V) → List V
  | [] => []
  | w :: ws => w ++ (glue ws).tail

/-! ### Edges of vertex sequences -/

theorem edgesL_nil : edgesL ([] : List V) = [] := rfl
theorem edgesL_single (a : V) : edgesL [a] = [] := rfl
theorem edgesL_cons_cons (a b : V) (l : List V) :
    edgesL (a :: b :: l) = s(a, b) :: edgesL (b :: l) := rfl

theorem length_edgesL (l : List V) : (edgesL l).length = l.length - 1 := by
  simp [edgesL]

theorem edgesL_append_cons (l₁ : List V) (a : V) (l₂ : List V) :
    edgesL (l₁ ++ a :: l₂) = edgesL (l₁ ++ [a]) ++ edgesL (a :: l₂) := by
  induction l₁ with
  | nil => simp [edgesL_single]
  | cons b l₁ ih =>
    cases l₁ with
    | nil => simp [edgesL_cons_cons, edgesL_single]
    | cons c l₁ =>
      simp only [List.cons_append] at ih ⊢
      rw [edgesL_cons_cons, edgesL_cons_cons, ih]; rfl

theorem edgesL_append_tail (u w : List V) (hu : u ≠ []) (hj : u.getLast? = w.head?) :
    edgesL (u ++ w.tail) = edgesL u ++ edgesL w := by
  cases w with
  | nil => simp at hj; exact absurd hj hu
  | cons a w =>
    rcases List.eq_nil_or_concat' u with rfl | ⟨u', b, rfl⟩
    · exact absurd rfl hu
    · simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
        List.head?_cons, Option.some.injEq] at hj
      subst hj
      simp only [List.tail_cons, List.append_assoc, List.singleton_append]
      exact edgesL_append_cons u' b w

theorem edgesL_reverse (l : List V) : edgesL l.reverse = (edgesL l).reverse := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      have h1 : (a :: b :: l).reverse = (b :: l).reverse ++ [a] := List.reverse_cons
      have h2 : (s(a, b) :: edgesL (b :: l)).reverse = (edgesL (b :: l)).reverse ++ [s(a, b)] :=
        List.reverse_cons
      rw [h1, edgesL_cons_cons, h2, ← ih]
      calc edgesL ((b :: l).reverse ++ [a])
          = edgesL (l.reverse ++ b :: [a]) := by simp
        _ = edgesL (l.reverse ++ [b]) ++ edgesL [b, a] := edgesL_append_cons _ _ _
        _ = edgesL ((b :: l).reverse) ++ [s(a, b)] := by
          rw [edgesL_cons_cons, edgesL_single, Sym2.eq_swap]; simp

theorem mem_of_mem_edgesL {l : List V} {x y : V} (h : s(x, y) ∈ edgesL l) : x ∈ l ∧ y ∈ l := by
  induction l with
  | nil => simp [edgesL_nil] at h
  | cons a l ih =>
    cases l with
    | nil => simp [edgesL_single] at h
    | cons b l =>
      rw [edgesL_cons_cons, List.mem_cons] at h
      rcases h with h | h
      · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · obtain ⟨h1, h2⟩ := ih h
        exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

theorem edgesL_nodup {l : List V} (h : l.Nodup) : (edgesL l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    cases l with
    | nil => exact List.nodup_nil
    | cons b l =>
      rw [edgesL_cons_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, ih (List.nodup_cons.1 h).2⟩
      have := (mem_of_mem_edgesL hm).1
      exact (List.nodup_cons.1 h).1 this

/-- A vertex-simple path is determined by its start and its edge set. -/
theorem eq_of_edges {P P' : List V} (hP : P.Nodup) (hP' : P'.Nodup) (hh : P.head? = P'.head?)
    (he : ∀ e, e ∈ edgesL P ↔ e ∈ edgesL P') : P = P' := by
  induction P generalizing P' with
  | nil => cases P' with
    | nil => rfl
    | cons _ _ => simp at hh
  | cons a P ih =>
    cases P' with
    | nil => simp at hh
    | cons a' P' =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      cases P with
      | nil =>
        cases P' with
        | nil => rfl
        | cons b' P' =>
          exfalso
          have := (he s(a, b')).2 (by rw [edgesL_cons_cons]; exact List.mem_cons_self)
          simp [edgesL_single] at this
      | cons b P =>
        cases P' with
        | nil =>
          exfalso
          have := (he s(a, b)).1 (by rw [edgesL_cons_cons]; exact List.mem_cons_self)
          simp [edgesL_single] at this
        | cons b' P' =>
          have hna : a ∉ b :: P := (List.nodup_cons.1 hP).1
          have hna' : a ∉ b' :: P' := (List.nodup_cons.1 hP').1
          have hab : s(a, b) ∈ edgesL (a :: b' :: P') := (he _).1 (by
            rw [edgesL_cons_cons]; exact List.mem_cons_self)
          rw [edgesL_cons_cons, List.mem_cons] at hab
          have hbb : b = b' := by
            rcases hab with h | h
            · rcases Sym2.eq_iff.1 h with ⟨-, h⟩ | ⟨h1, h2⟩
              · exact h
              · exact absurd (h1 ▸ List.mem_cons_self) hna'
            · exact absurd (mem_of_mem_edgesL h).1 hna'
          subst hbb
          congr 1
          apply ih (List.nodup_cons.1 hP).2 (List.nodup_cons.1 hP').2 rfl
          intro e
          have h1 := he e
          rw [edgesL_cons_cons, edgesL_cons_cons, List.mem_cons, List.mem_cons] at h1
          have hn1 : s(a, b) ∉ edgesL (b :: P) := fun h => hna (mem_of_mem_edgesL h).1
          have hn2 : s(a, b) ∉ edgesL (b :: P') := fun h => hna' (mem_of_mem_edgesL h).1
          constructor
          · intro h
            rcases h1.1 (Or.inr h) with h' | h'
            · subst h'; exact absurd h hn1
            · exact h'
          · intro h
            rcases h1.2 (Or.inr h) with h' | h'
            · subst h'; exact absurd h hn2
            · exact h'

/-! ### Gluing -/

/-- Consecutive walks meet at their junction vertex. -/
def Consec (ws : List (List V)) : Prop := List.IsChain (fun u w => u.getLast? = w.head?) ws

theorem glue_single (w : List V) : glue [w] = w := by simp [glue]

theorem head?_glue_cons (w : List V) (ws : List (List V)) (hw : w ≠ []) :
    (glue (w :: ws)).head? = w.head? := by
  rw [glue, List.head?_append_of_ne_nil _ hw]

theorem glue_ne_nil (ws : List (List V)) (hws : ws ≠ []) (hne : ∀ w ∈ ws, w ≠ []) :
    glue ws ≠ [] := by
  obtain ⟨w, ws', rfl⟩ := List.exists_cons_of_ne_nil hws
  simp [glue, hne w List.mem_cons_self]

theorem edgesL_glue (ws : List (List V)) (hne : ∀ w ∈ ws, w ≠ []) (hc : Consec ws) :
    edgesL (glue ws) = (ws.map edgesL).flatten := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    cases ws with
    | nil => simp [glue_single]
    | cons w' ws =>
      have hc' : Consec (w' :: ws) := (List.isChain_cons_cons.1 hc).2
      have hj : w.getLast? = w'.head? := (List.isChain_cons_cons.1 hc).1
      rw [glue, edgesL_append_tail _ _ (hne w List.mem_cons_self)
        (by rw [head?_glue_cons _ _ (hne w' (by simp))]; exact hj),
        ih (fun u hu => hne u (List.mem_cons_of_mem _ hu)) hc']
      simp

theorem mem_glue (ws : List (List V)) (hne : ∀ w ∈ ws, w ≠ []) (hc : Consec ws) (v : V) :
    v ∈ glue ws ↔ ∃ w ∈ ws, v ∈ w := by
  induction ws with
  | nil => simp [glue]
  | cons w ws ih =>
    cases ws with
    | nil => simp [glue_single]
    | cons w' ws =>
      have hc' : Consec (w' :: ws) := (List.isChain_cons_cons.1 hc).2
      have hj : w.getLast? = w'.head? := (List.isChain_cons_cons.1 hc).1
      have ih' := ih (fun u hu => hne u (List.mem_cons_of_mem _ hu)) hc'
      have hg : glue (w' :: ws) ≠ [] := glue_ne_nil _ (by simp) (fun u hu => hne u
        (List.mem_cons_of_mem _ hu))
      rw [glue, List.mem_append]
      constructor
      · rintro (h | h)
        · exact ⟨w, List.mem_cons_self, h⟩
        · obtain ⟨u, hu, hv⟩ := ih'.1 (List.mem_of_mem_tail h)
          exact ⟨u, List.mem_cons_of_mem _ hu, hv⟩
      · rintro ⟨u, hu, hv⟩
        rcases List.mem_cons.1 hu with rfl | hu
        · exact Or.inl hv
        · have hvg := ih'.2 ⟨u, hu, hv⟩
          obtain ⟨h0, g', hg'⟩ := List.exists_cons_of_ne_nil hg
          rw [hg'] at hvg ⊢
          rcases List.mem_cons.1 hvg with rfl | hvt
          · left
            have : (glue (w' :: ws)).head? = some v := by rw [hg']; rfl
            rw [head?_glue_cons _ _ (hne w' (by simp)), ← hj] at this
            exact List.mem_of_getLast? this
          · exact Or.inr hvt

/-! ### Run decompositions are unique -/

theorem split_unique {α : Type*} (p : α → Prop) {l₁ r₁ l₂ r₂ : List α} (h : l₁ ++ r₁ = l₂ ++ r₂)
    (h1 : ∀ x ∈ l₁, p x) (h2 : ∀ x ∈ l₂, p x) (hr1 : ∀ x ∈ r₁.head?, ¬ p x)
    (hr2 : ∀ x ∈ r₂.head?, ¬ p x) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons y l₂ =>
      simp only [List.nil_append, List.cons_append] at h
      subst h
      exact absurd (h2 y List.mem_cons_self) (hr1 y (by simp))
  | cons x l₁ ih =>
    cases l₂ with
    | nil =>
      simp only [List.nil_append, List.cons_append] at h
      subst h
      exact absurd (h1 x List.mem_cons_self) (hr2 x (by simp))
    | cons y l₂ =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      rw [ih h (fun z hz => h1 z (List.mem_cons_of_mem _ hz))
        (fun z hz => h2 z (List.mem_cons_of_mem _ hz))]

theorem eq_of_head?_tail {l l' : List V} (hl : l ≠ []) (hl' : l' ≠ []) (hh : l.head? = l'.head?)
    (ht : l.tail = l'.tail) : l = l' := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hl
  obtain ⟨a', l', rfl⟩ := List.exists_cons_of_ne_nil hl'
  simp only [List.head?_cons, Option.some.injEq] at hh
  simp only [List.tail_cons] at ht
  rw [hh, ht]

/-- `ws` alternates pieces (no `D`-edges) and marks (at least two vertices, only `D`-edges), starting
and ending with a piece; consecutive segments meet at their junctions; every piece other than the
first and the last has at least two vertices. -/
inductive RunDec (D : Sym2 V → Prop) : List (List V) → Prop
  | single (w : List V) : w ≠ [] → (∀ e ∈ edgesL w, ¬ D e) → RunDec D [w]
  | cons (w m : List V) (ws : List (List V)) : w ≠ [] → (∀ e ∈ edgesL w, ¬ D e) →
      2 ≤ m.length → (∀ e ∈ edgesL m, D e) → w.getLast? = m.head? →
      m.getLast? = (glue ws).head? → (∀ w₁ m₁ r, ws = w₁ :: m₁ :: r → 2 ≤ w₁.length) →
      RunDec D ws → RunDec D (w :: m :: ws)

theorem RunDec.ne_nil {D : Sym2 V → Prop} {ws : List (List V)} (h : RunDec D ws) :
    glue ws ≠ [] := by
  cases h with
  | single w hw _ => rwa [glue_single]
  | cons w m ws hw _ _ _ _ _ _ _ => simp [glue, hw]

theorem RunDec.head?_glue {D : Sym2 V → Prop} {ws : List (List V)} (h : RunDec D ws) :
    ∃ w ws', ws = w :: ws' ∧ w ≠ [] ∧ (glue ws).head? = w.head? := by
  cases h with
  | single w hw _ => exact ⟨w, [], rfl, hw, by rw [glue_single]⟩
  | cons w m ws hw _ _ _ _ _ _ _ => exact ⟨w, m :: ws, rfl, hw, head?_glue_cons _ _ hw⟩

/-- Edges of a glued run decomposition. -/
theorem glue_cons_cons_edges (w m : List V) (ws : List (List V)) (hw : w ≠ []) (hm : 2 ≤ m.length)
    (hj1 : w.getLast? = m.head?) (hj2 : m.getLast? = (glue ws).head?) (_hws : glue ws ≠ []) :
    edgesL (glue (w :: m :: ws)) = edgesL w ++ (edgesL m ++ edgesL (glue ws)) := by
  have hm0 : m ≠ [] := by rintro rfl; simp at hm
  rw [glue, edgesL_append_tail _ _ hw (by rw [glue, List.head?_append_of_ne_nil _ hm0]; exact hj1),
    glue, edgesL_append_tail _ _ hm0 hj2]

theorem RunDec.edges_head {D : Sym2 V → Prop} {ws : List (List V)} (h : RunDec D ws)
    (hint : ∀ w₁ m₁ r, ws = w₁ :: m₁ :: r → 2 ≤ w₁.length) :
    ∀ x ∈ (edgesL (glue ws)).head?, ¬ D x := by
  cases h with
  | single w hw hwD =>
    intro x hx
    rw [glue_single] at hx
    exact hwD x (List.mem_of_mem_head? hx)
  | cons w m ws hw hwD hm hmD hj1 hj2 hint' hr =>
    intro x hx
    rw [glue_cons_cons_edges w m ws hw hm hj1 hj2 hr.ne_nil] at hx
    have hw2 := hint w m ws rfl
    have hne : edgesL w ≠ [] := by
      intro h; have := length_edgesL w; rw [h] at this; simp at this; omega
    rw [List.head?_append_of_ne_nil _ hne] at hx
    exact hwD x (List.mem_of_mem_head? hx)

theorem RunDec.not_all_notD {D : Sym2 V → Prop} {w m : List V} {ws : List (List V)}
    (h : RunDec D (w :: m :: ws)) : ∃ e ∈ edgesL (glue (w :: m :: ws)), D e := by
  cases h with
  | cons _ _ _ hw hwD hm hmD hj1 hj2 hint hr =>
    rw [glue_cons_cons_edges w m ws hw hm hj1 hj2 hr.ne_nil]
    have hne : edgesL m ≠ [] := by
      intro h; have := length_edgesL m; rw [h] at this; simp at this; omega
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hne
    exact ⟨e, by simp [he], hmD e he⟩

/-- **Uniqueness of run decompositions**: the glued walk and the predicate `D` determine the
segments. -/
theorem RunDec.unique {D : Sym2 V → Prop} {ws ws' : List (List V)} (h : RunDec D ws)
    (h' : RunDec D ws') (hg : glue ws = glue ws') : ws = ws' := by
  induction h generalizing ws' with
  | single w hw hwD =>
    cases h' with
    | single w' _ _ => simpa [glue_single] using hg
    | cons w' m' ws' hw' hwD' hm' hmD' hj1' hj2' hint' hr' =>
      exfalso
      obtain ⟨e, he, hD⟩ := (RunDec.cons w' m' ws' hw' hwD' hm' hmD' hj1' hj2' hint' hr').not_all_notD
      rw [← hg, glue_single] at he
      exact hwD e he hD
  | cons w m ws hw hwD hm hmD hj1 hj2 hint hr ih =>
    cases h' with
    | single w' hw' hwD' =>
      exfalso
      obtain ⟨e, he, hD⟩ := (RunDec.cons w m ws hw hwD hm hmD hj1 hj2 hint hr).not_all_notD
      rw [hg, glue_single] at he
      exact hwD' e he hD
    | cons w' m' ws' hw' hwD' hm' hmD' hj1' hj2' hint' hr' =>
      have hm0 : m ≠ [] := by rintro rfl; simp at hm
      have hm0' : m' ≠ [] := by rintro rfl; simp at hm'
      have hE := congrArg edgesL hg
      rw [glue_cons_cons_edges w m ws hw hm hj1 hj2 hr.ne_nil,
        glue_cons_cons_edges w' m' ws' hw' hm' hj1' hj2' hr'.ne_nil] at hE
      have hmne : edgesL m ≠ [] := by
        intro h; have := length_edgesL m; rw [h] at this; simp at this; omega
      have hmne' : edgesL m' ≠ [] := by
        intro h; have := length_edgesL m'; rw [h] at this; simp at this; omega
      have hw_eq : edgesL w = edgesL w' := by
        apply split_unique (fun e => ¬ D e) hE hwD hwD'
        · intro x hx
          rw [List.head?_append_of_ne_nil _ hmne] at hx
          exact not_not.2 (hmD x (List.mem_of_mem_head? hx))
        · intro x hx
          rw [List.head?_append_of_ne_nil _ hmne'] at hx
          exact not_not.2 (hmD' x (List.mem_of_mem_head? hx))
      have hlen : w.length = w'.length := by
        have h1 := length_edgesL w; have h2 := length_edgesL w'
        rw [hw_eq] at h1
        have : w.length ≠ 0 := by simpa using hw
        have : w'.length ≠ 0 := by simpa using hw'
        omega
      have hg' : w ++ (glue (m :: ws)).tail = w' ++ (glue (m' :: ws')).tail := hg
      obtain ⟨rfl, htail⟩ := List.append_inj hg' hlen
      have hg2 : glue (m :: ws) = glue (m' :: ws') := by
        apply eq_of_head?_tail (by simp [glue, hm0]) (by simp [glue, hm0']) _ htail
        rw [head?_glue_cons _ _ hm0, head?_glue_cons _ _ hm0', ← hj1, ← hj1']
      have hF := congrArg edgesL hg2
      rw [glue, edgesL_append_tail _ _ hm0 hj2, glue, edgesL_append_tail _ _ hm0' hj2'] at hF
      have hm_eq : edgesL m = edgesL m' :=
        split_unique D hF hmD hmD' (hr.edges_head hint) (hr'.edges_head hint')
      have hlen' : m.length = m'.length := by
        have h1 := length_edgesL m; have h2 := length_edgesL m'
        rw [hm_eq] at h1; omega
      have hg2' : m ++ (glue ws).tail = m' ++ (glue ws').tail := hg2
      obtain ⟨rfl, htail'⟩ := List.append_inj hg2' hlen'
      have hg3 : glue ws = glue ws' := by
        apply eq_of_head?_tail hr.ne_nil hr'.ne_nil _ htail'
        rw [← hj2, ← hj2']
      rw [ih hr' hg3]

end Lists

/-- A path pair given through its decomposition at the marks: marks `mrk i` (indexed in `Q`-order,
each oriented from `x_i` to `y_i`, i.e. along `P`) and pieces `pc c j` (the `j`-th piece of path
`c`, oriented along `c`; `pc c 0` starts at the start of `c`, `pc c k` ends at its end). -/
structure DPair (V : Type*) where
  k : ℕ
  sk : Skel k
  mrk : Fin k → List V
  pc : Bool → Fin (k + 1) → List V

namespace DPair

variable {V : Type*} [DecidableEq V] (dp : DPair V)

/-- The `j`-th mark along path `c`, oriented along `c`. -/
def mkAlong (c : Bool) (j : Fin dp.k) : List V :=
  if c then (if dp.sk.opp j then (dp.mrk j).reverse else dp.mrk j) else dp.mrk (dp.sk.π.symm j)

/-- The `m`-th segment of path `c`, `m = 0, …, 2k`: the piece `m/2` for even `m`, and the mark
`(m-1)/2` along `c` for odd `m`. So the segments of `c` are piece, mark, piece, …, mark, piece. -/
def seg (c : Bool) (m : Fin (2 * dp.k + 1)) : List V :=
  if h : m.val % 2 = 0 then dp.pc c ⟨m.val / 2, by omega⟩
  else dp.mkAlong c ⟨m.val / 2, by omega⟩

/-- The segments of path `c`. -/
def segs (c : Bool) : List (List V) := List.ofFn (dp.seg c)

/-- The path `c` (`false` = `P`, `true` = `Q`) as a vertex sequence. -/
def join (c : Bool) : List V := glue (dp.segs c)

/-- Validity: the data is the decomposition of a pair of vertex-simple paths at their maximal
common segments. Marks have at least one edge; pieces between two marks have at least one edge (the
end pieces may be stubs); consecutive segments meet at their junction vertex; both paths are
vertex-simple; and no edge of a piece of one path is an edge of the other path (so the common edges
are exactly the mark edges, and every mark is a maximal common segment). -/
structure Valid : Prop where
  mk_len : ∀ i, 2 ≤ (dp.mrk i).length
  pc_ne : ∀ c j, dp.pc c j ≠ []
  pc_len : ∀ c (j : Fin (dp.k + 1)), 0 < j.val → j.val < dp.k → 2 ≤ (dp.pc c j).length
  junc : ∀ c (m : ℕ) (h : m + 1 < 2 * dp.k + 1),
    (dp.seg c ⟨m, by omega⟩).getLast? = (dp.seg c ⟨m + 1, h⟩).head?
  nodup : ∀ c, (dp.join c).Nodup
  maximal : ∀ c j, ∀ e ∈ edgesL (dp.pc c j), e ∉ edgesL (dp.join (!c))

/-- `dp` is a (the) mark decomposition of the path pair `(P, Q)`. -/
def IsDecompOf (P Q : List V) : Prop := dp.Valid ∧ dp.join false = P ∧ dp.join true = Q

end DPair

/-- Connectors between consecutive pieces of the output circuit. -/
inductive Conn (V : Type*)
  /-- a traversal of a mark (vertex sequence in traversal order) -/
  | mark (w : List V)
  /-- the link `L2`, traversed tail-to-head (`true`) or head-to-tail (`false`) -/
  | link2 (fwd : Bool)
  /-- the link `L1` (closes the circuit) -/
  | link1
  deriving DecidableEq

namespace Skel

variable {k : ℕ} (sk : Skel k)

/-- The traversal of the circuit of the pairings `t` starting with `L1` (tail to head): `trace t s`
is the port at which the `s`-th piece is entered; the next piece is entered at
`pair t (pieceMate (trace t s))`. -/
def trace (t : Fin k → PTrans) (s : ℕ) : Port k :=
  (fun p => sk.pair t (pieceMate p))^[s] (true, 0)

end Skel

namespace DPair

variable {V : Type*} [DecidableEq V] (dp : DPair V)

/-- The piece entered at port `p`, oriented from `p`. -/
def pieceAt (p : Port dp.k) : List V :=
  if p.2.val % 2 = 0 then dp.pc p.1 ⟨p.2.val / 2, by omega⟩
  else (dp.pc p.1 ⟨p.2.val / 2, by omega⟩).reverse

/-- The connector leaving port `q`: across the mark (with the mark's vertices in traversal order),
or along a link. -/
def connAt (q : Port dp.k) : Conn V :=
  match dp.sk.portArm q with
  | some (i, e, _) => .mark (if e then (dp.mrk i).reverse else dp.mrk i)
  | none =>
    if q = (true, ⟨2 * dp.k + 1, by omega⟩) then .link2 true
    else if q = (false, ⟨0, by omega⟩) then .link2 false
    else .link1

/-- The output circuit of the switch set `S` as a list of tokens (piece, connector). -/
def tokens (S : Finset (Fin dp.k)) : List (List V × Conn V) :=
  List.ofFn (fun s : Fin (2 * dp.k + 2) =>
    (dp.pieceAt (dp.sk.trace (switchT S) s), dp.connAt (pieceMate (dp.sk.trace (switchT S) s))))

end DPair

section Output

variable {V : Type*}

/-- Split a token list at its first link: the segments (piece, mark, …, piece) before the link,
the link, and the remaining tokens. -/
def splitAtLink : List (List V × Conn V) → List (List V) × Conn V × List (List V × Conn V)
  | [] => ([], .link1, [])
  | (w, .mark m) :: T => ((w :: m :: (splitAtLink T).1), (splitAtLink T).2.1, (splitAtLink T).2.2)
  | (w, c) :: T => ([w], c, T)

/-- The output `(A, B, ε)` read off a token list: `A` is the walk from the head of `L1` to `L2`,
`B` the walk from `L2` to the tail of `L1`, and `ε` the direction of `L2`. -/
def outOf (T : List (List V × Conn V)) : List V × List V × Bool :=
  (glue (splitAtLink T).1, glue (splitAtLink (splitAtLink T).2.2).1,
    match (splitAtLink T).2.1 with
    | .link2 b => b
    | _ => true)

end Output

namespace DPair

variable {V : Type*} [DecidableEq V] (dp : DPair V)

/-- The forward map `Φ(P, Q, S) = (A, B, ε)` of `C1-intersection.md` §2.3. -/
def Φ (S : Finset (Fin dp.k)) : List V × List V × Bool := outOf (dp.tokens S)

end DPair

/-- The trivial decomposition used when none exists. -/
def DPair.default (V : Type*) : DPair V := ⟨0, ⟨1, fun _ => false⟩, Fin.elim0, fun _ _ => []⟩

open Classical in
/-- A chosen mark decomposition of `(P, Q)` (it exists and is unique for vertex-simple paths). -/
noncomputable def decomp {V : Type*} [DecidableEq V] (P Q : List V) : DPair V :=
  if h : ∃ dp : DPair V, dp.IsDecompOf P Q then h.choose else DPair.default V

/-- Switch triples `(P, Q, S)`: a path pair and a set of its marks. -/
def SwitchTriple (V : Type*) [DecidableEq V] :=
  Σ pq : List V × List V, Finset (Fin (decomp pq.1 pq.2).k)

namespace SwitchTriple

variable {V : Type*} [DecidableEq V]

/-- `(P, Q, S) ∈ 𝒯`: the chosen decomposition `decomp P Q` is a valid mark decomposition of
`(P, Q)` (by `good_iff`/`exists_decomp` this holds exactly when `P` and `Q` are vertex-simple paths,
given as vertex sequences, length `0` allowed), and switching on `S` gives a single circuit
(equivalently `det M[S,S] = 1`, `Skel.numCircuits_switch_eq_one_iff`). -/
def Good (x : SwitchTriple V) : Prop :=
  (decomp x.1.1 x.1.2).IsDecompOf x.1.1 x.1.2 ∧
    (decomp x.1.1 x.1.2).sk.numCircuits (switchT x.2) = 1

/-- `Φ(P, Q, S)`. -/
noncomputable def Φ (x : SwitchTriple V) : List V × List V × Bool := (decomp x.1.1 x.1.2).Φ x.2

/-- `a(P, Q) = dim ker (M + I)`. -/
noncomputable def a (x : SwitchTriple V) : ℕ := (decomp x.1.1 x.1.2).sk.a

end SwitchTriple

/-! ### Token lists: recovering the cuts from the output -/

section Tokens

variable {V : Type*}

/-- Local conditions on a token list relative to the "doubled edge" predicate `D`. -/
structure TokOK (D : Sym2 V → Prop) (T : List (List V × Conn V)) : Prop where
  piece_ne : ∀ s (h : s < T.length), T[s].1 ≠ []
  piece_notD : ∀ s (h : s < T.length), ∀ e ∈ edgesL T[s].1, ¬ D e
  mark_len : ∀ s (h : s < T.length) m, T[s].2 = .mark m → 2 ≤ m.length
  mark_D : ∀ s (h : s < T.length) m, T[s].2 = .mark m → ∀ e ∈ edgesL m, D e
  junc1 : ∀ s (h : s < T.length) m, T[s].2 = .mark m → T[s].1.getLast? = m.head?
  junc2 : ∀ s (h : s + 1 < T.length) m, T[s].2 = .mark m → m.getLast? = T[s + 1].1.head?
  interior : ∀ s (h : s + 1 < T.length) m m', T[s].2 = .mark m → T[s + 1].2 = .mark m' →
    2 ≤ T[s + 1].1.length
  last : ∀ (h : 0 < T.length) m, T[T.length - 1].2 ≠ .mark m

theorem TokOK.tail {D : Sym2 V → Prop} {t : List V × Conn V} {T : List (List V × Conn V)}
    (h : TokOK D (t :: T)) (hT : T ≠ []) : TokOK D T where
  piece_ne s hs := by
    have := h.piece_ne (s + 1) (by simp; omega); rwa [List.getElem_cons_succ] at this
  piece_notD s hs := by
    have := h.piece_notD (s + 1) (by simp; omega); rwa [List.getElem_cons_succ] at this
  mark_len s hs m hm := h.mark_len (s + 1) (by simp; omega) m (by rw [List.getElem_cons_succ]; exact hm)
  mark_D s hs m hm := h.mark_D (s + 1) (by simp; omega) m (by rw [List.getElem_cons_succ]; exact hm)
  junc1 s hs m hm := by
    have := h.junc1 (s + 1) (by simp; omega) m (by rw [List.getElem_cons_succ]; exact hm)
    rwa [List.getElem_cons_succ] at this
  junc2 s hs m hm := by
    have := h.junc2 (s + 1) (by simp; omega) m (by rw [List.getElem_cons_succ]; exact hm)
    rwa [List.getElem_cons_succ] at this
  interior s hs m m' hm hm' := by
    have := h.interior (s + 1) (by simp; omega) m m' (by rw [List.getElem_cons_succ]; exact hm)
      (by rw [List.getElem_cons_succ]; exact hm')
    rwa [List.getElem_cons_succ] at this
  last hs m := by
    have := h.last (by simp) m
    have hl : (t :: T).length - 1 = (T.length - 1) + 1 := by simp; omega
    simp only [hl, List.getElem_cons_succ] at this
    exact this

theorem TokOK.head {D : Sym2 V → Prop} {w : List V} {c : Conn V} {T : List (List V × Conn V)}
    (h : TokOK D ((w, c) :: T)) :
    w ≠ [] ∧ (∀ e ∈ edgesL w, ¬ D e) ∧
      (∀ m, c = .mark m → 2 ≤ m.length ∧ (∀ e ∈ edgesL m, D e) ∧ w.getLast? = m.head?) := by
  refine ⟨?_, ?_, fun m hm => ⟨?_, ?_, ?_⟩⟩
  · have := h.piece_ne 0 (by simp); rwa [List.getElem_cons_zero] at this
  · have := h.piece_notD 0 (by simp); rwa [List.getElem_cons_zero] at this
  · exact h.mark_len 0 (by simp) m (by rw [List.getElem_cons_zero]; exact hm)
  · exact h.mark_D 0 (by simp) m (by rw [List.getElem_cons_zero]; exact hm)
  · have := h.junc1 0 (by simp) m (by rw [List.getElem_cons_zero]; exact hm)
    rwa [List.getElem_cons_zero] at this

/-- Rebuild a block of tokens from its segments and its closing link. -/
def rebuild : List (List V) → Conn V → List (List V × Conn V)
  | [], _ => []
  | [w], c => [(w, c)]
  | w :: m :: ws, c => (w, .mark m) :: rebuild ws c

theorem splitAtLink_spec {D : Sym2 V → Prop} : ∀ (T : List (List V × Conn V)), TokOK D T → T ≠ [] →
    RunDec D (splitAtLink T).1 ∧ (∀ m, (splitAtLink T).2.1 ≠ .mark m) ∧
      T = rebuild (splitAtLink T).1 (splitAtLink T).2.1 ++ (splitAtLink T).2.2 ∧
      ((splitAtLink T).2.2 ≠ [] → TokOK D (splitAtLink T).2.2) ∧
      (splitAtLink T).1.head? = T.head?.map Prod.fst := by
  intro T
  induction T with
  | nil => intro _ h; exact absurd rfl h
  | cons t T ih =>
    intro hok _
    obtain ⟨w, c⟩ := t
    obtain ⟨hw, hwD, hmk⟩ := hok.head
    cases c with
    | mark m =>
      have hT : T ≠ [] := by
        rintro rfl; exact hok.last (by simp) m (by simp)
      obtain ⟨hr, hc, hreb, htl, hhead⟩ := ih (hok.tail hT) hT
      obtain ⟨hm2, hmD, hj1⟩ := hmk m rfl
      simp only [splitAtLink]
      obtain ⟨t1, T', rfl⟩ := List.exists_cons_of_ne_nil hT
      have hj2 : m.getLast? = t1.1.head? := by
        have := hok.junc2 0 (by simp) m (by simp)
        simpa using this
      refine ⟨?_, hc, ?_, htl, by simp⟩
      · apply RunDec.cons w m _ hw hwD hm2 hmD hj1 _ _ hr
        · obtain ⟨w', ws', hws, hw', hgh⟩ := hr.head?_glue
          rw [hgh, hj2]
          rw [hws] at hhead
          simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hhead
          rw [hhead]
        · intro w₁ m₁ r hws
          rw [hws] at hhead
          simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hhead
          obtain ⟨w2, c2⟩ := t1
          cases c2 with
          | mark m2 =>
            rw [hhead]
            have := hok.interior 0 (by simp) m m2 (by simp) (by simp)
            simpa using this
          | link2 b => simp [splitAtLink] at hws
          | link1 => simp [splitAtLink] at hws
      · conv_lhs => rw [hreb]
        obtain ⟨w', ws', hws, _, _⟩ := hr.head?_glue
        rw [hws]
        cases ws' with
        | nil => simp [rebuild]
        | cons m' ws'' => simp [rebuild]
    | link2 b =>
      simp only [splitAtLink]
      refine ⟨RunDec.single w hw hwD, by simp, by simp [rebuild], ?_, by simp⟩
      intro hT; exact hok.tail hT
    | link1 =>
      simp only [splitAtLink]
      refine ⟨RunDec.single w hw hwD, by simp, by simp [rebuild], ?_, by simp⟩
      intro hT; exact hok.tail hT

theorem splitAtLink_at : ∀ {T : List (List V × Conn V)} {j : ℕ} (hj : j < T.length),
    (∀ s (h : s < j), ∃ m, (T[s]'(by omega)).2 = .mark m) → (∀ m, T[j].2 ≠ .mark m) →
    (splitAtLink T).2.1 = T[j].2 ∧ (splitAtLink T).2.2 = T.drop (j + 1)
  | [], j, hj, _, _ => by simp at hj
  | (w, c) :: T, 0, _, _, hc => by
    cases c with
    | mark m => exact absurd rfl (hc m)
    | link2 b => simp [splitAtLink]
    | link1 => simp [splitAtLink]
  | (w, c) :: T, j + 1, hj, hm, hc => by
    obtain ⟨m, hm0⟩ := hm 0 (by omega)
    simp only [List.getElem_cons_zero] at hm0
    subst hm0
    have ih := splitAtLink_at (T := T) (j := j) (by simpa using hj)
      (fun s h => by
        obtain ⟨m', hm'⟩ := hm (s + 1) (by omega)
        exact ⟨m', by simpa using hm'⟩)
      (fun m' => by simpa using hc m')
    simp only [splitAtLink, List.getElem_cons_succ, List.drop_succ_cons]
    exact ih

/-- Shape of an output token list: a block closed by `L2`, then a block closed by `L1`. -/
def TwoBlocks (T : List (List V × Conn V)) : Prop :=
  (∃ b, (splitAtLink T).2.1 = .link2 b) ∧ (splitAtLink T).2.2 ≠ [] ∧
    (splitAtLink (splitAtLink T).2.2).2.1 = .link1 ∧ (splitAtLink (splitAtLink T).2.2).2.2 = []

/-- **The output determines the tokens** (cut positions, pieces and mark traversals). -/
theorem tokens_unique {D : Sym2 V → Prop} {T T' : List (List V × Conn V)} (h : TokOK D T)
    (h' : TokOK D T') (hT : T ≠ []) (hT' : T' ≠ []) (hb : TwoBlocks T) (hb' : TwoBlocks T')
    (ho : outOf T = outOf T') : T = T' := by
  obtain ⟨⟨b, hc1⟩, hR, hc2, hR2⟩ := hb
  obtain ⟨⟨b', hc1'⟩, hR', hc2', hR2'⟩ := hb'
  obtain ⟨hr1, -, hreb1, htl1, -⟩ := splitAtLink_spec T h hT
  obtain ⟨hr2, -, hreb2, -, -⟩ := splitAtLink_spec _ (htl1 hR) hR
  obtain ⟨hr1', -, hreb1', htl1', -⟩ := splitAtLink_spec T' h' hT'
  obtain ⟨hr2', -, hreb2', -, -⟩ := splitAtLink_spec _ (htl1' hR') hR'
  simp only [outOf, Prod.mk.injEq] at ho
  obtain ⟨hA, hB, hε⟩ := ho
  have e1 := hr1.unique hr1' hA
  have e2 := hr2.unique hr2' hB
  rw [hc1, hc1'] at hε
  simp only at hε
  subst hε
  rw [hreb1, hreb1', e1, hc1, hc1', hreb2, hreb2', e2, hc2, hc2', hR2, hR2']

theorem RunDec.consec {D : Sym2 V → Prop} {ws : List (List V)} (h : RunDec D ws) :
    Consec ws ∧ ∀ w ∈ ws, w ≠ [] := by
  induction h with
  | single w hw _ => exact ⟨List.isChain_singleton _, by simpa using hw⟩
  | cons w m ws hw _ hm _ hj1 hj2 _ hr ih =>
    have hm0 : m ≠ [] := by rintro rfl; simp at hm
    refine ⟨?_, ?_⟩
    · obtain ⟨w', ws', hws, hw', hgh⟩ := hr.head?_glue
      have h2 : Consec (m :: ws) := by
        rw [hws, Consec, List.isChain_cons_cons]
        refine ⟨by rw [hj2, hgh], ?_⟩
        have := ih.1; rw [hws] at this; exact this
      rw [Consec, List.isChain_cons_cons]
      exact ⟨hj1, h2⟩
    · intro u hu
      simp only [List.mem_cons] at hu
      rcases hu with rfl | rfl | hu
      · exact hw
      · exact hm0
      · exact ih.2 u hu

/-- The edges contributed by a token: its piece, then its mark traversal (if any). -/
def tokEdges (t : List V × Conn V) : List (Sym2 V) :=
  edgesL t.1 ++ (match t.2 with
    | .mark m => edgesL m
    | _ => [])

theorem rebuild_edges {D : Sym2 V → Prop} {ws : List (List V)} (h : RunDec D ws) (c : Conn V)
    (hc : ∀ m, c ≠ .mark m) :
    ((rebuild ws c).map tokEdges).flatten = (ws.map edgesL).flatten := by
  induction h with
  | single w _ _ =>
    cases c with
    | mark m => exact absurd rfl (hc m)
    | link2 b => simp [rebuild, tokEdges]
    | link1 => simp [rebuild, tokEdges]
  | cons w m ws _ _ _ _ _ _ _ hr ih =>
    simp only [rebuild, List.map_cons, List.flatten_cons, ih, tokEdges, List.append_assoc]

theorem outOf_edges {D : Sym2 V → Prop} {T : List (List V × Conn V)} (h : TokOK D T) (hT : T ≠ [])
    (hb : TwoBlocks T) :
    edgesL (outOf T).1 ++ edgesL (outOf T).2.1 = (T.map tokEdges).flatten := by
  obtain ⟨⟨b, hc1⟩, hR, hc2, hR2⟩ := hb
  obtain ⟨hr1, hcn1, hreb1, htl1, -⟩ := splitAtLink_spec T h hT
  obtain ⟨hr2, hcn2, hreb2, -, -⟩ := splitAtLink_spec _ (htl1 hR) hR
  simp only [outOf]
  rw [edgesL_glue _ hr1.consec.2 hr1.consec.1, edgesL_glue _ hr2.consec.2 hr2.consec.1]
  conv_rhs => rw [hreb1, hreb2, hR2]
  rw [List.append_nil, List.map_append, List.flatten_append, rebuild_edges hr1 _ hcn1,
    rebuild_edges hr2 _ hcn2]

theorem TokOK.congr {D D' : Sym2 V → Prop} {T : List (List V × Conn V)} (h : TokOK D T)
    (hD : ∀ e, D e ↔ D' e) : TokOK D' T where
  piece_ne := h.piece_ne
  piece_notD s hs e he := by rw [← hD]; exact h.piece_notD s hs e he
  mark_len := h.mark_len
  mark_D s hs m hm e he := (hD e).1 (h.mark_D s hs m hm e he)
  junc1 := h.junc1
  junc2 := h.junc2
  interior := h.interior
  last := h.last

def markHead : Conn V → Option V
  | .mark m => m.head?
  | _ => none

def markLast : Conn V → Option V
  | .mark m => m.getLast?
  | _ => none

/-- The junction vertex at side `b` of token `s` (`true` = its end, `false` = its start), when
that side is attached to a mark traversal. -/
def jv (T : List (List V × Conn V)) (s : ℕ) : Bool → Option V
  | true => (T[s]?).bind (fun t => markHead t.2)
  | false => if s = 0 then none else (T[s - 1]?).bind (fun t => markLast t.2)

/-- Token `s'` follows token `s` across a link. -/
def linkAdj (T : List (List V × Conn V)) (s s' : ℕ) : Prop :=
  ((∃ b, (T[s]?).map Prod.snd = some (.link2 b)) ∧ s' = s + 1) ∨
    ((T[s]?).map Prod.snd = some .link1 ∧ s' = 0)

/-- The third-pairing graph `Θ(O)` on the pieces of the output: two pieces are joined when they are
attached to the same physical end of a mark (the same junction vertex), or to the two ends of a
link. It is computed from the token list alone. -/
def theta (T : List (List V × Conn V)) : SimpleGraph (Fin T.length) :=
  SimpleGraph.fromRel (fun s s' =>
    (∃ v a b, jv T s.val a = some v ∧ jv T s'.val b = some v) ∨ linkAdj T s.val s'.val)

end Tokens

/-! ### Sums over halves -/

theorem finRotate_val' : ∀ (n : ℕ) (s : Fin n), (finRotate n s).val = (s.val + 1) % n
  | 0, s => s.elim0
  | m + 1, s => by
    rw [finRotate_apply, Fin.val_add]
    rcases m with _ | m
    · simp
    · simp

theorem sum_range_half (f : ℕ → ℕ) (m : ℕ) :
    ∑ n ∈ range (2 * m), f (n / 2) = ∑ j ∈ range m, 2 * f j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    rw [show (2 * m + 1) / 2 = m by omega, show (2 * m) / 2 = m by omega]
    ring

theorem sum_range_odd_split (f : ℕ → ℕ) (k : ℕ) :
    ∑ m ∈ range (2 * k + 1), f m = ∑ j ∈ range (k + 1), f (2 * j) + ∑ j ∈ range k, f (2 * j + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (fun j => f (2 * j)) (k + 1), sum_range_succ (fun j => f (2 * j + 1)) k]
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
    ring


/-! ### Gluing vertex-simple walks -/

section GlueNodup

variable {V : Type*}

theorem glue_tail_nodup {w : List V} {ws : List (List V)} (hws : ws ≠ []) (hne : ∀ u ∈ ws, u ≠ [])
    (hc : Consec (w :: ws)) (hnd : (glue (w :: ws)).Nodup) : (glue ws).Nodup := by
  obtain ⟨w', ws', rfl⟩ := List.exists_cons_of_ne_nil hws
  have hj : w.getLast? = w'.head? := (List.isChain_cons_cons.1 hc).1
  have hg : glue (w' :: ws') ≠ [] := glue_ne_nil _ (by simp) hne
  rw [glue, List.nodup_append] at hnd
  obtain ⟨hw, ht, hdisj⟩ := hnd
  obtain ⟨h, t, hht⟩ := List.exists_cons_of_ne_nil hg
  rw [hht] at ht hdisj ⊢
  simp only [List.tail_cons] at ht hdisj
  rw [List.nodup_cons]
  refine ⟨fun hmem => ?_, ht⟩
  have hh : (glue (w' :: ws')).head? = some h := by rw [hht]; rfl
  rw [head?_glue_cons _ _ (hne w' (by simp)), ← hj] at hh
  exact hdisj h (List.mem_of_getLast? hh) h hmem rfl

theorem glue_mem_nodup (ws : List (List V)) (hne : ∀ u ∈ ws, u ≠ []) (hc : Consec ws)
    (hnd : (glue ws).Nodup) : ∀ u ∈ ws, u.Nodup := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · rw [glue, List.nodup_append] at hnd; exact hnd.1
    · have hws : ws ≠ [] := List.ne_nil_of_mem hu
      exact ih (fun v hv => hne v (List.mem_cons_of_mem _ hv)) hc.tail
        (glue_tail_nodup hws (fun v hv => hne v (List.mem_cons_of_mem _ hv)) hc hnd) u hu

/-- In a vertex-simple glued walk whose interior segments have at least two vertices, segments at
distance at least two are vertex-disjoint. -/
theorem glue_disjoint (ws : List (List V)) (hne : ∀ u ∈ ws, u ≠ []) (hc : Consec ws)
    (hnd : (glue ws).Nodup)
    (hint : ∀ m (h : m < ws.length), 0 < m → m + 1 < ws.length → 2 ≤ ws[m].length) :
    ∀ a b (ha : a < ws.length) (hb : b < ws.length), a + 2 ≤ b → ∀ v ∈ ws[a], v ∉ ws[b] := by
  induction ws with
  | nil => intro a b ha; simp at ha
  | cons w ws ih =>
    intro a b ha hb hab v hva hvb
    have hws : ws ≠ [] := by rintro rfl; simp at hb; omega
    have hne' : ∀ u ∈ ws, u ≠ [] := fun u hu => hne u (List.mem_cons_of_mem _ hu)
    rcases Nat.eq_zero_or_pos a with rfl | hapos
    · obtain ⟨b', rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
      obtain ⟨v₂, rest, rfl⟩ := List.exists_cons_of_ne_nil hws
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hva hvb
      have hb' : b' < rest.length := by simpa using hb
      have hv₂ : 2 ≤ v₂.length := by
        have := hint 1 (by simp) (by omega) (by simp; omega)
        simpa only [List.getElem_cons_succ, List.getElem_cons_zero] using this
      have hrest_ne : rest ≠ [] := List.ne_nil_of_mem (List.getElem_mem hb')
      have hcr : Consec (v₂ :: rest) := hc.tail
      have hne'' : ∀ u ∈ rest, u ≠ [] := fun u hu => hne' u (List.mem_cons_of_mem _ hu)
      have hvg : v ∈ glue rest :=
        (mem_glue rest hne'' hcr.tail v).2 ⟨_, List.getElem_mem hb', hvb⟩
      have hvt : v ∈ (glue (v₂ :: rest)).tail := by
        obtain ⟨r0, rest', hr0⟩ := List.exists_cons_of_ne_nil hrest_ne
        have hjr : v₂.getLast? = r0.head? := by
          rw [hr0] at hcr; exact (List.isChain_cons_cons.1 hcr).1
        have hhead : (glue rest).head? = v₂.getLast? := by
          rw [hr0, head?_glue_cons _ _ (hne'' r0 (by simp [hr0])), hjr]
        rw [glue, List.tail_append_of_ne_nil (hne' v₂ (by simp))]
        obtain ⟨h0, t0, ht0⟩ := List.exists_cons_of_ne_nil (glue_ne_nil rest hrest_ne hne'')
        rw [ht0] at hvg hhead ⊢
        simp only [List.tail_cons]
        rcases List.mem_cons.1 hvg with rfl | hvt
        · apply List.mem_append_left
          obtain ⟨a0, t, rfl⟩ := List.exists_cons_of_ne_nil (hne' v₂ (by simp))
          obtain ⟨b0, t', rfl⟩ : ∃ b0 t', t = b0 :: t' := by
            cases t with
            | nil => simp at hv₂
            | cons b0 t' => exact ⟨b0, t', rfl⟩
          simp only [List.head?_cons, List.getLast?_cons_cons] at hhead
          simp only [List.tail_cons]
          exact List.mem_of_getLast? hhead.symm
        · exact List.mem_append_right _ hvt
      rw [glue, List.nodup_append] at hnd
      exact hnd.2.2 v hva v hvt rfl
    · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      simp only [List.getElem_cons_succ] at hva hvb
      exact ih hne' hc.tail (glue_tail_nodup hws hne' hc hnd) (fun m h h0 h1 => by
        have := hint (m + 1) (by simp; omega) (by omega) (by simp; omega)
        simpa only [List.getElem_cons_succ] using this) a' b' (by simpa using ha) (by simpa using hb)
        (by omega) v hva hvb

end GlueNodup

/-! ### Proper 2-colourings with one value forced -/

theorem proper_propagate {α : Type*} {G : SimpleGraph α} {f f' : α → Bool}
    (hf : ∀ a b, G.Adj a b → f a ≠ f b) (hf' : ∀ a b, G.Adj a b → f' a ≠ f' b) {u v : α}
    (h : G.Reachable u v) (hu : f u = f' u) : f v = f' v := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact hu
  | @cons a b c hadj w ih =>
    apply ih
    have h1 := hf _ _ hadj
    have h2 := hf' _ _ hadj
    cases ha : f a <;> cases hb : f b <;> cases hb' : f' b <;> simp_all

/-- A graph with `c` components has at most `2^(c-1)` proper 2-colourings taking a prescribed
value at a prescribed vertex. -/
theorem card_proper_le {α : Type*} [Finite α] (G : SimpleGraph α) (x₀ : α) (b₀ : Bool) :
    Nat.card {f : α → Bool // (∀ a b, G.Adj a b → f a ≠ f b) ∧ f x₀ = b₀} ≤
      2 ^ (Nat.card G.ConnectedComponent - 1) := by
  classical
  have : Fintype G.ConnectedComponent := Fintype.ofFinite _
  set C₀ := G.connectedComponentMk x₀
  let Ψ : {f : α → Bool // (∀ a b, G.Adj a b → f a ≠ f b) ∧ f x₀ = b₀} →
      ({C : G.ConnectedComponent // C ≠ C₀} → Bool) := fun f C => f.1 (Quot.out C.1)
  have hinj : Function.Injective Ψ := by
    intro f f' hff
    apply Subtype.ext
    funext v
    by_cases hv : G.connectedComponentMk v = C₀
    · exact proper_propagate f.2.1 f'.2.1 (SimpleGraph.ConnectedComponent.exact hv.symm)
        (f.2.2.trans f'.2.2.symm)
    · have h1 := congrFun hff ⟨_, hv⟩
      have hr : G.Reachable (Quot.out (G.connectedComponentMk v)) v :=
        SimpleGraph.ConnectedComponent.exact (Quot.out_eq _)
      exact proper_propagate f.2.1 f'.2.1 hr h1
  calc Nat.card {f : α → Bool // (∀ a b, G.Adj a b → f a ≠ f b) ∧ f x₀ = b₀}
      ≤ Nat.card ({C : G.ConnectedComponent // C ≠ C₀} → Bool) :=
        Nat.card_le_card_of_injective Ψ hinj
    _ = 2 ^ (Nat.card G.ConnectedComponent - 1) := by
        rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
          Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
          Fintype.card_subtype_eq]

theorem getLast?_glue {V : Type*} : ∀ (ws : List (List V)) (hws : ws ≠ []),
    (∀ u ∈ ws, u ≠ []) → Consec ws → (glue ws).getLast? = (ws.getLast hws).getLast?
  | [w], _, _, _ => by simp [glue_single]
  | w :: w' :: ws, _, hne, hc => by
    have hc' : Consec (w' :: ws) := (List.isChain_cons_cons.1 hc).2
    have hj : w.getLast? = w'.head? := (List.isChain_cons_cons.1 hc).1
    have ih := getLast?_glue (w' :: ws) (by simp) (fun u hu => hne u (List.mem_cons_of_mem _ hu)) hc'
    have hg : glue (w' :: ws) ≠ [] := glue_ne_nil _ (by simp)
      (fun u hu => hne u (List.mem_cons_of_mem _ hu))
    rw [List.getLast_cons (by simp), ← ih, glue]
    obtain ⟨h0, t0, ht0⟩ := List.exists_cons_of_ne_nil hg
    rw [ht0]
    simp only [List.tail_cons]
    cases t0 with
    | nil =>
      simp only [List.append_nil, List.getLast?_singleton]
      have : (glue (w' :: ws)).head? = some h0 := by rw [ht0]; rfl
      rw [head?_glue_cons _ _ (hne w' (by simp)), ← hj] at this
      exact this
    | cons a t =>
      rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_cons_cons]

/-! ### Two involutions: the orbit of the circuit -/

theorem no_reflection {X : Type*} (α β : Equiv.Perm X) (hα : α * α = 1) (hβ : β * β = 1)
    (hα' : ∀ x, α x ≠ x) (hβ' : ∀ x, β x ≠ x) (x : X) (m n : ℕ) :
    ((β * α) ^ m) x ≠ α (((β * α) ^ n) x) := by
  intro h
  set ρ := β * α with hρ
  have hαi : α⁻¹ = α := inv_eq_of_mul_eq_one_right hα
  have hβi : β⁻¹ = β := inv_eq_of_mul_eq_one_right hβ
  have hc1 : α * ρ * α⁻¹ = ρ⁻¹ := by
    rw [hρ, mul_inv_rev, hαi, hβi]
    calc α * (β * α) * α = α * β * (α * α) := by group
      _ = α * β := by rw [hα, mul_one]
  have hconj : ∀ j : ℤ, α * ρ ^ j = ρ ^ (-j) * α := by
    intro j
    have h2 : (α * ρ * α⁻¹) ^ j = α * ρ ^ j * α⁻¹ := conj_zpow
    rw [hc1, inv_zpow, ← zpow_neg] at h2
    calc α * ρ ^ j = α * ρ ^ j * α⁻¹ * α := by group
      _ = ρ ^ (-j) * α := by rw [← h2]
  have happ : ∀ j : ℤ, α ((ρ ^ j) x) = (ρ ^ (-j)) (α x) := by
    intro j
    have := congrArg (fun σ : Equiv.Perm X => σ x) (hconj j)
    simpa [Equiv.Perm.mul_apply] using this
  -- `α x = ρ^(m+n) x`
  have hax : α x = (ρ ^ ((m : ℤ) + n)) x := by
    have h' : (ρ ^ (m : ℤ)) x = (ρ ^ (-(n : ℤ))) (α x) := by
      rw [zpow_natCast, h, ← happ n, zpow_natCast]
    have := congrArg (ρ ^ (n : ℤ)) h'
    rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_add, ← zpow_add] at this
    simp only [add_neg_cancel, zpow_zero, Equiv.Perm.one_apply] at this
    rw [← this, add_comm]
  have hgen : ∀ j : ℤ, α ((ρ ^ j) x) = (ρ ^ ((m : ℤ) + n - j)) x := by
    intro j
    rw [happ, hax, ← Equiv.Perm.mul_apply, ← zpow_add]
    congr 2; ring
  rcases Nat.even_or_odd (m + n) with ⟨d, hd⟩ | ⟨d, hd⟩
  · apply hα' ((ρ ^ (d : ℤ)) x)
    rw [hgen]
    congr 2; have : ((m : ℤ) + n) = d + d := by exact_mod_cast hd
    rw [this]; ring
  · apply hβ' ((ρ ^ ((d : ℤ) + 1)) x)
    have hβρ : β = ρ * α := by
      rw [hρ, mul_assoc, hα, mul_one]
    rw [hβρ, Equiv.Perm.mul_apply, hgen, ← Equiv.Perm.mul_apply, ← zpow_one_add]
    congr 2; have : ((m : ℤ) + n) = 2 * d + 1 := by exact_mod_cast hd
    rw [this]; ring

theorem orbit_card {X : Type*} [Fintype X] [DecidableEq X] (α β : Equiv.Perm X) (hα : α * α = 1)
    (hβ : β * β = 1) (hα' : ∀ x, α x ≠ x) (hβ' : ∀ x, β x ≠ x) (x : X)
    (hcl : ∀ O : Set X, x ∈ O → (∀ y ∈ O, α y ∈ O) → (∀ y ∈ O, β y ∈ O) → ∀ y, y ∈ O) :
    2 * Function.minimalPeriod (β * α) x = Fintype.card X := by
  set ρ := β * α with hρ
  set N := Function.minimalPeriod ρ x with hN
  have hper : x ∈ Function.periodicPts ρ := ρ.injective.mem_periodicPts x
  have hNpos : 0 < N := Function.minimalPeriod_pos_of_mem_periodicPts hper
  have hαα : ∀ y, α (α y) = y := fun y => by
    rw [← Equiv.Perm.mul_apply, hα, Equiv.Perm.one_apply]
  have hββ : ∀ y, β (β y) = y := fun y => by
    rw [← Equiv.Perm.mul_apply, hβ, Equiv.Perm.one_apply]
  let p : ℕ → X := fun s => (⇑ρ)^[s] x
  have hp_mod : ∀ s, p s = p (s % N) := fun s => (Function.iterate_mod_minimalPeriod_eq).symm
  have hp_succ : ∀ s, p (s + 1) = β (α (p s)) := fun s => by
    simp only [p, Function.iterate_succ_apply']; rfl
  have hpN : p N = x := Function.iterate_minimalPeriod
  -- the closed set
  let O : Set X := {y | ∃ s, y = p s ∨ y = α (p s)}
  have hO : ∀ y, y ∈ O := by
    apply hcl
    · exact ⟨0, Or.inl rfl⟩
    · rintro y ⟨s, rfl | rfl⟩
      · exact ⟨s, Or.inr rfl⟩
      · exact ⟨s, Or.inl (hαα _)⟩
    · rintro y ⟨s, rfl | rfl⟩
      · -- `β (p s) = α (p (s - 1))`, using periodicity for `s = 0`
        have hs : ∃ s', p s = p (s' + 1) := by
          rcases Nat.eq_zero_or_pos s with rfl | hs
          · exact ⟨N - 1, by rw [Nat.sub_add_cancel hNpos, hpN]; rfl⟩
          · exact ⟨s - 1, by rw [Nat.sub_add_cancel hs]⟩
        obtain ⟨s', hs'⟩ := hs
        refine ⟨s', Or.inr ?_⟩
        rw [hs', hp_succ, hββ]
      · exact ⟨s + 1, Or.inl (hp_succ s).symm⟩
  have hpow : ∀ s, p s = (ρ ^ s) x := fun s => by
    simp only [p, ← Equiv.Perm.coe_pow]
  let A := (Finset.range N).image p
  let B := (Finset.range N).image (fun s => α (p s))
  have hAB : A ∪ B = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro y
    obtain ⟨s, h | h⟩ := hO y
    · apply Finset.mem_union_left
      exact Finset.mem_image.2 ⟨s % N, Finset.mem_range.2 (Nat.mod_lt _ hNpos), by rw [h, ← hp_mod]⟩
    · apply Finset.mem_union_right
      exact Finset.mem_image.2 ⟨s % N, Finset.mem_range.2 (Nat.mod_lt _ hNpos), by rw [h, ← hp_mod]⟩
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro y hyA hyB
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hyA
    obtain ⟨s', -, hs'⟩ := Finset.mem_image.1 hyB
    apply no_reflection α β hα hβ hα' hβ' x s s'
    rw [← hpow, ← hpow, hs']
  have hinj : Set.InjOn p (Set.Iio N) := Function.iterate_injOn_Iio_minimalPeriod
  have hcA : A.card = N := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    exact hinj (by simpa using ha) (by simpa using hb) hab
  have hcB : B.card = N := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    exact hinj (by simpa using ha) (by simpa using hb) (α.injective hab)
  rw [← Finset.card_univ, ← hAB, Finset.card_union_of_disjoint hdisj, hcA, hcB]
  ring


namespace Skel

variable {k : ℕ} (sk : Skel k)

theorem pair_pair (t : Fin k → PTrans) (p : Port k) : sk.pair t (sk.pair t p) = p := by
  rcases sk.port_cases p with ⟨i, e, c, rfl⟩ | hl
  · rw [pair_armPort, pair_armPort]
    rcases t i <;> cases e <;> cases c <;> rfl
  · have hnone := (sk.portArm_eq_none_iff p).2 hl
    rw [sk.pair_of_none t hnone]
    have hl' : (linkMate p).2.val = 0 ∨ (linkMate p).2.val = 2 * k + 1 := by
      simp only [linkMate]; split_ifs <;> simp
    rw [sk.pair_of_none t ((sk.portArm_eq_none_iff _).2 hl'), linkMate_linkMate p hl]

theorem pair_ne (t : Fin k → PTrans) (p : Port k) : sk.pair t p ≠ p := by
  rcases sk.port_cases p with ⟨i, e, c, rfl⟩ | hl
  · rw [pair_armPort]
    intro h
    have := congrArg sk.portArm h
    rw [portArm_armPort, portArm_armPort] at this
    simp only [Option.some.injEq, Prod.mk.injEq, true_and] at this
    rcases ht : t i <;> cases e <;> cases c <;> simp [PTrans.partner, ht] at this
  · rw [sk.pair_of_none t ((sk.portArm_eq_none_iff p).2 hl)]
    intro h
    have := congrArg Prod.fst h
    simp [linkMate] at this

/-- `pieceMate` as a permutation. -/
def pieceMatePerm : Equiv.Perm (Port k) :=
  Function.Involutive.toPerm pieceMate pieceMate_pieceMate

/-- The pairing as a permutation. -/
def pairPerm (t : Fin k → PTrans) : Equiv.Perm (Port k) :=
  Function.Involutive.toPerm (sk.pair t) (sk.pair_pair t)

theorem pieceMatePerm_apply (p : Port k) : (pieceMatePerm : Equiv.Perm (Port k)) p = pieceMate p :=
  rfl

theorem pairPerm_apply (t : Fin k → PTrans) (p : Port k) : sk.pairPerm t p = sk.pair t p := rfl

theorem pieceMatePerm_sq : (pieceMatePerm : Equiv.Perm (Port k)) * pieceMatePerm = 1 :=
  Equiv.ext fun p => by
    rw [Equiv.Perm.mul_apply, pieceMatePerm_apply, pieceMatePerm_apply, pieceMate_pieceMate]; rfl

theorem pairPerm_sq (t : Fin k → PTrans) : sk.pairPerm t * sk.pairPerm t = 1 :=
  Equiv.ext fun p => by
    rw [Equiv.Perm.mul_apply, pairPerm_apply, pairPerm_apply, sk.pair_pair]; rfl

theorem trace_eq_pow (t : Fin k → PTrans) (s : ℕ) :
    sk.trace t s = ((sk.pairPerm t * (pieceMatePerm : Equiv.Perm (Port k))) ^ s) ((true, 0) : Port k) := by
  rw [Equiv.Perm.coe_pow]
  rfl

theorem trace_succ (t : Fin k → PTrans) (s : ℕ) :
    sk.trace t (s + 1) = sk.pair t (pieceMate (sk.trace t s)) := by
  simp only [trace, Function.iterate_succ_apply']

theorem trace_zero (t : Fin k → PTrans) : sk.trace t 0 = (true, 0) := rfl

/-- In a single circuit, every set of ports closed under pieces and pairings and containing
`(Q,0)` is everything. -/
theorem closed_eq_univ (t : Fin k → PTrans) (h1 : sk.numCircuits t = 1) (O : Set (Port k))
    (hx : ((true, 0) : Port k) ∈ O) (hα : ∀ y ∈ O, pieceMate y ∈ O)
    (hβ : ∀ y ∈ O, sk.pair t y ∈ O) : ∀ y, y ∈ O := by
  intro y
  have hsub : Subsingleton (sk.portGraph t).ConnectedComponent := by
    rw [numCircuits] at h1
    have := (Nat.card_eq_one_iff_unique.1 h1).1
    exact this
  have hreach : (sk.portGraph t).Reachable (true, 0) y :=
    SimpleGraph.ConnectedComponent.exact (Subsingleton.elim _ _)
  obtain ⟨w⟩ := hreach
  suffices ∀ a b (w : (sk.portGraph t).Walk a b), a ∈ O → b ∈ O from this _ _ w hx
  intro a b w
  induction w with
  | nil => exact id
  | cons hadj w ih =>
    intro ha
    apply ih
    rw [portGraph, SimpleGraph.fromRel_adj] at hadj
    rcases hadj.2 with (h | h) | (h | h)
    · rw [h]; exact hα _ ha
    · rw [h]; exact hβ _ ha
    · rw [h] at ha
      have := hα _ ha; rwa [pieceMate_pieceMate] at this
    · have := hβ _ ha; rwa [h, sk.pair_pair] at this

theorem minimalPeriod_trace (t : Fin k → PTrans) (h1 : sk.numCircuits t = 1) :
    Function.minimalPeriod (sk.pairPerm t * (pieceMatePerm : Equiv.Perm (Port k))) (true, 0) = 2 * k + 2 := by
  have hcard := orbit_card (pieceMatePerm : Equiv.Perm (Port k)) (sk.pairPerm t)
    pieceMatePerm_sq (sk.pairPerm_sq t)
    (fun p => by rw [pieceMatePerm_apply]; exact pieceMate_ne p)
    (fun p => by rw [pairPerm_apply]; exact sk.pair_ne t p)
    (true, 0)
    (fun O hx hα hβ => sk.closed_eq_univ t h1 O hx (fun y hy => hα y hy) (fun y hy => hβ y hy))
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at hcard
  omega

/-- Single circuit: the traversal returns to `(Q,0)` after `2k+2` pieces. -/
theorem trace_period (t : Fin k → PTrans) (h1 : sk.numCircuits t = 1) :
    sk.trace t (2 * k + 2) = (true, 0) := by
  have hmp := sk.minimalPeriod_trace t h1
  have := Function.iterate_minimalPeriod
    (f := ⇑(sk.pairPerm t * (pieceMatePerm : Equiv.Perm (Port k)))) (x := ((true, 0) : Port k))
  rw [hmp] at this
  rw [trace_eq_pow, Equiv.Perm.coe_pow]; exact this

theorem trace_injOn (t : Fin k → PTrans) (h1 : sk.numCircuits t = 1) {s s' : ℕ}
    (hs : s < 2 * k + 2) (hs' : s' < 2 * k + 2) (h : sk.trace t s = sk.trace t s') : s = s' := by
  have hinj := Function.iterate_injOn_Iio_minimalPeriod (f := ⇑(sk.pairPerm t * (pieceMatePerm : Equiv.Perm (Port k))))
    (x := (true, 0))
  rw [sk.minimalPeriod_trace t h1] at hinj
  apply hinj (Set.mem_Iio.2 hs) (Set.mem_Iio.2 hs')
  simp only [← Equiv.Perm.coe_pow, ← trace_eq_pow]
  exact h

theorem trace_ne_pieceMate (t : Fin k → PTrans) (s s' : ℕ) :
    sk.trace t s ≠ pieceMate (sk.trace t s') := by
  rw [trace_eq_pow, trace_eq_pow]
  exact no_reflection (pieceMatePerm : Equiv.Perm (Port k)) (sk.pairPerm t)
    pieceMatePerm_sq (sk.pairPerm_sq t)
    (fun p => by rw [pieceMatePerm_apply]; exact pieceMate_ne p)
    (fun p => by rw [pairPerm_apply]; exact sk.pair_ne t p) _ s s'

theorem trace_mod (t : Fin k → PTrans) (h1 : sk.numCircuits t = 1) (s : ℕ) :
    sk.trace t s = sk.trace t (s % (2 * k + 2)) := by
  have hmp := sk.minimalPeriod_trace t h1
  have := Function.iterate_mod_minimalPeriod_eq
    (f := ⇑(sk.pairPerm t * (pieceMatePerm : Equiv.Perm (Port k)))) (x := ((true, 0) : Port k))
    (n := s)
  rw [hmp] at this
  rw [trace_eq_pow, trace_eq_pow, Equiv.Perm.coe_pow, Equiv.Perm.coe_pow]; exact this.symm

theorem trace_cover (t : Fin k → PTrans) (h1 : sk.numCircuits t = 1) (p : Port k) :
    ∃ s < 2 * k + 2, p = sk.trace t s ∨ p = pieceMate (sk.trace t s) := by
  let O : Set (Port k) := {y | ∃ s, y = sk.trace t s ∨ y = pieceMate (sk.trace t s)}
  have hO : ∀ y, y ∈ O := by
    apply sk.closed_eq_univ t h1
    · exact ⟨0, Or.inl rfl⟩
    · rintro y ⟨s, rfl | rfl⟩
      · exact ⟨s, Or.inr rfl⟩
      · exact ⟨s, Or.inl (pieceMate_pieceMate _)⟩
    · rintro y ⟨s, rfl | rfl⟩
      · rcases Nat.eq_zero_or_pos s with rfl | hs
        · refine ⟨2 * k + 1, Or.inr ?_⟩
          rw [← sk.pair_pair t (pieceMate (sk.trace t (2 * k + 1))), ← trace_succ,
            sk.trace_period t h1]; rfl
        · refine ⟨s - 1, Or.inr ?_⟩
          rw [show s = (s - 1) + 1 by omega, trace_succ, sk.pair_pair, Nat.add_sub_cancel]
      · exact ⟨s + 1, Or.inl (sk.trace_succ t s).symm⟩
  obtain ⟨s, h⟩ := hO p
  refine ⟨s % (2 * k + 2), Nat.mod_lt _ (by omega), ?_⟩
  rw [← sk.trace_mod t h1]
  exact h

theorem pieceMate_trace_last (t : Fin k → PTrans) (h1 : sk.numCircuits t = 1) :
    pieceMate (sk.trace t (2 * k + 1)) = (false, ⟨2 * k + 1, by omega⟩) := by
  have h : sk.trace t ((2 * k + 1) + 1) = (true, 0) := sk.trace_period t h1
  rw [trace_succ] at h
  have := congrArg (sk.pair t) h
  rw [sk.pair_pair, sk.pair_of_none t ((sk.portArm_eq_none_iff _).2 (Or.inl rfl))] at this
  rw [this]
  simp [linkMate]

end Skel

/-! ### The switched circuit: steps and ports -/

namespace Skel

variable {k : ℕ} (sk : Skel k) (t : Fin k → PTrans)

theorem trace_ne_start (h1 : sk.numCircuits t = 1) {s : ℕ} (hs0 : 0 < s) (hs : s < 2 * k + 2) :
    sk.trace t s ≠ (true, 0) := by
  intro h
  have := sk.trace_injOn t h1 hs (by omega : 0 < 2 * k + 2) (h.trans (sk.trace_zero t).symm)
  omega

theorem pieceMate_trace_ne_start (s : ℕ) : pieceMate (sk.trace t s) ≠ (true, 0) := by
  intro h
  exact sk.trace_ne_pieceMate t 0 s (by rw [trace_zero, h])

theorem pieceMate_trace_ne_end (h1 : sk.numCircuits t = 1) {s : ℕ} (hs : s < 2 * k + 1) :
    pieceMate (sk.trace t s) ≠ (false, ⟨2 * k + 1, by omega⟩) := by
  intro h
  rw [← sk.pieceMate_trace_last t h1] at h
  have := congrArg pieceMate h
  rw [pieceMate_pieceMate, pieceMate_pieceMate] at this
  have := sk.trace_injOn t h1 (by omega) (by omega) this
  omega

theorem trace_succ_arm {s : ℕ} {i : Fin k} {e c : Bool}
    (h : pieceMate (sk.trace t s) = sk.armPort i e c) :
    sk.trace t (s + 1) = sk.armPort i ((t i).partner e c).1 ((t i).partner e c).2 := by
  rw [trace_succ, h, pair_armPort]

/-- The `2k+2` steps, each with its two ends, enumerate the ports. -/
theorem step_bijective (h1 : sk.numCircuits t = 1) :
    Function.Bijective (fun x : Fin (2 * k + 2) × Bool =>
      if x.2 then pieceMate (sk.trace t x.1) else sk.trace t x.1) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp [Fintype.card_prod]; ring⟩
  rintro ⟨s, b⟩ ⟨s', b'⟩ h
  simp only at h
  cases b <;> cases b' <;> simp only [Bool.false_eq_true, if_false, if_true] at h
  · exact Prod.ext (Fin.ext (sk.trace_injOn t h1 s.isLt s'.isLt h)) rfl
  · exact absurd h (sk.trace_ne_pieceMate t s s')
  · exact absurd h.symm (sk.trace_ne_pieceMate t s' s)
  · have := congrArg pieceMate h
    rw [pieceMate_pieceMate, pieceMate_pieceMate] at this
    exact Prod.ext (Fin.ext (sk.trace_injOn t h1 s.isLt s'.isLt this)) rfl

theorem sum_ports {M : Type*} [AddCommMonoid M] (h1 : sk.numCircuits t = 1) (g : Port k → M) :
    ∑ p, g p = ∑ s : Fin (2 * k + 2), (g (sk.trace t s) + g (pieceMate (sk.trace t s))) := by
  rw [← (Equiv.ofBijective _ (sk.step_bijective t h1)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  simp [Fintype.sum_bool, add_comm]

/-- The link `L2` is crossed at exactly one step `s₂ < 2k+1`. -/
theorem exists_link2 (h1 : sk.numCircuits t = 1) :
    ∃ s₂ < 2 * k + 1, (pieceMate (sk.trace t s₂) = (true, ⟨2 * k + 1, by omega⟩) ∨
      pieceMate (sk.trace t s₂) = (false, 0)) ∧
      ∀ s < 2 * k + 2, (pieceMate (sk.trace t s) = (true, ⟨2 * k + 1, by omega⟩) ∨
        pieceMate (sk.trace t s) = (false, 0)) → s = s₂ := by
  have hl2 : sk.pair t (false, 0) = (true, ⟨2 * k + 1, by omega⟩) := by
    rw [sk.pair_of_none t ((sk.portArm_eq_none_iff _).2 (Or.inl rfl))]; simp [linkMate]
  have hl2' : sk.pair t (true, ⟨2 * k + 1, by omega⟩) = (false, 0) := by
    rw [sk.pair_of_none t ((sk.portArm_eq_none_iff _).2 (Or.inr rfl))]; simp [linkMate]
  have hex : ∃ s₂ < 2 * k + 2, pieceMate (sk.trace t s₂) = (true, ⟨2 * k + 1, by omega⟩) ∨
      pieceMate (sk.trace t s₂) = (false, 0) := by
    obtain ⟨s, hs, h | h⟩ := sk.trace_cover t h1 (false, 0)
    · -- `(P,0) = trace s` with `s ≥ 1`, so the previous step ends at `(Q,2k+1)`
      have hs0 : s ≠ 0 := by
        rintro rfl; rw [trace_zero] at h; simp at h
      refine ⟨s - 1, by omega, Or.inl ?_⟩
      have := sk.trace_succ t (s - 1)
      rw [Nat.sub_add_cancel (by omega), ← h] at this
      have := congrArg (sk.pair t) this
      rw [sk.pair_pair, hl2] at this
      exact this.symm
    · exact ⟨s, hs, Or.inr h.symm⟩
  obtain ⟨s₂, hs₂, hq⟩ := hex
  have hs₂' : s₂ < 2 * k + 1 := by
    by_contra hc
    have : s₂ = 2 * k + 1 := by omega
    subst this
    rw [sk.pieceMate_trace_last t h1] at hq
    rcases hq with h | h <;> simp [Prod.ext_iff] at h
  refine ⟨s₂, hs₂', hq, fun s hs hq' => ?_⟩
  have key : ∀ a b, a < 2 * k + 2 → b < 2 * k + 2 →
      pieceMate (sk.trace t a) = (true, ⟨2 * k + 1, by omega⟩) →
      pieceMate (sk.trace t b) = (false, 0) → False := by
    intro a b ha hb ha' hb'
    have hsa : a + 1 < 2 * k + 2 ∨ a + 1 = 2 * k + 2 := by omega
    have : sk.trace t (a + 1) = (false, 0) := by rw [trace_succ, ha', hl2']
    rw [← hb'] at this
    exact sk.trace_ne_pieceMate t (a + 1) b this
  have inj : ∀ a b, a < 2 * k + 2 → b < 2 * k + 2 →
      pieceMate (sk.trace t a) = pieceMate (sk.trace t b) → a = b := by
    intro a b ha hb h
    have := congrArg pieceMate h
    rw [pieceMate_pieceMate, pieceMate_pieceMate] at this
    exact sk.trace_injOn t h1 ha hb this
  rcases hq with h | h <;> rcases hq' with h' | h'
  · exact inj s s₂ hs (by omega) (h'.trans h.symm)
  · exact (key s₂ s (by omega) hs h h').elim
  · exact (key s s₂ hs (by omega) h' h).elim
  · exact inj s s₂ hs (by omega) (h'.trans h.symm)

end Skel

/-! ### Facts about valid decompositions -/

namespace DPair

variable {V : Type*} [DecidableEq V] (dp : DPair V)

/-- Mark `i` traversed starting from its physical end `e`. -/
def markFrom (i : Fin dp.k) (e : Bool) : List V := if e then (dp.mrk i).reverse else dp.mrk i

theorem markFrom_not (i : Fin dp.k) (e : Bool) : dp.markFrom i (!e) = (dp.markFrom i e).reverse := by
  cases e <;> simp [markFrom]

theorem seg_even (c : Bool) (j : ℕ) (h : 2 * j < 2 * dp.k + 1) :
    dp.seg c ⟨2 * j, h⟩ = dp.pc c ⟨j, by omega⟩ := by
  simp only [seg, Nat.mul_mod_right, dite_true]
  congr 2; omega

theorem seg_odd (c : Bool) (j : ℕ) (h : 2 * j + 1 < 2 * dp.k + 1) :
    dp.seg c ⟨2 * j + 1, h⟩ = dp.mkAlong c ⟨j, by omega⟩ := by
  simp only [seg, show (2 * j + 1) % 2 ≠ 0 by omega, dite_false]
  congr 2; omega

theorem segs_length (c : Bool) : (dp.segs c).length = 2 * dp.k + 1 := List.length_ofFn

theorem segs_getElem (c : Bool) (m : ℕ) (h : m < (dp.segs c).length) :
    (dp.segs c)[m] = dp.seg c ⟨m, by simpa [segs_length] using h⟩ := List.getElem_ofFn _

theorem mkAlong_P (j : Fin dp.k) : dp.mkAlong false j = dp.mrk (dp.sk.π.symm j) := by
  simp [mkAlong]

theorem mkAlong_Q (i : Fin dp.k) : dp.mkAlong true i = dp.markFrom i (dp.sk.opp i) := by
  simp only [mkAlong, markFrom, if_true]

theorem seg_mark_P (i : Fin dp.k) :
    dp.seg false ⟨2 * (dp.sk.π i).val + 1, by have := (dp.sk.π i).isLt; omega⟩ = dp.mrk i := by
  rw [seg_odd, mkAlong_P]
  simp

theorem seg_mark_Q (i : Fin dp.k) :
    dp.seg true ⟨2 * i.val + 1, by have := i.isLt; omega⟩ = dp.markFrom i (dp.sk.opp i) := by
  rw [seg_odd, mkAlong_Q]

variable {dp}

theorem Valid.mkAlong_len (hv : dp.Valid) (c : Bool) (j : Fin dp.k) :
    2 ≤ (dp.mkAlong c j).length := by
  unfold mkAlong; split_ifs <;> simp [hv.mk_len]

theorem Valid.seg_ne_nil (hv : dp.Valid) (c : Bool) (m : Fin (2 * dp.k + 1)) : dp.seg c m ≠ [] := by
  unfold seg
  split_ifs
  · exact hv.pc_ne _ _
  · intro h; have := hv.mkAlong_len c ⟨m.val / 2, by omega⟩; rw [h] at this; simp at this

theorem Valid.segs_ne_nil (hv : dp.Valid) (c : Bool) : ∀ u ∈ dp.segs c, u ≠ [] := by
  intro u hu
  obtain ⟨m, rfl⟩ := List.mem_ofFn.1 hu
  exact hv.seg_ne_nil c m

theorem Valid.segs_consec (hv : dp.Valid) (c : Bool) : Consec (dp.segs c) := by
  rw [Consec, List.isChain_iff_getElem]
  intro m hm
  rw [segs_getElem, segs_getElem]
  rw [segs_length] at hm
  exact hv.junc c m hm

theorem Valid.segs_interior (hv : dp.Valid) (c : Bool) :
    ∀ m (h : m < (dp.segs c).length), 0 < m → m + 1 < (dp.segs c).length →
      2 ≤ (dp.segs c)[m].length := by
  intro m h h0 h1
  rw [segs_getElem]
  rw [segs_length] at h1
  unfold seg
  split_ifs with he
  · simp only [Fin.val_mk] at he
    exact hv.pc_len c _ (by simp only [Fin.val_mk]; omega) (by simp only [Fin.val_mk]; omega)
  · exact hv.mkAlong_len c _

theorem Valid.join_ne_nil (hv : dp.Valid) (c : Bool) : dp.join c ≠ [] :=
  glue_ne_nil _ (by simp [segs]) (hv.segs_ne_nil c)

theorem Valid.mrk_mem_segs (_hv : dp.Valid) (i : Fin dp.k) : dp.mrk i ∈ dp.segs false := by
  rw [← seg_mark_P]
  exact List.mem_ofFn.2 ⟨_, rfl⟩

theorem Valid.mrk_nodup (hv : dp.Valid) (i : Fin dp.k) : (dp.mrk i).Nodup :=
  glue_mem_nodup _ (hv.segs_ne_nil false) (hv.segs_consec false) (hv.nodup false) _
    (hv.mrk_mem_segs i)

theorem Valid.mrk_disjoint (hv : dp.Valid) {i i' : Fin dp.k} (hii : i ≠ i') :
    ∀ v ∈ dp.mrk i, v ∉ dp.mrk i' := by
  have hpi := (dp.sk.π i).isLt
  have hpi' := (dp.sk.π i').isLt
  have hne : (dp.sk.π i).val ≠ (dp.sk.π i').val := fun h => hii (dp.sk.π.injective (Fin.ext h))
  have key := glue_disjoint (dp.segs false) (hv.segs_ne_nil false) (hv.segs_consec false)
    (hv.nodup false) (hv.segs_interior false)
  have e1 : (dp.segs false)[2 * (dp.sk.π i).val + 1]'(by rw [segs_length]; omega) = dp.mrk i := by
    rw [segs_getElem, seg_mark_P]
  have e2 : (dp.segs false)[2 * (dp.sk.π i').val + 1]'(by rw [segs_length]; omega) = dp.mrk i' := by
    rw [segs_getElem, seg_mark_P]
  intro v hv hv'
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := key (2 * (dp.sk.π i).val + 1) (2 * (dp.sk.π i').val + 1)
      (by rw [segs_length]; omega) (by rw [segs_length]; omega) (by omega) v
      (by rw [e1]; exact hv)
    rw [e2] at this; exact this hv'
  · have := key (2 * (dp.sk.π i').val + 1) (2 * (dp.sk.π i).val + 1)
      (by rw [segs_length]; omega) (by rw [segs_length]; omega) (by omega) v
      (by rw [e2]; exact hv')
    rw [e1] at this; exact this hv

theorem head?_ne_getLast? {l : List V} (hl : l.Nodup) (h2 : 2 ≤ l.length) : l.head? ≠ l.getLast? := by
  obtain ⟨a, b, t, rfl⟩ : ∃ a b t, l = a :: b :: t := by
    match l, h2 with
    | a :: b :: t, _ => exact ⟨a, b, t, rfl⟩
  simp only [List.head?_cons, List.getLast?_cons_cons, ne_eq]
  intro h
  have := List.mem_of_getLast? h.symm
  exact (List.nodup_cons.1 hl).1 this

/-- The `2k` physical ends of the marks are distinct vertices. -/
theorem Valid.markFrom_head_inj (hv : dp.Valid) {i i' : Fin dp.k} {e e' : Bool}
    (h : (dp.markFrom i e).head? = (dp.markFrom i' e').head?) : i = i' ∧ e = e' := by
  have hmem : ∀ i e, ∃ v, (dp.markFrom i e).head? = some v ∧ v ∈ dp.mrk i := by
    intro i e
    have hne : dp.mrk i ≠ [] := by intro h; have := hv.mk_len i; rw [h] at this; simp at this
    cases e
    · obtain ⟨v, hv'⟩ := Option.ne_none_iff_exists'.1 (by simpa using hne : (dp.mrk i).head? ≠ none)
      exact ⟨v, by simp [markFrom, hv'], List.mem_of_mem_head? hv'⟩
    · obtain ⟨v, hv'⟩ := Option.ne_none_iff_exists'.1
        (by simpa using hne : (dp.mrk i).getLast? ≠ none)
      exact ⟨v, by simp [markFrom, List.head?_reverse, hv'], List.mem_of_getLast? hv'⟩
  by_cases hii : i = i'
  · subst hii
    refine ⟨rfl, ?_⟩
    by_contra hee
    have hne := head?_ne_getLast? (hv.mrk_nodup i) (hv.mk_len i)
    cases e <;> cases e' <;> simp_all [markFrom, List.head?_reverse]
  · exfalso
    obtain ⟨v, hv1, hv2⟩ := hmem i e
    obtain ⟨v', hv1', hv2'⟩ := hmem i' e'
    rw [hv1, hv1', Option.some.injEq] at h
    subst h
    exact hv.mrk_disjoint hii v hv2 hv2'

end DPair

/-! ### Tokens of a valid decomposition -/

namespace DPair

variable {V : Type*} [DecidableEq V] {dp : DPair V}

theorem pieceAt_eq (c : Bool) (n : ℕ) (h : n < 2 * dp.k + 2) :
    dp.pieceAt (c, ⟨n, h⟩) = if n % 2 = 0 then dp.pc c ⟨n / 2, by omega⟩
      else (dp.pc c ⟨n / 2, by omega⟩).reverse := rfl

theorem pieceAt_pieceMate (p : Port dp.k) : dp.pieceAt (pieceMate p) = (dp.pieceAt p).reverse := by
  obtain ⟨c, n, hn⟩ := p
  simp only [pieceMate]
  rw [pieceAt_eq, pieceAt_eq]
  by_cases he : n % 2 = 0
  · have h1 : (n + 1) % 2 ≠ 0 := by omega
    have h2 : (n + 1) / 2 = n / 2 := by omega
    simp only [he, if_true, h1, if_false]
    congr 3
  · have h1 : (n - 1) % 2 = 0 := by omega
    have h2 : (n - 1) / 2 = n / 2 := by omega
    simp only [he, if_false, h1, if_true, List.reverse_reverse]
    congr 3

theorem Valid.pieceAt_ne_nil (hv : dp.Valid) (p : Port dp.k) : dp.pieceAt p ≠ [] := by
  obtain ⟨c, n, hn⟩ := p
  rw [pieceAt_eq]
  split_ifs
  · exact hv.pc_ne _ _
  · simpa using hv.pc_ne _ _

theorem pieceAt_length (p : Port dp.k) :
    (dp.pieceAt p).length = (dp.pc p.1 ⟨p.2.val / 2, by omega⟩).length := by
  obtain ⟨c, n, hn⟩ := p
  rw [pieceAt_eq]
  split_ifs <;> simp

theorem Valid.head_pieceAt_arm (hv : dp.Valid) (i : Fin dp.k) (e c : Bool) :
    (dp.pieceAt (dp.sk.armPort i e c)).head? = (dp.markFrom i e).head? := by
  have hpi := (dp.sk.π i).isLt
  have hi := i.isLt
  cases c
  · cases e
    · show (dp.pieceAt (false, ⟨2 * (dp.sk.π i).val + 1 + 0, _⟩)).head? = _
      rw [pieceAt_eq, if_neg (by omega), List.head?_reverse]
      have hj := hv.junc false (2 * (dp.sk.π i).val) (by omega)
      rw [seg_even, seg_mark_P] at hj
      simp only [markFrom, Bool.false_eq_true, if_false]
      rw [← hj]
      congr 3; omega
    · show (dp.pieceAt (false, ⟨2 * (dp.sk.π i).val + 1 + 1, _⟩)).head? = _
      rw [pieceAt_eq, if_pos (by omega)]
      have hj := hv.junc false (2 * (dp.sk.π i).val + 1) (by omega)
      rw [seg_mark_P] at hj
      have hs := dp.seg_even false ((dp.sk.π i).val + 1) (by omega)
      simp only [show 2 * ((dp.sk.π i).val + 1) = 2 * (dp.sk.π i).val + 1 + 1 by ring] at hs
      rw [hs] at hj
      simp only [markFrom, if_true, List.head?_reverse]
      rw [hj]
      congr 3; omega
  · cases hx : xor (dp.sk.opp i) e
    · have he : e = dp.sk.opp i := by cases e <;> cases h : dp.sk.opp i <;> simp_all
      subst he
      show (dp.pieceAt (true, ⟨2 * i.val + 1 + (xor (dp.sk.opp i) (dp.sk.opp i)).toNat, _⟩)).head? = _
      simp only [Bool.xor_self, Bool.toNat_false, add_zero]
      rw [pieceAt_eq, if_neg (by omega), List.head?_reverse]
      have hj := hv.junc true (2 * i.val) (by omega)
      rw [seg_even, seg_mark_Q] at hj
      rw [← hj]
      congr 3; omega
    · have he : e = !dp.sk.opp i := by cases e <;> cases h : dp.sk.opp i <;> simp_all
      subst he
      show (dp.pieceAt (true, ⟨2 * i.val + 1 + (xor (dp.sk.opp i) (!dp.sk.opp i)).toNat, _⟩)).head? = _
      simp only [Bool.xor_not_self, Bool.toNat_true]
      rw [pieceAt_eq, if_pos (by omega)]
      have hj := hv.junc true (2 * i.val + 1) (by omega)
      rw [seg_mark_Q] at hj
      have hs := dp.seg_even true (i.val + 1) (by omega)
      simp only [show 2 * (i.val + 1) = 2 * i.val + 1 + 1 by ring] at hs
      rw [hs] at hj
      rw [markFrom_not, List.head?_reverse, hj]
      congr 3; omega

theorem connAt_arm (i : Fin dp.k) (e c : Bool) :
    dp.connAt (dp.sk.armPort i e c) = .mark (dp.markFrom i e) := by
  simp only [connAt, Skel.portArm_armPort, markFrom]

theorem connAt_mark {q : Port dp.k} {m : List V} (h : dp.connAt q = .mark m) :
    ∃ i e c, q = dp.sk.armPort i e c ∧ m = dp.markFrom i e := by
  cases hq : dp.sk.portArm q with
  | none =>
    simp only [connAt, hq] at h
    split_ifs at h
  | some a =>
    obtain ⟨i, e, c⟩ := a
    refine ⟨i, e, c, (dp.sk.armPort_of_portArm hq).symm, ?_⟩
    simp only [connAt, hq, Conn.mark.injEq] at h
    rw [← h]; rfl

theorem connAt_l2t : dp.connAt (true, ⟨2 * dp.k + 1, by omega⟩) = .link2 true := by
  have h := (dp.sk.portArm_eq_none_iff (true, ⟨2 * dp.k + 1, by omega⟩)).2 (Or.inr rfl)
  simp [connAt, h]

theorem connAt_l2h : dp.connAt (false, 0) = .link2 false := by
  have h := (dp.sk.portArm_eq_none_iff ((false, 0) : Port dp.k)).2 (Or.inl (by simp))
  simp only [connAt, h]
  simp [Prod.ext_iff]

theorem connAt_l1t : dp.connAt (false, ⟨2 * dp.k + 1, by omega⟩) = .link1 := by
  have h := (dp.sk.portArm_eq_none_iff (false, ⟨2 * dp.k + 1, by omega⟩)).2 (Or.inr rfl)
  simp [connAt, h]

theorem tokens_length (S : Finset (Fin dp.k)) : (dp.tokens S).length = 2 * dp.k + 2 :=
  List.length_ofFn

theorem tokens_getElem (S : Finset (Fin dp.k)) (s : ℕ) (h : s < (dp.tokens S).length) :
    (dp.tokens S)[s] = (dp.pieceAt (dp.sk.trace (switchT S) s),
      dp.connAt (pieceMate (dp.sk.trace (switchT S) s))) := by
  simp only [tokens, List.getElem_ofFn]

end DPair

namespace DPair

variable {V : Type*} [DecidableEq V] {dp : DPair V}

/-- The edges of the marks (the "doubled" edges). -/
def markEdge (dp : DPair V) (e : Sym2 V) : Prop := ∃ i, e ∈ edgesL (dp.mrk i)

theorem mem_edgesL_markFrom (i : Fin dp.k) (b : Bool) (e : Sym2 V) :
    e ∈ edgesL (dp.markFrom i b) ↔ e ∈ edgesL (dp.mrk i) := by
  cases b <;> simp [markFrom, edgesL_reverse]

theorem mem_edgesL_join_of_seg (hv : dp.Valid) (c : Bool) (m : Fin (2 * dp.k + 1)) (e : Sym2 V)
    (he : e ∈ edgesL (dp.seg c m)) : e ∈ edgesL (dp.join c) := by
  rw [join, edgesL_glue _ (hv.segs_ne_nil c) (hv.segs_consec c), List.mem_flatten]
  exact ⟨_, List.mem_map.2 ⟨dp.seg c m, List.mem_ofFn.2 ⟨m, rfl⟩, rfl⟩, he⟩

theorem Valid.mrk_edges_join (hv : dp.Valid) (c : Bool) (i : Fin dp.k) (e : Sym2 V)
    (he : e ∈ edgesL (dp.mrk i)) : e ∈ edgesL (dp.join c) := by
  cases c
  · apply mem_edgesL_join_of_seg hv false _ e
    rw [seg_mark_P]; exact he
  · apply mem_edgesL_join_of_seg hv true _ e
    rw [seg_mark_Q, mem_edgesL_markFrom]; exact he

theorem mem_edgesL_pieceAt (p : Port dp.k) (e : Sym2 V) :
    e ∈ edgesL (dp.pieceAt p) ↔ e ∈ edgesL (dp.pc p.1 ⟨p.2.val / 2, by omega⟩) := by
  obtain ⟨c, n, hn⟩ := p
  rw [pieceAt_eq]
  split_ifs <;> simp [edgesL_reverse]

theorem Valid.pieceAt_len_of_arms (hv : dp.Valid) (p : Port dp.k) (h1 : dp.sk.portArm p ≠ none)
    (h2 : dp.sk.portArm (pieceMate p) ≠ none) : 2 ≤ (dp.pieceAt p).length := by
  obtain ⟨c, n, hn⟩ := p
  rw [Ne, Skel.portArm_eq_none_iff] at h1 h2
  simp only [pieceMate] at h1 h2
  rw [pieceAt_length]
  apply hv.pc_len
  · simp only; split_ifs at h2 <;> omega
  · simp only; split_ifs at h2 <;> omega

variable (S : Finset (Fin dp.k))

theorem Valid.tokens_tokOK (hv : dp.Valid) (h1 : dp.sk.numCircuits (switchT S) = 1) :
    TokOK dp.markEdge (dp.tokens S) where
  piece_ne s h := by rw [tokens_getElem]; exact hv.pieceAt_ne_nil _
  piece_notD s h := by
    rw [tokens_getElem]
    intro e he ⟨i, hi⟩
    rw [mem_edgesL_pieceAt] at he
    exact hv.maximal _ _ e he (hv.mrk_edges_join _ i e hi)
  mark_len s h m hm := by
    rw [tokens_getElem] at hm
    obtain ⟨i, e, c, -, rfl⟩ := connAt_mark hm
    have := hv.mk_len i
    cases e <;> simpa [markFrom] using this
  mark_D s h m hm := by
    rw [tokens_getElem] at hm
    obtain ⟨i, e, c, -, rfl⟩ := connAt_mark hm
    intro x hx
    exact ⟨i, (mem_edgesL_markFrom i e x).1 hx⟩
  junc1 s h m hm := by
    rw [tokens_getElem] at hm ⊢
    obtain ⟨i, e, c, hq, rfl⟩ := connAt_mark hm
    rw [← List.head?_reverse, ← pieceAt_pieceMate, hq, hv.head_pieceAt_arm]
  junc2 s h m hm := by
    rw [tokens_getElem] at hm ⊢
    obtain ⟨i, e, c, hq, rfl⟩ := connAt_mark hm
    rw [dp.sk.trace_succ_arm _ hq, hv.head_pieceAt_arm]
    have he : ((switchT S i).partner e c).1 = !e := by
      simp only [switchT]; split_ifs <;> rfl
    rw [he, markFrom_not, List.head?_reverse]
  interior s h m m' hm hm' := by
    rw [tokens_getElem] at hm hm' ⊢
    obtain ⟨i, e, c, hq, rfl⟩ := connAt_mark hm
    obtain ⟨i', e', c', hq', rfl⟩ := connAt_mark hm'
    apply hv.pieceAt_len_of_arms
    · rw [dp.sk.trace_succ_arm _ hq, Skel.portArm_armPort]; simp
    · rw [hq', Skel.portArm_armPort]; simp
  last h m := by
    have hl : (dp.tokens S).length - 1 = 2 * dp.k + 1 := by rw [tokens_length]; omega
    simp only [hl]
    rw [tokens_getElem]
    simp only
    rw [dp.sk.pieceMate_trace_last _ h1, connAt_l1t]
    simp

theorem tokens_conn_mark (h1 : dp.sk.numCircuits (switchT S) = 1) {s₂ : ℕ}
    (huniq : ∀ s < 2 * dp.k + 2, (pieceMate (dp.sk.trace (switchT S) s) =
      (true, ⟨2 * dp.k + 1, by omega⟩) ∨ pieceMate (dp.sk.trace (switchT S) s) = (false, 0)) →
      s = s₂)
    (s : ℕ) (hs : s < 2 * dp.k + 1) (hs₂ : s ≠ s₂) :
    ∃ i e c, pieceMate (dp.sk.trace (switchT S) s) = dp.sk.armPort i e c := by
  set q := pieceMate (dp.sk.trace (switchT S) s) with hq_def
  cases hpa : dp.sk.portArm q with
  | some a =>
    obtain ⟨i, e, c⟩ := a
    exact ⟨i, e, c, (dp.sk.armPort_of_portArm hpa).symm⟩
  | none =>
    exfalso
    have hl := (dp.sk.portArm_eq_none_iff q).1 hpa
    obtain ⟨c, n, hn⟩ := q
    simp only at hl
    rcases hl with hl | hl <;> cases c
    · exact hs₂ (huniq s (by omega) (Or.inr (by rw [← hq_def]; simp [hl])))
    · exact dp.sk.pieceMate_trace_ne_start (switchT S) s (by rw [← hq_def]; simp [hl])
    · exact dp.sk.pieceMate_trace_ne_end (switchT S) h1 hs (by rw [← hq_def]; simp [hl])
    · exact hs₂ (huniq s (by omega) (Or.inl (by rw [← hq_def]; simp [hl])))

theorem tokens_twoBlocks (h1 : dp.sk.numCircuits (switchT S) = 1) :
    TwoBlocks (dp.tokens S) := by
  obtain ⟨s₂, hs₂, hq, huniq⟩ := dp.sk.exists_link2 (switchT S) h1
  have hlen : (dp.tokens S).length = 2 * dp.k + 2 := tokens_length S
  have hmark : ∀ s (h : s < (dp.tokens S).length), s ≠ s₂ → s < 2 * dp.k + 1 →
      ∃ m, ((dp.tokens S)[s]).2 = .mark m := by
    intro s h hs hs'
    obtain ⟨i, e, c, hic⟩ := tokens_conn_mark S h1 huniq s hs' hs
    rw [tokens_getElem]
    exact ⟨_, by simp only; rw [hic, connAt_arm]⟩
  have hl2 : ∃ b, ((dp.tokens S)[s₂]'(by omega)).2 = .link2 b := by
    rw [tokens_getElem]
    rcases hq with h | h
    · exact ⟨true, by simp only; rw [h, connAt_l2t]⟩
    · exact ⟨false, by simp only; rw [h, connAt_l2h]⟩
  obtain ⟨b, hb⟩ := hl2
  have hsp1 := splitAtLink_at (T := dp.tokens S) (j := s₂) (by omega)
    (fun s h => hmark s (by omega) (by omega) (by omega)) (by rw [hb]; simp)
  have hR : (dp.tokens S).drop (s₂ + 1) ≠ [] := by
    intro h; have := congrArg List.length h; simp [hlen] at this; omega
  have hRlen : ((dp.tokens S).drop (s₂ + 1)).length = 2 * dp.k + 1 - s₂ := by
    simp [hlen]
  have hlast : (((dp.tokens S).drop (s₂ + 1))[2 * dp.k - s₂]'(by omega)).2 = .link1 := by
    rw [List.getElem_drop, tokens_getElem]
    simp only
    rw [show s₂ + 1 + (2 * dp.k - s₂) = 2 * dp.k + 1 by omega, dp.sk.pieceMate_trace_last _ h1,
      connAt_l1t]
  have hsp2 := splitAtLink_at (T := (dp.tokens S).drop (s₂ + 1)) (j := 2 * dp.k - s₂) (by omega)
    (fun s h => by
      rw [List.getElem_drop]
      exact hmark _ (by omega) (by omega) (by omega))
    (by rw [hlast]; simp)
  refine ⟨⟨b, by rw [hsp1.1, hb]⟩, by rw [hsp1.2]; exact hR, ?_, ?_⟩
  · rw [hsp1.2, hsp2.1, hlast]
  · rw [hsp1.2, hsp2.2]
    apply List.drop_of_length_le
    omega

/-- Edges of a connector. -/
def cE : Conn V → List (Sym2 V)
  | .mark m => edgesL m
  | _ => []

theorem tokEdges_eq (t : List V × Conn V) : tokEdges t = edgesL t.1 ++ cE t.2 := by
  obtain ⟨w, c⟩ := t
  cases c <;> rfl

theorem count_edgesL_reverse (x : Sym2 V) (l : List V) :
    (edgesL l.reverse).count x = (edgesL l).count x := by
  rw [edgesL_reverse, List.count_reverse]

theorem count_tokens (x : Sym2 V) :
    (((dp.tokens S).map tokEdges).flatten).count x =
      ∑ s : Fin (2 * dp.k + 2), ((edgesL (dp.pieceAt (dp.sk.trace (switchT S) s))).count x +
        (cE (dp.connAt (pieceMate (dp.sk.trace (switchT S) s)))).count x) := by
  rw [List.count_flatten, tokens, List.map_ofFn, List.map_ofFn, List.sum_ofFn]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  simp only [Function.comp_apply, tokEdges_eq, List.count_append]

theorem sum_pieces (h1 : dp.sk.numCircuits (switchT S) = 1) (x : Sym2 V) :
    ∑ s : Fin (2 * dp.k + 2), (edgesL (dp.pieceAt (dp.sk.trace (switchT S) s))).count x =
      ∑ c : Bool, ∑ j : Fin (dp.k + 1), (edgesL (dp.pc c j)).count x := by
  set g : Port dp.k → ℕ := fun p => (edgesL (dp.pieceAt p)).count x with hg
  have hgm : ∀ p, g (pieceMate p) = g p := fun p => by
    simp only [hg, pieceAt_pieceMate, count_edgesL_reverse]
  have h2 := dp.sk.sum_ports (switchT S) h1 g
  simp only [hgm] at h2
  have hports : ∑ p, g p = ∑ c : Bool, ∑ j : Fin (dp.k + 1), 2 * (edgesL (dp.pc c j)).count x := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    let F : ℕ → ℕ := fun j => if h : j < dp.k + 1 then (edgesL (dp.pc c ⟨j, h⟩)).count x else 0
    have e1 : ∑ n : Fin (2 * dp.k + 2), g (c, n) = ∑ n ∈ Finset.range (2 * (dp.k + 1)), F (n / 2) := by
      rw [show 2 * (dp.k + 1) = 2 * dp.k + 2 by ring, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      simp only [hg, F, dif_pos (show n.val / 2 < dp.k + 1 by omega)]
      obtain ⟨n, hn⟩ := n
      rw [pieceAt_eq]
      split_ifs <;> simp [count_edgesL_reverse]
    have e2 : ∑ j : Fin (dp.k + 1), 2 * (edgesL (dp.pc c j)).count x =
        ∑ j ∈ Finset.range (dp.k + 1), 2 * F j := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [F, dif_pos j.isLt, Fin.eta]
    rw [e1, e2, sum_range_half]
  rw [hports] at h2
  have : ∑ s : Fin (2 * dp.k + 2), (g (dp.sk.trace (switchT S) s) + g (dp.sk.trace (switchT S) s)) =
      2 * ∑ s : Fin (2 * dp.k + 2), g (dp.sk.trace (switchT S) s) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun s _ => by ring)
  rw [this] at h2
  have h3 : ∑ c : Bool, ∑ j : Fin (dp.k + 1), 2 * (edgesL (dp.pc c j)).count x =
      2 * ∑ c : Bool, ∑ j : Fin (dp.k + 1), (edgesL (dp.pc c j)).count x := by
    rw [Finset.mul_sum]; simp only [Finset.mul_sum]
  rw [h3] at h2
  simp only [hg] at h2
  omega

theorem cE_connAt_pair (x : Sym2 V) (p : Port dp.k) :
    (cE (dp.connAt (dp.sk.pair (switchT S) p))).count x = (cE (dp.connAt p)).count x := by
  rcases dp.sk.port_cases p with ⟨i, e, c, rfl⟩ | hl
  · rw [Skel.pair_armPort, connAt_arm, connAt_arm]
    have he : ((switchT S i).partner e c).1 = !e := by simp only [switchT]; split_ifs <;> rfl
    simp only [cE, he, markFrom_not, count_edgesL_reverse]
  · rw [dp.sk.pair_of_none _ ((dp.sk.portArm_eq_none_iff p).2 hl)]
    have hl' : (linkMate p).2.val = 0 ∨ (linkMate p).2.val = 2 * dp.k + 1 := by
      simp only [linkMate]; split_ifs <;> simp
    have hnone := (dp.sk.portArm_eq_none_iff p).2 hl
    have hnone' := (dp.sk.portArm_eq_none_iff _).2 hl'
    simp only [connAt, hnone, hnone']
    split_ifs <;> simp [cE]

theorem sum_marks (h1 : dp.sk.numCircuits (switchT S) = 1) (x : Sym2 V) :
    ∑ s : Fin (2 * dp.k + 2), (cE (dp.connAt (pieceMate (dp.sk.trace (switchT S) s)))).count x =
      ∑ i : Fin dp.k, 2 * (edgesL (dp.mrk i)).count x := by
  set h : Port dp.k → ℕ := fun p => (cE (dp.connAt p)).count x with hh
  show ∑ s : Fin (2 * dp.k + 2), h (pieceMate (dp.sk.trace (switchT S) s)) = _
  -- the sum over exits equals the sum over entries
  have hshift : ∑ s : Fin (2 * dp.k + 2), h (pieceMate (dp.sk.trace (switchT S) s)) =
      ∑ s : Fin (2 * dp.k + 2), h (dp.sk.trace (switchT S) s) := by
    have e1 : ∀ s : Fin (2 * dp.k + 2), h (pieceMate (dp.sk.trace (switchT S) s)) =
        h (dp.sk.trace (switchT S) (finRotate (2 * dp.k + 2) s)) := by
      intro s
      have hr : (finRotate (2 * dp.k + 2) s).val = (s.val + 1) % (2 * dp.k + 2) :=
        finRotate_val' _ s
      rw [hr, ← dp.sk.trace_mod _ h1, Skel.trace_succ]
      simp only [hh]
      rw [cE_connAt_pair]
    rw [Finset.sum_congr rfl (fun s _ => e1 s)]
    exact Equiv.sum_comp (finRotate (2 * dp.k + 2)) (fun s => h (dp.sk.trace (switchT S) s))
  have h2 := dp.sk.sum_ports (switchT S) h1 h
  have hports : ∑ p, h p = ∑ i : Fin dp.k, 4 * (edgesL (dp.mrk i)).count x := by
    let f : Fin dp.k × Bool × Bool → Port dp.k := fun y => dp.sk.armPort y.1 y.2.1 y.2.2
    have hf : Function.Injective f := by
      intro y y' hyy
      have := congrArg dp.sk.portArm hyy
      simp only [f, Skel.portArm_armPort, Option.some.injEq] at this
      exact this
    have hsub : ∑ p, h p = ∑ p ∈ Finset.univ.image f, h p := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro p _ hp
      cases hpa : dp.sk.portArm p with
      | some y =>
        exfalso; apply hp
        exact Finset.mem_image.2 ⟨y, Finset.mem_univ _, dp.sk.armPort_of_portArm hpa⟩
      | none =>
        simp only [hh, connAt, hpa]
        split_ifs <;> simp [cE]
    rw [hsub, Finset.sum_image (fun y _ y' _ h => hf h)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Fintype.sum_prod_type]
    simp only [hh, f, connAt_arm, cE, Fintype.sum_bool, markFrom, if_true, Bool.false_eq_true,
      if_false, count_edgesL_reverse]
    ring
  rw [Finset.sum_add_distrib, hshift, hports] at h2
  have h4 : ∑ i : Fin dp.k, 4 * (edgesL (dp.mrk i)).count x =
      2 * ∑ i : Fin dp.k, 2 * (edgesL (dp.mrk i)).count x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [h4] at h2
  omega

variable {S} in
theorem count_join (hv : dp.Valid) (c : Bool) (x : Sym2 V) :
    (edgesL (dp.join c)).count x = ∑ j : Fin (dp.k + 1), (edgesL (dp.pc c j)).count x +
      ∑ i : Fin dp.k, (edgesL (dp.mrk i)).count x := by
  rw [join, edgesL_glue _ (hv.segs_ne_nil c) (hv.segs_consec c), List.count_flatten, segs,
    List.map_ofFn, List.map_ofFn, List.sum_ofFn]
  let F : ℕ → ℕ := fun m => if h : m < 2 * dp.k + 1 then (edgesL (dp.seg c ⟨m, h⟩)).count x else 0
  have e1 : ∑ m : Fin (2 * dp.k + 1), (List.count x ∘ edgesL ∘ dp.seg c) m =
      ∑ m ∈ Finset.range (2 * dp.k + 1), F m := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    simp only [F, Function.comp_apply, dif_pos m.isLt, Fin.eta]
  rw [e1, sum_range_odd_split]
  congr 1
  · rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [F, dif_pos (show 2 * j.val < 2 * dp.k + 1 by omega), seg_even, Fin.eta]
  · rw [← Fin.sum_univ_eq_sum_range (fun j => F (2 * j + 1))]
    have e2 : ∀ j : Fin dp.k, F (2 * j.val + 1) = (edgesL (dp.mkAlong c j)).count x := by
      intro j
      simp only [F, dif_pos (show 2 * j.val + 1 < 2 * dp.k + 1 by omega), seg_odd, Fin.eta]
    rw [Finset.sum_congr rfl (fun j _ => e2 j)]
    cases c
    · simp only [mkAlong_P]
      exact Equiv.sum_comp dp.sk.π.symm (fun i => (edgesL (dp.mrk i)).count x)
    · simp only [mkAlong_Q, markFrom]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      split_ifs <;> simp [count_edgesL_reverse]

theorem count_output (hv : dp.Valid) (h1 : dp.sk.numCircuits (switchT S) = 1) (x : Sym2 V) :
    (edgesL (dp.Φ S).1 ++ edgesL (dp.Φ S).2.1).count x =
      (edgesL (dp.join false)).count x + (edgesL (dp.join true)).count x := by
  have hT : dp.tokens S ≠ [] := by
    intro h; have := tokens_length (dp := dp) S; rw [h] at this; simp at this
  rw [Φ, outOf_edges (hv.tokens_tokOK S h1) hT (tokens_twoBlocks S h1), count_tokens,
    Finset.sum_add_distrib, sum_pieces S h1, sum_marks S h1, count_join hv, count_join hv,
    Fintype.sum_bool]
  have : ∑ i : Fin dp.k, 2 * (edgesL (dp.mrk i)).count x =
      ∑ i : Fin dp.k, (edgesL (dp.mrk i)).count x + ∑ i : Fin dp.k, (edgesL (dp.mrk i)).count x := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [this]; ring

theorem count_join_le_one (hv : dp.Valid) (c : Bool) (x : Sym2 V) :
    (edgesL (dp.join c)).count x ≤ 1 :=
  List.nodup_iff_count_le_one.1 (edgesL_nodup (hv.nodup c)) x

theorem Valid.mem_join_false_true (hv : dp.Valid) (x : Sym2 V) (hP : x ∈ edgesL (dp.join false))
    (hQ : x ∈ edgesL (dp.join true)) : dp.markEdge x := by
  rw [join, edgesL_glue _ (hv.segs_ne_nil false) (hv.segs_consec false), List.mem_flatten] at hP
  obtain ⟨l, hl, hx⟩ := hP
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hl
  obtain ⟨m, rfl⟩ := List.mem_ofFn.1 hu
  unfold seg at hx
  split_ifs at hx with hm
  · exact absurd hQ (hv.maximal false _ x hx)
  · rw [mkAlong_P] at hx
    exact ⟨_, hx⟩

/-- **Doubled edges of the output are exactly the mark edges.** -/
theorem doubled_iff (hv : dp.Valid) (h1 : dp.sk.numCircuits (switchT S) = 1) (x : Sym2 V) :
    2 ≤ (edgesL (dp.Φ S).1 ++ edgesL (dp.Φ S).2.1).count x ↔ dp.markEdge x := by
  rw [count_output S hv h1]
  have hP := count_join_le_one hv false x
  have hQ := count_join_le_one hv true x
  constructor
  · intro h
    apply hv.mem_join_false_true x
    · exact List.count_pos_iff.1 (by omega)
    · exact List.count_pos_iff.1 (by omega)
  · rintro ⟨i, hi⟩
    have h1' := List.count_pos_iff.2 (hv.mrk_edges_join false i x hi)
    have h2' := List.count_pos_iff.2 (hv.mrk_edges_join true i x hi)
    omega

/-- The port at the end `a` of step `s` (`false`: where the piece is entered). -/
def stepPort (s : ℕ) (a : Bool) : Port dp.k :=
  if a then pieceMate (dp.sk.trace (switchT S) s) else dp.sk.trace (switchT S) s

theorem stepPort_fst (s : ℕ) (a : Bool) :
    (dp.stepPort S s a).1 = (dp.sk.trace (switchT S) s).1 := by
  cases a <;> simp [stepPort, pieceMate]

theorem tokens_getElem? (s : ℕ) (h : s < 2 * dp.k + 2) :
    (dp.tokens S)[s]? = some (dp.pieceAt (dp.sk.trace (switchT S) s),
      dp.connAt (pieceMate (dp.sk.trace (switchT S) s))) := by
  rw [List.getElem?_eq_getElem (by rw [tokens_length]; exact h), tokens_getElem]

theorem switchT_partner_fst (i : Fin dp.k) (e c : Bool) :
    ((switchT S i).partner e c).1 = !e := by
  simp only [switchT]; split_ifs <;> rfl

theorem trace_ne_arm_zero (i : Fin dp.k) (e c : Bool) :
    dp.sk.trace (switchT S) 0 ≠ dp.sk.armPort i e c := by
  intro h
  have := congrArg dp.sk.portArm h
  rw [Skel.portArm_armPort, Skel.trace_zero,
    (dp.sk.portArm_eq_none_iff _).2 (Or.inl (by simp))] at this
  simp at this

theorem jv_some (hv : dp.Valid) {s : ℕ} (hs : s < 2 * dp.k + 2) {a : Bool} {v : V}
    (h : jv (dp.tokens S) s a = some v) :
    ∃ i e c, dp.stepPort S s a = dp.sk.armPort i e c ∧ (dp.markFrom i e).head? = some v := by
  cases a
  · simp only [jv] at h
    split_ifs at h with hs0
    rw [tokens_getElem? S (s - 1) (by omega)] at h
    simp only [Option.bind_some] at h
    cases hc : dp.connAt (pieceMate (dp.sk.trace (switchT S) (s - 1))) with
    | mark m =>
      rw [hc] at h
      simp only [markLast] at h
      obtain ⟨i, e, c, hq, rfl⟩ := connAt_mark hc
      refine ⟨i, !e, ((switchT S i).partner e c).2, ?_, by rw [markFrom_not, List.head?_reverse, h]⟩
      have := dp.sk.trace_succ_arm (switchT S) hq
      rw [Nat.sub_add_cancel (by omega), switchT_partner_fst] at this
      simp only [stepPort, Bool.false_eq_true, if_false]
      exact this
    | link2 b => rw [hc] at h; simp [markLast] at h
    | link1 => rw [hc] at h; simp [markLast] at h
  · simp only [jv] at h
    rw [tokens_getElem? S s hs] at h
    simp only [Option.bind_some] at h
    cases hc : dp.connAt (pieceMate (dp.sk.trace (switchT S) s)) with
    | mark m =>
      rw [hc] at h
      simp only [markHead] at h
      obtain ⟨i, e, c, hq, rfl⟩ := connAt_mark hc
      exact ⟨i, e, c, by simp only [stepPort, if_true]; exact hq, h⟩
    | link2 b => rw [hc] at h; simp [markHead] at h
    | link1 => rw [hc] at h; simp [markHead] at h

theorem jv_arm (hv : dp.Valid) {s : ℕ} (hs : s < 2 * dp.k + 2) {a : Bool} {i : Fin dp.k}
    {e c : Bool} (h : dp.stepPort S s a = dp.sk.armPort i e c) :
    jv (dp.tokens S) s a = (dp.markFrom i e).head? := by
  cases a
  · simp only [stepPort, Bool.false_eq_true, if_false] at h
    have hs0 : s ≠ 0 := by rintro rfl; exact trace_ne_arm_zero S i e c h
    simp only [jv, hs0, if_false]
    rw [tokens_getElem? S (s - 1) (by omega)]
    simp only [Option.bind_some]
    have hq : pieceMate (dp.sk.trace (switchT S) (s - 1)) =
        dp.sk.pair (switchT S) (dp.sk.armPort i e c) := by
      rw [← h, ← Nat.sub_add_cancel (show 1 ≤ s by omega), Skel.trace_succ, Nat.add_sub_cancel,
        Skel.pair_pair]
    rw [hq, Skel.pair_armPort, connAt_arm, switchT_partner_fst]
    simp only [markLast, markFrom_not, List.getLast?_reverse]
  · simp only [stepPort, if_true] at h
    simp only [jv]
    rw [tokens_getElem? S s hs]
    simp only [Option.bind_some, h, connAt_arm, markHead]

theorem markFrom_head_isSome (hv : dp.Valid) (i : Fin dp.k) (e : Bool) :
    ∃ v, (dp.markFrom i e).head? = some v := by
  have hne : dp.markFrom i e ≠ [] := by
    intro h; have := hv.mk_len i; cases e <;> simp_all [markFrom]
  exact Option.ne_none_iff_exists'.1 (by simpa using hne)

/-- A link port or its link mate is the end of some step. -/
theorem link_exit (h1 : dp.sk.numCircuits (switchT S) = 1) (p : Port dp.k)
    (hp : dp.sk.portArm p = none) :
    ∃ s < 2 * dp.k + 2, pieceMate (dp.sk.trace (switchT S) s) = p ∨
      pieceMate (dp.sk.trace (switchT S) s) = linkMate p := by
  obtain ⟨s, hs, h | h⟩ := dp.sk.trace_cover (switchT S) h1 p
  · rcases Nat.eq_zero_or_pos s with rfl | hs0
    · refine ⟨2 * dp.k + 1, by omega, Or.inr ?_⟩
      rw [dp.sk.pieceMate_trace_last _ h1, h, Skel.trace_zero]
      simp [linkMate]
    · refine ⟨s - 1, by omega, Or.inr ?_⟩
      have := dp.sk.trace_succ (switchT S) (s - 1)
      rw [Nat.sub_add_cancel (by omega), ← h] at this
      have := congrArg (dp.sk.pair (switchT S)) this
      rw [Skel.pair_pair, dp.sk.pair_of_none _ hp] at this
      exact this.symm
  · exact ⟨s, hs, Or.inl h.symm⟩

theorem linkAdj_of_exit (h1 : dp.sk.numCircuits (switchT S) = 1) {s : ℕ} (hs : s < 2 * dp.k + 2)
    (hp : dp.sk.portArm (pieceMate (dp.sk.trace (switchT S) s)) = none) :
    linkAdj (dp.tokens S) s ((s + 1) % (2 * dp.k + 2)) ∧
      linkMate (pieceMate (dp.sk.trace (switchT S) s)) =
        dp.sk.trace (switchT S) ((s + 1) % (2 * dp.k + 2)) := by
  have hsucc : dp.sk.trace (switchT S) ((s + 1) % (2 * dp.k + 2)) =
      linkMate (pieceMate (dp.sk.trace (switchT S) s)) := by
    rw [← dp.sk.trace_mod _ h1, Skel.trace_succ, dp.sk.pair_of_none _ hp]
  refine ⟨?_, hsucc.symm⟩
  have hl := (dp.sk.portArm_eq_none_iff _).1 hp
  simp only [linkAdj, tokens_getElem? S s hs, Option.map_some]
  by_cases hlast : s = 2 * dp.k + 1
  · subst hlast
    right
    rw [dp.sk.pieceMate_trace_last _ h1, connAt_l1t]
    simp
  · left
    have hs' : s < 2 * dp.k + 1 := by omega
    refine ⟨?_, Nat.mod_eq_of_lt (by omega)⟩
    set q := pieceMate (dp.sk.trace (switchT S) s) with hq
    obtain ⟨c, n, hn⟩ := q
    simp only at hl
    rcases hl with hl | hl <;> cases c
    · refine ⟨false, ?_⟩
      have : (false, (⟨n, hn⟩ : Fin (2 * dp.k + 2))) = (false, 0) := by simp [hl]
      rw [this, connAt_l2h]
    · exact absurd (by rw [← hq]; simp [hl]) (dp.sk.pieceMate_trace_ne_start (switchT S) s)
    · exact absurd (by rw [← hq]; simp [hl]) (dp.sk.pieceMate_trace_ne_end (switchT S) h1 hs')
    · refine ⟨true, ?_⟩
      have : (true, (⟨n, hn⟩ : Fin (2 * dp.k + 2))) = (true, ⟨2 * dp.k + 1, by omega⟩) := by
        simp [hl]
      rw [this, connAt_l2t]

theorem stepPort_inj (h1 : dp.sk.numCircuits (switchT S) = 1) {s s' : ℕ} {a b : Bool}
    (hs : s < 2 * dp.k + 2) (hs' : s' < 2 * dp.k + 2) (h : dp.stepPort S s a = dp.stepPort S s' b) :
    s = s' ∧ a = b := by
  have := (dp.sk.step_bijective (switchT S) h1).1
    (a₁ := (⟨s, hs⟩, a)) (a₂ := (⟨s', hs'⟩, b)) (by simpa [stepPort] using h)
  simp only [Prod.mk.injEq, Fin.mk.injEq] at this
  exact this

theorem stepPort_cover (h1 : dp.sk.numCircuits (switchT S) = 1) (p : Port dp.k) :
    ∃ s < 2 * dp.k + 2, ∃ a, dp.stepPort S s a = p := by
  obtain ⟨s, hs, h | h⟩ := dp.sk.trace_cover (switchT S) h1 p
  · exact ⟨s, hs, false, by simp [stepPort, h]⟩
  · exact ⟨s, hs, true, by simp [stepPort, h]⟩

theorem connAt_link (q : Port dp.k) (h : ∀ m, dp.connAt q ≠ .mark m) : dp.sk.portArm q = none := by
  cases hq : dp.sk.portArm q with
  | none => rfl
  | some y =>
    obtain ⟨i, e, c⟩ := y
    exfalso
    exact h _ (by rw [← dp.sk.armPort_of_portArm hq, connAt_arm])

theorem linkAdj_spec (h1 : dp.sk.numCircuits (switchT S) = 1) {s s' : ℕ}
    (hs : s < 2 * dp.k + 2) (hs' : s' < 2 * dp.k + 2) (h : linkAdj (dp.tokens S) s s') :
    dp.sk.portArm (pieceMate (dp.sk.trace (switchT S) s)) = none ∧
      s' = (s + 1) % (2 * dp.k + 2) := by
  simp only [linkAdj, tokens_getElem? S s hs, Option.map_some, Option.some.injEq] at h
  rcases h with ⟨⟨b, hb⟩, rfl⟩ | ⟨hb, rfl⟩
  · exact ⟨connAt_link _ (by rw [hb]; simp), (Nat.mod_eq_of_lt hs').symm⟩
  · refine ⟨connAt_link _ (by rw [hb]; simp), ?_⟩
    -- only the last step is closed by `L1`
    obtain ⟨s₂, hs₂, hq, huniq⟩ := dp.sk.exists_link2 (switchT S) h1
    by_contra hne
    have hlt : s < 2 * dp.k + 1 := by
      by_contra h'; apply hne; rw [show s = 2 * dp.k + 1 by omega]; simp
    by_cases hss : s = s₂
    · subst hss
      rcases hq with h | h
      · rw [h, connAt_l2t] at hb; simp at hb
      · rw [h, connAt_l2h] at hb; simp at hb
    · obtain ⟨i, e, c, hic⟩ := tokens_conn_mark S h1 huniq s hlt hss
      rw [hic, connAt_arm] at hb; simp at hb

theorem theta_rel_imp (hv : dp.Valid) (h1 : dp.sk.numCircuits (switchT S) = 1) {s s' : ℕ}
    (hs : s < 2 * dp.k + 2) (hs' : s' < 2 * dp.k + 2) (hne : s ≠ s')
    (h : (∃ v a b, jv (dp.tokens S) s a = some v ∧ jv (dp.tokens S) s' b = some v) ∨
      linkAdj (dp.tokens S) s s') :
    ∃ a b, dp.sk.pair (fun _ => .third) (dp.stepPort S s a) = dp.stepPort S s' b := by
  rcases h with ⟨v, a, b, ha, hb⟩ | hl
  · obtain ⟨i, e, c, hpa, hva⟩ := jv_some S hv hs ha
    obtain ⟨i', e', c', hpb, hvb⟩ := jv_some S hv hs' hb
    obtain ⟨rfl, rfl⟩ := hv.markFrom_head_inj (hva.trans hvb.symm)
    have hcc : c' = !c := by
      by_contra hcc
      have : c' = c := by cases c <;> cases c' <;> simp_all
      subst this
      exact hne (stepPort_inj S h1 hs hs' (hpa.trans hpb.symm)).1
    refine ⟨a, b, ?_⟩
    rw [hpa, hpb, Skel.pair_armPort, hcc]; rfl
  · obtain ⟨hnone, rfl⟩ := linkAdj_spec S h1 hs hs' hl
    obtain ⟨-, hmate⟩ := linkAdj_of_exit S h1 hs hnone
    refine ⟨true, false, ?_⟩
    simp only [stepPort, if_true, Bool.false_eq_true, if_false]
    rw [dp.sk.pair_of_none _ hnone, hmate]

theorem theta_adj_iff (hv : dp.Valid) (h1 : dp.sk.numCircuits (switchT S) = 1)
    (s s' : Fin (dp.tokens S).length) :
    (theta (dp.tokens S)).Adj s s' ↔ s ≠ s' ∧
      ∃ a b, dp.sk.pair (fun _ => .third) (dp.stepPort S s a) = dp.stepPort S s' b := by
  have hlen := tokens_length (dp := dp) S
  have hs : s.val < 2 * dp.k + 2 := by have := s.isLt; omega
  have hs' : s'.val < 2 * dp.k + 2 := by have := s'.isLt; omega
  have hne_val : s ≠ s' → s.val ≠ s'.val := fun h h' => h (Fin.ext h')
  rw [theta, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, theta_rel_imp S hv h1 hs hs' (hne_val hne) h⟩
    · obtain ⟨a, b, hab⟩ := theta_rel_imp S hv h1 hs' hs (fun h => hne_val hne h.symm) h
      refine ⟨hne, b, a, ?_⟩
      rw [← hab, Skel.pair_pair]
  · rintro ⟨hne, a, b, hab⟩
    refine ⟨hne, ?_⟩
    rcases dp.sk.port_cases (dp.stepPort S s a) with ⟨i, e, c, hp⟩ | hl
    · left; left
      rw [hp, Skel.pair_armPort] at hab
      obtain ⟨v, hv'⟩ := markFrom_head_isSome hv i e
      refine ⟨v, a, b, ?_, ?_⟩
      · rw [jv_arm S hv hs hp, hv']
      · rw [jv_arm S hv hs' hab.symm]; simpa [PTrans.partner] using hv'
    · have hnone := (dp.sk.portArm_eq_none_iff _).2 hl
      rw [dp.sk.pair_of_none _ hnone] at hab
      obtain ⟨s₀, hs₀, h | h⟩ := link_exit S h1 _ hnone
      · -- the step `s` ends at the link
        obtain ⟨rfl, rfl⟩ := stepPort_inj S h1 hs₀ hs
          (show dp.stepPort S s₀ true = dp.stepPort S s a by simp only [stepPort, if_true]; exact h)
        obtain ⟨hl', hmate⟩ := linkAdj_of_exit S h1 hs₀ (by rw [h]; exact hnone)
        left; right
        have := stepPort_inj S h1 (s := s'.val) (s' := (s.val + 1) % (2 * dp.k + 2)) (a := b)
          (b := false) hs' (Nat.mod_lt _ (by omega))
          (by rw [← hab, ← h, hmate]; simp [stepPort])
        rw [this.1]; exact hl'
      · -- the step `s'` ends at the link
        rw [hab] at h
        obtain ⟨rfl, rfl⟩ := stepPort_inj S h1 hs₀ hs'
          (show dp.stepPort S s₀ true = dp.stepPort S s' b by simp only [stepPort, if_true]; exact h)
        have hnone' : dp.sk.portArm (pieceMate (dp.sk.trace (switchT S) s'.val)) = none := by
          rw [h, ← hab]
          exact (dp.sk.portArm_eq_none_iff _).2 (by simp only [linkMate]; split_ifs <;> simp)
        obtain ⟨hl', hmate⟩ := linkAdj_of_exit S h1 hs' hnone'
        right; right
        have := stepPort_inj S h1 (s := s.val) (s' := (s'.val + 1) % (2 * dp.k + 2)) (a := a)
          (b := false) hs (Nat.mod_lt _ (by omega))
          (by rw [← linkMate_linkMate _ hl, hab, ← h, hmate]; simp [stepPort])
        rw [this.1]; exact hl'

/-- The colouring of the output pieces by the path that contains them. -/
def chi (s : ℕ) : Bool := (dp.sk.trace (switchT S) s).1

theorem chi_proper (hv : dp.Valid) (h1 : dp.sk.numCircuits (switchT S) = 1)
    (s s' : Fin (dp.tokens S).length) (h : (theta (dp.tokens S)).Adj s s') :
    dp.chi S s.val ≠ dp.chi S s'.val := by
  obtain ⟨-, a, b, hab⟩ := (theta_adj_iff S hv h1 s s').1 h
  have hcol : ∀ p, (dp.sk.pair (fun _ => .third) p).1 = !p.1 := by
    intro p
    rcases dp.sk.port_cases p with ⟨i, e, c, rfl⟩ | hl
    · rw [Skel.pair_armPort]; cases c <;> rfl
    · rw [dp.sk.pair_of_none _ ((dp.sk.portArm_eq_none_iff _).2 hl)]; rfl
  have := congrArg Prod.fst hab
  rw [hcol, stepPort_fst, stepPort_fst] at this
  simp only [chi]
  rw [← this]
  cases (dp.sk.trace (switchT S) s.val).1 <;> simp

theorem chi_zero : dp.chi S 0 = true := by simp [chi, Skel.trace_zero]

/-- The step containing a port. -/
noncomputable def stepOf (h1 : dp.sk.numCircuits (switchT S) = 1) (p : Port dp.k) :
    Fin (2 * dp.k + 2) × Bool :=
  (Equiv.ofBijective _ (dp.sk.step_bijective (switchT S) h1)).symm p

theorem stepPort_stepOf (h1 : dp.sk.numCircuits (switchT S) = 1) (p : Port dp.k) :
    dp.stepPort S (dp.stepOf S h1 p).1 (dp.stepOf S h1 p).2 = p := by
  have := (Equiv.ofBijective _ (dp.sk.step_bijective (switchT S) h1)).apply_symm_apply p
  exact this

theorem stepOf_stepPort (h1 : dp.sk.numCircuits (switchT S) = 1) (s : Fin (2 * dp.k + 2))
    (a : Bool) : dp.stepOf S h1 (dp.stepPort S s a) = (s, a) := by
  have := (Equiv.ofBijective _ (dp.sk.step_bijective (switchT S) h1)).symm_apply_apply (s, a)
  exact this

theorem card_theta (hv : dp.Valid) (h1 : dp.sk.numCircuits (switchT S) = 1) :
    Nat.card (theta (dp.tokens S)).ConnectedComponent = 1 + dp.sk.a := by
  have hlen := tokens_length (dp := dp) S
  rw [← dp.sk.numCircuits_third]
  apply Nat.pow_right_injective (le_refl 2)
  simp only [Skel.numCircuits]
  rw [← natCard_constLabels, ← natCard_constLabels]
  let toT : Fin (2 * dp.k + 2) → Fin (dp.tokens S).length := fun s => ⟨s.val, by omega⟩
  have hpm : ∀ (f : Port dp.k → ZMod 2), f ∈ constLabels (dp.sk.portGraph (fun _ => .third)) →
      ∀ s a, f (dp.stepPort S s a) = f (dp.sk.trace (switchT S) s) := by
    intro f hf s a
    have := ((dp.sk.mem_portLabels_iff _ f).1 hf).1
    cases a
    · rfl
    · exact this _
  apply Nat.card_congr
  refine {
    toFun := fun h => ⟨fun p => h.1 (toT (dp.stepOf S h1 p).1), ?_⟩
    invFun := fun f => ⟨fun s => f.1 (dp.sk.trace (switchT S) s.val), ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · -- labels of `Θ` give labels of the third-pairing port graph
    rw [Skel.mem_portLabels_iff]
    constructor
    · intro p
      congr 2
      have e1 := stepPort_stepOf S h1 p
      have : dp.stepOf S h1 (pieceMate p) = ((dp.stepOf S h1 p).1, !(dp.stepOf S h1 p).2) := by
        rw [← stepOf_stepPort S h1]
        congr 1
        conv_lhs => rw [← e1]
        cases (dp.stepOf S h1 p).2 <;> simp [stepPort, pieceMate_pieceMate]
      rw [this]
    · intro p
      set x := dp.stepOf S h1 p with hx
      set y := dp.stepOf S h1 (dp.sk.pair (fun _ => .third) p) with hy
      by_cases hxy : x.1 = y.1
      · rw [hxy]
      · have hadj : (theta (dp.tokens S)).Adj (toT x.1) (toT y.1) := by
          rw [theta_adj_iff S hv h1]
          refine ⟨fun h => hxy (Fin.ext (by simpa [toT] using congrArg Fin.val h)), x.2, y.2, ?_⟩
          rw [show (toT x.1).val = x.1.val from rfl, show (toT y.1).val = y.1.val from rfl]
          rw [hx, hy, stepPort_stepOf, stepPort_stepOf]
        exact (h.2 _ _ hadj).symm
  · -- labels of the port graph give labels of `Θ`
    intro s s' hadj
    obtain ⟨-, a, b, hab⟩ := (theta_adj_iff S hv h1 s s').1 hadj
    have hf := (dp.sk.mem_portLabels_iff _ f.1).1 f.2
    have e1 := hpm f.1 f.2 s.val a
    have e2 := hpm f.1 f.2 s'.val b
    show f.1 (dp.sk.trace (switchT S) s.val) = f.1 (dp.sk.trace (switchT S) s'.val)
    rw [← e1, ← e2, ← hab, hf.2]
  · intro h
    ext s
    simp only
    have : dp.stepOf S h1 (dp.sk.trace (switchT S) s.val) = (⟨s.val, by omega⟩, false) := by
      rw [← stepOf_stepPort S h1]; rfl
    rw [this]
  · intro f
    ext p
    simp only
    have := hpm f.1 f.2 (dp.stepOf S h1 p).1.val (dp.stepOf S h1 p).2
    rw [stepPort_stepOf] at this
    exact this.symm

theorem Valid.head?_join (hv : dp.Valid) (c : Bool) : (dp.join c).head? = (dp.pc c 0).head? := by
  rw [join, segs, List.ofFn_succ, head?_glue_cons _ _ (hv.seg_ne_nil c 0)]
  have := dp.seg_even c 0 (by omega)
  simp only [Nat.mul_zero] at this
  rw [show (0 : Fin (2 * dp.k + 1)) = ⟨0, by omega⟩ from rfl, this]; rfl

theorem Valid.getLast?_join (hv : dp.Valid) (c : Bool) :
    (dp.join c).getLast? = (dp.pc c (Fin.last dp.k)).getLast? := by
  rw [join, getLast?_glue _ (by simp [segs]) (hv.segs_ne_nil c) (hv.segs_consec c)]
  rw [List.getLast_eq_getElem]
  simp only [segs_length, segs_getElem]
  have := dp.seg_even c dp.k (by omega)
  rw [show (⟨2 * dp.k + 1 - 1, by omega⟩ : Fin (2 * dp.k + 1)) = ⟨2 * dp.k, by omega⟩ from
    Fin.ext (by simp), this]
  rfl

theorem Valid.mem_edgesL_join (hv : dp.Valid) (h1 : dp.sk.numCircuits (switchT S) = 1)
    (c : Bool) (x : Sym2 V) :
    x ∈ edgesL (dp.join c) ↔ dp.markEdge x ∨ ∃ s < 2 * dp.k + 2, dp.chi S s = c ∧
      x ∈ edgesL (dp.pieceAt (dp.sk.trace (switchT S) s)) := by
  constructor
  · intro hx
    rw [join, edgesL_glue _ (hv.segs_ne_nil c) (hv.segs_consec c), List.mem_flatten] at hx
    obtain ⟨l, hl, hxl⟩ := hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hl
    obtain ⟨m, rfl⟩ := List.mem_ofFn.1 hu
    unfold seg at hxl
    split_ifs at hxl with hm
    · right
      obtain ⟨s, hs, a, ha⟩ := stepPort_cover S h1 (c, ⟨2 * (m.val / 2), by omega⟩)
      refine ⟨s, hs, ?_, ?_⟩
      · simp only [chi]; rw [← stepPort_fst S s a, ha]
      · rw [mem_edgesL_pieceAt]
        have hts : dp.sk.trace (switchT S) s = (c, ⟨2 * (m.val / 2), by omega⟩) ∨
            dp.sk.trace (switchT S) s = pieceMate (c, ⟨2 * (m.val / 2), by omega⟩) := by
          cases a
          · left; simpa [stepPort] using ha
          · right; rw [← ha]; simp [stepPort, pieceMate_pieceMate]
        rcases hts with h | h
        · rw [h]; simpa using hxl
        · rw [h]
          simp only [pieceMate, show 2 * (m.val / 2) % 2 = 0 by omega, if_true]
          have e : (2 * (m.val / 2) + 1) / 2 = m.val / 2 := by omega
          simpa [e] using hxl
    · left
      cases c
      · rw [mkAlong_P] at hxl; exact ⟨_, hxl⟩
      · rw [mkAlong_Q, mem_edgesL_markFrom] at hxl; exact ⟨_, hxl⟩
  · rintro (⟨i, hi⟩ | ⟨s, hs, hc, hx⟩)
    · exact hv.mrk_edges_join c i x hi
    · rw [mem_edgesL_pieceAt] at hx
      simp only [chi] at hc
      set p := dp.sk.trace (switchT S) s
      have := mem_edgesL_join_of_seg hv p.1 ⟨2 * (p.2.val / 2), by omega⟩ x
        (by rw [seg_even]; exact hx)
      rwa [hc] at this

theorem Valid.join_true_head? (hv : dp.Valid) :
    (dp.join true).head? = (dp.pieceAt (dp.sk.trace (switchT S) 0)).head? := by
  rw [hv.head?_join, Skel.trace_zero,
    show ((true, 0) : Port dp.k) = (true, ⟨0, by omega⟩) from rfl, pieceAt_eq]
  simp

theorem Valid.join_false_getLast? (hv : dp.Valid) (h1 : dp.sk.numCircuits (switchT S) = 1) :
    (dp.join false).getLast? = (dp.pieceAt (dp.sk.trace (switchT S) (2 * dp.k + 1))).getLast? := by
  have e : (dp.pieceAt (dp.sk.trace (switchT S) (2 * dp.k + 1))).getLast? =
      (dp.pieceAt (pieceMate (dp.sk.trace (switchT S) (2 * dp.k + 1)))).head? := by
    rw [pieceAt_pieceMate, List.head?_reverse]
  rw [hv.getLast?_join, e, dp.sk.pieceMate_trace_last _ h1, pieceAt_eq, if_neg (by omega),
    List.head?_reverse]
  congr 3
  ext; simp; omega

theorem armPort_fst (i : Fin dp.k) (e c : Bool) : (dp.sk.armPort i e c).1 = c := by
  cases c <;> rfl

theorem exists_exit_mark (h1 : dp.sk.numCircuits (switchT S) = 1) (i : Fin dp.k) :
    ∃ s < 2 * dp.k + 1, ∃ e c, pieceMate (dp.sk.trace (switchT S) s) = dp.sk.armPort i e c := by
  obtain ⟨s, hs, a, ha⟩ := stepPort_cover S h1 (dp.sk.armPort i false false)
  cases a
  · simp only [stepPort, Bool.false_eq_true, if_false] at ha
    have hs0 : s ≠ 0 := by rintro rfl; exact trace_ne_arm_zero S i false false ha
    refine ⟨s - 1, by omega, ((switchT S i).partner false false).1,
      ((switchT S i).partner false false).2, ?_⟩
    have h2 := dp.sk.trace_succ (switchT S) (s - 1)
    rw [Nat.sub_add_cancel (by omega), ha] at h2
    have h3 := congrArg (dp.sk.pair (switchT S)) h2
    rw [Skel.pair_pair, Skel.pair_armPort] at h3
    exact h3.symm
  · simp only [stepPort, if_true] at ha
    refine ⟨s, ?_, false, false, ha⟩
    by_contra h
    have : s = 2 * dp.k + 1 := by omega
    subst this
    have h2 := dp.sk.pieceMate_trace_last _ h1
    rw [ha] at h2
    have := congrArg dp.sk.portArm h2
    rw [Skel.portArm_armPort, (dp.sk.portArm_eq_none_iff _).2 (Or.inr rfl)] at this
    simp at this

/-- The switch set is recovered from the colouring. -/
theorem switch_eq (hv : dp.Valid) {S S' : Finset (Fin dp.k)}
    (h1 : dp.sk.numCircuits (switchT S) = 1) (h1' : dp.sk.numCircuits (switchT S') = 1)
    (hT : dp.tokens S = dp.tokens S') (hchi : ∀ s < 2 * dp.k + 2, dp.chi S s = dp.chi S' s) :
    S = S' := by
  ext i
  obtain ⟨s, hs, e, c, hq⟩ := exists_exit_mark S h1 i
  have hconn : dp.connAt (pieceMate (dp.sk.trace (switchT S') s)) = .mark (dp.markFrom i e) := by
    have := congrArg (fun T => (T[s]?).map Prod.snd) hT
    simp only [tokens_getElem? S s (by omega), tokens_getElem? S' s (by omega), Option.map_some,
      Option.some.injEq] at this
    rw [← this, hq, connAt_arm]
  obtain ⟨i', e', c', hq', hm⟩ := connAt_mark hconn
  obtain ⟨hii, hee⟩ := hv.markFrom_head_inj (congrArg List.head? hm.symm)
  rw [hii, hee] at hq'
  have hc : c = c' := by
    have := hchi s (by omega)
    simp only [chi] at this
    rw [← (show (pieceMate (dp.sk.trace (switchT S) s)).1 = (dp.sk.trace (switchT S) s).1 from rfl),
      ← (show (pieceMate (dp.sk.trace (switchT S') s)).1 = (dp.sk.trace (switchT S') s).1 from rfl),
      hq, hq', armPort_fst, armPort_fst] at this
    exact this
  subst hc
  have h2 := hchi (s + 1) (by omega)
  simp only [chi] at h2
  rw [dp.sk.trace_succ_arm _ hq, dp.sk.trace_succ_arm _ hq', armPort_fst, armPort_fst] at h2
  simp only [switchT] at h2
  by_cases hi : i ∈ S <;> by_cases hi' : i ∈ S' <;> simp_all [PTrans.partner]

theorem tokens_eq_of_Φ {dp' : DPair V} {S' : Finset (Fin dp'.k)} (hv : dp.Valid)
    (hv' : dp'.Valid) (h1 : dp.sk.numCircuits (switchT S) = 1)
    (h1' : dp'.sk.numCircuits (switchT S') = 1) (hΦ : dp.Φ S = dp'.Φ S') :
    dp.tokens S = dp'.tokens S' := by
  have hT : dp.tokens S ≠ [] := by
    intro h; have := tokens_length (dp := dp) S; rw [h] at this; simp at this
  have hT' : dp'.tokens S' ≠ [] := by
    intro h; have := tokens_length (dp := dp') S'; rw [h] at this; simp at this
  apply tokens_unique ((hv.tokens_tokOK S h1).congr (fun x => (doubled_iff S hv h1 x).symm))
    ((hv'.tokens_tokOK S' h1').congr (fun x => by rw [← doubled_iff S' hv' h1' x, hΦ]))
    hT hT' (tokens_twoBlocks S h1) (tokens_twoBlocks S' h1')
  exact hΦ

/-- Equal outputs and equal colourings give equal paths. -/
theorem join_eq_of_chi {dp' : DPair V} {S' : Finset (Fin dp'.k)} (hv : dp.Valid)
    (hv' : dp'.Valid) (h1 : dp.sk.numCircuits (switchT S) = 1)
    (h1' : dp'.sk.numCircuits (switchT S') = 1) (hΦ : dp.Φ S = dp'.Φ S')
    (hchi : ∀ s < 2 * dp.k + 2, dp.chi S s = dp'.chi S' s) (c : Bool) :
    dp.join c = dp'.join c := by
  have hT := tokens_eq_of_Φ S hv hv' h1 h1' hΦ
  have hk : dp.k = dp'.k := by
    have := congrArg List.length hT; rw [tokens_length, tokens_length] at this; omega
  have hpiece : ∀ s < 2 * dp.k + 2, dp.pieceAt (dp.sk.trace (switchT S) s) =
      dp'.pieceAt (dp'.sk.trace (switchT S') s) := by
    intro s hs
    have := congrArg (fun T => (T[s]?).map Prod.fst) hT
    simp only [tokens_getElem? S s hs, tokens_getElem? S' s (by omega), Option.map_some,
      Option.some.injEq] at this
    exact this
  have hmark : ∀ x, dp.markEdge x ↔ dp'.markEdge x := fun x => by
    rw [← doubled_iff S hv h1 x, ← doubled_iff S' hv' h1' x, hΦ]
  have hedges : ∀ c x, x ∈ edgesL (dp.join c) ↔ x ∈ edgesL (dp'.join c) := by
    intro c x
    rw [hv.mem_edgesL_join S h1, hv'.mem_edgesL_join S' h1', hmark]
    constructor
    · rintro (h | ⟨s, hs, hc, hx⟩)
      · exact Or.inl h
      · exact Or.inr ⟨s, by omega, (hchi s hs).symm.trans hc, by rw [← hpiece s hs]; exact hx⟩
    · rintro (h | ⟨s, hs, hc, hx⟩)
      · exact Or.inl h
      · exact Or.inr ⟨s, by omega, (hchi s (by omega)).trans hc, by rw [hpiece s (by omega)]; exact hx⟩
  cases c
  · -- `P`, through its end vertex
    have h := eq_of_edges (P := (dp.join false).reverse) (P' := (dp'.join false).reverse)
      (List.nodup_reverse.2 (hv.nodup false)) (List.nodup_reverse.2 (hv'.nodup false))
      (by rw [List.head?_reverse, List.head?_reverse, hv.join_false_getLast? S h1,
            hv'.join_false_getLast? S' h1', hpiece _ (by omega), hk])
      (fun x => by rw [edgesL_reverse, edgesL_reverse, List.mem_reverse, List.mem_reverse,
            hedges false x])
    exact List.reverse_injective h
  · exact eq_of_edges (hv.nodup true) (hv'.nodup true)
      (by rw [hv.join_true_head? S, hv'.join_true_head? S', hpiece 0 (by omega)]) (hedges true)

end DPair

/-! ### Existence of mark decompositions -/

section Existence

variable {V : Type*}

/-! ### Existence of run decompositions -/

theorem exists_runDec (D : Sym2 V → Prop) [DecidablePred D] : ∀ (L : List V), L ≠ [] →
    ∃ ws, RunDec D ws ∧ glue ws = L
  | [], h => absurd rfl h
  | [v], _ => ⟨[[v]], RunDec.single [v] (by simp) (by simp [edgesL_single]), glue_single _⟩
  | v :: h :: L', _ => by
    obtain ⟨ws', hr, hg⟩ := exists_runDec D (h :: L') (by simp)
    obtain ⟨w₀, rest, hws', hw₀, hh⟩ := hr.head?_glue
    subst hws'
    have hw₀h : w₀.head? = some h := by rw [← hh, hg]; rfl
    by_cases hD : D s(v, h)
    · -- the first edge is doubled
      by_cases hstub : w₀ = [h] ∧ ∃ m rest', rest = m :: rest'
      · obtain ⟨rfl, m, rest', rfl⟩ := hstub
        cases hr with
        | cons _ _ _ _ _ hm hmD hj1 hj2 hint hr' =>
          have hmh : m.head? = some h := by rw [← hj1]; rfl
          have hm0 : m ≠ [] := by rintro rfl; simp at hm
          refine ⟨[v] :: (v :: m) :: rest', ?_, ?_⟩
          · refine RunDec.cons [v] (v :: m) rest' (by simp) (by simp [edgesL_single])
              (by simp; omega) ?_ (by simp) ?_ hint hr'
            · obtain ⟨b, m', rfl⟩ := List.exists_cons_of_ne_nil hm0
              simp only [List.head?_cons, Option.some.injEq] at hmh
              subst hmh
              intro e he
              rw [edgesL_cons_cons, List.mem_cons] at he
              rcases he with rfl | he
              · exact hD
              · exact hmD e he
            · rw [← hj2]
              obtain ⟨b, m', rfl⟩ := List.exists_cons_of_ne_nil hm0
              simp
          · have : glue ([h] :: m :: rest') = glue (m :: rest') := by
              obtain ⟨b, m', rfl⟩ := List.exists_cons_of_ne_nil hm0
              simp only [List.head?_cons, Option.some.injEq] at hmh
              subst hmh
              simp [glue]
            rw [this] at hg
            simp only [glue, List.singleton_append, List.tail_cons, List.cons_append]
            rw [← hg]; rfl
      · refine ⟨[v] :: [v, h] :: w₀ :: rest, ?_, ?_⟩
        · refine RunDec.cons [v] [v, h] (w₀ :: rest) (by simp) (by simp [edgesL_single])
            (by simp) ?_ (by simp) ?_ ?_ hr
          · intro e he; simp [edgesL_cons_cons, edgesL_single] at he; subst he; exact hD
          · rw [hh, hw₀h]; rfl
          · intro w₁ m₁ r hws
            simp only [List.cons.injEq] at hws
            obtain ⟨rfl, rfl, rfl⟩ := hws
            obtain ⟨b, w', rfl⟩ := List.exists_cons_of_ne_nil hw₀
            simp only [List.head?_cons, Option.some.injEq] at hw₀h
            subst hw₀h
            cases w' with
            | nil => exact absurd ⟨rfl, m₁, r, rfl⟩ hstub
            | cons c w'' => simp
        · simp only [glue]
          rw [← hg]
          obtain ⟨b, w', rfl⟩ := List.exists_cons_of_ne_nil hw₀
          simp only [List.head?_cons, Option.some.injEq] at hw₀h
          subst hw₀h
          simp [glue]
    · -- the first edge is single: extend the first piece
      refine ⟨(v :: w₀) :: rest, ?_, ?_⟩
      · have hnd : ∀ e ∈ edgesL (v :: w₀), ¬ D e := by
          obtain ⟨b, w', rfl⟩ := List.exists_cons_of_ne_nil hw₀
          simp only [List.head?_cons, Option.some.injEq] at hw₀h
          subst hw₀h
          intro e he
          rw [edgesL_cons_cons, List.mem_cons] at he
          rcases he with rfl | he
          · exact hD
          · cases hr with
            | single _ _ hwD => exact hwD e he
            | cons _ _ _ _ hwD _ _ _ _ _ _ => exact hwD e he
        cases hr with
        | single _ _ _ => exact RunDec.single _ (by simp) hnd
        | cons _ m rest' _ _ hm hmD hj1 hj2 hint hr' =>
          refine RunDec.cons (v :: w₀) m rest' (by simp) hnd hm hmD ?_ hj2 hint hr'
          rw [← hj1]
          obtain ⟨b, w', rfl⟩ := List.exists_cons_of_ne_nil hw₀
          simp [List.getLast?_cons_cons]
      · simp only [glue, List.cons_append]
        rw [← hg]; rfl


theorem RunDec.length_odd {D : Sym2 V → Prop} {ws : List (List V)} (h : RunDec D ws) :
    ∃ k, ws.length = 2 * k + 1 := by
  induction h with
  | single w _ _ => exact ⟨0, rfl⟩
  | cons w m ws _ _ _ _ _ _ _ _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, by simp [hk]; ring⟩

theorem RunDec.piece {D : Sym2 V → Prop} {ws : List (List V)} (h : RunDec D ws) :
    ∀ j (hj : 2 * j < ws.length), ws[2 * j] ≠ [] ∧ ∀ e ∈ edgesL ws[2 * j], ¬ D e := by
  induction h with
  | single w hw hwD =>
    intro j hj
    have : j = 0 := by simp at hj; omega
    subst this
    exact ⟨hw, hwD⟩
  | cons w m ws hw hwD _ _ _ _ _ _ ih =>
    intro j hj
    rcases j with _ | j
    · exact ⟨hw, hwD⟩
    · have := ih j (by simp at hj; omega)
      simpa [show 2 * (j + 1) = 2 * j + 1 + 1 by ring] using this

theorem RunDec.mark {D : Sym2 V → Prop} {ws : List (List V)} (h : RunDec D ws) :
    ∀ j (hj : 2 * j + 1 < ws.length), 2 ≤ ws[2 * j + 1].length ∧ ∀ e ∈ edgesL ws[2 * j + 1], D e := by
  induction h with
  | single w _ _ => intro j hj; simp at hj
  | cons w m ws _ _ hm hmD _ _ _ _ ih =>
    intro j hj
    rcases j with _ | j
    · exact ⟨hm, hmD⟩
    · have := ih j (by simp at hj; omega)
      simpa [show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by ring] using this

theorem RunDec.interior {D : Sym2 V → Prop} {ws : List (List V)} (h : RunDec D ws) :
    ∀ m (hm : m < ws.length), 0 < m → m + 1 < ws.length → 2 ≤ ws[m].length := by
  induction h with
  | single w _ _ => intro m hm h0 h1; simp at hm h1
  | cons w m' ws _ _ hm' _ _ _ hint hr ih =>
    intro m hm h0 h1
    rcases m with _ | _ | m
    · omega
    · simpa using hm'
    · simp only [List.getElem_cons_succ]
      rcases m with _ | m
      · obtain ⟨w₁, ws₁, hws, _, _⟩ := hr.head?_glue
        subst hws
        cases ws₁ with
        | nil => simp at h1
        | cons m₁ r =>
          simp only [List.getElem_cons_zero]
          exact hint w₁ m₁ r rfl
      · exact ih (m + 1) (by simp at hm; omega) (by omega) (by simp at h1; omega)

/-! #### Positions in vertex-simple lists -/

theorem nodup_split_unique {l : List V} (hl : l.Nodup) :
    ∀ {U V' U' V'' : List V} {b : V}, l = U ++ b :: V' → l = U' ++ b :: V'' → U = U' ∧ V' = V'' := by
  intro U V' U' V'' b h1 h2
  subst h1
  induction U generalizing U' with
  | nil =>
    cases U' with
    | nil => simpa using h2
    | cons c U' =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, h2⟩ := h2
      exfalso
      rw [List.nil_append, List.nodup_cons] at hl
      exact hl.1 (by rw [h2]; simp)
  | cons a U ih =>
    cases U' with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h2
      obtain ⟨rfl, h2⟩ := h2
      exfalso
      rw [List.cons_append, List.nodup_cons] at hl
      exact hl.1 (by simp)
    | cons c U' =>
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, h2⟩ := h2
      have := ih (List.nodup_cons.1 hl).2 h2
      exact ⟨by rw [this.1], this.2⟩

theorem mem_edgesL_iff {l : List V} {x y : V} :
    s(x, y) ∈ edgesL l ↔ (∃ A B, l = A ++ x :: y :: B) ∨ (∃ A B, l = A ++ y :: x :: B) := by
  induction l with
  | nil => simp [edgesL_nil]
  | cons a l ih =>
    cases l with
    | nil =>
      simp only [edgesL_single, List.not_mem_nil, false_iff, not_or, not_exists]
      refine ⟨fun A B h => ?_, fun A B h => ?_⟩ <;>
        · have := congrArg List.length h; simp at this; omega
    | cons b l =>
      rw [edgesL_cons_cons, List.mem_cons, ih]
      constructor
      · rintro (h | ⟨A, B, h⟩ | ⟨A, B, h⟩)
        · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · left; exact ⟨[], l, rfl⟩
          · right; exact ⟨[], l, rfl⟩
        · left; exact ⟨a :: A, B, by rw [h]; rfl⟩
        · right; exact ⟨a :: A, B, by rw [h]; rfl⟩
      · rintro (⟨A, B, h⟩ | ⟨A, B, h⟩)
        · cases A with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            left; rfl
          | cons c A =>
            simp only [List.cons_append, List.cons.injEq] at h
            obtain ⟨rfl, h⟩ := h
            right; left; exact ⟨A, B, h⟩
        · cases A with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            left; exact Sym2.eq_swap
          | cons c A =>
            simp only [List.cons_append, List.cons.injEq] at h
            obtain ⟨rfl, h⟩ := h
            right; right; exact ⟨A, B, h⟩

/-- The edges of a vertex-simple list at one of its vertices. -/
theorem edge_at {l : List V} (hl : l.Nodup) {U V' : List V} {b x : V} (hb : l = U ++ b :: V')
    (he : s(x, b) ∈ edgesL l) : (∃ U', U = U' ++ [x]) ∨ (∃ V'', V' = x :: V'') := by
  rcases mem_edgesL_iff.1 he with ⟨A, B, h⟩ | ⟨A, B, h⟩
  · left
    exact ⟨A, (nodup_split_unique hl hb (show l = (A ++ [x]) ++ b :: B by rw [h]; simp)).1⟩
  · right
    exact ⟨B, (nodup_split_unique hl hb h).2⟩

/-- **Following a common run**: a vertex-simple walk all of whose edges satisfy `P`, starting with
an edge of `w'`, stays inside `w'` (in one direction), provided every `P`-edge at a vertex of `w'`
is an edge of `w'`. -/
theorem follow {w' : List V} (hw' : w'.Nodup) (P : Sym2 V → Prop)
    (hcl : ∀ x y, P s(x, y) → x ∈ w' → s(x, y) ∈ edgesL w') :
    ∀ (r : List V) (a b : V), (a :: b :: r).Nodup → (∀ e ∈ edgesL (a :: b :: r), P e) →
      s(a, b) ∈ edgesL w' → (a :: b :: r) <:+: w' ∨ (a :: b :: r).reverse <:+: w' := by
  intro r
  induction r with
  | nil =>
    intro a b _ _ hab
    rcases mem_edgesL_iff.1 hab with ⟨A, B, h⟩ | ⟨A, B, h⟩
    · left; exact ⟨A, B, by rw [h]; simp⟩
    · right; exact ⟨A, B, by rw [h]; simp⟩
  | cons c r ih =>
    intro a b hnd hP hab
    have hbw : b ∈ w' := (mem_of_mem_edgesL hab).2
    have hbc : s(b, c) ∈ edgesL w' :=
      hcl b c (hP _ (by rw [edgesL_cons_cons, edgesL_cons_cons]; simp)) hbw
    have ih' := ih b c (List.nodup_cons.1 hnd).2
      (fun e he => hP e (by rw [edgesL_cons_cons]; exact List.mem_cons_of_mem _ he)) hbc
    have hac : a ≠ c := fun h => (List.nodup_cons.1 hnd).1 (by rw [h]; simp)
    rcases ih' with ⟨U, W, hUW⟩ | ⟨U, W, hUW⟩
    · -- `w' = U ++ b :: c :: r ++ W`
      have hsplit : w' = U ++ b :: (c :: r ++ W) := by rw [← hUW]; simp
      rcases edge_at hw' hsplit hab with ⟨U', hU'⟩ | ⟨V'', hV''⟩
      · left; exact ⟨U', W, by rw [← hUW, hU']; simp⟩
      · simp only [List.cons_append, List.cons.injEq] at hV''; exact absurd hV''.1.symm hac
    · -- `w' = U ++ reverse r ++ [c, b] ++ W`
      have hsplit : w' = (U ++ r.reverse ++ [c]) ++ b :: W := by rw [← hUW]; simp
      rcases edge_at hw' hsplit hab with ⟨U', hU'⟩ | ⟨V'', hV''⟩
      · have := congrArg List.getLast? hU'
        simp at this; exact absurd this.symm hac
      · right; exact ⟨U, V'', by rw [← hUW, hV'']; simp⟩

theorem runDec_mem_edges {D : Sym2 V → Prop} {ws : List (List V)} (h : RunDec D ws) {e : Sym2 V}
    (he : e ∈ edgesL (glue ws)) : ∃ m, ∃ hm : m < ws.length, e ∈ edgesL ws[m] := by
  rw [edgesL_glue _ h.consec.2 h.consec.1, List.mem_flatten] at he
  obtain ⟨l, hl, hel⟩ := he
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hl
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 hu
  exact ⟨m, hm, hel⟩

theorem runDec_marks_disjoint {D : Sym2 V → Prop} {ws : List (List V)} (h : RunDec D ws)
    (hnd : (glue ws).Nodup) {i i' : ℕ} (hi : 2 * i + 1 < ws.length) (hi' : 2 * i' + 1 < ws.length)
    {v : V} (hv : v ∈ ws[2 * i + 1]) (hv' : v ∈ ws[2 * i' + 1]) : i = i' := by
  by_contra hne
  have key := glue_disjoint ws h.consec.2 h.consec.1 hnd h.interior
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact key _ _ hi hi' (by omega) v hv hv'
  · exact key _ _ hi' hi (by omega) v hv' hv

/-- In a run decomposition of a vertex-simple walk, a `D`-edge at a vertex of a mark is an edge of
that mark. -/
theorem runDec_closed {D : Sym2 V → Prop} {ws : List (List V)} (h : RunDec D ws)
    (hnd : (glue ws).Nodup) (j : ℕ) (hj : 2 * j + 1 < ws.length) (x y : V)
    (he : s(x, y) ∈ edgesL (glue ws)) (hD : D s(x, y)) (hx : x ∈ ws[2 * j + 1]) :
    s(x, y) ∈ edgesL ws[2 * j + 1] := by
  obtain ⟨m, hm, hem⟩ := runDec_mem_edges h he
  rcases Nat.even_or_odd' m with ⟨j', rfl | rfl⟩
  · exact absurd hD ((h.piece j' hm).2 _ hem)
  · have := runDec_marks_disjoint h hnd hm hj (mem_of_mem_edgesL hem).1 hx
    subst this; exact hem

/-- Each mark of one run decomposition is, up to reversal, a mark of the other, when both walks
are vertex-simple and the `D`-edges are edges of both. -/
theorem runDec_match {D : Sym2 V → Prop} {ws₁ ws₂ : List (List V)} (h₁ : RunDec D ws₁)
    (h₂ : RunDec D ws₂) (hnd₁ : (glue ws₁).Nodup) (hnd₂ : (glue ws₂).Nodup)
    (hD₁ : ∀ e, D e → e ∈ edgesL (glue ws₁)) (hD₂ : ∀ e, D e → e ∈ edgesL (glue ws₂))
    (i : ℕ) (hi : 2 * i + 1 < ws₂.length) :
    ∃ j, ∃ hj : 2 * j + 1 < ws₁.length,
      ws₁[2 * j + 1] = ws₂[2 * i + 1] ∨ ws₁[2 * j + 1] = ws₂[2 * i + 1].reverse := by
  -- locate a mark of `ws₁` containing a given mark edge, and follow
  have step : ∀ {wa wb : List (List V)} (ha : RunDec D wa) (hb : RunDec D wb),
      (glue wa).Nodup → (glue wb).Nodup → (∀ e, D e → e ∈ edgesL (glue wa)) →
      ∀ i (hi : 2 * i + 1 < wb.length), ∃ j, ∃ hj : 2 * j + 1 < wa.length,
        wb[2 * i + 1] <:+: wa[2 * j + 1] ∨ wb[2 * i + 1].reverse <:+: wa[2 * j + 1] := by
    intro wa wb ha hb hnda hndb hDa i hi
    obtain ⟨hlen, hmD⟩ := hb.mark i hi
    obtain ⟨a, b, r, hw⟩ : ∃ a b r, wb[2 * i + 1] = a :: b :: r := by
      match h : wb[2 * i + 1], hlen with
      | a :: b :: r, _ => exact ⟨a, b, r, rfl⟩
    have hab : D s(a, b) := hmD _ (by rw [hw, edgesL_cons_cons]; simp)
    obtain ⟨m, hm, hem⟩ := runDec_mem_edges ha (hDa _ hab)
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · exact absurd hab ((ha.piece j hm).2 _ hem)
    · refine ⟨j, hm, ?_⟩
      have hwnd : (a :: b :: r).Nodup := by
        rw [← hw]
        exact glue_mem_nodup _ hb.consec.2 hb.consec.1 hndb _ (List.getElem_mem _)
      have := follow (glue_mem_nodup _ ha.consec.2 ha.consec.1 hnda _ (List.getElem_mem hm)) D
        (fun x y hD hx => runDec_closed ha hnda j hm x y (hDa _ hD) hD hx) r a b hwnd
        (fun e he => hmD e (by rw [hw]; exact he)) hem
      rw [hw]; exact this
  obtain ⟨j, hj, h1⟩ := step h₁ h₂ hnd₁ hnd₂ hD₁ i hi
  obtain ⟨i', hi', h2⟩ := step h₂ h₁ hnd₂ hnd₁ hD₂ j hj
  have hlen2 := (h₂.mark i hi).1
  set w := ws₂[2 * i + 1]
  set w' := ws₁[2 * j + 1]
  set w'' := ws₂[2 * i' + 1]
  have hwne : w ≠ [] := by
    intro h; rw [h] at hlen2; simp at hlen2
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil w hwne
  have hsub1 : ∀ v ∈ w, v ∈ w' := by
    intro v hv
    rcases h1 with h | h
    · exact h.subset hv
    · exact h.subset (List.mem_reverse.2 hv)
  have hsub2 : ∀ v ∈ w', v ∈ w'' := by
    intro v hv
    rcases h2 with h | h
    · exact h.subset hv
    · exact h.subset (List.mem_reverse.2 hv)
  have hii : i' = i := runDec_marks_disjoint h₂ hnd₂ hi' hi (hsub2 _ (hsub1 _ ha)) ha
  subst hii
  have hl1 : w.length ≤ w'.length := by
    rcases h1 with h | h
    · exact h.length_le
    · simpa using h.length_le
  have hl2 : w'.length ≤ w.length := by
    rcases h2 with h | h
    · exact h.length_le
    · simpa using h.length_le
  refine ⟨j, hj, ?_⟩
  rcases h1 with h | h
  · left; exact (h.eq_of_length (by omega)).symm
  · right; exact (h.eq_of_length (by simp; omega)).symm

end Existence

/-! ### Frozen statements of Part III -/

/-- Every pair of vertex-simple paths has a mark decomposition. -/
theorem exists_decomp {V : Type*} [DecidableEq V] (P Q : List V) (hP : P ≠ []) (hQ : Q ≠ [])
    (hPn : P.Nodup) (hQn : Q.Nodup) : ∃ dp : DPair V, dp.IsDecompOf P Q := by
  classical
  let C : Sym2 V → Prop := fun e => e ∈ edgesL P ∧ e ∈ edgesL Q
  obtain ⟨wsP, hrP, hgP⟩ := exists_runDec C P hP
  obtain ⟨wsQ, hrQ, hgQ⟩ := exists_runDec C Q hQ
  obtain ⟨kP, hkP⟩ := hrP.length_odd
  obtain ⟨kQ, hkQ⟩ := hrQ.length_odd
  have hndP : (glue wsP).Nodup := hgP ▸ hPn
  have hndQ : (glue wsQ).Nodup := hgQ ▸ hQn
  have hCP : ∀ e, C e → e ∈ edgesL (glue wsP) := fun e he => hgP ▸ he.1
  have hCQ : ∀ e, C e → e ∈ edgesL (glue wsQ) := fun e he => hgQ ▸ he.2
  have mQP : ∀ i : Fin kQ, ∃ j : Fin kP,
      wsP[2 * j.val + 1]'(by omega) = wsQ[2 * i.val + 1]'(by omega) ∨
        wsP[2 * j.val + 1]'(by omega) = (wsQ[2 * i.val + 1]'(by omega)).reverse := by
    intro i
    obtain ⟨j, hj, h⟩ := runDec_match hrP hrQ hndP hndQ hCP hCQ i.val (by omega)
    exact ⟨⟨j, by omega⟩, h⟩
  have mPQ : ∀ j : Fin kP, ∃ i : Fin kQ,
      wsQ[2 * i.val + 1]'(by omega) = wsP[2 * j.val + 1]'(by omega) ∨
        wsQ[2 * i.val + 1]'(by omega) = (wsP[2 * j.val + 1]'(by omega)).reverse := by
    intro j
    obtain ⟨i, hi, h⟩ := runDec_match hrQ hrP hndQ hndP hCQ hCP j.val (by omega)
    exact ⟨⟨i, by omega⟩, h⟩
  choose f hf using mQP
  choose g hg using mPQ
  -- a vertex of a mark determines the mark
  have memQ : ∀ (i : Fin kQ), ∃ v, v ∈ wsQ[2 * i.val + 1]'(by omega) := by
    intro i
    have := (hrQ.mark i.val (by omega)).1
    exact List.exists_mem_of_ne_nil _ (by intro h; rw [h] at this; simp at this)
  have memP : ∀ (j : Fin kP), ∃ v, v ∈ wsP[2 * j.val + 1]'(by omega) := by
    intro j
    have := (hrP.mark j.val (by omega)).1
    exact List.exists_mem_of_ne_nil _ (by intro h; rw [h] at this; simp at this)
  have finj : Function.Injective f := by
    intro i i' hii
    obtain ⟨v, hv⟩ := memQ i
    have hv1 : v ∈ wsP[2 * (f i).val + 1]'(by omega) := by
      rcases hf i with h | h <;> rw [h] <;> simp [hv]
    have hv2 : v ∈ wsQ[2 * i'.val + 1]'(by omega) := by
      have e := congrArg (fun j : Fin kP => wsP[2 * j.val + 1]'(by omega)) hii
      rw [e] at hv1
      rcases hf i' with h | h <;> rw [h] at hv1 <;> simpa using hv1
    exact Fin.ext (runDec_marks_disjoint hrQ hndQ _ _ hv hv2)
  have ginj : Function.Injective g := by
    intro j j' hjj
    obtain ⟨v, hv⟩ := memP j
    have hv1 : v ∈ wsQ[2 * (g j).val + 1]'(by omega) := by
      rcases hg j with h | h <;> rw [h] <;> simp [hv]
    have hv2 : v ∈ wsP[2 * j'.val + 1]'(by omega) := by
      have e := congrArg (fun i : Fin kQ => wsQ[2 * i.val + 1]'(by omega)) hjj
      rw [e] at hv1
      rcases hg j' with h | h <;> rw [h] at hv1 <;> simpa using hv1
    exact Fin.ext (runDec_marks_disjoint hrP hndP _ _ hv hv2)
  have hk : kQ = kP := le_antisymm
    (by simpa using Fintype.card_le_of_injective f finj)
    (by simpa using Fintype.card_le_of_injective g ginj)
  subst hk
  let π : Equiv.Perm (Fin kQ) := Equiv.ofBijective f finj.bijective_of_finite
  have hπ : ∀ i, π i = f i := fun i => rfl
  let dp : DPair V :=
    { k := kQ
      sk := ⟨π, fun i => decide (wsQ[2 * i.val + 1]'(by omega) ≠ wsP[2 * (π i).val + 1]'(by omega))⟩
      mrk := fun i => wsP[2 * (π i).val + 1]'(by omega)
      pc := fun c j => if c then wsQ[2 * j.val]'(by omega) else wsP[2 * j.val]'(by omega) }
  have hsegP : dp.segs false = wsP := by
    apply List.ext_getElem (by rw [DPair.segs_length, hkP])
    intro m h1 h2
    rw [DPair.segs_getElem]
    simp only [DPair.seg]
    split_ifs with hm
    · simp only [dp, Bool.false_eq_true, if_false]
      congr 1; omega
    · simp only [DPair.mkAlong, Bool.false_eq_true, if_false, dp]
      have : π (π.symm ⟨m / 2, by simp [DPair.segs_length] at h1; omega⟩) =
          ⟨m / 2, by simp [DPair.segs_length] at h1; omega⟩ := π.apply_symm_apply _
      simp only [this]
      congr 1; omega
  have key : ∀ i : Fin kQ,
      (if decide (wsQ[2 * i.val + 1]'(by omega) ≠ wsP[2 * (π i).val + 1]'(by omega)) = true then
        (wsP[2 * (π i).val + 1]'(by omega)).reverse else wsP[2 * (π i).val + 1]'(by omega)) =
        wsQ[2 * i.val + 1]'(by omega) := by
    intro i
    by_cases hne : wsQ[2 * i.val + 1]'(by omega) = wsP[2 * (π i).val + 1]'(by omega)
    · simp only [hne, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false]
    · simp only [hne, ne_eq, not_false_eq_true, decide_true, if_true]
      rcases hf i with h | h
      · exact absurd h.symm hne
      · show (wsP[2 * (f i).val + 1]'(by omega)).reverse = _
        rw [h, List.reverse_reverse]
  have hsegQ : dp.segs true = wsQ := by
    apply List.ext_getElem (by rw [DPair.segs_length, hkQ])
    intro m h1 h2
    rw [DPair.segs_getElem]
    simp only [DPair.seg]
    split_ifs with hm
    · simp only [dp, if_true]
      congr 1; omega
    · simp only [DPair.mkAlong, if_true, dp]
      have := key ⟨m / 2, by simp [DPair.segs_length] at h1; omega⟩
      rw [this]
      congr 1; simp; omega
  have hjoinP : dp.join false = P := by rw [DPair.join, hsegP, hgP]
  have hjoinQ : dp.join true = Q := by rw [DPair.join, hsegQ, hgQ]
  have hdk : dp.k = kQ := rfl
  refine ⟨dp, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hjoinP, hjoinQ⟩
  · intro i
    exact (hrP.mark (π i).val (by omega)).1
  · intro c j
    cases c
    · exact (hrP.piece j.val (by omega)).1
    · exact (hrQ.piece j.val (by omega)).1
  · intro c j h0 h1
    cases c
    · change 2 ≤ (wsP[2 * j.val]'(by omega)).length
      exact hrP.interior (2 * j.val) (by omega) (by omega) (by omega)
    · change 2 ≤ (wsQ[2 * j.val]'(by omega)).length
      exact hrQ.interior (2 * j.val) (by omega) (by omega) (by omega)
  · intro c m h
    have hc := (List.isChain_iff_getElem.1 (show Consec (dp.segs c) from by
      cases c
      · rw [hsegP]; exact hrP.consec.1
      · rw [hsegQ]; exact hrQ.consec.1)) m (by rw [DPair.segs_length]; exact h)
    rw [DPair.segs_getElem, DPair.segs_getElem] at hc
    exact hc
  · intro c
    cases c
    · rw [hjoinP]; exact hPn
    · rw [hjoinQ]; exact hQn
  · intro c j e he hcont
    cases c
    · have hnC := (hrP.piece j.val (by omega)).2 e (by simpa [dp] using he)
      have heP : e ∈ edgesL P := by
        rw [← hgP]
        rw [edgesL_glue _ hrP.consec.2 hrP.consec.1, List.mem_flatten]
        exact ⟨_, List.mem_map.2 ⟨_, List.getElem_mem (show 2 * j.val < wsP.length by omega), rfl⟩,
          by simpa [dp] using he⟩
      exact hnC ⟨heP, by rw [← hjoinQ]; exact hcont⟩
    · have hnC := (hrQ.piece j.val (by omega)).2 e (by simpa [dp] using he)
      have heQ : e ∈ edgesL Q := by
        rw [← hgQ]
        rw [edgesL_glue _ hrQ.consec.2 hrQ.consec.1, List.mem_flatten]
        exact ⟨_, List.mem_map.2 ⟨_, List.getElem_mem (show 2 * j.val < wsQ.length by omega), rfl⟩,
          by simpa [dp] using he⟩
      exact hnC ⟨by rw [← hjoinP]; exact hcont, heQ⟩

/-- `Good` is exactly: `P`, `Q` vertex-simple and a single circuit. -/
theorem decomp_spec {V : Type*} [DecidableEq V] {P Q : List V}
    (h : ∃ dp : DPair V, dp.IsDecompOf P Q) : (decomp P Q).IsDecompOf P Q := by
  unfold decomp
  rw [dif_pos h]
  exact h.choose_spec

theorem good_iff {V : Type*} [DecidableEq V] (x : SwitchTriple V) :
    x.Good ↔ (x.1.1 ≠ [] ∧ x.1.2 ≠ [] ∧ x.1.1.Nodup ∧ x.1.2.Nodup ∧
      (decomp x.1.1 x.1.2).sk.numCircuits (switchT x.2) = 1) := by
  constructor
  · rintro ⟨⟨hv, hP, hQ⟩, h1⟩
    refine ⟨?_, ?_, ?_, ?_, h1⟩
    · rw [← hP]; exact hv.join_ne_nil false
    · rw [← hQ]; exact hv.join_ne_nil true
    · rw [← hP]; exact hv.nodup false
    · rw [← hQ]; exact hv.nodup true
  · rintro ⟨hP, hQ, hPn, hQn, h1⟩
    exact ⟨decomp_spec (exists_decomp _ _ hP hQ hPn hQn), h1⟩

theorem DPair.chi_proper' {V : Type*} [DecidableEq V] {dp : DPair V} {S : Finset (Fin dp.k)}
    (hv : dp.Valid) (h1 : dp.sk.numCircuits (switchT S) = 1) {T : List (List V × Conn V)}
    (hT : dp.tokens S = T) (s s' : Fin T.length) (h : (theta T).Adj s s') :
    dp.chi S s.val ≠ dp.chi S s'.val := by
  subst hT
  exact DPair.chi_proper S hv h1 s s' h

/-- **Proposition R, constancy of `a`**: `a` is the same for all preimages of an output (it is one
less than the number of components of the third-pairing graph `Θ(O)` of the output). -/
theorem propR_a_const {V : Type*} [DecidableEq V] (x y : SwitchTriple V) (hx : x.Good)
    (hy : y.Good) (hxy : x.Φ = y.Φ) : x.a = y.a := by
  have hT := DPair.tokens_eq_of_Φ x.2 hx.1.1 hy.1.1 hx.2 hy.2 hxy
  have cx := DPair.card_theta x.2 hx.1.1 hx.2
  have cy := DPair.card_theta y.2 hy.1.1 hy.2
  rw [← hT] at cy
  simp only [SwitchTriple.a]
  omega

/-- **Proposition R, fibre bound**: `|Φ⁻¹(Φ(x))| ≤ 2^{a(x)}`. -/
theorem propR_card {V : Type*} [DecidableEq V] (x : SwitchTriple V) (hx : x.Good) :
    {y : SwitchTriple V | y.Good ∧ y.Φ = x.Φ}.Finite ∧
      {y : SwitchTriple V | y.Good ∧ y.Φ = x.Φ}.ncard ≤ 2 ^ x.a := by
  set F := {y : SwitchTriple V | y.Good ∧ y.Φ = x.Φ}
  set T := (decomp x.1.1 x.1.2).tokens x.2 with hTdef
  have hTlen : T.length = 2 * (decomp x.1.1 x.1.2).k + 2 := DPair.tokens_length _
  have hT0 : 0 < T.length := by omega
  -- the colouring of the output pieces by a preimage
  have hTy : ∀ y : F, (decomp y.1.1.1 y.1.1.2).tokens y.1.2 = T := fun y =>
    DPair.tokens_eq_of_Φ y.1.2 y.2.1.1.1 hx.1.1 y.2.1.2 hx.2 y.2.2
  have hky : ∀ y : F, T.length = 2 * (decomp y.1.1.1 y.1.1.2).k + 2 := fun y => by
    rw [← hTy y]; exact DPair.tokens_length _
  let Col := {f : Fin T.length → Bool //
    (∀ a b, (theta T).Adj a b → f a ≠ f b) ∧ f ⟨0, hT0⟩ = true}
  let χ : F → Col := fun y => ⟨fun s => (decomp y.1.1.1 y.1.1.2).chi y.1.2 s.val,
    fun a b hab => DPair.chi_proper' y.2.1.1.1 y.2.1.2 (hTy y) a b hab,
    DPair.chi_zero y.1.2⟩
  have hinj : Function.Injective χ := by
    rintro ⟨⟨⟨P, Q⟩, S⟩, hy⟩ ⟨⟨⟨P', Q'⟩, S'⟩, hz⟩ hyz
    have hc : ∀ s < 2 * (decomp P Q).k + 2, (decomp P Q).chi S s = (decomp P' Q').chi S' s := by
      intro s hs
      have := congrArg (fun f : Col => f.1 ⟨s, by
        have := hky ⟨⟨⟨P, Q⟩, S⟩, hy⟩; simp only at this; omega⟩) hyz
      simpa [χ] using this
    have hΦ : (decomp P Q).Φ S = (decomp P' Q').Φ S' := hy.2.trans hz.2.symm
    have hP := DPair.join_eq_of_chi S hy.1.1.1 hz.1.1.1 hy.1.2 hz.1.2 hΦ hc false
    have hQ := DPair.join_eq_of_chi S hy.1.1.1 hz.1.1.1 hy.1.2 hz.1.2 hΦ hc true
    rw [hy.1.1.2.1, hz.1.1.2.1] at hP
    rw [hy.1.1.2.2, hz.1.1.2.2] at hQ
    subst hP hQ
    have hS : S = S' := DPair.switch_eq hy.1.1.1 hy.1.2 hz.1.2
      (DPair.tokens_eq_of_Φ S hy.1.1.1 hz.1.1.1 hy.1.2 hz.1.2 hΦ) hc
    subst hS
    rfl
  have hcard : Nat.card F ≤ 2 ^ x.a := by
    calc Nat.card F ≤ Nat.card Col := Nat.card_le_card_of_injective χ hinj
      _ ≤ 2 ^ (Nat.card (theta T).ConnectedComponent - 1) := card_proper_le _ _ _
      _ = 2 ^ x.a := by
        rw [DPair.card_theta x.2 hx.1.1 hx.2]
        simp [SwitchTriple.a]
  refine ⟨?_, ?_⟩
  · have : Finite F := Finite.of_injective χ hinj
    exact Set.toFinite F
  · rw [← Nat.card_coe_set_eq]; exact hcard

/-- **Proposition R** in the form `|Φ⁻¹(O)| ≤ 2^a`, `a` the same for every preimage. -/
theorem propR {V : Type*} [DecidableEq V] (O : List V × List V × Bool) :
    ∃ a₀ : ℕ, (∀ x : SwitchTriple V, x.Good → x.Φ = O → x.a = a₀) ∧
      {x : SwitchTriple V | x.Good ∧ x.Φ = O}.Finite ∧
      {x : SwitchTriple V | x.Good ∧ x.Φ = O}.ncard ≤ 2 ^ a₀ := by
  by_cases h : ∃ x : SwitchTriple V, x.Good ∧ x.Φ = O
  · obtain ⟨x, hx, hxO⟩ := h
    refine ⟨x.a, fun y hy hyO => propR_a_const y x hy hx (hyO.trans hxO.symm), ?_⟩
    have := propR_card x hx
    rw [hxO] at this
    exact this
  · push Not at h
    have he : {x : SwitchTriple V | x.Good ∧ x.Φ = O} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      exact h x
    refine ⟨0, fun x hx hxO => absurd hxO (h x hx), ?_, ?_⟩
    · rw [he]; exact Set.finite_empty
    · rw [he, Set.ncard_empty]; exact Nat.zero_le _

/-- **(R0), edge multiset and lengths**: the output walks use exactly the edges of `P` and `Q`
(with multiplicity), so `|A| + |B| = |P| + |Q|` (lengths in edges) and the weight
`d^{-|A|-|B|}` of the output equals `d^{-|P|-|Q|}`. -/
theorem output_edges_perm {V : Type*} [DecidableEq V] (x : SwitchTriple V) (hx : x.Good) :
    (edgesL x.Φ.1 ++ edgesL x.Φ.2.1).Perm (edgesL x.1.1 ++ edgesL x.1.2) := by
  rw [List.perm_iff_count]
  intro e
  have := DPair.count_output x.2 hx.1.1 hx.2 e
  rw [hx.1.2.1, hx.1.2.2] at this
  rw [List.count_append (l₁ := edgesL x.1.1)]
  exact this

theorem output_length {V : Type*} [DecidableEq V] (x : SwitchTriple V) (hx : x.Good) :
    (x.Φ.1.length - 1) + (x.Φ.2.1.length - 1) = (x.1.1.length - 1) + (x.1.2.length - 1) := by
  have := (output_edges_perm x hx).length_eq
  simp only [List.length_append, length_edgesL] at this
  exact this

/-- **Proposition R for vertex-simple path pairs**: for every output `O`, all triples `(P, Q, S)`
with `P`, `Q` vertex-simple, switching on `S` giving a single circuit, and `Φ(P, Q, S) = O` have
the same `a = dim ker (M + I)`, and there are at most `2^a` of them. -/
theorem propR_simple {V : Type*} [DecidableEq V] (O : List V × List V × Bool) :
    ∃ a₀ : ℕ, (∀ x : SwitchTriple V, x.1.1 ≠ [] → x.1.2 ≠ [] → x.1.1.Nodup → x.1.2.Nodup →
        (decomp x.1.1 x.1.2).sk.numCircuits (switchT x.2) = 1 → x.Φ = O → x.a = a₀) ∧
      {x : SwitchTriple V | (x.1.1 ≠ [] ∧ x.1.2 ≠ [] ∧ x.1.1.Nodup ∧ x.1.2.Nodup ∧
        (decomp x.1.1 x.1.2).sk.numCircuits (switchT x.2) = 1) ∧ x.Φ = O}.Finite ∧
      {x : SwitchTriple V | (x.1.1 ≠ [] ∧ x.1.2 ≠ [] ∧ x.1.1.Nodup ∧ x.1.2.Nodup ∧
        (decomp x.1.1 x.1.2).sk.numCircuits (switchT x.2) = 1) ∧ x.Φ = O}.ncard ≤ 2 ^ a₀ := by
  obtain ⟨a₀, ha, hfin, hcard⟩ := propR O
  have hset : {x : SwitchTriple V | (x.1.1 ≠ [] ∧ x.1.2 ≠ [] ∧ x.1.1.Nodup ∧ x.1.2.Nodup ∧
      (decomp x.1.1 x.1.2).sk.numCircuits (switchT x.2) = 1) ∧ x.Φ = O} =
      {x : SwitchTriple V | x.Good ∧ x.Φ = O} := by
    ext x; simp only [Set.mem_ofPred_eq, good_iff]
  rw [hset]
  exact ⟨a₀, fun x h1 h2 h3 h4 h5 hO => ha x ((good_iff x).2 ⟨h1, h2, h3, h4, h5⟩) hO, hfin, hcard⟩

end CritFPTAS.Intersection
