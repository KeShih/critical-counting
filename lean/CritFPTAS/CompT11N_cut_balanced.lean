import CritFPTAS.CompT11Defs

/-!
# COMP-T11 node proof: `cut_balanced` (`CompT11Nodes.lean:60`)

Proof of the frozen node statement `CompT11.N.cut_balanced`, verbatim, as
`CompT11.N.cut_balanced_proof` (source `cuts.md:3`). Imports `CompT11Defs` only.

Every leaf of the layout tree below an interior word `γ` is a real leaf `γ₁ ++ [i] ∈ T.P` or a missing
slot below an interior word `γ₁` (`0 < missing`), at relative depth `|γ₁| + 1 − |γ|`, i.e. an
element of `SCCutsPre.relDepths` at `γ`; the longest and the shortest leaf depths are attained, so
`IsBal K` gives `mx ≤ K · mn` at every node.

Reused: `Probe2Layout.PTree.{mx_node_eq_child, exists_mn_node}`, `SCCutsPre.{relDepths, missing,
slotCount, kidCount}`, `CompT11.{slotOf_mem_t11, mem_usedL_t11, nodup_usedL_t11}`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.CompT11.N

open Finset CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree CritFPTAS.SC.Proj
open CritFPTAS.SCCutsPre (Cut)
open CritFPTAS.CompT11

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}

theorem mem_leaves_node_t11 {c : Fin (n + 1) → PTree n} {q : Pos n} :
    q ∈ leaves (node c) ↔ ∃ j q', q = j :: q' ∧ q' ∈ leaves (c j) := by
  simp only [leaves, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨j, q', hq', rfl⟩; exact ⟨j, q', rfl, hq'⟩
  · rintro ⟨j, q', rfl, hq'⟩; exact ⟨j, q', hq', rfl⟩

theorem mem_leaves_leaf_t11 {q : Pos n} : q ∈ leaves (leaf : PTree n) ↔ q = [] := by
  simp [leaves]

/-- The longest leaf depth is attained. -/
theorem exists_leaf_mx_t11 : ∀ t : PTree n, ∃ q ∈ leaves t, q.length = mx t
  | leaf => ⟨[], mem_leaves_leaf_t11.2 rfl, rfl⟩
  | node c => by
      obtain ⟨i, hi⟩ := mx_node_eq_child c
      obtain ⟨q, hq, hl⟩ := exists_leaf_mx_t11 (c i)
      exact ⟨i :: q, mem_leaves_node_t11.2 ⟨i, q, rfl, hq⟩, by rw [List.length_cons, hl, hi]; omega⟩

/-- The shortest leaf depth is attained. -/
theorem exists_leaf_mn_t11 : ∀ t : PTree n, ∃ q ∈ leaves t, q.length = mn t
  | leaf => ⟨[], mem_leaves_leaf_t11.2 rfl, rfl⟩
  | node c => by
      obtain ⟨i, hi⟩ := exists_mn_node c
      obtain ⟨q, hq, hl⟩ := exists_leaf_mn_t11 (c i)
      exact ⟨i :: q, mem_leaves_node_t11.2 ⟨i, q, rfl, hq⟩, by rw [List.length_cons, hl, hi]; omega⟩

/-- The number of used slots is `SCCutsPre.kidCount`. -/
theorem usedL_length_t11 (T : Cut V (n + 1)) (γ : List (Fin (n + 1 + 1))) :
    (usedL T γ).length = SCCutsPre.kidCount (n + 1) T γ := by
  rw [← List.toFinset_card_of_nodup (nodup_usedL_t11 T γ)]
  unfold SCCutsPre.kidCount
  congr 1
  ext i
  rw [List.mem_toFinset, mem_usedL_t11, Finset.mem_filter]
  simp

/-- **Leaves of the layout tree** are real leaves or missing slots below interior words. -/
theorem treeOf_leaf_depth_t11 (T : Cut V (n + 1)) (F : ℕ) (hF : ∀ γ ∈ T.S, γ.length < F) :
    ∀ (f : ℕ) (γ : List (Fin (n + 1 + 1))), γ ∈ T.S → f + γ.length = F →
      ∀ q ∈ leaves (treeOf T f γ), ∃ γ1 ∈ T.S, γ <+: γ1 ∧
        q.length = γ1.length + 1 - γ.length ∧
        ((∃ i, γ1 ++ [i] ∈ T.P) ∨ (usedL T γ1).length < n + 1)
  | 0, γ, hγ, hf, q, hq => by
      have := hF γ hγ
      omega
  | f + 1, γ, hγ, hf, q, hq => by
      simp only [treeOf, hγ, ↓reduceIte] at hq
      obtain ⟨j, q', rfl, hq'⟩ := mem_leaves_node_t11.1 hq
      cases hs : slotOf T γ j with
      | none =>
        rw [hs] at hq'
        obtain rfl := mem_leaves_leaf_t11.1 hq'
        refine ⟨γ, hγ, List.prefix_refl _, by simp, Or.inr ?_⟩
        unfold slotOf at hs
        have h1 := List.getElem?_eq_none_iff.1 hs
        have h2 := j.isLt
        omega
      | some i =>
        rw [hs] at hq'
        change q' ∈ leaves (treeOf T f (γ ++ [i])) at hq'
        have hmem := slotOf_mem_t11 T hs
        by_cases hS : γ ++ [i] ∈ T.S
        · obtain ⟨γ1, hγ1, hpre, hlen, hor⟩ :=
            treeOf_leaf_depth_t11 T F hF f (γ ++ [i]) hS (by simp; omega) q' hq'
          refine ⟨γ1, hγ1, (List.prefix_append γ [i]).trans hpre, ?_, hor⟩
          have h1 := hpre.length_le
          simp only [List.length_append, List.length_cons, List.length_nil, zero_add] at h1 hlen ⊢
          omega
        · have hP : γ ++ [i] ∈ T.P := by
            rcases Finset.mem_union.1 hmem with h | h
            · exact absurd h hS
            · exact h
          rw [treeOf_not_mem_t11 T hS] at hq'
          obtain rfl := mem_leaves_leaf_t11.1 hq'
          exact ⟨γ, hγ, List.prefix_refl _, by simp, Or.inl ⟨i, hP⟩⟩

/-- A leaf of the layout gives an element of `relDepths`. -/
theorem mem_relDepths_t11 {u : V} {T : Cut V (n + 1)} {γ γ1 : List (Fin (n + 1 + 1))}
    (hγ1 : γ1 ∈ T.S) (hpre : γ <+: γ1)
    (hor : (∃ i, γ1 ++ [i] ∈ T.P) ∨ (usedL T γ1).length < n + 1) :
    γ1.length + 1 - γ.length ∈ SCCutsPre.relDepths (n + 1) (some u) T γ := by
  unfold SCCutsPre.relDepths
  rcases hor with ⟨i, hi⟩ | hlt
  · apply Finset.mem_union_left
    refine Finset.mem_image.2 ⟨γ1 ++ [i],
      Finset.mem_filter.2 ⟨hi, hpre.trans (List.prefix_append _ _)⟩, by simp⟩
  · apply Finset.mem_union_right
    refine Finset.mem_image.2 ⟨γ1, Finset.mem_filter.2 ⟨hγ1, hpre, ?_⟩, rfl⟩
    unfold SCCutsPre.missing SCCutsPre.slotCount
    rw [← usedL_length_t11]
    simp only [reduceCtorEq, and_false, ↓reduceIte]
    omega

/-- **Balance of the layout tree** below every interior word, with the fuel invariant. -/
theorem treeOf_balanced_t11 {u : V} {K : ℕ} (T : Cut V (n + 1))
    (hbal : SCCutsPre.IsBal (n + 1) (some u) K T) (F : ℕ) (hF : ∀ γ ∈ T.S, γ.length < F) :
    ∀ (f : ℕ) (γ : List (Fin (n + 1 + 1))), γ ∈ T.S → f + γ.length = F →
      Balanced K (treeOf T f γ)
  | 0, γ, _, _ => True.intro
  | f + 1, γ, hγ, hf => by
      obtain ⟨qa, hqa, hla⟩ := exists_leaf_mx_t11 (treeOf T (f + 1) γ)
      obtain ⟨qb, hqb, hlb⟩ := exists_leaf_mn_t11 (treeOf T (f + 1) γ)
      obtain ⟨γa, hγa, hprea, hlena, hora⟩ :=
        treeOf_leaf_depth_t11 T F hF (f + 1) γ hγ hf qa hqa
      obtain ⟨γb, hγb, hpreb, hlenb, horb⟩ :=
        treeOf_leaf_depth_t11 T F hF (f + 1) γ hγ hf qb hqb
      have hab := hbal γ hγ _ (mem_relDepths_t11 hγa hprea hora) _
        (mem_relDepths_t11 hγb hpreb horb)
      rw [← hlena, ← hlenb, hla, hlb] at hab
      simp only [treeOf, hγ, ↓reduceIte] at hab ⊢
      refine ⟨hab, fun j => ?_⟩
      dsimp only
      cases hs : slotOf T γ j with
      | none => exact True.intro
      | some i =>
        show Balanced K (treeOf T f (γ ++ [i]))
        by_cases hS : γ ++ [i] ∈ T.S
        · exact treeOf_balanced_t11 T hbal F hF f (γ ++ [i]) hS (by simp; omega)
        · rw [treeOf_not_mem_t11 T hS]; exact True.intro

/-- **Node CUT-BALANCED**, frozen statement `CompT11Nodes.lean:60`. -/
theorem cut_balanced_proof (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ n + 1 + 1) {u x : V} {T : Cut V (n + 1)} (hux : G.Adj u x)
    (hcut : SCCutsPre.IsCut G (n + 1) x (some u) T) {K : ℕ}
    (hbal : SCCutsPre.IsBal (n + 1) (some u) K T) :
    Balanced K (layT T) :=
  treeOf_balanced_t11 T hbal (T.S.sup List.length + 1)
    (fun γ hγ => Nat.lt_succ_of_le (Finset.le_sup (f := List.length) hγ)) _ [] hcut.root_mem
    (by simp)

end CritFPTAS.CompT11.N
