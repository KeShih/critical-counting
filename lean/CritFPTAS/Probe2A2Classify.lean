import CritFPTAS.Probe2A2Diag
import CritFPTAS.Probe2A2Arrows

/-!
# Probe 2, track A2, part (b): classification of the required components and (M1)

Probe round 2, track A2.  Report: `reports/simplify/probe2/A2-lean.md`.  Outside the root.

## The abstract component datatype

A `CompSys` is the list of weak components of the arrow graph of one positive term (both copies),
"taken **before** rejoining two rows of a word" (`ties.md:3`), over an arrow datum `A`
(`Probe2A2Arrows`) and the names with their tie `J` (`NameData`, `ties.md:7`).  Each field is one
named source fact:

* `nm : Row → Option Name` — a row carries **at most one** name (INV-0 of derivation A,
  `projection.md:134` "one row per incidence"; derivation B S4).  `nm_word`, `nm_copy`: the name
  records the word (description, translate, copy) and the copy of its row (`ties.md:7`).
* `shape` — every weak component of a graph with out-degree `≤ 1` is a tree into a forecast root, a
  tree into a fixed external receiver, or has one cycle of length 1, 2 or `≥ 3` (`ties.md:3` "It
  has a single directed cycle or ends at a row with no demand. An arrow may also end at a prescribed
  external argument"; `geometry.md:60`; `cover.md:50`).  **This structural lemma is not proved
  here**: the shape is data of the component (remaining informal, see the report).
* `root_mem`, `unhit_rows` — a forecast root is a row of its tree; a root receiving no arrow is
  its whole component (`cover.md:10`: a forecast has no outgoing arrow).
* `two_edges` — a cycle of length two is a pair of mutual arrows.
* `rows_conn` — the rows of a component are weakly connected (`ties.md:3`); used only in part (c).

`NameData`: `J` is a fixed-point-free involution (`ties.md:7`); on an `O` name it is the other role
of the same word and copy (`J_O`); on a `P` name it is the identical name in the other copy (`J_P`,
`ties.md:7` "The `P` names are paired with the identical name in the second copy").

## The types (merged list of derivations A §4.2 and B §5, table T)

`ctype` is a function of the component, so the types are exhaustive and disjoint by construction:

| `CType`     | A   | B      | class | source of the bound |
|-------------|-----|--------|-------|---------------------|
| `rootHit`   | T1, T2 | T8  | 1 | `ties.md:58` |
| `fixedRecv` | T4  | T9     | 1 | `ties.md:60` (budget with `h` added) |
| `longCyc`   | T5  | T6     | 1 | `geometry.md:95–99` |
| `shortOff`  | T6  | T7     | 1 | `geometry.md:101–106` (case (b); (G9) in sub-case (b2)) |
| `unhitOrd`  | T3  | T1     | 2 | `ties.md:58` last sentences, (M3) |
| `shortOne`  | T7a | T2, T3 | 2 | (G11), `geometry.md:109–114` |
| `shortTwo`  | T7b | T4     | 3 | (G11), with `K_{i,Ji} = 0` proved here |
| `optional`  | —   | T10, T11 | — | outside the positive sum (`ties.md:58` last sentence; `placement.md:49`) |

B's T5 (two-cycle of the two roles of one O word) is the theorem `shortTwo_no_pair`.

## Proved (sorry-free)

* `names_card_short`: a cycle of length `≤ 2` with no ordinary row off it carries `≤ 2` names
  (`≤ 1` for a loop) — from INV-0.
* `ctype_one_card`, `ctype_two_card`: class-2 types carry exactly one name, `shortTwo` exactly two;
  `ctype_optional_names`: optional components carry **no** name.
* `pair_not_two_cycle` (Lemma ZD on rows) and `shortTwo_no_pair`: no class-3 component carries a
  pair `{i, Ji}` — for `O` names by Lemma E (`Conv.no_two_cycle`), for `P` names by `CopyEdge`.
* `tieData`: the (M2) tie datum of the components (`TieData`, root `SCCubeDefsTies`), with
  `cls = classOf ∘ ctype`; `tieData_KJ`: **`K_{i,Ji} = 0`** for every name.
* `classification`: every required component is in exactly one class with its name count
  (class 1 by one of four types; class 2 with one name; class 3 with two names and no `J`-pair).
* `jclosed_class1` (**Lemma JC**, derivation B §7 / A Lemma J): every component whose name set is
  nonempty and `J`-closed is of a class-1 type.  `three_names_class1`: `≥ 3` names ⇒ class 1.
* `jclosed_mass_le`: the `J`-closed first-power mass is at most the sum of the four class-1 type
  masses; with `Probe2A2Diag.one_add_jclosed_le_total` this says the `J`-closed components
  (configuration D, the J2 variant) are paid by `H58/H60/H95/H101` and by nothing else.
* `m1Hyp_of_types`: the per-type bounds (each a named source fact, below) give `M1Hyp` for
  `tieData`; `m2_classified`: hence (M2) by the root `TieData.m2`.

## Per-type hypotheses of `m1Hyp_of_types` (each one named step; none implies the conclusion)

* `H58` (`ties.md:58`): `Σ_{rootHit} w·C_*^{#names} ≤ b58`;
* `H60` (`ties.md:60`): `Σ_{fixedRecv} w·C_*^{#names} ≤ b60`;
* `H95` (`geometry.md:95–99`, with `ties.md:56`): `Σ_{longCyc} w·C_*^{#names} ≤ b95`;
* `H101` (`geometry.md:101–106`, with `ties.md:56`; consumes (G9)): `Σ_{shortOff} … ≤ b101`;
* `hb` (`ties.md:11`, the class-1 budget): `b58 + b60 + b95 + b101 ≤ aℰ`;
* `HM3` (`ties.md:58`, "(M3) directly as class 2"): `‖g_{unhitOrd}‖₂ ≤ r3`;
* `HG11g` ((G11) first bound, embedded by `ties.md:56`): `‖g_{shortOne}‖₂ ≤ r7`;
* `hr` (`ties.md:12`): `r3 + r7 ≤ a√ℰ` (stated squared);
* `HG11op`, `HG11hs` ((G11), embedded and summed by `ties.md:56`): `‖K_{shortTwo}‖_{2→2} ≤ a`,
  `‖K_{shortTwo}‖²_HS ≤ a²ℰ`;
* the arrow conventions `Conv` and `CopyEdge` (`Probe2A2Arrows`), and `hreq`: the positive sum
  ranges over required components (`combination.md:105`).
-/

namespace CritFPTAS.Probe2A2

open Finset CritFPTAS.SCCube

/-- Names and their tie `J` (`ties.md:7`). -/
structure NameData (Name Word : Type*) where
  J : Name → Name
  J_invol : ∀ i, J (J i) = i
  J_ne : ∀ i, J i ≠ i
  isP : Name → Prop
  nWord : Name → Word
  nCopy : Name → Bool
  /-- `ties.md:7`: `J` pairs the two roles of an `O` word, in one copy. -/
  J_O : ∀ i, ¬ isP i → nWord (J i) = nWord i ∧ nCopy (J i) = nCopy i
  /-- `ties.md:7`: a `P` name is paired with the identical name in the other copy. -/
  J_P : ∀ i, isP i → nCopy (J i) ≠ nCopy i ∧ isP (J i)

/-- Shapes of a weak component (`ties.md:3`; `geometry.md:60`; `cover.md:50`). -/
inductive Shape (Row : Type*)
  /-- a tree directed into a forecast `root`; `hit`: the root receives at least one arrow -/
  | forecast (root : Row) (hit : Bool)
  /-- trees into a fixed external receiver (wall argument, or a stretch ending on a wall) -/
  | fixed
  /-- a cycle of length one (a scalar arrow into its own preceding stretch, `geometry.md:60`) -/
  | loop (v : Row)
  /-- a cycle of length two -/
  | two (v₁ v₂ : Row)
  /-- a cycle with at least three vertices (scalar or determinant) -/
  | long

/-- The rows on a short cycle. -/
def Shape.cycRows {Row : Type*} [DecidableEq Row] : Shape Row → Finset Row
  | .loop v => {v}
  | .two v₁ v₂ => {v₁, v₂}
  | _ => ∅

/-- The merged component types of derivations A (§4.2) and B (§5). -/
inductive CType
  | rootHit
  | fixedRecv
  | longCyc
  | shortOff
  | unhitOrd
  | shortOne
  | shortTwo
  | optional
  deriving DecidableEq

/-- The (M1) class of a type (`ties.md:9–18`, priority to class 1).  `optional` is mapped to `abs`
only to make `classOf` total; it never occurs in the required list (`hreq`). -/
def classOf : CType → TieClass
  | .unhitOrd => .one
  | .shortOne => .one
  | .shortTwo => .two
  | _ => .abs

/-- The list of weak components of one positive term (both copies). -/
structure CompSys (Name Row Word SetId Comp : Type*) where
  A : ArrowData Row Word SetId
  N : NameData Name Word
  /-- INV-0: a row carries at most one name. -/
  nm : Row → Option Name
  nm_word : ∀ r i, nm r = some i → A.word r = N.nWord i
  nm_copy : ∀ r i, nm r = some i → A.copy r = N.nCopy i
  shape : Comp → Shape Row
  rows : Comp → Finset Row
  w : Comp → ℝ
  w_nonneg : ∀ c, 0 ≤ w c
  root_mem : ∀ c r h, shape c = .forecast r h → r ∈ rows c
  unhit_rows : ∀ c r, shape c = .forecast r false → rows c ⊆ {r}
  two_edges : ∀ c v₁ v₂, shape c = .two v₁ v₂ → A.edge v₁ v₂ ∧ A.edge v₂ v₁
  rows_conn : ∀ c, ∀ r ∈ rows c, ∀ r' ∈ rows c, A.Conn r r'

namespace CompSys

set_option linter.unusedSectionVars false

variable {Name Row Word SetId Comp : Type*} [DecidableEq Name] [DecidableEq Row]
variable (S : CompSys Name Row Word SetId Comp)

/-- The names carried by a component. -/
def names (c : Comp) : Finset Name := (S.rows c).biUnion (fun r => (S.nm r).toFinset)

theorem mem_names {c : Comp} {i : Name} : i ∈ S.names c ↔ ∃ r ∈ S.rows c, S.nm r = some i := by
  simp [names, Option.mem_toFinset]

/-- Some ordinary (named) row lies strictly off the short cycle. -/
def offOrd (c : Comp) : Prop := ∃ r ∈ S.rows c, (S.nm r).isSome ∧ r ∉ (S.shape c).cycRows

open Classical in
/-- The type of a component (a function: the types are exhaustive and disjoint). -/
noncomputable def ctype (c : Comp) : CType :=
  match S.shape c with
  | .forecast _ true => .rootHit
  | .forecast r false => if (S.nm r).isSome then .unhitOrd else .optional
  | .fixed => .fixedRecv
  | .long => if (S.names c).Nonempty then .longCyc else .optional
  | .loop _ => if S.offOrd c then .shortOff else
      if (S.names c).card = 1 then .shortOne else .optional
  | .two _ _ => if S.offOrd c then .shortOff else
      if (S.names c).card = 1 then .shortOne else
      if (S.names c).card = 2 then .shortTwo else .optional

/-- With no ordinary row off a short cycle, all names sit on the cycle. -/
theorem names_sub_cyc {c : Comp} (h : ¬ S.offOrd c) :
    S.names c ⊆ ((S.shape c).cycRows).biUnion (fun r => (S.nm r).toFinset) := by
  intro i hi
  obtain ⟨r, hr, hri⟩ := (S.mem_names).1 hi
  have hrc : r ∈ (S.shape c).cycRows := by
    by_contra hn
    exact h ⟨r, hr, by rw [hri]; rfl, hn⟩
  exact Finset.mem_biUnion.2 ⟨r, hrc, by rw [hri]; exact Option.mem_toFinset.2 rfl⟩

theorem card_toFinset_le (o : Option Name) : o.toFinset.card ≤ 1 := by
  cases o <;> simp

/-- **Name count on short cycles** (INV-0): a loop with no ordinary row off it carries at most one
name, a two-cycle at most two. -/
theorem names_card_short {c : Comp} (h : ¬ S.offOrd c) :
    (∀ v, S.shape c = .loop v → (S.names c).card ≤ 1) ∧
    (∀ v₁ v₂, S.shape c = .two v₁ v₂ → (S.names c).card ≤ 2) := by
  have hsub := S.names_sub_cyc h
  refine ⟨fun v hv => ?_, fun v₁ v₂ hv => ?_⟩
  · rw [hv] at hsub
    simp only [Shape.cycRows, Finset.singleton_biUnion] at hsub
    exact (Finset.card_le_card hsub).trans (card_toFinset_le _)
  · rw [hv] at hsub
    simp only [Shape.cycRows] at hsub
    rw [Finset.biUnion_insert, Finset.singleton_biUnion] at hsub
    calc (S.names c).card ≤ ((S.nm v₁).toFinset ∪ (S.nm v₂).toFinset).card :=
          Finset.card_le_card hsub
      _ ≤ (S.nm v₁).toFinset.card + (S.nm v₂).toFinset.card := Finset.card_union_le _ _
      _ ≤ 1 + 1 := Nat.add_le_add (card_toFinset_le _) (card_toFinset_le _)

/-- An unhit forecast carries exactly the name of its root (if any). -/
theorem names_unhit {c : Comp} {r : Row} (h : S.shape c = .forecast r false) :
    S.names c = (S.nm r).toFinset := by
  have hsub := S.unhit_rows c r h
  have hmem := S.root_mem c r false h
  have hrows : S.rows c = {r} :=
    Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.2 hmem)
  simp [names, hrows]

/-- Class-2 types carry exactly one name. -/
theorem ctype_one_card {c : Comp} (h : classOf (S.ctype c) = .one) : (S.names c).card = 1 := by
  classical
  unfold ctype at h
  split at h
  · cases h
  · rename_i r hr
    split_ifs at h with hs
    · rw [S.names_unhit hr]
      obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hs
      rw [hi]; simp
    · cases h
  · cases h
  · split_ifs at h <;> cases h
  · split_ifs at h with h1 h2
    · cases h
    · exact h2
    · cases h
  · split_ifs at h with h1 h2 h3
    · cases h
    · exact h2
    · cases h
    · cases h

/-- Class-3 components are exactly `shortTwo`. -/
theorem classOf_two_iff (t : CType) : classOf t = .two ↔ t = .shortTwo := by
  cases t <;> simp [classOf]

/-- `shortTwo` components: a two-cycle `v₁ ⇄ v₂` with no ordinary row off it and two names. -/
theorem ctype_shortTwo {c : Comp} (h : S.ctype c = .shortTwo) :
    ∃ v₁ v₂, S.shape c = .two v₁ v₂ ∧ ¬ S.offOrd c ∧ (S.names c).card = 2 := by
  classical
  unfold ctype at h
  split at h
  · cases h
  · split_ifs at h
  · cases h
  · split_ifs at h
  · split_ifs at h
  · rename_i v₁ v₂ hv
    split_ifs at h with h1 h2 h3
    exact ⟨v₁, v₂, hv, h1, h3⟩

/-- Class-3 components carry exactly two names. -/
theorem ctype_two_card {c : Comp} (h : classOf (S.ctype c) = .two) : (S.names c).card = 2 := by
  obtain ⟨_, _, _, _, h2⟩ := S.ctype_shortTwo ((classOf_two_iff _).1 h)
  exact h2

/-- The two names of a `shortTwo` component sit on its two cycle rows. -/
theorem shortTwo_names {c : Comp} (h : S.ctype c = .shortTwo) :
    ∃ v₁ v₂ i j, S.shape c = .two v₁ v₂ ∧ S.nm v₁ = some i ∧ S.nm v₂ = some j ∧
      S.names c = {i, j} ∧ i ≠ j := by
  obtain ⟨v₁, v₂, hv, hoff, hcard⟩ := S.ctype_shortTwo h
  have hsub := S.names_sub_cyc hoff
  rw [hv] at hsub
  simp only [Shape.cycRows] at hsub
  rw [Finset.biUnion_insert, Finset.singleton_biUnion] at hsub
  cases h1 : S.nm v₁ with
  | none =>
      rw [h1] at hsub
      simp only [Option.toFinset_none, Finset.empty_union] at hsub
      have := (Finset.card_le_card hsub).trans (card_toFinset_le _)
      omega
  | some i =>
      cases h2 : S.nm v₂ with
      | none =>
          rw [h2] at hsub
          simp only [Option.toFinset_none, Finset.union_empty] at hsub
          have := (Finset.card_le_card hsub).trans (card_toFinset_le _)
          omega
      | some j =>
          rw [h1, h2] at hsub
          simp only [Option.toFinset_some] at hsub
          have hsub' : S.names c ⊆ {i, j} := by
            intro x hx
            have := hsub hx
            rw [Finset.mem_union, Finset.mem_singleton, Finset.mem_singleton] at this
            rcases this with rfl | rfl
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          have hij : i ≠ j := by
            rintro rfl
            have := Finset.card_le_card hsub'
            simp at this
            omega
          refine ⟨v₁, v₂, i, j, hv, h1, h2, ?_, hij⟩
          exact Finset.eq_of_subset_of_card_le hsub' (by rw [hcard, Finset.card_pair hij])

/-- Optional components carry no name (so leaving them out of the positive sum loses no name). -/
theorem ctype_optional_names {c : Comp} (h : S.ctype c = .optional) : S.names c = ∅ := by
  classical
  unfold ctype at h
  split at h
  · cases h
  · rename_i r hr
    split_ifs at h with hs
    rw [S.names_unhit hr]
    have : S.nm r = none := Option.not_isSome_iff_eq_none.1 hs
    rw [this]; rfl
  · cases h
  · split_ifs at h with hn
    exact Finset.not_nonempty_iff_eq_empty.1 hn
  · rename_i v hv
    split_ifs at h with h1 h2
    have := (S.names_card_short h1).1 v hv
    have h0 : (S.names c).card = 0 := by omega
    exact Finset.card_eq_zero.1 h0
  · rename_i v₁ v₂ hv
    split_ifs at h with h1 h2 h3
    have := (S.names_card_short h1).2 v₁ v₂ hv
    have h0 : (S.names c).card = 0 := by omega
    exact Finset.card_eq_zero.1 h0

/-- **Lemma ZD on rows** (derivation B §3; derivation A E3): two rows carrying a name `i` and its
partner `Ji` never form a two-cycle.  `O` names: Lemma E (`Conv.no_two_cycle`); `P` names: the
partner is in the other copy and arrows do not cross copies (`CopyEdge`). -/
theorem pair_not_two_cycle (hconv : S.A.Conv) (hcopy : S.A.CopyEdge) {x y : Row} {i : Name}
    (hx : S.nm x = some i) (hy : S.nm y = some (S.N.J i)) (hxy : S.A.edge x y)
    (hyx : S.A.edge y x) : False := by
  by_cases hP : S.N.isP i
  · have h1 := S.nm_copy x i hx
    have h2 := S.nm_copy y _ hy
    have h3 := hcopy x y hxy
    exact (S.N.J_P i hP).1 (by rw [← h2, ← h3, h1])
  · have hw : S.A.word x = S.A.word y := by
      rw [S.nm_word x i hx, S.nm_word y _ hy, (S.N.J_O i hP).1]
    have hne : x ≠ y := by
      rintro rfl
      rw [hx] at hy
      exact S.N.J_ne i (Option.some_injective _ hy).symm
    exact hconv.no_two_cycle hw hne ⟨hxy, hyx⟩

/-- **No class-3 component carries a pair `{i, Ji}`** (the zero diagonal, component form). -/
theorem shortTwo_no_pair (hconv : S.A.Conv) (hcopy : S.A.CopyEdge) {c : Comp}
    (h : S.ctype c = .shortTwo) {i : Name} (hi : i ∈ S.names c) (hJi : S.N.J i ∈ S.names c) :
    False := by
  obtain ⟨v₁, v₂, i', j', hv, h1, h2, hn, hij⟩ := S.shortTwo_names h
  obtain ⟨he₁, he₂⟩ := S.two_edges c v₁ v₂ hv
  rw [hn] at hi hJi
  rcases Finset.mem_insert.1 hi with rfl | hi
  · rcases Finset.mem_insert.1 hJi with hJ | hJ
    · exact S.N.J_ne _ hJ
    · rw [Finset.mem_singleton] at hJ
      exact S.pair_not_two_cycle hconv hcopy h1 (by rw [hJ]; exact h2) he₁ he₂
  · rw [Finset.mem_singleton] at hi
    subst hi
    rcases Finset.mem_insert.1 hJi with hJ | hJ
    · exact S.pair_not_two_cycle hconv hcopy h2 (by rw [hJ]; exact h1) he₂ he₁
    · exact S.N.J_ne _ (Finset.mem_singleton.1 hJ)

/-- The (M2) tie datum of the components (root `TieData`), `cls = classOf ∘ ctype`. -/
noncomputable def tieData : TieData Name Comp where
  J := S.N.J
  J_invol := S.N.J_invol
  J_ne := S.N.J_ne
  cls := fun c => classOf (S.ctype c)
  names := S.names
  w := S.w
  w_nonneg := S.w_nonneg
  one_card := fun _ h => S.ctype_one_card h
  two_card := fun _ h => S.ctype_two_card h

variable [Fintype Name] [Fintype Comp] [DecidableEq Comp]

/-- **`K_{i,Ji} = 0`** for the components' tie datum, every name (O and P). -/
theorem tieData_KJ (hconv : S.A.Conv) (hcopy : S.A.CopyEdge) (i : Name) :
    S.tieData.Kmat i (S.tieData.J i) = 0 := by
  classical
  unfold TieData.Kmat
  refine Finset.sum_eq_zero fun c hc => ?_
  obtain ⟨h2, hi, hJi, _⟩ := (Finset.mem_filter.1 hc).2
  exact absurd (S.shortTwo_no_pair hconv hcopy ((classOf_two_iff _).1 h2) hi hJi) id

omit [Fintype Name] [Fintype Comp] [DecidableEq Comp] in
/-- **Classification**: every required component is in exactly one class (a function), with:
class 1 by exactly one of the four class-1 types; class 2 with exactly one name; class 3 with
exactly two names and no pair `{i, Ji}`. -/
theorem classification (hconv : S.A.Conv) (hcopy : S.A.CopyEdge) (c : Comp)
    (hreq : S.ctype c ≠ .optional) :
    (classOf (S.ctype c) = .abs ∧ (S.ctype c = .rootHit ∨ S.ctype c = .fixedRecv ∨
        S.ctype c = .longCyc ∨ S.ctype c = .shortOff)) ∨
    (classOf (S.ctype c) = .one ∧ (S.names c).card = 1) ∨
    (classOf (S.ctype c) = .two ∧ (S.names c).card = 2 ∧
        ∀ i ∈ S.names c, S.N.J i ∉ S.names c) := by
  cases ht : S.ctype c with
  | rootHit => exact Or.inl ⟨rfl, Or.inl rfl⟩
  | fixedRecv => exact Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩
  | longCyc => exact Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩
  | shortOff => exact Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr rfl))⟩
  | unhitOrd => exact Or.inr (Or.inl ⟨rfl, S.ctype_one_card (by rw [ht]; rfl)⟩)
  | shortOne => exact Or.inr (Or.inl ⟨rfl, S.ctype_one_card (by rw [ht]; rfl)⟩)
  | shortTwo =>
      exact Or.inr (Or.inr ⟨rfl, S.ctype_two_card (by rw [ht]; rfl),
        fun i hi hJi => S.shortTwo_no_pair hconv hcopy ht hi hJi⟩)
  | optional => exact absurd ht hreq

omit [Fintype Name] [Fintype Comp] [DecidableEq Comp] in
/-- **Lemma JC** (derivation B §7; derivation A Lemma J): a component whose name set is nonempty
and closed under `J` (it contains both roles of each O word it touches) is of a class-1 type.  It
is never class 2 (one name), never class 3 (`shortTwo_no_pair`), never optional (no names). -/
theorem jclosed_class1 (hconv : S.A.Conv) (hcopy : S.A.CopyEdge) {c : Comp}
    (hne : (S.names c).Nonempty) (hJ : ∀ i ∈ S.names c, S.N.J i ∈ S.names c) :
    S.ctype c = .rootHit ∨ S.ctype c = .fixedRecv ∨ S.ctype c = .longCyc ∨
      S.ctype c = .shortOff := by
  obtain ⟨i, hi⟩ := hne
  have hone : classOf (S.ctype c) ≠ .one := by
    intro h1
    obtain ⟨j, hj⟩ := Finset.card_eq_one.1 (S.ctype_one_card h1)
    have h1' := hj ▸ hi
    have h2' := hj ▸ hJ i hi
    rw [Finset.mem_singleton] at h1' h2'
    exact S.N.J_ne i (h2'.trans h1'.symm)
  cases ht : S.ctype c with
  | rootHit => exact Or.inl rfl
  | fixedRecv => exact Or.inr (Or.inl rfl)
  | longCyc => exact Or.inr (Or.inr (Or.inl rfl))
  | shortOff => exact Or.inr (Or.inr (Or.inr rfl))
  | unhitOrd => exact absurd (by rw [ht]; rfl) hone
  | shortOne => exact absurd (by rw [ht]; rfl) hone
  | shortTwo => exact (S.shortTwo_no_pair hconv hcopy ht hi (hJ i hi)).elim
  | optional =>
      have := S.ctype_optional_names ht
      rw [this] at hi
      exact absurd hi (Finset.notMem_empty i)

omit [Fintype Name] [Fintype Comp] [DecidableEq Comp] in
/-- Components with at least three names are of a class-1 type (derivation B §5). -/
theorem three_names_class1 {c : Comp} (h3 : 3 ≤ (S.names c).card) :
    S.ctype c = .rootHit ∨ S.ctype c = .fixedRecv ∨ S.ctype c = .longCyc ∨
      S.ctype c = .shortOff := by
  cases ht : S.ctype c with
  | rootHit => exact Or.inl rfl
  | fixedRecv => exact Or.inr (Or.inl rfl)
  | longCyc => exact Or.inr (Or.inr (Or.inl rfl))
  | shortOff => exact Or.inr (Or.inr (Or.inr rfl))
  | unhitOrd =>
      have := S.ctype_one_card (c := c) (by rw [ht]; rfl); omega
  | shortOne =>
      have := S.ctype_one_card (c := c) (by rw [ht]; rfl); omega
  | shortTwo =>
      have := S.ctype_two_card (c := c) (by rw [ht]; rfl); omega
  | optional =>
      have := S.ctype_optional_names ht
      rw [this] at h3; simp at h3

/-! ## Per-type totals and (M1) -/

open Classical in
/-- Class-1 total of one type, with `C_*` per name (`ties.md:11`). -/
noncomputable def mass1 (τ : CType) : ℝ :=
  ∑ c ∈ Finset.univ.filter (fun c => S.ctype c = τ), S.w c * tieCstar ^ (S.names c).card

open Classical in
/-- One-name vector of one type. -/
noncomputable def gT (τ : CType) (i : Name) : ℝ :=
  ∑ c ∈ Finset.univ.filter (fun c => S.ctype c = τ ∧ i ∈ S.names c), S.w c

open Classical in
/-- Two-name matrix of the `shortTwo` components, both orientations. -/
noncomputable def KT (i j : Name) : ℝ :=
  ∑ c ∈ Finset.univ.filter (fun c => S.ctype c = .shortTwo ∧ i ∈ S.names c ∧ j ∈ S.names c ∧
    i ≠ j), S.w c

theorem class1Mass_split (hreq : ∀ c, S.ctype c ≠ .optional) :
    S.tieData.class1Mass = S.mass1 .rootHit + S.mass1 .fixedRecv + S.mass1 .longCyc +
      S.mass1 .shortOff := by
  classical
  unfold TieData.class1Mass mass1
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  change (if classOf (S.ctype c) = .abs then S.w c * tieCstar ^ (S.names c).card else 0) = _
  have hc := hreq c
  cases ht : S.ctype c <;> simp [classOf, ht] at hc ⊢

theorem gVec_split (i : Name) :
    S.tieData.gVec i = S.gT .unhitOrd i + S.gT .shortOne i := by
  classical
  unfold TieData.gVec gT
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  change (if classOf (S.ctype c) = .one ∧ i ∈ S.names c then S.w c else 0) = _
  cases S.ctype c <;> simp [classOf]

theorem Kmat_eq_KT (i j : Name) : S.tieData.Kmat i j = S.KT i j := by
  classical
  unfold TieData.Kmat KT
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change (classOf (S.ctype c) = .two ∧ _) ↔ _
  rw [classOf_two_iff]
  rfl

omit [DecidableEq Name] in
/-- Minkowski in `ℓ²`, squared form. -/
theorem sum_sq_add_le (u v : Name → ℝ) (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hu : ∑ i, u i ^ 2 ≤ r ^ 2) (hv : ∑ i, v i ^ 2 ≤ s ^ 2) :
    ∑ i, (u i + v i) ^ 2 ≤ (r + s) ^ 2 := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ u v
  have hsu : Real.sqrt (∑ i, u i ^ 2) ≤ r := by
    calc Real.sqrt (∑ i, u i ^ 2) ≤ Real.sqrt (r ^ 2) := Real.sqrt_le_sqrt hu
      _ = r := Real.sqrt_sq hr
  have hsv : Real.sqrt (∑ i, v i ^ 2) ≤ s := by
    calc Real.sqrt (∑ i, v i ^ 2) ≤ Real.sqrt (s ^ 2) := Real.sqrt_le_sqrt hv
      _ = s := Real.sqrt_sq hs
  have huv : ∑ i, u i * v i ≤ r * s :=
    hcs.trans (mul_le_mul hsu hsv (Real.sqrt_nonneg _) hr)
  have e : ∑ i, (u i + v i) ^ 2 = ∑ i, u i ^ 2 + 2 * ∑ i, u i * v i + ∑ i, v i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  nlinarith

/-- **The `J`-closed first-power mass is paid by the class-1 hypotheses** (packet A2.4): every
`J`-closed component is of a class-1 type (Lemma JC), and `C_* ≥ 1`, so
`Σ_{J-closed} w ≤ Σ_{rootHit, fixedRecv, longCyc, shortOff} w·C_*^{#names}`.  Configuration D
and its variants are `J`-closed `shortOff` components: their first-power total is charged to `H101`
(`geometry.md:101–106`, which consumes (G9)). -/
theorem jclosed_mass_le (hconv : S.A.Conv) (hcopy : S.A.CopyEdge)
    (hreq : ∀ c, S.ctype c ≠ .optional) :
    ∑ c ∈ jClosedComps S.tieData, S.w c ≤
      S.mass1 .rootHit + S.mass1 .fixedRecv + S.mass1 .longCyc + S.mass1 .shortOff := by
  classical
  rw [← S.class1Mass_split hreq]
  unfold TieData.class1Mass
  have hC : (1 : ℝ) ≤ tieCstar := Real.one_le_exp (by norm_num)
  calc ∑ c ∈ jClosedComps S.tieData, S.w c
      ≤ ∑ c ∈ jClosedComps S.tieData, S.w c * tieCstar ^ (S.names c).card :=
        Finset.sum_le_sum fun c _ =>
          le_mul_of_one_le_right (S.w_nonneg c) (one_le_pow₀ hC)
    _ ≤ ∑ c ∈ Finset.univ.filter (fun c => S.tieData.cls c = .abs),
          S.tieData.w c * tieCstar ^ (S.tieData.names c).card := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun c _ _ =>
          mul_nonneg (S.w_nonneg c) (pow_nonneg (le_trans zero_le_one hC) _)
        intro c hc
        obtain ⟨-, hne, hJ⟩ := Finset.mem_filter.1 hc
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        change classOf (S.ctype c) = .abs
        rcases S.jclosed_class1 hconv hcopy hne hJ with h | h | h | h <;> rw [h] <;> rfl

/-- **(M1) from the per-type bounds.**  The hypotheses are the named source facts listed in the
module docstring; the zero diagonal and the class/name-count structure are proved. -/
theorem m1Hyp_of_types (hconv : S.A.Conv) (hcopy : S.A.CopyEdge)
    (hreq : ∀ c, S.ctype c ≠ .optional)
    (a E b58 b60 b95 b101 r3 r7 : ℝ) (ha0 : 0 < a) (ha : a ≤ 1 / 2) (hE : 1 ≤ E)
    (H58 : S.mass1 .rootHit ≤ b58) (H60 : S.mass1 .fixedRecv ≤ b60)
    (H95 : S.mass1 .longCyc ≤ b95) (H101 : S.mass1 .shortOff ≤ b101)
    (hb : b58 + b60 + b95 + b101 ≤ a * E)
    (hr3 : 0 ≤ r3) (hr7 : 0 ≤ r7)
    (HM3 : ∑ i, S.gT .unhitOrd i ^ 2 ≤ r3 ^ 2) (HG11g : ∑ i, S.gT .shortOne i ^ 2 ≤ r7 ^ 2)
    (hr : (r3 + r7) ^ 2 ≤ a ^ 2 * E)
    (HG11op : ∀ x y : Name → ℝ, ∑ i, ∑ j, x i * S.KT i j * y j ≤
      a * Real.sqrt (∑ i, x i ^ 2) * Real.sqrt (∑ j, y j ^ 2))
    (HG11hs : ∑ i, ∑ j, S.KT i j ^ 2 ≤ a ^ 2 * E) :
    S.tieData.M1Hyp a E where
  ha0 := ha0
  ha := ha
  hE := hE
  class1 := by rw [S.class1Mass_split hreq]; linarith
  class2 := by
    simp_rw [S.gVec_split]
    exact (sum_sq_add_le _ _ r3 r7 hr3 hr7 HM3 HG11g).trans hr
  opnorm := by simp_rw [S.Kmat_eq_KT]; exact HG11op
  hs := by simp_rw [S.Kmat_eq_KT]; exact HG11hs
  KJ := S.tieData_KJ hconv hcopy

/-- **(M2) for the classified components** (instantiation of the root `TieData.m2`). -/
theorem m2_classified (hconv : S.A.Conv) (hcopy : S.A.CopyEdge)
    (hreq : ∀ c, S.ctype c ≠ .optional)
    (a E b58 b60 b95 b101 r3 r7 : ℝ) (ha0 : 0 < a) (ha : a ≤ 1 / 2) (hE : 1 ≤ E)
    (H58 : S.mass1 .rootHit ≤ b58) (H60 : S.mass1 .fixedRecv ≤ b60)
    (H95 : S.mass1 .longCyc ≤ b95) (H101 : S.mass1 .shortOff ≤ b101)
    (hb : b58 + b60 + b95 + b101 ≤ a * E)
    (hr3 : 0 ≤ r3) (hr7 : 0 ≤ r7)
    (HM3 : ∑ i, S.gT .unhitOrd i ^ 2 ≤ r3 ^ 2) (HG11g : ∑ i, S.gT .shortOne i ^ 2 ≤ r7 ^ 2)
    (hr : (r3 + r7) ^ 2 ≤ a ^ 2 * E)
    (HG11op : ∀ x y : Name → ℝ, ∑ i, ∑ j, x i * S.KT i j * y j ≤
      a * Real.sqrt (∑ i, x i ^ 2) * Real.sqrt (∑ j, y j ^ 2))
    (HG11hs : ∑ i, ∑ j, S.KT i j ^ 2 ≤ a ^ 2 * E) (F : Finset Name) :
    S.tieData.total F ≤ tieCstar ^ F.card * Real.exp (4 * a * E) :=
  S.tieData.m2 a E (S.m1Hyp_of_types hconv hcopy hreq a E b58 b60 b95 b101 r3 r7 ha0 ha hE
    H58 H60 H95 H101 hb hr3 hr7 HM3 HG11g hr HG11op HG11hs) F

end CompSys

end CritFPTAS.Probe2A2
