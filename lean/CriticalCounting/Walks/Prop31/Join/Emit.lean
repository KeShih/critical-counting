import CriticalCounting.Walks.Prop31.Join.JoinId

/-!
# Join/Emit: Lemma 8.1 as a hypothesis, and the ordered-deletion emission rule along a word

Paper (`critical-counting-walks.tex`, §8), Lemma 8.1 (Ordered deletions):

> Take a simple word `(X_j)` with `b(N_all) ≤ S` satisfying Lemma 5.2 for the inverse polynomial
> chosen below. At each index emit a subset of `N_j` containing `X_j`. For a directed query at `y`
> use a common fixed prior, the earlier emissions, and possibly extra sites of `N_j`. Write `U_j` for
> the lifted change of its angle on also deleting `z_j ∈ N_j`. Let `h_j` be the Green entry from `y`
> to `z_j` after the fixed deletions at this index, before adding `z_j` and ignoring `U`. A blocked
> endpoint gives zero. Under (eq:trial) within the prior range described above,
> `Σ_j ‖U_j u‖²/(h_j + δ) ⪯ ‖u‖²` (eq:sharing). We may retain any subset of indices with their
> original earlier emissions.

and from its proof: "Hence (eq:back) bounds each individual summand by `C‖u‖²` without the
partition assumption." In "Joining two paths": "For a fixed word the sum of `A_p` over its admitted
splits is bounded by (eq:sharing). Its earlier emissions are those of the word through the departure
just before the split."

Blueprint B3 §7, **P-8.1**: `Σ_{j ∈ J} ‖U_j u‖²/(h_j+δ) ≤ P₈‖u‖²` for a good simple word (legality not
needed), any emission rule `X_j ∈ E_j ⊆ N_j`, extra sites `X'_j ⊆ N_j`, targets `z_j ∈ N_j`, any
retained `J`; individual bound `‖U_j u‖² ≤ C_I(h_j + e^{-10L⁴})‖u‖²`.

## Lean

Lane L8 (`Walks/Prop31/Sec8`, Lemma 8.1) has no statement yet, so Lemma 8.1 enters as the explicit
hypothesis **`Lemma81Hyp`** (to be discharged at assembly from L8's `lemma81`):

* the operator side is abstract: `Uf D z` stands for `‖(Ỹ^{D ∪ {z}}_y − Ỹ^D_y) u‖²` (the lifted change
  of the directed angle at the fixed query `y` on also deleting `z`, prior `D`, fixed test vector `u`,
  either sign of lift); `M = P₈‖u‖²`, `CI = C_I‖u‖²`, `ε = e^{-10L⁴}`;
* words are forward lists `X = [X_0, …, X_m]` (vertex-simple adjacency chains of `G`);
  `prior Dc E X' j = Dc ∪ ⋃_{i<j} E_i ∪ X'_j` is the fixed prior at index `j`;
  `h_j = resG G d (univ ∖ prior_j) y (z_j)` (Green entry in `G[V ∖ prior_j]`, `0` if blocked);
* `GoodW` (for (eq:sharing): `b(N_all) ≤ S`, the Lemma 5.2 partition, and the prior range) and
  `GoodI` (for the individual bound: `b(N_all) ≤ S` and the prior range) are abstract predicates on
  words, supplied by the assembler; the common prior `Dc` is fixed in the hypothesis.

The second half instantiates Lemma 8.1 along a joined word `ω` (head first, `X = ω.reverse`):

* `emitAlong P s₀ ω j`: `X_j` together with what the departure from `X_j` erases in the prefix tree
  (`S_j ∖ S_{j+1}`, the departing pivot and its earlier slot neighbours) whenever `ω_{≤j+1}` is a
  tree word, and just `{X_j}` otherwise; `emitAlong_ok`: it is an emission rule.
* **`prior_emitAlong`** ("its earlier emissions are those of the word through the departure just
  before the split"): if `p = ⟨k, w⟩` is a tree word with vertex list `ω_{≤k}`, then
  `(D₀ ∪ (V ∖ s₀.S)) ∪ ⋃_{j<k} E_j = V ∖ (S_p ∖ D₀)`, the complement of the residual set of `p`.
* `sharing_splits`: for a `GoodW` joined word, `Σ_{p ∈ splits ω, Q p} A_p ≤ M`
  with `A_p = Uf(V ∖ (S_p∖D₀), v_p)/(h_p + δ)`, for every retained predicate `Q`.
* `individual_tree`: the individual bound at a tree word `p` with `GoodI (vlist p).reverse`:
  `Uf(V ∖ (S_p∖D₀), v_p) ≤ CI (h_p + ε)`.

Here the common prior of Lemma 8.1 is `Dc = D₀ ∪ (V ∖ s₀.S)` (for the blueprint's `s₀.S = univ` it
is `D₀`).

## Deviations

* `Lemma81Hyp` is a hypothesis (L8 not available); its fields are B3 §7's P-8.1 with the
  admissibility bookkeeping folded into the predicates `GoodW`, `GoodI`.
* Port injectivity (`PortInj`) is used to identify the emissions (unique tree word per prefix).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Prop31.Join

open Finset CriticalCounting CriticalCounting.Walks.HardCore
open CriticalCounting.HardCore.Walk CriticalCounting.HardCore.Geometry

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-! ### Lemma 8.1 as a hypothesis -/

variable (G) in
/-- Closed neighbourhood `N[v]`. -/
def cnbhd (v : V) : Finset V := insert v (G.neighborFinset v)

/-- The fixed prior at index `j`: common prior, earlier emissions, extra sites. -/
def prior (Dc : Finset V) (E X' : ℕ → Finset V) (j : ℕ) : Finset V :=
  Dc ∪ (range j).biUnion E ∪ X' j

variable (G) in
/-- An emission rule with extra sites and targets for the word `X`: `X_j ∈ E_j ⊆ N_j`,
`X'_j ⊆ N_j`, `z_j ∈ N_j`. -/
def EmitOK (X : List V) (E X' : ℕ → Finset V) (z : ℕ → V) : Prop :=
  ∀ j (hj : j < X.length), X[j] ∈ E j ∧ E j ⊆ cnbhd G X[j] ∧ X' j ⊆ cnbhd G X[j] ∧
    z j ∈ cnbhd G X[j]

variable (G d) in
/-- **Lemma 8.1 (eq:sharing) with the individual bound**, B3 §7 P-8.1, for the directed query at
`y` with common prior `Dc`, as an explicit hypothesis. `Uf D z = ‖(Ỹ^{D∪{z}}_y − Ỹ^D_y)u‖²`,
`M = P₈‖u‖²`, `CI = C_I‖u‖²`, `ε = e^{-10L⁴}`. -/
structure Lemma81Hyp (Uf : Finset V → V → ℝ) (GoodI GoodW : List V → Prop) (Dc : Finset V)
    (y : V) (δ ε CI M : ℝ) : Prop where
  /-- the individual bound (proof of Lemma 8.1, first paragraph; B3 S8.12) -/
  individual : ∀ X : List V, X.Nodup → X.IsChain G.Adj → GoodI X →
    ∀ (E X' : ℕ → Finset V) (z : ℕ → V), EmitOK G X E X' z → ∀ j < X.length,
      Uf (prior Dc E X' j) (z j) ≤ CI * (resG G d (univ \ prior Dc E X' j) y (z j) + ε)
  /-- (eq:sharing), any retained set of indices (B3 S8.11) -/
  sharing : ∀ X : List V, X.Nodup → X.IsChain G.Adj → GoodW X →
    ∀ (E X' : ℕ → Finset V) (z : ℕ → V), EmitOK G X E X' z → ∀ J ⊆ range X.length,
      ∑ j ∈ J, Uf (prior Dc E X' j) (z j) / (resG G d (univ \ prior Dc E X' j) y (z j) + δ) ≤ M

/-! ### The ordered-deletion emission rule along a word -/

variable (P : PortNumbering G d) (s₀ : HState V d)

/-- Tree words of length `j` whose vertex list is the initial segment `ω_{≤j}` of `ω`. -/
def pw (ω : List V) (j : ℕ) : Finset (Word d j) :=
  univ.filter fun w => Live P s₀ j w ∧ vlist P s₀ j w = ω.drop (ω.length - 1 - j)

/-- The emission at index `j` along `ω` (head first, `X = ω.reverse`): `X_j` and what the departure
from `X_j` erases in the prefix tree (nothing more if `ω_{≤j+1}` is not a tree word). -/
def emitAlong (ω : List V) (j : ℕ) : Finset V :=
  insert (ω.reverse.getD j s₀.x)
    ((pw P s₀ ω (j + 1)).biUnion fun w => (stOf P s₀ j (Fin.init w)).S \ (stOf P s₀ (j + 1) w).S)

variable {P s₀}

lemma reverse_getD_eq {ω : List V} {j : ℕ} (hj : j < ω.length) (a : V) :
    ω.reverse.getD j a = ω[ω.length - 1 - j] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hj), Option.getD_some,
    List.getElem_reverse]

/-- The last vertex of a tree word with vertex list `ω_{≤k}` is `X_k`. -/
lemma vx_eq_of_vlist {ω : List V} {k : ℕ} {w : Word d k}
    (hv : vlist P s₀ k w = ω.drop (ω.length - 1 - k)) (hk : k < ω.length) :
    (stOf P s₀ k w).x = ω.reverse.getD k s₀.x := by
  have h := vlist_head (P := P) (s₀ := s₀) k w
  rw [hv, List.head?_drop, List.getElem?_eq_getElem (by omega)] at h
  rw [reverse_getD_eq hk, Option.some.inj h]

lemma lt_of_mem_pw {ω : List V} {j : ℕ} {w : Word d j} (hw : w ∈ pw P s₀ ω j) : j < ω.length := by
  have h := congrArg List.length (mem_filter.mp hw).2.2
  rw [length_vlist, List.length_drop] at h
  omega

lemma init_mem_pw {ω : List V} {j : ℕ} {w : Word d (j + 1)} (hw : w ∈ pw P s₀ ω (j + 1)) :
    Fin.init w ∈ pw P s₀ ω j := by
  have hj := lt_of_mem_pw hw
  obtain ⟨-, hl, hv⟩ := mem_filter.mp hw
  refine mem_filter.mpr ⟨mem_univ _, live_init hl, ?_⟩
  have : vlist P s₀ j (Fin.init w) = (vlist P s₀ (j + 1) w).tail := by rw [vlist_succ]; rfl
  rw [this, hv, List.tail_drop]
  congr 1; omega

lemma pw_eq_singleton (hinj : PortInj P) {ω : List V} {j : ℕ} {w : Word d j}
    (hw : w ∈ pw P s₀ ω j) : pw P s₀ ω j = {w} := by
  ext w'
  simp only [mem_singleton]
  constructor
  · intro hw'
    obtain ⟨-, hl', hv'⟩ := mem_filter.mp hw'
    obtain ⟨-, hl, hv⟩ := mem_filter.mp hw
    exact vlist_inj hinj hl' hl (hv'.trans hv.symm)
  · rintro rfl; exact hw

/-- `emitAlong` is an emission rule (`X_j ∈ E_j ⊆ N[X_j]`), with no extra sites and targets `X_j`. -/
lemma emitAlong_ok (ω : List V) :
    EmitOK G ω.reverse (emitAlong P s₀ ω) (fun _ => ∅) (fun j => ω.reverse.getD j s₀.x) := by
  intro j hj
  have hX : ω.reverse.getD j s₀.x = ω.reverse[j] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  have hcn : ω.reverse[j] ∈ cnbhd G ω.reverse[j] := mem_insert_self _ _
  refine ⟨?_, ?_, empty_subset _, by show ω.reverse.getD j s₀.x ∈ _; rw [hX]; exact hcn⟩
  · rw [emitAlong, hX]; exact mem_insert_self _ _
  · intro a ha
    rw [emitAlong, mem_insert] at ha
    rcases ha with rfl | ha
    · rw [hX]; exact hcn
    · obtain ⟨w, hw, ha⟩ := mem_biUnion.mp ha
      have hl := (mem_filter.mp hw).2.1
      have hi := init_mem_pw hw
      have hx := vx_eq_of_vlist (mem_filter.mp hi).2.2 (lt_of_mem_pw hi)
      have := sdiff_stOf_succ_sub hl ha
      rw [hx, hX] at this
      exact this

/-- **"Its earlier emissions are those of the word through the departure just before the
split"**: for a tree word `w` of length `k` with vertex list `ω_{≤k}`, the common prior
`D₀ ∪ (V ∖ s₀.S)` with the emissions `E_0, …, E_{k−1}` along `ω` is the complement of the
residual set `S_w ∖ D₀`. -/
theorem prior_emitAlong (hinj : PortInj P) (D₀ : Finset V) (ω : List V) :
    ∀ (k : ℕ) (w : Word d k), Live P s₀ k w → vlist P s₀ k w = ω.drop (ω.length - 1 - k) →
      k < ω.length →
      D₀ ∪ (univ \ s₀.S) ∪ (range k).biUnion (emitAlong P s₀ ω) = univ \ ((stOf P s₀ k w).S \ D₀)
  | 0, w, _, _, _ => by
    ext a; simp [stOf_zero]; tauto
  | k + 1, w, hl, hv, hk => by
    have hli := live_init hl
    have hvi : vlist P s₀ k (Fin.init w) = ω.drop (ω.length - 1 - k) := by
      have : vlist P s₀ k (Fin.init w) = (vlist P s₀ (k + 1) w).tail := by rw [vlist_succ]; rfl
      rw [this, hv, List.tail_drop]; congr 1; omega
    have ih := prior_emitAlong hinj D₀ ω k (Fin.init w) hli hvi (by omega)
    have hw : w ∈ pw P s₀ ω (k + 1) := mem_filter.mpr ⟨mem_univ _, hl, hv⟩
    have hEk : emitAlong P s₀ ω k = insert (stOf P s₀ k (Fin.init w)).x
        ((stOf P s₀ k (Fin.init w)).S \ (stOf P s₀ (k + 1) w).S) := by
      rw [emitAlong, pw_eq_singleton hinj hw, singleton_biUnion,
        vx_eq_of_vlist hvi (by omega)]
    have hsub := stOf_succ_sub hl
    rw [range_add_one, biUnion_insert, hEk]
    ext a
    have iha := Finset.ext_iff.mp ih a
    simp only [mem_union, mem_sdiff, mem_univ, true_and, mem_insert] at iha ⊢
    have hs : a ∈ (stOf P s₀ (k + 1) w).S →
        a ∈ (stOf P s₀ k (Fin.init w)).S ∧ a ≠ (stOf P s₀ k (Fin.init w)).x := by
      intro h; have := hsub h; exact ⟨mem_of_mem_erase this, ne_of_mem_erase this⟩
    generalize (a ∈ (range k).biUnion (emitAlong P s₀ ω)) = B at iha ⊢
    tauto

/-! ### Lemma 8.1 along joined words and at tree words -/

variable {Uf : Finset V → V → ℝ} {GoodI GoodW : List V → Prop} {D₀ : Finset V} {y : V}
  {δ ε CI M : ℝ}

lemma univ_sdiff_univ_sdiff (s : Finset V) : univ \ (univ \ s) = s := by
  ext a; simp

/-- The prior of Lemma 8.1 along `ω` at the position of an admitted split `p`. -/
lemma prior_at_split (hinj : PortInj P) {ω : List V} {p : Σ t, Word d t}
    (hp : p ∈ splits P s₀ D₀ ω) :
    prior (D₀ ∪ (univ \ s₀.S)) (emitAlong P s₀ ω) (fun _ => ∅) p.1 = univ \ resSet P s₀ D₀ p ∧
      ω.reverse.getD p.1 s₀.x = vx P s₀ p := by
  obtain ⟨hk, hl, hv, -⟩ := mem_splits.mp hp
  refine ⟨?_, (vx_eq_of_vlist hv hk).symm⟩
  rw [prior, union_empty, prior_emitAlong hinj D₀ ω p.1 p.2 hl hv hk, resSet]

/-- **(eq:sharing) along a joined word**: for a `GoodW` simple path `ω` from `x` to `y` and any
retained predicate `Q`, `Σ_{p ∈ splits ω, Q p} Uf(V∖(S_p∖D₀), v_p)/(h_p + δ) ≤ M`
(`h_p = G_{S_p∖D₀}(v_p, y)`). -/
theorem sharing_splits (hinj : PortInj P)
    (hH : Lemma81Hyp G d Uf GoodI GoodW (D₀ ∪ (univ \ s₀.S)) y δ ε CI M)
    {ω : List V} (hω : ω ∈ pathsIn G univ s₀.x y) (hg : GoodW ω.reverse)
    (Q : (Σ t, Word d t) → Prop) [DecidablePred Q] :
    ∑ p ∈ (splits P s₀ D₀ ω).filter Q,
        Uf (univ \ resSet P s₀ D₀ p) (vx P s₀ p) / (resG G d (resSet P s₀ D₀ p) (vx P s₀ p) y + δ)
      ≤ M := by
  obtain ⟨hSP, -, -, -⟩ := mem_pathsIn.mp hω
  obtain ⟨-, hnd, hch⟩ := mem_SP.mp hSP
  have hJ : ((splits P s₀ D₀ ω).filter Q).image (fun p => p.1) ⊆ range ω.reverse.length := by
    intro j hj
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hj
    simpa using (mem_splits.mp (mem_filter.mp hp).1).1
  have h := hH.sharing ω.reverse (List.nodup_reverse.mpr hnd)
    (List.isChain_reverse.mpr (hch.imp fun _ _ h => h.symm)) hg _ _ _ (emitAlong_ok (P := P) (s₀ := s₀) ω) _ hJ
  rw [sum_image (fun p hp q hq hpq =>
    splits_fst_inj hinj (mem_filter.mp hp).1 (mem_filter.mp hq).1 hpq)] at h
  refine le_of_eq_of_le (sum_congr rfl fun p hp => ?_) h
  obtain ⟨h1, h2⟩ := prior_at_split (D₀ := D₀) hinj (mem_filter.mp hp).1
  simp only [h1, h2, univ_sdiff_univ_sdiff, resG_symm (W := resSet P s₀ D₀ p) (vx P s₀ p) y]

/-- **The individual bound at a tree word** `p` with `GoodI (vlist p).reverse`:
`Uf(V∖(S_p∖D₀), v_p) ≤ CI (h_p + ε)`. -/
theorem individual_tree (hinj : PortInj P)
    (hH : Lemma81Hyp G d Uf GoodI GoodW (D₀ ∪ (univ \ s₀.S)) y δ ε CI M)
    {p : Σ t, Word d t} (hp : p ∈ tree P s₀) (hg : GoodI (vlist P s₀ p.1 p.2).reverse) :
    Uf (univ \ resSet P s₀ D₀ p) (vx P s₀ p)
      ≤ CI * (resG G d (resSet P s₀ D₀ p) (vx P s₀ p) y + ε) := by
  have hl := mem_tree.mp hp
  set ω := vlist P s₀ p.1 p.2 with hω
  have hlen : ω.length = p.1 + 1 := length_vlist _ _
  have hv : vlist P s₀ p.1 p.2 = ω.drop (ω.length - 1 - p.1) := by
    rw [hlen, show p.1 + 1 - 1 - p.1 = 0 by omega, List.drop_zero]
  have hk : p.1 < ω.length := by omega
  have h := hH.individual ω.reverse (List.nodup_reverse.mpr (vlist_nodup hl))
    (List.isChain_reverse.mpr ((vlist_chain hl).imp fun _ _ h => h.symm)) hg _ _ _
    (emitAlong_ok (P := P) (s₀ := s₀) ω) p.1 (by simpa using hk)
  have h1 : prior (D₀ ∪ (univ \ s₀.S)) (emitAlong P s₀ ω) (fun _ => ∅) p.1
      = univ \ resSet P s₀ D₀ p := by
    rw [prior, union_empty, prior_emitAlong hinj D₀ ω p.1 p.2 hl hv hk, resSet]
  have h2 : ω.reverse.getD p.1 s₀.x = vx P s₀ p := (vx_eq_of_vlist hv hk).symm
  simp only [h1, h2, univ_sdiff_univ_sdiff] at h
  rwa [resG_symm (W := resSet P s₀ D₀ p) (vx P s₀ p) y]

end CriticalCounting.Walks.Prop31.Join
