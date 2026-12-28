import CritFPTAS.SCForestDefsNodes
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# SC-FOREST node [F9-F10] `f10_of_f8` (obligation `scforest`, deterministic given (F8))

Frozen statement: `lean/CritFPTAS/SCForestNodes.lean` (v2, sha256
`6005caab99ed8b21fa952415ff9160879c7a110907d3e8b8242833a15d51fcdb`), line 270,
`theorem f10_of_f8 {d : ℕ} (hd : 2 ≤ d) (hF8 : F8Stmt d) : F10Stmt d`; the propositions `F8Stmt`,
`F10Stmt` and the quantities `fullW`, `obsSum`, `ObsPair`, `Obstructed`, `armAt`, `prefixAt` are in
`SCForestDefsNodes.lean` / `SCForestDefs.lean` (sha256 `25dc9a09…69b8` / `224dad5a…cf9d`).
Proved here as `N.f10_of_f8` (plan name, report §11.2; `gen_final.py` uses `N.f10_of_f8 hd hF8`) and
`f10_of_f8_proof` (task name), both with the verbatim type. No `may_assume` hypotheses: `hF8` is
the frozen binder.

Source (forest.md §3, Lemma 3 and (F10)). The proof uses (F8) once, at the final prefix `P_t`, for
one breadth-first forest of the final tree (`exists_bfsForest`), with the same charge `Z`; the rest
is deterministic.

## Proof

Fix the final prefix `l = P_t` (a simple path: `bare_path_mass_spec`), a breadth-first forest
`part` of `G[S]` from `V(l)`, and an obstructed pair `(e, r)` with its witness: a time `j`, an old
forest `parj` from `V(P_j)`, an endpoint `x` of `e`, an arm length `k ≤ r_j(x)` and an old chord
`f ≠ e` containing the arm vertex `z = armAt x k`.

1. **Transport** (`f10_Tr`, `f10_tr_exists`): every old chord `e` goes to a new chord `e*` after
   inspecting `a` old parent edges ("Leave common chords fixed. Otherwise `e` is a new tree edge
   directed `x→y`. Look at the old parent edge of `x` …"). The new tree's outgoing map is
   `f10_out` (spine successor `f10_next` on `l`, parent off it). Proved: `e*` is a new chord,
   `r_t(e*) + a ≤ r_j(e) + 1`, and every endpoint of `e` is within `a + 1` of an endpoint of `e*`.
2. **Recovery and injectivity** (`f10_tr_rec`, `f10_tr_inj`): `e = e*` or `e` is read off the new
   tree from an endpoint of `e*` and `a` (so `e ∈ f10_rec e* a`, at most 3 edges); for the same pair
   of trees, distinct old chords have distinct images.
3. **Charging** (`f10_slot`): transport `e ↦ (e*, a)` and `f ↦ (f*, b)`. The images are distinct and
   within `a + b + k + 2`. If `b + k ≤ 5a + 10`, charge to `(e*, a)`: `e*` is crowded at scale
   `6a + 12`, `e ∈ f10_rec e* a` and `r ≥ r_t(e*) + a − 1`. Otherwise charge to `(f*, b, k)`:
   `f*` is crowded at scale `2(b+k)+1`, `e` has an endpoint `x` reachable in exactly `k` steps from
   an endpoint of an edge of `f10_rec f* b` (`f10_EB`, at most `6(d+1)^{k+1}` edges, from
   `GS_degree_le`), and `r ≥ r_t(f*) + b + k − 2` (since `r_j(f) ≤ r_j(z) = r_j(x) − k` and
   `r_j(x) ≤ r + 1`). (This merges the source's two steps "(F9) applied to `(f,s)`" and the two
   cases of Lemma 3 into one charging; the scale `h` of Lemma 3 is the arm length `k`.)
4. **Summation** (`f10_obs_le`): each slot receives at most `C d^{-2a} d^{-2 r_t(e*)}` resp.
   `C (d+1)^k d^{-2(b+k)} d^{-2 r_t(f*)}` (geometric sums over `r`, `f10_geo`), so the total is at
   most `Σ_a C d^{-2a} W_{6a+12}(t) + Σ_{b,k} C (d+1)^k d^{-2(b+k)} W_{2(b+k)+1}(t)`. With
   `W_h(t) ≤ M (h+1)^A` and `(d+1)/d² ≤ 3/4` the series are bounded by constants depending only on
   `d, A` (`f10_polygeo`, summability of `n^A q^n`).
5. **The node** (`f10_of_f8`): constants first (`c`, `C₁` of (F8), `K·C₂`), the same charge `Z`.

Reused: SCF `exists_bfsForest`, `IsBFSForest`, `fullChords`, `fullW`, `obsSum`, `ObsPair`, `armAt`,
`prefixAt`; SC-GREEN `bare_path_mass_spec` (the bare path is `Nodup`); `DirectedProblem.GS_degree_le`;
Mathlib `geom_sum_Ico_le_of_lt_one`, `summable_pow_mul_geometric_of_norm_lt_one`,
`summable_geometric_of_lt_one`, `Summable.of_nonneg_of_le`, `Summable.sum_le_tsum`,
`Finset.sum_comm`, `Finset.sum_product`, `Finset.sum_mul_sum`, `Finset.single_le_sum`,
`Finset.card_biUnion_le`, `Finset.card_image_le`, `Nat.find`, `SimpleGraph.Walk` (`append`,
`reverse`, `concat`), `Sym2.eq_iff`, `List.infix_cons_iff`, `List.drop_suffix`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCForest
namespace N

open Finset Walks SimpleGraph SCGreen

section basic

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-! ### Depth and rootedness -/

lemma f10_rooted_mono {X Y : Finset V} (hXY : X ⊆ Y) {x : V} (h : Rooted G X x) :
    Rooted G Y x := by
  obtain ⟨i, hi, hr⟩ := h
  exact ⟨i, hXY hi, hr⟩

lemma f10_rooted_adj {X : Finset V} {x y : V} (hxy : G.Adj x y) (hy : Rooted G X y) :
    Rooted G X x := by
  obtain ⟨i, hi, hr⟩ := hy
  exact ⟨i, hi, hxy.reachable.trans hr⟩

lemma f10_depth_spec {X : Finset V} {x : V} (hx : Rooted G X x) :
    ∃ i ∈ X, ∃ p : G.Walk x i, p.length = depth G X x := by
  obtain ⟨i₀, hi₀, hr⟩ := hx
  have hne : {r : ℕ | ∃ i ∈ X, ∃ p : G.Walk x i, p.length = r}.Nonempty :=
    ⟨_, i₀, hi₀, hr.some, rfl⟩
  exact Nat.sInf_mem hne

lemma f10_depth_le {X : Finset V} {x i : V} (hi : i ∈ X) (p : G.Walk x i) :
    depth G X x ≤ p.length :=
  Nat.sInf_le ⟨i, hi, p, rfl⟩

lemma f10_depth_adj {X : Finset V} {x y : V} (hxy : G.Adj x y) (hy : Rooted G X y) :
    depth G X x ≤ depth G X y + 1 := by
  obtain ⟨i, hi, p, hp⟩ := f10_depth_spec hy
  have := f10_depth_le hi (Walk.cons hxy p)
  simp only [Walk.length_cons, hp] at this
  exact this

lemma f10_depth_mono {X Y : Finset V} (hXY : X ⊆ Y) {x : V} (hx : Rooted G X x) :
    depth G Y x ≤ depth G X x := by
  obtain ⟨i, hi, p, hp⟩ := f10_depth_spec hx
  rw [← hp]
  exact f10_depth_le (hXY hi) p

lemma f10_mem_of_depth_zero {X : Finset V} {x : V} (hx : Rooted G X x)
    (h0 : depth G X x = 0) : x ∈ X := by
  obtain ⟨i, hi, p, hp⟩ := f10_depth_spec hx
  rw [h0] at hp
  rw [Walk.eq_of_length_eq_zero hp]
  exact hi

lemma f10_depth_mem {X : Finset V} {x : V} (hx : x ∈ X) : depth G X x = 0 :=
  Nat.le_zero.1 (f10_depth_le hx Walk.nil)

/-- A vertex with a parent: adjacent, one level higher, off the roots, rooted. -/
lemma f10_par_some {X : Finset V} {par : V → Option V} (hpar : IsBFSForest G X par) {x y : V}
    (h : par x = some y) :
    G.Adj x y ∧ depth G X y + 1 = depth G X x ∧ x ∉ X ∧ Rooted G X x := by
  have hn : ¬ (x ∈ X ∨ ¬ Rooted G X x) := fun hc => by
    rw [(hpar x).2 hc] at h
    cases h
  simp only [not_or, not_not] at hn
  obtain ⟨y', hy', hadj, hd⟩ := (hpar x).1 ⟨hn.2, hn.1⟩
  rw [h] at hy'
  cases hy'
  exact ⟨hadj, hd, hn.1, hn.2⟩

/-- One step down the parent map (`par y` or `y` itself). -/
def f10_it (par : V → Option V) (y : V) : V := (par y).getD y

/-- **The descending arm**: from a rooted vertex, `m ≤ r(x)` parent steps form a walk of length
`m` and lower the depth by `m`. -/
lemma f10_arm {X : Finset V} {par : V → Option V} (hpar : IsBFSForest G X par) {x : V}
    (hx : Rooted G X x) : ∀ m, m ≤ depth G X x →
    ∃ W : G.Walk x ((f10_it par)^[m] x), W.length = m ∧
      depth G X ((f10_it par)^[m] x) + m = depth G X x ∧ Rooted G X ((f10_it par)^[m] x)
  | 0, _ => ⟨Walk.nil, rfl, by simp, hx⟩
  | m + 1, hm => by
    obtain ⟨W, hW, hd, hr⟩ := f10_arm hpar hx m (by omega)
    have hyX : (f10_it par)^[m] x ∉ X := fun h => by
      rw [f10_depth_mem h] at hd
      omega
    obtain ⟨p, hp, hadj, hdp⟩ := (hpar ((f10_it par)^[m] x)).1 ⟨hr, hyX⟩
    have hit : (f10_it par)^[m + 1] x = p := by
      rw [Function.iterate_succ_apply', f10_it, hp]
      rfl
    rw [hit]
    refine ⟨W.concat hadj, by simp [hW], by omega, f10_rooted_adj hadj.symm hr⟩

/-! ### Edge depth -/

lemma f10_edgeDepth_le {X : Finset V} {e : Sym2 V} {v : V} (hv : v ∈ e) :
    edgeDepth G X e ≤ depth G X v := by
  induction e using Sym2.ind with
  | _ x y =>
    simp only [edgeDepth, Sym2.lift_mk]
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _

lemma f10_depth_le_edgeDepth {X : Finset V} {e : Sym2 V} (he : e ∈ G.edgeSet)
    (hr : ∀ v ∈ e, Rooted G X v) {v : V} (hv : v ∈ e) :
    depth G X v ≤ edgeDepth G X e + 1 := by
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : G.Adj x y := he
    have h1 := f10_depth_adj hxy (hr y (Sym2.mem_mk_right x y))
    have h2 := f10_depth_adj hxy.symm (hr x (Sym2.mem_mk_left x y))
    simp only [edgeDepth, Sym2.lift_mk]
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    · rcases le_total (depth G X v) (depth G X y) with h | h
      · rw [min_eq_left h]; omega
      · rw [min_eq_right h]; omega
    · rcases le_total (depth G X x) (depth G X v) with h | h
      · rw [min_eq_left h]; omega
      · rw [min_eq_right h]; omega

lemma f10_edgeDepth_mono {X Y : Finset V} (hXY : X ⊆ Y) {e : Sym2 V}
    (hr : ∀ v ∈ e, Rooted G X v) : edgeDepth G Y e ≤ edgeDepth G X e := by
  induction e using Sym2.ind with
  | _ x y =>
    simp only [edgeDepth, Sym2.lift_mk]
    have h1 := f10_depth_mono hXY (hr x (Sym2.mem_mk_left x y))
    have h2 := f10_depth_mono hXY (hr y (Sym2.mem_mk_right x y))
    exact min_le_min h1 h2

/-! ### Chords of a full tree -/

lemma f10_mem_fullChords {l : List V} {par : V → Option V} {e : Sym2 V} :
    e ∈ fullChords G l par ↔ e ∈ G.edgeSet ∧ (∀ v ∈ e, Rooted G l.toFinset v) ∧
      ¬ IsForestEdge par e ∧ ¬ IsSpineEdge l e := by
  classical
  simp only [fullChords, chords, IsChord, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]

/-! ### The spine successor -/

/-- The successor of `x` in a newest-first list (its parent on the spine). -/
def f10_next : List V → V → Option V
  | [], _ => none
  | a :: rest, x => if a = x then rest.head? else f10_next rest x

lemma f10_next_of_infix : ∀ {l : List V}, l.Nodup → ∀ {a b : V}, [a, b] <:+: l →
    f10_next l a = some b
  | [], _, a, b, h => by
    obtain ⟨s, t, h⟩ := h
    simp at h
  | c :: rest, hnd, a, b, h => by
    rcases List.infix_cons_iff.1 h with h | h
    · obtain ⟨t, ht⟩ := h
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      simp [f10_next]
    · have ha : a ∈ rest := h.subset (by simp)
      have hca : c ≠ a := fun hc => (List.nodup_cons.1 hnd).1 (hc ▸ ha)
      simp only [f10_next, if_neg hca]
      exact f10_next_of_infix (List.nodup_cons.1 hnd).2 h

lemma f10_infix_of_next : ∀ {l : List V} {x y : V}, f10_next l x = some y → [x, y] <:+: l
  | [], x, y, h => by simp [f10_next] at h
  | c :: rest, x, y, h => by
    simp only [f10_next] at h
    split_ifs at h with hc
    · subst hc
      cases rest with
      | nil => simp at h
      | cons b t =>
        simp only [List.head?_cons, Option.some.injEq] at h
        subst h
        exact (List.prefix_append [c, b] t).isInfix
    · exact (f10_infix_of_next h).trans (List.suffix_cons c rest).isInfix

lemma f10_next_append : ∀ (pre : List V) {suf : List V} {x : V}, (pre ++ suf).Nodup →
    x ∈ suf → f10_next (pre ++ suf) x = f10_next suf x
  | [], _, _, _, _ => rfl
  | c :: pre, suf, x, hnd, hx => by
    have hc : c ≠ x := fun h => (List.nodup_cons.1 hnd).1 (List.mem_append_right _ (h ▸ hx))
    simp only [List.cons_append, f10_next, if_neg hc]
    exact f10_next_append pre (List.nodup_cons.1 hnd).2 hx

/-- The outgoing edge of the new tree: spine successor on the spine, parent off it. -/
def f10_out (l : List V) (par : V → Option V) (x : V) : Option V :=
  if x ∈ l then f10_next l x else par x

/-- One step along the new tree. -/
def f10_itT (l : List V) (par : V → Option V) (y : V) : V := (f10_out l par y).getD y

/-- An edge of the new tree is `{z, out z}`. -/
lemma f10_tree_edge {l : List V} (hl : l.Nodup) {par : V → Option V}
    (hpar : IsBFSForest G l.toFinset par) {e : Sym2 V} (he : e ∈ G.edgeSet)
    (hr : ∀ v ∈ e, Rooted G l.toFinset v) (hn : e ∉ fullChords G l par) :
    ∃ z z', e = s(z, z') ∧ f10_out l par z = some z' := by
  have : IsForestEdge par e ∨ IsSpineEdge l e := by
    by_contra hc
    simp only [not_or] at hc
    exact hn (f10_mem_fullChords.2 ⟨he, hr, hc.1, hc.2⟩)
  rcases this with ⟨x, y, rfl, hxy⟩ | ⟨a, b, rfl, hab⟩
  · refine ⟨x, y, rfl, ?_⟩
    have hx : x ∉ l := by
      have := (f10_par_some hpar hxy).2.2.1
      simpa using this
    simp [f10_out, hx, hxy]
  · refine ⟨a, b, rfl, ?_⟩
    have ha : a ∈ l := hab.subset (by simp)
    simp [f10_out, ha, f10_next_of_infix hl hab]

/-- On a suffix `lj` of `l`, a new-tree out edge from a vertex of `lj` is an old spine edge. -/
lemma f10_out_suffix {l lj : List V} (hl : l.Nodup) (hsuf : lj <:+ l) {par : V → Option V}
    {x y : V} (hx : x ∈ lj) (h : f10_out l par x = some y) : [x, y] <:+: lj := by
  obtain ⟨pre, rfl⟩ := hsuf
  have hxl : x ∈ pre ++ lj := List.mem_append_right _ hx
  simp only [f10_out, if_pos hxl] at h
  rw [f10_next_append pre hl hx] at h
  exact f10_infix_of_next h

end basic

/-! ### The transport of an old chord to a new chord (forest.md Lemma 3, proof) -/

section transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- A vertex with a parent steps to it. -/
lemma f10_par_step {X : Finset V} {par : V → Option V} (hpar : IsBFSForest G X par) {y : V}
    (hr : Rooted G X y) (hy : y ∉ X) : par y = some (f10_it par y) := by
  obtain ⟨p, hp, -, -⟩ := (hpar y).1 ⟨hr, hy⟩
  simp [f10_it, hp]

/-- **The transport specification** (forest.md Lemma 3: "Transport each old chord `e` to a new chord
`e*`. Leave common chords fixed. Otherwise `e` is a new tree edge directed `x→y`. Look at the old
parent edge of `x`. If it is a new chord, stop there. If it is in the new tree its direction has
reversed … Continue from the old parent of `x`."). The old tree is the spine `lj` plus `parj`, the
new tree the spine `l` plus `part`; `e` is transported to `g` after inspecting `a` old parent edges. -/
def f10_Tr (G : SimpleGraph V) (l lj : List V) (parj part : V → Option V) (e : Sym2 V) (a : ℕ)
    (g : Sym2 V) : Prop :=
  g ∈ fullChords G l part ∧ edgeDepth G l.toFinset g + a ≤ edgeDepth G lj.toFinset e + 1 ∧
  (∀ v ∈ e, ∃ p ∈ g, ∃ W : G.Walk p v, W.length ≤ a + 1) ∧
  ((a = 0 ∧ g = e) ∨
   (0 < a ∧ ∃ x₀ y₀, e = s(x₀, y₀) ∧ f10_out l part x₀ = some y₀ ∧
     g = s((f10_it parj)^[a - 1] x₀, (f10_it parj)^[a] x₀) ∧
     (∀ m < a, parj ((f10_it parj)^[m] x₀) = some ((f10_it parj)^[m + 1] x₀)) ∧
     (∀ m, 1 ≤ m → m < a →
       f10_out l part ((f10_it parj)^[m] x₀) = some ((f10_it parj)^[m - 1] x₀))))

/-- **Existence of the transport** ("The procedure cannot require a parent of a vertex on the old
spine, since its outgoing edge, if any, is unchanged. It terminates by strict decrease of old
depth. If `a` old parent edges have been inspected, then `dist(e,e*) ≤ a`, `r_t(e*) ≤ r_j(e)+1−a`.") -/
theorem f10_tr_exists {l lj : List V} (hl : l.Nodup) (hsuf : lj <:+ l)
    {parj part : V → Option V} (hparj : IsBFSForest G lj.toFinset parj)
    (hpart : IsBFSForest G l.toFinset part) {e : Sym2 V} (he : e ∈ fullChords G lj parj) :
    ∃ a g, f10_Tr G l lj parj part e a g := by
  classical
  obtain ⟨heE, heR, heF, heS⟩ := f10_mem_fullChords.1 he
  have hsub : lj.toFinset ⊆ l.toFinset := fun x hx => by
    simp only [List.mem_toFinset] at hx ⊢
    exact hsuf.subset hx
  have heRt : ∀ v ∈ e, Rooted G l.toFinset v := fun v hv => f10_rooted_mono hsub (heR v hv)
  by_cases hnew : e ∈ fullChords G l part
  · refine ⟨0, e, hnew, ?_, fun v hv => ⟨v, hv, Walk.nil, by simp⟩, Or.inl ⟨rfl, rfl⟩⟩
    have := f10_edgeDepth_mono hsub heR
    omega
  obtain ⟨x₀, y₀, rfl, hout₀⟩ := f10_tree_edge hl hpart heE heRt hnew
  have hadj₀ : G.Adj x₀ y₀ := heE
  have hx₀r : Rooted G lj.toFinset x₀ := heR x₀ (Sym2.mem_mk_left _ _)
  have hx₀j : x₀ ∉ lj.toFinset := by
    intro hx
    rw [List.mem_toFinset] at hx
    exact heS ⟨x₀, y₀, rfl, f10_out_suffix hl hsuf hx hout₀⟩
  have claim : ∀ m, (∀ i < m, s((f10_it parj)^[i] x₀, (f10_it parj)^[i + 1] x₀) ∉
      fullChords G l part) → m < depth G lj.toFinset x₀ ∧
      (f10_it parj)^[m] x₀ ∉ lj.toFinset ∧
      f10_out l part ((f10_it parj)^[m] x₀) =
        some (if m = 0 then y₀ else (f10_it parj)^[m - 1] x₀) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨?_, hx₀j, by simpa using hout₀⟩
      by_contra h0
      exact hx₀j (f10_mem_of_depth_zero hx₀r (by omega))
    | succ m ih =>
      intro hQ
      obtain ⟨hmD, hmj, hmout⟩ := ih (fun i hi => hQ i (by omega))
      obtain ⟨-, -, hd1, hr1⟩ := f10_arm hparj hx₀r (m + 1) (by omega)
      obtain ⟨-, -, hdm, hrm⟩ := f10_arm hparj hx₀r m (by omega)
      have hpm := f10_par_step hparj hrm hmj
      have hit : (f10_it parj)^[m + 1] x₀ = f10_it parj ((f10_it parj)^[m] x₀) :=
        Function.iterate_succ_apply' _ _ _
      have hadj : G.Adj ((f10_it parj)^[m] x₀) ((f10_it parj)^[m + 1] x₀) := by
        rw [hit]; exact (f10_par_some hparj hpm).1
      have hnQ := hQ m (by omega)
      obtain ⟨z, z', hzz, hz⟩ := f10_tree_edge hl hpart hadj
        (fun v hv => by
          rcases Sym2.mem_iff.1 hv with rfl | rfl
          · exact f10_rooted_mono hsub hrm
          · exact f10_rooted_mono hsub hr1) hnQ
      rcases Sym2.eq_iff.1 hzz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · -- the out edge of `x_m` would be its old parent edge
        exfalso
        rw [← h1, ← h2, hmout] at hz
        have hz' := Option.some.inj hz
        by_cases hm0 : m = 0
        · subst hm0
          simp only [if_true] at hz'
          apply heF
          refine ⟨x₀, (f10_it parj)^[1] x₀, ?_, ?_⟩
          · rw [← hz']
          · simpa using hpm
        · simp only [if_neg hm0] at hz'
          obtain ⟨-, -, hdm1, -⟩ := f10_arm hparj hx₀r (m - 1) (by omega)
          rw [hz'] at hdm1
          omega
      · rw [← h1, ← h2] at hz
        have hj : (f10_it parj)^[m + 1] x₀ ∉ lj.toFinset := by
          intro hx
          rw [List.mem_toFinset] at hx
          have := (f10_out_suffix hl hsuf hx hz).subset (by simp : (f10_it parj)^[m] x₀ ∈ _)
          exact hmj (List.mem_toFinset.2 this)
        refine ⟨?_, hj, by simpa using hz⟩
        by_contra hc
        exact hj (f10_mem_of_depth_zero hr1 (by omega))
  have hex : ∃ i, s((f10_it parj)^[i] x₀, (f10_it parj)^[i + 1] x₀) ∈ fullChords G l part := by
    by_contra hne
    simp only [not_exists] at hne
    exact lt_irrefl _ (claim _ (fun i _ => hne i)).1
  set m₀ := Nat.find hex with hm₀def
  have hm₀ := Nat.find_spec hex
  have hmin : ∀ i < m₀, s((f10_it parj)^[i] x₀, (f10_it parj)^[i + 1] x₀) ∉
      fullChords G l part := fun i hi => Nat.find_min hex hi
  obtain ⟨hm₀D, -, -⟩ := claim m₀ hmin
  obtain ⟨-, -, hd1, hr1⟩ := f10_arm hparj hx₀r (m₀ + 1) (by omega)
  obtain ⟨Wm, hWm, -, -⟩ := f10_arm hparj hx₀r m₀ (by omega)
  refine ⟨m₀ + 1, s((f10_it parj)^[m₀] x₀, (f10_it parj)^[m₀ + 1] x₀), hm₀, ?_, ?_, Or.inr ?_⟩
  · have h1 := f10_edgeDepth_le (G := G) (X := l.toFinset)
      (Sym2.mem_mk_right ((f10_it parj)^[m₀] x₀) ((f10_it parj)^[m₀ + 1] x₀))
    have h2 := f10_depth_mono hsub hr1
    have h3 := f10_depth_le_edgeDepth heE heR (Sym2.mem_mk_left x₀ y₀)
    omega
  · intro v hv
    refine ⟨(f10_it parj)^[m₀] x₀, Sym2.mem_mk_left _ _, ?_⟩
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    · exact ⟨Wm.reverse, by simp only [Walk.length_reverse, hWm]; omega⟩
    · exact ⟨Wm.reverse.concat hadj₀, by
        simp only [Walk.length_concat, Walk.length_reverse, hWm]; omega⟩
  · refine ⟨by omega, x₀, y₀, rfl, hout₀, by simp, fun m hm => ?_, fun m hm1 hm => ?_⟩
    · obtain ⟨-, hmj, -⟩ := claim m (fun i hi => hmin i (by omega))
      obtain ⟨-, -, -, hrm⟩ := f10_arm hparj hx₀r m (by omega)
      rw [Function.iterate_succ_apply']
      exact f10_par_step hparj hrm hmj
    · obtain ⟨-, -, hout⟩ := claim m (fun i hi => hmin i (by omega))
      rw [hout, if_neg (by omega)]

/-- Along the transport chain the new tree climbs back from the old child of `e*` to `e`
("follow new parents from its old child up to and including the first edge outside the old
tree"). -/
lemma f10_tr_chain {l : List V} {parj part : V → Option V} {x₀ y₀ : V} {a : ℕ}
    (hout₀ : f10_out l part x₀ = some y₀)
    (hch : ∀ m, 1 ≤ m → m < a →
      f10_out l part ((f10_it parj)^[m] x₀) = some ((f10_it parj)^[m - 1] x₀)) :
    ∀ i, i ≤ a - 1 → (f10_itT l part)^[i] ((f10_it parj)^[a - 1] x₀) =
      (f10_it parj)^[a - 1 - i] x₀
  | 0, _ => by simp
  | i + 1, hi => by
    rw [Function.iterate_succ_apply', f10_tr_chain hout₀ hch i (by omega), f10_itT,
      hch (a - 1 - i) (by omega) (by omega)]
    simp only [Option.getD_some]
    congr 1

lemma f10_tr_top {l : List V} {parj part : V → Option V} {x₀ y₀ : V} {a : ℕ} (ha : 0 < a)
    (hout₀ : f10_out l part x₀ = some y₀)
    (hch : ∀ m, 1 ≤ m → m < a →
      f10_out l part ((f10_it parj)^[m] x₀) = some ((f10_it parj)^[m - 1] x₀)) :
    (f10_itT l part)^[a] ((f10_it parj)^[a - 1] x₀) = y₀ := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  rw [Function.iterate_succ_apply', f10_tr_chain hout₀ hch b (by omega)]
  simp [f10_itT, hout₀]

/-- **Recovery** ("This recovers `e`. Otherwise the image is `e`."): `e` is `e*` or is read off the
new tree from an endpoint of `e*` and the transport length. -/
lemma f10_tr_rec {l lj : List V} {parj part : V → Option V} {e g : Sym2 V} {a : ℕ}
    (h : f10_Tr G l lj parj part e a g) :
    e = g ∨ ∃ u ∈ g, e = s((f10_itT l part)^[a - 1] u, (f10_itT l part)^[a] u) := by
  rcases h.2.2.2 with ⟨-, rfl⟩ | ⟨ha, x₀, y₀, rfl, hout₀, rfl, -, hch⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨(f10_it parj)^[a - 1] x₀, Sym2.mem_mk_left _ _, ?_⟩
    rw [f10_tr_chain hout₀ hch (a - 1) le_rfl, f10_tr_top ha hout₀ hch]
    simp

/-- **Injectivity** ("The map is injective for this pair of trees"). -/
theorem f10_tr_inj {l lj : List V} {parj part : V → Option V}
    (hparj : IsBFSForest G lj.toFinset parj) {e f g : Sym2 V} {a b : ℕ}
    (he : e ∈ fullChords G lj parj) (hf : f ∈ fullChords G lj parj)
    (h1 : f10_Tr G l lj parj part e a g) (h2 : f10_Tr G l lj parj part f b g) : e = f := by
  have heF := (f10_mem_fullChords.1 he).2.2.1
  have hfF := (f10_mem_fullChords.1 hf).2.2.1
  rcases h1.2.2.2 with ⟨-, rfl⟩ | ⟨ha, x₀, y₀, rfl, hout₀, hg, hpa, hch⟩ <;>
    rcases h2.2.2.2 with ⟨-, hgf⟩ | ⟨hb, x₁, y₁, rfl, hout₁, hg', hpb, hch'⟩
  · exact hgf
  · exfalso
    apply heF
    have hpb' := hpb (b - 1) (by omega)
    rw [Nat.sub_add_cancel hb] at hpb'
    exact ⟨_, _, hg', hpb'⟩
  · exfalso
    apply hfF
    rw [← hgf]
    have hpa' := hpa (a - 1) (by omega)
    rw [Nat.sub_add_cancel ha] at hpa'
    exact ⟨_, _, hg, hpa'⟩
  · -- both transported: the old child of `g` is common
    have hpa' := hpa (a - 1) (by omega)
    have hpb' := hpb (b - 1) (by omega)
    rw [Nat.sub_add_cancel ha] at hpa'
    rw [Nat.sub_add_cancel hb] at hpb'
    have hu : (f10_it parj)^[a - 1] x₀ = (f10_it parj)^[b - 1] x₁ := by
      have := hg.symm.trans hg'
      rcases Sym2.eq_iff.1 this with ⟨h, -⟩ | ⟨h3, h4⟩
      · exact h
      · exfalso
        have d1 := (f10_par_some hparj hpa').2.1
        have d2 := (f10_par_some hparj hpb').2.1
        rw [h3] at d1
        rw [← h4] at d2
        omega
    have c1 := f10_tr_chain hout₀ hch
    have c2 := f10_tr_chain hout₁ hch'
    have t1 := f10_tr_top ha hout₀ hch
    have t2 := f10_tr_top hb hout₁ hch'
    rcases lt_trichotomy a b with hab | rfl | hab
    · -- `e` would be the old parent edge at step `b - 1 - a` of the chain of `f`
      exfalso
      apply heF
      have hx : x₀ = (f10_it parj)^[b - 1 - a + 1] x₁ := by
        have e1 := c2 (a - 1) (by omega)
        rw [← hu, c1 (a - 1) le_rfl] at e1
        simp only [Nat.sub_self, Function.iterate_zero_apply] at e1
        rw [e1]
        congr 1
        omega
      have hy : y₀ = (f10_it parj)^[b - 1 - a] x₁ := by
        have e2 := c2 a (by omega)
        rw [← hu, t1] at e2
        exact e2
      exact ⟨_, _, by rw [hx, hy, Sym2.eq_swap], hpb (b - 1 - a) (by omega)⟩
    · have e1 := c1 (a - 1) le_rfl
      have e2 := c2 (a - 1) le_rfl
      simp only [Nat.sub_self, Function.iterate_zero_apply] at e1 e2
      have hx : x₀ = x₁ := by rw [← e1, ← e2, hu]
      have hy : y₀ = y₁ := by rw [← t1, ← t2, hu]
      rw [hx, hy]
    · exfalso
      apply hfF
      have hx : x₁ = (f10_it parj)^[a - 1 - b + 1] x₀ := by
        have e1 := c1 (b - 1) (by omega)
        rw [hu, c2 (b - 1) le_rfl] at e1
        simp only [Nat.sub_self, Function.iterate_zero_apply] at e1
        rw [e1]
        congr 1
        omega
      have hy : y₁ = (f10_it parj)^[a - 1 - b] x₀ := by
        have e2 := c1 b (by omega)
        rw [hu, t2] at e2
        exact e2
      exact ⟨_, _, by rw [hx, hy, Sym2.eq_swap], hpa (a - 1 - b) (by omega)⟩

end transport

/-! ### Counting -/

section count

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

open Classical in
/-- The vertices reachable from `z` by a walk of length exactly `k`. -/
noncomputable def f10_reach (G : SimpleGraph V) : ℕ → V → Finset V
  | 0, z => {z}
  | k + 1, z => (univ.filter (G.Adj z)).biUnion (fun y => f10_reach G k y)

lemma f10_mem_reach : ∀ {k : ℕ} {z x : V} (W : G.Walk z x), W.length = k → x ∈ f10_reach G k z
  | 0, z, x, W, hW => by
    rw [Walk.eq_of_length_eq_zero hW]
    simp [f10_reach]
  | k + 1, z, x, W, hW => by
    cases W with
    | nil => simp at hW
    | cons h q =>
      classical
      simp only [f10_reach, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨_, h, f10_mem_reach q (by simpa using hW)⟩

lemma f10_reach_card {d : ℕ} (hdeg : ∀ v (s : Finset V), (∀ y ∈ s, G.Adj v y) → s.card ≤ d + 1) :
    ∀ k z, (f10_reach G k z).card ≤ (d + 1) ^ k
  | 0, z => by simp [f10_reach]
  | k + 1, z => by
    classical
    simp only [f10_reach]
    calc _ ≤ ∑ y ∈ univ.filter (G.Adj z), (f10_reach G k y).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ univ.filter (G.Adj z), (d + 1) ^ k :=
          Finset.sum_le_sum fun y _ => f10_reach_card hdeg k y
      _ = (univ.filter (G.Adj z)).card * (d + 1) ^ k := by simp
      _ ≤ (d + 1) * (d + 1) ^ k :=
          Nat.mul_le_mul_right _ (hdeg z _ fun y hy => (Finset.mem_filter.1 hy).2)
      _ = (d + 1) ^ (k + 1) := by ring

open Classical in
/-- The endpoints of an edge. -/
noncomputable def f10_ends (g : Sym2 V) : Finset V := univ.filter (· ∈ g)

lemma f10_mem_ends {g : Sym2 V} {v : V} : v ∈ f10_ends g ↔ v ∈ g := by
  classical
  simp [f10_ends]

lemma f10_ends_card (g : Sym2 V) : (f10_ends g).card ≤ 2 := by
  induction g using Sym2.ind with
  | _ x y =>
    have hsub : f10_ends s(x, y) ⊆ {x, y} := fun v hv => by
      rw [f10_mem_ends, Sym2.mem_iff] at hv
      rcases hv with rfl | rfl <;> simp
    refine (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans ?_)
    simp

/-- The edges whose transport (length `a`) is `g`: `g` itself, or read off the new tree from an
endpoint of `g` ("This recovers `e`"). -/
noncomputable def f10_rec (l : List V) (part : V → Option V) (g : Sym2 V) (a : ℕ) :
    Finset (Sym2 V) :=
  insert g ((f10_ends g).image fun u => s((f10_itT l part)^[a - 1] u, (f10_itT l part)^[a] u))

lemma f10_rec_card (l : List V) (part : V → Option V) (g : Sym2 V) (a : ℕ) :
    (f10_rec l part g a).card ≤ 3 :=
  (Finset.card_insert_le _ _).trans (by
    have := (Finset.card_image_le (s := f10_ends g)
      (f := fun u => s((f10_itT l part)^[a - 1] u, (f10_itT l part)^[a] u))).trans
      (f10_ends_card g)
    omega)

lemma f10_mem_rec {l lj : List V} {parj part : V → Option V} {e g : Sym2 V} {a : ℕ}
    (h : f10_Tr G l lj parj part e a g) : e ∈ f10_rec l part g a := by
  rcases f10_tr_rec h with rfl | ⟨u, hu, rfl⟩
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨u, f10_mem_ends.2 hu, rfl⟩)

/-- The vertices within `k` (exactly) of an endpoint of an edge transported to `g` with length
`b` ("at most `C d^k` possibilities for `e`"). -/
noncomputable def f10_ball (G : SimpleGraph V) (l : List V) (part : V → Option V) (g : Sym2 V)
    (b k : ℕ) : Finset V :=
  (f10_rec l part g b).biUnion fun f => (f10_ends f).biUnion fun z => f10_reach G k z

lemma f10_ball_card {d : ℕ} (hdeg : ∀ v (s : Finset V), (∀ y ∈ s, G.Adj v y) → s.card ≤ d + 1)
    (l : List V) (part : V → Option V) (g : Sym2 V) (b k : ℕ) :
    (f10_ball G l part g b k).card ≤ 6 * (d + 1) ^ k := by
  unfold f10_ball
  calc _ ≤ ∑ f ∈ f10_rec l part g b, ((f10_ends f).biUnion fun z => f10_reach G k z).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _f ∈ f10_rec l part g b, 2 * (d + 1) ^ k := by
        refine Finset.sum_le_sum fun f _ => Finset.card_biUnion_le.trans ?_
        calc _ ≤ ∑ _z ∈ f10_ends f, (d + 1) ^ k :=
              Finset.sum_le_sum fun z _ => f10_reach_card hdeg k z
          _ = (f10_ends f).card * (d + 1) ^ k := by simp
          _ ≤ 2 * (d + 1) ^ k := Nat.mul_le_mul_right _ (f10_ends_card f)
    _ = (f10_rec l part g b).card * (2 * (d + 1) ^ k) := by simp
    _ ≤ 3 * (2 * (d + 1) ^ k) := Nat.mul_le_mul_right _ (f10_rec_card l part g b)
    _ = 6 * (d + 1) ^ k := by ring

open Classical in
/-- The candidate edges `e` charged to `(g, b, k)` in the second case of Lemma 3. -/
noncomputable def f10_EB (G : SimpleGraph V) (l : List V) (part : V → Option V) (g : Sym2 V)
    (b k : ℕ) : Finset (Sym2 V) :=
  univ.filter fun e => e ∈ G.edgeSet ∧ ∃ x ∈ e, x ∈ f10_ball G l part g b k

lemma f10_EB_card {d : ℕ} (hdeg : ∀ v (s : Finset V), (∀ y ∈ s, G.Adj v y) → s.card ≤ d + 1)
    (l : List V) (part : V → Option V) (g : Sym2 V) (b k : ℕ) :
    (f10_EB G l part g b k).card ≤ 6 * (d + 1) ^ (k + 1) := by
  classical
  have hsub : f10_EB G l part g b k ⊆ (f10_ball G l part g b k).biUnion
      fun x => (univ.filter (G.Adj x)).image fun y => s(x, y) := by
    intro e he
    simp only [f10_EB, Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨heE, x, hx, hxb⟩ := he
    refine Finset.mem_biUnion.2 ⟨x, hxb, ?_⟩
    induction e using Sym2.ind with
    | _ p q =>
      have hpq : G.Adj p q := heE
      rcases Sym2.mem_iff.1 hx with rfl | rfl
      · exact Finset.mem_image.2 ⟨q, by simpa using hpq, rfl⟩
      · exact Finset.mem_image.2 ⟨p, by simpa using hpq.symm, Sym2.eq_swap⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc _ ≤ ∑ _x ∈ f10_ball G l part g b k, (d + 1) :=
        Finset.sum_le_sum fun x _ => Finset.card_image_le.trans
          (hdeg x _ fun y hy => (Finset.mem_filter.1 hy).2)
    _ = (f10_ball G l part g b k).card * (d + 1) := by simp
    _ ≤ 6 * (d + 1) ^ k * (d + 1) := Nat.mul_le_mul_right _ (f10_ball_card hdeg l part g b k)
    _ = 6 * (d + 1) ^ (k + 1) := by ring

/-- The crowding condition of `W_h(t)` (forest.md §3). -/
def f10_crowd (G : SimpleGraph V) (l : List V) (par : V → Option V) (h : ℕ) (g : Sym2 V) :
    Prop :=
  ∃ f ∈ fullChords G l par, f ≠ g ∧ EdgeNear G h g f

/-- The first charging case: `e` charged to its image `g = e*` with transport length `a`. -/
def f10_cA (G : SimpleGraph V) (l : List V) (part : V → Option V) (a : ℕ) (g : Sym2 V)
    (p : Sym2 V × ℕ) : Prop :=
  f10_crowd G l part (6 * a + 12) g ∧ p.1 ∈ f10_rec l part g a ∧
    edgeDepth G l.toFinset g + a ≤ p.2 + 1

/-- The second charging case: `e` charged to the image `g = f*` of its witness `f`, with transport
length `b` and arm length `k`. -/
def f10_cB (G : SimpleGraph V) (l : List V) (part : V → Option V) (b k : ℕ) (g : Sym2 V)
    (p : Sym2 V × ℕ) : Prop :=
  f10_crowd G l part (2 * (b + k) + 1) g ∧ p.1 ∈ f10_EB G l part g b k ∧
    edgeDepth G l.toFinset g + b + k ≤ p.2 + 2

/-- **Every obstructed pair has a charging slot** (forest.md Lemma 3 and (F10): "Choose one witness
for each pair … together with one neighboring old chord `f`. Let `a,b` denote the two transport
lengths. The images are distinct and at distance at most `h+a+b+2`. If `b ≤ 5(h+a+2)`, fix just
`a` and charge to `e*` … Otherwise fix just `b` and charge to `f*`"; here the scale `h` is the arm
length `k` of the obstruction). -/
theorem f10_slot {l : List V} (hl : l.Nodup) {part : V → Option V}
    (hpart : IsBFSForest G l.toFinset part) {p : Sym2 V × ℕ} (hp : ObsPair G l p) :
    (∃ a ≤ p.2 + 1, ∃ g ∈ fullChords G l part, f10_cA G l part a g p) ∨
    (∃ b k, b + k ≤ p.2 + 2 ∧ ∃ g ∈ fullChords G l part, f10_cB G l part b k g p) := by
  classical
  obtain ⟨e, r⟩ := p
  obtain ⟨j, -, parj, hparj, he, hr, x, hx, k, hk, f, hf, hfe, hz⟩ := hp
  simp only at he hr hx hfe ⊢
  have hsuf : prefixAt l j <:+ l := List.drop_suffix _ _
  obtain ⟨heE, heR, -, -⟩ := f10_mem_fullChords.1 he
  obtain ⟨a, ge, He⟩ := f10_tr_exists hl hsuf hparj hpart he
  obtain ⟨b, gf, Hf⟩ := f10_tr_exists hl hsuf hparj hpart hf
  have hne : ge ≠ gf := fun h => hfe (f10_tr_inj hparj he hf He (h ▸ Hf)).symm
  have hz' : (f10_it parj)^[k] x ∈ f := by
    have : armAt G (prefixAt l j).toFinset parj x k = (f10_it parj)^[k] x := by
      simp only [armAt, min_eq_left hk]
      rfl
    rwa [this] at hz
  obtain ⟨Wx, hWx, hdz, -⟩ := f10_arm hparj (heR x hx) k hk
  obtain ⟨p₁, hp₁, W₁, hW₁⟩ := He.2.2.1 x hx
  obtain ⟨p₂, hp₂, W₂, hW₂⟩ := Hf.2.2.1 _ hz'
  have hW : (W₁.append (Wx.append W₂.reverse)).length ≤ a + b + k + 2 := by
    simp only [Walk.length_append, Walk.length_reverse]
    omega
  have hDe := He.2.1
  rw [hr] at hDe
  have hDf := Hf.2.1
  have h1 := f10_edgeDepth_le (G := G) (X := (prefixAt l j).toFinset) hz'
  have h2 := f10_depth_le_edgeDepth heE heR hx
  rw [hr] at h2
  by_cases hcase : b + k ≤ 5 * a + 10
  · refine Or.inl ⟨a, by omega, ge, He.1, ⟨gf, Hf.1, hne.symm, p₁, hp₁, p₂, hp₂,
      W₁.append (Wx.append W₂.reverse), ?_⟩, f10_mem_rec He, hDe⟩
    omega
  · refine Or.inr ⟨b, k, by omega, gf, Hf.1, ⟨ge, He.1, hne, p₂, hp₂, p₁, hp₁,
      (W₁.append (Wx.append W₂.reverse)).reverse, (Walk.length_reverse _).le.trans ?_⟩, ?_,
      by omega⟩
    · omega
    · simp only [f10_EB, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨heE, x, hx, Finset.mem_biUnion.2 ⟨f, f10_mem_rec Hf, Finset.mem_biUnion.2
        ⟨_, f10_mem_ends.2 hz', f10_mem_reach Wx.reverse (by simp [hWx])⟩⟩⟩

end count

/-! ### Series -/

/-- `Σ_{a < N} q^a (a+1)^A` is bounded uniformly in `N` (`0 ≤ q < 1`). -/
lemma f10_polygeo {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (A : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, ∑ a ∈ range N, q ^ a * ((a : ℝ) + 1) ^ A ≤ K := by
  set f : ℕ → ℝ := fun a => q ^ a * ((a : ℝ) + 1) ^ A with hf
  have hf0 : ∀ a, 0 ≤ f a := fun a => by positivity
  have hg : Summable (fun a : ℕ => 2 ^ A * ((a : ℝ) ^ A * q ^ a) + 2 ^ A * q ^ a) := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one A
      (by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1)
    have h2 := summable_geometric_of_lt_one hq0 hq1
    exact (h1.mul_left _).add (h2.mul_left _)
  have hle : ∀ a : ℕ, f a ≤ 2 ^ A * ((a : ℝ) ^ A * q ^ a) + 2 ^ A * q ^ a := by
    intro a
    have hqa : 0 ≤ q ^ a := pow_nonneg hq0 a
    have h2A : (1 : ℝ) ≤ 2 ^ A := one_le_pow₀ (by norm_num)
    have key : ((a : ℝ) + 1) ^ A ≤ 2 ^ A * ((a : ℝ) ^ A + 1) := by
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · have h0 : (0 : ℝ) ≤ ((0 : ℕ) : ℝ) ^ A := by positivity
        simp only [Nat.cast_zero, zero_add, one_pow] at h0 ⊢
        nlinarith
      · have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
        calc ((a : ℝ) + 1) ^ A ≤ (2 * (a : ℝ)) ^ A :=
              pow_le_pow_left₀ (by positivity) (by linarith) A
          _ = 2 ^ A * (a : ℝ) ^ A := mul_pow _ _ _
          _ ≤ 2 ^ A * ((a : ℝ) ^ A + 1) := by linarith
    calc f a = q ^ a * ((a : ℝ) + 1) ^ A := rfl
      _ ≤ q ^ a * (2 ^ A * ((a : ℝ) ^ A + 1)) := mul_le_mul_of_nonneg_left key hqa
      _ = _ := by ring
  have hs : Summable f := Summable.of_nonneg_of_le hf0 hle hg
  exact ⟨∑' a, f a, tsum_nonneg hf0, fun N => hs.sum_le_tsum (range N) (fun a _ => hf0 a)⟩

/-- The geometric tail over depths: `Σ_{r ≥ R - c} d^{-2r} ≤ 2 d^{2c} d^{-2R}`. -/
lemma f10_geo {d : ℕ} (hd : 2 ≤ d) (R c N : ℕ) :
    ∑ r ∈ Ico (R - c) N, (((d : ℝ)⁻¹) ^ 2) ^ r ≤
      2 * (d : ℝ) ^ (2 * c) * (((d : ℝ)⁻¹) ^ 2) ^ R := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set q := ((d : ℝ)⁻¹) ^ 2 with hq
  have hq0 : 0 ≤ q := by positivity
  have hdq : (d : ℝ) ^ 2 * q = 1 := by
    rw [hq, ← mul_pow, mul_inv_cancel₀ hd0.ne', one_pow]
  have h4 : (4 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  have hq4 : q ≤ 1 / 4 := by nlinarith [mul_le_mul_of_nonneg_right h4 hq0]
  have hq1 : q < 1 := by linarith
  have hgeo := geom_sum_Ico_le_of_lt_one hq0 hq1 (m := R - c) (n := N)
  have h2 : q ^ (R - c) / (1 - q) ≤ 2 * q ^ (R - c) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg hq0 (R - c)]
  have hdqc : (d : ℝ) ^ (2 * c) * q ^ c = 1 := by
    rw [pow_mul, ← mul_pow, hdq, one_pow]
  have h3 : q ^ (R - c) ≤ (d : ℝ) ^ (2 * c) * q ^ R := by
    calc q ^ (R - c) = (d : ℝ) ^ (2 * c) * q ^ c * q ^ (R - c) := by rw [hdqc, one_mul]
      _ = (d : ℝ) ^ (2 * c) * q ^ (R - c + c) := by rw [pow_add]; ring
      _ ≤ (d : ℝ) ^ (2 * c) * q ^ R :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 (by linarith) (by omega))
            (by positivity)
  calc _ ≤ _ := hgeo
    _ ≤ 2 * q ^ (R - c) := h2
    _ ≤ 2 * ((d : ℝ) ^ (2 * c) * q ^ R) := by linarith
    _ = _ := by ring

open Classical in
/-- `Σ_g 1[g crowded] c d^{-2 r_t(g)} = c W_σ(t)`. -/
lemma f10_sum_crowd {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (G : SimpleGraph V)
    (l : List V) (par : V → Option V) (σ : ℕ) (c : ℝ) :
    (∑ g ∈ fullChords G l par, if f10_crowd G l par σ g then
        c * (((d : ℝ)⁻¹) ^ 2) ^ (edgeDepth G l.toFinset g) else 0) =
      c * fullW G d l par σ := by
  classical
  unfold fullW
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  unfold f10_crowd
  split_ifs <;> simp [pow_mul]

/-! ### The deterministic bound: (F8) at the final prefix implies (F10) there -/

/-- **(F10) from (F8), deterministically** (forest.md Lemma 3 and (F10)). Constants first: for
`d ≥ 2` and the exponent `A` of (F8) there is `K` such that for every graph of maximum degree
`≤ d+1`, every simple path `l` and every breadth-first forest of the final tree, a bound
`W_h(t) ≤ M (h+1)^A` for all `h ≥ 1` gives `Σ_{(e,r) obstructed} d^{-2r} ≤ K M`. -/
theorem f10_obs_le {d : ℕ} (hd : 2 ≤ d) (A : ℕ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      (∀ v (s : Finset V), (∀ y ∈ s, G.Adj v y) → s.card ≤ d + 1) →
      ∀ (l : List V), l.Nodup → ∀ (par : V → Option V), IsBFSForest G l.toFinset par →
      ∀ M : ℝ, 0 ≤ M → (∀ h : ℕ, 1 ≤ h → fullW G d l par h ≤ M * ((h : ℝ) + 1) ^ A) →
      obsSum G d l ≤ K * M := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set q : ℝ := ((d : ℝ)⁻¹) ^ 2 with hq
  have hqpos : 0 < q := by rw [hq]; exact pow_pos (inv_pos.2 hd0) 2
  have hq0 : 0 ≤ q := hqpos.le
  have hdq : (d : ℝ) ^ 2 * q = 1 := by
    rw [hq, ← mul_pow, mul_inv_cancel₀ hd0.ne', one_pow]
  have hq1 : q < 1 := by nlinarith
  set q' : ℝ := ((d : ℝ) + 1) * q with hq'
  have hq'0 : 0 ≤ q' := by positivity
  have hq'1 : q' < 1 := by
    have h1 : (d : ℝ) + 1 < (d : ℝ) ^ 2 := by nlinarith
    calc q' = ((d : ℝ) + 1) * q := rfl
      _ < (d : ℝ) ^ 2 * q := mul_lt_mul_of_pos_right h1 hqpos
      _ = 1 := hdq
  obtain ⟨K₁, hK₁, hK₁b⟩ := f10_polygeo hq0 hq1 A
  obtain ⟨K₂, hK₂, hK₂b⟩ := f10_polygeo hq'0 hq'1 A
  refine ⟨6 * (d : ℝ) ^ 2 * 13 ^ A * K₁ + 12 * (d : ℝ) ^ 4 * ((d : ℝ) + 1) * 2 ^ A * K₁ * K₂,
    by positivity, ?_⟩
  intro V _ _ G hdeg l hl part hpart M hM0 hM
  classical
  set n := Fintype.card V with hn
  set FC := fullChords G l part with hFC
  set U := (univ ×ˢ range (n + 1)).filter (ObsPair G l) with hU
  set SA := range (n + 3) ×ˢ FC with hSA
  set SB := (range (n + 3) ×ˢ range (n + 3)) ×ˢ FC with hSB
  set FA : (ℕ × Sym2 V) → (Sym2 V × ℕ) → ℝ :=
    fun s p => if f10_cA G l part s.1 s.2 p then q ^ p.2 else 0 with hFA
  set FB : ((ℕ × ℕ) × Sym2 V) → (Sym2 V × ℕ) → ℝ :=
    fun s p => if f10_cB G l part s.1.1 s.1.2 s.2 p then q ^ p.2 else 0 with hFB
  have hobs : obsSum G d l = ∑ p ∈ U, q ^ p.2 := by
    rw [hU]
    unfold obsSum
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [pow_mul]
  -- every pair has a slot
  have hpt : ∀ p ∈ U, q ^ p.2 ≤ (∑ s ∈ SA, FA s p) + ∑ s ∈ SB, FB s p := by
    intro p hp
    obtain ⟨hpU, hpO⟩ := Finset.mem_filter.1 hp
    have hpn : p.2 ≤ n := by
      have := (Finset.mem_product.1 hpU).2
      rw [Finset.mem_range] at this
      omega
    have hA0 : ∀ s ∈ SA, 0 ≤ FA s p := fun s _ => by
      simp only [hFA]; split_ifs <;> positivity
    have hB0 : ∀ s ∈ SB, 0 ≤ FB s p := fun s _ => by
      simp only [hFB]; split_ifs <;> positivity
    rcases f10_slot hl hpart hpO with ⟨a, ha, g, hg, hc⟩ | ⟨b, k, hbk, g, hg, hc⟩
    · have hs : (a, g) ∈ SA := Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), hg⟩
      have h1 := Finset.single_le_sum hA0 hs
      have h2 := Finset.sum_nonneg hB0
      have h3 : FA (a, g) p = q ^ p.2 := by simp only [hFA]; exact if_pos hc
      linarith
    · have hs : ((b, k), g) ∈ SB := Finset.mem_product.2 ⟨Finset.mem_product.2
        ⟨Finset.mem_range.2 (show b < n + 3 by omega), Finset.mem_range.2 (show k < n + 3 by omega)⟩,
        hg⟩
      have h1 := Finset.single_le_sum hB0 hs
      have h2 := Finset.sum_nonneg hA0
      have h3 : FB ((b, k), g) p = q ^ p.2 := by simp only [hFB]; exact if_pos hc
      linarith
  -- the slot bounds
  have hslotA : ∀ s ∈ SA, ∑ p ∈ U, FA s p ≤
      if f10_crowd G l part (6 * s.1 + 12) s.2 then
        (6 * (d : ℝ) ^ 2 * q ^ s.1) * q ^ (edgeDepth G l.toFinset s.2) else 0 := by
    rintro ⟨a, g⟩ -
    by_cases hc : f10_crowd G l part (6 * a + 12) g
    · simp only [if_pos hc]
      calc ∑ p ∈ U, FA (a, g) p = ∑ p ∈ U.filter (f10_cA G l part a g), q ^ p.2 := by
            rw [Finset.sum_filter (f10_cA G l part a g)]
        _ ≤ ∑ p ∈ (f10_rec l part g a) ×ˢ Ico (edgeDepth G l.toFinset g + a - 1) (n + 1),
              q ^ p.2 := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
            intro p hp
            obtain ⟨hpU, hcA⟩ := Finset.mem_filter.1 hp
            have hr := (Finset.mem_product.1 (Finset.mem_filter.1 hpU).1).2
            rw [Finset.mem_range] at hr
            have := hcA.2.2
            exact Finset.mem_product.2 ⟨hcA.2.1, Finset.mem_Ico.2 ⟨by omega, hr⟩⟩
        _ = (f10_rec l part g a).card *
              ∑ r ∈ Ico (edgeDepth G l.toFinset g + a - 1) (n + 1), q ^ r := by
            rw [Finset.sum_product]
            simp
        _ ≤ 3 * (2 * (d : ℝ) ^ (2 * 1) * q ^ (edgeDepth G l.toFinset g + a)) := by
            refine mul_le_mul (by exact_mod_cast f10_rec_card l part g a)
              (f10_geo hd _ 1 (n + 1)) (Finset.sum_nonneg fun _ _ => by positivity)
              (by norm_num)
        _ = (6 * (d : ℝ) ^ 2 * q ^ a) * q ^ (edgeDepth G l.toFinset g) := by
            rw [pow_add]; ring
    · simp only [if_neg hc]
      refine le_of_eq (Finset.sum_eq_zero fun p _ => ?_)
      simp only [hFA]
      exact if_neg fun h => hc h.1
  have hslotB : ∀ s ∈ SB, ∑ p ∈ U, FB s p ≤
      if f10_crowd G l part (2 * (s.1.1 + s.1.2) + 1) s.2 then
        (12 * (d : ℝ) ^ 4 * ((d : ℝ) + 1) ^ (s.1.2 + 1) * q ^ (s.1.1 + s.1.2)) *
          q ^ (edgeDepth G l.toFinset s.2) else 0 := by
    rintro ⟨⟨b, k⟩, g⟩ -
    by_cases hc : f10_crowd G l part (2 * (b + k) + 1) g
    · simp only [if_pos hc]
      calc ∑ p ∈ U, FB ((b, k), g) p = ∑ p ∈ U.filter (f10_cB G l part b k g), q ^ p.2 := by
            rw [Finset.sum_filter (f10_cB G l part b k g)]
        _ ≤ ∑ p ∈ (f10_EB G l part g b k) ×ˢ
              Ico (edgeDepth G l.toFinset g + b + k - 2) (n + 1), q ^ p.2 := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
            intro p hp
            obtain ⟨hpU, hcB⟩ := Finset.mem_filter.1 hp
            have hr := (Finset.mem_product.1 (Finset.mem_filter.1 hpU).1).2
            rw [Finset.mem_range] at hr
            have := hcB.2.2
            exact Finset.mem_product.2 ⟨hcB.2.1, Finset.mem_Ico.2 ⟨by omega, hr⟩⟩
        _ = (f10_EB G l part g b k).card *
              ∑ r ∈ Ico (edgeDepth G l.toFinset g + b + k - 2) (n + 1), q ^ r := by
            rw [Finset.sum_product]
            simp
        _ ≤ (6 * ((d : ℝ) + 1) ^ (k + 1)) *
              (2 * (d : ℝ) ^ (2 * 2) * q ^ (edgeDepth G l.toFinset g + b + k)) := by
            refine mul_le_mul (by exact_mod_cast f10_EB_card hdeg l part g b k)
              (f10_geo hd _ 2 (n + 1)) (Finset.sum_nonneg fun _ _ => by positivity)
              (by positivity)
        _ = (12 * (d : ℝ) ^ 4 * ((d : ℝ) + 1) ^ (k + 1) * q ^ (b + k)) *
              q ^ (edgeDepth G l.toFinset g) := by
            rw [show edgeDepth G l.toFinset g + b + k = edgeDepth G l.toFinset g + (b + k) by
              omega, pow_add]
            ring
    · simp only [if_neg hc]
      refine le_of_eq (Finset.sum_eq_zero fun p _ => ?_)
      simp only [hFB]
      exact if_neg fun h => hc h.1
  have hfw0 : ∀ σ, 0 ≤ fullW G d l part σ := fun σ =>
    Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  -- the totals
  have htotA : (∑ s ∈ SA, if f10_crowd G l part (6 * s.1 + 12) s.2 then
        (6 * (d : ℝ) ^ 2 * q ^ s.1) * q ^ (edgeDepth G l.toFinset s.2) else 0) ≤
      6 * (d : ℝ) ^ 2 * 13 ^ A * K₁ * M := by
    rw [hSA, Finset.sum_product]
    calc (∑ a ∈ range (n + 3), ∑ g ∈ FC, if f10_crowd G l part (6 * a + 12) g then
            (6 * (d : ℝ) ^ 2 * q ^ a) * q ^ (edgeDepth G l.toFinset g) else 0)
        = ∑ a ∈ range (n + 3), (6 * (d : ℝ) ^ 2 * q ^ a) * fullW G d l part (6 * a + 12) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hFC]
          exact f10_sum_crowd G l part _ _
      _ ≤ ∑ a ∈ range (n + 3), 6 * (d : ℝ) ^ 2 * 13 ^ A * M * (q ^ a * ((a : ℝ) + 1) ^ A) := by
          refine Finset.sum_le_sum fun a _ => ?_
          have h1 := hM (6 * a + 12) (by omega)
          have h2 : (((6 * a + 12 : ℕ) : ℝ) + 1) ^ A ≤ 13 ^ A * ((a : ℝ) + 1) ^ A := by
            rw [← mul_pow]
            refine pow_le_pow_left₀ (by positivity) ?_ A
            push_cast
            linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
          have hc0 : 0 ≤ 6 * (d : ℝ) ^ 2 * q ^ a := by positivity
          calc (6 * (d : ℝ) ^ 2 * q ^ a) * fullW G d l part (6 * a + 12)
              ≤ (6 * (d : ℝ) ^ 2 * q ^ a) * (M * (13 ^ A * ((a : ℝ) + 1) ^ A)) :=
                mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hM0)) hc0
            _ = _ := by ring
      _ = 6 * (d : ℝ) ^ 2 * 13 ^ A * M * ∑ a ∈ range (n + 3), q ^ a * ((a : ℝ) + 1) ^ A := by
          rw [Finset.mul_sum]
      _ ≤ 6 * (d : ℝ) ^ 2 * 13 ^ A * M * K₁ :=
          mul_le_mul_of_nonneg_left (hK₁b _) (by positivity)
      _ = _ := by ring
  have htotB : (∑ s ∈ SB, if f10_crowd G l part (2 * (s.1.1 + s.1.2) + 1) s.2 then
        (12 * (d : ℝ) ^ 4 * ((d : ℝ) + 1) ^ (s.1.2 + 1) * q ^ (s.1.1 + s.1.2)) *
          q ^ (edgeDepth G l.toFinset s.2) else 0) ≤
      12 * (d : ℝ) ^ 4 * ((d : ℝ) + 1) * 2 ^ A * K₁ * K₂ * M := by
    rw [hSB, Finset.sum_product, Finset.sum_product]
    calc (∑ b ∈ range (n + 3), ∑ k ∈ range (n + 3), ∑ g ∈ FC,
          if f10_crowd G l part (2 * (b + k) + 1) g then
            (12 * (d : ℝ) ^ 4 * ((d : ℝ) + 1) ^ (k + 1) * q ^ (b + k)) *
              q ^ (edgeDepth G l.toFinset g) else 0)
        = ∑ b ∈ range (n + 3), ∑ k ∈ range (n + 3),
            (12 * (d : ℝ) ^ 4 * ((d : ℝ) + 1) ^ (k + 1) * q ^ (b + k)) *
              fullW G d l part (2 * (b + k) + 1) := by
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => ?_
          rw [hFC]
          exact f10_sum_crowd G l part _ _
      _ ≤ ∑ b ∈ range (n + 3), ∑ k ∈ range (n + 3),
            12 * (d : ℝ) ^ 4 * ((d : ℝ) + 1) * 2 ^ A * M *
              ((q ^ b * ((b : ℝ) + 1) ^ A) * (q' ^ k * ((k : ℝ) + 1) ^ A)) := by
          refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun k _ => ?_
          have h1 := hM (2 * (b + k) + 1) (by omega)
          have h2 : (((2 * (b + k) + 1 : ℕ) : ℝ) + 1) ^ A ≤
              2 ^ A * (((b : ℝ) + 1) ^ A * ((k : ℝ) + 1) ^ A) := by
            rw [← mul_pow, ← mul_pow]
            refine pow_le_pow_left₀ (by positivity) ?_ A
            push_cast
            nlinarith [(Nat.cast_nonneg b : (0 : ℝ) ≤ b), (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
          have hc0 : 0 ≤ 12 * (d : ℝ) ^ 4 * ((d : ℝ) + 1) ^ (k + 1) * q ^ (b + k) := by
            positivity
          have hcq : ((d : ℝ) + 1) ^ (k + 1) * q ^ (b + k) = ((d : ℝ) + 1) * (q ^ b * q' ^ k) := by
            rw [hq', mul_pow, pow_add, pow_succ]
            ring
          calc (12 * (d : ℝ) ^ 4 * ((d : ℝ) + 1) ^ (k + 1) * q ^ (b + k)) *
                fullW G d l part (2 * (b + k) + 1)
              ≤ (12 * (d : ℝ) ^ 4 * ((d : ℝ) + 1) ^ (k + 1) * q ^ (b + k)) *
                  (M * (2 ^ A * (((b : ℝ) + 1) ^ A * ((k : ℝ) + 1) ^ A))) :=
                mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hM0)) hc0
            _ = 12 * (d : ℝ) ^ 4 * 2 ^ A * M * (((d : ℝ) + 1) ^ (k + 1) * q ^ (b + k)) *
                  (((b : ℝ) + 1) ^ A * ((k : ℝ) + 1) ^ A) := by ring
            _ = _ := by rw [hcq]; ring
      _ = 12 * (d : ℝ) ^ 4 * ((d : ℝ) + 1) * 2 ^ A * M *
            ((∑ b ∈ range (n + 3), q ^ b * ((b : ℝ) + 1) ^ A) *
              (∑ k ∈ range (n + 3), q' ^ k * ((k : ℝ) + 1) ^ A)) := by
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]
      _ ≤ 12 * (d : ℝ) ^ 4 * ((d : ℝ) + 1) * 2 ^ A * M * (K₁ * K₂) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul (hK₁b _) (hK₂b _) (Finset.sum_nonneg fun _ _ => by positivity) hK₁
      _ = _ := by ring
  calc obsSum G d l = ∑ p ∈ U, q ^ p.2 := hobs
    _ ≤ ∑ p ∈ U, ((∑ s ∈ SA, FA s p) + ∑ s ∈ SB, FB s p) := Finset.sum_le_sum hpt
    _ = (∑ s ∈ SA, ∑ p ∈ U, FA s p) + ∑ s ∈ SB, ∑ p ∈ U, FB s p := by
        rw [Finset.sum_add_distrib]
        congr 1 <;> exact Finset.sum_comm
    _ ≤ _ := add_le_add (Finset.sum_le_sum hslotA) (Finset.sum_le_sum hslotB)
    _ ≤ 6 * (d : ℝ) ^ 2 * 13 ^ A * K₁ * M +
          12 * (d : ℝ) ^ 4 * ((d : ℝ) + 1) * 2 ^ A * K₁ * K₂ * M := add_le_add htotA htotB
    _ = _ := by ring

/-! ### The node -/

/-- **[F9-F10] Lemma 3 and (F10)** (forest.md §3): "Lemma 3. Suppose (F8) holds. Consider all pairs
`(e,r)` such that for some `j ≤ t`, `e ∉ T_j`, `r_j(e) = r` and `e` has another chord at distance at
most `h` in that prefix. Each pair is counted just once. Then, simultaneously for `h ≥ 0`,
`Σ_{(e,r)} d^{-2r} ≤ C'(h+1)^A Z` (F9). The trees at earlier times may be chosen arbitrarily, even
separately for each pair. … In particular, consider a chord with another chord incident to either of
its two descending arms, including the vertices on the arms at both ends. Call such a chord
obstructed. Then `Σ_{(e,r): e obstructed in some T_j, r_j(e)=r} d^{-2r} ≤ CZ` (F10)." The
"fixed extra radius around the arms" is unused (G4 L6) and not stated. Deterministic given (F8). -/
theorem f10_of_f8 {d : ℕ} (hd : 2 ≤ d) (hF8 : F8Stmt d) : F10Stmt d := by
  obtain ⟨A, c, C₁, C₂, hc, hC₂, H⟩ := hF8
  obtain ⟨K, hK, hobs⟩ := f10_obs_le hd A
  refine ⟨c, C₁, K * C₂, hc, mul_nonneg hK hC₂, fun V _ _ P n hn N => ?_⟩
  obtain ⟨Z, hZ, B⟩ := H V P n hn N
  refine ⟨Z, hZ, fun w t ht hl _ _ h hh => ?_⟩
  obtain ⟨par, hpar⟩ := exists_bfsForest P.GS (barePath P (wpre w t ht)).toFinset
  have hnd : (barePath P (wpre w t ht)).Nodup := by
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hl
    exact (bare_path_mass_spec P _ bs hbs).1.2.1
  have hdeg : ∀ v (s : Finset V), (∀ y ∈ s, P.GS.Adj v y) → s.card ≤ d + 1 := by
    intro v s hs
    have hsub : s ⊆ P.GS.neighborFinset v := fun y hy =>
      (P.GS.mem_neighborFinset v y).2 (hs y hy)
    exact (Finset.card_le_card hsub).trans
      ((P.GS.card_neighborFinset_eq_degree v).le.trans (P.GS_degree_le v))
  have hZ1 := hZ.1 w
  have hb := hobs P.GS hdeg _ hnd par hpar (C₂ * Z w) (by positivity) (fun h' hh' => by
    have := B w t ht hl par hpar h' hh'
    simp only [fullWQ] at this
    calc fullW P.GS d _ par h' ≤ C₂ * ((h' : ℝ) + 1) ^ A * Z w := this
      _ = C₂ * Z w * ((h' : ℝ) + 1) ^ A := by ring)
  simp only [obsQ]
  calc obsSum P.GS d _ ≤ K * (C₂ * Z w) := hb
    _ = K * C₂ * 1 * Z w := by ring

end N

/-- The task name (`CritFPTAS.SCForest.f10_of_f8_proof`): the same theorem, with the verbatim
frozen type of `SCForestNodes.f10_of_f8`. -/
theorem f10_of_f8_proof {d : ℕ} (hd : 2 ≤ d) (hF8 : F8Stmt d) : F10Stmt d := N.f10_of_f8 hd hF8

end SCForest
end CritFPTAS
