import CritFPTAS.SCArmsDefsPlan
import CritFPTAS.SCGenAPI

/-!
# SC-ARMS sub-node [A5-AGREE] `a5_agree`: proof (`N.a5_agree`, the frozen type `A5AgreeStmt d`)

arms.md:102 "At sites far from the surviving chord endpoints the occupancy changes uniformly little
by the critical angular contraction, since the recursion agrees to that distance up to one step";
repair R-A5, `reports/C2-critical-ssm.md` §6 Lemma B and Corollary F: "If `dist_H(w, W_*) ≥ R`, the
ordered deletion trees of `J` and of the forest `J'` at `w` coincide through depth `R` … By the
modulus of angles.md §4 on rows with at most `d` slots and activities at most `λ_c`, with one
Lipschitz step at the initial row, `|p_w(J) − p_w(J')| ≤ C_d R^{−1/2}`".

Frozen statement: `A5AgreeStmt` (`SCArmsDefsPlan.lean:398`, sha256
`805de1f548c528563601b50dfcefbfb7fa00340f3f1ee38b9d4ba15f554049f8`); template theorem `a5_agree`
(`SCArmsSubNodes.lean:92`).

**Proof.** (C-2 §6 Lemma B in its simple form.)
1. *Slots agree off `W_*`* (`a5_agree_canon_eq`): at a rooted vertex `x ∈ J` with `x ∉ W_*`, every
   alive `H`-neighbour `y` (in a subset of `J`) is a `forestG`-neighbour: otherwise `s(x, y)` is an edge
   of `H` between rooted vertices that is not a forest edge, i.e. a chord, with both ends in `J`, which
   puts `x` into `W_*`. Hence the canonical slot lists of `H` and `forestG` coincide there.
2. *The ordered-deletion trees agree* (`a5_agree_opState`, induction on the word): from a node whose
   vertex is at `H`-distance `≥ |γ|` from every point of `W_*`, the two `opState`s agree at `γ`
   (each step goes to an `H`-neighbour, losing at most one unit of distance).
3. *Root step.* `w ∉ W_*` (`R ≥ 1`), so the root slot lists coincide; the root has `m ≤ d+1` children
   `(T_j, u_j)` (the same for both graphs), each with `≤ d` slots (its parent `w` is deleted). By
   `SCGen.op_isVacTree` + `SCAng.IsVacTree.toAng` the subtrees are angle trees of depth `R−1`, with
   the same activities through depth `R−1` by step 2 (`dist_H(u_j, W_*) ≥ R − 1`). The root
   recursions (`SCGen.op_rec`, `SCAng.angF_ang`) and `SCAng.critSSMGen_root` give
   `|ang(vac_H) − ang(vac_F)| ≤ (d+1) C/√R`, and `cs_v_eq` + `cs_tanh_sq_lip` turn this into
   `|p_H − p_F| ≤ 2(d+1) C/√R`.
4. `w ∉ J`: both occupancies are `0` (`SCClock.hcOcc_of_notMem`).

The hypothesis `IsBFSForest H X par` of the frozen statement is not needed by the proof.

No `may_assume`. Imports the sorry-free `SCArmsDefsPlan` and the root module `SCGenAPI`.
Helpers are prefixed `a5_agree_`.

Reused: `SCAng.critSSMGen_root`, `SCAng.IsVacTree.toAng`, `SCAng.angF_ang`, `SCAng.IsAngTree`
(`SCAngSSM`, root); `SCGen.op_isVacTree`, `SCGen.op_rec`, `SCGen.isSlotOrder_canon`,
`SCGen.sdiff_ord_eq_delN`, `SCGen.mem_kids`, `SCGen.kids_root_mem`, `SCGen.length_kids`,
`SCGen.vacf_bounds`, `SCGen.one_le_Zf`, `SCGen.occf_self`, `SCGen.Zf_delete`, `SCGen.opState`,
`SCGen.opZ`, `SCGen.opAct` (`SCGenOrdPath`, root); `SCGen.occf_eq_hcOcc` (`SCGenAPI`, root);
`SCClock.hcOcc_of_notMem` (`SCClockHC`, root); `cs_v_eq`, `cs_tanh_sq_lip` (`CritSSM`, root);
the cons case of `SCGen.opState_len_le` (copied as `a5_agree_child_len`, its root hypothesis being
false at a root of degree `d+1`); Mathlib `SimpleGraph.degree_le_of_le`, `SimpleGraph.edist_self`,
`SimpleGraph.edist_triangle`, `SimpleGraph.edist_eq_one_iff_adj`, `Fin.prod_univ_fun_getElem`,
`Finset.filter_congr`.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace CritFPTAS
namespace SCArms
namespace N

open Finset SimpleGraph SCForest

section a5_agree_helpers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `forestG H par` is a subgraph of `H`. -/
lemma a5_agree_forestG_le {H : SimpleGraph V} {par : V → Option V} : forestG H par ≤ H :=
  fun _ _ h => h.1

lemma a5_agree_rooted_of_adj {H : SimpleGraph V} {X : Finset V} {x y : V} (h : H.Adj x y)
    (hx : Rooted H X x) : Rooted H X y := by
  obtain ⟨i, hi, hr⟩ := hx
  exact ⟨i, hi, h.symm.reachable.trans hr⟩

/-- Step 1: at a rooted vertex of `J` outside `W_*`, an `H`-neighbour in `J` is a forest neighbour
(otherwise the edge is a chord surviving in `J`). -/
lemma a5_agree_adj_forest {H : SimpleGraph V} {X : Finset V} {par : V → Option V} {J : Finset V}
    {x y : V} (hx : Rooted H X x) (hxJ : x ∈ J) (hyJ : y ∈ J) (hxW : x ∉ wStar H X par J)
    (hadj : H.Adj x y) : (forestG H par).Adj x y := by
  refine ⟨hadj, ?_⟩
  by_contra hnot
  apply hxW
  simp only [wStar, mem_filter, mem_univ, true_and]
  refine ⟨s(x, y), ?_, ?_, Sym2.mem_mk_left x y⟩
  · simp only [chords, mem_filter, mem_univ, true_and]
    refine ⟨H.mem_edgeSet.2 hadj, ?_, ?_⟩
    · intro z hz
      rcases Sym2.mem_iff.1 hz with rfl | rfl
      · exact hx
      · exact a5_agree_rooted_of_adj hadj hx
    · rintro ⟨a, b, hab, hpar⟩
      rcases Sym2.eq_iff.1 hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst h1; subst h2; exact hnot (Or.inl hpar)
      · subst h1; subst h2; exact hnot (Or.inr hpar)
  · intro z hz
    rcases Sym2.mem_iff.1 hz with rfl | rfl
    · exact hxJ
    · exact hyJ

/-- Step 1, slot lists: the canonical slot lists of `H` and `forestG` agree at such a vertex. -/
lemma a5_agree_canon_eq {H : SimpleGraph V} [DecidableRel H.Adj] {X : Finset V}
    {par : V → Option V} {J T : Finset V} {x : V} (hTJ : T ⊆ J) (hxJ : x ∈ J)
    (hx : Rooted H X x) (hxW : x ∉ wStar H X par J) :
    canonOrd H T x = canonOrd (forestG H par) T x := by
  have hfil : (T.erase x).filter (H.Adj x) = (T.erase x).filter ((forestG H par).Adj x) :=
    Finset.filter_congr fun y hy =>
      ⟨fun h => a5_agree_adj_forest hx hxJ (hTJ (mem_of_mem_erase hy)) hxW h, fun h => h.1⟩
  unfold canonOrd
  rw [hfil]

/-- One step in `ℕ∞`: `a + 1 ≤ e ≤ 1 + f` gives `a ≤ f`. -/
lemma a5_agree_enat_step {a : ℕ} {e f : ℕ∞} (h1 : ((a + 1 : ℕ) : ℕ∞) ≤ e) (h2 : e ≤ 1 + f) :
    (a : ℕ∞) ≤ f := by
  induction f using ENat.recTopCoe with
  | top => exact le_top
  | coe n =>
    have h3 : ((a + 1 : ℕ) : ℕ∞) ≤ ((1 + n : ℕ) : ℕ∞) := by
      refine h1.trans (h2.trans (le_of_eq ?_))
      push_cast; rfl
    have h4 : a + 1 ≤ 1 + n := ENat.natCast_le_natCast.1 h3
    exact ENat.natCast_le_natCast.2 (by omega)

/-- A child of an ordered-deletion node: alive, inside the parent's set minus the parent, and adjacent
to the parent. -/
lemma a5_agree_child {G : SimpleGraph V} [DecidableRel G.Adj] {ord : Finset V → V → List V}
    (hord : SCGen.IsSlotOrder G ord) {p p' : Finset V × V}
    (hm : p' ∈ SCGen.kids (p.1.erase p.2) (ord p.1 p.2)) :
    p'.2 ∈ p'.1 ∧ p'.1 ⊆ p.1.erase p.2 ∧ G.Adj p.2 p'.2 := by
  obtain ⟨hsub, hpr⟩ := SCGen.mem_kids hm
  refine ⟨SCGen.kids_root_mem (fun x hx => ?_) (hord p.1 p.2).1 hm, hsub,
    (((hord p.1 p.2).2 p'.2).1 hpr).2.2⟩
  have := ((hord p.1 p.2).2 x).1 hx
  exact mem_erase.2 ⟨this.2.1, this.1⟩

/-- A child has at most `d` slots on a graph of maximum degree `≤ d + 1` (its parent is deleted; the
cons case of `SCGen.opState_len_le`). -/
lemma a5_agree_child_len {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hdeg : ∀ v, G.degree v ≤ d + 1) {ord : Finset V → V → List V}
    (hord : SCGen.IsSlotOrder G ord) {r p : Finset V × V}
    (hmem : p ∈ SCGen.kids (r.1.erase r.2) (ord r.1 r.2)) : (ord p.1 p.2).length ≤ d := by
  obtain ⟨hsub, hpr⟩ := SCGen.mem_kids hmem
  have hadj : G.Adj r.2 p.2 := (((hord r.1 r.2).2 p.2).1 hpr).2.2
  have hrp : r.2 ∉ p.1 := fun h => (mem_erase.1 (hsub h)).1 rfl
  rw [← List.toFinset_card_of_nodup (hord p.1 p.2).1]
  have hs : (ord p.1 p.2).toFinset ⊆ (G.neighborFinset p.2).erase r.2 := by
    intro x hx
    rw [List.mem_toFinset, (hord p.1 p.2).2 x] at hx
    refine mem_erase.2 ⟨fun h => hrp (h ▸ hx.1), (G.mem_neighborFinset _ _).2 hx.2.2⟩
  have hc := card_le_card hs
  rw [card_erase_of_mem ((G.mem_neighborFinset _ _).2 hadj.symm),
    G.card_neighborFinset_eq_degree] at hc
  have := hdeg p.2
  omega

/-- The root has at most `d + 1` slots. -/
lemma a5_agree_root_len {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hdeg : ∀ v, G.degree v ≤ d + 1) (T : Finset V) (x : V) :
    (canonOrd G T x).length ≤ d + 1 := by
  unfold canonOrd
  rw [Finset.length_toList]
  have hs : (T.erase x).filter (G.Adj x) ⊆ G.neighborFinset x := by
    intro y hy
    exact (G.mem_neighborFinset _ _).2 (mem_filter.1 hy).2
  have := card_le_card hs
  rw [G.card_neighborFinset_eq_degree] at this
  exact this.trans (hdeg x)

/-- Step 2: the ordered-deletion trees of `H` and `forestG` (canonical slot orders) agree at every word
`γ` from a node whose vertex is at `H`-distance `≥ |γ|` from `W_*`. -/
lemma a5_agree_opState {H : SimpleGraph V} [DecidableRel H.Adj] {X : Finset V}
    {par : V → Option V} {J : Finset V} {d : ℕ} :
    ∀ (γ : List (Fin d)) (p : Finset V × V), p.2 ∈ p.1 → p.1 ⊆ J → Rooted H X p.2 →
      (∀ z ∈ wStar H X par J, (γ.length : ℕ∞) ≤ H.edist p.2 z) →
      SCGen.opState (canonOrd H) p γ = SCGen.opState (canonOrd (forestG H par)) p γ := by
  have hordH : SCGen.IsSlotOrder H (canonOrd H) := SCGen.isSlotOrder_canon
  intro γ
  induction γ with
  | nil => intro p _ _ _ _; rfl
  | cons k γ ih =>
    intro p hp hpJ hroot hdist
    have hxW : p.2 ∉ wStar H X par J := by
      intro hw
      have h1 := hdist p.2 hw
      rw [SimpleGraph.edist_self] at h1
      simp at h1
    have heq := a5_agree_canon_eq (par := par) hpJ (hpJ hp) hroot hxW
    simp only [SCGen.opState]
    rw [heq]
    cases hk : (SCGen.kids (p.1.erase p.2) (canonOrd (forestG H par) p.1 p.2))[(k : ℕ)]? with
    | none => rfl
    | some p' =>
      have hmem : p' ∈ SCGen.kids (p.1.erase p.2) (canonOrd H p.1 p.2) := by
        rw [heq]; exact List.mem_of_getElem? hk
      obtain ⟨hp', hsub, hadj⟩ := a5_agree_child hordH hmem
      refine ih p' hp' (hsub.trans ((erase_subset _ _).trans hpJ))
        (a5_agree_rooted_of_adj hadj hroot) fun z hz => ?_
      have h1 := hdist z hz
      have h2 : H.edist p.2 z ≤ H.edist p.2 p'.2 + H.edist p'.2 z := SimpleGraph.edist_triangle
      rw [SimpleGraph.edist_eq_one_iff_adj.2 hadj] at h2
      exact a5_agree_enat_step (by simpa using h1) h2

/-- Activities of an angle tree only matter below its depth. -/
lemma a5_agree_isAngTree_congr {d R : ℕ} {act act' y : List (Fin d) → ℝ}
    (h : SCAng.IsAngTree d R act y) (hc : ∀ γ : List (Fin d), γ.length < R → act γ = act' γ) :
    SCAng.IsAngTree d R act' y where
  act_nonneg γ hγ := by rw [← hc γ hγ]; exact h.act_nonneg γ hγ
  act_le γ hγ := by rw [← hc γ hγ]; exact h.act_le γ hγ
  recur γ hγ := by rw [← hc γ hγ]; exact h.recur γ hγ
  leaf_nonneg := h.leaf_nonneg
  leaf_le := h.leaf_le

/-- `p = 1 − vac` at real nonnegative activities. -/
lemma a5_agree_occ_eq (G : SimpleGraph V) [DecidableRel G.Adj] {b : V → ℝ} (hb : ∀ v, 0 ≤ b v)
    {T : Finset V} {v : V} (hv : v ∈ T) :
    SCClock.hcOcc G b T v = 1 - SCGen.vacf G b T v := by
  rw [← SCGen.occf_eq_hcOcc, SCGen.occf_self b hv]
  have hZ : 0 < SCGen.Zf G b T := lt_of_lt_of_le one_pos (SCGen.one_le_Zf hb T)
  unfold SCGen.vacf
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hZ.ne', SCGen.Zf_delete b hv]
  ring

lemma a5_agree_opZ_nil (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ℝ)
    (ord : Finset V → V → List V) {d : ℕ} (T : Finset V) (i : V) :
    SCGen.opZ G b ord (d := d) T i [] = SCGen.vacf G b T i := rfl

end a5_agree_helpers

/-- The main case `w ∈ J`, with the constant of `SCAng.critSSMGen_root`. -/
lemma a5_agree_main {d : ℕ} (hd : 2 ≤ d) {C : ℝ} (hC : 0 ≤ C)
    (hroot : ∀ (k R : ℕ) (lam : ℝ), 0 ≤ lam →
      ∀ (acts ys ys' : Fin k → List (Fin d) → ℝ), (∀ j, SCAng.IsAngTree d R (acts j) (ys j)) →
        (∀ j, SCAng.IsAngTree d R (acts j) (ys' j)) →
          |CriticalCounting.angF lam (fun j => ys j []) -
            CriticalCounting.angF lam (fun j => ys' j [])| ≤ k * (C / Real.sqrt (R + 1)))
    {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {X : Finset V} {par : V → Option V} (hdeg : ∀ v, H.degree v ≤ d + 1) {act : V → ℝ}
    (hact : ∀ v, 0 ≤ act v ∧ act v ≤ lamc d) {J : Finset V} {w : V} (hw : Rooted H X w)
    (hwJ : w ∈ J) {R : ℕ} (hR : 1 ≤ R) (hW : ∀ z ∈ wStar H X par J, (R : ℕ∞) ≤ H.edist w z) :
    |SCClock.hcOcc H act J w - SCClock.hcOcc (forestG H par) act J w| ≤
      2 * ((d : ℝ) + 1) * C / Real.sqrt R := by
  have hb0 : ∀ v, 0 ≤ act v := fun v => (hact v).1
  have hb1 : ∀ v, act v ≤ lamc d := fun v => (hact v).2
  have hl := lamc_pos hd
  have hordH : SCGen.IsSlotOrder H (canonOrd H) := SCGen.isSlotOrder_canon
  have hordF : SCGen.IsSlotOrder (forestG H par) (canonOrd (forestG H par)) :=
    SCGen.isSlotOrder_canon
  have hdegF : ∀ v, (forestG H par).degree v ≤ d + 1 := fun v =>
    (degree_le_of_le a5_agree_forestG_le).trans (hdeg v)
  -- the root is not in `W_*`
  have hwW : w ∉ wStar H X par J := by
    intro h
    have := hW w h
    rw [SimpleGraph.edist_self] at this
    norm_cast at this
    omega
  have hrootEq : canonOrd H J w = canonOrd (forestG H par) J w :=
    a5_agree_canon_eq (par := par) subset_rfl hwJ hw hwW
  -- the common children of the root
  set L := SCGen.kids (J.erase w) (canonOrd H J w) with hL
  have hLF : SCGen.kids (J.erase w) (canonOrd (forestG H par) J w) = L := by rw [hL, hrootEq]
  have hLlen : L.length ≤ d + 1 := by
    rw [hL, SCGen.length_kids]; exact a5_agree_root_len hdeg J w
  have hmemH : ∀ j : Fin L.length, L[j.1] ∈ SCGen.kids ((J, w).1.erase (J, w).2)
      (canonOrd H (J, w).1 (J, w).2) := fun j => List.getElem_mem _
  have hmemF : ∀ j : Fin L.length, L[j.1] ∈ SCGen.kids ((J, w).1.erase (J, w).2)
      (canonOrd (forestG H par) (J, w).1 (J, w).2) := fun j => by
    show L[j.1] ∈ SCGen.kids (J.erase w) (canonOrd (forestG H par) J w)
    rw [hLF]; exact List.getElem_mem _
  have hchild : ∀ j : Fin L.length, (L[j.1]).2 ∈ (L[j.1]).1 ∧ (L[j.1]).1 ⊆ J.erase w ∧
      H.Adj w (L[j.1]).2 := fun j => a5_agree_child hordH (hmemH j)
  -- the subtrees: angle trees of depth `R - 1`
  set acts : Fin L.length → List (Fin d) → ℝ :=
    fun j => SCGen.opAct act (canonOrd H) (L[j.1]).1 (L[j.1]).2 with hacts
  set ys : Fin L.length → List (Fin d) → ℝ :=
    fun j γ => am_ang (SCGen.opZ H act (canonOrd H) (L[j.1]).1 (L[j.1]).2 γ) with hys
  set ys' : Fin L.length → List (Fin d) → ℝ :=
    fun j γ => am_ang (SCGen.opZ (forestG H par) act (canonOrd (forestG H par)) (L[j.1]).1
      (L[j.1]).2 γ) with hys'
  have htreeH : ∀ j, SCAng.IsAngTree d (R - 1) (acts j) (ys j) := fun j =>
    (SCGen.op_isVacTree hd hdeg act hb0 hb1 hordH (L[j.1]).1 (hchild j).1
      (a5_agree_child_len hdeg hordH (hmemH j)) (R - 1)).toAng hd
  have htreeF : ∀ j, SCAng.IsAngTree d (R - 1) (acts j) (ys' j) := by
    intro j
    refine a5_agree_isAngTree_congr
      ((SCGen.op_isVacTree hd hdegF act hb0 hb1 hordF (L[j.1]).1 (hchild j).1
        (a5_agree_child_len hdegF hordF (hmemF j)) (R - 1)).toAng hd) fun γ hγ => ?_
    have hag := a5_agree_opState (X := X) (par := par) (J := J) γ ((L[j.1]).1, (L[j.1]).2)
      (hchild j).1 ((hchild j).2.1.trans (erase_subset _ _))
      (a5_agree_rooted_of_adj (hchild j).2.2 hw) fun z hz => by
        have h1 := hW z hz
        have h2 : H.edist w z ≤ H.edist w (L[j.1]).2 + H.edist (L[j.1]).2 z :=
          SimpleGraph.edist_triangle
        rw [SimpleGraph.edist_eq_one_iff_adj.2 (hchild j).2.2] at h2
        have h3 : ((R - 1 : ℕ) : ℕ∞) ≤ H.edist (L[j.1]).2 z :=
          a5_agree_enat_step (by rw [Nat.sub_add_cancel hR]; exact h1) h2
        exact le_trans (ENat.natCast_le_natCast.2 (by omega)) h3
    show SCGen.opAct act (canonOrd (forestG H par)) (L[j.1]).1 (L[j.1]).2 γ =
      SCGen.opAct act (canonOrd H) (L[j.1]).1 (L[j.1]).2 γ
    unfold SCGen.opAct
    rw [hag]
  have hcmp := hroot L.length (R - 1) (act w) (hb0 w) acts ys ys' htreeH htreeF
  -- the root recursions in angles
  have hZH : ∀ S ⊆ J, SCGen.Zf H act S ≠ 0 := fun S _ =>
    (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hb0 S)).ne'
  have hZF : ∀ S ⊆ J, SCGen.Zf (forestG H par) act S ≠ 0 := fun S _ =>
    (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hb0 S)).ne'
  have hrecH := SCGen.op_rec act hwJ (canonOrd H J w) (SCGen.sdiff_ord_eq_delN hordH J w) hZH
  have hrecF := SCGen.op_rec act hwJ (canonOrd (forestG H par) J w)
    (SCGen.sdiff_ord_eq_delN hordF J w) hZF
  rw [hLF] at hrecF
  rw [← hL] at hrecH
  rw [← Fin.prod_univ_fun_getElem] at hrecH hrecF
  have hvb : ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V),
      0 < SCGen.vacf G act S x ∧ SCGen.vacf G act S x ≤ 1 := fun G _ S x => by
    have := SCGen.vacf_bounds (G := G) hb0 hb1 S x
    exact ⟨lt_of_lt_of_le (by positivity) this.1, this.2⟩
  have hangH := SCAng.angF_ang (hb0 w)
    (fun j : Fin L.length => SCGen.vacf H act (L[j.1]).1 (L[j.1]).2)
    (fun j => (hvb H _ _).1) (fun j => (hvb H _ _).2) hrecH
  have hangF := SCAng.angF_ang (hb0 w)
    (fun j : Fin L.length => SCGen.vacf (forestG H par) act (L[j.1]).1 (L[j.1]).2)
    (fun j => (hvb (forestG H par) _ _).1) (fun j => (hvb (forestG H par) _ _).2) hrecF
  have hysH : (fun j => ys j []) =
      fun j : Fin L.length => am_ang (SCGen.vacf H act (L[j.1]).1 (L[j.1]).2) := rfl
  have hysF : (fun j => ys' j []) = fun j : Fin L.length =>
      am_ang (SCGen.vacf (forestG H par) act (L[j.1]).1 (L[j.1]).2) := rfl
  rw [hysH, hysF, hangH, hangF] at hcmp
  -- from angles to occupancies
  have hR' : (((R - 1 : ℕ) : ℝ) + 1) = (R : ℝ) := by
    rw [Nat.cast_sub hR]; push_cast; ring
  rw [hR'] at hcmp
  rw [a5_agree_occ_eq H hb0 hwJ, a5_agree_occ_eq (forestG H par) hb0 hwJ]
  have eH := cs_v_eq (hvb H J w).1 (hvb H J w).2
  have eF := cs_v_eq (hvb (forestG H par) J w).1 (hvb (forestG H par) J w).2
  have hlip := cs_tanh_sq_lip (am_ang (SCGen.vacf H act J w))
    (am_ang (SCGen.vacf (forestG H par) act J w))
  have hk : (L.length : ℝ) * (C / Real.sqrt R) ≤ ((d : ℝ) + 1) * (C / Real.sqrt R) := by
    refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hC (Real.sqrt_nonneg _))
    exact_mod_cast hLlen
  calc |1 - SCGen.vacf H act J w - (1 - SCGen.vacf (forestG H par) act J w)|
      = |Real.tanh (am_ang (SCGen.vacf H act J w)) ^ 2 -
          Real.tanh (am_ang (SCGen.vacf (forestG H par) act J w)) ^ 2| := by
        congr 1; linarith
    _ ≤ 2 * |am_ang (SCGen.vacf H act J w) - am_ang (SCGen.vacf (forestG H par) act J w)| := hlip
    _ ≤ 2 * (((d : ℝ) + 1) * (C / Real.sqrt R)) := by linarith
    _ = 2 * ((d : ℝ) + 1) * C / Real.sqrt R := by ring

/-- **[A5-AGREE] proved** (the frozen type `A5AgreeStmt d`; C-2 §6 Corollary F
"`|p_w(J) − p_w(J')| ≤ C_d (R(w) − 1)^{−1/2}`"; arms.md:102 "since the recursion agrees to that
distance up to one step"). -/
theorem a5_agree_proof {d : ℕ} (hd : 2 ≤ d) : A5AgreeStmt d := by
  obtain ⟨C, hC, hroot⟩ := SCAng.critSSMGen_root hd
  refine ⟨2 * ((d : ℝ) + 1) * C, mul_nonneg (by positivity) hC, ?_⟩
  intro V _ _ H _ X par hdeg _ act hact J w hw R hR hW
  by_cases hwJ : w ∈ J
  · exact a5_agree_main hd hC hroot hdeg hact hw hwJ hR hW
  · rw [SCClock.hcOcc_of_notMem _ hwJ, SCClock.hcOcc_of_notMem _ hwJ, sub_self, abs_zero]
    exact div_nonneg (mul_nonneg (by positivity) hC) (Real.sqrt_nonneg _)

/-- **[A5-AGREE] `a5_agree`** (C-2 §6 Corollary F; arms.md:102): the plan signature
(`PlanSigs.lean`), no `may_assume`. -/
theorem a5_agree {d : ℕ} (hd : 2 ≤ d) :
    A5AgreeStmt d := a5_agree_proof hd

end N
end SCArms
end CritFPTAS
