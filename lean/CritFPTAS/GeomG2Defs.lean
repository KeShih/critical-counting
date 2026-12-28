import CritFPTAS.SCShortDefs
import CritFPTAS.SCGeomFinal
import CritFPTAS.SCHrelN_counts
import CritFPTAS.SCLargeBasic
import CritFPTAS.SCCutsPreN_p11_r_le_n
import CritFPTAS.SCArmsN_geo_cnt

/-!
# GEOM-G2: definitions for `(G2)` (`GeomG2Defs`, sorry-free)

Line GEOM-G2 (task T12 of `reports/COMPOSITION-PLAN.md`), producer of the SC-SHORTENING interface
`SCShort.G2Iface` (`SCShortDefs.lean:615`). Design log: `formalization/reports/COMP-T12.md`.
Source: `proof/geometry.md:14–22` ((G2) and its proof). This module holds only fixed definitions
(P16) and short proved facts about them; the node statements are in `GeomG2Nodes.lean`, the target
`GeomG2.g2` in `GeomG2.lean`.

## Objects (all fixed definitions)

* `zG G d v N = SCLevels.zN5 G d (bbList v N)`: the path cost `Z` of (G2).
* `rowK … i r = Σ_{o ≤ N} K^{(r)}_{io}`: the row sum of the witness mass `SCShort.witMassK`.
* `redWalk v geo o A`: the reduced walk of `A` followed by `geo (last A) (v o)` (`cancelJoin`).
* `witMassS`, `witMassL`: the part of `witMassK` whose reduced walk is simple (`Nodup`), resp. not
  (`geometry.md:20`, "Apply (N1) on simple routes. For a nonsimple reduced walk …");
  `witMassK_split` (proved) is `witMassK = witMassS + witMassL`.
* `badT G v N m`: the targets `o ≤ N` with `a_o^+ ≤ m` (`SC.Phi.Geo3.aPlus`, `levels.md:46`): the
  induced ball of some radius `h' ∈ [1, m]` about `v_o` contains a cycle or a pivot at lag `> h'`.
  This contains the source's bad targets (`geometry.md:27`, "another pivot within distance `4a` and
  at lag greater than `4a`") and also the targets whose `4a`-ball has a cycle; it is counted by the
  second half of (N5), `SCLevels.LVN5Stmt` (`card_badT`). For a good target the `4a`-ball is a tree
  without lag, which is what makes the source's "bounded multiplicity" (`geometry.md:27`) hold for the
  all-simple-paths arms of `SCShort.witArms` (COMP-T12 §6).
* `aG2 Cm r = ⌊r/(64 C₋)⌋ = ⌊γ r/16⌋` for `γ = SCGeom.gammaG1 Cm = 1/(4C₋)` (`geometry.md:22`,
  "put `a = ⌊γ r/16⌋`"); `delta0 Cm = γ/100` (`geometry.md:22`, "take `δ < γ/100`").

## Non-vacuity

`witMassK_pos_triangle` (proved): on the triangle `⊤ : SimpleGraph (Fin 3)` with backbone
`0, 1, 2`, for every geodesic map, every `δ ≥ 0`, `d ≥ 1`, `C₋ ≥ 1` and all `Cdisp, C0`, the witness mass
`K^{(1)}_{2,0}` is positive, and the target `0` is not in `badT` at the scale `4·aG2 C₋ 1 = 0`
(`a^+ ≥ 1` always).
So the three bounds of `(G2)` are not satisfied only by `witMassK = 0` (on a path graph the mass is
zero: every non-backtracking walk to another pivot is natural).

Reused (exact names): `SCShort.{witMassK, witArms, IsNonNatArm, IsGeoMap, cancelJoin, bbSeg}`
(`SCShortDefs`, frozen `859382bd…`); `SCLevels.{zN5, bbList, IsBackbone}` (`SCLevelsDefs`);
`SCGeom.gammaG1`, `SCGeom.gammaG1_pos_le` (`SCGeomDefs`); `SC.Phi.Geo3.{capHi, aMinus}` (`SCPhi3Geom`);
`SC.Hrel.N.pcN1a_nonneg`, `SCLarge.V0_nonneg'`, `SCCutsPre.N.cutCharge_nonneg`,
`SCArms.N.geo_cnt_ball_card`, `SCLevels.{arms, mem_arms}` (root); `Walks.mem_pl`.

Shared helpers for the node provers (proved here): `mem_witArms`, `witArms_arm`, `card_witArms_le`,
`card_pivots_near`, `card_ball_le`, `card_badT`, `witMassK_nonneg`, `rowK_nonneg`, `witMassK_split`,
`zG_nonneg`, and the tree-ball uniqueness `list_eq_of_acyclic_induce` (with `pathOfList`,
`isPath_induce`, `walk_eq_of_acyclic_induce` copied from the private helpers of
`SCLevelsN_n6_nce.lean:14–63`).

No `sorry`, `admit`, `native_decide`, `axiom`, `opaque`, `implemented_by`, `extern`, `unsafe`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.GeomG2

open Finset
open CritFPTAS.SCShort

section Objects

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The path cost `Z` of `(G2)` (`geometry.md:16–18`): `zN5` on the backbone list. -/
abbrev zG (d : ℕ) (v : ℕ → V) (N : ℕ) : ℝ := SCLevels.zN5 G d (SCLevels.bbList v N)

/-- The row sum `Σ_o K^{(r)}_{io}` (`geometry.md:18, :20`, "the maximum row sum"). -/
def rowK (v : ℕ → V) (N d Cm Cdisp C0 : ℕ) (geo : V → V → List V) (δ : ℝ) (i r : ℕ) : ℝ :=
  ∑ o ∈ range (N + 1), witMassK G v N d Cm Cdisp C0 geo δ i o r

/-- The reduced walk of the arm `A` toward the pivot `v o` (`geometry.md:14`: "append a canonical
shortest route to `o`. Cancel immediate reversals at the join"). -/
def redWalk (v : ℕ → V) (geo : V → V → List V) (o : ℕ) (A : List V) : List V :=
  match A.getLast? with
  | some w => (cancelJoin A (geo w (v o))).2
  | none => []

/-- The witness mass with a **simple** reduced walk (`geometry.md:20`, "Apply (N1) on simple
routes"). Same guard and normalization as `SCShort.witMassK`. -/
def witMassS (v : ℕ → V) (N d Cm Cdisp C0 : ℕ) (geo : V → V → List V) (δ : ℝ) (i o r : ℕ) : ℝ := by
  classical
  exact if i ≤ N ∧ o ≤ N ∧ 1 ≤ r ∧
      (((r - Cdisp : ℕ)) : ℕ∞) ≤ SC.Phi.Geo3.capHi G v Cm i then
    ((d : ℝ)⁻¹) ^ r *
      (((witArms G v geo δ C0 i o r).filter (fun A => (redWalk v geo o A).Nodup)).card : ℝ)
  else 0

/-- The witness mass with a **nonsimple** reduced walk (`geometry.md:20`, "For a nonsimple reduced
walk, split at the first repeat"). -/
def witMassL (v : ℕ → V) (N d Cm Cdisp C0 : ℕ) (geo : V → V → List V) (δ : ℝ) (i o r : ℕ) : ℝ := by
  classical
  exact if i ≤ N ∧ o ≤ N ∧ 1 ≤ r ∧
      (((r - Cdisp : ℕ)) : ℕ∞) ≤ SC.Phi.Geo3.capHi G v Cm i then
    ((d : ℝ)⁻¹) ^ r *
      (((witArms G v geo δ C0 i o r).filter (fun A => ¬ (redWalk v geo o A).Nodup)).card : ℝ)
  else 0

/-- The bad targets at scale `m`: `a_o^+ ≤ m` (`geometry.md:27`; `levels.md:46`). -/
def badT (v : ℕ → V) (N m : ℕ) : Finset ℕ := by
  classical
  exact (range (N + 1)).filter (fun o => SC.Phi.Geo3.aPlus G v N o ≤ (m : ℕ∞))

/-- `#badT = #{o ≤ N : a_o^+ ≤ m}`, the count of (N5) (`SCLevelsDefs.lean:93`). -/
theorem card_badT (v : ℕ → V) (N m : ℕ) : (badT G v N m).card = SCLevels.capCntP G v N m := by
  classical
  unfold badT SCLevels.capCntP
  congr 1

theorem badT_subset (v : ℕ → V) (N m : ℕ) : badT G v N m ⊆ range (N + 1) := by
  classical
  unfold badT
  exact filter_subset _ _

theorem witMassK_nonneg (v : ℕ → V) (N d Cm Cdisp C0 : ℕ) (geo : V → V → List V) (δ : ℝ)
    (i o r : ℕ) : 0 ≤ witMassK G v N d Cm Cdisp C0 geo δ i o r := by
  unfold witMassK
  split_ifs <;> positivity

theorem rowK_nonneg (v : ℕ → V) (N d Cm Cdisp C0 : ℕ) (geo : V → V → List V) (δ : ℝ)
    (i r : ℕ) : 0 ≤ rowK G v N d Cm Cdisp C0 geo δ i r :=
  sum_nonneg fun o _ => witMassK_nonneg G v N d Cm Cdisp C0 geo δ i o r

/-- `K = K^S + K^L` (the split of `geometry.md:20`). -/
theorem witMassK_split (v : ℕ → V) (N d Cm Cdisp C0 : ℕ) (geo : V → V → List V) (δ : ℝ)
    (i o r : ℕ) :
    witMassK G v N d Cm Cdisp C0 geo δ i o r =
      witMassS G v N d Cm Cdisp C0 geo δ i o r + witMassL G v N d Cm Cdisp C0 geo δ i o r := by
  classical
  unfold witMassK witMassS witMassL
  split_ifs with h
  · rw [← mul_add, ← Nat.cast_add, card_filter_add_card_filter_not]
  · simp

/-- `Z ≥ 0` (`pcN1a ≥ 0` and `V₀ ≥ 0`). -/
theorem zG_nonneg {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ u, G.degree u ≤ d + 1) (v : ℕ → V) (N : ℕ) :
    0 ≤ zG G d v N := by
  unfold zG SCLevels.zN5
  refine add_nonneg (SC.Hrel.N.pcN1a_nonneg hd G _) (sum_nonneg fun x _ => ?_)
  unfold SCCutsPre.V0c
  exact SCLarge.V0_nonneg' G d (SCCutsPre.N.cutCharge_nonneg hd G hdeg) x

/-- Membership in the witness arms (`SCShortDefs.lean:113`). -/
theorem mem_witArms {v : ℕ → V} {geo : V → V → List V} {δ : ℝ} {C0 i o r : ℕ} {A : List V} :
    A ∈ witArms G v geo δ C0 i o r ↔ A.length = r + 1 ∧ IsNonNatArm G v geo δ C0 i o A := by
  classical
  unfold witArms
  simp only [mem_union, mem_filter, and_false, false_or, mem_biUnion, mem_univ, true_and]
  constructor
  · rintro ⟨w, _, h⟩
    exact h
  · rintro ⟨hl, hnn⟩
    have hnn' := hnn
    obtain ⟨_, hwalk, hnodup, hhead, _, _, w, _, hlast, _⟩ := hnn'
    exact ⟨w, Walks.mem_pl.mpr ⟨hhead, hlast, hnodup, hwalk.2⟩, hl, hnn⟩

/-- A witness arm is an SC-LEVELS strong arm ending within `⌊δr + C₀⌋` of the target. -/
theorem witArms_arm {v : ℕ → V} {geo : V → V → List V} {δ : ℝ} {C0 i o r : ℕ} {A : List V}
    (hA : A ∈ witArms G v geo δ C0 i o r) :
    A ∈ SCLevels.arms G v i r ∧ ∃ w, A.getLast? = some w ∧
      G.edist w (v o) ≤ ((⌊δ * r + C0⌋₊ : ℕ) : ℕ∞) := by
  obtain ⟨hl, hnn⟩ := (mem_witArms G).mp hA
  obtain ⟨_, hwalk, hnodup, hhead, _, hfirst, w, dg, hlast, hdg, hle, _⟩ := hnn
  refine ⟨(SCLevels.mem_arms G).mpr ⟨⟨hhead, hnodup, hwalk.2, hfirst⟩, hl⟩, w, hlast, ?_⟩
  rw [hdg]
  have h1 : dg ≤ ⌊δ * r + C0⌋₊ := by
    apply Nat.le_floor
    rw [hl] at hle
    simpa using hle
  exact_mod_cast h1

/-- The witness arms toward `o` are counted by the strong arms ending in the ball of radius
`⌊δr + C₀⌋` about `v o`. -/
theorem card_witArms_le {v : ℕ → V} {geo : V → V → List V} {δ : ℝ} {C0 i o r : ℕ} :
    (witArms G v geo δ C0 i o r).card ≤
      ∑ z ∈ univ.filter (fun z => G.edist z (v o) ≤ ((⌊δ * r + C0⌋₊ : ℕ) : ℕ∞)),
        ((SCLevels.arms G v i r).filter (fun A => A.getLast? = some z)).card := by
  classical
  refine le_trans (card_le_card ?_) card_biUnion_le
  intro A hA
  obtain ⟨harm, w, hlast, hw⟩ := witArms_arm G hA
  exact mem_biUnion.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, hw⟩, mem_filter.mpr ⟨harm, hlast⟩⟩

/-- At most `3 d^D` backbone pivots lie within distance `D` of a vertex (`SCArms.N.geo_cnt_ball_card`). -/
theorem card_pivots_near {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ u, G.degree u ≤ d + 1) {v : ℕ → V}
    {N : ℕ} (hbb : SCLevels.IsBackbone G v N) (w : V) (D : ℕ) :
    ((range (N + 1)).filter (fun o => G.edist w (v o) ≤ (D : ℕ∞))).card ≤ 3 * d ^ D := by
  classical
  refine le_trans ?_ (SCArms.N.geo_cnt_ball_card hd hdeg w D)
  refine card_le_card_of_injOn v (fun o ho => ?_) (fun o₁ ho₁ o₂ ho₂ h => ?_)
  · simp only [coe_filter, Set.mem_ofPred_eq] at ho
    simp only [SCArms.N.geo_cnt_ball, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    exact ho.2
  · simp only [coe_filter, Set.mem_ofPred_eq, mem_range] at ho₁ ho₂
    exact hbb.2 o₁ o₂ (Nat.lt_succ_iff.mp ho₁.1) (Nat.lt_succ_iff.mp ho₂.1) h

/-- At most `3 d^D` vertices lie within distance `D` of a vertex. -/
theorem card_ball_le {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ u, G.degree u ≤ d + 1) (w : V) (D : ℕ) :
    (univ.filter (fun z => G.edist z w ≤ (D : ℕ∞))).card ≤ 3 * d ^ D := by
  classical
  have h : univ.filter (fun z => G.edist z w ≤ (D : ℕ∞)) = SCArms.N.geo_cnt_ball G w D := by
    unfold SCArms.N.geo_cnt_ball
    exact filter_congr (fun z _ => by rw [SimpleGraph.edist_comm])
  rw [h]
  exact SCArms.N.geo_cnt_ball_card hd hdeg w D

end Objects

/-! ## Paths in a tree ball (for `row_good`)

`pathOfList`, `pathOfList_support`, `isPath_induce`, `walk_eq_of_acyclic_induce` are copied verbatim
(renamed into this namespace) from the **private** helpers of the sorry-free SC-LEVELS node proof
`SCLevelsN_n6_nce.lean:14–63`, which cannot be imported as private declarations. -/

section TreeBall

/-- A simple path given as a vertex list, as a `G.Path` (copy of `SCLevelsN_n6_nce.lean:14`). -/
def pathOfList {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {L : List V} {a b : V} (hnd : L.Nodup) (hc : L.IsChain G.Adj)
    (ha : L.head? = some a) (hb : L.getLast? = some b) : G.Path a b := by
  have hne : L ≠ [] := by
    rintro rfl
    simp at ha
  have e1 : L.head hne = a := by
    rw [List.head?_eq_some_head hne] at ha
    exact Option.some.inj ha
  have e2 : L.getLast hne = b := by
    rw [List.getLast?_eq_some_getLast hne] at hb
    exact Option.some.inj hb
  refine ⟨(SimpleGraph.Walk.ofSupport L hne hc).copy e1 e2, ?_⟩
  apply SimpleGraph.Walk.IsPath.mk'
  simpa only [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_ofSupport] using hnd

theorem pathOfList_support {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {L : List V} {a b : V} (hnd : L.Nodup) (hc : L.IsChain G.Adj)
    (ha : L.head? = some a) (hb : L.getLast? = some b) :
    (pathOfList hnd hc ha hb : G.Walk a b).support = L := by
  simp [pathOfList, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_ofSupport]

theorem isPath_induce {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {s : Set V} {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    (hps : ∀ x ∈ p.support, x ∈ s) : (p.induce s hps).IsPath := by
  apply SimpleGraph.Walk.IsPath.mk'
  rw [SimpleGraph.Walk.support_induce]
  exact List.Nodup.pmap (fun a _ b _ hab => congrArg Subtype.val hab) hp.support_nodup

theorem walk_eq_of_acyclic_induce {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {s : Set V} (hG : (G.induce s).IsAcyclic) {u v : V} {p q : G.Walk u v}
    (hp : p.IsPath) (hq : q.IsPath) (hps : ∀ x ∈ p.support, x ∈ s)
    (hqs : ∀ x ∈ q.support, x ∈ s) : p = q := by
  let u' : s := ⟨u, hps u p.start_mem_support⟩
  let v' : s := ⟨v, hps v p.end_mem_support⟩
  let P : (G.induce s).Path u' v' := ⟨p.induce s hps, isPath_induce hp hps⟩
  let Q : (G.induce s).Path u' v' := ⟨q.induce s hqs, isPath_induce hq hqs⟩
  have hPQ : P = Q := (hG.subsingleton_path u' v').elim P Q
  have hval := congrArg Subtype.val hPQ
  have hmap := congrArg
    (fun w : (G.induce s).Walk u' v' => w.map (SimpleGraph.Embedding.induce s).toHom) hval
  simp only [P, Q, SimpleGraph.Walk.map_induce] at hmap
  change p = q at hmap
  exact hmap

/-- **Uniqueness in a tree ball**: two simple paths (vertex lists) with the same ends, inside a set
whose induced subgraph is acyclic, are equal (the multiplicity-one step of `row_good`,
`geometry.md:27`). -/
theorem list_eq_of_acyclic_induce {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {s : Set V} (hG : (G.induce s).IsAcyclic) {L L' : List V} {a b : V}
    (hnd : L.Nodup) (hc : L.IsChain G.Adj) (ha : L.head? = some a) (hb : L.getLast? = some b)
    (hnd' : L'.Nodup) (hc' : L'.IsChain G.Adj) (ha' : L'.head? = some a)
    (hb' : L'.getLast? = some b) (hs : ∀ x ∈ L, x ∈ s) (hs' : ∀ x ∈ L', x ∈ s) : L = L' := by
  have h := walk_eq_of_acyclic_induce hG (pathOfList hnd hc ha hb).2 (pathOfList hnd' hc' ha' hb').2
    (by rw [pathOfList_support]; exact hs) (by rw [pathOfList_support]; exact hs')
  have h2 := congrArg SimpleGraph.Walk.support h
  rwa [pathOfList_support, pathOfList_support] at h2

end TreeBall

/-! ## Constants (fixed definitions; constants before inputs, P16) -/

/-- `a = ⌊γ r/16⌋` with `γ = 1/(4C₋)`, i.e. `⌊r/(64 C₋)⌋` (`geometry.md:22`). -/
def aG2 (Cm r : ℕ) : ℕ := r / (64 * Cm)

/-- `δ₀ = γ/100` (`geometry.md:22`, "take `δ < γ/100`"). -/
def delta0 (Cm : ℕ) : ℝ := SCGeom.gammaG1 Cm / 100

theorem delta0_pos {Cm : ℕ} (hCm : 1 ≤ Cm) : 0 < delta0 Cm := by
  unfold delta0
  have := (SCGeom.gammaG1_pos_le hCm).1
  positivity

theorem delta0_le {Cm : ℕ} (hCm : 1 ≤ Cm) : delta0 Cm ≤ SCGeom.gammaG1 Cm / 100 := le_rfl

/-- `4a ≤ γ r/4` (`geometry.md:22`, the exponent `4a + (2δ − γ) r`). -/
theorem four_aG2_le {Cm : ℕ} (hCm : 1 ≤ Cm) (r : ℕ) :
    ((4 * aG2 Cm r : ℕ) : ℝ) ≤ SCGeom.gammaG1 Cm / 4 * r := by
  unfold aG2 SCGeom.gammaG1
  have hC : (0 : ℝ) < Cm := by exact_mod_cast hCm
  have h1 : ((64 * Cm : ℕ) : ℝ) * ((r / (64 * Cm) : ℕ) : ℝ) ≤ (r : ℝ) := by
    exact_mod_cast Nat.mul_div_le r (64 * Cm)
  push_cast at h1 ⊢
  rw [show 1 / (4 * (Cm : ℝ)) / 4 * r = r / (16 * Cm) by field_simp; ring]
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-! ## Non-vacuity: a positive witness mass on the triangle -/

section Triangle

/-- The backbone `0, 1, 2` of the triangle `⊤ : SimpleGraph (Fin 3)`. -/
def triV (k : ℕ) : Fin 3 := ⟨k % 3, Nat.mod_lt _ (by norm_num)⟩

theorem triV_backbone : SCLevels.IsBackbone (⊤ : SimpleGraph (Fin 3)) triV 2 := by
  refine ⟨fun k hk => ?_, fun i j hi hj h => ?_⟩
  · interval_cases k <;> decide
  · interval_cases i <;> interval_cases j <;> simp_all [triV, Fin.ext_iff]

theorem tri_degree (d : ℕ) (hd : 1 ≤ d) (u : Fin 3) : (⊤ : SimpleGraph (Fin 3)).degree u ≤ d + 1 := by
  have h := (⊤ : SimpleGraph (Fin 3)).degree_lt_card_verts u
  rw [Fintype.card_fin] at h
  omega

/-- **Non-vacuity of `(G2)`**: on the triangle, the arm `[2, 0]` is a witness issued at pivot `2`
toward the pivot `0`, so `K^{(1)}_{2,0} > 0` for every geodesic map (`geometry.md:14`). -/
theorem witMassK_pos_triangle (d Cm Cdisp C0 : ℕ) (hd : 1 ≤ d) (hCm : 1 ≤ Cm) (δ : ℝ)
    (hδ : 0 ≤ δ) (geo : Fin 3 → Fin 3 → List (Fin 3)) (hgeo : IsGeoMap ⊤ geo) :
    0 < witMassK (⊤ : SimpleGraph (Fin 3)) triV 2 d Cm Cdisp C0 geo δ 2 0 1 ∧
      0 ∉ badT (⊤ : SimpleGraph (Fin 3)) triV 2 (4 * aG2 Cm 1) := by
  classical
  have hv0 : triV 0 = 0 := rfl
  have hv1 : triV 1 = 1 := rfl
  have hv2 : triV 2 = 2 := rfl
  -- the geodesic from `0` to itself is `[0]`
  have hg0 : geo 0 0 = [0] := by
    obtain ⟨_, hhead, _, hlen, _⟩ := hgeo 0 0 (SimpleGraph.Reachable.refl _)
    rw [SimpleGraph.edist_self] at hlen
    have hl : (geo 0 0).length - 1 = 0 := by exact_mod_cast hlen
    match h : geo 0 0, hhead, hl with
    | [x], hh, _ => simp at hh; rw [hh]
    | [], hh, _ => simp at hh
    | _ :: _ :: _, _, hl' => simp at hl'
  have hA : ([2, 0] : List (Fin 3)) ∈ witArms (⊤ : SimpleGraph (Fin 3)) triV geo δ C0 2 0 1 := by
    unfold witArms
    refine mem_union_right _ (mem_biUnion.mpr ⟨0, mem_univ _, mem_filter.mpr ⟨?_, rfl, ?_⟩⟩)
    · rw [Walks.mem_pl]
      refine ⟨rfl, rfl, by decide, ?_⟩
      simp
    · refine ⟨by decide, ⟨by simp, by simp⟩, by decide, rfl, le_rfl, fun _ => by decide,
        0, 0, rfl, ?_, ?_, ?_⟩
      · rw [hv0, SimpleGraph.edist_self]; rfl
      · simp only [Nat.cast_zero]
        positivity
      · rw [hv0, hg0]
        unfold cancelJoin bbSeg
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
          cancelJoinAux, List.cons_append]
        intro h
        have := congrArg List.length h
        simp at this
  refine ⟨?_, ?_⟩
  · have hcap : (((1 - Cdisp : ℕ)) : ℕ∞) ≤ SC.Phi.Geo3.capHi (⊤ : SimpleGraph (Fin 3)) triV Cm 2 := by
      unfold SC.Phi.Geo3.capHi Probe3LEVELS.capH
      have h1 : ((1 - Cdisp : ℕ) : ℕ∞) ≤ 1 := by exact_mod_cast Nat.sub_le 1 Cdisp
      refine h1.trans ?_
      have hC : (1 : ℕ∞) ≤ (Cm : ℕ∞) := by exact_mod_cast hCm
      calc (1 : ℕ∞) = 1 * 1 := (one_mul 1).symm
        _ ≤ (Cm : ℕ∞) * (1 + SC.Phi.Geo3.aMinus (⊤ : SimpleGraph (Fin 3)) triV 2) :=
          mul_le_mul' hC le_self_add
    unfold witMassK
    rw [if_pos ⟨by norm_num, by norm_num, le_rfl, hcap⟩]
    have hcard : 0 < (witArms (⊤ : SimpleGraph (Fin 3)) triV geo δ C0 2 0 1).card :=
      card_pos.mpr ⟨_, hA⟩
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have : (0 : ℝ) < ((witArms (⊤ : SimpleGraph (Fin 3)) triV geo δ C0 2 0 1).card : ℝ) := by
      exact_mod_cast hcard
    positivity
  · unfold badT
    rw [mem_filter]
    rintro ⟨_, ha⟩
    have h4 : 4 * aG2 Cm 1 = 0 := by
      unfold aG2
      rw [Nat.div_eq_of_lt (by omega)]
    rw [h4, Nat.cast_zero] at ha
    have h1 : (1 : ℕ∞) ≤ SC.Phi.Geo3.aPlus (⊤ : SimpleGraph (Fin 3)) triV 2 0 := by
      unfold SC.Phi.Geo3.aPlus SC.Phi.Geo3.aOf
      split_ifs with h
      · exact_mod_cast (Nat.find_spec h).1
      · exact le_top
    have := h1.trans ha
    norm_num at this

end Triangle

end CritFPTAS.GeomG2
