import CritFPTAS.SCArmsDefsPlan

/-!
# SC-ARMS sub-node [A3-ROUTE] `a3_route`: proof (`N.a3_route_proof`, the frozen type `A3RouteStmt d`)

arms.md:44–46: "Prepend to each obstructed route the arm from its pivot through the root to `v`. Stop
at an earlier repeat, missing step or return to the pivot path if necessary. An unavailable child due
to a deleted sibling is followed by the edge to the pivot of its deletion, giving a repeat. A visit to
an adjusted field at another root can similarly be followed by an edge to the pivot path. … A route
first hitting another pivot is charged in its orientation from the later pivot, with at most a factor
two from the choice of orientation."

Frozen statement: `A3RouteStmt` (`SCArmsDefsPlan.lean:367`, sha256
`805de1f548c528563601b50dfcefbfb7fa00340f3f1ee38b9d4ba15f554049f8`); template theorem `a3_route`
(`SCArmsSubNodes.lean:82`, sha256 `7465764b6183af37d13515022f0125483609196f3df26e1276347995f8f2c1e8`);
plan signature (`scratch/scarms/plan/PlanSigs.lean`) with `may_assume = fail_win`:

`theorem a3_route_proof {d : ℕ} (hd : 2 ≤ d) (H_fail_win : FailWinStmt d) : A3RouteStmt d`

(`H_fail_win` is the frozen [FAIL-WIN] statement `FailWinStmt d`, `SCArmsDefsPlan.lean:336`, same
sha256, taken verbatim as an explicit hypothesis; the assembler discharges it with
`N.fail_win_proof`). `N.a3_route` is the same theorem under the plan name. Constant: `C = 2d²`.

## Proof

Fix a bare-live history `u` (path `l = [v_t, …, v_0]`), `H = exH P l`, `X = exX P l`, a forest `par`,
`a` and `R`.

1. **Words** (§1, §2). `obsMass v R = a3rOm R (opRootSet v, v)`, the first-obstruction mass defined by
   recursion on the first letter (`a3r_om_eq`): a missing child or a child in `X` stops (mass `1/d`),
   any other child recurses. `a3rOm ≤ 1` (the first obstructions are prefix-free).
2. **The bare failure mass** (§3). `a3rF r σ`, by recursion: `(1/d) Σ_s [s fails at σ ? 1 :
   a3rF (r-1) (σ extended by the content of s)]`. It is at most the total mass `a3rEM σ r` of the
   failing extensions `(σ', s)` of `σ` (`a3r_F_le_EM`: the extensions of distinct non-failing slots
   are disjoint because slots are injective), and families of extensions of one length add up
   (`a3r_EM_family`). [FAIL-WIN] bounds `a3rEM` of a prefix by `bareWindow` (`a3r_EM_le_window`).
3. **Departures** (§4). `a3rJm c` = the latest pivot index of `c ∈ X` (least `j` with all path
   neighbours of `c` in `[v_j, …, v_0]`); `v_{jm c}` is adjacent to `c` (`a3r_jm_head`). The departure
   of `v` is `jm(i(v))`, its forward route `arm(v) ++ [v_j, …, v_0]` (§8).
4. **Coupling** (§7, `a3r_couple`). Invariant `a3rInv`: the route `σ` is live and ends at the node
   vertex `x`; every deleted vertex of `S` is visited or adjacent to a visited vertex `≠ x`; every path
   neighbour of `x` is visited; the arrival vertex is not alive. Then
   `a3rOm R N ≤ d·a3rF (R+1) σ + late R N`, by induction on `R`, matching the op-tree letters with the
   bare slots of `x`: a child sits in a unique slot (`slot_cover`, `slot_inj`); a visited child fails
   at once (and its subtree costs `≤ 1`); a fresh child in `X` with an earlier pivot fails one move
   later (`≥ 1/d`), with a later pivot it is *late*; a fresh child outside `X` keeps the invariant;
   the `d − #children` other slots fail at once (empty, outside `S`, visited) or one move later
   (a deleted earlier sibling or the parent `v⁻`, through the slot of its deleting neighbour). No
   explicit bijection is needed: the non-child slots are counted (`card_compl`).
5. **Late obstructions** (§9). A late first obstruction `γ` of `v`, ending at `c ∈ X` with
   `jm c > jm(i(v))` along vertices off the forward route, is charged to the reversed route
   `i(v), …, v, x₁, …, c, v_{jm c}, …, v_0` from the later departure `jm c`, failing at the slot of
   `i(v)` holding `v_{jm(i(v))}` (`a3r_rev_spec`); the map is injective (`a3r_rev_inj`), mass ratio
   `d²`. Lengths: all routes have `|σ| ≤ j + a + R + 2`.
6. **Assembly** (§10). Group the forward part by departure (`sum_fiberwise`, `a3r_fwd`) and the late
   part by the later departure (`a3r_late_charge`); each is `≤ d² Σ_j bareWindow P (a+R+4) j`.

## Reused (exact names)

Root: `SCGreen.bare_path_mass_spec`, `SCGreen.barePath_wpre`, `SCGreen.barePath_wpre_self`,
`SCGreen.barePath_wpre_tail`, `SCGreen.barePath_wpre_tail_live`, `SCGreen.barePath`, `SCGreen.wpre`,
`SCGreen.bareWindow`, `DirectedProblem.slot_cover`, `slot_adj`, `slot_inj`, `root_mem`,
`DirectedProblem.GS`, `Walks.IsLive`, `Walks.liveSet`, `Walks.mem_liveSet`, `SCGen.opState`,
`SCGen.kids`, `SCGen.mem_kids`, `SCGen.kids_root_mem`, `SCGen.length_kids`. Plan module:
`canonOrd`, `opRootSet`, `ObsBad`, `IsFirstObs`, `obsMass`, `wordsLe`, `FailSlot`, `FailWinStmt`.
SC-FOREST defs: `exH`, `exX`, `extG`, `extRoots`, `Rooted`, `depth`, `IsBFSForest`, `treeRoot`,
`parentOf`. Copied (upstream proof modules are not imported, §4c), prefix `a3r_`: `a3r_wpre_live`
(from `SCForest.N.same_charged_wpre_live`), `a3r_live_mem_S` (from `SCForest.N.fd_live_mem_S`),
`a3rArm`, `a3r_arm_spec`, `a3r_arm_cons`, `a3r_treeRoot_step`, `a3r_depth_*`, `a3r_rooted_of_adj`
(from `SCForest.N.fdArm`, `fd_arm_spec`, … in `SCForestForeDefs.lean`). Mathlib/core:
`Finset.sum_fiberwise`, `sum_biUnion`, `sum_image`, `sum_product`, `sum_add_sum_compl`,
`card_compl`, `card_image_of_injOn`, `card_biUnion_le`, `Nat.find`, `List.prefix_cons_iff`,
`List.isChain_append`, `List.nodup_append`, `List.suffix_iff_eq_drop`, `List.append_inj`,
`List.getElem?_inj`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

noncomputable section

namespace CritFPTAS
namespace SCArms
namespace N

open Finset Walks SimpleGraph SCGreen SCForest

/-! ## 1. Words of bounded length -/

lemma a3r_mem_wordsLe {d R : ℕ} {γ : List (Fin d)} : γ ∈ wordsLe d R ↔ γ.length ≤ R := by
  unfold wordsLe
  simp only [mem_biUnion, mem_range, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨k, hk, f, rfl⟩
    rw [List.length_ofFn]; omega
  · intro h
    exact ⟨γ.length, by omega, γ.get, List.ofFn_get γ⟩

lemma a3r_nil_mem_wordsLe {d R : ℕ} : ([] : List (Fin d)) ∈ wordsLe d R :=
  a3r_mem_wordsLe.2 (Nat.zero_le _)

/-- A sum over the words of length `≤ R + 1` splits at the first letter. -/
lemma a3r_sum_wordsLe_succ {d : ℕ} (R : ℕ) (f : List (Fin d) → ℝ) :
    ∑ γ ∈ wordsLe d (R + 1), f γ = f [] + ∑ k : Fin d, ∑ γ ∈ wordsLe d R, f (k :: γ) := by
  classical
  have hset : wordsLe d (R + 1) =
      insert [] ((univ ×ˢ wordsLe d R).image (fun p : Fin d × List (Fin d) => p.1 :: p.2)) := by
    ext γ
    rw [a3r_mem_wordsLe, mem_insert, mem_image]
    constructor
    · intro h
      cases γ with
      | nil => exact Or.inl rfl
      | cons k γ' =>
        refine Or.inr ⟨(k, γ'), mem_product.2 ⟨mem_univ _, a3r_mem_wordsLe.2 ?_⟩, rfl⟩
        show γ'.length ≤ R
        simp only [List.length_cons] at h; omega
    · rintro (rfl | ⟨⟨k, γ'⟩, hp, rfl⟩)
      · simp
      · have : γ'.length ≤ R := a3r_mem_wordsLe.1 (mem_product.1 hp).2
        simp only [List.length_cons]; omega
  have hnot : ([] : List (Fin d)) ∉
      (univ ×ˢ wordsLe d R).image (fun p : Fin d × List (Fin d) => p.1 :: p.2) := by
    simp
  have hinj : Set.InjOn (fun p : Fin d × List (Fin d) => p.1 :: p.2)
      ((univ ×ˢ wordsLe d R : Finset (Fin d × List (Fin d))) : Set (Fin d × List (Fin d))) := by
    intro p _ q _ h
    have h' := List.cons.inj h
    exact Prod.ext h'.1 h'.2
  rw [hset, sum_insert hnot, sum_image hinj, sum_product]

/-! ## 2. The canonical ordered-deletion tree of a node -/

section op

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
  (X : Finset V)

/-- The ordered-deletion children of the node `N = (T, x)` in the canonical slot order. -/
def a3rKids (N : Finset V × V) : List (Finset V × V) :=
  SCGen.kids (N.1.erase N.2) (canonOrd H N.1 N.2)

lemma a3r_opState_cons {d : ℕ} (N : Finset V × V) (k : Fin d) (γ : List (Fin d)) :
    SCGen.opState (canonOrd H) N (k :: γ) =
      match (a3rKids H N)[(k : ℕ)]? with
      | some p => SCGen.opState (canonOrd H) p γ
      | none => none := rfl

lemma a3r_opState_none {d : ℕ} {N : Finset V × V} {k : Fin d}
    (h : (a3rKids H N)[(k : ℕ)]? = none) (γ : List (Fin d)) :
    SCGen.opState (canonOrd H) N (k :: γ) = none := by
  rw [a3r_opState_cons, h]

lemma a3r_opState_some {d : ℕ} {N p : Finset V × V} {k : Fin d}
    (h : (a3rKids H N)[(k : ℕ)]? = some p) (γ : List (Fin d)) :
    SCGen.opState (canonOrd H) N (k :: γ) = SCGen.opState (canonOrd H) p γ := by
  rw [a3r_opState_cons, h]

/-- An obstruction at the address `γ` of the tree of the node `N` (as `ObsBad`, any root node). -/
def a3rBad {d : ℕ} (N : Finset V × V) (γ : List (Fin d)) : Prop :=
  γ ≠ [] ∧ match SCGen.opState (canonOrd H) N γ with
    | none => True
    | some p => p.2 ∈ X

/-- A first obstruction (as `IsFirstObs`, any root node). -/
def a3rFirst {d : ℕ} (N : Finset V × V) (γ : List (Fin d)) : Prop :=
  a3rBad H X N γ ∧ ∀ γ' : List (Fin d), γ' <+: γ → γ' ≠ γ → ¬ a3rBad H X N γ'

lemma a3r_isFirstObs_iff {d : ℕ} (par : V → Option V) (v : V) (γ : List (Fin d)) :
    IsFirstObs H X par v γ ↔ a3rFirst H X (opRootSet X par v, v) γ := Iff.rfl

lemma a3r_bad_nil {d : ℕ} (N : Finset V × V) : ¬ a3rBad H X N ([] : List (Fin d)) :=
  fun h => h.1 rfl

lemma a3r_bad_cons_none {d : ℕ} {N : Finset V × V} {k : Fin d}
    (h : (a3rKids H N)[(k : ℕ)]? = none) (γ : List (Fin d)) : a3rBad H X N (k :: γ) := by
  refine ⟨List.cons_ne_nil _ _, ?_⟩
  rw [a3r_opState_none H h]; trivial

lemma a3r_bad_cons_X {d : ℕ} {N p : Finset V × V} {k : Fin d}
    (h : (a3rKids H N)[(k : ℕ)]? = some p) (hX : p.2 ∈ X) : a3rBad H X N [k] := by
  refine ⟨List.cons_ne_nil _ _, ?_⟩
  rw [a3r_opState_some H h]
  exact hX

lemma a3r_bad_cons_notX {d : ℕ} {N p : Finset V × V} {k : Fin d}
    (h : (a3rKids H N)[(k : ℕ)]? = some p) (hX : p.2 ∉ X) (γ : List (Fin d)) :
    a3rBad H X N (k :: γ) ↔ a3rBad H X p γ := by
  unfold a3rBad
  rw [a3r_opState_some H h]
  cases γ with
  | nil => exact ⟨fun h' => absurd h'.2 hX, fun h' => absurd rfl h'.1⟩
  | cons k' γ' => exact ⟨fun h' => ⟨List.cons_ne_nil _ _, h'.2⟩, fun h' => ⟨List.cons_ne_nil _ _, h'.2⟩⟩

/-- After an obstructed first letter, only the one-letter word is a first obstruction. -/
lemma a3r_first_cons_stop {d : ℕ} {N : Finset V × V} {k : Fin d} (hstop : a3rBad H X N [k])
    (γ : List (Fin d)) : a3rFirst H X N (k :: γ) ↔ γ = [] := by
  constructor
  · rintro ⟨-, hmin⟩
    by_contra hne
    exact hmin [k] (List.cons_prefix_cons.2 ⟨rfl, List.nil_prefix⟩)
      (fun e => hne (List.cons.inj e).2.symm) hstop
  · rintro rfl
    refine ⟨hstop, fun γ' hγ' hne => ?_⟩
    rcases List.prefix_cons_iff.1 hγ' with rfl | ⟨t, rfl, ht⟩
    · exact a3r_bad_nil H X N
    · rw [List.prefix_nil] at ht; subst ht; exact absurd rfl hne

/-- Through an unobstructed child, first obstructions are those of the child. -/
lemma a3r_first_cons_go {d : ℕ} {N p : Finset V × V} {k : Fin d}
    (h : (a3rKids H N)[(k : ℕ)]? = some p) (hX : p.2 ∉ X) (γ : List (Fin d)) :
    a3rFirst H X N (k :: γ) ↔ a3rFirst H X p γ := by
  unfold a3rFirst
  rw [a3r_bad_cons_notX H X h hX]
  constructor
  · rintro ⟨hb, hmin⟩
    refine ⟨hb, fun γ' hγ' hne => ?_⟩
    rw [← a3r_bad_cons_notX H X h hX]
    exact hmin (k :: γ') (List.cons_prefix_cons.2 ⟨rfl, hγ'⟩) (fun e => hne (List.cons.inj e).2)
  · rintro ⟨hb, hmin⟩
    refine ⟨hb, fun γ' hγ' hne => ?_⟩
    rcases List.prefix_cons_iff.1 hγ' with rfl | ⟨t, rfl, ht⟩
    · exact a3r_bad_nil H X N
    · rw [a3r_bad_cons_notX H X h hX]
      exact hmin t ht (fun e => hne (by rw [e]))

/-! ### The first-obstruction mass, recursively -/

/-- `Σ_{first obstructions γ from N, |γ| ≤ R} d^{-|γ|}`, by recursion on `R`. -/
def a3rOm (d : ℕ) : ℕ → Finset V × V → ℝ
  | 0, _ => 0
  | R + 1, N => ∑ k : Fin d, (d : ℝ)⁻¹ *
      (match (a3rKids H N)[(k : ℕ)]? with
        | none => 1
        | some p => if p.2 ∈ X then 1 else a3rOm d R p)

open Classical in
lemma a3r_om_eq {d : ℕ} : ∀ (R : ℕ) (N : Finset V × V),
    ∑ γ ∈ (wordsLe d R).filter (a3rFirst H X N), ((d : ℝ)⁻¹) ^ γ.length = a3rOm H X d R N
  | 0, N => by
    simp only [a3rOm]
    apply sum_eq_zero
    intro γ hγ
    obtain ⟨hw, hf⟩ := mem_filter.1 hγ
    have h0 : γ = [] := List.eq_nil_of_length_eq_zero (by have := a3r_mem_wordsLe.1 hw; omega)
    subst h0
    exact absurd hf.1 (a3r_bad_nil H X N)
  | R + 1, N => by
    rw [sum_filter, a3r_sum_wordsLe_succ, if_neg (fun h => a3r_bad_nil H X N h.1), zero_add]
    simp only [a3rOm]
    apply sum_congr rfl
    intro k _
    have hstop_sum : a3rBad H X N [k] →
        ∑ γ ∈ wordsLe d R, (if a3rFirst H X N (k :: γ) then ((d : ℝ)⁻¹) ^ (k :: γ).length else 0) =
          (d : ℝ)⁻¹ * 1 := by
      intro hb
      simp_rw [a3r_first_cons_stop H X hb]
      rw [sum_ite_eq' (wordsLe d R) [] (fun γ => ((d : ℝ)⁻¹) ^ (k :: γ).length),
        if_pos a3r_nil_mem_wordsLe]
      simp
    cases hk : (a3rKids H N)[(k : ℕ)]? with
    | none => exact hstop_sum (a3r_bad_cons_none H X hk [])
    | some p =>
      dsimp only
      by_cases hX : p.2 ∈ X
      · rw [if_pos hX]; exact hstop_sum (a3r_bad_cons_X H X hk hX)
      · rw [if_neg hX, ← a3r_om_eq R p, sum_filter, mul_sum]
        apply sum_congr rfl
        intro γ _
        rw [a3r_first_cons_go H X hk hX]
        split_ifs <;> simp [pow_succ, mul_comm]

lemma a3r_om_nonneg {d : ℕ} : ∀ (R : ℕ) (N : Finset V × V), 0 ≤ a3rOm H X d R N
  | 0, _ => le_rfl
  | R + 1, N => by
    simp only [a3rOm]
    apply sum_nonneg
    intro k _
    apply mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg d))
    split
    · exact zero_le_one
    · split_ifs
      · exact zero_le_one
      · exact a3r_om_nonneg R _

lemma a3r_om_le_one {d : ℕ} (hd : 0 < d) : ∀ (R : ℕ) (N : Finset V × V), a3rOm H X d R N ≤ 1
  | 0, _ => zero_le_one
  | R + 1, N => by
    simp only [a3rOm]
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    calc ∑ k : Fin d, (d : ℝ)⁻¹ * _ ≤ ∑ _k : Fin d, (d : ℝ)⁻¹ * 1 := by
          apply sum_le_sum
          intro k _
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 hd'.le)
          split
          · exact le_rfl
          · split_ifs
            · exact le_rfl
            · exact a3r_om_le_one hd R _
      _ = 1 := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, mul_inv_cancel₀ hd'.ne']

/-! ### Vertices along an address, and the late first obstructions -/

/-- The vertices of the nodes along the address `γ` (the root node excluded). -/
def a3rVerts {d : ℕ} : Finset V × V → List (Fin d) → List V
  | _, [] => []
  | N, k :: γ =>
    match (a3rKids H N)[(k : ℕ)]? with
    | none => []
    | some p => p.2 :: a3rVerts p γ

lemma a3r_verts_some {d : ℕ} {N p : Finset V × V} {k : Fin d}
    (h : (a3rKids H N)[(k : ℕ)]? = some p) (γ : List (Fin d)) :
    a3rVerts H N (k :: γ) = p.2 :: a3rVerts H p γ := by
  simp only [a3rVerts, h]

/-- The address `γ` ends at a vertex of `X` whose latest pivot index exceeds `jL`, and its vertices
avoid the list `A`. -/
def a3rLateEnd {d : ℕ} (jm : V → ℕ) (jL : ℕ) (A : List V) (N : Finset V × V)
    (γ : List (Fin d)) : Prop :=
  (∀ y ∈ a3rVerts H N γ, y ∉ A) ∧
    ∃ q, SCGen.opState (canonOrd H) N γ = some q ∧ q.2 ∈ X ∧ jL < jm q.2

lemma a3r_lateEnd_none {d : ℕ} (jm : V → ℕ) (jL : ℕ) (A : List V) {N : Finset V × V} {k : Fin d}
    (h : (a3rKids H N)[(k : ℕ)]? = none) (γ : List (Fin d)) :
    ¬ a3rLateEnd H X jm jL A N (k :: γ) := by
  rintro ⟨-, q, hq, -⟩
  rw [a3r_opState_none H h] at hq
  exact absurd hq (by simp)

lemma a3r_lateEnd_some {d : ℕ} (jm : V → ℕ) (jL : ℕ) (A : List V) {N p : Finset V × V}
    {k : Fin d} (h : (a3rKids H N)[(k : ℕ)]? = some p) (γ : List (Fin d)) :
    a3rLateEnd H X jm jL A N (k :: γ) ↔ p.2 ∉ A ∧ a3rLateEnd H X jm jL A p γ := by
  unfold a3rLateEnd
  rw [a3r_verts_some H h, a3r_opState_some H h]
  simp only [List.mem_cons, forall_eq_or_imp]
  tauto

/-- The late first-obstruction mass, recursively. -/
def a3rLate (d : ℕ) (jm : V → ℕ) (jL : ℕ) (A : List V) : ℕ → Finset V × V → ℝ
  | 0, _ => 0
  | R + 1, N => ∑ k : Fin d, (d : ℝ)⁻¹ *
      (match (a3rKids H N)[(k : ℕ)]? with
        | none => 0
        | some p => if p.2 ∈ A then 0 else if p.2 ∈ X then (if jL < jm p.2 then 1 else 0)
            else a3rLate d jm jL A R p)

open Classical in
lemma a3r_late_eq {d : ℕ} (jm : V → ℕ) (jL : ℕ) (A : List V) : ∀ (R : ℕ) (N : Finset V × V),
    ∑ γ ∈ (wordsLe d R).filter (fun γ => a3rFirst H X N γ ∧ a3rLateEnd H X jm jL A N γ),
      ((d : ℝ)⁻¹) ^ γ.length = a3rLate H X d jm jL A R N
  | 0, N => by
    simp only [a3rLate]
    apply sum_eq_zero
    intro γ hγ
    obtain ⟨hw, hf, -⟩ := mem_filter.1 hγ
    have h0 : γ = [] := List.eq_nil_of_length_eq_zero (by have := a3r_mem_wordsLe.1 hw; omega)
    subst h0
    exact absurd hf.1 (a3r_bad_nil H X N)
  | R + 1, N => by
    rw [sum_filter, a3r_sum_wordsLe_succ, if_neg (fun h => a3r_bad_nil H X N h.1.1), zero_add]
    simp only [a3rLate]
    apply sum_congr rfl
    intro k _
    cases hk : (a3rKids H N)[(k : ℕ)]? with
    | none =>
      dsimp only
      rw [mul_zero]
      apply sum_eq_zero
      intro γ _
      rw [if_neg (fun h => a3r_lateEnd_none H X jm jL A hk γ h.2)]
    | some p =>
      dsimp only
      simp_rw [a3r_lateEnd_some H X jm jL A hk]
      by_cases hA : p.2 ∈ A
      · rw [if_pos hA, mul_zero]
        apply sum_eq_zero
        intro γ _
        rw [if_neg (fun h => h.2.1 hA)]
      rw [if_neg hA]
      by_cases hX : p.2 ∈ X
      · rw [if_pos hX]
        simp_rw [a3r_first_cons_stop H X (a3r_bad_cons_X H X hk hX)]
        have hpt : ∀ γ : List (Fin d),
            (if γ = [] ∧ p.2 ∉ A ∧ a3rLateEnd H X jm jL A p γ then ((d : ℝ)⁻¹) ^ (k :: γ).length
              else 0) =
            if γ = [] then (if jL < jm p.2 then (d : ℝ)⁻¹ else 0) else 0 := by
          intro γ
          by_cases hγ : γ = []
          · subst hγ
            have he : a3rLateEnd H X jm jL A p ([] : List (Fin d)) ↔ jL < jm p.2 := by
              unfold a3rLateEnd
              constructor
              · rintro ⟨-, q, hq, -, hj⟩
                have : q = p := (Option.some.inj hq).symm
                subst this; exact hj
              · intro hj
                exact ⟨fun y hy => by simp [a3rVerts] at hy, p, rfl, hX, hj⟩
            by_cases hj : jL < jm p.2
            · rw [if_pos ⟨rfl, hA, he.2 hj⟩, if_pos rfl, if_pos hj]; simp
            · rw [if_neg (fun h => hj (he.1 h.2.2)), if_pos rfl, if_neg hj]
          · rw [if_neg (fun h => hγ h.1), if_neg hγ]
        simp_rw [hpt]
        rw [sum_ite_eq' (wordsLe d R) [] (fun _ => if jL < jm p.2 then (d : ℝ)⁻¹ else 0),
          if_pos a3r_nil_mem_wordsLe]
        split_ifs <;> simp
      · rw [if_neg hX, ← a3r_late_eq jm jL A R p, sum_filter, mul_sum]
        apply sum_congr rfl
        intro γ _
        rw [a3r_first_cons_go H X hk hX]
        by_cases hc : a3rFirst H X p γ ∧ a3rLateEnd H X jm jL A p γ
        · rw [if_pos ⟨hc.1, hA, hc.2⟩, if_pos hc]; simp [pow_succ, mul_comm]
        · rw [if_neg (fun h => hc ⟨h.1, h.2.2⟩), if_neg hc, mul_zero]

lemma a3r_late_nonneg {d : ℕ} (jm : V → ℕ) (jL : ℕ) (A : List V) :
    ∀ (R : ℕ) (N : Finset V × V), 0 ≤ a3rLate H X d jm jL A R N
  | 0, _ => le_rfl
  | R + 1, N => by
    simp only [a3rLate]
    apply sum_nonneg
    intro k _
    apply mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg d))
    split
    · exact le_rfl
    · split_ifs
      · exact le_rfl
      · exact zero_le_one
      · exact le_rfl
      · exact a3r_late_nonneg jm jL A R _

end op

/-! ## 3. The bare walk on lists: failure mass and failing extensions -/

section bare

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- One bare move on a list (newest first): prepend the content of slot `s` at the head. -/
def a3rStepL (σ : List V) (s : Fin d) : List V :=
  match σ.head? with
  | none => σ
  | some x =>
    match P.slots x σ.tail.head? s with
    | none => σ
    | some y => y :: σ

open Classical in
/-- The bare failure mass within `r` moves from the list `σ`, by recursion on `r`. -/
def a3rF : ℕ → List V → ℝ
  | 0, _ => 0
  | r + 1, σ => ∑ s : Fin d, (d : ℝ)⁻¹ * (if FailSlot P σ s then 1 else a3rF r (a3rStepL P σ s))

lemma a3r_F_nonneg : ∀ (r : ℕ) (σ : List V), 0 ≤ a3rF P r σ
  | 0, _ => le_rfl
  | r + 1, σ => by
    classical
    simp only [a3rF]
    apply sum_nonneg
    intro s _
    apply mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg d))
    split_ifs
    · exact zero_le_one
    · exact a3r_F_nonneg r _

lemma a3r_F_ge_fail {σ : List V} {s : Fin d} (h : FailSlot P σ s) (r : ℕ) :
    (d : ℝ)⁻¹ ≤ a3rF P (r + 1) σ := by
  classical
  simp only [a3rF]
  have hnn : ∀ s' ∈ (univ : Finset (Fin d)), 0 ≤ (d : ℝ)⁻¹ *
      (if FailSlot P σ s' then 1 else a3rF P r (a3rStepL P σ s')) := by
    intro s' _
    apply mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg d))
    split_ifs
    · exact zero_le_one
    · exact a3r_F_nonneg P r _
  have := single_le_sum hnn (mem_univ s)
  rw [if_pos h, mul_one] at this
  exact this

/-- A slot holding a vertex of the list fails. -/
lemma a3r_fail_of_mem {σ : List V} {x y : V} {s : Fin d} (hx : σ.head? = some x)
    (hs : P.slots x σ.tail.head? s = some y) (hy : y ∈ σ) : FailSlot P σ s := by
  intro x' hx' y' hy'
  rw [hx, Option.some.injEq] at hx'
  subst hx'
  rw [hs, Option.some.injEq] at hy'
  subst hy'
  exact Or.inr hy

/-- A slot holding a fresh vertex of `S` does not fail, and the move prepends it. -/
lemma a3r_notFail_of_fresh {σ : List V} {x y : V} {s : Fin d} (hx : σ.head? = some x)
    (hs : P.slots x σ.tail.head? s = some y) (hyS : y ∈ P.S) (hy : y ∉ σ) :
    ¬ FailSlot P σ s ∧ a3rStepL P σ s = y :: σ := by
  refine ⟨fun h => ?_, ?_⟩
  · rcases h x hx y hs with h' | h'
    · exact h' hyS
    · exact hy h'
  · simp only [a3rStepL, hx, hs]

/-- A slot that does not fail holds a fresh vertex of `S`, and the move prepends it. -/
lemma a3r_notFail {σ : List V} {s : Fin d} (h : ¬ FailSlot P σ s) :
    ∃ x y, σ.head? = some x ∧ P.slots x σ.tail.head? s = some y ∧ y ∈ P.S ∧ y ∉ σ ∧
      a3rStepL P σ s = y :: σ := by
  unfold FailSlot at h
  push Not at h
  obtain ⟨x, hx, y, hs, hyS, hy⟩ := h
  exact ⟨x, y, hx, hs, hyS, hy, by simp only [a3rStepL, hx, hs]⟩

/-- Vertices of a live list of `G[S]` lie in `S` (copy of `SCForest.N.fd_live_mem_S`). -/
lemma a3r_live_mem_S : ∀ (σ : List V), σ.IsChain P.GS.Adj →
    σ.getLast? = some P.root → ∀ v ∈ σ, v ∈ P.S
  | [], _, _, v, hv => by simp at hv
  | [a], _, hl, v, hv => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    simp only [List.mem_singleton] at hv
    rw [hv, hl]
    exact P.root_mem
  | a :: b :: rest, hc, hl, v, hv => by
    rw [List.isChain_cons_cons] at hc
    rw [List.getLast?_cons_cons] at hl
    rcases List.mem_cons.1 hv with rfl | hv
    · exact hc.1.2.1
    · exact a3r_live_mem_S (b :: rest) hc.2 hl v hv

lemma a3r_live_mem_S' {σ : List V} (hσ : IsLive P.GS P.root σ) {v : V} (hv : v ∈ σ) : v ∈ P.S :=
  a3r_live_mem_S P σ hσ.2.2 hσ.1 v hv

/-- Prepending a fresh neighbour of the head keeps a list live. -/
lemma a3r_live_cons {σ : List V} (hσ : IsLive P.GS P.root σ) {x y : V} (hx : σ.head? = some x)
    (hadj : P.GS.Adj y x) (hy : y ∉ σ) : IsLive P.GS P.root (y :: σ) := by
  obtain ⟨rest, rfl⟩ : ∃ rest, σ = x :: rest := by
    cases σ with
    | nil => simp at hx
    | cons a rest => simp only [List.head?_cons, Option.some.injEq] at hx; exact ⟨rest, by rw [hx]⟩
  refine ⟨?_, List.nodup_cons.2 ⟨hy, hσ.2.1⟩, List.isChain_cons_cons.2 ⟨hadj, hσ.2.2⟩⟩
  rw [List.getLast?_cons_cons]; exact hσ.1

/-- The step of a non-failing slot from a live list is live. -/
lemma a3r_step_live {σ : List V} (hσ : IsLive P.GS P.root σ) {s : Fin d} (h : ¬ FailSlot P σ s) :
    IsLive P.GS P.root (a3rStepL P σ s) := by
  obtain ⟨x, y, hx, hs, hyS, hy, he⟩ := a3r_notFail P h
  rw [he]
  have hxS : x ∈ P.S := a3r_live_mem_S' P hσ (List.mem_of_mem_head? hx)
  have hG := (P.slot_adj _ _ _ _ hs).1
  exact a3r_live_cons P hσ hx ⟨hG.symm, hyS, hxS⟩ hy

open Classical in
/-- The failing extensions of `σ` within `r` moves: a live list `σ'` extending `σ` with
`|σ'| + 1 ≤ |σ| + r`, and a failing slot at its head. -/
def a3rExt (σ : List V) (r : ℕ) : Finset (List V × Fin d) :=
  ((liveSet P.GS P.root) ×ˢ (univ : Finset (Fin d))).filter
    (fun e => σ <:+ e.1 ∧ e.1.length + 1 ≤ σ.length + r ∧ FailSlot P e.1 e.2)

/-- Their total mass relative to `σ`: `Σ d^{-(|σ'| + 1 - |σ|)}`. -/
def a3rEM (σ : List V) (r : ℕ) : ℝ :=
  ∑ e ∈ a3rExt P σ r, ((d : ℝ)⁻¹) ^ (e.1.length + 1 - σ.length)

lemma a3r_mem_ext {σ : List V} {r : ℕ} {e : List V × Fin d} :
    e ∈ a3rExt P σ r ↔ IsLive P.GS P.root e.1 ∧ σ <:+ e.1 ∧ e.1.length + 1 ≤ σ.length + r ∧
      FailSlot P e.1 e.2 := by
  classical
  unfold a3rExt
  rw [mem_filter, mem_product, mem_liveSet]
  simp only [mem_univ, and_true]

lemma a3r_EM_nonneg (σ : List V) (r : ℕ) : 0 ≤ a3rEM P σ r :=
  sum_nonneg (fun _ _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg d)) _)

/-- Two suffixes of one list of equal lengths are equal. -/
lemma a3r_suffix_eq {l₁ l₂ l : List V} (h₁ : l₁ <:+ l) (h₂ : l₂ <:+ l)
    (hlen : l₁.length = l₂.length) : l₁ = l₂ := by
  rw [List.suffix_iff_eq_drop] at h₁ h₂
  rw [h₁, h₂, hlen]

/-- **F ≤ EM**: the recursive failure mass is at most the mass of the failing extensions. -/
theorem a3r_F_le_EM : ∀ (r : ℕ) (σ : List V), IsLive P.GS P.root σ → a3rF P r σ ≤ a3rEM P σ r
  | 0, σ, _ => a3r_EM_nonneg P σ 0
  | r + 1, σ, hσ => by
    classical
    have hd0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg d)
    -- step 1: the recursion with the induction hypothesis
    have h1 : a3rF P (r + 1) σ ≤ ∑ s : Fin d, (d : ℝ)⁻¹ *
        (if FailSlot P σ s then 1 else a3rEM P (a3rStepL P σ s) r) := by
      simp only [a3rF]
      apply sum_le_sum
      intro s _
      apply mul_le_mul_of_nonneg_left _ hd0
      split_ifs with hf
      · exact le_rfl
      · exact a3r_F_le_EM r _ (a3r_step_live P hσ hf)
    refine h1.trans ?_
    -- step 2: the disjoint pieces of `a3rExt σ (r + 1)`
    set Fs := (univ : Finset (Fin d)).filter (FailSlot P σ) with hFs
    set NF := (univ : Finset (Fin d)).filter (fun s => ¬ FailSlot P σ s) with hNF
    set A0 := Fs.image (fun s => (σ, s)) with hA0
    set B := NF.biUnion (fun s => a3rExt P (a3rStepL P σ s) r) with hB
    have hmass : ∀ s ∈ NF, ∀ e ∈ a3rExt P (a3rStepL P σ s) r,
        ((d : ℝ)⁻¹) ^ (e.1.length + 1 - σ.length) =
          (d : ℝ)⁻¹ * ((d : ℝ)⁻¹) ^ (e.1.length + 1 - (a3rStepL P σ s).length) := by
      intro s hs e he
      obtain ⟨x, y, hx, hsl, hyS, hy, hst⟩ := a3r_notFail P (mem_filter.1 hs).2
      rw [hst] at he ⊢
      have hle := ((a3r_mem_ext P).1 he).2.1.length_le
      simp only [List.length_cons] at hle ⊢
      rw [← pow_succ']
      congr 1
      omega
    have hsub : A0 ∪ B ⊆ a3rExt P σ (r + 1) := by
      intro e he
      rcases mem_union.1 he with he | he
      · obtain ⟨s, hs, rfl⟩ := mem_image.1 he
        exact (a3r_mem_ext P).2 ⟨hσ, List.suffix_refl _, by dsimp only; omega, (mem_filter.1 hs).2⟩
      · obtain ⟨s, hs, he⟩ := mem_biUnion.1 he
        obtain ⟨x, y, hx, hsl, hyS, hy, hst⟩ := a3r_notFail P (mem_filter.1 hs).2
        rw [hst] at he
        obtain ⟨h1, h2, h3, h4⟩ := (a3r_mem_ext P).1 he
        refine (a3r_mem_ext P).2 ⟨h1, (List.suffix_cons y σ).trans h2, ?_, h4⟩
        simp only [List.length_cons] at h3; omega
    have hdisj : Disjoint A0 B := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨s, hs, rfl⟩ := mem_image.1 he1
      obtain ⟨s', hs', he⟩ := mem_biUnion.1 he2
      obtain ⟨x, y, hx, hsl, hyS, hy, hst⟩ := a3r_notFail P (mem_filter.1 hs').2
      rw [hst] at he
      have := ((a3r_mem_ext P).1 he).2.1.length_le
      simp only [List.length_cons] at this; omega
    have hpw : (↑NF : Set (Fin d)).PairwiseDisjoint (fun s => a3rExt P (a3rStepL P σ s) r) := by
      intro s hs s' hs' hne
      rw [Function.onFun, Finset.disjoint_left]
      intro e he he'
      obtain ⟨x, y, hx, hsl, hyS, hy, hst⟩ := a3r_notFail P (mem_filter.1 (mem_coe.1 hs)).2
      obtain ⟨x', y', hx', hsl', hyS', hy', hst'⟩ := a3r_notFail P (mem_filter.1 (mem_coe.1 hs')).2
      rw [hst] at he
      rw [hst'] at he'
      rw [hx, Option.some.injEq] at hx'
      subst hx'
      have e1 := ((a3r_mem_ext P).1 he).2.1
      have e2 := ((a3r_mem_ext P).1 he').2.1
      have heq := a3r_suffix_eq e1 e2 (by simp)
      have hyy : y = y' := (List.cons.inj heq).1
      subst hyy
      exact hne (P.slot_inj _ _ _ _ _ hsl hsl')
    have hinj : Set.InjOn (fun s : Fin d => (σ, s)) ↑Fs := by
      intro s _ s' _ h; exact (Prod.mk.inj h).2
    calc ∑ s : Fin d, (d : ℝ)⁻¹ * (if FailSlot P σ s then 1 else a3rEM P (a3rStepL P σ s) r)
        = ∑ s ∈ Fs, (d : ℝ)⁻¹ + ∑ s ∈ NF, (d : ℝ)⁻¹ * a3rEM P (a3rStepL P σ s) r := by
          simp_rw [mul_ite, mul_one]
          rw [sum_ite]
      _ = ∑ e ∈ A0 ∪ B, ((d : ℝ)⁻¹) ^ (e.1.length + 1 - σ.length) := by
          rw [sum_union hdisj, sum_image hinj, sum_biUnion hpw]
          congr 1
          · apply sum_congr rfl; intro s _; simp
          · apply sum_congr rfl
            intro s hs
            unfold a3rEM
            rw [mul_sum]
            apply sum_congr rfl
            intro e he
            exact (hmass s hs e he).symm
      _ ≤ a3rEM P σ (r + 1) :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg hd0 _)

/-- A family of extensions of `σ0` of one length `|σ0| + m`, pairwise distinct: the masses of their
failing extensions add up (relative weight `d^{-m}`) to at most the masses from `σ0`. -/
theorem a3r_EM_family {ι : Type*} (S : Finset ι) (τ : ι → List V) (σ0 : List V) (m r : ℕ)
    (hsuf : ∀ i ∈ S, σ0 <:+ τ i ∧ (τ i).length = σ0.length + m)
    (hinj : ∀ i ∈ S, ∀ i' ∈ S, τ i = τ i' → i = i') :
    ∑ i ∈ S, ((d : ℝ)⁻¹) ^ m * a3rEM P (τ i) r ≤ a3rEM P σ0 (m + r) := by
  classical
  have hd0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg d)
  have hpw : (↑S : Set ι).PairwiseDisjoint (fun i => a3rExt P (τ i) r) := by
    intro i hi i' hi' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e he he'
    have e1 := ((a3r_mem_ext P).1 he).2.1
    have e2 := ((a3r_mem_ext P).1 he').2.1
    have hl1 := (hsuf i (mem_coe.1 hi)).2
    have hl2 := (hsuf i' (mem_coe.1 hi')).2
    exact hne (hinj i (mem_coe.1 hi) i' (mem_coe.1 hi') (a3r_suffix_eq e1 e2 (by rw [hl1, hl2])))
  have hsub : S.biUnion (fun i => a3rExt P (τ i) r) ⊆ a3rExt P σ0 (m + r) := by
    intro e he
    obtain ⟨i, hi, he⟩ := mem_biUnion.1 he
    obtain ⟨h1, h2, h3, h4⟩ := (a3r_mem_ext P).1 he
    obtain ⟨hs, hl⟩ := hsuf i hi
    exact (a3r_mem_ext P).2 ⟨h1, hs.trans h2, by omega, h4⟩
  calc ∑ i ∈ S, ((d : ℝ)⁻¹) ^ m * a3rEM P (τ i) r
      = ∑ e ∈ S.biUnion (fun i => a3rExt P (τ i) r), ((d : ℝ)⁻¹) ^ (e.1.length + 1 - σ0.length) := by
        rw [sum_biUnion hpw]
        apply sum_congr rfl
        intro i hi
        unfold a3rEM
        rw [mul_sum]
        apply sum_congr rfl
        intro e he
        have hle := ((a3r_mem_ext P).1 he).2.1.length_le
        have hl := (hsuf i hi).2
        rw [← pow_add]
        congr 1
        omega
    _ ≤ a3rEM P σ0 (m + r) := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg hd0 _)

end bare

/-- **[FAIL-WIN] applied to all failing extensions** of a bare-live prefix, in any window
`r' ≥ r`. -/
lemma a3r_EM_le_window {d : ℕ} (hFW : FailWinStmt d) {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) {j : ℕ} (w : Word d j) (hw : (P.bareRun w).isSome = true)
    (r r' : ℕ) (hr : r ≤ r') :
    a3rEM P (barePath P w) r ≤ bareWindow P r' j w := by
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hw
  have hlen : (barePath P w).length = j + 1 := (bare_path_mass_spec P w bs hbs).2.1
  have := hFW V P w hw r' (a3rExt P (barePath P w) r) (fun e he => by
    obtain ⟨h1, h2, h3, h4⟩ := (a3r_mem_ext P).1 he
    exact ⟨(mem_liveSet _).2 h1, h2, by rw [hlen] at h3; omega, h4⟩)
  refine le_trans (le_of_eq ?_) this
  unfold a3rEM
  apply sum_congr rfl
  intro e _
  rw [hlen]
  congr 1
  omega

/-! ## 4. Prefix paths of a bare-live history, the exterior, and the latest pivot index -/

section prefixes

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- Prefixes of bare-live words are bare-live (copy of `SCForest.N.same_charged_wpre_live`). -/
lemma a3r_wpre_live : ∀ (t : ℕ) (u : Word d t),
    (P.bareRun u).isSome = true → ∀ j (hj : j ≤ t), (P.bareRun (wpre u j hj)).isSome = true
  | 0, u, hu, j, hj => by
    obtain rfl : j = 0 := by omega
    rw [barePath_wpre_self u hj]; exact hu
  | t + 1, u, hu, j, hj => by
    rcases Nat.lt_or_ge j (t + 1) with hlt | hge
    · rw [barePath_wpre_tail u j hj (by omega)]
      exact a3r_wpre_live t (Fin.tail u) (barePath_wpre_tail_live P u hu) j (by omega)
    · obtain rfl : j = t + 1 := by omega
      rw [barePath_wpre_self u hj]; exact hu

lemma a3r_path_spec {t : ℕ} (u : Word d t) (hu : P.bareLiveP t u) :
    IsLive P.GS P.root (barePath P u) ∧ (barePath P u).length = t + 1 := by
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hu
  have := bare_path_mass_spec P u bs hbs
  exact ⟨this.1, this.2.1⟩

lemma a3r_drop_live {t : ℕ} (u : Word d t) (hu : P.bareLiveP t u) (j : ℕ) (hj : j ≤ t) :
    IsLive P.GS P.root ((barePath P u).drop (t - j)) ∧
      ((barePath P u).drop (t - j)).length = j + 1 := by
  rw [← barePath_wpre P u hu j hj]
  exact a3r_path_spec P (wpre u j hj) (a3r_wpre_live P t u hu j hj)

lemma a3r_mem_exX {l : List V} {c : V} : c ∈ exX P l ↔ c ∉ l ∧ ∃ y ∈ l, P.GS.Adj y c := by
  simp [exX, extRoots]

lemma a3r_exH_adj {l : List V} {x y : V} : (exH P l).Adj x y ↔ P.GS.Adj x y ∧ x ∉ l ∧ y ∉ l := by
  show P.GS.Adj x y ∧ x ∉ l.toFinset ∧ y ∉ l.toFinset ↔ _
  simp only [List.mem_toFinset]

lemma a3r_rooted_notMem {l : List V} {x : V} (hx : Rooted (exH P l) (exX P l) x) : x ∉ l := by
  obtain ⟨i, hi, ⟨p⟩⟩ := hx
  intro hxl
  cases p with
  | nil => exact ((a3r_mem_exX P).1 hi).1 hxl
  | cons h _ => exact ((a3r_exH_adj P).1 h).2.1 hxl

end prefixes

section lists

variable {α : Type*}

lemma a3r_drop_suffix (l : List α) {t j j' : ℕ} (hj : j ≤ j') (hj' : j' ≤ t) :
    l.drop (t - j) <:+ l.drop (t - j') := by
  have : l.drop (t - j) = (l.drop (t - j')).drop (j' - j) := by
    rw [List.drop_drop]; congr 1; omega
  rw [this]; exact List.drop_suffix _ _

lemma a3r_drop_cons (l : List α) {t j : ℕ} (hlen : l.length = t + 1) (hj : j < t) :
    l.drop (t - (j + 1)) = l[t - (j + 1)]'(by omega) :: l.drop (t - j) := by
  have e : t - (j + 1) + 1 = t - j := by omega
  rw [List.drop_eq_getElem_cons (by omega), e]

lemma a3r_drop_last (l : List α) {t : ℕ} (hlen : l.length = t + 1) :
    l.drop (t - 0) = [l[t]'(by omega)] := by
  rw [Nat.sub_zero, List.drop_eq_getElem_cons (by omega), List.drop_of_length_le (by omega)]

end lists

section jm

variable {V : Type*} [DecidableEq V]

open Classical in
/-- **The latest pivot index** of `c` on the path `l = [v_t, …, v_0]`: the least `j` such that every
`G`-neighbour of `c` on `l` lies on the prefix `l.drop (t - j) = [v_j, …, v_0]`. -/
def a3rJm (G : SimpleGraph V) (l : List V) (t : ℕ) (c : V) : ℕ :=
  Nat.find (p := fun j => ∀ y ∈ l, G.Adj y c → y ∈ l.drop (t - j))
    ⟨t, fun y hy _ => by simpa using hy⟩

open Classical in
lemma a3r_jm_le (G : SimpleGraph V) (l : List V) (t : ℕ) (c : V) : a3rJm G l t c ≤ t := by
  unfold a3rJm
  exact Nat.find_min' _ (fun y hy _ => by simpa using hy)

open Classical in
lemma a3r_jm_spec (G : SimpleGraph V) (l : List V) (t : ℕ) (c : V) :
    ∀ y ∈ l, G.Adj y c → y ∈ l.drop (t - a3rJm G l t c) := by
  unfold a3rJm
  exact Nat.find_spec (p := fun j => ∀ y ∈ l, G.Adj y c → y ∈ l.drop (t - j)) _

open Classical in
lemma a3r_jm_min (G : SimpleGraph V) (l : List V) (t : ℕ) (c : V) :
    ∀ J < a3rJm G l t c, ¬ ∀ y ∈ l, G.Adj y c → y ∈ l.drop (t - J) := by
  unfold a3rJm
  intro J hJ
  exact Nat.find_min _ hJ

/-- The head `v_{jm c}` of the prefix at the latest pivot index is a neighbour of `c`. -/
lemma a3r_jm_head (G : SimpleGraph V) (l : List V) (t : ℕ) (hlen : l.length = t + 1) (c : V)
    (hc : ∃ y ∈ l, G.Adj y c) :
    ∃ y, (l.drop (t - a3rJm G l t c)).head? = some y ∧ G.Adj y c := by
  have hspec := a3r_jm_spec G l t c
  have hle := a3r_jm_le G l t c
  have hmin := a3r_jm_min G l t c
  rcases hJ : a3rJm G l t c with _ | J
  · rw [hJ] at hspec
    obtain ⟨y, hy, hadj⟩ := hc
    have hy' := hspec y hy hadj
    rw [a3r_drop_last l hlen, List.mem_singleton] at hy'
    refine ⟨l[t]'(by omega), ?_, hy' ▸ hadj⟩
    rw [a3r_drop_last l hlen]; rfl
  · rw [hJ] at hspec hle hmin
    have hm := hmin J (by omega)
    push Not at hm
    obtain ⟨y, hy, hadj, hnot⟩ := hm
    have hy' := hspec y hy hadj
    rw [a3r_drop_cons l hlen (by omega : J < t)] at hy' ⊢
    rcases List.mem_cons.1 hy' with h | h
    · exact ⟨_, rfl, h ▸ hadj⟩
    · exact absurd h hnot

end jm

/-! ## 5. Arms of a breadth-first forest (copies of the `SCForest.N.fd_*` forest tools) -/

section arm

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {X : Finset V}

lemma a3r_depth_spec {x : V} (hx : Rooted H X x) :
    ∃ i ∈ X, ∃ p : H.Walk x i, p.length = depth H X x := by
  obtain ⟨i₀, hi₀, hr⟩ := hx
  have hne : {r : ℕ | ∃ i ∈ X, ∃ p : H.Walk x i, p.length = r}.Nonempty :=
    ⟨_, i₀, hi₀, hr.some, rfl⟩
  exact Nat.sInf_mem hne

lemma a3r_depth_le_walk {x i : V} (hi : i ∈ X) (p : H.Walk x i) : depth H X x ≤ p.length :=
  Nat.sInf_le ⟨i, hi, p, rfl⟩

lemma a3r_depth_mem {i : V} (hi : i ∈ X) : depth H X i = 0 :=
  Nat.eq_zero_of_le_zero (a3r_depth_le_walk hi Walk.nil)

lemma a3r_mem_of_depth_zero {x : V} (hx : Rooted H X x) (h0 : depth H X x = 0) : x ∈ X := by
  obtain ⟨i, hi, p, hp⟩ := a3r_depth_spec hx
  rw [h0] at hp
  have := Walk.eq_of_length_eq_zero hp
  subst this
  exact hi

lemma a3r_rooted_of_adj {x y : V} (hx : Rooted H X x) (hxy : H.Adj y x) : Rooted H X y := by
  obtain ⟨i, hi, hr⟩ := hx
  exact ⟨i, hi, hxy.reachable.trans hr⟩

/-- The arm `[x, par x, …]` with `k + 1` vertices (copy of `SCForest.N.fdArm`). -/
def a3rArm (par : V → Option V) : ℕ → V → List V
  | 0, x => [x]
  | k + 1, x => x :: a3rArm par k ((par x).getD x)

lemma a3r_arm_cons (par : V → Option V) (k : ℕ) (x : V) : ∃ rest, a3rArm par k x = x :: rest := by
  cases k <;> exact ⟨_, rfl⟩

lemma a3r_treeRoot_step {par : V → Option V} {x p : V} (hp : par x = some p)
    (hdep : depth H X p + 1 = depth H X x) :
    treeRoot H X par x = treeRoot H X par p := by
  unfold treeRoot
  rw [← hdep, Function.iterate_succ_apply]
  simp [hp]

/-- **Arms** (copy of `SCForest.N.fd_arm_spec`). -/
lemma a3r_arm_spec {par : V → Option V} (hpar : IsBFSForest H X par) :
    ∀ (k : ℕ) (x : V), Rooted H X x → depth H X x = k →
      (a3rArm par k x).length = k + 1 ∧ (a3rArm par k x).IsChain H.Adj ∧ (a3rArm par k x).Nodup ∧
      (a3rArm par k x).getLast? = some (treeRoot H X par x) ∧ treeRoot H X par x ∈ X ∧
      (∀ v ∈ a3rArm par k x, Rooted H X v ∧ treeRoot H X par v = treeRoot H X par x ∧
        depth H X v ≤ k)
  | 0, x, hx, h0 => by
    have hX : x ∈ X := a3r_mem_of_depth_zero hx h0
    have htr : treeRoot H X par x = x := by simp [treeRoot, h0]
    refine ⟨rfl, List.isChain_singleton _, List.nodup_singleton _, by simp [a3rArm, htr],
      by rw [htr]; exact hX, ?_⟩
    intro v hv
    simp only [a3rArm, List.mem_singleton] at hv
    subst hv
    exact ⟨hx, rfl, h0.le⟩
  | k + 1, x, hx, hk => by
    have hxX : x ∉ X := fun h => by rw [a3r_depth_mem h] at hk; omega
    obtain ⟨p, hp, hadj, hdep⟩ := (hpar x).1 ⟨hx, hxX⟩
    have hpr : Rooted H X p := a3r_rooted_of_adj hx hadj.symm
    have hpk : depth H X p = k := by omega
    have htr := a3r_treeRoot_step hp hdep
    obtain ⟨hlen, hch, hnd, hlast, hX, hmem⟩ := a3r_arm_spec hpar k p hpr hpk
    have harm : a3rArm par (k + 1) x = x :: a3rArm par k p := by simp [a3rArm, hp]
    obtain ⟨rest, hrest⟩ := a3r_arm_cons par k p
    rw [harm]
    refine ⟨by simp [hlen], ?_, ?_, ?_, by rw [htr]; exact hX, ?_⟩
    · rw [hrest] at hch ⊢
      exact List.isChain_cons_cons.2 ⟨hadj, hch⟩
    · refine List.nodup_cons.2 ⟨fun hm => ?_, hnd⟩
      have := (hmem x hm).2.2
      omega
    · rw [hrest] at hlast ⊢
      rw [List.getLast?_cons_cons, hlast, htr]
    · intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · exact ⟨hx, rfl, hk.le⟩
      · obtain ⟨h1, h2, h3⟩ := hmem v hv
        exact ⟨h1, h2.trans htr.symm, by omega⟩

/-- The second vertex of the arm of a vertex of depth `k + 1` is its parent. -/
lemma a3r_arm_succ (par : V → Option V) (k : ℕ) (x : V) :
    ∃ rest, a3rArm par (k + 1) x = x :: parentOf par x :: rest := by
  obtain ⟨rest, hrest⟩ := a3r_arm_cons par k ((par x).getD x)
  exact ⟨rest, by rw [a3rArm, hrest]; rfl⟩

lemma a3r_treeRoot_zero (par : V → Option V) {x : V} (h0 : depth H X x = 0) :
    treeRoot H X par x = x := by
  simp [treeRoot, h0]

end arm

/-! ## 6. Children, and the vertices along an address -/

section kidsF

variable {V : Type*} [DecidableEq V]

lemma a3r_kids_notMem : ∀ (R : Finset V) (L : List V) (p : Finset V × V), p ∈ SCGen.kids R L →
    ∀ y, y ∉ p.1 → y ∉ R ∨ y ∈ L
  | R, [], p, hp, y, hy => by simp [SCGen.kids] at hp
  | R, u :: L, p, hp, y, hy => by
    simp only [SCGen.kids, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact Or.inl hy
    · rcases a3r_kids_notMem (R.erase u) L p hp y hy with h | h
      · by_cases hyu : y = u
        · exact Or.inr (List.mem_cons.2 (Or.inl hyu))
        · exact Or.inl (fun hyR => h (Finset.mem_erase.2 ⟨hyu, hyR⟩))
      · exact Or.inr (List.mem_cons.2 (Or.inr h))

lemma a3r_kids_getElem_snd : ∀ (R : Finset V) (L : List V) (k : ℕ),
    ((SCGen.kids R L)[k]?).map Prod.snd = L[k]?
  | R, [], k => by simp [SCGen.kids]
  | R, u :: L, 0 => by simp [SCGen.kids]
  | R, u :: L, k + 1 => by
    simp only [SCGen.kids, List.getElem?_cons_succ]
    exact a3r_kids_getElem_snd (R.erase u) L k

variable [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]

lemma a3r_mem_canonOrd {T : Finset V} {x y : V} :
    y ∈ canonOrd H T x ↔ y ∈ T.erase x ∧ H.Adj x y := by
  simp [canonOrd]

lemma a3r_canonOrd_nodup (T : Finset V) (x : V) : (canonOrd H T x).Nodup :=
  Finset.nodup_toList _

/-- The child at index `k` of a node. -/
lemma a3r_kids_some {N p : Finset V × V} {k : ℕ} (h : (a3rKids H N)[k]? = some p) :
    p.1 ⊆ N.1.erase N.2 ∧ p.2 ∈ N.1.erase N.2 ∧ H.Adj N.2 p.2 ∧ p.2 ∈ p.1 ∧
      (canonOrd H N.1 N.2)[k]? = some p.2 ∧
      ∀ y, y ∉ p.1 → y ∉ N.1.erase N.2 ∨ y ∈ canonOrd H N.1 N.2 := by
  have hp : p ∈ a3rKids H N := List.mem_of_getElem? h
  obtain ⟨h1, h2⟩ := SCGen.mem_kids hp
  have h2' := (a3r_mem_canonOrd H).1 h2
  have h3 : p.2 ∈ p.1 := SCGen.kids_root_mem (fun y hy => ((a3r_mem_canonOrd H).1 hy).1)
    (a3r_canonOrd_nodup H _ _) hp
  have h4 : (canonOrd H N.1 N.2)[k]? = some p.2 := by
    rw [← a3r_kids_getElem_snd]
    show ((a3rKids H N)[k]?).map Prod.snd = some p.2
    rw [h]; rfl
  exact ⟨h1, h2'.1, h2'.2, h3, h4, a3r_kids_notMem _ _ p hp⟩

/-- Distinct child indices carry distinct vertices. -/
lemma a3r_kids_idx_inj {N p p' : Finset V × V} {k k' : ℕ} (h : (a3rKids H N)[k]? = some p)
    (h' : (a3rKids H N)[k']? = some p') (he : p.2 = p'.2) : k = k' := by
  have e1 := (a3r_kids_some H h).2.2.2.2.1
  have e2 := (a3r_kids_some H h').2.2.2.2.1
  have hk : k < (canonOrd H N.1 N.2).length := by
    rcases List.getElem?_eq_some_iff.1 e1 with ⟨hk, -⟩; exact hk
  exact (List.getElem?_inj hk (a3r_canonOrd_nodup H _ _)).1 (by rw [e1, e2, he])

/-- A vertex of the canonical list is the vertex of a child. -/
lemma a3r_kids_of_mem {N : Finset V × V} {y : V} (hy : y ∈ canonOrd H N.1 N.2) :
    ∃ k : ℕ, ∃ p : Finset V × V, (a3rKids H N)[k]? = some p ∧ p.2 = y := by
  obtain ⟨k, hk, hky⟩ := List.mem_iff_getElem.1 hy
  have hlen : k < (a3rKids H N).length := by
    unfold a3rKids; rw [SCGen.length_kids]; exact hk
  refine ⟨k, (a3rKids H N)[k], List.getElem?_eq_getElem hlen, ?_⟩
  have := a3r_kids_getElem_snd (N.1.erase N.2) (canonOrd H N.1 N.2) k
  rw [show SCGen.kids (N.1.erase N.2) (canonOrd H N.1 N.2) = a3rKids H N from rfl,
    List.getElem?_eq_getElem hlen, List.getElem?_eq_getElem hk] at this
  simp only [Option.map_some, Option.some.injEq] at this
  rw [this, hky]

/-- The vertices along an address: length, nodup, chain from the root vertex, last vertex. -/
lemma a3r_verts_spec {d : ℕ} : ∀ (γ : List (Fin d)) (N q : Finset V × V),
    SCGen.opState (canonOrd H) N γ = some q →
      (a3rVerts H N γ).length = γ.length ∧ (a3rVerts H N γ).Nodup ∧
      (∀ y ∈ a3rVerts H N γ, y ∈ N.1.erase N.2 ∧ ∃ z, H.Adj z y) ∧
      (N.2 :: a3rVerts H N γ).IsChain H.Adj ∧ (N.2 :: a3rVerts H N γ).getLast? = some q.2
  | [], N, q, h => by
    have : N = q := Option.some.inj h
    subst this
    simp [a3rVerts]
  | k :: γ, N, q, h => by
    cases hk : (a3rKids H N)[(k : ℕ)]? with
    | none => rw [a3r_opState_none H hk] at h; exact absurd h (by simp)
    | some p =>
      rw [a3r_opState_some H hk] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := a3r_verts_spec γ p q h
      obtain ⟨k1, k2, k3, k4, -, -⟩ := a3r_kids_some H hk
      rw [a3r_verts_some H hk]
      refine ⟨by simp [h1], List.nodup_cons.2 ⟨fun hm => ?_, h2⟩, ?_, ?_, ?_⟩
      · exact (Finset.mem_erase.1 (h3 p.2 hm).1).1 rfl
      · intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨k2, N.2, k3⟩
        · obtain ⟨hy1, hy2⟩ := h3 y hy
          exact ⟨k1 (Finset.mem_of_mem_erase hy1), hy2⟩
      · exact List.isChain_cons_cons.2 ⟨k3, h4⟩
      · rw [List.getLast?_cons_cons]; exact h5

/-- The vertices along an address determine the address. -/
lemma a3r_verts_inj {d : ℕ} : ∀ (γ γ' : List (Fin d)) (N : Finset V × V),
    SCGen.opState (canonOrd H) N γ ≠ none → SCGen.opState (canonOrd H) N γ' ≠ none →
      a3rVerts H N γ = a3rVerts H N γ' → γ = γ'
  | [], [], _, _, _, _ => rfl
  | [], k :: γ', N, _, h', he => by
    cases hk : (a3rKids H N)[(k : ℕ)]? with
    | none => exact absurd (a3r_opState_none H hk γ') h'
    | some p => rw [a3r_verts_some H hk] at he; simp [a3rVerts] at he
  | k :: γ, [], N, h, _, he => by
    cases hk : (a3rKids H N)[(k : ℕ)]? with
    | none => exact absurd (a3r_opState_none H hk γ) h
    | some p => rw [a3r_verts_some H hk] at he; simp [a3rVerts] at he
  | k :: γ, k' :: γ', N, h, h', he => by
    cases hk : (a3rKids H N)[(k : ℕ)]? with
    | none => exact absurd (a3r_opState_none H hk γ) h
    | some p =>
      cases hk' : (a3rKids H N)[(k' : ℕ)]? with
      | none => exact absurd (a3r_opState_none H hk' γ') h'
      | some p' =>
        rw [a3r_verts_some H hk, a3r_verts_some H hk'] at he
        obtain ⟨e1, e2⟩ := List.cons.inj he
        have hkk : (k : ℕ) = k' := a3r_kids_idx_inj H hk hk' e1
        have hkk' : k = k' := Fin.ext hkk
        subst hkk'
        rw [hk, Option.some.injEq] at hk'
        subst hk'
        rw [a3r_opState_some H hk] at h h'
        rw [a3r_verts_inj γ γ' p h h' e2]

end kidsF

/-! ## 7. The coupling of the ordered-deletion tree with the bare walk -/

section couple

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
  (X : Finset V)

/-- The summand of `a3rOm` at the letter `k`. -/
def a3rOmT (d R : ℕ) (N : Finset V × V) (k : Fin d) : ℝ :=
  match (a3rKids H N)[(k : ℕ)]? with
  | none => 1
  | some p => if p.2 ∈ X then 1 else a3rOm H X d R p

lemma a3r_om_succ (d R : ℕ) (N : Finset V × V) :
    a3rOm H X d (R + 1) N = ∑ k : Fin d, (d : ℝ)⁻¹ * a3rOmT H X d R N k := rfl

/-- The summand of `a3rLate` at the letter `k`. -/
def a3rLateT (d : ℕ) (jm : V → ℕ) (jL : ℕ) (A : List V) (R : ℕ) (N : Finset V × V) (k : Fin d) : ℝ :=
  match (a3rKids H N)[(k : ℕ)]? with
  | none => 0
  | some p => if p.2 ∈ A then 0 else if p.2 ∈ X then (if jL < jm p.2 then 1 else 0)
      else a3rLate H X d jm jL A R p

lemma a3r_late_succ (d : ℕ) (jm : V → ℕ) (jL : ℕ) (A : List V) (R : ℕ) (N : Finset V × V) :
    a3rLate H X d jm jL A (R + 1) N = ∑ k : Fin d, (d : ℝ)⁻¹ * a3rLateT H X d jm jL A R N k := rfl

lemma a3r_lateT_nonneg (d : ℕ) (jm : V → ℕ) (jL : ℕ) (A : List V) (R : ℕ) (N : Finset V × V)
    (k : Fin d) : 0 ≤ a3rLateT H X d jm jL A R N k := by
  unfold a3rLateT
  split
  · exact le_rfl
  · split_ifs
    · exact le_rfl
    · exact zero_le_one
    · exact le_rfl
    · exact a3r_late_nonneg H X jm jL A R _

lemma a3r_omT_le_one {d : ℕ} (hd : 0 < d) (R : ℕ) (N : Finset V × V) (k : Fin d) :
    a3rOmT H X d R N k ≤ 1 := by
  unfold a3rOmT
  split
  · exact le_rfl
  · split_ifs
    · exact le_rfl
    · exact a3r_om_le_one H X hd R _

end couple

section couple2

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

open Classical in
/-- The summand of `a3rF` at the slot `s`. -/
def a3rFT (r : ℕ) (σ : List V) (s : Fin d) : ℝ :=
  if FailSlot P σ s then 1 else a3rF P r (a3rStepL P σ s)

lemma a3r_F_succ' (r : ℕ) (σ : List V) :
    a3rF P (r + 1) σ = ∑ s : Fin d, (d : ℝ)⁻¹ * a3rFT P r σ s := rfl

lemma a3r_FT_nonneg (r : ℕ) (σ : List V) (s : Fin d) : 0 ≤ a3rFT P r σ s := by
  classical
  unfold a3rFT
  split_ifs
  · exact zero_le_one
  · exact a3r_F_nonneg P r _

variable (l : List V) (t : ℕ)

/-- **The coupling invariant** between a live list `σ` of the bare walk (the route so far) and a
node `N = (T, x)` of the canonical ordered-deletion tree of `H = exH P l`: `σ` is live, ends at `x`
and extends the prefix `l.drop (t - j)`; every deleted vertex of `S` is visited or adjacent to a
visited vertex other than `x` (the vertex whose child list deleted it); every neighbour of `x` on the
path is visited; `x` is off the path; the arrival vertex of `σ` is not alive or is on the path. -/
structure a3rInv (j : ℕ) (σ : List V) (N : Finset V × V) : Prop where
  live : IsLive P.GS P.root σ
  head : σ.head? = some N.2
  suf : l.drop (t - j) <:+ σ
  del : ∀ y ∈ P.S, y ∉ N.1 → y ∈ σ ∨ ∃ z ∈ σ, z ≠ N.2 ∧ P.GS.Adj y z
  piv : ∀ y ∈ l, P.GS.Adj N.2 y → y ∈ σ
  notl : N.2 ∉ l
  pred : ∀ p, σ.tail.head? = some p → p ∉ N.1 ∨ p ∈ l

lemma a3r_inv_pred {j : ℕ} {σ : List V} {N : Finset V × V} (I : a3rInv P l t j σ N)
    (hne : l.drop (t - j) ≠ []) :
    ∃ p0, σ.tail.head? = some p0 ∧ P.GS.Adj N.2 p0 := by
  have hx := I.head
  cases σ with
  | nil => simp at hx
  | cons x rest =>
    simp only [List.head?_cons, Option.some.injEq] at hx
    cases rest with
    | nil =>
      exfalso
      obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ hne
      have hz' : z ∈ [x] := I.suf.subset hz
      rw [List.mem_singleton] at hz'
      subst hz'
      exact I.notl (hx ▸ List.mem_of_mem_drop hz)
    | cons p0 rest' =>
      refine ⟨p0, rfl, ?_⟩
      have hc := I.live.2.2
      rw [List.isChain_cons_cons] at hc
      exact hx ▸ hc.1

/-- **The coupling.** Under the invariant, the first-obstruction mass of the node is at most `d`
times the bare failure mass from `σ` within one more move, plus the mass of the late first
obstructions (ending at a vertex of `X` whose latest pivot is after `v_j`) whose vertices avoid
`A ⊆ σ`. -/
theorem a3r_couple (hd : 0 < d) (hlen : l.length = t + 1) (hl : IsLive P.GS P.root l) (j : ℕ)
    (hj : j ≤ t) (A : List V) :
    ∀ (R : ℕ) (σ : List V) (N : Finset V × V), a3rInv P l t j σ N → (∀ y ∈ A, y ∈ σ) →
      a3rOm (exH P l) (exX P l) d R N ≤
        d * a3rF P (R + 1) σ + a3rLate (exH P l) (exX P l) d (a3rJm P.GS l t) j A R N
  | 0, σ, N, I, hA => by
    simp only [a3rOm, a3rLate, add_zero]
    exact mul_nonneg (Nat.cast_nonneg d) (a3r_F_nonneg P 1 σ)
  | R + 1, σ, N, I, hA => by
    classical
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hne : l.drop (t - j) ≠ [] := by
      intro h
      have := congrArg List.length h
      rw [List.length_drop, hlen] at this
      simp at this; omega
    obtain ⟨p0, hp0, hxp0⟩ := a3r_inv_pred P l t I hne
    have hxσ : N.2 ∈ σ := List.mem_of_mem_head? I.head
    have hxS : N.2 ∈ P.S := a3r_live_mem_S' P I.live hxσ
    -- the bare slot of each child
    have hkidslot : ∀ (k : ℕ) (p : Finset V × V), (a3rKids (exH P l) N)[k]? = some p →
        ∃ s, P.slots N.2 (some p0) s = some p.2 := by
      intro k p hk
      obtain ⟨k1, k2, k3, k4, -, -⟩ := a3r_kids_some (exH P l) hk
      have hadj := (a3r_exH_adj P).1 k3
      have hne' : some p0 ≠ some p.2 := by
        intro e
        have e' := Option.some.inj e
        rcases I.pred p0 hp0 with h | h
        · exact h (e' ▸ Finset.mem_of_mem_erase k2)
        · exact hadj.2.2 (e' ▸ h)
      exact P.slot_cover N.2 (some p0) p.2 hadj.1.2.2 hadj.1.1 hne' (fun h => by cases h)
        (fun z hz => by cases hz; exact hxp0.1)
    have hlenK : (canonOrd (exH P l) N.1 N.2).length ≤ d := by
      rw [← List.toFinset_card_of_nodup (a3r_canonOrd_nodup (exH P l) _ _)]
      calc (canonOrd (exH P l) N.1 N.2).toFinset.card
          ≤ ((univ : Finset (Fin d)).biUnion (fun s => (P.slots N.2 (some p0) s).toFinset)).card := by
            apply card_le_card
            intro y hy
            rw [List.mem_toFinset] at hy
            obtain ⟨k, p, hk, hpy⟩ := a3r_kids_of_mem (exH P l) hy
            obtain ⟨s, hs⟩ := hkidslot k p hk
            exact mem_biUnion.2 ⟨s, mem_univ _, by rw [hs, ← hpy]; simp⟩
        _ ≤ ∑ s : Fin d, (P.slots N.2 (some p0) s).toFinset.card := card_biUnion_le
        _ ≤ ∑ _s : Fin d, 1 := sum_le_sum (fun s _ => by
            cases P.slots N.2 (some p0) s <;> simp)
        _ = d := by simp
    have hex : ∀ k : Fin d, ∃ s : Fin d, ∀ p, (a3rKids (exH P l) N)[(k : ℕ)]? = some p →
        P.slots N.2 (some p0) s = some p.2 := by
      intro k
      cases hk : (a3rKids (exH P l) N)[(k : ℕ)]? with
      | none => exact ⟨⟨0, hd⟩, fun p h => absurd h (by simp)⟩
      | some p =>
        obtain ⟨s, hs⟩ := hkidslot k p hk
        exact ⟨s, fun p' h => by cases h; exact hs⟩
    choose ψ hψ using hex
    set Kset := (univ : Finset (Fin d)).filter
      (fun k : Fin d => ((a3rKids (exH P l) N)[(k : ℕ)]?).isSome = true) with hKset
    have hinj : Set.InjOn ψ ↑Kset := by
      intro k hk k' hk' he
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (mem_filter.1 (mem_coe.1 hk)).2
      obtain ⟨p', hp'⟩ := Option.isSome_iff_exists.1 (mem_filter.1 (mem_coe.1 hk')).2
      have e1 := hψ k p hp
      have e2 := hψ k' p' hp'
      rw [he, e2, Option.some.injEq] at e1
      exact Fin.ext (a3r_kids_idx_inj (exH P l) hp hp' e1.symm)
    set Im := Kset.image ψ with hIm
    -- the three summands
    set g := a3rOmT (exH P l) (exX P l) d R N with hg
    set b := a3rFT P (R + 1) σ with hb
    set h := a3rLateT (exH P l) (exX P l) d (a3rJm P.GS l t) j A R N with hh
    have hb_nn : ∀ s, 0 ≤ b s := fun s => a3r_FT_nonneg P (R + 1) σ s
    have hh_nn : ∀ k, 0 ≤ h k := fun k => a3r_lateT_nonneg _ _ d _ j A R N k
    -- outside the children: `g = 1`
    have hg_out : ∀ k ∈ Ksetᶜ, g k = 1 := by
      intro k hk
      have hk' : (a3rKids (exH P l) N)[(k : ℕ)]? = none := by
        rw [mem_compl, hKset, mem_filter] at hk
        exact Option.not_isSome_iff_eq_none.1 (fun h => hk ⟨mem_univ _, h⟩)
      simp only [hg, a3rOmT, hk']
    -- a slot not holding a child: one or two more moves fail
    have hb_ge : ∀ s ∈ Imᶜ, 1 ≤ (d : ℝ) * b s := by
      intro s hsI
      rw [mem_compl] at hsI
      by_cases hf : FailSlot P σ s
      · simp only [hb, a3rFT, if_pos hf, mul_one]; exact hd1
      · obtain ⟨x', y, hx', hs, hyS, hyσ, hst⟩ := a3r_notFail P hf
        rw [I.head, Option.some.injEq] at hx'
        subst hx'
        rw [hp0] at hs
        simp only [hb, a3rFT, if_neg hf, hst]
        have hGxy : P.G.Adj N.2 y := (P.slot_adj _ _ _ _ hs).1
        have hGS : P.GS.Adj N.2 y := ⟨hGxy, hxS, hyS⟩
        have hyl : y ∉ l := fun h' => hyσ (I.piv y h' hGS)
        have hHxy : (exH P l).Adj N.2 y := (a3r_exH_adj P).2 ⟨hGS, I.notl, hyl⟩
        have hy_notkid : y ∉ canonOrd (exH P l) N.1 N.2 := by
          intro hmem
          obtain ⟨k, p, hk, hpy⟩ := a3r_kids_of_mem (exH P l) hmem
          have hkd : k < d := by
            have : k < (a3rKids (exH P l) N).length := by
              rcases List.getElem?_eq_some_iff.1 hk with ⟨hk', -⟩; exact hk'
            unfold a3rKids at this; rw [SCGen.length_kids] at this; omega
          have hkK : (⟨k, hkd⟩ : Fin d) ∈ Kset :=
            mem_filter.2 ⟨mem_univ _, by simp only [hk, Option.isSome_some]⟩
          have e1 := hψ ⟨k, hkd⟩ p hk
          rw [hpy] at e1
          have : ψ ⟨k, hkd⟩ = s := P.slot_inj _ _ _ _ _ e1 hs
          exact hsI (this ▸ mem_image_of_mem ψ hkK)
        have hyT : y ∉ N.1 := by
          intro hyT
          exact hy_notkid ((a3r_mem_canonOrd (exH P l)).2
            ⟨Finset.mem_erase.2 ⟨hGS.ne.symm, hyT⟩, hHxy⟩)
        rcases I.del y hyS hyT with h2 | ⟨z, hz, hzx, hyz⟩
        · exact absurd h2 hyσ
        · have hzS : z ∈ P.S := a3r_live_mem_S' P I.live hz
          have hne2 : some N.2 ≠ some z := fun e => hzx (Option.some.inj e).symm
          obtain ⟨s', hs'⟩ := P.slot_cover y (some N.2) z hzS hyz.1 hne2 (fun h => by cases h)
            (fun w hw => by cases hw; exact hGxy.symm)
          have hfail : FailSlot P (y :: σ) s' :=
            a3r_fail_of_mem P (x := y) rfl (by rw [List.tail_cons, I.head]; exact hs')
              (List.mem_cons_of_mem _ hz)
          have := a3r_F_ge_fail P hfail R
          calc (1 : ℝ) = d * (d : ℝ)⁻¹ := (mul_inv_cancel₀ hd'.ne').symm
            _ ≤ d * a3rF P (R + 1) (y :: σ) := mul_le_mul_of_nonneg_left this hd'.le
    -- a child: compare with its slot
    have hg_le : ∀ k ∈ Kset, g k ≤ d * b (ψ k) + h k := by
      intro k hk
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (mem_filter.1 hk).2
      obtain ⟨k1, k2, k3, k4, -, k6⟩ := a3r_kids_some (exH P l) hp
      have hadj := (a3r_exH_adj P).1 k3
      have hcS : p.2 ∈ P.S := hadj.1.2.2
      have hsl : P.slots N.2 σ.tail.head? (ψ k) = some p.2 := by rw [hp0]; exact hψ k p hp
      have hgk : g k = if p.2 ∈ exX P l then 1 else a3rOm (exH P l) (exX P l) d R p := by
        simp only [hg, a3rOmT, hp]
      have hhk : h k = if p.2 ∈ A then 0 else if p.2 ∈ exX P l then
          (if j < a3rJm P.GS l t p.2 then 1 else 0)
          else a3rLate (exH P l) (exX P l) d (a3rJm P.GS l t) j A R p := by
        simp only [hh, a3rLateT, hp]
      by_cases hcσ : p.2 ∈ σ
      · have hf : FailSlot P σ (ψ k) := a3r_fail_of_mem P I.head hsl hcσ
        have hbk : b (ψ k) = 1 := by simp only [hb, a3rFT, if_pos hf]
        rw [hbk, mul_one]
        have := a3r_omT_le_one (exH P l) (exX P l) hd R N k
        have := hh_nn k
        linarith
      · obtain ⟨hnf, hst⟩ := a3r_notFail_of_fresh P I.head hsl hcS hcσ
        have hbk : b (ψ k) = a3rF P (R + 1) (p.2 :: σ) := by
          simp only [hb, a3rFT, if_neg hnf, hst]
        have hcA : p.2 ∉ A := fun h' => hcσ (hA _ h')
        rw [hbk, hgk, hhk, if_neg hcA]
        have hFnn := a3r_F_nonneg P (R + 1) (p.2 :: σ)
        by_cases hcX : p.2 ∈ exX P l
        · rw [if_pos hcX, if_pos hcX]
          by_cases hjc : j < a3rJm P.GS l t p.2
          · rw [if_pos hjc]
            have := mul_nonneg hd'.le hFnn
            linarith
          · rw [if_neg hjc, add_zero]
            obtain ⟨y, hyh, hyc⟩ := a3r_jm_head P.GS l t hlen p.2 ((a3r_mem_exX P).1 hcX).2
            have hy_mem : y ∈ l.drop (t - a3rJm P.GS l t p.2) := List.mem_of_mem_head? hyh
            have hyσ : y ∈ σ :=
              ((a3r_drop_suffix l (not_lt.1 hjc) hj).trans I.suf).subset hy_mem
            have hyl : y ∈ l := List.mem_of_mem_drop hy_mem
            have hyS : y ∈ P.S := a3r_live_mem_S' P hl hyl
            have hne2 : some N.2 ≠ some y := fun e => I.notl ((Option.some.inj e) ▸ hyl)
            obtain ⟨s', hs'⟩ := P.slot_cover p.2 (some N.2) y hyS hyc.symm.1 hne2
              (fun h => by cases h) (fun w hw => by cases hw; exact hadj.1.symm.1)
            have hfail : FailSlot P (p.2 :: σ) s' :=
              a3r_fail_of_mem P (x := p.2) rfl (by rw [List.tail_cons, I.head]; exact hs')
                (List.mem_cons_of_mem _ hyσ)
            have := a3r_F_ge_fail P hfail R
            calc (1 : ℝ) = d * (d : ℝ)⁻¹ := (mul_inv_cancel₀ hd'.ne').symm
              _ ≤ d * a3rF P (R + 1) (p.2 :: σ) := mul_le_mul_of_nonneg_left this hd'.le
        · rw [if_neg hcX, if_neg hcX]
          have hxc : N.2 ≠ p.2 := hadj.1.ne
          have I' : a3rInv P l t j (p.2 :: σ) p := by
            refine ⟨a3r_live_cons P I.live I.head hadj.1.symm hcσ, rfl,
              I.suf.trans (List.suffix_cons _ σ), ?_, ?_, hadj.2.2, ?_⟩
            · intro y hyS hy
              rcases k6 y hy with h1 | h1
              · by_cases hyx : y = N.2
                · exact Or.inl (List.mem_cons_of_mem _ (hyx ▸ hxσ))
                · have hyT : y ∉ N.1 := fun h' => h1 (Finset.mem_erase.2 ⟨hyx, h'⟩)
                  rcases I.del y hyS hyT with h2 | ⟨z, hz, hzx, hyz⟩
                  · exact Or.inl (List.mem_cons_of_mem _ h2)
                  · exact Or.inr ⟨z, List.mem_cons_of_mem _ hz, fun e => hcσ (e ▸ hz), hyz⟩
              · have hHy := ((a3r_mem_canonOrd (exH P l)).1 h1).2
                exact Or.inr ⟨N.2, List.mem_cons_of_mem _ hxσ, hxc,
                  ((a3r_exH_adj P).1 hHy).1.symm⟩
            · intro y hy hcy
              exact absurd ((a3r_mem_exX P).2 ⟨hadj.2.2, y, hy, hcy.symm⟩) hcX
            · intro q hq
              rw [List.tail_cons, I.head, Option.some.injEq] at hq
              subst hq
              exact Or.inl (fun h' => (Finset.mem_erase.1 (k1 h')).1 rfl)
          exact a3r_couple hd hlen hl j hj A R (p.2 :: σ) p I'
            (fun y hy => List.mem_cons_of_mem _ (hA y hy))
    -- the counting
    have hcard : (Ksetᶜ).card = (Imᶜ).card := by
      rw [card_compl, card_compl, hIm, card_image_of_injOn hinj]
    have key : ∑ k, g k ≤ d * ∑ s, b s + ∑ k, h k := by
      calc ∑ k, g k = ∑ k ∈ Kset, g k + ∑ k ∈ Ksetᶜ, g k := (sum_add_sum_compl Kset g).symm
        _ ≤ ∑ k ∈ Kset, (d * b (ψ k) + h k) + ∑ _k ∈ Ksetᶜ, (1 : ℝ) :=
            add_le_add (sum_le_sum hg_le) (le_of_eq (sum_congr rfl hg_out))
        _ = d * ∑ s ∈ Im, b s + ∑ k ∈ Kset, h k + ((Imᶜ).card : ℝ) := by
            rw [sum_add_distrib, ← mul_sum, hIm, sum_image hinj, sum_const, hcard, nsmul_eq_mul,
              mul_one]
        _ ≤ d * ∑ s ∈ Im, b s + ∑ k ∈ Kset, h k + ∑ s ∈ Imᶜ, (d : ℝ) * b s := by
            have : ((Imᶜ).card : ℝ) = ∑ _s ∈ Imᶜ, (1 : ℝ) := by simp
            rw [this]
            exact add_le_add le_rfl (sum_le_sum hb_ge)
        _ = d * (∑ s ∈ Im, b s + ∑ s ∈ Imᶜ, b s) + ∑ k ∈ Kset, h k := by
            rw [mul_add, ← mul_sum]; ring
        _ = d * ∑ s, b s + ∑ k ∈ Kset, h k := by rw [sum_add_sum_compl]
        _ ≤ d * ∑ s, b s + ∑ k, h k :=
            add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (subset_univ _)
              (fun k _ _ => hh_nn k))
    rw [a3r_om_succ, a3r_F_succ', a3r_late_succ, ← mul_sum, ← mul_sum, ← mul_sum]
    calc (d : ℝ)⁻¹ * ∑ k, g k ≤ (d : ℝ)⁻¹ * (d * ∑ s, b s + ∑ k, h k) :=
          mul_le_mul_of_nonneg_left key (inv_nonneg.2 hd'.le)
      _ = d * ((d : ℝ)⁻¹ * ∑ s, b s) + (d : ℝ)⁻¹ * ∑ k, h k := by ring

end couple2

/-! ## 8. The forward route of an exterior vertex, and the forward charge -/

section top

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d) (l : List V)
  (t : ℕ)

/-- The departure index of `v`: the latest pivot index of its root `i(v)`. -/
def a3rDep (par : V → Option V) (v : V) : ℕ := a3rJm P.GS l t (treeRoot (exH P l) (exX P l) par v)

/-- The forward route to `v`: the bare path `[v_j, …, v_0]` at the departure `j`, then `i(v)`, the
arm up to `v` (newest first: `v, …, i(v), v_j, …, v_0`). -/
def a3rRoute (par : V → Option V) (v : V) : List V :=
  a3rArm par (depth (exH P l) (exX P l) v) v ++ l.drop (t - a3rDep P l t par v)

lemma a3r_dep_le (par : V → Option V) (v : V) : a3rDep P l t par v ≤ t := a3r_jm_le _ _ _ _

lemma a3r_drop_len (hlen : l.length = t + 1) {j : ℕ} (hj : j ≤ t) :
    (l.drop (t - j)).length = j + 1 := by
  rw [List.length_drop, hlen]; omega

/-- The forward route satisfies the coupling invariant at the root node of `v`. -/
lemma a3r_inv_top (hlen : l.length = t + 1)
    (hdrop : ∀ j ≤ t, IsLive P.GS P.root (l.drop (t - j)))
    {par : V → Option V} (hpar : IsBFSForest (exH P l) (exX P l) par) (v : V)
    (hv : Rooted (exH P l) (exX P l) v) :
    a3rInv P l t (a3rDep P l t par v) (a3rRoute P l t par v) (opRootSet (exX P l) par v, v) ∧
      (a3rRoute P l t par v).length =
        depth (exH P l) (exX P l) v + 1 + (a3rDep P l t par v + 1) := by
  obtain ⟨hlenA, hch, hnd, hlast, hiX, hmem⟩ :=
    a3r_arm_spec hpar (depth (exH P l) (exX P l) v) v hv rfl
  have hj := a3r_dep_le P l t par v
  obtain ⟨hiL, hipiv⟩ := (a3r_mem_exX P).1 hiX
  obtain ⟨y0, hy0h, hy0i⟩ := a3r_jm_head P.GS l t hlen _ hipiv
  have hB := hdrop _ hj
  have harm_notl : ∀ w ∈ a3rArm par (depth (exH P l) (exX P l) v) v, w ∉ l :=
    fun w hw => a3r_rooted_notMem P (hmem w hw).1
  have hvl : v ∉ l := a3r_rooted_notMem P hv
  obtain ⟨rest, hrest⟩ := a3r_arm_cons par (depth (exH P l) (exX P l) v) v
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, List.suffix_append _ _, ?_, ?_, hvl, ?_⟩, ?_⟩
  · unfold a3rRoute; rw [List.getLast?_append, hB.1]; rfl
  · unfold a3rRoute
    exact List.nodup_append.2 ⟨hnd, hB.2.1, fun a ha b hb e =>
      harm_notl a ha (e ▸ List.mem_of_mem_drop hb)⟩
  · unfold a3rRoute
    refine List.isChain_append.2 ⟨hch.imp (fun a b h => ((a3r_exH_adj P).1 h).1), hB.2.2, ?_⟩
    intro x hx y hy
    rw [hlast, Option.mem_def, Option.some.injEq] at hx
    unfold a3rDep at hy
    rw [hy0h, Option.mem_def, Option.some.injEq] at hy
    subst hx; subst hy
    exact hy0i.symm
  · unfold a3rRoute; rw [hrest]; rfl
  · intro y hyS hy
    unfold opRootSet at hy
    split_ifs at hy with hvX
    · exact absurd (mem_univ y) hy
    · have hy' : y = parentOf par v := by
        by_contra hne; exact hy (Finset.mem_erase.2 ⟨hne, mem_univ y⟩)
      rcases hdv : depth (exH P l) (exX P l) v with _ | a'
      · exact absurd (a3r_mem_of_depth_zero hv hdv) hvX
      · obtain ⟨rest', hrest'⟩ := a3r_arm_succ par a' v
        left
        unfold a3rRoute
        rw [hdv, hrest', hy']
        simp
  · intro y hy hvy
    by_cases hvX : v ∈ exX P l
    · have hd0 : depth (exH P l) (exX P l) v = 0 := a3r_depth_mem hvX
      have htr : treeRoot (exH P l) (exX P l) par v = v := a3r_treeRoot_zero par hd0
      have := a3r_jm_spec P.GS l t v y hy hvy.symm
      unfold a3rRoute a3rDep
      rw [htr]
      exact List.mem_append_right _ this
    · exact absurd ((a3r_mem_exX P).2 ⟨hvl, y, hy, hvy.symm⟩) hvX
  · intro q hq
    rcases hdv : depth (exH P l) (exX P l) v with _ | a'
    · right
      unfold a3rRoute at hq
      rw [hdv] at hq
      simp only [a3rArm, List.singleton_append, List.tail_cons] at hq
      unfold a3rDep at hq
      rw [hy0h, Option.some.injEq] at hq
      subst hq
      exact List.mem_of_mem_drop (List.mem_of_mem_head? hy0h)
    · left
      have hvX : v ∉ exX P l := fun h => by rw [a3r_depth_mem h] at hdv; omega
      obtain ⟨rest', hrest'⟩ := a3r_arm_succ par a' v
      unfold a3rRoute at hq
      rw [hdv, hrest'] at hq
      simp only [List.cons_append, List.tail_cons, List.head?_cons, Option.some.injEq] at hq
      subst hq
      unfold opRootSet
      rw [if_neg hvX]
      simp
  · unfold a3rRoute
    rw [List.length_append, hlenA, a3r_drop_len l t hlen hj]

/-- **Per vertex.** `obsMass(v, R) ≤ d·EM(route, R + 1) + late(v)`. -/
lemma a3r_obs_le (hd : 0 < d) (hlen : l.length = t + 1) (hl : IsLive P.GS P.root l)
    (hdrop : ∀ j ≤ t, IsLive P.GS P.root (l.drop (t - j)))
    {par : V → Option V} (hpar : IsBFSForest (exH P l) (exX P l) par) (v : V)
    (hv : Rooted (exH P l) (exX P l) v) (R : ℕ) :
    obsMass (exH P l) (exX P l) d par v R ≤
      d * a3rEM P (a3rRoute P l t par v) (R + 1) +
        a3rLate (exH P l) (exX P l) d (a3rJm P.GS l t) (a3rDep P l t par v)
          (a3rRoute P l t par v) R (opRootSet (exX P l) par v, v) := by
  have e : obsMass (exH P l) (exX P l) d par v R =
      a3rOm (exH P l) (exX P l) d R (opRootSet (exX P l) par v, v) :=
    a3r_om_eq (exH P l) (exX P l) R _
  rw [e]
  obtain ⟨I, -⟩ := a3r_inv_top P l t hlen hdrop hpar v hv
  have hc := a3r_couple P l t hd hlen hl (a3rDep P l t par v) (a3r_dep_le P l t par v)
    (a3rRoute P l t par v) R _ _ I (fun y hy => hy)
  have hF := a3r_F_le_EM P (R + 1) _ I.live
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith

end top

/-- **The forward charge per departure.** -/
lemma a3r_fwd {d : ℕ} (hd : 0 < d) (hFW : FailWinStmt d) {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) {t : ℕ} (u : Word d t) (hu : P.bareLiveP t u)
    {par : V → Option V}
    (hpar : IsBFSForest (exH P (barePath P u)) (exX P (barePath P u)) par) (a R : ℕ)
    (S : Finset V)
    (hS : ∀ v ∈ S, Rooted (exH P (barePath P u)) (exX P (barePath P u)) v ∧
      depth (exH P (barePath P u)) (exX P (barePath P u)) v = a)
    (j : ℕ) (hj : j ≤ t) (hSj : ∀ v ∈ S, a3rDep P (barePath P u) t par v = j) :
    ∑ v ∈ S, ((d : ℝ)⁻¹) ^ a * (d * a3rEM P (a3rRoute P (barePath P u) t par v) (R + 1)) ≤
      (d : ℝ) ^ 2 * bareWindow P (a + R + 4) j (wpre u j hj) := by
  set l := barePath P u with hl_def
  obtain ⟨hl, hlen⟩ := a3r_path_spec P u hu
  have hdrop : ∀ j ≤ t, IsLive P.GS P.root (l.drop (t - j)) :=
    fun j hj => (a3r_drop_live P u hu j hj).1
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hfam := a3r_EM_family P S (a3rRoute P l t par) (l.drop (t - j)) (a + 1) (R + 1)
    (fun v hv => by
      obtain ⟨I, hlenR⟩ := a3r_inv_top P l t hlen hdrop hpar v (hS v hv).1
      refine ⟨?_, ?_⟩
      · have := I.suf; rwa [hSj v hv] at this
      · rw [hlenR, (hS v hv).2, hSj v hv, a3r_drop_len l t hlen hj]; ring)
    (fun v hv v' hv' he => by
      have h1 := (a3r_inv_top P l t hlen hdrop hpar v (hS v hv).1).1.head
      have h2 := (a3r_inv_top P l t hlen hdrop hpar v' (hS v' hv').1).1.head
      rw [he, h2, Option.some.injEq] at h1
      exact h1.symm)
  have hwin : a3rEM P (l.drop (t - j)) (a + 1 + (R + 1)) ≤ bareWindow P (a + R + 4) j (wpre u j hj) := by
    have := a3r_EM_le_window hFW P (wpre u j hj) (a3r_wpre_live P t u hu j hj) (a + 1 + (R + 1))
      (a + R + 4) (by omega)
    rwa [barePath_wpre P u hu j hj] at this
  calc ∑ v ∈ S, ((d : ℝ)⁻¹) ^ a * (d * a3rEM P (a3rRoute P l t par v) (R + 1))
      = (d : ℝ) ^ 2 * ∑ v ∈ S, ((d : ℝ)⁻¹) ^ (a + 1) * a3rEM P (a3rRoute P l t par v) (R + 1) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro v _
        have h2 : (d : ℝ) ^ 2 * (d : ℝ)⁻¹ = d := by
          rw [sq, mul_assoc, mul_inv_cancel₀ hd'.ne', mul_one]
        rw [pow_succ]
        linear_combination (-(((d : ℝ)⁻¹) ^ a * a3rEM P (a3rRoute P l t par v) (R + 1))) * h2
    _ ≤ (d : ℝ) ^ 2 * a3rEM P (l.drop (t - j)) (a + 1 + (R + 1)) :=
        mul_le_mul_of_nonneg_left hfam (by positivity)
    _ ≤ (d : ℝ) ^ 2 * bareWindow P (a + R + 4) j (wpre u j hj) :=
        mul_le_mul_of_nonneg_left hwin (by positivity)

/-! ## 9. Late first obstructions: the reversed routes -/

section rev

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d) (l : List V)
  (t : ℕ)

/-- The end vertex of an address (the root vertex when the address is missing). -/
def a3rEnd (N : Finset V × V) (γ : List (Fin d)) : V :=
  ((SCGen.opState (canonOrd (exH P l)) N γ).map Prod.snd).getD N.2

open Classical in
/-- The late pairs `(v, γ)`: `v` rooted at depth `a`, `γ` a first obstruction of `v` within depth
`R` ending at a vertex of `X` whose latest pivot is later than the departure of `v`, along vertices
off the forward route of `v`. -/
def a3rLW (par : V → Option V) (a R : ℕ) : Finset (V × List (Fin d)) :=
  ((univ.filter (fun v => Rooted (exH P l) (exX P l) v ∧ depth (exH P l) (exX P l) v = a)) ×ˢ
      wordsLe d R).filter
    (fun vγ => a3rFirst (exH P l) (exX P l) (opRootSet (exX P l) par vγ.1, vγ.1) vγ.2 ∧
      a3rLateEnd (exH P l) (exX P l) (a3rJm P.GS l t) (a3rDep P l t par vγ.1)
        (a3rRoute P l t par vγ.1) (opRootSet (exX P l) par vγ.1, vγ.1) vγ.2)

/-- The reversed route of a late pair from the departure `j'` (newest first:
`i(v), …, v, x₁, …, c, v_{j'}, …, v_0`). -/
def a3rRev (par : V → Option V) (a j' : ℕ) (vγ : V × List (Fin d)) : List V :=
  (a3rArm par a vγ.1).reverse ++
    (a3rVerts (exH P l) (opRootSet (exX P l) par vγ.1, vγ.1) vγ.2 ++ l.drop (t - j'))

open Classical in
/-- A failing slot of `σ` if there is one. -/
def a3rSF (hd : 0 < d) (σ : List V) : Fin d :=
  if h : ∃ s, FailSlot P σ s then h.choose else ⟨0, hd⟩

lemma a3r_SF_spec (hd : 0 < d) {σ : List V} (h : ∃ s, FailSlot P σ s) :
    FailSlot P σ (a3rSF P hd σ) := by
  classical
  unfold a3rSF
  rw [dif_pos h]
  exact h.choose_spec

lemma a3r_mem_LW {par : V → Option V} {a R : ℕ} {vγ : V × List (Fin d)}
    (h : vγ ∈ a3rLW P l t par a R) :
    (Rooted (exH P l) (exX P l) vγ.1 ∧ depth (exH P l) (exX P l) vγ.1 = a) ∧ vγ.2.length ≤ R ∧
      a3rFirst (exH P l) (exX P l) (opRootSet (exX P l) par vγ.1, vγ.1) vγ.2 ∧
      a3rLateEnd (exH P l) (exX P l) (a3rJm P.GS l t) (a3rDep P l t par vγ.1)
        (a3rRoute P l t par vγ.1) (opRootSet (exX P l) par vγ.1, vγ.1) vγ.2 := by
  classical
  unfold a3rLW at h
  rw [mem_filter, mem_product, mem_filter] at h
  exact ⟨h.1.1.2, a3r_mem_wordsLe.1 h.1.2, h.2.1, h.2.2⟩

/-- **The reversed route is a failing extension** from the departure `j' = jm(c)`. -/
lemma a3r_rev_spec (hlen : l.length = t + 1)
    (hdrop : ∀ j ≤ t, IsLive P.GS P.root (l.drop (t - j)))
    {par : V → Option V} (hpar : IsBFSForest (exH P l) (exX P l) par) {a R : ℕ}
    {vγ : V × List (Fin d)} (hmem : vγ ∈ a3rLW P l t par a R) :
    IsLive P.GS P.root (a3rRev P l t par a
        (a3rJm P.GS l t (a3rEnd P l (opRootSet (exX P l) par vγ.1, vγ.1) vγ.2)) vγ) ∧
      l.drop (t - a3rJm P.GS l t (a3rEnd P l (opRootSet (exX P l) par vγ.1, vγ.1) vγ.2)) <:+
        a3rRev P l t par a
          (a3rJm P.GS l t (a3rEnd P l (opRootSet (exX P l) par vγ.1, vγ.1) vγ.2)) vγ ∧
      (a3rRev P l t par a
          (a3rJm P.GS l t (a3rEnd P l (opRootSet (exX P l) par vγ.1, vγ.1) vγ.2)) vγ).length =
        a + 1 + vγ.2.length +
          (a3rJm P.GS l t (a3rEnd P l (opRootSet (exX P l) par vγ.1, vγ.1) vγ.2) + 1) ∧
      ∃ s, FailSlot P (a3rRev P l t par a
        (a3rJm P.GS l t (a3rEnd P l (opRootSet (exX P l) par vγ.1, vγ.1) vγ.2)) vγ) s := by
  obtain ⟨v, γ⟩ := vγ
  obtain ⟨⟨hv, hva⟩, hγR, hfirst, hav, q, hq, hcX, hjc⟩ := a3r_mem_LW P l t hmem
  simp only at hv hva hγR hfirst hav hq hcX hjc ⊢
  have hend : a3rEnd P l (opRootSet (exX P l) par v, v) γ = q.2 := by
    unfold a3rEnd; rw [hq]; rfl
  rw [hend]
  set c := q.2 with hc
  set j' := a3rJm P.GS l t c with hj'
  set j := a3rDep P l t par v with hjdef
  have hj't : j' ≤ t := a3r_jm_le _ _ _ _
  have hjj' : j ≤ j' := hjc.le
  obtain ⟨I, -⟩ := a3r_inv_top P l t hlen hdrop hpar v hv
  obtain ⟨hlenA, hch, hnd, hlast, hiX, hmemA⟩ := a3r_arm_spec hpar a v hv hva
  obtain ⟨hV1, hV2, hV3, hV4, hV5⟩ := a3r_verts_spec (exH P l) γ _ q hq
  set A := a3rArm par a v with hA
  set Vs := a3rVerts (exH P l) (opRootSet (exX P l) par v, v) γ with hVs
  set B := l.drop (t - j') with hB
  have hBlive := hdrop j' hj't
  have hγne : γ ≠ [] := hfirst.1.1
  have hVsne : Vs ≠ [] := by
    intro h; rw [h] at hV1; exact hγne (List.eq_nil_of_length_eq_zero hV1.symm)
  have hA_notl : ∀ w ∈ A, w ∉ l := fun w hw => a3r_rooted_notMem P (hmemA w hw).1
  have hVs_notl : ∀ w ∈ Vs, w ∉ l := by
    intro w hw
    obtain ⟨z, hz⟩ := (hV3 w hw).2
    exact ((a3r_exH_adj P).1 hz).2.2
  have hA_route : ∀ w ∈ A, w ∈ a3rRoute P l t par v := by
    intro w hw; unfold a3rRoute; rw [hva]; exact List.mem_append_left _ hw
  obtain ⟨At, hAt⟩ : ∃ At, A = v :: At := a3r_arm_cons par a v
  -- pivots
  obtain ⟨y1, hy1h, hy1c⟩ := a3r_jm_head P.GS l t hlen c ((a3r_mem_exX P).1 hcX).2
  obtain ⟨hiL, hipiv⟩ := (a3r_mem_exX P).1 hiX
  obtain ⟨y0, hy0h, hy0i⟩ := a3r_jm_head P.GS l t hlen _ hipiv
  -- the last vertex of `Vs`
  have hVslast : Vs.getLast? = some c := by
    obtain ⟨x1, Vs', hx1⟩ := List.exists_cons_of_ne_nil hVsne
    rw [hx1] at hV5 ⊢
    rw [List.getLast?_cons_cons] at hV5
    exact hV5
  have hVshead : ∃ x1, Vs.head? = some x1 ∧ P.GS.Adj v x1 := by
    obtain ⟨x1, Vs', hx1⟩ := List.exists_cons_of_ne_nil hVsne
    rw [hx1] at hV4
    exact ⟨x1, by rw [hx1]; rfl, ((a3r_exH_adj P).1 (List.isChain_cons_cons.1 hV4).1).1⟩
  have hHG : ∀ ⦃a b : V⦄, (exH P l).Adj a b → P.GS.Adj a b := fun a b h => ((a3r_exH_adj P).1 h).1
  have hrevA : (A.reverse).IsChain P.GS.Adj :=
    List.isChain_reverse.2 (hch.imp (fun a b h => (hHG h).symm))
  have hVsch : Vs.IsChain P.GS.Adj := (hV4.imp hHG).tail
  have hVB : (Vs ++ B).IsChain P.GS.Adj := by
    refine List.isChain_append.2 ⟨hVsch, hBlive.2.2, ?_⟩
    intro x hx y hy
    rw [hVslast, Option.mem_def, Option.some.injEq] at hx
    rw [hB, hy1h, Option.mem_def, Option.some.injEq] at hy
    subst hx; subst hy
    exact hy1c.symm
  have hchain : (A.reverse ++ (Vs ++ B)).IsChain P.GS.Adj := by
    refine List.isChain_append.2 ⟨hrevA, hVB, ?_⟩
    intro x hx y hy
    rw [List.getLast?_reverse, hAt, Option.mem_def] at hx
    simp only [List.head?_cons, Option.some.injEq] at hx
    obtain ⟨x1, hx1h, hx1⟩ := hVshead
    rw [List.head?_append, hx1h, Option.mem_def] at hy
    simp only [Option.some_or, Option.some.injEq] at hy
    subst hx; subst hy
    exact hx1
  have hnodup : (A.reverse ++ (Vs ++ B)).Nodup := by
    refine List.nodup_append.2 ⟨List.nodup_reverse.2 hnd, List.nodup_append.2 ⟨hV2, hBlive.2.1, ?_⟩, ?_⟩
    · intro x hx y hy e
      exact hVs_notl x hx (e ▸ List.mem_of_mem_drop hy)
    · intro x hx y hy e
      rw [List.mem_reverse] at hx
      rcases List.mem_append.1 hy with hy | hy
      · exact hav y hy (e ▸ hA_route x hx)
      · exact hA_notl x hx (e ▸ List.mem_of_mem_drop hy)
  have hlive : IsLive P.GS P.root (A.reverse ++ (Vs ++ B)) := by
    refine ⟨?_, hnodup, hchain⟩
    rw [List.getLast?_append, List.getLast?_append, hBlive.1]; rfl
  refine ⟨hlive, (List.suffix_append Vs B).trans (List.suffix_append _ _), ?_, ?_⟩
  · simp only [a3rRev, List.length_append, List.length_reverse]
    rw [← hA, hlenA, hV1, a3r_drop_len l t hlen hj't]
    ring
  · -- the failing slot at `i(v)`: the slot of its own pivot `v_j`
    have hW2 : 2 ≤ (A.reverse ++ Vs).length := by
      rw [List.length_append, List.length_reverse, hlenA, hV1]
      have : γ.length ≠ 0 := fun h => hγne (List.eq_nil_of_length_eq_zero h)
      omega
    have hWhead : (A.reverse ++ Vs).head? = some (treeRoot (exH P l) (exX P l) par v) := by
      rw [List.head?_append, List.head?_reverse, hlast]; rfl
    obtain ⟨w0, w1, W'', hW⟩ : ∃ w0 w1 W'', A.reverse ++ Vs = w0 :: w1 :: W'' := by
      match h : A.reverse ++ Vs, hW2 with
      | w0 :: w1 :: W'', _ => exact ⟨w0, w1, W'', rfl⟩
    rw [hW, List.head?_cons, Option.some.injEq] at hWhead
    have hrev_eq : A.reverse ++ (Vs ++ B) = w0 :: w1 :: (W'' ++ B) := by
      rw [← List.append_assoc, hW]; rfl
    have hw1 : w1 ∉ l := by
      have : w1 ∈ A.reverse ++ Vs := by rw [hW]; simp
      rcases List.mem_append.1 this with h | h
      · exact hA_notl w1 (List.mem_reverse.1 h)
      · exact hVs_notl w1 h
    rw [hrev_eq] at hchain hlive
    have hiw1 : P.GS.Adj w0 w1 := (List.isChain_cons_cons.1 hchain).1
    rw [hWhead] at hiw1
    have hy0mem : y0 ∈ l.drop (t - j) := List.mem_of_mem_head? hy0h
    have hy0l : y0 ∈ l := List.mem_of_mem_drop hy0mem
    have hy0B : y0 ∈ B := (a3r_drop_suffix l hjj' hj't).subset hy0mem
    have hy0S : y0 ∈ P.S := a3r_live_mem_S' P (hdrop j (a3r_dep_le P l t par v))
      hy0mem
    have hne2 : some w1 ≠ some y0 := fun e => hw1 ((Option.some.inj e) ▸ hy0l)
    obtain ⟨s, hs⟩ := P.slot_cover _ (some w1) y0 hy0S hy0i.symm.1 hne2 (fun h => by cases h)
      (fun w hw => by cases hw; exact hiw1.1)
    refine ⟨s, ?_⟩
    show FailSlot P (A.reverse ++ (Vs ++ B)) s
    rw [hrev_eq]
    refine a3r_fail_of_mem P (x := treeRoot (exH P l) (exX P l) par v) (by rw [hWhead]; rfl)
      (by exact hs) ?_
    simp [hy0B]

/-- **Reversed routes are injective** on the late pairs of one departure. -/
lemma a3r_rev_inj {par : V → Option V} (hpar : IsBFSForest (exH P l) (exX P l) par) {a R : ℕ}
    (j' : ℕ) {vγ vγ' : V × List (Fin d)} (hmem : vγ ∈ a3rLW P l t par a R)
    (hmem' : vγ' ∈ a3rLW P l t par a R)
    (he : a3rRev P l t par a j' vγ = a3rRev P l t par a j' vγ') : vγ = vγ' := by
  obtain ⟨v, γ⟩ := vγ
  obtain ⟨v', γ'⟩ := vγ'
  obtain ⟨⟨hv, hva⟩, -, -, -, q, hq, -⟩ := a3r_mem_LW P l t hmem
  obtain ⟨⟨hv', hva'⟩, -, -, -, q', hq', -⟩ := a3r_mem_LW P l t hmem'
  simp only at hv hva hq hv' hva' hq'
  unfold a3rRev at he
  simp only at he
  rw [← List.append_assoc, ← List.append_assoc] at he
  have he2 := List.append_cancel_right he
  have hlA := (a3r_arm_spec hpar a v hv hva).1
  have hlA' := (a3r_arm_spec hpar a v' hv' hva').1
  obtain ⟨e1, e2⟩ := List.append_inj he2 (by rw [List.length_reverse, List.length_reverse, hlA, hlA'])
  have e1' := List.reverse_inj.1 e1
  obtain ⟨At, hAt⟩ := a3r_arm_cons par a v
  obtain ⟨At', hAt'⟩ := a3r_arm_cons par a v'
  rw [hAt, hAt'] at e1'
  have hvv : v = v' := (List.cons.inj e1').1
  subst hvv
  have hγγ : γ = γ' := a3r_verts_inj (exH P l) γ γ' _ (by rw [hq]; simp) (by rw [hq']; simp) e2
  rw [hγγ]

end rev

/-- **The late charge per departure.** -/
lemma a3r_late_charge {d : ℕ} (hd : 0 < d) (hFW : FailWinStmt d) {V : Type} [Fintype V]
    [DecidableEq V] (P : DirectedProblem V d) {t : ℕ} (u : Word d t) (hu : P.bareLiveP t u)
    {par : V → Option V}
    (hpar : IsBFSForest (exH P (barePath P u)) (exX P (barePath P u)) par) (a R : ℕ)
    (j' : ℕ) (hj' : j' ≤ t) :
    ∑ vγ ∈ (a3rLW P (barePath P u) t par a R).filter (fun vγ =>
        a3rJm P.GS (barePath P u) t
          (a3rEnd P (barePath P u) (opRootSet (exX P (barePath P u)) par vγ.1, vγ.1) vγ.2) = j'),
      ((d : ℝ)⁻¹) ^ a * ((d : ℝ)⁻¹) ^ vγ.2.length ≤
      (d : ℝ) ^ 2 * bareWindow P (a + R + 4) j' (wpre u j' hj') := by
  classical
  set l := barePath P u with hl_def
  obtain ⟨hl, hlen⟩ := a3r_path_spec P u hu
  have hdrop : ∀ j ≤ t, IsLive P.GS P.root (l.drop (t - j)) :=
    fun j hj => (a3r_drop_live P u hu j hj).1
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set D := (a3rLW P l t par a R).filter (fun vγ =>
    a3rJm P.GS l t (a3rEnd P l (opRootSet (exX P l) par vγ.1, vγ.1) vγ.2) = j') with hD
  set Φ : V × List (Fin d) → List V × Fin d := fun vγ =>
    (a3rRev P l t par a j' vγ, a3rSF P hd (a3rRev P l t par a j' vγ)) with hΦ
  have hspec : ∀ vγ ∈ D, IsLive P.GS P.root (a3rRev P l t par a j' vγ) ∧
      l.drop (t - j') <:+ a3rRev P l t par a j' vγ ∧
      (a3rRev P l t par a j' vγ).length = a + 1 + vγ.2.length + (j' + 1) ∧
      vγ.2.length ≤ R ∧ ∃ s, FailSlot P (a3rRev P l t par a j' vγ) s := by
    intro vγ hvγ
    obtain ⟨hmem, hj⟩ := mem_filter.1 hvγ
    have := a3r_rev_spec P l t hlen hdrop hpar hmem
    rw [hj] at this
    exact ⟨this.1, this.2.1, this.2.2.1, (a3r_mem_LW P l t hmem).2.1, this.2.2.2⟩
  have hinj : Set.InjOn Φ ↑D := by
    intro x hx y hy he
    exact a3r_rev_inj P l t hpar j' (mem_filter.1 (mem_coe.1 hx)).1 (mem_filter.1 (mem_coe.1 hy)).1
      (Prod.mk.inj he).1
  have hFW' := hFW V P (wpre u j' hj') (a3r_wpre_live P t u hu j' hj') (a + R + 4) (D.image Φ)
    (by
      intro e he
      obtain ⟨vγ, hvγ, rfl⟩ := mem_image.1 he
      obtain ⟨h1, h2, h3, h4, h5⟩ := hspec vγ hvγ
      refine ⟨(mem_liveSet _).2 h1, ?_, ?_, a3r_SF_spec P hd h5⟩
      · rw [barePath_wpre P u hu j' hj']; exact h2
      · show (a3rRev P l t par a j' vγ).length ≤ j' + (a + R + 4)
        omega)
  rw [sum_image hinj] at hFW'
  calc ∑ vγ ∈ D, ((d : ℝ)⁻¹) ^ a * ((d : ℝ)⁻¹) ^ vγ.2.length
      = (d : ℝ) ^ 2 * ∑ vγ ∈ D, ((d : ℝ)⁻¹) ^ ((Φ vγ).1.length - j') := by
        rw [mul_sum]
        apply sum_congr rfl
        intro vγ hvγ
        have h3 := (hspec vγ hvγ).2.2.1
        show _ = (d : ℝ) ^ 2 * ((d : ℝ)⁻¹) ^ ((a3rRev P l t par a j' vγ).length - j')
        rw [h3, show a + 1 + vγ.2.length + (j' + 1) - j' = (a + vγ.2.length) + 2 by omega,
          pow_add, pow_add]
        have h2 : (d : ℝ) ^ 2 * ((d : ℝ)⁻¹) ^ 2 = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hd'.ne', one_pow]
        linear_combination (-(((d : ℝ)⁻¹) ^ a * ((d : ℝ)⁻¹) ^ vγ.2.length)) * h2
    _ ≤ (d : ℝ) ^ 2 * bareWindow P (a + R + 4) j' (wpre u j' hj') :=
        mul_le_mul_of_nonneg_left hFW' (by positivity)

/-! ## 10. Assembly -/

/-- **[A3-ROUTE] `a3_route`** (arms.md:44–46): at a bare-live history, for every breadth-first
forest, depth `a` and radius `R`,
`Σ_{r(v)=a} d^{−a} obsMass(v,R) ≤ 2d² Σ_{j≤t} Pr(T ≤ j + a + R + 4 | 𝓕_j)`, from [FAIL-WIN]
(`may_assume`, the frozen `FailWinStmt d` as the explicit hypothesis `H_fail_win`). -/
theorem a3_route_proof {d : ℕ} (hd : 2 ≤ d) (H_fail_win : FailWinStmt d) : A3RouteStmt d := by
  classical
  have hd0 : 0 < d := by omega
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd0
  refine ⟨2 * (d : ℝ) ^ 2, by positivity, ?_⟩
  intro V _ _ P t u hu
  dsimp only
  intro par hpar a R
  set l := barePath P u with hl_def
  obtain ⟨hl, hlen⟩ := a3r_path_spec P u hu
  have hdrop : ∀ j ≤ t, IsLive P.GS P.root (l.drop (t - j)) :=
    fun j hj => (a3r_drop_live P u hu j hj).1
  set Va := univ.filter
    (fun v => Rooted (exH P l) (exX P l) v ∧ depth (exH P l) (exX P l) v = a) with hVa
  -- per vertex
  have hper : ∀ v ∈ Va, ((d : ℝ)⁻¹) ^ a * obsMass (exH P l) (exX P l) d par v R ≤
      ((d : ℝ)⁻¹) ^ a * (d * a3rEM P (a3rRoute P l t par v) (R + 1)) +
        ((d : ℝ)⁻¹) ^ a * a3rLate (exH P l) (exX P l) d (a3rJm P.GS l t) (a3rDep P l t par v)
          (a3rRoute P l t par v) R (opRootSet (exX P l) par v, v) := by
    intro v hv
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      (a3r_obs_le P l t hd0 hlen hl hdrop hpar v (mem_filter.1 hv).2.1 R) (by positivity)
  -- the forward part, by departure
  set gD : V → Fin (t + 1) := fun v =>
    ⟨a3rDep P l t par v, Nat.lt_succ_of_le (a3r_dep_le P l t par v)⟩ with hgD
  have hfwd : ∑ v ∈ Va, ((d : ℝ)⁻¹) ^ a * (d * a3rEM P (a3rRoute P l t par v) (R + 1)) ≤
      ∑ j : Fin (t + 1),
        (d : ℝ) ^ 2 * bareWindow P (a + R + 4) j (wpre u j (Nat.lt_succ_iff.mp j.2)) := by
    rw [← sum_fiberwise Va gD]
    apply sum_le_sum
    intro j _
    exact a3r_fwd hd0 H_fail_win P u hu hpar a R _
      (fun v hv => (mem_filter.1 (mem_filter.1 hv).1).2) j (Nat.lt_succ_iff.mp j.2)
      (fun v hv => congrArg Fin.val (mem_filter.1 hv).2)
  -- the late part, by the departure of the reversed route
  set gE : V × List (Fin d) → Fin (t + 1) := fun vγ =>
    ⟨a3rJm P.GS l t (a3rEnd P l (opRootSet (exX P l) par vγ.1, vγ.1) vγ.2),
      Nat.lt_succ_of_le (a3r_jm_le _ _ _ _)⟩ with hgE
  have hlate_eq : ∑ v ∈ Va, ((d : ℝ)⁻¹) ^ a * a3rLate (exH P l) (exX P l) d (a3rJm P.GS l t)
        (a3rDep P l t par v) (a3rRoute P l t par v) R (opRootSet (exX P l) par v, v) =
      ∑ vγ ∈ a3rLW P l t par a R, ((d : ℝ)⁻¹) ^ a * ((d : ℝ)⁻¹) ^ vγ.2.length := by
    unfold a3rLW
    conv_rhs => rw [sum_filter, sum_product]
    apply sum_congr rfl
    intro v _
    rw [← a3r_late_eq (exH P l) (exX P l) (a3rJm P.GS l t) (a3rDep P l t par v)
      (a3rRoute P l t par v) R _, mul_sum, sum_filter]
  have hlate : ∑ v ∈ Va, ((d : ℝ)⁻¹) ^ a * a3rLate (exH P l) (exX P l) d (a3rJm P.GS l t)
        (a3rDep P l t par v) (a3rRoute P l t par v) R (opRootSet (exX P l) par v, v) ≤
      ∑ j : Fin (t + 1),
        (d : ℝ) ^ 2 * bareWindow P (a + R + 4) j (wpre u j (Nat.lt_succ_iff.mp j.2)) := by
    rw [hlate_eq, ← sum_fiberwise (a3rLW P l t par a R) gE]
    apply sum_le_sum
    intro j _
    have := a3r_late_charge hd0 H_fail_win P u hu hpar a R j (Nat.lt_succ_iff.mp j.2)
    refine le_trans (le_of_eq ?_) this
    apply sum_congr ?_ (fun _ _ => rfl)
    ext vγ
    simp only [mem_filter, hgE, Fin.ext_iff]
    exact Iff.rfl
  calc ∑ v ∈ Va, ((d : ℝ)⁻¹) ^ a * obsMass (exH P l) (exX P l) d par v R
      ≤ ∑ v ∈ Va, (((d : ℝ)⁻¹) ^ a * (d * a3rEM P (a3rRoute P l t par v) (R + 1)) +
          ((d : ℝ)⁻¹) ^ a * a3rLate (exH P l) (exX P l) d (a3rJm P.GS l t) (a3rDep P l t par v)
            (a3rRoute P l t par v) R (opRootSet (exX P l) par v, v)) := sum_le_sum hper
    _ = ∑ v ∈ Va, ((d : ℝ)⁻¹) ^ a * (d * a3rEM P (a3rRoute P l t par v) (R + 1)) +
          ∑ v ∈ Va, ((d : ℝ)⁻¹) ^ a * a3rLate (exH P l) (exX P l) d (a3rJm P.GS l t)
            (a3rDep P l t par v) (a3rRoute P l t par v) R (opRootSet (exX P l) par v, v) :=
        sum_add_distrib
    _ ≤ ∑ j : Fin (t + 1),
          (d : ℝ) ^ 2 * bareWindow P (a + R + 4) j (wpre u j (Nat.lt_succ_iff.mp j.2)) +
        ∑ j : Fin (t + 1),
          (d : ℝ) ^ 2 * bareWindow P (a + R + 4) j (wpre u j (Nat.lt_succ_iff.mp j.2)) :=
        add_le_add hfwd hlate
    _ = 2 * (d : ℝ) ^ 2 * ∑ j : Fin (t + 1),
          bareWindow P (a + R + 4) j (wpre u j (Nat.lt_succ_iff.mp j.2)) := by
        rw [← mul_sum]; ring

/-- The node theorem with the plan signature (`may_assume = fail_win`). -/
theorem a3_route {d : ℕ} (hd : 2 ≤ d) (H_fail_win : FailWinStmt d) : A3RouteStmt d :=
  a3_route_proof hd H_fail_win

end N
end SCArms
end CritFPTAS
