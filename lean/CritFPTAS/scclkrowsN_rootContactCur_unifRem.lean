import CritFPTAS.SCClkRowsDefsStmt

/-!
# scclkrows node `rootContactCur_unifRem` ([C4B-CUR])

Frozen statement: `SCClkRowsNodes.lean:125` (`CritFPTAS.SCClkRows.N.rootContactCur_unifRem`);
signature copied from `frozen/scclkrows/plan/PlanSigs.lean`; design report
`formalization/reports/SCCLKROWS-design.md` §11.3. `may_assume`: none. Node-file convention (report
§11.2): namespace `CritFPTAS.SCClkRows.NP`, main theorem `NP.rootContactCur_unifRem`;
`NP.rootContactCur_unifRem_proof` is the same theorem under the name requested by the prover task;
helpers prefixed `rootContactCur_`.

Source (clocks.md (C4), second line): "The same proof from the current child in the changing
exterior gives the bound there, with nonreverse first step and a last step to the current or an
earlier pivot"; "The sum of the conditional probabilities of failure within `l` steps has cost norm
at most `l`".

## Proof

1. **Splice** in `H = exH P l` (`SCGreen.splice_bound`, `H` has maximum degree `≤ d+1` since
   `H ≤ G[S]`): `Σ_x G^H_{≤w}(i,x) G^H_{≤h}(x,y) ≤ C_s (min(w,h)+1) G^H_{≤w+h}(i,y)`.
2. **Extended paths are bare failures** (`rootContactCur_green_le`): for a current root `i`
   (adjacent to `v_t`), a target root `y ≠ i` and a simple `H`-path `p : i → y` of length `≤ n`, the
   vertex list `p ++ [z(y)]` (with `z(y)` a pivot adjacent to `y`) is a *failing continuation* of the
   bare walk from its current state (`rootContactCur_FailFrom`: the walk can select these vertices
   one by one, every move but the last succeeds, the last one hits the visited pivot `z(y)`); this
   is `rootContactCur_walk_fail` (induction on the walk; `slot_cover` gives each slot). The map
   `(i, y, p) ↦ p ++ [z(y)]` is injective (`Walk.support_injective`).
3. **Failing continuations have total weight at most the window failure probability**
   (`rootContactCur_fail_sum`, induction on the window `r`): for every finite family `Ps` of
   failing continuations of length `≤ r` from the state of a bare-live word,
   `Σ_{L ∈ Ps} d^{-|L|} ≤ 1 - S_r = SCGreen.bareWindow P r`. Split `Ps` by the slot of the first
   vertex (`slot_inj`); each slot is selected with probability `1/d`
   (`DirectedProblem.avgL_slot_ind`); after a successful move apply the induction hypothesis to the
   tails, after a failed move the window probability is `1`.
4. Hence `rootContactCur P w h ≤ C_s (min(w,h)+1) d² · bareWindow P (w+h+2)` on bare-live rows, and
   `SCGreen.bare_window_unifRem` (`‖bareWindow r‖_* ≤ r`) with the monotonicity and homogeneity of
   `remSum` (`s1_remSum_mono`, `s1_remSum_smul`) gives
   `‖rootContactCur w h‖_* ≤ C_s d² (min(w,h)+1)(w+h+2) ≤ C_s d² (w+h+2)²`.

Reuse: `SCGreen.splice_bound`, `SCGreen.bare_window_unifRem`, `SCGreen.bareWindow`,
`SCGreen.bare_path_mass_spec` (bare-path invariants), `DirectedProblem.bdc_inv`,
`DirectedProblem.bareRun_ext`, `DirectedProblem.bareSurv_bounds`, `DirectedProblem.bareSurv_dead`,
`DirectedProblem.avgL_slot_ind`, `DirectedProblem.slot_cover`/`slot_inj`/`slot_adj`,
`DirectedProblem.GS_degree_le`, `DeletionTree.am_avgL_sub`/`am_avgL_const`/`am_avgL_smul`/
`am_avgL_mono`, `s1_remSum_mono`, `s1_remSum_smul`; Mathlib `Finset.sum_fiberwise`,
`Finset.sum_sigma`, `Finset.sum_image`, `SimpleGraph.Walk.support_injective`,
`Walk.support_eq_cons`, `Walk.getLast_support`, `Walk.length_support`, `List.append_inj'`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkRows

open Finset SimpleGraph

namespace NP

/-! ## Failing continuations of the bare walk -/

section fail

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- `L` is a **failing continuation** of the bare walk from the state `bs`: the walk can follow the
vertices of `L` in order (each lies in a forward slot of the current state), every move but the
last succeeds, and the last move (to the last vertex of `L`) fails. -/
def rootContactCur_FailFrom : BareState V → List V → Prop
  | _, [] => False
  | bs, [z] => (∃ j, P.slots bs.cur bs.pred j = some z) ∧ ¬ (z ∈ P.S ∧ z ∉ bs.visited)
  | bs, u :: v :: rest => (∃ j, P.slots bs.cur bs.pred j = some u) ∧ u ∈ P.S ∧
      u ∉ bs.visited ∧ rootContactCur_FailFrom ⟨insert u bs.visited, u, some bs.cur⟩ (v :: rest)

lemma rootContactCur_FailFrom_one (bs : BareState V) (z : V) :
    rootContactCur_FailFrom P bs [z] =
      ((∃ j, P.slots bs.cur bs.pred j = some z) ∧ ¬ (z ∈ P.S ∧ z ∉ bs.visited)) := rfl

lemma rootContactCur_FailFrom_cons2 (bs : BareState V) (u v : V) (rest : List V) :
    rootContactCur_FailFrom P bs (u :: v :: rest) =
      ((∃ j, P.slots bs.cur bs.pred j = some u) ∧ u ∈ P.S ∧ u ∉ bs.visited ∧
        rootContactCur_FailFrom P ⟨insert u bs.visited, u, some bs.cur⟩ (v :: rest)) := rfl

/-- **Failing continuations have total weight at most the window failure probability.** For a
bare-live word with state `bs` and a finite family of failing continuations of length `≤ r`,
`Σ d^{-|L|} ≤ 1 - S_r` (`SCGreen.bareWindow`). -/
theorem rootContactCur_fail_sum (hd : 2 ≤ d) : ∀ (r t : ℕ) (ω : Word d t) (bs : BareState V),
    P.bareRun ω = some bs → ∀ Ps : Finset (List V),
    (∀ L ∈ Ps, rootContactCur_FailFrom P bs L ∧ L.length ≤ r) →
    ∑ L ∈ Ps, ((d : ℝ)⁻¹) ^ L.length ≤ SCGreen.bareWindow P r t ω
  | 0, t, ω, _, _, Ps, hPs => by
    have he : Ps = ∅ := Finset.eq_empty_of_forall_notMem fun L hL => by
      obtain ⟨hF, hlen⟩ := hPs L hL
      rw [Nat.le_zero, List.length_eq_zero_iff] at hlen
      subst hlen
      exact hF
    rw [he, Finset.sum_empty]
    unfold SCGreen.bareWindow
    linarith [(P.bareSurv_bounds hd 0 t ω).2]
  | r + 1, t, ω, bs, hb, Ps, hPs => by
    classical
    have hd0 : 0 < d := by omega
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd0
    have hdinv : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 hdpos.le
    -- the window probability after one more letter
    have hg0 : ∀ ℓ : Letter d, 0 ≤ SCGreen.bareWindow P r (t + 1) (ext ω ℓ) := fun ℓ => by
      unfold SCGreen.bareWindow
      linarith [(P.bareSurv_bounds hd r (t + 1) (ext ω ℓ)).2]
    have hstep : SCGreen.bareWindow P (r + 1) t ω =
        DeletionTree.avgL (fun ℓ => SCGreen.bareWindow P r (t + 1) (ext ω ℓ)) := by
      unfold SCGreen.bareWindow
      rw [DeletionTree.am_avgL_sub, DeletionTree.am_avgL_const hd]
      rfl
    -- the slot of the first vertex
    let sl : List V → Fin d := fun L =>
      if h : ∃ j, P.slots bs.cur bs.pred j = L.head? then h.choose else ⟨0, hd0⟩
    have hsl : ∀ L ∈ Ps, L ≠ [] ∧ P.slots bs.cur bs.pred (sl L) = L.head? := by
      intro L hL
      obtain ⟨hF, -⟩ := hPs L hL
      rcases L with _ | ⟨u, _ | ⟨v, rest⟩⟩
      · exact hF.elim
      · rw [rootContactCur_FailFrom_one] at hF
        have hex : ∃ j, P.slots bs.cur bs.pred j = [u].head? := by
          obtain ⟨j, hj⟩ := hF.1
          exact ⟨j, by simpa using hj⟩
        refine ⟨List.cons_ne_nil _ _, ?_⟩
        simp only [sl, dif_pos hex]
        exact hex.choose_spec
      · rw [rootContactCur_FailFrom_cons2] at hF
        have hex : ∃ j, P.slots bs.cur bs.pred j = (u :: v :: rest).head? := by
          obtain ⟨j, hj⟩ := hF.1
          exact ⟨j, by simpa using hj⟩
        refine ⟨List.cons_ne_nil _ _, ?_⟩
        simp only [sl, dif_pos hex]
        exact hex.choose_spec
    let S : Fin d → ℝ := fun j => ∑ L ∈ Ps.filter (fun L => sl L = j), ((d : ℝ)⁻¹) ^ L.length
    have hsum : ∑ L ∈ Ps, ((d : ℝ)⁻¹) ^ L.length = ∑ j, S j :=
      (Finset.sum_fiberwise Ps sl _).symm
    -- the contribution of one slot
    have key : ∀ ℓ : Letter d,
        S (ℓ.1 ℓ.2) ≤ (d : ℝ)⁻¹ * SCGreen.bareWindow P r (t + 1) (ext ω ℓ) := by
      intro ℓ
      have hfib : ∀ L ∈ Ps.filter (fun L => sl L = ℓ.1 ℓ.2),
          L ∈ Ps ∧ L ≠ [] ∧ P.slots bs.cur bs.pred (ℓ.1 ℓ.2) = L.head? := by
        intro L hL
        rw [Finset.mem_filter] at hL
        obtain ⟨h1, h2⟩ := hsl L hL.1
        exact ⟨hL.1, h1, hL.2 ▸ h2⟩
      have hr : P.bareRun (ext ω ℓ) = P.bareStep bs ℓ := by rw [P.bareRun_ext, hb]; rfl
      cases hs : P.slots bs.cur bs.pred (ℓ.1 ℓ.2) with
      | none =>
        have hemp : Ps.filter (fun L => sl L = ℓ.1 ℓ.2) = ∅ :=
          Finset.eq_empty_of_forall_notMem fun L hL => by
            obtain ⟨-, hne, hh⟩ := hfib L hL
            rw [hs] at hh
            exact hne (List.head?_eq_none_iff.1 hh.symm)
        show ∑ L ∈ Ps.filter (fun L => sl L = ℓ.1 ℓ.2), ((d : ℝ)⁻¹) ^ L.length ≤ _
        rw [hemp, Finset.sum_empty]
        exact mul_nonneg hdinv (hg0 ℓ)
      | some u =>
        have hhead : ∀ L ∈ Ps.filter (fun L => sl L = ℓ.1 ℓ.2), L = u :: L.tail := by
          intro L hL
          obtain ⟨-, hne, hh⟩ := hfib L hL
          rw [hs] at hh
          obtain ⟨a, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
          simp only [List.head?_cons, Option.some.injEq] at hh
          rw [hh]
          rfl
        by_cases hc : u ∈ P.S ∧ u ∉ bs.visited
        · have hb' : P.bareRun (ext ω ℓ) = some ⟨insert u bs.visited, u, some bs.cur⟩ := by
            rw [hr]
            simp only [DirectedProblem.bareStep, hs]
            rw [if_pos hc]
          have htail : ∀ L ∈ Ps.filter (fun L => sl L = ℓ.1 ℓ.2),
              rootContactCur_FailFrom P ⟨insert u bs.visited, u, some bs.cur⟩ L.tail ∧
                L.tail.length ≤ r := by
            intro L hL
            have hL' := hhead L hL
            obtain ⟨hFL, hlen⟩ := hPs L (hfib L hL).1
            rw [hL'] at hFL hlen
            rcases htl : L.tail with _ | ⟨v, rest⟩
            · rw [htl, rootContactCur_FailFrom_one] at hFL
              exact absurd hc hFL.2
            · rw [htl, rootContactCur_FailFrom_cons2] at hFL
              rw [htl] at hlen
              refine ⟨hFL.2.2.2, ?_⟩
              simp only [List.length_cons] at hlen ⊢
              omega
          have hinj : Set.InjOn List.tail
              ((Ps.filter (fun L => sl L = ℓ.1 ℓ.2) : Finset (List V)) : Set (List V)) := by
            intro L₁ h₁ L₂ h₂ he
            rw [hhead L₁ h₁, hhead L₂ h₂, he]
          have e1 : S (ℓ.1 ℓ.2) = (d : ℝ)⁻¹ *
              ∑ L' ∈ (Ps.filter (fun L => sl L = ℓ.1 ℓ.2)).image List.tail,
                ((d : ℝ)⁻¹) ^ L'.length := by
            rw [Finset.sum_image hinj, Finset.mul_sum]
            refine Finset.sum_congr rfl fun L hL => ?_
            have hne := (hfib L hL).2.1
            have hlen : L.length = L.tail.length + 1 := by
              have h1 := List.length_tail (l := L)
              have h2 := List.length_pos_iff.2 hne
              omega
            rw [hlen, pow_succ]
            ring
          rw [e1]
          refine mul_le_mul_of_nonneg_left ?_ hdinv
          refine rootContactCur_fail_sum hd r (t + 1) (ext ω ℓ) _ hb' _ fun L' hL' => ?_
          obtain ⟨L, hL, rfl⟩ := Finset.mem_image.1 hL'
          exact htail L hL
        · have hdead : ¬ P.bareLiveP (t + 1) (ext ω ℓ) := by
            have h0 : P.bareRun (ext ω ℓ) = none := by
              rw [hr]
              simp only [DirectedProblem.bareStep, hs]
              rw [if_neg hc]
            simp [DirectedProblem.bareLiveP, h0]
          have hg1 : SCGreen.bareWindow P r (t + 1) (ext ω ℓ) = 1 := by
            unfold SCGreen.bareWindow
            rw [P.bareSurv_dead r (t + 1) (ext ω ℓ) hdead, sub_zero]
          have hsub : Ps.filter (fun L => sl L = ℓ.1 ℓ.2) ⊆ {[u]} := by
            intro L hL
            have hL' := hhead L hL
            obtain ⟨hFL, -⟩ := hPs L (hfib L hL).1
            rw [hL'] at hFL
            rw [hL']
            rcases htl : L.tail with _ | ⟨v, rest⟩
            · simp
            · rw [htl, rootContactCur_FailFrom_cons2] at hFL
              exact absurd ⟨hFL.2.1, hFL.2.2.1⟩ hc
          calc S (ℓ.1 ℓ.2) ≤ ∑ L ∈ ({[u]} : Finset (List V)), ((d : ℝ)⁻¹) ^ L.length :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hdinv _
            _ = (d : ℝ)⁻¹ * SCGreen.bareWindow P r (t + 1) (ext ω ℓ) := by
                rw [hg1, Finset.sum_singleton]
                simp
    -- average over the letters: each slot has probability `1/d`
    have havg : DeletionTree.avgL (fun ℓ : Letter d => (d : ℝ) * S (ℓ.1 ℓ.2)) = ∑ j, S j := by
      have e : (fun ℓ : Letter d => S (ℓ.1 ℓ.2)) =
          fun ℓ => ∑ j, S j * (if ℓ.1 ℓ.2 = j then (1 : ℝ) else 0) := by
        funext ℓ
        simp
      have e2 : DeletionTree.avgL (fun ℓ : Letter d => S (ℓ.1 ℓ.2)) = ∑ j, S j * (1 / d) := by
        rw [e]
        unfold DeletionTree.avgL
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← DirectedProblem.avgL_slot_ind hd j]
        unfold DeletionTree.avgL
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        ring
      rw [DeletionTree.am_avgL_smul, e2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp
    rw [hsum, hstep, ← havg]
    refine DeletionTree.am_avgL_mono fun ℓ => ?_
    calc (d : ℝ) * S (ℓ.1 ℓ.2)
        ≤ d * ((d : ℝ)⁻¹ * SCGreen.bareWindow P r (t + 1) (ext ω ℓ)) :=
          mul_le_mul_of_nonneg_left (key ℓ) hdpos.le
      _ = SCGreen.bareWindow P r (t + 1) (ext ω ℓ) := by field_simp

/-- **A walk followed by a move to a visited vertex is a failing continuation.** From a state
`bs` whose forward slots contain the start `a`, a simple walk of unvisited `S`-vertices (in a graph
`H ≤ G`) followed by a move to a visited `S`-neighbour `z` of its end is a failing continuation;
`z ≠ v_t` is needed only when the walk is trivial (then `z` must not be the arrival vertex). -/
theorem rootContactCur_walk_fail {H : SimpleGraph V} (hH : ∀ x y, H.Adj x y → P.G.Adj x y)
    (z : V) (hzS : z ∈ P.S) {a b : V} (q : H.Walk a b) : ∀ (bs : BareState V), P.G.Adj b z →
    q.support.Nodup → (∀ v ∈ q.support, v ∈ P.S ∧ v ∉ bs.visited) →
    (∃ j, P.slots bs.cur bs.pred j = some a) → bs.cur ∈ bs.visited → z ∈ bs.visited →
    (q.length ≠ 0 ∨ z ≠ bs.cur) → rootContactCur_FailFrom P bs (q.support ++ [z]) := by
  induction q with
  | @nil a =>
    intro bs hbz _ hv ha _ hz hzc
    have hzc' : z ≠ bs.cur := hzc.resolve_left (by simp)
    have hva := hv a (by simp)
    obtain ⟨j, hj⟩ := ha
    have hca : P.G.Adj bs.cur a := (P.slot_adj _ _ _ _ hj).1
    rw [Walk.support_nil, List.singleton_append, rootContactCur_FailFrom_cons2,
      rootContactCur_FailFrom_one]
    refine ⟨⟨j, hj⟩, hva.1, hva.2, ?_, fun h => h.2 (Finset.mem_insert_of_mem hz)⟩
    exact P.slot_cover a (some bs.cur) z hzS hbz (fun h => hzc' (Option.some.inj h).symm)
      (fun h => by cases h) (fun x hx => by cases hx; exact hca.symm)
  | @cons a a' b hab q' ih =>
    intro bs hbz hnd hv ha hcur hz _
    rw [Walk.support_cons] at hnd hv
    have hnd' := List.nodup_cons.1 hnd
    have hva := hv a List.mem_cons_self
    have hva' := hv a' (List.mem_cons_of_mem _ q'.start_mem_support)
    obtain ⟨j, hj⟩ := ha
    have hca : P.G.Adj bs.cur a := (P.slot_adj _ _ _ _ hj).1
    have hrec := ih ⟨insert a bs.visited, a, some bs.cur⟩ hbz hnd'.2
      (fun v hv' => by
        refine ⟨(hv v (List.mem_cons_of_mem _ hv')).1, ?_⟩
        intro hm
        rcases Finset.mem_insert.1 hm with h | h
        · exact hnd'.1 (h ▸ hv')
        · exact (hv v (List.mem_cons_of_mem _ hv')).2 h)
      (P.slot_cover a (some bs.cur) a' hva'.1 (hH _ _ hab)
        (fun h => hva'.2 ((Option.some.inj h) ▸ hcur)) (fun h => by cases h)
        (fun x hx => by cases hx; exact hca.symm))
      (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hz)
      (Or.inr fun h => hva.2 (by have h' : z = a := h; rw [← h']; exact hz))
    rw [← q'.cons_tail_support, List.cons_append] at hrec
    rw [Walk.support_cons, List.cons_append, ← q'.cons_tail_support, List.cons_append,
      rootContactCur_FailFrom_cons2]
    exact ⟨⟨j, hj⟩, hva.1, hva.2, hrec⟩

end fail

/-! ## The extended paths of the contact sum -/

section ext

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- Vertices of an exterior walk from an unvisited `S`-vertex are unvisited `S`-vertices. -/
theorem rootContactCur_support_ext (l : List V) {a b : V} (q : (SCForest.exH P l).Walk a b) :
    a ∈ P.S ∧ a ∉ l.toFinset → ∀ v ∈ q.support, v ∈ P.S ∧ v ∉ l.toFinset := by
  induction q with
  | nil =>
    intro ha v hv
    rw [Walk.support_nil, List.mem_singleton] at hv
    subst hv
    exact ha
  | @cons a a' b hab q' ih =>
    intro ha v hv
    rw [Walk.support_cons, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact ha
    · exact ih ⟨hab.1.2.2, hab.2.2⟩ v hv

/-- **The contact sum is at most `d²` times the window failure probability**: the extended paths
`v_t → i → ⋯ → y → z(y)` are disjoint failing continuations of length `≤ n + 2`. -/
theorem rootContactCur_green_le (hd : 2 ≤ d) (n t : ℕ) (ω : Word d t) (bs : BareState V)
    (hb : P.bareRun ω = some bs) :
    ∑ i ∈ curRoots P (SCGreen.barePath P ω),
        ∑ y ∈ (SCForest.exX P (SCGreen.barePath P ω)).erase i,
          SCGreen.greenLe (SCForest.exH P (SCGreen.barePath P ω)) d n i y ≤
      (d : ℝ) ^ 2 * SCGreen.bareWindow P (n + 2) t ω := by
  classical
  obtain ⟨-, -, hhead, hvis, hroot, hpred⟩ := SCGreen.bare_path_mass_spec P ω bs hb
  obtain ⟨hcv, -⟩ := P.bdc_inv ω bs hb
  set l := SCGreen.barePath P ω with hl
  have hvis' : ∀ x, x ∈ bs.visited ↔ x ∈ l.toFinset := fun x => by
    rw [List.mem_toFinset]; exact hvis x
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  -- a pivot adjacent to each root
  let piv : V → V := fun y => if h : ∃ v ∈ l.toFinset, P.GS.Adj v y then h.choose else y
  have hpiv : ∀ y ∈ SCForest.exX P l, piv y ∈ l.toFinset ∧ P.GS.Adj (piv y) y := by
    intro y hy
    have hex : ∃ v ∈ l.toFinset, P.GS.Adj v y := by
      have := (Finset.mem_filter.1 hy).2
      exact this.2
    simp only [piv, dif_pos hex]
    exact hex.choose_spec
  -- the index set of the extended paths
  let 𝒮 : Finset (Σ x : (Σ _ : V, V), (SCForest.exH P l).Path x.1 x.2) :=
    ((curRoots P l).sigma fun i => (SCForest.exX P l).erase i).sigma
      fun x => (univ : Finset ((SCForest.exH P l).Path x.1 x.2)).filter (fun p => p.1.length ≤ n)
  let F : (Σ x : (Σ _ : V, V), (SCForest.exH P l).Path x.1 x.2) → List V :=
    fun z => z.2.1.support ++ [piv z.1.2]
  have e1 : ∑ i ∈ curRoots P l, ∑ y ∈ (SCForest.exX P l).erase i,
      SCGreen.greenLe (SCForest.exH P l) d n i y = ∑ z ∈ 𝒮, ((d : ℝ)⁻¹) ^ z.2.1.length := by
    simp only [𝒮]
    rw [Finset.sum_sigma, Finset.sum_sigma]
    rfl
  have hlenF : ∀ z, (F z).length = z.2.1.length + 2 := by
    intro z
    simp only [F, List.length_append, Walk.length_support, List.length_singleton]
  have hinj : Set.InjOn F (𝒮 : Set _) := by
    rintro ⟨⟨i₁, y₁⟩, p₁⟩ _ ⟨⟨i₂, y₂⟩, p₂⟩ _ he
    have he' : p₁.1.support ++ [piv y₁] = p₂.1.support ++ [piv y₂] := he
    obtain ⟨hs, -⟩ := List.append_inj' he' rfl
    have hi : i₁ = i₂ := by
      have h := (p₁.1.cons_tail_support).trans (hs.trans p₂.1.cons_tail_support.symm)
      exact (List.cons.inj h).1
    have hlast : ∀ {a b : V} (q : (SCForest.exH P l).Walk a b), q.support.getLast? = some b :=
      fun q => by rw [List.getLast?_eq_some_getLast q.support_ne_nil, Walk.getLast_support]
    have hy : y₁ = y₂ := by
      have h := hlast p₁.1
      rw [hs, hlast p₂.1] at h
      exact (Option.some.inj h).symm
    subst hi
    subst hy
    have hp : p₁ = p₂ := Subtype.ext (Walk.support_injective hs)
    subst hp
    rfl
  have hfail : ∀ L ∈ 𝒮.image F, rootContactCur_FailFrom P bs L ∧ L.length ≤ n + 2 := by
    intro L hL
    obtain ⟨⟨⟨i, y⟩, p⟩, hz, rfl⟩ := Finset.mem_image.1 hL
    have hz' := hz
    simp only [𝒮, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase] at hz'
    obtain ⟨⟨hiR, hyi, hyX⟩, hpn⟩ := hz'
    refine ⟨?_, by rw [hlenF]; exact Nat.add_le_add_right hpn 2⟩
    -- the current root `i`
    obtain ⟨hiX, v, hv, hvi⟩ := Finset.mem_filter.1 hiR
    have hvc : v = bs.cur := by
      rw [hhead] at hv
      exact (Option.mem_def.1 hv |> Option.some.inj).symm
    subst hvc
    have hiX' := (Finset.mem_filter.1 hiX).2
    have hiS : i ∈ P.S := hvi.2.2
    have hil : i ∉ l.toFinset := hiX'.1
    have hiv : i ∉ bs.visited := fun h => hil ((hvis' i).1 h)
    have hslot : ∃ j, P.slots bs.cur bs.pred j = some i :=
      P.slot_cover bs.cur bs.pred i hiS hvi.1 (fun h => hiv (hpred i h).2) hroot
        (fun x h => (hpred x h).1)
    obtain ⟨hzl, hzy⟩ := hpiv y hyX
    have hlen0 : p.1.length ≠ 0 := fun h0 => hyi (Walk.eq_of_length_eq_zero h0).symm
    have hsupp := rootContactCur_support_ext P l p.1 ⟨hiS, hil⟩
    exact rootContactCur_walk_fail P (H := SCForest.exH P l) (fun x y h => h.1.1) (piv y) hzy.2.1 p.1 bs hzy.1.symm
      p.2.support_nodup
      (fun v hv => ⟨(hsupp v hv).1, fun h => (hsupp v hv).2 ((hvis' v).1 h)⟩)
      hslot hcv ((hvis' _).2 hzl) (Or.inl hlen0)
  calc ∑ i ∈ curRoots P l, ∑ y ∈ (SCForest.exX P l).erase i,
        SCGreen.greenLe (SCForest.exH P l) d n i y
      = ∑ z ∈ 𝒮, ((d : ℝ)⁻¹) ^ z.2.1.length := e1
    _ = ∑ z ∈ 𝒮, (d : ℝ) ^ 2 * ((d : ℝ)⁻¹) ^ (F z).length := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [hlenF, pow_add]
        field_simp
    _ = (d : ℝ) ^ 2 * ∑ L ∈ 𝒮.image F, ((d : ℝ)⁻¹) ^ L.length := by
        rw [Finset.sum_image hinj, Finset.mul_sum]
    _ ≤ (d : ℝ) ^ 2 * SCGreen.bareWindow P (n + 2) t ω :=
        mul_le_mul_of_nonneg_left (rootContactCur_fail_sum P hd (n + 2) t ω bs hb _ hfail)
          (by positivity)

end ext

/-! ## The node -/

/-- **[C4B-CUR]** (frozen `SCClkRowsNodes.lean:125`; clocks.md (C4) second line: "The same proof
from the current child in the changing exterior gives the bound there, with nonreverse first step
and a last step to the current or an earlier pivot"; "The sum of the conditional probabilities of
failure within `l` steps has cost norm at most `l`"): `‖rootContactCur w h‖_* ≤ C(w+h+2)²`. -/
theorem rootContactCur_unifRem {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (w h : ℕ),
      UnifRem P.bareLiveP (rootContactCur P w h) (C * ((w : ℝ) + h + 2) ^ 2) := by
  obtain ⟨Cs, hCs0, hCs⟩ := SCGreen.splice_bound.{0} hd
  refine ⟨Cs * (d : ℝ) ^ 2, by positivity, fun V _ _ P w h => ?_⟩
  classical
  set K₀ : ℝ := Cs * (((min w h : ℕ) : ℝ) + 1) * (d : ℝ) ^ 2 with hK₀
  have hK₀0 : 0 ≤ K₀ := by positivity
  have hpt : ∀ t, 0 ≤ t → ∀ ω : Word d t, P.bareLiveP t ω →
      rootContactCur P w h t ω ≤ K₀ * SCGreen.bareWindow P (w + h + 2) t ω := by
    intro t _ ω hω
    obtain ⟨bs, hb⟩ := Option.isSome_iff_exists.1 hω
    set l := SCGreen.barePath P ω with hl
    have hdeg : ∀ v, (SCForest.exH P l).degree v ≤ d + 1 := fun v => by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine le_trans (Finset.card_le_card ?_)
        ((SimpleGraph.card_neighborFinset_eq_degree _ _).le.trans (P.GS_degree_le v))
      intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy ⊢
      exact hy.1
    have hsp : ∀ i, ∑ x, SCGreen.greenLe (SCForest.exH P l) d w i x *
          ∑ y ∈ (SCForest.exX P l).erase i, SCGreen.greenLe (SCForest.exH P l) d h x y ≤
        Cs * (((min w h : ℕ) : ℝ) + 1) *
          ∑ y ∈ (SCForest.exX P l).erase i, SCGreen.greenLe (SCForest.exH P l) d (w + h) i y := by
      intro i
      calc ∑ x, SCGreen.greenLe (SCForest.exH P l) d w i x *
            ∑ y ∈ (SCForest.exX P l).erase i, SCGreen.greenLe (SCForest.exH P l) d h x y
          = ∑ y ∈ (SCForest.exX P l).erase i, ∑ x, SCGreen.greenLe (SCForest.exH P l) d w i x *
              SCGreen.greenLe (SCForest.exH P l) d h x y := by
            simp_rw [Finset.mul_sum]
            exact Finset.sum_comm
        _ ≤ ∑ y ∈ (SCForest.exX P l).erase i, Cs * (((min w h : ℕ) : ℝ) + 1) *
              SCGreen.greenLe (SCForest.exH P l) d (w + h) i y :=
            Finset.sum_le_sum fun y _ => hCs V (SCForest.exH P l) hdeg w h i y
        _ = _ := by rw [Finset.mul_sum]
    have hg := rootContactCur_green_le P hd (w + h) t ω bs hb
    calc rootContactCur P w h t ω
        = ∑ i ∈ curRoots P l, ∑ x, SCGreen.greenLe (SCForest.exH P l) d w i x *
            ∑ y ∈ (SCForest.exX P l).erase i, SCGreen.greenLe (SCForest.exH P l) d h x y := rfl
      _ ≤ ∑ i ∈ curRoots P l, Cs * (((min w h : ℕ) : ℝ) + 1) *
            ∑ y ∈ (SCForest.exX P l).erase i, SCGreen.greenLe (SCForest.exH P l) d (w + h) i y :=
          Finset.sum_le_sum fun i _ => hsp i
      _ = Cs * (((min w h : ℕ) : ℝ) + 1) * ∑ i ∈ curRoots P l,
            ∑ y ∈ (SCForest.exX P l).erase i, SCGreen.greenLe (SCForest.exH P l) d (w + h) i y := by
          rw [Finset.mul_sum]
      _ ≤ Cs * (((min w h : ℕ) : ℝ) + 1) * ((d : ℝ) ^ 2 *
            SCGreen.bareWindow P (w + h + 2) t ω) :=
          mul_le_mul_of_nonneg_left hg (by positivity)
      _ = K₀ * SCGreen.bareWindow P (w + h + 2) t ω := by rw [hK₀]; ring
  intro k t ω
  have h1 := s1_remSum_mono P.bareLiveP (Y := rootContactCur P w h)
    (Y' := fun t ω => K₀ * SCGreen.bareWindow P (w + h + 2) t ω) 0 hpt k t ω (Nat.zero_le _)
  rw [s1_remSum_smul P.bareLiveP K₀ (SCGreen.bareWindow P (w + h + 2))] at h1
  have h2 := SCGreen.bare_window_unifRem P hd (w + h + 2) k t ω
  have hr : (((w + h + 2 : ℕ) : ℝ)) = (w : ℝ) + h + 2 := by push_cast; ring
  rw [hr] at h2
  have hm : ((min w h : ℕ) : ℝ) + 1 ≤ (w : ℝ) + h + 2 := by
    have h3 : ((min w h : ℕ) : ℝ) ≤ w := by exact_mod_cast min_le_left w h
    have h4 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
    linarith
  have hr0 : (0 : ℝ) ≤ (w : ℝ) + h + 2 := by positivity
  calc remSum P.bareLiveP (rootContactCur P w h) k t ω
      ≤ K₀ * remSum P.bareLiveP (SCGreen.bareWindow P (w + h + 2)) k t ω := h1
    _ ≤ K₀ * ((w : ℝ) + h + 2) := mul_le_mul_of_nonneg_left h2 hK₀0
    _ = (Cs * (d : ℝ) ^ 2) * ((((min w h : ℕ) : ℝ) + 1) * ((w : ℝ) + h + 2)) := by
        rw [hK₀]; ring
    _ ≤ (Cs * (d : ℝ) ^ 2) * (((w : ℝ) + h + 2) * ((w : ℝ) + h + 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm hr0) (by positivity)
    _ = Cs * (d : ℝ) ^ 2 * ((w : ℝ) + h + 2) ^ 2 := by ring

/-- The node under the name requested by the prover task (same type as the frozen
`rootContactCur_unifRem`). -/
theorem rootContactCur_unifRem_proof {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (w h : ℕ),
      UnifRem P.bareLiveP (rootContactCur P w h) (C * ((w : ℝ) + h + 2) ^ 2) :=
  rootContactCur_unifRem hd

end NP

end SCClkRows
end CritFPTAS
