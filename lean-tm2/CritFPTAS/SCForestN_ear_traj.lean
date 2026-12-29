import CritFPTAS.SCForestDefsNodes
import CritFPTAS.SCForestN_condE_path

/-!
# SC-FOREST node [EAR-TRAJ] `ear_traj` (obligation `scforest`, helper node, v2)

Frozen statement: `lean/CritFPTAS/SCForestNodes.lean`, theorem `ear_traj` (v2), with the
proposition `EarTrajStmt` of `SCForestDefsNodes.lean`. Proved here, in the node-file convention of
the design report §11.2, as `CritFPTAS.SCForest.N.ear_traj` with the frozen binders and conclusion
and the one `may_assume` hypothesis `(H_cond_path_mass : RouteMassStmt d)` ([ROUTE-MASS]);
`CritFPTAS.SCForest.ear_traj_proof` is the same theorem under the name requested by the prover
task.

Source (forest.md §1): "on each realized path each event can occur for at most one `j`, so both
norms are at most one"; (§2.1) "Given `j`, the ear specifies one attempted trajectory of mass
`d^{-N}`, first failing on the terminal pivot. It is disjoint from other such events up to bounded
multiplicity".

## Proof

Fix a bare-live history `u` at time `j` and a finite set `R` of failing extensions `(σ, z)`.

1. [ROUTE-MASS] with `Φ` the indicator of `σ`: from `u`, the walk is bare-live with bare path `σ`
   after `m = |σ| - 1 - j` moves with mass exactly `d^{-m}` (`ear_traj_m`, first step).
2. At a bare-live word with path `σ` and state `bs`, the vertex `z` occupies exactly one slot of
   `bs` (`slot_cover`: `z ∈ S`, `z` adjacent to the head, `z` not the arrival vertex, which is the
   second vertex of `σ` by `cnp_pred`; root case `pred = none`; uniqueness `slot_inj`), selected
   with probability `1/d` (`DirectedProblem.avgL_slot_ind`): `ear_traj_slot`. The step to `z` fails
   (`z` is visited) and `bareFail` reports `(|σ|, some (pivIdx σ z))` (`ear_traj_fail_step`,
   `ear_traj_repIdx`). Distinct `z` occupy distinct slots, so the selection events of the pairs with
   the same `σ` are disjoint and their indicators add up to at most the failure indicator of the
   next move (`ear_traj_pw`, `ear_traj_int`).
3. (i) For pairs with `|σ| = j + m + 1` the failure indicator integrates to
   `S_m − S_{m+1} = bareLagT P m j u` (`condE` linearity and the one-step tower identity
   `ear_traj_condE_tower`).
   (ii) For pairs with `pivIdx σ z = j + a`, the indicator of `{I = j + a}` (`lagIInd P a j`) is
   constant after the first failure (`ear_traj_fail_ext`), so its forecast telescopes over the
   failure times `j + m + 1`, `m < n − j` (`Finset.sum_range_sub`): the pairs, grouped by length
   (`Finset.sum_fiberwise_of_maps_to`), are paid by the increments of the forecast.

## Reused (exact names)

`SCGreen.bare_path_mass_spec` (sngreenN_bare_path_mass), `SCForest.cnp_pred`
(SCForestN_condE_path), `DirectedProblem.slot_cover`, `DirectedProblem.slot_inj`,
`DirectedProblem.avgL_slot_ind`, `DirectedProblem.bareRun_ext`, `DirectedProblem.bareInd`,
`DirectedProblem.bareSurv`, `SCGreen.bareLagT`, `SCGreen.lagIInd`, `SCGreen.bareFail`,
`SCGreen.repIdx`, `SCGreen.fcast`, `s1_condE_add`-pattern (`ear_traj_condE_sub` is its difference
form), `s1_condE_smul`, `s1_condE_sum`, `s1_condE_mono_at`, `s1_ext_tail`, `s1_ext_zero`,
`s1_avgL_zero`, `DeletionTree.am_avgL_const`, `am_avgL_sub`, `am_avgL_mono`,
`ear_traj_avgL_sum` (a copy of `DirectedProblem.avgL_finset_sum`, ScaleL2Route, which is outside
the import closure), Mathlib `Finset.sum_fiberwise_of_maps_to`,
`Finset.sum_range_sub`, `List.IsSuffix.length_le`, `List.head?_tail`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCForest
namespace N

open Finset Walks SimpleGraph SCGreen DeletionTree

/-! ## Generic facts about `condE` -/

section generic

variable {d : ℕ}

/-- `condE` of a difference (the difference form of `s1_condE_add`). -/
lemma ear_traj_condE_sub (F G : Fn d) : ∀ (k t : ℕ) (w : Word d t),
    condE (fun t w => F t w - G t w) k t w = condE F k t w - condE G k t w
  | 0, _, _ => rfl
  | k + 1, t, w => by
    simp only [condE]
    rw [← am_avgL_sub]
    congr 1; funext ℓ; exact ear_traj_condE_sub F G k _ _

/-- `avgL` of a finite sum (as `DirectedProblem.avgL_finset_sum` of ScaleL2Route, which is not in
the import closure of `SCForestDefsNodes`). -/
lemma ear_traj_avgL_sum {ι : Type*} (s : Finset ι) (f : ι → Letter d → ℝ) :
    avgL (fun ℓ => ∑ i ∈ s, f i ℓ) = ∑ i ∈ s, avgL (f i) := by
  unfold avgL; rw [Finset.sum_comm, Finset.mul_sum]

/-- One step of `condE`. -/
lemma ear_traj_condE_one (F : Fn d) {t : ℕ} (w : Word d t) :
    condE F 1 t w = avgL (fun ℓ => F (t + 1) (ext w ℓ)) := rfl

/-- **One-step tower identity**: forecasting the one-step forecast over `k` moves is the
`(k+1)`-step forecast. -/
lemma ear_traj_condE_tower (F : Fn d) : ∀ (k t : ℕ) (w : Word d t),
    condE (fun t w => condE F 1 t w) k t w = condE F (k + 1) t w
  | 0, _, _ => rfl
  | k + 1, t, w => by
    show avgL (fun ℓ => condE (fun t w => condE F 1 t w) k (t + 1) (ext w ℓ)) =
      avgL (fun ℓ => condE F (k + 1) (t + 1) (ext w ℓ))
    congr 1; funext ℓ; exact ear_traj_condE_tower F k _ _

end generic

/-! ## The bare walk: failure data -/

section bare

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- The indicator of "bare-live with bare path `σ`". -/
noncomputable def ear_traj_A (σ : List V) : Fn d := fun _ w =>
  if (P.bareRun w).isSome then (if barePath P w = σ then (1 : ℝ) else 0) else 0

/-- On a bare-live word no failure has occurred. -/
lemma ear_traj_fail_none : ∀ {t : ℕ} (w : Word d t) (bs : BareState V),
    P.bareRun w = some bs → bareFail P w = none
  | 0, _, _, _ => rfl
  | t + 1, w, bs, h => by
    have h' : (P.bareRun (Fin.tail w)).bind (fun bs => P.bareStep bs (w 0)) = some bs := h
    obtain ⟨bs0, hb0, hstep⟩ := Option.bind_eq_some_iff.1 h'
    have ih := ear_traj_fail_none (Fin.tail w) bs0 hb0
    simp only [bareFail, ih, hb0, hstep]

/-- On a bare-dead word a failure has occurred. -/
lemma ear_traj_fail_some : ∀ {t : ℕ} (w : Word d t),
    P.bareRun w = none → ∃ x, bareFail P w = some x
  | 0, w, h => by
    exact absurd h (by simp [DirectedProblem.bareRun])
  | t + 1, w, h => by
    cases hf : bareFail P (Fin.tail w) with
    | some x =>
      exact ⟨x, by simp only [bareFail, hf]⟩
    | none =>
      cases hb : P.bareRun (Fin.tail w) with
      | none =>
        obtain ⟨x, hx⟩ := ear_traj_fail_some (Fin.tail w) hb
        rw [hf] at hx
        exact absurd hx (by simp)
      | some bs0 =>
        have h' : (P.bareRun (Fin.tail w)).bind (fun bs => P.bareStep bs (w 0)) = none := h
        rw [hb] at h'
        have hs : P.bareStep bs0 (w 0) = none := h'
        exact ⟨(t + 1, repIdx P bs0 (barePath P (Fin.tail w)) (w 0)),
          by simp only [bareFail, hf, hb, hs]⟩

/-- A recorded failure persists. -/
lemma ear_traj_fail_ext {t : ℕ} (w : Word d t) (ℓ : Letter d) {x : ℕ × Option ℕ}
    (h : bareFail P w = some x) : bareFail P (ext w ℓ) = some x := by
  simp only [bareFail, s1_ext_tail, h]

/-- A failed step from a bare-live word is the first failure. -/
lemma ear_traj_fail_step {t : ℕ} (w : Word d t) (ℓ : Letter d) (bs : BareState V)
    (hb : P.bareRun w = some bs) (hs : P.bareStep bs ℓ = none) :
    bareFail P (ext w ℓ) = some (t + 1, repIdx P bs (barePath P w) ℓ) := by
  simp only [bareFail, s1_ext_tail, s1_ext_zero, ear_traj_fail_none P w bs hb, hb, hs]

/-- Selecting the slot of a visited vertex fails the bare step. -/
lemma ear_traj_step_none {t : ℕ} (w : Word d t) (bs : BareState V) (hb : P.bareRun w = some bs)
    (ℓ : Letter d) (z : V) (hz : z ∈ barePath P w)
    (hs : P.slots bs.cur bs.pred (ℓ.1 ℓ.2) = some z) : P.bareStep bs ℓ = none := by
  obtain ⟨-, -, -, hvis, -, -⟩ := bare_path_mass_spec P w bs hb
  simp only [DirectedProblem.bareStep, hs]
  rw [if_neg (fun h => h.2 ((hvis z).2 hz))]

/-- The repeat index of a selected visited vertex `z` is `pivIdx σ z`. -/
lemma ear_traj_repIdx {t : ℕ} (w : Word d t) (bs : BareState V) (hb : P.bareRun w = some bs)
    (ℓ : Letter d) (z : V) (hz : z ∈ barePath P w) (hzS : z ∈ P.S)
    (hs : P.slots bs.cur bs.pred (ℓ.1 ℓ.2) = some z) :
    repIdx P bs (barePath P w) ℓ = some (pivIdx (barePath P w) z) := by
  obtain ⟨-, -, -, hvis, -, -⟩ := bare_path_mass_spec P w bs hb
  simp only [repIdx, hs]
  rw [if_pos ⟨hzS, (hvis z).2 hz⟩]
  rfl

/-- **The slot of `z` is selected with probability `1/d`.** At a bare-live word with path `σ`, a
vertex `z` adjacent to the head of `σ` and different from its second vertex occupies exactly one
slot of the current state. -/
lemma ear_traj_slot (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (bs : BareState V)
    (hb : P.bareRun w = some bs) (z : V)
    (hadj : ∀ x, (barePath P w).head? = some x → P.GS.Adj x z)
    (hpr : (barePath P w).tail.head? ≠ some z) :
    avgL (fun ℓ : Letter d => if P.slots bs.cur bs.pred (ℓ.1 ℓ.2) = some z then (1 : ℝ) else 0) =
      (d : ℝ)⁻¹ := by
  obtain ⟨-, -, hhead, -, hroot, hpred⟩ := bare_path_mass_spec P w bs hb
  have hA := hadj bs.cur hhead
  have hp : bs.pred ≠ some z := by
    rw [cnp_pred P w bs hb]
    intro h
    apply hpr
    rw [List.head?_tail, h]
  obtain ⟨k, hk⟩ := P.slot_cover bs.cur bs.pred z hA.2.2 hA.1 hp hroot (fun x h => (hpred x h).1)
  have e : (fun ℓ : Letter d => if P.slots bs.cur bs.pred (ℓ.1 ℓ.2) = some z then (1 : ℝ) else 0) =
      fun ℓ => if ℓ.1 ℓ.2 = k then 1 else 0 := by
    funext ℓ
    by_cases hℓ : ℓ.1 ℓ.2 = k
    · rw [if_pos (by rw [hℓ]; exact hk), if_pos hℓ]
    · rw [if_neg (fun h => hℓ (P.slot_inj _ _ _ _ _ h hk)), if_neg hℓ]
  rw [e, DirectedProblem.avgL_slot_ind hd k, one_div]

/-- **Disjoint selections** (pointwise form). At a bare-live word, a finite set `F` of failing
pairs with the current path has total mass `|F|/d`, which is at most the average of any
nonnegative `Q` that is `≥ 1` whenever the selected slot holds one of the vertices of `F`. -/
lemma ear_traj_pw (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (bs : BareState V)
    (hb : P.bareRun w = some bs) (F : Finset (List V × V))
    (hF : ∀ p ∈ F, barePath P w = p.1 ∧ p.2 ∈ p.1 ∧ (∀ x, p.1.head? = some x → P.GS.Adj x p.2) ∧
      p.1.tail.head? ≠ some p.2)
    (Q : Letter d → ℝ) (hQ0 : ∀ ℓ, 0 ≤ Q ℓ)
    (hQ1 : ∀ ℓ, ∀ p ∈ F, P.slots bs.cur bs.pred (ℓ.1 ℓ.2) = some p.2 → 1 ≤ Q ℓ) :
    ∑ _p ∈ F, (d : ℝ)⁻¹ ≤ avgL Q := by
  have h1 : ∀ p ∈ F, (d : ℝ)⁻¹ = avgL (fun ℓ : Letter d =>
      if P.slots bs.cur bs.pred (ℓ.1 ℓ.2) = some p.2 then (1 : ℝ) else 0) := by
    intro p hp
    obtain ⟨e1, -, h3, h4⟩ := hF p hp
    rw [← e1] at h3 h4
    exact (ear_traj_slot P hd w bs hb p.2 h3 h4).symm
  rw [Finset.sum_congr rfl h1, ← ear_traj_avgL_sum]
  refine am_avgL_mono fun ℓ => ?_
  by_cases hex : ∃ p ∈ F, P.slots bs.cur bs.pred (ℓ.1 ℓ.2) = some p.2
  · obtain ⟨p, hp, hs⟩ := hex
    rw [Finset.sum_eq_single p (fun p' hp' hne => ?_) (fun h => absurd hp h), if_pos hs]
    · exact hQ1 ℓ p hp hs
    · rw [if_neg]
      intro hs'
      apply hne
      have e2 : p'.2 = p.2 := Option.some.inj (hs'.symm.trans hs)
      exact Prod.ext ((hF p' hp').1.symm.trans (hF p hp).1) e2
  · simp only [not_exists, not_and] at hex
    rw [Finset.sum_eq_zero fun p hp => if_neg (hex p hp)]
    exact hQ0 ℓ

/-- **The integrand bound.** For a finite set `R'` of failing pairs and a functional `K` that is
nonnegative on bare-dead words and, on bare-live words, is the average of a nonnegative `Q` that is
`≥ 1` whenever the selected slot holds a vertex of a pair with the current path, the masses
`d^{-1}·[path = σ]` of the pairs add up to at most `K`. -/
lemma ear_traj_int (hd : 2 ≤ d) (K : Fn d) (R' : Finset (List V × V))
    (hR' : ∀ p ∈ R', p.2 ∈ p.1 ∧ (∀ x, p.1.head? = some x → P.GS.Adj x p.2) ∧
      p.1.tail.head? ≠ some p.2)
    (hK0 : ∀ (t : ℕ) (w : Word d t), P.bareRun w = none → 0 ≤ K t w)
    (hK1 : ∀ (t : ℕ) (w : Word d t) (bs : BareState V), P.bareRun w = some bs →
      ∃ Q : Letter d → ℝ, (∀ ℓ, 0 ≤ Q ℓ) ∧
        (∀ ℓ, ∀ p ∈ R', barePath P w = p.1 → P.slots bs.cur bs.pred (ℓ.1 ℓ.2) = some p.2 →
          1 ≤ Q ℓ) ∧ K t w = avgL Q) :
    ∀ (t : ℕ) (w : Word d t), ∑ p ∈ R', (d : ℝ)⁻¹ * ear_traj_A P p.1 t w ≤ K t w := by
  intro t w
  cases hb : P.bareRun w with
  | none =>
    have : ∀ p ∈ R', (d : ℝ)⁻¹ * ear_traj_A P p.1 t w = 0 := fun p _ => by
      simp [ear_traj_A, hb]
    rw [Finset.sum_eq_zero this]
    exact hK0 t w hb
  | some bs =>
    obtain ⟨Q, hQ0, hQ1, hK⟩ := hK1 t w bs hb
    rw [hK]
    have e : ∑ p ∈ R', (d : ℝ)⁻¹ * ear_traj_A P p.1 t w =
        ∑ _p ∈ R'.filter (fun p => barePath P w = p.1), (d : ℝ)⁻¹ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [ear_traj_A, hb, Option.isSome_some, if_true, mul_ite, mul_one, mul_zero]
    rw [e]
    refine ear_traj_pw P hd w bs hb _ (fun p hp => ?_) Q hQ0 (fun ℓ p hp hs => ?_)
    · obtain ⟨hpR, hpw⟩ := Finset.mem_filter.1 hp
      exact ⟨hpw, hR' p hpR⟩
    · obtain ⟨hpR, hpw⟩ := Finset.mem_filter.1 hp
      exact hQ1 ℓ p hpR hpw hs

end bare

/-! ## One length at a time -/

/-- **Failing extensions of one length.** From a bare-live history `u` at time `j`, the masses
`d^{-(m+1)}` of a finite set of failing pairs whose lists have length `j + m + 1` add up to at most
the `m`-step forecast of any `K` as in `ear_traj_int`. Uses [ROUTE-MASS]. -/
lemma ear_traj_m {d : ℕ} (hd : 2 ≤ d) (H_cond_path_mass : RouteMassStmt d) {V : Type}
    [Fintype V] [DecidableEq V] (P : DirectedProblem V d) {j : ℕ} (u : Word d j)
    (hu : (P.bareRun u).isSome = true) (m : ℕ) (R' : Finset (List V × V))
    (hR' : ∀ p ∈ R', p.1 ∈ liveSet P.GS P.root ∧ barePath P u <:+ p.1 ∧
      p.1.length = j + m + 1 ∧ p.2 ∈ p.1 ∧ (∀ x, p.1.head? = some x → P.GS.Adj x p.2) ∧
      p.1.tail.head? ≠ some p.2)
    (K : Fn d)
    (hK0 : ∀ (t : ℕ) (w : Word d t), P.bareRun w = none → 0 ≤ K t w)
    (hK1 : ∀ (t : ℕ) (w : Word d t) (bs : BareState V), P.bareRun w = some bs →
      ∃ Q : Letter d → ℝ, (∀ ℓ, 0 ≤ Q ℓ) ∧
        (∀ ℓ, ∀ p ∈ R', barePath P w = p.1 → P.slots bs.cur bs.pred (ℓ.1 ℓ.2) = some p.2 →
          1 ≤ Q ℓ) ∧ K t w = avgL Q) :
    ∑ _p ∈ R', ((d : ℝ)⁻¹) ^ (m + 1) ≤ condE K m j u := by
  have e1 : ∀ p ∈ R', ((d : ℝ)⁻¹) ^ (m + 1) =
      condE (fun t w => (d : ℝ)⁻¹ * ear_traj_A P p.1 t w) m j u := by
    intro p hp
    obtain ⟨hl, hs, hlen, -⟩ := hR' p hp
    rw [s1_condE_smul]
    have h' : condE (ear_traj_A P p.1) m j u =
        ∑ σ ∈ (liveSet P.GS P.root).filter
          (fun σ => σ.length = j + m + 1 ∧ barePath P u <:+ σ),
        ((d : ℝ)⁻¹) ^ m * (if σ = p.1 then (1 : ℝ) else 0) :=
      H_cond_path_mass P (fun σ => if σ = p.1 then (1 : ℝ) else 0) m u hu
    rw [h']
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
    rw [if_pos (Finset.mem_filter.2 ⟨hl, hlen, hs⟩), pow_succ]
    ring
  rw [Finset.sum_congr rfl e1, ← s1_condE_sum]
  refine s1_condE_mono_at m j u (fun t' _ w' => ?_)
  exact ear_traj_int P hd K R' (fun p hp => (hR' p hp).2.2.2) hK0 hK1 t' w'

/-! ## The node -/

/-- **[EAR-TRAJ] Failing trajectories and their forecasts** (forest.md §1: "on each realized path
each event can occur for at most one `j`, so both norms are at most one"; §2.1: "Given `j`, the ear
specifies one attempted trajectory of mass `d^{-N}`, first failing on the terminal pivot. It is
disjoint from other such events up to bounded multiplicity"). Frozen binders and conclusion of
`SCForestNodes.ear_traj` (v2), with the `may_assume` hypothesis [ROUTE-MASS]. -/
theorem ear_traj {d : ℕ} (hd : 2 ≤ d) (H_cond_path_mass : RouteMassStmt d) : EarTrajStmt d := by
  intro V _ _ P j u hu R hR
  obtain ⟨bsu, hbsu⟩ := Option.isSome_iff_exists.1 hu
  have hlen_u : (barePath P u).length = j + 1 := (bare_path_mass_spec P u bsu hbsu).2.1
  have hlenR : ∀ p ∈ R, j + 1 ≤ p.1.length := fun p hp => hlen_u ▸ (hR p hp).2.1.length_le
  refine ⟨fun m => ?_, fun a n => ?_⟩
  · /- (i) first failure at lag `m + 1` -/
    have key := ear_traj_m hd H_cond_path_mass P u hu m
      (R.filter (fun σz => σz.1.length = j + m + 1))
      (fun p hp => by
        obtain ⟨hpR, hlen⟩ := Finset.mem_filter.1 hp
        obtain ⟨h1, h2, h3, h4, h5⟩ := hR p hpR
        exact ⟨h1, h2, hlen, h3, h4, h5⟩)
      (fun t w => P.bareInd t w - condE P.bareInd 1 t w)
      (fun t w hb => by
        have h1 : P.bareInd t w = 0 := by
          simp [DirectedProblem.bareInd, DirectedProblem.bareLiveP, hb]
        have h2 : condE P.bareInd 1 t w = 0 := by
          rw [ear_traj_condE_one]
          have : ∀ ℓ, P.bareInd (t + 1) (ext w ℓ) = 0 := fun ℓ => by
            simp [DirectedProblem.bareInd, DirectedProblem.bareLiveP, P.bareRun_ext, hb]
          simp only [this]
          exact s1_avgL_zero
        show 0 ≤ P.bareInd t w - condE P.bareInd 1 t w
        rw [h1, h2]; norm_num)
      (fun t w bs hb => by
        refine ⟨fun ℓ => 1 - P.bareInd (t + 1) (ext w ℓ), fun ℓ => ?_, fun ℓ p hp hpw hs => ?_, ?_⟩
        · simp only [DirectedProblem.bareInd]
          split_ifs <;> norm_num
        · have hz : p.2 ∈ barePath P w := hpw ▸ (hR p (Finset.mem_filter.1 hp).1).2.2.1
          have hst := ear_traj_step_none P w bs hb ℓ p.2 hz hs
          have hdead : P.bareRun (ext w ℓ) = none := by
            rw [P.bareRun_ext, hb]; exact hst
          simp [DirectedProblem.bareInd, DirectedProblem.bareLiveP, hdead]
        · show P.bareInd t w - condE P.bareInd 1 t w = _
          rw [ear_traj_condE_one, am_avgL_sub, am_avgL_const hd]
          simp [DirectedProblem.bareInd, DirectedProblem.bareLiveP, hb])
    rw [ear_traj_condE_sub, ear_traj_condE_tower] at key
    exact key
  · /- (ii) repeat index `j + a`, final horizon `n` -/
    by_cases hjn : j < n
    · have hf : fcast n (lagIInd P a) j u = condE (lagIInd P a j) (n - j) j u := by
        simp only [fcast, if_pos hjn]
      rw [hf]
      set S := R.filter (fun σz => pivIdx σz.1 σz.2 = j + a ∧ σz.1.length ≤ n) with hS
      have hmaps : ∀ p ∈ S, (fun p : List V × V => p.1.length - 1 - j) p ∈ range (n - j) := by
        intro p hp
        obtain ⟨hpR, -, hpn⟩ := Finset.mem_filter.1 hp
        have := hlenR p hpR
        simp only [Finset.mem_range]
        omega
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      -- the indicator of `{I = j + a}` and its one-step increments
      set L : Fn d := lagIInd P a j with hL
      have hL0 : ∀ (t : ℕ) (w : Word d t) (bs : BareState V), P.bareRun w = some bs →
          L t w = 0 := by
        intro t w bs hb
        simp only [hL, lagIInd, ear_traj_fail_none P w bs hb]
      have hm : ∀ m ∈ range (n - j),
          ∑ p ∈ S.filter (fun p => p.1.length - 1 - j = m), ((d : ℝ)⁻¹) ^ (p.1.length - j) ≤
            condE (fun t w => condE L 1 t w - L t w) m j u := by
        intro m _
        have hfib : ∀ p ∈ S.filter (fun p => p.1.length - 1 - j = m),
            p ∈ R ∧ pivIdx p.1 p.2 = j + a ∧ p.1.length = j + m + 1 := by
          intro p hp
          obtain ⟨hpS, hpm⟩ := Finset.mem_filter.1 hp
          obtain ⟨hpR, hpiv, -⟩ := Finset.mem_filter.1 hpS
          have := hlenR p hpR
          exact ⟨hpR, hpiv, by omega⟩
        rw [Finset.sum_congr rfl (fun p hp => by
          rw [show p.1.length - j = m + 1 by have := (hfib p hp).2.2; omega])]
        refine ear_traj_m hd H_cond_path_mass P u hu m _ (fun p hp => ?_) _ (fun t w hb => ?_)
          (fun t w bs hb => ?_)
        · obtain ⟨hpR, -, hlen⟩ := hfib p hp
          obtain ⟨h1, h2, h3, h4, h5⟩ := hR p hpR
          exact ⟨h1, h2, hlen, h3, h4, h5⟩
        · obtain ⟨x, hx⟩ := ear_traj_fail_some P w hb
          have hc : ∀ ℓ, L (t + 1) (ext w ℓ) = L t w := fun ℓ => by
            simp only [hL, lagIInd, ear_traj_fail_ext P w ℓ hx, hx]
          show 0 ≤ condE L 1 t w - L t w
          rw [ear_traj_condE_one]
          simp only [hc, am_avgL_const hd, sub_self, le_refl]
        · refine ⟨fun ℓ => L (t + 1) (ext w ℓ), fun ℓ => ?_, fun ℓ p hp hpw hs => ?_, ?_⟩
          · simp only [hL, lagIInd]
            split
            · split_ifs <;> norm_num
            · exact le_rfl
          · obtain ⟨hpR, hpiv, -⟩ := hfib p hp
            obtain ⟨-, -, hzσ, hadj, -⟩ := hR p hpR
            have hz : p.2 ∈ barePath P w := hpw ▸ hzσ
            obtain ⟨-, -, hhead, -, -, -⟩ := bare_path_mass_spec P w bs hb
            have hzS : p.2 ∈ P.S := (hadj bs.cur (hpw ▸ hhead)).2.2
            have hst := ear_traj_step_none P w bs hb ℓ p.2 hz hs
            have hfail := ear_traj_fail_step P w ℓ bs hb hst
            rw [ear_traj_repIdx P w bs hb ℓ p.2 hz hzS hs, hpw, hpiv] at hfail
            simp only [hL, lagIInd, hfail, if_true, le_refl]
          · show condE L 1 t w - L t w = _
            rw [ear_traj_condE_one, hL0 t w bs hb, sub_zero]
      calc _ ≤ ∑ m ∈ range (n - j), condE (fun t w => condE L 1 t w - L t w) m j u :=
            Finset.sum_le_sum hm
        _ = ∑ m ∈ range (n - j), (condE L (m + 1) j u - condE L m j u) := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [ear_traj_condE_sub, ear_traj_condE_tower]
        _ = condE L (n - j) j u - condE L 0 j u :=
            Finset.sum_range_sub (fun k => condE L k j u) (n - j)
        _ = condE L (n - j) j u := by
            rw [show condE L 0 j u = L j u from rfl, hL0 j u bsu hbsu, sub_zero]
    · have hemp : R.filter (fun σz => pivIdx σz.1 σz.2 = j + a ∧ σz.1.length ≤ n) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun p hp h => ?_
        have := hlenR p hp
        omega
      rw [hemp, Finset.sum_empty]
      simp only [fcast, if_neg hjn, le_refl]

end N

/-- The node theorem under the name of the prover task (same type as `N.ear_traj`; alias outside
`N`, like `condE_path_proof` and `ext_full_proof`). -/
theorem ear_traj_proof {d : ℕ} (hd : 2 ≤ d) (H_cond_path_mass : RouteMassStmt d) :
    EarTrajStmt d :=
  N.ear_traj hd H_cond_path_mass

end SCForest
end CritFPTAS
