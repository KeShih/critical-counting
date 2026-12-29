import CritFPTAS.SCArmsDefsPlan

/-!
# SC-ARMS sub-node [FAIL-WIN] `fail_win`: proof (`N.fail_win_proof`, the frozen type `FailWinStmt d`)

arms.md:44 "Thus the resulting costs are bounded by the masses of first returns to the pivot path and
of first failures on fresh walks of length at most `a+R+4` from path vertices"; forest.md §1 "The
analogous sum for `j<T≤j+h` has norm at most `h`". Frozen statement: `FailWinStmt`
(`SCArmsDefsPlan.lean:336`, sha256 `805de1f548c528563601b50dfcefbfb7fa00340f3f1ee38b9d4ba15f554049f8`);
template theorem `fail_win` (`SCArmsSubNodes.lean:71`, sha256
`7465764b6183af37d13515022f0125483609196f3df26e1276347995f8f2c1e8`); plan signature
(`scratch/scarms/plan/PlanSigs.lean`) with the upstream interface binder
`(H_route_mass : SCForest.RouteMassStmt d)` (§4c; `RouteMassStmt` is the Prop form of the frozen
SC-FOREST node [ROUTE-MASS] `cond_path_mass`, `SCForestDefsNodes.lean` v2, sha256
`25dc9a0935cc424c685473555bb4c3f8cc66f87c4d1e524ba88145821e7d69b8`). No `may_assume`.

## Proof

Fix a bare-live history `u` at time `j`, a window `r` and a finite set `R` of failing extensions
`(σ, s)`: `σ` a live list of `G[S]` from the root extending `barePath P u`, `|σ| ≤ j + r`, and `s`
a failing slot at the head of `σ` (`FailSlot`). Then `j + 1 ≤ |σ| ≤ j + r`.

1. **One lag** (`fail_win_m`). For the pairs with `|σ| = j + m + 1`: [ROUTE-MASS] with `Φ` the
   indicator of `σ` gives the conditional mass `d^{-m}` of "bare-live with bare path `σ` after `m`
   moves". At such a word the state is `(visited = σ, cur = head σ, pred = σ.tail.head?)`
   (`SCGreen.bare_path_mass_spec`, `fail_win_pred`), so a letter selecting the failing slot `s`
   fails the bare step (`fail_win_step_none`: an empty slot, a vertex outside `S`, or a visited
   vertex; `DirectedProblem.bdc_step`), and it is selected with probability `1/d`
   (`DirectedProblem.avgL_slot_ind`). Distinct slots with the same `σ` are disjoint selections, so
   pointwise the masses `d^{-1}·[path = σ]` add up to at most the one-step failure indicator
   `bareInd − condE bareInd 1` (`fail_win_int`), whose `m`-step forecast is
   `S_m − S_{m+1} = bareLagT P m j u` (`condE` linearity and the one-step tower identity).
2. **The window** (as the private `window_sum` of `SCForestN_short_charged.lean`). Group `R` by lag
   `m = |σ| − j − 1 ∈ [0, r)` (`Finset.sum_fiberwise_of_maps_to`) and telescope:
   `Σ_{m<r} (S_m − S_{m+1}) = S_0 − S_r = 1 − S_r = bareWindow P r j u` (`Finset.sum_range_sub'`,
   `S_0 = bareInd j u = 1` on the bare-live `u`).

## Reused (exact names)

Root: `SCGreen.bare_path_mass_spec` (sngreenN_bare_path_mass), `DirectedProblem.bdc_step`
(ScaleDampCycle), `DirectedProblem.avgL_slot_ind`, `DirectedProblem.bareRun_ext`,
`DirectedProblem.bareInd`, `DirectedProblem.bareSurv`, `DirectedProblem.bareLiveP`,
`SCGreen.bareLagT`, `SCGreen.bareWindow`, `s1_condE_smul`, `s1_condE_sum`, `s1_condE_mono_at`,
`s1_avgL_zero`, `DeletionTree.am_avgL_sub`, `DeletionTree.am_avgL_const`,
`DeletionTree.am_avgL_mono`; Mathlib `Finset.sum_fiberwise_of_maps_to`, `Finset.sum_range_sub'`,
`Finset.sum_eq_single_of_mem`, `List.IsSuffix.length_le`.
Copied (upstream proof modules are not imported, §4c), with a `fail_win_` prefix:
`fail_win_condE_sub`, `fail_win_avgL_sum`, `fail_win_condE_one`, `fail_win_condE_tower`,
`fail_win_A` (from `SCForest.N.ear_traj_condE_sub`, `ear_traj_avgL_sum`, `ear_traj_condE_one`,
`ear_traj_condE_tower`, `ear_traj_A`, `SCForestN_ear_traj.lean`), `fail_win_pred` (from
`SCForest.cnp_pred`, `SCForestN_condE_path.lean`, restated with `tail.head?`), and the window
telescoping of `SCForestN_short_charged.lean` (`window_sum`, private). `fail_win_int` /
`fail_win_m` adapt `ear_traj_int` / `ear_traj_m` from failing vertices to failing slots.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace CritFPTAS
namespace SCArms
namespace N

open Finset Walks SimpleGraph SCGreen DeletionTree

/-! ## Generic facts about `condE` (copied from `SCForestN_ear_traj.lean`) -/

section fail_win_generic

variable {d : ℕ}

/-- `condE` of a difference (copy of `SCForest.N.ear_traj_condE_sub`). -/
lemma fail_win_condE_sub (F G : Fn d) : ∀ (k t : ℕ) (w : Word d t),
    condE (fun t w => F t w - G t w) k t w = condE F k t w - condE G k t w
  | 0, _, _ => rfl
  | k + 1, t, w => by
    simp only [condE]
    rw [← am_avgL_sub]
    congr 1; funext ℓ; exact fail_win_condE_sub F G k _ _

/-- `avgL` of a finite sum (copy of `SCForest.N.ear_traj_avgL_sum`). -/
lemma fail_win_avgL_sum {ι : Type*} (s : Finset ι) (f : ι → Letter d → ℝ) :
    avgL (fun ℓ => ∑ i ∈ s, f i ℓ) = ∑ i ∈ s, avgL (f i) := by
  unfold avgL; rw [Finset.sum_comm, Finset.mul_sum]

/-- One step of `condE`. -/
lemma fail_win_condE_one (F : Fn d) {t : ℕ} (w : Word d t) :
    condE F 1 t w = avgL (fun ℓ => F (t + 1) (ext w ℓ)) := rfl

/-- **One-step tower identity** (copy of `SCForest.N.ear_traj_condE_tower`). -/
lemma fail_win_condE_tower (F : Fn d) : ∀ (k t : ℕ) (w : Word d t),
    condE (fun t w => condE F 1 t w) k t w = condE F (k + 1) t w
  | 0, _, _ => rfl
  | k + 1, t, w => by
    show avgL (fun ℓ => condE (fun t w => condE F 1 t w) k (t + 1) (ext w ℓ)) =
      avgL (fun ℓ => condE F (k + 1) (t + 1) (ext w ℓ))
    congr 1; funext ℓ; exact fail_win_condE_tower F k _ _

end fail_win_generic

/-! ## The bare walk at a failing slot -/

section fail_win_bare

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- The indicator of "bare-live with bare path `σ`" (copy of `SCForest.N.ear_traj_A`). -/
noncomputable def fail_win_A (σ : List V) : Fn d := fun _ w =>
  if (P.bareRun w).isSome then (if barePath P w = σ then (1 : ℝ) else 0) else 0

/-- On a bare-live word the arrival vertex is the second vertex of the bare path (adapted from
`SCForest.cnp_pred`, stated with `tail.head?` as in `FailSlot`). -/
lemma fail_win_pred : ∀ {t : ℕ} (w : Word d t) (bs : BareState V), P.bareRun w = some bs →
    bs.pred = (barePath P w).tail.head?
  | 0, w, bs, h => by
    have h' : (some ⟨{P.root}, P.root, none⟩ : Option (BareState V)) = some bs := h
    cases (Option.some.inj h')
    rfl
  | t + 1, w, bs, h => by
    have h' : (P.bareRun (Fin.tail w)).bind (fun bs => P.bareStep bs (w 0)) = some bs := h
    obtain ⟨bs0, hb0, hstep⟩ := Option.bind_eq_some_iff.1 h'
    obtain ⟨u, -, -, -, rfl⟩ := P.bdc_step hstep
    have hp : barePath P w = u :: barePath P (Fin.tail w) := by simp only [barePath, h]
    obtain ⟨-, -, hhead, -⟩ := bare_path_mass_spec P (Fin.tail w) bs0 hb0
    rw [hp, List.tail_cons, hhead]

/-- **A failing slot fails the bare step.** At a bare-live word with bare path `σ`, a letter that
selects a failing slot `s` of `σ` (empty, outside `S`, or a vertex of `σ`) is a failed bare move
(`DirectedProblem.bareStep`). -/
lemma fail_win_step_none {t : ℕ} (w : Word d t) (bs : BareState V) (hb : P.bareRun w = some bs)
    (s : Fin d) (hs : FailSlot P (barePath P w) s) (ℓ : Letter d) (hℓ : ℓ.1 ℓ.2 = s) :
    P.bareStep bs ℓ = none := by
  obtain ⟨-, -, hhead, hvis, -, -⟩ := bare_path_mass_spec P w bs hb
  cases hst : P.bareStep bs ℓ with
  | none => rfl
  | some bs' =>
    exfalso
    obtain ⟨y, hy, hyS, hyv, -⟩ := P.bdc_step hst
    rw [hℓ, fail_win_pred P w bs hb] at hy
    rcases hs bs.cur hhead y hy with h | h
    · exact h hyS
    · exact hyv ((hvis y).2 h)

/-- **The integrand bound.** For a finite set `R'` of pairs `(σ, s)` with `s` a failing slot of
`σ`, the masses `d^{-1}·[bare-live with path σ]` add up, at every word, to at most the one-step
failure indicator `bareInd − condE bareInd 1`: on a bare-live word with path `σ` each slot `s` is
selected with probability `1/d`, distinct slots are disjoint selections, and each selection fails
the bare step. -/
lemma fail_win_int (hd : 2 ≤ d) (R' : Finset (List V × Fin d))
    (hR' : ∀ p ∈ R', FailSlot P p.1 p.2) (t : ℕ) (w : Word d t) :
    ∑ p ∈ R', (d : ℝ)⁻¹ * fail_win_A P p.1 t w ≤ P.bareInd t w - condE P.bareInd 1 t w := by
  cases hb : P.bareRun w with
  | none =>
    have h1 : ∀ p ∈ R', (d : ℝ)⁻¹ * fail_win_A P p.1 t w = 0 := fun p _ => by
      simp [fail_win_A, hb]
    have h2 : P.bareInd t w = 0 := by
      simp [DirectedProblem.bareInd, DirectedProblem.bareLiveP, hb]
    have h3 : condE P.bareInd 1 t w = 0 := by
      rw [fail_win_condE_one]
      have : ∀ ℓ, P.bareInd (t + 1) (ext w ℓ) = 0 := fun ℓ => by
        simp [DirectedProblem.bareInd, DirectedProblem.bareLiveP, P.bareRun_ext, hb]
      simp only [this]
      exact s1_avgL_zero
    rw [Finset.sum_eq_zero h1, h2, h3]
    norm_num
  | some bs =>
    have hI : P.bareInd t w = 1 := by
      simp [DirectedProblem.bareInd, DirectedProblem.bareLiveP, hb]
    have e1 : ∑ p ∈ R', (d : ℝ)⁻¹ * fail_win_A P p.1 t w =
        ∑ p ∈ R'.filter (fun p => barePath P w = p.1),
          avgL (fun ℓ : Letter d => if ℓ.1 ℓ.2 = p.2 then (1 : ℝ) else 0) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [DirectedProblem.avgL_slot_ind hd p.2, one_div]
      simp only [fail_win_A, hb, Option.isSome_some, if_true, mul_ite, mul_one, mul_zero]
    have e2 : P.bareInd t w - condE P.bareInd 1 t w =
        avgL (fun ℓ : Letter d => 1 - P.bareInd (t + 1) (ext w ℓ)) := by
      rw [fail_win_condE_one, am_avgL_sub, am_avgL_const hd, hI]
    rw [e1, e2, ← fail_win_avgL_sum]
    refine am_avgL_mono fun ℓ => ?_
    have hle : P.bareInd (t + 1) (ext w ℓ) ≤ 1 := by
      unfold DirectedProblem.bareInd; split_ifs <;> norm_num
    by_cases hex : ∃ p ∈ R'.filter (fun p => barePath P w = p.1), ℓ.1 ℓ.2 = p.2
    · obtain ⟨p, hp, hs⟩ := hex
      have hpF := Finset.mem_filter.1 hp
      have hfs : FailSlot P (barePath P w) p.2 := by rw [hpF.2]; exact hR' p hpF.1
      have hst : P.bareStep bs ℓ = none := fail_win_step_none P w bs hb p.2 hfs ℓ hs
      have hdead : P.bareInd (t + 1) (ext w ℓ) = 0 := by
        simp [DirectedProblem.bareInd, DirectedProblem.bareLiveP, P.bareRun_ext, hb, hst]
      have hsum : ∑ p' ∈ R'.filter (fun p => barePath P w = p.1),
          (if ℓ.1 ℓ.2 = p'.2 then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single_of_mem p hp (fun p' hp' hne => ?_), if_pos hs]
        rw [if_neg]
        intro hs'
        apply hne
        have hp'F := Finset.mem_filter.1 hp'
        exact Prod.ext (hp'F.2.symm.trans hpF.2) (hs'.symm.trans hs)
      rw [hsum, hdead]
      norm_num
    · simp only [not_exists, not_and] at hex
      rw [Finset.sum_eq_zero fun p hp => if_neg (hex p hp)]
      linarith

end fail_win_bare

/-! ## One lag at a time -/

/-- **Failing extensions of one length.** From a bare-live history `u` at time `j`, the masses
`d^{-(m+1)}` of a finite set of pairs `(σ, s)` (live `σ` extending `barePath P u`, `|σ| = j+m+1`,
`s` a failing slot of `σ`) add up to at most the first-failure forecast
`Pr(T = j+m+1 | 𝓕_j) = bareLagT P m j u`. Uses [ROUTE-MASS]. -/
lemma fail_win_m {d : ℕ} (hd : 2 ≤ d) (H_route_mass : SCForest.RouteMassStmt d) {V : Type}
    [Fintype V] [DecidableEq V] (P : DirectedProblem V d) {j : ℕ} (u : Word d j)
    (hu : (P.bareRun u).isSome = true) (m : ℕ) (R' : Finset (List V × Fin d))
    (hR' : ∀ p ∈ R', p.1 ∈ liveSet P.GS P.root ∧ barePath P u <:+ p.1 ∧
      p.1.length = j + m + 1 ∧ FailSlot P p.1 p.2) :
    ∑ _p ∈ R', ((d : ℝ)⁻¹) ^ (m + 1) ≤ bareLagT P m j u := by
  have e1 : ∀ p ∈ R', ((d : ℝ)⁻¹) ^ (m + 1) =
      condE (fun t w => (d : ℝ)⁻¹ * fail_win_A P p.1 t w) m j u := by
    intro p hp
    obtain ⟨hl, hs, hlen, -⟩ := hR' p hp
    rw [s1_condE_smul]
    have h' : condE (fail_win_A P p.1) m j u =
        ∑ σ ∈ (liveSet P.GS P.root).filter
          (fun σ => σ.length = j + m + 1 ∧ barePath P u <:+ σ),
        ((d : ℝ)⁻¹) ^ m * (if σ = p.1 then (1 : ℝ) else 0) :=
      H_route_mass P (fun σ => if σ = p.1 then (1 : ℝ) else 0) m u hu
    rw [h']
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
    rw [if_pos (Finset.mem_filter.2 ⟨hl, hlen, hs⟩), pow_succ]
    ring
  rw [Finset.sum_congr rfl e1, ← s1_condE_sum]
  have key : condE (fun t w => ∑ p ∈ R', (d : ℝ)⁻¹ * fail_win_A P p.1 t w) m j u ≤
      condE (fun t w => P.bareInd t w - condE P.bareInd 1 t w) m j u :=
    s1_condE_mono_at m j u (fun t' _ w' =>
      fail_win_int P hd R' (fun p hp => (hR' p hp).2.2.2) t' w')
  rw [fail_win_condE_sub, fail_win_condE_tower] at key
  exact key

/-! ## The node -/

/-- **[FAIL-WIN] proved** (the frozen type `FailWinStmt d`; arms.md:44 "the masses … of first
failures on fresh walks of length at most `a+R+4` from path vertices"; forest.md §1 "The analogous
sum for `j<T≤j+h` has norm at most `h`"), with the upstream interface binder [ROUTE-MASS]. -/
theorem fail_win_proof {d : ℕ} (hd : 2 ≤ d) (H_route_mass : SCForest.RouteMassStmt d) :
    FailWinStmt d := by
  intro V _ _ P j u hu r R hR
  obtain ⟨bsu, hbsu⟩ := Option.isSome_iff_exists.1 hu
  have hlen_u : (barePath P u).length = j + 1 := (bare_path_mass_spec P u bsu hbsu).2.1
  have hlen : ∀ p ∈ R, j + 1 ≤ p.1.length ∧ p.1.length ≤ j + r := fun p hp =>
    ⟨hlen_u ▸ (hR p hp).2.1.length_le, (hR p hp).2.2.1⟩
  rw [← Finset.sum_fiberwise_of_maps_to (s := R) (t := range r)
    (g := fun p => p.1.length - j - 1)
    (fun p hp => by have := hlen p hp; simp only [Finset.mem_range]; omega)]
  have hsurv0 : P.bareSurv 0 j u = 1 := by
    show P.bareInd j u = 1
    unfold DirectedProblem.bareInd
    rw [if_pos (show P.bareLiveP j u from hu)]
  have htel : ∑ m ∈ range r, bareLagT P m j u = bareWindow P r j u := by
    unfold bareLagT bareWindow
    rw [Finset.sum_range_sub' (fun m => P.bareSurv m j u) r, hsurv0]
  rw [← htel]
  refine Finset.sum_le_sum fun m _ => ?_
  have hfil : R.filter (fun p => p.1.length - j - 1 = m) =
      R.filter (fun p => p.1.length = j + m + 1) :=
    Finset.filter_congr fun p hp => by have := hlen p hp; omega
  rw [hfil]
  calc ∑ p ∈ R.filter (fun p => p.1.length = j + m + 1), ((d : ℝ)⁻¹) ^ (p.1.length - j)
      = ∑ _p ∈ R.filter (fun p => p.1.length = j + m + 1), ((d : ℝ)⁻¹) ^ (m + 1) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have := (Finset.mem_filter.1 hp).2
        rw [show p.1.length - j = m + 1 by omega]
    _ ≤ bareLagT P m j u := by
        refine fail_win_m hd H_route_mass P u hu m _ (fun p hp => ?_)
        obtain ⟨hpR, hpm⟩ := Finset.mem_filter.1 hp
        obtain ⟨h1, h2, -, h4⟩ := hR p hpR
        exact ⟨h1, h2, hpm, h4⟩

/-- **[FAIL-WIN] `fail_win`** (arms.md:44; forest.md §1): the plan signature (`PlanSigs.lean`),
with the upstream interface binder `(H_route_mass : SCForest.RouteMassStmt d)`. -/
theorem fail_win {d : ℕ} (hd : 2 ≤ d) (H_route_mass : SCForest.RouteMassStmt d) :
    FailWinStmt d := fail_win_proof hd H_route_mass

end N
end SCArms
end CritFPTAS
