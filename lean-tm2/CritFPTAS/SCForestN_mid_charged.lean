import CritFPTAS.SCForestDefsNodes
import CritFPTAS.SCForestN_rev_charge
import CritFPTAS.SCPos0
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# SC-FOREST node [F-MID] `mid_charged` (obligation `scforest`, round 1)

Frozen statement: `lean/CritFPTAS/SCForestNodes.lean:208`, theorem `mid_charged` (v2).
Plan signature (`PlanSigs.lean`): `N.mid_charged (hd) (C₂) (hC₂) (H_cond_path_mass : RouteMassStmt d)
(H_ear_traj : EarTrajStmt d) (H_pref_max : PrefMaxStmt d)`.

Source: forest.md §2.2 ("Transfer to the middle pivot"), (F3)–(F5), the uncapping step and the cycle
charge. Design log: `formalization/reports/SCFOREST-design.md` §12.y ([F-MID] handoff).

## Private definitions (frozen in this file, round 1)

All on a graph `G` (in use `G = G[S] = P.GS`), the scale `h`, the natural test constant `K`
(in use `K = ⌈C₂⌉₊ + 1`):
* `midIvl G J`: `J` is a simple interval (nonempty, duplicate-free, consecutive vertices adjacent).
  Intervals are written **chronologically**, `J = [j_0, …, j_ℓ]`, `ℓ = |J| - 1`.
* `midCompl G J κ`: `κ` is a simple completion of `J` from `j_ℓ` to `j_0` forming a simple cycle
  (`κ = [κ_0 = j_ℓ, …, κ_N = j_0]`, `N = |κ| - 1 ≥ 2`, interior off `J`).
* `midTestF G K h J κ`: the test (F3)+(F4) **with both inequalities of (F4)** at the midpoint
  `b = κ_{⌊N/2⌋}` (rounding in one fixed direction): `ℓ ≤ 100 N`, `dist_G(b, J) ≥ N/2 − 3`
  (as `N ≤ 2·|q| + 6` for every walk `q` from `b` to `J`), and a vertex `v = j_p` of `J` at a
  position of (F3) from either end (`midPos`; this symmetric form covers both orientations of
  `MidTest`) with `dist_G(b, v) ≤ N/2 + K h` (as `2|q| ≤ N + 2Kh`).
* `midCap d ℓ = M_ℓ = d^{-⌊ℓ/200⌋}` (the cap of forest.md with `C_d = 1`, natural exponent).
* `midF G d K h J = F_ℓ(J) = min(M_ℓ, Σ_{passing completions} d^{-N})` on simple intervals, `0`
  otherwise.
* `midUraw`, `midU = U_ℓ`: for an interval `I` of length `a = ⌊ℓ/2⌋` ending at the center, the sum
  of `d^{-b'} F_ℓ(I ++ κ)` over continuations `κ` of length `b' = ℓ − a`; `midU` is capped at `M_ℓ`.
* `midPl G d K h ℓ v = Σ_{|I| = a+1, I ends at v} d^{-a} midUraw(I)` `= Σ_{J centered at v} d^{-ℓ} F_ℓ(J)`,
  and `midP = Σ_{ℓ ≥ 1} midPl` (the right side of (F5) at one center).
* `ivl l i ℓ = P[i, i+ℓ]` (chronological interval of the newest-first prefix path `l`), and
  `midLHS = Σ_{ℓ ≥ 1, i} F_ℓ(P[i, i+ℓ])` (the left side of (F5)).

## Proof architecture (all proved; standard axioms)

1. **MID-EAR** (`mid_ear : MidEarStmt d`, deterministic): `midW ≤ C_A · midLHS`. The ear of a
   middle-pivot chord (`ear`: owner pivot, tree arm, chord, tree arm, owner pivot) is a simple
   completion of the pivot interval of its owners and passes the test (`ear_passes`; the first
   inequality of (F4) from `depth_exit`, i.e. `dist_G(x, P_t) = r(x) + 1`; the scale is saturated
   at `n` by `short_walk`). Per owner pair, the contribution is at most `3d⁴·Σ d^{-N}` (fibers of
   `e ↦ ear` have size `≤ 3`) and at most `C M_ℓ` (`cap_count`: paths from the first pivot,
   Kraft at fixed length).
2. **(F5)** (`mid_of_parts`, probabilistic): forward comparison at the center
   (`mc_fwd_core` + `residue_class_ineq`), reversed comparison for every reversed problem
   (`mc_rev_core` + `residue_class_ineq`, transferred by `rev_charge_proof`), log-sum-exp maxima over
   `ℓ < n`, `h ≤ n` (`lse`), maxima over prefixes ([PREF-MAX]); the deterministic bookkeeping is
   `mc_lhs_bound`.
3. **MID-UNCAP** (`mid_uncap : MidUncapStmt d`, deterministic, every graph): a centered pair
   `(J, κ)` is an oriented cycle through the center read from the center (`cycOf`, round trip
   `Jof_cycOf`, `kof_cycOf`); for one cycle and one parity two passing lengths differ by at most
   `3Kh + 9` (`uncap_pair`, from both inequalities of (F4)); so `midP(v) ≤ C(h+1) D(v)`
   (`cycL_sum_le`).
4. **The cycle charge**: `Σ_{c<t} D(v_c) = cumSum bareLiveP bareCycleCharge` (`mc_cumSum_cyc`) is
   charged by `DirectedProblem.bareCycle_unif` through `isCharge_of_unifRem`.

## Reused (exact names)

SC-GREEN: `residue_class_ineq`, `barePath_wpre`, `barePath_wpre_self`, `barePath_wpre_tail`,
`barePath_wpre_tail_live`, `bare_path_mass_spec`. SC-FOREST: `rev_charge_proof` ([REV-CHARGE]),
`isCharge_of_unifRem`, `isCharge_add`, `revPsi`, `RouteMassStmt` ([ROUTE-MASS], hypothesis),
`PrefMaxStmt` ([PREF-MAX], hypothesis). Root: `DirectedProblem.bareCycle_unif`, `bareCycleCharge`,
`cycleSum`, `bdc_inv`, `GS_degree_le`, `bareLive_closed`, `Walks.sum_path_eq_sum_live`,
`Walks.survLen_le_one`, `Walks.liveSet`, `Walks.mem_liveSet`, `Walks.mem_shortLists`,
`Walks.greenTail_nonneg`, `s1_condE_mono`, `s1_condE_const`, `SCPos0.sum_succ_inv_pow_le`.
Mathlib: `Finset.sum_nbij'`, `Finset.sum_fiberwise_of_maps_to(')`, `Finset.sum_image`,
`Finset.card_image_of_injOn`, `List.isChain_iff_getElem`, `List.nodup_rotate`,
`List.rotate_eq_drop_append_take`, `SimpleGraph.Walk.bypass_isPath`, `geom_sum_Ico_le_of_lt_one`,
`Real.exp_one_lt_three`. The hypothesis `H_ear_traj` of the plan signature is not used.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCForest
namespace N

open Finset Walks SimpleGraph SCGreen

/-! ## Private definitions (frozen, round 1) -/

section defs

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- A simple interval: nonempty, duplicate-free, consecutive vertices adjacent in `G`. -/
def midIvl (J : List V) : Prop := J ≠ [] ∧ J.Nodup ∧ J.IsChain G.Adj

/-- **Simple completions** (forest.md §2.2: "simple completions from `v_j` to `v_i` forming a simple
cycle"). For the chronological interval `J = [j_0, …, j_ℓ]`, `κ = [j_ℓ, …, j_0]` is a simple path of
length `N = |κ| - 1 ≥ 2` whose interior avoids `J`. -/
def midCompl (J κ : List V) : Prop :=
  κ.head? = J.getLast? ∧ κ.getLast? = J.head? ∧ 3 ≤ κ.length ∧ κ.Nodup ∧ κ.IsChain G.Adj ∧
    ∀ x ∈ κ.tail.dropLast, x ∉ J

/-- The (F3) positions `p` of an interval of length `ℓ`, from either end:
`(1/2 − ε)ℓ ≤ p ≤ ℓ/2` or `(1/2 − ε)ℓ ≤ ℓ − p ≤ ℓ/2`, `ε = 1/20`. -/
def midPos (ℓ p : ℕ) : Prop :=
  (9 * ℓ ≤ 20 * p ∧ 2 * p ≤ ℓ) ∨ (p ≤ ℓ ∧ 9 * ℓ ≤ 20 * (ℓ - p) ∧ 2 * (ℓ - p) ≤ ℓ)

/-- **The test (F4)**, both inequalities, at the midpoint `b = κ_{⌊N/2⌋}` of the completion:
`ℓ ≤ 100 N`; `dist_G(b, J) ≥ N/2 − 3`; some (F3)-position vertex `v` of `J` has
`dist_G(b, v) ≤ N/2 + K h`. -/
def midTestF (K h : ℕ) (J κ : List V) : Prop :=
  J.length - 1 ≤ 100 * (κ.length - 1) ∧
    ∃ b, κ[(κ.length - 1) / 2]? = some b ∧
      (∀ x ∈ J, ∀ q : G.Walk b x, κ.length - 1 ≤ 2 * q.length + 6) ∧
      ∃ p v, J[p]? = some v ∧ midPos (J.length - 1) p ∧
        ∃ q : G.Walk b v, 2 * q.length ≤ κ.length - 1 + 2 * K * h

/-- The cap `M_ℓ = d^{-⌊ℓ/200⌋}`. -/
noncomputable def midCap (d ℓ : ℕ) : ℝ := ((d : ℝ)⁻¹) ^ (ℓ / 200)

open Classical in
/-- The uncapped completion sum `Σ d^{-N}` over the passing completions of `J`. -/
noncomputable def midFSum (d K h : ℕ) (J : List V) : ℝ :=
  ∑ κ ∈ (shortLists V).filter (fun κ => midCompl G J κ ∧ midTestF G K h J κ),
    ((d : ℝ)⁻¹) ^ (κ.length - 1)

open Classical in
/-- **`F_ℓ(J)`** (forest.md §2.2: "Cap the sum at `M_ℓ = C_d d^{-ℓ/200}` and call the result
`F_ℓ(J)`"); `0` unless `J` is a simple interval. -/
noncomputable def midF (d K h : ℕ) (J : List V) : ℝ :=
  if midIvl G J then min (midCap d (J.length - 1)) (midFSum G d K h J) else 0

open Classical in
/-- The uncapped `U_ℓ(I)`: `Σ d^{-b'} F_ℓ(I ++ κ)` over continuations `κ` of length `b' = ℓ − ⌊ℓ/2⌋`. -/
noncomputable def midUraw (d K h ℓ : ℕ) (I : List V) : ℝ :=
  ∑ κ ∈ (shortLists V).filter (fun κ => κ.length = ℓ - ℓ / 2),
    ((d : ℝ)⁻¹) ^ (ℓ - ℓ / 2) * midF G d K h (I ++ κ)

/-- **`U_ℓ(I)`** (forest.md §2.2: "set `U_ℓ` equal to the sum of `d^{-b'}F_ℓ` over the simple
continuations of length `b'`. Thus `0 ≤ U_ℓ ≤ C M_ℓ`"), capped at `M_ℓ`. -/
noncomputable def midU (d K h ℓ : ℕ) (I : List V) : ℝ := min (midCap d ℓ) (midUraw G d K h ℓ I)

open Classical in
/-- `Σ_{J centered at v, |J| = ℓ+1} d^{-ℓ} F_ℓ(J)`, written as the sum over the half `I` of length
`⌊ℓ/2⌋` ending at `v` and its continuation. -/
noncomputable def midPl (d K h ℓ : ℕ) (v : V) : ℝ :=
  ∑ I ∈ (shortLists V).filter (fun I => I.length = ℓ / 2 + 1 ∧ I.getLast? = some v),
    ((d : ℝ)⁻¹) ^ (ℓ / 2) * midUraw G d K h ℓ I

/-- **The right side of (F5) at one center**: `Σ_{ℓ ≥ 1} Σ_{J centered at v} d^{-ℓ} F_ℓ(J)`. -/
noncomputable def midP (d K h : ℕ) (v : V) : ℝ :=
  ∑ ℓ ∈ (range (Fintype.card V)).filter (fun ℓ => 1 ≤ ℓ), midPl G d K h ℓ v

/-- `P[i, i+ℓ]`: the chronological interval of the newest-first path `l`. -/
def ivl (l : List V) (i ℓ : ℕ) : List V := (l.reverse.drop i).take (ℓ + 1)

/-- **The left side of (F5)**: `Σ_{ℓ ≥ 1} Σ_i F_ℓ(P[i, i+ℓ])` over the intervals of the prefix. -/
noncomputable def midLHS (d K h : ℕ) (l : List V) : ℝ :=
  ∑ ℓ ∈ (range l.length).filter (fun ℓ => 1 ≤ ℓ), ∑ i ∈ range (l.length - ℓ), midF G d K h (ivl l i ℓ)

end defs

/-! ## The two deterministic sub-lemmas (both proved below: `mid_ear`, `mid_uncap`) -/

/-- **[MID-EAR] Actual ears are passing completions** (forest.md §2.2: "Since `b` is within a bounded
distance of `e`, and `w` within `h+1`, actual ears pass this test for suitable `C₂`. … This cap
retains the actual contribution up to a constant. Indeed the number of actual ears of a given radius
with these endpoints is at most `C_d d^{r_e}` by counting descendants from the first pivot, and each
has nominal weight `O(d^{-2r_e})`. The mapping from edges to completions has bounded
multiplicity."). Deterministic. The test constant is `K = ⌈C₂⌉₊ + 1` and the scale is saturated at
`n ≥ |S|` (distances in `G[S]` are `< |S|`). -/
def MidEarStmt (d : ℕ) : Prop :=
  ∀ C₂ : ℝ, 0 ≤ C₂ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ), P.S.card ≤ n →
      ∀ l ∈ liveSet P.GS P.root, ∀ a : ExtData V, extAdm d V P l a → ∀ h : ℕ, 1 ≤ h →
        midW (exH P l) (exX P l) P.GS d l a.1 a.2 C₂ h ≤
          C * midLHS P.GS d (⌈C₂⌉₊ + 1) (min h n) l

/-- **[MID-UNCAP] The uncapping / cycle-counting lemma** (forest.md §2.2: "Uncap the right side of
(F5) and fix a simple oriented cycle through `v_c`. For fixed parity of `ℓ` the midpoint vertex of its
complementary arc is fixed … the two inequalities in (F4) yield `(ℓ'−ℓ)/2 ≤ Ch + max(0, εℓ'−ℓ/2)`.
This implies `ℓ'−ℓ ≤ Ch` in either case. Thus each cycle contributes at most `Ch` times its nominal
weight."). Deterministic, every graph: `midP(v) ≤ C(h+1) D(v)` with `D = cycleSum` (walks.md line
114). -/
def MidUncapStmt (d : ℕ) : Prop :=
  ∀ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : ℕ), 1 ≤ h → ∀ v : V,
      midP G d K h v ≤ C * ((h : ℝ) + 1) * cycleSum G d v

/-! ## Basic facts on the definitions -/

section basic

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {d : ℕ}

lemma midCap_pos (hd : 2 ≤ d) (ℓ : ℕ) : 0 < midCap d ℓ := by
  unfold midCap
  have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  positivity

lemma midFSum_nonneg (K h : ℕ) (J : List V) : 0 ≤ midFSum G d K h J :=
  Finset.sum_nonneg fun _ _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _

lemma midF_nonneg (hd : 2 ≤ d) (K h : ℕ) (J : List V) : 0 ≤ midF G d K h J := by
  unfold midF
  split_ifs
  · exact le_min (midCap_pos hd _).le (midFSum_nonneg G K h J)
  · exact le_rfl

lemma midF_le_cap (hd : 2 ≤ d) (K h : ℕ) (J : List V) :
    midF G d K h J ≤ midCap d (J.length - 1) := by
  unfold midF
  split_ifs
  · exact min_le_left _ _
  · exact (midCap_pos hd _).le

lemma midUraw_nonneg (hd : 2 ≤ d) (K h ℓ : ℕ) (I : List V) : 0 ≤ midUraw G d K h ℓ I :=
  Finset.sum_nonneg fun _ _ =>
    mul_nonneg (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _) (midF_nonneg G hd K h _)

lemma midU_nonneg (hd : 2 ≤ d) (K h ℓ : ℕ) (I : List V) : 0 ≤ midU G d K h ℓ I :=
  le_min (midCap_pos hd _).le (midUraw_nonneg G hd K h ℓ I)

lemma midU_le_cap (K h ℓ : ℕ) (I : List V) : midU G d K h ℓ I ≤ midCap d ℓ := min_le_left _ _

lemma midPl_nonneg (hd : 2 ≤ d) (K h ℓ : ℕ) (v : V) : 0 ≤ midPl G d K h ℓ v :=
  Finset.sum_nonneg fun _ _ =>
    mul_nonneg (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _) (midUraw_nonneg G hd K h ℓ _)

lemma midP_nonneg (hd : 2 ≤ d) (K h : ℕ) (v : V) : 0 ≤ midP G d K h v :=
  Finset.sum_nonneg fun _ _ => midPl_nonneg G hd K h _ v

end basic


/-! ## Path functionals of the bare walk and the residue-class inequality on paths -/

section bare

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- A functional of the bare path, as a word functional (`0` on bare-dead words). -/
noncomputable def pathFn (Q : DirectedProblem V d) (Φ : List V → ℝ) : Fn d :=
  fun _ w => if (Q.bareRun w).isSome then Φ (barePath Q w) else 0

/-- `residueSum` written on the bare path `L = [v_T, …, v_0]` (newest first). -/
noncomputable def pathRes (ρ : ℕ) (ΦR Φq : List V → ℝ) (L : List V) : ℝ :=
  ∑ s ∈ range L.length, if s + ρ ≤ L.length - 1 then
    ΦR (L.drop (L.length - 1 - (s + ρ))) - (Real.exp 1 - 1) * Φq (L.drop (L.length - 1 - s))
  else 0

/-- Prefixes of bare-live words are bare-live. -/
lemma mc_wpre_live (Q : DirectedProblem V d) : ∀ {T : ℕ} (w : Word d T),
    (Q.bareRun w).isSome = true → ∀ m (hm : m ≤ T), (Q.bareRun (wpre w m hm)).isSome = true
  | 0, w, hw, m, hm => by
    obtain rfl : m = 0 := by omega
    rw [barePath_wpre_self w hm]; exact hw
  | T + 1, w, hw, m, hm => by
    rcases Nat.lt_or_ge m (T + 1) with hlt | hge
    · rw [barePath_wpre_tail w m hm (by omega)]
      exact mc_wpre_live Q (Fin.tail w) (barePath_wpre_tail_live Q w hw) m _
    · obtain rfl : m = T + 1 := by omega
      rw [barePath_wpre_self w hm]; exact hw

/-- Forecasts of path functionals vanish on bare-dead histories. -/
lemma mc_condE_dead (Q : DirectedProblem V d) (Φ : List V → ℝ) : ∀ (k t : ℕ) (w : Word d t),
    ¬ (Q.bareRun w).isSome = true → condE (pathFn Q Φ) k t w = 0
  | 0, t, w, hw => by
    show pathFn Q Φ t w = 0
    simp only [pathFn, hw, if_false, Bool.false_eq_true]
  | k + 1, t, w, hw => by
    simp only [condE]
    have : ∀ ℓ : Letter d, condE (pathFn Q Φ) k (t + 1) (ext w ℓ) = 0 := fun ℓ =>
      mc_condE_dead Q Φ k (t + 1) (ext w ℓ) (fun h => hw (Q.bareLive_closed t w ℓ h))
    simp only [this]
    unfold DeletionTree.avgL
    simp

/-- On a bare-live word, the residue sum of path functionals is the path residue sum. -/
lemma mc_residueSum_eq (Q : DirectedProblem V d) (ρ : ℕ) (ΦR Φq : List V → ℝ) {T : ℕ}
    (w : Word d T) (hw : (Q.bareRun w).isSome = true) :
    residueSum ρ (pathFn Q ΦR) (pathFn Q Φq) T w = pathRes ρ ΦR Φq (barePath Q w) := by
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hw
  have hlen : (barePath Q w).length = T + 1 := (bare_path_mass_spec Q w bs hbs).2.1
  unfold residueSum pathRes
  rw [hlen, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun s hs => ?_
  split_ifs with h1
  · have e1 : preVal (pathFn Q ΦR) w (s + ρ) = ΦR ((barePath Q w).drop (T - (s + ρ))) := by
      unfold preVal
      rw [dif_pos h1]
      simp only [pathFn]
      rw [if_pos (mc_wpre_live Q w hw (s + ρ) h1), barePath_wpre Q w hw (s + ρ) h1]
    have e2 : preVal (pathFn Q Φq) w s = Φq ((barePath Q w).drop (T - s)) := by
      have h2 : s ≤ T := by omega
      unfold preVal
      rw [dif_pos h2]
      simp only [pathFn]
      rw [if_pos (mc_wpre_live Q w hw s h2), barePath_wpre Q w hw s h2]
    rw [e1, e2]
  · rfl

/-- **The residue-class inequality for path functionals** (forest.md §2.2: "if such rewards `Y_t` of
range `≤ ℓ` are bounded by `M` with conditional means at most `p_t` at their starts, then
`E exp(Σ_{t<n}(Y_t-(e-1)p_t)/((ℓ+1)M)) ≤ 1`"; `residue_class_ineq`, SC-GREEN, proved). -/
lemma mc_residue (hd : 2 ≤ d) (Q : DirectedProblem V d) (ρ : ℕ) {M : ℝ} (hM : 0 < M)
    (ΦR Φq : List V → ℝ) (hR0 : ∀ L, 0 ≤ ΦR L) (hRM : ∀ L, ΦR L ≤ M)
    (hcore : ∀ s (u : Word d s), (Q.bareRun u).isSome = true →
      condE (pathFn Q ΦR) ρ s u ≤ Φq (barePath Q u)) (T : ℕ) :
    ∑ w : Word d T, (if (Q.bareRun w).isSome then
      mass d T * Real.exp (pathRes ρ ΦR Φq (barePath Q w) / (((ρ : ℝ) + 1) * M)) else 0) ≤ 1 := by
  have hR0' : ∀ m (w : Word d m), 0 ≤ pathFn Q ΦR m w := fun m w => by
    simp only [pathFn]; split_ifs
    · exact hR0 _
    · exact le_rfl
  have hRM' : ∀ m (w : Word d m), pathFn Q ΦR m w ≤ M := fun m w => by
    simp only [pathFn]; split_ifs
    · exact hRM _
    · exact hM.le
  have hq : ∀ s (w : Word d s), condE (pathFn Q ΦR) ρ s w ≤ pathFn Q Φq s w := by
    intro s w
    by_cases hw : (Q.bareRun w).isSome = true
    · have : pathFn Q Φq s w = Φq (barePath Q w) := by simp only [pathFn, hw, if_true]
      rw [this]; exact hcore s w hw
    · rw [mc_condE_dead Q ΦR ρ s w hw]
      simp only [pathFn]; split_ifs <;> exact le_rfl
  have key := residue_class_ineq hd ρ hM (pathFn Q ΦR) (pathFn Q Φq) hR0' hRM' hq T
  unfold nomE at key
  refine le_trans (Finset.sum_le_sum fun w _ => ?_) key
  have hm : (0 : ℝ) ≤ mass d T := by unfold mass; positivity
  beta_reduce
  split_ifs with hw
  · rw [mc_residueSum_eq Q ρ ΦR Φq w hw]
  · exact mul_nonneg hm (Real.exp_pos _).le

end bare

/-! ## List identities for intervals -/

section lists

variable {V : Type*}

/-- The interval `P[i, i+ℓ]` read off the newest-first list. -/
lemma mc_ivl_eq (L : List V) (i ℓ : ℕ) (h : i + ℓ + 1 ≤ L.length) :
    ((L.drop (L.length - 1 - (i + ℓ))).take (ℓ + 1)).reverse = ivl L i ℓ := by
  unfold ivl
  rw [List.drop_reverse, List.take_reverse, List.length_take, List.drop_take]
  congr 3
  · rw [min_eq_left (by omega)]; omega
  · rw [min_eq_left (by omega)]; omega

/-- `dropLast` does not matter for intervals that stop before the last element. -/
lemma mc_dropLast_drop_take (L : List V) (i k : ℕ) (h : i + k < L.length) :
    (L.dropLast.drop i).take k = (L.drop i).take k := by
  rw [List.dropLast_eq_take, List.drop_take, List.take_take]
  congr 1
  omega

lemma mc_dropLast_getElem? (L : List V) (c : ℕ) (h : c + 1 < L.length) :
    L.dropLast[c]? = L[c]? := by
  rw [List.dropLast_eq_take, List.getElem?_take, if_pos (by omega)]

end lists


/-! ## The two comparisons of (F5): rewards, predictions and their conditional means -/

section cores

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (G : SimpleGraph V)

/-- `optF f (some v) = f v`, `optF f none = 0`. -/
def optF {α : Type*} (f : α → ℝ) : Option α → ℝ
  | some v => f v
  | none => 0

/-- Forward reward (read at the end of `P[c-a, c+b']`): `F_ℓ` of the last `ℓ+1` vertices. -/
noncomputable def mcRf (d K h ℓ : ℕ) (L : List V) : ℝ :=
  if ℓ + 1 ≤ L.length then midF G d K h ((L.take (ℓ + 1)).reverse) else 0

/-- Forward prediction (at the center): `U_ℓ` of the last `⌊ℓ/2⌋+1` vertices. -/
noncomputable def mcQf (d K h ℓ : ℕ) (L : List V) : ℝ :=
  if ℓ / 2 + 1 ≤ L.length then midU G d K h ℓ ((L.take (ℓ / 2 + 1)).reverse) else 0

/-- Reversed reward (read on the reversed walk `a` steps after the center): `U_ℓ` of the last
`⌊ℓ/2⌋+1` reversed vertices, i.e. of the forward interval `P[c-a, c]`. -/
noncomputable def mcRr (d K h ℓ : ℕ) (L : List V) : ℝ :=
  if ℓ / 2 + 1 ≤ L.length then midU G d K h ℓ (L.take (ℓ / 2 + 1)) else 0

/-- Reversed prediction (at the center `v_c`): `Σ_{J centered at v_c} d^{-ℓ} F_ℓ(J)`. -/
noncomputable def mcQr (d K h ℓ : ℕ) (L : List V) : ℝ := optF (midPl G d K h ℓ) L.head?

lemma optF_nonneg {α : Type*} {f : α → ℝ} (hf : ∀ v, 0 ≤ f v) (x : Option α) : 0 ≤ optF f x := by
  cases x
  · exact le_rfl
  · exact hf _

lemma optF_mono {α : Type*} {f g : α → ℝ} (hfg : ∀ v, f v ≤ g v) (x : Option α) :
    optF f x ≤ optF g x := by
  cases x
  · exact le_rfl
  · exact hfg _

lemma optF_sum {α ι : Type*} (s : Finset ι) (f : ι → α → ℝ) (x : Option α) :
    ∑ i ∈ s, optF (f i) x = optF (fun v => ∑ i ∈ s, f i v) x := by
  cases x
  · simp [optF]
  · rfl

lemma mcRf_nonneg (hd : 2 ≤ d) (K h ℓ : ℕ) (L : List V) : 0 ≤ mcRf G d K h ℓ L := by
  unfold mcRf; split_ifs
  · exact midF_nonneg G hd K h _
  · exact le_rfl

lemma mcRf_le (hd : 2 ≤ d) (K h ℓ : ℕ) (L : List V) : mcRf G d K h ℓ L ≤ midCap d ℓ := by
  unfold mcRf; split_ifs with h1
  · refine (midF_le_cap G hd K h _).trans (le_of_eq ?_)
    congr 1
    simp only [List.length_reverse, List.length_take]
    omega
  · exact (midCap_pos hd ℓ).le

lemma mcRr_nonneg (hd : 2 ≤ d) (K h ℓ : ℕ) (L : List V) : 0 ≤ mcRr G d K h ℓ L := by
  unfold mcRr; split_ifs
  · exact midU_nonneg G hd K h ℓ _
  · exact le_rfl

lemma mcRr_le (hd : 2 ≤ d) (K h ℓ : ℕ) (L : List V) : mcRr G d K h ℓ L ≤ midCap d ℓ := by
  unfold mcRr; split_ifs
  · exact midU_le_cap G K h ℓ _
  · exact (midCap_pos hd ℓ).le

/-- The conditional total mass of the live continuations is at most one. -/
lemma mc_mass_le_one (hd : 2 ≤ d) (H : RouteMassStmt d) (Q : DirectedProblem V d) (m : ℕ) {s : ℕ}
    (u : Word d s) (hu : (Q.bareRun u).isSome = true) :
    ∑ σ ∈ (liveSet Q.GS Q.root).filter (fun σ => σ.length = s + m + 1 ∧ barePath Q u <:+ σ),
      ((d : ℝ)⁻¹) ^ m ≤ 1 := by
  have e := H Q (fun _ => 1) m u hu
  simp only [mul_one] at e
  rw [← e]
  have h1 := s1_condE_mono (F := fun _ w => if (Q.bareRun w).isSome then (1 : ℝ) else 0)
    (G := fun _ _ => (1 : ℝ)) 0 (fun t _ w => by split_ifs <;> norm_num) m s u (Nat.zero_le _)
  rw [s1_condE_const hd 1 m s u] at h1
  exact h1

/-- A live extension `σ` of the path `π` by `m` vertices is `x ++ π` with `|x| = m`. -/
lemma mc_ext_split {π σ : List V} {m : ℕ} (hσ : σ.length = π.length + m) (hs : π <:+ σ) :
    ∃ x, σ = x ++ π ∧ x.length = m := by
  obtain ⟨x, rfl⟩ := hs
  refine ⟨x, rfl, ?_⟩
  simp only [List.length_append] at hσ
  omega

/-- **Forward comparison, conditional mean** (forest.md §2.2: "At each possible center, the
conditional expectation of the actual `F_ℓ` given the past up to the center is at most `C U_ℓ`. We
assign zero if the requested interval fails to be live."). -/
lemma mc_fwd_core (hd : 2 ≤ d) (H : RouteMassStmt d) (Q : DirectedProblem V d) (K h ℓ : ℕ)
    {s : ℕ} (u : Word d s) (hu : (Q.bareRun u).isSome = true) :
    condE (pathFn Q (mcRf G d K h ℓ)) (ℓ - ℓ / 2) s u ≤ mcQf G d K h ℓ (barePath Q u) := by
  have e := H Q (mcRf G d K h ℓ) (ℓ - ℓ / 2) u hu
  have e' : condE (pathFn Q (mcRf G d K h ℓ)) (ℓ - ℓ / 2) s u =
      ∑ σ ∈ (liveSet Q.GS Q.root).filter
          (fun σ => σ.length = s + (ℓ - ℓ / 2) + 1 ∧ barePath Q u <:+ σ),
        ((d : ℝ)⁻¹) ^ (ℓ - ℓ / 2) * mcRf G d K h ℓ σ := e
  rw [e']
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hu
  have hlen : (barePath Q u).length = s + 1 := (bare_path_mass_spec Q u bs hbs).2.1
  set π := barePath Q u with hπ
  set Sσ := (liveSet Q.GS Q.root).filter
    (fun σ => σ.length = s + (ℓ - ℓ / 2) + 1 ∧ π <:+ σ) with hSσ
  have hdi : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  by_cases hs : ℓ / 2 ≤ s
  · have hQ : mcQf G d K h ℓ π =
        min (midCap d ℓ) (midUraw G d K h ℓ ((π.take (ℓ / 2 + 1)).reverse)) := by
      simp only [mcQf, midU]; rw [if_pos (by omega)]
    rw [hQ]
    refine le_min ?_ ?_
    · calc ∑ σ ∈ Sσ, ((d : ℝ)⁻¹) ^ (ℓ - ℓ / 2) * mcRf G d K h ℓ σ
          ≤ ∑ σ ∈ Sσ, ((d : ℝ)⁻¹) ^ (ℓ - ℓ / 2) * midCap d ℓ :=
            Finset.sum_le_sum fun σ _ =>
              mul_le_mul_of_nonneg_left (mcRf_le G hd K h ℓ σ) (pow_nonneg hdi _)
        _ = midCap d ℓ * ∑ σ ∈ Sσ, ((d : ℝ)⁻¹) ^ (ℓ - ℓ / 2) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ midCap d ℓ * 1 :=
            mul_le_mul_of_nonneg_left (mc_mass_le_one hd H Q _ u hu) (midCap_pos hd ℓ).le
        _ = midCap d ℓ := mul_one _
    · set I := (π.take (ℓ / 2 + 1)).reverse with hI
      set g : List V → List V := fun σ => (σ.take (ℓ - ℓ / 2)).reverse with hg
      have hsplit : ∀ σ ∈ Sσ, ∃ x, σ = x ++ π ∧ x.length = ℓ - ℓ / 2 := by
        intro σ hσ
        obtain ⟨-, hl, hsuf⟩ := Finset.mem_filter.1 hσ
        exact mc_ext_split (by rw [hl, hlen]; omega) hsuf
      have hterm : ∀ σ ∈ Sσ, mcRf G d K h ℓ σ = midF G d K h (I ++ g σ) := by
        intro σ hσ
        obtain ⟨x, rfl, hx⟩ := hsplit σ hσ
        have hl : (x ++ π).length = s + (ℓ - ℓ / 2) + 1 := (Finset.mem_filter.1 hσ).2.1
        have hxx : (x ++ π).take (ℓ - ℓ / 2) = x := List.take_left' hx
        simp only [mcRf]
        rw [if_pos (by omega)]
        congr 1
        show ((x ++ π).take (ℓ + 1)).reverse =
          (π.take (ℓ / 2 + 1)).reverse ++ ((x ++ π).take (ℓ - ℓ / 2)).reverse
        rw [hxx, List.take_append, List.take_of_length_le (by omega), hx,
          show ℓ + 1 - (ℓ - ℓ / 2) = ℓ / 2 + 1 by omega, List.reverse_append]
      have hinj : ∀ σ₁ ∈ Sσ, ∀ σ₂ ∈ Sσ, g σ₁ = g σ₂ → σ₁ = σ₂ := by
        intro σ₁ h₁ σ₂ h₂ he
        obtain ⟨x₁, rfl, hx₁⟩ := hsplit σ₁ h₁
        obtain ⟨x₂, rfl, hx₂⟩ := hsplit σ₂ h₂
        simp only [hg, List.reverse_inj] at he
        rw [List.take_left' hx₁, List.take_left' hx₂] at he
        rw [he]
      have himg : Sσ.image g ⊆ (shortLists V).filter (fun κ => κ.length = ℓ - ℓ / 2) := by
        intro κ hκ
        obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hκ
        obtain ⟨x, rfl, hx⟩ := hsplit σ hσ
        have hnd : (x ++ π).Nodup :=
          ((mem_liveSet Q.GS).1 (Finset.mem_filter.1 hσ).1).2.1
        refine Finset.mem_filter.2 ⟨mem_shortLists ?_, ?_⟩
        · simp only [hg, List.length_reverse, List.length_take]
          have := hnd.length_le_card
          simp only [List.length_append] at this
          omega
        · simp only [hg, List.length_reverse, List.length_take, List.length_append]; omega
      calc ∑ σ ∈ Sσ, ((d : ℝ)⁻¹) ^ (ℓ - ℓ / 2) * mcRf G d K h ℓ σ
          = ∑ σ ∈ Sσ, ((d : ℝ)⁻¹) ^ (ℓ - ℓ / 2) * midF G d K h (I ++ g σ) :=
            Finset.sum_congr rfl fun σ hσ => by rw [hterm σ hσ]
        _ = ∑ κ ∈ Sσ.image g, ((d : ℝ)⁻¹) ^ (ℓ - ℓ / 2) * midF G d K h (I ++ κ) :=
            (Finset.sum_image (f := fun κ => ((d : ℝ)⁻¹) ^ (ℓ - ℓ / 2) * midF G d K h (I ++ κ))
              hinj).symm
        _ ≤ midUraw G d K h ℓ I :=
            Finset.sum_le_sum_of_subset_of_nonneg himg fun κ _ _ =>
              mul_nonneg (pow_nonneg hdi _) (midF_nonneg G hd K h _)
  · have hQ : mcQf G d K h ℓ π = 0 := by simp only [mcQf]; rw [if_neg (by omega)]
    rw [hQ]
    refine le_of_eq (Finset.sum_eq_zero fun σ hσ => ?_)
    have hl : σ.length = s + (ℓ - ℓ / 2) + 1 := (Finset.mem_filter.1 hσ).2.1
    simp only [mcRf]; rw [if_neg (by omega), mul_zero]

/-- **Reversed comparison, conditional mean** (forest.md §2.2: "In the other time direction,
`U_ℓ` is itself a reward read during `a` steps from a center. Its conditional expectation given the
reversed history up to there is bounded by `C Σ_J d^{-ℓ} F_ℓ(J)` over the intervals centered
there."). Holds for every problem `Q` (the graph `G` of `F_ℓ` is fixed). -/
lemma mc_rev_core (H : RouteMassStmt d) (Q : DirectedProblem V d) (K h ℓ : ℕ) (hd : 2 ≤ d)
    {s : ℕ} (u : Word d s) (hu : (Q.bareRun u).isSome = true) :
    condE (pathFn Q (mcRr G d K h ℓ)) (ℓ / 2) s u ≤ mcQr G d K h ℓ (barePath Q u) := by
  have e := H Q (mcRr G d K h ℓ) (ℓ / 2) u hu
  have e' : condE (pathFn Q (mcRr G d K h ℓ)) (ℓ / 2) s u =
      ∑ σ ∈ (liveSet Q.GS Q.root).filter
          (fun σ => σ.length = s + ℓ / 2 + 1 ∧ barePath Q u <:+ σ),
        ((d : ℝ)⁻¹) ^ (ℓ / 2) * mcRr G d K h ℓ σ := e
  rw [e']
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hu
  obtain ⟨-, hlen, hhead, -⟩ := bare_path_mass_spec Q u bs hbs
  set π := barePath Q u with hπ
  set v := bs.cur
  set Sσ := (liveSet Q.GS Q.root).filter (fun σ => σ.length = s + ℓ / 2 + 1 ∧ π <:+ σ) with hSσ
  have hdi : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have hQ : mcQr G d K h ℓ π = midPl G d K h ℓ v := by
    simp only [mcQr]; rw [hhead]; rfl
  rw [hQ]
  obtain ⟨rest, hrest⟩ : ∃ rest, π = v :: rest := by
    cases hp : π with
    | nil => rw [hp] at hhead; simp at hhead
    | cons a rest =>
      rw [hp] at hhead
      simp only [List.head?_cons, Option.some.injEq] at hhead
      exact ⟨rest, by rw [hhead]⟩
  set g : List V → List V := fun σ => σ.take (ℓ / 2 + 1) with hg
  have hsplit : ∀ σ ∈ Sσ, ∃ x, σ = x ++ π ∧ x.length = ℓ / 2 := by
    intro σ hσ
    obtain ⟨-, hl, hsuf⟩ := Finset.mem_filter.1 hσ
    exact mc_ext_split (by rw [hl, hlen]; omega) hsuf
  have hgx : ∀ x : List V, x.length = ℓ / 2 → g (x ++ π) = x ++ [v] := by
    intro x hx
    simp only [hg]
    rw [List.take_append, List.take_of_length_le (by omega), hx,
      show ℓ / 2 + 1 - ℓ / 2 = 1 by omega, hrest]
    rfl
  have hterm : ∀ σ ∈ Sσ, mcRr G d K h ℓ σ = midU G d K h ℓ (g σ) := by
    intro σ hσ
    have hl : σ.length = s + ℓ / 2 + 1 := (Finset.mem_filter.1 hσ).2.1
    simp only [mcRr]
    rw [if_pos (by omega)]
  have hinj : ∀ σ₁ ∈ Sσ, ∀ σ₂ ∈ Sσ, g σ₁ = g σ₂ → σ₁ = σ₂ := by
    intro σ₁ h₁ σ₂ h₂ he
    obtain ⟨x₁, rfl, hx₁⟩ := hsplit σ₁ h₁
    obtain ⟨x₂, rfl, hx₂⟩ := hsplit σ₂ h₂
    rw [hgx x₁ hx₁, hgx x₂ hx₂] at he
    rw [List.append_cancel_right he]
  have himg : Sσ.image g ⊆ (shortLists V).filter
      (fun I => I.length = ℓ / 2 + 1 ∧ I.getLast? = some v) := by
    intro I hI
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hI
    obtain ⟨x, rfl, hx⟩ := hsplit σ hσ
    have hnd : (x ++ π).Nodup := ((mem_liveSet Q.GS).1 (Finset.mem_filter.1 hσ).1).2.1
    rw [hgx x hx]
    refine Finset.mem_filter.2 ⟨mem_shortLists ?_, ?_, ?_⟩
    · have := hnd.length_le_card
      simp only [List.length_append, hrest, List.length_cons] at this ⊢
      simp only [List.length_nil]
      omega
    · simp [hx]
    · simp
  calc ∑ σ ∈ Sσ, ((d : ℝ)⁻¹) ^ (ℓ / 2) * mcRr G d K h ℓ σ
      = ∑ σ ∈ Sσ, ((d : ℝ)⁻¹) ^ (ℓ / 2) * midU G d K h ℓ (g σ) :=
        Finset.sum_congr rfl fun σ hσ => by rw [hterm σ hσ]
    _ = ∑ I ∈ Sσ.image g, ((d : ℝ)⁻¹) ^ (ℓ / 2) * midU G d K h ℓ I :=
        (Finset.sum_image (f := fun I => ((d : ℝ)⁻¹) ^ (ℓ / 2) * midU G d K h ℓ I) hinj).symm
    _ ≤ ∑ I ∈ (shortLists V).filter (fun I => I.length = ℓ / 2 + 1 ∧ I.getLast? = some v),
          ((d : ℝ)⁻¹) ^ (ℓ / 2) * midU G d K h ℓ I :=
        Finset.sum_le_sum_of_subset_of_nonneg himg fun I _ _ =>
          mul_nonneg (pow_nonneg hdi _) (midU_nonneg G hd K h ℓ _)
    _ ≤ midPl G d K h ℓ v :=
        Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (pow_nonneg hdi _)

end cores


/-! ## From path residues to interval sums; the cap series; log-sum-exp maxima -/

section conv

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (G : SimpleGraph V)

/-- The forward path residue is the sum over the intervals `P[i, i+ℓ]` of the prefix of
`F_ℓ(P[i,i+ℓ]) − (e−1) U_ℓ(P[i, i+a])` (the center is `c = i + a`). -/
lemma mc_fwd_conv (K h ℓ : ℕ) (l : List V) :
    pathRes (ℓ - ℓ / 2) (mcRf G d K h ℓ) (mcQf G d K h ℓ) l =
      ∑ i ∈ range (l.length - ℓ), (midF G d K h (ivl l i ℓ) -
        (Real.exp 1 - 1) * midU G d K h ℓ (ivl l i (ℓ / 2))) := by
  unfold pathRes
  have hpt : ∀ s ∈ range l.length, (if s + (ℓ - ℓ / 2) ≤ l.length - 1 then
      mcRf G d K h ℓ (l.drop (l.length - 1 - (s + (ℓ - ℓ / 2)))) -
        (Real.exp 1 - 1) * mcQf G d K h ℓ (l.drop (l.length - 1 - s)) else 0) =
      if ℓ / 2 ≤ s ∧ s + (ℓ - ℓ / 2) ≤ l.length - 1 then
        midF G d K h (ivl l (s - ℓ / 2) ℓ) -
          (Real.exp 1 - 1) * midU G d K h ℓ (ivl l (s - ℓ / 2) (ℓ / 2)) else 0 := by
    intro s hs
    have hs' : s < l.length := Finset.mem_range.1 hs
    by_cases h1 : s + (ℓ - ℓ / 2) ≤ l.length - 1
    · rw [if_pos h1]
      by_cases h2 : ℓ / 2 ≤ s
      · rw [if_pos ⟨h2, h1⟩]
        have eR : mcRf G d K h ℓ (l.drop (l.length - 1 - (s + (ℓ - ℓ / 2)))) =
            midF G d K h (ivl l (s - ℓ / 2) ℓ) := by
          simp only [mcRf, List.length_drop]
          rw [if_pos (by omega), ← mc_ivl_eq l (s - ℓ / 2) ℓ (by omega),
            show l.length - 1 - (s - ℓ / 2 + ℓ) = l.length - 1 - (s + (ℓ - ℓ / 2)) by omega]
        have eQ : mcQf G d K h ℓ (l.drop (l.length - 1 - s)) =
            midU G d K h ℓ (ivl l (s - ℓ / 2) (ℓ / 2)) := by
          simp only [mcQf, List.length_drop]
          rw [if_pos (by omega), ← mc_ivl_eq l (s - ℓ / 2) (ℓ / 2) (by omega),
            show l.length - 1 - (s - ℓ / 2 + ℓ / 2) = l.length - 1 - s by omega]
        rw [eR, eQ]
      · rw [if_neg (fun h => h2 h.1)]
        simp only [mcRf, mcQf, List.length_drop]
        rw [if_neg (by omega), if_neg (by omega)]; ring
    · rw [if_neg h1, if_neg (fun h => h1 h.2)]
  rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun s => s - ℓ / 2) (fun i => i + ℓ / 2) ?_ ?_ ?_ ?_ ?_
  · intro s hs; simp only [Finset.mem_filter, Finset.mem_range] at hs ⊢; omega
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_range, Finset.coe_range] at hi ⊢; omega
  · intro s hs; simp only [Finset.mem_filter, Finset.mem_range, Finset.coe_filter] at hs; omega
  · intro i _; simp
  · intro s _; rfl

/-- The reversed path residue (on the reversed prefix `[v_0, …, v_{t-1}]`) is the sum over the centers
`a ≤ c ≤ t-1` of `U_ℓ(P[c-a, c]) − (e−1) Σ_{J centered at v_c} d^{-ℓ} F_ℓ(J)`. -/
lemma mc_rev_conv (K h ℓ : ℕ) (l : List V) :
    pathRes (ℓ / 2) (mcRr G d K h ℓ) (mcQr G d K h ℓ) l.reverse.dropLast =
      ∑ c ∈ (range (l.length - 1)).filter (fun c => ℓ / 2 ≤ c),
        (midU G d K h ℓ (ivl l (c - ℓ / 2) (ℓ / 2)) -
          (Real.exp 1 - 1) * optF (midPl G d K h ℓ) l.reverse[c]?) := by
  unfold pathRes
  have hL : l.reverse.dropLast.length = l.length - 1 := by
    rw [List.length_dropLast, List.length_reverse]
  rw [hL]
  have hpt : ∀ s ∈ range (l.length - 1), (if s + ℓ / 2 ≤ l.length - 1 - 1 then
      mcRr G d K h ℓ (l.reverse.dropLast.drop (l.length - 1 - 1 - (s + ℓ / 2))) -
        (Real.exp 1 - 1) * mcQr G d K h ℓ (l.reverse.dropLast.drop (l.length - 1 - 1 - s))
      else 0) =
      if s + ℓ / 2 ≤ l.length - 1 - 1 then
        midU G d K h ℓ (ivl l (l.length - 1 - 1 - s - ℓ / 2) (ℓ / 2)) -
          (Real.exp 1 - 1) * optF (midPl G d K h ℓ) l.reverse[l.length - 1 - 1 - s]? else 0 := by
    intro s hs
    have hs' : s < l.length - 1 := Finset.mem_range.1 hs
    by_cases h1 : s + ℓ / 2 ≤ l.length - 1 - 1
    · rw [if_pos h1, if_pos h1]
      have eR : mcRr G d K h ℓ (l.reverse.dropLast.drop (l.length - 1 - 1 - (s + ℓ / 2))) =
          midU G d K h ℓ (ivl l (l.length - 1 - 1 - s - ℓ / 2) (ℓ / 2)) := by
        simp only [mcRr, List.length_drop, hL]
        rw [if_pos (by omega), mc_dropLast_drop_take _ _ _ (by rw [List.length_reverse]; omega)]
        unfold ivl
        congr 3
        omega
      have eQ : mcQr G d K h ℓ (l.reverse.dropLast.drop (l.length - 1 - 1 - s)) =
          optF (midPl G d K h ℓ) l.reverse[l.length - 1 - 1 - s]? := by
        simp only [mcQr, List.head?_drop]
        rw [mc_dropLast_getElem? _ _ (by rw [List.length_reverse]; omega)]
      rw [eR, eQ]
    · rw [if_neg h1, if_neg h1]
  rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun s => l.length - 1 - 1 - s) (fun c => l.length - 1 - 1 - c)
    ?_ ?_ ?_ ?_ ?_
  · intro s hs; simp only [Finset.mem_filter, Finset.mem_range, Finset.coe_filter] at hs ⊢; omega
  · intro c hc; simp only [Finset.mem_filter, Finset.mem_range, Finset.coe_filter] at hc ⊢; omega
  · intro s hs; simp only [Finset.mem_filter, Finset.mem_range, Finset.coe_filter] at hs; omega
  · intro c hc; simp only [Finset.mem_filter, Finset.mem_range, Finset.coe_filter] at hc; omega
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_range, Finset.coe_filter] at hs
    rfl

end conv

section capsum

variable {d : ℕ}

/-- `Σ_ℓ (ℓ+1) M_ℓ < ∞` (forest.md §2.2: "Since `Σ_ℓ(ℓ+1)M_ℓ < ∞`, summation proves (F5)"). -/
lemma mc_capSum (hd : 2 ≤ d) (L : ℕ) :
    ∑ ℓ ∈ range L, ((ℓ : ℝ) + 1) * midCap d ℓ ≤ 160000 := by
  have hx0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  set f : ℕ → ℝ := fun k => ((k : ℝ) + 1) * ((d : ℝ)⁻¹) ^ k with hf
  have hf0 : ∀ k, 0 ≤ f k := fun k => by simp only [hf]; positivity
  have h1 : ∀ ℓ : ℕ, ((ℓ : ℝ) + 1) * midCap d ℓ ≤ 200 * f (ℓ / 200) := by
    intro ℓ
    simp only [midCap, hf]
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hx0 _)
    have : ℓ + 1 ≤ 200 * (ℓ / 200 + 1) := by omega
    exact_mod_cast this
  have hcard : ∀ k, ((range L).filter (fun ℓ => ℓ / 200 = k)).card ≤ 200 := by
    intro k
    calc ((range L).filter (fun ℓ => ℓ / 200 = k)).card ≤ (Finset.Ico (200 * k) (200 * k + 200)).card :=
          Finset.card_le_card fun ℓ hℓ => by
            simp only [Finset.mem_filter, Finset.mem_range] at hℓ
            simp only [Finset.mem_Ico]; omega
      _ = 200 := by simp
  have hfib := Finset.sum_fiberwise_of_maps_to' (s := range L) (t := range L) (g := fun ℓ => ℓ / 200)
    (fun ℓ hℓ => by simp only [Finset.mem_range] at hℓ ⊢; omega) f
  calc ∑ ℓ ∈ range L, ((ℓ : ℝ) + 1) * midCap d ℓ ≤ ∑ ℓ ∈ range L, 200 * f (ℓ / 200) :=
        Finset.sum_le_sum fun ℓ _ => h1 ℓ
    _ = 200 * ∑ k ∈ range L, ∑ ℓ ∈ (range L).filter (fun ℓ => ℓ / 200 = k), f k := by
        rw [← Finset.mul_sum, hfib]
    _ = 200 * ∑ k ∈ range L, (((range L).filter (fun ℓ => ℓ / 200 = k)).card : ℝ) * f k := by
        congr 1; refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 200 * ∑ k ∈ range L, 200 * f k := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by norm_num)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard k) (hf0 k)
    _ = 40000 * ∑ k ∈ range L, ((k : ℝ) + 1) * ((d : ℝ)⁻¹) ^ k := by
        rw [← Finset.mul_sum]; ring
    _ ≤ 40000 * 4 := mul_le_mul_of_nonneg_left (SCPos0.sum_succ_inv_pow_le hd L) (by norm_num)
    _ = 160000 := by norm_num

end capsum

section lse

/-- Log-sum-exp over `ℓ < n`, `h ≤ n`: a soft maximum with `e^{lse} = 1 + Σ e^{f}`. -/
noncomputable def lse (n : ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  Real.log (1 + ∑ ℓ ∈ range n, ∑ h ∈ range (n + 1), Real.exp (f ℓ h))

lemma lse_arg_pos (n : ℕ) (f : ℕ → ℕ → ℝ) :
    0 < 1 + ∑ ℓ ∈ range n, ∑ h ∈ range (n + 1), Real.exp (f ℓ h) := by
  have : 0 ≤ ∑ ℓ ∈ range n, ∑ h ∈ range (n + 1), Real.exp (f ℓ h) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  linarith

lemma lse_nonneg (n : ℕ) (f : ℕ → ℕ → ℝ) : 0 ≤ lse n f := by
  unfold lse
  refine Real.log_nonneg ?_
  have : 0 ≤ ∑ ℓ ∈ range n, ∑ h ∈ range (n + 1), Real.exp (f ℓ h) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  linarith

lemma le_lse {n ℓ h : ℕ} (f : ℕ → ℕ → ℝ) (hℓ : ℓ < n) (hh : h ≤ n) : f ℓ h ≤ lse n f := by
  have h1 : Real.exp (f ℓ h) ≤ ∑ h' ∈ range (n + 1), Real.exp (f ℓ h') :=
    Finset.single_le_sum (f := fun h' => Real.exp (f ℓ h')) (fun _ _ => (Real.exp_pos _).le)
      (Finset.mem_range.2 (by omega))
  have h2 : ∑ h' ∈ range (n + 1), Real.exp (f ℓ h') ≤
      ∑ ℓ' ∈ range n, ∑ h' ∈ range (n + 1), Real.exp (f ℓ' h') :=
    Finset.single_le_sum (f := fun ℓ' => ∑ h' ∈ range (n + 1), Real.exp (f ℓ' h'))
      (fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (Finset.mem_range.2 hℓ)
  calc f ℓ h = Real.log (Real.exp (f ℓ h)) := (Real.log_exp _).symm
    _ ≤ lse n f := Real.log_le_log (Real.exp_pos _) (by linarith)

lemma exp_lse (n : ℕ) (f : ℕ → ℕ → ℝ) :
    Real.exp (lse n f) = 1 + ∑ ℓ ∈ range n, ∑ h ∈ range (n + 1), Real.exp (f ℓ h) :=
  Real.exp_log (lse_arg_pos n f)

end lse

section lhs

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (G : SimpleGraph V)

/-- The forward normalized error `(Σ(Y−(e−1)p))/((b'+1)M_ℓ)` on a path. -/
noncomputable def xf (d K ℓ h : ℕ) (L : List V) : ℝ :=
  pathRes (ℓ - ℓ / 2) (mcRf G d K h ℓ) (mcQf G d K h ℓ) L /
    ((((ℓ - ℓ / 2 : ℕ) : ℝ) + 1) * midCap d ℓ)

/-- The reversed normalized error `(Σ(Y−(e−1)p))/((a+1)M_ℓ)` on a reversed path. -/
noncomputable def xr (d K ℓ h : ℕ) (L : List V) : ℝ :=
  pathRes (ℓ / 2) (mcRr G d K h ℓ) (mcQr G d K h ℓ) L / ((((ℓ / 2 : ℕ) : ℝ) + 1) * midCap d ℓ)

lemma mc_e1 : 0 ≤ Real.exp 1 - 1 ∧ Real.exp 1 - 1 ≤ 2 := by
  have h1 := Real.exp_one_lt_three
  have h2 : 1 ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  constructor <;> linarith

/-- **(F5) on one prefix, deterministic part**: the left side of (F5) is bounded by the normalized
errors of the two comparisons (each `≤` its log-sum-exp maximum) plus `(e−1)²` times the right side
of (F5) at the centers `c < t`. -/
lemma mc_lhs_bound (hd : 2 ≤ d) (K h n : ℕ) (hh : h ≤ n) (l : List V) (hln : l.length ≤ n)
    (hlV : l.length ≤ Fintype.card V) :
    midLHS G d K h l ≤
      160000 * (lse n (fun ℓ h' => xf G d K ℓ h' l) +
        2 * lse n (fun ℓ h' => xr G d K ℓ h' l.reverse.dropLast)) +
      4 * ∑ c ∈ range (l.length - 1), optF (midP G d K h) l.reverse[c]? := by
  set Φf := lse n (fun ℓ h' => xf G d K ℓ h' l) with hΦf
  set Ψr := lse n (fun ℓ h' => xr G d K ℓ h' l.reverse.dropLast) with hΨr
  have hΦf0 : 0 ≤ Φf := lse_nonneg _ _
  have hΨr0 : 0 ≤ Ψr := lse_nonneg _ _
  obtain ⟨he0, he2⟩ := mc_e1
  set S := (range l.length).filter (fun ℓ => 1 ≤ ℓ) with hS
  have hper : ∀ ℓ ∈ S, ∑ i ∈ range (l.length - ℓ), midF G d K h (ivl l i ℓ) ≤
      ((ℓ : ℝ) + 1) * midCap d ℓ * Φf + 2 * (((ℓ : ℝ) + 1) * midCap d ℓ * Ψr) +
        4 * ∑ c ∈ range (l.length - 1), optF (midPl G d K h ℓ) l.reverse[c]? := by
    intro ℓ hℓS
    obtain ⟨hℓl, hℓ1⟩ := Finset.mem_filter.1 hℓS
    have hℓl' : ℓ < l.length := Finset.mem_range.1 hℓl
    have hM := midCap_pos hd ℓ
    -- forward comparison
    have hf := mc_fwd_conv G (d := d) K h ℓ l
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hf
    have hfx : pathRes (ℓ - ℓ / 2) (mcRf G d K h ℓ) (mcQf G d K h ℓ) l ≤
        ((ℓ : ℝ) + 1) * midCap d ℓ * Φf := by
      have e1 : pathRes (ℓ - ℓ / 2) (mcRf G d K h ℓ) (mcQf G d K h ℓ) l =
          ((((ℓ - ℓ / 2 : ℕ) : ℝ) + 1) * midCap d ℓ) * xf G d K ℓ h l := by
        unfold xf; field_simp
      have e2 : xf G d K ℓ h l ≤ Φf :=
        le_lse (fun ℓ' h' => xf G d K ℓ' h' l) (by omega) hh
      have e3 : (((ℓ - ℓ / 2 : ℕ) : ℝ) + 1) * midCap d ℓ ≤ ((ℓ : ℝ) + 1) * midCap d ℓ := by
        refine mul_le_mul_of_nonneg_right ?_ hM.le
        have : ((ℓ - ℓ / 2 : ℕ) : ℝ) ≤ ℓ := by exact_mod_cast Nat.sub_le ℓ (ℓ / 2)
        linarith
      rw [e1]
      calc ((((ℓ - ℓ / 2 : ℕ) : ℝ) + 1) * midCap d ℓ) * xf G d K ℓ h l
          ≤ ((((ℓ - ℓ / 2 : ℕ) : ℝ) + 1) * midCap d ℓ) * Φf :=
            mul_le_mul_of_nonneg_left e2 (by positivity)
        _ ≤ ((ℓ : ℝ) + 1) * midCap d ℓ * Φf := mul_le_mul_of_nonneg_right e3 hΦf0
    -- shift of the centers
    have hU : ∑ i ∈ range (l.length - ℓ), midU G d K h ℓ (ivl l i (ℓ / 2)) ≤
        ∑ c ∈ (range (l.length - 1)).filter (fun c => ℓ / 2 ≤ c),
          midU G d K h ℓ (ivl l (c - ℓ / 2) (ℓ / 2)) := by
      have hre : ∑ c ∈ (range (l.length - 1)).filter (fun c => ℓ / 2 ≤ c),
          midU G d K h ℓ (ivl l (c - ℓ / 2) (ℓ / 2)) =
          ∑ i ∈ range (l.length - 1 - ℓ / 2), midU G d K h ℓ (ivl l i (ℓ / 2)) := by
        refine Finset.sum_nbij' (fun c => c - ℓ / 2) (fun i => i + ℓ / 2) ?_ ?_ ?_ ?_ ?_
        · intro c hc; simp only [Finset.mem_filter, Finset.mem_range, Finset.coe_filter] at hc ⊢
          omega
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_range, Finset.coe_range,
            Finset.coe_filter] at hi ⊢; omega
        · intro c hc; simp only [Finset.mem_filter, Finset.mem_range, Finset.coe_filter] at hc
          omega
        · intro i _; simp
        · intro c _; rfl
      rw [hre]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => midU_nonneg G hd K h ℓ _
      intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
    -- reversed comparison
    have hr := mc_rev_conv G (d := d) K h ℓ l
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hr
    have hrx : pathRes (ℓ / 2) (mcRr G d K h ℓ) (mcQr G d K h ℓ) l.reverse.dropLast ≤
        ((ℓ : ℝ) + 1) * midCap d ℓ * Ψr := by
      have e1 : pathRes (ℓ / 2) (mcRr G d K h ℓ) (mcQr G d K h ℓ) l.reverse.dropLast =
          ((((ℓ / 2 : ℕ) : ℝ) + 1) * midCap d ℓ) * xr G d K ℓ h l.reverse.dropLast := by
        unfold xr; field_simp
      have e2 : xr G d K ℓ h l.reverse.dropLast ≤ Ψr :=
        le_lse (fun ℓ' h' => xr G d K ℓ' h' l.reverse.dropLast) (by omega) hh
      have e3 : (((ℓ / 2 : ℕ) : ℝ) + 1) * midCap d ℓ ≤ ((ℓ : ℝ) + 1) * midCap d ℓ := by
        refine mul_le_mul_of_nonneg_right ?_ hM.le
        have : ((ℓ / 2 : ℕ) : ℝ) ≤ ℓ := by exact_mod_cast Nat.div_le_self ℓ 2
        linarith
      rw [e1]
      calc ((((ℓ / 2 : ℕ) : ℝ) + 1) * midCap d ℓ) * xr G d K ℓ h l.reverse.dropLast
          ≤ ((((ℓ / 2 : ℕ) : ℝ) + 1) * midCap d ℓ) * Ψr :=
            mul_le_mul_of_nonneg_left e2 (by positivity)
        _ ≤ ((ℓ : ℝ) + 1) * midCap d ℓ * Ψr := mul_le_mul_of_nonneg_right e3 hΨr0
    have hopt0 : ∀ c : ℕ, 0 ≤ optF (midPl G d K h ℓ) l.reverse[c]? :=
      fun c => optF_nonneg (fun v => midPl_nonneg G hd K h ℓ v) _
    have hsub : ∑ c ∈ (range (l.length - 1)).filter (fun c => ℓ / 2 ≤ c),
        optF (midPl G d K h ℓ) l.reverse[c]? ≤
        ∑ c ∈ range (l.length - 1), optF (midPl G d K h ℓ) l.reverse[c]? :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun c _ _ => hopt0 c
    have hO0 : 0 ≤ ∑ c ∈ range (l.length - 1), optF (midPl G d K h ℓ) l.reverse[c]? :=
      Finset.sum_nonneg fun c _ => hopt0 c
    have hPs0 : 0 ≤ ((ℓ : ℝ) + 1) * midCap d ℓ * Ψr := by positivity
    -- combine
    have hUb : ∑ i ∈ range (l.length - ℓ), midU G d K h ℓ (ivl l i (ℓ / 2)) ≤
        ((ℓ : ℝ) + 1) * midCap d ℓ * Ψr + (Real.exp 1 - 1) *
          ∑ c ∈ range (l.length - 1), optF (midPl G d K h ℓ) l.reverse[c]? := by
      have := mul_le_mul_of_nonneg_left hsub he0
      linarith
    have hU0 : 0 ≤ ∑ i ∈ range (l.length - ℓ), midU G d K h ℓ (ivl l i (ℓ / 2)) :=
      Finset.sum_nonneg fun _ _ => midU_nonneg G hd K h ℓ _
    have k1 : (Real.exp 1 - 1) * ∑ i ∈ range (l.length - ℓ), midU G d K h ℓ (ivl l i (ℓ / 2)) ≤
        2 * (((ℓ : ℝ) + 1) * midCap d ℓ * Ψr) + 4 *
          ∑ c ∈ range (l.length - 1), optF (midPl G d K h ℓ) l.reverse[c]? := by
      calc (Real.exp 1 - 1) * ∑ i ∈ range (l.length - ℓ), midU G d K h ℓ (ivl l i (ℓ / 2))
          ≤ (Real.exp 1 - 1) * (((ℓ : ℝ) + 1) * midCap d ℓ * Ψr + (Real.exp 1 - 1) *
            ∑ c ∈ range (l.length - 1), optF (midPl G d K h ℓ) l.reverse[c]?) :=
            mul_le_mul_of_nonneg_left hUb he0
        _ = (Real.exp 1 - 1) * (((ℓ : ℝ) + 1) * midCap d ℓ * Ψr) + (Real.exp 1 - 1) ^ 2 *
            ∑ c ∈ range (l.length - 1), optF (midPl G d K h ℓ) l.reverse[c]? := by ring
        _ ≤ 2 * (((ℓ : ℝ) + 1) * midCap d ℓ * Ψr) + 4 *
            ∑ c ∈ range (l.length - 1), optF (midPl G d K h ℓ) l.reverse[c]? := by
            have q1 := mul_le_mul_of_nonneg_right he2 hPs0
            have q2 : (Real.exp 1 - 1) ^ 2 ≤ 4 := by nlinarith
            have q3 := mul_le_mul_of_nonneg_right q2 hO0
            linarith
    linarith
  -- sum over `ℓ`
  have hcap : ∑ ℓ ∈ S, ((ℓ : ℝ) + 1) * midCap d ℓ ≤ 160000 :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun ℓ _ _ => mul_nonneg (by positivity) (midCap_pos hd ℓ).le) (mc_capSum hd l.length)
  have hP : ∀ c : ℕ, ∑ ℓ ∈ S, optF (midPl G d K h ℓ) l.reverse[c]? ≤
      optF (midP G d K h) l.reverse[c]? := by
    intro c
    rw [optF_sum]
    refine optF_mono (fun v => ?_) _
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun ℓ _ _ => midPl_nonneg G hd K h ℓ v
    intro ℓ hℓ
    simp only [hS, Finset.mem_filter, Finset.mem_range] at hℓ ⊢
    omega
  unfold midLHS
  rw [← hS]
  calc ∑ ℓ ∈ S, ∑ i ∈ range (l.length - ℓ), midF G d K h (ivl l i ℓ)
      ≤ ∑ ℓ ∈ S, (((ℓ : ℝ) + 1) * midCap d ℓ * Φf + 2 * (((ℓ : ℝ) + 1) * midCap d ℓ * Ψr) +
          4 * ∑ c ∈ range (l.length - 1), optF (midPl G d K h ℓ) l.reverse[c]?) :=
        Finset.sum_le_sum hper
    _ = (∑ ℓ ∈ S, ((ℓ : ℝ) + 1) * midCap d ℓ) * (Φf + 2 * Ψr) +
          4 * ∑ c ∈ range (l.length - 1), ∑ ℓ ∈ S, optF (midPl G d K h ℓ) l.reverse[c]? := by
        have hX : ∑ ℓ ∈ S, ((ℓ : ℝ) + 1) * midCap d ℓ * Φf =
            (∑ ℓ ∈ S, ((ℓ : ℝ) + 1) * midCap d ℓ) * Φf := (Finset.sum_mul _ _ _).symm
        have hY : ∑ ℓ ∈ S, 2 * (((ℓ : ℝ) + 1) * midCap d ℓ * Ψr) =
            2 * ((∑ ℓ ∈ S, ((ℓ : ℝ) + 1) * midCap d ℓ) * Ψr) := by
          rw [← Finset.mul_sum, ← Finset.sum_mul]
        have hZ : ∑ ℓ ∈ S, 4 * ∑ c ∈ range (l.length - 1), optF (midPl G d K h ℓ) l.reverse[c]? =
            4 * ∑ c ∈ range (l.length - 1), ∑ ℓ ∈ S, optF (midPl G d K h ℓ) l.reverse[c]? := by
          rw [← Finset.mul_sum, Finset.sum_comm]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hX, hY, hZ]
        ring
    _ ≤ 160000 * (Φf + 2 * Ψr) +
          4 * ∑ c ∈ range (l.length - 1), optF (midP G d K h) l.reverse[c]? := by
        refine add_le_add (mul_le_mul_of_nonneg_right hcap (by positivity))
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => hP c) (by norm_num))

end lhs


/-! ## Charges: maxima over prefixes, the cycle charge, exponential moments -/

section charges

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- The total nominal mass is one (as `CritTree.sum_mass`, `ScaleDampNeg`). -/
lemma mc_sum_mass (hd : 2 ≤ d) (t : ℕ) : ∑ _w : Word d t, mass d t = 1 := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin]
  unfold mass
  have hc : Fintype.card (Letter d) = d.factorial * d := by
    simp [Fintype.card_prod, Fintype.card_perm]
  rw [hc]
  have : (0 : ℝ) < ((d.factorial * d : ℕ) : ℝ) := by
    have : 0 < d.factorial * d := Nat.mul_pos (Nat.factorial_pos d) (by omega)
    exact_mod_cast this
  push_cast
  rw [← mul_pow, mul_inv_cancel₀ (by push_cast at this; exact this.ne'), one_pow]

/-- `F ≤ liveMax F` at a live history (as `le_liveMax`, `ScaleMain`). -/
lemma mc_le_liveMax (live : LiveP d) (F : Fn d) :
    ∀ (t : ℕ) (w : Word d t), live t w → F t w ≤ liveMax live F t w
  | 0, w, h => by
    show F 0 w ≤ liveMaxFrom live 0 F 0 w
    rw [liveMaxFrom, if_pos ⟨rfl, h⟩]
    exact le_max_right _ _
  | t + 1, w, h => by
    show F (t + 1) w ≤ liveMaxFrom live 0 F (t + 1) w
    rw [liveMaxFrom, if_pos ⟨Nat.zero_le _, h⟩]
    exact le_max_right _ _

lemma mc_liveMax_nonneg (live : LiveP d) (F : Fn d) :
    ∀ (t : ℕ) (w : Word d t), 0 ≤ liveMax live F t w
  | 0, w => by
    show 0 ≤ liveMaxFrom live 0 F 0 w
    simp only [liveMaxFrom]
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  | t + 1, w => by
    show 0 ≤ liveMaxFrom live 0 F (t + 1) w
    simp only [liveMaxFrom]
    split_ifs
    · exact le_trans (mc_liveMax_nonneg live F t _) (le_max_left _ _)
    · exact mc_liveMax_nonneg live F t _

/-- A running maximum at horizon `N` dominates the functional at every live prefix. -/
lemma mc_le_liveMax_pre (live : LiveP d) (F : Fn d) : ∀ (N : ℕ) (w : Word d N) (t : ℕ)
    (ht : t ≤ N), live t (wpre w t ht) → F t (wpre w t ht) ≤ liveMax live F N w
  | 0, w, t, ht, hl => by
    obtain rfl : t = 0 := by omega
    rw [barePath_wpre_self w ht] at hl ⊢
    exact mc_le_liveMax live F 0 w hl
  | N + 1, w, t, ht, hl => by
    rcases Nat.lt_or_ge t (N + 1) with hlt | hge
    · rw [barePath_wpre_tail w t ht (by omega)] at hl ⊢
      refine (mc_le_liveMax_pre live F N (Fin.tail w) t (by omega) hl).trans ?_
      show liveMaxFrom live 0 F N (Fin.tail w) ≤ liveMaxFrom live 0 F (N + 1) w
      rw [liveMaxFrom]
      split_ifs
      · exact le_max_left _ _
      · exact le_rfl
    · obtain rfl : t = N + 1 := by omega
      rw [barePath_wpre_self w ht] at hl ⊢
      exact mc_le_liveMax live F (N + 1) w hl

/-- Cumulative sums of nonnegative charges grow with the horizon. -/
lemma mc_cumSum_pre (live : LiveP d) (a : Fn d) (ha : ∀ t w, 0 ≤ a t w) :
    ∀ (N : ℕ) (w : Word d N) (t : ℕ) (ht : t ≤ N), cumSum live a t (wpre w t ht) ≤ cumSum live a N w
  | 0, w, t, ht => by
    obtain rfl : t = 0 := by omega
    rw [barePath_wpre_self w ht]
  | N + 1, w, t, ht => by
    rcases Nat.lt_or_ge t (N + 1) with hlt | hge
    · rw [barePath_wpre_tail w t ht (by omega)]
      refine (mc_cumSum_pre live a ha N (Fin.tail w) t (by omega)).trans ?_
      show cumSum live a N (Fin.tail w) ≤ cumSum live a (N + 1) w
      rw [cumSum]
      refine le_add_of_nonneg_right ?_
      split_ifs
      · exact ha _ _
      · exact le_rfl
    · obtain rfl : t = N + 1 := by omega
      rw [barePath_wpre_self w ht]

lemma mc_cycleSum_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : 0 ≤ cycleSum G d v := by
  unfold cycleSum
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ => mul_nonneg
    (inv_nonneg.2 (Nat.cast_nonneg _)) (greenTail_nonneg G d 2 u v))

lemma mc_cycleCharge_nonneg (P : DirectedProblem V d) : ∀ t (w : Word d t),
    0 ≤ P.bareCycleCharge t w := by
  intro t w
  unfold DirectedProblem.bareCycleCharge
  split
  · exact mc_cycleSum_nonneg _ _
  · exact le_rfl

/-- On a bare-live history, the cycle charge accumulated so far is `Σ_{c<t} D(v_c)`. -/
lemma mc_cumSum_cyc (P : DirectedProblem V d) : ∀ (t : ℕ) (u : Word d t),
    (P.bareRun u).isSome = true →
    cumSum P.bareLiveP P.bareCycleCharge t u =
      ∑ c ∈ range t, optF (cycleSum P.GS d) (barePath P u).reverse[c]?
  | 0, u, _ => by simp [cumSum]
  | t + 1, u, hu => by
    have htl := barePath_wpre_tail_live P u hu
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 htl
    obtain ⟨bs', hbs'⟩ := Option.isSome_iff_exists.1 hu
    obtain ⟨-, hlen, hhead, -⟩ := bare_path_mass_spec P (Fin.tail u) bs hbs
    have hbp : barePath P u = bs'.cur :: barePath P (Fin.tail u) := by
      simp only [barePath, hbs']
    rw [cumSum, mc_cumSum_cyc P t (Fin.tail u) htl, Finset.sum_range_succ]
    have hlive : P.bareLiveP t (Fin.tail u) := htl
    rw [if_pos hlive]
    have hrev : ∀ c, c < t + 1 → (barePath P u).reverse[c]? = (barePath P (Fin.tail u)).reverse[c]? := by
      intro c hc
      rw [hbp, List.reverse_cons, List.getElem?_append_left (by rw [List.length_reverse, hlen]; omega)]
    congr 1
    · exact Finset.sum_congr rfl fun c hc => by rw [hrev c (by simp at hc; omega)]
    · rw [hrev t (by omega), List.getElem?_reverse (by rw [hlen]; omega), hlen,
        show t + 1 - 1 - t = 0 by omega, ← List.head?_eq_getElem?, hhead]
      simp only [optF, DirectedProblem.bareCycleCharge, hbs]

/-- The exponential moment of a log-sum-exp maximum of normalized errors. -/
lemma mc_lse_moment (hd : 2 ≤ d) (Q : DirectedProblem V d) (f : ℕ → ℕ → List V → ℝ) (n : ℕ)
    (hf : ∀ ℓ h T, ∑ w : Word d T, (if (Q.bareRun w).isSome then
      mass d T * Real.exp (f ℓ h (barePath Q w)) else 0) ≤ 1) (T : ℕ) :
    ∑ w : Word d T, (if (Q.bareRun w).isSome then
      mass d T * Real.exp (1 * lse n (fun ℓ h => f ℓ h (barePath Q w))) else 0) ≤
      1 + (n : ℝ) * ((n : ℝ) + 1) := by
  have hm : (0 : ℝ) ≤ mass d T := by unfold mass; positivity
  have hpt : ∀ w : Word d T, (if (Q.bareRun w).isSome then
      mass d T * Real.exp (1 * lse n (fun ℓ h => f ℓ h (barePath Q w))) else 0) =
      (if (Q.bareRun w).isSome then mass d T else 0) +
        ∑ ℓ ∈ range n, ∑ h ∈ range (n + 1), (if (Q.bareRun w).isSome then
          mass d T * Real.exp (f ℓ h (barePath Q w)) else 0) := by
    intro w
    split_ifs
    · rw [one_mul, exp_lse, mul_add, mul_one, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun ℓ _ => by rw [Finset.mul_sum]
    · simp
  rw [Finset.sum_congr rfl fun w _ => hpt w, Finset.sum_add_distrib, Finset.sum_comm]
  have h1 : ∑ w : Word d T, (if (Q.bareRun w).isSome then mass d T else 0) ≤ 1 := by
    calc ∑ w : Word d T, (if (Q.bareRun w).isSome then mass d T else 0)
        ≤ ∑ _w : Word d T, mass d T := Finset.sum_le_sum fun w _ => by split_ifs <;> linarith
      _ = 1 := mc_sum_mass hd T
  have h2 : ∑ ℓ ∈ range n, ∑ w : Word d T, ∑ h ∈ range (n + 1), (if (Q.bareRun w).isSome then
      mass d T * Real.exp (f ℓ h (barePath Q w)) else 0) ≤ (n : ℝ) * ((n : ℝ) + 1) := by
    calc _ ≤ ∑ _ℓ ∈ range n, ∑ _h ∈ range (n + 1), (1 : ℝ) := by
          refine Finset.sum_le_sum fun ℓ _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_le_sum fun h _ => hf ℓ h T
      _ = (n : ℝ) * ((n : ℝ) + 1) := by simp; ring
  linarith

/-- `e · X ≤ (2n+2)^5` when `X ≤ 2(n+1)^4`. -/
lemma mc_poly5 (n : ℕ) (X : ℝ) (hX : X ≤ 2 * ((n : ℝ) + 1) ^ 4) :
    Real.exp 1 * X ≤ (2 * (n : ℝ) + 2) ^ (5 : ℝ) := by
  have he : Real.exp 1 < 3 := Real.exp_one_lt_three
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h45 : ((n : ℝ) + 1) ^ 4 ≤ ((n : ℝ) + 1) ^ 5 :=
    pow_le_pow_right₀ (by linarith) (by norm_num)
  have h4 : 0 ≤ ((n : ℝ) + 1) ^ 4 := by positivity
  have e5 : (2 * (n : ℝ) + 2) ^ 5 = 32 * ((n : ℝ) + 1) ^ 5 := by ring
  rw [e5]
  by_cases hXn : X ≤ 0
  · have : Real.exp 1 * X ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos 1).le hXn
    nlinarith
  · push Not at hXn
    have h1 : Real.exp 1 * X ≤ 3 * X := mul_le_mul_of_nonneg_right he.le hXn.le
    nlinarith

end charges


/-! ## The reduction of [F-MID] to MID-EAR and MID-UNCAP -/

section assembly

lemma mc_final_arith {A B C CB H : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C) (hCB : 0 ≤ CB)
    (hH : 1 ≤ H) :
    160000 * (A + 2 * B) + 4 * (CB * H * C) ≤ (320000 + 4 * CB) * H * (A + B + C) := by
  have h1 : 320000 * (A + B + C) ≤ 320000 * H * (A + B + C) := by
    have : 0 ≤ A + B + C := by linarith
    nlinarith
  have h2 : 4 * (CB * H * C) ≤ 4 * CB * H * (A + B + C) := by
    have : 0 ≤ CB * H * (A + B) := by
      have : 0 ≤ H := by linarith
      have : 0 ≤ A + B := by linarith
      positivity
    nlinarith
  nlinarith

/-- **[F-MID] from the two deterministic sub-lemmas** (forest.md §2.2). The probabilistic content
of (F5) is proved here: the forward comparison at the centers (`residue_class_ineq` with
[ROUTE-MASS]), the reversed comparison (`residue_class_ineq` for every reversed problem, transferred
by [REV-CHARGE] `rev_charge_proof`), maxima over `ℓ, h ≤ n` (log-sum-exp) and over prefixes
([PREF-MAX]), and the cycle charge (`bareCycle_unif`, `isCharge_of_unifRem`). -/
theorem mid_of_parts {d : ℕ} (hd : 2 ≤ d) (C₂ : ℝ) (hC₂ : 0 ≤ C₂) (hA : MidEarStmt d)
    (hB : MidUncapStmt d) (H_cond_path_mass : RouteMassStmt d) (H_pref_max : PrefMaxStmt d) :
    Charged d (extAdm d) (fun h => (h : ℝ) + 1) (midQ d C₂) := by
  obtain ⟨CA, hCA0, hCA⟩ := hA C₂ hC₂
  obtain ⟨CB, hCB0, hCB⟩ := hB (⌈C₂⌉₊ + 1)
  obtain ⟨Ccyc, hcyc⟩ := DirectedProblem.bareCycle_unif hd
  set K : ℕ := ⌈C₂⌉₊ + 1 with hK
  set M : ℝ := max Ccyc 1 with hMdef
  have hM0 : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨min (min 1 1 / 2) (1 / (2 * M)) / 2, max (max 5 5) (1 + 1 / (2 * M * Real.log 2)),
    CA * (320000 + 4 * CB), by positivity, by positivity, ?_⟩
  intro V _ _ P n hn N
  have hm : ∀ T, (0 : ℝ) ≤ mass d T := fun T => by unfold mass; positivity
  have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hSn : (P.S.card : ℝ) ≤ n := by exact_mod_cast hn
  have hS0 : (0 : ℝ) ≤ P.S.card := Nat.cast_nonneg _
  have hpoly : (0 : ℝ) ≤ 1 + (n : ℝ) * ((n : ℝ) + 1) := by positivity
  -- the forward functional
  set Φf : List V → ℝ := fun L => lse n (fun ℓ h => xf P.GS d K ℓ h L) with hΦf
  have hΦf0 : ∀ L, 0 ≤ Φf L := fun L => lse_nonneg _ _
  have hfwd : ∀ ℓ h T, ∑ w : Word d T, (if (P.bareRun w).isSome then
      mass d T * Real.exp (xf P.GS d K ℓ h (barePath P w)) else 0) ≤ 1 := fun ℓ h T =>
    mc_residue hd P (ℓ - ℓ / 2) (midCap_pos hd ℓ) (mcRf P.GS d K h ℓ) (mcQf P.GS d K h ℓ)
      (mcRf_nonneg P.GS hd K h ℓ) (mcRf_le P.GS hd K h ℓ)
      (fun _ u hu => mc_fwd_core P.GS hd H_cond_path_mass P K h ℓ u hu) T
  have hFmom : ∀ T, ∑ w : Word d T, (if (P.bareRun w).isSome then
      mass d T * Real.exp (1 * Φf (barePath P w)) else 0) ≤ 1 + (n : ℝ) * ((n : ℝ) + 1) :=
    fun T => mc_lse_moment hd P (fun ℓ h L => xf P.GS d K ℓ h L) n hfwd T
  have hPf := H_pref_max P Φf zero_le_one hΦf0 hFmom N
  -- the reversed functional
  set Ψ : DirectedProblem V d → List V → ℝ := fun _ L => lse n (fun ℓ h => xr P.GS d K ℓ h L)
    with hΨ
  have hrev : ∀ (Q : DirectedProblem V d) ℓ h T, ∑ w : Word d T, (if (Q.bareRun w).isSome then
      mass d T * Real.exp (xr P.GS d K ℓ h (barePath Q w)) else 0) ≤ 1 := fun Q ℓ h T =>
    mc_residue hd Q (ℓ / 2) (midCap_pos hd ℓ) (mcRr P.GS d K h ℓ) (mcQr P.GS d K h ℓ)
      (mcRr_nonneg P.GS hd K h ℓ) (mcRr_le P.GS hd K h ℓ)
      (fun _ u hu => mc_rev_core P.GS H_cond_path_mass Q K h ℓ hd u hu) T
  have hKr : ∀ (Q : DirectedProblem V d) (T : ℕ), ∑ w : Word d T, (if (Q.bareRun w).isSome then
      mass d T * Real.exp (1 * Ψ Q (barePath Q w)) else 0) ≤ 1 + (n : ℝ) * ((n : ℝ) + 1) :=
    fun Q T => mc_lse_moment hd Q (fun ℓ h L => xr P.GS d K ℓ h L) n (hrev Q) T
  set K' : ℝ := 1 + (d : ℝ)⁻¹ * (((d : ℝ) + 1) * P.S.card) * (1 + (n : ℝ) * ((n : ℝ) + 1))
    with hK'
  have hrevPsi0 : ∀ L, 0 ≤ revPsi P Ψ L := by
    intro L
    match L with
    | [] => exact le_rfl
    | [_] => exact le_rfl
    | v :: u :: rest =>
      simp only [revPsi]
      split_ifs
      · exact lse_nonneg _ _
      · exact le_rfl
  have hK'0 : 0 ≤ (d : ℝ)⁻¹ * (((d : ℝ) + 1) * P.S.card) * (1 + (n : ℝ) * ((n : ℝ) + 1)) := by
    positivity
  have hRmom : ∀ T, ∑ w : Word d T, (if (P.bareRun w).isSome then
      mass d T * Real.exp (1 * revPsi P Ψ (barePath P w)) else 0) ≤ K' := by
    intro T
    cases T with
    | zero =>
      calc ∑ w : Word d 0, (if (P.bareRun w).isSome then
            mass d 0 * Real.exp (1 * revPsi P Ψ (barePath P w)) else 0)
          ≤ ∑ _w : Word d 0, mass d 0 := by
            refine Finset.sum_le_sum fun w _ => ?_
            have hb : barePath P w = [P.root] := rfl
            have hr : revPsi P Ψ [P.root] = 0 := rfl
            rw [hb, hr, mul_zero, Real.exp_zero, mul_one]
            split_ifs
            · exact le_rfl
            · exact hm 0
        _ = 1 := mc_sum_mass hd 0
        _ ≤ K' := by linarith
    | succ T => exact (rev_charge_proof P hd Ψ hKr T).trans (by linarith)
  have hPr := H_pref_max P (revPsi P Ψ) zero_le_one hrevPsi0 hRmom N
  -- the three charges
  set Zf : Word d N → ℝ := fun w => 1 + liveMax P.bareLiveP (fun _ w' => Φf (barePath P w')) N w
    with hZfdef
  set Zr : Word d N → ℝ :=
    fun w => 1 + liveMax P.bareLiveP (fun _ w' => revPsi P Ψ (barePath P w')) N w with hZrdef
  set Zc : Word d N → ℝ := fun w => 1 + cumSum P.bareLiveP P.bareCycleCharge N w with hZcdef
  have hZf1 : ∀ w, 1 ≤ Zf w := fun w => by
    have := mc_liveMax_nonneg P.bareLiveP (fun _ w' => Φf (barePath P w')) N w
    simp only [hZfdef]; linarith
  have hZr1 : ∀ w, 1 ≤ Zr w := fun w => by
    have := mc_liveMax_nonneg P.bareLiveP (fun _ w' => revPsi P Ψ (barePath P w')) N w
    simp only [hZrdef]; linarith
  have hexp : ∀ (F : Word d N → ℝ), ∑ w : Word d N, mass d N * Real.exp (1 * (1 + F w)) =
      Real.exp 1 * ∑ w : Word d N, mass d N * Real.exp (1 * F w) := by
    intro F
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [one_mul, one_mul, Real.exp_add]; ring
  have hZf : IsCharge d N n 1 5 Zf := by
    refine ⟨hZf1, ?_⟩
    rw [hZfdef, hexp]
    refine (mul_le_mul_of_nonneg_left hPf (Real.exp_pos 1).le).trans (mc_poly5 n _ ?_)
    have : (P.S.card : ℝ) * (1 + (n : ℝ) * ((n : ℝ) + 1)) ≤ n * (1 + (n : ℝ) * ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right hSn hpoly
    have e4 : ((n : ℝ) + 1) ^ 4 = (n : ℝ) ^ 4 + 4 * (n : ℝ) ^ 3 + 6 * (n : ℝ) ^ 2 + 4 * n + 1 := by
      ring
    have e3 : (n : ℝ) * (1 + (n : ℝ) * ((n : ℝ) + 1)) = n + (n : ℝ) ^ 2 + (n : ℝ) ^ 3 := by ring
    nlinarith [pow_nonneg hnn 2, pow_nonneg hnn 3, pow_nonneg hnn 4]
  have hZr : IsCharge d N n 1 5 Zr := by
    refine ⟨hZr1, ?_⟩
    rw [hZrdef, hexp]
    refine (mul_le_mul_of_nonneg_left hPr (Real.exp_pos 1).le).trans (mc_poly5 n _ ?_)
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hdd : (d : ℝ)⁻¹ * ((d : ℝ) + 1) ≤ 3 / 2 := by
      rw [inv_mul_le_iff₀ (by linarith)]; linarith
    have hK'b : K' ≤ 1 + 3 / 2 * n * (1 + (n : ℝ) * ((n : ℝ) + 1)) := by
      have e : (d : ℝ)⁻¹ * (((d : ℝ) + 1) * P.S.card) * (1 + (n : ℝ) * ((n : ℝ) + 1)) =
          ((d : ℝ)⁻¹ * ((d : ℝ) + 1)) * P.S.card * (1 + (n : ℝ) * ((n : ℝ) + 1)) := by ring
      have q1 : ((d : ℝ)⁻¹ * ((d : ℝ) + 1)) * P.S.card ≤ 3 / 2 * n :=
        mul_le_mul hdd hSn hS0 (by norm_num)
      have q2 := mul_le_mul_of_nonneg_right q1 hpoly
      rw [hK']; linarith
    have hK'0' : 0 ≤ K' := by rw [hK']; linarith
    have q3 : (P.S.card : ℝ) * K' ≤ n * K' := mul_le_mul_of_nonneg_right hSn hK'0'
    have q4 : (n : ℝ) * K' ≤ n * (1 + 3 / 2 * n * (1 + (n : ℝ) * ((n : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left hK'b hnn
    have e4 : ((n : ℝ) + 1) ^ 4 = (n : ℝ) ^ 4 + 4 * (n : ℝ) ^ 3 + 6 * (n : ℝ) ^ 2 + 4 * n + 1 := by
      ring
    have e3 : (n : ℝ) * (1 + 3 / 2 * n * (1 + (n : ℝ) * ((n : ℝ) + 1))) =
        n + 3 / 2 * (n : ℝ) ^ 2 + 3 / 2 * (n : ℝ) ^ 3 + 3 / 2 * (n : ℝ) ^ 4 := by ring
    nlinarith [pow_nonneg hnn 2, pow_nonneg hnn 3, pow_nonneg hnn 4]
  have hZc : IsCharge d N n (1 / (2 * M)) (1 + 1 / (2 * M * Real.log 2)) Zc :=
    isCharge_of_unifRem P P.bareCycleCharge (mc_cycleCharge_nonneg P) hM0
      (fun k t w => (hcyc V P k t w).trans (le_max_left _ _)) N n
  have hc1 : (0 : ℝ) < min 1 1 / 2 := by norm_num
  have hc2 : (0 : ℝ) < 1 / (2 * M) := by positivity
  have hZ := isCharge_add hc1 hc2 (isCharge_add one_pos one_pos hZf hZr) hZc
  refine ⟨_, hZ, ?_⟩
  intro w t ht hlive a ha h hh
  beta_reduce
  -- the prefix
  have hlive' : (P.bareRun (wpre w t ht)).isSome = true := hlive
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hlive'
  obtain ⟨hlv, hlen, -, hvis, -⟩ := bare_path_mass_spec P (wpre w t ht) bs hbs
  have hlmem : barePath P (wpre w t ht) ∈ liveSet P.GS P.root := (mem_liveSet P.GS).2 hlv
  have hlS : (barePath P (wpre w t ht)).length ≤ P.S.card := by
    have hsub : (barePath P (wpre w t ht)).toFinset ⊆ P.S := fun x hx =>
      (P.bdc_inv (wpre w t ht) bs hbs).2 ((hvis x).2 (List.mem_toFinset.1 hx))
    rw [← List.toFinset_card_of_nodup hlv.2.1]
    exact Finset.card_le_card hsub
  have hlV : (barePath P (wpre w t ht)).length ≤ Fintype.card V := hlv.2.1.length_le_card
  set l := barePath P (wpre w t ht) with hl
  have hln : l.length ≤ n := hlS.trans hn
  have hn1 : 1 ≤ n := by omega
  set h' := min h n with hh'
  have hh'1 : 1 ≤ h' := le_min hh hn1
  have hh'n : h' ≤ n := min_le_right _ _
  have hh'h : (h' : ℝ) ≤ h := by exact_mod_cast min_le_left h n
  have hA1 : midQ d C₂ V P l a h ≤ CA * midLHS P.GS d K h' l := hCA V P n hn l hlmem a ha h hh
  have hcs0N : 0 ≤ cumSum P.bareLiveP P.bareCycleCharge N w := by
    have := mc_cumSum_pre P.bareLiveP P.bareCycleCharge (mc_cycleCharge_nonneg P) N w 0
      (Nat.zero_le _)
    have h0 : cumSum P.bareLiveP P.bareCycleCharge 0 (wpre w 0 (Nat.zero_le _)) = 0 := rfl
    linarith
  have hZc1 : 1 ≤ Zc w := by simp only [hZcdef]; linarith
  have hh1 : (1 : ℝ) ≤ (h : ℝ) + 1 := by have : (0 : ℝ) ≤ h := Nat.cast_nonneg h; linarith
  have hZf0 := hZf1 w
  have hZr0 := hZr1 w
  have hfin0 : 0 ≤ CA * (320000 + 4 * CB) * ((h : ℝ) + 1) * (Zf w + Zr w + Zc w) := by
    positivity
  by_cases ht0 : t = 0
  · have hL0 : midLHS P.GS d K h' l = 0 := by
      unfold midLHS
      rw [hlen, ht0]
      refine Finset.sum_eq_zero fun ℓ hℓ => ?_
      simp only [Finset.mem_filter, Finset.mem_range] at hℓ
      omega
    rw [hL0, mul_zero] at hA1
    linarith
  · have hlb := mc_lhs_bound P.GS hd K h' n hh'n l hln hlV
    -- forward maximum
    have e1 : Φf l ≤ Zf w := by
      have := mc_le_liveMax_pre P.bareLiveP (fun _ w' => Φf (barePath P w')) N w t ht hlive
      simp only [hZfdef]; linarith
    -- reversed maximum
    have e2 : lse n (fun ℓ h'' => xr P.GS d K ℓ h'' l.reverse.dropLast) ≤ Zr w := by
      obtain ⟨v, u', rest, hl'⟩ : ∃ v u' rest, l = v :: u' :: rest := by
        match hm' : l with
        | [] => simp at hlen
        | [_] => simp at hlen; omega
        | v :: u' :: rest => exact ⟨v, u', rest, rfl⟩
      have hadj : P.GS.Adj v u' := by
        have hc := hlv.2.2
        rw [hl', List.isChain_cons_cons] at hc
        exact hc.1
      have hrp : revPsi P Ψ l = lse n (fun ℓ h'' => xr P.GS d K ℓ h'' l.reverse.dropLast) := by
        rw [hl']
        simp only [revPsi, dif_pos hadj, hΨ]
      have := mc_le_liveMax_pre P.bareLiveP (fun _ w' => revPsi P Ψ (barePath P w')) N w t ht hlive
      rw [← hrp]
      simp only [hZrdef]; linarith
    -- the cycle part
    have e3 : ∑ c ∈ range (l.length - 1), optF (midP P.GS d K h') l.reverse[c]? ≤
        CB * ((h : ℝ) + 1) * Zc w := by
      have hcyc0 : ∀ x : Option V, 0 ≤ optF (cycleSum P.GS d) x :=
        optF_nonneg (fun v => mc_cycleSum_nonneg P.GS v)
      have hcs0 : 0 ≤ cumSum P.bareLiveP P.bareCycleCharge t (wpre w t ht) := by
        rw [mc_cumSum_cyc P t (wpre w t ht) hlive]
        exact Finset.sum_nonneg fun c _ => hcyc0 _
      have hcsN := mc_cumSum_pre P.bareLiveP P.bareCycleCharge (mc_cycleCharge_nonneg P) N w t ht
      calc ∑ c ∈ range (l.length - 1), optF (midP P.GS d K h') l.reverse[c]?
          ≤ ∑ c ∈ range (l.length - 1),
              CB * ((h' : ℝ) + 1) * optF (cycleSum P.GS d) l.reverse[c]? := by
            refine Finset.sum_le_sum fun c _ => ?_
            cases l.reverse[c]? with
            | none => simp [optF]
            | some v => exact hCB V P.GS h' hh'1 v
        _ = CB * ((h' : ℝ) + 1) * cumSum P.bareLiveP P.bareCycleCharge t (wpre w t ht) := by
            rw [← Finset.mul_sum, mc_cumSum_cyc P t (wpre w t ht) hlive, hlen, Nat.add_sub_cancel]
        _ ≤ CB * ((h : ℝ) + 1) * cumSum P.bareLiveP P.bareCycleCharge N w :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hCB0) hcsN hcs0 (by positivity)
        _ ≤ CB * ((h : ℝ) + 1) * Zc w :=
            mul_le_mul_of_nonneg_left (by simp only [hZcdef]; linarith) (by positivity)
    have k1 : midLHS P.GS d K h' l ≤ 160000 * (Zf w + 2 * Zr w) + 4 * (CB * ((h : ℝ) + 1) * Zc w) :=
      by linarith only [hlb, e1, e2, e3]
    have k2 := mc_final_arith hZf0 hZr0 hZc1 hCB0 hh1
    calc midQ d C₂ V P l a h ≤ CA * midLHS P.GS d K h' l := hA1
      _ ≤ CA * ((320000 + 4 * CB) * ((h : ℝ) + 1) * (Zf w + Zr w + Zc w)) :=
          mul_le_mul_of_nonneg_left (k1.trans k2) hCA0
      _ = CA * (320000 + 4 * CB) * ((h : ℝ) + 1) * (Zf w + Zr w + Zc w) := by ring

end assembly


/-! ## MID-UNCAP: the uncapping / cycle-counting lemma -/

section uncap

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- The centered interval of length `ℓ` on the cycle list `L = [c_1, …, c_{Λ-1}, v]` (the oriented
cycle through `v`, read after `v`): `J = [c_{Λ-a}, …, c_{Λ-1}, v, c_1, …, c_{b'}]`. -/
def Jof (L : List V) (ℓ : ℕ) : List V := L.drop (L.length - ℓ / 2 - 1) ++ L.take (ℓ - ℓ / 2)

/-- The complementary arc of `Jof L ℓ`, from its last vertex `c_{b'}` back to its first. -/
def kof (L : List V) (ℓ : ℕ) : List V := (L.drop (ℓ - ℓ / 2 - 1)).take (L.length - ℓ + 1)

lemma Jof_length (L : List V) (ℓ : ℕ) (hΛ : ℓ + 2 ≤ L.length) : (Jof L ℓ).length = ℓ + 1 := by
  simp only [Jof, List.length_append, List.length_drop, List.length_take]
  omega

lemma Jof_left (L : List V) (ℓ k : ℕ) (hΛ : ℓ + 2 ≤ L.length) (hk : k ≤ ℓ / 2) :
    (Jof L ℓ)[k]? = L[L.length - ℓ / 2 - 1 + k]? := by
  simp only [Jof]
  rw [List.getElem?_append_left (by simp only [List.length_drop]; omega), List.getElem?_drop]

lemma Jof_right (L : List V) (ℓ k : ℕ) (hΛ : ℓ + 2 ≤ L.length) (hk : ℓ / 2 < k) (hkℓ : k ≤ ℓ) :
    (Jof L ℓ)[k]? = L[k - ℓ / 2 - 1]? := by
  simp only [Jof]
  rw [List.getElem?_append_right (by simp only [List.length_drop]; omega), List.getElem?_take,
    if_pos (by simp only [List.length_drop]; omega), List.length_drop]
  congr 1
  omega

lemma kof_length (L : List V) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hΛ : ℓ + 2 ≤ L.length) :
    (kof L ℓ).length = L.length - ℓ + 1 := by
  simp only [kof, List.length_take, List.length_drop]
  omega

lemma kof_get (L : List V) (ℓ m : ℕ) (hm : m ≤ L.length - ℓ) :
    (kof L ℓ)[m]? = L[ℓ - ℓ / 2 - 1 + m]? := by
  simp only [kof]
  rw [List.getElem?_take, if_pos (by omega), List.getElem?_drop]

/-- A chain list gives walks along it. -/
lemma chain_walk (L : List V) (hch : L.IsChain G.Adj) :
    ∀ (k i : ℕ) (x y : V), L[i]? = some x → L[i + k]? = some y → ∃ q : G.Walk x y, q.length = k
  | 0, i, x, y, hx, hy => by
    rw [Nat.add_zero, hx] at hy
    cases Option.some.inj hy
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | k + 1, i, x, y, hx, hy => by
    have hlt : i + 1 < L.length := by
      have := (List.getElem?_eq_some_iff.1 hy).1; omega
    obtain ⟨z, hz⟩ : ∃ z, L[i + 1]? = some z := ⟨L[i + 1], List.getElem?_eq_getElem hlt⟩
    have hxz : G.Adj x z := by
      have h1 := List.isChain_iff_getElem.1 hch i hlt
      rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hx
      rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hz
      rw [← hx, ← hz]; exact h1
    obtain ⟨q, hq⟩ := chain_walk L hch k (i + 1) z y hz (by rw [show i + 1 + k = i + (k + 1) by omega]; exact hy)
    exact ⟨SimpleGraph.Walk.cons hxz q, by simp [hq]⟩

lemma mem_of_getElem?_some {L : List V} {i : ℕ} {x : V} (h : L[i]? = some x) : x ∈ L := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact List.getElem_mem hi

/-- **The uncapping inequality** (forest.md §2.2: "If two lengths `ℓ<ℓ'` contribute, then
`N'=N-(ℓ'-ℓ)`, and the two centered intervals are nested. The witness for the larger interval lies at
distance along the cycle at most `εℓ'+1` from the center. Hence the two inequalities in (F4) yield
`(ℓ'−ℓ)/2 ≤ Ch + max(0, εℓ'−ℓ/2)`. This implies `ℓ'−ℓ ≤ Ch` in either case."). For a fixed cycle
list and a fixed parity, two passing lengths differ by at most `3Kh + 9`. -/
lemma uncap_pair (K h : ℕ) (L : List V) (hch : L.IsChain G.Adj) {ℓ ℓ' : ℕ} (h1 : 1 ≤ ℓ)
    (hlt : ℓ < ℓ') (hpar : ℓ % 2 = ℓ' % 2) (hΛ : ℓ' + 2 ≤ L.length)
    (ht : midTestF G K h (Jof L ℓ) (kof L ℓ)) (ht' : midTestF G K h (Jof L ℓ') (kof L ℓ')) :
    ℓ' ≤ ℓ + 3 * (K * h) + 9 := by
  have hΛ' : ℓ + 2 ≤ L.length := by omega
  obtain ⟨-, b, hb, hfirst, -⟩ := ht
  obtain ⟨-, b₂, hb₂, -, p, v', hp, hpos, q, hq⟩ := ht'
  rw [Jof_length L ℓ' hΛ] at hpos
  rw [kof_length L ℓ h1 hΛ'] at hb hfirst
  rw [kof_length L ℓ' (by omega) hΛ] at hb₂ hq
  rw [kof_get L ℓ _ (by omega)] at hb
  rw [kof_get L ℓ' _ (by omega)] at hb₂
  have hidx : ℓ' - ℓ' / 2 - 1 + (L.length - ℓ' + 1 - 1) / 2 =
      ℓ - ℓ / 2 - 1 + (L.length - ℓ + 1 - 1) / 2 := by omega
  rw [hidx, hb, Option.some.injEq] at hb₂
  subst hb₂
  have hpℓ : p < ℓ' + 1 := by
    have := (List.getElem?_eq_some_iff.1 hp).1; rwa [Jof_length L ℓ' hΛ] at this
  set kh := K * h with hkh
  have hq' : 2 * q.length ≤ L.length - ℓ' + 1 - 1 + 2 * kh := by
    have : 2 * K * h = 2 * kh := by rw [hkh]; ring
    rw [← this]; exact hq
  simp only [midPos] at hpos
  rcases Nat.lt_or_ge (ℓ' / 2) p with hpr | hpl
  · -- witness on the right half
    have hv' : L[p - ℓ' / 2 - 1]? = some v' := by rw [← Jof_right L ℓ' p hΛ hpr (by omega)]; exact hp
    by_cases hin : p - ℓ' / 2 ≤ ℓ - ℓ / 2
    · have hmem : v' ∈ Jof L ℓ := by
        refine mem_of_getElem?_some (i := ℓ / 2 + (p - ℓ' / 2)) ?_
        rw [Jof_right L ℓ _ hΛ' (by omega) (by omega)]
        rw [show ℓ / 2 + (p - ℓ' / 2) - ℓ / 2 - 1 = p - ℓ' / 2 - 1 by omega]; exact hv'
      have := hfirst v' hmem q
      omega
    · -- walk back along the cycle to the last vertex of `J`
      obtain ⟨y, hy⟩ : ∃ y, L[ℓ - ℓ / 2 - 1]? = some y :=
        ⟨L[ℓ - ℓ / 2 - 1], List.getElem?_eq_getElem (by omega)⟩
      have hymem : y ∈ Jof L ℓ := by
        refine mem_of_getElem?_some (i := ℓ) ?_
        rw [Jof_right L ℓ _ hΛ' (by omega) le_rfl]
        rw [show ℓ - ℓ / 2 - 1 = ℓ - ℓ / 2 - 1 by rfl]; exact hy
      obtain ⟨r, hr⟩ := chain_walk G L hch (p - ℓ' / 2 - 1 - (ℓ - ℓ / 2 - 1)) (ℓ - ℓ / 2 - 1) y v' hy
        (by rw [show ℓ - ℓ / 2 - 1 + (p - ℓ' / 2 - 1 - (ℓ - ℓ / 2 - 1)) = p - ℓ' / 2 - 1 by omega]
            exact hv')
      have := hfirst y hymem (q.append r.reverse)
      rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, hr] at this
      omega
  · -- witness on the left half
    have hv' : L[L.length - ℓ' / 2 - 1 + p]? = some v' := by
      rw [← Jof_left L ℓ' p hΛ hpl]; exact hp
    by_cases hin : ℓ' / 2 - p ≤ ℓ / 2
    · have hmem : v' ∈ Jof L ℓ := by
        refine mem_of_getElem?_some (i := ℓ / 2 - (ℓ' / 2 - p)) ?_
        rw [Jof_left L ℓ _ hΛ' (by omega)]
        rw [show L.length - ℓ / 2 - 1 + (ℓ / 2 - (ℓ' / 2 - p)) = L.length - ℓ' / 2 - 1 + p by omega]
        exact hv'
      have := hfirst v' hmem q
      omega
    · -- walk forward along the cycle to the first vertex of `J`
      obtain ⟨y, hy⟩ : ∃ y, L[L.length - ℓ / 2 - 1]? = some y :=
        ⟨L[L.length - ℓ / 2 - 1], List.getElem?_eq_getElem (by omega)⟩
      have hymem : y ∈ Jof L ℓ := by
        refine mem_of_getElem?_some (i := 0) ?_
        rw [Jof_left L ℓ _ hΛ' (Nat.zero_le _), Nat.add_zero]; exact hy
      obtain ⟨r, hr⟩ := chain_walk G L hch (ℓ' / 2 - p - ℓ / 2) (L.length - ℓ' / 2 - 1 + p) v' y hv'
        (by rw [show L.length - ℓ' / 2 - 1 + p + (ℓ' / 2 - p - ℓ / 2) = L.length - ℓ / 2 - 1 by omega]
            exact hy)
      have := hfirst y hymem (q.append r)
      rw [SimpleGraph.Walk.length_append, hr] at this
      omega


/-- The cycle list of an interval `J = [j_0, …, j_ℓ]` and a completion `κ = [j_ℓ, …, j_0]`, read
after the center `v = j_a`: `[j_{a+1}, …, j_ℓ, κ_1, …, κ_{N-1}, j_0, …, j_a]`. -/
def cycOf (ℓ : ℕ) (J κ : List V) : List V := J.drop (ℓ / 2 + 1) ++ κ.tail.dropLast ++ J.take (ℓ / 2 + 1)

section cycOf

variable {G} {ℓ : ℕ} {J κ : List V} (hℓ : 1 ≤ ℓ) (hJ : J.length = ℓ + 1) (hκ : 3 ≤ κ.length)

include hℓ hJ hκ in
lemma cycOf_length : (cycOf ℓ J κ).length = ℓ + κ.length - 1 := by
  simp only [cycOf, List.length_append, List.length_drop, List.length_dropLast, List.length_tail,
    List.length_take, hJ]
  omega

include hℓ hJ hκ in
lemma cycOf_r1 (i : ℕ) (hi : i < ℓ - ℓ / 2) : (cycOf ℓ J κ)[i]? = J[ℓ / 2 + 1 + i]? := by
  simp only [cycOf]
  rw [List.getElem?_append_left (by simp only [List.length_append, List.length_drop,
      List.length_dropLast, List.length_tail, hJ]; omega),
    List.getElem?_append_left (by simp only [List.length_drop, hJ]; omega), List.getElem?_drop]

include hℓ hJ hκ in
lemma cycOf_r3 (k : ℕ) (hk : k ≤ ℓ / 2) :
    (cycOf ℓ J κ)[ℓ - ℓ / 2 + κ.length - 2 + k]? = J[k]? := by
  simp only [cycOf]
  rw [List.getElem?_append_right (by simp only [List.length_append, List.length_drop,
      List.length_dropLast, List.length_tail, hJ]; omega), List.getElem?_take, if_pos (by
      simp only [List.length_append, List.length_drop, List.length_dropLast, List.length_tail, hJ]
      omega)]
  congr 1
  simp only [List.length_append, List.length_drop, List.length_dropLast, List.length_tail, hJ]
  omega

include hℓ hJ hκ in
lemma cycOf_r2 (hh : κ.head? = J.getLast?) (hl : κ.getLast? = J.head?) (m : ℕ)
    (hm : m ≤ κ.length - 1) : (cycOf ℓ J κ)[ℓ - ℓ / 2 - 1 + m]? = κ[m]? := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · rw [Nat.add_zero, cycOf_r1 hℓ hJ hκ _ (by omega), ← List.head?_eq_getElem?, hh,
      List.getLast?_eq_getElem?, hJ]
    congr 1; omega
  rcases Nat.lt_or_ge m (κ.length - 1) with hlt | hge
  · simp only [cycOf]
    rw [List.getElem?_append_left (by simp only [List.length_append, List.length_drop,
        List.length_dropLast, List.length_tail, hJ]; omega),
      List.getElem?_append_right (by simp only [List.length_drop, hJ]; omega),
      List.getElem?_dropLast, if_pos (by simp only [List.length_drop, List.length_tail, hJ]; omega),
      List.getElem?_tail]
    congr 1
    simp only [List.length_drop, hJ]
    omega
  · obtain rfl : m = κ.length - 1 := by omega
    have e : ℓ - ℓ / 2 - 1 + (κ.length - 1) = ℓ - ℓ / 2 + κ.length - 2 + 0 := by omega
    rw [e, cycOf_r3 hℓ hJ hκ 0 (Nat.zero_le _), ← List.head?_eq_getElem?, ← hl,
      List.getLast?_eq_getElem?]

include hℓ hJ hκ in
/-- Round trip: the centered interval of the cycle list is `J`. -/
lemma Jof_cycOf : Jof (cycOf ℓ J κ) ℓ = J := by
  have hΛ : ℓ + 2 ≤ (cycOf ℓ J κ).length := by rw [cycOf_length hℓ hJ hκ]; omega
  refine List.ext_getElem? fun k => ?_
  rcases Nat.lt_or_ge ℓ k with hk | hk
  · rw [List.getElem?_eq_none (by rw [Jof_length _ ℓ hΛ]; omega),
      List.getElem?_eq_none (by rw [hJ]; omega)]
  rcases Nat.lt_or_ge (ℓ / 2) k with hk2 | hk2
  · rw [Jof_right _ ℓ k hΛ hk2 hk, cycOf_r1 hℓ hJ hκ _ (by omega)]
    congr 1; omega
  · rw [Jof_left _ ℓ k hΛ hk2, cycOf_length hℓ hJ hκ,
      show ℓ + κ.length - 1 - ℓ / 2 - 1 + k = ℓ - ℓ / 2 + κ.length - 2 + k by omega,
      cycOf_r3 hℓ hJ hκ k hk2]

include hℓ hJ hκ in
/-- Round trip: the complementary arc of the cycle list is `κ`. -/
lemma kof_cycOf (hh : κ.head? = J.getLast?) (hl : κ.getLast? = J.head?) :
    kof (cycOf ℓ J κ) ℓ = κ := by
  have hΛ : ℓ + 2 ≤ (cycOf ℓ J κ).length := by rw [cycOf_length hℓ hJ hκ]; omega
  refine List.ext_getElem? fun m => ?_
  rcases Nat.lt_or_ge (κ.length - 1) m with hm | hm
  · rw [List.getElem?_eq_none (by rw [kof_length _ ℓ hℓ hΛ, cycOf_length hℓ hJ hκ]; omega),
      List.getElem?_eq_none (by omega)]
  · rw [kof_get _ ℓ m (by rw [cycOf_length hℓ hJ hκ]; omega), cycOf_r2 hℓ hJ hκ hh hl m hm]

lemma adj_of_chain {L : List V} (hc : L.IsChain G.Adj) {i : ℕ} {x y : V} (hx : L[i]? = some x)
    (hy : L[i + 1]? = some y) : G.Adj x y := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hy
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.1 hx
  exact List.isChain_iff_getElem.1 hc i hi

lemma chain_of_get {L : List V} (h : ∀ i x y, L[i]? = some x → L[i + 1]? = some y → G.Adj x y) :
    L.IsChain G.Adj := by
  rw [List.isChain_iff_getElem]
  intro i hi
  exact h i _ _ (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem hi)

include hℓ hJ hκ in
lemma cycOf_chain (hh : κ.head? = J.getLast?) (hl : κ.getLast? = J.head?) (hJc : J.IsChain G.Adj)
    (hκc : κ.IsChain G.Adj) : (cycOf ℓ J κ).IsChain G.Adj := by
  refine chain_of_get fun i x y hx hy => ?_
  have hi1 : i + 1 < (cycOf ℓ J κ).length := (List.getElem?_eq_some_iff.1 hy).1
  rw [cycOf_length hℓ hJ hκ] at hi1
  rcases Nat.lt_or_ge (i + 1) (ℓ - ℓ / 2) with h1 | h1
  · rw [cycOf_r1 hℓ hJ hκ i (by omega)] at hx
    rw [cycOf_r1 hℓ hJ hκ (i + 1) h1, show ℓ / 2 + 1 + (i + 1) = ℓ / 2 + 1 + i + 1 by omega] at hy
    exact adj_of_chain hJc hx hy
  rcases Nat.lt_or_ge i (ℓ - ℓ / 2 - 1 + (κ.length - 1)) with h2 | h2
  · rw [show i = ℓ - ℓ / 2 - 1 + (i - (ℓ - ℓ / 2 - 1)) by omega,
      cycOf_r2 hℓ hJ hκ hh hl _ (by omega)] at hx
    rw [show i + 1 = ℓ - ℓ / 2 - 1 + (i - (ℓ - ℓ / 2 - 1) + 1) by omega,
      cycOf_r2 hℓ hJ hκ hh hl _ (by omega)] at hy
    exact adj_of_chain hκc hx hy
  · rw [show i = ℓ - ℓ / 2 + κ.length - 2 + (i - (ℓ - ℓ / 2 + κ.length - 2)) by omega,
      cycOf_r3 hℓ hJ hκ _ (by omega)] at hx
    rw [show i + 1 = ℓ - ℓ / 2 + κ.length - 2 + (i - (ℓ - ℓ / 2 + κ.length - 2) + 1) by omega,
      cycOf_r3 hℓ hJ hκ _ (by omega)] at hy
    exact adj_of_chain hJc hx hy

include hℓ hJ in
lemma cycOf_nodup (hJn : J.Nodup) (hκn : κ.Nodup) (hdisj : ∀ x ∈ κ.tail.dropLast, x ∉ J) :
    (cycOf ℓ J κ).Nodup := by
  have e : cycOf ℓ J κ = (J ++ κ.tail.dropLast).rotate (ℓ / 2 + 1) := by
    rw [List.rotate_eq_drop_append_take (by simp only [List.length_append, hJ]; omega),
      List.drop_append_of_le_length (by rw [hJ]; omega),
      List.take_append_of_le_length (by rw [hJ]; omega)]
    rfl
  rw [e, List.nodup_rotate, List.nodup_append]
  refine ⟨hJn, hκn.sublist ((List.dropLast_sublist _).trans (List.tail_sublist _)), ?_⟩
  intro a ha b hb hab
  exact hdisj b hb (hab ▸ ha)

end cycOf

/-- The oriented cycles through `v` as live lists from `v` (`[c_1, …, c_{Λ-1}, v]`, `Λ ≥ 3`,
`c_1 ∼ v`). -/
noncomputable def cycL [DecidableRel G.Adj] (v : V) : Finset (List V) :=
  (liveSet G v).filter (fun L => 3 ≤ L.length ∧ ∃ u, L.head? = some u ∧ G.Adj v u)

open Classical in
/-- The weight of a cycle list on which the centered interval of length `ℓ` passes the test. -/
noncomputable def passW (d K h ℓ : ℕ) (L : List V) : ℝ :=
  if ℓ + 2 ≤ L.length ∧ midTestF G K h (Jof L ℓ) (kof L ℓ) then ((d : ℝ)⁻¹) ^ L.length else 0

lemma cycOf_mem [DecidableRel G.Adj] {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {I κ' κ : List V} {v : V}
    (hI : I.length = ℓ / 2 + 1)
    (hIv : I.getLast? = some v) (hκ' : κ'.length = ℓ - ℓ / 2) (hJ : midIvl G (I ++ κ'))
    (hc : midCompl G (I ++ κ') κ) : cycOf ℓ (I ++ κ') κ ∈ cycL G v := by
  obtain ⟨hh, hl, hκ3, hκn, hκc, hdisj⟩ := hc
  obtain ⟨-, hJn, hJc⟩ := hJ
  have hJl : (I ++ κ').length = ℓ + 1 := by rw [List.length_append, hI, hκ']; omega
  have hJa : (I ++ κ')[ℓ / 2]? = some v := by
    rw [List.getElem?_append_left (by rw [hI]; omega), ← hIv, List.getLast?_eq_getElem?, hI]
    rfl
  refine Finset.mem_filter.2 ⟨(mem_liveSet G).2 ⟨?_, cycOf_nodup hℓ hJl hJn hκn hdisj,
    cycOf_chain hℓ hJl hκ3 hh hl hJc hκc⟩, ?_, ?_⟩
  · rw [List.getLast?_eq_getElem?, cycOf_length hℓ hJl hκ3,
      show ℓ + κ.length - 1 - 1 = ℓ - ℓ / 2 + κ.length - 2 + ℓ / 2 by omega,
      cycOf_r3 hℓ hJl hκ3 _ le_rfl, hJa]
  · rw [cycOf_length hℓ hJl hκ3]; omega
  · obtain ⟨u, hu⟩ : ∃ u, (I ++ κ')[ℓ / 2 + 1]? = some u :=
      ⟨(I ++ κ')[ℓ / 2 + 1], List.getElem?_eq_getElem (by rw [hJl]; omega)⟩
    refine ⟨u, ?_, adj_of_chain hJc hJa hu⟩
    rw [List.head?_eq_getElem?, cycOf_r1 hℓ hJl hκ3 0 (by omega), Nat.add_zero, hu]


/-- **Each cycle contributes at most `C h` lengths** (forest.md §2.2: "Thus each cycle contributes at
most `Ch` times its nominal weight"): the passing lengths of one parity lie in an interval of length
`3Kh + 9`. -/
lemma uncap_count (K h : ℕ) (L : List V) (hch : L.IsChain G.Adj) (R : ℕ) (P : ℕ → Prop)
    [DecidablePred P]
    (hP : ∀ ℓ, P ℓ → 1 ≤ ℓ ∧ ℓ + 2 ≤ L.length ∧ midTestF G K h (Jof L ℓ) (kof L ℓ)) :
    ((range R).filter P).card ≤ 2 * (3 * (K * h) + 10) := by
  set S := (range R).filter P with hS
  have hpar : ∀ p : ℕ, (S.filter (fun ℓ => ℓ % 2 = p)).card ≤ 3 * (K * h) + 10 := by
    intro p
    by_cases hne : (S.filter (fun ℓ => ℓ % 2 = p)).Nonempty
    · set m := (S.filter (fun ℓ => ℓ % 2 = p)).min' hne with hm
      have hmS := Finset.min'_mem _ hne
      rw [← hm] at hmS
      obtain ⟨hmS1, hmp⟩ := Finset.mem_filter.1 hmS
      have hPm := hP m (Finset.mem_filter.1 hmS1).2
      have hsub : S.filter (fun ℓ => ℓ % 2 = p) ⊆ Finset.Icc m (m + 3 * (K * h) + 9) := by
        intro ℓ' hℓ'
        have hle : m ≤ ℓ' := Finset.min'_le _ _ hℓ'
        refine Finset.mem_Icc.2 ⟨hle, ?_⟩
        rcases Nat.eq_or_lt_of_le hle with heq | hlt
        · omega
        · obtain ⟨hℓS, hℓp⟩ := Finset.mem_filter.1 hℓ'
          have hPℓ := hP ℓ' (Finset.mem_filter.1 hℓS).2
          have := uncap_pair G K h L hch hPm.1 hlt (by omega) hPℓ.2.1 hPm.2.2 hPℓ.2.2
          omega
      calc (S.filter (fun ℓ => ℓ % 2 = p)).card ≤ (Finset.Icc m (m + 3 * (K * h) + 9)).card :=
            Finset.card_le_card hsub
        _ = 3 * (K * h) + 10 := by simp; omega
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp
  have h01 : S.filter (fun ℓ => ¬ ℓ % 2 = 0) ⊆ S.filter (fun ℓ => ℓ % 2 = 1) := by
    intro ℓ hℓ
    simp only [Finset.mem_filter] at hℓ ⊢
    exact ⟨hℓ.1, by omega⟩
  have := Finset.card_filter_add_card_filter_not (s := S) (fun ℓ => ℓ % 2 = 0)
  have h1 := Finset.card_le_card h01
  have h0 := hpar 0
  have h1' := hpar 1
  omega

/-- **Cycle lists and the cycle sum** (walks.md line 114: `D(v) = Σ_{C ∋ v} d^{-|C|}`, each cycle
counted through its two orientations): `Σ_{L ∈ cycL v} d^{-|L|} ≤ 2 D(v)`. -/
lemma cycL_sum_le [DecidableRel G.Adj] (d : ℕ) (v : V) :
    ∑ L ∈ cycL G v, ((d : ℝ)⁻¹) ^ L.length ≤ 2 * cycleSum G d v := by
  have hdi : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  set t := univ.filter (G.Adj v) with ht
  have hmaps : ∀ L ∈ cycL G v, L.head?.getD v ∈ t := by
    intro L hL
    obtain ⟨-, -, u, hu, huv⟩ := Finset.mem_filter.1 hL
    rw [hu]
    simpa [ht] using huv
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hcs : 2 * cycleSum G d v = ∑ u ∈ t, (d : ℝ)⁻¹ * greenTail G d 2 u v := by
    unfold cycleSum; ring
  rw [hcs]
  refine Finset.sum_le_sum fun u hu => ?_
  have hgt : (d : ℝ)⁻¹ * greenTail G d 2 u v = ∑ l ∈ (liveSet G v).filter (fun l => l.head? = some u),
      (if 3 ≤ l.length then ((d : ℝ)⁻¹) ^ l.length else 0) := by
    unfold greenTail
    rw [Finset.sum_filter]
    have := sum_path_eq_sum_live G (fun m => if 2 ≤ m then ((d : ℝ)⁻¹) ^ m else 0) u v
    rw [this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hne : l ≠ [] := by
      rintro rfl; simp at hl
    have hlen : 1 ≤ l.length := List.length_pos_iff.2 hne
    by_cases h3 : 3 ≤ l.length
    · rw [if_pos (by omega), if_pos h3, ← pow_succ']
      congr 1; omega
    · rw [if_neg (by omega), if_neg h3, mul_zero]
  rw [hgt]
  calc ∑ L ∈ (cycL G v).filter (fun L => L.head?.getD v = u), ((d : ℝ)⁻¹) ^ L.length
      = ∑ L ∈ (cycL G v).filter (fun L => L.head?.getD v = u),
          (if 3 ≤ L.length then ((d : ℝ)⁻¹) ^ L.length else 0) := by
        refine Finset.sum_congr rfl fun L hL => ?_
        have := (Finset.mem_filter.1 (Finset.mem_filter.1 hL).1).2.1
        rw [if_pos this]
    _ ≤ ∑ l ∈ (liveSet G v).filter (fun l => l.head? = some u),
          (if 3 ≤ l.length then ((d : ℝ)⁻¹) ^ l.length else 0) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by split_ifs <;> positivity
        intro L hL
        obtain ⟨hL1, hL2⟩ := Finset.mem_filter.1 hL
        obtain ⟨hLl, -, w, hw, -⟩ := Finset.mem_filter.1 hL1
        refine Finset.mem_filter.2 ⟨hLl, ?_⟩
        rw [hw] at hL2 ⊢
        simp only [Option.getD_some] at hL2
        rw [hL2]

/-- **One length `ℓ`**: the centered sum `midPl` is at most the cycle sum over the cycles on which
the centered interval of length `ℓ` passes the test. -/
lemma midPl_le_cyc [DecidableRel G.Adj] (hd : 2 ≤ d) (K h ℓ : ℕ) (hℓ : 1 ≤ ℓ) (v : V) :
    midPl G d K h ℓ v ≤ ∑ L ∈ cycL G v, passW G d K h ℓ L := by
  classical
  have hdi : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  set SI := (shortLists V).filter (fun I => I.length = ℓ / 2 + 1 ∧ I.getLast? = some v) with hSI
  set Sk := (shortLists V).filter (fun κ => κ.length = ℓ - ℓ / 2) with hSk
  set cond : (List V × List V) × List V → Prop := fun x => midIvl G (x.1.1 ++ x.1.2) ∧
    midCompl G (x.1.1 ++ x.1.2) x.2 ∧ midTestF G K h (x.1.1 ++ x.1.2) x.2 with hcond
  set T := ((SI ×ˢ Sk) ×ˢ shortLists V).filter cond with hT
  set cyc : (List V × List V) × List V → List V := fun x => cycOf ℓ (x.1.1 ++ x.1.2) x.2 with hcyc
  -- data of a triple
  have hdat : ∀ x ∈ T, (x.1.1 ++ x.1.2).length = ℓ + 1 ∧ 3 ≤ x.2.length ∧
      x.2.head? = (x.1.1 ++ x.1.2).getLast? ∧ x.2.getLast? = (x.1.1 ++ x.1.2).head? ∧
      x.1.1.length = ℓ / 2 + 1 := by
    intro x hx
    obtain ⟨hx1, hc⟩ := Finset.mem_filter.1 hx
    obtain ⟨hxI, -⟩ := Finset.mem_product.1 hx1
    obtain ⟨hxI1, hxI2⟩ := Finset.mem_product.1 hxI
    have hIl := (Finset.mem_filter.1 hxI1).2.1
    have hkl := (Finset.mem_filter.1 hxI2).2
    obtain ⟨-, ⟨hh, hl, h3, -⟩, -⟩ := hc
    refine ⟨by rw [List.length_append, hIl, hkl]; omega, h3, hh, hl, hIl⟩
  -- step 1: the nested sum is a sum over triples
  have hstep1 : midPl G d K h ℓ v ≤ ∑ x ∈ T, ((d : ℝ)⁻¹) ^ (ℓ + x.2.length - 1) := by
    have hpt : ∀ I ∈ SI, ∀ κ' ∈ Sk, ((d : ℝ)⁻¹) ^ (ℓ / 2) * (((d : ℝ)⁻¹) ^ (ℓ - ℓ / 2) *
        midF G d K h (I ++ κ')) ≤ ∑ κ ∈ shortLists V,
          (if cond ((I, κ'), κ) then ((d : ℝ)⁻¹) ^ (ℓ + κ.length - 1) else 0) := by
      intro I hI κ' hκ'
      unfold midF
      split_ifs with hiv
      · have hmin := min_le_right (midCap d ((I ++ κ').length - 1)) (midFSum G d K h (I ++ κ'))
        calc ((d : ℝ)⁻¹) ^ (ℓ / 2) * (((d : ℝ)⁻¹) ^ (ℓ - ℓ / 2) *
              min (midCap d ((I ++ κ').length - 1)) (midFSum G d K h (I ++ κ')))
            ≤ ((d : ℝ)⁻¹) ^ (ℓ / 2) * (((d : ℝ)⁻¹) ^ (ℓ - ℓ / 2) * midFSum G d K h (I ++ κ')) := by
              gcongr
          _ = ∑ κ ∈ (shortLists V).filter (fun κ => midCompl G (I ++ κ') κ ∧
                midTestF G K h (I ++ κ') κ), ((d : ℝ)⁻¹) ^ (ℓ + κ.length - 1) := by
              unfold midFSum
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun κ hκ => ?_
              have h3 : 3 ≤ κ.length := (Finset.mem_filter.1 hκ).2.1.2.2.1
              rw [← mul_assoc, ← pow_add, ← pow_add]
              congr 1; omega
          _ = ∑ κ ∈ shortLists V,
                (if cond ((I, κ'), κ) then ((d : ℝ)⁻¹) ^ (ℓ + κ.length - 1) else 0) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun κ _ => ?_
              simp only [hcond, hiv, true_and]
      · rw [mul_zero, mul_zero]
        refine Finset.sum_nonneg fun κ _ => by split_ifs <;> positivity
    calc midPl G d K h ℓ v
        = ∑ I ∈ SI, ((d : ℝ)⁻¹) ^ (ℓ / 2) * ∑ κ' ∈ Sk, ((d : ℝ)⁻¹) ^ (ℓ - ℓ / 2) *
            midF G d K h (I ++ κ') := rfl
      _ = ∑ I ∈ SI, ∑ κ' ∈ Sk, ((d : ℝ)⁻¹) ^ (ℓ / 2) * (((d : ℝ)⁻¹) ^ (ℓ - ℓ / 2) *
            midF G d K h (I ++ κ')) := by
          refine Finset.sum_congr rfl fun I _ => ?_; rw [Finset.mul_sum]
      _ ≤ ∑ I ∈ SI, ∑ κ' ∈ Sk, ∑ κ ∈ shortLists V,
            (if cond ((I, κ'), κ) then ((d : ℝ)⁻¹) ^ (ℓ + κ.length - 1) else 0) :=
          Finset.sum_le_sum fun I hI => Finset.sum_le_sum fun κ' hκ' => hpt I hI κ' hκ'
      _ = ∑ x ∈ (SI ×ˢ Sk) ×ˢ shortLists V,
            (if cond x then ((d : ℝ)⁻¹) ^ (ℓ + x.2.length - 1) else 0) := by
          rw [Finset.sum_product, Finset.sum_product]
      _ = ∑ x ∈ T, ((d : ℝ)⁻¹) ^ (ℓ + x.2.length - 1) := by rw [hT, Finset.sum_filter]
  -- step 2: triples inject into cycle lists
  have hround : ∀ x ∈ T, Jof (cyc x) ℓ = x.1.1 ++ x.1.2 ∧ kof (cyc x) ℓ = x.2 ∧
      (cyc x).length = ℓ + x.2.length - 1 := by
    intro x hx
    obtain ⟨hJ, h3, hh, hl, -⟩ := hdat x hx
    exact ⟨Jof_cycOf hℓ hJ h3, kof_cycOf hℓ hJ h3 hh hl, cycOf_length hℓ hJ h3⟩
  have hinj : ∀ x ∈ T, ∀ y ∈ T, cyc x = cyc y → x = y := by
    intro x hx y hy he
    obtain ⟨hJx, hkx, -⟩ := hround x hx
    obtain ⟨hJy, hky, -⟩ := hround y hy
    have e1 : x.1.1 ++ x.1.2 = y.1.1 ++ y.1.2 := by rw [← hJx, ← hJy, he]
    have e2 : x.2 = y.2 := by rw [← hkx, ← hky, he]
    have hIx := (hdat x hx).2.2.2.2
    have hIy := (hdat y hy).2.2.2.2
    have e3 : x.1.1 = y.1.1 := by
      have := congrArg (List.take (ℓ / 2 + 1)) e1
      rwa [List.take_left' hIx, List.take_left' hIy] at this
    have e4 : x.1.2 = y.1.2 := by
      have := congrArg (List.drop (ℓ / 2 + 1)) e1
      rwa [List.drop_left' hIx, List.drop_left' hIy] at this
    exact Prod.ext (Prod.ext e3 e4) e2
  have himg : T.image cyc ⊆ (cycL G v).filter (fun L => ℓ + 2 ≤ L.length ∧
      midTestF G K h (Jof L ℓ) (kof L ℓ)) := by
    intro L hL
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hL
    obtain ⟨hx1, hc⟩ := Finset.mem_filter.1 hx
    obtain ⟨hxI, -⟩ := Finset.mem_product.1 hx1
    obtain ⟨hxI1, hxI2⟩ := Finset.mem_product.1 hxI
    obtain ⟨-, hIl, hIv⟩ := Finset.mem_filter.1 hxI1
    have hkl := (Finset.mem_filter.1 hxI2).2
    obtain ⟨hiv, hcm, htst⟩ := hc
    obtain ⟨hJx, hkx, hlen⟩ := hround x hx
    refine Finset.mem_filter.2 ⟨cycOf_mem G hℓ hIl hIv hkl hiv hcm, ?_, ?_⟩
    · rw [hlen]; have := (hdat x hx).2.1; omega
    · rw [hJx, hkx]; exact htst
  calc midPl G d K h ℓ v ≤ ∑ x ∈ T, ((d : ℝ)⁻¹) ^ (ℓ + x.2.length - 1) := hstep1
    _ = ∑ x ∈ T, ((d : ℝ)⁻¹) ^ (cyc x).length :=
        Finset.sum_congr rfl fun x hx => by rw [(hround x hx).2.2]
    _ = ∑ L ∈ T.image cyc, ((d : ℝ)⁻¹) ^ L.length :=
        (Finset.sum_image (f := fun L => ((d : ℝ)⁻¹) ^ L.length) hinj).symm
    _ ≤ ∑ L ∈ (cycL G v).filter (fun L => ℓ + 2 ≤ L.length ∧
          midTestF G K h (Jof L ℓ) (kof L ℓ)), ((d : ℝ)⁻¹) ^ L.length :=
        Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity
    _ = ∑ L ∈ cycL G v, passW G d K h ℓ L := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun L _ => ?_
        unfold passW
        congr 1

/-- **[MID-UNCAP], proved.** -/
theorem mid_uncap {d : ℕ} (hd : 2 ≤ d) : MidUncapStmt d := by
  intro K
  refine ⟨4 * (3 * (K : ℝ) + 10), by positivity, ?_⟩
  intro V _ _ G _ h hh v
  have hdi : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  set Lset := (range (Fintype.card V)).filter (fun ℓ => 1 ≤ ℓ) with hLset
  have hcount : ∀ L ∈ cycL G v, ∑ ℓ ∈ Lset, passW G d K h ℓ L ≤
      ((2 * (3 * (K * h) + 10) : ℕ) : ℝ) * ((d : ℝ)⁻¹) ^ L.length := by
    intro L hL
    have hch : L.IsChain G.Adj := ((mem_liveSet G).1 (Finset.mem_filter.1 hL).1).2.2
    classical
    have e0 := Finset.sum_filter (s := Lset) (fun ℓ => ℓ + 2 ≤ L.length ∧
        midTestF G K h (Jof L ℓ) (kof L ℓ)) (fun _ => ((d : ℝ)⁻¹) ^ L.length)
    have e : ∑ ℓ ∈ Lset, passW G d K h ℓ L = ∑ ℓ ∈ Lset.filter (fun ℓ => ℓ + 2 ≤ L.length ∧
        midTestF G K h (Jof L ℓ) (kof L ℓ)), ((d : ℝ)⁻¹) ^ L.length := by
      rw [e0]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      unfold passW; congr 1
    rw [e, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hc := uncap_count G K h L hch (Fintype.card V)
      (fun ℓ => 1 ≤ ℓ ∧ (ℓ + 2 ≤ L.length ∧ midTestF G K h (Jof L ℓ) (kof L ℓ)))
      (fun ℓ hℓ => ⟨hℓ.1, hℓ.2.1, hℓ.2.2⟩)
    rw [hLset, Finset.filter_filter]
    exact_mod_cast hc
  calc midP G d K h v = ∑ ℓ ∈ Lset, midPl G d K h ℓ v := rfl
    _ ≤ ∑ ℓ ∈ Lset, ∑ L ∈ cycL G v, passW G d K h ℓ L :=
        Finset.sum_le_sum fun ℓ hℓ =>
          midPl_le_cyc G hd K h ℓ (Finset.mem_filter.1 hℓ).2 v
    _ = ∑ L ∈ cycL G v, ∑ ℓ ∈ Lset, passW G d K h ℓ L := Finset.sum_comm
    _ ≤ ∑ L ∈ cycL G v, ((2 * (3 * (K * h) + 10) : ℕ) : ℝ) * ((d : ℝ)⁻¹) ^ L.length :=
        Finset.sum_le_sum hcount
    _ = ((2 * (3 * (K * h) + 10) : ℕ) : ℝ) * ∑ L ∈ cycL G v, ((d : ℝ)⁻¹) ^ L.length := by
        rw [Finset.mul_sum]
    _ ≤ ((2 * (3 * (K * h) + 10) : ℕ) : ℝ) * (2 * cycleSum G d v) :=
        mul_le_mul_of_nonneg_left (cycL_sum_le G d v) (by positivity)
    _ ≤ 4 * (3 * (K : ℝ) + 10) * ((h : ℝ) + 1) * cycleSum G d v := by
        have hc0 : 0 ≤ cycleSum G d v := mc_cycleSum_nonneg G v
        push_cast
        have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
        have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
        have : 2 * (3 * ((K : ℝ) * h) + 10) * 2 ≤ 4 * (3 * (K : ℝ) + 10) * ((h : ℝ) + 1) := by
          nlinarith
        nlinarith

end uncap

/-! ## MID-EAR: breadth-first forests, arms and ears -/

section bfs

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (X : Finset V)

/-- One parent step (`y` itself at a root). -/
def pf (par : V → Option V) (y : V) : V := (par y).getD y

lemma depth_le_walk {x i : V} (hi : i ∈ X) (p : H.Walk x i) : depth H X x ≤ p.length :=
  Nat.sInf_le ⟨i, hi, p, rfl⟩

lemma depth_of_mem {x : V} (hx : x ∈ X) : depth H X x = 0 :=
  Nat.eq_zero_of_le_zero (depth_le_walk H X hx SimpleGraph.Walk.nil)

lemma depth_walk {x : V} (hr : Rooted H X x) :
    ∃ i ∈ X, ∃ p : H.Walk x i, p.length = depth H X x := by
  obtain ⟨i, hi, hreach⟩ := hr
  have hne : {r : ℕ | ∃ i ∈ X, ∃ p : H.Walk x i, p.length = r}.Nonempty :=
    ⟨_, i, hi, hreach.some, rfl⟩
  exact Nat.sInf_mem hne

lemma mem_of_depth_zero {x : V} (hr : Rooted H X x) (h0 : depth H X x = 0) : x ∈ X := by
  obtain ⟨i, hi, p, hp⟩ := depth_walk H X hr
  rw [h0] at hp
  rw [SimpleGraph.Walk.eq_of_length_eq_zero hp]; exact hi

lemma rooted_of_adj {x y : V} (hr : Rooted H X x) (hxy : H.Adj x y) : Rooted H X y := by
  obtain ⟨i, hi, hreach⟩ := hr
  exact ⟨i, hi, hxy.symm.reachable.trans hreach⟩

lemma depth_adj_le {x y : V} (hr : Rooted H X y) (hxy : H.Adj x y) :
    depth H X x ≤ depth H X y + 1 := by
  obtain ⟨i, hi, p, hp⟩ := depth_walk H X hr
  have := depth_le_walk H X hi (SimpleGraph.Walk.cons hxy p)
  simp only [SimpleGraph.Walk.length_cons] at this
  omega

variable {H X} {par : V → Option V} (hF : IsBFSForest H X par)

include hF in
lemma pf_spec {x : V} (hr : Rooted H X x) (hx : x ∉ X) :
    H.Adj x (pf par x) ∧ depth H X (pf par x) + 1 = depth H X x ∧ Rooted H X (pf par x) := by
  obtain ⟨y, hy, hxy, hd⟩ := (hF x).1 ⟨hr, hx⟩
  have e : pf par x = y := by simp [pf, hy]
  rw [e]
  exact ⟨hxy, hd, rooted_of_adj H X hr hxy⟩

include hF in
lemma iter_spec : ∀ (k : ℕ) {x : V}, Rooted H X x → k ≤ depth H X x →
    Rooted H X ((pf par)^[k] x) ∧ depth H X ((pf par)^[k] x) + k = depth H X x
  | 0, x, hr, _ => ⟨hr, by simp⟩
  | k + 1, x, hr, hk => by
    obtain ⟨hr', hd'⟩ := iter_spec k hr (by omega)
    have hnot : (pf par)^[k] x ∉ X := fun hm => by
      rw [depth_of_mem H X hm] at hd'; omega
    obtain ⟨-, hd'', hr''⟩ := pf_spec hF hr' hnot
    rw [Function.iterate_succ_apply']
    exact ⟨hr'', by omega⟩

lemma treeRoot_eq (x : V) : treeRoot H X par x = (pf par)^[depth H X x] x := rfl

include hF in
lemma treeRoot_mem {x : V} (hr : Rooted H X x) : treeRoot H X par x ∈ X := by
  obtain ⟨hr', hd'⟩ := iter_spec hF (depth H X x) hr le_rfl
  rw [treeRoot_eq]
  exact mem_of_depth_zero H X hr' (by omega)

include hF in
lemma treeRoot_iter {x : V} (hr : Rooted H X x) {k : ℕ} (hk : k ≤ depth H X x) :
    treeRoot H X par ((pf par)^[k] x) = treeRoot H X par x := by
  obtain ⟨-, hd'⟩ := iter_spec hF k hr hk
  rw [treeRoot_eq, treeRoot_eq, show depth H X ((pf par)^[k] x) = depth H X x - k by omega,
    ← Function.iterate_add_apply, show depth H X x - k + k = depth H X x by omega]

/-- The arm `[x, par x, …, treeRoot x]` of a rooted vertex. -/
noncomputable def arm (par : V → Option V) (x : V) : List V :=
  (List.range (depth H X x + 1)).map (fun k => (pf par)^[k] x)

omit hF in
lemma arm_length (x : V) : (arm (H := H) (X := X) par x).length = depth H X x + 1 := by
  simp [arm]

omit hF in
lemma arm_get (x : V) {k : ℕ} (hk : k ≤ depth H X x) :
    (arm (H := H) (X := X) par x)[k]? = some ((pf par)^[k] x) := by
  simp only [arm, List.getElem?_map, List.getElem?_range (by omega : k < depth H X x + 1),
    Option.map_some]

include hF in
lemma mem_arm {x z : V} (hz : z ∈ arm (H := H) (X := X) par x) :
    ∃ k ≤ depth H X x, z = (pf par)^[k] x := by
  simp only [arm, List.mem_map, List.mem_range] at hz
  obtain ⟨k, hk, rfl⟩ := hz
  exact ⟨k, by omega, rfl⟩

include hF in
lemma arm_rooted {x z : V} (hr : Rooted H X x) (hz : z ∈ arm (H := H) (X := X) par x) :
    Rooted H X z ∧ treeRoot H X par z = treeRoot H X par x := by
  obtain ⟨k, hk, rfl⟩ := mem_arm hF hz
  exact ⟨(iter_spec hF k hr hk).1, treeRoot_iter hF hr hk⟩

include hF in
lemma arm_nodup {x : V} (hr : Rooted H X x) : (arm (H := H) (X := X) par x).Nodup := by
  refine List.Nodup.map_on ?_ List.nodup_range
  intro a ha b hb hab
  simp only [List.mem_range] at ha hb
  have h1 := (iter_spec hF a hr (by omega)).2
  have h2 := (iter_spec hF b hr (by omega)).2
  rw [hab] at h1
  omega

include hF in
lemma arm_chain {x : V} (hr : Rooted H X x) : (arm (H := H) (X := X) par x).IsChain H.Adj := by
  refine chain_of_get (G := H) fun k a b ha hb => ?_
  have hk1 : k + 1 < (arm (H := H) (X := X) par x).length := (List.getElem?_eq_some_iff.1 hb).1
  rw [arm_length] at hk1
  rw [arm_get (H := H) (X := X) x (by omega)] at ha hb
  cases Option.some.inj ha
  cases Option.some.inj hb
  obtain ⟨hr', hd'⟩ := iter_spec hF k hr (by omega)
  have hnot : (pf par)^[k] x ∉ X := fun hm => by rw [depth_of_mem H X hm] at hd'; omega
  rw [Function.iterate_succ_apply']
  exact (pf_spec hF hr' hnot).1

end bfs

section ext

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d) (l : List V)

/-- Rooted exterior vertices are off the path. -/
lemma rooted_not_mem {x : V} (hr : Rooted (exH P l) (exX P l) x) : x ∉ l.toFinset := by
  intro hx
  obtain ⟨i, hi, hreach⟩ := hr
  obtain ⟨p⟩ := hreach
  cases p with
  | nil => exact (Finset.mem_filter.1 hi).2.1 hx
  | cons h _ => exact h.2.1 hx

/-- **The distance to the path** (forest.md line 3: "hence `dist_G(x,P_t)=r(x)+1`"): every `G[S]`-walk
from an exterior vertex to a pivot has length at least `r(x) + 1`. -/
lemma walk_exit : ∀ {b u : V} (q : P.GS.Walk b u), b ∉ l.toFinset → u ∈ l.toFinset →
    ∃ i ∈ exX P l, ∃ p : (exH P l).Walk b i, p.length + 1 ≤ q.length
  | _, _, SimpleGraph.Walk.nil, hb, hu => absurd hu hb
  | b, u, SimpleGraph.Walk.cons (v := c) hbc q', hb, hu => by
    by_cases hc : c ∈ l.toFinset
    · refine ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, hb, c, hc, hbc.symm⟩,
        SimpleGraph.Walk.nil, ?_⟩
      simp
    · obtain ⟨i, hi, p, hp⟩ := walk_exit q' hc hu
      have hH : (exH P l).Adj b c := ⟨hbc, hb, hc⟩
      refine ⟨i, hi, SimpleGraph.Walk.cons hH p, ?_⟩
      simp only [SimpleGraph.Walk.length_cons]
      omega

lemma depth_exit {b u : V} (q : P.GS.Walk b u) (hb : b ∉ l.toFinset) (hu : u ∈ l.toFinset) :
    depth (exH P l) (exX P l) b + 1 ≤ q.length := by
  obtain ⟨i, hi, p, hp⟩ := walk_exit P l q hb hu
  have := depth_le_walk (exH P l) (exX P l) hi p
  omega

lemma support_sub_S : ∀ {b u : V} (q : P.GS.Walk b u), b ∈ P.S → ∀ x ∈ q.support, x ∈ P.S
  | _, _, SimpleGraph.Walk.nil, hb, x, hx => by
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    rw [hx]; exact hb
  | _, _, SimpleGraph.Walk.cons h q', hb, x, hx => by
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hb
    · exact support_sub_S q' h.2.2 x hx

/-- A walk in `G[S]` can be shortened to length `< |S|`. -/
lemma short_walk {b u : V} (hb : b ∈ P.S) (q : P.GS.Walk b u) :
    ∃ q' : P.GS.Walk b u, q'.length + 1 ≤ P.S.card := by
  refine ⟨q.bypass, ?_⟩
  have hnd := q.bypass_isPath.support_nodup
  have hsub : q.bypass.support.toFinset ⊆ P.S := fun x hx =>
    support_sub_S P q.bypass hb x (List.mem_toFinset.1 hx)
  have h1 := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, SimpleGraph.Walk.length_support] at h1
  exact h1

end ext

section capcount

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- **Counting descendants** (forest.md §2.2: "the number of actual ears of a given radius with these
endpoints is at most `C_d d^{r_e}` by counting descendants from the first pivot"), in path form:
the simple paths of length `≥ m` from a vertex, weighted by `d^{-2|L|}`, have total weight
`≤ 2(d+1) d^{-m}` (Kraft at fixed length, `Walks.survLen_le_one`). -/
lemma cap_count (hd : 2 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) (a : V) (m : ℕ) :
    ∑ L ∈ (liveSet G a).filter (fun L => m ≤ L.length), ((d : ℝ)⁻¹) ^ (2 * L.length) ≤
      2 * ((d : ℝ) + 1) * ((d : ℝ)⁻¹) ^ m := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hdi0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 hd0.le
  have hdi1 : (d : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hd)
  have hd1 : 1 ≤ d := by omega
  -- each term against the Kraft weight
  have hterm : ∀ L : List V, ((d : ℝ)⁻¹) ^ (2 * L.length) ≤
      ((d : ℝ) + 1) * ((d : ℝ)⁻¹) ^ L.length * liveWt d L := by
    intro L
    unfold liveWt
    split_ifs with hL
    · rw [mul_one]
      interval_cases h : L.length
      · simp
      · simp only [pow_one, mul_one]
        rw [show ((d : ℝ) + 1) * (d : ℝ)⁻¹ = 1 + (d : ℝ)⁻¹ by field_simp]
        nlinarith
    · push Not at hL
      have e : ((d : ℝ) + 1) * ((d : ℝ)⁻¹) ^ L.length * (((d : ℝ) + 1)⁻¹ *
          ((d : ℝ)⁻¹) ^ (L.length - 2)) = ((d : ℝ)⁻¹) ^ (2 * L.length - 2) := by
        rw [show 2 * L.length - 2 = L.length + (L.length - 2) by omega, pow_add]
        field_simp
      rw [e]
      exact pow_le_pow_of_le_one hdi0 (by linarith) (by omega)
  -- group by length
  have hmaps : ∀ L ∈ (liveSet G a).filter (fun L => m ≤ L.length),
      L.length ∈ (Finset.Ico m (Fintype.card V + 1)) := by
    intro L hL
    obtain ⟨hL1, hL2⟩ := Finset.mem_filter.1 hL
    have := ((mem_liveSet G).1 hL1).2.1.length_le_card
    exact Finset.mem_Ico.2 ⟨hL2, by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hlen : ∀ n ∈ Finset.Ico m (Fintype.card V + 1),
      ∑ L ∈ ((liveSet G a).filter (fun L => m ≤ L.length)).filter (fun L => L.length = n),
        ((d : ℝ)⁻¹) ^ (2 * L.length) ≤ ((d : ℝ) + 1) * ((d : ℝ)⁻¹) ^ n := by
    intro n _
    calc ∑ L ∈ ((liveSet G a).filter (fun L => m ≤ L.length)).filter (fun L => L.length = n),
          ((d : ℝ)⁻¹) ^ (2 * L.length)
        ≤ ∑ L ∈ ((liveSet G a).filter (fun L => m ≤ L.length)).filter (fun L => L.length = n),
            ((d : ℝ) + 1) * ((d : ℝ)⁻¹) ^ n * liveWt d L := by
          refine Finset.sum_le_sum fun L hL => ?_
          have hn := (Finset.mem_filter.1 hL).2
          have := hterm L
          rw [hn] at this; rw [hn]; exact this
      _ ≤ ∑ L ∈ (liveSet G a).filter (fun L => L.length = n),
            ((d : ℝ) + 1) * ((d : ℝ)⁻¹) ^ n * liveWt d L := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro L hL
            simp only [Finset.mem_filter] at hL ⊢
            exact ⟨hL.1.1, hL.2⟩
          · intro L _ _
            exact mul_nonneg (by positivity) (liveWt_nonneg d L)
      _ = ((d : ℝ) + 1) * ((d : ℝ)⁻¹) ^ n * survLen G d a n := by
          rw [survLen, Finset.mul_sum]
      _ ≤ ((d : ℝ) + 1) * ((d : ℝ)⁻¹) ^ n * 1 :=
          mul_le_mul_of_nonneg_left (survLen_le_one hd1 hdeg a n) (by positivity)
      _ = ((d : ℝ) + 1) * ((d : ℝ)⁻¹) ^ n := mul_one _
  calc _ ≤ ∑ n ∈ Finset.Ico m (Fintype.card V + 1), ((d : ℝ) + 1) * ((d : ℝ)⁻¹) ^ n :=
        Finset.sum_le_sum hlen
    _ = ((d : ℝ) + 1) * ∑ n ∈ Finset.Ico m (Fintype.card V + 1), ((d : ℝ)⁻¹) ^ n := by
        rw [Finset.mul_sum]
    _ ≤ ((d : ℝ) + 1) * (((d : ℝ)⁻¹) ^ m / (1 - (d : ℝ)⁻¹)) :=
        mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hdi0 (by linarith)) (by positivity)
    _ ≤ ((d : ℝ) + 1) * (2 * ((d : ℝ)⁻¹) ^ m) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_iff₀ (by linarith)]
        have : 0 ≤ ((d : ℝ)⁻¹) ^ m := pow_nonneg hdi0 m
        nlinarith
    _ = 2 * ((d : ℝ) + 1) * ((d : ℝ)⁻¹) ^ m := by ring

end capcount

section ivls

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (l : List V)

lemma piv_get {v : V} (hv : v ∈ l) : l.reverse[pivIdx l v]? = some v := by
  have hlt := List.idxOf_lt_length_of_mem hv
  unfold pivIdx
  rw [List.getElem?_reverse (by omega), show l.length - 1 - (l.length - 1 - l.idxOf v) = l.idxOf v by
    omega, List.getElem?_idxOf hv]

lemma pivIdx_lt {v : V} (hv : v ∈ l) : pivIdx l v < l.length := by
  have := List.idxOf_lt_length_of_mem hv
  unfold pivIdx; omega

lemma ivl_get (i ℓ p : ℕ) (hp : p ≤ ℓ) : (ivl l i ℓ)[p]? = l.reverse[i + p]? := by
  unfold ivl
  rw [List.getElem?_take, if_pos (by omega), List.getElem?_drop]

lemma ivl_length (i ℓ : ℕ) (h : i + ℓ < l.length) : (ivl l i ℓ).length = ℓ + 1 := by
  simp only [ivl, List.length_take, List.length_drop, List.length_reverse]
  omega

lemma ivl_sub {i ℓ : ℕ} {z : V} (hz : z ∈ ivl l i ℓ) : z ∈ l.toFinset := by
  unfold ivl at hz
  exact List.mem_toFinset.2 (List.mem_reverse.1 (List.mem_of_mem_drop (List.mem_of_mem_take hz)))

lemma ivl_ivl (P : DirectedProblem V d) (hl : l ∈ liveSet P.GS P.root) (i ℓ : ℕ)
    (h : i + ℓ < l.length) : midIvl P.GS (ivl l i ℓ) := by
  obtain ⟨-, hnd, hch⟩ := (mem_liveSet P.GS).1 hl
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have := ivl_length l i ℓ h
    rw [h0] at this; simp at this
  · unfold ivl
    exact ((List.nodup_reverse.2 hnd).sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _)
  · refine chain_of_get (G := P.GS) fun k a b ha hb => ?_
    have hk1 : k + 1 < (ivl l i ℓ).length := (List.getElem?_eq_some_iff.1 hb).1
    rw [ivl_length l i ℓ h] at hk1
    rw [ivl_get l i ℓ k (by omega)] at ha
    rw [ivl_get l i ℓ (k + 1) (by omega), show i + (k + 1) = i + k + 1 by omega] at hb
    have hrev : l.reverse.IsChain P.GS.Adj := by
      rw [List.isChain_reverse]; exact hch.imp fun a b h => h.symm
    exact adj_of_chain hrev ha hb

end ivls

section ear

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d) (l : List V)
  (par : V → Option V) (asg : V → V)

/-- **The ear of a chord** `xy` (forest.md §2.1: "the two tree arms of `e`, extended to their assigned
pivots and joined by `e`, give a simple path called the ear"), from the owner `v_j` of `y` to the
owner `v_i` of `x`: `[v_j, root(y), …, y, x, …, root(x), v_i]`. -/
noncomputable def ear (x y : V) : List V :=
  asg (treeRoot (exH P l) (exX P l) par y) ::
    ((arm (H := exH P l) (X := exX P l) par y).reverse ++ arm (H := exH P l) (X := exX P l) par x ++
      [asg (treeRoot (exH P l) (exX P l) par x)])

lemma ear_length (x y : V) : (ear P l par asg x y).length =
    depth (exH P l) (exX P l) x + depth (exH P l) (exX P l) y + 4 := by
  simp only [ear, List.length_cons, List.length_append, List.length_reverse, arm_length,
    List.length_nil]
  omega

lemma ear_head (x y : V) :
    (ear P l par asg x y).head? = some (asg (treeRoot (exH P l) (exX P l) par y)) := rfl

lemma ear_getLast (x y : V) :
    (ear P l par asg x y).getLast? = some (asg (treeRoot (exH P l) (exX P l) par x)) := by
  simp only [ear]
  rw [List.getLast?_cons, List.getLast?_concat, Option.getD_some]

lemma ear_get_y (x y : V) :
    (ear P l par asg x y)[1 + depth (exH P l) (exX P l) y]? = some y := by
  simp only [ear]
  rw [show 1 + depth (exH P l) (exX P l) y = depth (exH P l) (exX P l) y + 1 by omega,
    List.getElem?_cons_succ, List.append_assoc,
    List.getElem?_append_left (by simp [arm_length]), List.getElem?_reverse (by simp [arm_length]),
    arm_length, show depth (exH P l) (exX P l) y + 1 - 1 - depth (exH P l) (exX P l) y = 0 by omega,
    arm_get _ (Nat.zero_le _)]
  rfl

lemma ear_get_x (x y : V) :
    (ear P l par asg x y)[2 + depth (exH P l) (exX P l) y]? = some x := by
  simp only [ear]
  rw [show 2 + depth (exH P l) (exX P l) y = (depth (exH P l) (exX P l) y + 1) + 1 by omega,
    List.getElem?_cons_succ, List.append_assoc,
    List.getElem?_append_right (by simp [arm_length]),
    List.length_reverse, arm_length, Nat.sub_self,
    List.getElem?_append_left (by simp [arm_length]), arm_get _ (Nat.zero_le _)]
  rfl

variable {P l par asg} (hl : l ∈ liveSet P.GS P.root) (hF : IsBFSForest (exH P l) (exX P l) par)
  (hA : IsAssignment P.GS l.toFinset (exX P l) asg)

include hF in
lemma ear_interior {x y : V} (hx : Rooted (exH P l) (exX P l) x) (hy : Rooted (exH P l) (exX P l) y)
    {z : V} (hz : z ∈ (ear P l par asg x y).tail.dropLast) : z ∉ l.toFinset := by
  simp only [ear, List.tail_cons, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
    List.dropLast_singleton, List.append_nil, List.mem_append, List.mem_reverse] at hz
  rcases hz with hz | hz
  · exact rooted_not_mem P l (arm_rooted hF hy hz).1
  · exact rooted_not_mem P l (arm_rooted hF hx hz).1

include hF hA in
lemma ear_nodup {x y : V} (hx : Rooted (exH P l) (exX P l) x) (hy : Rooted (exH P l) (exX P l) y)
    (hroot : treeRoot (exH P l) (exX P l) par x ≠ treeRoot (exH P l) (exX P l) par y)
    (hpiv : asg (treeRoot (exH P l) (exX P l) par x) ≠ asg (treeRoot (exH P l) (exX P l) par y)) :
    (ear P l par asg x y).Nodup := by
  have hvi := (hA _ (treeRoot_mem hF hx)).1
  have hvj := (hA _ (treeRoot_mem hF hy)).1
  have hoff : ∀ z ∈ (arm (H := exH P l) (X := exX P l) par y).reverse ++
      arm (H := exH P l) (X := exX P l) par x, z ∉ l.toFinset := by
    intro z hz
    rw [List.mem_append, List.mem_reverse] at hz
    rcases hz with hz | hz
    · exact rooted_not_mem P l (arm_rooted hF hy hz).1
    · exact rooted_not_mem P l (arm_rooted hF hx hz).1
  simp only [ear]
  rw [List.nodup_cons]
  refine ⟨?_, ?_⟩
  · intro hm
    rw [List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | hm
    · exact hoff _ hm hvj
    · exact hpiv hm.symm
  · rw [List.nodup_append]
    refine ⟨?_, List.nodup_singleton _, ?_⟩
    · rw [List.nodup_append]
      refine ⟨List.nodup_reverse.2 (arm_nodup hF hy), arm_nodup hF hx, ?_⟩
      intro a ha b hb hab
      rw [List.mem_reverse] at ha
      have h1 := (arm_rooted hF hy ha).2
      have h2 := (arm_rooted hF hx hb).2
      rw [hab] at h1
      exact hroot (h2.symm.trans h1)
    · intro a ha b hb hab
      rw [List.mem_singleton] at hb
      rw [hab, hb] at ha
      exact hoff _ ha hvi

include hF hA in
lemma ear_chain {x y : V} (hx : Rooted (exH P l) (exX P l) x) (hy : Rooted (exH P l) (exX P l) y)
    (hxy : (exH P l).Adj x y) : (ear P l par asg x y).IsChain P.GS.Adj := by
  have hlift : ∀ a b, (exH P l).Adj a b → P.GS.Adj a b := fun a b h => h.1
  have hcx := (arm_chain hF hx).imp hlift
  have hcy : (arm (H := exH P l) (X := exX P l) par y).reverse.IsChain P.GS.Adj := by
    rw [List.isChain_reverse]
    exact (arm_chain hF hy).imp fun a b h => (hlift a b h).symm
  have hvi := (hA _ (treeRoot_mem hF hx)).2
  have hvj := (hA _ (treeRoot_mem hF hy)).2
  have hlastx : (arm (H := exH P l) (X := exX P l) par x).getLast? =
      some (treeRoot (exH P l) (exX P l) par x) := by
    rw [List.getLast?_eq_getElem?, arm_length, Nat.add_sub_cancel, arm_get _ le_rfl]; rfl
  have hheadx : (arm (H := exH P l) (X := exX P l) par x).head? = some x := by
    rw [List.head?_eq_getElem?, arm_get _ (Nat.zero_le _)]; rfl
  have hheady : (arm (H := exH P l) (X := exX P l) par y).reverse.head? =
      some (treeRoot (exH P l) (exX P l) par y) := by
    rw [List.head?_reverse, List.getLast?_eq_getElem?, arm_length, Nat.add_sub_cancel,
      arm_get _ le_rfl]; rfl
  have hlasty : (arm (H := exH P l) (X := exX P l) par y).reverse.getLast? = some y := by
    rw [List.getLast?_reverse, List.head?_eq_getElem?, arm_get _ (Nat.zero_le _)]; rfl
  simp only [ear]
  rw [List.isChain_cons]
  refine ⟨?_, ?_⟩
  · intro z hz
    rw [List.append_assoc, List.head?_append, hheady] at hz
    simp only [Option.some_or, Option.mem_def, Option.some.injEq] at hz
    rw [← hz]; exact hvj
  · rw [List.isChain_append]
    refine ⟨?_, List.isChain_singleton _, ?_⟩
    · rw [List.isChain_append]
      refine ⟨hcy, hcx, ?_⟩
      intro a ha b hb
      rw [hlasty, Option.mem_def, Option.some.injEq] at ha
      rw [hheadx, Option.mem_def, Option.some.injEq] at hb
      rw [← ha, ← hb]; exact (hlift x y hxy).symm
    · intro a ha b hb
      rw [List.getLast?_append, hlastx] at ha
      simp only [Option.some_or, Option.mem_def, Option.some.injEq] at ha
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
      rw [← ha, ← hb]; exact hvi.symm


include hl hF hA in
/-- **Actual ears pass the test** (forest.md §2.2: "Since `b` is within a bounded distance of `e`, and
`w` within `h+1`, actual ears pass this test for suitable `C₂`"): the ear of a middle-pivot chord is
a simple completion of the pivot interval of its owners, and passes (F4) (both inequalities) with
`K = ⌈C₂⌉₊ + 1` at the scale `min h n`. -/
lemma ear_passes {C₂ : ℝ} (hC₂ : 0 ≤ C₂) {n h : ℕ} (hn : P.S.card ≤ n) (hh : 1 ≤ h) {x y : V}
    (hxy : (exH P l).Adj x y) (hx : Rooted (exH P l) (exX P l) x)
    (hy : Rooted (exH P l) (exX P l) y)
    (hroot : treeRoot (exH P l) (exX P l) par x ≠ treeRoot (exH P l) (exX P l) par y)
    (hpiv : asg (treeRoot (exH P l) (exX P l) par x) ≠ asg (treeRoot (exH P l) (exX P l) par y))
    (hlt : ownIdx (exH P l) (exX P l) l par asg x < ownIdx (exH P l) (exX P l) l par asg y)
    (h100 : ownIdx (exH P l) (exX P l) l par asg y - ownIdx (exH P l) (exX P l) l par asg x ≤
      100 * (depth (exH P l) (exX P l) x + depth (exH P l) (exX P l) y + 3))
    {k : ℕ} {vk : V} (hk : pivAt l k = some vk)
    (hpos : (ownIdx (exH P l) (exX P l) l par asg x ≤ k ∧
        9 * (ownIdx (exH P l) (exX P l) l par asg y - ownIdx (exH P l) (exX P l) l par asg x) ≤
          20 * (k - ownIdx (exH P l) (exX P l) l par asg x) ∧
        2 * (k - ownIdx (exH P l) (exX P l) l par asg x) ≤
          ownIdx (exH P l) (exX P l) l par asg y - ownIdx (exH P l) (exX P l) l par asg x) ∨
      (k ≤ ownIdx (exH P l) (exX P l) l par asg y ∧
        9 * (ownIdx (exH P l) (exX P l) l par asg y - ownIdx (exH P l) (exX P l) l par asg x) ≤
          20 * (ownIdx (exH P l) (exX P l) l par asg y - k) ∧
        2 * (ownIdx (exH P l) (exX P l) l par asg y - k) ≤
          ownIdx (exH P l) (exX P l) l par asg y - ownIdx (exH P l) (exX P l) l par asg x))
    {z : V} (hz : z = x ∨ z = y) (pz : P.GS.Walk z vk)
    (hpz : (pz.length : ℝ) ≤ ((depth (exH P l) (exX P l) x + depth (exH P l) (exX P l) y + 3 : ℕ) : ℝ) /
      2 + C₂ * h) :
    midCompl P.GS (ivl l (ownIdx (exH P l) (exX P l) l par asg x)
        (ownIdx (exH P l) (exX P l) l par asg y - ownIdx (exH P l) (exX P l) l par asg x))
        (ear P l par asg x y) ∧
      midTestF P.GS (⌈C₂⌉₊ + 1) (min h n) (ivl l (ownIdx (exH P l) (exX P l) l par asg x)
        (ownIdx (exH P l) (exX P l) l par asg y - ownIdx (exH P l) (exX P l) l par asg x))
        (ear P l par asg x y) := by
  set ox := ownIdx (exH P l) (exX P l) l par asg x with hox
  set oy := ownIdx (exH P l) (exX P l) l par asg y with hoy
  set dx := depth (exH P l) (exX P l) x with hdx
  set dy := depth (exH P l) (exX P l) y with hdy
  set J := ivl l ox (oy - ox) with hJ
  have hvi := hA _ (treeRoot_mem hF hx)
  have hvj := hA _ (treeRoot_mem hF hy)
  have hvil : asg (treeRoot (exH P l) (exX P l) par x) ∈ l := List.mem_toFinset.1 hvi.1
  have hvjl : asg (treeRoot (exH P l) (exX P l) par y) ∈ l := List.mem_toFinset.1 hvj.1
  have hox_get : l.reverse[ox]? = some (asg (treeRoot (exH P l) (exX P l) par x)) := piv_get l hvil
  have hoy_get : l.reverse[oy]? = some (asg (treeRoot (exH P l) (exX P l) par y)) := piv_get l hvjl
  have hoyl : oy < l.length := pivIdx_lt l hvjl
  have hJl : J.length = oy - ox + 1 := ivl_length l ox (oy - ox) (by omega)
  have hκl := ear_length P l par asg x y
  rw [← hdx, ← hdy] at hκl
  -- depths of adjacent vertices differ by at most one
  have hd1 : dx ≤ dy + 1 := depth_adj_le (exH P l) (exX P l) hy hxy
  have hd2 : dy ≤ dx + 1 := depth_adj_le (exH P l) (exX P l) hx hxy.symm
  refine ⟨⟨?_, ?_, ?_, ear_nodup hF hA hx hy hroot hpiv, ear_chain hF hA hx hy hxy, ?_⟩, ?_⟩
  · rw [ear_head, List.getLast?_eq_getElem?, hJl, Nat.add_sub_cancel, ivl_get l _ _ _ le_rfl,
      show ox + (oy - ox) = oy by omega, hoy_get]
  · rw [ear_getLast, List.head?_eq_getElem?, ivl_get l _ _ _ (Nat.zero_le _), Nat.add_zero, hox_get]
  · omega
  · intro w hw hwJ
    exact ear_interior hF hx hy hw (ivl_sub l hwJ)
  · -- the test
    set b := if dx = dy + 1 then x else y with hb
    have hbget : (ear P l par asg x y)[((ear P l par asg x y).length - 1) / 2]? = some b := by
      rw [hκl]
      by_cases hc : dx = dy + 1
      · rw [hb, if_pos hc, show (dx + dy + 4 - 1) / 2 = 2 + dy by omega]
        exact ear_get_x P l par asg x y
      · rw [hb, if_neg hc, show (dx + dy + 4 - 1) / 2 = 1 + dy by omega]
        exact ear_get_y P l par asg x y
    have hbr : Rooted (exH P l) (exX P l) b := by rw [hb]; split_ifs <;> assumption
    have hbd : dx + dy + 3 ≤ 2 * depth (exH P l) (exX P l) b + 4 := by
      rw [hb]; split_ifs with hc
      · rw [← hdx]; omega
      · rw [← hdy]; omega
    refine ⟨by rw [hJl, hκl]; omega, b, hbget, ?_, ?_⟩
    · intro u hu q
      have := depth_exit P l q (rooted_not_mem P l hbr) (ivl_sub l hu)
      rw [hκl]; omega
    · refine ⟨k - ox, vk, ?_, ?_, ?_⟩
      · rw [ivl_get l _ _ _ (by omega), show ox + (k - ox) = k by omega]; exact hk
      · rw [hJl, Nat.add_sub_cancel]
        unfold midPos
        rcases hpos with hp | hp
        · exact Or.inl ⟨hp.2.1, hp.2.2⟩
        · refine Or.inr ⟨by omega, ?_, ?_⟩
          · rw [show oy - ox - (k - ox) = oy - k by omega]; exact hp.2.1
          · rw [show oy - ox - (k - ox) = oy - k by omega]; exact hp.2.2
      · -- a walk from `b` to the witness pivot
        have hbS : b ∈ P.S := by
          rw [hb]; split_ifs
          · exact hxy.1.2.1
          · exact hxy.1.2.2
        obtain ⟨q, hq⟩ : ∃ q : P.GS.Walk b vk, q.length ≤ pz.length + 1 := by
          by_cases hbz : b = z
          · subst hbz; exact ⟨pz, by omega⟩
          · have hadj : P.GS.Adj b z := by
              have hbxy : b = x ∨ b = y := by rw [hb]; split_ifs <;> simp
              rcases hbxy with h1 | h1 <;> rcases hz with h2 | h2
              · exact absurd (h1.trans h2.symm) hbz
              · rw [h1, h2]; exact hxy.1
              · rw [h1, h2]; exact hxy.1.symm
              · exact absurd (h1.trans h2.symm) hbz
            exact ⟨SimpleGraph.Walk.cons hadj pz, by simp⟩
        rw [hκl]
        by_cases hhn : h ≤ n
        · rw [min_eq_left hhn]
          refine ⟨q, ?_⟩
          have hceil := Nat.le_ceil C₂
          have hreal : (2 * pz.length : ℝ) ≤ ((dx + dy + 3 : ℕ) : ℝ) + 2 * (⌈C₂⌉₊ : ℝ) * h := by
            have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
            nlinarith
          have hnat : 2 * pz.length ≤ dx + dy + 3 + 2 * ⌈C₂⌉₊ * h := by exact_mod_cast hreal
          have : 2 * (⌈C₂⌉₊ + 1) * h = 2 * ⌈C₂⌉₊ * h + 2 * h := by ring
          omega
        · rw [min_eq_right (by omega)]
          obtain ⟨q', hq'⟩ := short_walk P hbS q
          refine ⟨q', ?_⟩
          have : 2 * (⌈C₂⌉₊ + 1) * n = 2 * ⌈C₂⌉₊ * n + 2 * n := by ring
          omega

/-- The weight comparison `d^{-2 r_e} ≤ d^4 d^{-N}` (`N = r(x) + r(y) + 3 ≤ 2 r_e + 4`). -/
lemma ear_weight (hd : 1 ≤ d) {a b : ℕ} (hab : a ≤ b + 1) (hba : b ≤ a + 1) :
    ((d : ℝ)⁻¹) ^ (2 * min a b) ≤ (d : ℝ) ^ 4 * ((d : ℝ)⁻¹) ^ (a + b + 3) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hdi0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 hd0.le
  have hdi1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hd)
  have h1 : ((d : ℝ)⁻¹) ^ (2 * min a b + 4) ≤ ((d : ℝ)⁻¹) ^ (a + b + 3) :=
    pow_le_pow_of_le_one hdi0 hdi1 (by omega)
  have h4 : (d : ℝ) ^ 4 * ((d : ℝ)⁻¹) ^ 4 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hd0.ne', one_pow]
  have h2 : ((d : ℝ)⁻¹) ^ (2 * min a b) = (d : ℝ) ^ 4 * ((d : ℝ)⁻¹) ^ (2 * min a b + 4) := by
    calc ((d : ℝ)⁻¹) ^ (2 * min a b) = ((d : ℝ)⁻¹) ^ (2 * min a b) *
          ((d : ℝ) ^ 4 * ((d : ℝ)⁻¹) ^ 4) := by rw [h4, mul_one]
      _ = (d : ℝ) ^ 4 * ((d : ℝ)⁻¹) ^ (2 * min a b + 4) := by rw [pow_add]; ring
  rw [h2]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

end ear

section earasm

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

lemma mc_pow_le (hd : 1 ≤ d) {p q c : ℕ} (h : q ≤ p + c) :
    ((d : ℝ)⁻¹) ^ p ≤ (d : ℝ) ^ c * ((d : ℝ)⁻¹) ^ q := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hdi0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 hd0.le
  have hdi1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hd)
  have hc : (d : ℝ) ^ c * ((d : ℝ)⁻¹) ^ c = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hd0.ne', one_pow]
  calc ((d : ℝ)⁻¹) ^ p = (d : ℝ) ^ c * ((d : ℝ)⁻¹) ^ (p + c) := by
        rw [pow_add]
        calc ((d : ℝ)⁻¹) ^ p = ((d : ℝ)⁻¹) ^ p * ((d : ℝ) ^ c * ((d : ℝ)⁻¹) ^ c) := by
              rw [hc, mul_one]
          _ = _ := by ring
    _ ≤ (d : ℝ) ^ c * ((d : ℝ)⁻¹) ^ q :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hdi0 hdi1 h) (by positivity)

/-- **[MID-EAR], proved** (forest.md §2.2; see `MidEarStmt`). -/
theorem mid_ear {d : ℕ} (hd : 2 ≤ d) : MidEarStmt d := by
  intro C₂ hC₂
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hdi0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 hd0.le
  set Ccap : ℝ := (d : ℝ) ^ 8 * (2 * ((d : ℝ) + 1)) with hCcap
  set C3 : ℝ := 3 * (d : ℝ) ^ 4 with hC3
  refine ⟨max Ccap C3, by positivity, ?_⟩
  intro V _ _ P n hn l hl a ha h hh
  obtain ⟨hF, hA⟩ := ha
  haveI : Nonempty V := ⟨P.root⟩
  classical
  set K := ⌈C₂⌉₊ + 1 with hK
  set H := exH P l with hH
  set X := exX P l with hX
  set E := (chords H X a.1).filter (fun e => ¬ SameOwner H X a.1 a.2 e ∧
    MidTest H X P.GS l a.1 a.2 C₂ h e) with hE
  set oI := ownIdx H X l a.1 a.2 with hoI
  set dep := depth H X with hdep
  have hEL : ∀ x y, (ear P l a.1 a.2 x y).length = dep x + dep y + 4 := fun x y =>
    ear_length P l a.1 a.2 x y
  have hEy : ∀ x y, (ear P l a.1 a.2 x y)[1 + dep y]? = some y := fun x y =>
    ear_get_y P l a.1 a.2 x y
  have hEx : ∀ x y, (ear P l a.1 a.2 x y)[2 + dep y]? = some x := fun x y =>
    ear_get_x P l a.1 a.2 x y
  -- the data of a middle-pivot chord
  have hdata : ∀ e ∈ E, ∃ x y, e = s(x, y) ∧ oI x < oI y ∧ oI y < l.length ∧
      midCompl P.GS (ivl l (oI x) (oI y - oI x)) (ear P l a.1 a.2 x y) ∧
      midTestF P.GS K (min h n) (ivl l (oI x) (oI y - oI x)) (ear P l a.1 a.2 x y) ∧
      oI y - oI x ≤ 100 * (dep x + dep y + 3) ∧ dep x ≤ dep y + 1 ∧ dep y ≤ dep x + 1 ∧
      (ear P l a.1 a.2 x y).Nodup ∧ (ear P l a.1 a.2 x y).IsChain P.GS.Adj ∧
      edgeDepth H X e = min (dep x) (dep y) ∧
      l.reverse[oI x]? = some (a.2 (treeRoot H X a.1 x)) := by
    intro e he
    obtain ⟨hch, hns, hmt⟩ := by simpa [hE, Finset.mem_filter] using he
    obtain ⟨x, y, rfl, hlt, h100, k, vk, hk, hpos, z, hz, pz, hpz⟩ := hmt
    obtain ⟨hedge, hroot2, -⟩ := (Finset.mem_filter.1 hch).2
    have hxy : H.Adj x y := hedge
    have hx : Rooted H X x := hroot2 x (Sym2.mem_mk_left x y)
    have hy : Rooted H X y := hroot2 y (Sym2.mem_mk_right x y)
    have hnot : ¬ (treeRoot H X a.1 x = treeRoot H X a.1 y ∨
        a.2 (treeRoot H X a.1 x) = a.2 (treeRoot H X a.1 y)) := fun hc => hns ⟨x, y, rfl, hc⟩
    push Not at hnot
    have hzz : z = x ∨ z = y := Sym2.mem_iff.1 hz
    obtain ⟨hc, ht⟩ := ear_passes hl hF hA hC₂ hn hh hxy hx hy hnot.1 hnot.2 hlt h100 hk hpos hzz
      pz hpz
    have hvi := hA _ (treeRoot_mem hF hx)
    have hvj := hA _ (treeRoot_mem hF hy)
    refine ⟨x, y, rfl, hlt, pivIdx_lt l (List.mem_toFinset.1 hvj.1), hc, ht, h100,
      depth_adj_le H X hy hxy, depth_adj_le H X hx hxy.symm,
      ear_nodup hF hA hx hy hnot.1 hnot.2, ear_chain hF hA hx hy hxy, rfl,
      piv_get l (List.mem_toFinset.1 hvi.1)⟩
  choose! xf yf hxyf using hdata
  -- the class (owner pair) of a chord
  set cls : Sym2 V → ℕ × ℕ := fun e => (oI (xf e), oI (yf e) - oI (xf e)) with hcls
  have hmaps : ∀ e ∈ E, cls e ∈ (range l.length) ×ˢ (range l.length) := by
    intro e he
    obtain ⟨-, hlt, hyl, -⟩ := hxyf e he
    simp only [hcls, Finset.mem_product, Finset.mem_range]
    omega
  unfold midW
  rw [← hE, ← Finset.sum_fiberwise_of_maps_to hmaps]
  have hclass : ∀ c ∈ (range l.length) ×ˢ (range l.length),
      ∑ e ∈ E.filter (fun e => cls e = c), ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X e) ≤
        max Ccap C3 * (if 1 ≤ c.2 ∧ c.1 + c.2 < l.length then
          midF P.GS d K (min h n) (ivl l c.1 c.2) else 0) := by
    intro c _
    by_cases hne : (E.filter (fun e => cls e = c)).Nonempty
    · obtain ⟨e₀, he₀⟩ := hne
      obtain ⟨he₀E, he₀c⟩ := Finset.mem_filter.1 he₀
      obtain ⟨-, hlt₀, hyl₀, -⟩ := hxyf e₀ he₀E
      have hc1 : c.1 = oI (xf e₀) := by rw [← he₀c]
      have hc2 : c.2 = oI (yf e₀) - oI (xf e₀) := by rw [← he₀c]
      have hcond : 1 ≤ c.2 ∧ c.1 + c.2 < l.length := by omega
      rw [if_pos hcond]
      set J := ivl l c.1 c.2 with hJ
      have hJl : J.length = c.2 + 1 := ivl_length l c.1 c.2 hcond.2
      have hJi : midIvl P.GS J := ivl_ivl l P hl c.1 c.2 hcond.2
      have hmidF : midF P.GS d K (min h n) J = min (midCap d c.2) (midFSum P.GS d K (min h n) J) := by
        unfold midF; rw [if_pos hJi, hJl, Nat.add_sub_cancel]
      rw [hmidF]
      set Ec := E.filter (fun e => cls e = c) with hEc
      -- members of the class
      have hmem : ∀ e ∈ Ec, oI (xf e) = c.1 ∧ oI (yf e) - oI (xf e) = c.2 := by
        intro e he
        have := (Finset.mem_filter.1 he).2
        rw [← this]; exact ⟨rfl, rfl⟩
      -- bound A: through the completion sum, fibers of size at most 3
      have hboundA : ∑ e ∈ Ec, ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X e) ≤
          C3 * midFSum P.GS d K (min h n) J := by
        classical
        set T := (shortLists V).filter (fun κ => midCompl P.GS J κ ∧
          midTestF P.GS K (min h n) J κ) with hT
        set earf : Sym2 V → List V := fun e => ear P l a.1 a.2 (xf e) (yf e) with hearf
        have hmapsT : ∀ e ∈ Ec, earf e ∈ T := by
          intro e he
          obtain ⟨-, -, -, hcm, htst, -, -, -, hnd, -⟩ := hxyf e (Finset.mem_filter.1 he).1
          obtain ⟨h1, h2⟩ := hmem e he
          rw [h2, h1] at hcm htst
          exact Finset.mem_filter.2 ⟨mem_shortLists hnd.length_le_card, hcm, htst⟩
        have hw : ∀ e ∈ Ec, ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X e) ≤
            (d : ℝ) ^ 4 * ((d : ℝ)⁻¹) ^ ((earf e).length - 1) := by
          intro e he
          obtain ⟨-, -, -, -, -, -, hd1', hd2', -, -, hed, -⟩ := hxyf e (Finset.mem_filter.1 he).1
          rw [hed, hearf]
          simp only
          rw [hEL, show dep (xf e) + dep (yf e) + 4 - 1 = dep (xf e) + dep (yf e) + 3 by omega]
          exact ear_weight hd1 hd1' hd2'
        have hfib : ∀ κ ∈ T, (Ec.filter (fun e => earf e = κ)).card ≤ 3 := by
          intro κ _
          have hinj : Set.InjOn (fun e => dep (yf e)) (Ec.filter (fun e => earf e = κ)) := by
            intro e₁ h₁ e₂ h₂ hdd
            obtain ⟨h₁E, h₁κ⟩ := Finset.mem_filter.1 h₁
            obtain ⟨h₂E, h₂κ⟩ := Finset.mem_filter.1 h₂
            obtain ⟨he₁, -⟩ := hxyf e₁ (Finset.mem_filter.1 h₁E).1
            obtain ⟨he₂, -⟩ := hxyf e₂ (Finset.mem_filter.1 h₂E).1
            simp only at hdd
            have y1 := hEy (xf e₁) (yf e₁)
            have y2 := hEy (xf e₂) (yf e₂)
            have x1 := hEx (xf e₁) (yf e₁)
            have x2 := hEx (xf e₂) (yf e₂)
            simp only [hearf] at h₁κ h₂κ
            rw [h₁κ] at y1 x1
            rw [h₂κ] at y2 x2
            rw [hdd] at y1 x1
            rw [y1] at y2; rw [x1] at x2
            rw [he₁, he₂, Option.some.inj y2, Option.some.inj x2]
          have hsub : (Ec.filter (fun e => earf e = κ)).image (fun e => dep (yf e)) ⊆
              Finset.Icc ((κ.length - 5) / 2) ((κ.length - 3) / 2) := by
            intro m hm
            obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hm
            obtain ⟨heE, heκ⟩ := Finset.mem_filter.1 he
            obtain ⟨-, -, -, -, -, -, hd1', hd2', -⟩ := hxyf e (Finset.mem_filter.1 heE).1
            have hl' := hEL (xf e) (yf e)
            simp only [hearf] at heκ
            rw [heκ] at hl'
            rw [Finset.mem_Icc, hl']
            omega
          calc (Ec.filter (fun e => earf e = κ)).card
              = ((Ec.filter (fun e => earf e = κ)).image (fun e => dep (yf e))).card :=
                (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.Icc ((κ.length - 5) / 2) ((κ.length - 3) / 2)).card :=
                Finset.card_le_card hsub
            _ ≤ 3 := by simp; omega
        calc ∑ e ∈ Ec, ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X e)
            ≤ ∑ e ∈ Ec, (d : ℝ) ^ 4 * ((d : ℝ)⁻¹) ^ ((earf e).length - 1) :=
              Finset.sum_le_sum hw
          _ = ∑ κ ∈ T, ∑ e ∈ Ec.filter (fun e => earf e = κ),
                (d : ℝ) ^ 4 * ((d : ℝ)⁻¹) ^ (κ.length - 1) := by
              rw [← Finset.sum_fiberwise_of_maps_to hmapsT]
              refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun e he => ?_
              rw [(Finset.mem_filter.1 he).2]
          _ = ∑ κ ∈ T, ((Ec.filter (fun e => earf e = κ)).card : ℝ) *
                ((d : ℝ) ^ 4 * ((d : ℝ)⁻¹) ^ (κ.length - 1)) := by
              refine Finset.sum_congr rfl fun κ _ => ?_
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ κ ∈ T, (3 : ℝ) * ((d : ℝ) ^ 4 * ((d : ℝ)⁻¹) ^ (κ.length - 1)) :=
              Finset.sum_le_sum fun κ hκ => mul_le_mul_of_nonneg_right
                (by exact_mod_cast hfib κ hκ) (by positivity)
          _ = C3 * midFSum P.GS d K (min h n) J := by
              rw [hC3, midFSum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun κ _ => by ring
      -- bound B: the cap, through paths from the first pivot
      have hboundB : ∑ e ∈ Ec, ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X e) ≤ Ccap * midCap d c.2 := by
        have hc1l : c.1 < l.reverse.length := by rw [List.length_reverse]; omega
        obtain ⟨vi, hvi⟩ : ∃ vi, l.reverse[c.1]? = some vi :=
          ⟨l.reverse[c.1], List.getElem?_eq_getElem hc1l⟩
        set Lf : Sym2 V → List V := fun e =>
          (ear P l a.1 a.2 (xf e) (yf e)).drop (1 + dep (yf e)) with hLf
        have hLlen : ∀ e, (Lf e).length = dep (xf e) + 3 := by
          intro e
          simp only [hLf, List.length_drop]
          rw [hEL]; omega
        have hL0 : ∀ e, (Lf e)[0]? = some (yf e) := by
          intro e; simp only [hLf]; rw [List.getElem?_drop, Nat.add_zero]
          exact hEy (xf e) (yf e)
        have hL1 : ∀ e, (Lf e)[1]? = some (xf e) := by
          intro e; simp only [hLf]; rw [List.getElem?_drop, show 1 + dep (yf e) + 1 = 2 + dep (yf e) by
            omega]
          exact hEx (xf e) (yf e)
        set m := c.2 / 200 + 1 with hm
        have hmapsL : ∀ e ∈ Ec, Lf e ∈ (liveSet P.GS vi).filter (fun L => m ≤ L.length) := by
          intro e he
          obtain ⟨-, -, -, -, -, h100, hd1', hd2', hnd, hch, -, hpv⟩ :=
            hxyf e (Finset.mem_filter.1 he).1
          obtain ⟨h1, h2⟩ := hmem e he
          refine Finset.mem_filter.2 ⟨(mem_liveSet P.GS).2 ⟨?_, hnd.sublist (List.drop_sublist _ _),
            hch.drop _⟩, ?_⟩
          · simp only [hLf]
            rw [List.getLast?_drop, if_neg (by rw [hEL]; omega), ear_getLast]
            rw [h1, hvi] at hpv
            exact hpv.symm ▸ rfl
          · rw [hLlen, hm]; rw [h2] at h100; omega
        have hinjL : ∀ e₁ ∈ Ec, ∀ e₂ ∈ Ec, Lf e₁ = Lf e₂ → e₁ = e₂ := by
          intro e₁ h₁ e₂ h₂ hL
          obtain ⟨he₁, -⟩ := hxyf e₁ (Finset.mem_filter.1 h₁).1
          obtain ⟨he₂, -⟩ := hxyf e₂ (Finset.mem_filter.1 h₂).1
          have a0 := hL0 e₁; have a1 := hL1 e₁
          rw [hL, hL0 e₂] at a0; rw [hL, hL1 e₂] at a1
          rw [he₁, he₂, Option.some.inj a0, Option.some.inj a1]
        have hwL : ∀ e ∈ Ec, ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X e) ≤
            (d : ℝ) ^ 8 * ((d : ℝ)⁻¹) ^ (2 * (Lf e).length) := by
          intro e he
          obtain ⟨-, -, -, -, -, -, hd1', hd2', -, -, hed, -⟩ := hxyf e (Finset.mem_filter.1 he).1
          rw [hed, hLlen]
          exact mc_pow_le hd1 (by omega)
        have hcap := cap_count hd P.GS (P.GS_degree_le) vi m
        have hmc : ((d : ℝ)⁻¹) ^ m ≤ midCap d c.2 := by
          unfold midCap
          exact pow_le_pow_of_le_one hdi0 (inv_le_one_of_one_le₀ (by exact_mod_cast hd1)) (by omega)
        calc ∑ e ∈ Ec, ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X e)
            ≤ ∑ e ∈ Ec, (d : ℝ) ^ 8 * ((d : ℝ)⁻¹) ^ (2 * (Lf e).length) := Finset.sum_le_sum hwL
          _ = (d : ℝ) ^ 8 * ∑ L ∈ Ec.image Lf, ((d : ℝ)⁻¹) ^ (2 * L.length) := by
              rw [Finset.sum_image hinjL, Finset.mul_sum]
          _ ≤ (d : ℝ) ^ 8 * ∑ L ∈ (liveSet P.GS vi).filter (fun L => m ≤ L.length),
                ((d : ℝ)⁻¹) ^ (2 * L.length) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_
                fun _ _ _ => by positivity) (by positivity)
              intro L hL
              obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hL
              exact hmapsL e he
          _ ≤ (d : ℝ) ^ 8 * (2 * ((d : ℝ) + 1) * ((d : ℝ)⁻¹) ^ m) :=
              mul_le_mul_of_nonneg_left hcap (by positivity)
          _ ≤ (d : ℝ) ^ 8 * (2 * ((d : ℝ) + 1) * midCap d c.2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmc (by positivity))
                (by positivity)
          _ = Ccap * midCap d c.2 := by rw [hCcap]; ring
      -- combine the two bounds
      have hM := midCap_pos hd c.2
      have hS0 := midFSum_nonneg P.GS (d := d) K (min h n) J
      rcases le_total (midCap d c.2) (midFSum P.GS d K (min h n) J) with hle | hle
      · rw [min_eq_left hle]
        exact hboundB.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hM.le)
      · rw [min_eq_right hle]
        exact hboundA.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hS0)
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty]
      refine mul_nonneg (by positivity) ?_
      split_ifs
      · exact midF_nonneg P.GS hd K (min h n) _
      · exact le_rfl
  -- sum over the classes
  have hfin : ∑ c ∈ (range l.length) ×ˢ (range l.length), (if 1 ≤ c.2 ∧ c.1 + c.2 < l.length then
      midF P.GS d K (min h n) (ivl l c.1 c.2) else 0) = midLHS P.GS d K (min h n) l := by
    rw [Finset.sum_product, Finset.sum_comm]
    unfold midLHS
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    split_ifs with h1
    · rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun i _ => rfl
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    · refine Finset.sum_eq_zero fun i _ => ?_
      rw [if_neg (fun h' => h1 h'.1)]
  calc ∑ c ∈ (range l.length) ×ˢ (range l.length),
        ∑ e ∈ E.filter (fun e => cls e = c), ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X e)
      ≤ ∑ c ∈ (range l.length) ×ˢ (range l.length), max Ccap C3 *
          (if 1 ≤ c.2 ∧ c.1 + c.2 < l.length then midF P.GS d K (min h n) (ivl l c.1 c.2) else 0) :=
        Finset.sum_le_sum hclass
    _ = max Ccap C3 * midLHS P.GS d K (min h n) l := by rw [← Finset.mul_sum, hfin]

end earasm

/-! ## The node theorem (frozen statement; plan signature) -/

/-- **[F-MID] Middle-pivot ears** (frozen statement `SCForestNodes.lean:208`, plan signature with the
`may_assume` hypotheses; forest.md §2.2: "Count here the ears with `(1/2−ε)ℓ ≤ k−i ≤ ℓ/2, ℓ ≤ 100N`
(F3). … Cap the sum at `M_ℓ = C_d d^{-ℓ/200}` and call the result `F_ℓ(J)`. … We claim (F5) …
Uncap the right side of (F5) … This implies `ℓ'−ℓ ≤ Ch` in either case. Thus each cycle contributes
at most `Ch` times its nominal weight. The sum along the pivots of the nominal cycle weight at a
vertex is charged by the full cycle estimate. This bounds the total in (F3) by `C h Z`.").
Proved from `mid_of_parts` (the probabilistic comparisons of (F5) and the cycle charge), `mid_ear`
(MID-EAR) and `mid_uncap` (MID-UNCAP); the hypothesis `H_ear_traj` of the plan signature is not
needed. -/
theorem mid_charged {d : ℕ} (hd : 2 ≤ d) (C₂ : ℝ) (hC₂ : 0 ≤ C₂)
    (H_cond_path_mass : RouteMassStmt d) (H_ear_traj : EarTrajStmt d)
    (H_pref_max : PrefMaxStmt d) :
    Charged d (extAdm d) (fun h => (h : ℝ) + 1) (midQ d C₂) := by
  exact mid_of_parts hd C₂ hC₂ (mid_ear hd) (mid_uncap hd) H_cond_path_mass H_pref_max

/-- The same theorem under the name requested by the workflow task. -/
theorem mid_charged_proof {d : ℕ} (hd : 2 ≤ d) (C₂ : ℝ) (hC₂ : 0 ≤ C₂)
    (H_cond_path_mass : RouteMassStmt d) (H_ear_traj : EarTrajStmt d)
    (H_pref_max : PrefMaxStmt d) :
    Charged d (extAdm d) (fun h => (h : ℝ) + 1) (midQ d C₂) :=
  mid_charged hd C₂ hC₂ H_cond_path_mass H_ear_traj H_pref_max

end N
end SCForest
end CritFPTAS
