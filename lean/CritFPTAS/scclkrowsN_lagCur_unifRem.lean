import CritFPTAS.SCClkRowsDefsStmt

/-!
# CLOCKS-ROWS node [C4C-LAG] `lagCur_unifRem` (obligation `scclkrows`, round 1)

Frozen statement: `lean/CritFPTAS/SCClkRowsNodes.lean:134` (v1),
`theorem CritFPTAS.SCClkRows.N.lagCur_unifRem {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Type)
[Fintype V] [DecidableEq V] (P : DirectedProblem V d) (h : ℕ), UnifRem P.bareLiveP (lagCur P h) C`.
Node-file convention (report §11.2): namespace `CritFPTAS.SCClkRows.NP`, main theorem
`NP.lagCur_unifRem` with the frozen signature verbatim; `NP.lagCur_unifRem_proof` is the same
theorem under the name of the prover task. No `may_assume`. Helpers are prefixed `lagCur_unifRem_`.

Source (clocks.md (C4)): "For fixed time difference of the two pivots the total `G^H(i,j)` over the
corresponding pairs is a charge uniform in that difference. Indeed the index of the first repeated
vertex determines at most one departure for this difference"; exterior.tex (forecasts):
`‖P{I = j−k | 𝓕_j}‖_* ≤ 1`.

## Proof (constant `C = d²`)

Fix a bare-live history `u` at time `t` with bare path `l = [v_t, …, v_0]` and `h ≤ t`; put
`z = v_{t−h}` (`= l[h]`).

1. **Paths as lists.** `G^H(i,y) = Σ_{q ∈ pl H i y} d^{-(|q|-1)}` (`Walks.greenFn_eq_pl`). For a
   current root `i` (adjacent to `v_t`), a root `y ≠ i` adjacent to `z` and a simple path
   `q = [i, …, y]` of `H = G[S] − V(P_t)`, the list `σ = q.reverse ++ l` is a live list of `G[S]`
   from the root extending `l`, its head `y` is adjacent to `z ∈ σ`, `z` is not the second vertex of
   `σ` (`|q| ≥ 2` and `q` avoids `l`), and `pivIdx σ z = t − h` (`lagCur_unifRem_sigma`). The map
   `(i, y, q) ↦ σ` is injective (`List.append_cancel_right`, the head and last vertex of `q`).
2. **Failing trajectories** (adapted from SC-FOREST [EAR-TRAJ] (ii), `SCForestN_ear_traj.lean`, with
   the forward index `j + a` replaced by an arbitrary index `c`, and its input [ROUTE-MASS]
   `cond_path_mass` copied from `SCForestN_cond_path_mass.lean`, both outside this obligation's
   import closure): the masses `d^{-(|σ| − t)}` of such pairs `(σ, z)` with `pivIdx σ z = c` add up
   to at most `Pr(I = c | 𝓕_t)`, read at a final horizon `n ≥ |σ|` (`lagCur_unifRem_traj`). Since
   `d^{-(|q|-1)} = d² · d^{-(|σ| − t)}`, `lagCur P h t u ≤ d² · Pr(I = t − h | 𝓕_t)`.
3. **Backward-lag forecasts.** With `Y_s = 1{h ≤ s, I = s − h}` the forecasts are
   `fcast n Y t u = Pr(I = t − h | 𝓕_t)` and on every word at most one departure `s` has
   `I = s − h` (`lagCur_unifRem_count`), so `SCGreen.fcast_unifRem` gives the cost norm `1`; at the
   horizon `n = |V|` every bare-live row has `t < n`. Monotonicity and scaling of `remSum`
   (`s1_remSum_mono`, `s1_remSum_smul`) give `‖lagCur P h‖_* ≤ d²`.

## Reused (exact names)

`SCGreen.fcast_unifRem`, `SCGreen.fcast`, `SCGreen.bareFail`, `SCGreen.repIdx`, `SCGreen.barePath`,
`SCGreen.bare_path_mass_spec`, `SCGreen.bare_path_mass_row` (root, sngreen); `SCForest.pivIdx`,
`SCForest.pivAt`, `SCForest.exH`, `SCForest.exX`, `SCForest.extG`, `SCForest.extRoots`
(SCForestDefs); `DirectedProblem.bdc_step`, `DirectedProblem.avgL_slot_ind`,
`DirectedProblem.slot_cover`, `DirectedProblem.slot_inj`, `DirectedProblem.bareRun_ext`;
`Walks.greenFn_eq_pl`, `Walks.mem_pl`, `Walks.wd`, `Walks.sum_le_of_inj`, `Walks.IsLive`,
`Walks.liveSet`, `Walks.mem_liveSet`; `s1_condE_smul`, `s1_condE_sum`, `s1_condE_mono_at`,
`s1_ext_tail`, `s1_ext_zero`, `s1_remSum_mono`, `s1_remSum_smul`; `DeletionTree.am_avgL_const`,
`am_avgL_sub`, `am_avgL_mono`, `SCGreen.fcast_nonneg`; Mathlib/core `Finset.sum_sigma`,
`Finset.sum_fiberwise_of_maps_to`, `Finset.sum_range_sub`, `Finset.sum_boole`, `Finset.card_le_one`,
`List.isChain_append`, `List.isChain_reverse`, `List.nodup_append`, `List.idxOf_append_of_notMem`,
`List.Nodup.idxOf_getElem`, `List.getElem?_reverse`, `List.append_cancel_right`,
`List.reverse_injective`, `List.Nodup.length_le_card`. Adapted copies (renamed with the prefix
`lagCur_unifRem_`): SC-FOREST `ear_traj_condE_sub`, `ear_traj_avgL_sum`, `ear_traj_condE_one`,
`ear_traj_condE_tower`, `ear_traj_A`, `ear_traj_fail_none`, `ear_traj_fail_some`,
`ear_traj_fail_ext`, `ear_traj_fail_step`, `ear_traj_step_none`, `ear_traj_repIdx`,
`ear_traj_slot`, `ear_traj_pw`, `ear_traj_int`, `ear_traj_m`, `ear_traj` (ii); `cnp_pred`
(SCForestN_condE_path); `cond_path_mass_live_suffix`, `cond_path_mass_next`,
`cond_path_mass_next_unique`, `cond_path_mass_split`, `cond_path_mass_dead`, `cond_path_mass`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCClkRows
namespace NP

open Finset Walks SimpleGraph SCGreen DeletionTree

/-! ## Generic facts about `condE` (copied from SC-FOREST `ear_traj`) -/

section generic

variable {d : ℕ}

lemma lagCur_unifRem_condE_sub (F G : Fn d) : ∀ (k t : ℕ) (w : Word d t),
    condE (fun t w => F t w - G t w) k t w = condE F k t w - condE G k t w
  | 0, _, _ => rfl
  | k + 1, t, w => by
    simp only [condE]
    rw [← am_avgL_sub]
    congr 1; funext ℓ; exact lagCur_unifRem_condE_sub F G k _ _

lemma lagCur_unifRem_avgL_sum {ι : Type*} (s : Finset ι) (f : ι → Letter d → ℝ) :
    avgL (fun ℓ => ∑ i ∈ s, f i ℓ) = ∑ i ∈ s, avgL (f i) := by
  unfold avgL; rw [Finset.sum_comm, Finset.mul_sum]

lemma lagCur_unifRem_condE_one (F : Fn d) {t : ℕ} (w : Word d t) :
    condE F 1 t w = avgL (fun ℓ => F (t + 1) (ext w ℓ)) := rfl

lemma lagCur_unifRem_condE_tower (F : Fn d) : ∀ (k t : ℕ) (w : Word d t),
    condE (fun t w => condE F 1 t w) k t w = condE F (k + 1) t w
  | 0, _, _ => rfl
  | k + 1, t, w => by
    show avgL (fun ℓ => condE (fun t w => condE F 1 t w) k (t + 1) (ext w ℓ)) =
      avgL (fun ℓ => condE F (k + 1) (t + 1) (ext w ℓ))
    congr 1; funext ℓ; exact lagCur_unifRem_condE_tower F k _ _

end generic

/-! ## Live lists (copied from SC-FOREST `cond_path_mass`) -/

section lists

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem lagCur_unifRem_live_suffix {G : SimpleGraph V} [DecidableRel G.Adj] {a : V}
    {l σ : List V} (hσ : IsLive G a σ) (hs : l <:+ σ) (hl : l ≠ []) : IsLive G a l := by
  obtain ⟨q, rfl⟩ := hs
  refine ⟨?_, List.Nodup.sublist (List.sublist_append_right q l) hσ.2.1,
    hσ.2.2.right_of_append⟩
  have h1 := hσ.1
  rw [List.getLast?_append] at h1
  cases hx : l.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.1 hx) hl
  | some x =>
    rw [hx, Option.some_or] at h1
    exact h1

theorem lagCur_unifRem_next {p σ : List V} (hs : p <:+ σ) (hlen : p.length < σ.length) :
    ∃ x, x :: p <:+ σ := by
  obtain ⟨q, rfl⟩ := hs
  have hq : q ≠ [] := by
    rintro rfl
    simp at hlen
  refine ⟨q.getLast hq, q.dropLast, ?_⟩
  conv_rhs => rw [← List.dropLast_append_getLast hq]
  simp

theorem lagCur_unifRem_next_unique {p σ : List V} {x y : V} (hx : x :: p <:+ σ)
    (hy : y :: p <:+ σ) : x = y := by
  have := (List.suffix_of_suffix_length_le hx hy (by simp)).eq_of_length (by simp)
  exact (List.cons.inj this).1

theorem lagCur_unifRem_split (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) (n : ℕ)
    (p : List V) (hp : p.length < n) (f : List V → ℝ) :
    ∑ x : V, (if IsLive G a (x :: p) then
        ∑ σ ∈ (liveSet G a).filter (fun σ => σ.length = n ∧ x :: p <:+ σ), f σ else 0) =
      ∑ σ ∈ (liveSet G a).filter (fun σ => σ.length = n ∧ p <:+ σ), f σ := by
  have h1 : ∀ x : V, (if IsLive G a (x :: p) then
      ∑ σ ∈ (liveSet G a).filter (fun σ => σ.length = n ∧ x :: p <:+ σ), f σ else 0) =
      ∑ σ ∈ liveSet G a, (if σ.length = n ∧ x :: p <:+ σ then f σ else 0) := by
    intro x
    rw [← Finset.sum_filter]
    by_cases hx : IsLive G a (x :: p)
    · rw [if_pos hx]
    · rw [if_neg hx]
      symm
      refine Finset.sum_eq_zero fun σ hσ => ?_
      rw [Finset.mem_filter, mem_liveSet] at hσ
      exact absurd (lagCur_unifRem_live_suffix hσ.1 hσ.2.2 (List.cons_ne_nil x p)) hx
  rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases h : σ.length = n ∧ p <:+ σ
  · rw [if_pos h]
    obtain ⟨x0, hx0⟩ := lagCur_unifRem_next h.2 (by omega)
    rw [Finset.sum_eq_single x0]
    · rw [if_pos ⟨h.1, hx0⟩]
    · intro x _ hne
      rw [if_neg]
      rintro ⟨-, hx⟩
      exact hne (lagCur_unifRem_next_unique hx hx0)
    · intro hn
      exact absurd (Finset.mem_univ x0) hn
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact h ⟨h1, (List.suffix_cons x p).trans h2⟩

end lists

/-! ## The bare walk: path masses and failure data -/

section bare

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- The arrival vertex is the second vertex of the bare path (copy of SC-FOREST `cnp_pred`). -/
lemma lagCur_unifRem_pred : ∀ {t : ℕ} (w : Word d t) (bs : BareState V), P.bareRun w = some bs →
    bs.pred = (barePath P w)[1]?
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
    rw [hp, List.getElem?_cons_succ]
    cases hl : barePath P (Fin.tail w) with
    | nil => rw [hl] at hhead; simp at hhead
    | cons a rest =>
      rw [hl] at hhead
      simp only [List.head?_cons, Option.some.injEq] at hhead
      simp [hhead]

/-- The forecast of a bare-path functional vanishes on a bare-dead history. -/
theorem lagCur_unifRem_dead (Φ : List V → ℝ) : ∀ (m j : ℕ) (u : Word d j),
    P.bareRun u = none →
    condE (fun _ w => if (P.bareRun w).isSome then Φ (barePath P w) else 0) m j u = 0
  | 0, j, u, h => by
    show (if (P.bareRun u).isSome then Φ (barePath P u) else 0) = 0
    rw [h]
    rfl
  | m + 1, j, u, h => by
    show DeletionTree.avgL (fun ℓ => condE
      (fun _ w => if (P.bareRun w).isSome then Φ (barePath P w) else 0) m (j + 1) (ext u ℓ)) = 0
    have h0 : ∀ ℓ : Letter d, condE
        (fun _ w => if (P.bareRun w).isSome then Φ (barePath P w) else 0) m (j + 1)
          (ext u ℓ) = 0 := by
      intro ℓ
      refine lagCur_unifRem_dead Φ m (j + 1) (ext u ℓ) ?_
      rw [P.bareRun_ext, h]
      rfl
    simp only [h0]
    unfold DeletionTree.avgL
    simp

/-- **Conditional path mass** (copy of SC-FOREST [ROUTE-MASS] `cond_path_mass`): from a bare-live
history `u` at time `j`, the forecast over `m` moves of a functional of the bare path is the sum
over the live lists of length `j + m + 1` extending `barePath P u` of `d^{-m}` times the
functional. -/
theorem lagCur_unifRem_path_mass (hd : 2 ≤ d) (Φ : List V → ℝ) (m : ℕ) {j : ℕ} (u : Word d j)
    (hu : (P.bareRun u).isSome = true) :
    condE (fun _ w => if (P.bareRun w).isSome then Φ (barePath P w) else 0) m j u =
      ∑ σ ∈ (liveSet P.GS P.root).filter
          (fun σ => σ.length = j + m + 1 ∧ barePath P u <:+ σ),
        ((d : ℝ)⁻¹) ^ m * Φ σ := by
  induction m generalizing j with
  | zero =>
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hu
    obtain ⟨hlive, hlen, -, -, -, -⟩ := bare_path_mass_spec P u bs hbs
    show (if (P.bareRun u).isSome then Φ (barePath P u) else 0) = _
    rw [if_pos hu]
    have hL : (liveSet P.GS P.root).filter
        (fun σ => σ.length = j + 0 + 1 ∧ barePath P u <:+ σ) = {barePath P u} := by
      ext σ
      rw [Finset.mem_filter, mem_liveSet, Finset.mem_singleton]
      constructor
      · rintro ⟨-, hσl, hs⟩
        exact (hs.eq_of_length (by rw [hlen, hσl])).symm
      · rintro rfl
        exact ⟨hlive, by rw [hlen], List.suffix_refl _⟩
    rw [hL, Finset.sum_singleton, pow_zero, one_mul]
  | succ m ih =>
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hu
    obtain ⟨-, hlen, -, -, -, -⟩ := bare_path_mass_spec P u bs hbs
    let Ψ : List V → ℝ := fun l =>
      ∑ σ ∈ (liveSet P.GS P.root).filter (fun σ => σ.length = j + 1 + m + 1 ∧ l <:+ σ),
        ((d : ℝ)⁻¹) ^ m * Φ σ
    have hstep : ∀ ℓ : Letter d,
        condE (fun _ w => if (P.bareRun w).isSome then Φ (barePath P w) else 0) m (j + 1)
          (ext u ℓ) =
        if (P.bareRun (ext u ℓ)).isSome then Ψ (barePath P (ext u ℓ)) else 0 := by
      intro ℓ
      by_cases h : (P.bareRun (ext u ℓ)).isSome
      · rw [if_pos h]
        exact ih (ext u ℓ) h
      · rw [if_neg h]
        exact lagCur_unifRem_dead P Φ m (j + 1) (ext u ℓ) (Option.not_isSome_iff_eq_none.1 h)
    have hrow := bare_path_mass_row P hd Ψ u
    rw [if_pos hu] at hrow
    show DeletionTree.avgL (fun ℓ => condE
      (fun _ w => if (P.bareRun w).isSome then Φ (barePath P w) else 0) m (j + 1) (ext u ℓ)) = _
    rw [show (fun ℓ => condE
        (fun _ w => if (P.bareRun w).isSome then Φ (barePath P w) else 0) m (j + 1) (ext u ℓ)) =
        fun ℓ => if (P.bareRun (ext u ℓ)).isSome then Ψ (barePath P (ext u ℓ)) else 0 from
      funext hstep]
    unfold DeletionTree.avgL
    have key : (((d.factorial * d : ℕ) : ℝ))⁻¹ * ∑ ℓ : Letter d,
        (if (P.bareRun (ext u ℓ)).isSome then Ψ (barePath P (ext u ℓ)) else 0) =
        (d : ℝ)⁻¹ * ∑ x : V, (if IsLive P.GS P.root (x :: barePath P u) then
          Ψ (x :: barePath P u) else 0) := by
      have hpos : 0 < mass d j := by
        unfold mass
        have : (0 : ℝ) < ((d.factorial * d : ℕ) : ℝ) := by
          have : 0 < d.factorial * d := Nat.mul_pos (Nat.factorial_pos d) (by omega)
          exact_mod_cast this
        positivity
      apply mul_left_cancel₀ hpos.ne'
      rw [← hrow, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      split_ifs
      · simp only [mass, pow_succ]
        ring
      · simp
    rw [key]
    rw [show j + (m + 1) + 1 = j + 1 + m + 1 by omega]
    rw [← lagCur_unifRem_split P.GS P.root (j + 1 + m + 1) (barePath P u)
      (by rw [hlen]; omega)
      (fun σ => ((d : ℝ)⁻¹) ^ (m + 1) * Φ σ)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [pow_succ]
      ring
    · simp

/-- The indicator of "bare-live with bare path `σ`". -/
noncomputable def lagCur_unifRem_A (σ : List V) : Fn d := fun _ w =>
  if (P.bareRun w).isSome then (if barePath P w = σ then (1 : ℝ) else 0) else 0

/-- The indicator of `{I = c}`: the first failure is a repeat of the vertex visited at time `c`
(read on the whole word). -/
def lagCur_unifRem_rep (c : ℕ) : Fn d := fun _ w =>
  match bareFail P w with
  | some (_, some i) => if i = c then 1 else 0
  | _ => 0

lemma lagCur_unifRem_rep_nonneg (c t : ℕ) (w : Word d t) : 0 ≤ lagCur_unifRem_rep P c t w := by
  unfold lagCur_unifRem_rep
  split
  · split_ifs <;> norm_num
  · exact le_rfl

lemma lagCur_unifRem_fail_none : ∀ {t : ℕ} (w : Word d t) (bs : BareState V),
    P.bareRun w = some bs → bareFail P w = none
  | 0, _, _, _ => rfl
  | t + 1, w, bs, h => by
    have h' : (P.bareRun (Fin.tail w)).bind (fun bs => P.bareStep bs (w 0)) = some bs := h
    obtain ⟨bs0, hb0, hstep⟩ := Option.bind_eq_some_iff.1 h'
    have ih := lagCur_unifRem_fail_none (Fin.tail w) bs0 hb0
    simp only [bareFail, ih, hb0, hstep]

lemma lagCur_unifRem_fail_some : ∀ {t : ℕ} (w : Word d t),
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
        obtain ⟨x, hx⟩ := lagCur_unifRem_fail_some (Fin.tail w) hb
        rw [hf] at hx
        exact absurd hx (by simp)
      | some bs0 =>
        have h' : (P.bareRun (Fin.tail w)).bind (fun bs => P.bareStep bs (w 0)) = none := h
        rw [hb] at h'
        have hs : P.bareStep bs0 (w 0) = none := h'
        exact ⟨(t + 1, repIdx P bs0 (barePath P (Fin.tail w)) (w 0)),
          by simp only [bareFail, hf, hb, hs]⟩

lemma lagCur_unifRem_fail_ext {t : ℕ} (w : Word d t) (ℓ : Letter d) {x : ℕ × Option ℕ}
    (h : bareFail P w = some x) : bareFail P (ext w ℓ) = some x := by
  simp only [bareFail, s1_ext_tail, h]

lemma lagCur_unifRem_fail_step {t : ℕ} (w : Word d t) (ℓ : Letter d) (bs : BareState V)
    (hb : P.bareRun w = some bs) (hs : P.bareStep bs ℓ = none) :
    bareFail P (ext w ℓ) = some (t + 1, repIdx P bs (barePath P w) ℓ) := by
  simp only [bareFail, s1_ext_tail, s1_ext_zero, lagCur_unifRem_fail_none P w bs hb, hb, hs]

lemma lagCur_unifRem_step_none {t : ℕ} (w : Word d t) (bs : BareState V)
    (hb : P.bareRun w = some bs) (ℓ : Letter d) (z : V) (hz : z ∈ barePath P w)
    (hs : P.slots bs.cur bs.pred (ℓ.1 ℓ.2) = some z) : P.bareStep bs ℓ = none := by
  obtain ⟨-, -, -, hvis, -, -⟩ := bare_path_mass_spec P w bs hb
  simp only [DirectedProblem.bareStep, hs]
  rw [if_neg (fun h => h.2 ((hvis z).2 hz))]

lemma lagCur_unifRem_repIdx {t : ℕ} (w : Word d t) (bs : BareState V)
    (hb : P.bareRun w = some bs)
    (ℓ : Letter d) (z : V) (hz : z ∈ barePath P w) (hzS : z ∈ P.S)
    (hs : P.slots bs.cur bs.pred (ℓ.1 ℓ.2) = some z) :
    repIdx P bs (barePath P w) ℓ = some (SCForest.pivIdx (barePath P w) z) := by
  obtain ⟨-, -, -, hvis, -, -⟩ := bare_path_mass_spec P w bs hb
  simp only [repIdx, hs]
  rw [if_pos ⟨hzS, (hvis z).2 hz⟩]
  rfl

lemma lagCur_unifRem_slot (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (bs : BareState V)
    (hb : P.bareRun w = some bs) (z : V)
    (hadj : ∀ x, (barePath P w).head? = some x → P.GS.Adj x z)
    (hpr : (barePath P w).tail.head? ≠ some z) :
    avgL (fun ℓ : Letter d => if P.slots bs.cur bs.pred (ℓ.1 ℓ.2) = some z then (1 : ℝ) else 0) =
      (d : ℝ)⁻¹ := by
  obtain ⟨-, -, hhead, -, hroot, hpred⟩ := bare_path_mass_spec P w bs hb
  have hA := hadj bs.cur hhead
  have hp : bs.pred ≠ some z := by
    rw [lagCur_unifRem_pred P w bs hb]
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

lemma lagCur_unifRem_pw (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (bs : BareState V)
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
    exact (lagCur_unifRem_slot P hd w bs hb p.2 h3 h4).symm
  rw [Finset.sum_congr rfl h1, ← lagCur_unifRem_avgL_sum]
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

lemma lagCur_unifRem_int (hd : 2 ≤ d) (K : Fn d) (R' : Finset (List V × V))
    (hR' : ∀ p ∈ R', p.2 ∈ p.1 ∧ (∀ x, p.1.head? = some x → P.GS.Adj x p.2) ∧
      p.1.tail.head? ≠ some p.2)
    (hK0 : ∀ (t : ℕ) (w : Word d t), P.bareRun w = none → 0 ≤ K t w)
    (hK1 : ∀ (t : ℕ) (w : Word d t) (bs : BareState V), P.bareRun w = some bs →
      ∃ Q : Letter d → ℝ, (∀ ℓ, 0 ≤ Q ℓ) ∧
        (∀ ℓ, ∀ p ∈ R', barePath P w = p.1 → P.slots bs.cur bs.pred (ℓ.1 ℓ.2) = some p.2 →
          1 ≤ Q ℓ) ∧ K t w = avgL Q) :
    ∀ (t : ℕ) (w : Word d t), ∑ p ∈ R', (d : ℝ)⁻¹ * lagCur_unifRem_A P p.1 t w ≤ K t w := by
  intro t w
  cases hb : P.bareRun w with
  | none =>
    have : ∀ p ∈ R', (d : ℝ)⁻¹ * lagCur_unifRem_A P p.1 t w = 0 := fun p _ => by
      simp [lagCur_unifRem_A, hb]
    rw [Finset.sum_eq_zero this]
    exact hK0 t w hb
  | some bs =>
    obtain ⟨Q, hQ0, hQ1, hK⟩ := hK1 t w bs hb
    rw [hK]
    have e : ∑ p ∈ R', (d : ℝ)⁻¹ * lagCur_unifRem_A P p.1 t w =
        ∑ _p ∈ R'.filter (fun p => barePath P w = p.1), (d : ℝ)⁻¹ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [lagCur_unifRem_A, hb, Option.isSome_some, if_true, mul_ite, mul_one, mul_zero]
    rw [e]
    refine lagCur_unifRem_pw P hd w bs hb _ (fun p hp => ?_) Q hQ0 (fun ℓ p hp hs => ?_)
    · obtain ⟨hpR, hpw⟩ := Finset.mem_filter.1 hp
      exact ⟨hpw, hR' p hpR⟩
    · obtain ⟨hpR, hpw⟩ := Finset.mem_filter.1 hp
      exact hQ1 ℓ p hpR hpw hs

lemma lagCur_unifRem_m (hd : 2 ≤ d) {j : ℕ} (u : Word d j)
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
      condE (fun t w => (d : ℝ)⁻¹ * lagCur_unifRem_A P p.1 t w) m j u := by
    intro p hp
    obtain ⟨hl, hs, hlen, -⟩ := hR' p hp
    rw [s1_condE_smul]
    have h' : condE (lagCur_unifRem_A P p.1) m j u =
        ∑ σ ∈ (liveSet P.GS P.root).filter
          (fun σ => σ.length = j + m + 1 ∧ barePath P u <:+ σ),
        ((d : ℝ)⁻¹) ^ m * (if σ = p.1 then (1 : ℝ) else 0) :=
      lagCur_unifRem_path_mass P hd (fun σ => if σ = p.1 then (1 : ℝ) else 0) m u hu
    rw [h']
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
    rw [if_pos (Finset.mem_filter.2 ⟨hl, hlen, hs⟩), pow_succ]
    ring
  rw [Finset.sum_congr rfl e1, ← s1_condE_sum]
  refine s1_condE_mono_at m j u (fun t' _ w' => ?_)
  exact lagCur_unifRem_int P hd K R' (fun p hp => (hR' p hp).2.2.2) hK0 hK1 t' w'

/-- **Failing trajectories at a fixed repeat index `c`** (SC-FOREST [EAR-TRAJ] (ii) with the
forward index `j + a` replaced by any `c`; forest.md §1 "on each realized path each event can occur
for at most one `j`"). From a bare-live history `u` at time `j`, the masses `d^{-(|σ| - j)}` of
the failing extensions `(σ, z)` with `pivIdx σ z = c` and `|σ| ≤ n` add up to at most
`Pr(I = c | 𝓕_j)` read at the final horizon `n`. -/
theorem lagCur_unifRem_traj (hd : 2 ≤ d) {j : ℕ} (u : Word d j)
    (hu : (P.bareRun u).isSome = true) (R : Finset (List V × V))
    (hR : ∀ σz ∈ R, σz.1 ∈ liveSet P.GS P.root ∧ barePath P u <:+ σz.1 ∧ σz.2 ∈ σz.1 ∧
        (∀ x, σz.1.head? = some x → P.GS.Adj x σz.2) ∧ σz.1.tail.head? ≠ some σz.2)
    (c n : ℕ) :
    ∑ σz ∈ R.filter (fun σz => SCForest.pivIdx σz.1 σz.2 = c ∧ σz.1.length ≤ n),
        ((d : ℝ)⁻¹) ^ (σz.1.length - j) ≤ condE (lagCur_unifRem_rep P c) (n - j) j u := by
  obtain ⟨bsu, hbsu⟩ := Option.isSome_iff_exists.1 hu
  have hlen_u : (barePath P u).length = j + 1 := (bare_path_mass_spec P u bsu hbsu).2.1
  have hlenR : ∀ p ∈ R, j + 1 ≤ p.1.length := fun p hp => hlen_u ▸ (hR p hp).2.1.length_le
  set S := R.filter (fun σz => SCForest.pivIdx σz.1 σz.2 = c ∧ σz.1.length ≤ n) with hS
  have hmaps : ∀ p ∈ S, (fun p : List V × V => p.1.length - 1 - j) p ∈ range (n - j) := by
    intro p hp
    obtain ⟨hpR, -, hpn⟩ := Finset.mem_filter.1 hp
    have := hlenR p hpR
    simp only [Finset.mem_range]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  set L : Fn d := lagCur_unifRem_rep P c with hL
  have hL0 : ∀ (t : ℕ) (w : Word d t) (bs : BareState V), P.bareRun w = some bs →
      L t w = 0 := by
    intro t w bs hb
    simp only [hL, lagCur_unifRem_rep, lagCur_unifRem_fail_none P w bs hb]
  have hm : ∀ m ∈ range (n - j),
      ∑ p ∈ S.filter (fun p => p.1.length - 1 - j = m), ((d : ℝ)⁻¹) ^ (p.1.length - j) ≤
        condE (fun t w => condE L 1 t w - L t w) m j u := by
    intro m _
    have hfib : ∀ p ∈ S.filter (fun p => p.1.length - 1 - j = m),
        p ∈ R ∧ SCForest.pivIdx p.1 p.2 = c ∧ p.1.length = j + m + 1 := by
      intro p hp
      obtain ⟨hpS, hpm⟩ := Finset.mem_filter.1 hp
      obtain ⟨hpR, hpiv, -⟩ := Finset.mem_filter.1 hpS
      have := hlenR p hpR
      exact ⟨hpR, hpiv, by omega⟩
    rw [Finset.sum_congr rfl (fun p hp => by
      rw [show p.1.length - j = m + 1 by have := (hfib p hp).2.2; omega])]
    refine lagCur_unifRem_m P hd u hu m _ (fun p hp => ?_) _ (fun t w hb => ?_)
      (fun t w bs hb => ?_)
    · obtain ⟨hpR, -, hlen⟩ := hfib p hp
      obtain ⟨h1, h2, h3, h4, h5⟩ := hR p hpR
      exact ⟨h1, h2, hlen, h3, h4, h5⟩
    · obtain ⟨x, hx⟩ := lagCur_unifRem_fail_some P w hb
      have hc : ∀ ℓ, L (t + 1) (ext w ℓ) = L t w := fun ℓ => by
        simp only [hL, lagCur_unifRem_rep, lagCur_unifRem_fail_ext P w ℓ hx, hx]
      show 0 ≤ condE L 1 t w - L t w
      rw [lagCur_unifRem_condE_one]
      simp only [hc, am_avgL_const hd, sub_self, le_refl]
    · refine ⟨fun ℓ => L (t + 1) (ext w ℓ), fun ℓ => lagCur_unifRem_rep_nonneg P c _ _,
        fun ℓ p hp hpw hs => ?_, ?_⟩
      · obtain ⟨hpR, hpiv, -⟩ := hfib p hp
        obtain ⟨-, -, hzσ, hadj, -⟩ := hR p hpR
        have hz : p.2 ∈ barePath P w := hpw ▸ hzσ
        obtain ⟨-, -, hhead, -, -, -⟩ := bare_path_mass_spec P w bs hb
        have hzS : p.2 ∈ P.S := (hadj bs.cur (hpw ▸ hhead)).2.2
        have hst := lagCur_unifRem_step_none P w bs hb ℓ p.2 hz hs
        have hfail := lagCur_unifRem_fail_step P w ℓ bs hb hst
        rw [lagCur_unifRem_repIdx P w bs hb ℓ p.2 hz hzS hs, hpw, hpiv] at hfail
        simp only [hL, lagCur_unifRem_rep, hfail, if_true, le_refl]
      · show condE L 1 t w - L t w = _
        rw [lagCur_unifRem_condE_one, hL0 t w bs hb, sub_zero]
  calc _ ≤ ∑ m ∈ range (n - j), condE (fun t w => condE L 1 t w - L t w) m j u :=
        Finset.sum_le_sum hm
    _ = ∑ m ∈ range (n - j), (condE L (m + 1) j u - condE L m j u) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [lagCur_unifRem_condE_sub, lagCur_unifRem_condE_tower]
    _ = condE L (n - j) j u - condE L 0 j u :=
        Finset.sum_range_sub (fun k => condE L k j u) (n - j)
    _ = condE L (n - j) j u := by
        rw [show condE L 0 j u = L j u from rfl, hL0 j u bsu hbsu, sub_zero]

end bare

/-! ## The extended paths `v_t → i → … → y → v_{t−h}` -/

section geom

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- Every vertex of a chain list of the exterior graph `G[S] − vs` whose head avoids `vs` avoids
`vs`. -/
lemma lagCur_unifRem_chain_out (vs : Finset V) : ∀ (q : List V),
    q.IsChain (SCForest.extG P vs).Adj → (∀ a ∈ q.head?, a ∉ vs) → ∀ a ∈ q, a ∉ vs
  | [], _, _, a, ha => absurd ha List.not_mem_nil
  | b :: rest, hc, hh, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha'
    · exact hh a rfl
    · have hc' := List.isChain_cons.1 hc
      exact lagCur_unifRem_chain_out vs rest hc'.2 (fun a' ha'' => (hc'.1 a' ha'').2.2) a ha'

/-- **The extended path as a failing extension.** For a bare-live history `u` at time `t` with bare
path `l`, `z = l[h]` (the pivot `v_{t−h}`), a current root `i`, a root `y ≠ i` adjacent to `z` and
a simple path `q = [i, …, y]` of the exterior `H`, the list `σ = q.reverse ++ l` is a live list of
`G[S]` from the root extending `l`; its head `y` is adjacent to `z ∈ σ`, `z` is not the second
vertex of `σ`, the chronological index of `z` in `σ` is `t − h`, and `|σ| = |q| + t + 1`. -/
lemma lagCur_unifRem_sigma {t : ℕ} (u : Word d t) (bs : BareState V) (hb : P.bareRun u = some bs)
    {h : ℕ} {z i y : V} {q : List V} (hz : (barePath P u)[h]? = some z)
    (hi : i ∈ curRoots P (barePath P u)) (hiy : y ≠ i) (hyz : P.GS.Adj z y)
    (hq : q ∈ pl (SCForest.exH P (barePath P u)) i y) :
    q.reverse ++ barePath P u ∈ liveSet P.GS P.root ∧
      barePath P u <:+ q.reverse ++ barePath P u ∧
      z ∈ q.reverse ++ barePath P u ∧
      (∀ x, (q.reverse ++ barePath P u).head? = some x → P.GS.Adj x z) ∧
      (q.reverse ++ barePath P u).tail.head? ≠ some z ∧
      SCForest.pivIdx (q.reverse ++ barePath P u) z = t - h ∧
      (q.reverse ++ barePath P u).length = q.length + t + 1 := by
  obtain ⟨hlive, hlen, hhead, -, -, -⟩ := bare_path_mass_spec P u bs hb
  obtain ⟨hl_last, hl_nd, hl_ch⟩ := hlive
  rw [mem_pl] at hq
  obtain ⟨hq_head, hq_last, hq_nd, hq_ch⟩ := hq
  have hi' := Finset.mem_filter.1 hi
  have hiX : i ∉ (barePath P u).toFinset := (Finset.mem_filter.1 hi'.1).2.1
  have hq_out : ∀ a ∈ q, a ∉ barePath P u := fun a ha haL =>
    lagCur_unifRem_chain_out P (barePath P u).toFinset q hq_ch
      (fun a' ha' => by
        rw [hq_head] at ha'
        rw [Option.mem_def, Option.some.injEq] at ha'
        rw [← ha']; exact hiX) a ha (List.mem_toFinset.2 haL)
  obtain ⟨hzlt, hzeq⟩ := List.getElem?_eq_some_iff.1 hz
  have hzl : z ∈ barePath P u := List.mem_of_getElem? hz
  have hzq : z ∉ q.reverse := fun h' => hq_out z (List.mem_reverse.1 h') hzl
  have hidx : (barePath P u).idxOf z = h := by
    rw [← hzeq]; exact hl_nd.idxOf_getElem h hzlt
  have hrh : q.reverse.head? = some y := by rw [List.head?_reverse]; exact hq_last
  obtain ⟨r, hr⟩ := List.head?_eq_some_iff.1 hrh
  refine ⟨(mem_liveSet P.GS).2 ⟨?_, ?_, ?_⟩, List.suffix_append _ _,
    List.mem_append_right _ hzl, ?_, ?_, ?_, ?_⟩
  · rw [List.getLast?_append, hl_last]; rfl
  · exact List.nodup_append.2 ⟨List.nodup_reverse.2 hq_nd, hl_nd,
      fun a ha b hb hab => hq_out a (List.mem_reverse.1 ha) (hab ▸ hb)⟩
  · refine List.isChain_append.2 ⟨List.isChain_reverse.2 (hq_ch.imp fun _ _ h => h.1.symm),
      hl_ch, fun a ha b hb => ?_⟩
    rw [List.getLast?_reverse, hq_head, Option.mem_def, Option.some.injEq] at ha
    rw [hhead, Option.mem_def, Option.some.injEq] at hb
    subst ha hb
    obtain ⟨v, hv, hvi⟩ := hi'.2
    rw [hhead, Option.mem_def, Option.some.injEq] at hv
    subst hv
    exact hvi.symm
  · intro x hx
    rw [hr, List.cons_append, List.head?_cons, Option.some.injEq] at hx
    subst hx
    exact hyz.symm
  · rw [hr, List.cons_append, List.tail_cons]
    cases r with
    | nil =>
      have hq1 : q = [y] := by
        rw [← List.reverse_reverse q, hr]; rfl
      rw [hq1, List.head?_cons, Option.some.injEq] at hq_head
      exact absurd hq_head hiy
    | cons a r' =>
      rw [List.cons_append, List.head?_cons]
      intro hza
      rw [Option.some.injEq] at hza
      have ha : a ∈ q.reverse := by rw [hr]; exact List.mem_cons_of_mem _ List.mem_cons_self
      exact hq_out a (List.mem_reverse.1 ha) (hza ▸ hzl)
  · unfold SCForest.pivIdx
    rw [List.idxOf_append_of_notMem hzq, hidx, List.length_append, List.length_reverse, hlen]
    omega
  · rw [List.length_append, List.length_reverse, hlen]
    omega

end geom

/-! ## Backward-lag forecasts and the node -/

section lag

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- The backward-lag rewards `Y_s = 1{h ≤ s, I = s − h}` (the first failure is a repeat of the
pivot `h` steps before the departure `s`). -/
def lagCur_unifRem_Y (h : ℕ) : ℕ → Fn d := fun s t w =>
  if h ≤ s then lagCur_unifRem_rep P (s - h) t w else 0

lemma lagCur_unifRem_Y_nonneg (h s t : ℕ) (w : Word d t) : 0 ≤ lagCur_unifRem_Y P h s t w := by
  unfold lagCur_unifRem_Y
  split_ifs
  · exact lagCur_unifRem_rep_nonneg P _ _ _
  · exact le_rfl

/-- **One success per trajectory** (clocks.md (C4): "the index of the first repeated vertex
determines at most one departure for this difference"): on every word at most one departure `s`
has `h ≤ s` and `I = s − h`. -/
lemma lagCur_unifRem_count (h n : ℕ) (w : Word d n) :
    ∑ s ∈ Finset.range n, lagCur_unifRem_Y P h s n w ≤ 1 := by
  unfold lagCur_unifRem_Y lagCur_unifRem_rep
  rcases hf : bareFail P w with _ | ⟨T, _ | i⟩
  · simp
  · simp
  · simp only
    simp_rw [← ite_and]
    rw [Finset.sum_boole]
    have hc : (Finset.filter (fun s => h ≤ s ∧ i = s - h) (Finset.range n)).card ≤ 1 :=
      Finset.card_le_one.2 fun x hx y hy => by
        simp only [Finset.mem_filter] at hx hy
        omega
    exact_mod_cast hc

/-- **Pointwise bound** on bare-live rows: `lagCur P h t u ≤ d² · Pr(I = t − h | 𝓕_t)`, the forecast
read at the final horizon `|V|`. -/
theorem lagCur_unifRem_pt (hd : 2 ≤ d) (h t : ℕ) (u : Word d t) (hu : P.bareLiveP t u) :
    lagCur P h t u ≤ (d : ℝ) ^ 2 * fcast (Fintype.card V) (lagCur_unifRem_Y P h) t u := by
  have hu' : (P.bareRun u).isSome = true := hu
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hu'
  obtain ⟨hlive, hlen, -, -, -, -⟩ := bare_path_mass_spec P u bs hbs
  have hcard : (barePath P u).length ≤ Fintype.card V := hlive.2.1.length_le_card
  have htn : t < Fintype.card V := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  by_cases hht : h ≤ t
  swap
  · have h0 : lagCur P h t u = 0 := by
      unfold lagCur
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun y hy => ?_
      exact absurd (Finset.mem_filter.1 hy).2.1 hht
    rw [h0]
    exact mul_nonneg (by positivity)
      (fcast_nonneg _ _ (fun s t w => lagCur_unifRem_Y_nonneg P h s t w) t u)
  have hF : fcast (Fintype.card V) (lagCur_unifRem_Y P h) t u =
      condE (lagCur_unifRem_rep P (t - h)) (Fintype.card V - t) t u := by
    simp only [fcast, if_pos htn]
    congr 1
    funext t' w
    simp only [lagCur_unifRem_Y, if_pos hht]
  rw [hF]
  have hhl : h < (barePath P u).length := by omega
  have hz : (barePath P u)[h]? = some (barePath P u)[h] := List.getElem?_eq_getElem hhl
  have hpiv : SCForest.pivAt (barePath P u) (t - h) = some (barePath P u)[h] := by
    unfold SCForest.pivAt
    rw [List.getElem?_reverse (by omega), show (barePath P u).length - 1 - (t - h) = h by omega]
    exact hz
  -- the paths as lists, indexed by a sigma type
  have e1 : lagCur P h t u = ∑ x ∈ (curRoots P (barePath P u)).sigma (fun i =>
      ((((SCForest.exX P (barePath P u)).erase i).filter
        (fun y => h ≤ t ∧ ∃ v ∈ SCForest.pivAt (barePath P u) (t - h), P.GS.Adj v y))).sigma
        (fun y => pl (SCForest.exH P (barePath P u)) i y)), wd d x.2.2 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun y _ => ?_
    exact greenFn_eq_pl d i y
  rw [e1]
  set S := (curRoots P (barePath P u)).sigma (fun i =>
      ((((SCForest.exX P (barePath P u)).erase i).filter
        (fun y => h ≤ t ∧ ∃ v ∈ SCForest.pivAt (barePath P u) (t - h), P.GS.Adj v y))).sigma
        (fun y => pl (SCForest.exH P (barePath P u)) i y)) with hS
  have hmem : ∀ x ∈ S, x.1 ∈ curRoots P (barePath P u) ∧ x.2.1 ≠ x.1 ∧
      P.GS.Adj (barePath P u)[h] x.2.1 ∧ x.2.2 ∈ pl (SCForest.exH P (barePath P u)) x.1 x.2.1 := by
    intro x hx
    rw [hS, Finset.mem_sigma, Finset.mem_sigma, Finset.mem_filter, Finset.mem_erase] at hx
    obtain ⟨hi, ⟨⟨hyi, -⟩, -, v, hv, hvy⟩, hq⟩ := hx
    rw [hpiv, Option.mem_def, Option.some.injEq] at hv
    rw [← hv] at hvy
    exact ⟨hi, hyi, hvy, hq⟩
  let φ : (Σ _ : V, Σ _ : V, List V) → List V × V :=
    fun x => (x.2.2.reverse ++ barePath P u, (barePath P u)[h])
  have hspec : ∀ x ∈ S, _ := fun x hx => by
    obtain ⟨hi, hyi, hyz, hq⟩ := hmem x hx
    exact lagCur_unifRem_sigma P u bs hbs hz hi hyi hyz hq
  have hR : ∀ σz ∈ S.image φ, σz.1 ∈ liveSet P.GS P.root ∧ barePath P u <:+ σz.1 ∧
      σz.2 ∈ σz.1 ∧ (∀ x, σz.1.head? = some x → P.GS.Adj x σz.2) ∧
      σz.1.tail.head? ≠ some σz.2 := by
    intro σz hσz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hσz
    obtain ⟨h1, h2, h3, h4, h5, -, -⟩ := hspec x hx
    exact ⟨h1, h2, h3, h4, h5⟩
  have key := lagCur_unifRem_traj P hd u hu' (S.image φ) hR (t - h) (Fintype.card V)
  calc ∑ x ∈ S, wd d x.2.2
      ≤ ∑ σz ∈ (S.image φ).filter (fun σz => SCForest.pivIdx σz.1 σz.2 = t - h ∧
          σz.1.length ≤ Fintype.card V), (d : ℝ) ^ 2 * ((d : ℝ)⁻¹) ^ (σz.1.length - t) := by
        refine Walks.sum_le_of_inj φ (fun _ _ => by positivity) (fun x hx => ?_)
          (fun x hx x' hx' hxx => ?_) (fun x hx => ?_)
        · obtain ⟨h1, -, -, -, -, h6, -⟩ := hspec x hx
          refine Finset.mem_filter.2 ⟨Finset.mem_image_of_mem φ hx, h6, ?_⟩
          exact ((mem_liveSet P.GS).1 h1).2.1.length_le_card
        · obtain ⟨i, y, q⟩ := x
          obtain ⟨i', y', q'⟩ := x'
          have hqq : q = q' := List.reverse_injective
            (List.append_cancel_right (congrArg Prod.fst hxx))
          subst hqq
          obtain ⟨-, -, -, hq⟩ := hmem _ hx
          obtain ⟨-, -, -, hq'⟩ := hmem _ hx'
          rw [mem_pl] at hq hq'
          have hii : i = i' := Option.some.inj (hq.1.symm.trans hq'.1)
          have hyy : y = y' := Option.some.inj (hq.2.1.symm.trans hq'.2.1)
          subst hii hyy
          rfl
        · obtain ⟨-, -, -, -, -, -, h7⟩ := hspec x hx
          obtain ⟨-, -, -, hq⟩ := hmem x hx
          obtain ⟨k, hk⟩ : ∃ k, x.2.2.length = k + 1 := by
            rw [mem_pl] at hq
            cases hx2 : x.2.2 with
            | nil => rw [hx2] at hq; simp at hq
            | cons a r => exact ⟨r.length, by simp⟩
          show wd d x.2.2 ≤ (d : ℝ) ^ 2 * ((d : ℝ)⁻¹) ^ ((φ x).1.length - t)
          rw [show (φ x).1.length - t = k + 2 by
            show (x.2.2.reverse ++ barePath P u).length - t = k + 2
            omega]
          unfold wd
          rw [hk, show k + 1 - 1 = k by omega, pow_add]
          apply le_of_eq
          field_simp
    _ = (d : ℝ) ^ 2 * ∑ σz ∈ (S.image φ).filter (fun σz => SCForest.pivIdx σz.1 σz.2 = t - h ∧
          σz.1.length ≤ Fintype.card V), ((d : ℝ)⁻¹) ^ (σz.1.length - t) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (d : ℝ) ^ 2 * condE (lagCur_unifRem_rep P (t - h)) (Fintype.card V - t) t u :=
        mul_le_mul_of_nonneg_left key (by positivity)

/-- **[C4C-LAG] `lagCur_unifRem`** (clocks.md (C4): "For fixed time difference of the two pivots the
total `G^H(i,j)` over the corresponding pairs is a charge uniform in that difference. Indeed the
index of the first repeated vertex determines at most one departure for this difference";
exterior.tex (forecasts): `‖P{I = j−k | 𝓕_j}‖_* ≤ 1`). Frozen signature of
`SCClkRowsNodes.lean:134` verbatim; constant `C = d²`. -/
theorem lagCur_unifRem {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (h : ℕ),
      UnifRem P.bareLiveP (lagCur P h) C := by
  refine ⟨(d : ℝ) ^ 2, by positivity, fun V _ _ P h => ?_⟩
  intro k t w
  have h1 := s1_remSum_mono P.bareLiveP (Y := lagCur P h)
    (Y' := fun t w => (d : ℝ) ^ 2 * fcast (Fintype.card V) (lagCur_unifRem_Y P h) t w) 0
    (fun t _ w hw => lagCur_unifRem_pt P hd h t w hw) k t w (Nat.zero_le _)
  rw [s1_remSum_smul P.bareLiveP ((d : ℝ) ^ 2) (fcast (Fintype.card V) (lagCur_unifRem_Y P h))]
    at h1
  have h2 := fcast_unifRem hd P.bareLiveP (Fintype.card V) (lagCur_unifRem_Y P h)
    (fun s t w => lagCur_unifRem_Y_nonneg P h s t w) zero_le_one
    (lagCur_unifRem_count P h (Fintype.card V)) k t w
  calc _ ≤ _ := h1
    _ ≤ (d : ℝ) ^ 2 * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (d : ℝ) ^ 2 := mul_one _

/-- The node under the name of the prover task (same type as `NP.lagCur_unifRem`). -/
theorem lagCur_unifRem_proof {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (h : ℕ),
      UnifRem P.bareLiveP (lagCur P h) C :=
  lagCur_unifRem hd

end lag

end NP
end SCClkRows
end CritFPTAS
