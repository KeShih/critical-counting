import CritFPTAS.WalksT2Stmts

/-!
# WALKS-15 (T2), node (31b): the tree lift, `E min(1,W) ≤ C h_{Mr}(x)`

Proves `kill31b_proof : Kill31BStmt d` for `2 ≤ d` (with `M = 6`, `C = 4`), the node `kill31b_node`
of `WalksT2Sub.lean` (same type; no `may_assume`), and restates it under the template's name.

Source: `proof/walks.md` (sha256 `f99aa840…`) lines 353–357: "Now lift simple random walk on the
completed graph to an infinite `(d+1)`-regular tree rooted over `x`. … For `M ≥ 2/γ`, after `Mr`
steps the probability that this distance is at least `r` is at least `γ/2`. Conditional on this
event the first `r` steps of the geodesic to the final position project to precisely the law of
`Y`, by symmetry. … Since `D` is bounded, the conditional killing probability is at least
`c_d min(1,W)`. Averaging proves (31)."

## Proof (the tree lift, averaged level by level)

Write `q(y) = (1 + D(y))⁻¹`, `s_l = 1 − h_l` (survival of the conductance chain), so that
`s_0 = 1` and `s_{l+1}(y) = q(y) (d+1)⁻¹ Σ_{z ∼ y} s_l(z)` (`w15bK31b_sv_succ`). The vertices at
depth `k` of the universal-cover tree of the completed graph that project into `G` are the
nonbacktracking trajectories `ω ∈ nbSet G x k`, and `liveWt d ω` is exactly the uniform weight
`1/((d+1) d^{k-1})` of one depth-`k` vertex. Put `Φ(ω) = Π_{y ∈ ω.tail} q(y)` (the killing factors
of the strict ancestors) and average over the level:

`λ_m(k) = Σ_{ω ∈ nbSet G x k} liveWt(ω) Φ(ω) s_m(head ω)`.

Instead of following the lifted walk, we prove that `λ` is a subsolution of the depth chain of the
lifted walk (`+1` with probability `d/(d+1)`, `−1` with probability `1/(d+1)`, always `+1` at the
root): `λ_{m+1}(0) = λ_m(1)` and
`λ_{m+1}(k+1) ≤ (d/(d+1)) λ_m(k+2) + (d+1)⁻¹ λ_m(k)` (`w15bK31b_lam_succ_succ`). The children
term is an identity (a child of `ω` multiplies `Φ` by `q(head ω)`); the parent term uses `q ≤ 1`
and the Kraft bound `Σ_{children c} liveWt(c :: ω') ≤ liveWt(ω')`. This is the level-averaged
form of the source's symmetry argument and of "each of the first `r` geodesic departures occurs at
a separate time". Comparing with the depth chain absorbed at `r` (`w15bK31b_a`, the probability of
not having reached depth `r`), `λ_m(k) ≤ U + (1 − U) a_m(k)` for `k ≤ r`, with
`U = λ_0(r) = Σ_{nbSet r} liveWt Φ` (`w15bK31b_lam_le`).

The depth chain has drift at least `γ = (d−1)/(d+1)`, so `γ Σ_{i<m} a_i(k) ≤ r − k`
(`w15bK31b_a_sum`), and `a` is antitone in `m`; hence `γ m a_m(0) ≤ r`, and for `m = 6r`,
`γ ≥ 1/3`: `a_{6r}(0) ≤ 1/2`. Thus `s_{6r}(x) = λ_{6r}(0) ≤ (1 + U)/2`, i.e.
`1 − U ≤ 2 h_{6r}(x)`.

Finally `Wexp ≤ 2 (1 − U)`: the total mass of the nonbacktracking walk on the completed graph is one
(`w15bK31b_mass`: exits at steps `≤ r` plus the `r`-step trajectories), and
`min(1, Σ_{tail} D) ≤ 2 (1 − Π_{tail} (1 + D)⁻¹)` (`w15bK31b_min_le`). Hence `Wexp ≤ 4 h_{6r}(x)`.

No probability space, no infinite tree and no symmetry group are needed: the proof is by finite
sums over `nbSet`, by induction on the horizon. The bound `D ≤ (d+1)/(2d)` of the source is not
used (`1 − Π(1+D_j)⁻¹ ≥ min(1, ΣD_j)/2` holds for all `D_j ≥ 0`).

Reused (`CritFPTAS` root): `Walks.liveWt`, `Walks.liveWt_nonneg`, `Walks.liveWt_singleton`,
`Walks.cycD_nonneg`, and the frozen definitions `Walks.hitP`, `Walks.lamC`, `Walks.mChg`,
`Walks.misS`, `Walks.stepP`, `Walks.nbSet`, `Walks.listsLen`, `Walks.NoBack`, `Walks.Wexp`,
`Walks.pathSum`; Mathlib `Finset.sum_nbij'`, `Finset.sum_sigma'`, `Finset.add_sum_erase`,
`Finset.filter_true_of_mem`, `SimpleGraph.card_neighborFinset_eq_degree`,
`Finset.card_erase_of_mem`, `List.isChain_cons_cons`, `antitone_nat_of_succ_le`,
`inv_le_one_of_one_le₀`. No hypotheses remain; no `sorry`.
-/

namespace CritFPTAS
namespace Walks
namespace W15b

open Finset

section kill31b

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Nonbacktracking trajectories -/

lemma w15bK31b_mem_listsLen {n : ℕ} {ω : List V} : ω ∈ listsLen V n ↔ ω.length = n := by
  unfold listsLen
  rw [mem_image]
  constructor
  · rintro ⟨f, -, rfl⟩
    simp
  · intro h
    subst h
    exact ⟨fun i => ω.get i, mem_univ _, List.ofFn_get ω⟩

variable {G : SimpleGraph V} [DecidableRel G.Adj]

lemma w15bK31b_mem_nbSet {x : V} {k : ℕ} {ω : List V} :
    ω ∈ nbSet G x k ↔
      ω.length = k + 1 ∧ ω.getLast? = some x ∧ ω.IsChain G.Adj ∧ NoBack ω := by
  unfold nbSet
  rw [mem_filter, w15bK31b_mem_listsLen]

omit [Fintype V] [DecidableEq V] in
lemma w15bK31b_noBack_cons (y : V) (ω : List V) :
    NoBack (y :: ω) ↔ ω[1]? ≠ some y ∧ NoBack ω := by
  unfold NoBack
  simp only [List.length_cons]
  constructor
  · intro h
    refine ⟨?_, fun i hi => ?_⟩
    · by_cases hl : 2 ≤ ω.length
      · have h0 := h 0 (by omega)
        intro h1
        apply h0
        simp [h1]
      · rw [List.getElem?_eq_none (by omega)]
        simp
    · have h1 := h (i + 1) (by omega)
      simpa using h1
  · rintro ⟨h1, h2⟩ i hi
    cases i with
    | zero =>
      intro h0
      apply h1
      simpa using h0.symm
    | succ i =>
      have := h2 i (by omega)
      simpa using this

lemma w15bK31b_nbSet_zero (x : V) : nbSet G x 0 = {[x]} := by
  ext ω
  rw [w15bK31b_mem_nbSet, mem_singleton]
  constructor
  · rintro ⟨hl, hlast, -, -⟩
    rcases ω with _ | ⟨a, _ | ⟨b, t⟩⟩
    · simp at hl
    · simpa using hlast
    · simp at hl
  · rintro rfl
    refine ⟨rfl, rfl, List.isChain_singleton x, ?_⟩
    unfold NoBack
    simp

/-- The nonbacktracking continuations of `ω`: neighbours of its head other than its predecessor. -/
noncomputable def w15bK31b_ch (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (ω : List V) :
    Finset V :=
  (G.neighborFinset (ω.headD x)).filter (fun y => ω[1]? ≠ some y)

lemma w15bK31b_cons_mem {x : V} {k : ℕ} {ω : List V} {y : V} :
    y :: ω ∈ nbSet G x (k + 1) ↔ ω ∈ nbSet G x k ∧ y ∈ w15bK31b_ch G x ω := by
  rw [w15bK31b_mem_nbSet, w15bK31b_mem_nbSet, w15bK31b_ch, mem_filter,
    SimpleGraph.mem_neighborFinset, w15bK31b_noBack_cons]
  constructor
  · rintro ⟨hl, hlast, hch, hnb1, hnb2⟩
    rcases ω with _ | ⟨z, t⟩
    · simp at hl
    refine ⟨⟨by simpa using hl, by simpa using hlast, (List.isChain_cons_cons.1 hch).2, hnb2⟩,
      ?_, hnb1⟩
    exact (List.isChain_cons_cons.1 hch).1.symm
  · rintro ⟨⟨hl, hlast, hch, hnb⟩, hadj, hnb1⟩
    rcases ω with _ | ⟨z, t⟩
    · simp at hl
    exact ⟨by simpa using hl, by simpa using hlast,
      List.isChain_cons_cons.2 ⟨hadj.symm, hch⟩, hnb1, hnb⟩

lemma w15bK31b_ne_nil {x : V} {k : ℕ} {ω : List V} (hω : ω ∈ nbSet G x k) : ω ≠ [] := by
  rw [w15bK31b_mem_nbSet] at hω
  rintro rfl
  simp at hω

/-- **Level decomposition**: a depth-`(k+1)` trajectory is a depth-`k` one plus a continuation. -/
lemma w15bK31b_sum_succ (x : V) (k : ℕ) (F : List V → ℝ) :
    ∑ ω ∈ nbSet G x (k + 1), F ω =
      ∑ ω ∈ nbSet G x k, ∑ y ∈ w15bK31b_ch G x ω, F (y :: ω) := by
  rw [Finset.sum_sigma' (nbSet G x k) (w15bK31b_ch G x) (fun ω y => F (y :: ω))]
  refine Finset.sum_nbij' (fun ω => (⟨ω.tail, ω.headD x⟩ : Σ _ : List V, V))
    (fun p => p.2 :: p.1) ?_ ?_ ?_ ?_ ?_
  · intro ω hω
    have hne := w15bK31b_ne_nil hω
    rcases ω with _ | ⟨y, t⟩
    · exact absurd rfl hne
    rw [mem_sigma]
    exact w15bK31b_cons_mem.1 hω
  · intro p hp
    rw [mem_sigma] at hp
    exact w15bK31b_cons_mem.2 hp
  · intro ω hω
    have hne := w15bK31b_ne_nil hω
    rcases ω with _ | ⟨y, t⟩
    · exact absurd rfl hne
    rfl
  · intro p _
    rfl
  · intro ω hω
    have hne := w15bK31b_ne_nil hω
    rcases ω with _ | ⟨y, t⟩
    · exact absurd rfl hne
    rfl

/-! ### Weights -/

omit [Fintype V] [DecidableEq V] in
lemma w15bK31b_liveWt_cons (d : ℕ) {ω : List V} (hω : ω ≠ []) (y : V) :
    liveWt d (y :: ω) = liveWt d ω * stepP d ω := by
  have h1 : 1 ≤ ω.length := List.length_pos_iff.2 hω
  unfold liveWt stepP
  simp only [List.length_cons]
  rw [if_neg (by omega)]
  by_cases h : ω.length ≤ 1
  · rw [if_pos h, if_pos h, show ω.length + 1 - 2 = 0 by omega]
    simp
  · rw [if_neg h, if_neg h, show ω.length + 1 - 2 = (ω.length - 2) + 1 by omega, pow_succ]
    ring

omit [Fintype V] [DecidableEq V] in
lemma w15bK31b_stepP_nonneg (d : ℕ) (l : List V) : 0 ≤ stepP d l := by
  unfold stepP
  split_ifs <;> positivity

omit [DecidableEq V] in
lemma w15bK31b_misS_nonneg {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) (v : V) :
    0 ≤ misS G d v := by
  unfold misS
  have : (G.degree v : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hdeg v
  linarith

omit [DecidableEq V] in
lemma w15bK31b_card_nbr (d : ℕ) (v : V) :
    ((G.neighborFinset v).card : ℝ) = (d : ℝ) + 1 - misS G d v := by
  unfold misS
  rw [SimpleGraph.card_neighborFinset_eq_degree]
  ring

/-- The continuations of `ω` and its missing slots exhaust the `1/stepP` available slots. -/
lemma w15bK31b_ch_card {d : ℕ} (hd : 1 ≤ d) {x : V} {k : ℕ} {ω : List V}
    (hω : ω ∈ nbSet G x k) :
    stepP d ω * ((w15bK31b_ch G x ω).card : ℝ) = 1 - stepP d ω * misS G d (ω.headD x) := by
  have hd0 : (d : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  rw [w15bK31b_mem_nbSet] at hω
  obtain ⟨hl, -, hch, -⟩ := hω
  rcases ω with _ | ⟨h, t⟩
  · simp at hl
  rcases t with _ | ⟨p, t⟩
  · have hc : w15bK31b_ch G x [h] = G.neighborFinset h := by
      unfold w15bK31b_ch
      exact Finset.filter_true_of_mem (fun y _ => by simp)
    rw [hc, w15bK31b_card_nbr d h]
    unfold stepP
    simp only [List.length_singleton, le_refl, if_true, List.headD_cons]
    field_simp
  · have hp : G.Adj h p := (List.isChain_cons_cons.1 hch).1
    have hc : w15bK31b_ch G x (h :: p :: t) = (G.neighborFinset h).erase p := by
      unfold w15bK31b_ch
      show (G.neighborFinset h).filter (fun y => (h :: p :: t)[1]? ≠ some y) = _
      ext y
      simp only [mem_filter, mem_erase, List.getElem?_cons_succ,
        List.getElem?_cons_zero, ne_eq, Option.some.injEq]
      tauto
    have hpm : p ∈ G.neighborFinset h := by simpa using hp
    have hcard1 : 1 ≤ (G.neighborFinset h).card := Finset.card_pos.2 ⟨p, hpm⟩
    rw [hc, card_erase_of_mem hpm, Nat.cast_sub hcard1, Nat.cast_one, w15bK31b_card_nbr d h]
    unfold stepP
    simp only [List.length_cons, List.headD_cons]
    rw [if_neg (by omega)]
    field_simp
    ring

/-- **Kraft bound** for one step: the continuations of `ω` carry at most the weight of `ω`. -/
lemma w15bK31b_sum_ch_le {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {x : V} {k : ℕ}
    {ω : List V} (hω : ω ∈ nbSet G x k) :
    ∑ c ∈ w15bK31b_ch G x ω, liveWt d (c :: ω) ≤ liveWt d ω := by
  have hne := w15bK31b_ne_nil hω
  simp_rw [w15bK31b_liveWt_cons d hne]
  rw [sum_const, nsmul_eq_mul]
  have h1 := w15bK31b_ch_card hd hω
  have h2 := w15bK31b_misS_nonneg hdeg (ω.headD x)
  have h3 := w15bK31b_stepP_nonneg d ω
  have h4 := liveWt_nonneg d ω
  have h5 : 0 ≤ stepP d ω * misS G d (ω.headD x) := mul_nonneg h3 h2
  calc ((w15bK31b_ch G x ω).card : ℝ) * (liveWt d ω * stepP d ω)
      = liveWt d ω * (stepP d ω * ((w15bK31b_ch G x ω).card : ℝ)) := by ring
    _ = liveWt d ω * (1 - stepP d ω * misS G d (ω.headD x)) := by rw [h1]
    _ ≤ liveWt d ω * 1 := mul_le_mul_of_nonneg_left (by linarith) h4
    _ = liveWt d ω := mul_one _

/-- **Total mass of the nonbacktracking walk on the completed graph**: the exits at steps `≤ r`
plus the `r`-step trajectories have total probability one. -/
lemma w15bK31b_mass {d : ℕ} (hd : 1 ≤ d) (x : V) (r : ℕ) :
    (∑ k ∈ range r, ∑ ω ∈ nbSet G x k, liveWt d ω * stepP d ω * misS G d (ω.headD x)) +
      ∑ ω ∈ nbSet G x r, liveWt d ω = 1 := by
  induction r with
  | zero =>
    rw [w15bK31b_nbSet_zero, sum_singleton]
    simp [liveWt]
  | succ r ih =>
    rw [sum_range_succ, w15bK31b_sum_succ, ← ih, add_assoc, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun ω hω => ?_
    have hne := w15bK31b_ne_nil hω
    simp_rw [w15bK31b_liveWt_cons d hne]
    rw [sum_const, nsmul_eq_mul]
    have h1 := w15bK31b_ch_card hd hω
    linear_combination (liveWt d ω) * h1

lemma w15bK31b_mass_le {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V) (r : ℕ) :
    ∑ ω ∈ nbSet G x r, liveWt d ω ≤ 1 := by
  have h := w15bK31b_mass (G := G) hd x r
  have h0 : 0 ≤ ∑ k ∈ range r, ∑ ω ∈ nbSet G x k, liveWt d ω * stepP d ω *
      misS G d (ω.headD x) :=
    sum_nonneg fun _ _ => sum_nonneg fun ω _ => mul_nonneg (mul_nonneg (liveWt_nonneg d ω)
      (w15bK31b_stepP_nonneg d ω)) (w15bK31b_misS_nonneg hdeg _)
  linarith

/-! ### The conductance chain: survival `s_l = 1 − h_l` -/

/-- The killing factor `q(y) = (1 + D(y))⁻¹` of the conductance chain. -/
noncomputable def w15bK31b_q (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (y : V) : ℝ :=
  (1 + cycD G d y)⁻¹

lemma w15bK31b_q_pos (d : ℕ) (y : V) : 0 < w15bK31b_q G d y := by
  unfold w15bK31b_q
  have := cycD_nonneg (G := G) d y
  positivity

lemma w15bK31b_q_le_one (d : ℕ) (y : V) : w15bK31b_q G d y ≤ 1 := by
  unfold w15bK31b_q
  exact inv_le_one_of_one_le₀ (by linarith [cycD_nonneg (G := G) d y])

/-- Survival of the conductance chain through `l` steps: `s_l = 1 − h_l`. -/
noncomputable def w15bK31b_sv (G : SimpleGraph V) [DecidableRel G.Adj] (d l : ℕ) (y : V) : ℝ :=
  1 - hitP G d l y

lemma w15bK31b_sv_zero (d : ℕ) (y : V) : w15bK31b_sv G d 0 y = 1 := by
  simp [w15bK31b_sv, hitP]

/-- **Feynman–Kac recursion**: `s_{l+1}(y) = q(y) (d+1)⁻¹ Σ_{z ∼ y} s_l(z)` (a missing slot sends the
chain to `∂`). -/
lemma w15bK31b_sv_succ (d l : ℕ) (y : V) :
    w15bK31b_sv G d (l + 1) y =
      w15bK31b_q G d y * (((d : ℝ) + 1)⁻¹ * ∑ z ∈ G.neighborFinset y, w15bK31b_sv G d l z) := by
  have hD := cycD_nonneg (G := G) d y
  have h1 : (1 : ℝ) + cycD G d y ≠ 0 := by linarith
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  have hc := w15bK31b_card_nbr (G := G) d y
  unfold w15bK31b_sv w15bK31b_q
  rw [hitP, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← mul_sum, hc]
  unfold lamC mChg misS
  field_simp
  ring

lemma w15bK31b_sv_bounds {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) (l : ℕ) (y : V) :
    0 ≤ w15bK31b_sv G d l y ∧ w15bK31b_sv G d l y ≤ 1 := by
  induction l generalizing y with
  | zero =>
    rw [w15bK31b_sv_zero]
    norm_num
  | succ l ih =>
    rw [w15bK31b_sv_succ]
    have hq0 := (w15bK31b_q_pos (G := G) d y).le
    have hq1 := w15bK31b_q_le_one (G := G) d y
    have hs0 : 0 ≤ ∑ z ∈ G.neighborFinset y, w15bK31b_sv G d l z :=
      sum_nonneg fun z _ => (ih z).1
    have hs1 : ∑ z ∈ G.neighborFinset y, w15bK31b_sv G d l z ≤ (d : ℝ) + 1 := by
      calc ∑ z ∈ G.neighborFinset y, w15bK31b_sv G d l z
          ≤ ∑ z ∈ G.neighborFinset y, (1 : ℝ) := sum_le_sum fun z _ => (ih z).2
        _ = ((G.neighborFinset y).card : ℝ) := by simp
        _ ≤ (d : ℝ) + 1 := by
          rw [w15bK31b_card_nbr d y]
          linarith [w15bK31b_misS_nonneg hdeg y]
    have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have h2 : ((d : ℝ) + 1)⁻¹ * ∑ z ∈ G.neighborFinset y, w15bK31b_sv G d l z ≤ 1 := by
      rw [inv_mul_le_iff₀ hd1]
      linarith
    have h3 : 0 ≤ ((d : ℝ) + 1)⁻¹ * ∑ z ∈ G.neighborFinset y, w15bK31b_sv G d l z :=
      mul_nonneg (by positivity) hs0
    refine ⟨mul_nonneg hq0 h3, ?_⟩
    calc w15bK31b_q G d y * (((d : ℝ) + 1)⁻¹ * ∑ z ∈ G.neighborFinset y, w15bK31b_sv G d l z)
        ≤ 1 * 1 := mul_le_mul hq1 h2 h3 zero_le_one
      _ = 1 := one_mul 1

/-! ### Killing factors along a trajectory -/

/-- `Φ(ω) = Π_{y ∈ ω.tail} q(y)`: the killing factors of the strict ancestors of the tree vertex
`ω`. -/
noncomputable def w15bK31b_phi (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (ω : List V) :
    ℝ :=
  (ω.tail.map (w15bK31b_q G d)).prod

lemma w15bK31b_prod_bounds (d : ℕ) (l : List V) :
    0 ≤ (l.map (w15bK31b_q G d)).prod ∧ (l.map (w15bK31b_q G d)).prod ≤ 1 := by
  induction l with
  | nil => simp
  | cons y l ih =>
    rw [List.map_cons, List.prod_cons]
    have h0 := (w15bK31b_q_pos (G := G) d y).le
    have h1 := w15bK31b_q_le_one (G := G) d y
    refine ⟨mul_nonneg h0 ih.1, ?_⟩
    calc w15bK31b_q G d y * (l.map (w15bK31b_q G d)).prod ≤ 1 * 1 :=
          mul_le_mul h1 ih.2 ih.1 zero_le_one
      _ = 1 := one_mul 1

lemma w15bK31b_phi_nonneg (d : ℕ) (ω : List V) : 0 ≤ w15bK31b_phi G d ω :=
  (w15bK31b_prod_bounds d ω.tail).1

lemma w15bK31b_phi_le_one (d : ℕ) (ω : List V) : w15bK31b_phi G d ω ≤ 1 :=
  (w15bK31b_prod_bounds d ω.tail).2

lemma w15bK31b_phi_cons (d : ℕ) (x c : V) {ω : List V} (hω : ω ≠ []) :
    w15bK31b_phi G d (c :: ω) = w15bK31b_q G d (ω.headD x) * w15bK31b_phi G d ω := by
  rcases ω with _ | ⟨h, t⟩
  · exact absurd rfl hω
  simp [w15bK31b_phi]

/-! ### The level averages `λ_m(k)` and their depth-chain recursion -/

/-- `λ_m(k) = Σ_{ω ∈ nbSet G x k} liveWt(ω) Φ(ω) s_m(head ω)`: the average over the depth-`k`
vertices of the lifted tree (dead ones counting `0`) of `Φ · s_m`. -/
noncomputable def w15bK31b_lam (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (x : V)
    (m k : ℕ) : ℝ :=
  ∑ ω ∈ nbSet G x k, liveWt d ω * w15bK31b_phi G d ω * w15bK31b_sv G d m (ω.headD x)

/-- `U = Σ_{ω ∈ nbSet G x r} liveWt(ω) Φ(ω) = E[Π_{j<r} (1 + D(Y_j))⁻¹ ; τ > r]`. -/
noncomputable def w15bK31b_U (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (x : V) (r : ℕ) :
    ℝ :=
  ∑ ω ∈ nbSet G x r, liveWt d ω * w15bK31b_phi G d ω

lemma w15bK31b_lam_root (d : ℕ) (x : V) (m : ℕ) :
    w15bK31b_lam G d x m 0 = w15bK31b_sv G d m x := by
  unfold w15bK31b_lam
  rw [w15bK31b_nbSet_zero, sum_singleton]
  simp [liveWt, w15bK31b_phi]

lemma w15bK31b_lam_succ_zero (d : ℕ) (x : V) (m : ℕ) :
    w15bK31b_lam G d x (m + 1) 0 = w15bK31b_lam G d x m 1 := by
  rw [w15bK31b_lam_root]
  unfold w15bK31b_lam
  rw [w15bK31b_sum_succ, w15bK31b_nbSet_zero, sum_singleton, w15bK31b_sv_succ]
  have hc : w15bK31b_ch G x [x] = G.neighborFinset x := by
    unfold w15bK31b_ch
    exact Finset.filter_true_of_mem (fun y _ => by simp)
  rw [hc, mul_sum, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have hlw : liveWt d [y, x] = ((d : ℝ) + 1)⁻¹ := by
    rw [w15bK31b_liveWt_cons d (List.cons_ne_nil x []) y, liveWt_singleton]
    simp [stepP]
  have hph : w15bK31b_phi G d [y, x] = w15bK31b_q G d x := by
    simp [w15bK31b_phi]
  rw [hlw, hph, List.headD_cons]
  ring

/-- **Parent term**: stepping back to the parent never increases `λ` (`q ≤ 1`, Kraft). -/
lemma w15bK31b_parent_le {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V)
    (m k : ℕ) :
    ∑ ω ∈ nbSet G x (k + 1), liveWt d ω * w15bK31b_phi G d ω * w15bK31b_q G d (ω.headD x) *
        w15bK31b_sv G d m (ω.tail.headD x) ≤ w15bK31b_lam G d x m k := by
  rw [w15bK31b_sum_succ]
  unfold w15bK31b_lam
  refine sum_le_sum fun ω hω => ?_
  have hne := w15bK31b_ne_nil hω
  have hphi0 := w15bK31b_phi_nonneg (G := G) d ω
  have hsv := w15bK31b_sv_bounds hdeg m (ω.headD x)
  have hA0 : 0 ≤ w15bK31b_phi G d ω * w15bK31b_sv G d m (ω.headD x) := mul_nonneg hphi0 hsv.1
  calc ∑ c ∈ w15bK31b_ch G x ω, liveWt d (c :: ω) * w15bK31b_phi G d (c :: ω) *
          w15bK31b_q G d ((c :: ω).headD x) * w15bK31b_sv G d m ((c :: ω).tail.headD x)
      ≤ ∑ c ∈ w15bK31b_ch G x ω, liveWt d (c :: ω) *
          (w15bK31b_phi G d ω * w15bK31b_sv G d m (ω.headD x)) := by
        refine sum_le_sum fun c _ => ?_
        rw [w15bK31b_phi_cons d x c hne, List.headD_cons, List.tail_cons]
        have hq1 := w15bK31b_q_le_one (G := G) d (ω.headD x)
        have hq2 := w15bK31b_q_le_one (G := G) d c
        have hq1' := (w15bK31b_q_pos (G := G) d (ω.headD x)).le
        have hq2' := (w15bK31b_q_pos (G := G) d c).le
        have hB : w15bK31b_q G d (ω.headD x) * w15bK31b_q G d c ≤ 1 := by
          calc w15bK31b_q G d (ω.headD x) * w15bK31b_q G d c ≤ 1 * 1 :=
                mul_le_mul hq1 hq2 hq2' zero_le_one
            _ = 1 := one_mul 1
        have hA : 0 ≤ liveWt d (c :: ω) *
            (w15bK31b_phi G d ω * w15bK31b_sv G d m (ω.headD x)) :=
          mul_nonneg (liveWt_nonneg d _) hA0
        calc liveWt d (c :: ω) * (w15bK31b_q G d (ω.headD x) * w15bK31b_phi G d ω) *
              w15bK31b_q G d c * w15bK31b_sv G d m (ω.headD x)
            = (liveWt d (c :: ω) * (w15bK31b_phi G d ω * w15bK31b_sv G d m (ω.headD x))) *
                (w15bK31b_q G d (ω.headD x) * w15bK31b_q G d c) := by ring
          _ ≤ (liveWt d (c :: ω) * (w15bK31b_phi G d ω * w15bK31b_sv G d m (ω.headD x))) * 1 :=
                mul_le_mul_of_nonneg_left hB hA
          _ = _ := mul_one _
    _ = (∑ c ∈ w15bK31b_ch G x ω, liveWt d (c :: ω)) *
          (w15bK31b_phi G d ω * w15bK31b_sv G d m (ω.headD x)) := by rw [sum_mul]
    _ ≤ liveWt d ω * (w15bK31b_phi G d ω * w15bK31b_sv G d m (ω.headD x)) :=
        mul_le_mul_of_nonneg_right (w15bK31b_sum_ch_le hd hdeg hω) hA0
    _ = liveWt d ω * w15bK31b_phi G d ω * w15bK31b_sv G d m (ω.headD x) := by ring

/-- **Depth-chain subsolution**: `λ_{m+1}(k+1) ≤ (d/(d+1)) λ_m(k+2) + (d+1)⁻¹ λ_m(k)`. -/
lemma w15bK31b_lam_succ_succ {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V)
    (m k : ℕ) :
    w15bK31b_lam G d x (m + 1) (k + 1) ≤
      (d : ℝ) / ((d : ℝ) + 1) * w15bK31b_lam G d x m (k + 1 + 1) +
        ((d : ℝ) + 1)⁻¹ * w15bK31b_lam G d x m k := by
  have hd0 : (d : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  have hsplit : ∀ ω ∈ nbSet G x (k + 1),
      liveWt d ω * w15bK31b_phi G d ω * w15bK31b_sv G d (m + 1) (ω.headD x) =
        (d : ℝ) / ((d : ℝ) + 1) * ∑ y ∈ w15bK31b_ch G x ω,
            liveWt d (y :: ω) * w15bK31b_phi G d (y :: ω) *
              w15bK31b_sv G d m ((y :: ω).headD x) +
          ((d : ℝ) + 1)⁻¹ * (liveWt d ω * w15bK31b_phi G d ω * w15bK31b_q G d (ω.headD x) *
            w15bK31b_sv G d m (ω.tail.headD x)) := by
    intro ω hω
    have hω' := hω
    rw [w15bK31b_mem_nbSet] at hω'
    obtain ⟨hl, -, hch, -⟩ := hω'
    rcases ω with _ | ⟨h, _ | ⟨p, t⟩⟩
    · simp at hl
    · simp at hl
    · have hp : G.Adj h p := (List.isChain_cons_cons.1 hch).1
      have hpm : p ∈ G.neighborFinset h := by simpa using hp
      have hc : w15bK31b_ch G x (h :: p :: t) = (G.neighborFinset h).erase p := by
        unfold w15bK31b_ch
        show (G.neighborFinset h).filter (fun y => (h :: p :: t)[1]? ≠ some y) = _
        ext y
        simp only [mem_filter, mem_erase, List.getElem?_cons_succ, List.getElem?_cons_zero, ne_eq,
          Option.some.injEq]
        tauto
      have hlw : ∀ y, liveWt d (y :: h :: p :: t) = liveWt d (h :: p :: t) * (d : ℝ)⁻¹ := by
        intro y
        rw [w15bK31b_liveWt_cons d (List.cons_ne_nil h (p :: t)) y]
        unfold stepP
        rw [if_neg (by simp)]
      have hph : ∀ y, w15bK31b_phi G d (y :: h :: p :: t) =
          w15bK31b_q G d h * w15bK31b_phi G d (h :: p :: t) := by
        intro y
        exact w15bK31b_phi_cons d x y (List.cons_ne_nil h (p :: t))
      have hS : ∑ y ∈ w15bK31b_ch G x (h :: p :: t),
            liveWt d (y :: h :: p :: t) * w15bK31b_phi G d (y :: h :: p :: t) *
              w15bK31b_sv G d m ((y :: h :: p :: t).headD x) =
          liveWt d (h :: p :: t) * (d : ℝ)⁻¹ * (w15bK31b_q G d h * w15bK31b_phi G d (h :: p :: t)) *
            ∑ y ∈ w15bK31b_ch G x (h :: p :: t), w15bK31b_sv G d m y := by
        rw [mul_sum]
        refine sum_congr rfl fun y _ => ?_
        rw [hlw, hph, List.headD_cons]
      rw [hS]
      simp only [List.headD_cons, List.tail_cons]
      rw [w15bK31b_sv_succ, ← add_sum_erase _ _ hpm, ← hc]
      field_simp
      ring
  have e1 : w15bK31b_lam G d x m (k + 1 + 1) = ∑ ω ∈ nbSet G x (k + 1), ∑ y ∈ w15bK31b_ch G x ω,
      liveWt d (y :: ω) * w15bK31b_phi G d (y :: ω) * w15bK31b_sv G d m ((y :: ω).headD x) :=
    w15bK31b_sum_succ x (k + 1)
      (fun ω => liveWt d ω * w15bK31b_phi G d ω * w15bK31b_sv G d m (ω.headD x))
  have hpar := w15bK31b_parent_le hd hdeg x m k
  have hc2 : (0 : ℝ) ≤ ((d : ℝ) + 1)⁻¹ := by positivity
  calc w15bK31b_lam G d x (m + 1) (k + 1)
      = ∑ ω ∈ nbSet G x (k + 1), ((d : ℝ) / ((d : ℝ) + 1) * ∑ y ∈ w15bK31b_ch G x ω,
            liveWt d (y :: ω) * w15bK31b_phi G d (y :: ω) *
              w15bK31b_sv G d m ((y :: ω).headD x) +
          ((d : ℝ) + 1)⁻¹ * (liveWt d ω * w15bK31b_phi G d ω * w15bK31b_q G d (ω.headD x) *
            w15bK31b_sv G d m (ω.tail.headD x))) := sum_congr rfl hsplit
    _ = (d : ℝ) / ((d : ℝ) + 1) * w15bK31b_lam G d x m (k + 1 + 1) +
          ((d : ℝ) + 1)⁻¹ * ∑ ω ∈ nbSet G x (k + 1), liveWt d ω * w15bK31b_phi G d ω *
            w15bK31b_q G d (ω.headD x) * w15bK31b_sv G d m (ω.tail.headD x) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, e1]
    _ ≤ (d : ℝ) / ((d : ℝ) + 1) * w15bK31b_lam G d x m (k + 1 + 1) +
          ((d : ℝ) + 1)⁻¹ * w15bK31b_lam G d x m k := by
        have := mul_le_mul_of_nonneg_left hpar hc2
        linarith

lemma w15bK31b_lam_le_U {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V) (m k : ℕ) :
    w15bK31b_lam G d x m k ≤ w15bK31b_U G d x k := by
  unfold w15bK31b_lam w15bK31b_U
  refine sum_le_sum fun ω _ => ?_
  have h0 : 0 ≤ liveWt d ω * w15bK31b_phi G d ω :=
    mul_nonneg (liveWt_nonneg d ω) (w15bK31b_phi_nonneg d ω)
  have := (w15bK31b_sv_bounds hdeg m (ω.headD x)).2
  calc liveWt d ω * w15bK31b_phi G d ω * w15bK31b_sv G d m (ω.headD x)
      ≤ liveWt d ω * w15bK31b_phi G d ω * 1 := mul_le_mul_of_nonneg_left this h0
    _ = liveWt d ω * w15bK31b_phi G d ω := mul_one _

lemma w15bK31b_U_le_one {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V) (k : ℕ) :
    w15bK31b_U G d x k ≤ 1 := by
  calc w15bK31b_U G d x k ≤ ∑ ω ∈ nbSet G x k, liveWt d ω := by
        unfold w15bK31b_U
        refine sum_le_sum fun ω _ => ?_
        calc liveWt d ω * w15bK31b_phi G d ω ≤ liveWt d ω * 1 :=
              mul_le_mul_of_nonneg_left (w15bK31b_phi_le_one d ω) (liveWt_nonneg d ω)
          _ = liveWt d ω := mul_one _
    _ ≤ 1 := w15bK31b_mass_le hd hdeg x k

/-! ### The depth chain of the lifted walk -/

/-- The depth chain absorbed at depth `r`: `a_m(k)` is the probability, from depth `k`, of not
having reached depth `r` within `m` steps (`+1` w.p. `d/(d+1)`, `−1` w.p. `1/(d+1)`, `+1` at the
root). -/
noncomputable def w15bK31b_a (d r : ℕ) : ℕ → ℕ → ℝ
  | 0, k => if k < r then 1 else 0
  | m + 1, k => if r ≤ k then 0 else if k = 0 then w15bK31b_a d r m 1 else
      (d : ℝ) / ((d : ℝ) + 1) * w15bK31b_a d r m (k + 1) +
        ((d : ℝ) + 1)⁻¹ * w15bK31b_a d r m (k - 1)

lemma w15bK31b_a_zero (d r k : ℕ) : w15bK31b_a d r 0 k = if k < r then 1 else 0 := by
  simp [w15bK31b_a]

lemma w15bK31b_a_succ (d r m k : ℕ) : w15bK31b_a d r (m + 1) k =
    if r ≤ k then 0 else if k = 0 then w15bK31b_a d r m 1 else
      (d : ℝ) / ((d : ℝ) + 1) * w15bK31b_a d r m (k + 1) +
        ((d : ℝ) + 1)⁻¹ * w15bK31b_a d r m (k - 1) := by
  rw [w15bK31b_a]

lemma w15bK31b_coef (d : ℕ) : (d : ℝ) / ((d : ℝ) + 1) + ((d : ℝ) + 1)⁻¹ = 1 := by
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  field_simp

lemma w15bK31b_a_bounds (d r m k : ℕ) : 0 ≤ w15bK31b_a d r m k ∧ w15bK31b_a d r m k ≤ 1 := by
  induction m generalizing k with
  | zero =>
    rw [w15bK31b_a_zero]
    split_ifs <;> norm_num
  | succ m ih =>
    have hc1 : (0 : ℝ) ≤ (d : ℝ) / ((d : ℝ) + 1) := by positivity
    have hc2 : (0 : ℝ) ≤ ((d : ℝ) + 1)⁻¹ := by positivity
    have hsum := w15bK31b_coef d
    rw [w15bK31b_a_succ]
    split_ifs
    · norm_num
    · exact ih 1
    · have h1 := ih (k + 1)
      have h2 := ih (k - 1)
      refine ⟨add_nonneg (mul_nonneg hc1 h1.1) (mul_nonneg hc2 h2.1), ?_⟩
      have := mul_le_mul_of_nonneg_left h1.2 hc1
      have := mul_le_mul_of_nonneg_left h2.2 hc2
      linarith

lemma w15bK31b_a_succ_le (d r m k : ℕ) : w15bK31b_a d r (m + 1) k ≤ w15bK31b_a d r m k := by
  induction m generalizing k with
  | zero =>
    by_cases hk : r ≤ k
    · rw [w15bK31b_a_succ, if_pos hk, w15bK31b_a_zero, if_neg (not_lt.2 hk)]
    · rw [w15bK31b_a_zero, if_pos (not_le.1 hk)]
      exact (w15bK31b_a_bounds d r 1 k).2
  | succ m ih =>
    have hc1 : (0 : ℝ) ≤ (d : ℝ) / ((d : ℝ) + 1) := by positivity
    have hc2 : (0 : ℝ) ≤ ((d : ℝ) + 1)⁻¹ := by positivity
    rw [w15bK31b_a_succ d r (m + 1) k, w15bK31b_a_succ d r m k]
    split_ifs
    · exact le_refl _
    · exact ih 1
    · have := mul_le_mul_of_nonneg_left (ih (k + 1)) hc1
      have := mul_le_mul_of_nonneg_left (ih (k - 1)) hc2
      linarith

/-- **Drift bound**: `γ Σ_{i<m} a_i(k) ≤ r − k`, `γ = (d−1)/(d+1)` (the expected time spent below
depth `r` is at most `(r − k)/γ`). -/
lemma w15bK31b_a_sum (d r : ℕ) : ∀ m k, k ≤ r →
    ((d : ℝ) - 1) / ((d : ℝ) + 1) * ∑ i ∈ range m, w15bK31b_a d r i k ≤ (r : ℝ) - k := by
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hc1 : (0 : ℝ) ≤ (d : ℝ) / ((d : ℝ) + 1) := by positivity
  have hc2 : (0 : ℝ) ≤ ((d : ℝ) + 1)⁻¹ := by positivity
  have hγ1 : ((d : ℝ) - 1) / ((d : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hd1]
    linarith
  intro m
  induction m with
  | zero =>
    intro k hk
    have : (k : ℝ) ≤ r := by exact_mod_cast hk
    simp only [range_zero, sum_empty, mul_zero]
    linarith
  | succ m ih =>
    intro k hk
    rw [sum_range_succ']
    by_cases hkr : r ≤ k
    · have h1 : ∀ i ∈ range m, w15bK31b_a d r (i + 1) k = 0 := fun i _ => by
        rw [w15bK31b_a_succ, if_pos hkr]
      have h0 : w15bK31b_a d r 0 k = 0 := by
        rw [w15bK31b_a_zero, if_neg (not_lt.2 hkr)]
      rw [sum_congr rfl h1, h0, sum_const_zero, add_zero, mul_zero]
      have : (k : ℝ) ≤ r := by exact_mod_cast hk
      linarith
    · have hk' : k < r := not_le.1 hkr
      have h0 : w15bK31b_a d r 0 k = 1 := by
        rw [w15bK31b_a_zero, if_pos hk']
      rcases Nat.eq_zero_or_pos k with hk0 | hk0
      · subst hk0
        have h1 : ∀ i ∈ range m, w15bK31b_a d r (i + 1) 0 = w15bK31b_a d r i 1 := fun i _ => by
          rw [w15bK31b_a_succ, if_neg hkr, if_pos rfl]
        rw [sum_congr rfl h1, h0]
        have := ih 1 (by omega)
        push_cast at this ⊢
        rw [mul_add, mul_one]
        linarith
      · have h1 : ∀ i ∈ range m, w15bK31b_a d r (i + 1) k =
            (d : ℝ) / ((d : ℝ) + 1) * w15bK31b_a d r i (k + 1) +
              ((d : ℝ) + 1)⁻¹ * w15bK31b_a d r i (k - 1) := fun i _ => by
          rw [w15bK31b_a_succ, if_neg hkr, if_neg (by omega)]
        rw [sum_congr rfl h1, h0, sum_add_distrib, ← mul_sum, ← mul_sum]
        have i1 := ih (k + 1) (by omega)
        have i2 := ih (k - 1) (by omega)
        have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]
          simp
        rw [hk1] at i2
        push_cast at i1
        set γ := ((d : ℝ) - 1) / ((d : ℝ) + 1) with hγ
        set S1 := ∑ i ∈ range m, w15bK31b_a d r i (k + 1)
        set S2 := ∑ i ∈ range m, w15bK31b_a d r i (k - 1)
        have e : γ * ((d : ℝ) / ((d : ℝ) + 1) * S1 + ((d : ℝ) + 1)⁻¹ * S2 + 1) =
            (d : ℝ) / ((d : ℝ) + 1) * (γ * S1) + ((d : ℝ) + 1)⁻¹ * (γ * S2) + γ := by ring
        rw [e]
        have j1 := mul_le_mul_of_nonneg_left i1 hc1
        have j2 := mul_le_mul_of_nonneg_left i2 hc2
        have hid : (d : ℝ) / ((d : ℝ) + 1) * ((r : ℝ) - ((k : ℝ) + 1)) +
            ((d : ℝ) + 1)⁻¹ * ((r : ℝ) - ((k : ℝ) - 1)) + γ = (r : ℝ) - k := by
          rw [hγ]
          field_simp
          ring
        linarith

/-- For `d ≥ 2` (`γ ≥ 1/3`) and `r ≥ 1`: `a_{6r}(0) ≤ 1/2`. -/
lemma w15bK31b_a_final {d : ℕ} (hd : 2 ≤ d) (r : ℕ) (hr : 1 ≤ r) :
    w15bK31b_a d r (6 * r) 0 ≤ 1 / 2 := by
  have hT := w15bK31b_a_sum d r (6 * r) 0 (Nat.zero_le _)
  have hanti : Antitone (fun n => w15bK31b_a d r n 0) :=
    antitone_nat_of_succ_le (fun n => w15bK31b_a_succ_le d r n 0)
  have hsum : ∑ i ∈ range (6 * r), w15bK31b_a d r (6 * r) 0 ≤
      ∑ i ∈ range (6 * r), w15bK31b_a d r i 0 :=
    sum_le_sum fun i hi => hanti (le_of_lt (mem_range.1 hi))
  rw [sum_const, card_range, nsmul_eq_mul] at hsum
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hγ : (1 : ℝ) / 3 ≤ ((d : ℝ) - 1) / ((d : ℝ) + 1) := by
    rw [div_le_div_iff₀ (by norm_num) hd1]
    linarith
  have hγ0 : (0 : ℝ) ≤ ((d : ℝ) - 1) / ((d : ℝ) + 1) := le_trans (by norm_num) hγ
  have ha0 := (w15bK31b_a_bounds d r (6 * r) 0).1
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  push_cast at hsum hT
  set γ := ((d : ℝ) - 1) / ((d : ℝ) + 1)
  set a := w15bK31b_a d r (6 * r) 0
  set S := ∑ i ∈ range (6 * r), w15bK31b_a d r i 0
  have h1 : γ * (6 * (r : ℝ) * a) ≤ γ * S := mul_le_mul_of_nonneg_left hsum hγ0
  have h2 : 0 ≤ (γ - 1 / 3) * ((r : ℝ) * a) :=
    mul_nonneg (by linarith) (mul_nonneg (by linarith) ha0)
  have h3 : 2 * ((r : ℝ) * a) ≤ r := by nlinarith
  by_contra hc
  have hc' := not_le.1 hc
  nlinarith

/-- **Level-averaged tree lift**: `λ_m(k) ≤ U + (1 − U) a_m(k)` for `k ≤ r`. -/
lemma w15bK31b_lam_le {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V) (r : ℕ) :
    ∀ m k, k ≤ r → w15bK31b_lam G d x m k ≤
      w15bK31b_U G d x r + (1 - w15bK31b_U G d x r) * w15bK31b_a d r m k := by
  intro m
  induction m with
  | zero =>
    intro k hk
    rcases lt_or_eq_of_le hk with hk' | rfl
    · rw [w15bK31b_a_zero, if_pos hk']
      have h1 := w15bK31b_lam_le_U hdeg x 0 k
      have h2 := w15bK31b_U_le_one hd hdeg x k
      linarith
    · rw [w15bK31b_a_zero, if_neg (lt_irrefl _)]
      have h1 := w15bK31b_lam_le_U hdeg x 0 k
      linarith
  | succ m ih =>
    intro k hk
    rw [w15bK31b_a_succ]
    by_cases hkr : r ≤ k
    · rw [if_pos hkr, mul_zero, add_zero]
      have hkr' : k = r := le_antisymm hk hkr
      subst hkr'
      exact w15bK31b_lam_le_U hdeg x (m + 1) k
    · rw [if_neg hkr]
      rcases k with _ | k
      · rw [if_pos rfl, w15bK31b_lam_succ_zero]
        exact ih 1 (by omega)
      · rw [if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel]
        have h1 := ih (k + 1 + 1) (by omega)
        have h2 := ih k (by omega)
        have hrec := w15bK31b_lam_succ_succ hd hdeg x m k
        have hc1 : (0 : ℝ) ≤ (d : ℝ) / ((d : ℝ) + 1) := by positivity
        have hc2 : (0 : ℝ) ≤ ((d : ℝ) + 1)⁻¹ := by positivity
        have hsum := w15bK31b_coef d
        have j1 := mul_le_mul_of_nonneg_left h1 hc1
        have j2 := mul_le_mul_of_nonneg_left h2 hc2
        set U := w15bK31b_U G d x r
        have e : (d : ℝ) / ((d : ℝ) + 1) * (U + (1 - U) * w15bK31b_a d r m (k + 1 + 1)) +
            ((d : ℝ) + 1)⁻¹ * (U + (1 - U) * w15bK31b_a d r m k) =
            U * ((d : ℝ) / ((d : ℝ) + 1) + ((d : ℝ) + 1)⁻¹) + (1 - U) *
              ((d : ℝ) / ((d : ℝ) + 1) * w15bK31b_a d r m (k + 1 + 1) +
                ((d : ℝ) + 1)⁻¹ * w15bK31b_a d r m k) := by ring
        rw [hsum, mul_one] at e
        linarith

/-! ### From `Wexp` to `U` -/

lemma w15bK31b_sumD_nonneg (d : ℕ) (l : List V) : 0 ≤ (l.map (cycD G d)).sum :=
  List.sum_nonneg (fun z hz => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hz
    exact cycD_nonneg d a)

lemma w15bK31b_prod_mul_le (d : ℕ) : ∀ l : List V,
    (l.map (w15bK31b_q G d)).prod * (1 + (l.map (cycD G d)).sum) ≤ 1
  | [] => by simp
  | y :: l => by
    have ih := w15bK31b_prod_mul_le d l
    have hP := w15bK31b_prod_bounds (G := G) d l
    have hS := w15bK31b_sumD_nonneg (G := G) d l
    have hD := cycD_nonneg (G := G) d y
    have hq : w15bK31b_q G d y * (1 + cycD G d y) = 1 := by
      unfold w15bK31b_q
      have : (1 : ℝ) + cycD G d y ≠ 0 := by linarith
      field_simp
    have hq0 := (w15bK31b_q_pos (G := G) d y).le
    rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons]
    set P := (l.map (w15bK31b_q G d)).prod
    set S := (l.map (cycD G d)).sum
    set q := w15bK31b_q G d y
    set D := cycD G d y
    have h1 : P * (1 + (D + S)) ≤ 1 + D := by nlinarith [hP.2]
    calc q * P * (1 + (D + S)) = q * (P * (1 + (D + S))) := by ring
      _ ≤ q * (1 + D) := mul_le_mul_of_nonneg_left h1 hq0
      _ = 1 := hq

/-- `min(1, Σ_j D_j) ≤ 2 (1 − Π_j (1 + D_j)⁻¹)` for `D_j ≥ 0`. -/
lemma w15bK31b_min_le (d : ℕ) (l : List V) :
    min 1 (pathSum (cycD G d) l) ≤ 2 * (1 - (l.map (w15bK31b_q G d)).prod) := by
  have h := w15bK31b_prod_mul_le (G := G) d l
  have hP := w15bK31b_prod_bounds (G := G) d l
  have hS := w15bK31b_sumD_nonneg (G := G) d l
  unfold pathSum
  set P := (l.map (w15bK31b_q G d)).prod
  set S := (l.map (cycD G d)).sum
  rcases le_total S 1 with h1 | h1
  · rw [min_eq_right h1]
    nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hP.2)]
  · rw [min_eq_left h1]
    nlinarith [mul_nonneg hP.1 (sub_nonneg.2 h1)]

/-- `E min(1,W) ≤ 2 (1 − U)`. -/
lemma w15bK31b_Wexp_le {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V) (r : ℕ) :
    Wexp G d r x ≤ 2 * (1 - w15bK31b_U G d x r) := by
  have hm := w15bK31b_mass (G := G) hd x r
  have hA : 0 ≤ ∑ k ∈ range r, ∑ ω ∈ nbSet G x k, liveWt d ω * stepP d ω *
      misS G d (ω.headD x) :=
    sum_nonneg fun _ _ => sum_nonneg fun ω _ => mul_nonneg (mul_nonneg (liveWt_nonneg d ω)
      (w15bK31b_stepP_nonneg d ω)) (w15bK31b_misS_nonneg hdeg _)
  have hB : ∑ ω ∈ nbSet G x r, liveWt d ω * min 1 (pathSum (cycD G d) ω.tail) ≤
      2 * ∑ ω ∈ nbSet G x r, liveWt d ω * (1 - w15bK31b_phi G d ω) := by
    rw [mul_sum]
    refine sum_le_sum fun ω _ => ?_
    have := w15bK31b_min_le (G := G) d ω.tail
    calc liveWt d ω * min 1 (pathSum (cycD G d) ω.tail)
        ≤ liveWt d ω * (2 * (1 - w15bK31b_phi G d ω)) :=
          mul_le_mul_of_nonneg_left this (liveWt_nonneg d ω)
      _ = 2 * (liveWt d ω * (1 - w15bK31b_phi G d ω)) := by ring
  have hC : ∑ ω ∈ nbSet G x r, liveWt d ω * (1 - w15bK31b_phi G d ω) =
      ∑ ω ∈ nbSet G x r, liveWt d ω - w15bK31b_U G d x r := by
    unfold w15bK31b_U
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun ω _ => by ring
  unfold Wexp
  linarith

end kill31b

/-! ### The node -/

/-- **(31), second half** (walks.md lines 353–357), with `M = 6`, `C = 4`:
`E min(1,W) ≤ 4 h_{6r}(x)`. -/
theorem kill31b_proof {d : ℕ} (hd : 2 ≤ d) : Kill31BStmt d := by
  refine ⟨6, 4, by norm_num, ?_⟩
  intro V _ _ G _ hdeg x r
  have hd1 : 1 ≤ d := by omega
  have hW := w15bK31b_Wexp_le hd1 hdeg x r
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hU : w15bK31b_U G d x 0 = 1 := by
      unfold w15bK31b_U
      rw [w15bK31b_nbSet_zero, sum_singleton]
      simp [liveWt, w15bK31b_phi]
    rw [hU] at hW
    simp only [mul_zero, hitP]
    linarith
  · have hlam := w15bK31b_lam_le hd1 hdeg x r (6 * r) 0 (Nat.zero_le r)
    rw [w15bK31b_lam_root] at hlam
    have ha := w15bK31b_a_final hd r hr
    have hU1 := w15bK31b_U_le_one hd1 hdeg x r
    unfold w15bK31b_sv at hlam
    have := mul_le_mul_of_nonneg_left ha (by linarith : (0 : ℝ) ≤ 1 - w15bK31b_U G d x r)
    linarith

/-- The template `kill31b_node` of `WalksT2Sub.lean` (same name, same type), for `w15bFinal.lean`,
which imports the proof files and never `WalksT2Sub`. -/
theorem kill31b_node {d : ℕ} (hd : 2 ≤ d) : Kill31BStmt d := kill31b_proof hd


end W15b
end Walks
end CritFPTAS
