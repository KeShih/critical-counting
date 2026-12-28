import CritFPTAS.WalksT2Stmts

/-!
# WALKS-15 (T2), node KILL31A = walks.md (31), first half (round w15b, leaf node)

Frozen statement: `Kill31AStmt` at `lean/CritFPTAS/WalksT2Stmts.lean:208` (template `kill31a_node`
at `lean/CritFPTAS/WalksT2Sub.lean:102`). Proved here as `kill31a_proof`, with the verbatim type
`{d : ℕ} (hd : 2 ≤ d) : Kill31AStmt d` of the template, with constant `C = 3`, and restated under
the template name as `kill31a_node`; no `may_assume` statement is used.

Source (walks.md line 351: "We claim `b_r(x) ≤ C_d E min(1,W)`. When `W<1` the only possible
failure by `r` is a repeat. Split according to the index `j` of the earlier occurrence of the
repeated vertex. The cycle followed from that index is simple, so the conditional probability at
that index is at most `2D(Y_j)`. … On each trajectory the corresponding charges sum to at most
`(1+max D) min(1,W)` by stopping at the first threshold crossing. The event `W ≥ 1` costs at most
`E min(1,W)` as well.").

## Proof

`Y` is the unrestricted nonbacktracking trajectory (`nbSet G x k`, weight `liveWt`), `e_k` the
exit mass at step `k+1` (`liveWt · stepP · misS`), `A = Σ_{k<r} e_k`, and
`B = Σ_{ω ∈ nbSet x r} liveWt ω · min(1, Σ_{j<r} D(Y_j))`, so that `Wexp = A + B`.

* `w15bK31a_prop` (one step): `Σ_{ω ∈ nbSet x (k+1)} π(ω) g(ω.tail) = Σ_{π ∈ nbSet x k} π(π) g(π)
  − Σ_π e(π) g(π)` for every `g`; hence the mass identity `Σ_{nbSet x r} π + A = 1`
  (`w15bK31a_total`) and the extension bound `Σ_{ω ⊒ σ} π(ω) ≤ π(σ)` (`w15bK31a_ext_le`).
* Live displays of length `r+1` are the nodup elements of `nbSet x r` (`w15bK31a_survLen`), so
  `b_r(x) = A + Σ_{ω ∈ nbSet x r, ¬nodup} π(ω)` (`w15bK31a_failProb_eq`).
* First repeat (`w15bK31a_first_repeat`): a non-simple `ω` contains a suffix
  `Y_j :: (cycle) ++ (Y_j … Y_0)` with the cycle an oriented simple cycle `s ∈ OC G Y_j`.
  Summing the extension bound over `(j, π, s)` and using `liveWt (c ++ π) ≤ liveWt π d^{-|c|}` and
  `Σ_{s ∈ OC} cw = 2D` (`cycD_eq`), the non-simple trajectories with `Σ_{j<r} D(Y_j) < 1` have mass
  `≤ 2 Σ_{j<r} Σ_{π ∈ nbSet x j} π(π) 1{Σ_{i≤j} D(Y_i) < 1} D(Y_j)` (`w15bK31a_repeat`).
* Threshold stopping (`w15bK31a_thr_le`, `w15bK31a_thr_prop`): the last sum is at most `A + B`.
  (We use the threshold condition including `D(Y_j)` itself, so the factor `1 + max D` of the
  source is not needed.)
* The non-simple trajectories with `Σ D ≥ 1` cost at most `B`. Total: `b_r ≤ A + B + 2(A + B)`.

Reused (exact names): `Walks.failProb_eq`, `Walks.survLen` (WalksPaths), `Walks.liveWt`,
`Walks.liveWt_nonneg`, `Walks.mem_liveSet`, `Walks.IsLive` (WalksModel), `Walks.OC`, `Walks.mem_OC`,
`Walks.IsOC`, `Walks.cw`, `Walks.cycD_eq`, `Walks.cycD_nonneg` (WalksCycleA), `Walks.pathSum`
(Walks15Defs), `nbSet`, `NoBack`, `listsLen`, `misS`, `stepP`, `Wexp` (WalksT2SubDefs, by
definition); the fibre decomposition through `List.tail` is the pattern of `Walks.survLen_succ`.
-/

namespace CritFPTAS
namespace Walks
namespace W15b

open Finset

section kill31a

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Nonbacktracking trajectories -/

lemma w15bK31a_mem_listsLen {n : ℕ} {l : List V} : l ∈ listsLen V n ↔ l.length = n := by
  simp only [listsLen, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨f, rfl⟩; simp
  · intro h; subst h; exact ⟨fun i => l.get i, List.ofFn_get l⟩

lemma w15bK31a_mem_nbSet {x : V} {k : ℕ} {ω : List V} :
    ω ∈ nbSet G x k ↔ ω.length = k + 1 ∧ ω.getLast? = some x ∧ ω.IsChain G.Adj ∧ NoBack ω := by
  simp only [nbSet, mem_filter, w15bK31a_mem_listsLen]

omit [Fintype V] [DecidableEq V] in
lemma w15bK31a_noBack_cons {u : V} {π : List V} :
    NoBack (u :: π) ↔ π.tail.head? ≠ some u ∧ NoBack π := by
  unfold NoBack
  constructor
  · intro h
    refine ⟨?_, fun i hi => ?_⟩
    · intro he
      match π, he with
      | a :: b :: ρ, he =>
        simp only [List.tail_cons, List.head?_cons, Option.some.injEq] at he
        have := h 0 (by simp)
        simp [he] at this
    · have := h (i + 1) (by simp; omega)
      simpa using this
  · rintro ⟨h0, h⟩ i hi
    cases i with
    | zero =>
      match π, hi with
      | a :: b :: ρ, _ =>
        simp only [List.tail_cons, List.head?_cons, ne_eq, Option.some.injEq] at h0
        simp [Ne.symm h0]
    | succ i =>
      have := h i (by simp at hi; omega)
      simpa using this

omit [Fintype V] [DecidableEq V] in
lemma w15bK31a_noBack_of_nodup {ω : List V} (h : ω.Nodup) : NoBack ω := by
  intro i hi
  have h1 : i < ω.length := by omega
  have h2 : i + 2 < ω.length := by omega
  rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2]
  intro he
  have := (h.getElem_inj_iff (hi := h1) (hj := h2)).1 (Option.some.inj he)
  omega

/-- The one-step nonbacktracking extensions of a trajectory (newest first). -/
noncomputable def w15bK31a_ext (G : SimpleGraph V) [DecidableRel G.Adj] : List V → Finset V
  | [] => ∅
  | v :: ρ => (G.neighborFinset v).filter (fun u => ρ.head? ≠ some u)

lemma w15bK31a_nbSet_zero (x : V) : nbSet G x 0 = {[x]} := by
  ext ω
  rw [w15bK31a_mem_nbSet, mem_singleton]
  constructor
  · rintro ⟨h1, h2, -, -⟩
    match ω, h1, h2 with
    | [y], _, h2 => simpa using h2
  · rintro rfl
    refine ⟨rfl, rfl, List.isChain_singleton x, ?_⟩
    intro i hi; simp at hi

lemma w15bK31a_tail_mem {x : V} {k : ℕ} {ω : List V} (hω : ω ∈ nbSet G x (k + 1)) :
    ω.tail ∈ nbSet G x k := by
  rw [w15bK31a_mem_nbSet] at hω ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hω
  match ω, h1, h2, h3, h4 with
  | u :: v :: t, h1, h2, h3, h4 =>
    simp only [List.length_cons, List.tail_cons] at h1 ⊢
    refine ⟨by omega, ?_, h3.tail, (w15bK31a_noBack_cons.1 h4).2⟩
    rwa [List.getLast?_cons_cons] at h2

lemma w15bK31a_fiber {x : V} {k : ℕ} {π : List V} (hπ : π ∈ nbSet G x k) :
    (nbSet G x (k + 1)).filter (fun ω => ω.tail = π) =
      (w15bK31a_ext G π).image (fun u => u :: π) := by
  have hπ' := w15bK31a_mem_nbSet.1 hπ
  obtain ⟨h1, h2, h3, h4⟩ := hπ'
  ext ω
  simp only [mem_filter, mem_image, w15bK31a_mem_nbSet]
  constructor
  · rintro ⟨⟨g1, g2, g3, g4⟩, ht⟩
    match ω, g1, g3, g4, ht with
    | u :: t, _, g3, g4, ht =>
      simp only [List.tail_cons] at ht
      subst ht
      refine ⟨u, ?_, rfl⟩
      match t, h1, g3, g4 with
      | v :: ρ, _, g3, g4 =>
        simp only [w15bK31a_ext, mem_filter, SimpleGraph.mem_neighborFinset]
        refine ⟨(List.isChain_cons_cons.1 g3).1.symm, ?_⟩
        have := (w15bK31a_noBack_cons.1 g4).1
        simpa using this
  · rintro ⟨u, hu, rfl⟩
    match π, h1, h2, h3, h4, hu with
    | v :: ρ, h1, h2, h3, h4, hu =>
      simp only [w15bK31a_ext, mem_filter, SimpleGraph.mem_neighborFinset] at hu
      refine ⟨⟨by simp [h1], ?_, ?_, ?_⟩, rfl⟩
      · rw [List.getLast?_cons_cons]; exact h2
      · exact List.IsChain.cons_cons hu.1.symm h3
      · exact w15bK31a_noBack_cons.2 ⟨by simpa using hu.2, h4⟩

/-- Sum over `nbSet x (k+1)` as a sum over one-step extensions. -/
lemma w15bK31a_sum_succ {x : V} {k : ℕ} (F : List V → ℝ) :
    ∑ ω ∈ nbSet G x (k + 1), F ω = ∑ π ∈ nbSet G x k, ∑ u ∈ w15bK31a_ext G π, F (u :: π) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := List.tail) (t := nbSet G x k)]
  · refine Finset.sum_congr rfl fun π hπ => ?_
    rw [w15bK31a_fiber hπ, Finset.sum_image]
    intro u _ u' _ h
    simpa using h
  · intro ω hω
    exact w15bK31a_tail_mem hω

omit [Fintype V] [DecidableEq V] in
lemma w15bK31a_liveWt_cons (d : ℕ) (u : V) {π : List V} (hπ : π ≠ []) :
    liveWt d (u :: π) = liveWt d π * stepP d π := by
  unfold liveWt stepP
  have h1 : 1 ≤ π.length := List.length_pos_iff.2 hπ
  rw [if_neg (by simp; omega)]
  by_cases h : π.length ≤ 1
  · have h' : π.length = 1 := by omega
    simp [h']
  · rw [if_neg h, if_neg h]
    simp only [List.length_cons]
    rw [show π.length + 1 - 2 = (π.length - 2) + 1 by omega, pow_succ]
    ring

omit [Fintype V] [DecidableEq V] in
lemma w15bK31a_stepP_le {d : ℕ} (hd : 1 ≤ d) (l : List V) : stepP d l ≤ (d : ℝ)⁻¹ := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  unfold stepP
  split_ifs
  · exact inv_anti₀ hd0 (by linarith)
  · exact le_rfl

omit [Fintype V] [DecidableEq V] in
lemma w15bK31a_stepP_nonneg (d : ℕ) (l : List V) : 0 ≤ stepP d l := by
  unfold stepP; split_ifs <;> positivity

omit [Fintype V] [DecidableEq V] in
/-- `liveWt (c ++ π) ≤ liveWt π · d^{-|c|}` for `π ≠ []`. -/
lemma w15bK31a_liveWt_append_le {d : ℕ} (hd : 1 ≤ d) {π : List V} (hπ : π ≠ []) :
    ∀ c : List V, liveWt d (c ++ π) ≤ liveWt d π * ((d : ℝ)⁻¹) ^ c.length
  | [] => by simp
  | u :: c => by
    have hne : c ++ π ≠ [] := by simp [hπ]
    rw [List.cons_append, w15bK31a_liveWt_cons d u hne, List.length_cons, pow_succ, ← mul_assoc]
    exact mul_le_mul (w15bK31a_liveWt_append_le hd hπ c) (w15bK31a_stepP_le hd _)
      (w15bK31a_stepP_nonneg d _) (mul_nonneg (liveWt_nonneg d π) (by positivity))

omit [DecidableEq V] in
lemma w15bK31a_misS_nonneg {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) (v : V) :
    0 ≤ misS G d v := by
  unfold misS
  have : (G.degree v : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hdeg v
  linarith

/-- The one-step mass: the extensions of `π` carry `π(π)` minus the exit mass. -/
lemma w15bK31a_sum_ext {d : ℕ} (hd : 1 ≤ d) {x : V} {k : ℕ} {π : List V}
    (hπ : π ∈ nbSet G x k) :
    ∑ u ∈ w15bK31a_ext G π, liveWt d (u :: π) =
      liveWt d π - liveWt d π * stepP d π * misS G d (π.headD x) := by
  obtain ⟨h1, h2, h3, h4⟩ := w15bK31a_mem_nbSet.1 hπ
  have hne : π ≠ [] := by rintro rfl; simp at h1
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have key : ((w15bK31a_ext G π).card : ℝ) * stepP d π =
      1 - stepP d π * misS G d (π.headD x) := by
    match π, h2, h3 with
    | [v], h2, _ =>
      have hv : v = x := by simpa using h2
      subst hv
      show ((w15bK31a_ext G [v]).card : ℝ) * stepP d [v] = 1 - stepP d [v] * misS G d v
      have hc : w15bK31a_ext G [v] = G.neighborFinset v := by
        ext u; simp [w15bK31a_ext]
      rw [hc, SimpleGraph.card_neighborFinset_eq_degree]
      simp only [stepP, misS, List.length_singleton, le_refl, if_true]
      have h : ((d : ℝ) + 1)⁻¹ * ((d : ℝ) + 1) = 1 := inv_mul_cancel₀ (by positivity)
      linear_combination h
    | v :: w :: ρ, _, h3 =>
      show ((w15bK31a_ext G (v :: w :: ρ)).card : ℝ) * stepP d (v :: w :: ρ) =
        1 - stepP d (v :: w :: ρ) * misS G d v
      have hw : w ∈ G.neighborFinset v := by
        rw [SimpleGraph.mem_neighborFinset]; exact (List.isChain_cons_cons.1 h3).1
      have hc : w15bK31a_ext G (v :: w :: ρ) = (G.neighborFinset v).erase w := by
        ext u
        simp only [w15bK31a_ext, mem_filter, mem_erase, List.head?_cons, ne_eq,
          Option.some.injEq]
        tauto
      have hdeg1 : 1 ≤ G.degree v := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.2 ⟨w, hw⟩
      rw [hc, Finset.card_erase_of_mem hw, SimpleGraph.card_neighborFinset_eq_degree]
      have hl : ¬ (v :: w :: ρ).length ≤ 1 := by simp
      simp only [stepP, misS, if_neg hl]
      rw [Nat.cast_sub hdeg1, Nat.cast_one]
      have h : ((d : ℝ))⁻¹ * (d : ℝ) = 1 := inv_mul_cancel₀ hd0
      linear_combination h
  calc ∑ u ∈ w15bK31a_ext G π, liveWt d (u :: π)
      = ∑ u ∈ w15bK31a_ext G π, liveWt d π * stepP d π :=
        Finset.sum_congr rfl fun u _ => w15bK31a_liveWt_cons d u hne
    _ = ((w15bK31a_ext G π).card : ℝ) * (liveWt d π * stepP d π) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = liveWt d π * (((w15bK31a_ext G π).card : ℝ) * stepP d π) := by ring
    _ = liveWt d π - liveWt d π * stepP d π * misS G d (π.headD x) := by
        rw [key]; ring

/-- **One-step propagation** for any test function `g`. -/
lemma w15bK31a_prop {d : ℕ} (hd : 1 ≤ d) (x : V) (k : ℕ) (g : List V → ℝ) :
    ∑ ω ∈ nbSet G x (k + 1), liveWt d ω * g ω.tail =
      ∑ π ∈ nbSet G x k, liveWt d π * g π -
        ∑ π ∈ nbSet G x k, liveWt d π * stepP d π * misS G d (π.headD x) * g π := by
  rw [w15bK31a_sum_succ, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun π hπ => ?_
  simp only [List.tail_cons]
  rw [← Finset.sum_mul, w15bK31a_sum_ext hd hπ]
  ring

/-- **Mass identity**: survival through `r` unrestricted steps plus the exits by `r` is one. -/
lemma w15bK31a_total {d : ℕ} (hd : 1 ≤ d) (x : V) (r : ℕ) :
    ∑ ω ∈ nbSet G x r, liveWt d ω +
      ∑ k ∈ range r, ∑ ω ∈ nbSet G x k, liveWt d ω * stepP d ω * misS G d (ω.headD x) = 1 := by
  induction r with
  | zero => simp [w15bK31a_nbSet_zero, liveWt]
  | succ r ih =>
    have h := w15bK31a_prop (G := G) hd x r (fun _ => 1)
    simp only [mul_one] at h
    rw [Finset.sum_range_succ, h]
    linarith

/-- Live displays of length `r + 1` are the simple trajectories. -/
lemma w15bK31a_survLen (d : ℕ) (x : V) (r : ℕ) :
    survLen G d x (r + 1) = ∑ ω ∈ (nbSet G x r).filter (fun ω => ω.Nodup), liveWt d ω := by
  unfold survLen
  congr 1
  ext ω
  simp only [mem_filter, mem_liveSet, IsLive, w15bK31a_mem_nbSet]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    exact ⟨⟨h4, h1, h3, w15bK31a_noBack_of_nodup h2⟩, h2⟩
  · rintro ⟨⟨h4, h1, h3, _⟩, h2⟩
    exact ⟨⟨h1, h2, h3⟩, h4⟩

/-- `b_r(x) = A + Σ_{ω ∈ nbSet x r, ¬nodup} π(ω)`. -/
lemma w15bK31a_failProb_eq {d : ℕ} (hd : 1 ≤ d) (x : V) (r : ℕ) :
    failProb G d r x =
      ∑ k ∈ range r, ∑ ω ∈ nbSet G x k, liveWt d ω * stepP d ω * misS G d (ω.headD x) +
        ∑ ω ∈ (nbSet G x r).filter (fun ω => ¬ ω.Nodup), liveWt d ω := by
  rw [failProb_eq, w15bK31a_survLen]
  have h1 := w15bK31a_total (G := G) hd x r
  have h2 := Finset.sum_filter_add_sum_filter_not (nbSet G x r) (fun ω => ω.Nodup)
    (fun ω => liveWt d ω)
  linarith

/-- A nonempty suffix of a trajectory is a trajectory. -/
lemma w15bK31a_suffix_mem {x : V} {r : ℕ} {ω π : List V} (hω : ω ∈ nbSet G x r)
    (hs : π <:+ ω) (hne : π ≠ []) : π ∈ nbSet G x (π.length - 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := w15bK31a_mem_nbSet.1 hω
  obtain ⟨e, rfl⟩ := hs
  have hl : 1 ≤ π.length := List.length_pos_iff.2 hne
  rw [w15bK31a_mem_nbSet]
  refine ⟨by omega, ?_, h3.right_of_append, ?_⟩
  · rw [List.getLast?_append] at h2
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (by simpa using hne : π.getLast? ≠ none)
    rw [hy] at h2 ⊢
    simpa using h2
  · intro i hi
    have := h4 (e.length + i) (by simp only [List.length_append]; omega)
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)] at this
    simpa [Nat.add_sub_cancel_left, show e.length + i + 2 - e.length = i + 2 by omega] using this

/-- **Extension bound**: the trajectories of length `r + 1` extending `σ` carry at most `π(σ)`. -/
lemma w15bK31a_ext_le {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V) :
    ∀ (r : ℕ) (σ : List V),
      ∑ ω ∈ nbSet G x r, liveWt d ω * (if σ <:+ ω then (1 : ℝ) else 0) ≤ liveWt d σ := by
  -- the case `|σ| ≥ r + 1`: at most the single term `ω = σ`
  have hbig : ∀ (r : ℕ) (σ : List V), r + 1 ≤ σ.length →
      ∑ ω ∈ nbSet G x r, liveWt d ω * (if σ <:+ ω then (1 : ℝ) else 0) ≤ liveWt d σ := by
    intro r σ hσ
    simp only [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    have hsub : (nbSet G x r).filter (fun ω => σ <:+ ω) ⊆ {σ} := by
      intro ω hω
      rw [mem_filter, w15bK31a_mem_nbSet] at hω
      rw [mem_singleton]
      have := hω.2.length_le
      exact (hω.2.eq_of_length (by omega)).symm
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => liveWt_nonneg d _).trans ?_
    rw [Finset.sum_singleton]
  intro r
  induction r with
  | zero =>
    intro σ
    by_cases hσ : 1 ≤ σ.length
    · exact hbig 0 σ hσ
    · have : σ = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this
      simp [w15bK31a_nbSet_zero, liveWt]
  | succ r ih =>
    intro σ
    by_cases hσ : r + 2 ≤ σ.length
    · exact hbig (r + 1) σ hσ
    · have e : ∑ ω ∈ nbSet G x (r + 1), liveWt d ω * (if σ <:+ ω then (1 : ℝ) else 0) =
          ∑ ω ∈ nbSet G x (r + 1), liveWt d ω * (if σ <:+ ω.tail then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun ω hω => ?_
        have hl := (w15bK31a_mem_nbSet.1 hω).1
        match ω, hl with
        | u :: t, hl =>
          simp only [List.length_cons] at hl
          simp only [List.tail_cons]
          congr 2
          apply propext
          rw [List.suffix_cons_iff]
          constructor
          · rintro (h | h)
            · rw [h] at hσ; simp at hσ; omega
            · exact h
          · exact Or.inr
      have hp := w15bK31a_prop (G := G) hd x r (fun τ => if σ <:+ τ then (1 : ℝ) else 0)
      rw [e, hp]
      have hnn : 0 ≤ ∑ π ∈ nbSet G x r, liveWt d π * stepP d π * misS G d (π.headD x) *
          (if σ <:+ π then (1 : ℝ) else 0) :=
        Finset.sum_nonneg fun π _ => mul_nonneg (mul_nonneg (mul_nonneg (liveWt_nonneg d π)
          (w15bK31a_stepP_nonneg d π)) (w15bK31a_misS_nonneg hdeg _)) (by split_ifs <;> norm_num)
      linarith [ih σ]

/-! ### First repeat: an oriented simple cycle closed at the earlier index -/

/-- A non-simple trajectory ends (at its first repeat) with an oriented simple cycle through the
earlier occurrence `Y_j`: it has a suffix `Y_j :: (s.reverse ++ π)` with `π = [Y_j, …, Y_0]` a
trajectory with `j < r` and `s ∈ OC G Y_j`. -/
lemma w15bK31a_first_repeat {x : V} : ∀ {r : ℕ} {ω : List V}, ω ∈ nbSet G x r → ¬ ω.Nodup →
    ∃ j < r, ∃ π ∈ nbSet G x j, π <:+ ω.tail ∧
      ∃ s ∈ OC G (π.headD x), (π.headD x :: (s.reverse ++ π)) <:+ ω := by
  intro r ω
  induction ω generalizing r with
  | nil => intro _ h; exact absurd List.nodup_nil h
  | cons u t ih =>
    intro hω hnd
    by_cases ht : t.Nodup
    · have hu : u ∈ t := by
        by_contra hu; exact hnd (List.nodup_cons.2 ⟨hu, ht⟩)
      obtain ⟨s₁, s₂, rfl⟩ := List.append_of_mem hu
      obtain ⟨h1, h2, h3, h4⟩ := w15bK31a_mem_nbSet.1 hω
      have hsuf : (u :: s₂) <:+ (u :: (s₁ ++ u :: s₂)) :=
        (List.suffix_append s₁ (u :: s₂)).trans (List.suffix_cons u _)
      have hπ := w15bK31a_suffix_mem hω hsuf (by simp)
      simp only [List.length_cons, Nat.add_sub_cancel] at hπ
      simp only [List.length_cons, List.length_append] at h1
      refine ⟨s₂.length, by omega, u :: s₂, hπ, by simp, s₁.reverse, ?_, ?_⟩
      · rw [mem_OC]
        simp only [List.headD_cons]
        have hch := h3.tail
        simp only [List.tail_cons] at hch
        have hch1 := List.isChain_append.1 hch
        have hnd2 := List.nodup_append.1 ht
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · match s₁, h3, h4 with
          | [], h3, _ =>
            exact absurd (List.isChain_cons_cons.1 h3).1 (G.loopless.irrefl u)
          | [w], _, h4 =>
            have := h4 0 (by simp)
            simp at this
          | _ :: _ :: _, _, _ => simp
        · rw [List.nodup_cons, List.mem_reverse, List.nodup_reverse]
          exact ⟨fun h => hnd2.2.2 u h u (by simp) rfl, hnd2.1⟩
        · exact List.isChain_reverse.2 (hch1.1.imp fun _ _ h => h.symm)
        · intro a ha
          rw [List.head?_reverse] at ha
          exact (hch1.2.2 a ha u (by simp)).symm
        · intro a ha
          rw [List.getLast?_reverse] at ha
          have hc := (List.isChain_cons.1 h3).1
          have hs1 : s₁ ≠ [] := by
            rintro rfl; simp at ha
          refine (hc a ?_).symm
          rw [List.head?_append, ha]
          rfl
      · simp only [List.headD_cons, List.reverse_reverse]
        exact List.suffix_refl _
    · have hne : t ≠ [] := by rintro rfl; exact ht List.nodup_nil
      obtain ⟨h1, -, -, -⟩ := w15bK31a_mem_nbSet.1 hω
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := by
        have : 1 ≤ t.length := List.length_pos_iff.2 hne
        simp only [List.length_cons] at h1
        exact ⟨r - 1, by omega⟩
      have htm : t ∈ nbSet G x r' := by simpa using w15bK31a_tail_mem hω
      obtain ⟨j, hj, π, hπ, hπs, s, hs, hsuf⟩ := ih htm ht
      refine ⟨j, by omega, π, hπ, ?_, s, hs, hsuf.trans (List.suffix_cons u t)⟩
      simp only [List.tail_cons]
      exact hπs.trans (List.tail_suffix t)

/-! ### Threshold stopping -/

/-- `Σ_{j} 1{Σ_{i ≤ j} f(Y_i) < 1} f(Y_j)` along a newest-first list. -/
noncomputable def w15bK31a_thr (f : V → ℝ) : List V → ℝ
  | [] => 0
  | v :: l => (if pathSum f (v :: l) < 1 then f v else 0) + w15bK31a_thr f l

omit [Fintype V] [DecidableEq V] in
lemma w15bK31a_thr_nonneg (f : V → ℝ) (hf : ∀ v, 0 ≤ f v) :
    ∀ l : List V, 0 ≤ w15bK31a_thr f l
  | [] => by simp [w15bK31a_thr]
  | v :: l => by
    simp only [w15bK31a_thr]
    have := w15bK31a_thr_nonneg f hf l
    split_ifs <;> linarith [hf v]

omit [Fintype V] [DecidableEq V] in
/-- **Threshold stopping**: the charges before the first threshold crossing sum to at most
`min(1, total)`. -/
lemma w15bK31a_thr_le (f : V → ℝ) (hf : ∀ v, 0 ≤ f v) :
    ∀ l : List V, w15bK31a_thr f l ≤ min 1 (pathSum f l)
  | [] => by simp [w15bK31a_thr, pathSum]
  | v :: l => by
    have ih := w15bK31a_thr_le f hf l
    have hp : pathSum f (v :: l) = f v + pathSum f l := by simp [pathSum]
    simp only [w15bK31a_thr]
    split_ifs with h
    · rw [hp] at h ⊢
      rw [min_eq_right h.le]
      linarith [min_le_right 1 (pathSum f l)]
    · rw [hp, zero_add]
      have hpl : 0 ≤ pathSum f l := List.sum_nonneg (by simp; exact fun a _ => hf a)
      exact ih.trans (min_le_min le_rfl (by linarith [hf v]))

lemma w15bK31a_thr_prop {d : ℕ} (hd : 1 ≤ d) (x : V) (f : V → ℝ) (r : ℕ) :
    ∑ ω ∈ nbSet G x r, liveWt d ω * w15bK31a_thr f ω.tail +
      ∑ k ∈ range r, ∑ π ∈ nbSet G x k,
        liveWt d π * stepP d π * misS G d (π.headD x) * w15bK31a_thr f π =
    ∑ j ∈ range r, ∑ π ∈ nbSet G x j,
      liveWt d π * (if pathSum f π < 1 then f (π.headD x) else 0) := by
  induction r with
  | zero => simp [w15bK31a_nbSet_zero, w15bK31a_thr]
  | succ r ih =>
    have h := w15bK31a_prop (G := G) hd x r (w15bK31a_thr f)
    have hsplit : ∑ π ∈ nbSet G x r, liveWt d π * w15bK31a_thr f π =
        ∑ π ∈ nbSet G x r, liveWt d π * (if pathSum f π < 1 then f (π.headD x) else 0) +
          ∑ π ∈ nbSet G x r, liveWt d π * w15bK31a_thr f π.tail := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun π hπ => ?_
      obtain ⟨h1, -, -, -⟩ := w15bK31a_mem_nbSet.1 hπ
      match π, h1 with
      | v :: l, _ =>
        simp only [w15bK31a_thr, List.headD_cons, List.tail_cons]
        ring
    rw [Finset.sum_range_succ, Finset.sum_range_succ, h, hsplit]
    linarith

/-! ### The repeat part -/

lemma w15bK31a_repeat {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V) (r : ℕ) :
    ∑ ω ∈ (nbSet G x r).filter (fun ω => ¬ ω.Nodup ∧ pathSum (cycD G d) ω.tail < 1),
        liveWt d ω ≤
      2 * ∑ j ∈ range r, ∑ π ∈ nbSet G x j,
        liveWt d π * (if pathSum (cycD G d) π < 1 then cycD G d (π.headD x) else 0) := by
  set P : List V → ℝ := pathSum (cycD G d) with hP
  have hPnn : ∀ l : List V, 0 ≤ P l := fun l =>
    List.sum_nonneg (by simp; exact fun a _ => cycD_nonneg (G := G) d a)
  have hPsuf : ∀ {l₁ l₂ : List V}, l₁ <:+ l₂ → P l₁ ≤ P l₂ := by
    intro l₁ l₂ h
    obtain ⟨e, rfl⟩ := h
    have : P (e ++ l₁) = P e + P l₁ := by simp [hP, pathSum]
    linarith [hPnn e]
  -- the count of closing patterns `(j, π, s)` inside `ω`
  let F : List V → List V → List V := fun π s => π.headD x :: (s.reverse ++ π)
  let N : List V → ℝ := fun ω => ∑ j ∈ range r, ∑ π ∈ (nbSet G x j).filter (fun π => P π < 1),
    ∑ s ∈ OC G (π.headD x), (if F π s <:+ ω then (1 : ℝ) else 0)
  have hNnn : ∀ ω, 0 ≤ N ω := fun ω =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs <;> norm_num
  have hN1 : ∀ ω ∈ nbSet G x r, ¬ ω.Nodup → P ω.tail < 1 → 1 ≤ N ω := by
    intro ω hω hnd hW
    obtain ⟨j, hj, π, hπ, hπs, s, hs, hsuf⟩ := w15bK31a_first_repeat hω hnd
    have hπP : P π < 1 := lt_of_le_of_lt (hPsuf hπs) hW
    have hterm : (if F π s <:+ ω then (1 : ℝ) else 0) = 1 := if_pos hsuf
    calc (1 : ℝ) = (if F π s <:+ ω then (1 : ℝ) else 0) := hterm.symm
      _ ≤ ∑ s' ∈ OC G (π.headD x), (if F π s' <:+ ω then (1 : ℝ) else 0) :=
          Finset.single_le_sum (f := fun s' => (if F π s' <:+ ω then (1 : ℝ) else 0))
            (fun _ _ => by split_ifs <;> norm_num) hs
      _ ≤ ∑ π' ∈ (nbSet G x j).filter (fun π => P π < 1),
            ∑ s' ∈ OC G (π'.headD x), (if F π' s' <:+ ω then (1 : ℝ) else 0) :=
          Finset.single_le_sum (f := fun π' => ∑ s' ∈ OC G (π'.headD x),
              (if F π' s' <:+ ω then (1 : ℝ) else 0))
            (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
            (mem_filter.2 ⟨hπ, hπP⟩)
      _ ≤ N ω :=
          Finset.single_le_sum (f := fun j' => ∑ π' ∈ (nbSet G x j').filter (fun π => P π < 1),
              ∑ s' ∈ OC G (π'.headD x), (if F π' s' <:+ ω then (1 : ℝ) else 0))
            (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
              split_ifs <;> norm_num)
            (mem_range.2 hj)
  -- step a: the bad mass is at most `Σ_ω π(ω) N(ω)`
  have ha : ∑ ω ∈ (nbSet G x r).filter (fun ω => ¬ ω.Nodup ∧ P ω.tail < 1), liveWt d ω ≤
      ∑ ω ∈ nbSet G x r, liveWt d ω * N ω := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun ω hω => ?_
    split_ifs with h
    · have := hN1 ω hω h.1 h.2
      nlinarith [liveWt_nonneg d ω]
    · exact mul_nonneg (liveWt_nonneg d ω) (hNnn ω)
  -- step b: exchange the sums and apply the extension bound
  have hb : ∑ ω ∈ nbSet G x r, liveWt d ω * N ω =
      ∑ j ∈ range r, ∑ π ∈ (nbSet G x j).filter (fun π => P π < 1), ∑ s ∈ OC G (π.headD x),
        ∑ ω ∈ nbSet G x r, liveWt d ω * (if F π s <:+ ω then (1 : ℝ) else 0) := by
    simp only [N, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [Finset.sum_comm]
  have hc : ∀ j, ∀ π ∈ (nbSet G x j).filter (fun π => P π < 1),
      ∑ s ∈ OC G (π.headD x),
        ∑ ω ∈ nbSet G x r, liveWt d ω * (if F π s <:+ ω then (1 : ℝ) else 0) ≤
      liveWt d π * (2 * cycD G d (π.headD x)) := by
    intro j π hπ
    obtain ⟨h1, -, -, -⟩ := w15bK31a_mem_nbSet.1 (mem_filter.1 hπ).1
    have hne : π ≠ [] := by rintro rfl; simp at h1
    rw [cycD_eq, show (2 : ℝ) * (1 / 2 * ∑ s ∈ OC G (π.headD x), cw d s) =
      ∑ s ∈ OC G (π.headD x), cw d s by ring, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    refine (w15bK31a_ext_le hd hdeg x r (F π s)).trans ?_
    have := w15bK31a_liveWt_append_le hd hne (π.headD x :: s.reverse)
    simp only [List.cons_append, List.length_cons, List.length_reverse] at this
    simpa [F, cw] using this
  calc ∑ ω ∈ (nbSet G x r).filter (fun ω => ¬ ω.Nodup ∧ P ω.tail < 1), liveWt d ω
      ≤ ∑ j ∈ range r, ∑ π ∈ (nbSet G x j).filter (fun π => P π < 1), ∑ s ∈ OC G (π.headD x),
        ∑ ω ∈ nbSet G x r, liveWt d ω * (if F π s <:+ ω then (1 : ℝ) else 0) := ha.trans_eq hb
    _ ≤ ∑ j ∈ range r, ∑ π ∈ (nbSet G x j).filter (fun π => P π < 1),
          liveWt d π * (2 * cycD G d (π.headD x)) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun π hπ => hc j π hπ
    _ = 2 * ∑ j ∈ range r, ∑ π ∈ nbSet G x j,
          liveWt d π * (if P π < 1 then cycD G d (π.headD x) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun π _ => ?_
        split_ifs <;> ring

/-! ### (31a) -/

/-- **(31a)**: `b_r(x) ≤ 3 E min(1, W)` for every graph of maximum degree `≤ d + 1`. -/
theorem w15bK31a_main {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V) (r : ℕ) :
    failProb G d r x ≤ 3 * Wexp G d r x := by
  set A := ∑ k ∈ range r, ∑ ω ∈ nbSet G x k, liveWt d ω * stepP d ω * misS G d (ω.headD x)
    with hA
  set B := ∑ ω ∈ nbSet G x r, liveWt d ω * min 1 (pathSum (cycD G d) ω.tail) with hB
  have hW : Wexp G d r x = A + B := rfl
  have hcyc : ∀ v, 0 ≤ cycD G d v := fun v => cycD_nonneg (G := G) d v
  have hPnn : ∀ l : List V, 0 ≤ pathSum (cycD G d) l := fun l =>
    List.sum_nonneg (by simp; exact fun a _ => hcyc a)
  -- the threshold sum is at most `A + B`
  have hthr : ∑ j ∈ range r, ∑ π ∈ nbSet G x j,
      liveWt d π * (if pathSum (cycD G d) π < 1 then cycD G d (π.headD x) else 0) ≤ A + B := by
    rw [← w15bK31a_thr_prop hd x (cycD G d) r, add_comm A B]
    refine add_le_add ?_ ?_
    · refine Finset.sum_le_sum fun ω _ => ?_
      exact mul_le_mul_of_nonneg_left (w15bK31a_thr_le _ hcyc _) (liveWt_nonneg d ω)
    · refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun π _ => ?_
      have h0 : 0 ≤ liveWt d π * stepP d π * misS G d (π.headD x) :=
        mul_nonneg (mul_nonneg (liveWt_nonneg d π) (w15bK31a_stepP_nonneg d π))
          (w15bK31a_misS_nonneg hdeg _)
      have h1 : w15bK31a_thr (cycD G d) π ≤ 1 :=
        (w15bK31a_thr_le _ hcyc π).trans (min_le_left _ _)
      nlinarith
  have hrep := w15bK31a_repeat hd hdeg x r
  -- split the non-simple trajectories by `W ≥ 1` / `W < 1`
  have hsplit : ∑ ω ∈ (nbSet G x r).filter (fun ω => ¬ ω.Nodup), liveWt d ω ≤
      B + ∑ ω ∈ (nbSet G x r).filter
        (fun ω => ¬ ω.Nodup ∧ pathSum (cycD G d) ω.tail < 1), liveWt d ω := by
    rw [hB, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ω _ => ?_
    have hm0 : 0 ≤ liveWt d ω * min 1 (pathSum (cycD G d) ω.tail) :=
      mul_nonneg (liveWt_nonneg d ω) (le_min zero_le_one (hPnn _))
    by_cases hnd : ¬ ω.Nodup
    · rw [if_pos hnd]
      by_cases hlt : pathSum (cycD G d) ω.tail < 1
      · rw [if_pos ⟨hnd, hlt⟩]; linarith
      · rw [if_neg (fun h => hlt h.2), min_eq_left (not_lt.1 hlt)]; linarith
    · rw [if_neg hnd, if_neg (fun h => hnd h.1)]; linarith
  rw [w15bK31a_failProb_eq hd x r, hW]
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun π _ =>
    mul_nonneg (mul_nonneg (liveWt_nonneg d π) (w15bK31a_stepP_nonneg d π))
      (w15bK31a_misS_nonneg hdeg _)
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun ω _ =>
    mul_nonneg (liveWt_nonneg d ω) (le_min zero_le_one (hPnn _))
  linarith

end kill31a

/-- **KILL31A = (31), first half** (walks.md line 351: "We claim `b_r(x) ≤ C_d E min(1,W)`."),
with `C = 3`. Frozen type of the template `kill31a_node` (`WalksT2Sub.lean:102`). -/
theorem kill31a_proof {d : ℕ} (hd : 2 ≤ d) : Kill31AStmt d :=
  ⟨3, fun _ _ _ _ _ hdeg x r => w15bK31a_main (by omega) hdeg x r⟩

/-- **KILL31A** under the template name (`WalksT2Sub.lean:102`), for the prover contract of
report §8.1 ("same name and same type as the template"); never import together with
`WalksT2Sub`. -/
theorem kill31a_node {d : ℕ} (hd : 2 ≤ d) : Kill31AStmt d := kill31a_proof hd

end W15b
end Walks
end CritFPTAS
