import CritFPTAS.SCTransportStmts
import CritFPTAS.SCTransportN_res
import CritFPTAS.WalksPorts
import CritFPTAS.WalksPaths
import Mathlib.Data.List.TakeWhile

/-!
# SC-TRANSPORT-A node [WK5H] `wk_step5_horizon`: proof

`wk_step5_horizon_proof hd : WK5HStmt d`. The statement is verbatim the frozen node
`SCTransport.wk_step5_horizon` (`SCTransportNodes.lean:313`, skeleton sha256 `bc8fbc2d…`; textual
diff empty, `type_of% = WK5HStmt d` by `rfl`). No `may_assume`; no hypotheses remain. Imports only
the sorry-free `SCTransportStmts`, `SCTransportN_res` and the root modules `WalksPorts`,
`WalksPaths` (plus `Mathlib.Data.List.TakeWhile`). AI work, not human-reviewed; Lean-checked,
axioms `propext, Classical.choice, Quot.sound`.

Source: `reports/WK-theta.md` §3.1, Steps 2–4: "Let `𝒮` be the set of tree vertices of depth at most
`8r` that project into `A`. Every visit to `A` by time `8r` is a visit to `𝒮`. … `E_v[#visits to
𝒮₁] ≤ C₁` … `P_v(Z visits 𝒮₂) ≤ (d+1)² W_{i,r}`", and Markov's inequality on `𝒮₁`.

Constants: `C₁ = 2d²(2d+1)/(d-1)²` (the source's `C₁`) and `C₂ = d(2d-1)(2d+1)/(d-1)` (written
`(d + d²/(d-1))·d·((d+1)/d + 1)`; larger than the source's `(d+1)²`, which the existential statement
allows).

## Proof

1. **Port lists** (`avgL`): the padded walk for `T` steps is driven by a uniform port list
   `ω ∈ (Fin (d+1))^T`; `avgL d T F = (d+1)^{-T} Σ_ω F ω` is linear and monotone.
2. **Word chain** (`wstep`, `traj`): fix a slot labelling `σ` (`Walks.exists_slotLabel`), with
   `mvP x p = (σ.jmap (x,p)).1` and the reverse port `rvP x p = (σ.jmap (x,p)).2`. Reduced port
   words from the base `b = X_i` (newest first) are the tree vertices; a step appends a port and
   cancels an immediate reversal (a missing slot is its own reverse). Instead of the route map
   `ρ(σ)` of the source, the chain is based at `X_i` and started at `u₀ = []` (`v = X_i`) or
   `u₀ = [slot(X_i → v)]` (`v ∼ X_i`); its position is the padded walk from `v`.
3. **`m`-th visit law** (`mthVisit_avgL`): `Σ_{t ≤ T} mthVisit m t v = Pr(≥ m visits to A in
   [0,T])`, through `P₀ f(x) = (d+1)^{-1} Σ_p f(mvP x p)` (`holdP0_port`; `jmap_count` is
   `nb_jmap_count` of `SCTransportN_nbMat_walk.lean`, copied since that node file is not
   importable).
4. **Tree facts (a)–(c)** (`tree_step`, `green_bound`, `hit_ind_le`): off the target word `τ`, one
   port moves one step closer and `d` ports one step away (`tdist` via the common-suffix length
   `cs`), so `d^{-dist}` is harmonic and the expected number of visits to `τ` during `[0,T]` is
   `≤ d/(d-1) · d^{-dist(u,τ)}`; entering the subtree of `τ'` after time `0` passes through `τ'`.
5. **Witnesses** (`witA`, `witB`, `S1`): `witA` = first-failure words `q :: pw l` (`l` live of
   length `≤ 16r`, `q` a failing departure), total weight `≤ ((d+1)/d) b_{16r}(X_i)`
   (`witA_sum`, through `failSet_weight` and `Walks.sum_disp_len`); `witB` = backbone words
   `X_i → X_h` followed by a `retW` path `γ` (`retSet`, the filter of `Walks.retW`), weight
   `≤ Σ_h d^{-|h-i|} a_{h,16r}` (`witB_sum`); `𝒮₁` = backbone words plus at most one port,
   weight `≤ 2(2d+1)/(d-1)` (`S1_sum`).
6. **Classification** (`classify_dir`, `classify_finish`, `classify`): a reduced word of length
   `≤ 8r+1` from `X_i` ending in `A` is in `𝒮₁` or has an (a)/(b)-witness `ρ` with `ρ.tail` a
   time-prefix of it: non-live → its first failure (a); live with first return to `P` after the
   maximal backbone run → (b); live without return → append the step to an owner `X_g` of the end
   ((a) if `X_g = X_h`, (b) otherwise; the source's case (c)).
7. **Assembly**: pointwise `1{N_A ≥ m} ≤ m^{-1} #visits(𝒮₁) + Σ_{ρ} 1{subtree of ρ.tail hit}`,
   then `avgL`, the Green bound and the witness weights; `b_{16r}(X_i) ≤ W_{i,r}` and
   `Σ_h d^{-|h-i|} a_{h,16r} ≤ W_{i,r}` (`failProb_nonneg`).

The hypothesis `IsSimplePath G P` is not needed (the backbone run is simple because the walk word is).

Reused (exact names): `Walks.SlotLabel`, `Walks.exists_slotLabel`, `Walks.SlotLabel.jmap`,
`SlotLabel.jmap_edge`, `SlotLabel.jmap_jmap`, `Walks.allowedPort`, `Walks.freshNbrs`,
`Walks.disp`, `Walks.liveSet`, `Walks.mem_liveSet`, `Walks.IsLive`, `Walks.liveWt`,
`Walks.liveWt_cons_cons_cons`, `Walks.live_ne_nil`, `Walks.sum_disp_len`, `Walks.failProb_nonneg`,
`Walks.pfrom`, `Walks.mem_pfrom`, `Walks.wd`, `Walks.wd_nonneg`, `Walks.retW` (unfolded by `rfl`),
`Walks.IsPathNbr`, `SCTransport.holdP0_apply`; adapted verbatim: `nb_jmap_count`. Mathlib:
`List.suffix_cons_iff`, `List.IsSuffix.eq_of_length`, `List.suffix_iff_eq_drop`,
`List.takeWhile_append_dropWhile`, `List.mem_takeWhile_imp`, `List.head_dropWhile_not`,
`List.getElem?_drop`, `List.getElem?_take`, `List.getElem?_reverse`, `List.isChain_append`,
`List.nodup_append`, `List.IsChain.infix`, `List.Nodup.getElem_inj_iff`,
`Finset.card_sdiff_of_subset`, `Finset.card_image_of_injOn`, `Finset.sum_image_le_of_nonneg`,
`Finset.add_sum_erase`, `Finset.sum_comm'`, `Finset.single_le_sum`, `geom_sum_Ico_le_of_lt_one`,
`Fin.sum_univ_eq_sum_range`, `Fintype.sum_option`, `List.countP_mono_left`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCTransport
namespace WK5H

open Finset Walks

/-! ## 1. Uniform port lists -/

/-- `avgL d T F = (d+1)^{-T} Σ_{ω ∈ (Fin (d+1))^T} F ω` (uniform port list of length `T`). -/
noncomputable def avgL (d : ℕ) : ℕ → (List (Fin (d + 1)) → ℝ) → ℝ
  | 0, F => F []
  | T + 1, F => ((d : ℝ) + 1)⁻¹ * ∑ p : Fin (d + 1), avgL d T (fun ω => F (p :: ω))

lemma avgL_mono {d : ℕ} : ∀ (T : ℕ) {F F' : List (Fin (d + 1)) → ℝ}, (∀ ω, F ω ≤ F' ω) →
    avgL d T F ≤ avgL d T F'
  | 0, _, _, h => h []
  | T + 1, _, _, h => by
    simp only [avgL]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => avgL_mono T fun ω => h _)
      (by positivity)

/-- Monotonicity using only port lists of length `T`. -/
lemma avgL_mono_len {d : ℕ} : ∀ (T : ℕ) {F F' : List (Fin (d + 1)) → ℝ},
    (∀ ω, ω.length = T → F ω ≤ F' ω) → avgL d T F ≤ avgL d T F'
  | 0, _, _, h => h [] rfl
  | T + 1, _, _, h => by
    simp only [avgL]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ =>
      avgL_mono_len T fun ω hω => h _ (by simp [hω])) (by positivity)

lemma avgL_add {d : ℕ} : ∀ (T : ℕ) (F F' : List (Fin (d + 1)) → ℝ),
    avgL d T (fun ω => F ω + F' ω) = avgL d T F + avgL d T F'
  | 0, _, _ => rfl
  | T + 1, F, F' => by
    simp only [avgL]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun p _ => avgL_add T _ _

lemma avgL_smul {d : ℕ} : ∀ (T : ℕ) (c : ℝ) (F : List (Fin (d + 1)) → ℝ),
    avgL d T (fun ω => c * F ω) = c * avgL d T F
  | 0, _, _ => rfl
  | T + 1, c, F => by
    simp only [avgL]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [avgL_smul T c]
    ring

lemma avgL_const {d : ℕ} : ∀ (T : ℕ) (c : ℝ), avgL d T (fun _ => c) = c
  | 0, _ => rfl
  | T + 1, c => by
    simp only [avgL, avgL_const T c, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    field_simp

lemma avgL_sum {d : ℕ} {ι : Type*} (T : ℕ) (s : Finset ι) (F : ι → List (Fin (d + 1)) → ℝ) :
    avgL d T (fun ω => ∑ j ∈ s, F j ω) = ∑ j ∈ s, avgL d T (F j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using avgL_const (d := d) T 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [avgL_add, ih]

lemma avgL_nonneg {d : ℕ} (T : ℕ) {F : List (Fin (d + 1)) → ℝ} (h : ∀ ω, 0 ≤ F ω) :
    0 ≤ avgL d T F := by
  have := avgL_mono T (F := fun _ => (0 : ℝ)) (F' := F) h
  rwa [avgL_const] at this

/-! ## 2. Ports, words and the word chain -/

section chain

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
  (σ : SlotLabel G d)

/-- The vertex reached through port `p` of `x` (bounce at a missing port). -/
noncomputable def mvP (x : V) (p : Fin (d + 1)) : V := (σ.jmap (x, p)).1

/-- The port of `mvP x p` leading back (the reverse port). -/
noncomputable def rvP (x : V) (p : Fin (d + 1)) : Fin (d + 1) := (σ.jmap (x, p)).2

lemma jmap_eq_mv_rv (x : V) (p : Fin (d + 1)) : σ.jmap (x, p) = (mvP σ x p, rvP σ x p) := rfl

lemma mvP_mvP (x : V) (p : Fin (d + 1)) : mvP σ (mvP σ x p) (rvP σ x p) = x := by
  show (σ.jmap (σ.jmap (x, p))).1 = x
  rw [σ.jmap_jmap]

lemma rvP_rvP (x : V) (p : Fin (d + 1)) : rvP σ (mvP σ x p) (rvP σ x p) = p := by
  show (σ.jmap (σ.jmap (x, p))).2 = p
  rw [σ.jmap_jmap]

lemma mvP_slot {x u : V} (h : G.Adj x u) : mvP σ x (σ.slot x u) = u := by
  unfold mvP; rw [σ.jmap_edge h]

lemma rvP_slot {x u : V} (h : G.Adj x u) : rvP σ x (σ.slot x u) = σ.slot u x := by
  unfold rvP; rw [σ.jmap_edge h]

lemma mvP_of_not_real {x : V} {p : Fin (d + 1)} (h : ¬ ∃ u, G.Adj x u ∧ σ.slot x u = p) :
    mvP σ x p = x := by
  unfold mvP SlotLabel.jmap
  rw [dif_neg h]

lemma real_of_mvP_ne {x : V} {p : Fin (d + 1)} (h : mvP σ x p ≠ x) :
    ∃ u, G.Adj x u ∧ σ.slot x u = p := by
  by_contra hn
  exact h (mvP_of_not_real σ hn)

variable (b : V)

/-- Position of a (newest-first) port word from the base `b`. -/
noncomputable def wpos : List (Fin (d + 1)) → V
  | [] => b
  | q :: w => mvP σ (wpos w) q

/-- One step of the word chain: append a port, cancelling an immediate reversal. -/
noncomputable def wstep : List (Fin (d + 1)) → Fin (d + 1) → List (Fin (d + 1))
  | [], p => [p]
  | q :: w, p => if p = rvP σ (wpos σ b w) q then w else p :: q :: w

lemma wpos_wstep (w : List (Fin (d + 1))) (p : Fin (d + 1)) :
    wpos σ b (wstep σ b w p) = mvP σ (wpos σ b w) p := by
  match w with
  | [] => rfl
  | q :: w =>
    simp only [wstep]
    split_ifs with h
    · rw [h]; simp only [wpos]; rw [mvP_mvP]
    · rfl

lemma wstep_cases (w : List (Fin (d + 1))) (p : Fin (d + 1)) :
    wstep σ b w p = p :: w ∨ wstep σ b w p = w.tail := by
  match w with
  | [] => left; rfl
  | q :: w =>
    simp only [wstep]
    split_ifs
    · right; rfl
    · left; rfl

lemma length_wstep_le (w : List (Fin (d + 1))) (p : Fin (d + 1)) :
    (wstep σ b w p).length ≤ w.length + 1 := by
  rcases wstep_cases σ b w p with h | h <;> rw [h]
  · simp
  · simp; omega

/-- The trajectory of the word chain from `u` driven by the port list `ω`. -/
noncomputable def traj : List (Fin (d + 1)) → List (Fin (d + 1)) → List (List (Fin (d + 1)))
  | u, [] => [u]
  | u, p :: ω => u :: traj (wstep σ b u p) ω

/-- Reduced words: no immediate reversal. -/
def Red : List (Fin (d + 1)) → Prop
  | q :: q' :: w => q ≠ rvP σ (wpos σ b w) q' ∧ Red (q' :: w)
  | _ => True

lemma red_tail {q : Fin (d + 1)} {w : List (Fin (d + 1))} (h : Red σ b (q :: w)) : Red σ b w := by
  match w, h with
  | [], _ => trivial
  | _ :: _, h => exact h.2

lemma red_suffix {w w' : List (Fin (d + 1))} (hs : w <:+ w') (h : Red σ b w') : Red σ b w := by
  induction w' with
  | nil => rw [List.suffix_nil.1 hs]; exact h
  | cons a w' ih =>
    rcases List.suffix_cons_iff.1 hs with he | hs'
    · rw [he]; exact h
    · exact ih hs' (red_tail σ b h)

lemma red_wstep {w : List (Fin (d + 1))} (h : Red σ b w) (p : Fin (d + 1)) :
    Red σ b (wstep σ b w p) := by
  match w, h with
  | [], _ => trivial
  | q :: w, h =>
    simp only [wstep]
    split_ifs with hp
    · exact red_tail σ b h
    · exact ⟨hp, h⟩

lemma traj_red : ∀ (ω : List (Fin (d + 1))) {u : List (Fin (d + 1))}, Red σ b u →
    ∀ w ∈ traj σ b u ω, Red σ b w
  | [], u, hu, w, hw => by simp only [traj, List.mem_singleton] at hw; rw [hw]; exact hu
  | p :: ω, u, hu, w, hw => by
    simp only [traj, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact hu
    · exact traj_red ω (red_wstep σ b hu p) w hw

lemma traj_length : ∀ (ω : List (Fin (d + 1))) (u : List (Fin (d + 1))),
    ∀ w ∈ traj σ b u ω, w.length ≤ u.length + ω.length
  | [], u, w, hw => by simp only [traj, List.mem_singleton] at hw; rw [hw]; simp
  | p :: ω, u, w, hw => by
    simp only [traj, List.mem_cons] at hw
    rcases hw with rfl | hw
    · simp
    · have := traj_length ω _ w hw
      have h2 := length_wstep_le σ b u p
      simp only [List.length_cons]; omega

end chain

/-! ## 3. The padded walk as the position of the word chain -/

section visits

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
  (σ : SlotLabel G d) (b : V)

/-- One step of the bounce-completed walk is `P₀` (adapted verbatim from the node file
`SCTransportN_nbMat_walk.lean`, lemma `nb_jmap_count`, which is not importable here). -/
lemma jmap_count (v w : V) :
    (1 / ((d : ℝ) + 1)) * ∑ p : Fin (d + 1), (if mvP σ v p = w then (1 : ℝ) else 0) =
      SCGen.holdP0 G d v w := by
  unfold mvP
  rw [holdP0_apply]
  by_cases hvw : v = w
  · subst hvw
    set R : Finset (Fin (d + 1)) := (G.neighborFinset v).image (σ.slot v) with hR
    have hcard : R.card = G.degree v := by
      rw [hR, Finset.card_image_of_injOn, SimpleGraph.card_neighborFinset_eq_degree]
      intro u hu u' hu' h
      exact σ.inj ((G.mem_neighborFinset v u).1 hu) ((G.mem_neighborFinset v u').1 hu') h
    have hiff : ∀ p : Fin (d + 1), (σ.jmap (v, p)).1 = v ↔ p ∉ R := by
      intro p
      constructor
      · intro h hp
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hp
        have hadj := (G.mem_neighborFinset v u).1 hu
        rw [σ.jmap_edge hadj] at h
        exact G.ne_of_adj hadj h.symm
      · intro hp
        have hn : ¬ ∃ u, G.Adj (v, p).1 u ∧ σ.slot (v, p).1 u = (v, p).2 := by
          rintro ⟨u, hu, hs⟩
          exact hp (Finset.mem_image.2 ⟨u, (G.mem_neighborFinset v u).2 hu, hs⟩)
        have hj : σ.jmap (v, p) = (v, p) := dif_neg hn
        rw [hj]
    simp_rw [hiff]
    rw [if_pos trivial, if_neg (G.irrefl), add_zero]
    have h1 : ∑ p : Fin (d + 1), (if p ∈ R then (1 : ℝ) else 0) = R.card := by
      rw [Finset.sum_boole]
      congr 2
      ext p; simp
    have h2 : ∑ p : Fin (d + 1),
        ((if p ∈ R then (1 : ℝ) else 0) + (if p ∉ R then 1 else 0)) = (d : ℝ) + 1 := by
      have : ∀ p : Fin (d + 1),
          ((if p ∈ R then (1 : ℝ) else 0) + (if p ∉ R then 1 else 0)) = 1 := by
        intro p; by_cases h : p ∈ R <;> simp [h]
      simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
      push_cast; ring
    rw [Finset.sum_add_distrib, h1] at h2
    have hsum : ∑ p : Fin (d + 1), (if p ∉ R then (1 : ℝ) else 0) = (d : ℝ) + 1 - R.card :=
      by linarith
    rw [hsum, hcard]
    unfold SCGen.degDefect
    have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  · rw [if_neg hvw, zero_add]
    have hiff : ∀ p : Fin (d + 1),
        (σ.jmap (v, p)).1 = w ↔ (G.Adj v w ∧ σ.slot v w = p) := by
      intro p
      by_cases h : ∃ u, G.Adj v u ∧ σ.slot v u = p
      · obtain ⟨u, hu, rfl⟩ := h
        rw [σ.jmap_edge hu]
        constructor
        · rintro rfl; exact ⟨hu, rfl⟩
        · rintro ⟨hw, hs⟩; exact σ.inj hu hw hs.symm
      · have hj : σ.jmap (v, p) = (v, p) := dif_neg h
        rw [hj]
        constructor
        · intro h'; exact absurd h' hvw
        · rintro ⟨hw, hs⟩; exact absurd ⟨w, hw, hs⟩ h
    simp_rw [hiff]
    by_cases hadj : G.Adj v w
    · rw [if_pos hadj]
      simp only [hadj, true_and]
      rw [Finset.sum_ite_eq]
      simp
    · rw [if_neg hadj]
      simp [hadj]

/-- `P₀ f (x) = (d+1)^{-1} Σ_p f(mvP x p)`. -/
lemma holdP0_port (x : V) (f : V → ℝ) :
    ∑ y, SCGen.holdP0 G d x y * f y = ((d : ℝ) + 1)⁻¹ * ∑ p, f (mvP σ x p) := by
  simp_rw [← jmap_count σ x]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single (mvP σ x p)]
  · simp
  · intro y _ hy; rw [if_neg (Ne.symm hy)]; ring
  · simp

lemma mthVisit_succ (S : Finset V) (m t : ℕ) (v : V) : mthVisit G d S m (t + 1) v =
    if v ∈ S then (if 2 ≤ m then ∑ y, SCGen.holdP0 G d v y * mthVisit G d S (m - 1) t y else 0)
    else ∑ y, SCGen.holdP0 G d v y * mthVisit G d S m t y := by
  rw [mthVisit]

lemma mthVisit_zero (S : Finset V) (m : ℕ) (v : V) :
    mthVisit G d S m 0 v = if v ∈ S ∧ m = 1 then 1 else 0 := by
  rw [mthVisit]

/-- Number of visits to `A` along the trajectory. -/
noncomputable def nVis (A : Finset V) (l : List (List (Fin (d + 1)))) : ℕ :=
  l.countP (fun w => decide (wpos σ b w ∈ A))

/-- **The `m`-th visit law through the word chain**: `Σ_{t ≤ T} mthVisit m t (pos u)` is the
probability that the padded walk makes at least `m` visits to `A` during `[0, T]`. -/
lemma mthVisit_avgL (A : Finset V) : ∀ (T : ℕ) (u : List (Fin (d + 1))) (m : ℕ), 1 ≤ m →
    ∑ t ∈ range (T + 1), mthVisit G d A m t (wpos σ b u) =
      avgL d T (fun ω => if m ≤ nVis σ b A (traj σ b u ω) then 1 else 0)
  | 0, u, m, hm => by
    rw [zero_add, Finset.sum_range_one, mthVisit_zero]
    simp only [avgL, traj, nVis, List.countP_singleton]
    by_cases hx : wpos σ b u ∈ A
    · simp only [hx, true_and, decide_true, if_true]
      by_cases h1 : m = 1
      · rw [if_pos h1, if_pos (by omega)]
      · rw [if_neg h1, if_neg (by omega)]
    · simp only [hx, false_and, if_false, decide_false, Bool.false_eq_true]
      rw [if_neg (by omega)]
  | T + 1, u, m, hm => by
    rw [Finset.sum_range_succ', mthVisit_zero]
    simp only [mthVisit_succ]
    simp only [avgL, traj, nVis]
    by_cases hx : wpos σ b u ∈ A
    · have hc : ∀ ω p, List.countP (fun w => decide (wpos σ b w ∈ A))
          (u :: traj σ b (wstep σ b u p) ω) =
          List.countP (fun w => decide (wpos σ b w ∈ A)) (traj σ b (wstep σ b u p) ω) + 1 :=
        fun ω p => List.countP_cons_of_pos (by simpa using hx)
      simp only [hc, hx, if_true, true_and]
      by_cases hm2 : 2 ≤ m
      · simp only [hm2, if_true, show m ≠ 1 by omega, if_false, add_zero]
        rw [Finset.sum_comm' (t' := univ) (s' := fun _ => range (T + 1))
          (by intro t y; simp)]
        simp_rw [← Finset.mul_sum]
        rw [holdP0_port σ (wpos σ b u)
          (fun y => ∑ t ∈ range (T + 1), mthVisit G d A (m - 1) t y)]
        congr 1
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← wpos_wstep σ b u p, mthVisit_avgL A T (wstep σ b u p) (m - 1) (by omega)]
        congr 1
        funext ω
        unfold nVis
        by_cases hh : m - 1 ≤ List.countP (fun w => decide (wpos σ b w ∈ A))
            (traj σ b (wstep σ b u p) ω)
        · rw [if_pos hh, if_pos (by omega)]
        · rw [if_neg hh, if_neg (by omega)]
      · have hm1 : m = 1 := by omega
        subst hm1
        have hR : ∀ p : Fin (d + 1), avgL d T (fun ω => if 1 ≤
            List.countP (fun w => decide (wpos σ b w ∈ A)) (traj σ b (wstep σ b u p) ω) + 1
            then (1 : ℝ) else 0) = 1 := by
          intro p
          have e : (fun ω => if 1 ≤ List.countP (fun w => decide (wpos σ b w ∈ A))
              (traj σ b (wstep σ b u p) ω) + 1 then (1 : ℝ) else 0) = fun _ => 1 := by
            funext ω; rw [if_pos (by omega)]
          rw [e, avgL_const]
        simp only [hR, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [Finset.sum_eq_zero (fun t _ => if_neg (by omega)), if_pos trivial]
        push_cast
        field_simp
        ring
    · have hc : ∀ ω p, List.countP (fun w => decide (wpos σ b w ∈ A))
          (u :: traj σ b (wstep σ b u p) ω) =
          List.countP (fun w => decide (wpos σ b w ∈ A)) (traj σ b (wstep σ b u p) ω) :=
        fun ω p => List.countP_cons_of_neg (by simpa using hx)
      simp only [hc, hx, if_false, false_and, add_zero]
      rw [Finset.sum_comm' (t' := univ) (s' := fun _ => range (T + 1)) (by intro t y; simp)]
      simp_rw [← Finset.mul_sum]
      rw [holdP0_port σ (wpos σ b u) (fun y => ∑ t ∈ range (T + 1), mthVisit G d A m t y)]
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← wpos_wstep σ b u p, mthVisit_avgL A T (wstep σ b u p) m hm]
      rfl

end visits

/-! ## 4. The tree of reduced words: distance, harmonic potential, Green bound -/

section treeDist

variable {α : Type*} [DecidableEq α]

/-- Length of the longest common suffix of `w` with `τ` (newest-first words; the depth of the last
common ancestor in the tree). -/
def cs (τ : List α) : List α → ℕ
  | [] => 0
  | p :: w => if p :: w <:+ τ then w.length + 1 else cs τ w

lemma cs_le_length (τ : List α) : ∀ w : List α, cs τ w ≤ w.length
  | [] => le_rfl
  | p :: w => by
    simp only [cs]
    split_ifs
    · simp
    · have := cs_le_length τ w; simp; omega

lemma cs_le_length' (τ : List α) : ∀ w : List α, cs τ w ≤ τ.length
  | [] => Nat.zero_le _
  | p :: w => by
    simp only [cs]
    split_ifs with h
    · have := h.length_le; simpa using this
    · exact cs_le_length' τ w

lemma cs_of_suffix {τ : List α} : ∀ {w : List α}, w <:+ τ → cs τ w = w.length
  | [], _ => rfl
  | p :: w, h => by simp only [cs, if_pos h, List.length_cons]

lemma cs_cons_of_not {τ w : List α} {p : α} (h : ¬ (p :: w) <:+ τ) : cs τ (p :: w) = cs τ w := by
  simp only [cs, if_neg h]

lemma cs_lt_of_not_suffix {τ : List α} : ∀ {w : List α}, ¬ w <:+ τ → cs τ w < w.length
  | [], h => absurd (List.nil_suffix : ([] : List α) <:+ τ) h
  | p :: w, h => by
    rw [cs_cons_of_not h]
    have := cs_le_length τ w
    simp; omega

/-- Tree distance between the words `w` and `τ`. -/
def tdist (τ w : List α) : ℕ := w.length + τ.length - 2 * cs τ w

lemma tdist_self (τ : List α) : tdist τ τ = 0 := by
  unfold tdist; rw [cs_of_suffix (List.suffix_refl τ)]; omega

lemma tdist_pos {τ w : List α} (h : w ≠ τ) : 1 ≤ tdist τ w := by
  unfold tdist
  have h1 := cs_le_length τ w
  have h2 := cs_le_length' τ w
  by_contra hc
  have he : cs τ w = w.length ∧ cs τ w = τ.length := by omega
  by_cases hs : w <:+ τ
  · exact h (hs.eq_of_length (by omega))
  · have := cs_lt_of_not_suffix hs; omega

lemma tdist_ge (τ w : List α) : τ.length - w.length ≤ tdist τ w := by
  unfold tdist
  have h1 := cs_le_length τ w
  omega

lemma suffix_cons_of_suffix_ne {u τ : List α} (hs : u <:+ τ) (hne : u ≠ τ) :
    ∃ c, (c :: u) <:+ τ := by
  obtain ⟨pre, hpre⟩ := hs
  rcases List.eq_nil_or_concat pre with h | ⟨pre', c, h⟩
  · subst h; simp at hpre; exact absurd hpre hne
  · subst h
    exact ⟨c, pre', by simpa using hpre⟩

lemma suffix_cons_eq {u τ : List α} {c p : α} (hc : (c :: u) <:+ τ) (hp : (p :: u) <:+ τ) :
    p = c := by
  rw [List.suffix_iff_eq_drop] at hc hp
  have : (p :: u) = (c :: u) := by
    rw [hp, hc]; simp
  simpa using this

end treeDist

section green

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
  (σ : SlotLabel G d) (b : V)

/-- **The tree step.** Off the target `τ`, exactly one port moves one step closer to `τ` and all
the others move one step away. -/
lemma tree_step {τ : List (Fin (d + 1))} (hτ : Red σ b τ) {u : List (Fin (d + 1))} (hne : u ≠ τ) :
    ∃ p₀, tdist τ (wstep σ b u p₀) + 1 = tdist τ u ∧
      ∀ p, p ≠ p₀ → tdist τ (wstep σ b u p) = tdist τ u + 1 := by
  by_cases hs : u <:+ τ
  · obtain ⟨c, hc⟩ := suffix_cons_of_suffix_ne hs hne
    have hlen := hc.length_le
    simp only [List.length_cons] at hlen
    have hcu : wstep σ b u c = c :: u := by
      match u, hc with
      | [], _ => rfl
      | q :: u', hc =>
        have hr : Red σ b (c :: q :: u') := red_suffix σ b hc hτ
        simp only [wstep, if_neg hr.1]
    refine ⟨c, ?_, fun p hp => ?_⟩
    · rw [hcu]
      unfold tdist
      rw [cs_of_suffix hc, cs_of_suffix hs]
      simp only [List.length_cons]
      omega
    · rcases wstep_cases σ b u p with h | h
      · rw [h]
        have hn : ¬ (p :: u) <:+ τ := fun h' => hp (suffix_cons_eq hc h')
        unfold tdist
        rw [cs_cons_of_not hn, cs_of_suffix hs]
        simp only [List.length_cons]
        omega
      · have hu0 : u ≠ [] := by
          rintro rfl
          simp [wstep] at h
        rw [h]
        unfold tdist
        rw [cs_of_suffix ((List.tail_suffix u).trans hs), cs_of_suffix hs]
        have : 1 ≤ u.length := List.length_pos_iff.2 hu0
        simp only [List.length_tail]
        omega
  · match u, hs with
    | [], hs => exact absurd (List.nil_suffix : ([] : List (Fin (d + 1))) <:+ τ) hs
    | q :: u', hs =>
      refine ⟨rvP σ (wpos σ b u') q, ?_, fun p hp => ?_⟩
      · have he : wstep σ b (q :: u') (rvP σ (wpos σ b u') q) = u' := by
          simp only [wstep, if_true]
        rw [he]
        unfold tdist
        rw [cs_cons_of_not hs]
        have h1 := cs_le_length τ u'
        have h2 := cs_le_length' τ u'
        simp only [List.length_cons]
        omega
      · have he : wstep σ b (q :: u') p = p :: q :: u' := by
          simp only [wstep, if_neg hp]
        rw [he]
        have hn : ¬ (p :: q :: u') <:+ τ := fun h' => hs ((List.suffix_cons p _).trans h')
        unfold tdist
        rw [cs_cons_of_not hn, cs_cons_of_not hs]
        have h1 := cs_le_length τ u'
        have h2 := cs_le_length' τ u'
        simp only [List.length_cons]
        omega

lemma wstep_ne_self (u : List (Fin (d + 1))) (p : Fin (d + 1)) : wstep σ b u p ≠ u := by
  intro h
  rcases wstep_cases σ b u p with h' | h'
  · rw [h'] at h
    have := congrArg List.length h
    simp at this
  · match u, h, h' with
    | [], h, _ => simp [wstep] at h
    | q :: u', h, h' =>
      rw [h'] at h
      have := congrArg List.length h
      simp at this

lemma traj_count_cons (τ u : List (Fin (d + 1))) (p : Fin (d + 1)) (ω : List (Fin (d + 1))) :
    ((traj σ b u (p :: ω)).count τ : ℝ) =
      ((traj σ b (wstep σ b u p) ω).count τ : ℝ) + (if u = τ then 1 else 0) := by
  simp only [traj, List.count_cons]
  push_cast
  congr 1
  by_cases h : u = τ <;> simp [h]

/-- **Green bound on the tree**: the expected number of visits to the word `τ` during `[0, T]` from
the reduced word `u` is at most `d/(d-1) · d^{-dist(u,τ)}` (gambler's ruin, `d^{-dist}` harmonic). -/
lemma green_bound (hd : 2 ≤ d) (τ : List (Fin (d + 1))) : ∀ (T : ℕ) (u : List (Fin (d + 1))),
    Red σ b u → avgL d T (fun ω => ((traj σ b u ω).count τ : ℝ)) ≤
      (d / ((d : ℝ) - 1)) * ((1 / (d : ℝ)) ^ tdist τ u) := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hc1 : (1 : ℝ) ≤ d / ((d : ℝ) - 1) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have hc0 : (0 : ℝ) ≤ d / ((d : ℝ) - 1) := by linarith
  by_cases hτ : Red σ b τ
  swap
  · intro T u hu
    have h0 : ∀ ω, ((traj σ b u ω).count τ : ℝ) = 0 := by
      intro ω
      have : (traj σ b u ω).count τ = 0 := by
        rw [List.count_eq_zero]
        intro hm
        exact hτ (traj_red σ b ω hu τ hm)
      rw [this]; simp
    rw [show (fun ω => ((traj σ b u ω).count τ : ℝ)) = fun _ => 0 from funext h0, avgL_const]
    positivity
  intro T
  induction T with
  | zero =>
    intro u _
    simp only [avgL, traj, List.count_singleton]
    by_cases h : u = τ
    · subst h
      simp only [beq_self_eq_true, if_true, tdist_self, pow_zero, mul_one]
      push_cast; exact hc1
    · have : (u == τ) = false := by simpa using h
      simp only [this]
      push_cast
      positivity
  | succ T ih =>
    intro u hu
    simp only [avgL]
    simp_rw [traj_count_cons σ b τ u, avgL_add, avgL_const]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hsum : ∑ p : Fin (d + 1), avgL d T (fun ω => ((traj σ b (wstep σ b u p) ω).count τ : ℝ))
        ≤ (d / ((d : ℝ) - 1)) * ∑ p : Fin (d + 1), (1 / (d : ℝ)) ^ tdist τ (wstep σ b u p) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun p _ => ih _ (red_wstep σ b hu p)
    have hdp : (0 : ℝ) < (d : ℝ) + 1 := by linarith
    have hdm : (d : ℝ) - 1 ≠ 0 := by linarith
    by_cases h : u = τ
    · subst h
      have hφ : ∀ p, (1 / (d : ℝ)) ^ tdist u (wstep σ b u p) ≤ 1 / d := by
        intro p
        have := tdist_pos (wstep_ne_self σ b u p)
        calc (1 / (d : ℝ)) ^ tdist u (wstep σ b u p) ≤ (1 / (d : ℝ)) ^ 1 :=
              pow_le_pow_of_le_one (by positivity) (by rw [div_le_one hd0]; linarith) this
          _ = 1 / d := pow_one _
      have hS : ∑ p : Fin (d + 1), (1 / (d : ℝ)) ^ tdist u (wstep σ b u p) ≤
          ((d : ℝ) + 1) * (1 / d) := by
        have := Finset.sum_le_sum (s := (univ : Finset (Fin (d + 1)))) fun p _ => hφ p
        simpa using this
      rw [if_pos rfl, tdist_self, pow_zero, mul_one (d / ((d : ℝ) - 1))]
      have h3 := mul_le_mul_of_nonneg_left hS hc0
      calc ((d : ℝ) + 1)⁻¹ * (∑ p : Fin (d + 1),
            avgL d T (fun ω => ((traj σ b (wstep σ b u p) ω).count u : ℝ)) + (↑(d + 1) : ℝ) * 1)
          ≤ ((d : ℝ) + 1)⁻¹ * ((d / ((d : ℝ) - 1)) * (((d : ℝ) + 1) * (1 / d)) +
              (↑(d + 1) : ℝ) * 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith
        _ = d / ((d : ℝ) - 1) := by
            push_cast
            field_simp
            ring
    · obtain ⟨p₀, h1, h2⟩ := tree_step σ b hτ h
      set D := tdist τ (wstep σ b u p₀) with hD
      have hS : ∑ p : Fin (d + 1), (1 / (d : ℝ)) ^ tdist τ (wstep σ b u p) =
          (1 / (d : ℝ)) ^ D + (d : ℝ) * (1 / (d : ℝ)) ^ (D + 2) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p₀)]
        congr 1
        rw [Finset.sum_congr rfl (g := fun _ => (1 / (d : ℝ)) ^ (D + 2)) (fun p hp => by
          rw [h2 p (Finset.ne_of_mem_erase hp), ← h1])]
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        simp
      rw [if_neg h, mul_zero, add_zero, ← h1]
      rw [hS] at hsum
      calc ((d : ℝ) + 1)⁻¹ * ∑ p : Fin (d + 1),
            avgL d T (fun ω => ((traj σ b (wstep σ b u p) ω).count τ : ℝ))
          ≤ ((d : ℝ) + 1)⁻¹ * ((d / ((d : ℝ) - 1)) * ((1 / (d : ℝ)) ^ D +
              (d : ℝ) * (1 / (d : ℝ)) ^ (D + 2))) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = d / ((d : ℝ) - 1) * (1 / (d : ℝ)) ^ (D + 1) := by
            rw [pow_add, pow_add]
            field_simp

/-- Entering the subtree of `τ'` after time `0` passes through `τ'`. -/
lemma hit_subtree (τ' : List (Fin (d + 1))) : ∀ (ω u : List (Fin (d + 1))),
    (∃ w ∈ traj σ b u ω, τ' <:+ w) → τ' <:+ u ∨ τ' ∈ traj σ b u ω
  | [], u, ⟨w, hw, hs⟩ => by
    simp only [traj, List.mem_singleton] at hw; subst hw; left; exact hs
  | p :: ω, u, ⟨w, hw, hs⟩ => by
    simp only [traj, List.mem_cons] at hw ⊢
    rcases hw with rfl | hw
    · left; exact hs
    · rcases hit_subtree τ' ω (wstep σ b u p) ⟨w, hw, hs⟩ with h | h
      · by_cases hu : τ' <:+ u
        · left; exact hu
        · right; right
          rcases wstep_cases σ b u p with he | he
          · rw [he] at h
            rcases List.suffix_cons_iff.1 h with h' | h'
            · rw [h', ← he]
              cases ω <;> simp [traj]
            · exact absurd h' hu
          · rw [he] at h
            exact absurd (h.trans (List.tail_suffix u)) hu
      · right; right; exact h

lemma hit_ind_le (τ' : List (Fin (d + 1))) (ω u : List (Fin (d + 1))) :
    (if ∃ w ∈ traj σ b u ω, τ' <:+ w then (1 : ℝ) else 0) ≤
      (if τ' <:+ u then 1 else 0) + ((traj σ b u ω).count τ' : ℝ) := by
  have hc0 : (0 : ℝ) ≤ ((traj σ b u ω).count τ' : ℝ) := Nat.cast_nonneg _
  split_ifs with h1 h2
  · linarith
  · rcases hit_subtree σ b τ' ω u h1 with h | h
    · exact absurd h h2
    · have : 1 ≤ (traj σ b u ω).count τ' := List.count_pos_iff.2 h
      have : (1 : ℝ) ≤ ((traj σ b u ω).count τ' : ℝ) := by exact_mod_cast this
      linarith
  · linarith
  · linarith

end green

/-! ## 5. Words and simple paths; first-failure words and `b_r` -/

section words

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
  (σ : SlotLabel G d) (b : V)

/-- The vertex list of a word, newest first, ending at the base `b`. -/
noncomputable def vlist : List (Fin (d + 1)) → List V
  | [] => [b]
  | q :: w => mvP σ (wpos σ b w) q :: vlist w

lemma vlist_length : ∀ w : List (Fin (d + 1)), (vlist σ b w).length = w.length + 1
  | [] => rfl
  | q :: w => by simp only [vlist, List.length_cons, vlist_length w]

lemma vlist_eq_cons : ∀ w : List (Fin (d + 1)), ∃ t, vlist σ b w = wpos σ b w :: t
  | [] => ⟨[], rfl⟩
  | _ :: w => ⟨vlist σ b w, rfl⟩

lemma vlist_getLast : ∀ w : List (Fin (d + 1)), (vlist σ b w).getLast? = some b
  | [] => rfl
  | q :: w => by
    obtain ⟨t, ht⟩ := vlist_eq_cons σ b w
    simp only [vlist]
    rw [ht, List.getLast?_cons_cons, ← ht, vlist_getLast w]

lemma vlist_suffix {w w' : List (Fin (d + 1))} (h : w <:+ w') : vlist σ b w <:+ vlist σ b w' := by
  induction w' with
  | nil => rw [List.suffix_nil.1 h]
  | cons a w' ih =>
    rcases List.suffix_cons_iff.1 h with he | hs
    · rw [he]
    · exact (ih hs).trans (List.suffix_cons _ _)

/-- A word is live when its vertex list has no repetition (no missing slot, no repeated vertex). -/
def Live (w : List (Fin (d + 1))) : Prop := (vlist σ b w).Nodup

lemma live_suffix {w w' : List (Fin (d + 1))} (h : w <:+ w') (hl : Live σ b w') : Live σ b w :=
  List.Nodup.sublist (vlist_suffix σ b h).sublist hl

lemma live_real {q : Fin (d + 1)} {w : List (Fin (d + 1))} (h : Live σ b (q :: w)) :
    G.Adj (wpos σ b w) (mvP σ (wpos σ b w) q) ∧
      σ.slot (wpos σ b w) (mvP σ (wpos σ b w) q) = q := by
  obtain ⟨t, ht⟩ := vlist_eq_cons σ b w
  have hnd : (mvP σ (wpos σ b w) q :: wpos σ b w :: t).Nodup := by
    have := h; unfold Live at this; simp only [vlist] at this; rwa [ht] at this
  have hne : mvP σ (wpos σ b w) q ≠ wpos σ b w := by
    intro he; rw [he] at hnd; simp at hnd
  obtain ⟨u, hu, hs⟩ := real_of_mvP_ne σ hne
  have hm : mvP σ (wpos σ b w) q = u := by rw [← hs, mvP_slot σ hu]
  rw [hm]
  exact ⟨hu, hs⟩

/-- The port word of a vertex list (newest first). -/
noncomputable def pw : List V → List (Fin (d + 1))
  | y :: x :: rest => σ.slot x y :: pw (x :: rest)
  | _ => []

lemma pw_length : ∀ l : List V, (pw σ l).length = l.length - 1
  | [] => rfl
  | [_] => rfl
  | y :: x :: rest => by
    simp only [pw, List.length_cons, pw_length (x :: rest)]
    omega

lemma pw_cons_of_ne (y : V) {l : List V} (hl : l ≠ []) :
    pw σ (y :: l) = σ.slot (l.head hl) y :: pw σ l := by
  match l, hl with
  | x :: rest, _ => rfl

lemma pw_suffix_append : ∀ (pre l : List V), l ≠ [] → pw σ l <:+ pw σ (pre ++ l)
  | [], _, _ => List.suffix_refl _
  | a :: pre, l, hl => by
    have hne : pre ++ l ≠ [] := by simp [hl]
    rw [List.cons_append, pw_cons_of_ne σ a hne]
    exact (pw_suffix_append pre l hl).trans (List.suffix_cons _ _)

lemma pw_suffix {l l' : List V} (h : l <:+ l') (hl : l ≠ []) : pw σ l <:+ pw σ l' := by
  obtain ⟨pre, rfl⟩ := h
  exact pw_suffix_append σ pre l hl

lemma pw_vlist : ∀ w : List (Fin (d + 1)), Live σ b w → pw σ (vlist σ b w) = w
  | [], _ => rfl
  | q :: w, h => by
    obtain ⟨t, ht⟩ := vlist_eq_cons σ b w
    have hr := live_real σ b h
    have hw : pw σ (vlist σ b w) = w := pw_vlist w (live_suffix σ b (List.suffix_cons q w) h)
    show pw σ (mvP σ (wpos σ b w) q :: vlist σ b w) = q :: w
    rw [ht, show pw σ (mvP σ (wpos σ b w) q :: wpos σ b w :: t) =
      σ.slot (wpos σ b w) (mvP σ (wpos σ b w) q) :: pw σ (wpos σ b w :: t) from rfl, ← ht, hr.2,
      hw]

lemma live_isLive : ∀ w : List (Fin (d + 1)), Live σ b w → IsLive G b (vlist σ b w)
  | [], _ => ⟨rfl, List.nodup_singleton b, List.isChain_singleton b⟩
  | q :: w, h => by
    refine ⟨vlist_getLast σ b _, h, ?_⟩
    have ih := live_isLive w (live_suffix σ b (List.suffix_cons q w) h)
    obtain ⟨t, ht⟩ := vlist_eq_cons σ b w
    have hr := live_real σ b h
    show List.IsChain G.Adj (mvP σ (wpos σ b w) q :: vlist σ b w)
    rw [ht] at ih ⊢
    exact List.IsChain.cons_cons hr.1.symm ih.2.2

/-- **First failure.** A word that is not live has a shortest non-live suffix `q :: ρ'`. -/
lemma ff_suffix : ∀ τ : List (Fin (d + 1)), ¬ Live σ b τ →
    ∃ q ρ', (q :: ρ') <:+ τ ∧ Live σ b ρ' ∧ ¬ Live σ b (q :: ρ')
  | [], h => absurd (List.nodup_singleton b) h
  | q :: τ', h => by
    by_cases h' : Live σ b τ'
    · exact ⟨q, τ', List.suffix_refl _, h', h⟩
    · obtain ⟨q', ρ', hs, h1, h2⟩ := ff_suffix τ' h'
      exact ⟨q', ρ', hs.trans (List.suffix_cons _ _), h1, h2⟩

/-- Failing departures at the head of a live list `l`: allowed ports (all but the arrival port)
that are not slots of fresh neighbours (missing slots and slots of visited vertices). -/
noncomputable def failSet (l : List V) : Finset (Fin (d + 1)) :=
  (univ.filter (allowedPort σ l)) \ ((freshNbrs G l).image (σ.slot (l.headD b)))

lemma ff_mem_failSet {τ : List (Fin (d + 1))} (hτ : Red σ b τ) {q : Fin (d + 1)}
    {ρ' : List (Fin (d + 1))} (hs : (q :: ρ') <:+ τ) (hl : Live σ b ρ')
    (hn : ¬ Live σ b (q :: ρ')) : q ∈ failSet σ b (vlist σ b ρ') := by
  unfold failSet
  rw [Finset.mem_sdiff, Finset.mem_filter]
  refine ⟨⟨Finset.mem_univ _, ?_⟩, ?_⟩
  · match ρ', hs, hl with
    | [], _, _ => simp [vlist, allowedPort]
    | q' :: ρ'', hs, hl =>
      have hr : Red σ b (q :: q' :: ρ'') := red_suffix σ b hs hτ
      obtain ⟨t, ht⟩ := vlist_eq_cons σ b ρ''
      have hreal := live_real σ b hl
      show allowedPort σ (mvP σ (wpos σ b ρ'') q' :: vlist σ b ρ'') q
      rw [ht]
      show q ≠ σ.slot (mvP σ (wpos σ b ρ'') q') (wpos σ b ρ'')
      have h1 := hr.1
      have h2 : rvP σ (wpos σ b ρ'') q' =
          σ.slot (mvP σ (wpos σ b ρ'') q') (wpos σ b ρ'') := by
        conv_lhs => rw [← hreal.2]
        exact rvP_slot σ hreal.1
      rwa [h2] at h1
  · intro hm
    obtain ⟨u, hu, hqu⟩ := Finset.mem_image.1 hm
    obtain ⟨t, ht⟩ := vlist_eq_cons σ b ρ'
    rw [ht] at hu hqu
    simp only [freshNbrs, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hu
    simp only [List.headD_cons] at hqu
    apply hn
    unfold Live
    show (mvP σ (wpos σ b ρ') q :: vlist σ b ρ').Nodup
    rw [← hqu, mvP_slot σ hu.1, ht]
    exact List.nodup_cons.2 ⟨hu.2, by rw [← ht]; exact hl⟩

/-- The (a)-witnesses: first-failure words `q :: pw l` from the vertex start `b`, `|l| ≤ N`. -/
noncomputable def witA (N : ℕ) : Finset (List (Fin (d + 1))) :=
  ((liveSet G b).filter (fun l => l.length ≤ N)).biUnion
    (fun l => (failSet σ b l).image (fun q => q :: pw σ l))

lemma mem_witA_of_ff {N : ℕ} {τ : List (Fin (d + 1))} (hτ : Red σ b τ) (hN : τ.length ≤ N)
    {q : Fin (d + 1)} {ρ' : List (Fin (d + 1))} (hs : (q :: ρ') <:+ τ) (hl : Live σ b ρ')
    (hn : ¬ Live σ b (q :: ρ')) : (q :: ρ') ∈ witA σ b N := by
  unfold witA
  rw [Finset.mem_biUnion]
  refine ⟨vlist σ b ρ', ?_, ?_⟩
  · rw [Finset.mem_filter, mem_liveSet]
    refine ⟨live_isLive σ b ρ' hl, ?_⟩
    have := hs.length_le
    simp only [List.length_cons] at this
    rw [vlist_length]; omega
  · rw [Finset.mem_image]
    exact ⟨q, ff_mem_failSet σ b hτ hs hl hn, by rw [pw_vlist σ b ρ' hl]⟩

lemma sum_biUnion_le' {ι κ : Type*} [DecidableEq κ] (s : Finset ι) (t : ι → Finset κ)
    (f : κ → ℝ) (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hu : ∑ x ∈ t a ∪ s.biUnion t, f x ≤ ∑ x ∈ t a, f x + ∑ x ∈ s.biUnion t, f x := by
      rw [← Finset.sum_union_inter]
      have : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
      linarith
    linarith

/-- Per live list: `#fail(l) d^{-|l|} = ((d+1)/d) Pr(P = l)`. -/
lemma failSet_weight (hd : 1 ≤ d) {l : List V} (hl : IsLive G b l) :
    ((failSet σ b l).card : ℝ) * (1 / (d : ℝ)) ^ l.length = ((d : ℝ) + 1) / d * disp G d l := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨hlast, hnd, hch⟩ := hl
  match l, hlast, hnd, hch with
  | [x], _, _, _ =>
    have hsub : (freshNbrs G [x]).image (σ.slot x) ⊆ univ.filter (allowedPort σ [x]) := by
      intro q _; simp [allowedPort]
    have hcard : ((freshNbrs G [x]).image (σ.slot x)).card = (freshNbrs G [x]).card := by
      apply Finset.card_image_of_injOn
      intro u hu u' hu' h
      simp only [Finset.coe_filter, freshNbrs, SimpleGraph.mem_neighborFinset,
        Set.mem_ofPred_eq] at hu hu'
      exact σ.inj hu.1 hu'.1 h
    have hA : (univ.filter (allowedPort σ [x])).card = d + 1 := by
      rw [Finset.filter_true_of_mem (fun q _ => by simp [allowedPort])]; simp
    have hF : ((failSet σ b [x]).card : ℝ) = (d : ℝ) + 1 - (freshNbrs G [x]).card := by
      unfold failSet
      simp only [List.headD_cons]
      rw [Finset.card_sdiff_of_subset hsub, hA, hcard]
      have : (freshNbrs G [x]).card ≤ d + 1 := by
        have h := Finset.card_le_card hsub; rwa [hcard, hA] at h
      push_cast [this]; ring
    have hD : disp G d [x] = 1 - (freshNbrs G [x]).card * ((d : ℝ) + 1)⁻¹ := by
      unfold disp
      have : ∀ u ∈ freshNbrs G [x], liveWt d [u, x] = ((d : ℝ) + 1)⁻¹ := by
        intro u _; simp [liveWt]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
      simp [liveWt]
    rw [hF, hD]
    simp only [List.length_singleton, pow_one]
    field_simp
  | v :: u' :: t, _, hnd, hch =>
    have hadj : G.Adj v u' := (List.isChain_cons_cons.1 hch).1
    have hsub : (freshNbrs G (v :: u' :: t)).image (σ.slot v) ⊆
        univ.filter (allowedPort σ (v :: u' :: t)) := by
      intro q hq
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hq
      simp only [freshNbrs, Finset.mem_filter, SimpleGraph.mem_neighborFinset,
        List.mem_cons, not_or] at hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, allowedPort]
      intro h
      exact hu.2.2.1 (σ.inj hu.1 hadj h)
    have hcard : ((freshNbrs G (v :: u' :: t)).image (σ.slot v)).card =
        (freshNbrs G (v :: u' :: t)).card := by
      apply Finset.card_image_of_injOn
      intro u hu u' hu' h
      simp only [Finset.coe_filter, freshNbrs, SimpleGraph.mem_neighborFinset,
        Set.mem_ofPred_eq] at hu hu'
      exact σ.inj hu.1 hu'.1 h
    have hA : (univ.filter (allowedPort σ (v :: u' :: t))).card = d := by
      have : univ.filter (allowedPort σ (v :: u' :: t)) = univ.erase (σ.slot v u') := by
        ext q; simp [allowedPort]
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
    have hF : ((failSet σ b (v :: u' :: t)).card : ℝ) =
        (d : ℝ) - (freshNbrs G (v :: u' :: t)).card := by
      unfold failSet
      simp only [List.headD_cons]
      rw [Finset.card_sdiff_of_subset hsub, hA, hcard]
      have : (freshNbrs G (v :: u' :: t)).card ≤ d := by
        have h := Finset.card_le_card hsub; rwa [hcard, hA] at h
      push_cast [this]; ring
    have hD : disp G d (v :: u' :: t) = liveWt d (v :: u' :: t) -
        (freshNbrs G (v :: u' :: t)).card * (liveWt d (v :: u' :: t) / d) := by
      unfold disp
      have : ∀ u ∈ freshNbrs G (v :: u' :: t), liveWt d (u :: v :: u' :: t) =
          liveWt d (v :: u' :: t) / d := fun u _ => liveWt_cons_cons_cons d u v u' t
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    have hW : liveWt d (v :: u' :: t) = ((d : ℝ) + 1)⁻¹ * ((d : ℝ)⁻¹) ^ t.length := by
      simp only [liveWt, List.length_cons]
      rw [if_neg (by omega)]
      congr 2
    rw [hF, hD, hW]
    simp only [List.length_cons]
    rw [show t.length + 1 + 1 = t.length + 2 by ring, pow_add]
    field_simp

/-- **(a)-witness weight**: `Σ_{ρ ∈ witA N} d^{-|ρ|} ≤ ((d+1)/d) b_N(b)`. -/
lemma witA_sum (hd : 1 ≤ d) (N : ℕ) :
    ∑ ρ ∈ witA σ b N, (1 / (d : ℝ)) ^ ρ.length ≤ ((d : ℝ) + 1) / d * failProb G d N b := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  unfold witA
  refine (sum_biUnion_le' _ _ _ (fun _ => by positivity)).trans ?_
  rw [← sum_disp_len d b N, Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl => ?_
  have hl' : IsLive G b l := (mem_liveSet G).1 (Finset.mem_filter.1 hl).1
  refine (Finset.sum_image_le_of_nonneg (fun _ _ => by positivity)).trans ?_
  have hlen : ∀ q : Fin (d + 1), (q :: pw σ l).length = l.length := by
    intro q
    rw [List.length_cons, pw_length]
    have : l ≠ [] := live_ne_nil hl'
    have : 1 ≤ l.length := List.length_pos_iff.2 this
    omega
  simp_rw [hlen]
  rw [Finset.sum_const, nsmul_eq_mul]
  exact le_of_eq (failSet_weight σ b hd hl')

end words

/-! ## 6. The backbone, the class `𝒮₁`, the return witnesses -/

section lcpSec

variable {α : Type*} [DecidableEq α]

/-- Length of the longest common prefix. -/
def lcp : List α → List α → ℕ
  | a :: l, a' :: l' => if a = a' then lcp l l' + 1 else 0
  | _, _ => 0

lemma lcp_le_left : ∀ l l' : List α, lcp l l' ≤ l.length
  | [], _ => Nat.zero_le _
  | _ :: _, [] => Nat.zero_le _
  | a :: l, a' :: l' => by
    simp only [lcp]; split_ifs
    · have := lcp_le_left l l'; simp; omega
    · exact Nat.zero_le _

lemma lcp_le_right : ∀ l l' : List α, lcp l l' ≤ l'.length
  | [], _ => Nat.zero_le _
  | _ :: _, [] => Nat.zero_le _
  | a :: l, a' :: l' => by
    simp only [lcp]; split_ifs
    · have := lcp_le_right l l'; simp; omega
    · exact Nat.zero_le _

lemma lcp_getElem? : ∀ (l l' : List α) (j : ℕ), j < lcp l l' → l[j]? = l'[j]?
  | [], _, j, h => by simp [lcp] at h
  | _ :: _, [], j, h => by simp [lcp] at h
  | a :: l, a' :: l', j, h => by
    simp only [lcp] at h
    split_ifs at h with ha
    · subst ha
      match j with
      | 0 => rfl
      | j + 1 => simpa using lcp_getElem? l l' j (by omega)
    · omega

lemma lcp_ne : ∀ (l l' : List α), lcp l l' < l.length → l'[lcp l l']? ≠ l[lcp l l']?
  | [], _, h => by simp at h
  | a :: l, [], _ => by simp [lcp]
  | a :: l, a' :: l', h => by
    simp only [lcp] at h ⊢
    split_ifs with ha
    · subst ha
      simp only [List.getElem?_cons_succ]
      exact lcp_ne l l' (by simpa using h)
    · simp only [List.getElem?_cons_zero, ne_eq, Option.some.injEq]
      exact fun h' => ha h'.symm

lemma take_lcp (l l' : List α) : l.take (lcp l l') = l'.take (lcp l l') := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_take, List.getElem?_take]
  split_ifs with hj
  · exact lcp_getElem? l l' j hj
  · rfl

lemma lcp_pos {l l' : List α} {a : α} (h : l.head? = some a) (h' : l'.head? = some a) :
    1 ≤ lcp l l' := by
  match l, l', h, h' with
  | x :: l, y :: l', h, h' =>
    simp only [List.head?_cons, Option.some.injEq] at h h'
    simp only [lcp, if_pos (h.trans h'.symm)]
    omega

end lcpSec

section backbone

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
  (σ : SlotLabel G d) (P : List V) (i : ℕ)

/-- The backbone `X_i → X_h` (chronological): forward if `i ≤ h`, backward otherwise. -/
def bbC (h : ℕ) : List V :=
  if i ≤ h then (P.drop i).take (h - i + 1) else ((P.take (i + 1)).reverse).take (i - h + 1)

lemma bbC_length (hi : i < P.length) {h : ℕ} (hh : h < P.length) :
    (bbC P i h).length = Int.natAbs ((h : ℤ) - i) + 1 := by
  unfold bbC
  split_ifs with hih
  · simp only [List.length_take, List.length_drop]; omega
  · simp only [List.length_take, List.length_reverse]; omega

lemma getElem?_bbB {j : ℕ} (hj : j ≤ i) (hi : i < P.length) :
    ((P.take (i + 1)).reverse)[j]? = P[i - j]? := by
  rw [List.getElem?_reverse (by simp; omega), List.getElem?_take]
  simp only [List.length_take]
  rw [if_pos (by omega)]
  congr 1
  omega

/-- The backbone port word `X_i → X_h` (newest first). -/
noncomputable def bbW (h : ℕ) : List (Fin (d + 1)) := pw σ (bbC P i h).reverse

/-- Words of `𝒮₁`: the backbone word, possibly followed by one more port. -/
noncomputable def s1W (h : ℕ) : Option (Fin (d + 1)) → List (Fin (d + 1))
  | none => bbW σ P i h
  | some q => q :: bbW σ P i h

/-- The class `𝒮₁` (W-K Step 4). -/
noncomputable def S1 : Finset (List (Fin (d + 1))) :=
  (univ : Finset (Fin P.length × Option (Fin (d + 1)))).image (fun ho => s1W σ P i ho.1 ho.2)

/-- The set of `retW` (`a_{h,r}`): simple paths from `x = X_h` back to `P`, interior off `P`. -/
noncomputable def retSet (h : ℕ) (x : V) (r : ℕ) : Finset (List V) :=
  (pfrom G x).filter (fun γ => 2 ≤ γ.length ∧ γ.length ≤ 2 * r ∧ γ.getLastD x ∈ P ∧
      (∀ z ∈ γ.tail.dropLast, z ∉ P) ∧ ¬ (γ.length = 2 ∧ IsPathNbr P h (γ.getLastD x)))

lemma retW_eq_sum (h : ℕ) (x : V) (r : ℕ) :
    retW G d P h x r = ∑ γ ∈ retSet (G := G) P h x r, wd d γ := rfl

/-- The return witness `backbone(X_i → X_h) · γ`. -/
noncomputable def wordB (h : ℕ) (γ : List V) : List (Fin (d + 1)) :=
  pw σ (bbC P i h ++ γ.tail).reverse

/-- The (b)-witnesses at scale `r` (`γ` of at most `2r` vertices). -/
noncomputable def witB (r : ℕ) : Finset (List (Fin (d + 1))) :=
  (univ : Finset (Fin P.length)).biUnion
    (fun h => (retSet (G := G) P h (P.get h) r).image (wordB σ P i h))

lemma sum_natAbs_geom {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (n i : ℕ) :
    ∑ h ∈ range n, x ^ (Int.natAbs ((h : ℤ) - i)) ≤ 2 / (1 - x) := by
  have hsplit : ∑ h ∈ range n, x ^ (Int.natAbs ((h : ℤ) - i)) =
      ∑ h ∈ (range n).filter (fun h => i ≤ h), x ^ (h - i) +
        ∑ h ∈ (range n).filter (fun h => ¬ i ≤ h), x ^ (i - h) := by
    rw [← Finset.sum_filter_add_sum_filter_not (range n) (fun h => i ≤ h)]
    congr 1
    · refine Finset.sum_congr rfl fun h hh => ?_
      have := (Finset.mem_filter.1 hh).2
      congr 1; omega
    · refine Finset.sum_congr rfl fun h hh => ?_
      have := (Finset.mem_filter.1 hh).2
      congr 1; omega
  rw [hsplit]
  have hg : ∀ m, ∑ j ∈ range m, x ^ j ≤ 1 / (1 - x) := by
    intro m
    have := geom_sum_Ico_le_of_lt_one (m := 0) (n := m) hx0 hx1
    simpa using this
  have h1 : ∑ h ∈ (range n).filter (fun h => i ≤ h), x ^ (h - i) ≤ 1 / (1 - x) := by
    refine le_trans ?_ (hg n)
    rw [← Finset.sum_image (g := fun h => h - i)]
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro j hj
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hj
      simp only [Finset.mem_filter, Finset.mem_range] at hh ⊢
      omega
    · intro a ha c hc hac
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha hc
      simp only at hac
      omega
  have h2 : ∑ h ∈ (range n).filter (fun h => ¬ i ≤ h), x ^ (i - h) ≤ 1 / (1 - x) := by
    refine le_trans ?_ (hg i)
    have hle : ∀ h ∈ (range n).filter (fun h => ¬ i ≤ h), x ^ (i - h) ≤ x ^ (i - h - 1) := by
      intro h hh
      have := (Finset.mem_filter.1 hh).2
      exact pow_le_pow_of_le_one hx0 hx1.le (by omega)
    refine (Finset.sum_le_sum hle).trans ?_
    rw [← Finset.sum_image (g := fun h => i - h - 1)]
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro j hj
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hj
      simp only [Finset.mem_filter, Finset.mem_range] at hh ⊢
      omega
    · intro a ha c hc hac
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha hc
      simp only at hac
      omega
  have : 1 / (1 - x) + 1 / (1 - x) = 2 / (1 - x) := by ring
  linarith

/-- **`𝒮₁` weight** (W-K Step 4): `Σ_{τ ∈ 𝒮₁} d^{-|τ|} ≤ 2(2d+1)/(d-1)`. -/
lemma S1_sum (hd : 2 ≤ d) (hi : i < P.length) :
    ∑ τ ∈ S1 σ P i, (1 / (d : ℝ)) ^ τ.length ≤ 2 * (2 * d + 1) / ((d : ℝ) - 1) := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  unfold S1
  refine (Finset.sum_image_le_of_nonneg (fun _ _ => by positivity)).trans ?_
  rw [Fintype.sum_prod_type]
  have hlen : ∀ h : Fin P.length, (bbW σ P i h).length = Int.natAbs ((h : ℤ) - i) := by
    intro h
    unfold bbW
    rw [pw_length, List.length_reverse, bbC_length P i hi h.2]
    omega
  have hterm : ∀ h : Fin P.length, ∑ o : Option (Fin (d + 1)),
      (1 / (d : ℝ)) ^ (s1W σ P i h o).length =
        (1 + ((d : ℝ) + 1) / d) * (1 / (d : ℝ)) ^ (Int.natAbs ((h : ℤ) - i)) := by
    intro h
    rw [Fintype.sum_option]
    simp only [s1W, List.length_cons, hlen, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, pow_succ]
    push_cast
    field_simp
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  have hgeo := sum_natAbs_geom (x := 1 / (d : ℝ)) (by positivity)
    (by rw [div_lt_one hd0]; exact hd1) P.length i
  rw [← Fin.sum_univ_eq_sum_range (fun h => (1 / (d : ℝ)) ^ (Int.natAbs ((h : ℤ) - i)))] at hgeo
  calc (1 + ((d : ℝ) + 1) / d) * ∑ h : Fin P.length, (1 / (d : ℝ)) ^ (Int.natAbs ((h : ℤ) - i))
      ≤ (1 + ((d : ℝ) + 1) / d) * (2 / (1 - 1 / (d : ℝ))) :=
        mul_le_mul_of_nonneg_left hgeo (by positivity)
    _ = 2 * (2 * d + 1) / ((d : ℝ) - 1) := by
        have : (d : ℝ) - 1 ≠ 0 := by linarith
        field_simp
        ring

/-- **(b)-witness weight**: `Σ_{ρ ∈ witB r} d^{-|ρ|} ≤ Σ_h d^{-|h-i|} a_{h,r}`. -/
lemma witB_sum (hd : 1 ≤ d) (hi : i < P.length) (r : ℕ) :
    ∑ ρ ∈ witB σ P i r, (1 / (d : ℝ)) ^ ρ.length ≤
      ∑ h : Fin P.length, ((d : ℝ)⁻¹) ^ (Int.natAbs ((h : ℤ) - i)) *
        retW G d P h (P.get h) r := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  unfold witB
  refine (sum_biUnion_le' _ _ _ (fun _ => by positivity)).trans ?_
  refine Finset.sum_le_sum fun h _ => ?_
  refine (Finset.sum_image_le_of_nonneg (fun _ _ => by positivity)).trans ?_
  rw [retW_eq_sum, Finset.mul_sum]
  refine le_of_eq (Finset.sum_congr rfl fun γ hγ => ?_)
  have h2 : 2 ≤ γ.length := (Finset.mem_filter.1 hγ).2.1
  unfold wordB wd
  rw [pw_length, List.length_reverse, List.length_append, bbC_length P i hi h.2,
    List.length_tail, one_div, ← pow_add]
  congr 1
  omega

end backbone

/-! ## 7. Classification of the visited words (W-K Step 4, cases `𝒮₁`, (a), (b), (c)) -/

section classify

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
  (σ : SlotLabel G d) (P : List V) (i : ℕ)

lemma getLastD_cons_concat {α : Type*} (a z : α) (l : List α) :
    (a :: (l ++ [z])).getLastD a = z := by
  rw [List.getLastD_eq_getLast?, ← List.cons_append, List.getLast?_concat]; rfl

lemma nodup_getElem?_inj {α : Type*} {l : List α} (hl : l.Nodup) {a c : ℕ} {y : α}
    (ha : l[a]? = some y) (hc : l[c]? = some y) : a = c := by
  obtain ⟨ha', ea⟩ := List.getElem_of_getElem? ha
  obtain ⟨hc', ec⟩ := List.getElem_of_getElem? hc
  exact (hl.getElem_inj_iff).1 (ea.trans ec.symm)

/-- **The case analysis after the maximal backbone run** `X_i → X_h` of `K` vertices. -/
lemma classify_finish {b : V} {π : List V} (hπn : π.Nodup) (hπc : π.IsChain G.Adj)
    (hπh : π.head? = some b) {N₁ r' : ℕ} (hN : π.length ≤ N₁) (hr : π.length + 1 ≤ 2 * r')
    (hA : ∀ y, π.getLast? = some y → y ∈ setA G P)
    {K h : ℕ} (hK1 : 1 ≤ K) (hKπ : K ≤ π.length) (hh : h < P.length)
    (htake : π.take K = bbC P i h) (hxk : π[K - 1]? = P[h]?)
    (hnbr : ∀ y, π[K]? = some y → ¬ IsPathNbr P h y) :
    pw σ π.reverse ∈ S1 σ P i ∨
      ∃ ρ ∈ witA σ b N₁ ∪ witB σ P i r', ρ.tail <:+ pw σ π.reverse := by
  have hbbne : bbC P i h ≠ [] := by
    intro h0; rw [h0] at htake
    have := congrArg List.length htake
    simp only [List.length_take, List.length_nil] at this; omega
  by_cases hshort : π.length ≤ K + 1
  · left
    rcases (show π.length = K ∨ π.length = K + 1 by omega) with he | he
    · have hπe : π = bbC P i h := by rw [← htake, List.take_of_length_le (by omega)]
      refine Finset.mem_image.2 ⟨(⟨h, hh⟩, none), Finset.mem_univ _, ?_⟩
      simp only [s1W, bbW, hπe]
    · obtain ⟨y, hy⟩ : ∃ y, π.drop K = [y] := by
        have hl : (π.drop K).length = 1 := by simp; omega
        match hd : π.drop K, hl with
        | [y], _ => exact ⟨y, rfl⟩
      have hπe : π = bbC P i h ++ [y] := by
        rw [← htake, ← hy, List.take_append_drop]
      have hne : (bbC P i h).reverse ≠ [] := by simpa using hbbne
      refine Finset.mem_image.2 ⟨(⟨h, hh⟩,
        some (σ.slot ((bbC P i h).reverse.head hne) y)), Finset.mem_univ _, ?_⟩
      simp only [s1W, bbW]
      rw [hπe, List.reverse_append, List.reverse_singleton, List.singleton_append,
        pw_cons_of_ne σ y hne]
  · right
    push Not at hshort
    set rest := π.drop K with hrest
    have hπe : π = bbC P i h ++ rest := by rw [← htake, hrest, List.take_append_drop]
    have hrestlen : rest.length + K = π.length := by rw [hrest, List.length_drop]; omega
    have hK1' : K - 1 < π.length := by omega
    have hxk' : π[K - 1] = P[h] := by
      have := List.getElem?_eq_getElem hK1'
      rw [hxk, List.getElem?_eq_getElem hh] at this
      exact (Option.some.inj this).symm
    have hdrop : π.drop (K - 1) = P[h] :: rest := by
      rw [List.drop_eq_getElem_cons hK1', show K - 1 + 1 = K by omega, hxk']
    have hsuf : (P[h] :: rest) <:+ π := hdrop ▸ List.drop_suffix _ _
    have hnd' : (P[h] :: rest).Nodup := hπn.sublist hsuf.sublist
    have hch' : (P[h] :: rest).IsChain G.Adj := hπc.infix hsuf.isInfix
    have hxkπ : P[h] ∈ π := hsuf.subset (List.mem_cons_self)
    have hget : P.get ⟨h, hh⟩ = P[h] := rfl
    by_cases hret : ∃ z ∈ rest, z ∈ P
    · -- (b): the first return to `P` after the backbone
      set pre := rest.takeWhile (fun z => decide (z ∉ P)) with hpre_def
      have hsplit : pre ++ rest.dropWhile (fun z => decide (z ∉ P)) = rest :=
        List.takeWhile_append_dropWhile
      have hdw : rest.dropWhile (fun z => decide (z ∉ P)) ≠ [] := by
        intro h0
        obtain ⟨z, hz, hzP⟩ := hret
        rw [h0, List.append_nil] at hsplit
        rw [← hsplit] at hz
        have := List.mem_takeWhile_imp hz
        simp only [decide_eq_true_eq] at this
        exact this hzP
      obtain ⟨z, post, hzp⟩ := List.exists_cons_of_ne_nil hdw
      have hzP : z ∈ P := by
        have := List.head_dropWhile_not (fun z => decide (z ∉ P)) hdw
        simp only [hzp, List.head_cons, decide_eq_false_iff_not, not_not] at this
        exact this
      have hpre : ∀ w ∈ pre, w ∉ P := fun w hw => by
        have := List.mem_takeWhile_imp hw; simpa using this
      rw [hzp] at hsplit
      set γ := P[h] :: (pre ++ [z]) with hγdef
      have hγpre : γ <+: P[h] :: rest := ⟨post, by rw [← hsplit]; simp [γ]⟩
      have hγinf : γ <:+: π := hγpre.isInfix.trans hsuf.isInfix
      have hγlen : γ.length = pre.length + 2 := by simp [γ]
      have hγmem : γ ∈ retSet (G := G) P h (P.get ⟨h, hh⟩) r' := by
        unfold retSet
        rw [Finset.mem_filter, mem_pfrom, hget]
        refine ⟨⟨by simp [γ], hπn.sublist hγinf.sublist, hπc.infix hγinf⟩, by omega, ?_, ?_, ?_,
          ?_⟩
        · have := hγinf.length_le; omega
        · rw [getLastD_cons_concat]; exact hzP
        · intro w hw
          simp only [γ, List.tail_cons, List.dropLast_concat] at hw
          exact hpre w hw
        · rintro ⟨h2, hnb⟩
          have hpre0 : pre = [] := by
            rw [hγlen] at h2; exact List.length_eq_zero_iff.1 (by omega)
          have hlast : γ.getLastD P[h] = z := getLastD_cons_concat _ _ _
          rw [hlast] at hnb
          refine hnbr z ?_ hnb
          have : rest[0]? = some z := by rw [← hsplit, hpre0]; rfl
          rw [hrest, List.getElem?_drop, add_zero] at this
          exact this
      have hρ : wordB σ P i h γ <:+ pw σ π.reverse := by
        unfold wordB
        refine pw_suffix σ (List.IsPrefix.reverse ?_) (by simp [hbbne])
        refine ⟨post, ?_⟩
        rw [hπe, ← hsplit]
        simp [γ]
      refine ⟨wordB σ P i h γ, Finset.mem_union_right _ ?_, (List.tail_suffix _).trans hρ⟩
      unfold witB
      rw [Finset.mem_biUnion]
      exact ⟨⟨h, hh⟩, Finset.mem_univ _, Finset.mem_image.2 ⟨γ, hγmem, rfl⟩⟩
    · -- (c): no return; append the step to the owner of the end
      push Not at hret
      obtain ⟨y, x', t', hrv⟩ : ∃ y x' t', rest.reverse = y :: x' :: t' := by
        have hl : 2 ≤ rest.reverse.length := by rw [List.length_reverse]; omega
        match hm : rest.reverse, hl with
        | y :: x' :: t', _ => exact ⟨y, x', t', rfl⟩
      have hyr : y ∈ rest := by rw [← List.mem_reverse, hrv]; simp
      have hxr : x' ∈ rest := by rw [← List.mem_reverse, hrv]; simp
      have hπr : π.reverse = y :: x' :: (t' ++ (bbC P i h).reverse) := by
        rw [hπe, List.reverse_append, hrv]; rfl
      have hyA : y ∈ setA G P := by
        apply hA
        rw [← List.head?_reverse, hπr]; rfl
      have hyP : y ∉ P := hret y hyr
      have hx'P : x' ∉ P := hret x' hxr
      obtain ⟨g, hgP, hgy⟩ : ∃ g ∈ P, G.Adj g y := by
        unfold setA at hyA
        rcases Finset.mem_union.1 hyA with h1 | h1
        · exact absurd (List.mem_toFinset.1 h1) hyP
        · obtain ⟨g, hg, hgy⟩ := Finset.mem_biUnion.1 h1
          exact ⟨g, List.mem_toFinset.1 hg, (G.mem_neighborFinset g y).1 hgy⟩
      have hlive : IsLive G b π.reverse := by
        refine ⟨by rw [List.getLast?_reverse]; exact hπh, List.nodup_reverse.2 hπn, ?_⟩
        exact List.isChain_reverse.2 (hπc.imp fun _ _ hab => hab.symm)
      have hyx' : G.Adj y x' := by
        have := hlive.2.2; rw [hπr] at this; exact (List.isChain_cons_cons.1 this).1
      have hρeq : (σ.slot y g :: pw σ π.reverse).tail = pw σ π.reverse := rfl
      by_cases hgx : g = P[h]
      · -- the appended step returns to `X_h`: a first failure
        refine ⟨σ.slot y g :: pw σ π.reverse, Finset.mem_union_left _ ?_, by rw [hρeq]⟩
        unfold witA
        rw [Finset.mem_biUnion]
        refine ⟨π.reverse, ?_, Finset.mem_image.2 ⟨σ.slot y g, ?_, rfl⟩⟩
        · rw [Finset.mem_filter, mem_liveSet, List.length_reverse]; exact ⟨hlive, hN⟩
        · unfold failSet
          rw [Finset.mem_sdiff, Finset.mem_filter, hπr]
          refine ⟨⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · show σ.slot y g ≠ σ.slot y x'
            intro he
            have := σ.inj hgy.symm hyx' he
            rw [this] at hgP; exact hx'P hgP
          · intro hm
            obtain ⟨u, hu, hue⟩ := Finset.mem_image.1 hm
            simp only [List.headD_cons] at hue
            simp only [freshNbrs, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hu
            have hug : u = g := σ.inj hu.1 hgy.symm hue
            apply hu.2
            rw [hug, hgx, ← hπr, List.mem_reverse]
            exact hxkπ
      · -- the appended step meets `P` at `X_g ≠ X_h`: a return witness
        set γ := P[h] :: (rest ++ [g]) with hγdef
        have hγmem : γ ∈ retSet (G := G) P h (P.get ⟨h, hh⟩) r' := by
          unfold retSet
          rw [Finset.mem_filter, mem_pfrom, hget]
          have hrne : rest ≠ [] := by intro h0; rw [h0] at hyr; simp at hyr
          have hγe : γ = (P[h] :: rest) ++ [g] := by simp [γ]
          refine ⟨⟨by simp [γ], ?_, ?_⟩, by simp [γ], ?_, ?_, ?_, ?_⟩
          · rw [hγe, List.nodup_append]
            refine ⟨hnd', List.nodup_singleton g, fun a ha c hc => ?_⟩
            rw [List.mem_singleton] at hc
            subst hc
            rcases List.mem_cons.1 ha with rfl | ha
            · exact Ne.symm hgx
            · intro he; subst he; exact hret a ha hgP
          · rw [hγe, List.isChain_append]
            refine ⟨hch', List.isChain_singleton g, fun a ha c hc => ?_⟩
            have hl : (P[h] :: rest).getLast? = some y := by
              rw [List.getLast?_cons, ← List.head?_reverse, hrv]; simp
            rw [hl, Option.mem_some_iff] at ha
            simp only [List.head?_cons, Option.mem_some_iff] at hc
            rw [← ha, ← hc]; exact hgy.symm
          · have : γ.length = rest.length + 2 := by simp [γ]
            omega
          · rw [getLastD_cons_concat]; exact hgP
          · intro w hw
            simp only [γ, List.tail_cons, List.dropLast_concat] at hw
            exact hret w hw
          · rintro ⟨h2, -⟩
            have : γ.length = rest.length + 2 := by simp [γ]
            omega
        have hρ : wordB σ P i h γ = σ.slot y g :: pw σ π.reverse := by
          unfold wordB
          have : (bbC P i h ++ γ.tail).reverse = g :: π.reverse := by
            rw [hπe]; simp [γ]
          rw [this, pw_cons_of_ne σ g (by rw [hπr]; simp)]
          congr 2
          simp [hπr]
        refine ⟨σ.slot y g :: pw σ π.reverse, Finset.mem_union_right _ ?_, by rw [hρeq]⟩
        unfold witB
        rw [Finset.mem_biUnion]
        exact ⟨⟨h, hh⟩, Finset.mem_univ _, Finset.mem_image.2 ⟨γ, hγmem, hρ⟩⟩

/-- **The maximal backbone run** of a simple path `π` from `X_i`: it follows `P` forward or
backward for `K` vertices, ending at `X_h`, and its next vertex is not a path neighbour of `X_h`. -/
lemma classify_dir (hi : i < P.length) {π : List V} (hπn : π.Nodup)
    (hπh : π.head? = some P[i]) :
    ∃ K h, 1 ≤ K ∧ K ≤ π.length ∧ h < P.length ∧ π.take K = bbC P i h ∧ π[K - 1]? = P[h]? ∧
      ∀ y, π[K]? = some y → ¬ IsPathNbr P h y := by
  have hF0 : (P.drop i).head? = some P[i] := by
    rw [List.head?_eq_getElem?, List.getElem?_drop, add_zero, List.getElem?_eq_getElem hi]
  have hB0 : ((P.take (i + 1)).reverse).head? = some P[i] := by
    rw [List.head?_eq_getElem?, getElem?_bbB P i (Nat.zero_le _) hi, Nat.sub_zero,
      List.getElem?_eq_getElem hi]
  obtain ⟨kF, hkF⟩ : ∃ k, k = lcp π (P.drop i) := ⟨_, rfl⟩
  obtain ⟨kB, hkB⟩ : ∃ k, k = lcp π ((P.take (i + 1)).reverse) := ⟨_, rfl⟩
  have hkF1 : 1 ≤ kF := hkF ▸ lcp_pos hπh hF0
  have hkB1 : 1 ≤ kB := hkB ▸ lcp_pos hπh hB0
  have hkFπ : kF ≤ π.length := hkF ▸ lcp_le_left _ _
  have hkBπ : kB ≤ π.length := hkB ▸ lcp_le_left _ _
  have hkFP : kF ≤ P.length - i := by
    have := lcp_le_right π (P.drop i); rw [← hkF] at this; simpa using this
  have hkBP : kB ≤ i + 1 := by
    have := lcp_le_right π ((P.take (i + 1)).reverse)
    rw [← hkB] at this; simp at this; omega
  have htF : π.take kF = (P.drop i).take kF := by rw [hkF]; exact take_lcp _ _
  have htB : π.take kB = ((P.take (i + 1)).reverse).take kB := by rw [hkB]; exact take_lcp _ _
  have hgF : ∀ j, j < kF → π[j]? = (P.drop i)[j]? := fun j hj => lcp_getElem? _ _ j (hkF ▸ hj)
  have hgB : ∀ j, j < kB → π[j]? = ((P.take (i + 1)).reverse)[j]? :=
    fun j hj => lcp_getElem? _ _ j (hkB ▸ hj)
  have hnF : kF < π.length → (P.drop i)[kF]? ≠ π[kF]? := by rw [hkF]; exact lcp_ne _ _
  have hnB : kB < π.length → ((P.take (i + 1)).reverse)[kB]? ≠ π[kB]? := by
    rw [hkB]; exact lcp_ne _ _
  by_cases hFB : kB ≤ kF
  · refine ⟨kF, i + kF - 1, hkF1, hkFπ, by omega, ?_, ?_, ?_⟩
    · rw [htF]; unfold bbC; rw [if_pos (by omega)]; congr 1; omega
    · rw [hgF (kF - 1) (by omega), List.getElem?_drop]; congr 1; omega
    · intro y hy hnb
      have hlt : kF < π.length := (List.getElem_of_getElem? hy).1
      rcases hnb with ⟨hh0, hy1⟩ | hy2
      · by_cases hk2 : 2 ≤ kF
        · have e : P[i + kF - 1 - 1]? = π[kF - 2]? := by
            rw [hgF (kF - 2) (by omega), List.getElem?_drop]; congr 1; omega
          rw [e] at hy1
          have := nodup_getElem?_inj hπn hy1 hy; omega
        · have hk1 : kF = 1 := by omega
          have hkB1' : kB = 1 := by omega
          have hi1 : 1 ≤ i := by omega
          have e : P[i + kF - 1 - 1]? = ((P.take (i + 1)).reverse)[kB]? := by
            rw [getElem?_bbB P i (by omega) hi]; congr 1; omega
          rw [e] at hy1
          have hy' : π[kB]? = some y := by rw [hkB1', ← hk1]; exact hy
          exact hnB (by omega) (hy1.trans hy'.symm)
      · have e : P[i + kF - 1 + 1]? = (P.drop i)[kF]? := by
          rw [List.getElem?_drop]; congr 1; omega
        rw [e] at hy2
        exact hnF hlt (hy2.trans hy.symm)
  · push Not at hFB
    refine ⟨kB, i - (kB - 1), hkB1, hkBπ, by omega, ?_, ?_, ?_⟩
    · rw [htB]; unfold bbC; rw [if_neg (by omega)]; congr 1; omega
    · rw [hgB (kB - 1) (by omega), getElem?_bbB P i (by omega) hi]
    · intro y hy hnb
      have hlt : kB < π.length := (List.getElem_of_getElem? hy).1
      rcases hnb with ⟨hh0, hy1⟩ | hy2
      · have e : P[i - (kB - 1) - 1]? = ((P.take (i + 1)).reverse)[kB]? := by
          rw [getElem?_bbB P i (by omega) hi]; congr 1; omega
        rw [e] at hy1
        exact hnB hlt (hy1.trans hy.symm)
      · have e : P[i - (kB - 1) + 1]? = π[kB - 2]? := by
          rw [hgB (kB - 2) (by omega), getElem?_bbB P i (by omega) hi]; congr 1; omega
        rw [e] at hy2
        have := nodup_getElem?_inj hπn hy2 hy; omega

/-- **Classification** (W-K Step 4): every reduced word of length `≤ 8r+1` from `X_i` that ends
in `A` lies in `𝒮₁`, or contains (up to its last port) an (a)- or (b)-witness `ρ`:
`ρ.tail` is a prefix (in time) of the word. -/
lemma classify (hi : i < P.length) {b : V} (hb : P[i]? = some b)
    {N₁ r' : ℕ} {τ : List (Fin (d + 1))} (hτ : Red σ b τ) (hN : τ.length + 1 ≤ N₁)
    (hr : τ.length + 2 ≤ 2 * r') (hA : wpos σ b τ ∈ setA G P) :
    τ ∈ S1 σ P i ∨ ∃ ρ ∈ witA σ b N₁ ∪ witB σ P i r', ρ.tail <:+ τ := by
  have hbi : P[i] = b := by
    rw [List.getElem?_eq_getElem hi] at hb; exact Option.some.inj hb
  by_cases hl : Live σ b τ
  · have hlv := live_isLive σ b τ hl
    have hpw : pw σ (vlist σ b τ).reverse.reverse = τ := by
      rw [List.reverse_reverse, pw_vlist σ b τ hl]
    have hπn : ((vlist σ b τ).reverse).Nodup := List.nodup_reverse.2 hlv.2.1
    have hπc : ((vlist σ b τ).reverse).IsChain G.Adj :=
      List.isChain_reverse.2 (hlv.2.2.imp fun _ _ h => h.symm)
    have hπh : ((vlist σ b τ).reverse).head? = some b := by
      rw [List.head?_reverse]; exact hlv.1
    have hπlen : ((vlist σ b τ).reverse).length = τ.length + 1 := by
      rw [List.length_reverse, vlist_length]
    have hπA : ∀ y, ((vlist σ b τ).reverse).getLast? = some y → y ∈ setA G P := by
      intro y hy
      rw [List.getLast?_reverse] at hy
      obtain ⟨t, ht⟩ := vlist_eq_cons σ b τ
      rw [ht] at hy; simp only [List.head?_cons, Option.some.injEq] at hy
      rw [← hy]; exact hA
    obtain ⟨K, h, hK1, hKπ, hh, htake, hxk, hnbr⟩ :=
      classify_dir P i hi hπn (by rw [hbi]; exact hπh)
    have := classify_finish σ P i hπn hπc hπh (N₁ := N₁) (r' := r') (by omega) (by omega) hπA
      hK1 hKπ hh htake hxk hnbr
    rwa [hpw] at this
  · obtain ⟨q, ρ', hs, hl', hn⟩ := ff_suffix σ b τ hl
    right
    have hlen := hs.length_le
    exact ⟨q :: ρ', Finset.mem_union_left _ (mem_witA_of_ff σ b hτ (by omega) hs hl' hn),
      (List.suffix_cons q ρ').trans hs⟩

end classify

/-! ## 8. Assembly: Markov on `𝒮₁`, union bound on the witnesses -/

section main

lemma countP_mem_eq_sum {α : Type*} [DecidableEq α] [BEq α] [LawfulBEq α] (S : Finset α) :
    ∀ L : List α,
    L.countP (fun w => decide (w ∈ S)) = ∑ τ ∈ S, L.count τ
  | [] => by simp
  | a :: L => by
    rw [List.countP_cons, countP_mem_eq_sum S L]
    simp only [List.count_cons, Finset.sum_add_distrib]
    congr 1
    simp only [beq_iff_eq]
    rw [Finset.sum_ite_eq]
    simp

variable {d : ℕ}

lemma pow_tdist_le (hd : 1 ≤ d) {α : Type*} [DecidableEq α] (τ u : List α) (hu : u.length ≤ 1) :
    (1 / (d : ℝ)) ^ tdist τ u ≤ d * (1 / (d : ℝ)) ^ τ.length := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hx1 : 1 / (d : ℝ) ≤ 1 := by rw [div_le_one hd0]; exact hd1
  have h1 := tdist_ge τ u
  have h2 : (1 / (d : ℝ)) ^ tdist τ u ≤ (1 / (d : ℝ)) ^ (τ.length - 1) :=
    pow_le_pow_of_le_one (by positivity) hx1 (by omega)
  refine h2.trans ?_
  rcases Nat.eq_zero_or_pos τ.length with h0 | hpos
  · simp only [h0, Nat.zero_sub, pow_zero, mul_one]; exact hd1
  · have : τ.length = (τ.length - 1) + 1 := by omega
    rw [this, pow_succ, Nat.add_sub_cancel]
    field_simp
    rfl

lemma ind_suffix_le (hd : 1 ≤ d) {α : Type*} [DecidableEq α] (τ' u : List α) (hu : u.length ≤ 1) :
    (if τ' <:+ u then (1 : ℝ) else 0) ≤ d * (1 / (d : ℝ)) ^ τ'.length := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  split_ifs with h
  · have hl := h.length_le
    rcases (show τ'.length = 0 ∨ τ'.length = 1 by omega) with h0 | h0 <;> rw [h0]
    · rw [pow_zero, mul_one]; exact_mod_cast hd
    · rw [pow_one]; field_simp; rfl
  · positivity

lemma pow_tail_le (hd : 1 ≤ d) {α : Type*} (ρ : List α) :
    (1 / (d : ℝ)) ^ ρ.tail.length ≤ d * (1 / (d : ℝ)) ^ ρ.length := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  match ρ with
  | [] => rw [List.tail_nil, List.length_nil, pow_zero, mul_one]; exact_mod_cast hd
  | a :: ρ =>
    simp only [List.tail_cons, List.length_cons, pow_succ]
    field_simp
    rfl

end main

end WK5H

open Finset Walks WK5H

/-- **[WK5H] W-K Steps 2–4, the bounded horizon** (proof of the frozen node
`SCTransport.wk_step5_horizon`; statement verbatim). -/
theorem wk_step5_horizon_proof {d : ℕ} (hd : 2 ≤ d) : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ P : List V, IsSimplePath G P → ∀ (k m : ℕ), 1 ≤ m →
        ∀ v ∈ setA G P, ∀ i : Fin P.length, (P.get i = v ∨ G.Adj (P.get i) v) →
          ∑ t ∈ range (8 * 2 ^ k + 1), mthVisit G d (setA G P) m t v ≤
            C₁ / m + C₂ * wkW G d P i (2 ^ k) := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hd1' : 1 ≤ d := by omega
  have hc0 : (0 : ℝ) ≤ d / ((d : ℝ) - 1) := div_nonneg hd0.le (by linarith)
  refine ⟨d / ((d : ℝ) - 1) * d * (2 * (2 * d + 1) / ((d : ℝ) - 1)),
    (d + d / ((d : ℝ) - 1) * d) * d * (((d : ℝ) + 1) / d + 1),
    by have : (0 : ℝ) ≤ 2 * (2 * d + 1) / ((d : ℝ) - 1) := div_nonneg (by positivity)
          (by linarith)
       positivity, by positivity, ?_⟩
  intro V _ _ G _ hdeg P _hP k m hm v hv i hiv
  obtain ⟨σ⟩ := exists_slotLabel G d hdeg
  set b := P.get i with hbdef
  set r := 2 ^ k with hrdef
  have hr1 : 1 ≤ r := Nat.one_le_two_pow
  have hb : P[(i : ℕ)]? = some b := by rw [hbdef, List.get_eq_getElem]; simp
  -- the start word `u₀` (`[]` if `v = X_i`, the edge `X_i → v` otherwise)
  obtain ⟨u₀, hu₀pos, hu₀red, hu₀len⟩ : ∃ u₀ : List (Fin (d + 1)), wpos σ b u₀ = v ∧
      Red σ b u₀ ∧ u₀.length ≤ 1 := by
    by_cases h : P.get i = v
    · exact ⟨[], h, trivial, by simp⟩
    · have hadj : G.Adj b v := hiv.resolve_left h
      exact ⟨[σ.slot b v], mvP_slot σ hadj, trivial, by simp⟩
  set A := setA G P with hAdef
  set W := witA σ b (16 * r) ∪ witB σ P i (16 * r) with hWdef
  set S := S1 σ P i with hSdef
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [← hu₀pos, mthVisit_avgL σ b A (8 * r) u₀ m hm]
  -- pointwise: Markov on `𝒮₁` and the union bound over the witnesses
  have hpt : ∀ ω : List (Fin (d + 1)), ω.length = 8 * r →
      (if m ≤ nVis σ b A (traj σ b u₀ ω) then (1 : ℝ) else 0) ≤
        (1 / (m : ℝ)) * ∑ τ ∈ S, ((traj σ b u₀ ω).count τ : ℝ) +
          ∑ ρ ∈ W, (if ∃ w ∈ traj σ b u₀ ω, ρ.tail <:+ w then (1 : ℝ) else 0) := by
    intro ω hω
    have hS0 : 0 ≤ (1 / (m : ℝ)) * ∑ τ ∈ S, ((traj σ b u₀ ω).count τ : ℝ) := by positivity
    have hW0 : 0 ≤ ∑ ρ ∈ W, (if ∃ w ∈ traj σ b u₀ ω, ρ.tail <:+ w then (1 : ℝ) else 0) :=
      Finset.sum_nonneg fun _ _ => by positivity
    by_cases hE : ∃ w ∈ traj σ b u₀ ω, wpos σ b w ∈ A ∧ w ∉ S
    · obtain ⟨w, hwL, hwA, hwS⟩ := hE
      have hwred := traj_red σ b ω hu₀red w hwL
      have hwlen := traj_length σ b ω u₀ w hwL
      rcases classify σ P i i.2 hb hwred (N₁ := 16 * r) (r' := 16 * r) (by omega) (by omega)
        hwA with h | ⟨ρ, hρ, hρs⟩
      · exact absurd h hwS
      · have h1 : (1 : ℝ) ≤ ∑ ρ ∈ W,
            (if ∃ w ∈ traj σ b u₀ ω, ρ.tail <:+ w then (1 : ℝ) else 0) := by
          have := Finset.single_le_sum (f := fun ρ =>
            (if ∃ w ∈ traj σ b u₀ ω, ρ.tail <:+ w then (1 : ℝ) else 0))
            (fun _ _ => by positivity) hρ
          rw [if_pos ⟨w, hwL, hρs⟩] at this
          exact this
        have h2 : (if m ≤ nVis σ b A (traj σ b u₀ ω) then (1 : ℝ) else 0) ≤ 1 := by
          split_ifs <;> norm_num
        linarith
    · push Not at hE
      have hcnt : nVis σ b A (traj σ b u₀ ω) ≤ ∑ τ ∈ S, (traj σ b u₀ ω).count τ := by
        unfold nVis
        rw [← countP_mem_eq_sum]
        exact List.countP_mono_left fun w hw h => by
          simp only [decide_eq_true_eq] at h ⊢; exact hE w hw h
      split_ifs with hmv
      · have hle : (m : ℝ) ≤ ∑ τ ∈ S, ((traj σ b u₀ ω).count τ : ℝ) := by
          have := hmv.trans hcnt
          exact_mod_cast this
        have : 1 ≤ (1 / (m : ℝ)) * ∑ τ ∈ S, ((traj σ b u₀ ω).count τ : ℝ) := by
          rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hm0]; linarith
        linarith
      · linarith
  refine (avgL_mono_len (8 * r) hpt).trans ?_
  rw [avgL_add, avgL_smul, avgL_sum, avgL_sum]
  -- the `𝒮₁` part
  have hS1 : (1 / (m : ℝ)) * ∑ τ ∈ S, avgL d (8 * r) (fun ω => ((traj σ b u₀ ω).count τ : ℝ)) ≤
      d / ((d : ℝ) - 1) * d * (2 * (2 * d + 1) / ((d : ℝ) - 1)) / m := by
    have h1 : ∑ τ ∈ S, avgL d (8 * r) (fun ω => ((traj σ b u₀ ω).count τ : ℝ)) ≤
        ∑ τ ∈ S, d / ((d : ℝ) - 1) * (d * (1 / (d : ℝ)) ^ τ.length) := by
      refine Finset.sum_le_sum fun τ _ => (green_bound σ b hd τ (8 * r) u₀ hu₀red).trans ?_
      exact mul_le_mul_of_nonneg_left (pow_tdist_le hd1' τ u₀ hu₀len) hc0
    rw [← Finset.mul_sum, ← Finset.mul_sum] at h1
    have h2 := S1_sum σ P i hd i.2
    have h3 : ∑ τ ∈ S, avgL d (8 * r) (fun ω => ((traj σ b u₀ ω).count τ : ℝ)) ≤
        d / ((d : ℝ) - 1) * d * (2 * (2 * d + 1) / ((d : ℝ) - 1)) := by
      refine h1.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hd0.le) hc0
    rw [div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_right h3 hm0.le
  -- the witness part
  have hW1 : ∑ ρ ∈ W, avgL d (8 * r)
      (fun ω => if ∃ w ∈ traj σ b u₀ ω, ρ.tail <:+ w then (1 : ℝ) else 0) ≤
      (d + d / ((d : ℝ) - 1) * d) * d * ∑ ρ ∈ W, (1 / (d : ℝ)) ^ ρ.length := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ρ _ => ?_
    have e1 := avgL_mono (d := d) (8 * r) (fun ω => hit_ind_le σ b ρ.tail ω u₀)
    rw [avgL_add, avgL_const] at e1
    have e2 := green_bound σ b hd ρ.tail (8 * r) u₀ hu₀red
    have e3 := pow_tdist_le hd1' ρ.tail u₀ hu₀len
    have e4 := ind_suffix_le hd1' ρ.tail u₀ hu₀len
    have e5 := pow_tail_le hd1' ρ
    have e6 : d / ((d : ℝ) - 1) * (1 / (d : ℝ)) ^ tdist ρ.tail u₀ ≤
        d / ((d : ℝ) - 1) * (d * (1 / (d : ℝ)) ^ ρ.tail.length) :=
      mul_le_mul_of_nonneg_left e3 hc0
    have e7 : (d + d / ((d : ℝ) - 1) * d) * (1 / (d : ℝ)) ^ ρ.tail.length ≤
        (d + d / ((d : ℝ) - 1) * d) * (d * (1 / (d : ℝ)) ^ ρ.length) :=
      mul_le_mul_of_nonneg_left e5 (by positivity)
    nlinarith
  have hWsum : ∑ ρ ∈ W, (1 / (d : ℝ)) ^ ρ.length ≤ (((d : ℝ) + 1) / d + 1) * wkW G d P i r := by
    have hu : ∑ ρ ∈ W, (1 / (d : ℝ)) ^ ρ.length ≤
        ∑ ρ ∈ witA σ b (16 * r), (1 / (d : ℝ)) ^ ρ.length +
          ∑ ρ ∈ witB σ P i (16 * r), (1 / (d : ℝ)) ^ ρ.length := by
      rw [hWdef, ← Finset.sum_union_inter]
      have : 0 ≤ ∑ ρ ∈ witA σ b (16 * r) ∩ witB σ P i (16 * r), (1 / (d : ℝ)) ^ ρ.length :=
        Finset.sum_nonneg fun _ _ => by positivity
      linarith
    have hA' := witA_sum σ b hd1' (16 * r)
    have hB' := witB_sum σ P i hd1' i.2 (16 * r)
    have hretW0 : ∀ (h : Fin P.length), 0 ≤ retW G d P h (P.get h) (16 * r) := fun h => by
      rw [retW_eq_sum]; exact Finset.sum_nonneg fun γ _ => wd_nonneg d γ
    have hfail0 : ∀ (h : Fin P.length), 0 ≤ failProb G d (16 * r) (P.get h) :=
      fun h => failProb_nonneg hd1' hdeg _ _
    have hwk : wkW G d P i r = ∑ h : Fin P.length, ((d : ℝ)⁻¹) ^ (Int.natAbs ((h : ℤ) - i)) *
        (failProb G d (16 * r) (P.get h) + retW G d P h (P.get h) (16 * r)) := rfl
    have hF : failProb G d (16 * r) b ≤ wkW G d P i r := by
      rw [hwk]
      have := Finset.single_le_sum (f := fun h : Fin P.length =>
        ((d : ℝ)⁻¹) ^ (Int.natAbs ((h : ℤ) - i)) *
          (failProb G d (16 * r) (P.get h) + retW G d P h (P.get h) (16 * r)))
        (fun h _ => mul_nonneg (by positivity) (add_nonneg (hfail0 h) (hretW0 h)))
        (Finset.mem_univ i)
      simp only [sub_self, Int.natAbs_zero, pow_zero, one_mul] at this
      linarith [hretW0 i]
    have hR : ∑ h : Fin P.length, ((d : ℝ)⁻¹) ^ (Int.natAbs ((h : ℤ) - i)) *
        retW G d P h (P.get h) (16 * r) ≤ wkW G d P i r := by
      rw [hwk]
      refine Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith [hfail0 h]
    have hfr : ((d : ℝ) + 1) / d * failProb G d (16 * r) b ≤ ((d : ℝ) + 1) / d * wkW G d P i r :=
      mul_le_mul_of_nonneg_left hF (by positivity)
    nlinarith
  have hW2 : (d + d / ((d : ℝ) - 1) * d) * d * ∑ ρ ∈ W, (1 / (d : ℝ)) ^ ρ.length ≤
      (d + d / ((d : ℝ) - 1) * d) * d * ((((d : ℝ) + 1) / d + 1) * wkW G d P i r) :=
    mul_le_mul_of_nonneg_left hWsum (by positivity)
  have : (d + d / ((d : ℝ) - 1) * d) * d * ((((d : ℝ) + 1) / d + 1) * wkW G d P i r) =
      (d + d / ((d : ℝ) - 1) * d) * d * (((d : ℝ) + 1) / d + 1) * wkW G d P i (2 ^ k) := by
    rw [hrdef]; ring
  linarith
end SCTransport
end CritFPTAS
