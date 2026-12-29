import CriticalCounting.HardCore.Algorithm
import CriticalCounting.HardCore.History
import Mathlib.Logic.Equiv.Prod

/-!
# The hard-core algorithm: conditional end-to-end correctness

Paper, §2: the algorithm deletes vertices successively, multiplying `1 + λ ∏_i sech² Y_i` at each
deletion, where each angle `Y_i` of a neighbour is the output of a backward ridge regression over
directed histories rooted at that neighbour ("with the vertex and earlier neighbors vacant for the
directed calls").

## Records and the true live law

A record at time `t` is a padded slot word `(t, w)` with `w : Fin H → Fin d`; only the first `t`
letters matter.  The true live law gives weight `d^{-H}` to each `(t, w)` whose history is alive;
pulling through slot `k` sets letter `t` to `k` (`truePull`).  Then:

* `truePush`: the exact pushforward `(1/d) Σ_k ‖g ∘ pull_k‖²_{µ_t} = ‖g‖²_{µ_{t+1}}` (this is the
  `push` field of `RegressionRun`, now proved);
* `trueGibbs`: on live records the true angle satisfies `Y = F(C(Y ∘ pull))` exactly;
* `root_error`: for a run of the backward regression on these records with `H ≥ |S|` and
  constant time-0 tests, `|p̂_0 − p_0| ≤ H η` at the root; with the forecast at the root
  (`|p_0 − Y| ≤ δF`), the output is within `H η + δF` of the true angle.

## Assembly

* `rootChild S v i`: the directed root through port `i` of the deleted vertex `v`
  (earlier ports' neighbours erased); `cosh_sq_root`: `Z(S)/Z(S − v) = delFactor λ (angles)`.
* `hcEstimate`: the algorithm's product of deletion factors from estimated angles;
  `hcZ_eq_hcEstimate_true`: with the true angles it is exactly `Z`.
* `hardcore_algorithm_correct` (**main theorem**): if every directed root met by the algorithm is
  estimated by a regression run satisfying `RootRun` (true records, horizon `H ≥ n`, Gram matching,
  nonlinear identity and forecast hypotheses packed in `RegressionRun`, forecast accuracy `δF` at
  the root, `H η ≤ ε₁`), then `|log Ẑ − log Z(G)| ≤ 2 n (d + 1) (ε₁ + δF)`.

The analytic inputs (Gram matching, the empirical nonlinear identity, the forecast estimate) remain
hypotheses; see the README for their status.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting

open Finset Real

/-! ### Updating one coordinate is `d`-to-`1` -/

lemma sum_sum_update {H d : ℕ} (f : (Fin H → Fin d) → ℝ) (j : Fin H) :
    ∑ w : Fin H → Fin d, ∑ k : Fin d, f (Function.update w j k) = d * ∑ w, f w := by
  classical
  let e := Equiv.piSplitAt j (fun _ : Fin H => Fin d)
  have hupd : ∀ w k, Function.update w j k = e.symm (k, (e w).2) := by
    intro w k
    funext i
    by_cases h : i = j
    · subst h; simp [e, Equiv.piSplitAt]
    · simp [e, Equiv.piSplitAt, Function.update, h]
  calc ∑ w, ∑ k, f (Function.update w j k) = ∑ w, ∑ k, f (e.symm (k, (e w).2)) := by
        simp_rw [hupd]
    _ = ∑ p : Fin d × ({i // i ≠ j} → Fin d), ∑ k, f (e.symm (k, p.2)) :=
        Fintype.sum_equiv e _ _ (fun w => rfl)
    _ = ∑ _a : Fin d, ∑ r : {i // i ≠ j} → Fin d, ∑ k, f (e.symm (k, r)) :=
        Fintype.sum_prod_type _
    _ = d * ∑ r : {i // i ≠ j} → Fin d, ∑ k, f (e.symm (k, r)) := by
        rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = d * ∑ p : Fin d × ({i // i ≠ j} → Fin d), f (e.symm p) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
    _ = d * ∑ w, f w := by
        congr 1; exact Fintype.sum_equiv e.symm _ _ (fun p => rfl)

/-! ### Records -/

/-- Records: a time `t ≤ H` and a padded slot word. -/
abbrev Rec (H d : ℕ) := Fin (H + 1) × (Fin H → Fin d)

/-- The first `t` letters of a padded word. -/
def pre {H d : ℕ} (w : Fin H → Fin d) (t : ℕ) (ht : t ≤ H) : Fin t → Fin d :=
  fun i => w ⟨i, lt_of_lt_of_le i.2 ht⟩

lemma pre_update_snoc {H d : ℕ} (w : Fin H → Fin d) (t : ℕ) (ht : t < H) (k : Fin d) :
    pre (Function.update w ⟨t, ht⟩ k) (t + 1) ht = Fin.snoc (pre w t ht.le) k := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [pre, Fin.snoc_last]
  · have hne : (⟨(i : ℕ), lt_of_lt_of_le (Fin.castSucc i).2 ht⟩ : Fin H) ≠ ⟨t, ht⟩ := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp only [pre, Fin.snoc_castSucc, Fin.val_castSucc]
    rw [Function.update_of_ne hne]

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

namespace PortNumbering

variable (P : PortNumbering G d)

/-- The state of the history of a record (`none` if dead). -/
def recState (s : HState V d) (H : ℕ) (ω : Rec H d) : Option (HState V d) :=
  P.runF s ω.1 (pre ω.2 ω.1 (Nat.lt_succ_iff.mp ω.1.2))

/-- The true live law at time `t`. -/
def trueLaw (s : HState V d) (H : ℕ) (t : ℕ) (ω : Rec H d) : ℝ :=
  if (ω.1 : ℕ) = t ∧ (P.recState s H ω).isSome then ((d : ℝ)⁻¹) ^ H else 0

/-- Pulling a record through slot `k`: set letter `t` to `k`; `none` if the child is dead or the
horizon is reached. -/
def truePull (s : HState V d) (H : ℕ) (ω : Rec H d) (k : Fin d) : Option (Rec H d) :=
  if h : (ω.1 : ℕ) < H then
    if (P.recState s H (⟨ω.1 + 1, by omega⟩, Function.update ω.2 ⟨ω.1, h⟩ k)).isSome then
      some (⟨ω.1 + 1, by omega⟩, Function.update ω.2 ⟨ω.1, h⟩ k)
    else none
  else none

variable (G) in
/-- The true angle of a record. -/
def Yrec (lam : ℝ) (s : HState V d) (H : ℕ) (ω : Rec H d) : ℝ :=
  stAngle G lam (P.recState s H ω)

lemma recState_succ (s : HState V d) (H : ℕ) {t : ℕ} (ht : t < H) (w : Fin H → Fin d)
    (k : Fin d) :
    P.recState s H (⟨t + 1, by omega⟩, Function.update w ⟨t, ht⟩ k)
      = (P.recState s H (⟨t, by omega⟩, w)).bind fun s' => P.child s' k := by
  simp only [recState]
  rw [pre_update_snoc w t ht k, runF_snoc]

lemma trueLaw_nonneg (s : HState V d) (H t : ℕ) (ω : Rec H d) : 0 ≤ P.trueLaw s H t ω := by
  unfold trueLaw; split_ifs <;> positivity

/-- Sums against the time-`t` law only see time-`t` records. -/
lemma sum_trueLaw_slice (s : HState V d) (H t : ℕ) (ht : t ≤ H) (F : Rec H d → ℝ) :
    ∑ ω, P.trueLaw s H t ω * F ω
      = ∑ w : Fin H → Fin d, P.trueLaw s H t (⟨t, by omega⟩, w) * F (⟨t, by omega⟩, w) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_single (⟨t, by omega⟩ : Fin (H + 1)) (fun b _ hb => ?_)
    (fun h => absurd (mem_univ _) h)
  refine Finset.sum_eq_zero fun w _ => ?_
  have : (b : ℕ) ≠ t := fun h => hb (Fin.ext h)
  simp [trueLaw, this]

/-- **Exact pushforward of the live law** through the slots. -/
theorem truePush (hd : 1 ≤ d) (s : HState V d) (H : ℕ) {t : ℕ} (ht : t < H) (g : Rec H d → ℝ) :
    pullSq (P.trueLaw s H t) (P.truePull s H) g = wnorm (P.trueLaw s H (t + 1)) g ^ 2 := by
  have hnn := P.trueLaw_nonneg s H
  unfold pullSq
  simp_rw [wnorm_sq (hnn t), wnorm_sq (hnn (t + 1))]
  -- Φ w' = µ_{t+1}(t+1, w') g(t+1, w')²
  set Φ : (Fin H → Fin d) → ℝ := fun w' =>
    P.trueLaw s H (t + 1) (⟨t + 1, by omega⟩, w') * g (⟨t + 1, by omega⟩, w') ^ 2 with hΦ
  have hterm : ∀ (k : Fin d) (w : Fin H → Fin d),
      P.trueLaw s H t (⟨t, by omega⟩, w) * pullFn (P.truePull s H) g k (⟨t, by omega⟩, w) ^ 2
        = Φ (Function.update w ⟨t, ht⟩ k) := by
    intro k w
    have hrs := P.recState_succ s H ht w k
    have hpull : pullFn (P.truePull s H) g k (⟨t, by omega⟩, w)
        = if (P.recState s H (⟨t + 1, by omega⟩, Function.update w ⟨t, ht⟩ k)).isSome then
            g (⟨t + 1, by omega⟩, Function.update w ⟨t, ht⟩ k) else 0 := by
      simp only [pullFn, truePull]
      rw [dif_pos (show ((⟨t, by omega⟩ : Fin (H + 1)) : ℕ) < H from ht)]
      split_ifs <;> rfl
    rw [hpull]
    by_cases hlive : (P.recState s H (⟨t + 1, by omega⟩, Function.update w ⟨t, ht⟩ k)).isSome
    · rw [if_pos hlive]
      have hlive0 : (P.recState s H (⟨t, by omega⟩, w)).isSome := by
        rw [hrs] at hlive
        rcases h0 : P.recState s H (⟨t, by omega⟩, w) with _ | s0
        · rw [h0] at hlive; simp at hlive
        · rfl
      simp [hΦ, trueLaw, hlive, hlive0]
    · rw [if_neg hlive]
      have h0 : P.trueLaw s H (t + 1) (⟨t + 1, by omega⟩, Function.update w ⟨t, ht⟩ k) = 0 := by
        unfold trueLaw; rw [if_neg]; rintro ⟨-, h⟩; exact hlive h
      simp only [hΦ, h0]; ring
  have hL : ∀ k : Fin d, ∑ ω, P.trueLaw s H t ω * pullFn (P.truePull s H) g k ω ^ 2
      = ∑ w, Φ (Function.update w ⟨t, ht⟩ k) := by
    intro k
    rw [P.sum_trueLaw_slice s H t ht.le (fun ω => pullFn (P.truePull s H) g k ω ^ 2)]
    exact Finset.sum_congr rfl fun w _ => hterm k w
  simp_rw [hL]
  rw [Finset.sum_comm, sum_sum_update Φ ⟨t, ht⟩,
    P.sum_trueLaw_slice s H (t + 1) ht (fun ω => g ω ^ 2)]
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  field_simp
  rfl

lemma stAngle_mem (hd : 2 ≤ d) {o : Option (HState V d)} (ho : ∀ s', o = some s' → P.Good s') :
    0 ≤ stAngle G (lamC d) o ∧ stAngle G (lamC d) o ≤ 2 := by
  rcases o with _ | s'
  · simp [stAngle]
  · simp only [stAngle]
    rw [P.gibbs (lamC_pos hd).le (ho s' rfl)]
    exact ⟨(angF_mem_Ico hd _).1, (angF_mem_Ico hd _).2.le⟩

lemma clip02_of_mem {x : ℝ} (h : 0 ≤ x ∧ x ≤ 2) : clip02 x = x := by
  unfold clip02; rw [min_eq_left h.2, max_eq_right h.1]

/-- **The exact recursion on live records**: `Y = F(C(Y ∘ pull))`. -/
theorem trueGibbs (hd : 2 ≤ d) {s : HState V d} (hs : P.Good s) (H : ℕ) {ω : Rec H d}
    (ht : (ω.1 : ℕ) < H) {st : HState V d} (hst : P.recState s H ω = some st) :
    P.Yrec G (lamC d) s H ω = response d (P.truePull s H) (P.Yrec G (lamC d) s H) ω := by
  obtain ⟨⟨t, htH⟩, w⟩ := ω
  have ht' : t < H := ht
  have hgood : P.Good st := P.runF_good hs _ _ hst
  simp only [Yrec, hst, stAngle]
  rw [P.gibbs (lamC_pos hd).le hgood, response]
  congr 1
  funext k
  have hrs := P.recState_succ s H (t := t) ht' w k
  have hchild : P.recState s H (⟨t + 1, by omega⟩, Function.update w ⟨t, ht⟩ k) = P.child st k := by
    rw [hrs]; exact congrArg (fun o => o.bind fun s' => P.child s' k) hst
  have hval : pullFn (P.truePull s H) (P.Yrec G (lamC d) s H) k (⟨t, htH⟩, w)
      = stAngle G (lamC d) (P.child st k) := by
    simp only [pullFn, truePull]
    rw [dif_pos ht']
    rcases hc : P.child st k with _ | s'
    · rw [if_neg (by rw [hchild, hc]; simp)]; rfl
    · rw [if_pos (by rw [hchild, hc]; rfl)]
      simp only [Yrec, hchild, hc]
  rw [hval, clip02_of_mem (P.stAngle_mem hd fun s' h => P.child_good h)]

/-- No live record at depth `H ≥ |S|`. -/
lemma trueLaw_eq_zero_of_card_le {s : HState V d} (hs : P.Good s) {H : ℕ} (hH : s.S.card ≤ H)
    (ω : Rec H d) : P.trueLaw s H H ω = 0 := by
  unfold trueLaw
  rw [if_neg]
  rintro ⟨hω, hlive⟩
  rcases h : P.recState s H ω with _ | st
  · rw [h] at hlive; simp at hlive
  · have := P.runF_lt_card hs h
    omega

/-- The root record. -/
def ω0 (hd : 1 ≤ d) (H : ℕ) : Rec H d := (0, fun _ => ⟨0, by omega⟩)

/-- **Root error of a run on the true records.** -/
theorem root_error {ι : Type*} [Fintype ι] (hd : 2 ≤ d) {s : HState V d} (hs : P.Good s)
    {H : ℕ} (hH : s.S.card ≤ H) (R : RegressionRun d (Rec H d) ι) (hRH : R.H = H)
    (hμ : R.μ = P.trueLaw s H) (hφ0 : ∀ a w w', R.φ 0 a (0, w) = R.φ 0 a (0, w'))
    (hδ : 0 ≤ R.δr) :
    |R.phat 0 (ω0 (by omega) H) - R.pF 0 (ω0 (by omega) H)| ≤ H * R.eta := by
  have h := R.err_root_of_dead hd hδ (by rw [hμ, hRH]; exact P.trueLaw_eq_zero_of_card_le hs hH)
  rw [hRH] at h
  refine le_trans (le_of_eq ?_) h
  -- `err 0` is the absolute difference at the root
  set D : Rec H d → ℝ := fun ω => R.phat 0 ω - R.pF 0 ω with hD
  have hconst : ∀ w, D (0, w) = D (ω0 (by omega) H) := by
    intro w
    simp only [hD, RegressionRun.phat, RegressionRun.pF, fit, ω0, hφ0 _ w (fun _ => ⟨0, by omega⟩)]
  have hlive : ∀ w, (P.recState s H (0, w)).isSome := fun w => by simp [recState, runF]
  unfold RegressionRun.err
  rw [hμ, wnorm, ← sqrt_sq_eq_abs]
  congr 1
  rw [P.sum_trueLaw_slice s H 0 (Nat.zero_le _) (fun ω => (R.phat 0 ω - R.pF 0 ω) ^ 2)]
  have hw : ∀ w : Fin H → Fin d, P.trueLaw s H 0 (⟨0, by omega⟩, w)
      * (R.phat 0 (⟨0, by omega⟩, w) - R.pF 0 (⟨0, by omega⟩, w)) ^ 2
      = ((d : ℝ)⁻¹) ^ H * D (ω0 (by omega) H) ^ 2 := by
    intro w
    have h1 := hconst w
    simp only [hD] at h1
    have h0 : (⟨0, by omega⟩ : Fin (H + 1)) = 0 := rfl
    simp only [trueLaw, true_and, h0, hlive w, if_true]
    rw [h1]
  rw [Finset.sum_congr rfl fun w _ => hw w, Finset.sum_const, card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  push_cast
  rw [← mul_pow, mul_inv_cancel₀ hd0, one_pow, one_mul]

/-! ### Deletion roots -/

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma ofFn_getD_none {n : ℕ} (f : Fin n → Option V) (i : Fin n) :
    (List.ofFn f).getD i none = f i := by
  simp [List.getD_eq_getElem?_getD]

/-- The ports of a deleted vertex, in order. -/
def rootSlots (v : V) : List (Option V) := List.ofFn (P.nbr v)

/-- Alive set of the directed root through port `i` of the deleted vertex `v`. -/
def rootChildSet (S : Finset V) (v : V) (i : Fin (d + 1)) : Finset V :=
  (S.erase v) \ (((P.rootSlots v).take i).filterMap id).toFinset

/-- The directed root through port `i` of the deleted vertex `v`. -/
def rootChild (S : Finset V) (v : V) (i : Fin (d + 1)) : Option (HState V d) :=
  (P.nbr v i).bind fun u =>
    if u ∈ P.rootChildSet S v i then some ⟨P.rootChildSet S v i, u, P.backPort u v⟩ else none

theorem rootChild_good {S : Finset V} {v : V} {i : Fin (d + 1)} {s' : HState V d}
    (h : P.rootChild S v i = some s') : P.Good s' := by
  unfold rootChild at h
  rcases hu : P.nbr v i with _ | u
  · rw [hu] at h; simp at h
  · rw [hu] at h
    simp only [Option.bind_some] at h
    by_cases hmem : u ∈ P.rootChildSet S v i
    · rw [if_pos hmem] at h
      cases h
      refine ⟨hmem, fun w hw => ?_⟩
      have hadj : G.Adj v u := (P.adj_iff v u).mpr ⟨_, hu⟩
      have hback := P.nbr_backPort ((P.adj_iff u v).mp hadj.symm)
      rw [hback] at hw
      cases hw
      intro hx
      exact (mem_erase.mp (mem_sdiff.mp hx).1).1 rfl
    · rw [if_neg hmem] at h; cases h

lemma sdiff_rootSlots (S : Finset V) (v : V) :
    (S.erase v) \ ((P.rootSlots v).filterMap id).toFinset = delNbhd G S v := by
  ext y
  simp only [mem_sdiff, mem_erase, rootSlots, List.mem_toFinset, List.mem_filterMap, id,
    List.mem_ofFn, delNbhd, mem_insert, SimpleGraph.mem_neighborFinset, not_or]
  constructor
  · rintro ⟨⟨hyv, hyS⟩, hno⟩
    refine ⟨hyS, hyv, fun hadj => hno ?_⟩
    obtain ⟨i, hi⟩ := (P.adj_iff v y).mp hadj
    exact ⟨_, ⟨i, rfl⟩, hi⟩
  · rintro ⟨hyS, hyv, hnadj⟩
    refine ⟨⟨hyv, hyS⟩, ?_⟩
    rintro ⟨_, ⟨i, rfl⟩, hi⟩
    exact hnadj ((P.adj_iff v y).mpr ⟨i, hi⟩)

lemma stAngle_rootChild (lam : ℝ) (S : Finset V) (v : V) (i : Fin (d + 1)) :
    stAngle G lam (P.rootChild S v i)
      = (slotAnglesOpt G lam (S.erase v) (P.rootSlots v)).getD i 0 := by
  rw [slotAnglesOpt_getD]
  have hget : (P.rootSlots v).getD i none = P.nbr v i := ofFn_getD_none (P.nbr v) i
  rw [hget]
  unfold rootChild
  rcases P.nbr v i with _ | u
  · simp [stAngle]
  · simp only [Option.bind_some, Option.elim_some]
    by_cases hu : u ∈ P.rootChildSet S v i
    · rw [if_pos hu]; rfl
    · rw [if_neg hu]
      exact (if_neg hu).symm

/-- **The deletion factor through the ports**: `Z(S)/Z(S − v) = 1 + λ ∏_i sech² Y_i`. -/
theorem cosh_sq_root {lam : ℝ} (hlam : 0 ≤ lam) {S : Finset V} {v : V} (hv : v ∈ S) :
    cosh (hcAngle G lam S v) ^ 2
      = delFactor lam (fun i : Fin (d + 1) => stAngle G lam (P.rootChild S v i)) := by
  rw [cosh_sq_eq_delFactor_opt hlam hv (P.rootSlots v) (P.sdiff_rootSlots S v)
    (k := d + 1) (by simp [rootSlots])]
  congr 1
  funext i
  rw [P.stAngle_rootChild]

end PortNumbering

/-! ### The algorithm's product and its error -/

/-- The algorithm's estimate: delete the vertices of `l` in order, multiplying the deletion
factors built from estimated port angles `est S v`. -/
def hcEstimate (lam : ℝ) (est : Finset V → V → Fin (d + 1) → ℝ) : List V → Finset V → ℝ
  | [], _ => 1
  | v :: l, S => delFactor lam (est S v) * hcEstimate lam est l (S.erase v)

/-- The (alive set, deleted vertex) pairs met by the algorithm. -/
def steps : List V → Finset V → List (Finset V × V)
  | [], _ => []
  | v :: l, S => (S, v) :: steps l (S.erase v)

lemma hcEstimate_pos {lam : ℝ} (hlam : 0 ≤ lam) (est : Finset V → V → Fin (d + 1) → ℝ)
    (l : List V) (S : Finset V) : 0 < hcEstimate lam est l S := by
  induction l generalizing S with
  | nil => simp [hcEstimate]
  | cons v l ih => exact mul_pos (delFactor_pos hlam _) (ih _)

namespace PortNumbering

variable (P : PortNumbering G d)

/-- With the true angles the algorithm's product is exactly `Z`. -/
theorem hcZ_eq_hcEstimate_true {lam : ℝ} (hlam : 0 ≤ lam) (l : List V) (hl : l.Nodup)
    (S : Finset V) (hS : l.toFinset = S) :
    hcZ G lam S = hcEstimate lam (fun S v i => stAngle G lam (P.rootChild S v i)) l S := by
  induction l generalizing S with
  | nil =>
    simp only [List.toFinset_nil] at hS
    subst hS; simp [hcEstimate, hcZ_empty]
  | cons v l ih =>
    have hv : v ∈ S := by rw [← hS]; simp
    have hl' : l.toFinset = S.erase v := by
      rw [← hS, List.toFinset_cons, erase_insert]
      simpa using (List.nodup_cons.mp hl).1
    rw [hcEstimate, ← ih (List.nodup_cons.mp hl).2 _ hl', ← P.cosh_sq_root hlam hv,
      cosh_sq_hcAngle hlam]
    have := hcZ_pos (G := G) hlam (S.erase v)
    field_simp

end PortNumbering

/-- Errors of the estimated angles along the algorithm's steps control the log error. -/
theorem abs_log_hcEstimate_sub_le {lam : ℝ} (hlam : 0 ≤ lam)
    (est est' : Finset V → V → Fin (d + 1) → ℝ) (l : List V) (S : Finset V) {η : ℝ}
    (h : ∀ p ∈ steps l S, ∀ i, |est p.1 p.2 i - est' p.1 p.2 i| ≤ η) :
    |log (hcEstimate lam est l S) - log (hcEstimate lam est' l S)|
      ≤ 2 * l.length * (d + 1) * η := by
  induction l generalizing S with
  | nil => simp [hcEstimate]
  | cons v l ih =>
    simp only [hcEstimate]
    rw [log_mul (delFactor_pos hlam _).ne' (hcEstimate_pos hlam _ _ _).ne',
      log_mul (delFactor_pos hlam _).ne' (hcEstimate_pos hlam _ _ _).ne']
    have h1 : |log (delFactor lam (est S v)) - log (delFactor lam (est' S v))|
        ≤ 2 * (d + 1) * η := by
      refine (log_factor_lipschitz hlam (est' S v) (est S v)).trans ?_
      have : ∑ i, |est S v i - est' S v i| ≤ ∑ _i : Fin (d + 1), η :=
        Finset.sum_le_sum fun i _ => h (S, v) (by simp [steps]) i
      simp only [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      push_cast at this
      linarith
    have h2 := ih (S.erase v) fun p hp i => h p (by simp [steps, hp]) i
    have := abs_add_le (log (delFactor lam (est S v)) - log (delFactor lam (est' S v)))
      (log (hcEstimate lam est l (S.erase v)) - log (hcEstimate lam est' l (S.erase v)))
    simp only [List.length_cons]
    push_cast
    calc |log (delFactor lam (est S v)) + log (hcEstimate lam est l (S.erase v))
          - (log (delFactor lam (est' S v)) + log (hcEstimate lam est' l (S.erase v)))|
        = |(log (delFactor lam (est S v)) - log (delFactor lam (est' S v)))
          + (log (hcEstimate lam est l (S.erase v)) - log (hcEstimate lam est' l (S.erase v)))| := by
          ring_nf
      _ ≤ 2 * (d + 1) * η + 2 * l.length * (d + 1) * η := by linarith
      _ = 2 * (l.length + 1) * (d + 1) * η := by ring

/-! ### Main theorem -/

open PortNumbering

/-- Validity of a regression run at a directed root `st`: it runs on the true records of `st`
with horizon `H ≥ |S|` and constant time-0 tests, and the forecast is `δF`-accurate at the root
with `H η ≤ ε₁`.  (The Gram-matching, nonlinear-identity and forecast-comparator hypotheses are
fields of `RegressionRun` itself.) -/
structure RootRun {ι : Type*} [Fintype ι] (P : PortNumbering G d) (hd : 2 ≤ d) (H : ℕ)
    (st : HState V d) (R : RegressionRun d (Rec H d) ι) (δF ε₁ : ℝ) : Prop where
  card_le : st.S.card ≤ H
  horizon : R.H = H
  law : R.μ = P.trueLaw st H
  pull : R.pull = P.truePull st H
  const0 : ∀ a w w', R.φ 0 a (0, w) = R.φ 0 a (0, w')
  round_nonneg : 0 ≤ R.δr
  forecast_root : |R.pF 0 (ω0 (by omega) H) - hcAngle G (lamC d) st.S st.x| ≤ δF
  small : H * R.eta ≤ ε₁

/-- The algorithm's angle estimate at port `i` of the deleted vertex `v`: the root prediction of
the run attached to that directed root, `0` when the port is missing or its vertex erased. -/
def estAngle {ι : Type*} [Fintype ι] (P : PortNumbering G d) (hd : 2 ≤ d) (H : ℕ)
    (runs : Finset V → V → Fin (d + 1) → RegressionRun d (Rec H d) ι)
    (S : Finset V) (v : V) (i : Fin (d + 1)) : ℝ :=
  match P.rootChild S v i with
  | none => 0
  | some _ => (runs S v i).phat 0 (ω0 (by omega) H)

/-- **Conditional correctness of the hard-core algorithm** (paper §2, Theorem 1 for hard-core,
correctness part).  Let `l` enumerate the vertices.  If every directed root met by the algorithm
is estimated by a valid regression run (`RootRun`), then the algorithm's output
`Ẑ = hcEstimate λ_c (estAngle …) l V` satisfies `|log Ẑ − log Z(G)| ≤ 2 n (d + 1)(ε₁ + δF)`. -/
theorem hardcore_algorithm_correct {ι : Type*} [Fintype ι] (hd : 2 ≤ d)
    (P : PortNumbering G d) (l : List V) (hl : l.Nodup) (hcov : l.toFinset = univ)
    (H : ℕ) (runs : Finset V → V → Fin (d + 1) → RegressionRun d (Rec H d) ι) {δF ε₁ : ℝ}
    (hδF : 0 ≤ δF) (hε₁ : 0 ≤ ε₁)
    (hruns : ∀ p ∈ steps l univ, ∀ i st, P.rootChild p.1 p.2 i = some st →
      RootRun P hd H st (runs p.1 p.2 i) δF ε₁) :
    |log (hcEstimate (lamC d) (estAngle P hd H runs) l univ) - log (hcZ G (lamC d) univ)|
      ≤ 2 * Fintype.card V * (d + 1) * (ε₁ + δF) := by
  have hlam := (lamC_pos hd).le
  rw [P.hcZ_eq_hcEstimate_true hlam l hl univ hcov]
  have hlen : l.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hl, hcov, card_univ]
  rw [← hlen]
  apply abs_log_hcEstimate_sub_le hlam
  intro p hp i
  unfold estAngle
  rcases hc : P.rootChild p.1 p.2 i with _ | st
  · simp only [stAngle, sub_zero, abs_zero]; linarith
  · simp only [stAngle]
    have hR := hruns p hp i st hc
    have hgood := P.rootChild_good hc
    have h1 := P.root_error hd hgood hR.card_le (runs p.1 p.2 i) hR.horizon hR.law hR.const0
      hR.round_nonneg
    have h2 := hR.forecast_root
    have h3 := hR.small
    calc |(runs p.1 p.2 i).phat 0 (ω0 (by omega) H) - hcAngle G (lamC d) st.S st.x|
        ≤ |(runs p.1 p.2 i).phat 0 (ω0 (by omega) H) - (runs p.1 p.2 i).pF 0 (ω0 (by omega) H)|
          + |(runs p.1 p.2 i).pF 0 (ω0 (by omega) H) - hcAngle G (lamC d) st.S st.x| :=
          abs_sub_le _ _ _
      _ ≤ ε₁ + δF := by linarith

end CriticalCounting
