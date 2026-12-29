import CritFPTAS.SCClkSibBasic
import CritFPTAS.CycleSumBound
import CritFPTAS.AHULocal
import CritFPTAS.scclkrowsN_potLe_ball
import CritFPTAS.SCForestCoreBase

/-!
# scclksib node `c35_path` ([C35-PATH]): proof

Frozen statement: `SCClkSibNodes.lean` (`N.c35_path`), conclusion `C35Stmt d`
(`SCClkSibDefs.lean`). No `may_assume` hypotheses. Node-file convention (report §12.1): namespace
`CritFPTAS.SCClkSib.NP`, theorem `NP.c35_path` with the frozen signature; `NP.c35_path_proof` is the
same theorem under the name requested by the prover task; helpers prefixed `c35_`.

Source (clocks.md §9): "Take `j>R` and a shortest path of length at most `R` from `v_j` to `y`.
Follow its initial steps that run backwards along the actual walk, arriving at `v_l` with
`j−R ≤ l ≤ j`. The rest, of length `0≤h≤R`, starts nonreversingly from there if nonempty. If it hits
any earlier vertex of the prefix through `l`, then `J_l^b(R)=1`. If it survives and `y` belongs to a
cycle of length at most `M`, continue around that cycle in an orientation not reversing the last
step. This gives `J_l^b(R+M)=1`. Otherwise `D(y)=D_{>M}(y)≤d^hμ_{l,h}`, since the specified
continuation occurs with probability `d^{-h}`. The multiplicities at each `l` are bounded in terms of
`d,R`, as are the contributions of `j≤R`. Thus (C35) … In particular `C_R` here is independent of
`M`".

## Proof (pathwise, on the letter model)

* **Non-backtracking walks** (`c35NB p q`: no step of `q` returns to the vertex it came from, the
  first step not to the arrival marker `p`; `c35LastPred`): paths are non-backtracking from any
  marker off their support (`c35NB_of_path_notMem`), or whose first step avoids the marker
  (`c35NB_cons_path`); a path of length `≥ 2` is non-backtracking from its own end
  (`c35NB_end_path`); concatenation (`c35NB_append`).
* **[FAIL]** (`c35_fail`): from a bare-live word, a non-backtracking `G[S]`-walk whose new vertices
  are *not* distinct and unvisited is followed letter by letter (`slot_cover` gives each slot; the
  letter `(id, j)` selects slot `j`) until the first repeated vertex, where the bare walk fails:
  `¬ AllLive (|q|)`, i.e. `J^b(|q|) = 1`.
* **[FRESH]** (`c35_fresh`): a non-backtracking walk of distinct unvisited vertices is the
  specified continuation; each slot is selected with probability `1/d`
  (`DirectedProblem.avgL_slot_ind`), so `condE F |q| ≥ d^{-|q|} · F(end)` for `F ≥ 0`.
* **[FWD]** (`c35_fwd`): at `v_l`, the rest path `q` (nonreversing first step, `|q| ≤ a`): not
  fresh ⇒ `J^b_l(a+M) = 1` ([FAIL], `bareClose_mono`); fresh and `y` on a cycle of length `≤ M`
  ⇒ continue around the cycle (`u ∼ y`, path `π : u → y`, `2 ≤ |π| < M`): in the orientation
  `y → u → π` if the arrival marker at `y` is not `u`, otherwise back along `π.reverse` to the
  visited `u`; [FAIL] gives `J^b_l(a+M) = 1`; then `D(y) ≤ 3/4 ≤ d^a X_l`
  (`cycleSum_le_three_quarters`). Otherwise `D(y) = D_{>M}(y)` (`c35_cycleSum_eq_Dgt`) and [FRESH]
  with `F = Y` gives `D(y) ≤ d^h μ_{l,h} ≤ d^a X_l`, where
  `X_l = J^b_l(a+M) + Σ_{h ≤ a} μ_{l,h}` (`c35X`).
* **[KEY]** (`c35_key`, induction on the shortest path): while the path steps back to the arrival
  vertex, move to the previous prefix (`c35_back`); at the first nonreversing step (or at the end)
  apply [FWD]. Result: `D(y) ≤ d^a X_s(P_s)` for a live prefix `s ∈ [j − a, j]`.
* **Assembly**: `cumSum_eq_sum` on both sides, `|ball_a| ≤ (d+2)^a` (`c35_ball_card`, from
  `SCClkRows.NP.potLe_ball_zero_le`/`potLe_ball_succ_le`), each `s` is charged by at most `a+1`
  values of `j` (`c35_shift_sum`). `K = (d+2)^a d^a (a+1)` does not depend on `M`; the constant
  term `K` of the statement is not even needed (the contributions of `j ≤ a` need no separate
  treatment here: the back steps stop at the root, whose slots cover all its `G[S]`-neighbours).

Reused (root): `SCGreen.bare_path_mass_spec` (bare-walk invariants), `SCGreen.wpre`,
`SCGreen.barePath_wpre_self`, `SCGreen.barePath_wpre_tail`, `SCGreen.class_supermart_wpre_wpre`,
`SCForest.N.core_of_f10_aux.cumSum_eq_sum`, `DirectedProblem.bareRun_ext`,
`DirectedProblem.bdc_step` (ScaleDampCycle), `AH.bareClose_mono`,
`DirectedProblem.avgL_slot_ind`, `DirectedProblem.slot_cover`, `slot_adj`, `GS_degree_le`,
`DeletionTree.am_avgL_mono`/`am_avgL_smul`, `s1_condE_mono`, `s1_condE_zero`,
`cycleSum_le_three_quarters`, `SCClkRows.NP.potLe_ball_zero_le`, `SCClkRows.NP.potLe_ball_succ_le`,
`Walks.greenTail_nonneg`; CLOCKS-SIB `sib_cycleSum_nonneg`, `bareCloseInd_nonneg'`; Mathlib
`Walk.bypass`, `bypass_isPath`, `length_bypass_le`, `cons_isPath_iff`, `IsPath.reverse`,
`support_append`, `cons_tail_support`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkSib
namespace NP

open Finset SimpleGraph SCClkRows

/-! ## Non-backtracking walks -/

section walk

variable {V : Type*} {G : SimpleGraph V}

/-- A walk is **non-backtracking from the arrival marker `p`**: its first step does not go to `p`,
and no later step returns to the vertex it came from. -/
def c35NB : ∀ {a b : V}, Option V → G.Walk a b → Prop
  | _, _, _, Walk.nil => True
  | a, _, p, Walk.cons (v := x) _ q => p ≠ some x ∧ c35NB (some a) q

/-- The arrival marker at the end of a walk started with marker `p`. -/
def c35LastPred : ∀ {a b : V}, Option V → G.Walk a b → Option V
  | _, _, p, Walk.nil => p
  | a, _, _, Walk.cons _ q => c35LastPred (some a) q

theorem c35NB_append {a b c : V} (q₁ : G.Walk a b) (q₂ : G.Walk b c) (p : Option V)
    (h₁ : c35NB p q₁) (h₂ : c35NB (c35LastPred p q₁) q₂) : c35NB p (q₁.append q₂) := by
  induction q₁ generalizing p with
  | nil => exact h₂
  | cons h q ih =>
    rw [Walk.cons_append]
    exact ⟨h₁.1, ih q₂ _ h₁.2 h₂⟩

theorem c35LastPred_mem {a b : V} (q : G.Walk a b) (p : Option V) (u : V)
    (h : c35LastPred p q = some u) : p = some u ∨ u ∈ q.support := by
  induction q generalizing p with
  | nil => exact Or.inl h
  | @cons a x b hadj q ih =>
    right
    rcases ih (some a) h with h' | h'
    · rw [Option.some.injEq] at h'
      subst h'
      simp
    · simp [h']

theorem c35NB_of_path_notMem {a b : V} (q : G.Walk a b) (hq : q.IsPath) (z : V)
    (hz : z ∉ q.support) : c35NB (some z) q := by
  induction q generalizing z with
  | nil => trivial
  | @cons a x b hadj q ih =>
    rw [Walk.cons_isPath_iff] at hq
    refine ⟨fun h => hz ?_, ih hq.1 a hq.2⟩
    rw [Option.some.injEq] at h
    subst h
    simp

theorem c35NB_cons_path {a x b : V} (h : G.Adj a x) (q : G.Walk x b)
    (hq : (Walk.cons h q).IsPath) (p : Option V) (hp : p ≠ some x) : c35NB p (Walk.cons h q) := by
  rw [Walk.cons_isPath_iff] at hq
  exact ⟨hp, c35NB_of_path_notMem q hq.1 a hq.2⟩

theorem c35NB_end_path {a b : V} (q : G.Walk a b) (hq : q.IsPath) (hl : 2 ≤ q.length) :
    c35NB (some b) q := by
  cases q with
  | nil => simp at hl
  | @cons _ x _ h q' =>
    have hq' := (Walk.cons_isPath_iff h q').1 hq
    refine ⟨fun hb => ?_, c35NB_of_path_notMem q' hq'.1 _ hq'.2⟩
    rw [Option.some.injEq] at hb
    subst hb
    cases q' with
    | nil => simp at hl
    | @cons _ y _ h' q'' =>
      have := (Walk.cons_isPath_iff h' q'').1 hq'.1
      exact this.2 q''.end_mem_support

end walk

/-! ## Bare-walk steps -/

section bare

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

theorem c35_cur_mem {t : ℕ} (u : Word d t) (bs : BareState V) (hb : P.bareRun u = some bs) :
    bs.cur ∈ bs.visited := by
  obtain ⟨-, -, hhead, hvis, -, -⟩ := SCGreen.bare_path_mass_spec P u bs hb
  exact (hvis bs.cur).2 (List.mem_of_mem_head? hhead)

theorem c35_pred_mem {t : ℕ} (u : Word d t) (bs : BareState V) (hb : P.bareRun u = some bs)
    (x : V) (hx : bs.pred = some x) : x ∈ bs.visited :=
  ((SCGreen.bare_path_mass_spec P u bs hb).2.2.2.2.2 x hx).2

/-- A forward slot holds every `G[S]`-neighbour other than the arrival vertex. -/
theorem c35_slot {t : ℕ} (u : Word d t) (bs : BareState V) (hb : P.bareRun u = some bs) {x : V}
    (hadj : P.GS.Adj bs.cur x) (hp : bs.pred ≠ some x) : ∃ j, P.slots bs.cur bs.pred j = some x := by
  obtain ⟨-, -, -, -, hnone, hsome⟩ := SCGreen.bare_path_mass_spec P u bs hb
  exact P.slot_cover bs.cur bs.pred x hadj.2.2 hadj.1 hp hnone (fun y hy => (hsome y hy).1)

theorem c35_step {t : ℕ} (u : Word d t) (bs : BareState V) (hb : P.bareRun u = some bs) {j : Fin d}
    {x : V} (hj : P.slots bs.cur bs.pred j = some x) (hxS : x ∈ P.S) (hxv : x ∉ bs.visited)
    (ℓ : Letter d) (hℓ : ℓ.1 ℓ.2 = j) :
    P.bareRun (ext u ℓ) = some ⟨insert x bs.visited, x, some bs.cur⟩ := by
  rw [P.bareRun_ext, hb]
  simp [DirectedProblem.bareStep, hℓ, hj, hxS, hxv]

theorem c35_step_fail {t : ℕ} (u : Word d t) (bs : BareState V) (hb : P.bareRun u = some bs)
    {j : Fin d} {x : V} (hj : P.slots bs.cur bs.pred j = some x) (hxv : x ∈ bs.visited)
    (ℓ : Letter d) (hℓ : ℓ.1 ℓ.2 = j) : ¬ P.bareLiveP (t + 1) (ext u ℓ) := by
  have h : P.bareRun (ext u ℓ) = none := by
    rw [P.bareRun_ext, hb]
    simp [DirectedProblem.bareStep, hℓ, hj, hxv]
  simp [DirectedProblem.bareLiveP, h]

/-- At length `0` the arrival marker is empty. -/
theorem c35_pred_zero (u : Word d 0) (bs : BareState V) (hb : P.bareRun u = some bs) :
    bs.pred = none := by
  have h : P.bareRun u = some ⟨{P.root}, P.root, none⟩ := rfl
  rw [h, Option.some.injEq] at hb
  rw [← hb]

/-- The arrival vertex is the current vertex of the previous prefix. -/
theorem c35_back {t : ℕ} (u : Word d (t + 1)) (bs : BareState V) (hb : P.bareRun u = some bs)
    (x : V) (hx : bs.pred = some x) :
    ∃ bs0 : BareState V, P.bareRun (Fin.tail u) = some bs0 ∧ bs0.cur = x := by
  have h' : (P.bareRun (Fin.tail u)).bind (fun bs => P.bareStep bs (u 0)) = some bs := hb
  obtain ⟨bs0, hb0, hstep⟩ := Option.bind_eq_some_iff.1 h'
  refine ⟨bs0, hb0, ?_⟩
  obtain ⟨v, -, -, -, rfl⟩ := P.bdc_step hstep
  exact Option.some.inj hx

theorem c35_condE_nonneg (F : Fn d) (hF : ∀ t w, 0 ≤ F t w) (k t : ℕ) (w : Word d t) :
    0 ≤ condE F k t w := by
  have h := s1_condE_mono (F := fun _ _ => (0 : ℝ)) (G := F) 0 (fun t _ w => hF t w) k t w
    (Nat.zero_le _)
  rwa [s1_condE_zero] at h

/-- **[FAIL]** A non-backtracking `G[S]`-walk from the current vertex whose new vertices are not
distinct and unvisited is a possible bare failure within its length. -/
theorem c35_fail : ∀ {c z : V} (Q : P.GS.Walk c z) (t : ℕ) (u : Word d t) (bs : BareState V),
    P.bareRun u = some bs → bs.cur = c → c35NB bs.pred Q →
    ¬ (Q.support.tail.Nodup ∧ ∀ v ∈ Q.support.tail, v ∉ bs.visited) →
    ¬ AllLive P.bareLiveP Q.length t u := by
  intro c z Q
  induction Q with
  | nil =>
    intro t u bs _ _ _ hnf
    exact absurd ⟨List.nodup_nil, by simp⟩ hnf
  | @cons c x z hadj Q' ih =>
    intro t u bs hb hc hnb hnf hall
    subst hc
    obtain ⟨hp, hnb'⟩ := hnb
    obtain ⟨j, hj⟩ := c35_slot P u bs hb hadj hp
    have hall' : ∀ ℓ : Letter d, P.bareLiveP (t + 1) (ext u ℓ) ∧
        AllLive P.bareLiveP Q'.length (t + 1) (ext u ℓ) := by
      rw [Walk.length_cons] at hall
      exact hall
    let ℓ : Letter d := (Equiv.refl _, j)
    have hℓ : ℓ.1 ℓ.2 = j := rfl
    by_cases hx : x ∈ bs.visited
    · exact c35_step_fail P u bs hb hj hx ℓ hℓ (hall' ℓ).1
    · have hb' := c35_step P u bs hb hj hadj.2.2 hx ℓ hℓ
      refine ih (t + 1) (ext u ℓ) _ hb' rfl hnb' ?_ (hall' ℓ).2
      rintro ⟨hnd, hav⟩
      apply hnf
      rw [Walk.support_cons, List.tail_cons, (Walk.cons_tail_support Q').symm]
      refine ⟨List.nodup_cons.2 ⟨fun hm => (hav x hm) (Finset.mem_insert_self _ _), hnd⟩, ?_⟩
      intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · exact hx
      · exact fun h => hav v hv (Finset.mem_insert_of_mem h)

/-- **[FRESH]** A non-backtracking walk of distinct unvisited vertices is followed with
probability `≥ d^{-|q|}`: `condE F |q| ≥ d^{-|q|} · F(end)`. -/
theorem c35_fresh (hd : 2 ≤ d) (F : Fn d) (hF : ∀ t w, 0 ≤ F t w) (cF : ℝ) (hc0 : 0 ≤ cF) :
    ∀ {c z : V} (Q : P.GS.Walk c z),
    (∀ (t : ℕ) (u : Word d t) (bs : BareState V), P.bareRun u = some bs → bs.cur = z →
      cF ≤ F t u) →
    ∀ (t : ℕ) (u : Word d t) (bs : BareState V), P.bareRun u = some bs → bs.cur = c →
      c35NB bs.pred Q → Q.support.tail.Nodup → (∀ v ∈ Q.support.tail, v ∉ bs.visited) →
      ((d : ℝ)⁻¹) ^ Q.length * cF ≤ condE F Q.length t u := by
  intro c z Q
  induction Q with
  | nil =>
    intro hz t u bs hb hc _ _ _
    simp only [Walk.length_nil, pow_zero, one_mul]
    exact hz t u bs hb hc
  | @cons c x z hadj Q' ih =>
    intro hz t u bs hb hc hnb hnd hav
    subst hc
    obtain ⟨hp, hnb'⟩ := hnb
    obtain ⟨j, hj⟩ := c35_slot P u bs hb hadj hp
    rw [Walk.support_cons, List.tail_cons, (Walk.cons_tail_support Q').symm] at hnd hav
    have hxv : x ∉ bs.visited := hav x List.mem_cons_self
    have hnd' := List.nodup_cons.1 hnd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    set K : ℝ := ((d : ℝ)⁻¹) ^ Q'.length * cF with hK
    have hK0 : 0 ≤ K := mul_nonneg (pow_nonneg (inv_nonneg.2 hd0.le) _) hc0
    have hterm : ∀ ℓ : Letter d, K * (if ℓ.1 ℓ.2 = j then (1 : ℝ) else 0) ≤
        condE F Q'.length (t + 1) (ext u ℓ) := by
      intro ℓ
      by_cases hℓ : ℓ.1 ℓ.2 = j
      · rw [if_pos hℓ, mul_one]
        have hb' := c35_step P u bs hb hj hadj.2.2 hxv ℓ hℓ
        refine ih hz (t + 1) (ext u ℓ) _ hb' rfl hnb' hnd'.2 ?_
        intro v hv hm
        rcases Finset.mem_insert.1 hm with rfl | hm
        · exact hnd'.1 hv
        · exact hav v (List.mem_cons_of_mem _ hv) hm
      · rw [if_neg hℓ, mul_zero]
        exact c35_condE_nonneg F hF _ _ _
    have hcond : condE F (Q'.length + 1) t u =
        DeletionTree.avgL (fun ℓ => condE F Q'.length (t + 1) (ext u ℓ)) := rfl
    rw [Walk.length_cons, hcond]
    calc ((d : ℝ)⁻¹) ^ (Q'.length + 1) * cF
        = K * DeletionTree.avgL (fun ℓ : Letter d => if ℓ.1 ℓ.2 = j then (1 : ℝ) else 0) := by
          rw [DirectedProblem.avgL_slot_ind hd j, hK, pow_succ, one_div]
          ring
      _ = DeletionTree.avgL (fun ℓ : Letter d => K * (if ℓ.1 ℓ.2 = j then (1 : ℝ) else 0)) :=
          (DeletionTree.am_avgL_smul K _).symm
      _ ≤ _ := DeletionTree.am_avgL_mono hterm

end bare

/-! ## The cycle tail and the per-vertex bound -/

section fwd

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- Without a cycle of length `≤ M` through `y`, `D(y) = D_{>M}(y)`. -/
theorem c35_cycleSum_eq_Dgt (G : SimpleGraph V) [DecidableRel G.Adj] (M : ℕ) (y : V)
    (h : ¬ ∃ w', G.Adj y w' ∧ ∃ π : G.Walk w' y, π.IsPath ∧ 2 ≤ π.length ∧ π.length < max 2 M) :
    cycleSum G d y = Dgt G d M y := by
  unfold cycleSum Dgt
  congr 1
  refine Finset.sum_congr rfl fun w' hw' => ?_
  congr 1
  unfold Walks.greenTail
  congr 1
  ext π
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h2
    by_contra hlt
    exact h ⟨w', (Finset.mem_filter.1 hw').2, π.1, π.2, h2, by omega⟩
  · intro h2
    exact (le_max_left 2 M).trans h2

/-- The window functional `X_l = J^b_l(a+M) + Σ_{h ≤ a} μ_{l,h}` of (C35). -/
def c35X (a M : ℕ) : Fn d := fun t w =>
  P.bareCloseInd (a + M) t w + ∑ h ∈ range (a + 1), condE (Ygt P M) h t w

theorem c35_Ygt_nonneg (M : ℕ) (t : ℕ) (w : Word d t) : 0 ≤ Ygt P M t w := by
  unfold Ygt
  split
  · unfold Dgt
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ => mul_nonneg ?_ ?_)
    · exact inv_nonneg.2 (Nat.cast_nonneg _)
    · exact Walks.greenTail_nonneg _ _ _ _ _
  · exact le_rfl

theorem c35X_nonneg (a M : ℕ) (t : ℕ) (w : Word d t) : 0 ≤ c35X P a M t w :=
  add_nonneg (bareCloseInd_nonneg' P _ t w) (Finset.sum_nonneg fun h _ =>
    c35_condE_nonneg (Ygt P M) (c35_Ygt_nonneg P M) h t w)

/-- A bare failure possible within `a + M` steps charges `D(y) ≤ 3/4 ≤ d^a X`. -/
theorem c35_close_bound (hd : 2 ≤ d) (a M : ℕ) {t : ℕ} (u : Word d t) (y : V)
    (h : P.bareClose (a + M) u) : cycleSum P.GS d y ≤ (d : ℝ) ^ a * c35X P a M t u := by
  have hD := cycleSum_le_three_quarters d hd P.GS (fun w => P.GS_degree_le w) y
  have hJ : P.bareCloseInd (a + M) t u = 1 := by
    unfold DirectedProblem.bareCloseInd; rw [if_pos h]
  have hS : 0 ≤ ∑ h ∈ range (a + 1), condE (Ygt P M) h t u := Finset.sum_nonneg fun h _ =>
    c35_condE_nonneg (Ygt P M) (c35_Ygt_nonneg P M) h t u
  have hda : (1 : ℝ) ≤ (d : ℝ) ^ a := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ d))
  have hX : 1 ≤ c35X P a M t u := by unfold c35X; rw [hJ]; linarith
  nlinarith

/-- A walk that is not fresh after appending: its new vertex `z` of the second piece is visited or
already a new vertex of the first piece. -/
theorem c35_notFresh_append {a b c : V} (q : P.GS.Walk a b) (W : P.GS.Walk b c) (vis : Finset V)
    (z : V) (hzW : z ∈ W.support.tail) (hz : z ∈ vis ∨ z ∈ q.support.tail) :
    ¬ ((q.append W).support.tail.Nodup ∧ ∀ v ∈ (q.append W).support.tail, v ∉ vis) := by
  rintro ⟨hnd, hav⟩
  have e : (q.append W).support.tail = q.support.tail ++ W.support.tail := by
    rw [Walk.support_append, (Walk.cons_tail_support q).symm, List.cons_append, List.tail_cons,
      List.tail_cons]
  rw [e] at hnd hav
  rcases hz with hz | hz
  · exact hav z (List.mem_append_right _ hzW) hz
  · exact (List.nodup_append.1 hnd).2.2 z hz z hzW rfl

/-- **[FWD]** The per-vertex bound from a nonreversing rest path. -/
theorem c35_fwd (hd : 2 ≤ d) (a M : ℕ) (hM : 1 ≤ M) {y : V} {t : ℕ} (u : Word d t)
    (bs : BareState V) (hb : P.bareRun u = some bs) (q : P.GS.Walk bs.cur y)
    (hqa : q.length ≤ a) (hnb : c35NB bs.pred q) :
    cycleSum P.GS d y ≤ (d : ℝ) ^ a * c35X P a M t u := by
  have hcurv := c35_cur_mem P u bs hb
  -- membership of a support vertex: the start or a new vertex
  have hsupp : ∀ z ∈ q.support, z ∈ bs.visited ∨ z ∈ q.support.tail := by
    intro z hz
    rw [(Walk.cons_tail_support q).symm] at hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact Or.inl hcurv
    · exact Or.inr hz
  by_cases hfr : q.support.tail.Nodup ∧ ∀ v ∈ q.support.tail, v ∉ bs.visited
  · by_cases hcyc : ∃ w', P.GS.Adj y w' ∧ ∃ π : P.GS.Walk w' y, π.IsPath ∧ 2 ≤ π.length ∧
        π.length < max 2 M
    · obtain ⟨w', hyw, π, hπ, h2, hlt⟩ := hcyc
      apply c35_close_bound P hd a M u y
      by_cases hp1 : c35LastPred bs.pred q = some w'
      · -- back along `π.reverse` to the visited arrival vertex `w'`
        have hnbW : c35NB (c35LastPred bs.pred q) π.reverse := by
          rw [hp1]
          exact c35NB_end_path π.reverse hπ.reverse (by rw [Walk.length_reverse]; exact h2)
        have hzW : w' ∈ π.reverse.support.tail := by
          cases hr : π.reverse with
          | nil =>
            have := congrArg Walk.length hr
            rw [Walk.length_reverse, Walk.length_nil] at this
            omega
          | cons h r => simp
        have hz : w' ∈ bs.visited ∨ w' ∈ q.support.tail := by
          rcases c35LastPred_mem q bs.pred w' hp1 with h | h
          · exact Or.inl (c35_pred_mem P u bs hb w' h)
          · exact hsupp w' h
        have hf := c35_fail P (q.append π.reverse) t u bs hb rfl (c35NB_append q _ _ hnb hnbW)
          (c35_notFresh_append P q π.reverse bs.visited w' hzW hz)
        rw [Walk.length_append, Walk.length_reverse] at hf
        exact AH.bareClose_mono P (by omega) hf
      · -- around the cycle `y → w' → π → y`
        have hnbW : c35NB (c35LastPred bs.pred q) (Walk.cons hyw π) :=
          ⟨hp1, c35NB_end_path π hπ h2⟩
        have hzW : y ∈ (Walk.cons hyw π).support.tail := by
          rw [Walk.support_cons, List.tail_cons]
          exact π.end_mem_support
        have hf := c35_fail P (q.append (Walk.cons hyw π)) t u bs hb rfl
          (c35NB_append q _ _ hnb hnbW)
          (c35_notFresh_append P q _ bs.visited y hzW (hsupp y q.end_mem_support))
        rw [Walk.length_append, Walk.length_cons] at hf
        exact AH.bareClose_mono P (by omega) hf
    · -- no short cycle: `D(y) = D_{>M}(y) ≤ d^h μ_{l,h}`
      rw [c35_cycleSum_eq_Dgt P.GS M y hcyc]
      have hDg0 : 0 ≤ Dgt P.GS d M y := by
        have := c35_Ygt_nonneg P M 0 (hroot d)
        unfold Dgt
        refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ => mul_nonneg ?_ ?_)
        · exact inv_nonneg.2 (Nat.cast_nonneg _)
        · exact Walks.greenTail_nonneg _ _ _ _ _
      have hfresh := c35_fresh P hd (Ygt P M) (c35_Ygt_nonneg P M) (Dgt P.GS d M y) hDg0 q
        (fun t' u' bs' hb' hc' => by unfold Ygt; rw [hb']; dsimp only; rw [hc']) t u bs hb rfl hnb hfr.1 hfr.2
      have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
      have hdh : (0 : ℝ) < (d : ℝ) ^ q.length := pow_pos hd0 _
      have h1 : Dgt P.GS d M y ≤ (d : ℝ) ^ q.length * condE (Ygt P M) q.length t u := by
        have e : ((d : ℝ)⁻¹) ^ q.length = ((d : ℝ) ^ q.length)⁻¹ := inv_pow _ _
        rw [e] at hfresh
        rw [← div_le_iff₀' hdh]
        rwa [div_eq_inv_mul]
      have hμ0 : 0 ≤ condE (Ygt P M) q.length t u :=
        c35_condE_nonneg (Ygt P M) (c35_Ygt_nonneg P M) _ t u
      have h2 : (d : ℝ) ^ q.length ≤ (d : ℝ) ^ a :=
        pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ d)) hqa
      have h3 : condE (Ygt P M) q.length t u ≤ c35X P a M t u := by
        unfold c35X
        have hmem : q.length ∈ range (a + 1) := Finset.mem_range.2 (by omega)
        have := Finset.single_le_sum (f := fun h => condE (Ygt P M) h t u)
          (fun h _ => c35_condE_nonneg (Ygt P M) (c35_Ygt_nonneg P M) h t u) hmem
        linarith [bareCloseInd_nonneg' P (a + M) t u]
      calc Dgt P.GS d M y ≤ (d : ℝ) ^ q.length * condE (Ygt P M) q.length t u := h1
        _ ≤ (d : ℝ) ^ a * c35X P a M t u :=
          mul_le_mul h2 h3 hμ0 (pow_nonneg hd0.le _)
  · -- the rest hits the prefix
    apply c35_close_bound P hd a M u y
    have hf := c35_fail P q t u bs hb rfl hnb hfr
    exact AH.bareClose_mono P (by omega) hf

/-- **[KEY]** Back steps along the walk, then [FWD]: a live prefix `s ∈ [t − |q|, t]` with
`D(y) ≤ d^a X_s`. -/
theorem c35_key (hd : 2 ≤ d) (a M : ℕ) (hM : 1 ≤ M) : ∀ {c y : V} (q : P.GS.Walk c y) (t : ℕ)
    (u : Word d t) (bs : BareState V), P.bareRun u = some bs → bs.cur = c → q.IsPath →
    q.length ≤ a → ∃ s, ∃ hs : s ≤ t, t ≤ s + q.length ∧
      P.bareLiveP s (SCGreen.wpre u s hs) ∧
      cycleSum P.GS d y ≤ (d : ℝ) ^ a * c35X P a M s (SCGreen.wpre u s hs) := by
  intro c y q
  induction q with
  | nil =>
    intro t u bs hb hc _ _
    subst hc
    refine ⟨t, le_rfl, by simp, ?_, ?_⟩
    · rw [SCGreen.barePath_wpre_self]
      show (P.bareRun u).isSome = true
      rw [hb]; rfl
    · rw [SCGreen.barePath_wpre_self]
      exact c35_fwd P hd a M hM u bs hb Walk.nil (by simp) trivial
  | @cons c x y hadj q' ih =>
    intro t u bs hb hc hpath hlen
    subst hc
    have hpath' := ((Walk.cons_isPath_iff hadj q').1 hpath).1
    have hlen' : q'.length ≤ a := by rw [Walk.length_cons] at hlen; omega
    by_cases hpred : bs.pred = some x
    · cases t with
      | zero =>
        rw [c35_pred_zero P u bs hb] at hpred
        exact absurd hpred (by simp)
      | succ t' =>
        obtain ⟨bs0, hb0, hc0⟩ := c35_back P u bs hb x hpred
        obtain ⟨s, hs, hts, hlive, hD⟩ := ih t' (Fin.tail u) bs0 hb0 hc0 hpath' hlen'
        have e : SCGreen.wpre u s (hs.trans (Nat.le_succ t')) = SCGreen.wpre (Fin.tail u) s hs :=
          SCGreen.barePath_wpre_tail u s _ hs
        refine ⟨s, hs.trans (Nat.le_succ t'), ?_, ?_, ?_⟩
        · rw [Walk.length_cons]; omega
        · rw [e]; exact hlive
        · rw [e]; exact hD
    · refine ⟨t, le_rfl, by simp, ?_, ?_⟩
      · rw [SCGreen.barePath_wpre_self]
        show (P.bareRun u).isSome = true
        rw [hb]; rfl
      · rw [SCGreen.barePath_wpre_self]
        exact c35_fwd P hd a M hM u bs hb _ hlen
          (c35NB_cons_path hadj q' hpath bs.pred hpred)

end fwd

/-! ## Counting -/

section count

theorem c35_shift_sum (f : ℕ → ℝ) (hf : ∀ s, 0 ≤ f s) (i N : ℕ) :
    ∑ j ∈ range N, (if i ≤ j then f (j - i) else 0) ≤ ∑ s ∈ range N, f s := by
  have e : ∀ N, ∑ j ∈ range N, (if i ≤ j then f (j - i) else 0) = ∑ s ∈ range (N - i), f s := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases h : i ≤ N
      · rw [if_pos h, show N + 1 - i = (N - i) + 1 by omega, Finset.sum_range_succ]
      · rw [if_neg h, add_zero, show N + 1 - i = N - i by omega]
  rw [e N]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (Nat.sub_le N i))
    fun s _ _ => hf s

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem c35_ball_card {d : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) : ∀ (r : ℕ) (x : V),
    ((ballG G x r).card : ℝ) ≤ ((d : ℝ) + 2) ^ r := by
  have e : ∀ r x, ((ballG G x r).card : ℝ) = ballSum G (fun _ => (1 : ℝ)) r x := by
    intro r x
    unfold ballSum
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  intro r
  induction r with
  | zero =>
    intro x
    rw [e, pow_zero]
    exact SCClkRows.NP.potLe_ball_zero_le (fun _ => (1 : ℝ)) (fun _ => zero_le_one) x
  | succ r ih =>
    intro x
    rw [e]
    have h1 := SCClkRows.NP.potLe_ball_succ_le (G := G) (fun _ => (1 : ℝ)) (fun _ => zero_le_one) r x
    have h2 : ∑ z ∈ G.neighborFinset x, ballSum G (fun _ => (1 : ℝ)) r z ≤
        ∑ _z ∈ G.neighborFinset x, ((d : ℝ) + 2) ^ r :=
      Finset.sum_le_sum fun z _ => (e r z) ▸ ih z
    have h3 : ((G.neighborFinset x).card : ℝ) ≤ (d : ℝ) + 1 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact_mod_cast hdeg x
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    have h4 : (1 : ℝ) ≤ ((d : ℝ) + 2) ^ r := one_le_pow₀ (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
    have h5 : ((G.neighborFinset x).card : ℝ) * ((d : ℝ) + 2) ^ r ≤
        ((d : ℝ) + 1) * ((d : ℝ) + 2) ^ r :=
      mul_le_mul_of_nonneg_right h3 (by positivity)
    calc ballSum G (fun _ => (1 : ℝ)) (r + 1) x ≤ 1 + ((d : ℝ) + 1) * ((d : ℝ) + 2) ^ r := by
          linarith
      _ ≤ ((d : ℝ) + 2) ^ (r + 1) := by rw [pow_succ]; nlinarith

end count

/-! ## [C35-PATH] -/

/-- **[C35-PATH]** (clocks.md §9: "Take `j>R` and a shortest path of length at most `R` from `v_j`
to `y`. Follow its initial steps that run backwards along the actual walk, arriving at `v_l` with
`j−R ≤ l ≤ j`. The rest, of length `0≤h≤R`, starts nonreversingly from there if nonempty. If it
hits any earlier vertex of the prefix through `l`, then `J_l^b(R)=1`. If it survives and `y` belongs
to a cycle of length at most `M`, continue around that cycle in an orientation not reversing the last
step. This gives `J_l^b(R+M)=1`. Otherwise `D(y)=D_{>M}(y)≤d^hμ_{l,h}`, since the specified
continuation occurs with probability `d^{-h}`. The multiplicities at each `l` are bounded in terms of
`d,R`, as are the contributions of `j≤R`. Thus (C35) … In particular `C_R` here is independent of
`M`"). -/
theorem c35_path {d : ℕ} (hd : 2 ≤ d) : C35Stmt d := by
  classical
  intro a
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set B : ℝ := ((d : ℝ) + 2) ^ a with hB
  set K : ℝ := B * (d : ℝ) ^ a * ((a : ℝ) + 1) with hK
  have hB0 : 0 ≤ B := by positivity
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K, hK0, ?_⟩
  intro M hM V _ _ P N w
  set f : ℕ → ℝ := fun s => SCGreen.preVal (fun s u => if P.bareLiveP s u then
    c35X P a M s u else 0) w s with hf
  have hf0 : ∀ s, 0 ≤ f s := by
    intro s
    simp only [hf, SCGreen.preVal]
    split_ifs
    · exact c35X_nonneg P a M _ _
    · exact le_rfl
    · exact le_rfl
  have hRHS : cumSum P.bareLiveP (fun t w' => P.bareCloseInd (a + M) t w' +
      ∑ h ∈ range (a + 1), condE (Ygt P M) h t w') N w = ∑ s ∈ range N, f s := by
    rw [SCForest.N.core_of_f10_aux.cumSum_eq_sum]
    rfl
  -- the per-row bound
  have hrow : ∀ j ∈ range N, SCGreen.preVal (fun s u => if P.bareLiveP s u then
      ballD P a s u else 0) w j ≤
      B * ((d : ℝ) ^ a * ∑ i ∈ range (a + 1), (if i ≤ j then f (j - i) else 0)) := by
    intro j hj
    have hjN : j ≤ N := le_of_lt (Finset.mem_range.1 hj)
    have hR0 : 0 ≤ ∑ i ∈ range (a + 1), (if i ≤ j then f (j - i) else 0) :=
      Finset.sum_nonneg fun i _ => by split_ifs; exacts [hf0 _, le_rfl]
    unfold SCGreen.preVal
    rw [dif_pos hjN]
    dsimp only
    by_cases hlive : P.bareLiveP j (SCGreen.wpre w j hjN)
    · rw [if_pos hlive]
      obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 (show (P.bareRun (SCGreen.wpre w j hjN)).isSome
        = true from hlive)
      have hball : ballD P a j (SCGreen.wpre w j hjN) =
          ∑ y ∈ ballG P.GS bs.cur a, cycleSum P.GS d y := by
        unfold ballD curVal ballSum; rw [hbs]
      rw [hball]
      have hy : ∀ y ∈ ballG P.GS bs.cur a, cycleSum P.GS d y ≤
          (d : ℝ) ^ a * ∑ i ∈ range (a + 1), (if i ≤ j then f (j - i) else 0) := by
        intro y hy
        simp only [ballG, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        obtain ⟨p, hp⟩ := hy
        obtain ⟨s, hs, hjs, hls, hD⟩ := c35_key P hd a M hM p.bypass j _ bs hbs rfl
          p.bypass_isPath ((p.length_bypass_le_length).trans hp)
        rw [SCGreen.class_supermart_wpre_wpre] at hls hD
        have hblen := (p.length_bypass_le_length).trans hp
        have hi : j - s ∈ range (a + 1) := Finset.mem_range.2 (by omega)
        have hterm : (if j - s ≤ j then f (j - (j - s)) else 0) = c35X P a M s
            (SCGreen.wpre w s (hs.trans hjN)) := by
          rw [if_pos (Nat.sub_le j s), show j - (j - s) = s by omega]
          simp only [hf, SCGreen.preVal]
          rw [dif_pos (hs.trans hjN), if_pos hls]
        have hsingle := Finset.single_le_sum (f := fun i => if i ≤ j then f (j - i) else 0)
          (fun i _ => by split_ifs; exacts [hf0 _, le_rfl]) hi
        rw [hterm] at hsingle
        exact hD.trans (mul_le_mul_of_nonneg_left hsingle (pow_nonneg hd0.le _))
      calc ∑ y ∈ ballG P.GS bs.cur a, cycleSum P.GS d y
          ≤ ∑ _y ∈ ballG P.GS bs.cur a,
              (d : ℝ) ^ a * ∑ i ∈ range (a + 1), (if i ≤ j then f (j - i) else 0) :=
            Finset.sum_le_sum hy
        _ = ((ballG P.GS bs.cur a).card : ℝ) *
              ((d : ℝ) ^ a * ∑ i ∈ range (a + 1), (if i ≤ j then f (j - i) else 0)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ B * ((d : ℝ) ^ a * ∑ i ∈ range (a + 1), (if i ≤ j then f (j - i) else 0)) :=
            mul_le_mul_of_nonneg_right (c35_ball_card P.GS (fun v => P.GS_degree_le v) a bs.cur)
              (mul_nonneg (pow_nonneg hd0.le _) hR0)
    · rw [if_neg hlive]
      exact mul_nonneg hB0 (mul_nonneg (pow_nonneg hd0.le _) hR0)
  have hLHS : cumSum P.bareLiveP (ballD P a) N w ≤ K * ∑ s ∈ range N, f s := by
    rw [SCForest.N.core_of_f10_aux.cumSum_eq_sum]
    calc ∑ j ∈ range N, SCGreen.preVal (fun s u => if P.bareLiveP s u then
          ballD P a s u else 0) w j
        ≤ ∑ j ∈ range N, B * ((d : ℝ) ^ a *
            ∑ i ∈ range (a + 1), (if i ≤ j then f (j - i) else 0)) := Finset.sum_le_sum hrow
      _ = B * (d : ℝ) ^ a * ∑ i ∈ range (a + 1),
            ∑ j ∈ range N, (if i ≤ j then f (j - i) else 0) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          ring
      _ ≤ B * (d : ℝ) ^ a * ∑ _i ∈ range (a + 1), ∑ s ∈ range N, f s := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => c35_shift_sum f hf0 i N)
            (mul_nonneg hB0 (pow_nonneg hd0.le _))
      _ = K * ∑ s ∈ range N, f s := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hK]
          push_cast
          ring
  rw [hRHS]
  have hS0 : 0 ≤ ∑ s ∈ range N, f s := Finset.sum_nonneg fun s _ => hf0 s
  linarith

/-- The same theorem under the name requested by the prover task (type verbatim the frozen
statement `N.c35_path`). -/
theorem c35_path_proof {d : ℕ} (hd : 2 ≤ d) : C35Stmt d := c35_path hd

end NP
end SCClkSib
end CritFPTAS

#print axioms CritFPTAS.SCClkSib.NP.c35_path
#print axioms CritFPTAS.SCClkSib.NP.c35_path_proof
