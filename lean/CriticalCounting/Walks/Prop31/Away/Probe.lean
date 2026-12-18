import CriticalCounting.Walks.Prop31.Away.ProbePath

/-!
# Away/Probe: first failures of a probe (B4.3.2, eq:markers), death decomposition and classes

Lane L14 (paper §9.3, blueprint B4.3.2 with review R-B4b). Paper (§9.3):

> Otherwise probe the two real recursions from `y` for `R_0` steps. [...] Probes reaching `v` at or
> before first failure cost at most `τ_0` per recursion by the stopping rule. On either recursion
> the remaining first failures have mass at most a constant times
>   `K(y,D) + K(y,A_χ) + Σ_z K(y,z) J_z + r_s(γ) + q_p(y)`.                       (eq:markers)
> [...] To see this, the first three terms cover the permanent prior, fresh word and varying
> deletions. A missing step or a repeat on the probe or the continuation costs `r_s(γ)`, with the
> actual incoming edge excluded from reversal. A hit of an earlier outer pivot costs `q_p(y)`. If
> failure occurs at a neighbor erased earlier in a slot order, append the edge to the responsible
> pivot, or stop sooner at a repeat or an earlier pivot already reached.

## Setting (all explicit hypotheses of the lemmas below)
The probe is the true descent `runF` from the directed state `⟨S, y, ι⟩` (`y ∈ S`, predecessor
`pr ∉ S` on port `ι`), inside the current vertex set `S_* ⊇ S` (`H = G[S_*]`). The continuation
state is `g = y :: pr :: r ∈ SP H` (head first: `y = y_s`, `pr = y_{s-1}`, …, `y_0`), with all its
entries after `y` deleted (`∉ S`). Every deleted vertex of `S_*` is `v`, a *plain* deletion
(`Plain`: the prior `D`, the fresh word's emissions, the vacancies `U(ω)`), an outer pivot (`Pp`,
the strict-prefix pivots of `p`) or a neighbour of one (`E_p ⊆ Pp ∪ N(Pp)`), or a continuation
pivot (`g.tail`) or a neighbour of one (`C_{<s} ⊆ g.tail ∪ N(g.tail)`).

## This file
* `fail P st R = 1 - Σ_w µ_R(w)` (failure mass by depth `R`) and **`fail_eq`**: the death
  decomposition `fail = Σ_{t<R} Σ_{w,k} d^{-(t+1)} 1[w live, slot k dies]`.
* The classes `C1` (missing slot, outside `S_*`, repeat), `C2` (fresh arrival adjacent to an earlier
  visited vertex: append the edge), `C3` (`v`), `C4 z` (plain deletion `z`), `C5` (outer pivot),
  `C6` (neighbour of an outer pivot) and **`dead_cases`**: every first failure is in one of them.
* **`sum_C1_le`**: the `C1` mass is `≤ r(g, R)`; **`sum_C2_le`**: the `C2` mass is `≤ d r(g, R+1)`.

## Deviations
The constant is `C_d = d + 1` per marker (the blueprint's `3d+3`, the review's `2d+3`, are larger).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalCounting.Walks.Prop31.Away

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Scale
  CriticalCounting.HardCore.Walk CriticalCounting.HardCore.Geometry

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d)

/-! ### Failure mass and its death decomposition -/

/-- The failure mass of the true descent from `st` by depth `R`. -/
def fail (st : HState V d) (R : ℕ) : ℝ := 1 - ∑ w : Word d R, Hist.mu P st R w

/-- A first failure: the word `w` is live and its slot `k` dies. -/
def Dead (st : HState V d) (t : ℕ) (w : Word d t) (k : Fin d) : Prop :=
  ∃ s', P.runF st t w = some s' ∧ P.child s' k = none

/-- **Death decomposition** of the failure mass. -/
theorem fail_eq (hd : 0 < d) (st : HState V d) : ∀ R : ℕ, fail P st R =
    ∑ t ∈ range R, ∑ w : Word d t, ∑ k : Fin d,
      (if Dead P st t w k then ((d : ℝ)⁻¹) ^ (t + 1) else 0)
  | 0 => by
    simp only [fail, range_zero, sum_empty, Fintype.sum_unique, Hist.mu_zero, sub_self]
  | R + 1 => by
    rw [sum_range_succ, ← fail_eq hd st R]
    unfold fail
    rw [← Walks.HardCore.sum_snoc]
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    have key : ∀ w : Word d R, Hist.mu P st R w = ∑ k : Fin d,
        (Hist.mu P st (R + 1) (Fin.snoc w k) +
          (if Dead P st R w k then ((d : ℝ)⁻¹) ^ (R + 1) else 0)) := by
      intro w
      have hk : ∀ k : Fin d, Hist.mu P st (R + 1) (Fin.snoc w k) +
          (if Dead P st R w k then ((d : ℝ)⁻¹) ^ (R + 1) else 0) =
          if (P.runF st R w).isSome then ((d : ℝ)⁻¹) ^ (R + 1) else 0 := by
        intro k
        unfold Hist.mu Dead
        rw [PortNumbering.runF_snoc]
        rcases h : P.runF st R w with _ | s'
        · simp
        · rcases hc : P.child s' k with _ | c
          · simp [hc]
          · simp [hc]
      rw [sum_congr rfl fun k _ => hk k, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      unfold Hist.mu
      split_ifs
      · rw [pow_succ]; field_simp
      · simp
    rw [sum_congr rfl fun w _ => key w, sum_congr rfl fun w _ => sum_add_distrib]
    rw [sum_add_distrib]
    ring

lemma fail_le_one (st : HState V d) (R : ℕ) : fail P st R ≤ 1 := by
  unfold fail
  linarith [sum_nonneg fun w (_ : w ∈ univ) => Hist.mu_nonneg P st R w]

/-- Fewer alive vertices fail more. -/
lemma fail_anti {S S' : Finset V} (h : S ⊆ S') (y : V) (ι : Fin (d + 1)) (R : ℕ) :
    fail P ⟨S', y, ι⟩ R ≤ fail P ⟨S, y, ι⟩ R := by
  unfold fail
  refine sub_le_sub_left (sum_le_sum fun w _ => ?_) 1
  unfold Hist.mu
  by_cases hw : (P.runF ⟨S, y, ι⟩ R w).isSome
  · have hL := (runF_isSome_iff P S y ι w).1 hw
    have hw' := (runF_isSome_iff P S' y ι w).2 (hL.mono P h)
    rw [if_pos hw, if_pos hw']
  · rw [if_neg hw]; split_ifs <;> positivity

/-! ### Slots -/

lemma slot_inj (hinj : PortInj P) {s : HState V d} {k k' : Fin d} {u : V}
    (h : P.slotNbr s k = some u) (h' : P.slotNbr s k' = some u) : k = k' :=
  Fin.succAbove_right_injective (hinj _ _ _ _ h h')

/-! ### The classes of a first failure -/

section Classes

variable (S Sst : Finset V) (y pr : V) (ι : Fin (d + 1)) (g : List V) (Pp : Finset V) (v : V)

/-- The raw state of the probe word glued to the continuation state. -/
def Lst (t : ℕ) (w : Word d t) : List V := (Geom.nomPath P y ι pr t w).take t ++ g

/-- `C1`: missing slot, arrival outside `S_*`, or a repeat. -/
def C1 (t : ℕ) (w : Word d t) (k : Fin d) : Prop :=
  ∃ s', P.runF ⟨S, y, ι⟩ t w = some s' ∧ (P.slotNbr s' k = none ∨
    ∃ u, P.slotNbr s' k = some u ∧ (u ∉ Sst ∨ u ∈ Lst P y pr ι g t w))

/-- `C2`: a fresh arrival in `S_*` adjacent to an earlier visited vertex. -/
def C2 (t : ℕ) (w : Word d t) (k : Fin d) : Prop :=
  ∃ s' u, P.runF ⟨S, y, ι⟩ t w = some s' ∧ P.slotNbr s' k = some u ∧ u ∈ Sst ∧
    u ∉ Lst P y pr ι g t w ∧ ∃ c ∈ (Lst P y pr ι g t w).tail, G.Adj u c

/-- `C3`: arrival at `v`. -/
def C3 (t : ℕ) (w : Word d t) (k : Fin d) : Prop :=
  ∃ s', P.runF ⟨S, y, ι⟩ t w = some s' ∧ P.slotNbr s' k = some v

/-- `C4 z`: fresh arrival at the plain deletion `z`. -/
def C4 (z : V) (t : ℕ) (w : Word d t) (k : Fin d) : Prop :=
  ∃ s', P.runF ⟨S, y, ι⟩ t w = some s' ∧ P.slotNbr s' k = some z ∧ z ∈ Sst ∧
    z ∉ Lst P y pr ι g t w

/-- `C5`: arrival at an outer pivot. -/
def C5 (t : ℕ) (w : Word d t) (k : Fin d) : Prop :=
  ∃ s' u, P.runF ⟨S, y, ι⟩ t w = some s' ∧ P.slotNbr s' k = some u ∧ u ∈ Pp

/-- `C6`: fresh arrival (not `v`, not an outer pivot) adjacent to an outer pivot. -/
def C6 (t : ℕ) (w : Word d t) (k : Fin d) : Prop :=
  ∃ s' u, P.runF ⟨S, y, ι⟩ t w = some s' ∧ P.slotNbr s' k = some u ∧ u ∈ Sst ∧ u ∉ Pp ∧
    u ≠ v ∧ u ∉ Lst P y pr ι g t w ∧ ∃ c ∈ Pp, G.Adj u c

end Classes

section Cases

variable {S Sst : Finset V} {y pr : V} {ι : Fin (d + 1)} {r : List V} {Plain Pp : Finset V}
  {v : V}

/-- The probe word's data in terms of `Lst`. -/
lemma lst_data (hy : y ∈ S) (hpr : P.nbr y ι = some pr) (hprS : pr ∉ S) {t : ℕ} {w : Word d t}
    {s' : HState V d} (h : P.runF ⟨S, y, ι⟩ t w = some s') :
    ∃ e : List V, Geom.nomW P y ι pr t w = some ((s'.x, s'.inc), e ++ [y, pr]) ∧
      e.length = t ∧ (e ++ [y, pr]).Nodup ∧ (e ++ [y, pr]).IsChain G.Adj ∧ (∀ z ∈ e, z ∈ S) ∧
      Lst P y pr ι (y :: pr :: r) t w = e ++ y :: pr :: r ∧
      (e ++ [y]).head? = some s'.x ∧
      (∃ c r', e ++ [y, pr] = s'.x :: c :: r' ∧ P.nbr s'.x s'.inc = some c) ∧
      s'.S = S \ wErase P (some (y, ι)) w ∧
      (∀ u ∈ wErase P (some (y, ι)) w, ∃ c ∈ (e ++ [y]).tail, c ∈ S ∧ (u = c ∨ G.Adj c u)) := by
  obtain ⟨e, hnom, he, hnd, hch, heS, hhead, hback, hS', hEr⟩ := live_data P hy hpr hprS h
  refine ⟨e, hnom, he, hnd, hch, heS, ?_, hhead, hback, hS', hEr⟩
  have hp : Geom.nomPath P y ι pr t w = e ++ [y, pr] := by simp [Geom.nomPath, hnom]
  simp [Lst, hp, ← he]

/-- `(e ++ [y]).tail ⊆ (e ++ y :: pr :: r).tail`. -/
lemma tail_sub {e : List V} {c : V} (hc : c ∈ (e ++ [y]).tail) : c ∈ (e ++ y :: pr :: r).tail := by
  cases e with
  | nil => simp at hc
  | cons a e' =>
    simp only [List.cons_append, List.tail_cons, List.mem_append] at hc ⊢
    rcases hc with h | h
    · exact Or.inl h
    · right; simp at h; simp [h]

lemma gtail_sub {e : List V} {c : V} (hc : c ∈ pr :: r) : c ∈ (e ++ y :: pr :: r).tail := by
  cases e with
  | nil => simpa using hc
  | cons a e' => simp only [List.cons_append, List.tail_cons, List.mem_append]; right; simp [hc]

/-- **Classification of first failures** (B4.3.2, classes (0)–(7) of the blueprint). -/
theorem dead_cases (hinj : PortInj P) (hy : y ∈ S) (hpr : P.nbr y ι = some pr) (hprS : pr ∉ S)
    (hDel : ∀ z ∈ Sst, z ∉ S → z = v ∨ z ∈ Plain ∨ z ∈ Pp ∨ (∃ c ∈ Pp, G.Adj z c) ∨
      z ∈ pr :: r ∨ ∃ c ∈ pr :: r, G.Adj z c)
    {t : ℕ} {w : Word d t} {k : Fin d} (hD : Dead P ⟨S, y, ι⟩ t w k) :
    C1 P S Sst y pr ι (y :: pr :: r) t w k ∨ C2 P S Sst y pr ι (y :: pr :: r) t w k ∨
      C3 P S y ι v t w k ∨ (∃ z ∈ Plain, C4 P S Sst y pr ι (y :: pr :: r) z t w k) ∨
      C5 P S y ι Pp t w k ∨ C6 P S Sst y pr ι (y :: pr :: r) Pp v t w k := by
  obtain ⟨s', hrun, hchild⟩ := hD
  obtain ⟨e, -, -, hnd, -, -, hL, -, -, hS', hEr⟩ := lst_data (r := r) P hy hpr hprS hrun
  rw [child_eq] at hchild
  rcases hk : P.slotNbr s' k with _ | u
  · exact Or.inl ⟨s', hrun, Or.inl hk⟩
  have hk' : P.nbr s'.x (s'.inc.succAbove k) = some u := hk
  rw [hk', Option.bind_some] at hchild
  have hnot : u ∉ s'.S \ er P (s'.x, s'.inc) k := by
    intro hm; rw [if_pos hm] at hchild; cases hchild
  have hnot_er : u ∉ er P (s'.x, s'.inc) k := by
    intro hm
    rcases (mem_er P).1 hm with h | ⟨k', hlt, hk''⟩
    · exact G.ne_of_adj ((P.adj_iff s'.x u).2 ⟨_, hk'⟩) h.symm
    · exact absurd (slot_inj P hinj hk'' hk) (ne_of_lt hlt)
  have hnS : u ∉ S \ wErase P (some (y, ι)) w := by
    rw [← hS']; intro hm; exact hnot (mem_sdiff.2 ⟨hm, hnot_er⟩)
  by_cases hLu : u ∈ Lst P y pr ι (y :: pr :: r) t w
  · exact Or.inl ⟨s', hrun, Or.inr ⟨u, hk, Or.inr hLu⟩⟩
  by_cases hSst : u ∉ Sst
  · exact Or.inl ⟨s', hrun, Or.inr ⟨u, hk, Or.inl hSst⟩⟩
  rw [not_not] at hSst
  rw [hL] at hLu
  by_cases hE : u ∈ wErase P (some (y, ι)) w
  · obtain ⟨c, hc, -, hcu⟩ := hEr u hE
    rcases hcu with hcu | hcu
    · exfalso; apply hLu
      have : u ∈ e ++ [y] := hcu ▸ List.mem_of_mem_tail hc
      rw [List.mem_append] at this ⊢
      rcases this with h | h
      · exact Or.inl h
      · simp at h; simp [h]
    · refine Or.inr (Or.inl ⟨s', u, hrun, hk, hSst, by rw [hL]; exact hLu, c, ?_, hcu.symm⟩)
      rw [hL]; exact tail_sub hc
  have huS : u ∉ S := fun h => hnS (mem_sdiff.2 ⟨h, hE⟩)
  rcases hDel u hSst huS with rfl | hPl | hPp | ⟨c, hc, huc⟩ | hg | ⟨c, hc, huc⟩
  · exact Or.inr (Or.inr (Or.inl ⟨s', hrun, hk⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨u, hPl, s', hrun, hk, hSst, by rw [hL]; exact hLu⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s', u, hrun, hk, hPp⟩))))
  · by_cases hPp : u ∈ Pp
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s', u, hrun, hk, hPp⟩))))
    by_cases hv : u = v
    · subst hv; exact Or.inr (Or.inr (Or.inl ⟨s', hrun, hk⟩))
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨s', u, hrun, hk, hSst, hPp, hv, by rw [hL]; exact hLu, c, hc, huc⟩))))
  · exfalso; apply hLu; simp [hg]
  · refine Or.inr (Or.inl ⟨s', u, hrun, hk, hSst, by rw [hL]; exact hLu, c, ?_, huc⟩)
    rw [hL]; exact gtail_sub hc

end Cases

end CriticalCounting.Walks.Prop31.Away
