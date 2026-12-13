import CriticalCounting.HardCore.Walk.Visits.Good
import CriticalCounting.HardCore.Walk.Entropy

/-!
# Restricted visits: the traced walk with excursions as letters, and the entropy step

Paper, Appendix C.1:

> The law conditioned on survival to `k`, of mass `p > 0`, has relative entropy `log(1/p)`
> against the raw law. Each window contributes at least its raw collision probability by
> conditioning away that event; chain rule counts each one-step entropy at most `l` times.
> The tail follows [...]

The entropy step is `Walk/Entropy.lean` (`entropy_step`), for a Markov kernel on histories over a
finite alphabet. Here the letters of the traced walk are the excursions from one visit of `S` to
the next, encoded by the raw path after the excursion (`some c`, `c ∈ Good G S 1 q` when the raw
path so far is `q`), or death (`none`: a repeat or a missing slot before the next new vertex of
`S`). The kernel `kern` gives each excursion its raw weight `d^{−(|c| − |q|)}` and death the
remaining mass, so it is the law of the raw walk filtered by the raw-walk history.

## Main results

* `kern_isKernel`: `kern` is a Markov kernel on histories.
* `ex_alive`: the probability that `n` more letters are all excursions is the survival mass
  `gm G d S n q`.
* `cw_eq`: the raw collision probability of a window of `l` letters is `1 − gm G d S l q`.
* `gm_le_exp_of_windows`: **the entropy step for the traced walk.** If along every chain of
  excursions `c 0 = q₀, c 1, …, c T` the window collision probabilities
  `Σ_{t ≤ T − l} (1 − gm G d S l (c t))` are at least `β`, then the survival mass
  `gm G d S T q₀ ≤ e^{−β/l}`.

## Deviations

* The letter alphabet is `Option {l : List V // l.Nodup}` (finite), the excursion being encoded
  by the whole raw path after it; histories that died keep dying.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real

namespace CriticalCounting.HardCore.Walk.Visits

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-- Letters of the traced walk: the raw path after an excursion, or death (`none`). -/
abbrev Letter (V : Type*) := Option {l : List V // l.Nodup}

variable (G) (S : Finset V)

/-- One letter of the traced walk. -/
def stepOpt : Option (List V) → Letter V → Option (List V)
  | some q, some c => if c.1 ∈ Good G S 1 q then some c.1 else none
  | _, _ => none

/-- The raw path after a history of letters (`none` once dead). -/
def rawOpt (q₀ : List V) (h : List (Letter V)) : Option (List V) :=
  h.foldl (stepOpt G S) (some q₀)

/-- The weight of the excursion letter `c` after the history `h`. -/
def kSome (d : ℕ) (q₀ : List V) (h : List (Letter V)) (c : {l : List V // l.Nodup}) : ℝ :=
  match rawOpt G S q₀ h with
  | some q => if c.1 ∈ Good G S 1 q then wt d q c.1 else 0
  | none => 0

/-- The traced-walk kernel: excursions with their raw weights, death with the rest. -/
def kern (d : ℕ) (q₀ : List V) (h : List (Letter V)) : Letter V → ℝ
  | some c => kSome G S d q₀ h c
  | none => 1 - ∑ c, kSome G S d q₀ h c

variable {G S}

@[simp] lemma stepOpt_none (a : Letter V) : stepOpt G S none a = none := by
  cases a <;> rfl

@[simp] lemma rawOpt_nil (q₀ : List V) : rawOpt G S q₀ [] = some q₀ := rfl

lemma rawOpt_concat (q₀ : List V) (h : List (Letter V)) (a : Letter V) :
    rawOpt G S q₀ (h ++ [a]) = stepOpt G S (rawOpt G S q₀ h) a := by
  simp [rawOpt, List.foldl_append]

lemma foldl_stepOpt_none : ∀ u : List (Letter V), u.foldl (stepOpt G S) none = none
  | [] => rfl
  | a :: u => by rw [List.foldl_cons, stepOpt_none]; exact foldl_stepOpt_none u

lemma rawOpt_append_of_none {q₀ : List V} {h : List (Letter V)} (hh : rawOpt G S q₀ h = none)
    (u : List (Letter V)) : rawOpt G S q₀ (h ++ u) = none := by
  rw [rawOpt, List.foldl_append, show List.foldl (stepOpt G S) (some q₀) h = none from hh]
  exact foldl_stepOpt_none u

lemma rawOpt_isSome_of_append {q₀ : List V} {h u : List (Letter V)}
    (hh : (rawOpt G S q₀ (h ++ u)).isSome) : (rawOpt G S q₀ h).isSome := by
  cases e : rawOpt G S q₀ h with
  | none => rw [rawOpt_append_of_none e] at hh; exact hh
  | some _ => rfl

/-- The invariant carried by the raw path: nodup chain with `≥ 2` vertices and head in `S`. -/
def Inv (G : SimpleGraph V) (S : Finset V) (q : List V) : Prop :=
  q.Nodup ∧ q.IsChain G.Adj ∧ 2 ≤ q.length ∧ HeadIn S q

lemma Inv.of_Good {q c : List V} (hq : Inv G S q) (hc : c ∈ Good G S 1 q) : Inv G S c := by
  have hlt := length_lt_of_mem_Good_succ (n := 0) hc
  rw [mem_Good] at hc
  exact ⟨hc.1.2.1, hc.1.2.2, by have := hq.2.2.1; omega, hc.2.1⟩

lemma foldl_stepOpt_inv :
    ∀ (h : List (Letter V)) (o : Option (List V)), (∀ q, o = some q → Inv G S q) →
      ∀ q, h.foldl (stepOpt G S) o = some q → Inv G S q
  | [], o, ho, q, hq => ho q hq
  | a :: h, o, ho, q, hq => by
    rw [List.foldl_cons] at hq
    refine foldl_stepOpt_inv h _ (fun q' hq' => ?_) q hq
    cases o with
    | none => simp at hq'
    | some q₁ =>
      cases a with
      | none => simp [stepOpt] at hq'
      | some c =>
        simp only [stepOpt] at hq'
        split_ifs at hq' with hc
        cases hq'
        exact (ho q₁ rfl).of_Good hc

lemma rawOpt_inv {q₀ : List V} (hq₀ : Inv G S q₀) {h : List (Letter V)} {q : List V}
    (hq : rawOpt G S q₀ h = some q) : Inv G S q :=
  foldl_stepOpt_inv h _ (fun q' hq' => by cases hq'; exact hq₀) q hq

/-- Sums over the letter subtype restricted to a finset of nodup lists. -/
lemma sum_subtype_ite (P : Finset (List V)) (hP : ∀ γ ∈ P, γ.Nodup) (f : List V → ℝ) :
    ∑ c : {l : List V // l.Nodup}, (if c.1 ∈ P then f c.1 else 0) = ∑ γ ∈ P, f γ := by
  rw [← sum_filter]
  refine sum_bij' (fun c _ => c.1) (fun γ hγ => ⟨γ, hP γ hγ⟩) ?_ ?_ ?_ ?_ ?_
  · intro c hc; exact (mem_filter.1 hc).2
  · intro γ hγ; exact mem_filter.2 ⟨mem_univ _, hγ⟩
  · intro c _; rfl
  · intro γ _; rfl
  · intro c _; rfl

lemma kSome_of_some {q₀ : List V} {h : List (Letter V)} {q : List V}
    (hh : rawOpt G S q₀ h = some q) (c : {l : List V // l.Nodup}) :
    kSome G S d q₀ h c = if c.1 ∈ Good G S 1 q then wt d q c.1 else 0 := by
  simp only [kSome, hh]

lemma sum_kSome_mul {q₀ : List V} {h : List (Letter V)} {q : List V}
    (hh : rawOpt G S q₀ h = some q) (F : List V → ℝ) :
    ∑ c, kSome G S d q₀ h c * F c.1 = ∑ γ ∈ Good G S 1 q, wt d q γ * F γ := by
  rw [← sum_subtype_ite _ (fun γ hγ => (mem_Good.1 hγ).1.2.1)]
  refine sum_congr rfl fun c _ => ?_
  rw [kSome_of_some hh]
  split_ifs <;> simp

lemma sum_kSome_le_one (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {q₀ : List V}
    (hq₀ : Inv G S q₀) (h : List (Letter V)) : ∑ c, kSome G S d q₀ h c ≤ 1 := by
  cases hh : rawOpt G S q₀ h with
  | none => simp [kSome, hh]
  | some q =>
    have := sum_kSome_mul (d := d) hh (fun _ => 1)
    simp only [mul_one] at this
    rw [this]
    exact gm_le_one hd hdeg S 1 (rawOpt_inv hq₀ hh).2.2.1

/-- **The traced-walk kernel is a Markov kernel.** -/
lemma kern_isKernel (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {q₀ : List V}
    (hq₀ : Inv G S q₀) : Entropy.IsKernel (kern G S d q₀) where
  nonneg h a := by
    cases a with
    | none => simp only [kern]; linarith [sum_kSome_le_one hd hdeg hq₀ h]
    | some c =>
      simp only [kern, kSome]
      split
      · split_ifs
        · exact wt_nonneg _ _
        · exact le_refl 0
      · exact le_refl 0
  sum_one h := by
    rw [Fintype.sum_option]
    simp only [kern]
    ring

/-- The indicator of survival. -/
def alive (q₀ : List V) (ω : List (Letter V)) : ℝ :=
  if (rawOpt G S q₀ ω).isSome then 1 else 0

/-- **Survival of `n` more letters** has probability `gm G d S n q`. -/
theorem ex_alive (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {q₀ : List V}
    (hq₀ : Inv G S q₀) (n : ℕ) :
    ∀ (h : List (Letter V)) (q : List V), rawOpt G S q₀ h = some q →
      Entropy.ex (kern G S d q₀) n h (alive (G := G) (S := S) q₀) = gm G d S n q := by
  have hκ := kern_isKernel hd hdeg hq₀
  induction n with
  | zero =>
    intro h q hh
    have hi := rawOpt_inv hq₀ hh
    simp only [Entropy.ex, alive, hh, Option.isSome_some, if_true]
    exact (gm_zero hi.1 hi.2.1 hi.2.2.2).symm
  | succ n ih =>
    intro h q hh
    simp only [Entropy.ex]
    rw [Fintype.sum_option]
    have hnone : Entropy.ex (kern G S d q₀) n (h ++ [none]) (alive (G := G) (S := S) q₀) = 0 := by
      have hdead : rawOpt G S q₀ (h ++ [none]) = none := by
        rw [rawOpt_concat, hh]; rfl
      rw [Entropy.ex_congr (F' := fun _ => 0) n (h ++ [none]) (fun u _ => by
        show alive _ ((h ++ [none]) ++ u) = 0
        rw [alive, rawOpt_append_of_none hdead u]; rfl), Entropy.ex_const hκ]
    rw [hnone, mul_zero, zero_add]
    have hsome : ∀ c : {l : List V // l.Nodup},
        kern G S d q₀ h (some c) *
            Entropy.ex (kern G S d q₀) n (h ++ [some c]) (alive (G := G) (S := S) q₀) =
          kSome G S d q₀ h c * gm G d S n c.1 := by
      intro c
      simp only [kern]
      by_cases hc : c.1 ∈ Good G S 1 q
      · rw [ih (h ++ [some c]) c.1 (by rw [rawOpt_concat, hh]; simp [stepOpt, hc])]
      · rw [kSome_of_some hh, if_neg hc, zero_mul, zero_mul]
    rw [sum_congr rfl fun c _ => hsome c, sum_kSome_mul hh (fun γ => gm G d S n γ), gm_succ]

/-- The window predicate: death has occurred. -/
def dead (q₀ : List V) (_t : ℕ) (h' : List (Letter V)) : Prop := rawOpt G S q₀ h' = none

instance (q₀ : List V) (t : ℕ) : DecidablePred (dead (G := G) (S := S) q₀ t) :=
  fun _ => by unfold dead; infer_instance

/-- **The raw collision probability of a window** of `l` letters after a surviving history
with raw path `q` is `1 − gm G d S l q`. -/
lemma cw_eq (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {q₀ : List V} (hq₀ : Inv G S q₀)
    (l t : ℕ) {h : List (Letter V)} {q : List V} (hh : rawOpt G S q₀ h = some q) :
    Entropy.cw (kern G S d q₀) l (dead (G := G) (S := S) q₀) t h = 1 - gm G d S l q := by
  have hκ := kern_isKernel hd hdeg hq₀
  unfold Entropy.cw
  have e : (fun h' => if dead (G := G) (S := S) q₀ t h' then (1 : ℝ) else 0) =
      fun h' => (fun _ => (1 : ℝ)) h' - alive (G := G) (S := S) q₀ h' := by
    funext h'
    simp only [dead, alive]
    by_cases hx : rawOpt G S q₀ h' = none
    · simp [hx]
    · obtain ⟨q', hq'⟩ := Option.ne_none_iff_exists'.1 hx
      simp [hq']
  rw [e, Entropy.ex_sub, Entropy.ex_const hκ, ex_alive hd hdeg hq₀ l h q hh]

/-- **The entropy step for the traced walk.** If along every chain of excursions
`c 0 = q₀, …, c T` (`c (t + 1) ∈ Good G S 1 (c t)`) the window collision probabilities add up
to at least `β`, then `gm G d S T q₀ ≤ e^{−β/l}`. -/
theorem gm_le_exp_of_windows (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {q₀ : List V}
    (hq₀ : Inv G S q₀) {l : ℕ} (hl : 1 ≤ l) (T : ℕ) (β : ℝ)
    (hβ : ∀ c : ℕ → List V, c 0 = q₀ → (∀ t < T, c (t + 1) ∈ Good G S 1 (c t)) →
      β ≤ ∑ t ∈ range (T + 1 - l), (1 - gm G d S l (c t))) :
    gm G d S T q₀ ≤ exp (-(β / l)) := by
  have hκ := kern_isKernel hd hdeg hq₀
  have h0 := ex_alive hd hdeg hq₀ T [] q₀ rfl
  rw [← h0]
  have := Entropy.entropy_step (κ := kern G S d q₀) (bad := dead (G := G) (S := S) q₀) hκ hl T
    (fun ω => (rawOpt G S q₀ ω).isSome) β ?_
  · exact this
  intro ω hω hA
  have hpre : ∀ t, (rawOpt G S q₀ (ω.take t)).isSome := fun t => by
    have : ω = ω.take t ++ ω.drop t := (List.take_append_drop t ω).symm
    rw [this] at hA
    exact rawOpt_isSome_of_append hA
  refine ⟨fun t _ => ?_, ?_⟩
  · simp only [dead]
    have := hpre (t + l)
    intro h; rw [h] at this; exact absurd this (by simp)
  set c : ℕ → List V := fun t => (rawOpt G S q₀ (ω.take t)).getD q₀ with hc
  have hcs : ∀ t, rawOpt G S q₀ (ω.take t) = some (c t) := fun t => by
    have := hpre t
    simp only [hc]
    cases e : rawOpt G S q₀ (ω.take t) with
    | none => rw [e] at this; simp at this
    | some q => rfl
  have hchain : ∀ t < T, c (t + 1) ∈ Good G S 1 (c t) := by
    intro t ht
    have htl : t < ω.length := by omega
    have ht1 : ω.take (t + 1) = ω.take t ++ [ω[t]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem htl]; rfl
    have := hcs (t + 1)
    rw [ht1, rawOpt_concat, hcs t] at this
    cases e : ω[t] with
    | none => rw [e] at this; simp [stepOpt] at this
    | some a =>
      rw [e] at this
      simp only [stepOpt] at this
      split_ifs at this with ha
      rw [← Option.some_injective _ this]
      exact ha
  have hc0 : c 0 = q₀ := by simp [hc]
  refine (hβ c hc0 hchain).trans (le_of_eq ?_)
  refine sum_congr rfl fun t _ => ?_
  rw [cw_eq hd hdeg hq₀ l t (hcs t)]

end CriticalCounting.HardCore.Walk.Visits
