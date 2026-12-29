import CriticalCounting.Walks.Ising.Net
import CriticalCounting.Ising.Proposal.Basic

/-!
# Walks/Ising/RatioNet: the turn network of the port expansion and its axioms

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §2,
paragraph "The walk" (`paper/critical-counting-walks.tex`, lines ~93–97):

> A dart is an oriented edge. Give internal edges weight `w = 1` and external edges weight
> `w = 1/d`. Write `r_a = t_a / w_a`. For an external dart put `h_a = 1`. For an internal dart let
> `h_a` be the number of ports remaining in its direction, including its head, divided by `d`.
> On nonreversing turns use `Q_ab = w_b h_b / h_a` (2.1). Kill with the remaining probability.
> At an external arrival the two directions account for the other `d` ports. At an internal
> arrival the current port allows one external exit and the remaining ports allow continuation.
> Thus the row sums are at most one and every allowed turn has probability at least `1/d`.

and paragraph "The first hit" (line ~112): "In particular `Q_cb ≤ 1 − 1/d`."

## Contents

* `portNet H pf ps : TurnNet (V × Fin Δ) (XDart V E Δ) ℝ`: the turn network of the equality-port
  expansion `X = H.expand Δ pf ps` (`Ising/EqualityPort.lean`), with `head = dartHead X`,
  `tail = dartTail X`, `Q = proposal H pf ps univ` (the proposal of `Ising/Proposal/Basic.lean`
  with the full residual, i.e. `Q_ab = w_b h_b / h_a` on nonreversing turns and `0` otherwise) and
  `r f = t_f / w_f` (definitionally `PortEvents.signedRatio`, see `RatioCycles.lean`).
* `portNet_valid`: `(portNet H pf ps).Valid (Δ - 1)` for `3 ≤ Δ`, `endPort` injective (distinct
  edge-ends use distinct ports) and `|t_e| ≤ 1/(Δ - 1)`.
* `portNet_Q_ne_zero_iff`, `portNet_Q_eq`: `Q_ab ≠ 0` iff `b` continues `a` without reversing.

## Deviations

* `d = Δ - 1` (the paper's `d` with `Δ = d + 1`); the paper's `Δ ≥ 3` is the hypothesis `3 ≤ Δ`.
* The paper builds the port expansion of a simple graph; here `H` is any weighted multigraph whose
  edge-ends use distinct ports (`Function.Injective (H.endPort pf ps)`), exactly the hypothesis of
  `degree_expand_le`.  Loops of `H` are allowed (their ends use distinct ports, so the expansion
  is still loopless).  No looplessness hypothesis on `H` is needed.
* The retry bound `retry_le` is proved for every pair of arrivals `a ≠ c` at a common head, not
  only at vertices with three darts in: the reverse of `a` is an allowed turn from `c` of weight
  at least `1/d` and differs from `b` (or `Q_cb = 0`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Ising

open CriticalCounting.Ising CriticalCounting.Ising.Proposal WeightedMultigraph

variable {V E : Type*} [Fintype V] [DecidableEq V] {Δ : ℕ}

/-- The turn network of the port expansion `X = H.expand Δ pf ps`: darts of `X`, the proposal
`Q = proposal H pf ps univ` ((2.1) on nonreversing turns), and dart factors `r_f = t_f / w_f`. -/
def portNet (H : WeightedMultigraph V E) (pf ps : E → Fin Δ) :
    TurnNet (V × Fin Δ) (XDart V E Δ) ℝ where
  head := dartHead (H.expand Δ pf ps)
  tail := dartTail (H.expand Δ pf ps)
  Q := proposal H pf ps univ
  r f := (H.expand Δ pf ps).t f.1 / w f

variable (H : WeightedMultigraph V E) (pf ps : E → Fin Δ)

@[simp] lemma portNet_head : (portNet H pf ps).head = dartHead (H.expand Δ pf ps) := rfl
@[simp] lemma portNet_tail : (portNet H pf ps).tail = dartTail (H.expand Δ pf ps) := rfl
@[simp] lemma portNet_Q : (portNet H pf ps).Q = proposal H pf ps univ := rfl
lemma portNet_r (f : XDart V E Δ) : (portNet H pf ps).r f = (H.expand Δ pf ps).t f.1 / w f := rfl

lemma dartTail_rev' (f : XDart V E Δ) :
    dartTail (H.expand Δ pf ps) (rev f) = dartHead (H.expand Δ pf ps) f := by
  obtain ⟨e, _ | _⟩ := f <;> rfl

lemma dartHead_rev' (f : XDart V E Δ) :
    dartHead (H.expand Δ pf ps) (rev f) = dartTail (H.expand Δ pf ps) f := by
  obtain ⟨e, _ | _⟩ := f <;> rfl

lemma rev_rev' (f : XDart V E Δ) : rev (rev f) = f := by
  obtain ⟨e, b⟩ := f
  simp [rev]

lemma rev_inj' {f g : XDart V E Δ} (h : rev f = rev g) : f = g := by
  rw [← rev_rev' f, h, rev_rev']

/-- Injective port maps make the expansion loopless. -/
lemma expand_loopless (hinj : Function.Injective (H.endPort pf ps)) :
    (H.expand Δ pf ps).IsLoopless := by
  rintro (p | e) h
  · exact portLo_ne_portHi p h
  · have : H.endPort pf ps (Sum.inl e) = H.endPort pf ps (Sum.inr e) := h
    exact Sum.inl_ne_inr (hinj this)

lemma dartTail_ne_dartHead (hinj : Function.Injective (H.endPort pf ps)) (f : XDart V E Δ) :
    dartTail (H.expand Δ pf ps) f ≠ dartHead (H.expand Δ pf ps) f := by
  have hl := expand_loopless H pf ps hinj
  obtain ⟨e, _ | _⟩ := f
  · exact (hl e).symm
  · exact hl e

/-- With the full residual, a step is a nonreversing continuation. -/
lemma step_univ_iff {e f : XDart V E Δ} :
    Step H pf ps univ e f ↔
      dartTail (H.expand Δ pf ps) f = dartHead (H.expand Δ pf ps) e ∧ f ≠ rev e := by
  simp [Step, Present]

open Classical in
lemma portNet_Q_eq (a b : XDart V E Δ) :
    (portNet H pf ps).Q a b =
      if dartTail (H.expand Δ pf ps) b = dartHead (H.expand Δ pf ps) a ∧ b ≠ rev a then
        w b * h b / h a else 0 := by
  simp only [portNet_Q, proposal, step_univ_iff]

/-- `Q_ab ≠ 0` iff `b` continues `a` without reversing. -/
lemma portNet_Q_ne_zero_iff (hΔ : 2 ≤ Δ) (a b : XDart V E Δ) :
    (portNet H pf ps).Q a b ≠ 0 ↔
      dartTail (H.expand Δ pf ps) b = dartHead (H.expand Δ pf ps) a ∧ b ≠ rev a := by
  rw [portNet_Q_eq]
  split_ifs with hs
  · exact iff_of_true (div_pos (mul_pos (w_pos hΔ b) (h_pos hΔ b)) (h_pos hΔ a)).ne' hs
  · exact iff_of_false (fun h => h rfl) hs

lemma r_abs_le (hΔ : 2 ≤ Δ) (ht : ∀ e, |H.t e| ≤ 1 / dR Δ) (f : XDart V E Δ) :
    |(portNet H pf ps).r f| ≤ 1 := by
  rw [portNet_r, abs_div, abs_of_pos (w_pos hΔ f), div_le_one (w_pos hΔ f)]
  obtain ⟨p | e, b⟩ := f
  · change |(1 : ℝ)| ≤ 1
    simp
  · exact ht e

variable [Fintype E] [DecidableEq E]

/-- **The axioms of §2 for the port network.** -/
theorem portNet_valid (hΔ : 3 ≤ Δ) (hinj : Function.Injective (H.endPort pf ps))
    (ht : ∀ e, |H.t e| ≤ 1 / dR Δ) : (portNet H pf ps).Valid (Δ - 1) where
  two_le := by omega
  noLoop := dartTail_ne_dartHead H pf ps hinj
  Q_nonneg := proposal_nonneg H pf ps (by omega) univ
  Q_support a b hab := ((portNet_Q_ne_zero_iff H pf ps (by omega) a b).1 hab).1
  row_le := row_sum_le H pf ps (by omega) hinj univ
  r_abs := r_abs_le H pf ps (by omega) ht
  retry_le a b c hab hca hne := by
    have hΔ2 : 2 ≤ Δ := by omega
    have hd2 : (2 : ℝ) ≤ ((Δ - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ Δ - 1 by omega)
    have hd1 : 1 / ((Δ - 1 : ℕ) : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd2
    obtain ⟨hab1, hab2⟩ := (portNet_Q_ne_zero_iff H pf ps hΔ2 a b).1 hab
    by_cases hcb : (portNet H pf ps).Q c b = 0
    · rw [hcb]
      linarith
    obtain ⟨hcb1, hcb2⟩ := (portNet_Q_ne_zero_iff H pf ps hΔ2 c b).1 hcb
    -- the reverse of `a` is an alternative turn from `c`
    have hstep : Step H pf ps univ c (rev a) := by
      rw [step_univ_iff]
      refine ⟨by rw [dartTail_rev']; exact hca.symm, fun h => hne (rev_inj' h).symm⟩
    have hlow := inv_le_proposal H pf ps hΔ2 univ c (rev a) hstep
    have hba : b ≠ rev a := hab2
    have hsum : (portNet H pf ps).Q c b + proposal H pf ps univ c (rev a) ≤
        ∑ f, proposal H pf ps univ c f := by
      change proposal H pf ps univ c b + _ ≤ _
      rw [← sum_pair hba]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun f _ _ => proposal_nonneg H pf ps hΔ2 univ c f)
    have hrow := row_sum_le H pf ps hΔ2 hinj univ c
    change (portNet H pf ps).Q c b ≤ 1 - 1 / dR Δ
    linarith

end CriticalCounting.Walks.Ising
