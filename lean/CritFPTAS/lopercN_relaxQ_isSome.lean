import CritFPTAS.LOPercN_relax_converges

/-!
# loperc node A11 `relaxQ_isSome` (the relaxation loop certifies when the feasible set contains a ball)

Frozen statement: `LOPercNodes.lean` (`CritFPTAS.LOPerc.relaxQ_isSome`, v1, line 174); design report
`formalization/reports/LOPERC-design.md` §3–§4, §13.  `may_assume`: A7 `relax_converges` (**proved**,
imported from `CritFPTAS.LOPercN_relax_converges`), A9 `sepQ_cut_valid` and A10 `stepQ_geom` (taken
as the explicit hypotheses `hA9`, `hA10`, whose types are the frozen statements of
`LOPercNodes.lean:155` and `:163`, verbatim, at the same `V`, `d`).

Source: learner.md §5.3 step 1: "For each `θ'`, run Lemma 7 on `Ω_{θ'} = {feasible, Val ≥ θ'}`,
from `H^s`, for `⌈4R²/ρ²⌉` steps"; Lemma 7: "Hence some `x_k` with `k ≤ ⌈4R²/ρ²⌉` lies in `Ω`".

## Proof

* `relaxIs_next` is one step of the loop as a total map (`stepQ` at a nonzero cut, identity
  otherwise); the iterates are `(relaxIs_next …)^[k] H0`.
* `relaxIs_loop` (combinatorial half): if every cut met along the first `K + 1` iterates is nonzero
  and some iterate `k ≤ K` is certified (`sepQ = none`), then `relaxQ … K H0` is `some _`
  (induction on `K`; the budget `K` makes `K + 1` separation calls).
* `relaxIs_inner_toE`: `⟪toE X, toE Y⟫ = frob X Y`; `relaxIs_frob_self`: `frob (ptR a) (ptR a) =
  nrm2 a`.
* Main proof: `X = EuclideanSpace ℝ (Fin t × Fin N × Fin N)`, `Ω = toE '' {Y | RegFeas o t ε θ' Y}`;
  every point of `closedBall (toE c₀) ρ` is `toE` of a `PtR` (`toE` is the identity up to
  currying), so `hball` gives `closedBall ⊆ Ω` and `Ω ≠ ∅`.  A cut `a` of `sepQ` is valid on `Ω`
  (`hA9`, transported by `relaxIs_inner_toE`); a valid cut of a nonempty set is nonzero, so
  `0 < nrm2 a` (the zero-cut exit J4 is never taken).  `hA10` gives the step with
  `ζ = (tN² + 1)/Ng ≤ ρ²/(16R)` (`hNg`).  `relax_converges` with budget `K + 1` (`4R²/ρ² ≤ K ≤ K + 1`)
  gives a certified iterate `k ≤ K`, and `relaxIs_loop` concludes.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.LOPerc.N

open Matrix
open CritFPTAS.KLA
open scoped RealInnerProductSpace
open CriticalCounting.Ising.Cost

section RelaxIsSome

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- One step of the relaxation loop as a total map: `stepQ` at a nonzero cut, the identity at a
certified point or at a zero cut (where `relaxQ` stops). -/
def relaxIs_next (o : ObjRepT V d) (t : ℕ) (ε θ' ρ : ℚ) (Ng : ℕ) (H : Pt o t) : Pt o t :=
  match sepQ o t ε θ' H with
  | none => H
  | some a => if 0 < nrm2 o t a then stepQ o t ρ Ng H a else H

/-- **The loop returns a point when an iterate within budget is certified** (combinatorial half of
A11): if every cut met by the first `K + 1` iterates is nonzero and some iterate `k ≤ K` is
certified, then `relaxQ … K H0 = some _`. -/
theorem relaxIs_loop (o : ObjRepT V d) (t : ℕ) (ε θ' ρ : ℚ) (Ng : ℕ) :
    ∀ (K : ℕ) (H0 : Pt o t),
      (∀ k ≤ K, ∀ a, sepQ o t ε θ' ((relaxIs_next o t ε θ' ρ Ng)^[k] H0) = some a →
        0 < nrm2 o t a) →
      (∃ k ≤ K, sepQ o t ε θ' ((relaxIs_next o t ε θ' ρ Ng)^[k] H0) = none) →
      (relaxQ o t ε θ' ρ Ng K H0).isSome := by
  intro K
  induction K with
  | zero =>
    intro H0 _ hex
    obtain ⟨k, hk, hs⟩ := hex
    obtain rfl : k = 0 := by omega
    simp only [Function.iterate_zero, id] at hs
    simp [relaxQ, hs]
  | succ K ih =>
    intro H0 hnz hex
    obtain ⟨k, hk, hs⟩ := hex
    cases hs0 : sepQ o t ε θ' H0 with
    | none => simp [relaxQ, hs0]
    | some a =>
      have ha : 0 < nrm2 o t a :=
        hnz 0 (Nat.zero_le _) a (by simpa only [Function.iterate_zero, id] using hs0)
      have hnext : relaxIs_next o t ε θ' ρ Ng H0 = stepQ o t ρ Ng H0 a := by
        simp [relaxIs_next, hs0, ha]
      have hrel : relaxQ o t ε θ' ρ Ng (K + 1) H0 =
          relaxQ o t ε θ' ρ Ng K (stepQ o t ρ Ng H0 a) := by
        simp [relaxQ, hs0, ha]
      rw [hrel]
      apply ih
      · intro k' hk' b hb
        apply hnz (k' + 1) (by omega) b
        rw [Function.iterate_succ_apply, hnext]
        exact hb
      · cases k with
        | zero =>
          simp only [Function.iterate_zero, id] at hs
          rw [hs] at hs0
          cases hs0
        | succ k' =>
          refine ⟨k', by omega, ?_⟩
          rw [Function.iterate_succ_apply, hnext] at hs
          exact hs

/-- The Euclidean inner product of `toE` is the Frobenius pairing. -/
theorem relaxIs_inner_toE {o : ObjRepT V d} {t : ℕ} (X Y : PtR o t) :
    ⟪toE X, toE Y⟫ = frob X Y := by
  simp only [toE, frob, PiLp.inner_apply, Fintype.sum_prod_type, RCLike.inner_apply,
    conj_trivial]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => mul_comm _ _

/-- `frob (ptR a) (ptR a)` is the real image of `nrm2 a`. -/
theorem relaxIs_frob_self {o : ObjRepT V d} {t : ℕ} (a : Pt o t) :
    frob (ptR a) (ptR a) = ((nrm2 o t a : ℚ) : ℝ) := by
  simp only [frob, ptR, nrm2]
  push_cast
  rfl

/-- **[PROVED] A11** (from A7 [proved, imported] and the frozen statements of A9 and A10, taken as
the explicit hypotheses `hA9`, `hA10`, verbatim).  After the two hypotheses, the statement is
verbatim the frozen `CritFPTAS.LOPerc.relaxQ_isSome` (`LOPercNodes.lean:174`). -/
theorem relaxQ_isSome_proof
    (hA9 : ∀ (o : ObjRepT V d) (t : ℕ) (ε θ' : ℚ) (H a : Pt o t)
      (h : sepQ o t ε θ' H = some a) (Y : PtR o t) (hY : RegFeas o t ε θ' Y),
      frob (ptR a) (ptR H) < frob (ptR a) Y)
    (hA10 : ∀ (o : ObjRepT V d) (t : ℕ) {ρ : ℚ} (hρ : 0 < ρ) {Ng : ℕ} (hNg : 1 ≤ Ng)
      (H a : Pt o t) (ha : 0 < nrm2 o t a),
      ∃ ℓ : ℝ, (ρ : ℝ) / 2 ≤ ℓ ∧ ℓ ≤ 3 * (ρ : ℝ) / 2 ∧
        ‖toE (ptR (stepQ o t ρ Ng H a)) - (toE (ptR H) + (ℓ / ‖toE (ptR a)‖) • toE (ptR a))‖ ≤
          ((t * nH o * nH o + 1 : ℕ) : ℝ) / Ng)
    (o : ObjRepT V d) (t : ℕ) (ε θ' ρ : ℚ) (Ng K : ℕ) (H0 : Pt o t)
    (c₀ : PtR o t) {R : ℝ} (hρ : 0 < ρ) (hρR : (ρ : ℝ) ≤ R) (hNg1 : 1 ≤ Ng)
    (hNg : ((t * nH o * nH o + 1 : ℕ) : ℝ) / Ng ≤ (ρ : ℝ) ^ 2 / (16 * R))
    (hK : 4 * R ^ 2 / (ρ : ℝ) ^ 2 ≤ K)
    (hball : ∀ Y : PtR o t, ‖toE Y - toE c₀‖ ≤ ρ → RegFeas o t ε θ' Y)
    (h0 : ‖toE (ptR H0) - toE c₀‖ ≤ R) :
    (relaxQ o t ε θ' ρ Ng K H0).isSome := by
  classical
  set nx := relaxIs_next o t ε θ' ρ Ng with hnx
  let Ω : Set (EuclideanSpace ℝ (Fin t × Fin (nH o) × Fin (nH o))) :=
    {x | ∃ Y : PtR o t, RegFeas o t ε θ' Y ∧ toE Y = x}
  -- every point of the ball is `toE` of a real point, so the ball lies in `Ω`
  have hballΩ : Metric.closedBall (toE c₀) (ρ : ℝ) ⊆ Ω := by
    intro x hx
    have hxY : toE (fun j a b => x (j, a, b) : PtR o t) = x := rfl
    refine ⟨fun j a b => x (j, a, b), hball _ ?_, hxY⟩
    rw [hxY, ← dist_eq_norm]
    exact hx
  have hc0 : toE c₀ ∈ Ω := hballΩ (Metric.mem_closedBall_self (by exact_mod_cast hρ.le))
  -- a valid cut of the nonempty `Ω` is nonzero: the zero-cut exit (J4) is never taken
  have hnz : ∀ (H a : Pt o t), sepQ o t ε θ' H = some a → 0 < nrm2 o t a := by
    intro H a hs
    obtain ⟨Y, hY, -⟩ := hc0
    have hlt := hA9 o t ε θ' H a hs Y hY
    by_contra hle0
    have hle : nrm2 o t a ≤ 0 := not_lt.1 hle0
    have h1 : ‖toE (ptR a)‖ ^ 2 ≤ 0 := by
      rw [← real_inner_self_eq_norm_sq, relaxIs_inner_toE, relaxIs_frob_self]
      exact_mod_cast hle
    have h2 : toE (ptR a) = 0 := by
      have h3 : ‖toE (ptR a)‖ = 0 := by
        have := norm_nonneg (toE (ptR a))
        nlinarith
      exact norm_eq_zero.1 h3
    rw [← relaxIs_inner_toE, ← relaxIs_inner_toE, h2, inner_zero_left, inner_zero_left] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨k, hk, hcert⟩ := relax_converges Ω (toE c₀) (ρ := (ρ : ℝ)) (R := R)
    (ζ := ((t * nH o * nH o + 1 : ℕ) : ℝ) / Ng) (by exact_mod_cast hρ) hρR (by positivity) hNg
    hballΩ (fun k => toE (ptR (nx^[k] H0))) (by simpa using h0) (K + 1)
    (by push_cast; linarith) (fun k => sepQ o t ε θ' (nx^[k] H0) = none) (by
      intro k hk
      cases ha : sepQ o t ε θ' (nx^[k] H0) with
      | none => exact absurd ha hk
      | some a =>
        have hpos := hnz _ a ha
        refine ⟨toE (ptR a), ?_, ?_⟩
        · rintro y ⟨Y, hY, rfl⟩
          rw [relaxIs_inner_toE, relaxIs_inner_toE]
          exact hA9 o t ε θ' _ a ha Y hY
        · obtain ⟨ℓ, h1, h2, h3⟩ := hA10 o t hρ hNg1 (nx^[k] H0) a hpos
          refine ⟨ℓ, h1, h2, ?_⟩
          have hsucc : nx^[k + 1] H0 = stepQ o t ρ Ng (nx^[k] H0) a := by
            rw [Function.iterate_succ_apply']
            show relaxIs_next o t ε θ' ρ Ng (nx^[k] H0) = _
            unfold relaxIs_next
            rw [ha]
            simp only [hpos, if_true]
          show ‖toE (ptR (nx^[k + 1] H0)) - (toE (ptR (nx^[k] H0)) +
            (ℓ / ‖toE (ptR a)‖) • toE (ptR a))‖ ≤ ((t * nH o * nH o + 1 : ℕ) : ℝ) / Ng
          rw [hsucc]
          exact h3)
  exact relaxIs_loop o t ε θ' ρ Ng K H0 (fun k _ a ha => hnz _ a ha) ⟨k, by omega, hcert⟩

end RelaxIsSome

end CritFPTAS.LOPerc.N
