import CriticalCounting.Walks.Cost.IsingBaseGram
import CriticalCounting.Walks.Ising.RatioPorts

/-!
# Walks/Cost/IsingBasePorts: bit sizes of the port networks `rawNet`

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §2:

> Give internal edges weight `w = 1` and external edges weight `w = 1/d`. Write `r_a = t_a/w_a`.
> For an external dart put `h_a = 1`. For an internal dart let `h_a` be the number of ports
> remaining in its direction, including its head, divided by `d`. On nonreversing turns use
> `Q_ab = w_b h_b / h_a` (2.1).
> …
> Each transition has denominator at most `d`, so a common denominator for raw path
> probabilities divides `(d!)^N`.

## Main results (`d = Δ − 1`)

* `portNetQ_Q_eq`: for `2 ≤ Δ`, every turn weight of `portNetQ G pf ps` is `0` or
  `wNum b / hNum a` with `1 ≤ hNum a ≤ d` and `wNum b ≤ d` (so "each transition has denominator at
  most `d`");
* `portNetQ_Q_den`: `Q_ab · d! ∈ ℤ` (any `G`, `pf`, `ps`, `2 ≤ Δ`);
* **`rawNet_netBits`** (`2 ≤ Δ` only): `NetBits (rawNet G ok k) d!` (common denominator `d!`,
  absolute row sums `≤ 1`, from the proposal row bound `Proposal.row_sum_le`; `Q` does not depend
  on the edge parameters, so no hypothesis on `t` is needed); hence
  (`IsingBaseGram.lean`) every avoidance mass after `j` raw steps has the witness
  `((d!)^j, (d!)^j)` (`rawNet_wit_avoidAux`, the paper's `(d!)^N` for `j ≤ N`) and every Gram
  entry `gramDP … h L₁ L₂` the witness `((d!)^h, |L₁||L₂| 2 (d!)^h)` (`rawNet_wit_gramDP`);
* `rawNet_wit_Q : Wit (Q a b) d! d!`;
* **`rawNet_wit_r`**: `r_f` has the witness `(rDen G f, rDen G f)`, where `rDen G f = 1` for an
  internal dart and `den(t_e)` for an external dart of the edge `e` (`|r_f| ≤ 1`);
  `rawNet_sizeQ_r : sizeQ r_f ≤ 2 · size(rDen G f)`;
* `size_factorial_le : size (d!) ≤ d · size d + 1`.

## Deviations

* The paper's "denominator at most `d`" is formalized as `Q_ab = wNum b / hNum a` with
  `hNum a ∈ [1, d]`; the common denominator `d!` follows from `hNum a ∣ d!`.
* The row bound is taken from the real port network (`RatioQ.insNetQ_map`,
  `Proposal.row_sum_le` with the front-swapped slot ports); `|r_f| ≤ 1` (`rawNet_wit_r`) uses the
  validity of the cast network and hence `3 ≤ Δ` and `|t_e| ≤ 1/d`.
-/

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Cost

open CriticalCounting.Ising.Cost
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists
open CriticalCounting.Ising CriticalCounting.Ising.Proposal
open Finset

theorem size_factorial_le (d : ℕ) : Nat.size (Nat.factorial d) ≤ d * Nat.size d + 1 :=
  (size_mono (Nat.factorial_le_pow d)).trans (size_pow_le d d)

section Port

variable {V E : Type*} {Δ : ℕ}

/-- The numerator of `w_b h_b · d`: `hNum b` on internal darts, `1` on external darts. -/
def wNum : XDart V E Δ → ℕ
  | (Sum.inl p, σ) => hNum (E := E) (Sum.inl p, σ)
  | (Sum.inr _, _) => 1

theorem wNum_le (hΔ : 2 ≤ Δ) (f : XDart V E Δ) : wNum f ≤ Δ - 1 := by
  obtain ⟨p | e, σ⟩ := f
  · exact hNum_le _
  · simp only [wNum]; omega

theorem hQ_eq (hΔ : 2 ≤ Δ) (f : XDart V E Δ) :
    hQ f = (hNum f : ℚ) / ((Δ - 1 : ℕ) : ℚ) := by
  have hd : ((Δ - 1 : ℕ) : ℚ) ≠ 0 := by
    have : 0 < Δ - 1 := by omega
    exact_mod_cast this.ne'
  obtain ⟨p | e, σ⟩ := f
  · rfl
  · simp only [hQ, hNum]
    rw [div_self hd]

theorem wQ_mul_hQ (f : XDart V E Δ) :
    wQ f * hQ f = (wNum f : ℚ) / ((Δ - 1 : ℕ) : ℚ) := by
  obtain ⟨p | e, σ⟩ := f
  · simp only [wQ, one_mul, wNum]
    rfl
  · simp only [wQ, hQ, mul_one, wNum, Nat.cast_one]

variable [DecidableEq V] [DecidableEq E]

/-- **Every turn weight is `0` or `wNum b / hNum a`.** -/
theorem portNetQ_Q_eq (G : QMultigraph V E) (pf ps : E → Fin Δ) (hΔ : 2 ≤ Δ) (a b : XDart V E Δ) :
    (portNetQ G pf ps).Q a b = 0 ∨ (portNetQ G pf ps).Q a b = (wNum b : ℚ) / (hNum a : ℚ) := by
  simp only [portNetQ]
  split_ifs
  · right
    have hd : ((Δ - 1 : ℕ) : ℚ) ≠ 0 := by
      have : 0 < Δ - 1 := by omega
      exact_mod_cast this.ne'
    have ha : (hNum a : ℚ) ≠ 0 := by
      have := one_le_hNum hΔ a
      exact_mod_cast (show hNum a ≠ 0 by omega)
    rw [wQ_mul_hQ, hQ_eq hΔ]
    field_simp
  · left; rfl

/-- **`Q_ab · d!` is an integer.** -/
theorem portNetQ_Q_den (G : QMultigraph V E) (pf ps : E → Fin Δ) (hΔ : 2 ≤ Δ)
    (a b : XDart V E Δ) :
    ∃ z : ℤ, (portNetQ G pf ps).Q a b * ((Nat.factorial (Δ - 1) : ℕ) : ℚ) = z := by
  rcases portNetQ_Q_eq G pf ps hΔ a b with h | h
  · exact ⟨0, by rw [h]; simp⟩
  · obtain ⟨t, ht⟩ := Nat.dvd_factorial (by have := one_le_hNum hΔ a; omega) (hNum_le a)
    refine ⟨(wNum b * t : ℕ), ?_⟩
    have ha : (hNum a : ℚ) ≠ 0 := by
      have := one_le_hNum hΔ a
      exact_mod_cast (show hNum a ≠ 0 by omega)
    rw [h, ht]
    push_cast
    field_simp

end Port

/-! ## The insertion networks -/

theorem rawNet_eq {V : Type} [DecidableEq V] {m Δ : ℕ} (G : QMultigraph V (Fin m))
    (ok : G.Fits Δ) (k : Fin m) :
    rawNet G ok k = portNetQ (G.prefixQ (k + 1)) (frontPf G.fst (G.slotPf ok) k)
      (frontPs G.fst G.snd (G.slotPf ok) (G.slotPs ok) k) := rfl

section Raw

variable {V : Type} [DecidableEq V] [Fintype V] {m Δ : ℕ}

theorem rawNet_Q_den (G : QMultigraph V (Fin m)) (ok : G.Fits Δ) (hΔ : 2 ≤ Δ) (k : Fin m)
    (a b : XDart V (Fin m) Δ) :
    ∃ z : ℤ, (rawNet G ok k).Q a b * ((Nat.factorial (Δ - 1) : ℕ) : ℚ) = z := by
  rw [rawNet_eq]
  exact portNetQ_Q_den _ _ _ hΔ a b

/-- The cast of an insertion network is the real port network (`RatioQ.insNetQ_map`). -/
theorem rawNet_map (G : QMultigraph V (Fin m)) (ok : G.Fits Δ) (k : Fin m) :
    (rawNet G ok k).map (fun q : ℚ => (q : ℝ)) =
      portNet (prefixGraph G.toReal (k + 1)) (frontPf G.toReal.fst (G.slotPf ok) k)
        (frontPs G.toReal.fst G.toReal.snd (G.slotPf ok) (G.slotPs ok) k) :=
  insNetQ_map G _ _ k

theorem rawNet_valid (G : QMultigraph V (Fin m)) (ok : G.Fits Δ) (hΔ : 3 ≤ Δ)
    (ht : ∀ e, |G.t e| ≤ 1 / ((Δ - 1 : ℕ) : ℚ)) (k : Fin m) :
    ((rawNet G ok k).map (fun q : ℚ => (q : ℝ))).Valid (Δ - 1) :=
  (Z_eq_prod_rawNet G ok hΔ ht).2.2 k

variable (G : QMultigraph V (Fin m)) (ok : G.Fits Δ) (hΔ : 2 ≤ Δ)

include hΔ

theorem rawNet_Q_nonneg (k : Fin m) (a b : XDart V (Fin m) Δ) : 0 ≤ (rawNet G ok k).Q a b := by
  have h := congrArg (fun N => N.Q a b) (rawNet_map G ok k)
  simp only [TurnNet.map_Q, portNet_Q] at h
  have := proposal_nonneg (prefixGraph G.toReal (k + 1)) (frontPf G.toReal.fst (G.slotPf ok) k)
    (frontPs G.toReal.fst G.toReal.snd (G.slotPf ok) (G.slotPs ok) k) hΔ univ a b
  rw [← h] at this
  exact_mod_cast this

/-- **The row bound** of the insertion networks (no hypothesis on the edge parameters). -/
theorem rawNet_row_le (k : Fin m) (a : XDart V (Fin m) Δ) : ∑ b, (rawNet G ok k).Q a b ≤ 1 := by
  have hinj := front_injective (prefixGraph G.toReal (k + 1)) (G.slotPf ok) (G.slotPs ok)
    (G.slot_injective ok) k
  have h1 := row_sum_le (prefixGraph G.toReal (k + 1)) (frontPf G.toReal.fst (G.slotPf ok) k)
    (frontPs G.toReal.fst G.toReal.snd (G.slotPf ok) (G.slotPs ok) k) hΔ hinj univ a
  have h2 : ∀ b, (((rawNet G ok k).Q a b : ℚ) : ℝ) =
      proposal (prefixGraph G.toReal (k + 1)) (frontPf G.toReal.fst (G.slotPf ok) k)
        (frontPs G.toReal.fst G.toReal.snd (G.slotPf ok) (G.slotPs ok) k) univ a b := by
    intro b
    have h := congrArg (fun N => N.Q a b) (rawNet_map G ok k)
    simpa only [TurnNet.map_Q, portNet_Q] using h
  have h3 : ((∑ b, (rawNet G ok k).Q a b : ℚ) : ℝ) ≤ 1 := by
    push_cast
    simpa only [h2] using h1
  exact_mod_cast h3

/-- **Bit hypotheses of the insertion networks**: common denominator `d!`, row sums `≤ 1`
(only `2 ≤ Δ` is needed: `Q` does not depend on the edge parameters). -/
theorem rawNet_netBits (k : Fin m) : NetBits (rawNet G ok k) (Nat.factorial (Δ - 1)) := by
  refine ⟨Nat.factorial_pos _, rawNet_Q_den G ok hΔ k, fun a => ?_⟩
  calc ∑ b, |(rawNet G ok k).Q a b| = ∑ b, (rawNet G ok k).Q a b :=
        Finset.sum_congr rfl fun b _ => abs_of_nonneg (rawNet_Q_nonneg G ok hΔ k a b)
    _ ≤ 1 := rawNet_row_le G ok hΔ k a

theorem rawNet_wit_Q (k : Fin m) (a b : XDart V (Fin m) Δ) :
    Wit ((rawNet G ok k).Q a b) (Nat.factorial (Δ - 1)) (Nat.factorial (Δ - 1)) :=
  (rawNet_netBits G ok hΔ k).wit_Q a b

/-- **Raw path probabilities** of the insertion networks: denominator dividing `(d!)^j`. -/
theorem rawNet_wit_avoidAux (k : Fin m) (H : Finset (V × Fin Δ)) (j : ℕ)
    (a : XDart V (Fin m) Δ) :
    Wit (avoidAux (rawNet G ok k) H j a) (Nat.factorial (Δ - 1) ^ j)
      (Nat.factorial (Δ - 1) ^ j) :=
  wit_avoidAux (rawNet_netBits G ok hΔ k) H j a

/-- **Gram entries** of the insertion networks. -/
theorem rawNet_wit_gramDP (k : Fin m) {ds : List (XDart V (Fin m) Δ)} (hds : ∀ b, b ∈ ds)
    (x : V × Fin Δ) (b₀ : XDart V (Fin m) Δ) (h : ℕ) (L₁ L₂ : SList (XDart V (Fin m) Δ)) :
    Wit (gramDP (rawNet G ok k) ds x b₀ h L₁ L₂) (Nat.factorial (Δ - 1) ^ h)
      (L₁.length * (L₂.length * (2 * Nat.factorial (Δ - 1) ^ h))) :=
  wit_gramDP (rawNet_netBits G ok hΔ k) hds x b₀ h L₁ L₂

end Raw

section RawR

variable {V : Type} [DecidableEq V] {m Δ : ℕ}

/-- The denominator used for `r_f`: `1` on internal darts, `den(t_e)` on external darts. -/
def rDen (G : QMultigraph V (Fin m)) : XDart V (Fin m) Δ → ℕ
  | (Sum.inl _, _) => 1
  | (Sum.inr e, _) => (G.t e).den

theorem rDen_pos (G : QMultigraph V (Fin m)) (f : XDart V (Fin m) Δ) : 0 < rDen G f := by
  obtain ⟨p | e, σ⟩ := f
  · simp [rDen]
  · exact (G.t e).den_pos

theorem rawNet_r_int (G : QMultigraph V (Fin m)) (ok : G.Fits Δ) (k : Fin m)
    (f : XDart V (Fin m) Δ) : ∃ z : ℤ, (rawNet G ok k).r f * (rDen G f : ℚ) = z := by
  rw [rawNet_eq]
  obtain ⟨p | e, σ⟩ := f
  · exact ⟨1, by simp [portNetQ, tQ, wQ, rDen]⟩
  · simp only [portNetQ, tQ, wQ, rDen, Sum.elim_inr, QMultigraph.prefixQ]
    split_ifs
    · refine ⟨(G.t e).num * ((Δ - 1 : ℕ) : ℤ), ?_⟩
      push_cast
      rw [← Rat.mul_den_eq_num (G.t e)]
      by_cases hd : ((Δ - 1 : ℕ) : ℚ) = 0
      · simp [hd]
      · field_simp
    · exact ⟨0, by simp⟩

variable [Fintype V] (G : QMultigraph V (Fin m)) (ok : G.Fits Δ) (hΔ : 3 ≤ Δ)
  (ht : ∀ e, |G.t e| ≤ 1 / ((Δ - 1 : ℕ) : ℚ))

include hΔ ht

theorem rawNet_abs_r_le (k : Fin m) (f : XDart V (Fin m) Δ) : |(rawNet G ok k).r f| ≤ 1 := by
  have := (rawNet_valid G ok hΔ ht k).r_abs f
  rw [TurnNet.map_r] at this
  exact_mod_cast this

/-- **Witness of the dart factors** of the insertion networks. -/
theorem rawNet_wit_r (k : Fin m) (f : XDart V (Fin m) Δ) :
    Wit ((rawNet G ok k).r f) (rDen G f) (rDen G f) :=
  Wit.of_abs_le_one (rDen_pos G f) (rawNet_r_int G ok k f) (rawNet_abs_r_le G ok hΔ ht k f)

theorem rawNet_sizeQ_r (k : Fin m) (f : XDart V (Fin m) Δ) :
    sizeQ ((rawNet G ok k).r f) ≤ 2 * Nat.size (rDen G f) := by
  have := (rawNet_wit_r G ok hΔ ht k f).sizeQ_le
  omega

end RawR

end CriticalCounting.Walks.Cost
