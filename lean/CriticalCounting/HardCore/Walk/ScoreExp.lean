import CriticalCounting.HardCore.Walk.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-!
# Exponential score tails on ambient simple prefixes (Appendix C.2)

From a *uniform first-moment profile* for a nonnegative site charge obtain an
exponential bound on the mass of **all** high-score simple paths, including
all lengths and endpoints. The underlying measure is not conditioned on a
named endpoint. The estimate does not itself give the first-moment profile.

Integration notes (review). Scope relative to the paper. In Appendix C.2, the theorems `potential_le` and `tail_le` replace only the restart argument behind the probabilistic half of (G2), and only conditionally. The bound is on unnormalised `d^{-j}`-weighted mass over every simple prefix, of every length `j < n` and with any endpoint. It is not a probability. The passage to the bare run (a live `j`-prefix has probability at most `d^{-j}`, or `κ^{-1} d^{-j}` with a loose start) is not formalised here. The factor `n` comes from counting all prefixes. With `t = 1/(2A)` and `s = 2A(KL + log(2κn))` the tail is `e^{-KL}`, and since `L ≥ 2 + log(n+2) ≥ log(2κn)` the threshold is at most `4AKL` for `K ≥ 1`. This is the paper's shape `C·A·L·log⁴(2n)`. The intended weight is `w(x) = Σ_{z ∈ N[x]} B(z)`, with `B = Σ_{j ≥ j₀} B_j / j`. For that weight the hypothesis `hA` must hold with `A = O_d(log⁴(2n))`: this is the paper's bound on the expected B-sum along runs, transferred by the occupation identity. It is not the cycle-score bound `sup (Gc) ≤ C log(2n)`, which is only an input to it. That first-moment bound is not proved in Lean. Not covered here: the deterministic half of (G2), `sup_y G(y,D) ≤ C(log(2n) + b(D)) log(2n)`, and (G3)–(G5).
The hypothesis (H) is the uniform first moment of the closed-neighbourhood score `w(x) = Σ_{z∈N[x]} B(z)` at level `O_d(log⁴(2n))` (the paper's 'the expected B-sum along any run is O(log⁴(2n))'), not the cycle-score bound `sup_x (Gc)(x) ≤ C log(2n)`; that first moment is not proved in Lean.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-score-exp (sha256 0b86824f...); rechecked here.
-/

noncomputable section

open Finset Real

namespace CriticalCounting.HardCore.Walk.ScoreExp

variable {V : Type*}

/-- The list is stored from the current arrival back to the start. -/
def score (w : V → ℝ) (p : List V) : ℝ := (p.map w).sum

private def tip (w : V → ℝ) : List V → ℝ
  | [] => 0
  | v :: _ => w v

private lemma score_cons (w : V → ℝ) (v : V) (p : List V) :
    score w (v :: p) = w v + score w p := by simp [score]

private lemma score_take (w : V → ℝ) (p : List V) (k : ℕ) :
    score w (p.take (k + 1)) = score w (p.take k) + tip w (p.drop k) := by
  induction k generalizing p with
  | zero => cases p <;> simp [score, tip]
  | succ k ih =>
    cases p with
    | nil => simp [score, tip]
    | cons v p =>
      simp only [List.take_succ_cons, List.drop_succ_cons, score_cons]
      rw [ih, add_assoc]

private lemma exp_step (u a : ℝ) : exp (u + a) - exp u ≤ a * exp (u + a) := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-a)) (exp_pos (u + a)).le
  rw [← exp_add, show -a + (u + a) = u by ring] at h
  linarith only [h]

/-- Each summand marks a vertex, keeping the exponential on the terminal arm only. -/
private lemma score_mark (w : V → ℝ) (t : ℝ) (p : List V) :
    exp (t * score w p) - 1 ≤
      ∑ k ∈ range p.length, t * tip w (p.drop k) * exp (t * score w (p.take (k + 1))) := by
  let f := fun k => exp (t * score w (p.take k))
  have h : ∑ k ∈ range p.length, (f (k + 1) - f k) ≤
      ∑ k ∈ range p.length, t * tip w (p.drop k) * exp (t * score w (p.take (k + 1))) := by
    refine sum_le_sum fun k _ => ?_
    unfold f
    rw [score_take, mul_add]
    exact exp_step _ _
  rw [sum_range_sub] at h
  have h0 : f 0 = 1 := by simp [f, score]
  have hlen : f p.length = exp (t * score w p) := by simp only [f, List.take_length]
  rw [hlen, h0] at h
  exact h

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

private def wt (d j : ℕ) : ℝ := ((d : ℝ) ^ j)⁻¹

private lemma wt_nonneg (d j : ℕ) : 0 ≤ wt d j := by unfold wt; positivity

/-- Exponential mass at one length; no conditioning. -/
def row (w : V → ℝ) (t : ℝ) (x : V) (j : ℕ) : ℝ :=
  ∑ p ∈ spaths G j x, wt d j * exp (t * score w p)

/-- Exponential mass over every simple length and every endpoint. -/
def potential (w : V → ℝ) (t : ℝ) (x : V) : ℝ :=
  ∑ j ∈ range (Fintype.card V), row G d w t x j

private lemma row_nonneg (w : V → ℝ) (t : ℝ) (x : V) (j : ℕ) :
    0 ≤ row G d w t x j :=
  sum_nonneg fun _ _ => mul_nonneg (wt_nonneg _ _) (exp_pos _).le

/-- At split b from the current end the initial arm has a edges.
The common vertex is in both lists, but only the terminal arm is exponentiated. -/
private def cut (w : V → ℝ) (t : ℝ) (x : V) (b a : ℕ) : ℝ :=
  ∑ p ∈ spaths G (a + b) x,
    wt d (a + b) * tip w (p.drop b) * exp (t * score w (p.take (b + 1)))

private lemma greenJ_weighted (x : V) (a : ℕ) (g : V → ℝ) :
    ∑ z, greenJ G d a x z * g z =
      ∑ q ∈ spaths G a x, wt d a * tip g q := by
  simp only [greenJ, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun q hq => ?_
  obtain ⟨z, l, rfl⟩ := List.exists_cons_of_ne_nil
    (ne_nil_of_mem_ext (G := G) (List.cons_ne_nil x []) hq)
  simp [tip, wt, ite_mul]

private lemma ext_row_le (w : V → ℝ) (t : ℝ) {x z : V} {a : ℕ} {l : List V}
    (hq : z :: l ∈ spaths G a x) (b : ℕ) :
    ∑ p ∈ ext G b (z :: l), wt d b * exp (t * score w (p.take (b + 1))) ≤
      row G d w t z b := by
  let φ := fun p : List V => p.take (b + 1)
  have hs : (ext G b (z :: l)).image φ ⊆ spaths G b z := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hr
    obtain ⟨_, _, hnd, hc⟩ := mem_spaths.mp hq
    obtain ⟨hlen, hsuf, hpn, hpc⟩ :=
      (mem_ext (List.cons_ne_nil z l) hnd hc).mp hp
    obtain ⟨u, rfl⟩ := hsuf
    have hu : u.length = b := by simp at hlen; omega
    have ht : (u ++ (z :: l)).take (b + 1) = u ++ [z] := by
      rw [List.take_append, List.take_of_length_le (by omega), hu,
        show b + 1 - b = 1 by omega]
      rfl
    unfold φ
    refine mem_spaths.mpr ⟨?_, ?_, hpn.sublist (List.take_sublist _ _), hpc.take _⟩
    · rw [ht]; simp [hu]
    · rw [ht]; exact ⟨u, rfl⟩
  have hi : Set.InjOn φ (↑(ext G b (z :: l)) : Set (List V)) := by
    intro p hp p' hp' h
    change p ∈ ext G b (z :: l) at hp
    change p' ∈ ext G b (z :: l) at hp'
    unfold φ at h
    have hdrop : p.drop (b + 1) = p'.drop (b + 1) := by
      rw [← List.drop_drop, ← List.drop_drop, drop_of_mem_ext (G := G) hp,
        drop_of_mem_ext (G := G) hp']
    rw [← List.take_append_drop (b + 1) p, ← List.take_append_drop (b + 1) p', h, hdrop]
  have h : ∑ r ∈ (ext G b (z :: l)).image φ, wt d b * exp (t * score w r) ≤
      ∑ r ∈ spaths G b z, wt d b * exp (t * score w r) :=
    sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => mul_nonneg (wt_nonneg _ _) (exp_pos _).le
  rw [sum_image hi] at h
  exact h

private lemma cut_le (w : V → ℝ) (hw : ∀ y, 0 ≤ w y) (t : ℝ) (x : V) (b a : ℕ) :
    cut G d w t x b a ≤ ∑ z, greenJ G d a x z * (w z * row G d w t z b) := by
  rw [greenJ_weighted G d x a (fun z => w z * row G d w t z b)]
  unfold cut
  rw [spaths, ext_add, sum_biUnion (ext_pairwiseDisjoint _ _)]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨z, l, rfl⟩ := List.exists_cons_of_ne_nil
    (ne_nil_of_mem_ext (G := G) (List.cons_ne_nil x []) hq)
  change _ ≤ wt d a * (w z * row G d w t z b)
  rw [← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (ext_row_le G d w t (x := x) (a := a) hq b) (mul_nonneg (wt_nonneg d a) (hw z)))
  rw [mul_sum]
  refine le_of_eq (sum_congr rfl fun p hp => ?_)
  rw [drop_of_mem_ext hp]
  simp only [tip, wt, pow_add, mul_inv]
  ring

private lemma row_sub_le (w : V → ℝ) (t : ℝ) (x : V) (j : ℕ) :
    row G d w t x j - ∑ z, greenJ G d j x z ≤
      t * ∑ b ∈ range (j + 1), cut G d w t x b (j - b) := by
  have hc : ∑ z, greenJ G d j x z = ∑ _p ∈ spaths G j x, wt d j := by
    simp only [sum_greenJ, sum_const, nsmul_eq_mul, wt]
  calc
    _ = ∑ p ∈ spaths G j x, wt d j * (exp (t * score w p) - 1) := by
      rw [row, hc, ← sum_sub_distrib]
      exact sum_congr rfl fun p _ => by rw [mul_sub, mul_one]
    _ ≤ ∑ p ∈ spaths G j x, ∑ b ∈ range (j + 1),
        t * (wt d j * tip w (p.drop b) * exp (t * score w (p.take (b + 1)))) := by
      refine sum_le_sum fun p hp => ?_
      have h := mul_le_mul_of_nonneg_left (score_mark w t p) (wt_nonneg d j)
      rw [(mem_spaths.mp hp).1, mul_sum] at h
      exact h.trans_eq (sum_congr rfl fun _ _ => by ring)
    _ = _ := by
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun b hb => ?_
      have hb' := mem_range.mp hb
      rw [cut, show j - b + b = j by omega, mul_sum]

private lemma cuts_le (w : V → ℝ) (hw : ∀ y, 0 ≤ w y) (t : ℝ) (x : V) :
    (∑ j ∈ range (Fintype.card V), ∑ b ∈ range (j + 1), cut G d w t x b (j - b)) ≤
      ∑ z, green G d x z * (w z * potential G d w t z) := by
  let n := Fintype.card V
  rw [sum_range_diag_flip n (cut G d w t x)]
  calc
    _ ≤ ∑ b ∈ range n, ∑ a ∈ range n, ∑ z, greenJ G d a x z * (w z * row G d w t z b) := by
      refine sum_le_sum fun b _ => le_trans (sum_le_sum fun a _ => cut_le G d w hw t x b a) ?_
      refine sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (Nat.sub_le n b)) ?_
      exact fun a _ _ => sum_nonneg fun z _ => mul_nonneg (greenJ_nonneg _ _ _)
        (mul_nonneg (hw z) (row_nonneg G d w t z b))
    _ = ∑ b ∈ range n, ∑ z, green G d x z * (w z * row G d w t z b) := by
      refine sum_congr rfl fun b _ => ?_
      rw [sum_comm]
      simp only [green, sum_mul, n]
    _ = _ := by
      rw [sum_comm]
      simp only [potential, mul_sum, n]

/-- Finite first-moment to exponential-moment bound, valid simultaneously for
all lengths. Only the elementary Green row-mass inequality is needed. -/
theorem potential_le {w : V → ℝ} {t A : ℝ}
    (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hw : ∀ y, 0 ≤ w y) (ht : 0 ≤ t)
    (hA : ∀ y, (∑ z, green G d y z * w z) ≤ A)
    (hsmall : t * A ≤ 1 / 2) (x : V) :
    potential G d w t x ≤ 2 * (Fintype.card V : ℝ) * (((d : ℝ) + 1) / d) := by
  let F := potential G d w t
  obtain ⟨y, _, hy⟩ := exists_max_image (univ : Finset V) F ⟨x, mem_univ x⟩
  have hF : 0 ≤ F y := sum_nonneg fun j _ => row_nonneg G d w t y j
  have hb : (∑ j ∈ range (Fintype.card V), ∑ z, greenJ G d j y z) ≤
      (Fintype.card V : ℝ) * (((d : ℝ) + 1) / d) := by
    have h := sum_le_sum (s := range (Fintype.card V))
      fun j _ => sum_greenJ_le (G := G) hd hdeg j y
    simpa only [sum_const, card_range, nsmul_eq_mul] using h
  have hm : (∑ z, green G d y z * (w z * F z)) ≤ A * F y := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hA y) hF)
    rw [sum_mul]
    refine sum_le_sum fun z _ => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hy z (mem_univ z)) (hw z)) (green_nonneg _ _)
  have hc : F y - (∑ j ∈ range (Fintype.card V), ∑ z, greenJ G d j y z) ≤
      t * (A * F y) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ((cuts_le G d w hw t y).trans hm) ht)
    change (∑ j ∈ range (Fintype.card V), row G d w t y j) - _ ≤ _
    rw [← sum_sub_distrib, mul_sum]
    exact sum_le_sum fun j _ => row_sub_le G d w t y j
  refine (hy x (mem_univ x)).trans ?_
  rw [← mul_assoc] at hc
  linarith only [hb, hc, mul_le_mul_of_nonneg_right hsmall hF]

/-- The total bare mass of high-score prefixes, without conditioning on
survival or an endpoint. A first-crossing antichain is not required. -/
theorem tail_le {w : V → ℝ} {t A : ℝ}
    (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hw : ∀ y, 0 ≤ w y) (ht : 0 ≤ t)
    (hA : ∀ y, (∑ z, green G d y z * w z) ≤ A)
    (hsmall : t * A ≤ 1 / 2) (x : V) (s : ℝ) :
    (∑ j ∈ range (Fintype.card V), ∑ p ∈ spaths G j x,
      if s ≤ score w p then ((d : ℝ) ^ j)⁻¹ else 0) ≤
      2 * (Fintype.card V : ℝ) * (((d : ℝ) + 1) / d) * exp (-(t * s)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (potential_le G d hd hdeg hw ht hA hsmall x) (exp_pos (-(t * s))).le)
  unfold potential row
  simp only [sum_mul]
  refine sum_le_sum fun j _ => sum_le_sum fun p _ => ?_
  split_ifs with h
  · rw [mul_assoc, ← exp_add]
    exact le_mul_of_one_le_right (wt_nonneg d j)
      (one_le_exp_iff.mpr (by linarith only [mul_le_mul_of_nonneg_left h ht]))
  · exact mul_nonneg (mul_nonneg (wt_nonneg d j) (exp_pos _).le) (exp_pos _).le

end CriticalCounting.HardCore.Walk.ScoreExp

end
