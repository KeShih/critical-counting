import DegreeFree.Ising.Gram
import DegreeFree.Ising.Parameters
import CriticalCounting.Walks.Ising.FinalParams

/-! One rational edge estimate. The root is the first endpoint of the
edge to insert. The output coordinate is the unused opposite endpoint. -/
namespace CriticalCounting.Threshold.Spin
open Finset Slot CriticalCounting.Walks.Ising

variable {E V : Type} [DecidableEq E] [Fintype E] {d : ℕ} [NeZero d]

def Program.output (P : Program E d) (a : Slot E) (S : Finset E) : ℚ :=
  Final.mansQ (network E) (rootMix (P.back (P.layout.oracle a S) 0 (height E d)) a) S (opp a)

def estimate (L : Layout E d) (t : E → ℚ) (q : ℕ) (e : E) (S : Finset E) :=
  1 + (d:ℚ) * t e * (configure L t q).output (e,true) S

variable [Fintype V] [DecidableEq V] {L : Layout E d} {edge : E → V × V}
  {t : E → ℚ} {A : Finset E} {e : E}

theorem output_accuracy (hd : 2 ≤ d) (hl : L.Fits edge) (hf : Feasible A edge d)
    (ht : Bounded t d) (q : ℕ) (he : e ∉ A) :
    |((configure L t q).output (e,true) Aᶜ : ℝ) -
      corr A edge (coupling t) (edge e) / d| ≤ 1 / (divisor (Fintype.card E) q:ℝ) := by
  let P := configure L t q
  let a : Slot E := (e,true)
  let r := 1 / (radiusDen (Fintype.card E) d q:ℝ)
  have hr : 0 < r := one_div_pos.mpr (by exact_mod_cast radiusDen_pos _ _ _)
  have hn : d * A.card + d ≤ height E d :=
    Nat.add_le_add_right (Nat.mul_le_mul_left d (card_le_univ _)) _
  have hh := ((P.exact_oracle a Aᶜ).readout (configured ht L q) hl he hd hf hn hr
    (configured_bound L t q) (opp a)).trans (radius_bound E d q)
  have hx : entry A edge (coupling t) a d (opp a) =
      corr A edge (coupling t) (edge e) / d := by
    simp [entry,visible,raw,a,opp,site,he]
  rw [← hx]
  rw [Program.output,Final.cast_mansQ]
  exact hh

omit [DecidableEq E] [Fintype E] [NeZero d] in
theorem true_ratio_bound (hd : 2 ≤ d) (ht : Bounded t d) (A : Finset E) (edge : E → V × V)
    (e : E) : 1/2 ≤ 1 + coupling t e * corr A edge (coupling t) (edge e) := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hb := corr_le_one A edge (coupling t) (fun e _ => (ht.real e).trans_lt (crit_lt hd _))
    (edge e).1 (edge e).2
  rw [Prod.mk.eta] at hb
  have hc : |coupling t e| ≤ 1/2 :=
    (ht.real e).trans (one_div_le_one_div_of_le (by norm_num) hd')
  have hu := mul_le_mul hc hb (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hu
  linarith [(abs_le.mp hu).1]

theorem estimate_accuracy (hd : 2 ≤ d) (hl : L.Fits edge) (hf : Feasible A edge d)
    (ht : Bounded t d) (q : ℕ) (he : e ∉ A) :
    |(estimate L t q e Aᶜ:ℝ) / (Z (insert e A) edge (coupling t) / Z A edge (coupling t)) - 1| ≤
      2 / (divisor (Fintype.card E) q:ℝ) := by
  let Y := corr A edge (coupling t) (edge e)
  let x := ((configure L t q).output (e,true) Aᶜ:ℝ)
  let R := 1 + coupling t e * Y
  have hb : 1/2 ≤ R := true_ratio_bound hd ht _ _ _
  have hr : 0 < R := by linarith
  have hu : |(d:ℝ) * coupling t e| ≤ 1 := by
    have hu' := (Rat.cast_le (K := ℝ)).mpr (ht.take (NeZero.pos d) e)
    push_cast at hu'
    exact hu'
  have ha := mul_le_mul hu (output_accuracy hd hl hf ht q he) (abs_nonneg _) zero_le_one
  rw [← abs_mul,one_mul] at ha
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
  have hx : (estimate L t q e Aᶜ:ℝ) - R = d * coupling t e * (x - Y / d) := by
    simp only [estimate,Rat.cast_add,Rat.cast_mul,Rat.cast_one,Rat.cast_natCast,R,x,coupling]
    field_simp
    ring
  rw [insert_ratio _ _ _ (fun i _ => (ht.real i).trans_lt (crit_lt hd _)) he]
  change |(estimate L t q e Aᶜ:ℝ) / R - 1| ≤ _
  rw [div_sub_one hr.ne',hx,abs_div,abs_of_pos hr,div_le_iff₀ hr]
  refine ha.trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

#print axioms estimate_accuracy
end CriticalCounting.Threshold.Spin
