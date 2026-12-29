import Ising64.Configure

/-! Coordinate recovery and multiplicative reconstruction for the shorter table. -/
namespace CriticalCounting.Threshold.Spin.Fast
open Finset Slot CriticalCounting.Walks.Ising

variable {E V : Type} [DecidableEq E] [Fintype E] {d : ℕ} [NeZero d]

def output (P : Program E d) (a : Slot E) (S : Finset E) (s : ℕ) : ℚ :=
  Final.mansQ (network E)
    (rootMix (back P (oracle P.layout a S) 0 (height (Fintype.card E) d s)) a) S (opp a)

def estimate (L : Layout E d) (t : E → ℚ) (s : ℕ) (e : E) (S : Finset E) :=
  1 + (d:ℚ) * t e * output (program L t s) (e,true) S s

section
variable {s q : ℕ}
variable [Fintype V] [DecidableEq V] {L : Layout E d} {edge : E → V × V}
  {t : E → ℚ} {A : Finset E} {e : E}

theorem output_accuracy (hd : 2 ≤ d) (hl : L.Fits edge) (hf : Feasible A edge d)
    (ht : Bounded t d) (f : Fits (Fintype.card E) d q s) (he : e ∉ A) :
    |(output (program L t s) (e,true) Aᶜ s : ℝ) -
      corr A edge (coupling t) (edge e) / d| ≤ 1 / (divisor (Fintype.card E) q:ℝ) := by

  let P := program L t s
  let a : Slot E := (e,true)
  have hr : (0:ℝ) < 1 / (radius s:ℝ) :=
    one_div_pos.mpr (by exact_mod_cast radius_pos s)
  have hh := (read_error (P := P) (a := a) hl he hd hf (ready L ht f.positive)
    (accurate P a Aᶜ) hr (f.local_error L t) (f.tail hd A) (opp a)).trans f.precision
  have hx : entry A edge (coupling t) a d (opp a) =
      corr A edge (coupling t) (edge e) / d := by
    simp [entry,visible,raw,a,opp,site,he]
  rw [← hx]
  rw [output,Final.cast_mansQ]
  exact hh

theorem estimate_accuracy (hd : 2 ≤ d) (hl : L.Fits edge) (hf : Feasible A edge d)
    (ht : Bounded t d) (f : Fits (Fintype.card E) d q s) (he : e ∉ A) :
    |(estimate L t s e Aᶜ:ℝ) / (Z (insert e A) edge (coupling t) / Z A edge (coupling t)) - 1| ≤
      2 / (divisor (Fintype.card E) q:ℝ) := by
  let Y := corr A edge (coupling t) (edge e)
  let x := (output (program L t s) (e,true) Aᶜ s:ℝ)
  let R := 1 + coupling t e * Y
  have hb : 1/2 ≤ R := true_ratio_bound hd ht _ _ _
  have hr : 0 < R := by linarith
  have hu : |(d:ℝ) * coupling t e| ≤ 1 := by
    have hu' := (Rat.cast_le (K := ℝ)).mpr (ht.take (NeZero.pos d) e)
    push_cast at hu'
    exact hu'
  have ha := mul_le_mul hu (output_accuracy hd hl hf ht f he) (abs_nonneg _) zero_le_one
  rw [← abs_mul,one_mul] at ha
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
  have hx : (estimate L t s e Aᶜ:ℝ) - R = d * coupling t e * (x - Y / d) := by
    simp only [estimate,Rat.cast_add,Rat.cast_mul,Rat.cast_one,Rat.cast_natCast,R,x,coupling]
    field_simp
    ring
  rw [insert_ratio _ _ _ (fun i _ => (ht.real i).trans_lt (crit_lt hd _)) he]
  change |(estimate L t s e Aᶜ:ℝ) / R - 1| ≤ _
  rw [div_sub_one hr.ne',hx,abs_div,abs_of_pos hr,div_le_iff₀ hr]
  refine ha.trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

#print axioms estimate_accuracy
end

variable {m s q : ℕ}
def normalized (L : Layout (Fin m) d) (t : Fin m → ℚ) (s : ℕ) : ℚ :=
  ∏ e, estimate L t s e (before m e.val)ᶜ

variable {V : Type} [Fintype V] [DecidableEq V] {edge : Fin m → V × V}
  {t : Fin m → ℚ} {L : Layout (Fin m) d}

theorem normalized_accuracy (hd : 2 ≤ d) (hl : L.Fits edge) (hf : Feasible univ edge d)
    (ht : Bounded t d) (hs : Fits m d q s) (hq : 1 ≤ q) :
    0 < Z univ edge (coupling t) / Z ∅ edge (coupling t) ∧
    |(normalized L t s:ℝ) / (Z univ edge (coupling t) / Z ∅ edge (coupling t)) - 1| ≤ 1 / q := by
  let f := fun k => Z (before m k) edge (coupling t)
  have hp (B : Finset (Fin m)) : 0 < Z B edge (coupling t) :=
    Z_pos B edge (coupling t) fun i _ => (ht.real i).trans_lt (crit_lt hd i)
  refine ⟨div_pos (hp _) (hp _),?_⟩
  have hprod := telescoping f (fun _ => hp _) m
  have h0 : before m 0 = ∅ := by simp [before]
  have hm : before m m = univ := by ext e; simp [before]
  have he : f m / f 0 = Z univ edge (coupling t) / Z ∅ edge (coupling t) := by
    simp only [f,h0,hm]
  rw [normalized,Rat.cast_prod,← he,← hprod,← prod_div_distrib]
  refine (Final.prod_rel_err _ _ (u := 2 / (divisor m q:ℝ)) (by positivity) ?_ ?_).trans ?_
  · intro i _
    dsimp only [f]
    rw [next_before]
    simpa only [Fintype.card_fin] using
      estimate_accuracy hd hl (hf.mono (subset_univ _)) ht (q := q) (s := s) (by simpa only [Fintype.card_fin] using hs) (suffix i)
  · simpa only [card_univ,Fintype.card_fin] using (cumulative m q hq).1
  · simpa only [card_univ,Fintype.card_fin] using (cumulative m q hq).2

#print axioms normalized_accuracy
end CriticalCounting.Threshold.Spin.Fast
