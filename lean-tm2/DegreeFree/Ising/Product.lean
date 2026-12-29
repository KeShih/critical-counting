import DegreeFree.Ising.Readout
import Mathlib.Algebra.BigOperators.Fin

/-!
Multiplying the estimates in edge order. At the r-th insertion the
inactive set is the suffix starting at r, including the edge itself.
-/

namespace CriticalCounting.Threshold.Spin
open Finset Slot CriticalCounting.Walks.Ising

variable {m d : ℕ}

def before (m k : ℕ) : Finset (Fin m) := univ.filter fun e => e.val < k

theorem next_before (e : Fin m) :
    before m (e.val+1) = insert e (before m e.val) := by
  ext a
  simp only [before,mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff]
  omega

theorem suffix (e : Fin m) : e ∉ before m e.val := by simp [before]

theorem telescoping (f : ℕ → ℝ) (hp : ∀ k, 0 < f k) (m : ℕ) :
    (∏ i : Fin m, f (i.val+1) / f i.val) = f m / f 0 := by
  rw [← Finset.prod_range (fun i => f (i+1) / f i)]
  induction m with
  | zero => simp [(hp 0).ne']
  | succ m ih =>
    rw [prod_range_succ,ih]
    field_simp [(hp m).ne']

theorem cumulative (m q : ℕ) (hq : 1 ≤ q) :
    (m:ℝ) * (2 / (divisor m q:ℝ)) ≤ 1/4 ∧
    4/3 * ((m:ℝ) * (2 / (divisor m q:ℝ))) ≤ 1 / q := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  rw [divisor]
  push_cast
  constructor <;> field_simp <;> nlinarith [Nat.cast_nonneg (α := ℝ) m]

variable [NeZero d]

def normalized (L : Layout (Fin m) d) (t : Fin m → ℚ) (q : ℕ) : ℚ :=
  ∏ e, estimate L t q e (before m e.val)ᶜ

variable {V : Type} [Fintype V] [DecidableEq V] {edge : Fin m → V × V}
  {t : Fin m → ℚ} {L : Layout (Fin m) d}

theorem normalized_accuracy (hd : 2 ≤ d) (hl : L.Fits edge) (hf : Feasible univ edge d)
    (ht : Bounded t d) {q : ℕ} (hq : 1 ≤ q) :
    0 < Z univ edge (coupling t) / Z ∅ edge (coupling t) ∧
    |(normalized L t q:ℝ) / (Z univ edge (coupling t) / Z ∅ edge (coupling t)) - 1| ≤ 1 / q := by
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
      estimate_accuracy hd hl (hf.mono (subset_univ _)) ht q (suffix i)
  · simpa only [card_univ,Fintype.card_fin] using (cumulative m q hq).1
  · simpa only [card_univ,Fintype.card_fin] using (cumulative m q hq).2

#print axioms normalized_accuracy
end CriticalCounting.Threshold.Spin
