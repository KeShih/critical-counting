import DegreeFree.Geometry
import DegreeFree.StarPair

/-! The mass of missing ports at criticality, before removing marked slots. -/

namespace CriticalCounting.Threshold.Spin
open Finset
noncomputable section

variable {V E : Type} [DecidableEq V]

def vacancy (A : Finset E) (edge : E → V × V) (d : ℕ) (v : V) : ℝ :=
  (d : ℝ) + 1 - degree A edge v

def crit (d : ℕ) (_ : E) : ℝ := 1 / (d : ℝ)

theorem crit_pos {d : ℕ} (hd : 2 ≤ d) (e : E) : 0 < crit d e := by
  have : 0 < d := by omega
  unfold crit
  positivity

theorem crit_lt {d : ℕ} (hd : 2 ≤ d) (e : E) : crit d e < 1 := by
  have h : (2:ℝ) ≤ d := by exact_mod_cast hd
  unfold crit
  exact (div_lt_one (by linarith)).mpr (by linarith)

theorem crit_abs {d : ℕ} (hd : 2 ≤ d) (e : E) : |crit d e| < 1 := by
  rw [abs_of_pos (crit_pos hd e)]
  exact crit_lt hd e

variable {A : Finset E} {edge : E → V × V} {d : ℕ} {v y : V} {e : E}

theorem Feasible.vacancy_nonneg (h : Feasible A edge d) (v : V) :
    0 ≤ vacancy A edge d v := sub_nonneg.mpr (by exact_mod_cast h.bound v)

theorem vacancy_iso (h : Isolated A edge v) (d : ℕ) : vacancy A edge d v = (d : ℝ)+1 := by
  simp [vacancy, degree_zero h]

theorem vacancy_marked {j : ℕ} (h : degree A edge v + j ≤ d) :
    (j : ℝ) + 1 ≤ vacancy A edge d v := by
  have hh : (degree A edge v : ℝ) + j ≤ d := by exact_mod_cast h
  unfold vacancy
  linarith

variable [Fintype V]

def Cplus (A : Finset E) (edge : E → V × V) (d : ℕ) (v z : V) : ℝ :=
  corr A edge (crit d) (v,z)

def total (A : Finset E) (edge : E → V × V) (d : ℕ) (v : V) : ℝ :=
  ∑ z, vacancy A edge d z * Cplus A edge d v z

theorem Cplus_abs (hd : 2 ≤ d) (A : Finset E) (edge : E → V × V) (v y : V) :
    |Cplus A edge d v y| ≤ 1 := corr_le_one _ _ _ (fun i _ => crit_abs hd i) _ _

theorem Cplus_nonneg (hd : 2 ≤ d) (A : Finset E) (edge : E → V × V) (v y : V) :
    0 ≤ Cplus A edge d v y :=
  (abs_nonneg _).trans (comparison A edge (crit d) (crit d) (fun e _ => crit_lt hd e)
    (fun e _ => (abs_of_pos (crit_pos hd e)).le) _)

theorem Cplus_sym (A : Finset E) (edge : E → V × V) (d : ℕ) (v y : V) :
    Cplus A edge d v y = Cplus A edge d y v := corr_sym _ _ _ _ _

theorem Cplus_self (hd : 2 ≤ d) (A : Finset E) (edge : E → V × V) (v : V) :
    Cplus A edge d v v = 1 := corr_self _ _ _ (fun e _ => crit_abs hd e) _

theorem vacancy_le_total (hd : 2 ≤ d) (h : Feasible A edge d) (v : V) :
    vacancy A edge d v ≤ total A edge d v := by
  have h1 : vacancy A edge d v * Cplus A edge d v v ≤ total A edge d v :=
    single_le_sum (f := fun z => vacancy A edge d z * Cplus A edge d v z)
      (fun z _ => mul_nonneg (h.vacancy_nonneg _) (Cplus_nonneg hd _ _ _ _)) (mem_univ v)
  rwa [Cplus_self hd, mul_one] at h1

theorem total_iso (hd : 2 ≤ d) (h : Isolated A edge v) : total A edge d v = (d : ℝ)+1 := by
  rw [total, sum_eq_single_of_mem v (mem_univ _), Cplus_self hd, mul_one, vacancy_iso h]
  intro z _ hz
  rw [Cplus, corr_eq_zero_of_isolated h hz.symm, mul_zero]

variable [DecidableEq E]

theorem corr_insert_ends (A : Finset E) (edge : E → V × V) (t : E → ℝ)
    (he : e ∉ A) (ht : ∀ a ∈ insert e A, |t a| < 1)
    (z : V) (hb : Ends (edge e) v y) :
    (1 + t e * corr A edge t (v,y)) * corr (insert e A) edge t (v,z) =
      corr A edge t (v,z) + t e * corr A edge t (y,z) := by
  have hn := num_insert A edge t he (pair (v,z))
  have hspin : (fun x => pair (v,z) x * pair (edge e) x) = pair (y,z) := by
    funext x
    rw [hb.pair_eq,cancel_spin]
  rw [hspin] at hn
  have h₀ := fun a (ha : a ∈ A) => ht a (mem_insert_of_mem ha)
  have hz := (Z_pos A edge t h₀).ne'
  have hz' := (Z_pos (insert e A) edge t ht).ne'
  have hi := insert_ratio A edge t h₀ he
  unfold corr at *
  rw [hb.pair_eq] at hi
  rw [← hi, hn]
  field_simp

theorem vacancy_sum_insert (he : e ∉ A) (hb : Ends (edge e) v y) (hne : v ≠ y)
    (d : ℕ) (f : V → ℝ) :
    ∑ z, vacancy (insert e A) edge d z * f z =
      (∑ z, vacancy A edge d z * f z) - f v - f y := by
  have hh (z : V) : vacancy (insert e A) edge d z * f z =
      vacancy A edge d z * f z - (if v = z then f z else 0) - (if y = z then f z else 0) := by
    unfold vacancy
    rw [degree_insert he]
    have hi : ((edge e).1 = z ∨ (edge e).2 = z) ↔ (v = z ∨ y = z) := by
      rcases hb with h|h <;> simp [h,or_comm]
    simp only [hi]
    by_cases hv : v = z
    · subst z
      simp [hne.symm]
      ring
    · by_cases hy : y = z <;> simp [hy,hv]
      ring
  simp_rw [hh]
  rw [sum_sub_distrib, sum_sub_distrib]
  simp

theorem total_insert (hd : 2 ≤ d) (he : e ∉ A) (hb : Ends (edge e) v y) (hne : v ≠ y) :
    (1 + crit d e * Cplus A edge d v y) * total (insert e A) edge d v =
    total A edge d v + crit d e * total A edge d y -
      (1 + crit d e) * (1 + Cplus A edge d v y) := by
  let f := fun z => Cplus A edge d v z + crit d e * Cplus A edge d y z
  calc
    _ = ∑ z, vacancy (insert e A) edge d z * f z := by
      rw [total,mul_sum]
      apply sum_congr rfl
      intro z _
      rw [mul_left_comm]
      exact congrArg (_ * ·) (corr_insert_ends _ _ (crit d) he (fun i _ => crit_abs hd i) z hb)
    _ = _ := by
      rw [vacancy_sum_insert he hb hne]
      unfold f total
      simp only [mul_add, sum_add_distrib, Cplus_self hd, Cplus_sym A edge d y v]
      simp_rw [mul_left_comm (vacancy A edge d _) (crit d e), ← mul_sum]
      ring

theorem total_le (hd : 2 ≤ d) (h : Feasible A edge d) (v : V) :
    total A edge d v ≤ (d : ℝ)+1 := by
  induction A using Finset.strongInductionOn generalizing v with
  | _ A ih =>
    by_cases hv : Isolated A edge v
    · exact (total_iso hd hv).le
    unfold Isolated at hv
    push Not at hv
    obtain ⟨e,he,hv⟩ := hv
    let y := other v (edge e)
    have hb : Ends (edge e) v y := ends_other (or_iff_not_imp_left.mpr hv)
    have hh := h.mono (erase_subset e A)
    have hi (z : V) := ih _ (erase_ssubset he) hh z
    have hp := total_insert hd (notMem_erase e A) hb (hb.ne (h.simple e he))
    rw [insert_erase he] at hp
    have hc := Cplus_nonneg hd (A.erase e) edge v y
    have ht := crit_pos hd e
    have ht' : crit d e * (d : ℝ) = 1 := div_mul_cancel₀ _ (by exact_mod_cast (by omega : d ≠ 0))
    apply (mul_le_mul_iff_right₀ (show 0 < 1 + crit d e * Cplus (A.erase e) edge d v y
      by positivity)).mp
    have h1 := mul_le_mul_of_nonneg_left (hi y) ht.le
    rw [hp]
    linarith only [hi v,h1,ht',hc,mul_nonneg ht.le hc,
      mul_nonneg (mul_nonneg ht.le hc) (Nat.cast_nonneg (α := ℝ) d)]

#print axioms total_le
end
end CriticalCounting.Threshold.Spin
