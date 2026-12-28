import CritFPTAS.CA1V2_P16_Predict

/-!
# P16. Centering a real prefix potential over all physical slots

Use the difference at every possible extension, including extensions
which cease to be live. The resulting coefficients implement the B28
increment. Their quadratic variation costs at most the slot average
of the squared changes in potential.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.Predict
open Finset AH SCB25 SCProb
variable {d t : ℕ} (F : List (Fin d) → ℝ)

def step (l : List (Letter d)) (k : Fin d) :=
  F (l.map rawSlot ++ [k]) - F (l.map rawSlot)

def drift (l : List (Letter d)) := (∑ k, step F l k) / d

def hedge : Policy d := fun l k => ((-step F l k / d : ℝ) : ℂ)

def moveSq (l : List (Letter d)) := (∑ k, step F l k ^ 2) / d

def changes (w : Word d t) := ∑ j ∈ range t, moveSq F ((wordToList w).take j)

def driftSum (w : Word d t) := ∑ j ∈ range t, drift F ((wordToList w).take j)

lemma linear_inc (hd : 2 ≤ d) (l : List (Letter d)) (b : Letter d) :
    ReL rawSlot (fun _ => True) (hedge F) l b = step F l (rawSlot b) - drift F l := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have he : linIncB rawSlot (hedge F l) b =
      (∑ k, hedge F l k) - (d : ℂ) * hedge F l (rawSlot b) := by
    simp only [linIncB,slotMul,sub_mul,one_mul,sum_sub_distrib,ite_mul,
      mul_ite,mul_one,mul_zero,zero_mul,sum_ite_eq,mem_univ,if_true]
  simp only [ReL,frozen,if_true,he,hedge,← Complex.ofReal_sum,← Complex.ofReal_natCast,
    ← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.ofReal_re,drift,
    ← Finset.sum_div,sum_neg_distrib]
  field_simp
  ring

lemma increments (hd : 2 ≤ d) (l : List (Letter d)) :
    pathSum (ReL rawSlot (fun _ => True) (hedge F)) l =
    F (l.map rawSlot) - F [] - pathSum (fun u _ => drift F u) l := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l b ih =>
    rw [pathSum_concat,pathSum_concat,ih,linear_inc F hd]
    simp only [List.map_append,List.map_singleton,step]
    ring

theorem terminal (hd : 2 ≤ d) (w : Word d t) :
    F ((wordToList w).map rawSlot) = linear (hedge F) w + (F [] + driftSum F w) := by
  rw [linear,increments F hd,pathSum_eq_sum_take,wordToList_length,driftSum]
  ring

lemma fee_hedge (hd : 2 ≤ d) (l : List (Letter d)) : fee (hedge F) l ≤ moveSq F l := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  simp only [fee,hedge,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_neg,
    abs_of_pos hd',← Finset.sum_div,div_pow,moveSq]
  rw [div_le_div_iff₀ (by positivity) hd']
  have hc : (∑ k, |step F l k|)^2 ≤ d * ∑ k, step F l k ^ 2 := by
    simpa [sq_abs] using sq_sum_le_card_mul_sum_sq (s := univ) (f := fun k => |step F l k|)
  exact (mul_le_mul_of_nonneg_right hc hd'.le).trans_eq (by ring)

theorem changes_bound (hd : 2 ≤ d) (w : Word d t) :
    variation (hedge F) w ≤ changes F w :=
  sum_le_sum fun _ _ => fee_hedge F hd _

lemma linear_eq (L R : Policy d) (w : Word d t)
    (he : ∀ j < t, L ((wordToList w).take j) = R ((wordToList w).take j)) :
    linear L w = linear R w := by
  suffices ∀ l : List (Letter d), (∀ j < l.length,
      L (l.take j) = R (l.take j)) →
      pathSum (ReL rawSlot (fun _ => True) L) l =
      pathSum (ReL rawSlot (fun _ => True) R) l by
    refine this (wordToList w) fun j hj => ?_
    rw [wordToList_length] at hj
    exact he j hj
  intro l
  induction l using List.reverseRecOn with
  | nil => intro _; rfl
  | append_singleton l b ih =>
    intro he
    have he' := he l.length (by simp)
    rw [List.take_left] at he'
    have hs (j : ℕ) (hj : j < l.length) := he j (by simp; omega)
    rw [pathSum_concat,pathSum_concat,ih (fun j hj => by
      simpa only [List.take_append_of_le_length hj.le] using hs j hj)]
    simp only [ReL,frozen,if_true,he']

lemma prefix_eq (good : Word d t → Prop) (budget : Word d t → ℝ)
    (hd : 2 ≤ d) (hp : ∀ w, good w → changes F w ≤ budget w)
    (w : Word d t) (hw : good w) :
    linear (guard good budget (hedge F)) w = linear (hedge F) w := by
  exact linear_eq _ _ w fun _ hj => guard_eq good budget (hedge F)
    (fun b hb => (changes_bound F hd b).trans (hp b hb)) w hw hj

end CritFPTAS.CA1V2J.P16.Predict
end
