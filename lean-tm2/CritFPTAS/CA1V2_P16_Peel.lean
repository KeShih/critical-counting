import CritFPTAS.CA1V2_P16_Ties

/-!
# P16. Charges for prescribed free marks

For each departure j subtract all charges on strictly smaller sets of
other marks before booking a new charge. The last term on the diagonal
carries the empty-set weight. A strict subfamily may already have paid
the entire bill, in which case the new charge is zero.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.Incident
open Finset Copies
variable {ι : Type} [DecidableEq ι] (f : Finset ι → ℝ)

def charge (j : ι) (S : Finset ι) : ℝ :=
  strongInductionOn (p := fun _ => ℝ) S fun T ih =>
    if j ∈ T then 0 else
      max 0 ((f (insert j T) - ∑ U ∈ T.ssubsets,
        (if h : U ⊂ T then ih U h else 0) * f (T \ U)) / f ∅)

lemma formula (j : ι) (S : Finset ι) :
    charge f j S = if j ∈ S then 0 else
      max 0 ((f (insert j S) - ∑ U ∈ S.ssubsets, charge f j U * f (S \ U)) / f ∅) := by
  unfold charge
  rw [Finset.strongInductionOn_eq]
  split
  · rfl
  congr 3
  refine sum_congr rfl fun U hU => ?_
  rw [dif_pos (mem_ssubsets.mp hU)]

lemma nonneg (j : ι) (S : Finset ι) : 0 ≤ charge f j S := by
  rw [formula]
  split
  · exact le_rfl
  exact le_max_left _ _

lemma singleton (j : ι) (hf : ∀ J, 0 ≤ f J) :
    charge f j ∅ = f {j} / f ∅ := by
  rw [formula]
  simp [ssubsets,max_eq_right (div_nonneg (hf {j}) (hf ∅))]

theorem peel (h : 0 < f ∅) : Peel f (charge f) := by
  intro j S hj
  rw [← add_sum_erase _ _ (mem_powerset.mpr (Subset.refl S)),Finset.sdiff_self,formula f j S,
    if_neg hj,← sub_le_iff_le_add,← div_le_iff₀ h]
  exact le_max_right _ _

/-- The full-set charge is zero once charges on proper subsets suffice. -/
theorem covered (h : 0 ≤ f ∅) (j : ι) (S : Finset ι)
    (hs : f (insert j S) ≤ ∑ U ∈ S.ssubsets, charge f j U * f (S \ U)) :
    charge f j S = 0 := by
  rw [formula]
  split
  · rfl
  exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) h)

/-- A factorized site costs just its one-site charge, even in the
presence of many other marked sites. -/
theorem independent (h : 0 < f ∅) (hf : ∀ J, 0 ≤ f J) (j : ι)
    (hfactor : ∀ S, j ∉ S → f (insert j S) ≤ f {j} / f ∅ * f S)
    (S : Finset ι) (hS : S.Nonempty) : charge f j S = 0 := by
  by_cases hj : j ∈ S
  · rw [formula,if_pos hj]
  refine covered f h.le j S ((hfactor S hj).trans ?_)
  have hc := single_le_sum (f := fun U => charge f j U * f (S \ U))
    (fun U _ => mul_nonneg (nonneg f j U) (hf _)) (empty_mem_ssubsets hS)
  rwa [Finset.sdiff_empty,singleton f j hf] at hc

variable [Fintype ι]

theorem load_of_independent (h : 0 < f ∅) (hf : ∀ J, 0 ≤ f J) (j : ι)
    (hfactor : ∀ S, j ∉ S → f (insert j S) ≤ f {j} / f ∅ * f S) :
    weight (charge f) j = f {j} / f ∅ := by
  rw [weight,sum_eq_single_of_mem ∅ (mem_univ _),singleton f j hf]
  exact fun A _ hA => independent f h hf j hfactor A (nonempty_iff_ne_empty.mpr hA)

omit [Fintype ι] in
theorem scaled (h : 0 < f ∅) (c : ℝ) (hc : 0 ≤ c) :
    Peel (fun T => c * f T) (charge f) := by
  intro j T hj
  have he := mul_le_mul_of_nonneg_left (peel f h j T hj) hc
  rw [Finset.mul_sum] at he
  exact he.trans_eq (sum_congr rfl fun _ _ => mul_left_comm _ _ _)

end CritFPTAS.CA1V2J.P16.Incident
end
