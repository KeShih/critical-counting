import CritFPTAS.sncubeFinal

/-!
# P16. Recovering the optional partition sum from signed restrictions

Use the restricted sum on every set of available sites. Subtract all
placements using only strictly smaller supports to define the connected
coefficient. This gives an exact hard-core representation without an
inverse to the map from histories to records. For a marked fibre the
second recursion removes the same unmarked sum on the unused sites.
Only then do we take norms and apply B20 to that unmarked sum.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.Connected
open Finset SCCube
set_option maxHeartbeats 650000
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Piece (ι : Type) := {s : Finset ι // s.Nonempty}

def system (ι : Type) [DecidableEq ι] : PlacementSys ι (Piece ι) where
  supp := Subtype.val
  supp_nonempty := Subtype.property
  conflict a b := (a.val ∩ b.val).Nonempty
  conflict_refl a := by simpa using a.property
  conflict_symm a b h := by rwa [inter_comm]
  conflict_meet _ _ h := h

def inside (S : Finset ι) := univ.filter fun C : Piece ι => C.val ⊆ S
def proper (S : Finset ι) := univ.filter fun C : Piece ι => C.val ⊂ S

lemma split (a : Piece ι → ℂ) (S : Finset ι) (hS : S.Nonempty) :
    (system ι).partSum a (inside S) = (system ι).partSum a (proper S) + a ⟨S,hS⟩ := by
  classical
  let C : Piece ι := ⟨S,hS⟩
  have hc : C ∈ inside S := by simp [inside,C]
  have he : (inside S).erase C = proper S := by
    ext B
    simp only [inside,proper,mem_erase,mem_filter,mem_univ,true_and]
    exact ⟨fun h => Finset.ssubset_iff_subset_ne.mpr
      ⟨h.2,fun h' => h.1 (Subtype.ext h')⟩,
      fun h => ⟨fun h' => (Finset.ssubset_iff_subset_ne.mp h).2 (congrArg Subtype.val h'),h.1⟩⟩
  have hnil : (proper S).filter (fun B => ¬ (system ι).conflict B C) = ∅ := by
    refine eq_empty_of_forall_notMem fun B hb => ?_
    obtain ⟨hb,h⟩ := mem_filter.mp hb
    have hs := (mem_filter.mp hb).2.1
    apply h
    change (B.val ∩ S).Nonempty
    rw [inter_eq_left.mpr hs]
    exact B.property
  rw [N_b20_small.split_one (system ι) a ((system ι).partSum_split a) hc,
    he,hnil,N_b20_small.partSum_empty,mul_one]

variable (Z : Finset ι → ℂ)

/-- Connected activities computed only from signed sums on subsets. -/
def coeff (S : Finset ι) : ℂ :=
  Finset.strongInductionOn (p := fun _ => ℂ) S fun T ih =>
    Z T - (system ι).partSum (fun C => if h : C.val ⊂ T then ih C.val h else 0) (proper T)

lemma coeff_formula (S : Finset ι) :
    coeff Z S = Z S - (system ι).partSum (fun C => coeff Z C.val) (proper S) := by
  classical
  unfold coeff
  rw [Finset.strongInductionOn_eq]
  apply congrArg (Z S - ·)
  unfold PlacementSys.partSum
  refine sum_congr rfl fun A hA => prod_congr rfl fun C hc => ?_
  dsimp only
  rw [dif_pos ((mem_filter.mp (mem_powerset.mp (mem_filter.mp hA).1 hc)).2)]

theorem recover (hZ : Z ∅ = 1) (S : Finset ι) :
    (system ι).partSum (fun C => coeff Z C.val) (inside S) = Z S := by
  rcases S.eq_empty_or_nonempty with rfl | h
  · have hn : inside (∅ : Finset ι) = ∅ := by
      refine eq_empty_of_forall_notMem fun C hc => ?_
      exact C.property.ne_empty (subset_empty.mp (mem_filter.mp hc).2)
    rw [hn,N_b20_small.partSum_empty,hZ]
  rw [split _ S h]
  change _ + coeff Z S = _
  rw [coeff_formula Z S]
  ring

/-- The common signed first-order term and the B20 square load. -/
def exponent (η : ℝ) :=
  (∑ C : Piece ι, coeff Z C.val).re +
    b20C η * (system ι).Qsum η (fun C => ‖coeff Z C.val‖) univ

lemma optional (hZ : Z ∅ = 1) {η : ℝ} (hη : 0 < η) (T : Finset ι) :
    ‖Z (univ \ T)‖ ≤ Real.exp (exponent Z η) * Real.exp (η * T.card) := by
  let D := univ.filter fun C : Piece ι => (C.val ∩ T).Nonempty
  have he : univ \ D = inside (univ \ T) := by
    ext C
    simp only [D,inside,mem_sdiff,mem_filter,mem_univ,true_and]
    constructor
    · intro h i hi
      exact mem_sdiff.mpr ⟨mem_univ _,fun hj => h ⟨i,mem_inter.mpr ⟨hi,hj⟩⟩⟩
    · rintro h ⟨i,hi⟩
      exact (mem_sdiff.mp (h (mem_inter.mp hi).1)).2 (mem_inter.mp hi).2
  rw [← recover Z hZ,← he,← Real.exp_add]
  exact (system ι).b20 _ _ (fun _ => le_rfl) η hη T D fun C hc => (mem_filter.mp hc).2

variable (A : Finset ι → ℂ)

def required (S : Finset ι) : ℂ :=
  Finset.strongInductionOn (p := fun _ => ℂ) S fun T ih =>
    A T - ∑ U ∈ T.ssubsets, (if h : U ⊂ T then ih U h else 0) * Z (T \ U)

theorem separate (hZ : Z ∅ = 1) (S : Finset ι) :
    A S = ∑ T ∈ S.powerset, required Z A T * Z (S \ T) := by
  have he : required Z A S =
      A S - ∑ U ∈ S.ssubsets, required Z A U * Z (S \ U) := by
    unfold required
    rw [Finset.strongInductionOn_eq]
    refine congrArg (A S - ·) (sum_congr rfl fun U hU => ?_)
    rw [dif_pos (mem_ssubsets.mp hU)]
  rw [← add_sum_erase _ _ (mem_powerset.mpr (Subset.refl S)),Finset.sdiff_self,hZ,mul_one,he]
  exact (sub_add_cancel _ _).symm

def cost (η : ℝ) := ∑ T : Finset ι, ‖required Z A T‖ * Real.exp (η * T.card)

lemma cost_nonneg (η : ℝ) : 0 ≤ cost Z A η :=
  sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le

theorem estimate (hZ : Z ∅ = 1) {η : ℝ} (hη : 0 < η) :
    ‖A univ‖ ≤ Real.exp (exponent Z η) * cost Z A η := by
  rw [separate Z A hZ univ,powerset_univ,cost,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun T _ => ?_)
  rw [norm_mul,mul_left_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_left (optional Z hZ hη T) (norm_nonneg _)

end CritFPTAS.CA1V2J.P16.Connected
end
