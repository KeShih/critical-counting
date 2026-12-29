import CritFPTAS.CA1V2_P16_Ties

/-!
# P16 (named alternate). A polymer cost satisfies Peel with word charges

ties.md:5–29 ((M2): components carrying names, "unordered collections of the
components"); words.md:136–140 (factorization of histories and coefficients).

Polymers `γ` carry a set `mk γ` of marked (free centred) sites, a nonnegative
weight `wt γ` and a compatibility relation. An admissible configuration is a set of
pairwise compatible polymers with pairwise disjoint marked sets. The polymer cost
of `J` is the total weight of the configurations whose marked sites are exactly
`J`. Proved:
* `cost_peel`: the cost satisfies `Copies.Peel` with the **word charge**
  `charge j A` = total weight of the polymers whose marked set is `insert j A`
  (remove the polymer through `j`; dropping its compatibility only enlarges the
  rest). A polymer marked at several sites is charged once per marked site, with
  its full weight (not as a product of per-site factors).
* `charge_weight`: the Peel load at `j` is the total weight of the polymers
  marked at `j`.
* `cost_empty_le`: the cost of the empty marked set is at most
  `exp (∑ unmarked weights)` (the required components with no name).

This is the abstract content of R2 in Peel form: once the required part of the
Fibre majorant is dominated by such a cost (an open D8 fact), the loads are the
word charges, bounded word by word at names (`altNamed.weight_le_rateP`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altNamed.Polymer
open Finset

variable {ι P : Type} [DecidableEq ι] [Fintype P] [DecidableEq P]
variable (mk : P → Finset ι) (wt : P → ℝ) (compat : P → P → Bool)

/-- Pairwise compatible polymers with pairwise disjoint marked sets. -/
def Adm (S : Finset P) : Prop :=
  ∀ γ ∈ S, ∀ γ' ∈ S, γ ≠ γ' → compat γ γ' = true ∧ Disjoint (mk γ) (mk γ')

instance (S : Finset P) : Decidable (Adm mk compat S) := by
  unfold Adm
  infer_instance

/-- The admissible configurations with marked set exactly `J`. -/
def configs (J : Finset ι) : Finset (Finset P) :=
  univ.filter fun S => Adm mk compat S ∧ S.biUnion mk = J

/-- The polymer cost of a marked set. -/
def cost (J : Finset ι) : ℝ := ∑ S ∈ configs mk compat J, ∏ γ ∈ S, wt γ

/-- The word charge: the polymers whose marked set is `insert j A`, `j ∉ A`. -/
def charge (j : ι) (A : Finset ι) : ℝ :=
  ∑ γ ∈ univ.filter (fun γ => mk γ = insert j A ∧ j ∉ A), wt γ

variable {mk wt compat}

lemma adm_mono {S S' : Finset P} (h : Adm mk compat S) (hs : S' ⊆ S) : Adm mk compat S' :=
  fun γ hγ γ' hγ' hne => h γ (hs hγ) γ' (hs hγ') hne

lemma biUnion_erase {S : Finset P} (h : Adm mk compat S) {γ : P} (hγ : γ ∈ S) :
    (S.erase γ).biUnion mk = S.biUnion mk \ mk γ := by
  ext x
  simp only [mem_biUnion, mem_erase, mem_sdiff]
  constructor
  · rintro ⟨γ', ⟨hne, hγ'⟩, hx⟩
    refine ⟨⟨γ', hγ', hx⟩, fun hx' => ?_⟩
    exact disjoint_left.mp (h γ' hγ' γ hγ hne).2 hx hx'
  · rintro ⟨⟨γ', hγ', hx⟩, hx'⟩
    refine ⟨γ', ⟨fun he => hx' (he ▸ hx), hγ'⟩, hx⟩

lemma insert_sdiff {j : ι} {T M : Finset ι} (hj : j ∉ T) (hjm : j ∈ M) :
    insert j T \ M = T \ M.erase j := by
  ext x
  simp only [mem_sdiff, mem_insert, mem_erase]
  constructor
  · rintro ⟨hx | hx, hxm⟩
    · exact absurd (hx ▸ hjm) hxm
    · exact ⟨hx, fun h => hxm h.2⟩
  · rintro ⟨hx, hxm⟩
    refine ⟨Or.inr hx, fun h => hxm ⟨fun he => hj (he ▸ hx), h⟩⟩

theorem cost_nonneg (hw : ∀ γ, 0 ≤ wt γ) (J : Finset ι) : 0 ≤ cost mk wt compat J :=
  sum_nonneg fun S _ => prod_nonneg fun γ _ => hw γ

theorem charge_nonneg (hw : ∀ γ, 0 ≤ wt γ) (j : ι) (A : Finset ι) : 0 ≤ charge mk wt j A :=
  sum_nonneg fun γ _ => hw γ

/-- The configurations through a fixed polymer, after removing it. -/
lemma through_le (hw : ∀ γ, 0 ≤ wt γ) {j : ι} {T : Finset ι} (hj : j ∉ T) {γ : P}
    (hjγ : j ∈ mk γ) :
    ∑ S ∈ (configs mk compat (insert j T)).filter (fun S => γ ∈ S), ∏ γ' ∈ S, wt γ' ≤
      if (mk γ).erase j ⊆ T then wt γ * cost mk wt compat (T \ (mk γ).erase j) else 0 := by
  classical
  set Y := (configs mk compat (insert j T)).filter (fun S => γ ∈ S)
  split_ifs with hsub
  · have he : ∑ S ∈ Y, ∏ γ' ∈ S, wt γ' = wt γ * ∑ S ∈ Y, ∏ γ' ∈ S.erase γ, wt γ' := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun S hS => ?_
      exact (mul_prod_erase S wt (mem_filter.mp hS).2).symm
    rw [he]
    refine mul_le_mul_of_nonneg_left ?_ (hw γ)
    have hinj : Set.InjOn (fun S : Finset P => S.erase γ) (Y : Set (Finset P)) := by
      intro S hS S' hS' hSS
      have h1 := insert_erase (mem_filter.mp hS).2
      have h2 := insert_erase (mem_filter.mp hS').2
      dsimp only at hSS
      rw [← h1, ← h2, hSS]
    rw [← sum_image (f := fun S => ∏ γ' ∈ S, wt γ') hinj]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => prod_nonneg fun γ _ => hw γ)
    intro S' hS'
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hS'
    have hSY := mem_filter.mp hS
    have hSc := (mem_filter.mp hSY.1).2
    refine mem_filter.mpr ⟨mem_univ _, adm_mono hSc.1 (erase_subset _ _), ?_⟩
    rw [biUnion_erase hSc.1 hSY.2, hSc.2, insert_sdiff hj hjγ]
  · have hY : Y = ∅ := by
      refine eq_empty_of_forall_notMem fun S hS => hsub ?_
      have hSY := mem_filter.mp hS
      have hSc := (mem_filter.mp hSY.1).2
      intro x hx
      have hxm := mem_of_mem_erase hx
      have hxS : x ∈ S.biUnion mk := mem_biUnion.mpr ⟨γ, hSY.2, hxm⟩
      rw [hSc.2] at hxS
      rcases mem_insert.mp hxS with hxj | hxT
      · exact absurd hxj (ne_of_mem_erase hx)
      · exact hxT
    rw [hY, sum_empty]

/-- **The polymer cost satisfies Peel with the word charges.** -/
theorem cost_peel (hw : ∀ γ, 0 ≤ wt γ) : Copies.Peel (cost mk wt compat) (charge mk wt) := by
  classical
  intro j T hj
  set X := configs mk compat (insert j T)
  have hprod (S : Finset P) : 0 ≤ ∏ γ ∈ S, wt γ := prod_nonneg fun γ _ => hw γ
  -- every configuration has a polymer marked at `j`
  have step1 : cost mk wt compat (insert j T) ≤
      ∑ S ∈ X, ∑ γ ∈ S.filter (fun γ => j ∈ mk γ), ∏ γ' ∈ S, wt γ' := by
    unfold cost
    refine sum_le_sum fun S hS => ?_
    have hS' := (mem_filter.mp hS).2
    have hjS : j ∈ S.biUnion mk := by rw [hS'.2]; exact mem_insert_self j T
    obtain ⟨γ, hγ, hjγ⟩ := mem_biUnion.mp hjS
    have hc : 1 ≤ (S.filter fun γ => j ∈ mk γ).card :=
      card_pos.mpr ⟨γ, mem_filter.mpr ⟨hγ, hjγ⟩⟩
    rw [sum_const, nsmul_eq_mul]
    have hc' : (1 : ℝ) ≤ ((S.filter fun γ => j ∈ mk γ).card : ℝ) := by exact_mod_cast hc
    nlinarith [hprod S]
  -- exchange the two sums
  have step2 : ∑ S ∈ X, ∑ γ ∈ S.filter (fun γ => j ∈ mk γ), ∏ γ' ∈ S, wt γ' =
      ∑ γ ∈ univ.filter (fun γ => j ∈ mk γ), ∑ S ∈ X.filter (fun S => γ ∈ S),
        ∏ γ' ∈ S, wt γ' := by
    refine sum_comm' fun S γ => ?_
    simp only [mem_filter, mem_univ, true_and]
    tauto
  -- remove the polymer through `j`
  have step3 : ∑ γ ∈ univ.filter (fun γ => j ∈ mk γ), ∑ S ∈ X.filter (fun S => γ ∈ S),
        ∏ γ' ∈ S, wt γ' ≤
      ∑ γ ∈ univ.filter (fun γ => j ∈ mk γ),
        if (mk γ).erase j ⊆ T then wt γ * cost mk wt compat (T \ (mk γ).erase j) else 0 :=
    sum_le_sum fun γ hγ => through_le hw hj (mem_filter.mp hγ).2
  -- regroup by the other marked sites `A = (mk γ).erase j`
  have step4 : ∑ γ ∈ univ.filter (fun γ => j ∈ mk γ),
        (if (mk γ).erase j ⊆ T then wt γ * cost mk wt compat (T \ (mk γ).erase j) else 0) =
      ∑ A ∈ T.powerset, charge mk wt j A * cost mk wt compat (T \ A) := by
    rw [← sum_filter]
    have hmaps : ∀ γ ∈ (univ.filter fun γ => j ∈ mk γ).filter (fun γ => (mk γ).erase j ⊆ T),
        (mk γ).erase j ∈ T.powerset := fun γ hγ => mem_powerset.mpr (mem_filter.mp hγ).2
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun A hA => ?_
    have hAT := mem_powerset.mp hA
    have hset : ((univ.filter fun γ => j ∈ mk γ).filter (fun γ => (mk γ).erase j ⊆ T)).filter
        (fun γ => (mk γ).erase j = A) = univ.filter (fun γ => mk γ = insert j A ∧ j ∉ A) := by
      ext γ
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨⟨hjγ, _⟩, hA'⟩
        refine ⟨?_, ?_⟩
        · rw [← hA', insert_erase hjγ]
        · rw [← hA']; exact notMem_erase j _
      · rintro ⟨he, hjA⟩
        have h1 : (mk γ).erase j = A := by rw [he, erase_insert hjA]
        exact ⟨⟨by rw [he]; exact mem_insert_self j A, h1 ▸ hAT⟩, h1⟩
    rw [hset, charge, Finset.sum_mul]
    refine sum_congr rfl fun γ hγ => ?_
    have h1 : (mk γ).erase j = A := by
      obtain ⟨he, hjA⟩ := (mem_filter.mp hγ).2
      rw [he, erase_insert hjA]
    rw [h1]
  calc cost mk wt compat (insert j T) ≤ _ := step1
    _ = _ := step2
    _ ≤ _ := step3
    _ = _ := step4

/-- The Peel load at `j` is the total weight of the polymers marked at `j`. -/
theorem charge_weight [Fintype ι] (j : ι) :
    Copies.weight (charge mk wt) j = ∑ γ ∈ univ.filter (fun γ => j ∈ mk γ), wt γ := by
  unfold Copies.weight charge
  rw [sum_comm' (t' := univ.filter (fun γ => j ∈ mk γ)) (s' := fun γ => {(mk γ).erase j})]
  · exact sum_congr rfl fun γ _ => sum_singleton _ _
  intro A γ
  simp only [mem_univ, mem_filter, true_and, mem_singleton]
  constructor
  · rintro ⟨he, hjA⟩
    exact ⟨by rw [he, erase_insert hjA], by rw [he]; exact mem_insert_self j A⟩
  · rintro ⟨hA, hjγ⟩
    exact ⟨by rw [hA, insert_erase hjγ], by rw [hA]; exact notMem_erase j _⟩

/-- The cost of the empty marked set is at most the exponential of the unmarked weights. -/
theorem cost_empty_le (hw : ∀ γ, 0 ≤ wt γ) :
    cost mk wt compat ∅ ≤ Real.exp (∑ γ ∈ univ.filter (fun γ => mk γ = ∅), wt γ) := by
  set U := univ.filter (fun γ => mk γ = ∅)
  have h1 : cost mk wt compat ∅ ≤ ∑ S ∈ U.powerset, ∏ γ ∈ S, wt γ := by
    unfold cost
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => prod_nonneg fun γ _ => hw γ)
    intro S hS
    have hS' := (mem_filter.mp hS).2
    refine mem_powerset.mpr fun γ hγ => mem_filter.mpr ⟨mem_univ _, ?_⟩
    have hsub : mk γ ⊆ S.biUnion mk := subset_biUnion_of_mem mk hγ
    rw [hS'.2] at hsub
    exact subset_empty.mp hsub
  rw [← prod_one_add] at h1
  exact h1.trans (Real.prod_one_add_le_exp_sum U hw)

end CritFPTAS.CA1V2J.P16.altNamed.Polymer
end
