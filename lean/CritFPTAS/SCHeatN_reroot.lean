import CritFPTAS.SCHeatDefs

/-!
# SC-HEAT node `reroot` — proof (node file)

Obligation `scheat`; design log `formalization/reports/SCHEAT-design.md` §11 (plan; node-file
convention §11.2). This file proves the frozen statement `CritFPTAS.SCHeat.reroot` of
`SCHeatNodes.lean` (restated verbatim below as `CritFPTAS.SCHeat.N.reroot`, and again as
`CritFPTAS.SCHeat.reroot_proof`). The node has no `may_assume` entries, so the proof takes no
hypotheses. It does **not** import `SCHeatNodes`.

## Proof

Everything is transported along the prefixing map `x ↦ v ++ x`, which is injective
(`List.append_right_injective`) and preserves and reflects tree adjacency (`reroot_adj`). For an
arbitrary finite site set `A`, `J ↦ J.image (v ++ ·)` is a bijection
`Cfg A ≃ Cfg (A.image (v ++ ·))` with inverse `I ↦ I.image (·.drop |v|)` (`reroot_e`), and it
carries the weight with activities `shiftL lam v` to the weight with activities `lam`
(`reroot_wt`, `Finset.prod_image`). Hence the Gibbs expectations agree (`reroot_hcE`). Then:

* `subtree S v = (shiftS S v).image (v ++ ·)` (`reroot_subtree_eq`) gives conjunct (2);
* `subtree S (v ++ γ) = (subtree (shiftS S v) γ).image (v ++ ·)` (`reroot_subtree_append`) gives
  conjunct (3), the message identity;
* on configurations inside the subtree of `v`, `J = (J.image (·.drop |v|)).image (v ++ ·)`, and the
  heat-bath residual at `v ++ γ` of a prefixed configuration is the residual at `γ` of the
  unprefixed one (`reroot_hD`): conjunct (4);
* `x ∈ shiftS S v ↔ v ++ x ∈ S` (`reroot_mem_shiftS`) gives `HeatTree` fieldwise: conjunct (1)
  (a non-root vertex `γ ≠ []` of the shifted tree is the vertex `v ++ γ ≠ []` of `S`).

Reused: `SCAn.Poisson.mem_indepSets_iff`, `Finset.prod_image`, `Fintype.sum_equiv`,
`Finset.image_image`, `Finset.image_congr`, `Finset.image_id`, `List.append_right_injective`,
`Function.Injective.mem_finset_image`, `List.prefix_iff_eq_append`, `List.drop_left`,
`List.prefix_append`, `List.prefix_append_right_inj`, `List.append_assoc`,
`List.append_cancel_left_eq`. The depth-one re-rooting `SCAng.sub`/`mem_sub` (`SCAngTree`) is the
pattern; it is stated for a different (`i :: τ`) word convention and is not used directly.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCHeat.N

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson

section Helpers

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### Prefixing words -/

/-- Tree adjacency is invariant under prefixing by `v`. -/
lemma reroot_adj (v x y : List α) : (treeG α).Adj (v ++ x) (v ++ y) ↔ (treeG α).Adj x y := by
  show treeAdj (v ++ x) (v ++ y) ↔ treeAdj x y
  unfold treeAdj
  simp only [List.append_assoc, List.append_cancel_left_eq]

lemma reroot_inj (v : List α) : Function.Injective (fun γ : List α => v ++ γ) :=
  List.append_right_injective v

/-- Dropping the prefix after adding it is the identity. -/
lemma reroot_image_drop (v : List α) (J : Finset (List α)) :
    (J.image (fun γ => v ++ γ)).image (fun γ => γ.drop v.length) = J := by
  rw [image_image]
  conv_rhs => rw [← image_id (s := J)]
  exact image_congr fun γ _ => List.drop_left

/-- Adding the prefix after dropping it is the identity on words with prefix `v`. -/
lemma reroot_image_append {v : List α} {J : Finset (List α)} (hJ : ∀ γ ∈ J, v <+: γ) :
    (J.image (fun γ => γ.drop v.length)).image (fun γ => v ++ γ) = J := by
  rw [image_image]
  conv_rhs => rw [← image_id (s := J)]
  exact image_congr fun γ hγ => List.prefix_iff_eq_append.1 (hJ γ hγ)

/-- Membership in the re-rooted tree. -/
lemma reroot_mem_shiftS {S : Finset (List α)} {v x : List α} : x ∈ shiftS S v ↔ v ++ x ∈ S := by
  unfold shiftS subtree
  simp only [mem_image, mem_filter]
  constructor
  · rintro ⟨γ, ⟨hγS, hvγ⟩, rfl⟩
    rwa [List.prefix_iff_eq_append.1 hvγ]
  · intro h
    exact ⟨v ++ x, ⟨h, List.prefix_append v x⟩, List.drop_left⟩

/-- The subtree of `v` is the re-rooted tree, prefixed by `v`. -/
lemma reroot_subtree_eq (S : Finset (List α)) (v : List α) :
    subtree S v = (shiftS S v).image (fun γ => v ++ γ) :=
  (reroot_image_append (J := subtree S v) fun _ hγ => (mem_filter.1 hγ).2).symm

/-- The subtree of `v ++ γ` is the subtree of `γ` in the re-rooted tree, prefixed by `v`. -/
lemma reroot_subtree_append (S : Finset (List α)) (v γ : List α) :
    subtree S (v ++ γ) = (subtree (shiftS S v) γ).image (fun δ => v ++ δ) := by
  ext x
  simp only [subtree, mem_filter, mem_image, reroot_mem_shiftS]
  constructor
  · rintro ⟨hx, t, rfl⟩
    exact ⟨γ ++ t, ⟨by rwa [← List.append_assoc], List.prefix_append γ t⟩,
      (List.append_assoc v γ t).symm⟩
  · rintro ⟨y, ⟨hy, hγy⟩, rfl⟩
    exact ⟨hy, (List.prefix_append_right_inj v).2 hγy⟩

/-! ### Transport of configurations, weights and expectations -/

/-- Prefixing by `v` is a bijection of configurations `Cfg A ≃ Cfg (A.image (v ++ ·))`, with
inverse `I ↦ I.image (·.drop |v|)`. -/
def reroot_e (A : Finset (List α)) (v : List α) : Cfg A ≃ Cfg (A.image (fun γ => v ++ γ)) where
  toFun J := ⟨J.1.image (fun γ => v ++ γ), by
    obtain ⟨hJA, hJI⟩ := (mem_indepSets_iff (treeG α)).1 J.2
    refine (mem_indepSets_iff (treeG α)).2 ⟨image_subset_image hJA, ?_⟩
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hy
    exact hJI a ha b hb ((reroot_adj v a b).1 hxy)⟩
  invFun I := ⟨I.1.image (fun γ => γ.drop v.length), by
    obtain ⟨hIA, hII⟩ := (mem_indepSets_iff (treeG α)).1 I.2
    refine (mem_indepSets_iff (treeG α)).2 ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨γ, hγ, rfl⟩ := mem_image.1 hx
      obtain ⟨a, ha, rfl⟩ := mem_image.1 (hIA hγ)
      simpa only [List.drop_left] using ha
    · intro x hx y hy hxy
      obtain ⟨γ, hγ, rfl⟩ := mem_image.1 hx
      obtain ⟨δ, hδ, rfl⟩ := mem_image.1 hy
      obtain ⟨a, -, rfl⟩ := mem_image.1 (hIA hγ)
      obtain ⟨b, -, rfl⟩ := mem_image.1 (hIA hδ)
      simp only [List.drop_left] at hxy
      exact hII _ hγ _ hδ ((reroot_adj v a b).2 hxy)⟩
  left_inv J := Subtype.ext (reroot_image_drop v J.1)
  right_inv I := Subtype.ext (reroot_image_append fun γ hγ => by
    obtain ⟨a, -, rfl⟩ := mem_image.1 (((mem_indepSets_iff (treeG α)).1 I.2).1 hγ)
    exact List.prefix_append v a)

lemma reroot_e_val (A : Finset (List α)) (v : List α) (J : Cfg A) :
    (reroot_e A v J).1 = J.1.image (fun γ => v ++ γ) := rfl

/-- The weights agree: activities `lam` on the prefixed sites are `shiftL lam v` on the sites. -/
lemma reroot_wt (A : Finset (List α)) (lam : List α → ℝ) (v : List α) (J : Cfg A) :
    wt (A.image (fun γ => v ++ γ)) lam (reroot_e A v J) = wt A (shiftL lam v) J := by
  unfold wt hcWt
  rw [reroot_e_val]
  exact prod_image fun x _ y _ h => reroot_inj v h

/-- **Transport of Gibbs expectations** along prefixing by `v`. -/
lemma reroot_hcE (A : Finset (List α)) (lam : List α → ℝ) (v : List α)
    (g : Finset (List α) → ℝ) :
    hcE (A.image (fun γ => v ++ γ)) lam g =
      hcE A (shiftL lam v) (fun J => g (J.image (fun γ => v ++ γ))) := by
  have h1 : ∑ J : Cfg A, wt A (shiftL lam v) J * g (J.1.image (fun γ => v ++ γ)) =
      ∑ I : Cfg (A.image (fun γ => v ++ γ)), wt (A.image (fun γ => v ++ γ)) lam I * g I.1 :=
    Fintype.sum_equiv (reroot_e A v) _ _ fun J => by
      rw [reroot_wt, reroot_e_val]
  have h2 : ∑ J : Cfg A, wt A (shiftL lam v) J =
      ∑ I : Cfg (A.image (fun γ => v ++ γ)), wt (A.image (fun γ => v ++ γ)) lam I :=
    Fintype.sum_equiv (reroot_e A v) _ _ fun J => (reroot_wt A lam v J).symm
  unfold hcE hcZ
  exact congrArg₂ (· / ·) h1.symm h2.symm

/-- The spin of a prefixed site in a prefixed configuration. -/
lemma reroot_ind (v γ : List α) (J : Finset (List α)) :
    ind (v ++ γ) (J.image (fun δ => v ++ δ)) = ind γ J := by
  unfold ind
  by_cases h : γ ∈ J
  · rw [if_pos ((reroot_inj v).mem_finset_image.2 h), if_pos h]
  · rw [if_neg (mt (reroot_inj v).mem_finset_image.1 h), if_neg h]

/-- The heat-bath residual of a prefixed configuration at a prefixed site. -/
lemma reroot_hD (lam : List α → ℝ) (v γ : List α) (J : Finset (List α)) :
    hD lam (v ++ γ) (J.image (fun δ => v ++ δ)) = hD (shiftL lam v) γ J := by
  have e1 := reroot_ind v γ J
  unfold ind at e1
  have h2 : (∀ w ∈ J.image (fun δ => v ++ δ), ¬ (treeG α).Adj (v ++ γ) w) ↔
      (∀ w ∈ J, ¬ (treeG α).Adj γ w) := by
    simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact forall₂_congr fun w _ => not_congr (reroot_adj v γ w)
  have e2 : (if ∀ w ∈ J.image (fun δ => v ++ δ), ¬ (treeG α).Adj (v ++ γ) w then (1 : ℝ)
      else 0) = if ∀ w ∈ J, ¬ (treeG α).Adj γ w then 1 else 0 := by
    by_cases hA : ∀ w ∈ J, ¬ (treeG α).Adj γ w
    · rw [if_pos (h2.2 hA), if_pos hA]
    · rw [if_neg (mt h2.1 hA), if_neg hA]
  unfold hD hcD shiftL
  rw [e1, e2]

end Helpers

/-! ### The node -/

/-- **Re-rooting** (node `reroot`; v2). heat.md §3: "Continue each last-level innovation on its
descendant tree with the incoming parent vacant"; "Use the weaker block estimate on each innovation
below its own vertex"; "For a neighbor, split off its own descendant innovation with the root
vacant". The subtree of `v`, re-rooted at `v` (`shiftS`, `shiftL`), is again in the heat setting,
and its Gibbs law, messages and heat-bath residuals are those of the subtree of `v` (predecessor
vacant), transported by `γ ↦ γ.drop |v|`. -/
theorem reroot {α : Type*} [Fintype α] [DecidableEq α] (S : Finset (List α))
    (lam : List α → ℝ) (v : List α) :
    (∀ (d : ℕ) (lamLo : ℝ), HeatTree d lamLo S lam →
      HeatTree d lamLo (shiftS S v) (shiftL lam v)) ∧
    (∀ f : Finset (List α) → ℝ,
      hcE (subtree S v) lam (fun J => f (J.image (fun γ => γ.drop v.length))) =
        hcE (shiftS S v) (shiftL lam v) f) ∧
    (∀ γ : List α, occMsg S lam (v ++ γ) = occMsg (shiftS S v) (shiftL lam v) γ) ∧
    (∀ (γ : List α) (J : Finset (List α)), J ⊆ subtree S v →
      hD lam (v ++ γ) J = hD (shiftL lam v) γ (J.image (fun δ => δ.drop v.length))) := by
  refine ⟨fun d lamLo hT => ?_, fun f => ?_, fun γ => ?_, fun γ J hJ => ?_⟩
  · exact
      { card_le := hT.card_le
        branch := fun γ hγ => by
          have e : (univ.filter (fun i => γ ++ [i] ∈ shiftS S v)) =
              univ.filter (fun i => (v ++ γ) ++ [i] ∈ S) := by
            ext i
            simp only [mem_filter, mem_univ, true_and, reroot_mem_shiftS, List.append_assoc]
          rw [e]
          exact hT.branch (v ++ γ) (by simp [hγ])
        lam_lo := fun γ hγ => hT.lam_lo (v ++ γ) (reroot_mem_shiftS.1 hγ)
        lam_hi := fun γ hγ => hT.lam_hi (v ++ γ) (reroot_mem_shiftS.1 hγ) }
  · rw [reroot_subtree_eq S v, reroot_hcE]
    congr 1
    funext J
    exact congrArg f (reroot_image_drop v J)
  · unfold occMsg marg
    rw [reroot_subtree_append S v γ, reroot_hcE]
    congr 1
    funext J
    exact reroot_ind v γ J
  · have hJ' : (J.image (fun δ => δ.drop v.length)).image (fun δ => v ++ δ) = J :=
      reroot_image_append fun δ hδ => (mem_filter.1 (hJ hδ)).2
    conv_lhs => rw [← hJ']
    exact reroot_hD lam v γ _

end CritFPTAS.SCHeat.N

namespace CritFPTAS.SCHeat

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson

/-- **Re-rooting** (node `reroot`), under the name requested by the prover task: verbatim the
frozen statement of `CritFPTAS.SCHeat.reroot` (no `may_assume` entries). heat.md §3: "Continue
each last-level innovation on its descendant tree with the incoming parent vacant"; "Use the
weaker block estimate on each innovation below its own vertex"; "For a neighbor, split off its own
descendant innovation with the root vacant". -/
theorem reroot_proof {α : Type*} [Fintype α] [DecidableEq α] (S : Finset (List α))
    (lam : List α → ℝ) (v : List α) :
    (∀ (d : ℕ) (lamLo : ℝ), HeatTree d lamLo S lam →
      HeatTree d lamLo (shiftS S v) (shiftL lam v)) ∧
    (∀ f : Finset (List α) → ℝ,
      hcE (subtree S v) lam (fun J => f (J.image (fun γ => γ.drop v.length))) =
        hcE (shiftS S v) (shiftL lam v) f) ∧
    (∀ γ : List α, occMsg S lam (v ++ γ) = occMsg (shiftS S v) (shiftL lam v) γ) ∧
    (∀ (γ : List α) (J : Finset (List α)), J ⊆ subtree S v →
      hD lam (v ++ γ) J = hD (shiftL lam v) γ (J.image (fun δ => δ.drop v.length))) :=
  N.reroot S lam v

end CritFPTAS.SCHeat
