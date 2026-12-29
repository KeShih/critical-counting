import CritFPTAS.CA1V2_P16_core

/-!
# P16 (`core`). Kimi's coarse system is a component system: `ReqCore ⇒ FineReqCore`

CA1V2_P16_alt_kimiR2_Required.lean (one polymer per key class), CA1V2_P16_core.lean §2–3.

`coarse`: the component system with one component per class `(D, k)`, `k` a name, envelope the
class cost. Its unmarked sum is `altKimiR2.reqUnmarkedSum` (`coarse_unmarked`) and its load at
`j` is `altKimiR2.reqMarkedSum j` (`coarse_markedAt`). Hence `fineReqCore_of_reqCore` and
`fineCoreInterior_of_coreInterior`: the squared component interior is implied by
`altOpusPI.CoreInterior`, i.e. the revision only weakens the hypothesis. It is strictly more
flexible: the component system may split a class into its unmarked and marked components, which
is what (M2) prices (CA1V2_P16_core.lean §1).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altCore
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words Predict P16

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

section Coarse
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)

/-- The singleton free sites of a key (the sites that every allowed marked set contains). -/
def keySingles (k : Copies.Key d x.t) : Finset (Fin x.t) :=
  univ.filter fun j => (Fin.rev j).val ∉ permBare x.P w ∧ (k j).length = 1

theorem allows_iff (k : Copies.Key d x.t) (J : Finset (Fin x.t)) :
    Copies.Allows x.P w k J ↔ (keySingles x w k ⊆ J ∧ J ⊆ Copies.support k) := by
  unfold Copies.Allows keySingles
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun j hj => ?_, h1⟩
    obtain ⟨hj1, hj2⟩ := (mem_filter.mp hj).2
    obtain ⟨v, hv⟩ := List.length_eq_one_iff.mp hj2
    exact h2 j hj1 v hv
  · rintro ⟨h1, h2⟩
    exact ⟨h2, fun j hj v hv => h1 (mem_filter.mpr ⟨mem_univ _, hj, by rw [hv]; rfl⟩)⟩

theorem keySingles_sub (k : Copies.Key d x.t) : keySingles x w k ⊆ Copies.support k := by
  intro j hj
  obtain ⟨-, hj2⟩ := (mem_filter.mp hj).2
  refine mem_filter.mpr ⟨mem_univ _, fun he => ?_⟩
  rw [he] at hj2
  exact absurd hj2 (by simp)

variable (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m) (δ : ℝ)

local notation "L₀" => (plan hd Q ε h)
local notation "K₀" => (Copies.names hd Q ε h p x w)

/-- A class that is not a name has no placement. -/
theorem restrict_eq_zero (D : Witness.Sig (permBare x.P w)) {k : Copies.Key d x.t}
    (hk : k ∉ K₀) : Fibre.restrict hd Q ε h p x w η a u z v θ D k = fun _ => 0 := by
  funext S
  unfold Fibre.restrict
  refine sum_eq_zero fun i hi => ?_
  have hl := (mem_filter.mp (mem_filter.mp (mem_filter.mp hi).1).1).2
  exact absurd (hl ▸ mem_image_of_mem _ (mem_univ i)) hk

theorem cost_zero {ι : Type} [Fintype ι] [DecidableEq ι] (Z : Finset ι → ℂ) (hZ : Z ∅ = 1)
    (δ' : ℝ) : Connected.cost Z (fun _ => 0) δ' = 0 := by
  unfold Connected.cost
  refine sum_eq_zero fun T _ => ?_
  rw [altOpusPI.Decomp.required_unique Z _ (fun _ => 0) hZ (fun S => by simp) T]
  simp

/-- **Kimi's coarse system as a component system**: one component per class `(D, k)` with `k`
a name, envelope the class cost. -/
def coarse (hx : OK (L₀).K ε p x) (hw : x.P.live w) : Fine hd Q ε h p x w η a u z v θ δ := by
  classical
  exact {
    Γ := Witness.Sig (permBare x.P w) × {k : Copies.Key d x.t // k ∈ K₀}
    fin := inferInstance
    deq := Classical.decEq _
    marks := fun γ => Copies.support γ.2.1
    singles := fun γ => keySingles x w γ.2.1
    sig := fun γ => γ.1.val
    W := fun γ => Connected.cost (Fibre.optional hd Q ε h p x w η a u z v θ)
      (Fibre.restrict hd Q ε h p x w η a u z v θ γ.1 γ.2.1) δ
    W_nonneg := fun γ => Connected.cost_nonneg _ _ _
    singles_sub := fun γ => keySingles_sub x w γ.2.1
    cls := fun D k => if hk : k ∈ K₀ then {{(D, ⟨k, hk⟩)}} else ∅
    cls_sep := by
      intro D k ρ hρ γ hγ γ' hγ' hne
      by_cases hk : k ∈ K₀
      · rw [dif_pos hk, mem_singleton] at hρ
        subst hρ
        rw [mem_singleton] at hγ hγ'
        exact absurd (hγ.trans hγ'.symm) hne
      · rw [dif_neg hk] at hρ
        exact absurd hρ (notMem_empty _)
    cls_sig := by
      intro D k ρ hρ
      by_cases hk : k ∈ K₀
      · rw [dif_pos hk, mem_singleton] at hρ
        subst hρ
        simp
      · rw [dif_neg hk] at hρ
        exact absurd hρ (notMem_empty _)
    cls_allows := by
      intro D k ρ hρ J
      by_cases hk : k ∈ K₀
      · rw [dif_pos hk, mem_singleton] at hρ
        subst hρ
        simp only [singleton_biUnion]
        exact allows_iff x w k J
      · rw [dif_neg hk] at hρ
        exact absurd hρ (notMem_empty _)
    cls_key := by
      intro D k k' ρ hρ hρ'
      by_cases hk : k ∈ K₀
      · by_cases hk' : k' ∈ K₀
        · rw [dif_pos hk, mem_singleton] at hρ
          rw [dif_pos hk', mem_singleton, hρ] at hρ'
          have h1 := congrArg (fun S : Finset _ => S.image fun γ => γ.2.1) hρ'
          simpa using h1
        · rw [dif_neg hk'] at hρ'
          exact absurd hρ' (notMem_empty _)
      · rw [dif_neg hk] at hρ
        exact absurd hρ (notMem_empty _)
    dom := by
      intro D k
      by_cases hk : k ∈ K₀
      · rw [dif_pos hk, sum_singleton, prod_singleton]
      · rw [dif_neg hk, sum_empty, restrict_eq_zero hd Q ε h p x w η a u z v θ D hk,
          cost_zero _ (Fibre.background hd Q ε h p x w η a u z v θ hx hw)] }

/-- The normalized class cost of Kimi's system is the coarse envelope at the site price. -/
theorem reqCost_eq (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t) :
    altKimiR2.reqCost hd Q ε h p x w η a u z v θ δ D k =
      Connected.cost (Fibre.optional hd Q ε h p x w η a u z v θ)
        (Fibre.restrict hd Q ε h p x w η a u z v θ D k) δ * cperm hd ε h ^ D.val.card := by
  have hB := zero_lt_one.trans_le (D0.base0_ge hd ε h)
  have hr := (D0.tolerance_pos hd ε h).2.2.2.2.1
  unfold altKimiR2.reqCost Witness.wt cperm
  rw [inv_pow, mul_pow, pow_add, pow_one]
  have hBn : (0 : ℝ) < D0.base0 hd ε h ^ D.val.card := pow_pos hB _
  have hrn : (0 : ℝ) < (KBDTol.ρ (D0.tolerance hd ε h)) ^ D.val.card := pow_pos hr _
  field_simp

theorem coarse_unmarked (hx : OK (L₀).K ε p x) (hw : x.P.live w) :
    (coarse hd Q ε h p x w η a u z v θ δ hx hw).unmarked (cperm hd ε h) =
      altKimiR2.reqUnmarkedSum hd Q ε h p x w η a u z v θ δ := by
  classical
  rw [altKimiR2.reqUnmarkedSum_eq]
  unfold FineSys.unmarked
  change (∑ γ : Witness.Sig (permBare x.P w) × {k : Copies.Key d x.t // k ∈ K₀},
      if keySingles x w γ.2.1 = ∅ then
        Connected.cost (Fibre.optional hd Q ε h p x w η a u z v θ)
          (Fibre.restrict hd Q ε h p x w η a u z v θ γ.1 γ.2.1) δ * cperm hd ε h ^ γ.1.val.card
      else 0) = _
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun D _ => sum_congr rfl fun k _ => ?_
  have he : Copies.Allows x.P w k.1 ∅ ↔ keySingles x w k.1 = ∅ := by
    rw [allows_iff, subset_empty]
    exact ⟨fun h1 => h1.1, fun h1 => ⟨h1, empty_subset _⟩⟩
  by_cases h1 : keySingles x w k.1 = ∅
  · rw [if_pos (he.mpr h1), reqCost_eq, if_pos h1]
  · rw [if_neg (fun h2 => h1 (he.mp h2)), if_neg h1]

theorem coarse_markedAt (hx : OK (L₀).K ε p x) (hw : x.P.live w) (j : Fin x.t) :
    (coarse hd Q ε h p x w η a u z v θ δ hx hw).markedAt (cperm hd ε h) j =
      altKimiR2.reqMarkedSum hd Q ε h p x w η a u z v θ δ j := by
  classical
  rw [altKimiR2.reqMarkedSum_eq]
  unfold FineSys.markedAt
  change (∑ γ : Witness.Sig (permBare x.P w) × {k : Copies.Key d x.t // k ∈ K₀},
      ∑ A : Finset (Fin x.t),
      if j ∈ A ∧ keySingles x w γ.2.1 ⊆ A ∧ A ⊆ Copies.support γ.2.1 then
        Connected.cost (Fibre.optional hd Q ε h p x w η a u z v θ)
          (Fibre.restrict hd Q ε h p x w η a u z v θ γ.1 γ.2.1) δ * cperm hd ε h ^ γ.1.val.card
      else 0) = _
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun D _ => sum_congr rfl fun k _ => sum_congr rfl fun A _ => ?_
  have he : (j ∈ A ∧ keySingles x w k.1 ⊆ A ∧ A ⊆ Copies.support k.1) ↔
      (j ∈ A ∧ Copies.Allows x.P w k.1 A) := by
    rw [allows_iff]
  by_cases h1 : j ∈ A ∧ keySingles x w k.1 ⊆ A ∧ A ⊆ Copies.support k.1
  · rw [if_pos (he.mp h1), reqCost_eq, if_pos h1]
  · rw [if_neg (fun h2 => h1 (he.mpr h2)), if_neg h1]

end Coarse

section Compare
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)

local notation "L₀" => (plan hd Q ε h)

/-- **`ReqCore` implies the squared component core** (with the coarse system). -/
theorem fineReqCore_of_reqCore (hx : OK (L₀).K ε p x) {r : Input hd Q ε h p x} {u : U3}
    {z v : ℂ} {C : ℝ} (hc : altOpusPI.ReqCore hd Q ε h p x r u z v C) :
    FineReqCore hd Q ε h p x r u z v C := by
  intro w hw hm η hη a θ
  obtain ⟨δ, hδ, hR5, hR2⟩ := hc w hw hm η hη a
  refine ⟨δ θ, hδ θ, coarse hd Q ε h p x w η a u z v θ (δ θ) hx hw, ?_, ?_⟩
  · rw [coarse_unmarked]
    exact hR5 θ
  · refine le_trans (sum_le_sum fun j _ => ?_) hR2
    rw [coarse_markedAt]
    exact pow_le_pow_left₀ (altKimiR2.reqMarkedSum_nonneg hd Q ε h p x w η a u z v θ (δ θ) j)
      (le_ciSup (f := fun θ => altKimiR2.reqMarkedSum hd Q ε h p x w η a u z v θ (δ θ) j)
        (Set.finite_range _).bddAbove θ) 2

/-- **`CoreInterior` implies the squared component interior.** -/
theorem fineCoreInterior_of_coreInterior (hx : OK (L₀).K ε p x) {C : ℝ}
    (hc : altOpusPI.CoreInterior hd Q ε h p x C) : FineCoreInterior hd Q ε h p x C := by
  intro h1 h2 h3 u hu hu' z hz hz' v hv
  obtain ⟨r, hr⟩ := hc h1 h2 h3 u hu hu' z hz hz' v hv
  exact ⟨r, fineReqCore_of_reqCore hd Q ε h p x hx hr⟩

end Compare

end CritFPTAS.CA1V2J.P16.altCore
end
