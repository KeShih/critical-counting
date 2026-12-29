import CritFPTAS.CA1V2_P16_alt_agyR2_Peel
import CritFPTAS.CA1V2_P16_alt_agyR2_Rows
import CritFPTAS.CA1V2_P16_alt_agyR2_Kernel

/-!
# P16 (`altKimiR2`). Required components as a polymer system

CA1V2_P16_Connected.lean:105–120 and CA1V2_P16_Loads.lean:30–49. Each
key and permanent signature becomes one polymer, weighted by `Connected.cost`.
The allowed marked set is stored explicitly, so no singleton or factorization
property of a key is needed.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altKimiR2
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words Predict
open P16 altNamed altAgy altAgyR2

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

section SingletonCost

variable {ι P : Type} [DecidableEq ι] [Fintype P] [DecidableEq P]
  (mk : P → Finset ι) (wt : P → ℝ) (compat : P → P → Bool)

lemma empty_mem_configs : (∅ : Finset P) ∈ altNamed.Polymer.configs mk compat ∅ := by
  simp only [altNamed.Polymer.configs, mem_filter, mem_univ, true_and]
  exact ⟨by simp [altNamed.Polymer.Adm], by simp⟩

lemma one_le_cost_empty (hw : ∀ γ, 0 ≤ wt γ) : 1 ≤ altNamed.Polymer.cost mk wt compat ∅ := by
  classical
  unfold altNamed.Polymer.cost
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun S : Finset P => ∏ γ ∈ S, wt γ)
    (fun _ _ => Finset.prod_nonneg fun γ _ => hw γ) (empty_mem_configs mk compat))
  simp

lemma singleton_mem_configs (γ : P) :
    ({γ} : Finset P) ∈ altNamed.Polymer.configs mk compat (mk γ) := by
  simp only [altNamed.Polymer.configs, mem_filter, mem_univ, true_and]
  refine ⟨?_, by simp⟩
  intro a ha b hb hab
  rw [mem_singleton.mp ha, mem_singleton.mp hb] at hab
  exact (hab rfl).elim

lemma sum_weight_le_cost (J : Finset ι) (hw : ∀ γ, 0 ≤ wt γ) :
    (∑ γ ∈ univ.filter (fun γ => mk γ = J), wt γ) ≤
      altNamed.Polymer.cost mk wt compat J := by
  classical
  let singles := (univ.filter (fun γ : P => mk γ = J)).image fun γ => ({γ} : Finset P)
  have hinj : Set.InjOn (fun γ : P => ({γ} : Finset P))
      ((univ.filter (fun γ => mk γ = J)) : Set P) := by
    intro a _ b _ hab
    simpa using hab
  have hsub : singles ⊆ altNamed.Polymer.configs mk compat J := by
    intro S hS
    obtain ⟨γ, hγ, rfl⟩ := mem_image.mp hS
    simpa only [(mem_filter.mp hγ).2] using singleton_mem_configs mk compat γ
  have heq : (∑ γ ∈ univ.filter (fun γ : P => mk γ = J), wt γ) =
      ∑ S ∈ singles, ∏ γ ∈ S, wt γ := by
    rw [Finset.sum_image hinj]
    exact sum_congr rfl fun _ _ => by simp
  rw [heq]
  exact sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => Finset.prod_nonneg fun γ _ => hw γ)

end SingletonCost

section Required

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m) (δ : ℝ)

local notation "L₀" => (plan hd Q ε h)
local notation "P₀" => (permBare x.P w)
local notation "K₀" => (Copies.names hd Q ε h p x w)
local notation "Z₀" => (Fibre.optional hd Q ε h p x w η a u z v θ)
local notation "R₀" => (Fibre.restrict hd Q ε h p x w η a u z v θ)
local notation "W₀" => (Witness.wt P₀ (D0.base0 hd ε h) (KBDTol.ρ (D0.tolerance hd ε h)))

/-- A required key with its permanent signature and allowed marked set. -/
abbrev ReqPoly (P : Finset ℕ) {d t : ℕ} (K : Finset (Copies.Key d t)) :=
  Witness.Sig P × {k : Copies.Key d t // k ∈ K} × Finset (Fin t)

local instance reqPolyDecEq : DecidableEq (ReqPoly P₀ K₀) := Classical.decEq _

/-- The marked sites of a required key. -/
def reqMk (γ : ReqPoly P₀ K₀) : Finset (Fin x.t) := γ.2.2

/-- Compatibility is irrelevant for the singleton domination; the polymer Peel
construction additionally imposes disjoint marked sets on every configuration. -/
def reqCompat (_ _ : ReqPoly P₀ K₀) : Bool := true

/-- The positive weight of a required key. It vanishes unless its stored marked
set is allowed by its key. -/
def reqWt (γ : ReqPoly P₀ K₀) : ℝ := by
  classical
  exact D0.base0 hd ε h * (if Copies.Allows x.P w γ.2.1.1 γ.2.2 then
    Connected.cost Z₀ (R₀ γ.1 γ.2.1.1) δ / W₀ γ.1 else 0)

lemma reqWt_nonneg (γ : ReqPoly P₀ K₀) : 0 ≤ reqWt hd Q ε h p x w η a u z v θ δ γ := by
  have hW := Witness.price P₀ (zero_lt_one.trans_le (D0.base0_ge hd ε h))
    (D0.tolerance_pos hd ε h).2.2.2.2.1 γ.1
  unfold reqWt
  refine mul_nonneg (zero_lt_one.trans_le (D0.base0_ge hd ε h)).le ?_
  split_ifs
  · exact div_nonneg (Connected.cost_nonneg _ _ _) hW.le
  · exact le_rfl

lemma sum_reqWt_fixed_le_cost (D : Witness.Sig P₀) (J : Finset (Fin x.t)) :
    (∑ k : {k : Copies.Key d x.t // k ∈ K₀}, reqWt hd Q ε h p x w η a u z v θ δ ⟨D, k, J⟩) ≤
      altNamed.Polymer.cost (reqMk hd Q ε h p x w) (reqWt hd Q ε h p x w η a u z v θ δ)
        (reqCompat hd Q ε h p x w) J := by
  classical
  let S := (K₀).attach
  let A := S.image (fun k => (⟨D, k, J⟩ : ReqPoly P₀ K₀))
  have hinj : Set.InjOn (fun k : {k : Copies.Key d x.t // k ∈ K₀} =>
      (⟨D, k, J⟩ : ReqPoly P₀ K₀)) (S : Set {k : Copies.Key d x.t // k ∈ K₀}) := by
    intro k₁ _ k₂ _ heq
    cases heq
    rfl
  have hsub : A ⊆ univ.filter (fun γ : ReqPoly P₀ K₀ => reqMk hd Q ε h p x w γ = J) := by
    intro γ hγ
    obtain ⟨k, _, rfl⟩ := mem_image.mp hγ
    exact mem_filter.mpr ⟨mem_univ _, rfl⟩
  calc (∑ k : {k : Copies.Key d x.t // k ∈ K₀}, reqWt hd Q ε h p x w η a u z v θ δ ⟨D, k, J⟩)
      = ∑ γ ∈ A, reqWt hd Q ε h p x w η a u z v θ δ γ := (Finset.sum_image hinj).symm
    _ ≤ ∑ γ ∈ univ.filter (fun γ : ReqPoly P₀ K₀ => reqMk hd Q ε h p x w γ = J),
          reqWt hd Q ε h p x w η a u z v θ δ γ :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => reqWt_nonneg hd Q ε h p x w η a u z v θ δ _)
    _ ≤ _ := sum_weight_le_cost (reqMk hd Q ε h p x w) (reqWt hd Q ε h p x w η a u z v θ δ)
        (reqCompat hd Q ε h p x w) J (reqWt_nonneg hd Q ε h p x w η a u z v θ δ)

lemma joint_le_reqPoly_cost (J : Finset (Fin x.t)) :
    Fibre.joint hd Q ε h p x w η a u z v θ δ J ≤
      altNamed.Polymer.cost (reqMk hd Q ε h p x w) (reqWt hd Q ε h p x w η a u z v θ δ)
        (reqCompat hd Q ε h p x w) J := by
  classical
  let C := altNamed.Polymer.cost (reqMk hd Q ε h p x w)
    (reqWt hd Q ε h p x w η a u z v θ δ) (reqCompat hd Q ε h p x w) J
  have hC0 : 0 ≤ C := altNamed.Polymer.cost_nonneg
    (reqWt_nonneg hd Q ε h p x w η a u z v θ δ) J
  have hmarked (D : Witness.Sig P₀) :
      Fibre.marked hd Q ε h p x w η a u z v θ δ J D ≤ C := by
    unfold Fibre.marked Fibre.bill
    rw [← Finset.sum_attach (K₀) (fun k : Copies.Key d x.t =>
      if Copies.Allows x.P w k J then Connected.cost Z₀ (R₀ D k) δ / W₀ D else 0), Finset.mul_sum]
    exact sum_reqWt_fixed_le_cost hd Q ε h p x w η a u z v θ δ D J
  unfold Fibre.joint
  by_cases hJ : J = ∅
  · subst J
    exact max_le (one_le_cost_empty (reqMk hd Q ε h p x w)
      (reqWt hd Q ε h p x w η a u z v θ δ) (reqCompat hd Q ε h p x w)
      (reqWt_nonneg hd Q ε h p x w η a u z v θ δ))
      (Finset.sup'_le (s := univ) ⟨Fibre.empty P₀, mem_univ _⟩
        (f := Fibre.marked hd Q ε h p x w η a u z v θ δ ∅) (fun D _ => hmarked D))
  · exact max_le (by simp only [hJ, if_false]; exact hC0)
      (Finset.sup'_le (s := univ) ⟨Fibre.empty P₀, mem_univ _⟩
        (f := Fibre.marked hd Q ε h p x w η a u z v θ δ J) (fun D _ => hmarked D))

/-- Total weight of required keys with no marked site. -/
def reqUnmarkedSum : ℝ :=
  ∑ γ ∈ univ.filter (fun γ : ReqPoly P₀ K₀ => reqMk hd Q ε h p x w γ = ∅),
    reqWt hd Q ε h p x w η a u z v θ δ γ

/-- Total weight of required keys marked at `j`. -/
def reqMarkedSum (j : Fin x.t) : ℝ :=
  ∑ γ ∈ univ.filter (fun γ : ReqPoly P₀ K₀ => j ∈ reqMk hd Q ε h p x w γ),
    reqWt hd Q ε h p x w η a u z v θ δ γ

/-- The two concrete numerical bounds required at every live word, independent
sample, cover, and priority assignment. -/
def ReqBounds (r : Input hd Q ε h p x) (C Γ : ℝ) (G : ℕ) : Prop :=
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
    ∀ (η : D6.Sample (plan hd Q ε h) p x), η.1 ∈ indepSets x.P.G x.P.S →
    ∀ a : D7.Cover (plan hd Q ε h) p x,
    ∃ b, altNamed.Paid1 hd Q ε h p x w η a b ∧
    ∀ θ : Fin x.t → Fin m, ∃ δ : ℝ, 0 < δ ∧
      Connected.exponent (Fibre.optional hd Q ε h p x w η a u z v θ) δ +
          reqUnmarkedSum hd Q ε h p x w η a u z v θ δ ≤
        linear (play hd Q ε h p x (altAgy.euStatic hd Q ε h p x) r
            (Score.view hd Q ε h p x η) a u z v) w +
          (D0.tolerance hd ε h).χ * scoreB26 (D6.Grid (plan hd Q ε h) p x) x.P
            (D6.hidden x (plan hd Q ε h) p) (pay hd Q ε h p x (altAgy.euStatic hd Q ε h p x))
            (D0.obstacle hd ε) w η a / 2 + Real.log (D0.base0 hd ε h) ∧
      ∃ ch : Fin x.t → Fin x.t → ℕ → ℕ → ℝ,
        (∀ j, reqMarkedSum hd Q ε h p x w η a u z v θ δ j ≤
          (∑ i, ∑ k ∈ range (altNamed.cutoff hd Q ε h p x),
            ∑ l ∈ range (altNamed.cutoff hd Q ε h p x), ch j i k l) +
            C * (plan hd Q ε h).K.ρu * b j) ∧
        (∀ j i k l, ch j i k l ≤ if altNamed.sep j i ≤ G * (k + 1) + l then
          C * (plan hd Q ε h).K.ρu *
            ((plan hd Q ε h).K.ρu * (3 * altAgy.replayUnit d * Γ)) ^ k *
            altAgyR2.thetaR2 hd ε ^ l * altNamed.Wone hd Q ε h p x w η i else 0)

/-- The required-polymer system closes the R2 polymer interface once its two
concrete numerical sums are bounded. -/
theorem polymerJointR2Indep_of_reqBounds
    (r : Input hd Q ε h p x) (C Γ : ℝ) (G : ℕ)
    (hR : ReqBounds hd Q ε h p x u z v r C Γ G) :
    altAgyR2.PolymerJointR2Indep hd Q ε h p x r u z v C Γ G := by
  intro w hw hm η hη a
  obtain ⟨b, hb, hR'⟩ := hR w hw hm η hη a
  refine ⟨b, hb, fun θ => ?_⟩
  obtain ⟨δ, hδ, hU, ch, hM, hch⟩ := hR' θ
  exact ⟨δ, ReqPoly (permBare x.P w) (Copies.names hd Q ε h p x w),
    inferInstance, Classical.decEq _, reqMk hd Q ε h p x w,
    reqWt hd Q ε h p x w η a u z v θ δ, reqCompat hd Q ε h p x w, ch, hδ,
    reqWt_nonneg hd Q ε h p x w η a u z v θ δ,
    joint_le_reqPoly_cost hd Q ε h p x w η a u z v θ δ, hU, hM, hch⟩

end Required

end CritFPTAS.CA1V2J.P16.altKimiR2
end
