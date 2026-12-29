import CritFPTAS.CA1V2_P16K_I
import CritFPTAS.CA1V2_P16_alt_agy_W2Factor

/-!
# P16K-P2. The dart envelope (P2): exact reduction to the per-dart optional load

Frozen target: `P16K.P2` (lean/CritFPTAS/CA1V2_P16K_I.lean, file SHA-256 `d54fe678…a151`,
statement SHA-256 `00033fc3…a5ba5`; reports/P16K-pieces.md §2 (P2)).

## What is proved here (no `sorry`, standard axioms)

* `optAvoid_eq_Zavoid`: the frozen conditional optional gas `optAvoid E U` is exactly the
  dart-avoiding partition function `Zavoid E U` of agy's canonical dart-polymer gas
  `altAgy.W2.optGas` (single `Fibre.sites`-connected `isOpt` placed configurations,
  simultaneous time-site and dart hard-core), by agy's `optional_avoid_eq_dartPartSum`
  and the index bijection `P21.Occurrence.placements`.
* `optional_eq_Z`: `Fibre.optional = optGas.Z` (agy's `optional_eq_mkDartGas`).
* `cost_optAvoid_le_rate`: for any dart price `α ≥ 0`, if every dart `q` has
  `∑_{γ ∋ q} ‖w γ‖ e^{δ|F γ|} (1+α)^{|Q γ|} ≤ α`, then
  `cost(Fibre.optional, optAvoid E, δ) ≤ (1+α)^{|E|}` (agy's `DartHardCore.cost_shift_avoid_le`
  at `F₀ = ∅`).
* `cost_optAvoid_le`: the case `α = 1`, giving `≤ 2^{|E|}`.
* **`p2_of_dartLoad : DartLoad → P2`**, where `DartLoad` (a named `Prop`, the remaining
  analytic content) is the per-dart optional load bound
  `∑_{γ ∈ OptComp, q ∈ Q γ} ‖w γ‖ e^{δK |F γ|} 2^{|Q γ|} ≤ 1` for every dart `q`, at every
  admissible `(u, z, v, w, η, a, θ)` of the frozen `P2`.
* Companion file `CA1V2_P16K_P2_Local.lean`: the unconditional local envelope
  `cost ≤ ∏_{q ∈ E} cDart q` (`p2loc`), the reduction `p2_of_cDart`, and the necessity checks
  `p2_forces`, `p2_forces_rem` (P2 forces `‖∑_{γ ∋ q, F γ = T} w γ‖ e^{δK|T|} ≤ 1` uniformly:
  the per-dart activities must be bounded pointwise, not only in `ℓ²` as in combination.md
  (B27)).

## Hypotheses that remain

Only `DartLoad` (for `p2_of_dartLoad`). Everything else is proved from the frozen
definitions and agy's sorry-free W2Factor/W2Split/DartHardCore.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words Predict P16
open Classical

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-! ## 1. Abstract facts about `DartHardCore.DartGas` -/

section Abstract
variable {ι D Ω : Type} [Fintype ι] [DecidableEq ι] [DecidableEq D]

omit [Fintype ι] in
/-- At `F₀ = ∅` the shifted restriction is the dart-avoiding partition function itself. -/
theorem shiftAvoid_empty_eq (G : altAgy.DartHardCore.DartGas ι D Ω) (B : Finset D) :
    altAgy.DartHardCore.shiftAvoid G ∅ B = G.Zavoid B := by
  funext S
  simp [altAgy.DartHardCore.shiftAvoid]

/-- **Dart envelope of an abstract dart gas**: under the per-dart condition at price `α`,
removing the darts `B` costs at most `(1+α)^{|B|}`. -/
theorem cost_Zavoid_le (G : altAgy.DartHardCore.DartGas ι D Ω) {δ α : ℝ} (hα0 : 0 ≤ α)
    (hα : ∀ q : D,
      ∑ γ ∈ G.P.filter (fun γ => q ∈ G.Q γ),
        ‖G.w γ‖ * Real.exp (δ * ((G.F γ).card : ℝ)) * (1 + α) ^ (G.Q γ).card ≤ α)
    (B : Finset D) :
    Connected.cost G.Z (G.Zavoid B) δ ≤ (1 + α) ^ B.card := by
  have h1 := altAgy.DartHardCore.cost_shift_avoid_le G hα0 hα ∅ B
  rw [shiftAvoid_empty_eq] at h1
  simpa using h1

end Abstract

/-! ## 2. The frozen conditional gas is agy's dart-avoiding gas -/

section Concrete
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
  (x : Instc d) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
  (a : D7.Cover (plan hd Q ε h) p x) (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)

/-- **`optAvoid` is the dart-avoiding partition function of `optGas`** (exact, every `E, U`). -/
theorem optAvoid_eq_Zavoid (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
    (E : Finset (D8.Dart x)) (U : Finset (Fin (x.t + 1))) :
    optAvoid hd Q ε h p x w η a u z v θ E U =
      (altAgy.W2.optGas hd Q ε h p x w η a u z v θ).Zavoid E U := by
  have hr : 1 ≤ p.R := hx.1
  have hg : 2 ≤ (plan hd Q ε h).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  obtain ⟨ePl, hePl⟩ := P21.Occurrence.placements (plan hd Q ε h) p x w hr hg
  rw [← altAgy.W2.optional_avoid_eq_dartPartSum hd Q ε h p x w η a u z v θ hx hw U E]
  unfold optAvoid fp dts
  refine Finset.sum_bij (fun i _ => ePl i) ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨_, ho, hf, hdj⟩ := mem_filter.mp hi
    rw [← hePl i] at ho hf hdj
    exact mem_filter.mpr ⟨mem_univ _, ho, hf, hdj⟩
  · intro i₁ _ i₂ _ heq
    exact ePl.injective heq
  · intro zz hz
    obtain ⟨_, ho, hf, hdj⟩ := mem_filter.mp hz
    refine ⟨ePl.symm zz, mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩, ePl.apply_symm_apply zz⟩
    · rw [← hePl (ePl.symm zz), ePl.apply_symm_apply]; exact ho
    · rw [← hePl (ePl.symm zz), ePl.apply_symm_apply]; exact hf
    · rw [← hePl (ePl.symm zz), ePl.apply_symm_apply]; exact hdj
  · intro i _
    rw [altAgy.raw_eq_rawExact hd Q ε h p x w η a u z v θ hx hw i, hePl i]

/-- `Fibre.optional` is the partition function of `optGas` (agy's `optional_eq_mkDartGas`). -/
theorem optional_eq_Z (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w) :
    Fibre.optional hd Q ε h p x w η a u z v θ =
      (altAgy.W2.optGas hd Q ε h p x w η a u z v θ).Z :=
  funext fun S => altAgy.W2.optional_eq_mkDartGas hd Q ε h p x w η a u z v θ hx hw S

/-- **The dart envelope at any dart price `α`.** -/
theorem cost_optAvoid_le_rate (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
    {δ α : ℝ} (hα0 : 0 ≤ α)
    (hload : ∀ q : D8.Dart x,
      ∑ γ ∈ (univ : Finset (altAgy.W2.OptComp hd Q ε h p x w)).filter
          (fun γ => q ∈ altAgy.W2.optQ hd Q ε h p x w γ),
        ‖altAgy.W2.optW hd Q ε h p x w η a u z v θ γ‖ *
          Real.exp (δ * ((altAgy.W2.optF hd Q ε h p x w γ).card : ℝ)) *
          (1 + α) ^ (altAgy.W2.optQ hd Q ε h p x w γ).card ≤ α)
    (E : Finset (D8.Dart x)) :
    Connected.cost (Fibre.optional hd Q ε h p x w η a u z v θ)
      (optAvoid hd Q ε h p x w η a u z v θ E) δ ≤ (1 + α) ^ E.card := by
  have hA : optAvoid hd Q ε h p x w η a u z v θ E =
      (altAgy.W2.optGas hd Q ε h p x w η a u z v θ).Zavoid E :=
    funext fun U => optAvoid_eq_Zavoid hd Q ε h p x w η a u z v θ hx hw E U
  rw [optional_eq_Z hd Q ε h p x w η a u z v θ hx hw, hA]
  exact cost_Zavoid_le (altAgy.W2.optGas hd Q ε h p x w η a u z v θ) (δ := δ) hα0 hload E

/-- **The dart envelope at price `1`**: `cost ≤ 2^{|E|}` under the per-dart load `≤ 1`. -/
theorem cost_optAvoid_le (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w) {δ : ℝ}
    (hload : ∀ q : D8.Dart x,
      ∑ γ ∈ (univ : Finset (altAgy.W2.OptComp hd Q ε h p x w)).filter
          (fun γ => q ∈ altAgy.W2.optQ hd Q ε h p x w γ),
        ‖altAgy.W2.optW hd Q ε h p x w η a u z v θ γ‖ *
          Real.exp (δ * ((altAgy.W2.optF hd Q ε h p x w γ).card : ℝ)) *
          2 ^ (altAgy.W2.optQ hd Q ε h p x w γ).card ≤ 1)
    (E : Finset (D8.Dart x)) :
    Connected.cost (Fibre.optional hd Q ε h p x w η a u z v θ)
      (optAvoid hd Q ε h p x w η a u z v θ E) δ ≤ 2 ^ E.card := by
  have h2 : (1 : ℝ) + 1 = 2 := by norm_num
  have h1 := cost_optAvoid_le_rate hd Q ε h p x w η a u z v θ hx hw (α := 1) zero_le_one
    (by simpa only [h2] using hload) E
  simpa only [h2] using h1

end Concrete

/-! ## 3. The reduction of the frozen `P2` -/

/-- **The per-dart optional load** (the analytic content of (P2)): at every admissible point of
the frozen `P2`, every matrix output dart `q` carries total optional activity at most `1`,
counting each connected optional component `γ ∋ q` with its exact D8 weight, the support
price `e^{δK |F γ|}` and the dart price `2^{|Q γ|}`. -/
def DartLoad : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν →
  ∀ v ∈ InterpLog.tube (plan hd Q ε h).K.rv,
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m) (q : D8.Dart x),
    ∑ γ ∈ (univ : Finset (altAgy.W2.OptComp hd Q ε h p x w)).filter
        (fun γ => q ∈ altAgy.W2.optQ hd Q ε h p x w γ),
      ‖altAgy.W2.optW hd Q ε h p x w η a u z v θ γ‖ *
        Real.exp (δK hd ε h * ((altAgy.W2.optF hd Q ε h p x w γ).card : ℝ)) *
        2 ^ (altAgy.W2.optQ hd Q ε h p x w γ).card ≤ 1

/-- **(P2) from the per-dart optional load.** -/
theorem p2_of_dartLoad (H : DartLoad) : P2 := by
  intro d m hd Q ε h p x hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ E
  exact cost_optAvoid_le hd Q ε h p x w η a u z v θ hx hw
    (H hd Q ε h p x hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ) E

end CritFPTAS.CA1V2J.P16.P16K
end
