import CritFPTAS.CA1V2_P16K_P2

/-!
# P16K-P2 (supplement). The unconditional local dart envelope, and what (P2) forces

reports/P16K-pieces.md §2 (P2); companion of `CA1V2_P16K_P2.lean` (`p2_of_dartLoad`).

## Proved here (no `sorry`, standard axioms)

* `required_congr_of_eqOn`, `required_shift`, `required_nil`: elementary facts about
  `Connected.required`.
* **`cost_trans_le`**: `cost(Z, A, δ) ≤ cost(Y, A, δ) · cost(Z, Y, δ)` whenever `Z ∅ = Y ∅ = 1`
  (the support-priced norm is submultiplicative under the subset convolution, and
  `required Z A = required Y A ⋆ required Z Y`).
* `cDart δ q`: the one-dart removal price, the largest `cost(optAvoid B, optAvoid (B ∪ {q}), δ)`
  over dart sets `B`.
* **`cost_optAvoid_le_local`** (unconditional): `cost(Fibre.optional, optAvoid E, δ) ≤
  ∏_{q ∈ E} cDart δ q`. **`p2_of_cDart`**: (P2) follows from `cDart δK q ≤ 2` at every admissible
  point (a sharper reduction than `p2_of_dartLoad`).
* **Necessity** (`required_Zavoid_single`, `cost_Zavoid_single_ge`, `p2_forces`): in any dart
  gas with `Zavoid B ∅ = 1`, if no polymer through `q` has a footprint strictly inside a nonempty
  `T`, then `cost(Z, Zavoid {q}, δ) ≥ 1 + ‖∑_{γ ∋ q, F γ = T} w γ‖ e^{δ|T|}`. Hence (P2) forces,
  at every admissible `(u, z, v, w, η, a, θ)`, every dart `q` and every such `T`,
  `‖∑_{γ ∋ q, F γ = T} w γ‖ · e^{δK |T|} ≤ 1`: a uniform pointwise bound on optional weights.
  The remainder forms (`required_Zavoid_single_of_rem`, `cost_Zavoid_single_ge_rem`,
  `p2_forces_rem`, with `dartPartSum_eq_one_of_none`) allow components through `q` strictly
  inside `T` when the remainder `T \ F γ` holds no optional component; they cover
  time-connected chains (a dart item whose (B22) window reaches another optional item).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words Predict P16
open Classical

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-! ## 1. Elementary facts about `Connected.required` and `Connected.cost` -/

section AbstractLocal
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- `required Z A S` depends only on the values of `A` on the subsets of `S`. -/
theorem required_congr_of_eqOn (Z A A' : Finset ι → ℂ) (S : Finset ι)
    (h : ∀ U ⊆ S, A U = A' U) :
    Connected.required Z A S = Connected.required Z A' S := by
  induction S using Finset.strongInduction with
  | H S ih =>
    rw [altOpusPI.Decomp.required_formula, altOpusPI.Decomp.required_formula, h S subset_rfl]
    congr 1
    refine sum_congr rfl fun U hU => ?_
    have hUS := mem_ssubsets.mp hU
    rw [ih U hUS (fun V hV => h V (hV.trans hUS.subset))]

omit [Fintype ι] in
/-- The required part at the empty set is the value at the empty set. -/
theorem required_nil (Z A : Finset ι → ℂ) : Connected.required Z A ∅ = A ∅ := by
  rw [altOpusPI.Decomp.required_formula,
    sum_eq_zero fun U hU => absurd (mem_ssubsets.mp hU) (Finset.not_ssubset_empty U), sub_zero]

/-- The required part of a shifted function. -/
theorem required_shift (Z B : Finset ι → ℂ) (hZ : Z ∅ = 1) (F T : Finset ι) :
    Connected.required Z (fun U => if F ⊆ U then B (U \ F) else 0) T =
      if F ⊆ T then Connected.required Z B (T \ F) else 0 := by
  refine altOpusPI.Decomp.required_unique Z _
    (fun T => if F ⊆ T then Connected.required Z B (T \ F) else 0) hZ (fun S => ?_) T
  simp only [ite_mul, zero_mul]
  rw [← sum_filter]
  by_cases hFS : F ⊆ S
  · rw [if_pos hFS, Connected.separate Z B hZ (S \ F)]
    refine Finset.sum_nbij' (fun V => F ∪ V) (fun T => T \ F) ?_ ?_ ?_ ?_ ?_
    · intro V hV
      have hV' : V ⊆ S \ F := mem_powerset.mp hV
      refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset hFS (hV'.trans sdiff_subset)),
        subset_union_left⟩
    · intro T hT
      obtain ⟨hT1, _⟩ := mem_filter.mp hT
      exact mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp hT1) subset_rfl)
    · intro V hV
      have hV' : V ⊆ S \ F := mem_powerset.mp hV
      have hdj : Disjoint F V := disjoint_left.mpr fun i hiF hiV => (mem_sdiff.mp (hV' hiV)).2 hiF
      exact union_sdiff_cancel_left hdj
    · intro T hT
      exact union_sdiff_of_subset (mem_filter.mp hT).2
    · intro V hV
      have hV' : V ⊆ S \ F := mem_powerset.mp hV
      have hdj : Disjoint F V := disjoint_left.mpr fun i hiF hiV => (mem_sdiff.mp (hV' hiV)).2 hiF
      have hs : (S \ F) \ V = S \ (F ∪ V) := by
        ext i
        simp only [mem_sdiff, mem_union, not_or]
        tauto
      rw [union_sdiff_cancel_left hdj, hs]
  · rw [if_neg hFS]
    symm
    refine sum_eq_zero fun T hT => ?_
    obtain ⟨hT1, hT2⟩ := mem_filter.mp hT
    exact (hFS (hT2.trans (mem_powerset.mp hT1))).elim

/-- **Transitivity of the cost**: `cost(Z, A) ≤ cost(Y, A) · cost(Z, Y)` (the required part of
`A` relative to `Z` is the subset convolution of the required parts through `Y`). -/
theorem cost_trans_le (Z Y A : Finset ι → ℂ) (hZ : Z ∅ = 1) (hY : Y ∅ = 1) (δ : ℝ) :
    Connected.cost Z A δ ≤ Connected.cost Y A δ * Connected.cost Z Y δ := by
  let s : Finset (Finset ι × Finset ι) := univ.filter fun p => Disjoint p.1 p.2
  have hA : altOpusPI.Decomp.HardCoreForm s (fun p => p.1 ∪ p.2)
      (fun p => Connected.required Y A p.1 * Connected.required Z Y p.2) Z A := by
    intro S
    rw [Connected.separate Y A hY S]
    calc ∑ T ∈ S.powerset, Connected.required Y A T * Y (S \ T)
        = ∑ T ∈ S.powerset, ∑ V ∈ (S \ T).powerset,
            Connected.required Y A T * Connected.required Z Y V * Z (S \ (T ∪ V)) := by
          refine sum_congr rfl fun T _ => ?_
          rw [Connected.separate Z Y hZ (S \ T), mul_sum]
          refine sum_congr rfl fun V _ => ?_
          have hs : (S \ T) \ V = S \ (T ∪ V) := by
            ext i
            simp only [mem_sdiff, mem_union, not_or]
            tauto
          rw [hs]
          ring
      _ = ∑ x ∈ S.powerset.sigma fun T => (S \ T).powerset,
            Connected.required Y A x.1 * Connected.required Z Y x.2 * Z (S \ (x.1 ∪ x.2)) :=
          (sum_sigma S.powerset (fun T => (S \ T).powerset) (fun x =>
            Connected.required Y A x.1 * Connected.required Z Y x.2 * Z (S \ (x.1 ∪ x.2)))).symm
      _ = ∑ p ∈ s.filter (fun p => p.1 ∪ p.2 ⊆ S),
            Connected.required Y A p.1 * Connected.required Z Y p.2 * Z (S \ (p.1 ∪ p.2)) := by
          refine Finset.sum_nbij' (fun x => (x.1, x.2)) (fun p => ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_ ?_
          · intro x hx
            obtain ⟨h1, h2⟩ := mem_sigma.mp hx
            have h1' : x.1 ⊆ S := mem_powerset.mp h1
            have h2' : x.2 ⊆ S \ x.1 := mem_powerset.mp h2
            refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, union_subset h1'
              (h2'.trans sdiff_subset)⟩
            exact disjoint_left.mpr fun i hi1 hi2 => (mem_sdiff.mp (h2' hi2)).2 hi1
          · intro p hp
            obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
            have hdj : Disjoint p.1 p.2 := (mem_filter.mp hp1).2
            refine mem_sigma.mpr ⟨mem_powerset.mpr (subset_union_left.trans hp2),
              mem_powerset.mpr fun i hi => mem_sdiff.mpr ⟨hp2 (mem_union_right _ hi), ?_⟩⟩
            exact fun hi1 => disjoint_left.mp hdj hi1 hi
          · intro x _
            rfl
          · intro p _
            rfl
          · intro x _
            rfl
  refine (altOpusPI.Decomp.cost_le_hardcore hZ hA δ).trans ?_
  unfold Connected.cost
  calc ∑ p ∈ s, ‖Connected.required Y A p.1 * Connected.required Z Y p.2‖ *
          Real.exp (δ * ((p.1 ∪ p.2).card : ℝ))
      = ∑ p ∈ s, (‖Connected.required Y A p.1‖ * Real.exp (δ * (p.1.card : ℝ))) *
          (‖Connected.required Z Y p.2‖ * Real.exp (δ * (p.2.card : ℝ))) := by
        refine sum_congr rfl fun p hp => ?_
        rw [norm_mul, card_union_of_disjoint (mem_filter.mp hp).2, Nat.cast_add, mul_add,
          Real.exp_add]
        ring
    _ ≤ ∑ p : Finset ι × Finset ι, (‖Connected.required Y A p.1‖ * Real.exp (δ * (p.1.card : ℝ))) *
          (‖Connected.required Z Y p.2‖ * Real.exp (δ * (p.2.card : ℝ))) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
    _ = (∑ T : Finset ι, ‖Connected.required Y A T‖ * Real.exp (δ * (T.card : ℝ))) *
          ∑ V : Finset ι, ‖Connected.required Z Y V‖ * Real.exp (δ * (V.card : ℝ)) := by
        rw [Fintype.sum_prod_type, sum_mul_sum]

end AbstractLocal

/-! ## 2. The unconditional local dart envelope -/

section LocalConcrete
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
  (x : Instc d) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
  (a : D7.Cover (plan hd Q ε h) p x) (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)

/-- Every dart-avoiding optional gas is normalized at the empty site set. -/
theorem optAvoid_nil (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
    (E : Finset (D8.Dart x)) : optAvoid hd Q ε h p x w η a u z v θ E ∅ = 1 := by
  rw [optAvoid_eq_Zavoid hd Q ε h p x w η a u z v θ hx hw E ∅]
  exact altAgy.W2.optGas_Zavoid_empty hd Q ε h p x w η a u z v θ E

/-- **The one-dart removal price** at dart `q` and rate `δ`: the largest cost of removing `q`
from a dart-avoiding optional gas `optAvoid B`. -/
def cDart (δ : ℝ) (q : D8.Dart x) : ℝ :=
  (univ : Finset (Finset (D8.Dart x))).sup' univ_nonempty fun B =>
    Connected.cost (optAvoid hd Q ε h p x w η a u z v θ (B.erase q))
      (optAvoid hd Q ε h p x w η a u z v θ (insert q B)) δ

theorem cDart_nonneg (δ : ℝ) (q : D8.Dart x) : 0 ≤ cDart hd Q ε h p x w η a u z v θ δ q := by
  unfold cDart
  refine le_trans ?_ (le_sup' _ (mem_univ ∅))
  exact Connected.cost_nonneg _ _ _

/-- Every one-dart removal price is at least `1` (the empty-set term of the cost). -/
theorem cDart_ge_one (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w) (δ : ℝ)
    (q : D8.Dart x) : 1 ≤ cDart hd Q ε h p x w η a u z v θ δ q := by
  unfold cDart
  refine le_trans ?_ (le_sup' _ (mem_univ ∅))
  unfold Connected.cost
  have h0 : ‖Connected.required (optAvoid hd Q ε h p x w η a u z v θ ((∅ : Finset (D8.Dart x)).erase q))
      (optAvoid hd Q ε h p x w η a u z v θ (insert q ∅)) (∅ : Finset (Fin (x.t + 1)))‖ *
        Real.exp (δ * ((∅ : Finset (Fin (x.t + 1))).card : ℝ)) = 1 := by
    rw [required_nil, optAvoid_nil hd Q ε h p x w η a u z v θ hx hw]
    simp
  exact h0.symm.le.trans (single_le_sum (f := fun T : Finset (Fin (x.t + 1)) =>
    ‖Connected.required (optAvoid hd Q ε h p x w η a u z v θ ((∅ : Finset (D8.Dart x)).erase q))
      (optAvoid hd Q ε h p x w η a u z v θ (insert q ∅)) T‖ * Real.exp (δ * (T.card : ℝ)))
    (fun T _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
    (mem_univ (∅ : Finset (Fin (x.t + 1)))))

/-- With prices at least `1`, the product of the one-dart prices is monotone in the dart set
(so an inclusion `dts i ⊆ ⋃ dts γ` of dart sets transfers the local envelope to components). -/
theorem prod_cDart_mono (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w) (δ : ℝ)
    {E E' : Finset (D8.Dart x)} (hE : E ⊆ E') :
    ∏ q ∈ E, cDart hd Q ε h p x w η a u z v θ δ q ≤
      ∏ q ∈ E', cDart hd Q ε h p x w η a u z v θ δ q := by
  rw [← prod_sdiff hE]
  have h1 : (1 : ℝ) ≤ ∏ q ∈ E' \ E, cDart hd Q ε h p x w η a u z v θ δ q := by
    calc (1 : ℝ) = ∏ _q ∈ E' \ E, (1 : ℝ) := prod_const_one.symm
      _ ≤ ∏ q ∈ E' \ E, cDart hd Q ε h p x w η a u z v θ δ q :=
        prod_le_prod₀ (fun _ _ => zero_le_one)
          (fun q _ => cDart_ge_one hd Q ε h p x w η a u z v θ hx hw δ q)
  have h0 : 0 ≤ ∏ q ∈ E, cDart hd Q ε h p x w η a u z v θ δ q :=
    prod_nonneg fun q _ => cDart_nonneg hd Q ε h p x w η a u z v θ δ q
  nlinarith

/-- **The local dart envelope** (unconditional): removing the darts `E` from the fixed optional
gas costs at most the product of the one-dart removal prices. -/
theorem cost_optAvoid_le_local (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w) (δ : ℝ)
    (E : Finset (D8.Dart x)) :
    Connected.cost (Fibre.optional hd Q ε h p x w η a u z v θ)
        (optAvoid hd Q ε h p x w η a u z v θ E) δ ≤
      ∏ q ∈ E, cDart hd Q ε h p x w η a u z v θ δ q := by
  have hZ := Fibre.background hd Q ε h p x w η a u z v θ hx hw
  induction E using Finset.induction_on with
  | empty =>
    have he : optAvoid hd Q ε h p x w η a u z v θ ∅ =
        Fibre.optional hd Q ε h p x w η a u z v θ :=
      funext (optAvoid_empty hd Q ε h p x w η a u z v θ hx hw)
    rw [he, altOpusPI.Decomp.cost_self _ hZ, prod_empty]
  | insert q E hq ih =>
    rw [prod_insert hq]
    refine (cost_trans_le _ (optAvoid hd Q ε h p x w η a u z v θ E) _ hZ
      (optAvoid_nil hd Q ε h p x w η a u z v θ hx hw E) δ).trans ?_
    have h1 : Connected.cost (optAvoid hd Q ε h p x w η a u z v θ E)
        (optAvoid hd Q ε h p x w η a u z v θ (insert q E)) δ ≤
          cDart hd Q ε h p x w η a u z v θ δ q := by
      unfold cDart
      have hle := le_sup' (fun B : Finset (D8.Dart x) =>
        Connected.cost (optAvoid hd Q ε h p x w η a u z v θ (B.erase q))
          (optAvoid hd Q ε h p x w η a u z v θ (insert q B)) δ) (mem_univ E)
      simp only [erase_eq_of_notMem hq] at hle
      exact hle
    exact mul_le_mul h1 ih (Connected.cost_nonneg _ _ _)
      (cDart_nonneg hd Q ε h p x w η a u z v θ δ q)

end LocalConcrete

/-- **The local dart envelope at the frozen points** (an unconditional variant of (P2) with the
fixed price `2` per dart replaced by the one-dart removal price `cDart δK q`). -/
def P2loc : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  OK (plan hd Q ε h).K ε p x →
  ∀ w : Word d x.t, x.P.live w →
  ∀ (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x) (u : U3) (z v : ℂ)
    (θ : Fin x.t → Fin m) (E : Finset (D8.Dart x)),
    Connected.cost (Fibre.optional hd Q ε h p x w η a u z v θ)
        (optAvoid hd Q ε h p x w η a u z v θ E) (δK hd ε h) ≤
      ∏ q ∈ E, cDart hd Q ε h p x w η a u z v θ (δK hd ε h) q

theorem p2loc : P2loc := fun hd Q ε h p x hx w hw η a u z v θ E =>
  cost_optAvoid_le_local hd Q ε h p x w η a u z v θ hx hw (δK hd ε h) E

/-- **(P2) from the one-dart removal prices**: it suffices that `cDart δK q ≤ 2` at every
admissible point and dart. -/
theorem p2_of_cDart
    (H : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
      (x : Instc d),
      OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
      ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu) →
      ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν →
      ∀ v ∈ InterpLog.tube (plan hd Q ε h).K.rv,
      ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
      ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
      ∀ (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m) (q : D8.Dart x),
        cDart hd Q ε h p x w η a u z v θ (δK hd ε h) q ≤ 2) : P2 := by
  intro d m hd Q ε h p x hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ E
  refine (p2loc hd Q ε h p x hx w hw η a u z v θ E).trans ?_
  rw [← prod_const]
  exact prod_le_prod₀ (fun q _ => cDart_nonneg hd Q ε h p x w η a u z v θ _ q)
    (fun q _ => H hd Q ε h p x hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ q)

/-! ## 3. What (P2) forces: uniform pointwise bounds at dart-minimal footprints -/

section Necessity
variable {ι D Ω : Type} [Fintype ι] [DecidableEq ι] [DecidableEq D]

/-- The required part of the one-dart removal in a dart gas. -/
theorem required_Zavoid_single (G : altAgy.DartHardCore.DartGas ι D Ω) (q : D)
    (T : Finset ι) :
    Connected.required G.Z (G.Zavoid {q}) T =
      (if T = ∅ then 1 else 0) -
        ∑ γ ∈ G.P.filter (fun γ => q ∈ G.Q γ),
          G.w γ * (if G.F γ ⊆ T then
            Connected.required G.Z (G.Zavoid (G.Q γ)) (T \ G.F γ) else 0) := by
  have hfun : G.Zavoid {q} = fun U => G.Z U - ∑ γ ∈ G.P.filter (fun γ => q ∈ G.Q γ),
      G.w γ * altAgy.DartHardCore.shiftAvoid G (G.F γ) (G.Q γ) U := by
    funext U
    rw [G.peel {q} q (mem_singleton_self q) U, erase_singleton, G.hZavoid_empty]
    congr 1
    rw [sum_filter, sum_filter]
    refine sum_congr rfl fun γ _ => ?_
    unfold altAgy.DartHardCore.shiftAvoid
    by_cases h1 : q ∈ G.Q γ <;> by_cases h2 : G.F γ ⊆ U <;> simp [h1, h2]
  rw [hfun, altAgy.DartHardCore.required_sub G.Z G.Z _ G.hZ,
    altOpusPI.Decomp.required_self _ G.hZ,
    altAgy.DartHardCore.required_sum G.Z G.hZ _
      (fun γ U => G.w γ * altAgy.DartHardCore.shiftAvoid G (G.F γ) (G.Q γ) U)]
  congr 1
  refine sum_congr rfl fun γ _ => ?_
  rw [altAgy.DartHardCore.required_smul G.Z _ G.hZ]
  congr 1
  exact required_shift G.Z (G.Zavoid (G.Q γ)) G.hZ (G.F γ) T

/-- At a nonempty `T` with no polymer through `q` strictly inside it, the required part of the
one-dart removal is minus the total weight through `q` with footprint exactly `T`. -/
theorem required_Zavoid_single_of_min (G : altAgy.DartHardCore.DartGas ι D Ω)
    (hnil : ∀ B, G.Zavoid B ∅ = 1) (q : D) {T : Finset ι} (hT : T ≠ ∅)
    (hmin : ∀ γ ∈ G.P, q ∈ G.Q γ → G.F γ ⊆ T → G.F γ = T) :
    Connected.required G.Z (G.Zavoid {q}) T =
      -∑ γ ∈ G.P.filter (fun γ => q ∈ G.Q γ ∧ G.F γ = T), G.w γ := by
  rw [required_Zavoid_single, if_neg hT, zero_sub, neg_inj, ← filter_filter,
    Finset.sum_filter (fun γ => G.F γ = T) (fun γ => G.w γ)]
  refine sum_congr rfl fun γ hγ => ?_
  obtain ⟨hγP, hqγ⟩ := mem_filter.mp hγ
  by_cases hF : G.F γ = T
  · rw [if_pos (hF ▸ subset_rfl), if_pos hF, hF, Finset.sdiff_self, required_nil, hnil, mul_one]
  · have hns : ¬ G.F γ ⊆ T := fun hs => hF (hmin γ hγP hqγ hs)
    rw [if_neg hns, if_neg hF, mul_zero]

/-- **A lower bound for the one-dart removal cost.** -/
theorem cost_Zavoid_single_ge (G : altAgy.DartHardCore.DartGas ι D Ω)
    (hnil : ∀ B, G.Zavoid B ∅ = 1) (q : D) {T : Finset ι} (hT : T ≠ ∅)
    (hmin : ∀ γ ∈ G.P, q ∈ G.Q γ → G.F γ ⊆ T → G.F γ = T) (δ : ℝ) :
    1 + ‖∑ γ ∈ G.P.filter (fun γ => q ∈ G.Q γ ∧ G.F γ = T), G.w γ‖ *
        Real.exp (δ * (T.card : ℝ)) ≤
      Connected.cost G.Z (G.Zavoid {q}) δ := by
  unfold Connected.cost
  have h0 : Connected.required G.Z (G.Zavoid {q}) ∅ = 1 := by
    rw [required_nil]; exact hnil {q}
  have hTmem : T ∈ (univ : Finset (Finset ι)).erase ∅ := mem_erase.mpr ⟨hT, mem_univ T⟩
  rw [← add_sum_erase _ _ (mem_univ ∅), ← add_sum_erase _ _ hTmem, h0,
    required_Zavoid_single_of_min G hnil q hT hmin, norm_neg]
  have hrest : 0 ≤ ∑ S ∈ ((univ : Finset (Finset ι)).erase ∅).erase T,
      ‖Connected.required G.Z (G.Zavoid {q}) S‖ * Real.exp (δ * (S.card : ℝ)) :=
    sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  simp only [norm_one, card_empty, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
  linarith

/-- The one-dart removal at `T` when every polymer through `q` strictly inside `T` leaves a
remainder `T \ F γ` on which removing its darts changes nothing (e.g. no polymer fits there). -/
theorem required_Zavoid_single_of_rem (G : altAgy.DartHardCore.DartGas ι D Ω)
    (hnil : ∀ B, G.Zavoid B ∅ = 1) (q : D) {T : Finset ι} (hT : T ≠ ∅)
    (hrem : ∀ γ ∈ G.P, q ∈ G.Q γ → G.F γ ⊆ T → G.F γ ≠ T →
      ∀ U ⊆ T \ G.F γ, G.Zavoid (G.Q γ) U = G.Z U) :
    Connected.required G.Z (G.Zavoid {q}) T =
      -∑ γ ∈ G.P.filter (fun γ => q ∈ G.Q γ ∧ G.F γ = T), G.w γ := by
  rw [required_Zavoid_single, if_neg hT, zero_sub, neg_inj, ← filter_filter,
    Finset.sum_filter (fun γ => G.F γ = T) (fun γ => G.w γ)]
  refine sum_congr rfl fun γ hγ => ?_
  obtain ⟨hγP, hqγ⟩ := mem_filter.mp hγ
  by_cases hF : G.F γ = T
  · rw [if_pos (hF ▸ subset_rfl), if_pos hF, hF, Finset.sdiff_self, required_nil, hnil, mul_one]
  · by_cases hs : G.F γ ⊆ T
    · have hne : T \ G.F γ ≠ ∅ := fun he =>
        hF (Subset.antisymm hs (sdiff_eq_empty_iff_subset.mp he))
      rw [if_pos hs, if_neg hF,
        required_congr_of_eqOn _ _ G.Z _ (hrem γ hγP hqγ hs hF),
        altOpusPI.Decomp.required_self _ G.hZ, if_neg hne, mul_zero]
    · rw [if_neg hs, if_neg hF, mul_zero]

/-- **The lower bound for the one-dart removal cost**, remainder form. -/
theorem cost_Zavoid_single_ge_rem (G : altAgy.DartHardCore.DartGas ι D Ω)
    (hnil : ∀ B, G.Zavoid B ∅ = 1) (q : D) {T : Finset ι} (hT : T ≠ ∅)
    (hrem : ∀ γ ∈ G.P, q ∈ G.Q γ → G.F γ ⊆ T → G.F γ ≠ T →
      ∀ U ⊆ T \ G.F γ, G.Zavoid (G.Q γ) U = G.Z U) (δ : ℝ) :
    1 + ‖∑ γ ∈ G.P.filter (fun γ => q ∈ G.Q γ ∧ G.F γ = T), G.w γ‖ *
        Real.exp (δ * (T.card : ℝ)) ≤
      Connected.cost G.Z (G.Zavoid {q}) δ := by
  unfold Connected.cost
  have h0 : Connected.required G.Z (G.Zavoid {q}) ∅ = 1 := by
    rw [required_nil]; exact hnil {q}
  have hTmem : T ∈ (univ : Finset (Finset ι)).erase ∅ := mem_erase.mpr ⟨hT, mem_univ T⟩
  rw [← add_sum_erase _ _ (mem_univ ∅), ← add_sum_erase _ _ hTmem, h0,
    required_Zavoid_single_of_rem G hnil q hT hrem, norm_neg]
  have hrest : 0 ≤ ∑ S ∈ ((univ : Finset (Finset ι)).erase ∅).erase T,
      ‖Connected.required G.Z (G.Zavoid {q}) S‖ * Real.exp (δ * (S.card : ℝ)) :=
    sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  simp only [norm_one, card_empty, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
  linarith

end Necessity

/-- A canonical dart gas is `1` on any site set that holds no polymer. -/
theorem dartPartSum_eq_one_of_none {ι D Ω : Type} [DecidableEq ι] [DecidableEq D]
    [DecidableEq Ω] (s : Finset Ω) (F : Ω → Finset ι) (Q : Ω → Finset D) (w : Ω → ℂ)
    (B : Finset D) (U : Finset ι) (hU : ∀ γ ∈ s, ¬ F γ ⊆ U) :
    altAgy.DartHardCore.dartPartSum s F Q w B U = 1 := by
  unfold altAgy.DartHardCore.dartPartSum
  have hfilt : s.powerset.filter (altAgy.DartHardCore.DartAdm F Q B U) = {∅} := by
    ext A
    simp only [mem_filter, mem_powerset, mem_singleton]
    constructor
    · rintro ⟨hAs, hU', _⟩
      exact eq_empty_of_forall_notMem fun γ hγ => hU γ (hAs hγ) (hU' γ hγ).1
    · rintro rfl
      exact ⟨empty_subset _, ⟨fun _ h => (notMem_empty _ h).elim, by simp⟩⟩
  rw [hfilt, sum_singleton, prod_empty]

/-- **What (P2) forces.** At every admissible point of (P2), every dart `q` and every nonempty
time set `T` with no optional component through `q` strictly inside it, the total weight of the
optional components through `q` with footprint exactly `T` is at most `e^{-δK |T|}`. These
weights are polynomials in `(u, z)`, so (P2) asks for bounds uniform over the whole polydisk
`|u_j| ≤ ρu, |z| ≤ e^ν` and over all `w, η ∈ indepSets, a, θ`. -/
theorem p2_forces (h2 : P2) {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (hx : OK (plan hd Q ε h).K ε p x)
    (ht : (plan hd Q ε h).block.g < x.t) (hn : x.t < x.P.S.card)
    (u : U3) (hu : u ≠ 0) (hu' : ∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu)
    (z : ℂ) (hz : z ≠ 0) (hz' : ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν)
    (v : ℂ) (hv : v ∈ InterpLog.tube (plan hd Q ε h).K.rv)
    (w : Word d x.t) (hw : x.P.live w) (hm : maskBare x.P x.n x.T w ≠ 0)
    (η : D6.Sample (plan hd Q ε h) p x) (hη : η.1 ∈ indepSets x.P.G x.P.S)
    (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m) (q : D8.Dart x)
    {T : Finset (Fin (x.t + 1))} (hT : T ≠ ∅)
    (hmin : ∀ γ : altAgy.W2.OptComp hd Q ε h p x w, q ∈ altAgy.W2.optQ hd Q ε h p x w γ →
      altAgy.W2.optF hd Q ε h p x w γ ⊆ T → altAgy.W2.optF hd Q ε h p x w γ = T) :
    ‖∑ γ ∈ (univ : Finset (altAgy.W2.OptComp hd Q ε h p x w)).filter
        (fun γ => q ∈ altAgy.W2.optQ hd Q ε h p x w γ ∧ altAgy.W2.optF hd Q ε h p x w γ = T),
      altAgy.W2.optW hd Q ε h p x w η a u z v θ γ‖ * Real.exp (δK hd ε h * (T.card : ℝ)) ≤ 1 := by
  have h2q := h2 hd Q ε h p x hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ {q}
  rw [card_singleton, pow_one] at h2q
  have hA : optAvoid hd Q ε h p x w η a u z v θ {q} =
      (altAgy.W2.optGas hd Q ε h p x w η a u z v θ).Zavoid {q} :=
    funext fun U => optAvoid_eq_Zavoid hd Q ε h p x w η a u z v θ hx hw {q} U
  rw [optional_eq_Z hd Q ε h p x w η a u z v θ hx hw, hA] at h2q
  have hge : 1 + ‖∑ γ ∈ (univ : Finset (altAgy.W2.OptComp hd Q ε h p x w)).filter
        (fun γ => q ∈ altAgy.W2.optQ hd Q ε h p x w γ ∧ altAgy.W2.optF hd Q ε h p x w γ = T),
      altAgy.W2.optW hd Q ε h p x w η a u z v θ γ‖ * Real.exp (δK hd ε h * (T.card : ℝ)) ≤
      Connected.cost (altAgy.W2.optGas hd Q ε h p x w η a u z v θ).Z
        ((altAgy.W2.optGas hd Q ε h p x w η a u z v θ).Zavoid {q}) (δK hd ε h) :=
    cost_Zavoid_single_ge (altAgy.W2.optGas hd Q ε h p x w η a u z v θ)
      (altAgy.W2.optGas_Zavoid_empty hd Q ε h p x w η a u z v θ) q hT
      (fun γ _ => hmin γ) (δK hd ε h)
  linarith

/-- **What (P2) forces, remainder form** (covers time-connected chains): the bound of
`p2_forces` holds at every nonempty `T` such that each optional component through `q` strictly
inside `T` leaves a remainder `T \ F γ` that contains no optional component. -/
theorem p2_forces_rem (h2 : P2) {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (hx : OK (plan hd Q ε h).K ε p x)
    (ht : (plan hd Q ε h).block.g < x.t) (hn : x.t < x.P.S.card)
    (u : U3) (hu : u ≠ 0) (hu' : ∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu)
    (z : ℂ) (hz : z ≠ 0) (hz' : ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν)
    (v : ℂ) (hv : v ∈ InterpLog.tube (plan hd Q ε h).K.rv)
    (w : Word d x.t) (hw : x.P.live w) (hm : maskBare x.P x.n x.T w ≠ 0)
    (η : D6.Sample (plan hd Q ε h) p x) (hη : η.1 ∈ indepSets x.P.G x.P.S)
    (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m) (q : D8.Dart x)
    {T : Finset (Fin (x.t + 1))} (hT : T ≠ ∅)
    (hrem : ∀ γ : altAgy.W2.OptComp hd Q ε h p x w, q ∈ altAgy.W2.optQ hd Q ε h p x w γ →
      altAgy.W2.optF hd Q ε h p x w γ ⊆ T → altAgy.W2.optF hd Q ε h p x w γ ≠ T →
      ∀ γ' : altAgy.W2.OptComp hd Q ε h p x w,
        ¬ altAgy.W2.optF hd Q ε h p x w γ' ⊆ T \ altAgy.W2.optF hd Q ε h p x w γ) :
    ‖∑ γ ∈ (univ : Finset (altAgy.W2.OptComp hd Q ε h p x w)).filter
        (fun γ => q ∈ altAgy.W2.optQ hd Q ε h p x w γ ∧ altAgy.W2.optF hd Q ε h p x w γ = T),
      altAgy.W2.optW hd Q ε h p x w η a u z v θ γ‖ * Real.exp (δK hd ε h * (T.card : ℝ)) ≤ 1 := by
  have h2q := h2 hd Q ε h p x hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ {q}
  rw [card_singleton, pow_one] at h2q
  have hA : optAvoid hd Q ε h p x w η a u z v θ {q} =
      (altAgy.W2.optGas hd Q ε h p x w η a u z v θ).Zavoid {q} :=
    funext fun U => optAvoid_eq_Zavoid hd Q ε h p x w η a u z v θ hx hw {q} U
  rw [optional_eq_Z hd Q ε h p x w η a u z v θ hx hw, hA] at h2q
  have hrem' : ∀ γ ∈ (altAgy.W2.optGas hd Q ε h p x w η a u z v θ).P,
      q ∈ (altAgy.W2.optGas hd Q ε h p x w η a u z v θ).Q γ →
      (altAgy.W2.optGas hd Q ε h p x w η a u z v θ).F γ ⊆ T →
      (altAgy.W2.optGas hd Q ε h p x w η a u z v θ).F γ ≠ T →
      ∀ U ⊆ T \ (altAgy.W2.optGas hd Q ε h p x w η a u z v θ).F γ,
        (altAgy.W2.optGas hd Q ε h p x w η a u z v θ).Zavoid
            ((altAgy.W2.optGas hd Q ε h p x w η a u z v θ).Q γ) U =
          (altAgy.W2.optGas hd Q ε h p x w η a u z v θ).Z U := by
    intro γ _ hqγ hs hF U hU
    have hnone : ∀ γ' ∈ (univ : Finset (altAgy.W2.OptComp hd Q ε h p x w)),
        ¬ altAgy.W2.optF hd Q ε h p x w γ' ⊆ U := fun γ' _ hγ' =>
      hrem γ hqγ hs hF γ' (hγ'.trans hU)
    unfold altAgy.W2.optGas altAgy.DartHardCore.mkDartGas
    dsimp only
    rw [dartPartSum_eq_one_of_none _ _ _ _ _ _ hnone, dartPartSum_eq_one_of_none _ _ _ _ _ _ hnone]
  have hge : 1 + ‖∑ γ ∈ (univ : Finset (altAgy.W2.OptComp hd Q ε h p x w)).filter
        (fun γ => q ∈ altAgy.W2.optQ hd Q ε h p x w γ ∧ altAgy.W2.optF hd Q ε h p x w γ = T),
      altAgy.W2.optW hd Q ε h p x w η a u z v θ γ‖ * Real.exp (δK hd ε h * (T.card : ℝ)) ≤
      Connected.cost (altAgy.W2.optGas hd Q ε h p x w η a u z v θ).Z
        ((altAgy.W2.optGas hd Q ε h p x w η a u z v θ).Zavoid {q}) (δK hd ε h) :=
    cost_Zavoid_single_ge_rem (altAgy.W2.optGas hd Q ε h p x w η a u z v θ)
      (altAgy.W2.optGas_Zavoid_empty hd Q ε h p x w η a u z v θ) q hT hrem' (δK hd ε h)
  linarith

end CritFPTAS.CA1V2J.P16.P16K
end
