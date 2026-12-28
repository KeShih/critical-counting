import CritFPTAS.CA1V2_P16_alt_agy_W2ReqComp
import CritFPTAS.CA1V2_P16K_P4

/-!
# CA-1 v2, P16 (`altAgy`). Exact Hard-Core Gas on `Site' x = Fin (x.t + 1) ⊕ D8.Dart x`

Eliminates the time-site dart-perturbation envelope (`P2` / `hα`) completely by working directly
on the extended site space `Site' x = Fin (x.t + 1) ⊕ D8.Dart x` (`W2_Sites.lean`), where the
optional gas `optional'` is **strictly hard-core** (`DartHardCore.mkDartGas` with empty dart type
`PEmpty` and `α = 0`):

1. **Exact hard-core representation of `optional'` (`optional'`, `optional'_empty`,
   `optional'_eq_mkDartGas`, `connected_exponent_optional'_le`)**:
   `Connected.exponent optional' δ` is bounded unconditionally (no `hα`!) by
   `(∑ γ : OptComp, optW γ).re` plus `b20C δ` times the `ℓ²` load sum over time sites
   `Fin (x.t + 1)` and matrix output darts `D8.Dart x`.
2. **Exact `HardCoreForm` of `restrict'` (`restrict'`, `restrict'_univ`, `restrict'_hardCoreForm`,
   `cost_restrict'_le_placedReq`, `signed_bound'`)**:
   `Connected.cost optional' (restrict' D k) δ ≤ ∑ r ∈ reqClass D k, ‖rawExact r‖ * exp(δ * |footprint' r|)`
   unconditionally (no `hα`, no `2 ^ |matDarts|`!).
3. **Fast `Fin`-indexed `altCore.FineSys` builder (`mkSiteFineSys`, `mkSiteFineSys_unmarked`,
   `mkSiteFineSys_markedAt_le`)** and **`kbd_of_siteFineCore`**:
   Uses `Γ := Fin (allReqComps ...).toList.length` (built-in `Fintype` and `DecidableEq`, zero
   `whnf` unfolding) and connects directly to `altCore.FineSys.budget` +
   `altAgyR2.square_of_live_indep` to deliver `SCB25.KBDBody` (`P16.KbdGoal`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgy.W2

open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D4 P21 P16
open P21.Occurrence
open CritFPTAS.CA1V2J.P16.altAgy CritFPTAS.CA1V2J.P16.altCore

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-! ## 1. Projections of `Site' x = Fin (x.t + 1) ⊕ D8.Dart x` -/

section SiteProj
variable {d : ℕ} (x : Instc d)

/-- Time sites contained in an extended site set `S' : Finset (Site' x)`. -/
def siteTime (S' : Finset (Site' x)) : Finset (Fin (x.t + 1)) :=
  univ.filter fun t => Sum.inl t ∈ S'

/-- Matrix output darts excluded from an extended site set `S' : Finset (Site' x)`. -/
def siteAvoid (S' : Finset (Site' x)) : Finset (D8.Dart x) :=
  univ.filter fun q => Sum.inr q ∉ S'

lemma mem_siteTime_iff (S' : Finset (Site' x)) (t : Fin (x.t + 1)) :
    t ∈ siteTime x S' ↔ Sum.inl t ∈ S' := by
  simp [siteTime]

lemma mem_siteAvoid_iff (S' : Finset (Site' x)) (q : D8.Dart x) :
    q ∈ siteAvoid x S' ↔ Sum.inr q ∉ S' := by
  simp [siteAvoid]

lemma siteTime_empty : siteTime x ∅ = ∅ := by
  ext t; simp [mem_siteTime_iff]

lemma siteTime_univ : siteTime x univ = univ := by
  ext t; simp [mem_siteTime_iff]

lemma siteAvoid_univ : siteAvoid x univ = ∅ := by
  ext q; simp [mem_siteAvoid_iff]

lemma footprint'_subset_iff_time_dart (L : Plan d) (c : List (Part d x.t))
    (S' : Finset (Site' x)) :
    footprint' L x c ⊆ S' ↔
      Fibre.footprint L c ⊆ siteTime x S' ∧ Disjoint (matDarts x c) (siteAvoid x S') := by
  rw [footprint'_eq_union, union_subset_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun t ht => (mem_siteTime_iff x S' t).mpr (h1 (mem_image_of_mem Sum.inl ht)),
      disjoint_left.mpr fun q hq hqa =>
        ((mem_siteAvoid_iff x S' q).mp hqa) (h2 (mem_image_of_mem Sum.inr hq))⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · obtain ⟨t, ht, rfl⟩ := mem_image.mp hs
      exact (mem_siteTime_iff x S' t).mp (h1 ht)
    · obtain ⟨q, hq, rfl⟩ := mem_image.mp hs
      by_contra hns
      exact disjoint_left.mp h2 hq ((mem_siteAvoid_iff x S' q).mpr hns)

lemma siteTime_sdiff_footprint' (L : Plan d) (c : List (Part d x.t))
    (S' : Finset (Site' x)) :
    siteTime x (S' \ footprint' L x c) = siteTime x S' \ Fibre.footprint L c := by
  ext t
  simp only [mem_siteTime_iff, mem_sdiff, footprint'_eq_union, mem_union, mem_image,
    Sum.inl.injEq, exists_eq_right, reduceCtorEq, and_false, exists_false, or_false]

lemma siteAvoid_sdiff_footprint' (L : Plan d) (c : List (Part d x.t))
    (S' : Finset (Site' x)) :
    siteAvoid x (S' \ footprint' L x c) = siteAvoid x S' ∪ matDarts x c := by
  ext q
  simp only [mem_siteAvoid_iff, mem_sdiff, mem_union, footprint'_eq_union, mem_image,
    reduceCtorEq, and_false, exists_false, Sum.inr.injEq, exists_eq_right, false_or, not_and_or,
    not_not]

lemma optF_nonempty_site' {m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (w : Word d x.t) (γ : OptComp hd Q ε h p x w) :
    (footprint' (plan hd Q ε h) x γ.1.1.2).Nonempty := by
  obtain ⟨t, ht⟩ := optF_nonempty hd Q ε h p x w γ
  exact ⟨Sum.inl t, by rw [footprint'_eq_union]; exact mem_union_left _ (mem_image_of_mem _ ht)⟩

end SiteProj

/-! ## 2. Exact hard-core gas `optional'` and `restrict'` on `Site' x` -/

section SiteGasCore
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (u : U3) (z_v v : ℂ) (θ : Fin x.t → Fin m)

local notation "L₀" => (plan hd Q ε h)

open Classical in
/-- Opaque finset of all optional components (prevents `whnf` from unfolding `Placed` / `D2.tables`
when unifying `mkDartGas` terms). -/
def optCompFinset : Finset (OptComp hd Q ε h p x w) := univ

lemma mem_optCompFinset (γ : OptComp hd Q ε h p x w) :
    γ ∈ optCompFinset hd Q ε h p x w := by
  unfold optCompFinset; exact mem_univ γ

lemma sum_optCompFinset {α : Type*} [AddCommMonoid α] (f : OptComp hd Q ε h p x w → α) :
    ∑ γ ∈ optCompFinset hd Q ε h p x w, f γ = ∑ γ : OptComp hd Q ε h p x w, f γ :=
  sum_congr (by ext γ; simp [mem_optCompFinset]) fun _ _ => rfl

attribute [local irreducible] optCompFinset

open Classical in
/-- Strictly hard-core optional gas on `Site' x = Fin (x.t + 1) ⊕ D8.Dart x` (via `mkDartGas`
with empty dart type `PEmpty`, so `α = 0` holds vacuously with zero dart perturbation). -/
def optGas' : DartHardCore.DartGas (Site' x) PEmpty (OptComp hd Q ε h p x w) :=
  DartHardCore.mkDartGas (optCompFinset hd Q ε h p x w)
    (fun γ => footprint' L₀ x γ.1.1.2)
    (fun γ _ => optF_nonempty_site' x hd Q ε h p w γ)
    (fun _ => ∅)
    (optW hd Q ε h p x w η a u z_v v θ)

/-- Partition function of the strictly hard-core optional gas on `Site' x`. -/
def optional' (S' : Finset (Site' x)) : ℂ :=
  (optGas' hd Q ε h p x w η a u z_v v θ).Z S'

lemma optional'_empty : optional' hd Q ε h p x w η a u z_v v θ ∅ = 1 :=
  (optGas' hd Q ε h p x w η a u z_v v θ).hZ

/-- Exact equality between `optional' S'` and `(optGas ...).Zavoid (siteAvoid S') (siteTime S')`. -/
lemma optional'_eq_optGas_Zavoid (S' : Finset (Site' x)) :
    optional' hd Q ε h p x w η a u z_v v θ S' =
      (optGas hd Q ε h p x w η a u z_v v θ).Zavoid (siteAvoid x S') (siteTime x S') := by
  classical
  unfold optional' optGas' optGas DartHardCore.mkDartGas DartHardCore.dartPartSum
  dsimp only
  refine sum_congr ?_ fun _ _ => rfl
  ext A
  have hsubU : A ⊆ optCompFinset hd Q ε h p x w := fun γ _ => mem_optCompFinset hd Q ε h p x w γ
  simp only [mem_filter, mem_powerset, subset_univ, hsubU, true_and, DartHardCore.DartAdm,
    disjoint_empty_left, true_and, and_true]
  constructor
  · rintro ⟨hsub, hpw⟩
    refine ⟨fun γ hγ => (footprint'_subset_iff_time_dart x L₀ γ.1.1.2 S').mp (hsub γ hγ),
      fun γ₁ h₁ γ₂ h₂ hne => (disjoint_footprint'_iff L₀ x γ₁.1.1.2 γ₂.1.1.2).mp
        (hpw h₁ h₂ hne)⟩
  · rintro ⟨hsub, hpw⟩
    refine ⟨fun γ hγ => (footprint'_subset_iff_time_dart x L₀ γ.1.1.2 S').mpr (hsub γ hγ),
      fun γ₁ h₁ γ₂ h₂ hne => (disjoint_footprint'_iff L₀ x γ₁.1.1.2 γ₂.1.1.2).mpr
        (hpw h₁ h₂ hne)⟩

open Classical in
/-- Exact representation of `optional' S'` as the sum over `isOpt` placed configurations
whose extended `Site'` footprint lies in `S'`. -/
theorem optional'_eq_sum_placed (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (S' : Finset (Site' x)) :
    optional' hd Q ε h p x w η a u z_v v θ S' =
      ∑ z ∈ (univ : Finset (Placed hd Q ε h p x w)).filter
          (fun z => isOpt L₀ p x z.1.2 ∧ footprint' L₀ x z.1.2 ⊆ S'),
        rawExact hd Q ε h p x w η a u z_v v θ z.1.2 := by
  rw [optional'_eq_optGas_Zavoid,
    ← optional_avoid_eq_dartPartSum hd Q ε h p x w η a u z_v v θ hx hw
      (siteTime x S') (siteAvoid x S')]
  refine sum_congr ?_ fun _ _ => rfl
  ext z
  simp only [mem_filter, mem_univ, true_and, footprint'_subset_iff_time_dart]

open Classical in
/-- **Unconditional `Connected.exponent` upper bound for `optional'` on `Site' x`**:
requires NO per-dart activity bound `hα` (`P2`), has zero dart-collision discrepancy, and splits
the B20 square load cleanly into time sites `Fin (x.t + 1)` plus matrix output darts `D8.Dart x`. -/
theorem connected_exponent_optional'_le {δ : ℝ} (hδ : 0 < δ) :
    Connected.exponent (optional' hd Q ε h p x w η a u z_v v θ) δ ≤
      (∑ γ : OptComp hd Q ε h p x w, optW hd Q ε h p x w η a u z_v v θ γ).re +
      SCCube.b20C δ *
        ((∑ i : Fin (x.t + 1),
            (∑ γ ∈ (univ : Finset (OptComp hd Q ε h p x w)).filter
                (fun γ => i ∈ optF hd Q ε h p x w γ),
              ‖optW hd Q ε h p x w η a u z_v v θ γ‖ *
                Real.exp (δ * ((footprint' L₀ x γ.1.1.2).card : ℝ))) ^ 2) +
          (∑ q : D8.Dart x,
            (∑ γ ∈ (univ : Finset (OptComp hd Q ε h p x w)).filter
                (fun γ => q ∈ optQ hd Q ε h p x w γ),
              ‖optW hd Q ε h p x w η a u z_v v θ γ‖ *
                Real.exp (δ * ((footprint' L₀ x γ.1.1.2).card : ℝ))) ^ 2)) := by
  unfold optional' optGas'
  let lo : LinearOrder (Site' x) :=
    LinearOrder.lift' (Fintype.equivFin (Site' x)) (Fintype.equivFin (Site' x)).injective
  have hbase := @DartHardCore.mkDartGas_exponent_le
    (Site' x) PEmpty (OptComp hd Q ε h p x w) _ _ _ _ lo
    (optCompFinset hd Q ε h p x w)
    (fun γ => footprint' L₀ x γ.1.1.2)
    (fun γ _ => optF_nonempty_site' x hd Q ε h p w γ)
    (fun _ : OptComp hd Q ε h p x w => (∅ : Finset PEmpty))
    (optW hd Q ε h p x w η a u z_v v θ)
    δ 0 hδ le_rfl (fun q => PEmpty.elim q)
  simp only [card_empty, pow_zero, sub_self, mul_zero, sum_const_zero, add_zero, mul_one] at hbase
  have h1 : (∑ γ ∈ optCompFinset hd Q ε h p x w, optW hd Q ε h p x w η a u z_v v θ γ).re =
      (∑ γ : OptComp hd Q ε h p x w, optW hd Q ε h p x w η a u z_v v θ γ).re :=
    congrArg Complex.re (sum_optCompFinset hd Q ε h p x w _)
  have h2 :
      (∑ s : Site' x,
          (∑ γ ∈ (optCompFinset hd Q ε h p x w).filter (fun γ => s ∈ footprint' L₀ x γ.1.1.2),
            ‖optW hd Q ε h p x w η a u z_v v θ γ‖ *
              Real.exp (δ * ((footprint' L₀ x γ.1.1.2).card : ℝ))) ^ 2) =
      (∑ i : Fin (x.t + 1),
          (∑ γ ∈ (univ : Finset (OptComp hd Q ε h p x w)).filter
              (fun γ => i ∈ optF hd Q ε h p x w γ),
            ‖optW hd Q ε h p x w η a u z_v v θ γ‖ *
              Real.exp (δ * ((footprint' L₀ x γ.1.1.2).card : ℝ))) ^ 2) +
        (∑ q : D8.Dart x,
          (∑ γ ∈ (univ : Finset (OptComp hd Q ε h p x w)).filter
              (fun γ => q ∈ optQ hd Q ε h p x w γ),
            ‖optW hd Q ε h p x w η a u z_v v θ γ‖ *
              Real.exp (δ * ((footprint' L₀ x γ.1.1.2).card : ℝ))) ^ 2) := by
    rw [Fintype.sum_sum_type]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine sum_congr rfl fun i _ => congrArg (· ^ 2) (sum_congr ?_ fun _ _ => rfl)
      ext γ
      rw [Finset.mem_filter, Finset.mem_filter]
      simp [mem_optCompFinset, footprint'_eq_union, optF]
    · refine sum_congr rfl fun q _ => congrArg (· ^ 2) (sum_congr ?_ fun _ _ => rfl)
      ext γ
      rw [Finset.mem_filter, Finset.mem_filter]
      simp [mem_optCompFinset, footprint'_eq_union, optQ]
  rw [h1, h2] at hbase
  exact hbase

open Classical in
/-- Opaque finset of all placed configurations (prevents `whnf` from unfolding `Placed` /
`D2.tables` during `change` / `rw`). -/
def placedFinset : Finset (Placed hd Q ε h p x w) := univ

lemma mem_placedFinset (z : Placed hd Q ε h p x w) :
    z ∈ placedFinset hd Q ε h p x w := by
  unfold placedFinset; exact mem_univ z

attribute [local irreducible] placedFinset

open Classical in
/-- Restricted class sum on the extended site space `Site' x`. -/
def restrict' (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t)
    (S' : Finset (Site' x)) : ℂ :=
  ∑ z ∈ (placedFinset hd Q ε h p x w).filter
      (fun z => Copies.key L₀ p x.P w z.1.2 = k ∧ sigOf L₀ p x w z.1.2 = D ∧
        footprint' L₀ x z.1.2 ⊆ S'),
    rawExact hd Q ε h p x w η a u z_v v θ z.1.2

/-- At `S' = univ`, `restrict' D k univ` equals the exact inner class sum `Copies.inner D k`. -/
theorem restrict'_univ (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t) :
    restrict' hd Q ε h p x w η a u z_v v θ D k univ =
      Copies.inner hd Q ε h p x w η a u z_v v θ D k := by
  classical
  have hr : 1 ≤ p.R := hx.1
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  obtain ⟨ePl, hePl⟩ := Occurrence.placements L₀ p x w hr hg
  rw [← Fibre.restrict_univ hd Q ε h p x w η a u z_v v θ D k]
  unfold restrict' Fibre.restrict
  symm
  refine Finset.sum_bij (fun i _ => ePl i) ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨h1, _⟩ := mem_filter.mp hi
    obtain ⟨h2, hsig⟩ := mem_filter.mp h1
    obtain ⟨_, hkey⟩ := mem_filter.mp h2
    have hk' : Copies.key L₀ p x.P w (ePl i).1.2 = k := by rw [hePl i]; exact hkey
    have hs' : sigOf L₀ p x w (ePl i).1.2 = D := by rw [hePl i]; exact hsig
    exact mem_filter.mpr ⟨mem_placedFinset hd Q ε h p x w _, hk', hs', subset_univ _⟩
  · intro i₁ _ i₂ _ he; exact ePl.injective he
  · intro z hz
    obtain ⟨_, hkey, hsig, _⟩ := mem_filter.mp hz
    refine ⟨ePl.symm z, ?_, ePl.apply_symm_apply z⟩
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩, subset_univ _⟩
    · change Copies.key L₀ p x.P w _ = k
      rw [← hePl (ePl.symm z), ePl.apply_symm_apply]; exact hkey
    · change sigOf L₀ p x w _ = D
      rw [← hePl (ePl.symm z), ePl.apply_symm_apply]; exact hsig
  · intro i _
    rw [raw_eq_rawExact hd Q ε h p x w η a u z_v v θ hx hw i, hePl i]

open Classical in
/-- Purely-required placements in class `(D, k)`. -/
def reqClass' (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t) :
    Finset (PlacedReq hd Q ε h p x w) :=
  (univ : Finset (PlacedReq hd Q ε h p x w)).filter
    (fun r => sigOf L₀ p x w r.1.1.2 = D ∧ Copies.key L₀ p x.P w r.1.1.2 = k)

lemma mem_reqClass'_iff (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t)
    (r : PlacedReq hd Q ε h p x w) :
    r ∈ reqClass' hd Q ε h p x w D k ↔
      sigOf L₀ p x w r.1.1.2 = D ∧ Copies.key L₀ p x.P w r.1.1.2 = k := by
  classical
  unfold reqClass'
  simp only [mem_filter, mem_univ, true_and]

attribute [local irreducible] reqClass'

open Classical in
/-- **Exact `HardCoreForm` representation of `restrict' D k` on `Site' x`** relative to
`optional'`, over purely-required placements `reqClass' D k`. -/
theorem restrict'_hardCoreForm (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t) :
    altOpusPI.Decomp.HardCoreForm
      (reqClass' hd Q ε h p x w D k)
      (fun r => footprint' L₀ x r.1.1.2)
      (fun r => rawExact hd Q ε h p x w η a u z_v v θ r.1.1.2)
      (optional' hd Q ε h p x w η a u z_v v θ)
      (restrict' hd Q ε h p x w η a u z_v v θ D k) := by
  intro S'
  set S := siteTime x S'
  set B := siteAvoid x S'
  set All := (placedFinset hd Q ε h p x w).filter
    (fun z => Copies.key L₀ p x.P w z.1.2 = k ∧ sigOf L₀ p x w z.1.2 = D ∧
      footprint' L₀ x z.1.2 ⊆ S')
  change ∑ z ∈ All, rawExact hd Q ε h p x w η a u z_v v θ z.1.2 = _
  have hmapsL : ∀ z ∈ All, reqClosure L₀ p x z.1.2 ∈ S.powerset := fun z hz =>
    mem_powerset.mpr ((reqClosure_subset_footprint L₀ p x z.1.2).trans
      ((footprint'_subset_iff_time_dart x L₀ z.1.2 S').mp (mem_filter.mp hz).2.2.2).1)
  have hmapsR : ∀ r ∈ (reqClass' hd Q ε h p x w D k).filter (fun r => footprint' L₀ x r.1.1.2 ⊆ S'),
      Fibre.footprint L₀ r.1.1.2 ∈ S.powerset := fun r hr =>
    mem_powerset.mpr ((footprint'_subset_iff_time_dart x L₀ r.1.1.2 S').mp (mem_filter.mp hr).2).1
  rw [← Finset.sum_fiberwise_of_maps_to hmapsL, ← Finset.sum_fiberwise_of_maps_to hmapsR]
  refine sum_congr rfl fun T hT => ?_
  have hTS : T ⊆ S := mem_powerset.mp hT
  let Q_T : Part d x.t → Bool := fun I => decide (Fibre.sites L₀ I ⊆ T)
  have hQT_inv : ∀ I J, W2.PartEquiv L₀ p I J → Q_T I = Q_T J := fun I J hIJ => by
    have hs : Fibre.sites L₀ I = Fibre.sites L₀ J := by simp only [Fibre.sites, hIJ.recd]
    simp only [Q_T, hs]
  obtain ⟨e, he⟩ := placed_split_equiv hd Q ε h p x w hx hw θ Q_T hQT_inv
  set P₁ : Finset (Placed hd Q ε h p x w) := (placedFinset hd Q ε h p x w).filter
    (fun z₁ => PureReq L₀ p x z₁.1.2 ∧ sigOf L₀ p x w z₁.1.2 = D ∧
      Copies.key L₀ p x.P w z₁.1.2 = k ∧ Fibre.footprint L₀ z₁.1.2 = T ∧
      Disjoint (matDarts x z₁.1.2) B)
  set P₂ : Finset (Placed hd Q ε h p x w) := (placedFinset hd Q ε h p x w).filter
    (fun z₂ => isOpt L₀ p x z₂.1.2 ∧ Fibre.footprint L₀ z₂.1.2 ⊆ S \ T ∧
      Disjoint (matDarts x z₂.1.2) B)
  have hrhs_T :
      (∑ r ∈ ((reqClass' hd Q ε h p x w D k).filter (fun r => footprint' L₀ x r.1.1.2 ⊆ S')).filter
          (fun r => Fibre.footprint L₀ r.1.1.2 = T),
        rawExact hd Q ε h p x w η a u z_v v θ r.1.1.2 *
          optional' hd Q ε h p x w η a u z_v v θ (S' \ footprint' L₀ x r.1.1.2)) =
      ∑ pr ∈ P₁ ×ˢ P₂,
        if Disjoint (matDarts x pr.1.1.2) (matDarts x pr.2.1.2) then
          rawExact hd Q ε h p x w η a u z_v v θ pr.1.1.2 *
            rawExact hd Q ε h p x w η a u z_v v θ pr.2.1.2
        else 0 := by
    rw [Finset.sum_product]
    refine Finset.sum_bij (fun r _ => r.1) ?_ ?_ ?_ ?_
    · intro r hr
      obtain ⟨hr1, hFT⟩ := mem_filter.mp hr
      obtain ⟨hr2, hfp'⟩ := mem_filter.mp hr1
      obtain ⟨hsig, hkey⟩ := (mem_reqClass'_iff hd Q ε h p x w D k r).mp hr2
      have hdjB := ((footprint'_subset_iff_time_dart x L₀ r.1.1.2 S').mp hfp').2
      exact mem_filter.mpr ⟨mem_placedFinset hd Q ε h p x w _, r.2, hsig, hkey, hFT, hdjB⟩
    · intro r₁ _ r₂ _ heq; exact Subtype.ext heq
    · intro z₁ hz₁
      obtain ⟨_, hp1, hsig, hkey, hFT, hdjB⟩ := mem_filter.mp hz₁
      have hfp' : footprint' L₀ x z₁.1.2 ⊆ S' :=
        (footprint'_subset_iff_time_dart x L₀ z₁.1.2 S').mpr ⟨hFT ▸ hTS, hdjB⟩
      exact ⟨⟨z₁, hp1⟩, mem_filter.mpr ⟨mem_filter.mpr
        ⟨(mem_reqClass'_iff hd Q ε h p x w D k ⟨z₁, hp1⟩).mpr ⟨hsig, hkey⟩, hfp'⟩, hFT⟩, rfl⟩
    · intro r hr
      have hFT : Fibre.footprint L₀ r.1.1.2 = T := (mem_filter.mp hr).2
      rw [optional'_eq_optGas_Zavoid, siteTime_sdiff_footprint', siteAvoid_sdiff_footprint', hFT,
        ← optional_avoid_eq_dartPartSum hd Q ε h p x w η a u z_v v θ hx hw (S \ T)
          (B ∪ matDarts x r.1.1.2), Finset.mul_sum, ← Finset.sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext z₂
      simp only [P₂, mem_filter, mem_placedFinset, mem_univ, true_and, disjoint_union_right]
      exact ⟨fun ⟨ho, hf, hB, hQ⟩ => ⟨⟨ho, hf, hB⟩, hQ.symm⟩,
        fun ⟨⟨ho, hf, hB⟩, hQ⟩ => ⟨ho, hf, hB, hQ.symm⟩⟩
  rw [hrhs_T]
  have hspl_of : ∀ z ∈ All.filter (fun z => reqClosure L₀ p x z.1.2 = T),
      Splittable hd Q ε h p x w Q_T z := by
    intro z hz
    have hreq : reqClosure L₀ p x z.1.2 = T := (mem_filter.mp hz).2
    have hprops := reqClosure_split_props L₀ p x z.1.2
    rw [hreq] at hprops
    refine ⟨hprops.2.2.2, fun I hI hQT => ?_⟩
    have hI2 : I ∈ z.1.2.filter (fun J => !Q_T J) := List.mem_filter.mpr ⟨hI, by simp [hQT]⟩
    rw [(hprops.2.2.1 I hI2).1]; decide
  refine Finset.sum_bij (fun z hz => (e ⟨z, hspl_of z hz⟩).1) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨hAll, hreq⟩ := mem_filter.mp hz
    obtain ⟨_, hkey, hsig, hfp'⟩ := mem_filter.mp hAll
    obtain ⟨hfootS, hdjB⟩ := (footprint'_subset_iff_time_dart x L₀ z.1.2 S').mp hfp'
    have hspec := he ⟨z, hspl_of z hz⟩
    dsimp only at hspec
    obtain ⟨_, hs1, hs2, hfoot_u, hdart_u⟩ := hspec
    have hprops := reqClosure_split_props L₀ p x z.1.2
    rw [hreq] at hprops
    have hfoot1 : Fibre.footprint L₀ (e ⟨z, hspl_of z hz⟩).1.1.1.2 = T := by
      rw [← footprint_of_forall2_sites hs1]; exact hprops.1
    have hpure1 : PureReq L₀ p x (e ⟨z, hspl_of z hz⟩).1.1.1.2 :=
      (pureReq_of_forall2_sites hs1).mp hprops.2.1
    have hopt2 : isOpt L₀ p x (e ⟨z, hspl_of z hz⟩).1.2.1.2 :=
      (isOpt_of_forall2_sites hs2).mp hprops.2.2.1
    have hkey1 : Copies.key L₀ p x.P w (e ⟨z, hspl_of z hz⟩).1.1.1.2 = k :=
      (key_of_sublist_opt L₀ p x w hopt2 hs1 hs2 Q_T rfl rfl).symm.trans hkey
    have hsig1 : sigOf L₀ p x w (e ⟨z, hspl_of z hz⟩).1.1.1.2 = D :=
      (sigOf_of_sublist_opt L₀ p x w hopt2 hs1 hs2 Q_T rfl rfl).symm.trans hsig
    have hdj12 := (e ⟨z, hspl_of z hz⟩).2.1
    rw [hfoot1] at hdj12
    have hfoot2 : Fibre.footprint L₀ (e ⟨z, hspl_of z hz⟩).1.2.1.2 ⊆ S \ T := fun s hs =>
      mem_sdiff.mpr ⟨hfootS (hfoot_u.symm ▸ mem_union_right _ hs),
        fun hsT => disjoint_left.mp hdj12 hsT hs⟩
    rw [hdart_u, disjoint_union_left] at hdjB
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_placedFinset hd Q ε h p x w _, hpure1, hsig1, hkey1, hfoot1, hdjB.1⟩,
      mem_filter.mpr ⟨mem_placedFinset hd Q ε h p x w _, hopt2, hfoot2, hdjB.2⟩⟩
  · intro z₁ hz₁ z₂ hz₂ heq
    exact congrArg Subtype.val (e.injective (Subtype.ext heq))
  · intro ⟨z₁, z₂⟩ hpr
    obtain ⟨hz₁, hz₂⟩ := mem_product.mp hpr
    obtain ⟨_, hp1, hsig1, hkey1, hfoot1, hdjB1⟩ := mem_filter.mp hz₁
    obtain ⟨_, ho2, hfoot2, hdjB2⟩ := mem_filter.mp hz₂
    have hmg : Mergeable hd Q ε h p x w Q_T z₁ z₂ := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hfoot1]
        exact disjoint_left.mpr fun s hsT hs2 => (mem_sdiff.mp (hfoot2 hs2)).2 hsT
      · intro I hI
        exact decide_eq_true (hfoot1 ▸ (footprint_subset_iff L₀ z₁.1.2 _).mp Subset.rfl I hI)
      · intro I hI
        refine ⟨decide_eq_false fun hsub => ?_, by rw [(ho2 I hI).1]; decide⟩
        obtain ⟨s, hs⟩ := sites_nonempty L₀ I
        exact (mem_sdiff.mp (hfoot2 ((mem_footprint_iff L₀ z₂.1.2 s).mpr ⟨I, hI, hs⟩))).2 (hsub hs)
    let z := e.symm ⟨(z₁, z₂), hmg⟩
    have hspec := he z
    rw [e.apply_symm_apply] at hspec
    dsimp only at hspec
    obtain ⟨_, hs1, hs2, hfoot_u, hdart_u⟩ := hspec
    have hfootS : Fibre.footprint L₀ z.1.1.2 ⊆ S := by
      rw [hfoot_u, hfoot1]; exact union_subset hTS (hfoot2.trans sdiff_subset)
    have hdjB : Disjoint (matDarts x z.1.1.2) B := by
      rw [hdart_u]; exact disjoint_union_left.mpr ⟨hdjB1, hdjB2⟩
    have hfp' : footprint' L₀ x z.1.1.2 ⊆ S' :=
      (footprint'_subset_iff_time_dart x L₀ z.1.1.2 S').mpr ⟨hfootS, hdjB⟩
    have hkey : Copies.key L₀ p x.P w z.1.1.2 = k :=
      (key_of_sublist_opt L₀ p x w ho2 hs1 hs2 Q_T rfl rfl).trans hkey1
    have hsig : sigOf L₀ p x w z.1.1.2 = D :=
      (sigOf_of_sublist_opt L₀ p x w ho2 hs1 hs2 Q_T rfl rfl).trans hsig1
    have hreq : reqClosure L₀ p x z.1.1.2 = T := by
      refine reqClosure_eq_of_split L₀ p x z.1.1.2 T
        ((footprint_of_forall2_sites hs1).trans hfoot1)
        ((pureReq_of_forall2_sites hs1).mpr hp1)
        ((isOpt_of_forall2_sites hs2).mpr ho2) ?_
      rw [footprint_of_forall2_sites hs2]
      exact disjoint_left.mpr fun s hsT hs2 => (mem_sdiff.mp (hfoot2 hs2)).2 hsT
    exact ⟨z.1, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_placedFinset hd Q ε h p x w _, hkey, hsig, hfp'⟩, hreq⟩,
      congrArg Subtype.val (e.apply_symm_apply ⟨(z₁, z₂), hmg⟩)⟩
  · intro z hz
    have hspec := he ⟨z, hspl_of z hz⟩
    dsimp only at hspec
    obtain ⟨hperm, hs1, hs2, _, _⟩ := hspec
    have hreq : reqClosure L₀ p x z.1.2 = T := (mem_filter.mp hz).2
    have hprops := reqClosure_split_props L₀ p x z.1.2
    rw [hreq] at hprops
    have hopt2 : isOpt L₀ p x (e ⟨z, hspl_of z hz⟩).1.2.1.2 :=
      (isOpt_of_forall2_sites hs2).mp hprops.2.2.1
    exact rawExact_mul_of_perm_darts hd Q ε h p x w η a u z_v v θ hopt2 hperm hs1 hs2

/-- **Unconditional `Connected.cost` upper bound on `Site' x`**: zero `hα`, zero `P2`, zero
`2 ^ |matDarts|`! -/
theorem cost_restrict'_le_placedReq (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t) (δ : ℝ) :
    Connected.cost (optional' hd Q ε h p x w η a u z_v v θ)
        (restrict' hd Q ε h p x w η a u z_v v θ D k) δ ≤
      ∑ r ∈ reqClass' hd Q ε h p x w D k,
        ‖rawExact hd Q ε h p x w η a u z_v v θ r.1.1.2‖ *
          Real.exp (δ * ((footprint' L₀ x r.1.1.2).card : ℝ)) :=
  altOpusPI.Decomp.cost_le_hardcore
    (optional'_empty hd Q ε h p x w η a u z_v v θ)
    (restrict'_hardCoreForm hd Q ε h p x w η a u z_v v θ hx hw D k) δ

/-- **Signed class-sum bound on `Site' x`** (replaces `Fibre.signed_bound` for `Site' x`). -/
theorem signed_bound' (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    {δ : ℝ} (hδ : 0 < δ) (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t) :
    ‖Copies.normalized hd Q ε h p x w η a u z_v v θ D k‖ ≤
      Real.exp (Connected.exponent (optional' hd Q ε h p x w η a u z_v v θ) δ) *
        (Connected.cost (optional' hd Q ε h p x w η a u z_v v θ)
          (restrict' hd Q ε h p x w η a u z_v v θ D k) δ /
            Witness.wt (permBare x.P w) (D0.base0 hd ε h) (KBDTol.ρ (D0.tolerance hd ε h)) D) := by
  have hp := Witness.price (permBare x.P w) (zero_lt_one.trans_le (D0.base0_ge hd ε h))
    (D0.tolerance_pos hd ε h).2.2.2.2.1 D
  rw [Copies.normalized, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp,
    ← restrict'_univ hd Q ε h p x w η a u z_v v θ hx hw D k, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (Connected.estimate (optional' hd Q ε h p x w η a u z_v v θ)
      (restrict' hd Q ε h p x w η a u z_v v θ D k)
      (optional'_empty hd Q ε h p x w η a u z_v v θ) hδ) hp.le

end SiteGasCore

/-! ## 3. Fast `Fin`-indexed `altCore.FineSys` builder on `Site' x` -/

section SiteFineSys
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (u : U3) (z_v v : ℂ) (θ : Fin x.t → Fin m)

local notation "L₀" => (plan hd Q ε h)

/-- Number of realized canonical required components at `(w, η)` (opaque index bound). -/
def reqCompCount : ℕ := (allReqComps hd Q ε h p x w η).toList.length

/-- Canonical component at index `j : Fin (reqCompCount ...)`. -/
def reqCompVal (j : Fin (reqCompCount hd Q ε h p x w η)) : CanonComp d x.t :=
  (allReqComps hd Q ε h p x w η).toList.get j

lemma reqCompVal_mem (j : Fin (reqCompCount hd Q ε h p x w η)) :
    reqCompVal hd Q ε h p x w η j ∈ allReqComps hd Q ε h p x w η :=
  mem_toList.mp (List.get_mem _ j)

lemma reqCompVal_injective : Function.Injective (reqCompVal hd Q ε h p x w η) := by
  intro j₁ j₂ he
  have hnd : (allReqComps hd Q ε h p x w η).toList.Nodup := nodup_toList _
  exact (List.Nodup.get_inj_iff hnd).mp he

lemma exists_reqCompVal_eq {c : CanonComp d x.t} (hc : c ∈ allReqComps hd Q ε h p x w η) :
    ∃ j : Fin (reqCompCount hd Q ε h p x w η), reqCompVal hd Q ε h p x w η j = c :=
  List.mem_iff_get.mp (mem_toList.mpr hc)

lemma sum_reqCompVal_eq (f : CanonComp d x.t → ℝ) :
    (∑ j : Fin (reqCompCount hd Q ε h p x w η), f (reqCompVal hd Q ε h p x w η j)) =
      ∑ γ ∈ allReqComps hd Q ε h p x w η, f γ := by
  refine Finset.sum_bij (fun j _ => reqCompVal hd Q ε h p x w η j)
    (fun j _ => reqCompVal_mem hd Q ε h p x w η j)
    (fun _ _ _ _ he => reqCompVal_injective hd Q ε h p x w η he)
    (fun c hc => let ⟨j, hj⟩ := exists_reqCompVal_eq hd Q ε h p x w η hc; ⟨j, mem_univ j, hj⟩)
    (fun _ _ => rfl)

/-- Lift a subset `S ⊆ allReqComps` to `Finset (Fin (reqCompCount ...))` by filtering. -/
def liftToIdx (S : Finset (CanonComp d x.t)) : Finset (Fin (reqCompCount hd Q ε h p x w η)) := by
  classical
  exact univ.filter fun j => reqCompVal hd Q ε h p x w η j ∈ S

lemma mem_liftToIdx_iff (S : Finset (CanonComp d x.t))
    (j : Fin (reqCompCount hd Q ε h p x w η)) :
    j ∈ liftToIdx hd Q ε h p x w η S ↔ reqCompVal hd Q ε h p x w η j ∈ S := by
  classical
  simp [liftToIdx]

open Classical in
lemma liftToIdx_image_val {S : Finset (CanonComp d x.t)}
    (hS : S ⊆ allReqComps hd Q ε h p x w η) :
    (liftToIdx hd Q ε h p x w η S).image (reqCompVal hd Q ε h p x w η) = S := by
  ext c
  simp only [mem_image, mem_liftToIdx_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact hj
  · intro hc
    obtain ⟨j, hj⟩ := exists_reqCompVal_eq hd Q ε h p x w η (hS hc)
    exact ⟨j, hj.symm ▸ hc, hj⟩

open Classical in
lemma prod_liftToIdx {S : Finset (CanonComp d x.t)} (hS : S ⊆ allReqComps hd Q ε h p x w η)
    (f : CanonComp d x.t → ℝ) :
    (∏ j ∈ liftToIdx hd Q ε h p x w η S, f (reqCompVal hd Q ε h p x w η j)) =
      ∏ γ ∈ S, f γ := by
  conv_rhs => rw [← liftToIdx_image_val hd Q ε h p x w η hS]
  exact (Finset.prod_image (f := f) (g := reqCompVal hd Q ε h p x w η) fun _ _ _ _ he =>
    reqCompVal_injective hd Q ε h p x w η he).symm

lemma mkComp_subset_allReqComps (r : PlacedReq hd Q ε h p x w)
    {f : ChoiceMap hd Q ε h p x w r} (hf : f ∈ validChoices hd Q ε h p x w η r) :
    mkComp hd Q ε h p x w r f ⊆ allReqComps hd Q ε h p x w η := by
  classical
  intro c hc
  rw [mem_allReqComps_iff]
  exact ⟨r, f, (mem_filter.mp hf).2, hc⟩

attribute [local irreducible] allReqComps validChoices reqCompCount reqCompVal liftToIdx

/-- Realized `Fin`-indexed component configurations of class `(D, k)`. -/
def siteCls (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t) :
    Finset (Finset (Fin (reqCompCount hd Q ε h p x w η))) :=
  (reqClass' hd Q ε h p x w D k).biUnion fun r =>
    (validChoices hd Q ε h p x w η r).image fun f =>
      liftToIdx hd Q ε h p x w η (mkComp hd Q ε h p x w r f)

lemma mem_siteCls_iff (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t)
    (ρ : Finset (Fin (reqCompCount hd Q ε h p x w η))) :
    ρ ∈ siteCls hd Q ε h p x w η D k ↔
      ∃ r ∈ reqClass' hd Q ε h p x w D k, ∃ f ∈ validChoices hd Q ε h p x w η r,
        liftToIdx hd Q ε h p x w η (mkComp hd Q ε h p x w r f) = ρ := by
  unfold siteCls
  simp only [mem_biUnion, mem_image]

open Classical in
private lemma sum_siteCls_eq (hx : OK (L₀).K ε p x)
    (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t)
    (g : Finset (Fin (reqCompCount hd Q ε h p x w η)) → ℝ) :
    ∑ ρ ∈ siteCls hd Q ε h p x w η D k, g ρ =
      ∑ r ∈ reqClass' hd Q ε h p x w D k, ∑ f ∈ validChoices hd Q ε h p x w η r,
        g (liftToIdx hd Q ε h p x w η (mkComp hd Q ε h p x w r f)) := by
  unfold siteCls
  rw [Finset.sum_biUnion]
  · refine sum_congr rfl fun r _ => ?_
    refine Finset.sum_image fun f₁ hf₁ f₂ hf₂ he => ?_
    have himg := congrArg (fun S => S.image (reqCompVal hd Q ε h p x w η)) he
    rw [liftToIdx_image_val hd Q ε h p x w η (mkComp_subset_allReqComps hd Q ε h p x w η r hf₁),
      liftToIdx_image_val hd Q ε h p x w η (mkComp_subset_allReqComps hd Q ε h p x w η r hf₂)]
      at himg
    exact eq_of_heq (Sigma.mk.inj (mkComp_injective hd Q ε h p x w hx himg)).2
  · intro r₁ _ r₂ _ hne
    refine Finset.disjoint_left.mpr fun ρ hρ₁ hρ₂ => ?_
    obtain ⟨f₁, hf₁, h1⟩ := mem_image.mp hρ₁
    obtain ⟨f₂, hf₂, h2⟩ := mem_image.mp hρ₂
    have himg := congrArg (fun S => S.image (reqCompVal hd Q ε h p x w η)) (h1.trans h2.symm)
    rw [liftToIdx_image_val hd Q ε h p x w η (mkComp_subset_allReqComps hd Q ε h p x w η r₁ hf₁),
      liftToIdx_image_val hd Q ε h p x w η (mkComp_subset_allReqComps hd Q ε h p x w η r₂ hf₂)]
      at himg
    exact hne (congrArg Sigma.fst (mkComp_injective hd Q ε h p x w hx himg))

attribute [local irreducible] siteCls

private lemma siteCls_cls_sep (hx : OK (L₀).K ε p x)
    (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t)
    {ρ : Finset (Fin (reqCompCount hd Q ε h p x w η))}
    (hρ : ρ ∈ siteCls hd Q ε h p x w η D k)
    {j₁ j₂ : Fin (reqCompCount hd Q ε h p x w η)} (hj₁ : j₁ ∈ ρ) (hj₂ : j₂ ∈ ρ)
    (hne : j₁ ≠ j₂) :
    Disjoint (compMarks x w (reqCompVal hd Q ε h p x w η j₁))
      (compMarks x w (reqCompVal hd Q ε h p x w η j₂)) ∧
    Disjoint (compSig x w (reqCompVal hd Q ε h p x w η j₁))
      (compSig x w (reqCompVal hd Q ε h p x w η j₂)) := by
  obtain ⟨r, _, f, _, rfl⟩ := (mem_siteCls_iff hd Q ε h p x w η D k ρ).mp hρ
  exact mkComp_sep hd Q ε h p x w hx r f
    ((mem_liftToIdx_iff hd Q ε h p x w η _ j₁).mp hj₁)
    ((mem_liftToIdx_iff hd Q ε h p x w η _ j₂).mp hj₂)
    (fun he => hne (reqCompVal_injective hd Q ε h p x w η he))

private lemma siteCls_cls_sig (hx : OK (L₀).K ε p x)
    (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t)
    {ρ : Finset (Fin (reqCompCount hd Q ε h p x w η))}
    (hρ : ρ ∈ siteCls hd Q ε h p x w η D k) :
    D.val = ρ.biUnion (fun j => compSig x w (reqCompVal hd Q ε h p x w η j)) := by
  obtain ⟨r, hr, f, hf, rfl⟩ := (mem_siteCls_iff hd Q ε h p x w η D k ρ).mp hρ
  have hsigD := ((mem_reqClass'_iff hd Q ε h p x w D k r).mp hr).1
  rw [← hsigD, mkComp_sig hd Q ε h p x w hx r f]
  ext n
  simp only [mem_biUnion, mem_liftToIdx_iff]
  exact ⟨fun ⟨c, hc, hn⟩ =>
      let ⟨j, hj⟩ := exists_reqCompVal_eq hd Q ε h p x w η
        (mkComp_subset_allReqComps hd Q ε h p x w η r hf hc)
      ⟨j, hj.symm ▸ hc, hj.symm ▸ hn⟩,
    fun ⟨j, hj, hn⟩ => ⟨reqCompVal hd Q ε h p x w η j, hj, hn⟩⟩

private lemma siteCls_cls_allows (hx : OK (L₀).K ε p x)
    (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t)
    {ρ : Finset (Fin (reqCompCount hd Q ε h p x w η))}
    (hρ : ρ ∈ siteCls hd Q ε h p x w η D k) (J : Finset (Fin x.t)) :
    Copies.Allows x.P w k J ↔
      ρ.biUnion (fun j => compSingles x w (reqCompVal hd Q ε h p x w η j)) ⊆ J ∧
      J ⊆ ρ.biUnion (fun j => compMarks x w (reqCompVal hd Q ε h p x w η j)) := by
  obtain ⟨r, hr, f, hf, rfl⟩ := (mem_siteCls_iff hd Q ε h p x w η D k ρ).mp hρ
  have hkey := ((mem_reqClass'_iff hd Q ε h p x w D k r).mp hr).2
  rw [← hkey, mkComp_allows hd Q ε h p x w hx r f J]
  have hsub := mkComp_subset_allReqComps hd Q ε h p x w η r hf
  have hb1 : (liftToIdx hd Q ε h p x w η (mkComp hd Q ε h p x w r f)).biUnion
      (fun j => compSingles x w (reqCompVal hd Q ε h p x w η j)) =
      (mkComp hd Q ε h p x w r f).biUnion (compSingles x w) := by
    ext t; simp only [mem_biUnion, mem_liftToIdx_iff]
    exact ⟨fun ⟨j, hj, ht⟩ => ⟨reqCompVal hd Q ε h p x w η j, hj, ht⟩,
      fun ⟨c, hc, ht⟩ => let ⟨j, hj⟩ := exists_reqCompVal_eq hd Q ε h p x w η (hsub hc)
        ⟨j, hj.symm ▸ hc, hj.symm ▸ ht⟩⟩
  have hb2 : (liftToIdx hd Q ε h p x w η (mkComp hd Q ε h p x w r f)).biUnion
      (fun j => compMarks x w (reqCompVal hd Q ε h p x w η j)) =
      (mkComp hd Q ε h p x w r f).biUnion (compMarks x w) := by
    ext t; simp only [mem_biUnion, mem_liftToIdx_iff]
    exact ⟨fun ⟨j, hj, ht⟩ => ⟨reqCompVal hd Q ε h p x w η j, hj, ht⟩,
      fun ⟨c, hc, ht⟩ => let ⟨j, hj⟩ := exists_reqCompVal_eq hd Q ε h p x w η (hsub hc)
        ⟨j, hj.symm ▸ hc, hj.symm ▸ ht⟩⟩
  rw [hb1, hb2]

open Classical in
private lemma siteCls_cls_key (hx : OK (L₀).K ε p x)
    (D : Witness.Sig (permBare x.P w)) (k k' : Copies.Key d x.t)
    {ρ : Finset (Fin (reqCompCount hd Q ε h p x w η))}
    (hρ : ρ ∈ siteCls hd Q ε h p x w η D k)
    (hρ' : ρ ∈ siteCls hd Q ε h p x w η D k') : k = k' := by
  obtain ⟨r₁, hr₁, f₁, hf₁, h1⟩ := (mem_siteCls_iff hd Q ε h p x w η D k ρ).mp hρ
  obtain ⟨r₂, hr₂, f₂, hf₂, h2⟩ := (mem_siteCls_iff hd Q ε h p x w η D k' ρ).mp hρ'
  have hcomp_eq : mkComp hd Q ε h p x w r₁ f₁ = mkComp hd Q ε h p x w r₂ f₂ := by
    have himg := congrArg (fun S => S.image (reqCompVal hd Q ε h p x w η)) (h1.trans h2.symm)
    rw [liftToIdx_image_val hd Q ε h p x w η (mkComp_subset_allReqComps hd Q ε h p x w η r₁ hf₁),
      liftToIdx_image_val hd Q ε h p x w η (mkComp_subset_allReqComps hd Q ε h p x w η r₂ hf₂)]
      at himg
    exact himg
  have hr_eq : r₁ = r₂ := congrArg Sigma.fst (mkComp_injective hd Q ε h p x w hx hcomp_eq)
  rw [← ((mem_reqClass'_iff hd Q ε h p x w D k r₁).mp hr₁).2,
    ← ((mem_reqClass'_iff hd Q ε h p x w D k' r₂).mp hr₂).2, hr_eq]

private lemma siteCls_dom (hx : OK (L₀).K ε p x) (hw : x.P.live w) (δ : ℝ)
    (partW : CanonPart d x.t → ℝ) (edgeW : P7.Entry d → CanonPart d x.t → ℝ)
    (hdom : ∀ r : PlacedReq hd Q ε h p x w,
      ‖rawExact hd Q ε h p x w η a u z_v v θ r.1.1.2‖ *
          Real.exp (δ * ((footprint' L₀ x r.1.1.2).card : ℝ)) ≤
        ∑ f ∈ validChoices hd Q ε h p x w η r,
          ∏ i : Fin r.1.1.2.length, nodeWeight partW edgeW (mkNode hd Q ε h p x w r f i))
    (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t) :
    Connected.cost (optional' hd Q ε h p x w η a u z_v v θ)
        (restrict' hd Q ε h p x w η a u z_v v θ D k) δ ≤
      ∑ ρ ∈ siteCls hd Q ε h p x w η D k,
        ∏ j ∈ ρ, compWeight partW edgeW (reqCompVal hd Q ε h p x w η j) := by
  refine (cost_restrict'_le_placedReq hd Q ε h p x w η a u z_v v θ hx hw D k δ).trans ?_
  rw [sum_siteCls_eq hd Q ε h p x w η hx D k]
  refine sum_le_sum fun r _ => (hdom r).trans_eq ?_
  refine sum_congr rfl fun f hf => ?_
  rw [prod_liftToIdx hd Q ε h p x w η (mkComp_subset_allReqComps hd Q ε h p x w η r hf),
    mkComp_prod hd Q ε h p x w hx partW edgeW r f]

/-- **`altCore.FineSys` on `Site' x`**: uses `Γ = Fin (reqCompCount ...)` and requires ZERO `hα`
and ZERO `2 ^ |matDarts|`! -/
def mkSiteFineSys (hx : OK (L₀).K ε p x) (hw : x.P.live w) (δ : ℝ)
    (partW : CanonPart d x.t → ℝ) (edgeW : P7.Entry d → CanonPart d x.t → ℝ)
    (hpW : ∀ u, 0 ≤ partW u) (heW : ∀ e t, 0 ≤ edgeW e t)
    (hdom : ∀ r : PlacedReq hd Q ε h p x w,
      ‖rawExact hd Q ε h p x w η a u z_v v θ r.1.1.2‖ *
          Real.exp (δ * ((footprint' L₀ x r.1.1.2).card : ℝ)) ≤
        ∑ f ∈ validChoices hd Q ε h p x w η r,
          ∏ i : Fin r.1.1.2.length, nodeWeight partW edgeW (mkNode hd Q ε h p x w r f i)) :
    altCore.FineSys x.P w
      (optional' hd Q ε h p x w η a u z_v v θ)
      (restrict' hd Q ε h p x w η a u z_v v θ) δ where
  Γ := Fin (reqCompCount hd Q ε h p x w η)
  fin := inferInstance
  deq := inferInstance
  marks := fun j => compMarks x w (reqCompVal hd Q ε h p x w η j)
  singles := fun j => compSingles x w (reqCompVal hd Q ε h p x w η j)
  sig := fun j => compSig x w (reqCompVal hd Q ε h p x w η j)
  W := fun j => compWeight partW edgeW (reqCompVal hd Q ε h p x w η j)
  W_nonneg := fun j => compWeight_nonneg hpW heW (reqCompVal hd Q ε h p x w η j)
  singles_sub := fun j => compSingles_sub x w (reqCompVal hd Q ε h p x w η j)
  cls := siteCls hd Q ε h p x w η
  cls_sep := fun D k _ hρ _ hj₁ _ hj₂ hne =>
    siteCls_cls_sep hd Q ε h p x w η hx D k hρ hj₁ hj₂ hne
  cls_sig := fun D k _ hρ => siteCls_cls_sig hd Q ε h p x w η hx D k hρ
  cls_allows := fun D k _ hρ J => siteCls_cls_allows hd Q ε h p x w η hx D k hρ J
  cls_key := fun D k k' _ hρ hρ' => siteCls_cls_key hd Q ε h p x w η hx D k k' hρ hρ'
  dom := fun D k => siteCls_dom hd Q ε h p x w η a u z_v v θ hx hw δ partW edgeW hdom D k

theorem mkSiteFineSys_unmarked (hx : OK (L₀).K ε p x) (hw : x.P.live w) (δ : ℝ)
    (partW : CanonPart d x.t → ℝ) (edgeW : P7.Entry d → CanonPart d x.t → ℝ)
    (hpW : ∀ u, 0 ≤ partW u) (heW : ∀ e t, 0 ≤ edgeW e t)
    (hdom : ∀ r : PlacedReq hd Q ε h p x w,
      ‖rawExact hd Q ε h p x w η a u z_v v θ r.1.1.2‖ *
          Real.exp (δ * ((footprint' L₀ x r.1.1.2).card : ℝ)) ≤
        ∑ f ∈ validChoices hd Q ε h p x w η r,
          ∏ i : Fin r.1.1.2.length, nodeWeight partW edgeW (mkNode hd Q ε h p x w r f i))
    (c : ℝ) :
    (mkSiteFineSys hd Q ε h p x w η a u z_v v θ hx hw δ partW edgeW hpW heW hdom).unmarked c =
      ∑ γ ∈ allReqComps hd Q ε h p x w η,
        if compSingles x w γ = ∅ then
          compWeight partW edgeW γ * c ^ (compSig x w γ).card
        else 0 :=
  sum_reqCompVal_eq hd Q ε h p x w η fun γ =>
    if compSingles x w γ = ∅ then compWeight partW edgeW γ * c ^ (compSig x w γ).card else 0

theorem mkSiteFineSys_markedAt_le (hx : OK (L₀).K ε p x) (hw : x.P.live w) (δ : ℝ)
    (partW : CanonPart d x.t → ℝ) (edgeW : P7.Entry d → CanonPart d x.t → ℝ)
    (hpW : ∀ u, 0 ≤ partW u) (heW : ∀ e t, 0 ≤ edgeW e t)
    (hdom : ∀ r : PlacedReq hd Q ε h p x w,
      ‖rawExact hd Q ε h p x w η a u z_v v θ r.1.1.2‖ *
          Real.exp (δ * ((footprint' L₀ x r.1.1.2).card : ℝ)) ≤
        ∑ f ∈ validChoices hd Q ε h p x w η r,
          ∏ i : Fin r.1.1.2.length, nodeWeight partW edgeW (mkNode hd Q ε h p x w r f i))
    {c : ℝ} (hc : 0 ≤ c) (j : Fin x.t) :
    (mkSiteFineSys hd Q ε h p x w η a u z_v v θ hx hw δ partW edgeW hpW heW hdom).markedAt c j ≤
      ∑ γ ∈ (allReqComps hd Q ε h p x w η).filter (fun γ => j ∈ compMarks x w γ),
        compWeight partW edgeW γ * c ^ (compSig x w γ).card *
          (2 : ℝ) ^ (compMarks x w γ \ compSingles x w γ).card := by
  classical
  change (∑ γ : Fin (reqCompCount hd Q ε h p x w η),
    ∑ A : Finset (Fin x.t),
      if j ∈ A ∧ compSingles x w (reqCompVal hd Q ε h p x w η γ) ⊆ A ∧
          A ⊆ compMarks x w (reqCompVal hd Q ε h p x w η γ) then
        compWeight partW edgeW (reqCompVal hd Q ε h p x w η γ) *
          c ^ (compSig x w (reqCompVal hd Q ε h p x w η γ)).card else 0) ≤ _
  rw [sum_reqCompVal_eq hd Q ε h p x w η (fun γ =>
    ∑ A : Finset (Fin x.t),
      if j ∈ A ∧ compSingles x w γ ⊆ A ∧ A ⊆ compMarks x w γ then
        compWeight partW edgeW γ * c ^ (compSig x w γ).card else 0),
    Finset.sum_filter]
  refine sum_le_sum fun γ _ => ?_
  by_cases hj : j ∈ compMarks x w γ
  · rw [if_pos hj, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (compWeight_nonneg hpW heW γ) (pow_nonneg hc _))
    have hsub : (univ.filter (fun A : Finset (Fin x.t) =>
        j ∈ A ∧ compSingles x w γ ⊆ A ∧ A ⊆ compMarks x w γ)).image
          (fun A => A \ compSingles x w γ) ⊆
        (compMarks x w γ \ compSingles x w γ).powerset := by
      intro B hB
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
      exact mem_powerset.mpr (sdiff_subset_sdiff (mem_filter.mp hA).2.2.2 Subset.rfl)
    have hinj : Set.InjOn (fun A : Finset (Fin x.t) => A \ compSingles x w γ)
        ((univ.filter (fun A : Finset (Fin x.t) =>
          j ∈ A ∧ compSingles x w γ ⊆ A ∧ A ⊆ compMarks x w γ)) : Set (Finset (Fin x.t))) := by
      intro A₁ hA₁ A₂ hA₂ he
      dsimp only at he
      rw [← sdiff_union_of_subset (mem_filter.mp hA₁).2.2.1,
        ← sdiff_union_of_subset (mem_filter.mp hA₂).2.2.1, he]
    have hcard : (univ.filter (fun A : Finset (Fin x.t) =>
        j ∈ A ∧ compSingles x w γ ⊆ A ∧ A ⊆ compMarks x w γ)).card ≤
        2 ^ (compMarks x w γ \ compSingles x w γ).card := by
      rw [← card_image_of_injOn hinj]
      exact (card_le_card hsub).trans_eq (card_powerset _)
    exact_mod_cast hcard
  · rw [if_neg hj]
    exact le_of_eq (sum_eq_zero fun A _ => if_neg fun hc' => hj (hc'.2.2 hc'.1))

end SiteFineSys

/-! ## 4. Direct assembly of `SCB25.KBDBody` (`P16.KbdGoal`) from `Site' x` -/

section KbdSiteAssembly
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)

local notation "L₀" => (plan hd Q ε h)
local notation "E₀" => (P16K.scoreE hd Q ε h p x)

/-- General B26 score for an arbitrary `Predict.Units` `eu` (reduces to `P16K.scoreE` by `rfl`
at `eu = altAgy.euStatic`). -/
def scoreEOf (eu : Predict.Units hd Q ε h p x) :
    Word d x.t → D6.Sample L₀ p x → D7.Cover L₀ p x → ℝ :=
  SCB25.scoreB26 (D6.Grid L₀ p x) x.P (D6.hidden x L₀ p) (Predict.pay hd Q ε h p x eu)
    (D0.obstacle hd ε)

/-- **Site-extended component core** for an arbitrary `eu : Predict.Units` (squared form at
Schur budget `2 (C ρu)² schurM ℰ`, working directly on `Site' x` with zero `P2`/`hα` requirement). -/
def SiteFineCoreOf (eu : Predict.Units hd Q ε h p x) (C : ℝ) : Prop :=
  (L₀).block.g < x.t → x.t < x.P.S.card →
  (∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0) →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (L₀).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (L₀).K.ν →
  ∀ v ∈ InterpLog.tube (L₀).K.rv,
  ∃ r : Predict.Input hd Q ε h p x,
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample L₀ p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ a : D7.Cover L₀ p x,
  ∀ θ : Fin x.t → Fin m,
  ∃ (δ : ℝ) (_hδ : 0 < δ)
    (partW : CanonPart d x.t → ℝ) (edgeW : P7.Entry d → CanonPart d x.t → ℝ)
    (_hpW : ∀ u, 0 ≤ partW u) (_heW : ∀ e t, 0 ≤ edgeW e t),
    (∀ r₀ : PlacedReq hd Q ε h p x w,
      ‖rawExact hd Q ε h p x w η a u z v θ r₀.1.1.2‖ *
          Real.exp (δ * ((footprint' L₀ x r₀.1.1.2).card : ℝ)) ≤
        ∑ f ∈ validChoices hd Q ε h p x w η r₀,
          ∏ i : Fin r₀.1.1.2.length, nodeWeight partW edgeW (mkNode hd Q ε h p x w r₀ f i)) ∧
    (Connected.exponent (optional' hd Q ε h p x w η a u z v θ) δ +
        (∑ γ ∈ allReqComps hd Q ε h p x w η,
          if compSingles x w γ = ∅ then
            compWeight partW edgeW γ * altCore.cperm hd ε h ^ (compSig x w γ).card
          else 0) ≤
      P16.linear (Predict.play hd Q ε h p x eu r
          (Score.view hd Q ε h p x η) a u z v) w +
        (D0.tolerance hd ε h).χ * scoreEOf hd Q ε h p x eu w η a / 2 +
        Real.log (D0.base0 hd ε h)) ∧
    (∑ j : Fin x.t,
      (∑ γ ∈ (allReqComps hd Q ε h p x w η).filter (fun γ => j ∈ compMarks x w γ),
        compWeight partW edgeW γ * altCore.cperm hd ε h ^ (compSig x w γ).card *
          (2 : ℝ) ^ (compMarks x w γ \ compSingles x w γ).card) ^ 2 ≤
      2 * (C * (L₀).K.ρu) ^ 2 * P16K.P4R.schurM hd ε h * scoreEOf hd Q ε h p x eu w η a)

/-- Specialization of `SiteFineCoreOf` to `altAgy.euStatic`. -/
abbrev SiteFineCore (C : ℝ) : Prop :=
  SiteFineCoreOf hd Q ε h p x (altAgy.euStatic hd Q ε h p x) C

/-- **Direct `out.kbd` (`SCB25.KBDBody`) from `(T2)` at `C` and `SiteFineCoreOf eu C`** for any
nonneg paid `eu : Predict.Units`: completely bypasses `P16K.P2` (`hα` / `DartLoad`) via
`optional'`/`restrict'` on `Site' x`. -/
theorem kbd_of_siteFineCoreOf (hx : OK (L₀).K ε p x)
    (eu : Predict.Units hd Q ε h p x)
    (heu_nn : Predict.Nonneg hd Q ε h p x eu)
    (heu_paid : 1 ≤ x.t → Predict.Paid hd Q ε h p x eu)
    {C : ℝ}
    (hT2 : D0.tube hd ε h ≤ altAgyR2.tubeR2 hd ε h C (altAgyR2.G_R2 hd ε))
    (hc : SiteFineCoreOf hd Q ε h p x eu C) :
    KBDBody hd x.P Q (make hd Q ε h p x).kit.model.base.phiAt
      (L₀).K.ρu (L₀).K.ν (L₀).K.rv (L₀).K.CB x.n x.T := by
  by_cases ht : x.t ≤ (L₀).block.g
  · exact Short.kbd_short hd Q ε h p x hx ht
  by_cases hn : x.P.S.card ≤ x.t
  · exact kbd_long hd Q ε h p x hx hn
  by_cases hm : ∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0
  · intro u hu z hz v hv
    by_cases hz' : z = 0
    · subst z; exact zero_cost_bound hd Q ε h p x hx u hv
    by_cases hu' : u = 0
    · subst u; exact zero_input_bound hd Q ε h p x hx z hv
    obtain ⟨r, hr⟩ := hc (lt_of_not_ge ht) (lt_of_not_ge hn) hm u hu' hu z hz' hz v hv
    have ht1 : 1 ≤ x.t := by omega
    have hconst := altAgyR2.constR2_of_tube hd ε h Q (altAgyR2.G_R2 hd ε) hT2 (C := C)
    have hB := zero_lt_one.trans_le (D0.base0_ge hd ε h)
    have hρ := (D0.tolerance_pos hd ε h).2.2.2.2.1
    refine altAgyR2.square_of_live_indep hd Q ε h p x hx hu hz hv
      eu r heu_nn (heu_paid ht1) ?_
    intro w hw hmask η hη a θ D
    obtain ⟨δ, hδ, partW, edgeW, hpW, heW, hdom, hR5, hsq⟩ := hr w hw hmask η hη a θ
    let S := mkSiteFineSys hd Q ε h p x w η a u z v θ hx hw δ partW edgeW hpW heW hdom
    have hE0 : 0 ≤ scoreEOf hd Q ε h p x eu w η a :=
      zero_le_one.trans (SCB25.scoreB26_ge_one (D6.Grid L₀ p x) x.P (D6.hidden x L₀ p)
        (Predict.pay hd Q ε h p x eu) (fun w _ _ a => heu_nn w a _)
        (show (1 : ℝ) ≤ D0.obstacle hd ε by
          unfold D0.obstacle; linarith [Nat.cast_nonneg (α := ℝ) (D0.padding hd ε)]) w η a)
    have hR5' : Connected.exponent (optional' hd Q ε h p x w η a u z v θ) δ +
        S.unmarked (altCore.cperm hd ε h) ≤
        P16.linear (Predict.play hd Q ε h p x eu r
          (Score.view hd Q ε h p x η) a u z v) w +
          (D0.tolerance hd ε h).χ * scoreEOf hd Q ε h p x eu w η a / 2 +
          Real.log (D0.base0 hd ε h) := by
      rw [mkSiteFineSys_unmarked]; exact hR5
    have hsq' : ∑ j, S.markedAt (altCore.cperm hd ε h) j ^ 2 ≤
        (D0.tolerance hd ε h).χ * scoreEOf hd Q ε h p x eu w η a := by
      have h1 : ∑ j : Fin x.t, S.markedAt (altCore.cperm hd ε h) j ^ 2 ≤
          ∑ j : Fin x.t,
            (∑ γ ∈ (allReqComps hd Q ε h p x w η).filter (fun γ => j ∈ compMarks x w γ),
              compWeight partW edgeW γ * altCore.cperm hd ε h ^ (compSig x w γ).card *
                (2 : ℝ) ^ (compMarks x w γ \ compSingles x w γ).card) ^ 2 := by
        refine sum_le_sum fun j _ => ?_
        have hnn : 0 ≤ S.markedAt (altCore.cperm hd ε h) j := by
          unfold altCore.FineSys.markedAt
          exact sum_nonneg fun γ _ => sum_nonneg fun A _ => by
            split_ifs
            · exact mul_nonneg (S.W_nonneg γ) (pow_nonneg (altCore.cperm_pos hd ε h).le _)
            · exact le_rfl
        exact pow_le_pow_left₀ hnn
          (mkSiteFineSys_markedAt_le hd Q ε h p x w η a u z v θ hx hw δ partW edgeW hpW heW hdom
            (altCore.cperm_pos hd ε h).le j) 2
      refine h1.trans (hsq.trans (mul_le_mul_of_nonneg_right ?_ hE0))
      have hc' : 2 * (C * (L₀).K.ρu) ^ 2 *
          (altNamed.bound (1 / 2) (altAgyR2.thetaR2 hd ε) (altAgyR2.G_R2 hd ε) ^ 2 *
            D0.envelope hd ε h + 1) ≤ (D0.tolerance hd ε h).χ := hconst
      exact hc'
    refine S.budget hB hρ (Copies.names hd Q ε h p x w) D _
      (E := Connected.exponent (optional' hd Q ε h p x w η a u z v θ) δ)
      (fun k _ => signed_bound' hd Q ε h p x w η a u z v θ hx hw hδ D k) hR5' hsq'
  · exact kbd_zero_mask hd Q ε h p x hx fun w hw => by_contra fun he => hm ⟨w, hw, he⟩

/-- **Direct `out.kbd` (`SCB25.KBDBody`) from `(T2)` at `C` and `SiteFineCore C`** (`euStatic`). -/
theorem kbd_of_siteFineCore (hx : OK (L₀).K ε p x) {C : ℝ}
    (hT2 : D0.tube hd ε h ≤ altAgyR2.tubeR2 hd ε h C (altAgyR2.G_R2 hd ε))
    (hc : SiteFineCore hd Q ε h p x C) :
    KBDBody hd x.P Q (make hd Q ε h p x).kit.model.base.phiAt
      (L₀).K.ρu (L₀).K.ν (L₀).K.rv (L₀).K.CB x.n x.T :=
  kbd_of_siteFineCoreOf hd Q ε h p x hx (altAgy.euStatic hd Q ε h p x)
    (altAgy.euStatic_nonneg hd Q ε h p x) (altAgy.euStatic_paid hd Q ε h p x) hT2 hc

end KbdSiteAssembly

end CritFPTAS.CA1V2J.P16.altAgy.W2
end
