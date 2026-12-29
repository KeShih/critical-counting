import CritFPTAS.CA1V2_P16_alt_opusPI_Decomp
import CritFPTAS.CA1V2_P16_alt_named_Polymer
import CritFPTAS.CA1V2_P16_Loads

/-!
# CA-1 v2, P16 (`altAgy`). Dart-avoidance hard-core engine, optional gas exponent, and polymer assembly

Generalizes `altOpusPI.Decomp.HardCoreForm` to handle exact `.mat` output-dart exclusion
(`(P7.Matrix.darts x (P7.matrixRows x c)).Nodup` from `altAgy.averagedRows_eq`):

1. **`DartGas` & `cost_shift_avoid_le` / `cost_shift_diff_le`**:
   When an optional gas `Z` admits dart-avoiding restrictions `Zavoid B U` satisfying the exact
   one-dart peeling identity against dart-carrying optional components `γ ∈ P` with nonempty
   footprints `F γ` and dart sets `Q γ`, and `∑_{γ : q ∈ Q γ} ‖w γ‖ e^{δ|F γ|} (1+α)^{|Q γ|} ≤ α`
   for every dart `q`, well-founded induction on `(card ι - |F₀|, |B|)` proves
   `Connected.cost Z (shiftAvoid F₀ B) δ ≤ e^{δ|F₀|} (1+α)^{|B|}` and
   `Connected.cost Z (shiftAvoid F₀ ∅ - shiftAvoid F₀ B) δ ≤ e^{δ|F₀|} ((1+α)^{|B|} - 1)`.
2. **`cost_le_dartHardCore`**:
   If `A S = ∑_{ρ ∈ s, Fρ ρ ⊆ S} wρ ρ * Zavoid (Qρ ρ) (S \ Fρ ρ)`, then
   `Connected.cost Z A δ ≤ ∑_{ρ ∈ s} ‖wρ ρ‖ e^{δ|Fρ ρ|} (1+α)^{|Qρ ρ|}`.
3. **Canonical dart-polymer gas (`mkDartGas`) and `Connected.exponent` bounds**:
   Any finite family `s` of nonempty-footprint optional components with simultaneous site and
   dart hard-core conflict forms a `DartGas`. Using the site-erasure identity
   `required Z (Z - Z(·.erase i)) T = if i ∈ T then coeff Z T else 0` and minimum-site
   restriction `Z|_{≥ i}`, we obtain (with zero Ursell/Penrose overhead):
   * `mkDartGas_load_le`: sitewise B20 load bound;
   * `mkDartGas_signed_diff_le`: exact signed linear-sum discrepancy bound `∑ ‖w γ‖ ((1+α)^{|Q γ|}-1)`;
   * `mkDartGas_exponent_le`: complete upper bound on `Connected.exponent Z δ` in terms of `s`.
4. **Component-polymer assembly (`joint_le_polymer_cost_of_dartHardCore`)**:
   Dominates `Fibre.joint` uniformly over all permanent signatures `D` by `altNamed.Polymer.cost`
   on **single connected required components** (factoring `B₀ / Witness.wt D = (B₀ ρ)^{-|D|}`
   and `Copies.Allows` across disjoint components, avoiding any multi-component blowup).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgy.DartHardCore

open Finset SCCube
open CritFPTAS.CA1V2J.P16
open CritFPTAS.CA1V2J.P16.altOpusPI

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

/-! ## 1. Linearity of `Connected.required` and `Connected.cost` -/

section LinearRequired
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem required_zero (Z : Finset ι → ℂ) (hZ : Z ∅ = 1) (S : Finset ι) :
    Connected.required Z 0 S = 0 := by
  refine Decomp.required_unique Z 0 0 hZ (fun U => ?_) S
  simp

theorem required_smul (Z A : Finset ι → ℂ) (hZ : Z ∅ = 1) (c : ℂ) (S : Finset ι) :
    Connected.required Z (fun U => c * A U) S = c * Connected.required Z A S := by
  refine Decomp.required_unique Z (fun U => c * A U) (fun T => c * Connected.required Z A T) hZ
    (fun U => ?_) S
  rw [Connected.separate Z A hZ U, Finset.mul_sum]
  exact sum_congr rfl fun T _ => by ring

theorem required_neg (Z A : Finset ι → ℂ) (hZ : Z ∅ = 1) (S : Finset ι) :
    Connected.required Z (fun U => -A U) S = -Connected.required Z A S := by
  have h := required_smul Z A hZ (-1) S
  simpa using h

theorem required_sub (Z A B : Finset ι → ℂ) (hZ : Z ∅ = 1) (S : Finset ι) :
    Connected.required Z (fun U => A U - B U) S =
      Connected.required Z A S - Connected.required Z B S := by
  have h1 := Decomp.required_add Z A (fun U => -B U) hZ S
  have h2 := required_neg Z B hZ S
  have hfun : A + (fun U => -B U) = (fun U => A U - B U) := by
    funext U; simp [sub_eq_add_neg]
  rw [hfun] at h1
  rw [h1, h2, sub_eq_add_neg]

theorem required_sum {α : Type*} (Z : Finset ι → ℂ) (hZ : Z ∅ = 1) (s : Finset α)
    (f : α → Finset ι → ℂ) (S : Finset ι) :
    Connected.required Z (fun U => ∑ a ∈ s, f a U) S = ∑ a ∈ s, Connected.required Z (f a) S := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact required_zero Z hZ S
  | insert a s ha ih =>
    have hfun : (fun U => ∑ b ∈ insert a s, f b U) = f a + (fun U => ∑ b ∈ s, f b U) := by
      funext U; simp [sum_insert ha]
    rw [hfun, Decomp.required_add Z _ _ hZ S, ih, sum_insert ha]

theorem cost_zero (Z : Finset ι → ℂ) (hZ : Z ∅ = 1) (δ : ℝ) :
    Connected.cost Z 0 δ = 0 := by
  unfold Connected.cost
  simp [required_zero Z hZ]

theorem cost_smul (Z A : Finset ι → ℂ) (hZ : Z ∅ = 1) (c : ℂ) (δ : ℝ) :
    Connected.cost Z (fun U => c * A U) δ = ‖c‖ * Connected.cost Z A δ := by
  unfold Connected.cost
  simp_rw [required_smul Z A hZ c, norm_mul, mul_assoc]
  rw [← Finset.mul_sum]

theorem cost_sub_le (Z A B : Finset ι → ℂ) (hZ : Z ∅ = 1) (δ : ℝ) :
    Connected.cost Z (fun U => A U - B U) δ ≤ Connected.cost Z A δ + Connected.cost Z B δ := by
  unfold Connected.cost
  rw [← Finset.sum_add_distrib]
  refine sum_le_sum fun T _ => ?_
  rw [required_sub Z A B hZ T, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (Real.exp_pos _).le

theorem cost_sum_le {α : Type*} (Z : Finset ι → ℂ) (hZ : Z ∅ = 1) (s : Finset α)
    (f : α → Finset ι → ℂ) (δ : ℝ) :
    Connected.cost Z (fun U => ∑ a ∈ s, f a U) δ ≤ ∑ a ∈ s, Connected.cost Z (f a) δ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact (cost_zero Z hZ δ).le
  | insert a s ha ih =>
    have hfun : (fun U => ∑ b ∈ insert a s, f b U) = f a + (fun U => ∑ b ∈ s, f b U) := by
      funext U; simp [sum_insert ha]
    rw [hfun, sum_insert ha]
    exact (Decomp.cost_add_le Z _ _ hZ δ).trans (add_le_add le_rfl ih)

end LinearRequired

/-! ## 2. Dart-avoidance gas and exact inductive cost bounds -/

section DartAvoid
variable {ι D Ω : Type} [Fintype ι] [DecidableEq ι] [DecidableEq D]

/-- An optional gas `Z` equipped with dart-avoiding restrictions `Zavoid B U` satisfying the
exact one-dart peeling recursion against dart-carrying optional components `γ ∈ P`. -/
structure DartGas (ι D Ω : Type) [DecidableEq ι] [DecidableEq D] where
  Z : Finset ι → ℂ
  hZ : Z ∅ = 1
  Zavoid : Finset D → Finset ι → ℂ
  hZavoid_empty : ∀ U, Zavoid ∅ U = Z U
  P : Finset Ω
  F : Ω → Finset ι
  hF : ∀ γ ∈ P, (F γ).Nonempty
  Q : Ω → Finset D
  w : Ω → ℂ
  peel : ∀ (B : Finset D) (q : D), q ∈ B → ∀ U : Finset ι,
    Zavoid B U = Zavoid (B.erase q) U -
      ∑ γ ∈ P.filter (fun γ => q ∈ Q γ ∧ Disjoint (Q γ) (B.erase q) ∧ F γ ⊆ U),
        w γ * Zavoid ((B.erase q) ∪ Q γ) (U \ F γ)

/-- The shifted dart-avoiding restriction `S ↦ [F₀ ⊆ S] · Zavoid B (S \ F₀)`. -/
def shiftAvoid (G : DartGas ι D Ω) (F₀ : Finset ι) (B : Finset D) (S : Finset ι) : ℂ :=
  if F₀ ⊆ S then G.Zavoid B (S \ F₀) else 0

/-- The dart-avoidance discrepancy `shiftAvoid F₀ ∅ - shiftAvoid F₀ B`. -/
def shiftDiff (G : DartGas ι D Ω) (F₀ : Finset ι) (B : Finset D) (S : Finset ι) : ℂ :=
  shiftAvoid G F₀ ∅ S - shiftAvoid G F₀ B S

lemma shiftAvoid_empty_cost (G : DartGas ι D Ω) (F₀ : Finset ι) (δ : ℝ) :
    Connected.cost G.Z (shiftAvoid G F₀ ∅) δ ≤ Real.exp (δ * (F₀.card : ℝ)) := by
  have hform : Decomp.HardCoreForm ({F₀} : Finset (Finset ι)) id (fun _ => (1 : ℂ))
      G.Z (shiftAvoid G F₀ ∅) := by
    intro S
    unfold shiftAvoid
    by_cases hFS : F₀ ⊆ S
    · rw [if_pos hFS, G.hZavoid_empty]
      have hfilt : ({F₀} : Finset (Finset ι)).filter (fun ρ => id ρ ⊆ S) = {F₀} := by
        ext ρ; simp only [mem_filter, mem_singleton, id_eq]; exact ⟨And.left, fun h => ⟨h, h ▸ hFS⟩⟩
      rw [hfilt, sum_singleton, one_mul]; rfl
    · rw [if_neg hFS]
      have hfilt : ({F₀} : Finset (Finset ι)).filter (fun ρ => id ρ ⊆ S) = ∅ := by
        ext ρ; simp only [mem_filter, mem_singleton, id_eq, notMem_empty, iff_false]
        rintro ⟨rfl, h⟩; exact hFS h
      rw [hfilt, sum_empty]
  have hle := Decomp.cost_le_hardcore G.hZ hform δ
  simpa using hle

omit [Fintype ι] in
lemma shiftAvoid_peel (G : DartGas ι D Ω) (F₀ : Finset ι) {B : Finset D} {q : D} (hq : q ∉ B) :
    shiftAvoid G F₀ (insert q B) =
      fun S => shiftAvoid G F₀ B S -
        ∑ γ ∈ G.P.filter (fun γ => q ∈ G.Q γ ∧ Disjoint (G.Q γ) B ∧ Disjoint F₀ (G.F γ)),
          G.w γ * shiftAvoid G (F₀ ∪ G.F γ) (B ∪ G.Q γ) S := by
  funext S
  unfold shiftAvoid
  have herase : (insert q B).erase q = B := Finset.erase_insert hq
  by_cases hFS : F₀ ⊆ S
  · rw [if_pos hFS, if_pos hFS, G.peel (insert q B) q (mem_insert_self q B) (S \ F₀), herase]
    congr 1
    rw [Finset.sum_filter, Finset.sum_filter]
    refine sum_congr rfl fun γ _ => ?_
    by_cases hqγ : q ∈ G.Q γ
    · by_cases hdjQ : Disjoint (G.Q γ) B
      · have hiff : G.F γ ⊆ S \ F₀ ↔ Disjoint F₀ (G.F γ) ∧ F₀ ∪ G.F γ ⊆ S := by
          constructor
          · intro hsub
            refine ⟨disjoint_left.mpr fun x hxF hxγ => (mem_sdiff.mp (hsub hxγ)).2 hxF,
              union_subset hFS (hsub.trans sdiff_subset)⟩
          · rintro ⟨hdj, hun⟩ x hxγ
            exact mem_sdiff.mpr ⟨hun (mem_union_right _ hxγ), fun hxF => disjoint_left.mp hdj hxF hxγ⟩
        by_cases hsub : G.F γ ⊆ S \ F₀
        · have hpair := hiff.mp hsub
          have hsdiff : (S \ F₀) \ G.F γ = S \ (F₀ ∪ G.F γ) := by
            ext x; simp [and_assoc, not_or]
          simp [hqγ, hdjQ, hsub, hpair.1, hpair.2, hsdiff]
        · by_cases hdjF : Disjoint F₀ (G.F γ)
          · have hnot : ¬ (F₀ ∪ G.F γ ⊆ S) := fun h => hsub (hiff.mpr ⟨hdjF, h⟩)
            simp [hqγ, hdjQ, hsub, hdjF, hnot]
          · simp [hqγ, hdjQ, hsub, hdjF]
      · simp [hqγ, hdjQ]
    · simp [hqγ]
  · rw [if_neg hFS, if_neg hFS, zero_sub]
    have hzero : ∑ γ ∈ G.P.filter (fun γ => q ∈ G.Q γ ∧ Disjoint (G.Q γ) B ∧ Disjoint F₀ (G.F γ)),
        G.w γ * (if F₀ ∪ G.F γ ⊆ S then G.Zavoid (B ∪ G.Q γ) (S \ (F₀ ∪ G.F γ)) else 0) = 0 := by
      refine sum_eq_zero fun γ _ => ?_
      have hnot : ¬ (F₀ ∪ G.F γ ⊆ S) := fun h => hFS (subset_union_left.trans h)
      rw [if_neg hnot, mul_zero]
    rw [hzero, neg_zero]

/-- **Main dart-avoidance cost bound**: under a uniform per-dart activity bound `≤ α`,
the connected cost of `shiftAvoid G F₀ B` is at most `exp(δ |F₀|) * (1 + α)^|B|`. -/
theorem cost_shift_avoid_le (G : DartGas ι D Ω) {δ α : ℝ} (hα0 : 0 ≤ α)
    (hα : ∀ q : D,
      ∑ γ ∈ G.P.filter (fun γ => q ∈ G.Q γ),
        ‖G.w γ‖ * Real.exp (δ * ((G.F γ).card : ℝ)) * (1 + α) ^ (G.Q γ).card ≤ α) :
    ∀ (F₀ : Finset ι) (B : Finset D),
      Connected.cost G.Z (shiftAvoid G F₀ B) δ ≤
        Real.exp (δ * (F₀.card : ℝ)) * (1 + α) ^ B.card := by
  have hmain : ∀ m : ℕ, ∀ F₀ : Finset ι, Fintype.card ι - F₀.card = m →
      ∀ B : Finset D,
        Connected.cost G.Z (shiftAvoid G F₀ B) δ ≤
          Real.exp (δ * (F₀.card : ℝ)) * (1 + α) ^ B.card := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro F₀ hm B
      induction B using Finset.induction_on with
      | empty =>
        simpa using shiftAvoid_empty_cost G F₀ δ
      | insert q B hq ihB =>
        rw [shiftAvoid_peel G F₀ hq, card_insert_of_notMem hq]
        refine (cost_sub_le G.Z _ _ G.hZ δ).trans ?_
        have hsum_le :
            Connected.cost G.Z (fun S =>
              ∑ γ ∈ G.P.filter (fun γ => q ∈ G.Q γ ∧ Disjoint (G.Q γ) B ∧ Disjoint F₀ (G.F γ)),
                G.w γ * shiftAvoid G (F₀ ∪ G.F γ) (B ∪ G.Q γ) S) δ ≤
            Real.exp (δ * (F₀.card : ℝ)) * (1 + α) ^ B.card * α := by
          refine (cost_sum_le G.Z G.hZ _ _ δ).trans ?_
          have hterm : ∀ γ ∈ G.P.filter (fun γ => q ∈ G.Q γ ∧ Disjoint (G.Q γ) B ∧ Disjoint F₀ (G.F γ)),
              Connected.cost G.Z (fun S => G.w γ * shiftAvoid G (F₀ ∪ G.F γ) (B ∪ G.Q γ) S) δ ≤
              Real.exp (δ * (F₀.card : ℝ)) * (1 + α) ^ B.card *
                (‖G.w γ‖ * Real.exp (δ * ((G.F γ).card : ℝ)) * (1 + α) ^ (G.Q γ).card) := by
            intro γ hγ
            obtain ⟨hγP, _, _, hdjF⟩ := mem_filter.mp hγ
            rw [cost_smul G.Z _ G.hZ]
            have hne := G.hF γ hγP
            have hcardU : (F₀ ∪ G.F γ).card = F₀.card + (G.F γ).card := card_union_of_disjoint hdjF
            have hlt : Fintype.card ι - (F₀ ∪ G.F γ).card < m := by
              have hle : (F₀ ∪ G.F γ).card ≤ Fintype.card ι := card_le_univ _
              have hpos : 0 < (G.F γ).card := card_pos.mpr hne
              omega
            have hrec := ih _ hlt (F₀ ∪ G.F γ) rfl (B ∪ G.Q γ)
            have hpow : (1 + α) ^ (B ∪ G.Q γ).card ≤ (1 + α) ^ B.card * (1 + α) ^ (G.Q γ).card := by
              rw [← pow_add]
              exact pow_le_pow_right₀ (by linarith) (card_union_le B (G.Q γ))
            have hexp : Real.exp (δ * ((F₀ ∪ G.F γ).card : ℝ)) =
                Real.exp (δ * (F₀.card : ℝ)) * Real.exp (δ * ((G.F γ).card : ℝ)) := by
              rw [hcardU, Nat.cast_add, mul_add, Real.exp_add]
            calc ‖G.w γ‖ * Connected.cost G.Z (shiftAvoid G (F₀ ∪ G.F γ) (B ∪ G.Q γ)) δ
                ≤ ‖G.w γ‖ * (Real.exp (δ * ((F₀ ∪ G.F γ).card : ℝ)) * (1 + α) ^ (B ∪ G.Q γ).card) :=
                  mul_le_mul_of_nonneg_left hrec (norm_nonneg _)
              _ ≤ ‖G.w γ‖ * ((Real.exp (δ * (F₀.card : ℝ)) * Real.exp (δ * ((G.F γ).card : ℝ))) *
                    ((1 + α) ^ B.card * (1 + α) ^ (G.Q γ).card)) := by
                  rw [hexp]
                  exact mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hpow (by positivity)) (norm_nonneg _)
              _ = Real.exp (δ * (F₀.card : ℝ)) * (1 + α) ^ B.card *
                    (‖G.w γ‖ * Real.exp (δ * ((G.F γ).card : ℝ)) * (1 + α) ^ (G.Q γ).card) := by
                  ring
          refine (sum_le_sum hterm).trans ?_
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hsub : G.P.filter (fun γ => q ∈ G.Q γ ∧ Disjoint (G.Q γ) B ∧ Disjoint F₀ (G.F γ)) ⊆
              G.P.filter (fun γ => q ∈ G.Q γ) :=
            fun γ hγ => mem_filter.mpr ⟨(mem_filter.mp hγ).1, (mem_filter.mp hγ).2.1⟩
          exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans (hα q)
        calc Connected.cost G.Z (shiftAvoid G F₀ B) δ +
              Connected.cost G.Z (fun S =>
                ∑ γ ∈ G.P.filter (fun γ => q ∈ G.Q γ ∧ Disjoint (G.Q γ) B ∧ Disjoint F₀ (G.F γ)),
                  G.w γ * shiftAvoid G (F₀ ∪ G.F γ) (B ∪ G.Q γ) S) δ
            ≤ Real.exp (δ * (F₀.card : ℝ)) * (1 + α) ^ B.card +
              Real.exp (δ * (F₀.card : ℝ)) * (1 + α) ^ B.card * α := add_le_add ihB hsum_le
          _ = Real.exp (δ * (F₀.card : ℝ)) * (1 + α) ^ (B.card + 1) := by
              rw [pow_succ]; ring
  intro F₀ B
  exact hmain (Fintype.card ι - F₀.card) F₀ rfl B

/-- **Dart-avoidance discrepancy bound**: the cost of replacing `Z(S \ F₀)` by `Zavoid B (S \ F₀)`
is at most `exp(δ |F₀|) * ((1 + α)^|B| - 1)`. -/
theorem cost_shift_diff_le (G : DartGas ι D Ω) {δ α : ℝ} (hα0 : 0 ≤ α)
    (hα : ∀ q : D,
      ∑ γ ∈ G.P.filter (fun γ => q ∈ G.Q γ),
        ‖G.w γ‖ * Real.exp (δ * ((G.F γ).card : ℝ)) * (1 + α) ^ (G.Q γ).card ≤ α)
    (F₀ : Finset ι) (B : Finset D) :
    Connected.cost G.Z (shiftDiff G F₀ B) δ ≤
      Real.exp (δ * (F₀.card : ℝ)) * ((1 + α) ^ B.card - 1) := by
  induction B using Finset.induction_on with
  | empty =>
    have h0 : shiftDiff G F₀ ∅ = 0 := by funext S; simp [shiftDiff]
    rw [h0, cost_zero G.Z G.hZ]
    simp
  | insert q B hq ihB =>
    have hstep : shiftDiff G F₀ (insert q B) =
        shiftDiff G F₀ B + fun S =>
          ∑ γ ∈ G.P.filter (fun γ => q ∈ G.Q γ ∧ Disjoint (G.Q γ) B ∧ Disjoint F₀ (G.F γ)),
            G.w γ * shiftAvoid G (F₀ ∪ G.F γ) (B ∪ G.Q γ) S := by
      funext S
      simp only [Pi.add_apply, shiftDiff, shiftAvoid_peel G F₀ hq]
      ring
    rw [hstep, card_insert_of_notMem hq]
    refine (Decomp.cost_add_le G.Z _ _ G.hZ δ).trans ?_
    have hsum_le :
        Connected.cost G.Z (fun S =>
          ∑ γ ∈ G.P.filter (fun γ => q ∈ G.Q γ ∧ Disjoint (G.Q γ) B ∧ Disjoint F₀ (G.F γ)),
            G.w γ * shiftAvoid G (F₀ ∪ G.F γ) (B ∪ G.Q γ) S) δ ≤
        Real.exp (δ * (F₀.card : ℝ)) * (1 + α) ^ B.card * α := by
      refine (cost_sum_le G.Z G.hZ _ _ δ).trans ?_
      have hterm : ∀ γ ∈ G.P.filter (fun γ => q ∈ G.Q γ ∧ Disjoint (G.Q γ) B ∧ Disjoint F₀ (G.F γ)),
          Connected.cost G.Z (fun S => G.w γ * shiftAvoid G (F₀ ∪ G.F γ) (B ∪ G.Q γ) S) δ ≤
          Real.exp (δ * (F₀.card : ℝ)) * (1 + α) ^ B.card *
            (‖G.w γ‖ * Real.exp (δ * ((G.F γ).card : ℝ)) * (1 + α) ^ (G.Q γ).card) := by
        intro γ hγ
        obtain ⟨_, _, _, hdjF⟩ := mem_filter.mp hγ
        rw [cost_smul G.Z _ G.hZ]
        have hrec := cost_shift_avoid_le G hα0 hα (F₀ ∪ G.F γ) (B ∪ G.Q γ)
        have hcardU : (F₀ ∪ G.F γ).card = F₀.card + (G.F γ).card := card_union_of_disjoint hdjF
        have hpow : (1 + α) ^ (B ∪ G.Q γ).card ≤ (1 + α) ^ B.card * (1 + α) ^ (G.Q γ).card := by
          rw [← pow_add]
          exact pow_le_pow_right₀ (by linarith) (card_union_le B (G.Q γ))
        have hexp : Real.exp (δ * ((F₀ ∪ G.F γ).card : ℝ)) =
            Real.exp (δ * (F₀.card : ℝ)) * Real.exp (δ * ((G.F γ).card : ℝ)) := by
          rw [hcardU, Nat.cast_add, mul_add, Real.exp_add]
        calc ‖G.w γ‖ * Connected.cost G.Z (shiftAvoid G (F₀ ∪ G.F γ) (B ∪ G.Q γ)) δ
            ≤ ‖G.w γ‖ * (Real.exp (δ * ((F₀ ∪ G.F γ).card : ℝ)) * (1 + α) ^ (B ∪ G.Q γ).card) :=
              mul_le_mul_of_nonneg_left hrec (norm_nonneg _)
          _ ≤ ‖G.w γ‖ * ((Real.exp (δ * (F₀.card : ℝ)) * Real.exp (δ * ((G.F γ).card : ℝ))) *
                ((1 + α) ^ B.card * (1 + α) ^ (G.Q γ).card)) := by
              rw [hexp]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hpow (by positivity)) (norm_nonneg _)
          _ = Real.exp (δ * (F₀.card : ℝ)) * (1 + α) ^ B.card *
                (‖G.w γ‖ * Real.exp (δ * ((G.F γ).card : ℝ)) * (1 + α) ^ (G.Q γ).card) := by
              ring
      refine (sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hsub : G.P.filter (fun γ => q ∈ G.Q γ ∧ Disjoint (G.Q γ) B ∧ Disjoint F₀ (G.F γ)) ⊆
          G.P.filter (fun γ => q ∈ G.Q γ) :=
        fun γ hγ => mem_filter.mpr ⟨(mem_filter.mp hγ).1, (mem_filter.mp hγ).2.1⟩
      exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans (hα q)
    calc Connected.cost G.Z (shiftDiff G F₀ B) δ + _
        ≤ Real.exp (δ * (F₀.card : ℝ)) * ((1 + α) ^ B.card - 1) +
          Real.exp (δ * (F₀.card : ℝ)) * (1 + α) ^ B.card * α := add_le_add ihB hsum_le
      _ = Real.exp (δ * (F₀.card : ℝ)) * ((1 + α) ^ (B.card + 1) - 1) := by
          rw [pow_succ]; ring

/-- Dart-hard-core form of a restricted sum `A`: required configurations `ρ ∈ s` with
footprints `Fρ ρ` and dart sets `Qρ ρ`, each multiplying `G.Zavoid (Qρ ρ) (S \ Fρ ρ)`. -/
def DartHardCoreForm {R : Type} (G : DartGas ι D Ω) (s : Finset R)
    (Fρ : R → Finset ι) (Qρ : R → Finset D) (wρ : R → ℂ) (A : Finset ι → ℂ) : Prop :=
  ∀ S, A S = ∑ ρ ∈ s.filter (fun ρ => Fρ ρ ⊆ S), wρ ρ * G.Zavoid (Qρ ρ) (S \ Fρ ρ)

/-- **The cost of a dart-hard-core restricted sum** is bounded by the absolute sum of its
required configurations, weighted by `exp(δ |Fρ ρ|) * (1 + α)^|Qρ ρ|`. -/
theorem cost_le_dartHardCore {R : Type} (G : DartGas ι D Ω) {s : Finset R}
    {Fρ : R → Finset ι} {Qρ : R → Finset D} {wρ : R → ℂ} {A : Finset ι → ℂ}
    (hA : DartHardCoreForm G s Fρ Qρ wρ A) {δ α : ℝ} (hα0 : 0 ≤ α)
    (hα : ∀ q : D,
      ∑ γ ∈ G.P.filter (fun γ => q ∈ G.Q γ),
        ‖G.w γ‖ * Real.exp (δ * ((G.F γ).card : ℝ)) * (1 + α) ^ (G.Q γ).card ≤ α) :
    Connected.cost G.Z A δ ≤
      ∑ ρ ∈ s, ‖wρ ρ‖ * Real.exp (δ * ((Fρ ρ).card : ℝ)) * (1 + α) ^ (Qρ ρ).card := by
  have hfun : A = fun S => ∑ ρ ∈ s, wρ ρ * shiftAvoid G (Fρ ρ) (Qρ ρ) S := by
    funext S
    rw [hA S, Finset.sum_filter]
    refine sum_congr rfl fun ρ _ => ?_
    unfold shiftAvoid
    split_ifs <;> simp
  rw [hfun]
  refine (cost_sum_le G.Z G.hZ s _ δ).trans (sum_le_sum fun ρ _ => ?_)
  rw [cost_smul G.Z _ G.hZ, mul_assoc]
  exact mul_le_mul_of_nonneg_left (cost_shift_avoid_le G hα0 hα (Fρ ρ) (Qρ ρ)) (norm_nonneg _)

end DartAvoid

/-! ## 3. Canonical dart-polymer gas and `Connected.exponent` bounds -/

section CanonicalGas
variable {ι D Ω : Type} [Fintype ι] [DecidableEq ι] [DecidableEq D] [DecidableEq Ω]

/-- Admissibility of a finite collection of optional components with simultaneous site and dart
hard-core conflict inside site set `U` and avoiding dart set `B`. -/
def DartAdm (F : Ω → Finset ι) (Q : Ω → Finset D) (B : Finset D) (U : Finset ι)
    (A : Finset Ω) : Prop :=
  (∀ γ ∈ A, F γ ⊆ U ∧ Disjoint (Q γ) B) ∧
  (A : Set Ω).Pairwise fun a b => Disjoint (F a) (F b) ∧ Disjoint (Q a) (Q b)

open Classical in
/-- Partition function of optional components in `s` inside `U`, avoiding dart set `B`. -/
def dartPartSum (s : Finset Ω) (F : Ω → Finset ι) (Q : Ω → Finset D) (w : Ω → ℂ)
    (B : Finset D) (U : Finset ι) : ℂ :=
  ∑ A ∈ s.powerset.filter (DartAdm F Q B U), ∏ γ ∈ A, w γ

omit [Fintype ι] [DecidableEq ι] [DecidableEq D] [DecidableEq Ω] in
lemma dartPartSum_empty (s : Finset Ω) (F : Ω → Finset ι) (hF : ∀ γ ∈ s, (F γ).Nonempty)
    (Q : Ω → Finset D) (w : Ω → ℂ) (B : Finset D) :
    dartPartSum s F Q w B ∅ = 1 := by
  classical
  unfold dartPartSum
  have hfilt : s.powerset.filter (DartAdm F Q B ∅) = {∅} := by
    ext A
    simp only [mem_filter, mem_powerset, mem_singleton]
    constructor
    · rintro ⟨hAs, hU, _⟩
      refine eq_empty_of_forall_notMem fun γ hγ => ?_
      exact (hF γ (hAs hγ)).ne_empty (subset_empty.mp (hU γ hγ).1)
    · rintro rfl
      exact ⟨empty_subset _, ⟨fun _ h => (notMem_empty _ h).elim, by simp⟩⟩
  rw [hfilt, sum_singleton, prod_empty]

omit [Fintype ι] in
lemma dartAdm_insert_iff {F : Ω → Finset ι} {Q : Ω → Finset D} {B : Finset D} {U : Finset ι}
    {γ : Ω} {A : Finset Ω} (hγA : γ ∉ A) :
    DartAdm F Q B U (insert γ A) ↔
      (F γ ⊆ U ∧ Disjoint (Q γ) B) ∧ DartAdm F Q (B ∪ Q γ) (U \ F γ) A := by
  constructor
  · rintro ⟨hmem, hpw⟩
    have hγ' := hmem γ (mem_insert_self γ A)
    refine ⟨hγ', ⟨fun a ha => ?_, ?_⟩⟩
    · have ha' := hmem a (mem_insert_of_mem ha)
      have hne : a ≠ γ := fun h => hγA (h ▸ ha)
      have hdj := hpw (mem_insert_of_mem ha) (mem_insert_self γ A) hne
      refine ⟨fun x hx => mem_sdiff.mpr ⟨ha'.1 hx, fun hxγ => disjoint_left.mp hdj.1 hx hxγ⟩,
        disjoint_union_right.mpr ⟨ha'.2, hdj.2⟩⟩
    · exact hpw.mono (by intro a ha; exact mem_insert_of_mem ha)
  · rintro ⟨hγ', hmemA, hpwA⟩
    refine ⟨fun a ha => ?_, ?_⟩
    · rcases mem_insert.mp ha with rfl | ha'
      · exact hγ'
      · have h := hmemA a ha'
        exact ⟨h.1.trans sdiff_subset, h.2.mono_right subset_union_left⟩
    · intro a ha b hb hab
      rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
      · exact (hab rfl).elim
      · have h := hmemA b hb'
        exact ⟨disjoint_left.mpr fun x hxγ hxb => (mem_sdiff.mp (h.1 hxb)).2 hxγ,
          (h.2.mono_right subset_union_right).symm⟩
      · have h := hmemA a ha'
        exact ⟨disjoint_left.mpr fun x hxa hxγ => (mem_sdiff.mp (h.1 hxa)).2 hxγ,
          h.2.mono_right subset_union_right⟩
      · exact hpwA ha' hb' hab

omit [Fintype ι] in
/-- Exact one-dart peeling identity for `dartPartSum`. -/
lemma dartPartSum_peel (s : Finset Ω) (F : Ω → Finset ι) (Q : Ω → Finset D) (w : Ω → ℂ)
    (B : Finset D) {q : D} (hq : q ∈ B) (U : Finset ι) :
    dartPartSum s F Q w B U =
      dartPartSum s F Q w (B.erase q) U -
        ∑ γ ∈ s.filter (fun γ => q ∈ Q γ ∧ Disjoint (Q γ) (B.erase q) ∧ F γ ⊆ U),
          w γ * dartPartSum s F Q w ((B.erase q) ∪ Q γ) (U \ F γ) := by
  classical
  have hB : insert q (B.erase q) = B := insert_erase hq
  set All := s.powerset.filter (DartAdm F Q (B.erase q) U)
  set Keep := All.filter (fun A => ∀ γ ∈ A, q ∉ Q γ)
  set Hit := All.filter (fun A => ¬ ∀ γ ∈ A, q ∉ Q γ)
  have hKeep_eq : Keep = s.powerset.filter (DartAdm F Q B U) := by
    ext A
    simp only [Keep, All, mem_filter, mem_powerset]
    constructor
    · rintro ⟨⟨hAs, hU, hpw⟩, hno⟩
      refine ⟨hAs, ⟨fun γ hγ => ⟨(hU γ hγ).1, ?_⟩, hpw⟩⟩
      rw [← hB]
      exact disjoint_insert_right.mpr ⟨hno γ hγ, (hU γ hγ).2⟩
    · rintro ⟨hAs, hU, hpw⟩
      refine ⟨⟨hAs, ⟨fun γ hγ => ⟨(hU γ hγ).1, (hU γ hγ).2.mono_right (erase_subset q B)⟩, hpw⟩⟩,
        fun γ hγ hqγ => disjoint_right.mp (hU γ hγ).2 hq hqγ⟩
  have hsplit : dartPartSum s F Q w (B.erase q) U =
      dartPartSum s F Q w B U + ∑ A ∈ Hit, ∏ γ ∈ A, w γ := by
    unfold dartPartSum
    rw [← hKeep_eq]
    exact (sum_filter_add_sum_filter_not All (fun A => ∀ γ ∈ A, q ∉ Q γ) _).symm
  suffices hHit : ∑ A ∈ Hit, ∏ γ ∈ A, w γ =
      ∑ γ ∈ s.filter (fun γ => q ∈ Q γ ∧ Disjoint (Q γ) (B.erase q) ∧ F γ ⊆ U),
        w γ * dartPartSum s F Q w ((B.erase q) ∪ Q γ) (U \ F γ) by
    rw [hsplit, hHit]; ring
  set Sγ := s.filter (fun γ => q ∈ Q γ ∧ Disjoint (Q γ) (B.erase q) ∧ F γ ⊆ U)
  have huniq : ∀ A ∈ Hit, ∃! γ, γ ∈ A ∧ q ∈ Q γ := by
    intro A hA
    obtain ⟨hAAll, hhit⟩ := mem_filter.mp hA
    obtain ⟨_, _, hpw⟩ := mem_filter.mp hAAll
    push Not at hhit
    obtain ⟨γ, hγA, hqγ⟩ := hhit
    refine ⟨γ, ⟨hγA, hqγ⟩, fun γ' ⟨hγ'A, hqγ'⟩ => ?_⟩
    by_contra hne
    exact disjoint_left.mp (hpw hγ'A hγA hne).2 hqγ' hqγ
  let pick : Finset Ω → Option Ω := fun A =>
    if h : A ∈ Hit then some (huniq A h).choose else none
  have hpick_mem : ∀ A ∈ Hit, pick A ∈ Sγ.image some := by
    intro A hA
    have hsp := (huniq A hA).choose_spec.1
    have hp : pick A = some (huniq A hA).choose := dif_pos hA
    rw [hp]
    obtain ⟨hAs, hU, _⟩ := mem_filter.mp (mem_filter.mp hA).1
    exact mem_image_of_mem some (mem_filter.mpr ⟨mem_powerset.mp hAs hsp.1, hsp.2, (hU _ hsp.1).2, (hU _ hsp.1).1⟩)
  rw [← sum_fiberwise_of_maps_to hpick_mem,
    Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
  refine sum_congr rfl fun γ hγ => ?_
  obtain ⟨hγs, hqγ, hdjB, hFγ⟩ := mem_filter.mp hγ
  unfold dartPartSum
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun A _ => A.erase γ) ?_ ?_ ?_ ?_
  · intro A hA
    obtain ⟨hAHit, hpick⟩ := mem_filter.mp hA
    have hsp := (huniq A hAHit).choose_spec.1
    have hγA : γ ∈ A := by
      have hp : pick A = some (huniq A hAHit).choose := dif_pos hAHit
      have heq : (huniq A hAHit).choose = γ := Option.some.inj (hp.symm.trans hpick)
      exact heq ▸ hsp.1
    obtain ⟨hAs, hAdm⟩ := mem_filter.mp (mem_filter.mp hAHit).1
    have hAdm' : DartAdm F Q (B.erase q) U (insert γ (A.erase γ)) := by
      rwa [insert_erase hγA]
    have hdec := (dartAdm_insert_iff (notMem_erase γ A)).mp hAdm'
    exact mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset γ A).trans (mem_powerset.mp hAs)), hdec.2⟩
  · intro A₁ hA₁ A₂ hA₂ heq
    have h1 := mem_filter.mp hA₁
    have h2 := mem_filter.mp hA₂
    have hγ1 : γ ∈ A₁ := by
      have hp : pick A₁ = some (huniq A₁ h1.1).choose := dif_pos h1.1
      exact (Option.some.inj (hp.symm.trans h1.2)) ▸ (huniq A₁ h1.1).choose_spec.1.1
    have hγ2 : γ ∈ A₂ := by
      have hp : pick A₂ = some (huniq A₂ h2.1).choose := dif_pos h2.1
      exact (Option.some.inj (hp.symm.trans h2.2)) ▸ (huniq A₂ h2.1).choose_spec.1.1
    rw [← insert_erase hγ1, ← insert_erase hγ2, heq]
  · intro A' hA'
    obtain ⟨hA's, hAdm'⟩ := mem_filter.mp hA'
    have hγA' : γ ∉ A' := by
      intro hmem
      have hdj := (hAdm'.1 γ hmem).2
      exact disjoint_right.mp hdj (mem_union_right _ hqγ) hqγ
    have hAdm_ins : DartAdm F Q (B.erase q) U (insert γ A') :=
      (dartAdm_insert_iff hγA').mpr ⟨⟨hFγ, hdjB⟩, hAdm'⟩
    have hAll : insert γ A' ∈ All :=
      mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hγs (mem_powerset.mp hA's)), hAdm_ins⟩
    have hHit_ins : insert γ A' ∈ Hit :=
      mem_filter.mpr ⟨hAll, fun hno => hno γ (mem_insert_self γ A') hqγ⟩
    have hpick_eq : pick (insert γ A') = some γ := by
      rw [show pick (insert γ A') = some (huniq (insert γ A') hHit_ins).choose from dif_pos hHit_ins]
      exact congrArg some ((huniq (insert γ A') hHit_ins).choose_spec.2 γ ⟨mem_insert_self γ A', hqγ⟩).symm
    exact ⟨insert γ A', mem_filter.mpr ⟨hHit_ins, hpick_eq⟩, erase_insert hγA'⟩
  · intro A hA
    obtain ⟨hAHit, hpick⟩ := mem_filter.mp hA
    have hγA : γ ∈ A := by
      have hp : pick A = some (huniq A hAHit).choose := dif_pos hAHit
      exact (Option.some.inj (hp.symm.trans hpick)) ▸ (huniq A hAHit).choose_spec.1.1
    exact (mul_prod_erase A w hγA).symm

/-- Construct a `DartGas` from any finite family `s` of nonempty-footprint optional components. -/
def mkDartGas (s : Finset Ω) (F : Ω → Finset ι) (hF : ∀ γ ∈ s, (F γ).Nonempty)
    (Q : Ω → Finset D) (w : Ω → ℂ) : DartGas ι D Ω where
  Z := dartPartSum s F Q w ∅
  hZ := dartPartSum_empty s F hF Q w ∅
  Zavoid := dartPartSum s F Q w
  hZavoid_empty := fun _ => rfl
  P := s
  F := F
  hF := hF
  Q := Q
  w := w
  peel := fun B _ hq U => dartPartSum_peel s F Q w B hq U

omit [Fintype ι] in
/-- Site-erasure identity for `mkDartGas`: removing site `i` peels off the unique component
covering `i`. -/
lemma dartPartSum_erase_site (s : Finset Ω) (F : Ω → Finset ι) (Q : Ω → Finset D) (w : Ω → ℂ)
    (i : ι) (S : Finset ι) :
    dartPartSum s F Q w ∅ S - dartPartSum s F Q w ∅ (S.erase i) =
      ∑ γ ∈ s.filter (fun γ => i ∈ F γ ∧ F γ ⊆ S),
        w γ * dartPartSum s F Q w (Q γ) (S \ F γ) := by
  classical
  set All := s.powerset.filter (DartAdm F Q ∅ S)
  set Keep := All.filter (fun A => ∀ γ ∈ A, i ∉ F γ)
  set Hit := All.filter (fun A => ¬ ∀ γ ∈ A, i ∉ F γ)
  have hKeep_eq : Keep = s.powerset.filter (DartAdm F Q ∅ (S.erase i)) := by
    ext A
    simp only [Keep, All, mem_filter, mem_powerset]
    constructor
    · rintro ⟨⟨hAs, hU, hpw⟩, hno⟩
      refine ⟨hAs, ⟨fun γ hγ => ⟨fun x hx => mem_erase.mpr ⟨fun hx' => hno γ hγ (hx' ▸ hx),
        (hU γ hγ).1 hx⟩, (hU γ hγ).2⟩, hpw⟩⟩
    · rintro ⟨hAs, hU, hpw⟩
      refine ⟨⟨hAs, ⟨fun γ hγ => ⟨(hU γ hγ).1.trans (erase_subset i S), (hU γ hγ).2⟩, hpw⟩⟩,
        fun γ hγ hiγ => (mem_erase.mp ((hU γ hγ).1 hiγ)).1 rfl⟩
  have hsplit : dartPartSum s F Q w ∅ S =
      dartPartSum s F Q w ∅ (S.erase i) + ∑ A ∈ Hit, ∏ γ ∈ A, w γ := by
    unfold dartPartSum
    rw [← hKeep_eq]
    exact (sum_filter_add_sum_filter_not All (fun A => ∀ γ ∈ A, i ∉ F γ) _).symm
  suffices hHit : ∑ A ∈ Hit, ∏ γ ∈ A, w γ =
      ∑ γ ∈ s.filter (fun γ => i ∈ F γ ∧ F γ ⊆ S),
        w γ * dartPartSum s F Q w (Q γ) (S \ F γ) by
    rw [hsplit, hHit]; ring
  set Sγ := s.filter (fun γ => i ∈ F γ ∧ F γ ⊆ S)
  have huniq : ∀ A ∈ Hit, ∃! γ, γ ∈ A ∧ i ∈ F γ := by
    intro A hA
    obtain ⟨hAAll, hhit⟩ := mem_filter.mp hA
    obtain ⟨_, _, hpw⟩ := mem_filter.mp hAAll
    push Not at hhit
    obtain ⟨γ, hγA, hiγ⟩ := hhit
    refine ⟨γ, ⟨hγA, hiγ⟩, fun γ' ⟨hγ'A, hiγ'⟩ => ?_⟩
    by_contra hne
    exact disjoint_left.mp (hpw hγ'A hγA hne).1 hiγ' hiγ
  let pick : Finset Ω → Option Ω := fun A =>
    if h : A ∈ Hit then some (huniq A h).choose else none
  have hpick_mem : ∀ A ∈ Hit, pick A ∈ Sγ.image some := by
    intro A hA
    have hsp := (huniq A hA).choose_spec.1
    have hp : pick A = some (huniq A hA).choose := dif_pos hA
    rw [hp]
    obtain ⟨hAs, hU, _⟩ := mem_filter.mp (mem_filter.mp hA).1
    exact mem_image_of_mem some (mem_filter.mpr ⟨mem_powerset.mp hAs hsp.1, hsp.2, (hU _ hsp.1).1⟩)
  rw [← sum_fiberwise_of_maps_to hpick_mem,
    Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
  refine sum_congr rfl fun γ hγ => ?_
  obtain ⟨hγs, hiγ, hFγ⟩ := mem_filter.mp hγ
  unfold dartPartSum
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun A _ => A.erase γ) ?_ ?_ ?_ ?_
  · intro A hA
    obtain ⟨hAHit, hpick⟩ := mem_filter.mp hA
    have hsp := (huniq A hAHit).choose_spec.1
    have hγA : γ ∈ A := by
      have hp : pick A = some (huniq A hAHit).choose := dif_pos hAHit
      exact (Option.some.inj (hp.symm.trans hpick)) ▸ hsp.1
    obtain ⟨hAs, hAdm⟩ := mem_filter.mp (mem_filter.mp hAHit).1
    have hAdm' : DartAdm F Q ∅ S (insert γ (A.erase γ)) := by rwa [insert_erase hγA]
    have hdec := (dartAdm_insert_iff (notMem_erase γ A)).mp hAdm'
    rw [empty_union] at hdec
    exact mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset γ A).trans (mem_powerset.mp hAs)), hdec.2⟩
  · intro A₁ hA₁ A₂ hA₂ heq
    have h1 := mem_filter.mp hA₁
    have h2 := mem_filter.mp hA₂
    have hγ1 : γ ∈ A₁ := by
      have hp : pick A₁ = some (huniq A₁ h1.1).choose := dif_pos h1.1
      exact (Option.some.inj (hp.symm.trans h1.2)) ▸ (huniq A₁ h1.1).choose_spec.1.1
    have hγ2 : γ ∈ A₂ := by
      have hp : pick A₂ = some (huniq A₂ h2.1).choose := dif_pos h2.1
      exact (Option.some.inj (hp.symm.trans h2.2)) ▸ (huniq A₂ h2.1).choose_spec.1.1
    rw [← insert_erase hγ1, ← insert_erase hγ2, heq]
  · intro A' hA'
    obtain ⟨hA's, hAdm'⟩ := mem_filter.mp hA'
    have hγA' : γ ∉ A' := by
      intro hmem
      exact (mem_sdiff.mp ((hAdm'.1 γ hmem).1 hiγ)).2 hiγ
    have hAdm_ins : DartAdm F Q ∅ S (insert γ A') :=
      (dartAdm_insert_iff hγA').mpr ⟨⟨hFγ, disjoint_empty_right _⟩, by rwa [empty_union]⟩
    have hAll : insert γ A' ∈ All :=
      mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hγs (mem_powerset.mp hA's)), hAdm_ins⟩
    have hHit_ins : insert γ A' ∈ Hit :=
      mem_filter.mpr ⟨hAll, fun hno => hno γ (mem_insert_self γ A') hiγ⟩
    have hpick_eq : pick (insert γ A') = some γ := by
      rw [show pick (insert γ A') = some (huniq (insert γ A') hHit_ins).choose from dif_pos hHit_ins]
      exact congrArg some ((huniq (insert γ A') hHit_ins).choose_spec.2 γ ⟨mem_insert_self γ A', hiγ⟩).symm
    exact ⟨insert γ A', mem_filter.mpr ⟨hHit_ins, hpick_eq⟩, erase_insert hγA'⟩
  · intro A hA
    obtain ⟨hAHit, hpick⟩ := mem_filter.mp hA
    have hγA : γ ∈ A := by
      have hp : pick A = some (huniq A hAHit).choose := dif_pos hAHit
      exact (Option.some.inj (hp.symm.trans hpick)) ▸ (huniq A hAHit).choose_spec.1.1
    exact (mul_prod_erase A w hγA).symm

/-- Universal site-erasure identity for `Connected.required` and `Connected.coeff`:
for ANY function `Z : Finset ι → ℂ` with `Z ∅ = 1` and ANY site `i : ι`,
`Connected.required Z (fun S => Z S - Z (S.erase i)) T = if i ∈ T then Connected.coeff Z T else 0`. -/
theorem required_erase_site (Z : Finset ι → ℂ) (hZ : Z ∅ = 1) (i : ι) (T : Finset ι) :
    Connected.required Z (fun S => Z S - Z (S.erase i)) T =
      if i ∈ T then Connected.coeff Z T else 0 := by
  classical
  refine Decomp.required_unique Z (fun S => Z S - Z (S.erase i))
    (fun T => if i ∈ T then Connected.coeff Z T else 0) hZ (fun S => ?_) T
  rw [← Connected.recover Z hZ S, ← Connected.recover Z hZ (S.erase i)]
  set a : Connected.Piece ι → ℂ := fun C => Connected.coeff Z C.val
  set All := (Connected.inside S).powerset.filter (Connected.system ι).Allowed
  set Keep := All.filter (fun A => ∀ C ∈ A, i ∉ C.val)
  set Hit := All.filter (fun A => ¬ ∀ C ∈ A, i ∉ C.val)
  have hKeep : Keep = (Connected.inside (S.erase i)).powerset.filter (Connected.system ι).Allowed := by
    ext A
    simp only [Keep, All, mem_filter, mem_powerset, Connected.inside]
    constructor
    · rintro ⟨⟨hA, hAl⟩, hno⟩
      refine ⟨fun C hC => ?_, hAl⟩
      have hCS := (mem_filter.mp (hA hC)).2
      exact mem_filter.mpr ⟨mem_univ _, fun x hx => mem_erase.mpr ⟨fun hx' => hno C hC (hx' ▸ hx), hCS hx⟩⟩
    · rintro ⟨hA, hAl⟩
      refine ⟨⟨fun C hC => ?_, hAl⟩, fun C hC hiC => ?_⟩
      · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (hA hC)).2.trans (erase_subset i S)⟩
      · exact (mem_erase.mp ((mem_filter.mp (hA hC)).2 hiC)).1 rfl
  have hsplit : (Connected.system ι).partSum a (Connected.inside S) =
      (Connected.system ι).partSum a (Connected.inside (S.erase i)) + ∑ A ∈ Hit, ∏ C ∈ A, a C := by
    unfold PlacementSys.partSum
    rw [← hKeep]
    exact (sum_filter_add_sum_filter_not All (fun A => ∀ C ∈ A, i ∉ C.val) _).symm
  rw [hsplit, add_sub_cancel_left]
  -- Decompose `Hit` by the unique `C ∈ A` containing `i`.
  have huniq : ∀ A ∈ Hit, ∃! C : Connected.Piece ι, C ∈ A ∧ i ∈ C.val := by
    intro A hA
    obtain ⟨hAAll, hhit⟩ := mem_filter.mp hA
    obtain ⟨_, hAl⟩ := mem_filter.mp hAAll
    push Not at hhit
    obtain ⟨C, hCA, hiC⟩ := hhit
    refine ⟨C, ⟨hCA, hiC⟩, fun C' ⟨hC'A, hiC'⟩ => ?_⟩
    by_contra hne
    exact hAl C' hC'A C hCA hne ⟨i, mem_inter.mpr ⟨hiC', hiC⟩⟩
  let pick : Finset (Connected.Piece ι) → Finset ι := fun A =>
    if h : A ∈ Hit then (huniq A h).choose.val else ∅
  have hpick_mem : ∀ A ∈ Hit, pick A ∈ S.powerset.filter (fun T => i ∈ T) := by
    intro A hA
    have hsp := (huniq A hA).choose_spec.1
    have hp : pick A = (huniq A hA).choose.val := dif_pos hA
    rw [hp]
    have hSub := (mem_filter.mp (mem_powerset.mp (mem_filter.mp (mem_filter.mp hA).1).1 hsp.1)).2
    exact mem_filter.mpr ⟨mem_powerset.mpr hSub, hsp.2⟩
  simp_rw [ite_mul, zero_mul]
  rw [← sum_filter, ← sum_fiberwise_of_maps_to hpick_mem]
  refine sum_congr rfl fun T hT => ?_
  obtain ⟨hTS, hiT⟩ := mem_filter.mp hT
  have hTne : T.Nonempty := ⟨i, hiT⟩
  let C₀ : Connected.Piece ι := ⟨T, hTne⟩
  rw [← Connected.recover Z hZ (S \ T)]
  unfold PlacementSys.partSum
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun A _ => A.erase C₀) ?_ ?_ ?_ ?_
  · intro A hA
    obtain ⟨hAHit, hpick⟩ := mem_filter.mp hA
    have hsp := (huniq A hAHit).choose_spec.1
    have hC₀ : C₀ ∈ A := by
      have hp : pick A = (huniq A hAHit).choose.val := dif_pos hAHit
      have heq : C₀ = (huniq A hAHit).choose := Subtype.ext (hpick.symm.trans hp)
      exact heq ▸ hsp.1
    obtain ⟨hAs, hAl⟩ := mem_filter.mp (mem_filter.mp hAHit).1
    refine mem_filter.mpr ⟨mem_powerset.mpr fun C hC => ?_, ?_⟩
    · have hne : C ≠ C₀ := ne_of_mem_erase hC
      have hCA : C ∈ A := mem_of_mem_erase hC
      have hCS := (mem_filter.mp (mem_powerset.mp hAs hCA)).2
      refine mem_filter.mpr ⟨mem_univ _, fun x hx => mem_sdiff.mpr ⟨hCS hx, fun hxT => ?_⟩⟩
      exact hAl C hCA C₀ hC₀ hne ⟨x, mem_inter.mpr ⟨hx, hxT⟩⟩
    · intro C₁ hC₁ C₂ hC₂ hne
      exact hAl C₁ (mem_of_mem_erase hC₁) C₂ (mem_of_mem_erase hC₂) hne
  · intro A₁ hA₁ A₂ hA₂ heq
    have h1 := mem_filter.mp hA₁
    have h2 := mem_filter.mp hA₂
    have hC1 : C₀ ∈ A₁ := by
      have hp : pick A₁ = (huniq A₁ h1.1).choose.val := dif_pos h1.1
      have he : C₀ = (huniq A₁ h1.1).choose := Subtype.ext (h1.2.symm.trans hp)
      exact he ▸ (huniq A₁ h1.1).choose_spec.1.1
    have hC2 : C₀ ∈ A₂ := by
      have hp : pick A₂ = (huniq A₂ h2.1).choose.val := dif_pos h2.1
      have he : C₀ = (huniq A₂ h2.1).choose := Subtype.ext (h2.2.symm.trans hp)
      exact he ▸ (huniq A₂ h2.1).choose_spec.1.1
    rw [← insert_erase hC1, ← insert_erase hC2, heq]
  · intro A' hA'
    obtain ⟨hA's, hAl'⟩ := mem_filter.mp hA'
    have hC₀A' : C₀ ∉ A' := by
      intro hmem
      have hsub := (mem_filter.mp (mem_powerset.mp hA's hmem)).2
      exact (mem_sdiff.mp (hsub hiT)).2 hiT
    have hAll : insert C₀ A' ∈ All := by
      refine mem_filter.mpr ⟨mem_powerset.mpr fun C hC => ?_, ?_⟩
      · rcases mem_insert.mp hC with rfl | hC'
        · exact mem_filter.mpr ⟨mem_univ _, mem_powerset.mp hTS⟩
        · exact mem_filter.mpr ⟨mem_univ _,
            (mem_filter.mp (mem_powerset.mp hA's hC')).2.trans sdiff_subset⟩
      · intro C₁ hC₁ C₂ hC₂ hne ⟨x, hx⟩
        obtain ⟨hx1, hx2⟩ := mem_inter.mp hx
        rcases mem_insert.mp hC₁ with rfl | h1 <;> rcases mem_insert.mp hC₂ with rfl | h2
        · exact hne rfl
        · exact (mem_sdiff.mp ((mem_filter.mp (mem_powerset.mp hA's h2)).2 hx2)).2 hx1
        · exact (mem_sdiff.mp ((mem_filter.mp (mem_powerset.mp hA's h1)).2 hx1)).2 hx2
        · exact hAl' C₁ h1 C₂ h2 hne ⟨x, mem_inter.mpr ⟨hx1, hx2⟩⟩
    have hHit_ins : insert C₀ A' ∈ Hit :=
      mem_filter.mpr ⟨hAll, fun hno => hno C₀ (mem_insert_self C₀ A') hiT⟩
    have hpick_eq : pick (insert C₀ A') = T := by
      have hp : pick (insert C₀ A') = (huniq (insert C₀ A') hHit_ins).choose.val := dif_pos hHit_ins
      rw [hp]
      exact congrArg Subtype.val
        ((huniq (insert C₀ A') hHit_ins).choose_spec.2 C₀ ⟨mem_insert_self C₀ A', hiT⟩).symm
    exact ⟨insert C₀ A', mem_filter.mpr ⟨hHit_ins, hpick_eq⟩, erase_insert hC₀A'⟩
  · intro A hA
    obtain ⟨hAHit, hpick⟩ := mem_filter.mp hA
    have hC₀ : C₀ ∈ A := by
      have hp : pick A = (huniq A hAHit).choose.val := dif_pos hAHit
      have he : C₀ = (huniq A hAHit).choose := Subtype.ext (hpick.symm.trans hp)
      exact he ▸ (huniq A hAHit).choose_spec.1.1
    exact (mul_prod_erase A a hC₀).symm

/-- Exact equality between the B20 site load of `Connected.coeff Z` at site `i` and the
connected cost of the site-erasure difference `S ↦ Z S - Z (S.erase i)`. -/
theorem load_eq_cost_erase_site (Z : Finset ι → ℂ) (hZ : Z ∅ = 1) (δ : ℝ) (i : ι) :
    (Connected.system ι).load δ (fun C => ‖Connected.coeff Z C.val‖) univ i =
      Connected.cost Z (fun S => Z S - Z (S.erase i)) δ := by
  classical
  unfold Connected.cost PlacementSys.load PlacementSys.vw
  simp_rw [required_erase_site Z hZ i]
  rw [show (∑ T : Finset ι, ‖if i ∈ T then Connected.coeff Z T else 0‖ * Real.exp (δ * (T.card : ℝ))) =
      ∑ T ∈ univ.filter (fun T : Finset ι => i ∈ T),
        ‖Connected.coeff Z T‖ * Real.exp (δ * (T.card : ℝ)) by
    rw [Finset.sum_filter]
    refine sum_congr rfl fun T _ => by split_ifs <;> simp]
  refine Finset.sum_bij (fun C _ => C.val) ?_ ?_ ?_ ?_
  · intro C hC
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hC).2⟩
  · intro C₁ _ C₂ _ h; exact Subtype.ext h
  · intro T hT
    have hiT : i ∈ T := (mem_filter.mp hT).2
    exact ⟨⟨T, ⟨i, hiT⟩⟩, mem_filter.mpr ⟨mem_univ _, hiT⟩, rfl⟩
  · intro C _; exact mul_comm _ _

/-- **Sitewise B20 load bound for `mkDartGas`**: under the uniform per-dart bound `≤ α`,
the B20 load at every site `i` is bounded by the absolute sum of components covering `i`
weighted by `exp(δ |F γ|) * (1 + α)^|Q γ|`. -/
theorem mkDartGas_load_le (s : Finset Ω) (F : Ω → Finset ι) (hF : ∀ γ ∈ s, (F γ).Nonempty)
    (Q : Ω → Finset D) (w : Ω → ℂ) {δ α : ℝ} (hα0 : 0 ≤ α)
    (hα : ∀ q : D,
      ∑ γ ∈ s.filter (fun γ => q ∈ Q γ),
        ‖w γ‖ * Real.exp (δ * ((F γ).card : ℝ)) * (1 + α) ^ (Q γ).card ≤ α)
    (i : ι) :
    (Connected.system ι).load δ
        (fun C => ‖Connected.coeff (mkDartGas s F hF Q w).Z C.val‖) univ i ≤
      ∑ γ ∈ s.filter (fun γ => i ∈ F γ),
        ‖w γ‖ * Real.exp (δ * ((F γ).card : ℝ)) * (1 + α) ^ (Q γ).card := by
  let G := mkDartGas s F hF Q w
  rw [load_eq_cost_erase_site G.Z G.hZ δ i]
  have hform : DartHardCoreForm G (s.filter (fun γ => i ∈ F γ)) F Q w
      (fun S => G.Z S - G.Z (S.erase i)) := by
    intro S
    change dartPartSum s F Q w ∅ S - dartPartSum s F Q w ∅ (S.erase i) = _
    rw [dartPartSum_erase_site s F Q w i S]
    refine sum_congr ?_ fun _ _ => rfl
    ext γ; simp [and_assoc]
  exact cost_le_dartHardCore G hform hα0 hα

/-- **B20 `Qsum` bound for `mkDartGas`**. -/
theorem mkDartGas_Qsum_le (s : Finset Ω) (F : Ω → Finset ι) (hF : ∀ γ ∈ s, (F γ).Nonempty)
    (Q : Ω → Finset D) (w : Ω → ℂ) {δ α : ℝ} (hα0 : 0 ≤ α)
    (hα : ∀ q : D,
      ∑ γ ∈ s.filter (fun γ => q ∈ Q γ),
        ‖w γ‖ * Real.exp (δ * ((F γ).card : ℝ)) * (1 + α) ^ (Q γ).card ≤ α) :
    (Connected.system ι).Qsum δ
        (fun C => ‖Connected.coeff (mkDartGas s F hF Q w).Z C.val‖) univ ≤
      ∑ i : ι, (∑ γ ∈ s.filter (fun γ => i ∈ F γ),
        ‖w γ‖ * Real.exp (δ * ((F γ).card : ℝ)) * (1 + α) ^ (Q γ).card) ^ 2 := by
  unfold PlacementSys.Qsum
  refine sum_le_sum fun i _ => ?_
  have hnn : 0 ≤ (Connected.system ι).load δ
      (fun C => ‖Connected.coeff (mkDartGas s F hF Q w).Z C.val‖) univ i :=
    sum_nonneg fun C _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  exact pow_le_pow_left₀ hnn (mkDartGas_load_le s F hF Q w hα0 hα i) 2

/-- Restricting any gas `Z` (`Z ∅ = 1`) to subsets of `U` keeps `Connected.coeff` unchanged
on subsets of `U` and zeros it outside `U`. -/
theorem coeff_restrict (Z : Finset ι → ℂ) (hZ : Z ∅ = 1) (U : Finset ι) (T : Finset ι) :
    Connected.coeff (fun S => Z (S ∩ U)) T = if T ⊆ U then Connected.coeff Z T else 0 := by
  classical
  induction T using Finset.strongInduction with
  | H T ih =>
    rw [Connected.coeff_formula (fun S => Z (S ∩ U)) T]
    by_cases hTU : T ⊆ U
    · rw [if_pos hTU, inter_eq_left.mpr hTU, Connected.coeff_formula Z T]
      congr 1
      unfold PlacementSys.partSum
      refine sum_congr rfl fun A hA => prod_congr rfl fun C hC => ?_
      have hCT : C.val ⊂ T := (mem_filter.mp (mem_powerset.mp (mem_filter.mp hA).1 hC)).2
      dsimp only
      rw [ih C.val hCT, if_pos (hCT.subset.trans hTU)]
    · rw [if_neg hTU]
      have hsub : T ∩ U ⊂ T := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun he => hTU ?_⟩
        rw [← he]; exact inter_subset_right
      set aU : Connected.Piece ι → ℂ := fun C => Connected.coeff (fun S => Z (S ∩ U)) C.val
      have haU : ∀ C ∈ Connected.proper T, aU C = if C.val ⊆ U then Connected.coeff Z C.val else 0 :=
        fun C hC => ih C.val (mem_filter.mp hC).2
      have hpart : (Connected.system ι).partSum aU (Connected.proper T) =
          (Connected.system ι).partSum aU (Connected.inside (T ∩ U)) := by
        unfold PlacementSys.partSum
        have hinc : (Connected.inside (T ∩ U)).powerset.filter (Connected.system ι).Allowed ⊆
            (Connected.proper T).powerset.filter (Connected.system ι).Allowed := by
          intro A hA
          obtain ⟨hAs, hAl⟩ := mem_filter.mp hA
          refine mem_filter.mpr ⟨mem_powerset.mpr fun C hC => ?_, hAl⟩
          have hCU := (mem_filter.mp (mem_powerset.mp hAs hC)).2
          exact mem_filter.mpr ⟨mem_univ _, Finset.ssubset_of_subset_of_ssubset hCU hsub⟩
        refine (sum_subset hinc fun A hA hnot => ?_).symm
        obtain ⟨hAs, hAl⟩ := mem_filter.mp hA
        have hex : ∃ C ∈ A, ¬ C.val ⊆ U := by
          by_contra hall
          push Not at hall
          apply hnot
          refine mem_filter.mpr ⟨mem_powerset.mpr fun C hC => ?_, hAl⟩
          have hCT := (mem_filter.mp (mem_powerset.mp hAs hC)).2
          exact mem_filter.mpr ⟨mem_univ _, subset_inter hCT.subset (hall C hC)⟩
        obtain ⟨C, hCA, hCU⟩ := hex
        refine prod_eq_zero hCA ?_
        rw [haU C (mem_powerset.mp hAs hCA), if_neg hCU]
      have hZU : (fun S => Z (S ∩ U)) ∅ = 1 := by simpa using hZ
      rw [hpart, Connected.recover (fun S => Z (S ∩ U)) hZU (T ∩ U)]
      simp [inter_assoc, inter_self]

omit [Fintype ι] [DecidableEq D] [DecidableEq Ω] in
lemma dartPartSum_inter (s : Finset Ω) (F : Ω → Finset ι) (Q : Ω → Finset D) (w : Ω → ℂ)
    (U : Finset ι) (B : Finset D) (S : Finset ι) :
    dartPartSum (s.filter (fun γ => F γ ⊆ U)) F Q w B S =
      dartPartSum s F Q w B (S ∩ U) := by
  classical
  unfold dartPartSum
  refine sum_congr ?_ fun _ _ => rfl
  ext A
  simp only [mem_filter, mem_powerset]
  constructor
  · rintro ⟨hAs, hU, hpw⟩
    refine ⟨fun γ hγ => (mem_filter.mp (hAs hγ)).1,
      ⟨fun γ hγ => ⟨subset_inter (hU γ hγ).1 (mem_filter.mp (hAs hγ)).2, (hU γ hγ).2⟩, hpw⟩⟩
  · rintro ⟨hAs, hU, hpw⟩
    refine ⟨fun γ hγ => mem_filter.mpr ⟨hAs hγ, (hU γ hγ).1.trans inter_subset_right⟩,
      ⟨fun γ hγ => ⟨(hU γ hγ).1.trans inter_subset_left, (hU γ hγ).2⟩, hpw⟩⟩

/-- **Exact signed linear-sum discrepancy bound for `mkDartGas`** (using `[LinearOrder ι]` to
partition nonempty supports by their minimum site `T.min'` with zero overcounting). -/
theorem mkDartGas_signed_diff_le [LinearOrder ι] (s : Finset Ω) (F : Ω → Finset ι)
    (hF : ∀ γ ∈ s, (F γ).Nonempty) (Q : Ω → Finset D) (w : Ω → ℂ) {δ α : ℝ} (hα0 : 0 ≤ α)
    (hα : ∀ q : D,
      ∑ γ ∈ s.filter (fun γ => q ∈ Q γ),
        ‖w γ‖ * Real.exp (δ * ((F γ).card : ℝ)) * (1 + α) ^ (Q γ).card ≤ α) :
    ∑ C : Connected.Piece ι,
        ‖Connected.coeff (mkDartGas s F hF Q w).Z C.val -
          ∑ γ ∈ s.filter (fun γ => F γ = C.val), w γ‖ * Real.exp (δ * (C.val.card : ℝ)) ≤
      ∑ γ ∈ s, ‖w γ‖ * Real.exp (δ * ((F γ).card : ℝ)) * ((1 + α) ^ (Q γ).card - 1) := by
  classical
  let G := mkDartGas s F hF Q w
  let Uge : ι → Finset ι := fun i => univ.filter (fun x : ι => i ≤ x)
  let sMin : ι → Finset Ω := fun i => s.filter (fun γ => i ∈ F γ ∧ F γ ⊆ Uge i)
  -- Per minimum site `i`, restrict `G` to `Uge i`.
  have hper (i : ι) :
      ∑ C ∈ univ.filter (fun C : Connected.Piece ι => C.val.min' C.property = i),
          ‖Connected.coeff G.Z C.val -
            ∑ γ ∈ s.filter (fun γ => F γ = C.val), w γ‖ * Real.exp (δ * (C.val.card : ℝ)) ≤
        ∑ γ ∈ sMin i, ‖w γ‖ * Real.exp (δ * ((F γ).card : ℝ)) * ((1 + α) ^ (Q γ).card - 1) := by
    let si := s.filter (fun γ => F γ ⊆ Uge i)
    have hFi : ∀ γ ∈ si, (F γ).Nonempty := fun γ hγ => hF γ (mem_filter.mp hγ).1
    let Gi := mkDartGas si F hFi Q w
    have hGiZ : Gi.Z = fun S => G.Z (S ∩ Uge i) := by
      funext S
      exact dartPartSum_inter s F Q w (Uge i) ∅ S
    have hαi : ∀ q : D,
        ∑ γ ∈ si.filter (fun γ => q ∈ Q γ),
          ‖w γ‖ * Real.exp (δ * ((F γ).card : ℝ)) * (1 + α) ^ (Q γ).card ≤ α := fun q => by
      have hsub : si.filter (fun γ => q ∈ Q γ) ⊆ s.filter (fun γ => q ∈ Q γ) :=
        fun γ hγ => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hγ).1).1, (mem_filter.mp hγ).2⟩
      exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans (hα q)
    -- `Δ_i = Δ_i^0 - ∑_{γ ∈ sMin i} w γ * shiftDiff Gi (F γ) (Q γ)`
    let Δi : Finset ι → ℂ := fun S => Gi.Z S - Gi.Z (S.erase i)
    let Δi0 : Finset ι → ℂ := fun S => ∑ γ ∈ sMin i, w γ * shiftAvoid Gi (F γ) ∅ S
    let Err : Finset ι → ℂ := fun S => Δi0 S - Δi S
    have hErr_eq : Err = fun S => ∑ γ ∈ sMin i, w γ * shiftDiff Gi (F γ) (Q γ) S := by
      funext S
      have hΔ : Δi S = ∑ γ ∈ sMin i, w γ * shiftAvoid Gi (F γ) (Q γ) S := by
        change dartPartSum si F Q w ∅ S - dartPartSum si F Q w ∅ (S.erase i) = _
        rw [dartPartSum_erase_site si F Q w i S]
        have hsub_eq : si.filter (fun γ => i ∈ F γ ∧ F γ ⊆ S) =
            (sMin i).filter (fun γ => F γ ⊆ S) := by
          ext γ; simp only [si, sMin, mem_filter]; tauto
        rw [hsub_eq, Finset.sum_filter]
        refine sum_congr rfl fun γ _ => ?_
        unfold shiftAvoid
        split_ifs <;> simp [Gi, mkDartGas]
      simp only [Err, Δi0, hΔ, ← Finset.sum_sub_distrib, shiftDiff, mul_sub]
    have hcost_Err : Connected.cost Gi.Z Err δ ≤
        ∑ γ ∈ sMin i, ‖w γ‖ * Real.exp (δ * ((F γ).card : ℝ)) * ((1 + α) ^ (Q γ).card - 1) := by
      rw [hErr_eq]
      refine (cost_sum_le Gi.Z Gi.hZ (sMin i) _ δ).trans (sum_le_sum fun γ _ => ?_)
      rw [cost_smul Gi.Z _ Gi.hZ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (cost_shift_diff_le Gi hα0 hαi (F γ) (Q γ)) (norm_nonneg _)
    -- Identify `Connected.required Gi.Z Err T` on every `T` with `min' T = i`.
    have hreq_Δi0 : ∀ T, Connected.required Gi.Z Δi0 T =
        ∑ γ ∈ (sMin i).filter (fun γ => F γ = T), w γ := by
      intro T
      have hform : Decomp.HardCoreForm (sMin i) F w Gi.Z Δi0 := by
        intro S
        simp only [Δi0, shiftAvoid, Gi.hZavoid_empty, Finset.sum_filter]
        exact sum_congr rfl fun γ _ => by split_ifs <;> simp
      exact Decomp.required_hardcore Gi.hZ hform T
    have hLHS_le :
        ∑ C ∈ univ.filter (fun C : Connected.Piece ι => C.val.min' C.property = i),
            ‖Connected.coeff G.Z C.val -
              ∑ γ ∈ s.filter (fun γ => F γ = C.val), w γ‖ * Real.exp (δ * (C.val.card : ℝ)) ≤
          Connected.cost Gi.Z Err δ := by
      unfold Connected.cost
      have hinj : Set.InjOn (Subtype.val : Connected.Piece ι → Finset ι)
          ((univ.filter fun C : Connected.Piece ι => C.val.min' C.property = i) :
            Set (Connected.Piece ι)) := fun _ _ _ _ h => Subtype.ext h
      have hsub_univ : (univ.filter fun C : Connected.Piece ι => C.val.min' C.property = i).image
          Subtype.val ⊆ (univ : Finset (Finset ι)) := subset_univ _
      calc ∑ C ∈ univ.filter (fun C : Connected.Piece ι => C.val.min' C.property = i),
              ‖Connected.coeff G.Z C.val -
                ∑ γ ∈ s.filter (fun γ => F γ = C.val), w γ‖ * Real.exp (δ * (C.val.card : ℝ))
          = ∑ C ∈ univ.filter (fun C : Connected.Piece ι => C.val.min' C.property = i),
              ‖Connected.required Gi.Z Err C.val‖ * Real.exp (δ * (C.val.card : ℝ)) := by
            refine sum_congr rfl fun C hC => ?_
            have hmin : C.val.min' C.property = i := (mem_filter.mp hC).2
            have hiC : i ∈ C.val := hmin ▸ min'_mem C.val C.property
            have hCU : C.val ⊆ Uge i := fun x hx =>
              mem_filter.mpr ⟨mem_univ _, hmin ▸ min'_le C.val x hx⟩
            have hreq : Connected.required Gi.Z Err C.val =
                (∑ γ ∈ s.filter (fun γ => F γ = C.val), w γ) - Connected.coeff G.Z C.val := by
              rw [required_sub Gi.Z Δi0 Δi Gi.hZ C.val, hreq_Δi0 C.val,
                required_erase_site Gi.Z Gi.hZ i C.val, if_pos hiC, hGiZ,
                coeff_restrict G.Z G.hZ (Uge i) C.val, if_pos hCU]
              congr 1
              refine sum_congr ?_ fun _ _ => rfl
              ext γ
              simp only [sMin, mem_filter]
              constructor
              · rintro ⟨⟨hγs, _, _⟩, hFγ⟩; exact ⟨hγs, hFγ⟩
              · rintro ⟨hγs, hFγ⟩; exact ⟨⟨hγs, hFγ ▸ hiC, hFγ ▸ hCU⟩, hFγ⟩
            rw [hreq, norm_sub_rev]
        _ = ∑ T ∈ (univ.filter fun C : Connected.Piece ι => C.val.min' C.property = i).image
                Subtype.val,
              ‖Connected.required Gi.Z Err T‖ * Real.exp (δ * (T.card : ℝ)) :=
            (Finset.sum_image (f := fun T => ‖Connected.required Gi.Z Err T‖ * Real.exp (δ * (T.card : ℝ)))
              hinj).symm
        _ ≤ ∑ T : Finset ι, ‖Connected.required Gi.Z Err T‖ * Real.exp (δ * (T.card : ℝ)) :=
            sum_le_sum_of_subset_of_nonneg hsub_univ
              (fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
    exact hLHS_le.trans hcost_Err
  -- Sum over all minimum sites `i : ι`.
  have hLHS : (∑ C : Connected.Piece ι,
      ‖Connected.coeff G.Z C.val - ∑ γ ∈ s.filter (fun γ => F γ = C.val), w γ‖ *
        Real.exp (δ * (C.val.card : ℝ))) =
      ∑ i : ι, ∑ C ∈ univ.filter (fun C : Connected.Piece ι => C.val.min' C.property = i),
        ‖Connected.coeff G.Z C.val - ∑ γ ∈ s.filter (fun γ => F γ = C.val), w γ‖ *
          Real.exp (δ * (C.val.card : ℝ)) :=
    (Finset.sum_fiberwise univ (fun C : Connected.Piece ι => C.val.min' C.property) _).symm
  have hRHS : (∑ i : ι, ∑ γ ∈ sMin i,
      ‖w γ‖ * Real.exp (δ * ((F γ).card : ℝ)) * ((1 + α) ^ (Q γ).card - 1)) =
      ∑ γ ∈ s, ‖w γ‖ * Real.exp (δ * ((F γ).card : ℝ)) * ((1 + α) ^ (Q γ).card - 1) := by
    let g : Ω → Option ι := fun γ => if h : (F γ).Nonempty then some ((F γ).min' h) else none
    have hmap : ∀ γ ∈ s, g γ ∈ (univ : Finset ι).image some := fun γ hγ => by
      simp only [g, dif_pos (hF γ hγ)]
      exact mem_image_of_mem some (mem_univ _)
    rw [← Finset.sum_fiberwise_of_maps_to hmap,
      Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
    refine sum_congr rfl fun i _ => sum_congr ?_ fun _ _ => rfl
    ext γ
    simp only [sMin, Uge, mem_filter]
    constructor
    · rintro ⟨hγs, hiγ, hFU⟩
      have hne := hF γ hγs
      refine ⟨hγs, ?_⟩
      simp only [g, dif_pos hne, Option.some.injEq]
      exact le_antisymm (min'_le _ i hiγ) (le_min' _ _ _ fun x hx => (mem_filter.mp (hFU hx)).2)
    · rintro ⟨hγs, hg⟩
      have hne := hF γ hγs
      simp only [g, dif_pos hne, Option.some.injEq] at hg
      exact ⟨hγs, hg ▸ min'_mem _ hne, fun x hx => mem_filter.mpr ⟨mem_univ _, hg ▸ min'_le _ x hx⟩⟩
  rw [hLHS, ← hRHS]
  exact sum_le_sum fun i _ => hper i

/-- **Signed linear-sum discrepancy at `δ = 0`**:
`‖(∑ C, coeff Z C) - ∑_{γ ∈ s} w γ‖ ≤ ∑_{γ ∈ s} ‖w γ‖ * ((1 + α)^|Q γ| - 1)`. -/
theorem mkDartGas_signed_sum_diff_le [LinearOrder ι] (s : Finset Ω) (F : Ω → Finset ι)
    (hF : ∀ γ ∈ s, (F γ).Nonempty) (Q : Ω → Finset D) (w : Ω → ℂ) {δ α : ℝ}
    (hδ : 0 ≤ δ) (hα0 : 0 ≤ α)
    (hα : ∀ q : D,
      ∑ γ ∈ s.filter (fun γ => q ∈ Q γ),
        ‖w γ‖ * Real.exp (δ * ((F γ).card : ℝ)) * (1 + α) ^ (Q γ).card ≤ α) :
    ‖(∑ C : Connected.Piece ι, Connected.coeff (mkDartGas s F hF Q w).Z C.val) -
        ∑ γ ∈ s, w γ‖ ≤
      ∑ γ ∈ s, ‖w γ‖ * Real.exp (δ * ((F γ).card : ℝ)) * ((1 + α) ^ (Q γ).card - 1) := by
  classical
  have hfib : ∑ γ ∈ s, w γ =
      ∑ C : Connected.Piece ι, ∑ γ ∈ s.filter (fun γ => F γ = C.val), w γ := by
    have h1 := (Finset.sum_fiberwise_of_maps_to (s := s) (t := (univ : Finset (Connected.Piece ι)).image Subtype.val)
      (g := F) (fun γ hγ => mem_image.mpr ⟨⟨F γ, hF γ hγ⟩, mem_univ _, rfl⟩) w).symm
    rw [h1, Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
  rw [hfib, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum fun C _ => ?_).trans (mkDartGas_signed_diff_le s F hF Q w hα0 hα)
  have hexp : 1 ≤ Real.exp (δ * (C.val.card : ℝ)) :=
    Real.one_le_exp (mul_nonneg hδ (Nat.cast_nonneg _))
  exact le_mul_of_one_le_right (norm_nonneg _) hexp

/-- **Complete upper bound on `Connected.exponent` for `mkDartGas`**:
combines the exact signed sum `∑ (w γ).re`, the dart-collision linear discrepancy
`∑ ‖w γ‖ e^{δ|F γ|} ((1+α)^|Q γ| - 1)`, and the B20 square load. -/
theorem mkDartGas_exponent_le [LinearOrder ι] (s : Finset Ω) (F : Ω → Finset ι)
    (hF : ∀ γ ∈ s, (F γ).Nonempty) (Q : Ω → Finset D) (w : Ω → ℂ) {δ α : ℝ}
    (hδ : 0 < δ) (hα0 : 0 ≤ α)
    (hα : ∀ q : D,
      ∑ γ ∈ s.filter (fun γ => q ∈ Q γ),
        ‖w γ‖ * Real.exp (δ * ((F γ).card : ℝ)) * (1 + α) ^ (Q γ).card ≤ α) :
    Connected.exponent (mkDartGas s F hF Q w).Z δ ≤
      (∑ γ ∈ s, w γ).re +
      (∑ γ ∈ s, ‖w γ‖ * Real.exp (δ * ((F γ).card : ℝ)) * ((1 + α) ^ (Q γ).card - 1)) +
      SCCube.b20C δ * ∑ i : ι, (∑ γ ∈ s.filter (fun γ => i ∈ F γ),
        ‖w γ‖ * Real.exp (δ * ((F γ).card : ℝ)) * (1 + α) ^ (Q γ).card) ^ 2 := by
  unfold Connected.exponent
  have hre : (∑ C : Connected.Piece ι, Connected.coeff (mkDartGas s F hF Q w).Z C.val).re ≤
      (∑ γ ∈ s, w γ).re +
        ∑ γ ∈ s, ‖w γ‖ * Real.exp (δ * ((F γ).card : ℝ)) * ((1 + α) ^ (Q γ).card - 1) := by
    have hdiff := mkDartGas_signed_sum_diff_le s F hF Q w hδ.le hα0 hα
    have hre_le : ((∑ C : Connected.Piece ι, Connected.coeff (mkDartGas s F hF Q w).Z C.val) -
        ∑ γ ∈ s, w γ).re ≤ ‖(∑ C : Connected.Piece ι, Connected.coeff (mkDartGas s F hF Q w).Z C.val) -
        ∑ γ ∈ s, w γ‖ := Complex.re_le_norm _
    rw [Complex.sub_re] at hre_le
    linarith
  have hb20 : 0 ≤ SCCube.b20C δ := by
    unfold SCCube.b20C
    have hmin : 0 < min (1 / 8 : ℝ) (δ / 4) := lt_min (by norm_num) (by linarith)
    positivity
  have hQ := mkDartGas_Qsum_le s F hF Q w hα0 hα
  linarith [mul_le_mul_of_nonneg_left hQ hb20]

end CanonicalGas

/-! ## 4. Component-polymer assembly for `Fibre.joint` -/

section PolymerAssembly
variable {ι D P_perm Comp : Type} [Fintype ι] [DecidableEq ι] [DecidableEq D]
  [DecidableEq P_perm] [Fintype Comp] [DecidableEq Comp]
  {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ}

/-- A single-component polymer system for required placements: each `c : Comp` carries a
footprint `F c`, dart set `Q c`, permanent signature `sig c ⊆ P₀`, marked set `mk c : Finset (Fin t)`,
and complex weight `wtC c`. Admissible collections have pairwise disjoint footprints, darts,
permanent signatures, and marked sets. -/
structure ReqCompSys (ι D Comp : Type) (t : ℕ) [DecidableEq ι] [DecidableEq D] [DecidableEq Comp]
    (P₀ : Finset ℕ) where
  F : Comp → Finset ι
  Q : Comp → Finset D
  sig : Comp → Finset ℕ
  hsig : ∀ c, sig c ⊆ P₀
  marks : Comp → Finset (Fin t)
  wtC : Comp → ℂ
  compat : Comp → Comp → Bool
  hcompat : ∀ a b, compat a b = true →
    Disjoint (F a) (F b) ∧ Disjoint (Q a) (Q b) ∧ Disjoint (sig a) (sig b) ∧ Disjoint (marks a) (marks b)

/-- Nonnegative polymer weight of a single required component `c`, carrying its footprint price
`exp(δ |F c|)`, its dart-avoidance price `(1 + α)^|Q c|`, and its inverse permanent-signature
price `(B₀ * ρ)^(-|sig c|)`. -/
def compWeight {P₀ : Finset ℕ} (S : ReqCompSys ι D Comp t P₀) (B₀ ρ δ α : ℝ) (c : Comp) : ℝ :=
  ‖S.wtC c‖ * Real.exp (δ * ((S.F c).card : ℝ)) * (1 + α) ^ (S.Q c).card /
    (B₀ * ρ) ^ (S.sig c).card

omit [Fintype ι] [Fintype Comp] in
lemma compWeight_nonneg {P₀ : Finset ℕ} (S : ReqCompSys ι D Comp t P₀)
    {B₀ ρ δ α : ℝ} (hB₀ : 0 < B₀) (hρ : 0 < ρ) (hα0 : 0 ≤ α) (c : Comp) :
    0 ≤ compWeight S B₀ ρ δ α c := by
  unfold compWeight
  positivity

lemma witness_wt_inv {P₀ : Finset ℕ} {B₀ ρ : ℝ} (hB₀ : 0 < B₀) (hρ : 0 < ρ)
    (D : Witness.Sig P₀) :
    B₀ / Witness.wt P₀ B₀ ρ D = ((B₀ * ρ) ^ D.val.card)⁻¹ := by
  unfold Witness.wt
  rw [pow_add, pow_one, mul_pow]
  field_simp [hB₀.ne', hρ.ne']

omit [Fintype ι] [Fintype Comp] in
lemma prod_compWeight_eq {P₀ : Finset ℕ} (S : ReqCompSys ι D Comp t P₀)
    {B₀ ρ δ α : ℝ}
    {A : Finset Comp} (hAdm : altNamed.Polymer.Adm S.marks S.compat A) :
    ∏ c ∈ A, compWeight S B₀ ρ δ α c =
      (‖∏ c ∈ A, S.wtC c‖ * Real.exp (δ * ((A.biUnion S.F).card : ℝ)) *
        (1 + α) ^ (A.biUnion S.Q).card) /
      (B₀ * ρ) ^ (A.biUnion S.sig).card := by
  have hdjF : (A : Set Comp).PairwiseDisjoint S.F := fun a ha b hb hne =>
    (S.hcompat a b (hAdm a ha b hb hne).1).1
  have hdjQ : (A : Set Comp).PairwiseDisjoint S.Q := fun a ha b hb hne =>
    (S.hcompat a b (hAdm a ha b hb hne).1).2.1
  have hdjS : (A : Set Comp).PairwiseDisjoint S.sig := fun a ha b hb hne =>
    (S.hcompat a b (hAdm a ha b hb hne).1).2.2.1
  rw [card_biUnion hdjF, card_biUnion hdjQ, card_biUnion hdjS]
  unfold compWeight
  rw [prod_div_distrib, prod_mul_distrib, prod_mul_distrib, norm_prod,
    ← Real.exp_sum, ← Finset.mul_sum, Nat.cast_sum, ← prod_pow_eq_pow_sum]
  congr 1
  rw [← prod_pow_eq_pow_sum]

/-- **Component-polymer domination of `Fibre.joint` (abstract form)**:
If for every permanent signature `D` and allowed marked set `J`, the sum over keys allowing `J`
of `Connected.cost G.Z (R D k) δ` is bounded by the sum over admissible component sets `A` with
`A.biUnion marks = J` and `A.biUnion sig = D.val` of their dart-hard-core weights, then `Fibre.joint`
is dominated uniformly by `altNamed.Polymer.cost S.marks (compWeight S B₀ ρ δ α) S.compat`. -/
theorem joint_le_polymer_cost {P₀ : Finset ℕ} (S : ReqCompSys ι D Comp t P₀)
    {B₀ ρ δ α : ℝ} (hB₀ : 1 ≤ B₀) (hρ : 0 < ρ) (hα0 : 0 ≤ α)
    (M : Finset (Fin t) → Witness.Sig P₀ → ℝ)
    (hM : ∀ (J : Finset (Fin t)) (D : Witness.Sig P₀),
      M J D ≤ B₀ / Witness.wt P₀ B₀ ρ D *
        ∑ A ∈ (altNamed.Polymer.configs S.marks S.compat J).filter (fun A => A.biUnion S.sig = D.val),
          ‖∏ c ∈ A, S.wtC c‖ * Real.exp (δ * ((A.biUnion S.F).card : ℝ)) *
            (1 + α) ^ (A.biUnion S.Q).card)
    (J : Finset (Fin t)) :
    max (if J = ∅ then (1 : ℝ) else 0) (univ.sup' ⟨Fibre.empty P₀, mem_univ _⟩ (M J)) ≤
      altNamed.Polymer.cost S.marks (compWeight S B₀ ρ δ α) S.compat J := by
  have hB0 : 0 < B₀ := zero_lt_one.trans_le hB₀
  have hwt := compWeight_nonneg S (δ := δ) hB0 hρ hα0
  have hcost0 : 0 ≤ altNamed.Polymer.cost S.marks (compWeight S B₀ ρ δ α) S.compat J :=
    altNamed.Polymer.cost_nonneg hwt J
  refine max_le ?_ (Finset.sup'_le _ _ fun D _ => ?_)
  · by_cases hJ : J = ∅
    · subst J
      rw [if_pos rfl]
      unfold altNamed.Polymer.cost
      have hempty : (∅ : Finset Comp) ∈ altNamed.Polymer.configs S.marks S.compat ∅ :=
        mem_filter.mpr ⟨mem_univ _, fun _ h => (notMem_empty _ h).elim, by simp⟩
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => prod_nonneg fun _ _ => hwt _) hempty)
      simp
    · rw [if_neg hJ]; exact hcost0
  · refine (hM J D).trans ?_
    rw [witness_wt_inv hB0 hρ D, Finset.mul_sum]
    have hterm : ∀ A ∈ (altNamed.Polymer.configs S.marks S.compat J).filter
          (fun A => A.biUnion S.sig = D.val),
        ((B₀ * ρ) ^ D.val.card)⁻¹ *
          (‖∏ c ∈ A, S.wtC c‖ * Real.exp (δ * ((A.biUnion S.F).card : ℝ)) *
            (1 + α) ^ (A.biUnion S.Q).card) =
        ∏ c ∈ A, compWeight S B₀ ρ δ α c := by
      intro A hA
      obtain ⟨hAc, hAsig⟩ := mem_filter.mp hA
      have hAdm : altNamed.Polymer.Adm S.marks S.compat A := (mem_filter.mp hAc).2.1
      rw [prod_compWeight_eq S hAdm, hAsig, div_eq_inv_mul]
    rw [sum_congr rfl hterm]
    unfold altNamed.Polymer.cost
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => prod_nonneg fun _ _ => hwt _)

end PolymerAssembly

end CritFPTAS.CA1V2J.P16.altAgy.DartHardCore
end
