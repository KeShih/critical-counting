import CritFPTAS.CA1V2_P16_alt_agy_OptFore
import CritFPTAS.CA1V2_P16_alt_agy_SiteGas
import CritFPTAS.CA1V2_P21_Length

/-!
# CA-1 v2, P16 (`altAgy`). Bucket 4 Structure, Single-Part `.mat`/`.aux` Impossibility, and Degree-≥2 Scaling

Establishes the exact structural, combinatorial, and scaling infrastructure for Bucket 4
(`shortOrMultiOptComps`), `V2CX.dartSq`, and universal `degree ≥ 2` on Buckets 3 & 4:

1. **Equivalence `W2.OptComp ≃ CutOptComp` & 4-way partition transfer to `V2CX`**
   (`sitesConnected_iff_cutConnected`, `optCompEquivCut`, `signedSum_eq_cut`,
   `signedSum_partition_four`, `timeSq_eq_cut`, `dartSq_eq_cut`, `singleShortOptComps`,
   `multiOptComps`, `shortOrMulti_partition`).
2. **Exact single-part `.D` structure from `D4.decorate` & `D4.valid`**:
   - **`single_opt_no_mat`**: `.mat` is impossible on ANY single-part `.D` placement `[I]`
     (`D4.matchInput` requires distinct `wd`, while `front` has `matIO = none` and `back = [q₀]`
     is a singleton), hence `matDarts x [I] = ∅`, `optQ γ = ∅` on `length = 1`, and
     **`V2CX.dartSq` sums purely over multi-part optional components (`2 ≤ length`)**.
   - **`single_opt_no_aux`**: `.aux` is impossible on ANY single-part `.D` placement `[I]`
     (`q₀.2.wd = j = D.owner` forces `D.str = true`, whose `stretchFaces` are all `physicalSet`
     with `Key.snd = []`, contradicting `D4.phase` having `snd ≠ []`).
   - **`single_opt_short_is_phys_stretch`**: every single-part short optional component (Bucket 4a)
     has `q_back.1.ch = .phys`, `I.recd.base.strPiv ≠ []`, `q_back.2.out = .dstr j`,
     `q_back.1.wit = some (Nat.pair k n)` with `k < j` (from `D4.valid` `filterPair`), and endpoint
     `z` lying in `stretchFaces` at base `k` (exact `(G7)` stretch-loop geometry).
   - **`u4E_has_strPiv`**: every Bucket 3 (`u4EOptComps`) component also has `I.recd.base.strPiv ≠ []`.
3. **Universal degree `≥ 2` on Buckets 3, 4a, 4b & sharpened scaling**:
   - **`part_str_succ_le_kDeg`** (via `P21.placement_provenance` + `SC.Phi.lemmaC_bound`) and
     **`part_kDeg_le_degTotal`** (via `ReplayScale.layers` + `Replay.fold_inv`): for EVERY
     non-wall part `I ∈ c ∈ D8.placements`, `I.recd.base.strPiv.length + 1 ≤ I.recd.base.kDeg ≤ degTotal I.intrinsic`.
   - Consequence: `2 ≤ degTotal (D8.uGrade γ.1.1.2)` on ALL of `u4EOptComps`, `singleShortOptComps`,
     `multiOptComps`, and `shortOrMultiOptComps`, yielding `λ₀ ^ 2` scaling on Buckets 3 & 4 and
     **`λ₀ ^ 4` scaling on `V2CX.dartSq`**!
4. **Pointwise `(K6)` weight bound for Bucket 4a (`single_short_rawExact_le`)**:
   combines `Outer.bound`, `outer_price_prod_le`, `Copies.scalar_bound`,
   `altAgyR2.entryTotal_stop_nonz4_le_thetaR2`, and `altAgyR2.entryTotal_short_nonz4_le_k6_uncond`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgy

open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D4 P21 P12 P16
open AH.N.RD8S (slotL)
open ConcreteC (vEnc vDec)
open CritFPTAS.CA1V2J.P16.altAgy.W2
open CritFPTAS.CA1V2J.P16.altAgyR2
open CritFPTAS.CA1V2J.P16.P16K

open private extract_placement wdeg wdeg_items degree_sum restrict_mem fold_inv words_tracks
  sub_flatMap quadrature_nonempty frozenProd fixed_spinTable_norm layer_fixed
  from CritFPTAS.CA1V2_P16_alt_agy_Replay
open private P5.Shape P5.Shape.kind P5.Shape.cost P5.Shape.degree P5.Shape.intrinsic
  P5.shape_of_frame P5.in_product
  from CritFPTAS.CA1V2_P5

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-! ## 1. Equivalence `W2.OptComp ≃ CutOptComp` and 4-Way / 5-Way Partition Transfer -/

section OptCompEquiv
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)

local notation "L₀" => (plan hd Q ε h)

lemma sitesConnected_iff_cutConnected {t : ℕ} (L : Plan d) (c : List (Part d t)) :
    W2.SitesConnected L c ↔ CutConnected L c := Iff.rfl

/-- Canonical equivalence identifying `W2.OptComp` (used in `SiteGas` / `V2CX`) with
`CutOptComp` (used in `OptPolicy` / `OptDisc` / `OptGas`). -/
def optCompEquivCut :
    W2.OptComp hd Q ε h p x w ≃ CutOptComp hd Q ε h p x w where
  toFun γ := ⟨γ.1, γ.2.1, γ.2.2⟩
  invFun γ := ⟨γ.1, γ.2.1, γ.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma optCompEquivCut_val (γ : W2.OptComp hd Q ε h p x w) :
    (optCompEquivCut hd Q ε h p x w γ).1 = γ.1 := rfl

lemma optCompEquivCut_optF (γ : W2.OptComp hd Q ε h p x w) :
    cutOptF hd Q ε h p x w (optCompEquivCut hd Q ε h p x w γ) =
      W2.optF hd Q ε h p x w γ := rfl

lemma optCompEquivCut_optQ (γ : W2.OptComp hd Q ε h p x w) :
    cutOptQ hd Q ε h p x w (optCompEquivCut hd Q ε h p x w γ) =
      W2.optQ hd Q ε h p x w γ := rfl

lemma optCompEquivCut_optW (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x)
    (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m) (γ : W2.OptComp hd Q ε h p x w) :
    cutOptW hd Q ε h p x w η a u z v θ (optCompEquivCut hd Q ε h p x w γ) =
      W2.optW hd Q ε h p x w η a u z v θ γ := rfl

/-- `W2.OptComp` signed sum (matches `SiteGas.connected_exponent_optional'_le`). -/
def optSignedSum (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x)
    (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m) : ℝ :=
  (∑ γ : W2.OptComp hd Q ε h p x w, W2.optW hd Q ε h p x w η a u z v θ γ).re

/-- `W2.OptComp` site price matching `SiteGas.connected_exponent_optional'_le`. -/
def optSitePrice (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x)
    (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m) (γ : W2.OptComp hd Q ε h p x w) : ℝ :=
  ‖W2.optW hd Q ε h p x w η a u z v θ γ‖ *
    Real.exp (δK hd ε h * ((footprint' L₀ x γ.1.1.2).card : ℝ))

/-- `W2.OptComp` time-site square load matching `SiteGas.connected_exponent_optional'_le`. -/
def optTimeSq (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x)
    (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m) : ℝ :=
  ∑ i : Fin (x.t + 1),
    (∑ γ ∈ (univ : Finset (W2.OptComp hd Q ε h p x w)).filter
        (fun γ => i ∈ W2.optF hd Q ε h p x w γ),
      optSitePrice hd Q ε h p x w η a u z v θ γ) ^ 2

/-- `W2.OptComp` matrix-dart square load matching `SiteGas.connected_exponent_optional'_le`. -/
def optDartSq (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x)
    (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m) : ℝ :=
  ∑ q : D8.Dart x,
    (∑ γ ∈ (univ : Finset (W2.OptComp hd Q ε h p x w)).filter
        (fun γ => q ∈ W2.optQ hd Q ε h p x w γ),
      optSitePrice hd Q ε h p x w η a u z v θ γ) ^ 2

/-- `CutOptComp`-side site price matching `optSitePrice`. -/
def cutOptPrice (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x)
    (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m) (γ : CutOptComp hd Q ε h p x w) : ℝ :=
  ‖cutOptW hd Q ε h p x w η a u z v θ γ‖ *
    Real.exp (δK hd ε h * ((footprint' L₀ x γ.1.1.2).card : ℝ))

lemma cutOptPrice_nonneg (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x)
    (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m) (γ : CutOptComp hd Q ε h p x w) :
    0 ≤ cutOptPrice hd Q ε h p x w η a u z v θ γ :=
  mul_nonneg (norm_nonneg _) (Real.exp_pos _).le

lemma optCompEquivCut_optPrice (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x)
    (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m) (γ : W2.OptComp hd Q ε h p x w) :
    cutOptPrice hd Q ε h p x w η a u z v θ (optCompEquivCut hd Q ε h p x w γ) =
      optSitePrice hd Q ε h p x w η a u z v θ γ := rfl

theorem signedSum_eq_cut (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x)
    (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m) :
    optSignedSum hd Q ε h p x w η a u z v θ =
      (∑ γ : CutOptComp hd Q ε h p x w, cutOptW hd Q ε h p x w η a u z v θ γ).re := rfl

/-- Bucket 4a: single-part optional components carrying a short row (`D4.short q.1 = true`). -/
def singleShortOptComps : Finset (CutOptComp hd Q ε h p x w) := by
  classical
  exact univ.filter fun γ =>
    γ.1.1.2.length = 1 ∧ ∃ I ∈ γ.1.1.2, ∃ q ∈ D4.rows I.recd, D4.short q.1 = true

/-- Bucket 4b: multi-part optional components (`2 ≤ γ.1.1.2.length`). -/
def multiOptComps : Finset (CutOptComp hd Q ε h p x w) := by
  classical
  exact univ.filter fun γ => 2 ≤ γ.1.1.2.length

lemma shortOrMulti_partition {α : Type*} [AddCommMonoid α]
    (f : CutOptComp hd Q ε h p x w → α) :
    (∑ γ ∈ shortOrMultiOptComps hd Q ε h p x w, f γ) =
      (∑ γ ∈ singleShortOptComps hd Q ε h p x w, f γ) +
      (∑ γ ∈ multiOptComps hd Q ε h p x w, f γ) := by
  classical
  have hdj : Disjoint (singleShortOptComps hd Q ε h p x w) (multiOptComps hd Q ε h p x w) := by
    refine disjoint_left.mpr fun γ h1 h2 => ?_
    have hlen1 := (mem_filter.mp h1).2.1
    have hlen2 := (mem_filter.mp h2).2
    omega
  have hun : singleShortOptComps hd Q ε h p x w ∪ multiOptComps hd Q ε h p x w =
      shortOrMultiOptComps hd Q ε h p x w := by
    ext γ
    simp only [mem_union, singleShortOptComps, multiOptComps, shortOrMultiOptComps,
      mem_filter, mem_univ, true_and]
    constructor
    · rintro (⟨_, hsh⟩ | hge)
      · exact Or.inr hsh
      · exact Or.inl hge
    · rintro (hge | hsh)
      · exact Or.inr hge
      · by_cases h2 : 2 ≤ γ.1.1.2.length
        · exact Or.inr h2
        · have hne : γ.1.1.2 ≠ [] := γ.2.2.1
          have h1 : γ.1.1.2.length = 1 := by
            cases hL : γ.1.1.2 with
            | nil => exact (hne hL).elim
            | cons I rest =>
              cases rest with
              | nil => rfl
              | cons _ _ => rw [hL] at h2; simp at h2
          exact Or.inl ⟨h1, hsh⟩
  rw [← hun, sum_union hdj]

/-- 4-way partition of `optSignedSum` matching `OptPolicy.optComp_sum_partition`. -/
theorem signedSum_partition_four (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x)
    (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m) :
    optSignedSum hd Q ε h p x w η a u z v θ =
      (∑ γ ∈ predOptComps hd Q ε h p x w, cutOptW hd Q ε h p x w η a u z v θ γ).re +
      (∑ γ ∈ n16EOptComps hd Q ε h p x w, cutOptW hd Q ε h p x w η a u z v θ γ).re +
      (∑ γ ∈ u4EOptComps hd Q ε h p x w, cutOptW hd Q ε h p x w η a u z v θ γ).re +
      (∑ γ ∈ shortOrMultiOptComps hd Q ε h p x w, cutOptW hd Q ε h p x w η a u z v θ γ).re := by
  rw [signedSum_eq_cut, optComp_sum_partition]
  simp only [Complex.add_re]

theorem timeSq_eq_cut (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x)
    (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m) :
    optTimeSq hd Q ε h p x w η a u z v θ =
      ∑ i : Fin (x.t + 1),
        (∑ γ ∈ (univ : Finset (CutOptComp hd Q ε h p x w)).filter
            (fun γ => i ∈ cutOptF hd Q ε h p x w γ),
          cutOptPrice hd Q ε h p x w η a u z v θ γ) ^ 2 := by
  classical
  unfold optTimeSq
  refine sum_congr rfl fun i _ => congrArg (· ^ 2) ?_
  refine Finset.sum_bij (fun γ _ => optCompEquivCut hd Q ε h p x w γ) ?_ ?_ ?_ ?_
  · intro γ hγ
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hγ).2⟩
  · intro γ₁ _ γ₂ _ heq
    exact (optCompEquivCut hd Q ε h p x w).injective heq
  · intro γ' hγ'
    exact ⟨(optCompEquivCut hd Q ε h p x w).symm γ',
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hγ').2⟩, rfl⟩
  · intro _ _; rfl

theorem dartSq_eq_cut (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x)
    (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m) :
    optDartSq hd Q ε h p x w η a u z v θ =
      ∑ q : D8.Dart x,
        (∑ γ ∈ (univ : Finset (CutOptComp hd Q ε h p x w)).filter
            (fun γ => q ∈ cutOptQ hd Q ε h p x w γ),
          cutOptPrice hd Q ε h p x w η a u z v θ γ) ^ 2 := by
  classical
  unfold optDartSq
  refine sum_congr rfl fun q _ => congrArg (· ^ 2) ?_
  refine Finset.sum_bij (fun γ _ => optCompEquivCut hd Q ε h p x w γ) ?_ ?_ ?_ ?_
  · intro γ hγ
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hγ).2⟩
  · intro γ₁ _ γ₂ _ heq
    exact (optCompEquivCut hd Q ε h p x w).injective heq
  · intro γ' hγ'
    exact ⟨(optCompEquivCut hd Q ε h p x w).symm γ',
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hγ').2⟩, rfl⟩
  · intro _ _; rfl

end OptCompEquiv

/-! ## 2. Exact Single-Part `.D` Structure: No `.mat`, No `.aux`, Bucket 4a Stretch-Loop Geometry -/

section SingleOptStructure
variable {d m : ℕ}

private lemma terms_matIO_eq (L : Plan d) (x : Instc d) (w : Word d x.t) (s : Fin d)
    (dir : Bool) (gap : ℕ) {r r' : RowD} (h : r' ∈ D4.terms L x w s dir gap r) :
    r'.matIO = r.matIO := by
  unfold D4.terms at h
  dsimp only at h
  rcases List.mem_cons.mp h with rfl | h
  · rfl
  · rcases List.mem_append.mp h with hc | hch
    · cases hrc : r.ch <;> simp only [hrc] at hc
      · rcases List.mem_append.mp hc with h1 | h2
        · split_ifs at h1
          · cases h1
          · rcases List.mem_singleton.mp h1 with rfl; rfl
        · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp h2
          rcases List.mem_cons.mp hj with rfl | hj
          · rfl
          · rcases List.mem_singleton.mp hj with rfl; rfl
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc; rfl
      · rcases List.mem_cons.mp hc with rfl | hc
        · rfl
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc; rfl
      · rcases List.mem_cons.mp hc with rfl | hc
        · rfl
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc; rfl
      · rcases List.mem_cons.mp hc with rfl | hc
        · rfl
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc; rfl
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hch; rfl

private lemma terms_pos_eq (L : Plan d) (x : Instc d) (w : Word d x.t) (s : Fin d)
    (dir : Bool) (gap : ℕ) {r r' : RowD} (h : r' ∈ D4.terms L x w s dir gap r) :
    r'.pos = r.pos := by
  unfold D4.terms at h
  dsimp only at h
  rcases List.mem_cons.mp h with rfl | h
  · rfl
  · rcases List.mem_append.mp h with hc | hch
    · cases hrc : r.ch <;> simp only [hrc] at hc
      · rcases List.mem_append.mp hc with h1 | h2
        · split_ifs at h1
          · cases h1
          · rcases List.mem_singleton.mp h1 with rfl; rfl
        · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp h2
          rcases List.mem_cons.mp hj with rfl | hj
          · rfl
          · rcases List.mem_singleton.mp hj with rfl; rfl
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc; rfl
      · rcases List.mem_cons.mp hc with rfl | hc
        · rfl
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc; rfl
      · rcases List.mem_cons.mp hc with rfl | hc
        · rfl
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc; rfl
      · rcases List.mem_cons.mp hc with rfl | hc
        · rfl
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc; rfl
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hch; rfl

private lemma alternatives_pos_eq (N : ℕ) (dir : Bool) {r r' : RowD}
    (h : r' ∈ D4.alternatives N dir r) : r'.pos = r.pos := by
  unfold D4.alternatives at h
  rcases List.mem_cons.mp h with rfl | h
  · rfl
  · split_ifs at h
    · obtain ⟨h', _, h⟩ := List.mem_flatMap.mp h
      rcases List.mem_cons.mp h with rfl | h
      · rfl
      · rcases List.mem_singleton.mp h with rfl; rfl
    · cases h

private lemma stopped_ch_matIO (L : Plan d) (x : Instc d) (w : Word d x.t)
    {ij : D4.Span} {q : D4.Inc d} (hq : q ∈ D4.stopped L x w ij) :
    q.1.ch = .stop ∧ q.1.matIO = none := by
  unfold D4.stopped at hq
  dsimp only at hq
  split_ifs at hq with hi
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    exact ⟨terms_ch' L x w _ true _ hr, terms_matIO_eq L x w _ true _ hr⟩
  · cases hq

private lemma atSlot_wd_pos (L : Plan d) (x : Instc d) (w : Word d x.t)
    (j : ℕ) (s : Fin d) {q : D4.Inc d} (hq : q ∈ D4.atSlot L x w j j none s) :
    q.2.wd = j ∧ q.1.pos = j ∧ q.1.ch ≠ .stop := by
  unfold D4.atSlot at hq
  dsimp only at hq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  obtain ⟨r₁, hr₁, hr₂⟩ := List.mem_flatMap.mp hr
  obtain ⟨r₀, hr₀, hr₁⟩ := List.mem_flatMap.mp hr₁
  have hch : r.ch = r₀.ch := (terms_ch' L x w s true 0 hr₂).trans (alternatives_ch' x.t true hr₁)
  have hpos : r.pos = r₀.pos := (terms_pos_eq L x w s true 0 hr₂).trans (alternatives_pos_eq x.t true hr₁)
  refine ⟨rfl, ?_, ?_⟩
  · change r.pos = j
    rw [hpos]
    rcases List.mem_cons.mp hr₀ with rfl | hr₀
    · rfl
    · unfold D4.outputs at hr₀
      obtain ⟨path, _, hr₀⟩ := List.mem_flatMap.mp hr₀
      rcases List.mem_cons.mp hr₀ with rfl | hr₀
      · rfl
      · obtain ⟨q', _, hr₀⟩ := List.mem_flatMap.mp hr₀
        rcases List.mem_cons.mp hr₀ with rfl | hr₀
        · rfl
        · obtain ⟨⟨e, test⟩, _, hr₀⟩ := List.mem_filterMap.mp hr₀
          by_cases hqe : q' = e
          · simp [hqe] at hr₀
          · simp [hqe] at hr₀; subst hr₀; rfl
  · change r.ch ≠ .stop
    rw [hch]
    rcases List.mem_cons.mp hr₀ with rfl | hr₀
    · simp [D4.vacant]
    · exact (outputs_ch_ne' x w j s hr₀).2

private lemma terms_site_eq (L : Plan d) (x : Instc d) (w : Word d x.t) (s : Fin d)
    (dir : Bool) (gap : ℕ) {r r' : RowD} (h : r' ∈ D4.terms L x w s dir gap r) :
    r'.site = r.site := by
  unfold D4.terms at h
  dsimp only at h
  rcases List.mem_cons.mp h with rfl | h
  · rfl
  · rcases List.mem_append.mp h with hc | hch
    · cases hrc : r.ch <;> simp only [hrc] at hc
      · rcases List.mem_append.mp hc with h1 | h2
        · by_cases hd1 : dir = true
          · simp [hd1] at h1
          · simp [hd1] at h1; subst h1; rfl
        · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp h2
          rcases List.mem_cons.mp hj with rfl | hj
          · rfl
          · rcases List.mem_singleton.mp hj with rfl; rfl
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc; rfl
      · rcases List.mem_cons.mp hc with rfl | hc
        · rfl
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc; rfl
      · rcases List.mem_cons.mp hc with rfl | hc
        · rfl
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc; rfl
      · rcases List.mem_cons.mp hc with rfl | hc
        · rfl
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc; rfl
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hch; rfl

private lemma alternatives_site_eq (N : ℕ) (dir : Bool) {r r' : RowD}
    (h : r' ∈ D4.alternatives N dir r) : r'.site = r.site := by
  unfold D4.alternatives at h
  rcases List.mem_cons.mp h with rfl | h
  · rfl
  · split_ifs at h
    · obtain ⟨h', _, h⟩ := List.mem_flatMap.mp h
      rcases List.mem_cons.mp h with rfl | h
      · rfl
      · rcases List.mem_singleton.mp h with rfl; rfl
    · cases h

private lemma atSlot_site_exists (L : Plan d) (x : Instc d) (w : Word d x.t)
    (j : ℕ) (s : Fin d) {q : D4.Inc d} (hq : q ∈ D4.atSlot L x w j j none s)
    {sz : ℕ} (hsz : q.1.site = some sz) :
    ∃ z : x.V, sz = vEnc z := by
  unfold D4.atSlot at hq
  dsimp only at hq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  obtain ⟨r₁, hr₁, hr₂⟩ := List.mem_flatMap.mp hr
  obtain ⟨r₀, hr₀, hr₁⟩ := List.mem_flatMap.mp hr₁
  have hs0 : r₀.site = some sz := by
    rw [← alternatives_site_eq x.t true hr₁, ← terms_site_eq L x w s true 0 hr₂]
    exact hsz
  rcases List.mem_cons.mp hr₀ with rfl | hr₀
  · simp [D4.vacant] at hs0
  · unfold D4.outputs at hr₀
    obtain ⟨path, _, hr₀⟩ := List.mem_flatMap.mp hr₀
    rcases List.mem_cons.mp hr₀ with rfl | hr₀
    · exact ⟨_, (Option.some.inj hs0).symm⟩
    · obtain ⟨q', _, hr₀⟩ := List.mem_flatMap.mp hr₀
      rcases List.mem_cons.mp hr₀ with rfl | hr₀
      · exact ⟨_, (Option.some.inj hs0).symm⟩
      · obtain ⟨⟨e, test⟩, _, hr₀⟩ := List.mem_filterMap.mp hr₀
        by_cases hqe : q' = e
        · simp [hqe] at hr₀
        · simp [hqe] at hr₀; subst hr₀; exact ⟨_, (Option.some.inj hs0).symm⟩

private lemma declarations_owner_eq (L : Plan d) (x : Instc d) (w : Word d x.t)
    (h : Replay d x.t) (I : IRec2 d) {D : D4.Declaration x.V}
    (hD : D ∈ D4.declarations L x w h I) :
    D.owner = I.base.tmark ∧
      (D.str = true → ∃ i rest, I.base.strPiv = i :: rest ∧
        D.wall = decide (I.base.tkind = .wall) ∧
        D.id = Nat.pair I.base.tmark 0 ∧
        D.faces = D4.stretchFaces L x w ((firstOfWord I.rx I.base.tmark).map (·.rid)) i I.base.tmark) := by
  unfold D4.declarations at hD
  dsimp only at hD
  rcases List.mem_append.mp hD with hf | hb
  · cases hsp : I.base.strPiv with
    | nil => rw [hsp] at hf; cases hf
    | cons i rest =>
      rw [hsp] at hf
      rcases List.mem_singleton.mp hf with rfl
      exact ⟨rfl, fun _ => ⟨i, rest, rfl, rfl, rfl, rfl⟩⟩
  · cases htm : D4.terminal h with
    | ob _ _ att =>
      rw [htm] at hb
      obtain ⟨⟨⟨k, z⟩, n⟩, _, rfl⟩ := List.mem_map.mp hb
      exact ⟨rfl, fun hs => by cases hs⟩
    | wd u =>
      rw [htm] at hb
      rcases List.mem_singleton.mp hb with rfl
      exact ⟨rfl, fun hs => by cases hs⟩

private lemma stretchFaces_mem_iff (L : Plan d) (x : Instc d) (w : Word d x.t)
    (rcv : Option ℕ) (i j : ℕ) {f : D4.Face x.V}
    (hf : f ∈ D4.stretchFaces L x w rcv i j) :
    f.star = false ∧ f.shifted = true ∧
      ((i ≤ f.base ∧ f.base ≤ j ∧ f.tags = D4.physicalSet {SCB25.bareVtx x.P w f.base}) ∨
       (i ≤ f.base ∧ f.base < j ∧
         f.tags = D4.physicalSet (SC.Cover.strSet x.P.GS (L.block.Dc - 1)
           (SCB25.bareVtx x.P w) f.base (f.base + 1)))) := by
  unfold D4.stretchFaces at hf
  dsimp only at hf
  rcases List.mem_append.mp hf with h1 | h2
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h1
    obtain ⟨t, ht, rfl⟩ := List.mem_range'.mp hk
    exact ⟨rfl, rfl, Or.inl ⟨by dsimp only; omega, by dsimp only; omega, rfl⟩⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h2
    obtain ⟨t, ht, rfl⟩ := List.mem_range'.mp hk
    exact ⟨rfl, rfl, Or.inr ⟨by dsimp only; omega, by dsimp only; omega, rfl⟩⟩

private lemma stretchFaces_tags_snd_nil (L : Plan d) (x : Instc d) (w : Word d x.t)
    (rcv : Option ℕ) (i j : ℕ) {f : D4.Face x.V}
    (hf : f ∈ D4.stretchFaces L x w rcv i j) {a : Key x.V} (ha : a ∈ f.tags) :
    a.2 = [] := by
  obtain ⟨_, _, h1 | h2⟩ := stretchFaces_mem_iff L x w rcv i j hf
  · rw [h1.2.2] at ha
    obtain ⟨z, _, rfl⟩ := mem_image.mp ha
    rfl
  · rw [h2.2.2] at ha
    obtain ⟨z, _, rfl⟩ := mem_image.mp ha
    rfl

private lemma mem_find?_some {α : Type*} {p : α → Bool} {ls : List α} {a : α}
    (h : ls.find? p = some a) : a ∈ ls ∧ p a = true :=
  ⟨List.mem_of_find?_eq_some h, List.find?_some h⟩

private lemma forall₂_append_right {α β : Type*} {R : α → β → Prop} {l : List α} {b₁ b₂ : List β}
    (h : List.Forall₂ R l (b₁ ++ b₂)) :
    ∃ a₁ a₂, l = a₁ ++ a₂ ∧ List.Forall₂ R a₁ b₁ ∧ List.Forall₂ R a₂ b₂ := by
  induction b₁ generalizing l with
  | nil => exact ⟨[], l, rfl, .nil, h⟩
  | cons x xs ih =>
    cases h with
    | cons h1 h2 =>
      obtain ⟨a₁, a₂, rfl, ha1, ha2⟩ := ih h2
      exact ⟨_ :: a₁, a₂, rfl, .cons h1 ha1, ha2⟩

/-- **Core single-part `.D` structural theorem**:
for ANY single-part `.D` placement `[I] ∈ D4.decorate L p x w [I.hist]`:
1. `D4.rows I.recd = front ++ [q_back]` where `front` comes from `D4.stopMenus` (all `.stop`,
   length `= I.recd.base.strPiv.length`) and `q_back ∈ D4.arrows ... q₀` with `q₀ ∈ D4.atSlot`.
2. **NO `.mat` rows**: `∀ q ∈ D4.rows I.recd, q.1.ch ≠ .mat` (hence `matDarts x [I] = ∅`).
3. **NO `.aux` rows**: `∀ q ∈ D4.rows I.recd, q.1.ch ≠ .aux`.
4. `q_back.1.ch = .fore` (with `q_back = q₀`) OR `q_back.1.ch = .phys` (landing on `I`'s own
   incoming stretch declaration, forcing `I.recd.base.strPiv ≠ []`). -/
theorem single_classD_decorate_structure (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    {I : Part d x.t} (hdec : [I] ∈ D4.decorate L p x w [I.hist])
    (hD : I.recd.base.tkind = .D) :
    ∃ (s : Fin d) (front : List (D4.Inc d)) (q₀ q_back : D4.Inc d),
      D4.rows I.recd = front ++ [q_back] ∧
      front.length = I.recd.base.strPiv.length ∧
      List.Forall₂ (· ∈ D4.stopped L x w ·) front
        (I.recd.base.strPiv.zip (I.recd.base.strPiv.tail ++ [I.recd.base.tmark])) ∧
      (∀ q ∈ front, q.1.ch = .stop) ∧
      q₀ ∈ D4.atSlot L x w I.recd.base.tmark I.recd.base.tmark none s ∧
      (∀ q ∈ D4.rows I.recd, q.1.ch ≠ .mat ∧ q.1.ch ≠ .aux) ∧
      ((q_back.1.ch = .fore ∧ q_back = q₀) ∨
       (q_back.1.ch = .phys ∧
        ∃ i rest k n z,
          I.recd.base.strPiv = i :: rest ∧
          q_back.1.pos = I.recd.base.tmark ∧
          q_back.1.site = some (vEnc z) ∧
          q_back.1.tgt = some I.recd.base.tmark ∧
          q_back.1.decl = some (Nat.pair I.recd.base.tmark 0) ∧
          q_back.1.wit = some (Nat.pair k n) ∧
          q_back.2.out = .dstr I.recd.base.tmark ∧
          ((i ≤ k ∧ k ≤ I.recd.base.tmark ∧ z = SCB25.bareVtx x.P w k) ∨
           (i ≤ k ∧ k < I.recd.base.tmark ∧
             z ∈ SC.Cover.strSet x.P.GS (L.block.Dc - 1) (SCB25.bareVtx x.P w) k (k + 1))))) := by
  classical
  unfold D4.decorate at hdec
  obtain ⟨fs, hfs, hdec⟩ := List.mem_flatMap.mp hdec
  obtain ⟨F, hF, rfl⟩ : ∃ F ∈ D4.frames L p x w I.hist, fs = [F] := by
    simpa [D4.product] using hfs
  obtain ⟨wired, hwired, he⟩ := List.mem_filterMap.mp hdec
  obtain ⟨G, hG, rfl⟩ : ∃ G ∈ D4.wire x w _ _ F, wired = [G] := by
    simpa [D4.product] using hwired
  dsimp only at he
  split_ifs at he with hcyc
  · have hGI : D4.emit L x w (D4.matrix [G]) G = I := (List.cons.inj (Option.some.inj he)).1
    have hG_rows : D4.rows G.recd = D4.rows I.recd := by
      rw [← hGI]; simp [D4.emit, D4.rows, D4.signed]
    have hF_hist : F.hist = I.hist := by
      unfold D4.frames at hF
      obtain ⟨_, _, h1⟩ := List.mem_flatMap.mp hF
      obtain ⟨_, _, h2⟩ := List.mem_flatMap.mp h1
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2
      rfl
    -- Unpack `F ∈ D4.frames L p x w I.hist`
    unfold D4.frames at hF
    obtain ⟨s, _, hF⟩ := List.mem_flatMap.mp hF
    obtain ⟨front, hfront, hF⟩ := List.mem_flatMap.mp hF
    obtain ⟨back, hback, hFeq⟩ := List.mem_map.mp hF
    set sk := D4.skeleton p.R I.hist s
    have hsk_eq : F.recd = D4.project sk (front ++ back) := by rw [← hFeq]
    have hsk_base : G.recd.base.tkind = sk.tkind ∧ G.recd.base.tmark = sk.tmark ∧
        G.recd.base.strPiv = sk.strPiv := by
      unfold D4.wire at hG
      obtain ⟨qs, _, hGeq⟩ := List.mem_map.mp hG
      rw [← hGeq, hsk_eq]
      exact ⟨rfl, rfl, rfl⟩
    have hI_base : I.recd.base.tkind = sk.tkind ∧ I.recd.base.tmark = sk.tmark ∧
        I.recd.base.strPiv = sk.strPiv := by
      rw [← hGI]
      exact hsk_base
    have htk_D : D4.kind (D4.terminal I.hist) = .D := hI_base.1.symm.trans hD
    -- Extract `back = [q₀]` from `D4.terminalRows` using `tkind = .D`
    obtain ⟨q₀, hq₀_at, hback_eq⟩ : ∃ q₀ ∈ D4.atSlot L x w sk.tmark sk.tmark none s, back = [q₀] := by
      unfold D4.terminalRows at hback
      cases htm : D4.terminal I.hist with
      | ob _ _ _ => rw [htm] at htk_D; cases htk_D
      | wd uW =>
        rw [htm] at htk_D hback
        dsimp only at hback
        cases hst : uW.st with
        | CD jW =>
          rw [hst] at hback
          obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hback
          have htm_eq : sk.tmark = jW := by simp [sk, D4.skeleton, D4.mark, htm, hst, WSt.cdPiv]
          exact ⟨q₀, htm_eq.symm ▸ hq₀, rfl⟩
        | U1 _ | U2 _ _ | U3 _ _ | CO _ _ | CP _ =>
          simp [D4.kind, kindOf, hst] at htk_D
    subst hback_eq
    have hF_rows : D4.rows F.recd = front ++ [q₀] := by rw [hsk_eq]; exact rows_project_eq'
    have hfa_front : List.Forall₂ (· ∈ D4.stopped L x w ·) front
        (sk.strPiv.zip (sk.strPiv.tail ++ [sk.tmark])) := by
      have h1 := mem_product_iff_forall₂'.mp hfront
      unfold D4.stopMenus at h1
      rwa [List.forall₂_map_right_iff] at h1
    have hfront_len : front.length = sk.strPiv.length := by
      have h1 := hfa_front.length_eq
      rw [List.length_zip] at h1
      cases hsp : sk.strPiv with
      | nil => rw [hsp] at h1; simpa using h1
      | cons _ _ => rw [hsp] at h1; simpa using h1
    have hfront_stop : ∀ q ∈ front, q.1.ch = .stop ∧ q.1.matIO = none := fun q hq => by
      obtain ⟨ij, _, hqs⟩ := forall2_mem_left'' hfa_front hq
      exact stopped_ch_matIO L x w hqs
    obtain ⟨hq₀_wd, hq₀_pos, hq₀_ne_stop⟩ := atSlot_wd_pos L x w sk.tmark s hq₀_at
    -- Unpack `G ∈ D4.wire`
    set ds := D4.declarations L x w F.hist F.recd
    set rs := D4.rows F.recd
    unfold D4.wire at hG
    obtain ⟨qs, hqs, hGeq⟩ := List.mem_map.mp hG
    have hG_qs : D4.rows G.recd = qs := by rw [← hGeq]; exact rows_project_eq'
    have hfa_w : List.Forall₂ (fun a c => a ∈ D4.arrows x w ds rs c) qs (front ++ [q₀]) := by
      have h1 := List.forall₂_map_right_iff.mp (mem_product_iff_forall₂'.mp hqs)
      rwa [← hF_rows]
    -- Split `qs = front' ++ [q_back]` along `front ++ [q₀]`
    obtain ⟨front', back', hqs_eq, hfa_f, hfa_b⟩ := forall₂_append_right hfa_w
    have hfront'_eq : front' = front := by
      have haux : ∀ (a b : List (D4.Inc d)), (∀ q ∈ b, q.1.ch = .stop) →
          List.Forall₂ (· ∈ D4.arrows x w ds rs ·) a b → a = b := by
        intro a b hb hfa
        induction hfa with
        | nil => rfl
        | @cons a₁ b₁ l₁ l₂ h1 _ ih =>
          have hs : b₁.1.ch = .stop := hb b₁ List.mem_cons_self
          have harr : D4.arrows x w ds rs b₁ = [b₁] := by
            unfold D4.arrows; simp [hs, D4.demand]
          rw [harr] at h1
          rw [List.mem_singleton.mp h1, ih fun q hq => hb q (List.mem_cons_of_mem _ hq)]
      exact haux front' front (fun q hq => (hfront_stop q hq).1) hfa_f
    obtain ⟨q_back, rfl, hqb_arr⟩ : ∃ q_back, back' = [q_back] ∧ q_back ∈ D4.arrows x w ds rs q₀ := by
      cases hfa_b with
      | cons h1 h2 =>
        cases h2
        exact ⟨_, rfl, h1⟩
    subst front'
    have hmem_zipIdx : ∀ {α : Type} {l : List α} {p : α × ℕ}, p ∈ l.zipIdx → p.1 ∈ l := by
      intro α l p hp
      have haux : ∀ (l : List α) (n : ℕ), p ∈ l.zipIdx n → p.1 ∈ l := by
        intro l
        induction l with
        | nil => intro n h; simp at h
        | cons a t ih =>
          intro n h
          simp only [List.zipIdx_cons, List.mem_cons] at h
          rcases h with rfl | ht
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem a (ih (n + 1) ht)
      exact haux l 0 hp
    have hI_rows : D4.rows I.recd = front ++ [q_back] := by rw [← hG_rows, hG_qs, hqs_eq]
    -- Show `q₀.1.ch ≠ .mat` (impossible via `matchInput`: `front` has `matIO = none`, `q₀` has same `wd`)
    have hq₀_ne_mat : q₀.1.ch ≠ .mat := by
      intro hm
      unfold D4.arrows at hqb_arr
      rw [if_pos hm] at hqb_arr
      obtain ⟨y, hy, hmi⟩ := List.mem_filterMap.mp hqb_arr
      rw [show rs = front ++ [q₀] from hF_rows] at hy
      unfold D4.matchInput at hmi
      simp only [Option.bind_eq_bind, guard, Option.pure_def] at hmi
      rcases List.mem_append.mp hy with hyf | hyb
      · rw [(hfront_stop y hyf).2] at hmi
        cases q₀.1.matIO <;> simp at hmi
      · rcases List.mem_singleton.mp hyb with rfl
        cases y.1.matIO <;> simp at hmi
    -- Show `q₀.1.ch ≠ .aux` (impossible via `land`: `D.owner = j = q₀.2.wd` forces `D.str = true`,
    -- whose `stretchFaces` all have `Key.snd = []`, contradicting `D4.phase` having `snd ≠ []`)
    have hq₀_ne_aux : q₀.1.ch ≠ .aux := by
      intro ha
      unfold D4.arrows at hqb_arr
      rw [if_neg hq₀_ne_mat, if_pos (by simp [D4.demand, ha])] at hqb_arr
      cases htag : D4.tagOf x q₀.1 with
      | none => simp [htag] at hqb_arr
      | some a =>
        rw [htag] at hqb_arr
        have ha_snd : a.2 ≠ [] := by
          unfold D4.tagOf at htag
          rw [ha] at htag
          cases hph : q₀.1.phase with
          | none => simp [hph] at htag
          | some ph =>
            rw [hph] at htag
            simp only [Option.map_some, Option.some.injEq] at htag
            rw [← htag]; simp [D4.phase]
        obtain ⟨D, hD_mem, hland⟩ := List.mem_filterMap.mp hqb_arr
        have hD_info := declarations_owner_eq L x w F.hist F.recd hD_mem
        have hF_tm : F.recd.base.tmark = sk.tmark := by rw [hsk_eq]; rfl
        have hD_own : D.owner = sk.tmark := hD_info.1.trans hF_tm
        unfold D4.land at hland
        simp only [Option.bind_eq_bind, guard, Option.pure_def] at hland
        have hguard : q₀.2.wd ≠ D.owner ∨ D.str = true := by
          by_contra hc
          rw [if_neg hc] at hland
          simp at hland
        have hstr_t : D.str = true := hguard.resolve_left (by omega)
        rw [if_pos hguard, Option.bind_some] at hland
        obtain ⟨i, rest, _, _, _, hfaces⟩ := hD_info.2 hstr_t
        cases hfind : D.faces.zipIdx.find? (fun z => decide (a ∈ z.1.tags)) with
        | none => simp [hfind] at hland
        | some fn =>
          obtain ⟨hfn_mem, hfn_p⟩ := mem_find?_some hfind
          have hf_mem : fn.1 ∈ D.faces := hmem_zipIdx hfn_mem
          rw [hfaces] at hf_mem
          exact ha_snd (stretchFaces_tags_snd_nil L x w _ i _ hf_mem (of_decide_eq_true hfn_p))
    -- Case split on `q₀.1.ch` (can only be `.fore` or `.phys`!)
    have hch_cases : (q_back.1.ch = .fore ∧ q_back = q₀) ∨
        (q_back.1.ch = .phys ∧
          ∃ i rest k n z,
            I.recd.base.strPiv = i :: rest ∧
            q_back.1.pos = I.recd.base.tmark ∧
            q_back.1.site = some (vEnc z) ∧
            q_back.1.tgt = some I.recd.base.tmark ∧
            q_back.1.decl = some (Nat.pair I.recd.base.tmark 0) ∧
            q_back.1.wit = some (Nat.pair k n) ∧
            q_back.2.out = .dstr I.recd.base.tmark ∧
            ((i ≤ k ∧ k ≤ I.recd.base.tmark ∧ z = SCB25.bareVtx x.P w k) ∨
             (i ≤ k ∧ k < I.recd.base.tmark ∧
               z ∈ SC.Cover.strSet x.P.GS (L.block.Dc - 1) (SCB25.bareVtx x.P w) k (k + 1)))) := by
      cases hq₀_ch : q₀.1.ch with
      | stop => exact (hq₀_ne_stop hq₀_ch).elim
      | mat => exact (hq₀_ne_mat hq₀_ch).elim
      | aux => exact (hq₀_ne_aux hq₀_ch).elim
      | fore =>
        unfold D4.arrows at hqb_arr
        rw [if_neg hq₀_ne_mat, if_neg (by simp [D4.demand, hq₀_ch])] at hqb_arr
        have hqeq := List.mem_singleton.mp hqb_arr
        exact Or.inl ⟨hqeq ▸ hq₀_ch, hqeq⟩
      | phys =>
        unfold D4.arrows at hqb_arr
        rw [if_neg hq₀_ne_mat, if_pos (by simp [D4.demand, hq₀_ch])] at hqb_arr
        cases htag : D4.tagOf x q₀.1 with
        | none => simp [htag] at hqb_arr
        | some a =>
          rw [htag] at hqb_arr
          obtain ⟨sz, hsz, ha_eq⟩ : ∃ sz, q₀.1.site = some sz ∧ a = D4.physical (vDec x.P sz) := by
            unfold D4.tagOf at htag
            rw [hq₀_ch] at htag
            cases hs0 : q₀.1.site with
            | none => simp [hs0] at htag
            | some sz =>
              rw [hs0] at htag
              exact ⟨sz, rfl, (Option.some.inj htag).symm⟩
          obtain ⟨D, hD_mem, hland⟩ := List.mem_filterMap.mp hqb_arr
          have hD_info := declarations_owner_eq L x w F.hist F.recd hD_mem
          have hF_tm : F.recd.base.tmark = sk.tmark := by rw [hsk_eq]; rfl
          have hF_sp : F.recd.base.strPiv = sk.strPiv := by rw [hsk_eq]; rfl
          have hF_tk : F.recd.base.tkind = sk.tkind := by rw [hsk_eq]; rfl
          have hD_own : D.owner = sk.tmark := hD_info.1.trans hF_tm
          unfold D4.land at hland
          simp only [Option.bind_eq_bind, guard, Option.pure_def] at hland
          have hguard : q₀.2.wd ≠ D.owner ∨ D.str = true := by
            by_contra hc
            rw [if_neg hc] at hland
            simp at hland
          have hstr_t : D.str = true := hguard.resolve_left (by omega)
          rw [if_pos hguard, Option.bind_some] at hland
          obtain ⟨i, rest, hsp_F, hwall_F, hid_F, hfaces_F⟩ := hD_info.2 hstr_t
          cases hfind : D.faces.zipIdx.find? (fun z => decide (a ∈ z.1.tags)) with
          | none => simp [hfind] at hland
          | some fn =>
            rw [hfind] at hland
            simp only [Option.bind_some, Option.some.injEq] at hland
            obtain ⟨hfn_mem, hfn_p⟩ := mem_find?_some hfind
            have hf_mem : fn.1 ∈ D.faces := hmem_zipIdx hfn_mem
            rw [hfaces_F, hF_tm] at hf_mem
            obtain ⟨hf_star, _, hface_geom⟩ := stretchFaces_mem_iff L x w _ i sk.tmark hf_mem
            have hbase_eq : D4.baseAt x w a fn.1 = fn.1.base := by
              unfold D4.baseAt; rw [hf_star]; rfl
            have hwall_f : D.wall = false := by
              rw [hwall_F, hF_tk, ← hI_base.1, hD]; decide
            have hqb_eq : q_back.1.ch = q₀.1.ch ∧ q_back.1.pos = q₀.1.pos ∧
                q_back.1.site = q₀.1.site ∧ q_back.1.tgt = some D.owner ∧
                q_back.1.decl = some D.id ∧ q_back.1.wit = some (Nat.pair fn.1.base fn.2) ∧
                q_back.2.out = .dstr D.owner := by
              rw [← hland, hbase_eq, hwall_f, hstr_t]
              simp
            obtain ⟨z, rfl⟩ := atSlot_site_exists L x w sk.tmark s hq₀_at hsz
            have ha_in : D4.physical z ∈ fn.1.tags := by
              have hdec_z : vDec x.P (vEnc z) = z := ConcreteC.vDec_vEnc x.P z
              rw [hdec_z] at ha_eq
              exact ha_eq ▸ of_decide_eq_true hfn_p
            have hz_geom : (i ≤ fn.1.base ∧ fn.1.base ≤ I.recd.base.tmark ∧ z = SCB25.bareVtx x.P w fn.1.base) ∨
                (i ≤ fn.1.base ∧ fn.1.base < I.recd.base.tmark ∧
                  z ∈ SC.Cover.strSet x.P.GS (L.block.Dc - 1) (SCB25.bareVtx x.P w)
                    fn.1.base (fn.1.base + 1)) := by
              rw [hI_base.2.1]
              rcases hface_geom with ⟨h1, h2, htags⟩ | ⟨h1, h2, htags⟩
              · rw [htags] at ha_in
                obtain ⟨z', hz', hpeq⟩ := mem_image.mp ha_in
                have hzz' : z' = z := congrArg Prod.fst hpeq
                exact Or.inl ⟨h1, h2, hzz' ▸ mem_singleton.mp hz'⟩
              · rw [htags] at ha_in
                obtain ⟨z', hz', hpeq⟩ := mem_image.mp ha_in
                have hzz' : z' = z := congrArg Prod.fst hpeq
                exact Or.inr ⟨h1, h2, hzz' ▸ hz'⟩
            refine Or.inr ⟨hqb_eq.1.trans hq₀_ch, i, rest, fn.1.base, fn.2, z,
              hI_base.2.2.trans (hF_sp.symm.trans hsp_F),
              hqb_eq.2.1.trans (hI_base.2.1 ▸ hq₀_pos),
              hqb_eq.2.2.1.trans hsz,
              hqb_eq.2.2.2.1.trans (by rw [hI_base.2.1, hD_own]),
              hqb_eq.2.2.2.2.1.trans (by rw [hI_base.2.1, hid_F, hF_tm]),
              hqb_eq.2.2.2.2.2.1,
              hqb_eq.2.2.2.2.2.2.trans (by rw [hI_base.2.1, hD_own]),
              hz_geom⟩
    refine ⟨s, front, q₀, q_back, hI_rows, hfront_len.trans (congrArg List.length hI_base.2.2.symm),
      by rwa [hI_base.2.2, hI_base.2.1], fun q hq => (hfront_stop q hq).1,
      hI_base.2.1.symm ▸ hq₀_at, ?_, hch_cases⟩
    intro q hq
    rw [hI_rows] at hq
    rcases List.mem_append.mp hq with hf | hb
    · rw [(hfront_stop q hf).1]; exact ⟨by decide, by decide⟩
    · rcases List.mem_singleton.mp hb with rfl
      rcases hch_cases with ⟨hc, _⟩ | ⟨hc, _⟩ <;> rw [hc] <;> exact ⟨by decide, by decide⟩

/-- No `.mat` row occurs in any single-part `.D` placement from `D4.decorate`. -/
theorem single_opt_no_mat (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    {I : Part d x.t} (hdec : [I] ∈ D4.decorate L p x w [I.hist])
    (hD : I.recd.base.tkind = .D) :
    ∀ q ∈ D4.rows I.recd, q.1.ch ≠ .mat := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hno, _⟩ := single_classD_decorate_structure L p x w hdec hD
  exact fun q hq => (hno q hq).1

/-- No `.aux` row occurs in any single-part `.D` placement from `D4.decorate`. -/
theorem single_opt_no_aux (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    {I : Part d x.t} (hdec : [I] ∈ D4.decorate L p x w [I.hist])
    (hD : I.recd.base.tkind = .D) :
    ∀ q ∈ D4.rows I.recd, q.1.ch ≠ .aux := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hno, _⟩ := single_classD_decorate_structure L p x w hdec hD
  exact fun q hq => (hno q hq).2

/-- Every single-part `.D` placement from `D4.decorate` has ZERO matrix output darts. -/
theorem single_opt_matDarts_empty (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    {I : Part d x.t} (hdec : [I] ∈ D4.decorate L p x w [I.hist])
    (hD : I.recd.base.tkind = .D) :
    matDarts x [I] = ∅ := by
  have hno := single_opt_no_mat L p x w hdec hD
  unfold matDarts P7.Matrix.darts P7.matrixRows P7.ordered
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map,
    Function.comp_def, List.toFinset_eq_empty_iff, List.filterMap_eq_nil_iff]
  intro r hr
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
  simp [hno q hq]

/-- Helper: extract `[I]` decoration & validity from any single-part `CutOptComp`. -/
lemma single_cutOptComp_decorate_valid (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (γ : CutOptComp hd Q ε h p x w) {I : Part d x.t} (hI : γ.1.1.2 = [I]) :
    isOptPart (plan hd Q ε h) p x I ∧
      [I] ∈ D4.decorate (plan hd Q ε h) p x w [I.hist] ∧
      D4.valid (plan hd Q ε h) x w [I] := by
  have hpl := (P21.Occurrence.placed_mem (plan hd Q ε h) p x w).mp γ.1.2
  rw [hI] at hpl
  have hcomp := hpl.2.resolve_left (by simp)
  exact ⟨γ.2.1 I (hI ▸ List.mem_cons_self), hcomp.1, hcomp.2⟩

/-- Every single-part `CutOptComp` has empty matrix dart set `cutOptQ γ = ∅`. -/
theorem cutOptQ_eq_empty_of_length_one (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (γ : CutOptComp hd Q ε h p x w) (hlen : γ.1.1.2.length = 1) :
    cutOptQ hd Q ε h p x w γ = ∅ := by
  obtain ⟨I, hI⟩ := List.length_eq_one_iff.mp hlen
  obtain ⟨hopt, hdec, _⟩ := single_cutOptComp_decorate_valid hd Q ε h p x w γ hI
  unfold cutOptQ
  rw [hI]
  exact single_opt_matDarts_empty (plan hd Q ε h) p x w hdec hopt.1

/-- Every single-part `W2.OptComp` has empty matrix dart set `optQ γ = ∅`. -/
theorem optQ_eq_empty_of_length_one (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (γ : W2.OptComp hd Q ε h p x w) (hlen : γ.1.1.2.length = 1) :
    W2.optQ hd Q ε h p x w γ = ∅ :=
  cutOptQ_eq_empty_of_length_one hd Q ε h p x w (optCompEquivCut hd Q ε h p x w γ) hlen

/-- **`optDartSq` depends ONLY on multi-part optional components (`multiOptComps`, `length ≥ 2`)**. -/
theorem dartSq_eq_multi (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m) :
    optDartSq hd Q ε h p x w η a u z v θ =
      ∑ q : D8.Dart x,
        (∑ γ ∈ (multiOptComps hd Q ε h p x w).filter (fun γ => q ∈ cutOptQ hd Q ε h p x w γ),
          cutOptPrice hd Q ε h p x w η a u z v θ γ) ^ 2 := by
  classical
  rw [dartSq_eq_cut]
  refine sum_congr rfl fun q _ => congrArg (· ^ 2) (sum_congr ?_ fun _ _ => rfl)
  ext γ
  simp only [multiOptComps, mem_filter, mem_univ, true_and]
  constructor
  · intro hq
    refine ⟨?_, hq⟩
    by_contra hlt
    have hne : γ.1.1.2 ≠ [] := γ.2.2.1
    have h1 : γ.1.1.2.length = 1 := by
      cases hL : γ.1.1.2 with
      | nil => exact (hne hL).elim
      | cons I rest =>
        cases rest with
        | nil => rfl
        | cons _ _ => rw [hL] at hlt; simp at hlt
    rw [cutOptQ_eq_empty_of_length_one hd Q ε h p x w γ h1] at hq
    exact notMem_empty q hq
  · exact fun h => h.2

/-- **Bucket 4a (`singleShortOptComps`) exact stretch-loop characterization**:
every `γ ∈ singleShortOptComps` has `[I]` with `I.recd.base.strPiv = i :: rest`,
`D4.rows I.recd = front ++ [q_back]`, `q_back.1.ch = .phys`, `q_back.2.out = .dstr j`,
`q_back.1.wit = some (Nat.pair k n)` with **`i ≤ k < j`** (strictly earlier via `D4.shifted`
from `D4.valid`), and endpoint `z` lying in `stretchFaces` at base `k`. -/
theorem single_opt_short_is_phys_stretch (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    {γ : CutOptComp hd Q ε h p x w} (hγ : γ ∈ singleShortOptComps hd Q ε h p x w) :
    let L₀ := plan hd Q ε h
    ∃ (I : Part d x.t) (front : List (D4.Inc d)) (q_back : D4.Inc d)
      (i : ℕ) (rest : List ℕ) (k n : ℕ) (z : x.V),
      γ.1.1.2 = [I] ∧
      D4.rows I.recd = front ++ [q_back] ∧
      (∀ q ∈ front, q.1.ch = .stop) ∧
      I.recd.base.strPiv = i :: rest ∧
      q_back.1.ch = .phys ∧
      q_back.1.pos = I.recd.base.tmark ∧
      q_back.1.site = some (vEnc z) ∧
      q_back.1.tgt = some I.recd.base.tmark ∧
      q_back.1.wit = some (Nat.pair k n) ∧
      q_back.2.out = .dstr I.recd.base.tmark ∧
      i ≤ k ∧ k < I.recd.base.tmark ∧
      (z = SCB25.bareVtx x.P w k ∨
        z ∈ SC.Cover.strSet x.P.GS (L₀.block.Dc - 1) (SCB25.bareVtx x.P w) k (k + 1)) := by
  classical
  dsimp only
  set L₀ := plan hd Q ε h
  obtain ⟨_, hlen, I', hI', q_sh, hq_sh, hsh_t⟩ := mem_filter.mp hγ
  obtain ⟨I, hIeq⟩ := List.length_eq_one_iff.mp hlen
  have hII' : I' = I := by rw [hIeq, List.mem_singleton] at hI'; exact hI'
  subst I'
  obtain ⟨hopt, hdec, hval⟩ := single_cutOptComp_decorate_valid hd Q ε h p x w γ hIeq
  obtain ⟨_, front, q₀, q_back, hrows, _, _, hfront_st, _, _, hcases⟩ :=
    single_classD_decorate_structure L₀ p x w hdec hopt.1
  rcases hcases with ⟨hfore, _⟩ | ⟨hphys, i, rest, k, n, z, hsp, hpos, hsite, htgt, _, hwit, hout, hgeom⟩
  · exfalso
    rw [hrows] at hq_sh
    rcases List.mem_append.mp hq_sh with hf | hb
    · rw [D4.short, hfront_st q_sh hf] at hsh_t; cases hsh_t
    · rcases List.mem_singleton.mp hb with rfl
      rw [D4.short, hfore] at hsh_t; cases hsh_t
  · -- Apply `D4.filterPair L₀ x w I.recd I.recd` from `hval.2.2` (`ValidR2NoL3`) to deduce `k < tmark`!
    have hfp : D4.filterPair L₀ x w I.recd I.recd := by
      have h0 : (⟨0, by simp⟩ : Fin [I].length) ∈ (univ : Finset (Fin [I].length)) := mem_univ _
      exact hval.2.2.2.2.2.2.1 ⟨0, by simp⟩ h0 ⟨0, by simp⟩ h0 (Or.inl rfl)
    have hqb_mem : q_back ∈ D4.rows I.recd := by rw [hrows]; simp
    have hsc := hfp q_back hqb_mem htgt
    rw [if_neg (by rw [hphys]; decide)] at hsc
    unfold D4.scalarTest at hsc
    obtain ⟨k', n', hwit', hsh_cond⟩ := hsc
    rw [hwit, Option.some.injEq, Nat.pair_eq_pair] at hwit'
    rcases hwit' with ⟨rfl, rfl⟩
    rw [hout] at hsh_cond
    dsimp only at hsh_cond
    rw [hpos] at hsh_cond
    have hk_le : i ≤ k ∧ k ≤ I.recd.base.tmark ∧
        (z = SCB25.bareVtx x.P w k ∨
          z ∈ SC.Cover.strSet x.P.GS (L₀.block.Dc - 1) (SCB25.bareVtx x.P w) k (k + 1)) := by
      rcases hgeom with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact ⟨h1, h2, Or.inl h3⟩
      · exact ⟨h1, h2.le, Or.inr h3⟩
    have hk_lt : k < I.recd.base.tmark := by
      rcases hsh_cond with hlt | hgt
      · exact hlt
      · omega
    exact ⟨I, front, q_back, i, rest, k, n, z, hIeq, hrows, hfront_st, hsp, hphys, hpos, hsite,
      htgt, hwit, hout, hk_le.1, hk_lt, hk_le.2.2⟩

/-- Every Bucket 3 (`u4EOptComps`) component has nonempty stretch (`I.recd.base.strPiv ≠ []`). -/
theorem u4E_has_strPiv (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    {γ : CutOptComp hd Q ε h p x w} (hγ : γ ∈ u4EOptComps hd Q ε h p x w) :
    ∃ I, γ.1.1.2 = [I] ∧ I.recd.base.strPiv ≠ [] := by
  classical
  obtain ⟨_, hlen, hu4⟩ := mem_filter.mp hγ
  obtain ⟨I, hIeq⟩ := List.length_eq_one_iff.mp hlen
  obtain ⟨_, q, hq, g0, r0, hqu4⟩ := hu4 I (hIeq ▸ List.mem_cons_self)
  obtain ⟨hopt, hdec, _⟩ := single_cutOptComp_decorate_valid hd Q ε h p x w γ hIeq
  obtain ⟨_, front, q₀, q_back, hrows, hflen, _, _, hq₀_at, _, hcases⟩ :=
    single_classD_decorate_structure (plan hd Q ε h) p x w hdec hopt.1
  -- Case split on `hcases`: in the `.phys` case `strPiv ≠ []` immediately; in the `.fore` case `q ∈ front`.
  rcases hcases with ⟨_, hqb_eq⟩ | ⟨_, i, rest, _, _, _, hsp, _⟩
  · have hq₀_ne : q₀.1.term ≠ CTerm.u4E g0 r0 := by
      unfold D4.atSlot at hq₀_at
      dsimp only at hq₀_at
      obtain ⟨r, hr, hq₀_eq⟩ := List.mem_map.mp hq₀_at
      obtain ⟨r₁, hr₁, hr₂⟩ := List.mem_flatMap.mp hr
      obtain ⟨r₀, hr₀, hr₁⟩ := List.mem_flatMap.mp hr₁
      have hne_st : r₁.ch ≠ .stop := by
        rw [alternatives_ch' x.t true hr₁]
        rcases List.mem_cons.mp hr₀ with rfl | hr₀
        · simp [D4.vacant]
        · exact (outputs_ch_ne' x w _ _ hr₀).2
      have hterm_ne : r.term ≠ .u4E g0 r0 := by
        unfold D4.terms at hr₂; dsimp only at hr₂
        rcases List.mem_cons.mp hr₂ with rfl | hr₂
        · have : r₁.term = .static := by
            have hta : r₁.term = r₀.term := by
              unfold D4.alternatives at hr₁
              rcases List.mem_cons.mp hr₁ with rfl | hr₁
              · rfl
              · split_ifs at hr₁
                · obtain ⟨h', _, hr₁⟩ := List.mem_flatMap.mp hr₁
                  rcases List.mem_cons.mp hr₁ with rfl | hr₁
                  · rfl
                  · rcases List.mem_singleton.mp hr₁ with rfl; rfl
                · cases hr₁
            rw [hta]
            rcases List.mem_cons.mp hr₀ with rfl | hr₀
            · rfl
            · unfold D4.outputs at hr₀
              obtain ⟨_, _, hr₀⟩ := List.mem_flatMap.mp hr₀
              rcases List.mem_cons.mp hr₀ with rfl | hr₀
              · rfl
              · obtain ⟨q', _, hr₀⟩ := List.mem_flatMap.mp hr₀
                rcases List.mem_cons.mp hr₀ with rfl | hr₀
                · rfl
                · obtain ⟨⟨e, _⟩, _, hr₀⟩ := List.mem_filterMap.mp hr₀
                  by_cases hqe : q' = e
                  · simp [hqe] at hr₀
                  · simp [hqe] at hr₀; subst hr₀; rfl
          simp [this]
        · rcases List.mem_append.mp hr₂ with hc | hch
          · cases hrc : r₁.ch with
            | stop => exact (hne_st hrc).elim
            | fore =>
              simp only [hrc] at hc
              rcases List.mem_append.mp hc with h1 | h2
              · simp at h1
              · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp h2
                rcases List.mem_cons.mp hj with rfl | hj
                · simp
                · rcases List.mem_singleton.mp hj with rfl; simp
            | phys | aux | mat =>
              simp only [hrc] at hc
              rcases List.mem_cons.mp hc with rfl | hc
              · simp
              · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc; simp
          · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hch; simp
      rw [← hq₀_eq]; exact hterm_ne
    refine ⟨I, hIeq, ?_⟩
    rw [hrows] at hq
    rcases List.mem_append.mp hq with hf | hb
    · intro hnil
      have : front.length = 0 := by rw [hflen, hnil]; rfl
      rw [List.length_eq_zero_iff.mp this] at hf
      cases hf
    · rcases List.mem_singleton.mp hb with rfl
      rw [hqb_eq] at hqu4
      exact (hq₀_ne hqu4).elim
  · exact ⟨I, hIeq, by rw [hsp]; simp⟩

end SingleOptStructure

/-! ## 3. Universal Degree `≥ 2` on Buckets 3 & 4 & Multi-Part, and Sharpened Scaling -/

section DegreeBounds
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

/-- From `P21.placement_provenance` + `SC.Phi.lemmaC_bound`, EVERY non-wall part `I ∈ c` of a
placement `c ∈ D8.placements L₀ p x w` satisfies `I.recd.base.strPiv.length + 1 ≤ I.recd.base.kDeg`. -/
theorem part_str_succ_le_kDeg (hx : OK (L₀).K ε p x) {w : Word d x.t} (hw : x.P.live w)
    {c : List (Part d x.t)} (hc : c ∈ D8.placements L₀ p x w)
    {I : Part d x.t} (hI : I ∈ c) (hf : I.recd.base.tkind ≠ .wall) :
    I.recd.base.strPiv.length + 1 ≤ I.recd.base.kDeg := by
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hprov := P21.placement_provenance hd Q ε h p x hx hw hc hI hf
  obtain ⟨src, f, hsrc, hf_fin, -, pre, suf, ws, _, hstr, hpiv, hterm⟩ := hprov
  obtain ⟨hCw, -⟩ := SC.Phi.lemmaC_bound hsrc hg hf_fin
  rcases hterm with ⟨tw, hfeq, htrec, _, _, _⟩ | ⟨_, _, _, _, hwall, _⟩
  · have htw_mem : tw ∈ SC.Phi.words f :=
      SC.Phi.N.lemmaN_mem_words.mpr (by rw [hfeq]; simp)
    have htw_deg : 1 ≤ tw.deg := (hCw tw htw_mem).2
    have hws_deg : ∀ u ∈ ws, 1 ≤ u.deg := fun u hu =>
      (hCw u (SC.Phi.N.lemmaN_mem_words.mpr (by rw [hfeq]; simp [hu]))).2
    have hws_sum : ∀ ls : List (WWord d), (∀ u ∈ ls, 1 ≤ u.deg) → ls.length ≤ (ls.map (·.deg)).sum := by
      intro ls hls
      induction ls with
      | nil => simp
      | cons u us ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have hu := hls u List.mem_cons_self
        have hus := ih fun v hv => hls v (List.mem_cons_of_mem _ hv)
        omega
    have hws_le := hws_sum ws hws_deg
    have hlen_piv : I.recd.base.strPiv.length = ws.length := by rw [hpiv, List.length_map]
    unfold IRec.kDeg
    rw [hlen_piv, hstr, List.map_map, ← htrec]
    change ws.length + 1 ≤ (ws.map (·.deg)).sum + tw.deg
    omega
  · exact (hf hwall).elim

/-- For EVERY non-wall part `I ∈ c ∈ D8.placements L₀ p x w`, `I.recd.base.kDeg ≤ degTotal I.intrinsic`.
Follows directly from `P7.Shuffle.Sequence.layers`, `ReplayScale.layers`, and `Replay.fold_inv`. -/
theorem part_kDeg_le_degTotal (hx : OK (L₀).K ε p x) {w : Word d x.t}
    {c : List (Part d x.t)} (hc : c ∈ D8.placements L₀ p x w)
    {I : Part d x.t} (hI : I ∈ c) (hf : I.recd.base.tkind ≠ .wall) :
    I.recd.base.kDeg ≤ degTotal I.intrinsic := by
  have hr : 1 ≤ p.R := hx.1
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  obtain ⟨m0⟩ := quadrature_nonempty Q
  let ρ : Fin x.t → Fin m := fun _ => m0
  -- Extract `a, bs, B` and also `I.recd.base.str`, `I.recd.base.term` from `P5.shape_of_frame`
  obtain ⟨a, ha, bs, hbs, B, hB, hh, hstr_eq, hterm_eq, htk_eq, hint⟩ :
      ∃ a ∈ finals L₀ p x (permanents x.P w), ∃ bs ∈ D4.group (L₀).block.g a a.work [],
        ∃ B ∈ bs, I.hist = D4.restrictTo (L₀).block.g p.R a B ∧
          I.recd.base.str = B.stretch.map WWord.toRec ∧
          I.recd.base.term = D4.termRec p.R (D4.restrictSource a.src B.span) B.terminal ∧
          I.recd.base.tkind = D4.kind B.terminal ∧
          I.intrinsic = (D4.restrictSource a.src B.span).degree p.R := by
    classical
    obtain ⟨a, ha, hsp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hc).1
    refine ⟨a, ha, ?_⟩
    unfold split at hsp
    split at hsp
    · simp at hsp
    split at hsp
    · simp at hsp; simp [hsp] at hI
    obtain ⟨bs, hbs, hm⟩ := List.mem_flatMap.mp hsp
    obtain ⟨v, _, hv⟩ := mem_biUnion.mp (mem_toList.mp (List.mem_filter.mp hm).1)
    obtain ⟨fs, hfs, hv⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hv)
    obtain ⟨wired, hwire, he⟩ := List.mem_filterMap.mp hv
    dsimp only at he
    split at he
    · cases he
      obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hI
      obtain ⟨F, hF, hG⟩ := P5.in_product hwire hG
      obtain ⟨a', ha', hF⟩ := P5.in_product hfs hF
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp ha'
      obtain ⟨qs, _, rfl⟩ := List.mem_map.mp hG
      have hs := P5.shape_of_frame p x L₀ v a B qs (D4.matrix wired) hF
      have hF_fields : F.hist = D4.restrictTo (L₀).block.g p.R a B ∧
          F.recd.base.str = B.stretch.map WWord.toRec ∧
          F.recd.base.term = D4.termRec p.R (D4.restrictSource a.src B.span) B.terminal := by
        unfold D4.frames at hF
        obtain ⟨s0, _, h1⟩ := List.mem_flatMap.mp hF
        obtain ⟨fr0, _, h2⟩ := List.mem_flatMap.mp h1
        obtain ⟨bk0, _, rfl⟩ := List.mem_map.mp h2
        have hstr_r : D4.stretch (D4.restrictTo (L₀).block.g p.R a B) = B.stretch := by
          change SC.Phi.words (B.stretch.map Item.wd ++ [B.terminal]).dropLast = B.stretch
          rw [List.dropLast_concat]
          simp [SC.Phi.words, List.filterMap_map]
        have hterm_r : D4.terminal (D4.restrictTo (L₀).block.g p.R a B) = B.terminal := by
          change (B.stretch.map Item.wd ++ [B.terminal]).getLast?.getD _ = B.terminal
          simp
        exact ⟨rfl, by change (D4.stretch _).map WWord.toRec = _; rw [hstr_r],
          by change D4.termRec p.R _ (D4.terminal _) = _; rw [hterm_r]; rfl⟩
      refine ⟨bs, hbs, B, hB, hF_fields.1, hF_fields.2.1, hF_fields.2.2, P5.Shape.kind hs,
        (P5.Shape.intrinsic hs).trans (P5.Shape.degree hs)⟩
    · contradiction
  -- Identify `I.recd.base.kDeg = ((words r.work).map (·.deg)).sum`
  let r := D4.restrictTo (L₀).block.g p.R a B
  have hkDeg_eq : I.recd.base.kDeg = ((SC.Phi.words r.work).map (·.deg)).sum := by
    cases hBt : B.terminal with
    | ob _ _ _ => rw [hBt] at htk_eq; exact (hf htk_eq).elim
    | wd tw =>
      rw [hBt] at hterm_eq
      have hrw : r.work = B.stretch.map Item.wd ++ [Item.wd tw] := by
        simp [r, D4.restrictTo, D4.Block.work, hBt]
      have hwr : SC.Phi.words r.work = B.stretch ++ [tw] := by
        rw [hrw]
        simp [SC.Phi.words, List.filterMap_append, List.filterMap_map]
      unfold IRec.kDeg
      rw [hstr_eq, hterm_eq, hwr, List.map_map, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton]
      rfl
  -- Replay `r` via `P7.Shuffle.follows_induction` + `ReplayScale.layers` + `Replay.fold_inv`
  obtain ⟨l₁, _, he, _, hblk⟩ := P7.local_replay Q hd L₀ p x _ (D3.draw w ρ) a ha
  have hal := P7.Shuffle.allocate hd hr hg Q ρ ha he hbs
  have hcv := hal.covers_work hd hr hg ha hbs
  have ha' : a ∈ P3.layer L₀ p x w (rounds L₀ p x (permanents x.P w)) := ha
  obtain ⟨ys, hy, ht⟩ := P7.Shuffle.follows_induction hd hr hg hal.sorted hB
    (fun s hs hcs => P7.Shuffle.init_tracks hd hr hg hal.sorted hB hs hcs) ha' hcv
  obtain ⟨_, k, _, _, hk, hkw, _⟩ := hy.layers Q (D3.draw w ρ)
  have hboth := ReplayScale.layers Q L₀ p r (D3.draw w ρ)
  cases hl : D9.layer L₀ p r with
  | none =>
    rw [hk, hl] at hboth
    exact hboth.elim
  | some l =>
    rw [hk, hl] at hboth
    have hlw : l.work = ys := hboth.work.symm.trans hkw
    have hs : r.src ∈ D2.sources d x.t := restrict_mem hal.source_mem _
    have hP : ∀ i ∈ D4.blockers r, i ≤ x.t := by
      intro i hi
      rw [P7.Shuffle.blockers_restrict, hblk] at hi
      have hi' := (mem_filter.mp hi).1
      simp only [mem_insert] at hi'
      rcases hi' with rfl | rfl | hi'
      · exact Nat.zero_le _
      · exact le_rfl
      · exact P3.perm_bound x w i hi'
    have hfix : r.fixed.Pairwise fun a b => a.2 < b.1 := by
      have hlf := layer_fixed ha'
      have hu : ∀ i ∈ D2.support p.R a.src ∪ insert 0 (insert x.t ∅), i ≤ x.t := by
        intro i hi
        rcases mem_union.mp hi with hi | hi
        · exact P3.support_bound hal.source_mem i hi
        · simp only [mem_insert] at hi
          rcases hi with rfl | rfl | hi
          · exact Nat.zero_le _
          · exact le_rfl
          · simp at hi
      have hsep := P3.spans_separated hu (L₀).block.g
      have heq : D2.support p.R a.src ∪ insert 0 (insert x.t ∅) =
          insert 0 (insert x.t (D2.support p.R a.src)) := by
        ext i; simp only [mem_union, mem_insert, Finset.notMem_empty, or_false]; tauto
      rw [heq] at hsep
      have h1 : r.fixed.Sublist a.fixed := List.filter_sublist
      rw [hlf] at h1
      exact (hsep.sublist (h1.trans List.filter_sublist)).imp fun h => by omega
    have hsub : (SC.Phi.words r.work).Sublist (SC.Phi.words l.work) := by
      rw [hlw, words_tracks ht]
      have hw1 : (SC.Phi.words B.work).Sublist (SC.Phi.words a.work) := by
        rw [← hal.full, ← hal.free]
        exact (sub_flatMap Block.work hB).filterMap _
      have hin : ∀ u ∈ SC.Phi.words B.work, D4.inside B.span u.s = true := by
        intro u hu
        obtain ⟨y, hy, hyu⟩ := List.mem_filterMap.mp hu
        cases y <;> simp at hyu
        subst hyu
        obtain ⟨h1, h2⟩ := hal.inside B hB _ hy
        have hlo := hal.inv.lohi _ (by
          rw [hal.full]
          obtain ⟨z, hz, hzu⟩ := List.mem_filterMap.mp (hw1.subset hu)
          cases z <;> simp at hzu
          exact hzu ▸ hz)
        simp only [Item.lo, Item.hi] at h1 h2 hlo
        exact decide_eq_true ⟨h1, hlo.trans h2⟩
      change (SC.Phi.words B.work).Sublist _
      have := hw1.filter (fun u => D4.inside B.span u.s)
      rwa [List.filter_eq_self.mpr hin] at this
    -- Run `fold_inv` on `l₀` to get `wdeg l.work ≤ degTotal (r.src.degree p.R)`
    let s := r.src
    let D := degTotal (s.degree p.R)
    let Pset := insert 0 (insert x.t (D4.blockers r))
    let b0 := D2.beginReplay (L₀).block.g p.R (D4.blockers r) s
    let l₀ : D3.Layer d :=
      { work := b0.work
        free := fun u => D9.spinTable s (u.s, u.e) (D3.keptSides u.st) (D3.keptForward u.st)
        frozen := r.fixed.map fun z => (z, D9.spinTable s z [] []) }
    have hP' : ∀ i ∈ Pset, i ≤ x.t := by
      intro i hi
      simp only [Pset, mem_insert] at hi
      rcases hi with rfl | rfl | hi
      · exact Nat.zero_le _
      · exact le_rfl
      · exact hP i hi
    have h0 : 0 ∈ Pset := mem_insert_self _ _
    have hu : ∀ i ∈ D2.support p.R s ∪ Pset, i ≤ x.t :=
      fun i hi => (mem_union.mp hi).elim (P3.support_bound hs i) (hP' i)
    have hsep := P3.spans_separated (R := p.R) (s := s) (P := Pset) hu (L₀).block.g
    have hw0 : l₀.work = (D2.spans (L₀).block.g x.t (D2.support p.R s ∪ Pset)).map (D2.item p.R s Pset) := rfl
    have hgood : P12.altCodex.Good l₀ := by
      intro v hv
      rw [hw0] at hv
      obtain ⟨z, hz, he'⟩ := List.mem_map.mp hv
      unfold D2.item at he'
      split at he'
      · rename_i hdis
        cases Item.wd.inj he'
        have hi := P3.mem_spans.mp hz
        have hn := P3.free_degree hs hr (by omega) hP' h0 hi hdis
        have hz0 : z.1 ≠ 0 := fun h0z =>
          disjoint_left.mp hdis h0 (mem_Icc.mpr ⟨h0z.le, Nat.zero_le _⟩)
        refine ⟨hn, ?_⟩
        intro θ hθ
        refine (P12.altCodex.initial_norm hd hr hs z hz0 θ hθ).trans ?_
        change (3 : ℝ) ^ (D2.freeWord p.R s z).deg ≤
          3 ^ (D2.freeWord p.R s z).deg * P12.altCodex.stagePrice d ^ P12.altCodex.stages (D2.freeWord p.R s z) *
            thetaW d ^ 0
        rw [pow_zero, mul_one]
        exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (P12.altCodex.stagePrice_one d))
      · cases he'
    have hwd : wdeg l₀.work ≤ D := by
      rw [hw0]
      exact (wdeg_items p.R s Pset _).trans (degree_sum hs _ (hsep.imp fun h => by omega))
    have hfz : ∀ θ, UnitSpins θ →
        |frozenProd l₀ θ| ≤ 3 ^ D * replayUnit d ^ (D - wdeg l₀.work) := by
      intro θ hθ
      have hfl : frozenProd l₀ θ = (r.fixed.map fun z => D9.spinTable s z [] [] θ).prod := by
        simp [frozenProd, l₀, Function.comp_def]
      rw [hfl]
      have hprod : ∀ zs : List D2.Span,
          |(zs.map fun z => D9.spinTable s z [] [] θ).prod| ≤
            3 ^ (zs.map fun z => degTotal (D2.degreeAt p.R s z)).sum := by
        intro zs
        induction zs with
        | nil => simp
        | cons z zs ih =>
          simp only [List.map_cons, List.prod_cons, List.sum_cons, abs_mul, pow_add]
          exact mul_le_mul (fixed_spinTable_norm hd hr hs z θ hθ) ih (abs_nonneg _) (by positivity)
      refine (hprod r.fixed).trans ?_
      refine (pow_le_pow_right₀ (by norm_num) (degree_sum hs _ hfix)).trans ?_
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (replayUnit_one d))
    obtain ⟨_, hwd', _⟩ := fold_inv hd D (3 ^ D) r.steps l₀ l hgood hwd hfz hl
    have hsum : ((SC.Phi.words r.work).map (·.deg)).sum ≤ wdeg l.work :=
      (hsub.map _).sum_le_sum (fun _ _ => Nat.zero_le _)
    rw [hkDeg_eq, hint]
    exact hsum.trans hwd'

/-- Combined degree lower bound for any non-wall part `I ∈ c ∈ D8.placements`:
`I.recd.base.strPiv.length + 1 ≤ degTotal I.intrinsic`. -/
theorem part_str_succ_le_degTotal (hx : OK (L₀).K ε p x) {w : Word d x.t} (hw : x.P.live w)
    {c : List (Part d x.t)} (hc : c ∈ D8.placements L₀ p x w)
    {I : Part d x.t} (hI : I ∈ c) (hf : I.recd.base.tkind ≠ .wall) :
    I.recd.base.strPiv.length + 1 ≤ degTotal I.intrinsic :=
  (part_str_succ_le_kDeg hd Q ε h p x hx hw hc hI hf).trans
    (part_kDeg_le_degTotal hd Q ε h p x hx hc hI hf)

/-- Helper: every `γ : CutOptComp` lies in `D8.placements L₀ p x w`. -/
lemma cutOptComp_mem_placements {w : Word d x.t}
    (γ : CutOptComp hd Q ε h p x w) :
    γ.1.1.2 ∈ D8.placements L₀ p x w := by
  classical
  obtain ⟨⟨hi, hsp⟩, hcomp⟩ := (P21.Occurrence.placed_mem L₀ p x w).mp γ.1.2
  exact List.mem_filter.mpr
    ⟨List.mem_flatMap.mpr ⟨_, P21.Slice.final_mem hi, hsp⟩, decide_eq_true hcomp⟩

/-- Helper: `degTotal (D8.uGrade c) = (c.map (fun I => degTotal I.intrinsic)).sum`. -/
lemma degTotal_uGrade_eq_sum {t : ℕ} (c : List (Part d t)) :
    degTotal (D8.uGrade c) = (c.map fun I => degTotal I.intrinsic).sum := by
  induction c with
  | nil => simp [D8.uGrade, degTotal]
  | cons I c ih =>
    simp only [D8.uGrade, List.map_cons, List.sum_cons] at ih ⊢
    change (I.intrinsic.1 + (c.map Part.intrinsic).sum.1) +
        (I.intrinsic.2.1 + (c.map Part.intrinsic).sum.2.1) +
        (I.intrinsic.2.2 + (c.map Part.intrinsic).sum.2.2) =
      degTotal I.intrinsic + (c.map fun I => degTotal I.intrinsic).sum
    rw [← ih]
    unfold degTotal
    omega

/-- **Every multi-part optional component has `c.length ≤ degTotal (D8.uGrade c)` (hence `≥ 2`)**. -/
theorem multiOptComps_degree_ge_len (hx : OK (L₀).K ε p x) {w : Word d x.t} (hw : x.P.live w)
    {γ : CutOptComp hd Q ε h p x w} :
    γ.1.1.2.length ≤ degTotal (D8.uGrade γ.1.1.2) := by
  have hc := cutOptComp_mem_placements hd Q ε h p x γ
  rw [degTotal_uGrade_eq_sum]
  have h1 : ∀ I ∈ γ.1.1.2, 1 ≤ degTotal I.intrinsic := fun I hI => by
    have hnw : I.recd.base.tkind ≠ .wall := by rw [(γ.2.1 I hI).1]; decide
    have hle := part_str_succ_le_degTotal hd Q ε h p x hx hw hc hI hnw
    omega
  generalize hls : γ.1.1.2 = ls at h1 ⊢
  clear hls hc γ
  induction ls with
  | nil => simp
  | cons I ls ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have ha := h1 I List.mem_cons_self
    have hb := ih fun J hJ => h1 J (List.mem_cons_of_mem _ hJ)
    omega

/-- **Universal degree `≥ 2` on Bucket 3 (`u4EOptComps`)**. -/
theorem u4EOptComps_degree_ge_two (hx : OK (L₀).K ε p x) {w : Word d x.t} (hw : x.P.live w)
    {γ : CutOptComp hd Q ε h p x w} (hγ : γ ∈ u4EOptComps hd Q ε h p x w) :
    2 ≤ degTotal (D8.uGrade γ.1.1.2) := by
  obtain ⟨I, hIeq, hsp⟩ := u4E_has_strPiv hd Q ε h p x w hγ
  have hc := cutOptComp_mem_placements hd Q ε h p x γ
  have hImem : I ∈ γ.1.1.2 := hIeq ▸ List.mem_cons_self
  have hnw : I.recd.base.tkind ≠ .wall := by rw [(γ.2.1 I hImem).1]; decide
  have hle := part_str_succ_le_degTotal hd Q ε h p x hx hw hc hImem hnw
  have hpos : 1 ≤ I.recd.base.strPiv.length := List.length_pos_iff.mpr hsp
  rw [degTotal_uGrade_eq_sum, hIeq]
  simp only [List.map_singleton, List.sum_singleton]
  omega

/-- **Universal degree `≥ 2` on Bucket 4a (`singleShortOptComps`)**. -/
theorem singleShortOptComps_degree_ge_two (hx : OK (L₀).K ε p x) {w : Word d x.t} (hw : x.P.live w)
    {γ : CutOptComp hd Q ε h p x w} (hγ : γ ∈ singleShortOptComps hd Q ε h p x w) :
    2 ≤ degTotal (D8.uGrade γ.1.1.2) := by
  obtain ⟨I, _, _, _, _, _, _, _, hIeq, _, _, hsp, _⟩ :=
    single_opt_short_is_phys_stretch hd Q ε h p x w hγ
  have hc := cutOptComp_mem_placements hd Q ε h p x γ
  have hImem : I ∈ γ.1.1.2 := hIeq ▸ List.mem_cons_self
  have hnw : I.recd.base.tkind ≠ .wall := by rw [(γ.2.1 I hImem).1]; decide
  have hle := part_str_succ_le_degTotal hd Q ε h p x hx hw hc hImem hnw
  rw [degTotal_uGrade_eq_sum, hIeq]
  simp only [List.map_singleton, List.sum_singleton]
  rw [hsp] at hle
  simp only [List.length_cons] at hle
  omega

/-- **Universal degree `≥ 2` on Bucket 4b (`multiOptComps`)**. -/
theorem multiOptComps_degree_ge_two (hx : OK (L₀).K ε p x) {w : Word d x.t} (hw : x.P.live w)
    {γ : CutOptComp hd Q ε h p x w} (hγ : γ ∈ multiOptComps hd Q ε h p x w) :
    2 ≤ degTotal (D8.uGrade γ.1.1.2) :=
  ((mem_filter.mp hγ).2).trans (multiOptComps_degree_ge_len hd Q ε h p x hx hw)

/-- **Universal degree `≥ 2` on ALL of Bucket 4 (`shortOrMultiOptComps`)**. -/
theorem shortOrMultiOptComps_degree_ge_two (hx : OK (L₀).K ε p x) {w : Word d x.t} (hw : x.P.live w)
    {γ : CutOptComp hd Q ε h p x w} (hγ : γ ∈ shortOrMultiOptComps hd Q ε h p x w) :
    2 ≤ degTotal (D8.uGrade γ.1.1.2) := by
  by_cases h2 : 2 ≤ γ.1.1.2.length
  · exact multiOptComps_degree_ge_two hd Q ε h p x hx hw (mem_filter.mpr ⟨mem_univ _, h2⟩)
  · have hne : γ.1.1.2 ≠ [] := γ.2.2.1
    have h1 : γ.1.1.2.length = 1 := by
      cases hL : γ.1.1.2 with
      | nil => exact (hne hL).elim
      | cons I rest =>
        cases rest with
        | nil => rfl
        | cons _ _ => rw [hL] at h2; simp at h2
    have hsh := (mem_filter.mp hγ).2.resolve_left h2
    exact singleShortOptComps_degree_ge_two hd Q ε h p x hx hw (mem_filter.mpr ⟨mem_univ _, h1, hsh⟩)

/-- Positive real radial input at `D0.activity`. -/
def radialU : U3 := fun _ => Complex.ofReal (D0.activity hd ε h).choose

lemma tube_div_act_range :
    0 < D0.tube hd ε h / (D0.activity hd ε h).choose ∧
      D0.tube hd ε h / (D0.activity hd ε h).choose ≤ 1 := by
  have ha := (D0.activity hd ε h).choose_spec.1
  have hb : 1 ≤ Copies.divisor hd ε h := by
    have he := D0.envelope_pos hd ε h
    unfold Copies.divisor
    have hc : 0 ≤ (D0.auxPrice d (D0.small hd ε) : ℝ) := by positivity
    linarith only [he, hc]
  exact ⟨div_pos (D0.tube_pos hd ε h) ha, (div_le_one ha).mpr
    ((altOpusPI.tube_le_act_now hd ε h).trans (div_le_self ha.le hb))⟩

/-- Sharpened monomial scaling for degree `≥ k`: `‖mon g u‖ ≤ λ₀ ^ k * ‖mon g radialU‖`. -/
theorem mon_scale_pow {u : U3} (hu : ∀ j, ‖u j‖ ≤ D0.tube hd ε h)
    (g : A3) {k : ℕ} (hk : k ≤ degTotal g) :
    ‖mon g u‖ ≤ (D0.tube hd ε h / (D0.activity hd ε h).choose) ^ k *
      ‖mon g (radialU hd ε h)‖ := by
  have ha := (D0.activity hd ε h).choose_spec.1
  have h1 : ‖mon g u‖ ≤ D0.tube hd ε h ^ degTotal g := by
    have ht0 : 0 ≤ D0.tube hd ε h := (D0.tube_pos hd ε h).le
    unfold mon degTotal
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, pow_add, pow_add]
    exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hu 0) _)
      (pow_le_pow_left₀ (norm_nonneg _) (hu 1) _) (by positivity) (by positivity))
      (pow_le_pow_left₀ (norm_nonneg _) (hu 2) _) (by positivity) (by positivity)
  have h2 : ‖mon g (radialU hd ε h)‖ = (D0.activity hd ε h).choose ^ degTotal g := by
    simp only [mon, radialU, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ha, degTotal, pow_add]
  have hb := tube_div_act_range hd ε h
  rw [h2]
  refine h1.trans ?_
  calc D0.tube hd ε h ^ degTotal g
      = ((D0.tube hd ε h / (D0.activity hd ε h).choose) * (D0.activity hd ε h).choose) ^ degTotal g := by
        rw [div_mul_cancel₀ _ ha.ne']
    _ = (D0.tube hd ε h / (D0.activity hd ε h).choose) ^ degTotal g *
          (D0.activity hd ε h).choose ^ degTotal g := mul_pow _ _ _
    _ ≤ (D0.tube hd ε h / (D0.activity hd ε h).choose) ^ k *
          (D0.activity hd ε h).choose ^ degTotal g :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hb.1.le hb.2 hk) (by positivity)

/-- Degree-`k` component scaling for `cutOptPrice`. -/
theorem cutOptPrice_scale_pow {w : Word d x.t}
    (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x) {u : U3}
    (hu : ∀ j, ‖u j‖ ≤ D0.tube hd ε h) (z v : ℂ) (θ : Fin x.t → Fin m)
    (γ : CutOptComp hd Q ε h p x w) {k : ℕ} (hk : k ≤ degTotal (D8.uGrade γ.1.1.2)) :
    cutOptPrice hd Q ε h p x w η a u z v θ γ ≤
      (D0.tube hd ε h / (D0.activity hd ε h).choose) ^ k *
        cutOptPrice hd Q ε h p x w η a (radialU hd ε h) z v θ γ := by
  have hm := mon_scale_pow hd ε h hu (D8.uGrade γ.1.1.2) hk
  unfold cutOptPrice cutOptW rawExact
  simp only [norm_mul, mul_assoc]
  rw [← mul_assoc ((D0.tube hd ε h / (D0.activity hd ε h).choose) ^ k)]
  exact mul_le_mul_of_nonneg_right hm (by positivity)

/-- **Quartic scaling `λ₀ ^ 4` of `optDartSq`**: since single-part optional components carry
zero matrix darts, every term in `optDartSq` is multi-part (`degree ≥ 2`), giving `λ₀ ^ 4`! -/
theorem dartSq_scale_pow_four (hx : OK (L₀).K ε p x) {w : Word d x.t} (hw : x.P.live w)
    (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x) {u : U3}
    (hu : ∀ j, ‖u j‖ ≤ D0.tube hd ε h) (z v : ℂ) (θ : Fin x.t → Fin m) :
    optDartSq hd Q ε h p x w η a u z v θ ≤
      (D0.tube hd ε h / (D0.activity hd ε h).choose) ^ 4 *
        optDartSq hd Q ε h p x w η a (radialU hd ε h) z v θ := by
  rw [dartSq_eq_multi, dartSq_eq_multi, Finset.mul_sum]
  refine sum_le_sum fun q _ => ?_
  have h4 : (D0.tube hd ε h / (D0.activity hd ε h).choose) ^ 4 =
      ((D0.tube hd ε h / (D0.activity hd ε h).choose) ^ 2) ^ 2 := by ring
  rw [h4, ← mul_pow, Finset.mul_sum]
  refine pow_le_pow_left₀ (sum_nonneg fun γ _ => cutOptPrice_nonneg hd Q ε h p x w η a u z v θ γ)
    (sum_le_sum fun γ hγ => cutOptPrice_scale_pow hd Q ε h p x η a hu z v θ γ
      (multiOptComps_degree_ge_two hd Q ε h p x hx hw (mem_filter.mp hγ).1)) 2

end DegreeBounds

/-! ## 4. Pointwise `(K6)` Weight Bound for Bucket 4a (`single_short_rawExact_le`) -/

section SingleShortBound
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "K₀" => (D6.Grid L₀ p x)

/-- Row product norm bound on any `z4Free` (in particular, `isOpt`) placement `c`:
`‖unitStoppedRows c‖ = ∏ occ, ‖entryTotal c (fun _ => ∅) occ‖`. -/
lemma norm_unitStoppedRows_of_isOpt (w : Word d x.t) (η : D6.Sample L₀ p x) (v : ℂ)
    {c : List (Part d x.t)} (hopt : isOpt L₀ p x c) :
    ‖altAgy.unitStoppedRows L₀ p x w c hd η v‖ =
      ∏ occ : P7.Occ x c, ‖altAgy.entryTotal L₀ p x w c hd η v (fun _ => ∅) occ‖ := by
  classical
  have hact_empty : P7.activeReaders L₀ p x w c hd
      (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) = ∅ := by
    refine eq_empty_of_forall_notMem fun k hk => ?_
    have hact := (mem_filter.mp hk).2
    have hmem := List.get_mem (P7.ordered x c) k
    unfold P7.ordered at hmem
    obtain ⟨I, hI, hr⟩ := List.mem_flatMap.mp hmem
    obtain ⟨q, hq, hqeq⟩ := List.mem_map.mp hr
    exact (hopt I hI).2.2.2 q hq ((congrArg (fun e : P7.Entry d => e.2.1.term) hqeq).trans hact.2.1)
  unfold altAgy.unitStoppedRows altAgy.unitFixedProduct
  rw [hact_empty, prod_empty, mul_one, norm_prod]
  refine prod_congr rfl fun occ _ => ?_
  unfold altAgy.entryTotal
  rw [hact_empty, if_neg (notMem_empty occ), mul_one]

/-- **Unconditional `(K6)` pointwise bound on Bucket 4a (`singleShortOptComps`)**:
bounds `‖cutOptW γ‖` for every `γ ∈ singleShortOptComps` in terms of `D8.uGrade`, `D8.zGrade`,
`Outer.demands`, `Outer.volume`, stop-gap decay `thetaR2 ^ stopGap`, and `(K6)` main-leg decay
`thetaR2 ^ (|mainLeg q_back| - 2)`. -/
theorem single_short_rawExact_le (hx : OK (L₀).K ε p x) (ht1 : 1 ≤ x.t)
    {w : Word d x.t} (hw : x.P.live w)
    (η : D6.Sample L₀ p x) (hη : η.1 ∈ indepSets x.P.G x.P.S) (a : D7.Cover L₀ p x)
    {u : U3} (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu)
    {z : ℂ} (hz : ‖z‖ ≤ Real.exp (L₀).K.ν) (v : ℂ) (θ : Fin x.t → Fin m)
    {γ : CutOptComp hd Q ε h p x w} (_hγ : γ ∈ singleShortOptComps hd Q ε h p x w)
    {I : Part d x.t} {front : List (D4.Inc d)} {q_back : D4.Inc d}
    (hIeq : γ.1.1.2 = [I])
    (hrows : D4.rows I.recd = front ++ [q_back])
    (hfront_st : ∀ q ∈ front, q.1.ch = .stop)
    (hqb_phys : q_back.1.ch = .phys) :
    ‖cutOptW hd Q ε h p x w η a u z v θ γ‖ ≤
      (L₀).K.ρu ^ degTotal I.intrinsic *
        Real.exp ((L₀).K.ν * (I.cost : ℝ)) *
        ((3 * replayUnit d) ^ degTotal I.intrinsic *
          ((SCAn.A20.a20C (K₀).ε0) ^ Outer.demands L₀ x w I *
            Real.exp ((K₀).ε0 * Outer.volume L₀ x w I))) *
        ((front.map fun q => 2 * ((d : ℝ) - 1) * |D0.proj5 hd ε| *
            thetaR2 hd ε ^ D5.stopGap I.recd.base q.1.pos).prod *
          (4 * ((d : ℝ) - 1) * altAgy.outputConst d * D0.reserve hd ε h *
            thetaR2 hd ε ^ ((D4.mainLeg q_back.1).length - 2))) := by
  classical
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hbr : (x.P.bareRun w).isSome := x.P.sdl_bareLive_of_live w hw
  have hc_mem : [I] ∈ D8.placements L₀ p x w := hIeq ▸ cutOptComp_mem_placements hd Q ε h p x γ
  have hopt_list : isOpt L₀ p x [I] := hIeq ▸ γ.2.1
  have hoptI : isOptPart L₀ p x I := hopt_list I List.mem_cons_self
  -- Bound `mon`, `z^cost`, `Readers.outer`, `Copies.scalar`, and `unitStoppedRows`
  have hmon : ‖mon (D8.uGrade [I]) u‖ ≤ (L₀).K.ρu ^ degTotal I.intrinsic := by
    have hρ0 : 0 ≤ (L₀).K.ρu := (D0.tube_pos hd ε h).le
    have hu_eq : D8.uGrade [I] = I.intrinsic := by simp [D8.uGrade]
    rw [hu_eq]
    unfold mon degTotal
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, pow_add, pow_add]
    exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hu 0) _)
      (pow_le_pow_left₀ (norm_nonneg _) (hu 1) _) (by positivity) (by positivity))
      (pow_le_pow_left₀ (norm_nonneg _) (hu 2) _) (by positivity) (by positivity)
  have hzp : ‖z ^ D8.zGrade [I]‖ ≤ Real.exp ((L₀).K.ν * (I.cost : ℝ)) := by
    have hz_eq : D8.zGrade [I] = I.cost := by simp [D8.zGrade]
    rw [hz_eq, norm_pow, mul_comm (L₀).K.ν, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) hz _
  have hout : ‖Readers.outer L₀ p x w [I] η a‖ ≤
      (3 * replayUnit d) ^ degTotal I.intrinsic *
        ((SCAn.A20.a20C (K₀).ε0) ^ Outer.demands L₀ x w I *
          Real.exp ((K₀).ε0 * Outer.volume L₀ x w I)) := by
    have h1 := Outer.bound L₀ p x w (Outer.eps_pos hd Q ε h p x)
      (Readers.atTail L₀ p x η a (P8.basePoint L₀ p x).2.2.2) [I]
    have h2 := outer_price_prod_le hd Q ε h p x w hx.1 hc_mem η.1
    dsimp only at h2
    simp only [D8.uGrade, List.map_singleton, List.sum_singleton] at h2
    exact h1.trans h2
  have hsc : ‖Copies.scalar Q L₀ p x.P w θ [I]‖ ≤ 1 := Copies.scalar_bound Q L₀ p x.P w hd θ [I]
  have hnd : ‖(if (P7.Matrix.darts x (P7.matrixRows x [I])).Nodup then (1 : ℂ) else 0)‖ ≤ 1 := by
    split_ifs <;> simp
  -- Bound `‖unitStoppedRows [I]‖` by the product of `(front)` stop bounds times `(q_back)` `(K6)` bound
  have hrows_bd : ‖altAgy.unitStoppedRows L₀ p x w [I] hd η v‖ ≤
      (front.map fun q => 2 * ((d : ℝ) - 1) * |D0.proj5 hd ε| *
          thetaR2 hd ε ^ D5.stopGap I.recd.base q.1.pos).prod *
        (4 * ((d : ℝ) - 1) * altAgy.outputConst d * D0.reserve hd ε h *
          thetaR2 hd ε ^ ((D4.mainLeg q_back.1).length - 2)) := by
    rw [norm_unitStoppedRows_of_isOpt hd Q ε h p x w η v hopt_list]
    have hord : P7.ordered x [I] = (D4.rows I.recd).map (I.recd, ·) := by simp [P7.ordered]
    have hlen_ord : (P7.ordered x [I]).length = (front ++ [q_back]).length := by
      rw [hord, List.length_map, hrows]
    -- Bound each `occ : P7.Occ x [I]` uniformly
    let boundOf : D4.Inc d → ℝ := fun q =>
      if q.1.ch = .stop then
        2 * ((d : ℝ) - 1) * |D0.proj5 hd ε| * thetaR2 hd ε ^ D5.stopGap I.recd.base q.1.pos
      else
        4 * ((d : ℝ) - 1) * altAgy.outputConst d * D0.reserve hd ε h *
          thetaR2 hd ε ^ ((D4.mainLeg q.1).length - 2)
    have hocc_le : ∀ occ : P7.Occ x [I],
        ‖altAgy.entryTotal L₀ p x w [I] hd η v (fun _ => ∅) occ‖ ≤
          boundOf ((P7.ordered x [I]).get occ).2 := by
      intro occ
      have hmem : (P7.ordered x [I]).get occ ∈ (D4.rows I.recd).map (I.recd, ·) :=
        hord ▸ List.get_mem (P7.ordered x [I]) occ
      obtain ⟨q, hq, hqeq⟩ := List.mem_map.mp hmem
      have h1 : ((P7.ordered x [I]).get occ).1 = I.recd := congrArg Prod.fst hqeq.symm
      have h2 : ((P7.ordered x [I]).get occ).2 = q := congrArg Prod.snd hqeq.symm
      have hnz : q.1.term ≠ .z4 := hoptI.2.2.2 q hq
      rw [h2]
      rw [hrows] at hq
      rcases List.mem_append.mp hq with hf | hb
      · have hst := hfront_st q hf
        unfold boundOf
        rw [if_pos hst]
        have hb1 := altAgyR2.entryTotal_stop_nonz4_le_thetaR2 hd Q ε h p x w [I] η v
          (fun _ => ∅) occ (by rw [h2]; exact hst) (by rw [h2]; exact hnz)
        dsimp only at hb1
        rwa [h1, h2] at hb1
      · rcases List.mem_singleton.mp hb with rfl
        unfold boundOf
        rw [if_neg (by rw [hqb_phys]; decide)]
        have hb2 := altAgyR2.entryTotal_short_nonz4_le_k6_uncond hd Q ε h p x ht1 w hbr [I]
          η hη v (fun _ => ∅) occ (Or.inl (by rw [h2]; exact hqb_phys)) (by rw [h2]; exact hnz)
        dsimp only at hb2
        rwa [h2] at hb2
    have hprod_le : (∏ occ : P7.Occ x [I], ‖altAgy.entryTotal L₀ p x w [I] hd η v (fun _ => ∅) occ‖) ≤
        ∏ occ : P7.Occ x [I], boundOf ((P7.ordered x [I]).get occ).2 :=
      prod_le_prod₀ (fun _ _ => norm_nonneg _) fun occ _ => hocc_le occ
    refine hprod_le.trans (le_of_eq ?_)
    have hlist_prod : (∏ occ : P7.Occ x [I], boundOf ((P7.ordered x [I]).get occ).2) =
        ((P7.ordered x [I]).map fun e => boundOf e.2).prod := by
      rw [← List.ofFn_getElem_eq_map, Fin.prod_ofFn]; rfl
    rw [hlist_prod, hord, List.map_map, hrows, List.map_append, List.prod_append,
      List.map_singleton, List.prod_singleton]
    congr 1
    · refine congrArg List.prod (List.map_congr_left fun q hq => ?_)
      simp [boundOf, hfront_st q hq]
    · simp [boundOf, hqb_phys]
  unfold cutOptW rawExact
  rw [hIeq, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul]
  have h1 : ‖mon (D8.uGrade [I]) u‖ * ‖z ^ D8.zGrade [I]‖ ≤
      (L₀).K.ρu ^ degTotal I.intrinsic * Real.exp ((L₀).K.ν * (I.cost : ℝ)) :=
    mul_le_mul hmon hzp (norm_nonneg _) (pow_nonneg (D0.tube_pos hd ε h).le _)
  have h2 : ‖(if (P7.Matrix.darts x (P7.matrixRows x [I])).Nodup then (1 : ℂ) else 0)‖ *
      ‖altAgy.unitStoppedRows L₀ p x w [I] hd η v‖ ≤
      (front.map fun q => 2 * ((d : ℝ) - 1) * |D0.proj5 hd ε| *
          thetaR2 hd ε ^ D5.stopGap I.recd.base q.1.pos).prod *
        (4 * ((d : ℝ) - 1) * altAgy.outputConst d * D0.reserve hd ε h *
          thetaR2 hd ε ^ ((D4.mainLeg q_back.1).length - 2)) :=
    (mul_le_of_le_one_left (norm_nonneg _) hnd).trans hrows_bd
  have hRHS_row_nn : 0 ≤ (front.map fun q => 2 * ((d : ℝ) - 1) * |D0.proj5 hd ε| *
      thetaR2 hd ε ^ D5.stopGap I.recd.base q.1.pos).prod *
      (4 * ((d : ℝ) - 1) * altAgy.outputConst d * D0.reserve hd ε h *
        thetaR2 hd ε ^ ((D4.mainLeg q_back.1).length - 2)) :=
    mul_nonneg (List.prod_nonneg fun r hr => by
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (abs_nonneg _))
        (pow_nonneg (thetaR2_pos hd ε).le _))
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith))
        (altAgy.outputConst_nonneg d)) (D0.reserve_pos hd h).le)
        (pow_nonneg (thetaR2_pos hd ε).le _))
  have h3 : ‖Readers.outer L₀ p x w [I] η a‖ *
      (‖(if (P7.Matrix.darts x (P7.matrixRows x [I])).Nodup then (1 : ℂ) else 0)‖ *
        ‖altAgy.unitStoppedRows L₀ p x w [I] hd η v‖) ≤
      ((3 * replayUnit d) ^ degTotal I.intrinsic *
        ((SCAn.A20.a20C (K₀).ε0) ^ Outer.demands L₀ x w I *
          Real.exp ((K₀).ε0 * Outer.volume L₀ x w I))) *
      ((front.map fun q => 2 * ((d : ℝ) - 1) * |D0.proj5 hd ε| *
          thetaR2 hd ε ^ D5.stopGap I.recd.base q.1.pos).prod *
        (4 * ((d : ℝ) - 1) * altAgy.outputConst d * D0.reserve hd ε h *
          thetaR2 hd ε ^ ((D4.mainLeg q_back.1).length - 2))) :=
    mul_le_mul hout h2 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg (pow_nonneg (by linarith [replayUnit_pos d]) _)
        (mul_nonneg (pow_nonneg (zero_le_one.trans (SCAn.A20.one_le_a20C (Outer.eps_pos hd Q ε h p x))) _)
          (Real.exp_pos _).le))
  have hρ0 : 0 ≤ (L₀).K.ρu := (D0.tube_pos hd ε h).le
  refine (mul_le_of_le_one_right (by positivity) hsc).trans ?_
  calc ‖mon (D8.uGrade [I]) u‖ * ‖z ^ D8.zGrade [I]‖ *
        (‖Readers.outer L₀ p x w [I] η a‖ *
          (‖(if (P7.Matrix.darts x (P7.matrixRows x [I])).Nodup then (1 : ℂ) else 0)‖ *
            ‖altAgy.unitStoppedRows L₀ p x w [I] hd η v‖))
      ≤ ((L₀).K.ρu ^ degTotal I.intrinsic * Real.exp ((L₀).K.ν * (I.cost : ℝ))) *
        (((3 * replayUnit d) ^ degTotal I.intrinsic *
          ((SCAn.A20.a20C (K₀).ε0) ^ Outer.demands L₀ x w I *
            Real.exp ((K₀).ε0 * Outer.volume L₀ x w I))) *
          ((front.map fun q => 2 * ((d : ℝ) - 1) * |D0.proj5 hd ε| *
              thetaR2 hd ε ^ D5.stopGap I.recd.base q.1.pos).prod *
            (4 * ((d : ℝ) - 1) * altAgy.outputConst d * D0.reserve hd ε h *
              thetaR2 hd ε ^ ((D4.mainLeg q_back.1).length - 2)))) :=
        mul_le_mul h1 h3 (by positivity) (by positivity)
    _ = _ := by ring

end SingleShortBound

end CritFPTAS.CA1V2J.P16.altAgy
end
