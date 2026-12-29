import CritFPTAS.CA1V2_P16_alt_agyR2_Z4Mat_DO
import CritFPTAS.CA1V2_P16_alt_agyR2_Demand
import CritFPTAS.CA1V2_P8_Masks

/-!
# CA-1 v2, P16 (`altAgyR2`). Concrete `.phys` / `.aux` / `.mat` `.z4` `unitChange` bounds

Connects the route-level `z4DO_K`, `z4DO_Delta`, `nablaQ_z4DO_K`, and `nablaQ_z4DO_Delta`
bounds (`Z4ShortK`, `Z4Mat_DO`) to the concrete `D8` shortening difference `altAgy.unitChange`
for ALL `.phys`, `.aux`, and `.mat` `.z4` rows (both `r.alt = none` and `r.alt = some (g₀, ±)`):

1. **Tree-set lemmas (`shortAt` vs `T0`)**:
   - `leaves_inter_no_stop_prefix`: `γ ∈ leaves (shortAt) ∩ leaves T0 → ∀ y ∈ S, ¬ y <+: γ`.
   - `leaves_shortAt_sdiff_exists_stop_prefix`, `leaves_orig_sdiff_exists_stop_prefix`,
     `nodes_sdiff_exists_stop_prefix`, `nodes_shortAt_subset`.
2. **Scalar linearity and sharpened per-branch norm bound for `altAgy.unitOutput`**:
   - `unitOutput_norm_le_parts`: bounds `.phys`/`.aux`/`.mat e ∈ Qz` by `outputConst d * ‖R pm‖`
     and `.mat e ∉ Qz` by `outputConst d * ‖R (update pm e true) - R (update pm e false)‖`
     (or `0` when the pin guard fails).
   - `unitOutput_sub_of_same_T`: exact linearity `unitOutput R₁ - unitOutput R₂ = unitOutput (R₁ - R₂)`
     when the child-pin set `T` (and `.mat e ∉ Qz` branch guard) match.
3. **Exact `D8.heat` / `D8.marks` connection** via `P7.altAgy.occEdgeD_props` and
   `Z4Short.promAt_congr_leaves`:
   - Every `.phys`/`.aux`/`.mat` row `r` with active node `z ∈ nodes T0` maps to a canonical
     `B`-independent `ShortLabel (d - 1)` (`routes = [z]` or `[z, γ₀]` with `γ₀ ∈ pins_orig`).
   - **`unitChange_short_z4_linear_le_of_rate`**: proves BOTH the `Z8` linear-in-`B` bound
     `CmatZ4 * ∑ y ∈ B, dpow ((1 - lam) * unionLen (y :: routes))` AND the `Z9`/`Z10` uniform
     bound `CmatZ4 * dpow ((1 - lam) * unionLen routes)` simultaneously!
   - **`unitChange_short_z4_eq_zero_large_g`**: unconditional vanishing for `R < la Lblk (lamK ω g₀ Bbuf)`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgyR2

open Finset AH ReadoutAsm CA2 SC.Phi SC.Proj SCShort D8 P8 P16 altAgy
open SCCutsPre (IsCut)
open Probe2Layout Probe2Layout.PTree
open private k8Rt_norm_le k8Field_norm_le Bmat_norm_le grid_hProm_eq from CritFPTAS.CA1V2_P16_alt_agy_RowBounds

set_option maxHeartbeats 2400000
set_option maxRecDepth 2048

/-! ## 1. Tree-set lemmas (`shortAt` vs `T0`) -/

section TreeSets

lemma sub_leaf_of_mem_leaves {n : ℕ} :
    ∀ (T : PTree n) (γ : Pos n), γ ∈ leaves T → T.sub γ = some .leaf
  | .leaf, γ, h => by simp [leaves] at h; subst h; rfl
  | .node c, γ, h => by
      simp only [leaves, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at h
      obtain ⟨i, δ, hδ, rfl⟩ := h
      exact sub_leaf_of_mem_leaves (c i) δ hδ

lemma mn_le_length_of_sub_leaf {n : ℕ} :
    ∀ (T : PTree n) (γ : Pos n), T.sub γ = some .leaf → T.mn ≤ γ.length
  | .leaf, _, _ => Nat.zero_le _
  | .node _, [], h => by simp [PTree.sub] at h
  | .node c, i :: δ, h => by
      have ih := mn_le_length_of_sub_leaf (c i) δ h
      have hmin : (Finset.univ : Finset (Fin (n + 1))).inf' Finset.univ_nonempty (fun j => (c j).mn) ≤ (c i).mn :=
        Finset.inf'_le (f := fun j => (c j).mn) (Finset.mem_univ i)
      rw [PTree.mn_node, List.length_cons]; omega

lemma length_le_mx_of_sub_leaf {n : ℕ} :
    ∀ (T : PTree n) (γ : Pos n), T.sub γ = some .leaf → γ.length ≤ T.mx
  | .leaf, [], _ => le_rfl
  | .leaf, _ :: _, h => by simp [PTree.sub] at h
  | .node _, [], h => by simp [PTree.sub] at h
  | .node c, i :: δ, h => by
      have ih := length_le_mx_of_sub_leaf (c i) δ h
      have hsup : (c i).mx ≤ Finset.univ.sup (fun j => (c j).mx) :=
        Finset.le_sup (f := fun j => (c j).mx) (Finset.mem_univ i)
      rw [PTree.mx_node, List.length_cons]; omega

private lemma sub_exists_of_prefix_M {n : ℕ} : ∀ (t : PTree n) (u v : Pos n) (sv : PTree n),
    u <+: v → t.sub v = some sv → ∃ su, t.sub u = some su
  | .leaf, u, v, sv, hpre, hv => by
      cases v with
      | nil => rw [List.prefix_nil.mp hpre]; exact ⟨sv, hv⟩
      | cons _ _ => simp [PTree.sub] at hv
  | .node c, [], _, _, _, _ => ⟨.node c, rfl⟩
  | .node _, _ :: _, [], _, hpre, _ => by rcases hpre with ⟨w, hw⟩; cases hw
  | .node c, i :: u', j :: v', sv, hpre, hv => by
      have hij : i = j := by rcases hpre with ⟨w, hw⟩; exact (List.cons.inj hw).1
      subst hij
      exact sub_exists_of_prefix_M (c i) u' v' sv
        (by rcases hpre with ⟨w, hw⟩; exact ⟨w, (List.cons.inj hw).2⟩) hv

private lemma sub_append_M {n : ℕ} : ∀ (t : PTree n) (a b : Pos n) (sa : PTree n),
    t.sub a = some sa → t.sub (a ++ b) = sa.sub b
  | .leaf, [], _, sa, ha => by cases ha; rfl
  | .leaf, _ :: _, _, _, ha => by simp [PTree.sub] at ha
  | .node _, [], _, sa, ha => by cases ha; rfl
  | .node c, i :: a', b, sa, ha => sub_append_M (c i) a' b sa ha

/-- Any leaf surviving in BOTH `shortAt b T0 (stoppedFn L b T0 W θ)` AND `T0` has NO ancestor
in `stopSet L b T0 W θ`. -/
lemma leaves_inter_no_stop_prefix {n L b : ℕ} (hL : 1 ≤ L) (T0 : PTree n)
    (W θ : Pos n → ℝ) {γ : Pos n}
    (hγ_s : γ ∈ leaves (shortAt b T0 (stoppedFn L b T0 W θ))) (hγ_0 : γ ∈ leaves T0) :
    ∀ y ∈ stopSet L b T0 W θ, ¬ y <+: γ := by
  classical
  intro y hy hy_pre
  have hy_reg : y ∈ regRootsT0 L b T0 := (Finset.mem_filter.mp hy).1
  have hy_f : stoppedFn L b T0 W θ y = true := by simpa [stoppedFn] using hy
  obtain ⟨sy, hsy, hmn_sy⟩ := (regRootsT0_sub hL hy_reg).2
  have hsub0 : T0.sub γ = some .leaf := sub_leaf_of_mem_leaves T0 γ hγ_0
  have happ : y ++ γ.drop y.length = γ := by
    have htk := List.prefix_iff_eq_take.mp hy_pre
    calc y ++ γ.drop y.length = γ.take y.length ++ γ.drop y.length := by rw [← htk]
      _ = γ := List.take_append_drop _ _
  have hleaf0 : sy.sub (γ.drop y.length) = some .leaf := by
    rw [← happ, sub_append_M T0 y _ sy hsy] at hsub0; exact hsub0
  have hge := mn_le_length_of_sub_leaf sy (γ.drop y.length) hleaf0
  rw [List.length_drop] at hge
  have hsubs : (shortAt b T0 (stoppedFn L b T0 W θ)).sub γ = some .leaf :=
    sub_leaf_of_mem_leaves (shortAt b T0 (stoppedFn L b T0 W θ)) γ hγ_s
  obtain ⟨sy', hsy'⟩ := sub_exists_of_prefix_M _ y γ .leaf hy_pre hsubs
  have hmx_sy' := shortAt_sub_mx_le_of_stopped T0 (stoppedFn L b T0 W θ) y sy' hy_f hsy'
  have hleafs : sy'.sub (γ.drop y.length) = some .leaf := by
    rw [← happ, sub_append_M _ y _ sy' hsy'] at hsubs; exact hsubs
  have hle := length_le_mx_of_sub_leaf sy' (γ.drop y.length) hleafs
  rw [List.length_drop] at hle
  omega

/-- Every leaf in `shortAt b T0 f \ T0` has a prefix `y` with `f y = true`. -/
lemma leaves_shortAt_sdiff_exists_stop_prefix {n : ℕ} (b : ℕ) :
    ∀ (T0 : PTree n) (f : Pos n → Bool) (γ : Pos n),
      γ ∈ leaves (shortAt b T0 f) → γ ∉ leaves T0 → ∃ y, y <+: γ ∧ f y = true
  | .leaf, _, γ, h1, h2 => (h2 (by simpa [shortAt] using h1)).elim
  | .node c, f, γ, h1, h2 => by
      unfold shortAt at h1
      by_cases hf0 : f [] = true
      · exact ⟨[], List.nil_prefix, hf0⟩
      · rw [if_neg hf0] at h1
        simp only [leaves, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at h1 h2
        obtain ⟨i, δ, hδ, rfl⟩ := h1
        have hδ_not : δ ∉ leaves (c i) := fun h' => h2 ⟨i, δ, h', rfl⟩
        obtain ⟨y', hy', hfy'⟩ := leaves_shortAt_sdiff_exists_stop_prefix b (c i) (fun q => f (i :: q)) δ hδ hδ_not
        exact ⟨i :: y', List.cons_prefix_cons.mpr ⟨rfl, hy'⟩, hfy'⟩

/-- Every leaf in `T0 \ shortAt b T0 f` has a prefix `y` with `f y = true`. -/
lemma leaves_orig_sdiff_exists_stop_prefix {n : ℕ} (b : ℕ) :
    ∀ (T0 : PTree n) (f : Pos n → Bool) (γ : Pos n),
      γ ∈ leaves T0 → γ ∉ leaves (shortAt b T0 f) → ∃ y, y <+: γ ∧ f y = true
  | .leaf, _, γ, h1, h2 => (h2 (by simpa [shortAt] using h1)).elim
  | .node c, f, γ, h1, h2 => by
      unfold shortAt at h2
      by_cases hf0 : f [] = true
      · exact ⟨[], List.nil_prefix, hf0⟩
      · rw [if_neg hf0] at h2
        simp only [leaves, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at h1 h2
        obtain ⟨i, δ, hδ, rfl⟩ := h1
        have hδ_not : δ ∉ leaves (shortAt b (c i) (fun q => f (i :: q))) := fun h' => h2 ⟨i, δ, h', rfl⟩
        obtain ⟨y', hy', hfy'⟩ := leaves_orig_sdiff_exists_stop_prefix b (c i) (fun q => f (i :: q)) δ hδ hδ_not
        exact ⟨i :: y', List.cons_prefix_cons.mpr ⟨rfl, hy'⟩, hfy'⟩

/-- Every internal node in `T0 \ shortAt b T0 f` has a prefix `y` with `f y = true`. -/
lemma nodes_sdiff_exists_stop_prefix {n : ℕ} (b : ℕ) :
    ∀ (T0 : PTree n) (f : Pos n → Bool) (z : Pos n),
      z ∈ nodes T0 → z ∉ nodes (shortAt b T0 f) → ∃ y, y <+: z ∧ f y = true
  | .leaf, _, z, h1, _ => by simp [nodes] at h1
  | .node c, f, z, h1, h2 => by
      unfold shortAt at h2
      by_cases hf0 : f [] = true
      · exact ⟨[], List.nil_prefix, hf0⟩
      · rw [if_neg hf0] at h2
        cases z with
        | nil => exact (h2 (by simp [nodes])).elim
        | cons i δ =>
          simp only [nodes, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_biUnion,
            Finset.mem_univ, true_and, Finset.mem_image, List.cons.injEq] at h1 h2
          obtain ⟨j, q, hq, rfl, rfl⟩ := h1
          have hq_not : q ∉ nodes (shortAt b (c j) (fun p => f (j :: p))) :=
            fun h' => h2 ⟨j, q, h', rfl, rfl⟩
          obtain ⟨y', hy', hfy'⟩ := nodes_sdiff_exists_stop_prefix b (c j) (fun p => f (j :: p)) q hq hq_not
          exact ⟨j :: y', List.cons_prefix_cons.mpr ⟨rfl, hy'⟩, hfy'⟩

private lemma nodes_cap_subset {n : ℕ} : ∀ (k : ℕ) (t : PTree n), nodes (PTree.cap k t) ⊆ nodes t
  | 0, _ => by simp [PTree.cap, nodes]
  | _ + 1, .leaf => Finset.Subset.rfl
  | k + 1, .node c => by
      intro z hz
      simp only [PTree.cap, nodes, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
        true_and, Finset.mem_image] at hz ⊢
      rcases hz with rfl | ⟨i, δ, hδ, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨i, δ, nodes_cap_subset k (c i) hδ, rfl⟩

lemma nodes_shortAt_subset {n : ℕ} (b : ℕ) :
    ∀ (T0 : PTree n) (f : Pos n → Bool), nodes (shortAt b T0 f) ⊆ nodes T0
  | .leaf, _ => Finset.Subset.rfl
  | .node c, f => by
      unfold shortAt; split_ifs
      · exact nodes_cap_subset (b + 1) (.node c)
      · intro z hz
        simp only [nodes, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
          true_and, Finset.mem_image] at hz ⊢
        rcases hz with rfl | ⟨i, δ, hδ, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨i, δ, nodes_shortAt_subset b (c i) (fun p => f (i :: p)) hδ, rfl⟩

/-- `stopSet L b T0 (fun z => if z ∈ B then 1 else 0) (fun _ => 1) ⊆ B`. -/
lemma stopSet_mask_subset {n L b : ℕ} (T0 : PTree n) (B : Finset (Pos n)) :
    stopSet L b T0 (fun z => if z ∈ B then 1 else 0) (fun _ => 1) ⊆ B := by
  classical
  intro y hy
  have h1 := (Finset.mem_filter.mp hy).2.2
  dsimp only at h1
  by_contra hnb; rw [if_neg hnb] at h1; linarith

end TreeSets

/-! ## 2. `unitOutput` scalar linearity and sharpened per-branch norm bound -/

section UnitOutputLinear
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "K₀" => (D6.Grid L₀ p x)

lemma k8Rt_const_sub {Q' : Type} [Fintype Q'] [DecidableEq Q']
    (Qz : Finset Q') (c₁ c₂ : ℂ) (W f : Q' → ℝ → ℝ) (u : Q' → ℝ) :
    SCCube.k8Rt Qz (fun _ => c₁) W f u - SCCube.k8Rt Qz (fun _ => c₂) W f u =
      SCCube.k8Rt Qz (fun _ => c₁ - c₂) W f u := by
  unfold SCCube.k8Rt; ring

lemma k8Field_const_sub {Q' : Type} [Fintype Q'] [DecidableEq Q'] [LinearOrder Q']
    (Qz : Finset Q') (c₁ c₂ : ℂ) (W f : Q' → ℝ → ℝ) (q : Q') (u : Q' → ℝ) :
    SCCube.k8Field Qz (fun _ => c₁) W f q u - SCCube.k8Field Qz (fun _ => c₂) W f q u =
      SCCube.k8Field Qz (fun _ => c₁ - c₂) W f q u := by
  unfold SCCube.k8Field; split_ifs <;> ring

lemma Bmat_k8Field_const_sub {Q' : Type} [Fintype Q'] [DecidableEq Q'] [LinearOrder Q']
    (Qz : Finset Q') (c₁ c₂ : ℂ) (W f : Q' → ℝ → ℝ) (q e : Q') (u : Q' → ℝ) :
    SCCube.Bmat (fun _ : Unit => SCCube.k8Field Qz (fun _ => c₁) W f) () q e u -
      SCCube.Bmat (fun _ : Unit => SCCube.k8Field Qz (fun _ => c₂) W f) () q e u =
    SCCube.Bmat (fun _ : Unit => SCCube.k8Field Qz (fun _ => c₁ - c₂) W f) () q e u := by
  let G : (Q' → ℝ) → ℂ := fun u' =>
    if q ∈ Qz then (((∏ p ∈ Qz.filter (· < q), SCCube.Lq W f p (u' p)) *
      SCCube.Gq W f q (u' q) * ∏ p ∈ Qz.filter (q < ·), W p (u' p) : ℝ) : ℂ) else 0
  have hmul : ∀ c : ℂ, SCCube.Bmat (fun _ : Unit => SCCube.k8Field Qz (fun _ => c) W f) () q e u =
      -(c * deriv (fun t : ℝ => G (Function.update u e t)) (u e)) := fun c => by
    unfold SCCube.Bmat SCCube.pderiv
    have hfun : (fun t : ℝ => SCCube.k8Field Qz (fun _ => c) W f q (Function.update u e t)) =
        fun t : ℝ => c * G (Function.update u e t) := by
      funext t; unfold SCCube.k8Field G; split_ifs <;> simp
    rw [hfun, deriv_const_mul_field]
  rw [hmul c₁, hmul c₂, hmul (c₁ - c₂)]; ring

/-- Sharpened per-branch norm bound on `unitOutput` (no uniform `∀ s, ‖R s‖ ≤ M` needed!). -/
theorem unitOutput_norm_le_parts (η : D6.Sample L₀ p x) (r : RowD) (D : D8.SlotD x.V d)
    (pins : D8.Mask d) (z : Pos (d - 1)) (pm : D8.Dart x → Bool)
    (R : (D8.Dart x → Bool) → ℂ) :
    let Qz := SC.Cover.incTags x.P.GS (D8.zVD D z)
    let e := D4.undart x (r.matIO.getD (0, 0)).2
    ((r.ch = .phys ∨ r.ch = .aux ∨ (r.ch = .mat ∧ e ∈ Qz)) →
      ‖unitOutput L₀ p x η r D pins z pm R‖ ≤ outputConst d * ‖R pm‖) ∧
    (r.ch = .mat → e ∉ Qz →
      ((∃ γ ∈ pins, D8.occEdgeD D γ = e ∧ D8.arm x D γ = r.legs[1]?) →
        ‖unitOutput L₀ p x η r D pins z pm R‖ ≤
          outputConst d * ‖R (Function.update pm e true) - R (Function.update pm e false)‖) ∧
      ((¬ ∃ γ ∈ pins, D8.occEdgeD D γ = e ∧ D8.arm x D γ = r.legs[1]?) →
        unitOutput L₀ p x η r D pins z pm R = 0)) := by
  dsimp only
  let y := D8.zVD D z
  let T := (pins.filter fun γ => γ ≠ [] ∧ γ.dropLast = z).image (D8.zVD D)
  let Qz := SC.Cover.incTags x.P.GS y
  let y₀ := P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)
  have hu : ∀ a, D8.cube L₀ p x y₀ a ∈ Set.Icc (0 : ℝ) 1 := cube_mem_Icc L₀ p x y₀
  have hcard : Qz.card ≤ 2 * (d + 1) := incTags_card_le x y
  have hb1 : 1 ≤ bumpMax := bumpMax_ge_one
  have hpow : bumpMax ^ Qz.card ≤ bumpMax ^ (2 * (d + 1)) := pow_le_pow_right₀ hb1 hcard
  let A := max bumpDerivMax (max stepDerivMax 1)
  have hA1 : 1 ≤ A := le_trans (le_max_right _ _) (le_max_right _ _)
  have hs1 : 1 ≤ stepDerivMax := stepDerivMax_ge_one
  have hC1 : bumpMax ^ Qz.card ≤ outputConst d := by
    unfold outputConst
    have : bumpMax ^ (2 * (d + 1)) ≤ 3 * A * (1 + bumpMax) * bumpMax ^ (2 * (d + 1)) := by
      have : 1 ≤ 3 * A * (1 + bumpMax) := by nlinarith
      nlinarith [pow_nonneg (show 0 ≤ bumpMax by linarith) (2 * (d + 1))]
    have h4 : 0 ≤ 4 * stepDerivMax * (1 + bumpMax) * bumpMax ^ (2 * (d + 1)) := by positivity
    linarith
  have hC2 : 3 * (A * (1 + bumpMax) * bumpMax ^ Qz.card) ≤ outputConst d := by
    unfold outputConst
    have h4 : 0 ≤ 4 * stepDerivMax * (1 + bumpMax) * bumpMax ^ (2 * (d + 1)) := by positivity
    have h3 : 3 * (A * (1 + bumpMax) * bumpMax ^ Qz.card) ≤
        3 * A * (1 + bumpMax) * bumpMax ^ (2 * (d + 1)) := by
      have : 0 ≤ 3 * A * (1 + bumpMax) := by positivity
      nlinarith
    linarith
  have hC3 : 2 * (stepDerivMax * ((1 + bumpMax) * bumpMax ^ Qz.card)) ≤ outputConst d := by
    unfold outputConst
    have h3 : 0 ≤ 3 * A * (1 + bumpMax) * bumpMax ^ (2 * (d + 1)) := by positivity
    have h4 : 2 * stepDerivMax * (1 + bumpMax) * bumpMax ^ Qz.card ≤
        4 * stepDerivMax * (1 + bumpMax) * bumpMax ^ (2 * (d + 1)) := by
      have hnn : 0 ≤ stepDerivMax * (1 + bumpMax) := by positivity
      have h1 : stepDerivMax * (1 + bumpMax) * bumpMax ^ Qz.card ≤
          stepDerivMax * (1 + bumpMax) * bumpMax ^ (2 * (d + 1)) :=
        mul_le_mul_of_nonneg_left hpow hnn
      have h2 : 0 ≤ stepDerivMax * (1 + bumpMax) * bumpMax ^ (2 * (d + 1)) := by positivity
      linarith
    linarith
  constructor
  · rintro (hch | hch | ⟨hch, heQ⟩)
    · unfold unitOutput; dsimp only; rw [hch]
      refine (k8Rt_norm_le hd Q ε h p x Qz y T (R pm) hu).trans ?_
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hC1 (norm_nonneg _)
    · unfold unitOutput; dsimp only; rw [hch, norm_mul]
      have hB := Bmat_norm_le hd Q ε h p x Qz y T (R pm)
        (D4.undart x (r.phase.getD 0)) (D4.undart x (r.phase.getD 0)) hu
      have hph := phase_sub_one_norm_le L₀ p x y₀ (D4.undart x (r.phase.getD 0))
      refine (mul_le_mul hph hB (norm_nonneg _) (by norm_num)).trans ?_
      calc 3 * (‖R pm‖ * (A * (1 + bumpMax) * bumpMax ^ Qz.card))
          = (3 * (A * (1 + bumpMax) * bumpMax ^ Qz.card)) * ‖R pm‖ := by ring
        _ ≤ outputConst d * ‖R pm‖ := mul_le_mul_of_nonneg_right hC2 (norm_nonneg _)
    · unfold unitOutput; dsimp only; rw [hch, norm_mul, phase_norm_eq, if_pos heQ]
      have hB := Bmat_norm_le hd Q ε h p x Qz y T (R pm)
        (D4.undart x (r.matIO.getD (0, 0)).1) (D4.undart x (r.matIO.getD (0, 0)).2) hu
      refine (mul_le_mul_of_nonneg_left hB (by norm_num)).trans ?_
      have h23 : 2 * (A * (1 + bumpMax) * bumpMax ^ Qz.card) ≤
          3 * (A * (1 + bumpMax) * bumpMax ^ Qz.card) := by
        have : 0 ≤ A * (1 + bumpMax) * bumpMax ^ Qz.card := by positivity
        linarith
      calc 2 * (‖R pm‖ * (A * (1 + bumpMax) * bumpMax ^ Qz.card))
          = (2 * (A * (1 + bumpMax) * bumpMax ^ Qz.card)) * ‖R pm‖ := by ring
        _ ≤ outputConst d * ‖R pm‖ := mul_le_mul_of_nonneg_right (h23.trans hC2) (norm_nonneg _)
  · intro hch hnotQ
    constructor
    · intro hex
      unfold unitOutput; dsimp only; rw [hch, norm_mul, phase_norm_eq, if_neg hnotQ, if_pos hex,
        norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      have hd' : |deriv (K₀).hProm (D8.cube L₀ p x y₀ (D4.undart x (r.matIO.getD (0, 0)).2))| ≤
          stepDerivMax := by
        rw [grid_hProm_eq]; exact (smooth_consts_spec.2.2.2 _ (hu _)).2.2.2.2
      have hF := k8Field_norm_le hd Q ε h p x Qz y T
        (R (Function.update pm (D4.undart x (r.matIO.getD (0, 0)).2) true) -
          R (Function.update pm (D4.undart x (r.matIO.getD (0, 0)).2) false))
        (D4.undart x (r.matIO.getD (0, 0)).1) hu
      refine (mul_le_mul_of_nonneg_left (mul_le_mul hd' hF (norm_nonneg _) (by positivity)) (by norm_num)).trans ?_
      calc 2 * (stepDerivMax * (‖R (Function.update pm _ true) - R (Function.update pm _ false)‖ *
              ((1 + bumpMax) * bumpMax ^ Qz.card)))
          = (2 * (stepDerivMax * ((1 + bumpMax) * bumpMax ^ Qz.card))) *
              ‖R (Function.update pm _ true) - R (Function.update pm _ false)‖ := by ring
        _ ≤ outputConst d * ‖R (Function.update pm _ true) - R (Function.update pm _ false)‖ :=
            mul_le_mul_of_nonneg_right hC3 (norm_nonneg _)
    · intro hnotex
      unfold unitOutput; dsimp only; rw [hch, if_neg hnotQ, if_neg hnotex, mul_zero]

/-- Exact linearity of `unitOutput` in `R` when the child-pin set `T` agrees (and for `.mat e ∉ Qz`,
the pin-existence predicate agrees). -/
lemma unitOutput_sub_of_same_T (η : D6.Sample L₀ p x) (r : RowD) (D : D8.SlotD x.V d)
    (pins₁ pins₂ : D8.Mask d) (z : Pos (d - 1)) (pm : D8.Dart x → Bool)
    (R₁ R₂ : (D8.Dart x → Bool) → ℂ)
    (hT : ∀ v' : x.V,
      (∃ γ ∈ pins₁, γ ≠ [] ∧ γ.dropLast = z ∧ D8.zVD D γ = v') ↔
      (∃ γ ∈ pins₂, γ ≠ [] ∧ γ.dropLast = z ∧ D8.zVD D γ = v'))
    (hmat : r.ch = .mat → D4.undart x (r.matIO.getD (0, 0)).2 ∉ SC.Cover.incTags x.P.GS (D8.zVD D z) →
      ((∃ γ ∈ pins₁, D8.occEdgeD D γ = D4.undart x (r.matIO.getD (0, 0)).2 ∧ D8.arm x D γ = r.legs[1]?) ↔
       (∃ γ ∈ pins₂, D8.occEdgeD D γ = D4.undart x (r.matIO.getD (0, 0)).2 ∧ D8.arm x D γ = r.legs[1]?))) :
    unitOutput L₀ p x η r D pins₁ z pm R₁ - unitOutput L₀ p x η r D pins₂ z pm R₂ =
      unitOutput L₀ p x η r D pins₁ z pm (fun s => R₁ s - R₂ s) := by
  let _ : LinearOrder (D8.Dart x) := D8.ordVV
  have hT' : (pins₁.filter fun γ => γ ≠ [] ∧ γ.dropLast = z).image (D8.zVD D) =
      (pins₂.filter fun γ => γ ≠ [] ∧ γ.dropLast = z).image (D8.zVD D) := by
    ext v'; simp only [Finset.mem_image, Finset.mem_filter, and_assoc]; exact hT v'
  unfold unitOutput; dsimp only; rw [← hT']
  cases hr : r.ch with
  | phys => exact k8Rt_const_sub _ _ _ _ _ _
  | aux => rw [← mul_sub, Bmat_k8Field_const_sub]
  | mat =>
    rw [← mul_sub]
    congr 1
    by_cases heQ : D4.undart x (r.matIO.getD (0, 0)).2 ∈ SC.Cover.incTags x.P.GS (D8.zVD D z)
    · rw [if_pos heQ, if_pos heQ, if_pos heQ, Bmat_k8Field_const_sub]
    · rw [if_neg heQ, if_neg heQ, if_neg heQ]
      have hiff := hmat hr heQ
      by_cases hex : ∃ γ ∈ pins₁, D8.occEdgeD D γ = D4.undart x (r.matIO.getD (0, 0)).2 ∧ D8.arm x D γ = r.legs[1]?
      · rw [if_pos hex, if_pos (hiff.mp hex), if_pos hex, ← mul_sub, k8Field_const_sub]
        congr 1; congr 1; ring
      · rw [if_neg hex, if_neg (mt hiff.mpr hex), if_neg hex, sub_self]
  | fore => simp
  | stop => simp

lemma unitOutput_sub_same_pins (η : D6.Sample L₀ p x) (r : RowD) (D : D8.SlotD x.V d)
    (pins : D8.Mask d) (z : Pos (d - 1)) (pm : D8.Dart x → Bool)
    (R₁ R₂ : (D8.Dart x → Bool) → ℂ) :
    unitOutput L₀ p x η r D pins z pm R₁ - unitOutput L₀ p x η r D pins z pm R₂ =
      unitOutput L₀ p x η r D pins z pm (fun s => R₁ s - R₂ s) :=
  unitOutput_sub_of_same_T hd Q ε h p x η r D pins pins z pm R₁ R₂ (fun _ => Iff.rfl) (fun _ _ => Iff.rfl)

end UnitOutputLinear

/-! ## 3. Exact `D8.heat` / `D8.marks` connection and `unitChange` bounds -/

section ConcreteMatZ4
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "K₀" => (D6.Grid L₀ p x)
local notation "s₀" => (D0.small hd ε)
local notation "Lblk" => (D0.len d (D0.small hd ε))
local notation "bblk" => (ConcreteCA1.L.bblkT d (D0.small hd ε))
local notation "Bbuf" => (D0.buffer d (D0.small hd ε))
local notation "dec" => (D8.decay L₀)

/-- Pure `(d, ε)` constant for concrete `.phys`/`.aux`/`.mat` `.z4` `unitChange` bounds. -/
def CmatZ4 : ℝ :=
  4 * outputConst d * (d : ℝ) * (2 * Cz4K hd ε h + CflipC hd ε h + CmixDO hd ε h)

include h in
lemma CmatZ4_nonneg : 0 ≤ CmatZ4 hd ε h := by
  unfold CmatZ4
  have h1 := outputConst_nonneg d
  have h2 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h3 := Cz4K_nonneg hd ε h
  have h4 := CflipC_nonneg hd ε h
  have h5 := CmixDO_nonneg hd ε h
  positivity

include hd in
private lemma trD_abs_le_one (σu : Bool) (σ : Pos (d - 1) → Bool) (z : Pos (d - 1)) :
    |SC.Proj.trD σu σ z| ≤ 1 := by
  have hlam_nn : 0 ≤ lamc (d - 1 + 1) := by
    have hd2 : (2 : ℝ) ≤ ((d - 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ d - 1 + 1 by omega)
    unfold lamc
    exact div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (by linarith) _)
  have hbeta0 : 0 ≤ SC.Proj.betaC (d - 1) := by
    unfold SC.Proj.betaC; exact div_nonneg hlam_nn (by linarith)
  have hbeta1 : SC.Proj.betaC (d - 1) ≤ 1 := by
    unfold SC.Proj.betaC; rw [div_le_one (by linarith)]; linarith
  have hsp : ∀ q, 0 ≤ sp σ q ∧ sp σ q ≤ 1 := fun q => by unfold sp bv; split_ifs <;> norm_num
  have hpar : 0 ≤ 1 - bv (parS σu σ z) ∧ 1 - bv (parS σu σ z) ≤ 1 := by
    unfold bv; split_ifs <;> norm_num
  have hprod0 : 0 ≤ ∏ i : Fin (d - 1 + 1), (1 - sp σ (z ++ [i])) :=
    Finset.prod_nonneg fun i _ => by linarith [(hsp (z ++ [i])).2]
  have hprod1 : ∏ i : Fin (d - 1 + 1), (1 - sp σ (z ++ [i])) ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => by linarith [(hsp (z ++ [i])).2]) (fun i _ => by linarith [(hsp (z ++ [i])).1])
  have hsub0 : 0 ≤ SC.Proj.betaC (d - 1) * (1 - bv (parS σu σ z)) * ∏ i : Fin (d - 1 + 1), (1 - sp σ (z ++ [i])) :=
    mul_nonneg (mul_nonneg hbeta0 hpar.1) hprod0
  have hsub1 : SC.Proj.betaC (d - 1) * (1 - bv (parS σu σ z)) * ∏ i : Fin (d - 1 + 1), (1 - sp σ (z ++ [i])) ≤ 1 :=
    calc _ ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul hbeta1 hpar.2 hpar.1 zero_le_one) hprod1 hprod0 (by norm_num)
      _ = 1 := by ring
  unfold SC.Proj.trD
  rw [abs_le]; constructor <;> linarith [(hsp z).1, (hsp z).2]

private lemma marks_short_agree_orig_leaves (D : D8.SlotD x.V d) (s : D8.Deform d)
    (pm : D8.Dart x → Bool) (γ : Pos (d - 1)) (hγ : γ ∈ leaves (D8.T0D D)) :
    D8.marks x D (D8.terminals x K₀ D s ∪ D8.terminals x K₀ D none) pm γ =
      D8.marks x D (D8.terminals x K₀ D none ∪ D8.terminals x K₀ D none) pm γ := by
  unfold D8.marks
  congr 1; congr 1
  simp only [Finset.union_idempotent, Finset.mem_union]
  exact propext ⟨fun h' => h'.elim (fun hmem => Finset.mem_filter.mpr ⟨hγ, (Finset.mem_filter.mp hmem).2⟩) id, Or.inr⟩

private lemma marks_update_eq_update {u : x.V} (D : D8.SlotD x.V d) (s : D8.Deform d)
    (hcut : IsCut x.P.GS (d - 1 + 1) u (some D.u) D.c)
    (z : Pos (d - 1)) (pm : D8.Dart x → Bool) (e : D8.Dart x) (he2 : e.2 ≠ D8.zVD D z)
    {γ₀ : Pos (d - 1)} (hγ₀ : γ₀ ∈ D8.terminals x K₀ D s ∪ D8.terminals x K₀ D none)
    (hocc : D8.occEdgeD D γ₀ = e) (b : Bool) :
    let pinsU := D8.terminals x K₀ D s ∪ D8.terminals x K₀ D none
    let pm₀ := fun e' => if e'.2 = D8.zVD D z then false else pm e'
    D8.marks x D pinsU (fun e' => if e'.2 = D8.zVD D z then false else Function.update pm e b e') =
      Function.update (D8.marks x D pinsU pm₀) γ₀ b := by
  have hinj := (P7.altAgy.occEdgeD_props (x := x) (K := K₀) hcut s).1
  funext γ
  by_cases hγ : γ = γ₀
  · subst hγ
    simp only [D8.marks, hγ₀, decide_true, Bool.true_and, hocc, if_neg he2, Function.update_self]
  · rw [Function.update_of_ne hγ]
    unfold D8.marks
    by_cases hmem : γ ∈ D8.terminals x K₀ D s ∪ D8.terminals x K₀ D none
    · simp only [hmem, decide_true, Bool.true_and]
      have hne_e : D8.occEdgeD D γ ≠ e := fun heq => hγ (hinj hmem hγ₀ (heq.trans hocc.symm))
      by_cases h2 : (D8.occEdgeD D γ).2 = D8.zVD D z
      · simp [h2]
      · simp [h2, Function.update_of_ne hne_e]
    · simp [hmem]

private lemma sparse_to_energy (a : D8.Request x) (B : D8.Mask d)
    (hsp : P8.Sparse L₀ x a (D8.stopped L₀ x a B)) :
    ∀ v, isRegOf Lblk bblk (D8.T0D (D8.tree x a)) (D8.stopped L₀ x a B) v = true →
      P8.energy dec (stopSet Lblk bblk (D8.T0D (D8.tree x a))
        (fun z => if z ∈ B then 1 else 0) (fun _ => 1)) v ≤ 2 := by
  classical
  intro v hv
  have h1 := hsp v hv
  have he : (stopSet Lblk bblk (D8.T0D (D8.tree x a))
      (fun z => if z ∈ B then 1 else 0) (fun _ => 1)).filter (v <+: ·) =
      P8.below L₀ x a (D8.stopped L₀ x a B) v := by
    ext y
    simp only [P8.below, Finset.mem_filter, D8.roots, D8.stopped, SCShort.stoppedFn, decide_eq_true_eq]
    constructor
    · rintro ⟨hyS, hvy⟩; exact ⟨(Finset.mem_filter.mp hyS).1, hyS, hvy⟩
    · rintro ⟨_, hyS, hvy⟩; exact ⟨hyS, hvy⟩
  unfold P8.energy
  rw [he, show ((d - 1 + 1 : ℕ) : ℝ) = (d : ℝ) by exact_mod_cast (show d - 1 + 1 = d by omega)]
  exact h1

/-- Canonical `B`-independent `ShortLabel` attached to a `.phys`/`.aux`/`.mat` row `r`
at its active node `z ∈ nodes T0` (using `γ₀ ∈ pins_orig` iff `r.ch = .mat`, `e ∉ Qz`,
and `∃ γ₀ ∈ pins_orig` with `occEdgeD D γ₀ = e ∧ arm x D γ₀ = r.legs[1]?`). -/
def rowShortLabel (D : D8.SlotD x.V d) (r : RowD) (z : Pos (d - 1)) : ShortLabel (d - 1) := by
  classical
  let e := D4.undart x (r.matIO.getD (0, 0)).2
  let pins₀ := D8.terminals x K₀ D none
  let q : Option (Pos (d - 1)) :=
    if h : r.ch = .mat ∧ e ∉ SC.Cover.incTags x.P.GS (D8.zVD D z) ∧
        ∃ γ ∈ pins₀, D8.occEdgeD D γ = e ∧ D8.arm x D γ = r.legs[1]? then
      some h.2.2.choose
    else none
  exact match r.alt with
  | none => ShortLabel.unswitched z q
  | some (g₀, _) => ShortLabel.switchDiff z q g₀

private lemma heat_none_eq (D : D8.SlotD x.V d) (pins : D8.Mask d) (σ : Finset x.V)
    (g : Option ℕ) (z : Pos (d - 1)) (pm : D8.Dart x → Bool) :
    D8.heat x K₀ D none pins σ g z pm =
      z4KOrig Lblk bblk Bbuf (K₀).omegaK4 g (D8.T0D D) D.J
        (D8.marks x D (pins ∪ D8.terminals x K₀ D none) (fun e => if e.2 = D8.zVD D z then false else pm e))
        (decide (D.u ∈ σ)) (D8.sigTD D σ) z *
      (SC.Proj.trD (decide (D.u ∈ σ)) (D8.sigTD D σ) z : ℂ) := rfl

private lemma heat_some_eq (D : D8.SlotD x.V d) (sp : D8.Stops d) (v : ℂ) (pins : D8.Mask d)
    (σ : Finset x.V) (g : Option ℕ) (z : Pos (d - 1)) (pm : D8.Dart x → Bool) :
    D8.heat x K₀ D (some (sp, v)) pins σ g z pm =
      z4K Lblk bblk Bbuf (K₀).omegaK4 g (D8.T0D D) D.J sp
        (D8.marks x D (pins ∪ D8.terminals x K₀ D none) (fun e => if e.2 = D8.zVD D z then false else pm e))
        (decide (D.u ∈ σ)) (D8.sigTD D σ) v z *
      (SC.Proj.trD (decide (D.u ∈ σ)) (D8.sigTD D σ) z : ℂ) := rfl

private lemma list_mapM_id_eq_map_some {α : Type*} :
    ∀ {l : List (Option α)} {vs : List α}, l.mapM id = some vs → vs.map some = l
  | [], vs, h => by simp at h; subst h; rfl
  | none :: _, _, h => by simp at h
  | some a :: l, vs, h => by
      simp only [List.mapM_cons, id_eq, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
        Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨ws, hws, rfl⟩ := h
      simp [list_mapM_id_eq_map_some hws]

private lemma wordOf_inj_t11 {c : SCCutsPre.Cut x.V (d - 1 + 1)} :
    ∀ (w₀ : List (Fin (d - 1 + 1 + 1))) (z₁ z₂ : Pos (d - 1)) {γ : List (Fin (d - 1 + 1 + 1))},
      CompT11.wordOf c w₀ z₁ = some γ → CompT11.wordOf c w₀ z₂ = some γ → z₁ = z₂
  | w₀, [], [], _, _, _ => rfl
  | w₀, [], a :: z₂, γ, h1, h2 => by
      simp only [CompT11.wordOf, Option.some.injEq] at h1
      have hlen := (CompT11.wordOf_spec_t11 c w₀ (a :: z₂) γ h2).1
      rw [← h1] at hlen; simp at hlen
  | w₀, a :: z₁, [], γ, h1, h2 => by
      simp only [CompT11.wordOf, Option.some.injEq] at h2
      have hlen := (CompT11.wordOf_spec_t11 c w₀ (a :: z₁) γ h1).1
      rw [← h2] at hlen; simp at hlen
  | w₀, a₁ :: z₁, a₂ :: z₂, γ, h1, h2 => by
      simp only [CompT11.wordOf_cons_t11] at h1 h2
      cases hs₁ : CompT11.slotOf c w₀ a₁ with
      | none => simp [hs₁] at h1
      | some i₁ =>
        cases hs₂ : CompT11.slotOf c w₀ a₂ with
        | none => simp [hs₂] at h2
        | some i₂ =>
          rw [hs₁] at h1; rw [hs₂] at h2
          simp only [Option.bind_some] at h1 h2
          have hp₁ := (CompT11.wordOf_spec_t11 c (w₀ ++ [i₁]) z₁ γ h1).2.1
          have hp₂ := (CompT11.wordOf_spec_t11 c (w₀ ++ [i₂]) z₂ γ h2).2.1
          have hi : i₁ = i₂ := by
            rcases hp₁ with ⟨r₁, hr₁⟩; rcases hp₂ with ⟨r₂, hr₂⟩
            have hcat := hr₁.trans hr₂.symm
            rw [List.append_assoc, List.append_assoc] at hcat
            exact (List.cons.inj (List.append_cancel_left hcat)).1
          subst hi
          have ha : a₁ = a₂ := CompT11.slotOf_inj_t11 c hs₁ hs₂
          subst ha
          exact congrArg (a₁ :: ·) (wordOf_inj_t11 (w₀ ++ [i₁]) z₁ z₂ h1 h2)

private lemma arm_inj_nodes_of_cut {u : x.V} {D : D8.SlotD x.V d}
    (hcut : IsCut x.P.GS (d - 1 + 1) u (some D.u) D.c)
    {z₁ z₂ : Pos (d - 1)} (hz₁ : z₁ ∈ nodes (D8.T0D D)) (hz₂ : z₂ ∈ nodes (D8.T0D D))
    {leg : List ℕ} (h1 : D8.arm x D z₁ = some leg) (h2 : D8.arm x D z₂ = some leg) :
    z₁ = z₂ := by
  unfold D8.arm at h1 h2
  simp only [Option.map_eq_some_iff] at h1 h2
  obtain ⟨A₁, hA₁, hm₁⟩ := h1
  obtain ⟨A₂, hA₂, hm₂⟩ := h2
  have hA : A₁ = A₂ := by
    have hinj : Function.Injective (ConcreteC.vEnc (V := x.V)) := fun a b h => by
      have := congrArg (ConcreteC.vDec x.P) h
      simpa [ConcreteC.vDec_vEnc] using this
    exact List.map_injective_iff.mpr hinj (hm₁.trans hm₂.symm)
  subst hA
  unfold SCShort.armOf at hA₁ hA₂
  cases hM₁ : ((List.range (z₁.length + 1)).map fun k => CompT11.layLab D.c (z₁.take k)).mapM id with
  | none => simp [hM₁] at hA₁
  | some vs₁ =>
    cases hM₂ : ((List.range (z₂.length + 1)).map fun k => CompT11.layLab D.c (z₂.take k)).mapM id with
    | none => simp [hM₂] at hA₂
    | some vs₂ =>
      simp only [hM₁, Option.some.injEq] at hA₁
      simp only [hM₂, Option.some.injEq] at hA₂
      have hvs : vs₁ = vs₂ := (List.cons.inj (hA₁.trans hA₂.symm)).2
      have hpref : (List.range (z₁.length + 1)).map (fun k => CompT11.layLab D.c (z₁.take k)) =
          (List.range (z₂.length + 1)).map (fun k => CompT11.layLab D.c (z₂.take k)) := by
        rw [← list_mapM_id_eq_map_some hM₁, hvs, list_mapM_id_eq_map_some hM₂]
      have hlast := congrArg List.getLast? hpref
      simp only [List.range_succ, List.map_append, List.map_singleton,
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
        List.take_length, Option.some.injEq] at hlast
      obtain ⟨γ₁, hγ₁S, hw₁, _⟩ := CompT11.nodes_layT_t11 D.c hz₁
      obtain ⟨γ₂, hγ₂S, hw₂, _⟩ := CompT11.nodes_layT_t11 D.c hz₂
      simp only [CompT11.layLab, hw₁, hw₂, Option.map_some, Option.some.injEq] at hlast
      have hγ_eq : γ₁ = γ₂ := hcut.inj hγ₁S hγ₂S hlast
      exact wordOf_inj_t11 x [] z₁ z₂ hw₁ (hγ_eq ▸ hw₂)

/-- Unconditional large-`g` vanishing of `unitChange` for `.phys`/`.aux`/`.mat` rows
with `r.alt = some (g₀, _)`. -/
theorem unitChange_short_z4_eq_zero_large_g (η : D6.Sample L₀ p x) (a : D8.Request x)
    (B : D8.Mask d) (v : ℂ) {R g₀ : ℕ} {pos : Bool}
    (hch : a.inc.1.ch = .phys ∨ a.inc.1.ch = .aux ∨ a.inc.1.ch = .mat)
    (halt : a.inc.1.alt = some (g₀, pos))
    (hR : ∀ u ∈ allPos (D8.T0D (D8.tree x a)), u.length ≤ R)
    (hg : R < la Lblk (lamK (K₀).omegaK4 g₀ Bbuf)) :
    unitChange L₀ p x η a B v = 0 := by
  set r := a.inc.1
  set D := D8.tree x a
  set T0 := D8.T0D D
  set sp := D8.stopped L₀ x a B
  set pm := D8.status L₀ p x a.path (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) a.idx
  have hvan_z : ∀ (s : D8.Deform d) (pins : D8.Mask d) (z : Pos (d - 1)) (pm' : D8.Dart x → Bool),
      D8.heat x K₀ D s pins (D6.observed x L₀ p η).spin (some g₀) z pm' -
        D8.heat x K₀ D s pins (D6.observed x L₀ p η).spin none z pm' = 0 := by
    intro s pins z pm'
    set st' := D8.marks x D (pins ∪ D8.terminals x K₀ D none) (fun e => if e.2 = D8.zVD D z then false else pm' e)
    have hsw := SCShort.switch_vanish (d - 1) Lblk bblk Bbuf (K₀).omegaK4 g₀ T0 R D.J sp st'
      (decide (D.u ∈ (D6.observed x L₀ p η).spin)) (D8.sigTD D (D6.observed x L₀ p η).spin) v z hR hg
    cases s with
    | none =>
      rw [heat_none_eq, heat_none_eq, ← sub_mul]
      have hc0 := hsw.2.1
      have h0 : z4KOrig Lblk bblk Bbuf (K₀).omegaK4 (some g₀) T0 D.J st'
          (decide (D.u ∈ (D6.observed x L₀ p η).spin)) (D8.sigTD D (D6.observed x L₀ p η).spin) z -
          z4KOrig Lblk bblk Bbuf (K₀).omegaK4 none T0 D.J st'
          (decide (D.u ∈ (D6.observed x L₀ p η).spin)) (D8.sigTD D (D6.observed x L₀ p η).spin) z = 0 := by
        unfold z4KOrig k4C; dsimp only; rw [hc0]; ring
      rw [h0, zero_mul]
    | some sv =>
      rcases sv with ⟨sp', v'⟩
      rw [heat_some_eq, heat_some_eq, ← sub_mul]
      have hsw' := SCShort.switch_vanish (d - 1) Lblk bblk Bbuf (K₀).omegaK4 g₀ T0 R D.J sp' st'
        (decide (D.u ∈ (D6.observed x L₀ p η).spin)) (D8.sigTD D (D6.observed x L₀ p η).spin) v' z hR hg
      change z4Delta Lblk bblk Bbuf (K₀).omegaK4 g₀ T0 D.J sp' st' _ _ v' z * _ = 0
      rw [hsw'.2.2.1, zero_mul]
  have hat0 : ∀ s : D8.Deform d, unitAtDepth L₀ p x a.path η a.recd r a.idx r.rho s = 0 := fun s => by
    have hcases : unitAtDepth L₀ p x a.path η a.recd r a.idx r.rho s =
        ∑ z ∈ nodes (D8.layout x K₀ D s),
          if D8.arm x D z = some (D4.mainLeg r) then
            D8.endpoint x a.path r fun g =>
              unitOutput L₀ p x η r D (D8.terminals x K₀ D s) z pm
                (D8.heat x K₀ D s (D8.terminals x K₀ D s) (D6.observed x L₀ p η).spin g z)
          else 0 := by
      rcases hch with h1 | h1 | h1 <;> (unfold unitAtDepth; rw [h1]; rfl)
    rw [hcases]
    refine Finset.sum_eq_zero fun z _ => ?_
    split_ifs with harm
    · unfold D8.endpoint; rw [halt]; dsimp only
      split_ifs with hsuc hpos
      · rw [unitOutput_sub_same_pins hd Q ε h p x η r D _ z pm]
        have hzero : (fun pm' => D8.heat x K₀ D s (D8.terminals x K₀ D s) (D6.observed x L₀ p η).spin (some g₀) z pm' -
            D8.heat x K₀ D s (D8.terminals x K₀ D s) (D6.observed x L₀ p η).spin none z pm') = fun _ => 0 :=
          funext fun pm' => hvan_z s _ z pm'
        rw [hzero]
        have hbd := unitOutput_norm_le hd Q ε h p x η r D (D8.terminals x K₀ D s) z pm (fun _ => 0) le_rfl (fun _ => by simp)
        rw [mul_zero] at hbd; exact norm_le_zero_iff.mp hbd
      · rw [unitOutput_sub_same_pins hd Q ε h p x η r D _ z pm]
        have hzero : (fun pm' => D8.heat x K₀ D s (D8.terminals x K₀ D s) (D6.observed x L₀ p η).spin (some g₀) z pm' -
            D8.heat x K₀ D s (D8.terminals x K₀ D s) (D6.observed x L₀ p η).spin none z pm') = fun _ => 0 :=
          funext fun pm' => hvan_z s _ z pm'
        rw [hzero]
        have hbd := unitOutput_norm_le hd Q ε h p x η r D (D8.terminals x K₀ D s) z pm (fun _ => 0) le_rfl (fun _ => by simp)
        rw [mul_zero] at hbd; rw [neg_eq_zero]; exact norm_le_zero_iff.mp hbd
      · rfl
    · rfl
  unfold unitChange; dsimp only; rw [hat0, hat0, sub_self]

/-- Helper reducing `D8.endpoint` over `D8.heat` to a single heat functional `heatE_mat`. -/
private def heatE_mat (w : Word d x.t) (r : RowD) (D : D8.SlotD x.V d) (σ : Finset x.V)
    (s : D8.Deform d) (pins : D8.Mask d) (z : Pos (d - 1)) (pm' : D8.Dart x → Bool) : ℂ :=
  match r.alt with
  | none => D8.heat x K₀ D s pins σ none z pm'
  | some (g₀, pos) =>
    if D8.successor x w r then
      let df := D8.heat x K₀ D s pins σ (some g₀) z pm' - D8.heat x K₀ D s pins σ none z pm'
      if pos then df else -df
    else 0

private lemma heatE_mat_end_eq (η : D6.Sample L₀ p x) (w : Word d x.t) (r : RowD)
    (D : D8.SlotD x.V d) (pm : D8.Dart x → Bool)
    (s : D8.Deform d) (pins : D8.Mask d) (z : Pos (d - 1)) :
    (D8.endpoint x w r fun g => unitOutput L₀ p x η r D pins z pm
      (D8.heat x K₀ D s pins (D6.observed x L₀ p η).spin g z)) =
    unitOutput L₀ p x η r D pins z pm (heatE_mat hd Q ε h p x w r D (D6.observed x L₀ p η).spin s pins z) := by
  cases halt : r.alt with
  | none =>
    simp only [D8.endpoint, halt]
    congr 1; funext pm'; simp only [heatE_mat, halt]
  | some gp =>
    rcases gp with ⟨g₀, pos⟩
    simp only [D8.endpoint, halt]
    by_cases hsuc : D8.successor x w r
    · simp only [hsuc, ↓reduceIte]
      rw [unitOutput_sub_same_pins hd Q ε h p x η r D pins z]
      cases pos
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hneg : ∀ (R : (D8.Dart x → Bool) → ℂ),
            -unitOutput L₀ p x η r D pins z pm R = unitOutput L₀ p x η r D pins z pm (fun s' => -R s') := fun R => by
          have h0 := unitOutput_sub_same_pins hd Q ε h p x η r D pins z pm (fun _ => 0) R
          have hz0 : unitOutput L₀ p x η r D pins z pm (fun _ => 0) = 0 := by
            have hbd := unitOutput_norm_le hd Q ε h p x η r D pins z pm (fun _ => 0) le_rfl (fun _ => by simp)
            rw [mul_zero] at hbd; exact norm_le_zero_iff.mp hbd
          rw [hz0, zero_sub] at h0; simpa using h0
        rw [hneg _]
        congr 1; funext pm'; simp only [heatE_mat, halt, hsuc, ↓reduceIte, Bool.false_eq_true]
      · simp only [↓reduceIte]
        congr 1; funext pm'; simp only [heatE_mat, halt, hsuc, ↓reduceIte]
    · simp only [hsuc, Bool.false_eq_true, ↓reduceIte]
      have h0 : heatE_mat hd Q ε h p x w r D (D6.observed x L₀ p η).spin s pins z = fun _ => 0 := by
        funext pm'; simp only [heatE_mat, halt, hsuc, Bool.false_eq_true, ↓reduceIte]
      rw [h0]; symm
      have hbd := unitOutput_norm_le hd Q ε h p x η r D pins z pm (fun _ => 0) le_rfl (fun _ => by simp)
      rw [mul_zero] at hbd; exact norm_le_zero_iff.mp hbd

private lemma heatE_mat_norm_s {lam : ℝ} (hlam0 : 0 < lam) (hlam_le : lam ≤ dec)
    (h150 : 150 * s₀ ≤ lam * Real.log (d : ℝ))
    (η : D6.Sample L₀ p x) (a : D8.Request x)
    (hbal : Balanced 4 (D8.T0D (D8.tree x a)))
    (hR : CompT11.IsRealize x.P.GS (D8.tree x a).u (D8.T0D (D8.tree x a)) (CompT11.layLab (D8.tree x a).c))
    (hη : (D6.observed x L₀ p η).spin ∈ indepSets x.P.G x.P.S)
    {B : D8.Mask d} (hsp : P8.Sparse L₀ x a (D8.stopped L₀ x a B))
    {v : ℂ} (hv : v ∈ dom L₀) (z : Pos (d - 1)) (pm' : D8.Dart x → Bool) :
    ‖heatE_mat hd Q ε h p x a.path a.inc.1 (D8.tree x a) (D6.observed x L₀ p η).spin
      (some (D8.stopped L₀ x a B, v)) (D8.terminals x K₀ (D8.tree x a) (some (D8.stopped L₀ x a B, v))) z pm'‖ ≤
      2 * Cz4K hd ε h * dpow (d - 1) ((1 - lam) * (z.length : ℝ)) := by
  classical
  set r := a.inc.1; set D := D8.tree x a; set T0 := D8.T0D D
  set sp := D8.stopped L₀ x a B
  set W : Pos (d - 1) → ℝ := fun q => if q ∈ B then 1 else 0
  set θ : Pos (d - 1) → ℝ := fun _ => 1
  set σ := (D6.observed x L₀ p η).spin
  set σu := decide (D.u ∈ σ); set τ := D8.sigTD D σ
  set pins₁ := D8.terminals x K₀ D (some (sp, v)); set pins₀ := D8.terminals x K₀ D none
  have hs_en := sparse_to_energy hd Q ε h x a B hsp
  have htr : ‖(SC.Proj.trD σu τ z : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact trD_abs_le_one hd σu τ z
  set st' := D8.marks x D (pins₁ ∪ pins₀) (fun e' => if e'.2 = D8.zVD D z then false else pm' e')
  have hK := fun g => (z4DO_K_linear_le_of_rate hd Q ε h hlam0 hlam_le h150 (K₀).omegaK4 T0 hbal W θ D.J
    st' σu τ (tfeas_of_realize_indep x D hR st' hη) hs_en hv g z).1
  have hKnn : 0 ≤ Cz4K hd ε h * dpow (d - 1) ((1 - lam) * (z.length : ℝ)) :=
    mul_nonneg (Cz4K_nonneg hd ε h) (SC.Proj.dpow_nonneg _ _)
  cases halt : r.alt with
  | none =>
    simp only [heatE_mat, halt]; rw [heat_some_eq, norm_mul]
    calc _ ≤ Cz4K hd ε h * dpow (d - 1) ((1 - lam) * (z.length : ℝ)) * 1 :=
          mul_le_mul (hK none) htr (norm_nonneg _) hKnn
      _ ≤ _ := by linarith
  | some gp =>
    rcases gp with ⟨g₀, pos⟩; simp only [heatE_mat, halt]
    split_ifs with hsuc hpos
    · rw [heat_some_eq, heat_some_eq, ← sub_mul, norm_mul]
      calc _ ≤ (Cz4K hd ε h * dpow (d - 1) ((1 - lam) * (z.length : ℝ)) +
            Cz4K hd ε h * dpow (d - 1) ((1 - lam) * (z.length : ℝ))) * 1 :=
            mul_le_mul ((norm_sub_le _ _).trans (add_le_add (hK (some g₀)) (hK none))) htr (norm_nonneg _) (add_nonneg hKnn hKnn)
        _ = _ := by ring
    · rw [norm_neg, heat_some_eq, heat_some_eq, ← sub_mul, norm_mul]
      calc _ ≤ (Cz4K hd ε h * dpow (d - 1) ((1 - lam) * (z.length : ℝ)) +
            Cz4K hd ε h * dpow (d - 1) ((1 - lam) * (z.length : ℝ))) * 1 :=
            mul_le_mul ((norm_sub_le _ _).trans (add_le_add (hK (some g₀)) (hK none))) htr (norm_nonneg _) (add_nonneg hKnn hKnn)
        _ = _ := by ring
    · rw [norm_zero]; linarith

private lemma heatE_mat_norm_0 {lam : ℝ} (h150 : 150 * s₀ ≤ lam * Real.log (d : ℝ))
    (η : D6.Sample L₀ p x) (a : D8.Request x)
    (hbal : Balanced 4 (D8.T0D (D8.tree x a)))
    (hR : CompT11.IsRealize x.P.GS (D8.tree x a).u (D8.T0D (D8.tree x a)) (CompT11.layLab (D8.tree x a).c))
    (hη : (D6.observed x L₀ p η).spin ∈ indepSets x.P.G x.P.S)
    (z : Pos (d - 1)) (pm' : D8.Dart x → Bool) :
    ‖heatE_mat hd Q ε h p x a.path a.inc.1 (D8.tree x a) (D6.observed x L₀ p η).spin
      none (D8.terminals x K₀ (D8.tree x a) none) z pm'‖ ≤
      2 * Cz4K hd ε h * dpow (d - 1) ((1 - lam) * (z.length : ℝ)) := by
  set r := a.inc.1; set D := D8.tree x a
  set σ := (D6.observed x L₀ p η).spin
  set σu := decide (D.u ∈ σ); set τ := D8.sigTD D σ
  set pins₀ := D8.terminals x K₀ D none
  have hd' : 2 ≤ d - 1 + 1 := by omega
  have htr : ‖(SC.Proj.trD σu τ z : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact trD_abs_le_one hd σu τ z
  have hK6 : ∀ g, ‖D8.heat x K₀ D none pins₀ σ g z pm'‖ ≤
      Cz4K hd ε h * dpow (d - 1) ((1 - lam) * (z.length : ℝ)) := fun g => by
    have h1 := heatCoef_none_le_k6 hd Q ε h p x D hbal hR pins₀ hη g z pm'
    have hres_le : D0.reserve hd ε h ≤ Cz4K hd ε h := by
      have h1' : 0 ≤ max (CbC hd ε) (lastMax hd ε) * (d : ℝ) ^ (D0.last d s₀) := by
        have := CbC_nonneg hd ε; have := lastMax_nonneg hd ε; positivity
      exact (le_add_of_nonneg_left h1').trans (le_max_left _ _)
    have hα := alphaK5T_ge_one_sub_rate hd ε h h150
    have hdp : dpow (d - 1) (ConcreteCA1.L.alphaK5T d s₀ * (z.length : ℝ)) ≤
        dpow (d - 1) ((1 - lam) * (z.length : ℝ)) :=
      dpow_mono_le hd' (mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg _))
    unfold D8.heat; rw [norm_mul]
    calc _ ≤ (D0.reserve hd ε h * dpow (d - 1) (ConcreteCA1.L.alphaK5T d s₀ * (z.length : ℝ))) * 1 :=
          mul_le_mul h1 htr (norm_nonneg _) (mul_nonneg (D0.reserve_pos hd h).le (SC.Proj.dpow_nonneg _ _))
      _ ≤ Cz4K hd ε h * dpow (d - 1) ((1 - lam) * (z.length : ℝ)) := by
          rw [mul_one]; exact mul_le_mul hres_le hdp (SC.Proj.dpow_nonneg _ _) (Cz4K_nonneg hd ε h)
  cases halt : r.alt with
  | none =>
    simp only [heatE_mat, halt]
    exact (hK6 none).trans (by linarith [mul_nonneg (Cz4K_nonneg hd ε h) (SC.Proj.dpow_nonneg (d - 1) ((1 - lam) * (z.length : ℝ)))])
  | some gp =>
    rcases gp with ⟨g₀, pos⟩; simp only [heatE_mat, halt]
    split_ifs with hsuc hpos
    · linarith [(norm_sub_le _ _).trans (add_le_add (hK6 (some g₀)) (hK6 none))]
    · rw [norm_neg]; linarith [(norm_sub_le _ _).trans (add_le_add (hK6 (some g₀)) (hK6 none))]
    · rw [norm_zero]; exact mul_nonneg (by linarith [Cz4K_nonneg hd ε h]) (SC.Proj.dpow_nonneg _ _)

private lemma heatE_mat_diff {lam : ℝ} (hlam0 : 0 < lam) (hlam_le : lam ≤ dec)
    (h150 : 150 * s₀ ≤ lam * Real.log (d : ℝ))
    (η : D6.Sample L₀ p x) (a : D8.Request x)
    (hbal : Balanced 4 (D8.T0D (D8.tree x a)))
    (hR : CompT11.IsRealize x.P.GS (D8.tree x a).u (D8.T0D (D8.tree x a)) (CompT11.layLab (D8.tree x a).c))
    (hη : (D6.observed x L₀ p η).spin ∈ indepSets x.P.G x.P.S)
    {B : D8.Mask d} (hsp : P8.Sparse L₀ x a (D8.stopped L₀ x a B))
    {v : ℂ} (hv : v ∈ dom L₀) (z : Pos (d - 1)) (pm' : D8.Dart x → Bool) :
    ‖heatE_mat hd Q ε h p x a.path a.inc.1 (D8.tree x a) (D6.observed x L₀ p η).spin
        (some (D8.stopped L₀ x a B, v)) (D8.terminals x K₀ (D8.tree x a) (some (D8.stopped L₀ x a B, v))) z pm' -
      heatE_mat hd Q ε h p x a.path a.inc.1 (D8.tree x a) (D6.observed x L₀ p η).spin
        none (D8.terminals x K₀ (D8.tree x a) none) z pm'‖ ≤
      4 * Cz4K hd ε h * ∑ y ∈ stopSet Lblk bblk (D8.T0D (D8.tree x a)) (fun q => if q ∈ B then 1 else 0) (fun _ => 1),
        dpow (d - 1) ((1 - lam) * (unionLen [z, y] : ℝ)) := by
  classical
  set r := a.inc.1; set D := D8.tree x a; set T0 := D8.T0D D
  set sp := D8.stopped L₀ x a B
  set W : Pos (d - 1) → ℝ := fun q => if q ∈ B then 1 else 0
  set θ : Pos (d - 1) → ℝ := fun _ => 1
  set S := stopSet Lblk bblk T0 W θ
  set σ := (D6.observed x L₀ p η).spin
  set σu := decide (D.u ∈ σ); set τ := D8.sigTD D σ
  set pins₁ := D8.terminals x K₀ D (some (sp, v)); set pins₀ := D8.terminals x K₀ D none
  have hs_en := sparse_to_energy hd Q ε h x a B hsp
  have htr : ‖(SC.Proj.trD σu τ z : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact trD_abs_le_one hd σu τ z
  set pm₀ := fun e' => if e'.2 = D8.zVD D z then false else pm' e'
  set st₁ := D8.marks x D (pins₁ ∪ pins₀) pm₀
  set st₀ := D8.marks x D (pins₀ ∪ pins₀) pm₀
  have hprom_eq : promAt T0 st₀ = promAt T0 st₁ :=
    promAt_congr_leaves T0 st₀ st₁ fun γ hγ => (marks_short_agree_orig_leaves hd Q ε h p x D (some (sp, v)) pm₀ γ hγ).symm
  have hOrig_eq : ∀ g, z4KOrig Lblk bblk Bbuf (K₀).omegaK4 g T0 D.J st₀ σu τ z =
      z4KOrig Lblk bblk Bbuf (K₀).omegaK4 g T0 D.J st₁ σu τ z := fun g => by
    cases g with
    | none => unfold z4KOrig; rw [hprom_eq]
    | some g0 => unfold z4KOrig k4C; dsimp only; cases SC.Phi.K4.k4case2 Lblk bblk Bbuf (K₀).omegaK4 g0 T0 D.J (fun _ => False) <;> simp [hprom_eq]
  have hDO_K := fun g => (z4DO_K_linear_le_of_rate hd Q ε h hlam0 hlam_le h150 (K₀).omegaK4 T0 hbal W θ D.J
    st₁ σu τ (tfeas_of_realize_indep x D hR st₁ hη) hs_en hv g z).2
  have hDO_D := fun g0 => z4DO_Delta_linear_le_of_rate hd Q ε h hlam0 hlam_le h150 (K₀).omegaK4 T0 hbal W θ D.J
    st₁ σu τ (tfeas_of_realize_indep x D hR st₁ hη) hs_en hv g0 z
  have hSum_nn : 0 ≤ ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, y] : ℝ)) :=
    Finset.sum_nonneg fun _ _ => SC.Proj.dpow_nonneg _ _
  cases halt : r.alt with
  | none =>
    simp only [heatE_mat, halt]
    rw [heat_some_eq, heat_none_eq, hOrig_eq none, ← sub_mul, norm_mul]
    change ‖z4DO_K Lblk bblk Bbuf (K₀).omegaK4 none T0 D.J sp st₁ σu τ v z‖ * ‖(SC.Proj.trD σu τ z : ℂ)‖ ≤ _
    calc _ ≤ (2 * Cz4K hd ε h * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, y] : ℝ))) * 1 :=
          mul_le_mul (hDO_K none) htr (norm_nonneg _) (mul_nonneg (by linarith [Cz4K_nonneg hd ε h]) hSum_nn)
      _ ≤ _ := by linarith [mul_nonneg (Cz4K_nonneg hd ε h) hSum_nn]
  | some gp =>
    rcases gp with ⟨g₀, pos⟩; simp only [heatE_mat, halt]
    split_ifs with hsuc hpos
    · have hrew : (D8.heat x K₀ D (some (sp, v)) pins₁ σ (some g₀) z pm' - D8.heat x K₀ D (some (sp, v)) pins₁ σ none z pm') -
          (D8.heat x K₀ D none pins₀ σ (some g₀) z pm' - D8.heat x K₀ D none pins₀ σ none z pm') =
          z4DO_Delta Lblk bblk Bbuf (K₀).omegaK4 g₀ T0 D.J sp st₁ σu τ v z * (SC.Proj.trD σu τ z : ℂ) := by
        rw [heat_some_eq, heat_some_eq, heat_none_eq, heat_none_eq, hOrig_eq (some g₀), hOrig_eq none]
        unfold z4DO_Delta z4Delta z4DeltaOrig; ring
      rw [hrew, norm_mul]
      exact (mul_le_mul (hDO_D g₀) htr (norm_nonneg _) (mul_nonneg (by linarith [Cz4K_nonneg hd ε h]) hSum_nn)).trans_eq (mul_one _)
    · have hrew : -(D8.heat x K₀ D (some (sp, v)) pins₁ σ (some g₀) z pm' - D8.heat x K₀ D (some (sp, v)) pins₁ σ none z pm') -
          -(D8.heat x K₀ D none pins₀ σ (some g₀) z pm' - D8.heat x K₀ D none pins₀ σ none z pm') =
          -(z4DO_Delta Lblk bblk Bbuf (K₀).omegaK4 g₀ T0 D.J sp st₁ σu τ v z * (SC.Proj.trD σu τ z : ℂ)) := by
        rw [heat_some_eq, heat_some_eq, heat_none_eq, heat_none_eq, hOrig_eq (some g₀), hOrig_eq none]
        unfold z4DO_Delta z4Delta z4DeltaOrig; ring
      rw [hrew, norm_neg, norm_mul]
      exact (mul_le_mul (hDO_D g₀) htr (norm_nonneg _) (mul_nonneg (by linarith [Cz4K_nonneg hd ε h]) hSum_nn)).trans_eq (mul_one _)
    · rw [sub_self, norm_zero]; exact mul_nonneg (by linarith [Cz4K_nonneg hd ε h]) hSum_nn

private lemma heatE_mat_flip_s {lam : ℝ} (hlam0 : 0 < lam) (hlam_le : lam ≤ dec)
    (h150 : 150 * s₀ ≤ lam * Real.log (d : ℝ))
    (η : D6.Sample L₀ p x) (a : D8.Request x)
    {u : x.V} (hbal : Balanced 4 (D8.T0D (D8.tree x a)))
    (hcut : IsCut x.P.GS (d - 1 + 1) u (some (D8.tree x a).u) (D8.tree x a).c)
    {B : D8.Mask d} (hsp : P8.Sparse L₀ x a (D8.stopped L₀ x a B))
    {v : ℂ} (hv : v ∈ dom L₀) (pm : D8.Dart x → Bool) (z : Pos (d - 1)) (e : D8.Dart x)
    {γ₀ : Pos (d - 1)} (hγ₀ : γ₀ ∈ D8.terminals x K₀ (D8.tree x a) (some (D8.stopped L₀ x a B, v)))
    (hocc : D8.occEdgeD (D8.tree x a) γ₀ = e) :
    ‖heatE_mat hd Q ε h p x a.path a.inc.1 (D8.tree x a) (D6.observed x L₀ p η).spin
        (some (D8.stopped L₀ x a B, v)) (D8.terminals x K₀ (D8.tree x a) (some (D8.stopped L₀ x a B, v))) z
        (Function.update pm e true) -
      heatE_mat hd Q ε h p x a.path a.inc.1 (D8.tree x a) (D6.observed x L₀ p η).spin
        (some (D8.stopped L₀ x a B, v)) (D8.terminals x K₀ (D8.tree x a) (some (D8.stopped L₀ x a B, v))) z
        (Function.update pm e false)‖ ≤
      2 * CflipC hd ε h * dpow (d - 1) ((1 - lam / 2) * (unionLen [z, γ₀] : ℝ)) := by
  classical
  set r := a.inc.1; set D := D8.tree x a; set T0 := D8.T0D D
  set sp := D8.stopped L₀ x a B
  set W : Pos (d - 1) → ℝ := fun q => if q ∈ B then 1 else 0
  set θ : Pos (d - 1) → ℝ := fun _ => 1
  set σ := (D6.observed x L₀ p η).spin
  set σu := decide (D.u ∈ σ); set τ := D8.sigTD D σ
  set pins₁ := D8.terminals x K₀ D (some (sp, v)); set pins₀ := D8.terminals x K₀ D none
  have hs_en := sparse_to_energy hd Q ε h x a B hsp
  have htr : ‖(SC.Proj.trD σu τ z : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact trD_abs_le_one hd σu τ z
  have hγ₀_leaf : γ₀ ∈ leaves (shortAt bblk T0 sp) := (Finset.mem_filter.mp hγ₀).1
  by_cases he2 : e.2 = D8.zVD D z
  · have hfun : (fun e' => if e'.2 = D8.zVD D z then false else Function.update pm e true e') =
        (fun e' => if e'.2 = D8.zVD D z then false else Function.update pm e false e') := by
      funext e'
      by_cases h' : e' = e
      · subst h'; simp [he2]
      · simp [Function.update_of_ne h']
    have hheq : ∀ g, D8.heat x K₀ D (some (sp, v)) pins₁ σ g z (Function.update pm e true) =
        D8.heat x K₀ D (some (sp, v)) pins₁ σ g z (Function.update pm e false) := fun g => by
      rw [heat_some_eq, heat_some_eq, hfun]
    cases halt : r.alt <;> simp [heatE_mat, halt, hheq]
    · exact mul_nonneg (by linarith [CflipC_nonneg hd ε h]) (SC.Proj.dpow_nonneg _ _)
    · exact mul_nonneg (by linarith [CflipC_nonneg hd ε h]) (SC.Proj.dpow_nonneg _ _)
  · set pm₀ := fun e' => if e'.2 = D8.zVD D z then false else pm e'
    set st_base := D8.marks x D (pins₁ ∪ pins₀) pm₀
    have hmk_t := marks_update_eq_update hd Q ε h p x D (some (sp, v)) hcut z pm e he2 (Finset.mem_union_left _ hγ₀) hocc true
    have hmk_f := marks_update_eq_update hd Q ε h p x D (some (sp, v)) hcut z pm e he2 (Finset.mem_union_left _ hγ₀) hocc false
    cases halt : r.alt with
    | none =>
      simp only [heatE_mat, halt]
      rw [heat_some_eq, heat_some_eq, hmk_t, hmk_f, ← sub_mul, norm_mul]
      have hfl := nablaQ_z4K_le_of_rate hd Q ε h hlam0 hlam_le h150 (K₀).omegaK4 T0 hbal W θ D.J st_base σu τ hs_en hv hγ₀_leaf none z
      calc _ ≤ CflipC hd ε h * dpow (d - 1) ((1 - lam / 2) * (unionLen [z, γ₀] : ℝ)) * 1 :=
            mul_le_mul hfl htr (norm_nonneg _) (mul_nonneg (CflipC_nonneg hd ε h) (SC.Proj.dpow_nonneg _ _))
        _ ≤ _ := by linarith [mul_nonneg (CflipC_nonneg hd ε h) (SC.Proj.dpow_nonneg (d - 1) ((1 - lam / 2) * (unionLen [z, γ₀] : ℝ)))]
    | some gp =>
      rcases gp with ⟨g₀, pos⟩; simp only [heatE_mat, halt]
      split_ifs with hsuc hpos
      · have hrew : (D8.heat x K₀ D (some (sp, v)) pins₁ σ (some g₀) z (Function.update pm e true) -
            D8.heat x K₀ D (some (sp, v)) pins₁ σ none z (Function.update pm e true)) -
          (D8.heat x K₀ D (some (sp, v)) pins₁ σ (some g₀) z (Function.update pm e false) -
            D8.heat x K₀ D (some (sp, v)) pins₁ σ none z (Function.update pm e false)) =
          (z4Delta Lblk bblk Bbuf (K₀).omegaK4 g₀ T0 D.J sp (Function.update st_base γ₀ true) σu τ v z -
            z4Delta Lblk bblk Bbuf (K₀).omegaK4 g₀ T0 D.J sp (Function.update st_base γ₀ false) σu τ v z) *
            (SC.Proj.trD σu τ z : ℂ) := by
          rw [heat_some_eq, heat_some_eq, heat_some_eq, heat_some_eq, hmk_t, hmk_f]
          unfold z4Delta; ring
        rw [hrew, norm_mul]
        have hfl := nablaQ_z4Delta_le_of_rate hd Q ε h hlam0 hlam_le h150 (K₀).omegaK4 T0 hbal W θ D.J st_base σu τ hs_en hv hγ₀_leaf g₀ z
        exact (mul_le_mul hfl htr (norm_nonneg _) (mul_nonneg (by linarith [CflipC_nonneg hd ε h]) (SC.Proj.dpow_nonneg _ _))).trans_eq (mul_one _)
      · have hrew : -(D8.heat x K₀ D (some (sp, v)) pins₁ σ (some g₀) z (Function.update pm e true) -
            D8.heat x K₀ D (some (sp, v)) pins₁ σ none z (Function.update pm e true)) -
          -(D8.heat x K₀ D (some (sp, v)) pins₁ σ (some g₀) z (Function.update pm e false) -
            D8.heat x K₀ D (some (sp, v)) pins₁ σ none z (Function.update pm e false)) =
          -((z4Delta Lblk bblk Bbuf (K₀).omegaK4 g₀ T0 D.J sp (Function.update st_base γ₀ true) σu τ v z -
            z4Delta Lblk bblk Bbuf (K₀).omegaK4 g₀ T0 D.J sp (Function.update st_base γ₀ false) σu τ v z) *
            (SC.Proj.trD σu τ z : ℂ)) := by
          rw [heat_some_eq, heat_some_eq, heat_some_eq, heat_some_eq, hmk_t, hmk_f]
          unfold z4Delta; ring
        rw [hrew, norm_neg, norm_mul]
        have hfl := nablaQ_z4Delta_le_of_rate hd Q ε h hlam0 hlam_le h150 (K₀).omegaK4 T0 hbal W θ D.J st_base σu τ hs_en hv hγ₀_leaf g₀ z
        exact (mul_le_mul hfl htr (norm_nonneg _) (mul_nonneg (by linarith [CflipC_nonneg hd ε h]) (SC.Proj.dpow_nonneg _ _))).trans_eq (mul_one _)
      · rw [sub_self, norm_zero]; exact mul_nonneg (by linarith [CflipC_nonneg hd ε h]) (SC.Proj.dpow_nonneg _ _)

private lemma heatE_mat_flip_0 {lam : ℝ} (hlam0 : 0 < lam) (hlam_le : lam ≤ dec)
    (h150 : 150 * s₀ ≤ lam * Real.log (d : ℝ))
    (η : D6.Sample L₀ p x) (a : D8.Request x)
    {u : x.V} (hbal : Balanced 4 (D8.T0D (D8.tree x a)))
    (hR : CompT11.IsRealize x.P.GS (D8.tree x a).u (D8.T0D (D8.tree x a)) (CompT11.layLab (D8.tree x a).c))
    (hcut : IsCut x.P.GS (d - 1 + 1) u (some (D8.tree x a).u) (D8.tree x a).c)
    (hη : (D6.observed x L₀ p η).spin ∈ indepSets x.P.G x.P.S)
    (pm : D8.Dart x → Bool) (z : Pos (d - 1)) (e : D8.Dart x)
    {γ₀ : Pos (d - 1)} (hγ₀ : γ₀ ∈ D8.terminals x K₀ (D8.tree x a) none)
    (hocc : D8.occEdgeD (D8.tree x a) γ₀ = e) :
    ‖heatE_mat hd Q ε h p x a.path a.inc.1 (D8.tree x a) (D6.observed x L₀ p η).spin
        none (D8.terminals x K₀ (D8.tree x a) none) z (Function.update pm e true) -
      heatE_mat hd Q ε h p x a.path a.inc.1 (D8.tree x a) (D6.observed x L₀ p η).spin
        none (D8.terminals x K₀ (D8.tree x a) none) z (Function.update pm e false)‖ ≤
      2 * CflipC hd ε h * dpow (d - 1) ((1 - lam / 2) * (unionLen [z, γ₀] : ℝ)) := by
  classical
  set r := a.inc.1; set D := D8.tree x a; set T0 := D8.T0D D
  set σ := (D6.observed x L₀ p η).spin
  set σu := decide (D.u ∈ σ); set τ := D8.sigTD D σ
  set pins₀ := D8.terminals x K₀ D none
  have htr : ‖(SC.Proj.trD σu τ z : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact trD_abs_le_one hd σu τ z
  have hγ₀_leaf : γ₀ ∈ leaves T0 := (Finset.mem_filter.mp hγ₀).1
  by_cases he2 : e.2 = D8.zVD D z
  · have hfun : (fun e' => if e'.2 = D8.zVD D z then false else Function.update pm e true e') =
        (fun e' => if e'.2 = D8.zVD D z then false else Function.update pm e false e') := by
      funext e'
      by_cases h' : e' = e
      · subst h'; simp [he2]
      · simp [Function.update_of_ne h']
    have hheq : ∀ g, D8.heat x K₀ D none pins₀ σ g z (Function.update pm e true) =
        D8.heat x K₀ D none pins₀ σ g z (Function.update pm e false) := fun g => by
      rw [heat_none_eq, heat_none_eq, hfun]
    cases halt : r.alt <;> simp [heatE_mat, halt, hheq]
    · exact mul_nonneg (by linarith [CflipC_nonneg hd ε h]) (SC.Proj.dpow_nonneg _ _)
    · exact mul_nonneg (by linarith [CflipC_nonneg hd ε h]) (SC.Proj.dpow_nonneg _ _)
  · set pm₀ := fun e' => if e'.2 = D8.zVD D z then false else pm e'
    set st_base := D8.marks x D (pins₀ ∪ pins₀) pm₀
    have hmk_t := marks_update_eq_update hd Q ε h p x D none hcut z pm e he2 (Finset.mem_union_left _ hγ₀) hocc true
    have hmk_f := marks_update_eq_update hd Q ε h p x D none hcut z pm e he2 (Finset.mem_union_left _ hγ₀) hocc false
    cases halt : r.alt with
    | none =>
      simp only [heatE_mat, halt]
      rw [heat_none_eq, heat_none_eq, hmk_t, hmk_f, ← sub_mul, norm_mul]
      have hfl := nablaQ_z4KOrig_le_of_rate hd Q ε h hlam0 hlam_le h150 (K₀).omegaK4 T0 hbal D.J st_base σu τ
        (fun st' => tfeas_of_realize_indep x D hR st' hη) hγ₀_leaf none z
      calc _ ≤ CflipC hd ε h * dpow (d - 1) ((1 - lam / 2) * (unionLen [z, γ₀] : ℝ)) * 1 :=
            mul_le_mul hfl htr (norm_nonneg _) (mul_nonneg (CflipC_nonneg hd ε h) (SC.Proj.dpow_nonneg _ _))
        _ ≤ _ := by linarith [mul_nonneg (CflipC_nonneg hd ε h) (SC.Proj.dpow_nonneg (d - 1) ((1 - lam / 2) * (unionLen [z, γ₀] : ℝ)))]
    | some gp =>
      rcases gp with ⟨g₀, pos⟩; simp only [heatE_mat, halt]
      split_ifs with hsuc hpos
      · have hrew : (D8.heat x K₀ D none pins₀ σ (some g₀) z (Function.update pm e true) -
            D8.heat x K₀ D none pins₀ σ none z (Function.update pm e true)) -
          (D8.heat x K₀ D none pins₀ σ (some g₀) z (Function.update pm e false) -
            D8.heat x K₀ D none pins₀ σ none z (Function.update pm e false)) =
          (z4DeltaOrig Lblk bblk Bbuf (K₀).omegaK4 g₀ T0 D.J (Function.update st_base γ₀ true) σu τ z -
            z4DeltaOrig Lblk bblk Bbuf (K₀).omegaK4 g₀ T0 D.J (Function.update st_base γ₀ false) σu τ z) *
            (SC.Proj.trD σu τ z : ℂ) := by
          rw [heat_none_eq, heat_none_eq, heat_none_eq, heat_none_eq, hmk_t, hmk_f]
          unfold z4DeltaOrig; ring
        rw [hrew, norm_mul]
        have hfl := nablaQ_z4DeltaOrig_le_of_rate hd Q ε h hlam0 hlam_le h150 (K₀).omegaK4 T0 hbal D.J st_base σu τ
          (fun st' => tfeas_of_realize_indep x D hR st' hη) hγ₀_leaf g₀ z
        exact (mul_le_mul hfl htr (norm_nonneg _) (mul_nonneg (by linarith [CflipC_nonneg hd ε h]) (SC.Proj.dpow_nonneg _ _))).trans_eq (mul_one _)
      · have hrew : -(D8.heat x K₀ D none pins₀ σ (some g₀) z (Function.update pm e true) -
            D8.heat x K₀ D none pins₀ σ none z (Function.update pm e true)) -
          -(D8.heat x K₀ D none pins₀ σ (some g₀) z (Function.update pm e false) -
            D8.heat x K₀ D none pins₀ σ none z (Function.update pm e false)) =
          -((z4DeltaOrig Lblk bblk Bbuf (K₀).omegaK4 g₀ T0 D.J (Function.update st_base γ₀ true) σu τ z -
            z4DeltaOrig Lblk bblk Bbuf (K₀).omegaK4 g₀ T0 D.J (Function.update st_base γ₀ false) σu τ z) *
            (SC.Proj.trD σu τ z : ℂ)) := by
          rw [heat_none_eq, heat_none_eq, heat_none_eq, heat_none_eq, hmk_t, hmk_f]
          unfold z4DeltaOrig; ring
        rw [hrew, norm_neg, norm_mul]
        have hfl := nablaQ_z4DeltaOrig_le_of_rate hd Q ε h hlam0 hlam_le h150 (K₀).omegaK4 T0 hbal D.J st_base σu τ
          (fun st' => tfeas_of_realize_indep x D hR st' hη) hγ₀_leaf g₀ z
        exact (mul_le_mul hfl htr (norm_nonneg _) (mul_nonneg (by linarith [CflipC_nonneg hd ε h]) (SC.Proj.dpow_nonneg _ _))).trans_eq (mul_one _)
      · rw [sub_self, norm_zero]; exact mul_nonneg (by linarith [CflipC_nonneg hd ε h]) (SC.Proj.dpow_nonneg _ _)

private lemma heatE_mat_mix {lam : ℝ} (hlam0 : 0 < lam) (hlam_le : lam ≤ dec)
    (h150 : 150 * s₀ ≤ lam * Real.log (d : ℝ))
    (η : D6.Sample L₀ p x) (a : D8.Request x)
    {u : x.V} (hbal : Balanced 4 (D8.T0D (D8.tree x a)))
    (hR : CompT11.IsRealize x.P.GS (D8.tree x a).u (D8.T0D (D8.tree x a)) (CompT11.layLab (D8.tree x a).c))
    (hcut : IsCut x.P.GS (d - 1 + 1) u (some (D8.tree x a).u) (D8.tree x a).c)
    (hη : (D6.observed x L₀ p η).spin ∈ indepSets x.P.G x.P.S)
    {B : D8.Mask d} (hsp : P8.Sparse L₀ x a (D8.stopped L₀ x a B))
    {v : ℂ} (hv : v ∈ dom L₀) (pm : D8.Dart x → Bool) (z : Pos (d - 1)) (e : D8.Dart x)
    {γ₀ : Pos (d - 1)}
    (hγ₁ : γ₀ ∈ D8.terminals x K₀ (D8.tree x a) (some (D8.stopped L₀ x a B, v)))
    (hγ₀ : γ₀ ∈ D8.terminals x K₀ (D8.tree x a) none)
    (hocc : D8.occEdgeD (D8.tree x a) γ₀ = e) :
    ‖(heatE_mat hd Q ε h p x a.path a.inc.1 (D8.tree x a) (D6.observed x L₀ p η).spin
          (some (D8.stopped L₀ x a B, v)) (D8.terminals x K₀ (D8.tree x a) (some (D8.stopped L₀ x a B, v))) z
          (Function.update pm e true) -
        heatE_mat hd Q ε h p x a.path a.inc.1 (D8.tree x a) (D6.observed x L₀ p η).spin
          none (D8.terminals x K₀ (D8.tree x a) none) z (Function.update pm e true)) -
      (heatE_mat hd Q ε h p x a.path a.inc.1 (D8.tree x a) (D6.observed x L₀ p η).spin
          (some (D8.stopped L₀ x a B, v)) (D8.terminals x K₀ (D8.tree x a) (some (D8.stopped L₀ x a B, v))) z
          (Function.update pm e false) -
        heatE_mat hd Q ε h p x a.path a.inc.1 (D8.tree x a) (D6.observed x L₀ p η).spin
          none (D8.terminals x K₀ (D8.tree x a) none) z (Function.update pm e false))‖ ≤
      2 * CmixDO hd ε h *
        ∑ y ∈ stopSet Lblk bblk (D8.T0D (D8.tree x a)) (fun q => if q ∈ B then 1 else 0) (fun _ => 1),
          dpow (d - 1) ((1 - lam) * (unionLen [z, γ₀, y] : ℝ)) := by
  classical
  set r := a.inc.1; set D := D8.tree x a; set T0 := D8.T0D D
  set sp := D8.stopped L₀ x a B
  set W : Pos (d - 1) → ℝ := fun q => if q ∈ B then 1 else 0
  set θ : Pos (d - 1) → ℝ := fun _ => 1
  set S := stopSet Lblk bblk T0 W θ
  set σ := (D6.observed x L₀ p η).spin
  set σu := decide (D.u ∈ σ); set τ := D8.sigTD D σ
  set pins₁ := D8.terminals x K₀ D (some (sp, v)); set pins₀ := D8.terminals x K₀ D none
  have hL1 : 1 ≤ Lblk := le_trans (by decide : 1 ≤ 8) (le_max_left 8 _)
  have hs_en := sparse_to_energy hd Q ε h x a B hsp
  have htr : ‖(SC.Proj.trD σu τ z : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact trD_abs_le_one hd σu τ z
  have hγ₁_leaf : γ₀ ∈ leaves (shortAt bblk T0 sp) := (Finset.mem_filter.mp hγ₁).1
  have hγ₀_leaf : γ₀ ∈ leaves T0 := (Finset.mem_filter.mp hγ₀).1
  have hno_γ : ∀ y ∈ S, ¬ y <+: γ₀ := leaves_inter_no_stop_prefix hL1 T0 W θ hγ₁_leaf hγ₀_leaf
  have hSum_nn : 0 ≤ ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, γ₀, y] : ℝ)) :=
    Finset.sum_nonneg fun _ _ => SC.Proj.dpow_nonneg _ _
  by_cases he2 : e.2 = D8.zVD D z
  · have hfun : (fun e' => if e'.2 = D8.zVD D z then false else Function.update pm e true e') =
        (fun e' => if e'.2 = D8.zVD D z then false else Function.update pm e false e') := by
      funext e'
      by_cases h' : e' = e
      · subst h'; simp [he2]
      · simp [Function.update_of_ne h']
    have hheq : ∀ s pins g, D8.heat x K₀ D s pins σ g z (Function.update pm e true) =
        D8.heat x K₀ D s pins σ g z (Function.update pm e false) := fun s pins g => by
      cases s with
      | none => rw [heat_none_eq, heat_none_eq, hfun]
      | some sv => rcases sv with ⟨sp', v'⟩; rw [heat_some_eq, heat_some_eq, hfun]
    cases halt : r.alt <;> simp [heatE_mat, halt, hheq]
    · exact mul_nonneg (by linarith [CmixDO_nonneg hd ε h]) hSum_nn
    · exact mul_nonneg (by linarith [CmixDO_nonneg hd ε h]) hSum_nn
  · set pm₀ := fun e' => if e'.2 = D8.zVD D z then false else pm e'
    set st_base := D8.marks x D (pins₁ ∪ pins₀) pm₀
    have hmk_t := marks_update_eq_update hd Q ε h p x D (some (sp, v)) hcut z pm e he2 (Finset.mem_union_left _ hγ₁) hocc true
    have hmk_f := marks_update_eq_update hd Q ε h p x D (some (sp, v)) hcut z pm e he2 (Finset.mem_union_left _ hγ₁) hocc false
    have hprom_eq : ∀ b : Bool,
        promAt T0 (D8.marks x D (pins₀ ∪ pins₀) (fun e' => if e'.2 = D8.zVD D z then false else Function.update pm e b e')) =
        promAt T0 (Function.update st_base γ₀ b) := fun b => by
      have hmk_b := marks_update_eq_update hd Q ε h p x D (some (sp, v)) hcut z pm e he2 (Finset.mem_union_left _ hγ₁) hocc b
      rw [← hmk_b]
      exact promAt_congr_leaves T0 _ _ fun γ hγ => (marks_short_agree_orig_leaves hd Q ε h p x D (some (sp, v)) _ γ hγ).symm
    have hOrig_eq : ∀ (b : Bool) g,
        z4KOrig Lblk bblk Bbuf (K₀).omegaK4 g T0 D.J
          (D8.marks x D (pins₀ ∪ pins₀) (fun e' => if e'.2 = D8.zVD D z then false else Function.update pm e b e')) σu τ z =
        z4KOrig Lblk bblk Bbuf (K₀).omegaK4 g T0 D.J (Function.update st_base γ₀ b) σu τ z := fun b g => by
      cases g with
      | none => unfold z4KOrig; rw [hprom_eq b]
      | some g0 =>
        unfold z4KOrig k4C; dsimp only
        cases SC.Phi.K4.k4case2 Lblk bblk Bbuf (K₀).omegaK4 g0 T0 D.J (fun _ => False) <;>
          first | rfl | rw [hprom_eq b]
    cases halt : r.alt with
    | none =>
      simp only [heatE_mat, halt]
      rw [heat_some_eq, heat_none_eq, heat_some_eq, heat_none_eq, hmk_t, hmk_f,
        hOrig_eq true none, hOrig_eq false none]
      rw [show (z4K Lblk bblk Bbuf (K₀).omegaK4 none T0 D.J sp (Function.update st_base γ₀ true) σu τ v z * (SC.Proj.trD σu τ z : ℂ) -
            z4KOrig Lblk bblk Bbuf (K₀).omegaK4 none T0 D.J (Function.update st_base γ₀ true) σu τ z * (SC.Proj.trD σu τ z : ℂ)) -
          (z4K Lblk bblk Bbuf (K₀).omegaK4 none T0 D.J sp (Function.update st_base γ₀ false) σu τ v z * (SC.Proj.trD σu τ z : ℂ) -
            z4KOrig Lblk bblk Bbuf (K₀).omegaK4 none T0 D.J (Function.update st_base γ₀ false) σu τ z * (SC.Proj.trD σu τ z : ℂ)) =
          (z4DO_K Lblk bblk Bbuf (K₀).omegaK4 none T0 D.J sp (Function.update st_base γ₀ true) σu τ v z -
            z4DO_K Lblk bblk Bbuf (K₀).omegaK4 none T0 D.J sp (Function.update st_base γ₀ false) σu τ v z) *
            (SC.Proj.trD σu τ z : ℂ) by unfold z4DO_K; ring, norm_mul]
      have hm := nablaQ_z4DO_K_le_of_rate hd Q ε h hlam0 hlam_le h150 (K₀).omegaK4 T0 hbal W θ D.J
        st_base σu τ (fun st' => tfeas_of_realize_indep x D hR st' hη) hs_en hv hγ₁_leaf hγ₀_leaf hno_γ none z
      calc _ ≤ (CmixDO hd ε h * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, γ₀, y] : ℝ))) * 1 :=
            mul_le_mul hm htr (norm_nonneg _) (mul_nonneg (CmixDO_nonneg hd ε h) hSum_nn)
        _ ≤ _ := by linarith [mul_nonneg (CmixDO_nonneg hd ε h) hSum_nn]
    | some gp =>
      rcases gp with ⟨g₀, pos⟩; simp only [heatE_mat, halt]
      split_ifs with hsuc hpos
      · have hrew : ((D8.heat x K₀ D (some (sp, v)) pins₁ σ (some g₀) z (Function.update pm e true) -
              D8.heat x K₀ D (some (sp, v)) pins₁ σ none z (Function.update pm e true)) -
            (D8.heat x K₀ D none pins₀ σ (some g₀) z (Function.update pm e true) -
              D8.heat x K₀ D none pins₀ σ none z (Function.update pm e true))) -
          ((D8.heat x K₀ D (some (sp, v)) pins₁ σ (some g₀) z (Function.update pm e false) -
              D8.heat x K₀ D (some (sp, v)) pins₁ σ none z (Function.update pm e false)) -
            (D8.heat x K₀ D none pins₀ σ (some g₀) z (Function.update pm e false) -
              D8.heat x K₀ D none pins₀ σ none z (Function.update pm e false))) =
          (z4DO_Delta Lblk bblk Bbuf (K₀).omegaK4 g₀ T0 D.J sp (Function.update st_base γ₀ true) σu τ v z -
            z4DO_Delta Lblk bblk Bbuf (K₀).omegaK4 g₀ T0 D.J sp (Function.update st_base γ₀ false) σu τ v z) *
            (SC.Proj.trD σu τ z : ℂ) := by
          rw [heat_some_eq, heat_some_eq, heat_none_eq, heat_none_eq,
            heat_some_eq, heat_some_eq, heat_none_eq, heat_none_eq,
            hmk_t, hmk_f, hOrig_eq true (some g₀), hOrig_eq true none,
            hOrig_eq false (some g₀), hOrig_eq false none]
          unfold z4DO_Delta z4Delta z4DeltaOrig; ring
        rw [hrew, norm_mul]
        have hm := nablaQ_z4DO_Delta_le_of_rate hd Q ε h hlam0 hlam_le h150 (K₀).omegaK4 T0 hbal W θ D.J
          st_base σu τ (fun st' => tfeas_of_realize_indep x D hR st' hη) hs_en hv hγ₁_leaf hγ₀_leaf hno_γ g₀ z
        exact (mul_le_mul hm htr (norm_nonneg _) (mul_nonneg (by linarith [CmixDO_nonneg hd ε h]) hSum_nn)).trans_eq (mul_one _)
      · have hrew : (-(D8.heat x K₀ D (some (sp, v)) pins₁ σ (some g₀) z (Function.update pm e true) -
              D8.heat x K₀ D (some (sp, v)) pins₁ σ none z (Function.update pm e true)) -
            -(D8.heat x K₀ D none pins₀ σ (some g₀) z (Function.update pm e true) -
              D8.heat x K₀ D none pins₀ σ none z (Function.update pm e true))) -
          (-(D8.heat x K₀ D (some (sp, v)) pins₁ σ (some g₀) z (Function.update pm e false) -
              D8.heat x K₀ D (some (sp, v)) pins₁ σ none z (Function.update pm e false)) -
            -(D8.heat x K₀ D none pins₀ σ (some g₀) z (Function.update pm e false) -
              D8.heat x K₀ D none pins₀ σ none z (Function.update pm e false))) =
          -((z4DO_Delta Lblk bblk Bbuf (K₀).omegaK4 g₀ T0 D.J sp (Function.update st_base γ₀ true) σu τ v z -
            z4DO_Delta Lblk bblk Bbuf (K₀).omegaK4 g₀ T0 D.J sp (Function.update st_base γ₀ false) σu τ v z) *
            (SC.Proj.trD σu τ z : ℂ)) := by
          rw [heat_some_eq, heat_some_eq, heat_none_eq, heat_none_eq,
            heat_some_eq, heat_some_eq, heat_none_eq, heat_none_eq,
            hmk_t, hmk_f, hOrig_eq true (some g₀), hOrig_eq true none,
            hOrig_eq false (some g₀), hOrig_eq false none]
          unfold z4DO_Delta z4Delta z4DeltaOrig; ring
        rw [hrew, norm_neg, norm_mul]
        have hm := nablaQ_z4DO_Delta_le_of_rate hd Q ε h hlam0 hlam_le h150 (K₀).omegaK4 T0 hbal W θ D.J
          st_base σu τ (fun st' => tfeas_of_realize_indep x D hR st' hη) hs_en hv hγ₁_leaf hγ₀_leaf hno_γ g₀ z
        exact (mul_le_mul hm htr (norm_nonneg _) (mul_nonneg (by linarith [CmixDO_nonneg hd ε h]) hSum_nn)).trans_eq (mul_one _)
      · simp only [sub_self, norm_zero]; exact mul_nonneg (by linarith [CmixDO_nonneg hd ε h]) hSum_nn

/-- **Main concrete `.phys` / `.aux` / `.mat` `.z4` `unitChange` bound** on ALL of `dom L₀`,
for ANY rate `lam ∈ (0, dec]` with `150 * s₀ ≤ lam * log d`:
1. If NO `z ∈ nodes (T0D D)` has `arm x D z = some (D4.mainLeg r)`, then `unitChange = 0`.
2. If `z ∈ nodes (T0D D)` has `arm x D z = some (D4.mainLeg r)`, then for the `B`-independent
   label `ℓ := rowShortLabel hd Q ε h p x D r z` (whose `routes` all lie in `allPos T0`),
   BOTH the `Z8` linear-in-`B` bound AND the `Z9`/`Z10` uniform bound hold with constant `CmatZ4`! -/
theorem unitChange_short_z4_linear_le_of_rate {lam : ℝ} (hlam0 : 0 < lam) (hlam_le : lam ≤ dec)
    (h150 : 150 * s₀ ≤ lam * Real.log d)
    (η : D6.Sample L₀ p x) (a : D8.Request x)
    (hch : a.inc.1.ch = .phys ∨ a.inc.1.ch = .aux ∨ a.inc.1.ch = .mat)
    {u : x.V} (hbal : Balanced 4 (D8.T0D (D8.tree x a)))
    (hR : CompT11.IsRealize x.P.GS (D8.tree x a).u (D8.T0D (D8.tree x a)) (CompT11.layLab (D8.tree x a).c))
    (hcut : IsCut x.P.GS (d - 1 + 1) u (some (D8.tree x a).u) (D8.tree x a).c)
    (hη : (D6.observed x L₀ p η).spin ∈ indepSets x.P.G x.P.S)
    {B : D8.Mask d} (hsp : P8.Sparse L₀ x a (D8.stopped L₀ x a B))
    {v : ℂ} (hv : v ∈ dom L₀) :
    let r := a.inc.1
    let D := D8.tree x a
    let T0 := D8.T0D D
    ((∀ z ∈ nodes T0, D8.arm x D z ≠ some (D4.mainLeg r)) →
      unitChange L₀ p x η a B v = 0) ∧
    (∀ z ∈ nodes T0, D8.arm x D z = some (D4.mainLeg r) →
      let ℓ := rowShortLabel hd Q ε h p x D r z
      (∀ q ∈ ℓ.routes, q ∈ allPos T0) ∧
      ‖unitChange L₀ p x η a B v‖ ≤
        CmatZ4 hd ε h * ∑ y ∈ B, dpow (d - 1) ((1 - lam) * (unionLen (y :: ℓ.routes) : ℝ)) ∧
      ‖unitChange L₀ p x η a B v‖ ≤
        CmatZ4 hd ε h * dpow (d - 1) ((1 - lam) * (ℓ.m0 : ℝ))) := by
  classical
  dsimp only
  set r := a.inc.1
  set D := D8.tree x a
  set T0 := D8.T0D D
  set sp := D8.stopped L₀ x a B
  set W : Pos (d - 1) → ℝ := fun q => if q ∈ B then 1 else 0
  set θ : Pos (d - 1) → ℝ := fun _ => 1
  set S : Finset (Pos (d - 1)) := stopSet Lblk bblk T0 W θ
  have hS_sub_B : S ⊆ B := stopSet_mask_subset T0 B
  set σ := (D6.observed x L₀ p η).spin
  have hd' : 2 ≤ d - 1 + 1 := by omega
  have hcast : d - 1 + 1 = d := by omega
  have hcastR : ((d - 1 + 1 : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast hcast
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hlam1 : lam ≤ 1 := hlam_le.trans (by
    have hb := beta_le_tiny_log hd ε h
    have hlog := ConcreteCA1.L.log_pos_of_two_le hd
    unfold D8.decay; change D0.beta hd ε / (4 * Real.log d) ≤ 1
    rw [div_le_one (by positivity)]; linarith)
  have hdp_shift1 : ∀ {x' y' : ℕ}, x' ≤ y' + 1 →
      dpow (d - 1) ((1 - lam) * (y' : ℝ)) ≤ (d : ℝ) * dpow (d - 1) ((1 - lam) * (x' : ℝ)) := by
    intro x' y' hxy
    unfold dpow; rw [hcastR]
    conv_rhs => arg 1; rw [← Real.rpow_one (d : ℝ)]
    rw [← Real.rpow_add hd0]
    apply Real.rpow_le_rpow_of_exponent_le hd1
    have hR' : (x' : ℝ) ≤ (y' : ℝ) + 1 := by exact_mod_cast hxy
    nlinarith only [hR', hlam0, hlam1]
  have hnodes_sub : nodes (shortAt bblk T0 sp) ⊆ nodes T0 := nodes_shortAt_subset bblk T0 sp
  set pins₁ := D8.terminals x K₀ D (some (sp, v))
  set pins₀ := D8.terminals x K₀ D none
  set pm := D8.status L₀ p x a.path (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) a.idx
  have hat_eq : ∀ (s : D8.Deform d),
      unitAtDepth L₀ p x a.path η a.recd r a.idx r.rho s =
      ∑ z ∈ nodes (D8.layout x K₀ D s),
        if D8.arm x D z = some (D4.mainLeg r) then
          D8.endpoint x a.path r fun g =>
            unitOutput L₀ p x η r D (D8.terminals x K₀ D s) z pm
              (D8.heat x K₀ D s (D8.terminals x K₀ D s) σ g z)
        else 0 := fun s => by
    rcases hch with h1 | h1 | h1 <;> (unfold unitAtDepth; rw [h1]; rfl)
  let heatE := heatE_mat hd Q ε h p x a.path r D σ
  have hend_eq := fun s pins z => heatE_mat_end_eq hd Q ε h p x η a.path r D pm s pins z
  have hheatE_norm_s := fun z pm' => heatE_mat_norm_s hd Q ε h p x hlam0 hlam_le h150 η a hbal hR hη hsp hv z pm'
  have hheatE_norm_0 := fun z pm' => heatE_mat_norm_0 hd Q ε h p x h150 η a hbal hR hη z pm'
  have hheatE_diff := fun z pm' => heatE_mat_diff hd Q ε h p x hlam0 hlam_le h150 η a hbal hR hη hsp hv z pm'
  have hheatE_flip_s : ∀ (z : Pos (d - 1)) (e : D8.Dart x) {γ₀ : Pos (d - 1)},
      γ₀ ∈ pins₁ → D8.occEdgeD D γ₀ = e →
      ‖heatE (some (sp, v)) pins₁ z (Function.update pm e true) -
        heatE (some (sp, v)) pins₁ z (Function.update pm e false)‖ ≤
      2 * CflipC hd ε h * dpow (d - 1) ((1 - lam / 2) * (unionLen [z, γ₀] : ℝ)) :=
    fun z e {_} hγ₀ hocc =>
      heatE_mat_flip_s hd Q ε h p x hlam0 hlam_le h150 η a hbal hcut hsp hv pm z e hγ₀ hocc
  have hheatE_flip_0 : ∀ (z : Pos (d - 1)) (e : D8.Dart x) {γ₀ : Pos (d - 1)},
      γ₀ ∈ pins₀ → D8.occEdgeD D γ₀ = e →
      ‖heatE none pins₀ z (Function.update pm e true) -
        heatE none pins₀ z (Function.update pm e false)‖ ≤
      2 * CflipC hd ε h * dpow (d - 1) ((1 - lam / 2) * (unionLen [z, γ₀] : ℝ)) :=
    fun z e {_} hγ₀ hocc =>
      heatE_mat_flip_0 hd Q ε h p x hlam0 hlam_le h150 η a hbal hR hcut hη pm z e hγ₀ hocc
  have hheatE_mix : ∀ (z : Pos (d - 1)) (e : D8.Dart x) {γ₀ : Pos (d - 1)},
      γ₀ ∈ pins₁ → γ₀ ∈ pins₀ → D8.occEdgeD D γ₀ = e →
      ‖(heatE (some (sp, v)) pins₁ z (Function.update pm e true) - heatE none pins₀ z (Function.update pm e true)) -
        (heatE (some (sp, v)) pins₁ z (Function.update pm e false) - heatE none pins₀ z (Function.update pm e false))‖ ≤
      2 * CmixDO hd ε h * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, γ₀, y] : ℝ)) :=
    fun z e {_} hγ₁ hγ₀ hocc =>
      heatE_mat_mix hd Q ε h p x hlam0 hlam_le h150 η a hbal hR hcut hη hsp hv pm z e hγ₁ hγ₀ hocc
  -- Now prove both parts of the theorem:
  constructor
  · intro hno
    unfold unitChange; dsimp only; rw [hat_eq, hat_eq]
    have hlay1 : D8.layout x K₀ D (some (sp, v)) = shortAt bblk T0 sp := rfl
    have hlay0 : D8.layout x K₀ D none = T0 := rfl
    rw [hlay1, hlay0, Finset.sum_eq_zero (fun z hz => if_neg (hno z (hnodes_sub hz))),
      Finset.sum_eq_zero (fun z hz => if_neg (hno z hz)), sub_self]
  · intro z hz harm
    have huniq : ∀ z' ∈ nodes T0, D8.arm x D z' = some (D4.mainLeg r) → z' = z := fun z' hz' h' =>
      arm_inj_nodes_of_cut x hcut hz' hz h' harm
    -- Collapse `unitChange` to the single node `z`:
    have huc_eq : unitChange L₀ p x η a B v =
        (if z ∈ nodes (shortAt bblk T0 sp) then
          unitOutput L₀ p x η r D pins₁ z pm (heatE (some (sp, v)) pins₁ z)
         else 0) -
        unitOutput L₀ p x η r D pins₀ z pm (heatE none pins₀ z) := by
      unfold unitChange; dsimp only; rw [hat_eq, hat_eq]
      have hsum0 : ∑ z' ∈ nodes T0,
          (if D8.arm x D z' = some (D4.mainLeg r) then
            D8.endpoint x a.path r fun g => unitOutput L₀ p x η r D pins₀ z' pm (D8.heat x K₀ D none pins₀ σ g z')
           else 0) = unitOutput L₀ p x η r D pins₀ z pm (heatE none pins₀ z) := by
        rw [Finset.sum_eq_single_of_mem z hz]
        · rw [if_pos harm, hend_eq none pins₀ z]
        · intro z' hz' hne; exact if_neg fun h' => hne (huniq z' hz' h')
      have hsums : ∑ z' ∈ nodes (shortAt bblk T0 sp),
          (if D8.arm x D z' = some (D4.mainLeg r) then
            D8.endpoint x a.path r fun g => unitOutput L₀ p x η r D pins₁ z' pm (D8.heat x K₀ D (some (sp, v)) pins₁ σ g z')
           else 0) =
          if z ∈ nodes (shortAt bblk T0 sp) then
            unitOutput L₀ p x η r D pins₁ z pm (heatE (some (sp, v)) pins₁ z)
          else 0 := by
        by_cases hzs : z ∈ nodes (shortAt bblk T0 sp)
        · rw [if_pos hzs, Finset.sum_eq_single_of_mem z hzs]
          · rw [if_pos harm, hend_eq (some (sp, v)) pins₁ z]
          · intro z' hz' hne; exact if_neg fun h' => hne (huniq z' (hnodes_sub hz') h')
        · rw [if_neg hzs]
          exact Finset.sum_eq_zero fun z' hz' => if_neg fun h' => hzs (huniq z' (hnodes_sub hz') h' ▸ hz')
      have hlay1 : D8.layout x K₀ D (some (sp, v)) = shortAt bblk T0 sp := rfl
      have hlay0 : D8.layout x K₀ D none = T0 := rfl
      rw [hlay1, hlay0, hsums, hsum0]
    set ℓ := rowShortLabel hd Q ε h p x D r z
    set e := D4.undart x (r.matIO.getD (0, 0)).2
    set Qz := SC.Cover.incTags x.P.GS (D8.zVD D z)
    have hz_all : z ∈ allPos T0 := Finset.mem_union_left _ hz
    have hprops := P7.altAgy.occEdgeD_props (x := x) (K := K₀) hcut (some (sp, v))
    have hSumS_le_B : ∀ f' : Pos (d - 1) → ℝ, (∀ y, 0 ≤ f' y) →
        ∑ y ∈ S, f' y ≤ ∑ y ∈ B, f' y := fun f' hf' =>
      Finset.sum_le_sum_of_subset_of_nonneg hS_sub_B fun y _ _ => hf' y
    have hC_unif : 4 * outputConst d * Cz4K hd ε h ≤ CmatZ4 hd ε h := by
      unfold CmatZ4
      have h1 : 0 ≤ outputConst d * Cz4K hd ε h := mul_nonneg (outputConst_nonneg d) (Cz4K_nonneg hd ε h)
      have h2 : 0 ≤ outputConst d * (d : ℝ) := mul_nonneg (outputConst_nonneg d) hd0.le
      have h3 := Cz4K_nonneg hd ε h; have h4 := CflipC_nonneg hd ε h; have h5 := CmixDO_nonneg hd ε h
      nlinarith only [hd1, h1, h2, h3, h4, h5]
    have hC_lin1 : 4 * outputConst d * (d : ℝ) * Cz4K hd ε h ≤ CmatZ4 hd ε h := by
      unfold CmatZ4
      have h1 : 0 ≤ outputConst d * (d : ℝ) := mul_nonneg (outputConst_nonneg d) hd0.le
      have h2 := Cz4K_nonneg hd ε h; have h3 := CflipC_nonneg hd ε h; have h4 := CmixDO_nonneg hd ε h
      nlinarith only [h1, h2, h3, h4]
    have hC_fl : 4 * outputConst d * (d : ℝ) * CflipC hd ε h ≤ CmatZ4 hd ε h := by
      unfold CmatZ4
      have h1 : 0 ≤ outputConst d * (d : ℝ) := mul_nonneg (outputConst_nonneg d) hd0.le
      have h2 := Cz4K_nonneg hd ε h; have h3 := CflipC_nonneg hd ε h; have h4 := CmixDO_nonneg hd ε h
      nlinarith only [h1, h2, h3, h4]
    have hC_mix : 2 * outputConst d * CmixDO hd ε h ≤ CmatZ4 hd ε h := by
      unfold CmatZ4
      have h1 : 0 ≤ outputConst d * CmixDO hd ε h := mul_nonneg (outputConst_nonneg d) (CmixDO_nonneg hd ε h)
      have h2 : 0 ≤ outputConst d * (d : ℝ) := mul_nonneg (outputConst_nonneg d) hd0.le
      have h3 := Cz4K_nonneg hd ε h; have h4 := CflipC_nonneg hd ε h; have h5 := CmixDO_nonneg hd ε h
      nlinarith only [hd1, h1, h2, h3, h4, h5]
    -- Split by whether `rowShortLabel` has a remote `γ₀ ∈ pins₀`:
    by_cases hrem : r.ch = .mat ∧ e ∉ Qz ∧ ∃ γ ∈ pins₀, D8.occEdgeD D γ = e ∧ D8.arm x D γ = r.legs[1]?
    · -- **Remote `.mat` with fixed `γ₀ ∈ pins₀`**: `ℓ.routes = [z, γ₀]`, `ℓ.m0 = unionLen [z, γ₀]`!
      set γ₀ := hrem.2.2.choose
      have hγ₀_mem : γ₀ ∈ pins₀ := hrem.2.2.choose_spec.1
      have hγ₀_occ : D8.occEdgeD D γ₀ = e := hrem.2.2.choose_spec.2.1
      have hγ₀_arm : D8.arm x D γ₀ = r.legs[1]? := hrem.2.2.choose_spec.2.2
      have hγ₀_leaf : γ₀ ∈ leaves T0 := (Finset.mem_filter.mp hγ₀_mem).1
      have hroutes_eq : ℓ.routes = [z, γ₀] := by
        dsimp only [ℓ, rowShortLabel]; rw [dif_pos hrem]; cases r.alt <;> rfl
      have hm0_eq : ℓ.m0 = unionLen [z, γ₀] := by simp [ShortLabel.m0, hroutes_eq]
      have hall_r : ∀ q ∈ ℓ.routes, q ∈ allPos T0 := by
        rw [hroutes_eq]; intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact hz_all
        · exact Finset.mem_union_right _ hγ₀_leaf
      -- Injectivity forces: `(∃ γ ∈ pins₁, occEdgeD D γ = e ∧ arm x D γ = r.legs[1]?) ↔ γ₀ ∈ pins₁`!
      have hex₁_iff : (∃ γ ∈ pins₁, D8.occEdgeD D γ = e ∧ D8.arm x D γ = r.legs[1]?) ↔ γ₀ ∈ pins₁ := by
        constructor
        · rintro ⟨γ, hγ1, hocc, _⟩
          have heq : γ = γ₀ := hprops.1 (Finset.mem_union_left _ hγ1) (Finset.mem_union_right _ hγ₀_mem) (hocc.trans hγ₀_occ.symm)
          exact heq ▸ hγ1
        · intro h1; exact ⟨γ₀, h1, hγ₀_occ, hγ₀_arm⟩
      have hout₀_bd : ‖unitOutput L₀ p x η r D pins₀ z pm (heatE none pins₀ z)‖ ≤
          2 * outputConst d * CflipC hd ε h * dpow (d - 1) ((1 - lam / 2) * (unionLen [z, γ₀] : ℝ)) := by
        have h1 := ((unitOutput_norm_le_parts hd Q ε h p x η r D pins₀ z pm (heatE none pins₀ z)).2 hrem.1 hrem.2.1).1
          ⟨γ₀, hγ₀_mem, hγ₀_occ, hγ₀_arm⟩
        have h2 := hheatE_flip_0 z e hγ₀_mem hγ₀_occ
        calc _ ≤ outputConst d * (2 * CflipC hd ε h * dpow (d - 1) ((1 - lam / 2) * (unionLen [z, γ₀] : ℝ))) :=
              h1.trans (mul_le_mul_of_nonneg_left h2 (outputConst_nonneg d))
          _ = _ := by ring
      have hout₁_bd : ‖if z ∈ nodes (shortAt bblk T0 sp) then
            unitOutput L₀ p x η r D pins₁ z pm (heatE (some (sp, v)) pins₁ z) else 0‖ ≤
          2 * outputConst d * CflipC hd ε h * dpow (d - 1) ((1 - lam / 2) * (unionLen [z, γ₀] : ℝ)) := by
        split_ifs with hzs
        · by_cases hγ₁ : γ₀ ∈ pins₁
          · have h1 := ((unitOutput_norm_le_parts hd Q ε h p x η r D pins₁ z pm (heatE (some (sp, v)) pins₁ z)).2 hrem.1 hrem.2.1).1
              (hex₁_iff.mpr hγ₁)
            have h2 := hheatE_flip_s z e hγ₁ hγ₀_occ
            calc _ ≤ outputConst d * (2 * CflipC hd ε h * dpow (d - 1) ((1 - lam / 2) * (unionLen [z, γ₀] : ℝ))) :=
                  h1.trans (mul_le_mul_of_nonneg_left h2 (outputConst_nonneg d))
              _ = _ := by ring
          · rw [((unitOutput_norm_le_parts hd Q ε h p x η r D pins₁ z pm (heatE (some (sp, v)) pins₁ z)).2 hrem.1 hrem.2.1).2
              (mt hex₁_iff.mp hγ₁), norm_zero]
            exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (outputConst_nonneg d)) (CflipC_nonneg hd ε h)) (SC.Proj.dpow_nonneg _ _)
        · rw [norm_zero]
          exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (outputConst_nonneg d)) (CflipC_nonneg hd ε h)) (SC.Proj.dpow_nonneg _ _)
      have hunif : ‖unitChange L₀ p x η a B v‖ ≤ CmatZ4 hd ε h * dpow (d - 1) ((1 - lam) * (ℓ.m0 : ℝ)) := by
        rw [huc_eq, hm0_eq]
        have hdp : dpow (d - 1) ((1 - lam / 2) * (unionLen [z, γ₀] : ℝ)) ≤
            dpow (d - 1) ((1 - lam) * (unionLen [z, γ₀] : ℝ)) :=
          dpow_mono_le hd' (by nlinarith only [hlam0, Nat.cast_nonneg (α := ℝ) (unionLen [z, γ₀])])
        have h4c : 4 * outputConst d * CflipC hd ε h ≤ CmatZ4 hd ε h := by
          have hoc : 0 ≤ outputConst d * CflipC hd ε h := mul_nonneg (outputConst_nonneg d) (CflipC_nonneg hd ε h)
          exact (show 4 * outputConst d * CflipC hd ε h ≤ 4 * outputConst d * (d : ℝ) * CflipC hd ε h by nlinarith only [hd1, hoc]).trans hC_fl
        calc _ ≤ 4 * outputConst d * CflipC hd ε h * dpow (d - 1) ((1 - lam / 2) * (unionLen [z, γ₀] : ℝ)) :=
              ((norm_sub_le _ _).trans (add_le_add hout₁_bd hout₀_bd)).trans_eq (by ring)
          _ ≤ CmatZ4 hd ε h * dpow (d - 1) ((1 - lam) * (unionLen [z, γ₀] : ℝ)) :=
              mul_le_mul h4c hdp (SC.Proj.dpow_nonneg _ _) (CmatZ4_nonneg hd ε h)
      refine ⟨hall_r, ?_, hunif⟩
      have hun_comm : ∀ y : Pos (d - 1), unionLen (y :: ℓ.routes) = unionLen [z, γ₀, y] := fun y => by
        rw [hroutes_eq]; simp only [unionLen, List.foldr_cons, List.foldr_nil, Finset.union_empty]
        congr 1; rw [Finset.union_left_comm, Finset.union_comm (routeE y)]
      simp_rw [hun_comm]
      rw [huc_eq]
      by_cases hzs : z ∈ nodes (shortAt bblk T0 sp)
      · rw [if_pos hzs]
        by_cases hT : ∀ v' : x.V,
            (∃ γ ∈ pins₁, γ ≠ [] ∧ γ.dropLast = z ∧ D8.zVD D γ = v') ↔
            (∃ γ ∈ pins₀, γ ≠ [] ∧ γ.dropLast = z ∧ D8.zVD D γ = v')
        · by_cases hγ₁ : γ₀ ∈ pins₁
          · -- Case 1: `T_short = T_orig` and `γ₀ ∈ pins₁ ∩ pins₀` ⇒ `nablaQ_z4DO`!
            rw [unitOutput_sub_of_same_T hd Q ε h p x η r D pins₁ pins₀ z pm _ _ hT
              (fun _ _ => by rw [hex₁_iff]; exact ⟨fun _ => ⟨γ₀, hγ₀_mem, hγ₀_occ, hγ₀_arm⟩, fun _ => hγ₁⟩)]
            have h1 := ((unitOutput_norm_le_parts hd Q ε h p x η r D pins₁ z pm
              (fun s' => heatE (some (sp, v)) pins₁ z s' - heatE none pins₀ z s')).2 hrem.1 hrem.2.1).1 (hex₁_iff.mpr hγ₁)
            have h2 := hheatE_mix z e hγ₁ hγ₀_mem hγ₀_occ
            calc _ ≤ 2 * outputConst d * CmixDO hd ε h * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, γ₀, y] : ℝ)) :=
                  (h1.trans (mul_le_mul_of_nonneg_left h2 (outputConst_nonneg d))).trans_eq (by ring)
              _ ≤ CmatZ4 hd ε h * ∑ y ∈ B, dpow (d - 1) ((1 - lam) * (unionLen [z, γ₀, y] : ℝ)) :=
                  mul_le_mul hC_mix (hSumS_le_B _ fun _ => SC.Proj.dpow_nonneg _ _)
                    (Finset.sum_nonneg fun _ _ => SC.Proj.dpow_nonneg _ _) (CmatZ4_nonneg hd ε h)
          · -- Case 3: `γ₀ ∈ pins₀ \ pins₁` ⇒ `unitOutput_short = 0` and `∃ y0 ∈ S, y0 <+: γ₀`!
            have hnot_l : γ₀ ∉ leaves (shortAt bblk T0 sp) := fun hl =>
              hγ₁ (Finset.mem_filter.mpr ⟨hl, (Finset.mem_filter.mp hγ₀_mem).2⟩)
            obtain ⟨y0, hy0_pre, hy0_f⟩ := leaves_orig_sdiff_exists_stop_prefix bblk T0 sp γ₀ hγ₀_leaf hnot_l
            have hy0_S : y0 ∈ S := of_decide_eq_true hy0_f
            have hun_eq : unionLen [z, γ₀, y0] = unionLen [z, γ₀] :=
              unionLen_triple_eq_pair_of_prefix (Or.inr hy0_pre)
            rw [((unitOutput_norm_le_parts hd Q ε h p x η r D pins₁ z pm (heatE (some (sp, v)) pins₁ z)).2 hrem.1 hrem.2.1).2 (mt hex₁_iff.mp hγ₁),
              zero_sub, norm_neg]
            have hdp : dpow (d - 1) ((1 - lam / 2) * (unionLen [z, γ₀] : ℝ)) ≤
                dpow (d - 1) ((1 - lam) * (unionLen [z, γ₀, y0] : ℝ)) := by
              rw [hun_eq]; exact dpow_mono_le hd' (by nlinarith only [hlam0, Nat.cast_nonneg (α := ℝ) (unionLen [z, γ₀])])
            have h2c : 2 * outputConst d * CflipC hd ε h ≤ CmatZ4 hd ε h := by
              have hoc : 0 ≤ outputConst d * CflipC hd ε h := mul_nonneg (outputConst_nonneg d) (CflipC_nonneg hd ε h)
              exact (show 2 * outputConst d * CflipC hd ε h ≤ 4 * outputConst d * (d : ℝ) * CflipC hd ε h by nlinarith only [hd1, hoc]).trans hC_fl
            calc _ ≤ CmatZ4 hd ε h * dpow (d - 1) ((1 - lam) * (unionLen [z, γ₀, y0] : ℝ)) :=
                  hout₀_bd.trans (mul_le_mul h2c hdp (SC.Proj.dpow_nonneg _ _) (CmatZ4_nonneg hd ε h))
              _ ≤ CmatZ4 hd ε h * ∑ y ∈ B, dpow (d - 1) ((1 - lam) * (unionLen [z, γ₀, y] : ℝ)) :=
                  mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun y => dpow (d - 1) ((1 - lam) * (unionLen [z, γ₀, y] : ℝ)))
                    (fun _ _ => SC.Proj.dpow_nonneg _ _) (hS_sub_B hy0_S)) (CmatZ4_nonneg hd ε h)
        · -- `T_short ≠ T_orig` ⇒ `∃ γ' ∈ pins₁ \ pins₀` with `γ'.dropLast = z`, so `∃ y0 ∈ S, unionLen [z, γ₀, y0] ≤ unionLen [z, γ₀] + 1`!
          have hex_new : ∃ γ' ∈ pins₁, γ' ∉ pins₀ ∧ γ' ≠ [] ∧ γ'.dropLast = z := by
            by_contra hnone; push Not at hnone
            apply hT; intro v'; constructor
            · rintro ⟨γ, h1, hne, hdl, rfl⟩
              by_contra h2; exact hnone γ h1 (fun h0 => h2 ⟨γ, h0, hne, hdl, rfl⟩) hne hdl
            · rintro ⟨γ, h0, hne, hdl, rfl⟩
              exact ⟨γ, (hprops.2 z hzs).2.2 γ h0 hne hdl, hne, hdl, rfl⟩
          obtain ⟨γ', hγ'1, hγ'0, hγ'ne, hγ'dl⟩ := hex_new
          have hγ'notl : γ' ∉ leaves T0 := fun hl => hγ'0 (Finset.mem_filter.mpr ⟨hl, (Finset.mem_filter.mp hγ'1).2⟩)
          obtain ⟨y0, hy0_pre, hy0_f⟩ := leaves_shortAt_sdiff_exists_stop_prefix bblk T0 sp γ' (Finset.mem_filter.mp hγ'1).1 hγ'notl
          have hy0_S : y0 ∈ S := of_decide_eq_true hy0_f
          have hun_le : unionLen [z, γ₀, y0] ≤ unionLen [z, γ₀] + 1 :=
            (unionLen_triple_le_add_of_dropLast_prefix hγ'ne (hγ'dl ▸ List.prefix_refl z) hy0_pre).2
          have hdp : dpow (d - 1) ((1 - lam / 2) * (unionLen [z, γ₀] : ℝ)) ≤
              (d : ℝ) * dpow (d - 1) ((1 - lam) * (unionLen [z, γ₀, y0] : ℝ)) :=
            (dpow_mono_le hd' (by nlinarith only [hlam0, Nat.cast_nonneg (α := ℝ) (unionLen [z, γ₀])])).trans (hdp_shift1 hun_le)
          calc _ ≤ 4 * outputConst d * CflipC hd ε h * dpow (d - 1) ((1 - lam / 2) * (unionLen [z, γ₀] : ℝ)) :=
                ((norm_sub_le _ _).trans (add_le_add (by simpa [hzs] using hout₁_bd) hout₀_bd)).trans_eq (by ring)
            _ ≤ 4 * outputConst d * CflipC hd ε h * ((d : ℝ) * dpow (d - 1) ((1 - lam) * (unionLen [z, γ₀, y0] : ℝ))) :=
                mul_le_mul_of_nonneg_left hdp (mul_nonneg (mul_nonneg (by norm_num) (outputConst_nonneg d)) (CflipC_nonneg hd ε h))
            _ = (4 * outputConst d * (d : ℝ) * CflipC hd ε h) * dpow (d - 1) ((1 - lam) * (unionLen [z, γ₀, y0] : ℝ)) := by ring
            _ ≤ CmatZ4 hd ε h * dpow (d - 1) ((1 - lam) * (unionLen [z, γ₀, y0] : ℝ)) :=
                mul_le_mul_of_nonneg_right hC_fl (SC.Proj.dpow_nonneg _ _)
            _ ≤ CmatZ4 hd ε h * ∑ y ∈ B, dpow (d - 1) ((1 - lam) * (unionLen [z, γ₀, y] : ℝ)) :=
                mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun y => dpow (d - 1) ((1 - lam) * (unionLen [z, γ₀, y] : ℝ)))
                  (fun _ _ => SC.Proj.dpow_nonneg _ _) (hS_sub_B hy0_S)) (CmatZ4_nonneg hd ε h)
      · -- `z ∉ nodes (shortAt)` ⇒ `∃ y0 ∈ S, y0 <+: z`, so `unionLen [z, γ₀, y0] = unionLen [z, γ₀]`!
        rw [if_neg hzs, zero_sub, norm_neg]
        obtain ⟨y0, hy0_pre, hy0_f⟩ := nodes_sdiff_exists_stop_prefix bblk T0 sp z hz hzs
        have hy0_S : y0 ∈ S := of_decide_eq_true hy0_f
        have hun_eq : unionLen [z, γ₀, y0] = unionLen [z, γ₀] :=
          unionLen_triple_eq_pair_of_prefix (Or.inl hy0_pre)
        have hdp : dpow (d - 1) ((1 - lam / 2) * (unionLen [z, γ₀] : ℝ)) ≤
            dpow (d - 1) ((1 - lam) * (unionLen [z, γ₀, y0] : ℝ)) := by
          rw [hun_eq]; exact dpow_mono_le hd' (by nlinarith only [hlam0, Nat.cast_nonneg (α := ℝ) (unionLen [z, γ₀])])
        have h2c : 2 * outputConst d * CflipC hd ε h ≤ CmatZ4 hd ε h := by
          have hoc : 0 ≤ outputConst d * CflipC hd ε h := mul_nonneg (outputConst_nonneg d) (CflipC_nonneg hd ε h)
          exact (show 2 * outputConst d * CflipC hd ε h ≤ 4 * outputConst d * (d : ℝ) * CflipC hd ε h by nlinarith only [hd1, hoc]).trans hC_fl
        calc _ ≤ CmatZ4 hd ε h * dpow (d - 1) ((1 - lam) * (unionLen [z, γ₀, y0] : ℝ)) :=
              hout₀_bd.trans (mul_le_mul h2c hdp (SC.Proj.dpow_nonneg _ _) (CmatZ4_nonneg hd ε h))
          _ ≤ CmatZ4 hd ε h * ∑ y ∈ B, dpow (d - 1) ((1 - lam) * (unionLen [z, γ₀, y] : ℝ)) :=
              mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun y => dpow (d - 1) ((1 - lam) * (unionLen [z, γ₀, y] : ℝ)))
                (fun _ _ => SC.Proj.dpow_nonneg _ _) (hS_sub_B hy0_S)) (CmatZ4_nonneg hd ε h)
    · -- **All other cases** (`.phys`, `.aux`, `.mat e ∈ Qz`, or `.mat e ∉ Qz` with NO `γ₀ ∈ pins₀`):
      -- `ℓ.routes = [z]`, `ℓ.m0 = z.length`!
      have hroutes_eq : ℓ.routes = [z] := by
        dsimp only [ℓ, rowShortLabel]; rw [dif_neg hrem]; cases r.alt <;> rfl
      have hm0_eq : ℓ.m0 = z.length := by
        simp [ShortLabel.m0, hroutes_eq, unionLen, routeE_card]
      have hall_r : ∀ q ∈ ℓ.routes, q ∈ allPos T0 := by
        rw [hroutes_eq]; intro q hq; simp only [List.mem_singleton] at hq; subst hq; exact hz_all
      have hun_comm : ∀ y : Pos (d - 1), unionLen (y :: ℓ.routes) = unionLen [z, y] := fun y => by
        rw [hroutes_eq]; simp only [unionLen, List.foldr_cons, List.foldr_nil, Finset.union_empty]
        congr 1; exact Finset.union_comm _ _
      by_cases hnear : r.ch = .phys ∨ r.ch = .aux ∨ (r.ch = .mat ∧ e ∈ Qz)
      · -- Near cases (`.phys`, `.aux`, `.mat e ∈ Qz`): evaluates `heatE ... pm` only!
        have hout₀_bd : ‖unitOutput L₀ p x η r D pins₀ z pm (heatE none pins₀ z)‖ ≤
            2 * outputConst d * Cz4K hd ε h * dpow (d - 1) ((1 - lam) * (z.length : ℝ)) := by
          have h1 := (unitOutput_norm_le_parts hd Q ε h p x η r D pins₀ z pm (heatE none pins₀ z)).1 hnear
          calc _ ≤ outputConst d * (2 * Cz4K hd ε h * dpow (d - 1) ((1 - lam) * (z.length : ℝ))) :=
                h1.trans (mul_le_mul_of_nonneg_left (hheatE_norm_0 z pm) (outputConst_nonneg d))
            _ = _ := by ring
        have hout₁_bd : ‖if z ∈ nodes (shortAt bblk T0 sp) then
              unitOutput L₀ p x η r D pins₁ z pm (heatE (some (sp, v)) pins₁ z) else 0‖ ≤
            2 * outputConst d * Cz4K hd ε h * dpow (d - 1) ((1 - lam) * (z.length : ℝ)) := by
          split_ifs
          · have h1 := (unitOutput_norm_le_parts hd Q ε h p x η r D pins₁ z pm (heatE (some (sp, v)) pins₁ z)).1 hnear
            calc _ ≤ outputConst d * (2 * Cz4K hd ε h * dpow (d - 1) ((1 - lam) * (z.length : ℝ))) :=
                  h1.trans (mul_le_mul_of_nonneg_left (hheatE_norm_s z pm) (outputConst_nonneg d))
              _ = _ := by ring
          · rw [norm_zero]; exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (outputConst_nonneg d)) (Cz4K_nonneg hd ε h)) (SC.Proj.dpow_nonneg _ _)
        have hunif : ‖unitChange L₀ p x η a B v‖ ≤ CmatZ4 hd ε h * dpow (d - 1) ((1 - lam) * (ℓ.m0 : ℝ)) := by
          rw [huc_eq, hm0_eq]
          calc _ ≤ 4 * outputConst d * Cz4K hd ε h * dpow (d - 1) ((1 - lam) * (z.length : ℝ)) :=
                ((norm_sub_le _ _).trans (add_le_add hout₁_bd hout₀_bd)).trans_eq (by ring)
            _ ≤ CmatZ4 hd ε h * dpow (d - 1) ((1 - lam) * (z.length : ℝ)) :=
                mul_le_mul_of_nonneg_right hC_unif (SC.Proj.dpow_nonneg _ _)
        refine ⟨hall_r, ?_, hunif⟩
        simp_rw [hun_comm]; rw [huc_eq]
        by_cases hzs : z ∈ nodes (shortAt bblk T0 sp)
        · rw [if_pos hzs]
          by_cases hT : ∀ v' : x.V,
              (∃ γ ∈ pins₁, γ ≠ [] ∧ γ.dropLast = z ∧ D8.zVD D γ = v') ↔
              (∃ γ ∈ pins₀, γ ≠ [] ∧ γ.dropLast = z ∧ D8.zVD D γ = v')
          · -- `T_short = T_orig` ⇒ linearity + `hheatE_diff`!
            rw [unitOutput_sub_of_same_T hd Q ε h p x η r D pins₁ pins₀ z pm _ _ hT
              (fun hmat heQ => (hnear.elim (fun h1 => absurd hmat (by rw [h1]; decide))
                (fun h2 => h2.elim (fun h1 => absurd hmat (by rw [h1]; decide)) (fun h1 => (heQ h1.2).elim))))]
            have h1 := (unitOutput_norm_le_parts hd Q ε h p x η r D pins₁ z pm
              (fun s' => heatE (some (sp, v)) pins₁ z s' - heatE none pins₀ z s')).1 hnear
            have h2 := hheatE_diff z pm
            have h4c : 4 * outputConst d * Cz4K hd ε h ≤ CmatZ4 hd ε h := hC_unif
            calc _ ≤ 4 * outputConst d * Cz4K hd ε h * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, y] : ℝ)) :=
                  (h1.trans (mul_le_mul_of_nonneg_left h2 (outputConst_nonneg d))).trans_eq (by ring)
              _ ≤ CmatZ4 hd ε h * ∑ y ∈ B, dpow (d - 1) ((1 - lam) * (unionLen [z, y] : ℝ)) :=
                  mul_le_mul h4c (hSumS_le_B _ fun _ => SC.Proj.dpow_nonneg _ _)
                    (Finset.sum_nonneg fun _ _ => SC.Proj.dpow_nonneg _ _) (CmatZ4_nonneg hd ε h)
          · -- `T_short ≠ T_orig` ⇒ `∃ y0 ∈ S, unionLen [z, y0] ≤ z.length + 1`!
            have hex_new : ∃ γ' ∈ pins₁, γ' ∉ pins₀ ∧ γ' ≠ [] ∧ γ'.dropLast = z := by
              by_contra hnone; push Not at hnone
              apply hT; intro v'; constructor
              · rintro ⟨γ, h1, hne, hdl, rfl⟩
                by_contra h2; exact hnone γ h1 (fun h0 => h2 ⟨γ, h0, hne, hdl, rfl⟩) hne hdl
              · rintro ⟨γ, h0, hne, hdl, rfl⟩
                exact ⟨γ, (hprops.2 z hzs).2.2 γ h0 hne hdl, hne, hdl, rfl⟩
            obtain ⟨γ', hγ'1, hγ'0, hγ'ne, hγ'dl⟩ := hex_new
            have hγ'notl : γ' ∉ leaves T0 := fun hl => hγ'0 (Finset.mem_filter.mpr ⟨hl, (Finset.mem_filter.mp hγ'1).2⟩)
            obtain ⟨y0, hy0_pre, hy0_f⟩ := leaves_shortAt_sdiff_exists_stop_prefix bblk T0 sp γ' (Finset.mem_filter.mp hγ'1).1 hγ'notl
            have hy0_S : y0 ∈ S := of_decide_eq_true hy0_f
            have hun_le : unionLen [z, y0] ≤ z.length + 1 :=
              (unionLen_triple_le_add_of_dropLast_prefix (γ := z) hγ'ne (hγ'dl ▸ List.prefix_refl z) hy0_pre).1
            calc _ ≤ 4 * outputConst d * Cz4K hd ε h * dpow (d - 1) ((1 - lam) * (z.length : ℝ)) :=
                  ((norm_sub_le _ _).trans (add_le_add (by simpa [hzs] using hout₁_bd) hout₀_bd)).trans_eq (by ring)
              _ ≤ 4 * outputConst d * Cz4K hd ε h * ((d : ℝ) * dpow (d - 1) ((1 - lam) * (unionLen [z, y0] : ℝ))) :=
                  mul_le_mul_of_nonneg_left (hdp_shift1 hun_le) (mul_nonneg (mul_nonneg (by norm_num) (outputConst_nonneg d)) (Cz4K_nonneg hd ε h))
              _ = (4 * outputConst d * (d : ℝ) * Cz4K hd ε h) * dpow (d - 1) ((1 - lam) * (unionLen [z, y0] : ℝ)) := by ring
              _ ≤ CmatZ4 hd ε h * dpow (d - 1) ((1 - lam) * (unionLen [z, y0] : ℝ)) :=
                  mul_le_mul_of_nonneg_right hC_lin1 (SC.Proj.dpow_nonneg _ _)
              _ ≤ CmatZ4 hd ε h * ∑ y ∈ B, dpow (d - 1) ((1 - lam) * (unionLen [z, y] : ℝ)) :=
                  mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun y => dpow (d - 1) ((1 - lam) * (unionLen [z, y] : ℝ)))
                    (fun _ _ => SC.Proj.dpow_nonneg _ _) (hS_sub_B hy0_S)) (CmatZ4_nonneg hd ε h)
        · -- `z ∉ nodes (shortAt)` ⇒ `∃ y0 ∈ S, y0 <+: z`, so `unionLen [z, y0] = z.length`!
          rw [if_neg hzs, zero_sub, norm_neg]
          obtain ⟨y0, hy0_pre, hy0_f⟩ := nodes_sdiff_exists_stop_prefix bblk T0 sp z hz hzs
          have hy0_S : y0 ∈ S := of_decide_eq_true hy0_f
          have hun_eq : unionLen [z, y0] = z.length := by
            have hsub : routeE y0 ⊆ routeE z := fun p hp => by
              obtain ⟨h1', hpre⟩ := (mem_routeE_iff y0 p).mp hp
              exact (mem_routeE_iff z p).mpr ⟨h1', hpre.trans hy0_pre⟩
            simp only [unionLen, List.foldr_cons, List.foldr_nil, Finset.union_empty,
              Finset.union_eq_left.mpr hsub, routeE_card]
          have h2c : 2 * outputConst d * Cz4K hd ε h ≤ CmatZ4 hd ε h := by
            have hoc : 0 ≤ outputConst d * Cz4K hd ε h := mul_nonneg (outputConst_nonneg d) (Cz4K_nonneg hd ε h)
            linarith only [hC_unif, hoc]
          calc _ ≤ CmatZ4 hd ε h * dpow (d - 1) ((1 - lam) * (unionLen [z, y0] : ℝ)) := by
                rw [hun_eq]; exact hout₀_bd.trans (mul_le_mul_of_nonneg_right h2c (SC.Proj.dpow_nonneg _ _))
            _ ≤ CmatZ4 hd ε h * ∑ y ∈ B, dpow (d - 1) ((1 - lam) * (unionLen [z, y] : ℝ)) :=
                mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun y => dpow (d - 1) ((1 - lam) * (unionLen [z, y] : ℝ)))
                  (fun _ _ => SC.Proj.dpow_nonneg _ _) (hS_sub_B hy0_S)) (CmatZ4_nonneg hd ε h)
      · -- Case 2 / Case 4: `r.ch = .mat`, `e ∉ Qz`, and NO `γ₀ ∈ pins₀` has `occEdgeD D γ₀ = e ∧ arm x D γ₀ = r.legs[1]?`!
        have hmat : r.ch = .mat :=
          hch.elim (fun h1 => (hnear (Or.inl h1)).elim)
            (fun h2 => h2.elim (fun h1 => (hnear (Or.inr (Or.inl h1))).elim) id)
        have hnotQ : e ∉ Qz := fun hQ => hnear (Or.inr (Or.inr ⟨hmat, hQ⟩))
        have hnot0 : ¬ ∃ γ ∈ pins₀, D8.occEdgeD D γ = e ∧ D8.arm x D γ = r.legs[1]? := fun hex => hrem ⟨hmat, hnotQ, hex⟩
        have hout₀_zero : unitOutput L₀ p x η r D pins₀ z pm (heatE none pins₀ z) = 0 :=
          ((unitOutput_norm_le_parts hd Q ε h p x η r D pins₀ z pm (heatE none pins₀ z)).2 hmat hnotQ).2 hnot0
        have hlin_and_unif :
            ‖unitChange L₀ p x η a B v‖ ≤ CmatZ4 hd ε h * ∑ y ∈ B, dpow (d - 1) ((1 - lam) * (unionLen [z, y] : ℝ)) ∧
            ‖unitChange L₀ p x η a B v‖ ≤ CmatZ4 hd ε h * dpow (d - 1) ((1 - lam) * (z.length : ℝ)) := by
          rw [huc_eq, hout₀_zero, sub_zero]
          by_cases hzs : z ∈ nodes (shortAt bblk T0 sp)
          · rw [if_pos hzs]
            by_cases hex₁ : ∃ γ ∈ pins₁, D8.occEdgeD D γ = e ∧ D8.arm x D γ = r.legs[1]?
            · obtain ⟨γ₁, hγ₁_mem, hγ₁_occ, hγ₁_arm⟩ := hex₁
              have hγ₁_not0 : γ₁ ∉ pins₀ := fun h0 => hnot0 ⟨γ₁, h0, hγ₁_occ, hγ₁_arm⟩
              have hγ₁_notl : γ₁ ∉ leaves T0 := fun hl => hγ₁_not0 (Finset.mem_filter.mpr ⟨hl, (Finset.mem_filter.mp hγ₁_mem).2⟩)
              obtain ⟨y0, hy0_pre, hy0_f⟩ := leaves_shortAt_sdiff_exists_stop_prefix bblk T0 sp γ₁ (Finset.mem_filter.mp hγ₁_mem).1 hγ₁_notl
              have hy0_S : y0 ∈ S := of_decide_eq_true hy0_f
              have hbd1 : ‖unitOutput L₀ p x η r D pins₁ z pm (heatE (some (sp, v)) pins₁ z)‖ ≤
                  2 * outputConst d * CflipC hd ε h * dpow (d - 1) ((1 - lam / 2) * (unionLen [z, γ₁] : ℝ)) := by
                have h1 := ((unitOutput_norm_le_parts hd Q ε h p x η r D pins₁ z pm (heatE (some (sp, v)) pins₁ z)).2 hmat hnotQ).1 ⟨γ₁, hγ₁_mem, hγ₁_occ, hγ₁_arm⟩
                have h2 := hheatE_flip_s z e hγ₁_mem hγ₁_occ
                calc _ ≤ outputConst d * (2 * CflipC hd ε h * dpow (d - 1) ((1 - lam / 2) * (unionLen [z, γ₁] : ℝ))) :=
                      h1.trans (mul_le_mul_of_nonneg_left h2 (outputConst_nonneg d))
                  _ = _ := by ring
              have h2c : 2 * outputConst d * CflipC hd ε h ≤ CmatZ4 hd ε h := by
                have hoc : 0 ≤ outputConst d * CflipC hd ε h := mul_nonneg (outputConst_nonneg d) (CflipC_nonneg hd ε h)
                exact (show 2 * outputConst d * CflipC hd ε h ≤ 4 * outputConst d * (d : ℝ) * CflipC hd ε h by nlinarith only [hd1, hoc]).trans hC_fl
              have hu_y0 : unionLen [z, y0] ≤ unionLen [z, γ₁] := by
                have hsub : routeE z ∪ routeE y0 ⊆ routeE z ∪ routeE γ₁ := by
                  intro q hq
                  rcases Finset.mem_union.mp hq with hqz | hqy
                  · exact Finset.mem_union_left _ hqz
                  · obtain ⟨h1', hpre⟩ := (mem_routeE_iff y0 q).mp hqy
                    exact Finset.mem_union_right _ ((mem_routeE_iff γ₁ q).mpr ⟨h1', hpre.trans hy0_pre⟩)
                simpa [unionLen] using Finset.card_le_card hsub
              have hz_le : z.length ≤ unionLen [z, γ₁] := by
                simpa [unionLen, routeE_card] using Finset.card_le_card (Finset.subset_union_left (s₁ := routeE z) (s₂ := routeE γ₁))
              constructor
              · have hdp : dpow (d - 1) ((1 - lam / 2) * (unionLen [z, γ₁] : ℝ)) ≤
                    dpow (d - 1) ((1 - lam) * (unionLen [z, y0] : ℝ)) :=
                  dpow_mono_le hd' (by
                    have hR' : (unionLen [z, y0] : ℝ) ≤ (unionLen [z, γ₁] : ℝ) := by exact_mod_cast hu_y0
                    nlinarith only [hR', hlam0, hlam1])
                calc _ ≤ CmatZ4 hd ε h * dpow (d - 1) ((1 - lam) * (unionLen [z, y0] : ℝ)) :=
                      hbd1.trans (mul_le_mul h2c hdp (SC.Proj.dpow_nonneg _ _) (CmatZ4_nonneg hd ε h))
                  _ ≤ CmatZ4 hd ε h * ∑ y ∈ B, dpow (d - 1) ((1 - lam) * (unionLen [z, y] : ℝ)) :=
                      mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun y => dpow (d - 1) ((1 - lam) * (unionLen [z, y] : ℝ)))
                        (fun _ _ => SC.Proj.dpow_nonneg _ _) (hS_sub_B hy0_S)) (CmatZ4_nonneg hd ε h)
              · have hdp : dpow (d - 1) ((1 - lam / 2) * (unionLen [z, γ₁] : ℝ)) ≤
                    dpow (d - 1) ((1 - lam) * (z.length : ℝ)) :=
                  dpow_mono_le hd' (by
                    have hR' : (z.length : ℝ) ≤ (unionLen [z, γ₁] : ℝ) := by exact_mod_cast hz_le
                    nlinarith only [hR', hlam0, hlam1])
                exact hbd1.trans (mul_le_mul h2c hdp (SC.Proj.dpow_nonneg _ _) (CmatZ4_nonneg hd ε h))
            · rw [((unitOutput_norm_le_parts hd Q ε h p x η r D pins₁ z pm (heatE (some (sp, v)) pins₁ z)).2 hmat hnotQ).2 hex₁, norm_zero]
              exact ⟨mul_nonneg (CmatZ4_nonneg hd ε h) (Finset.sum_nonneg fun _ _ => SC.Proj.dpow_nonneg _ _),
                mul_nonneg (CmatZ4_nonneg hd ε h) (SC.Proj.dpow_nonneg _ _)⟩
          · rw [if_neg hzs, norm_zero]
            exact ⟨mul_nonneg (CmatZ4_nonneg hd ε h) (Finset.sum_nonneg fun _ _ => SC.Proj.dpow_nonneg _ _),
              mul_nonneg (CmatZ4_nonneg hd ε h) (SC.Proj.dpow_nonneg _ _)⟩
        refine ⟨hall_r, ?_, ?_⟩
        · simp_rw [hun_comm]; exact hlin_and_unif.1
        · rw [hm0_eq]; exact hlin_and_unif.2

end ConcreteMatZ4

end CritFPTAS.CA1V2J.P16.altAgyR2
end
