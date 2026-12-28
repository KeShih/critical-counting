import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P16K_P2_cx_Series
import CritFPTAS.CA1V2_P16_alt_agy_W2_Cut

/-!
# Dart exclusions at the positive radii

Give every component the negative of a real bound on its absolute weight.
The exclusion quotient then dominates the coefficients of every subfamily
at every point in the polydisc. The comparison is finite, by induction on
the remaining time sites and then on the forbidden darts. Cost transitivity
gives submultiplicativity without a uniform bound per dart.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K.P3acx
open Finset altAgy altAgy.DartHardCore altOpusPI
open Classical
set_option maxHeartbeats 600000

section Gas
variable {ι D Ω : Type} [Fintype ι] [DecidableEq ι] [DecidableEq D]
  (G : DartGas ι D Ω) (δ : ℝ)

/-- The weight in the time and dart loads of (B27). -/
def price (γ : Ω) : ℝ :=
  ‖G.w γ‖ * Real.exp (δ * ((G.F γ).card : ℝ)) * 2 ^ (G.Q γ).card

omit [Fintype ι] in
lemma price_nn (γ : Ω) : 0 ≤ price G δ γ := by unfold price; positivity

def dLoad (q : D) : ℝ := ∑ γ ∈ G.P.filter (fun γ => q ∈ G.Q γ), price G δ γ
def tLoad (i : ι) : ℝ := ∑ γ ∈ G.P.filter (fun γ => i ∈ G.F γ), price G δ γ

omit [Fintype ι] in
lemma dLoad_nn (q : D) : 0 ≤ dLoad G δ q :=
  sum_nonneg fun γ _ => price_nn G δ γ

/-- The pointwise P2 estimate for this gas. -/
def Avoid : Prop := ∀ B, Connected.cost G.Z (G.Zavoid B) δ ≤ 2 ^ B.card

/-- Peeling one dart costs its actual load times the price of the other
darts. No uniform smallness estimate on the individual loads is needed. -/
lemma cost_peel (ha : Avoid G δ) {B : Finset D} {q : D} (hq : q ∉ B) :
    Connected.cost G.Z (fun S => G.Zavoid B S - G.Zavoid (insert q B) S) δ ≤
      2 ^ B.card * dLoad G δ q := by
  have hform : altCore.CondForm
      (G.P.filter fun γ => q ∈ G.Q γ ∧ Disjoint (G.Q γ) B)
      G.F G.w (fun γ => G.Zavoid (B ∪ G.Q γ))
      (fun S => G.Zavoid B S - G.Zavoid (insert q B) S) := by
    intro S
    dsimp only
    rw [G.peel _ q (mem_insert_self q B), erase_insert hq, sub_sub_cancel]
    refine sum_congr ?_ fun _ _ => rfl
    ext γ
    simp [and_assoc]
  refine (cost_le_condCost G.hZ hform δ).trans ?_
  rw [dLoad, Finset.mul_sum]
  have hs : (G.P.filter fun γ => q ∈ G.Q γ ∧ Disjoint (G.Q γ) B) ⊆
      G.P.filter (fun γ => q ∈ G.Q γ) :=
    fun γ hγ => mem_filter.mpr ⟨(mem_filter.mp hγ).1, (mem_filter.mp hγ).2.1⟩
  refine (sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => mul_nonneg (by positivity) (Connected.cost_nonneg _ _ _))).trans ?_
  refine sum_le_sum fun γ _ => ?_
  have hb := (ha (B ∪ G.Q γ)).trans
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (card_union_le B (G.Q γ)))
  rw [pow_add] at hb
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
  unfold price
  exact le_of_eq (by ring)

/-- Telescoping the exclusions keeps one power of two in reserve. -/
lemma cost_diff (ha : Avoid G δ) (B : Finset D) :
    2 * Connected.cost G.Z (fun S => G.Z S - G.Zavoid B S) δ ≤
      2 ^ B.card * ∑ q ∈ B, dLoad G δ q := by
  induction B using Finset.induction_on with
  | empty =>
    have h0 : (fun S => G.Z S - G.Zavoid ∅ S) = 0 := by
      funext S
      simp [G.hZavoid_empty]
    rw [h0, cost_zero G.Z G.hZ]
    simp
  | insert q B hq ih =>
    have he : (fun S => G.Z S - G.Zavoid (insert q B) S) =
        (fun S => G.Z S - G.Zavoid B S) +
        (fun S => G.Zavoid B S - G.Zavoid (insert q B) S) := by
      funext S
      simp
    have hn : 0 ≤ 2 ^ B.card * ∑ p ∈ B, dLoad G δ p :=
      mul_nonneg (by positivity) (sum_nonneg fun p _ => dLoad_nn G δ p)
    rw [he, card_insert_of_notMem hq, pow_succ, sum_insert hq]
    refine (mul_le_mul_of_nonneg_left (Decomp.cost_add_le G.Z _ _ G.hZ δ)
      (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
    linarith only [ih, hn, cost_peel G δ ha hq]

lemma shift_diff (ha : Avoid G δ) (γ : Ω) :
    2 * (‖G.w γ‖ * Connected.cost G.Z (shiftDiff G (G.F γ) (G.Q γ)) δ) ≤
      price G δ γ * ∑ q ∈ G.Q γ, dLoad G δ q := by
  have hform : altCore.CondForm ({γ} : Finset Ω) G.F (fun _ => (1 : ℂ))
      (fun b S => G.Z S - G.Zavoid (G.Q b) S) (shiftDiff G (G.F γ) (G.Q γ)) := by
    intro S
    simp only [Finset.sum_filter, sum_singleton, one_mul, shiftDiff, shiftAvoid, G.hZavoid_empty]
    split <;> simp
  have hc := cost_le_condCost G.hZ hform δ
  rw [sum_singleton, norm_one, one_mul] at hc
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (norm_nonneg _))
    (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  have hp := mul_le_mul_of_nonneg_left (cost_diff G δ ha (G.Q γ))
    (show 0 ≤ ‖G.w γ‖ * Real.exp (δ * ((G.F γ).card : ℝ)) by positivity)
  unfold price
  linarith only [hp]

omit [Fintype ι] in
/-- Summing charges over incident darts gives a square with no degree factor. -/
lemma sum_dLoad [Fintype D] :
    (∑ γ ∈ G.P, price G δ γ * ∑ q ∈ G.Q γ, dLoad G δ q) = ∑ q, dLoad G δ q ^ 2 := by
  calc
    _ = ∑ γ ∈ G.P, ∑ q : D, if q ∈ G.Q γ then price G δ γ * dLoad G δ q else 0 := by
      refine sum_congr rfl fun γ _ => ?_
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, univ_inter, Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_comm]
      refine sum_congr rfl fun q _ => ?_
      rw [← Finset.sum_filter, ← Finset.sum_mul, sq]
      rfl

/-- The time-erasure identity on the component list, as in (W2). -/
def Erase : Prop :=
  ∀ i : ι, altCore.CondForm (G.P.filter (fun γ => i ∈ G.F γ)) G.F G.w
    (fun γ => G.Zavoid (G.Q γ)) (fun S => G.Z S - G.Z (S.erase i))

lemma time_load (he : Erase G) (ha : Avoid G δ) (i : ι) :
    (Connected.system ι).load δ (fun C => ‖Connected.coeff G.Z C.val‖) univ i ≤
      tLoad G δ i := by
  rw [load_eq_cost_erase_site G.Z G.hZ δ i]
  refine (cost_le_condCost G.hZ (he i) δ).trans (sum_le_sum fun γ _ => ?_)
  exact mul_le_mul_of_nonneg_left (ha (G.Q γ)) (by positivity)

end Gas


section Signed
variable {ι D Ω : Type} [Fintype ι] [DecidableEq ι] [DecidableEq D]
  (G : DartGas ι D Ω) (δ : ℝ)

/-- Choose just one site of a support. Its erasure exposes the linear
coefficient with that support, plus the cost of the other excluded darts. -/
lemma coeff_error (he : Erase G) (C : Connected.Piece ι) :
    ‖Connected.coeff G.Z C.val - ∑ γ ∈ G.P.filter (fun γ => G.F γ = C.val), G.w γ‖ ≤
      ∑ γ ∈ G.P, ‖G.w γ‖ * ‖Connected.required G.Z (shiftDiff G (G.F γ) (G.Q γ)) C.val‖ := by
  obtain ⟨i, hi⟩ := C.property
  let s := G.P.filter (fun γ => i ∈ G.F γ)
  let A := fun S => G.Z S - G.Z (S.erase i)
  let A₀ := fun S => ∑ γ ∈ s, G.w γ * shiftAvoid G (G.F γ) ∅ S
  have hf : Decomp.HardCoreForm s G.F G.w G.Z A₀ := by
    intro S
    simp only [A₀, shiftAvoid, G.hZavoid_empty, Finset.sum_filter]
    exact sum_congr rfl fun γ _ => by split <;> simp
  have hA (S) : A S = ∑ γ ∈ s, G.w γ * shiftAvoid G (G.F γ) (G.Q γ) S := by
    refine (he i S).trans ?_
    rw [Finset.sum_filter]
    exact sum_congr rfl fun γ _ => by unfold shiftAvoid; split <;> simp
  have hsub : (fun S => A₀ S - A S) =
      fun S => ∑ γ ∈ s, G.w γ * shiftDiff G (G.F γ) (G.Q γ) S := by
    funext S
    simp only [A₀, hA, ← Finset.sum_sub_distrib, shiftDiff, mul_sub]
  have hs : s.filter (fun γ => G.F γ = C.val) = G.P.filter (fun γ => G.F γ = C.val) := by
    ext γ
    simp only [s, mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.symm ▸ hi⟩, h.2⟩⟩
  have hr := required_sub G.Z A₀ A G.hZ C.val
  rw [Decomp.required_hardcore G.hZ hf, hs, hsub, show Connected.required G.Z A C.val = _ from
    required_erase_site G.Z G.hZ i C.val, if_pos hi, required_sum G.Z G.hZ s
      (fun γ S => G.w γ * shiftDiff G (G.F γ) (G.Q γ) S)] at hr
  rw [norm_sub_rev, ← hr]
  refine (norm_sum_le _ _).trans ?_
  simp_rw [required_smul G.Z _ G.hZ, norm_mul]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)

/-- Sum the cost of the shifted exclusion differences before imposing any
bound on individual exclusions. -/
lemma signed_error_cost (he : Erase G) (hδ : 0 ≤ δ) :
    ‖(∑ C : Connected.Piece ι, Connected.coeff G.Z C.val) - ∑ γ ∈ G.P, G.w γ‖ ≤
      ∑ γ ∈ G.P, ‖G.w γ‖ * Connected.cost G.Z (shiftDiff G (G.F γ) (G.Q γ)) δ := by
  have hfib : ∑ γ ∈ G.P, G.w γ =
      ∑ C : Connected.Piece ι, ∑ γ ∈ G.P.filter (fun γ => G.F γ = C.val), G.w γ := by
    have h1 := (Finset.sum_fiberwise_of_maps_to (s := G.P)
      (t := (univ : Finset (Connected.Piece ι)).image Subtype.val)
      (g := G.F) (fun γ hγ => mem_image.mpr ⟨⟨G.F γ, G.hF γ hγ⟩, mem_univ _, rfl⟩) G.w).symm
    rw [h1, Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
  rw [hfib, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun C _ => coeff_error G he C).trans ?_)
  rw [Finset.sum_comm]
  refine sum_le_sum fun γ _ => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  let f := fun T : Finset ι =>
    ‖Connected.required G.Z (shiftDiff G (G.F γ) (G.Q γ)) T‖ * Real.exp (δ * (T.card : ℝ))
  refine le_trans (b := ∑ C : Connected.Piece ι, f C.val) ?_ ?_
  · exact sum_le_sum fun C _ => le_mul_of_one_le_right (norm_nonneg _)
      (Real.one_le_exp (mul_nonneg hδ (Nat.cast_nonneg _)))
  · exact sum_le_of_injOn (dec := Subtype.val) (f := f)
      (fun _ _ _ _ h => Subtype.ext h) (fun _ _ => mem_univ _) (fun _ _ => by unfold f; positivity)

/-- Sum over supports only after taking the coefficient difference. -/
lemma signed_error [Fintype D] (he : Erase G) (ha : Avoid G δ) (hδ : 0 ≤ δ) :
    ‖(∑ C : Connected.Piece ι, Connected.coeff G.Z C.val) - ∑ γ ∈ G.P, G.w γ‖ ≤
      (∑ q, dLoad G δ q ^ 2) / 2 := by
  refine (signed_error_cost G δ he hδ).trans ?_
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm, Finset.mul_sum,
    ← sum_dLoad G δ]
  exact sum_le_sum fun γ _ => shift_diff G δ ha γ

theorem exponent_le [Fintype D] (he : Erase G) (ha : Avoid G δ) (hδ : 0 < δ) :
    Connected.exponent G.Z δ ≤
      (∑ γ ∈ G.P, G.w γ).re + (∑ q, dLoad G δ q ^ 2) / 2 +
        SCCube.b20C δ * ∑ i, tLoad G δ i ^ 2 := by
  unfold Connected.exponent
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ ?_)
  · have hr := (Complex.re_le_norm _).trans (signed_error G δ he ha hδ.le)
    rw [Complex.sub_re] at hr
    exact sub_le_iff_le_add'.mp hr
  · refine sum_le_sum fun i _ => pow_le_pow_left₀ ?_ (time_load G δ he ha i) _
    exact sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  · unfold SCCube.b20C
    have : 0 < min (1 / 8 : ℝ) (δ / 4) := lt_min (by norm_num) (by positivity)
    positivity

end Signed

/-! ## The optional component list -/

lemma erase_mk {ι D Ω : Type} [Fintype ι] [DecidableEq ι] [DecidableEq D] [DecidableEq Ω]
    (s : Finset Ω) (F : Ω → Finset ι) (hF : ∀ γ ∈ s, (F γ).Nonempty)
    (Q : Ω → Finset D) (w : Ω → ℂ) :
    Erase (mkDartGas s F hF Q w) := by
  intro i S
  change dartPartSum s F Q w ∅ S - dartPartSum s F Q w ∅ (S.erase i) = _
  rw [dartPartSum_erase_site s F Q w i S]
  refine sum_congr ?_ fun _ _ => rfl
  ext γ
  change γ ∈ s.filter (fun γ => i ∈ F γ ∧ F γ ⊆ S) ↔
    γ ∈ (s.filter (fun γ => i ∈ F γ)).filter (fun γ => F γ ⊆ S)
  simp [and_assoc]

section Comparison
variable {ι D Ω : Type} [Fintype ι] [DecidableEq ι] [DecidableEq D] [DecidableEq Ω]
  (P : Finset Ω) (F : Ω → Finset ι) (hf : ∀ γ ∈ P, (F γ).Nonempty)
  (Q : Ω → Finset D) (r : Ω → ℝ)

/-- Comparison gas evaluated at negative real weights. -/
def negGas : DartGas ι D Ω := mkDartGas P F hf Q (fun γ => -(r γ : ℂ))

local notation "N" => (negGas P F hf Q r)

theorem required_le_neg (hr : ∀ γ ∈ P, 0 ≤ r γ) (G : DartGas ι D Ω)
    (hP : G.P ⊆ P) (hF : G.F = F) (hQ : G.Q = Q) (hw : ∀ γ ∈ G.P, ‖G.w γ‖ ≤ r γ)
    (B : Finset D) (T : Finset ι) :
    ‖Connected.required G.Z (G.Zavoid B) T‖ ≤
      (Connected.required (N).Z ((N).Zavoid B) T).re := by
  induction T using Finset.strongInductionOn generalizing B with
  | _ T ih =>
    induction B using Finset.induction_on with
    | empty =>
      rw [show G.Zavoid ∅ = G.Z from funext G.hZavoid_empty,
        show (N).Zavoid ∅ = (N).Z from funext (N).hZavoid_empty,
        Decomp.required_self _ G.hZ, Decomp.required_self _ (N).hZ]
      split <;> simp
    | @insert q B hq ihB =>
      let hit := fun γ => q ∈ Q γ ∧ Disjoint (Q γ) B ∧ F γ ⊆ T
      let _ : DecidablePred hit := by unfold hit; infer_instance
      let R := fun γ => (Connected.required (N).Z ((N).Zavoid (B ∪ Q γ)) (T \ F γ)).re
      have step (γ) (hγ : γ ∈ P.filter hit) :
          ‖Connected.required G.Z (G.Zavoid (B ∪ Q γ)) (T \ F γ)‖ ≤ R γ :=
        ih _ (sdiff_ssubset (mem_filter.mp hγ).2.2.2 (hf γ (mem_filter.mp hγ).1)) _
      rw [P2cx.Series.required_insert G hq, P2cx.Series.required_insert N hq,
        hF, hQ, Complex.sub_re, Complex.re_sum]
      change _ ≤ _ - ∑ γ ∈ P.filter hit,
        (-(r γ : ℂ) * Connected.required (N).Z ((N).Zavoid (B ∪ Q γ)) (T \ F γ)).re
      simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, sum_neg_distrib, sub_neg_eq_add]
      refine (norm_sub_le _ _).trans (add_le_add ihB ((norm_sum_le _ _).trans ?_))
      have hs : G.P.filter hit ⊆ P.filter hit := filter_subset_filter _ hP
      refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg hs
        (fun γ hγ _ => mul_nonneg (hr γ (mem_filter.mp hγ).1)
          ((norm_nonneg _).trans (step γ hγ))))
      intro γ hγ
      rw [norm_mul]
      exact mul_le_mul (hw γ (mem_filter.mp hγ).1) (step γ (hs hγ))
        (norm_nonneg _) (hr γ (hP (mem_filter.mp hγ).1))

/-- Cost of deleting a set of darts in the comparison gas. -/
def charge (δ : ℝ) (B : Finset D) : ℝ :=
  Connected.cost (N).Z ((N).Zavoid B) δ

variable (δ : ℝ)
local notation "C" => (charge P F hf Q r δ)

theorem cost_le_charge (hr : ∀ γ ∈ P, 0 ≤ r γ) (G : DartGas ι D Ω)
    (hP : G.P ⊆ P) (hF : G.F = F) (hQ : G.Q = Q) (hw : ∀ γ ∈ G.P, ‖G.w γ‖ ≤ r γ)
    (B : Finset D) : Connected.cost G.Z (G.Zavoid B) δ ≤ C B :=
  sum_le_sum fun T _ => mul_le_mul_of_nonneg_right
    ((required_le_neg P F hf Q r hr G hP hF hQ hw B T).trans (Complex.re_le_norm _))
    (Real.exp_pos _).le

lemma charge_empty : C ∅ = 1 := by
  unfold charge
  rw [show (N).Zavoid ∅ = (N).Z from funext (N).hZavoid_empty, Decomp.cost_self _ (N).hZ]

lemma charge_ge_one (B : Finset D) : 1 ≤ C B := by
  let f := fun T : Finset ι =>
    ‖Connected.required (N).Z ((N).Zavoid B) T‖ * Real.exp (δ * (T.card : ℝ))
  have he : f ∅ = 1 := by
    unfold f
    rw [required_nil, show (N).Zavoid B ∅ = 1 from mkDartGas_Zavoid_empty P F hf Q (fun γ => -(r γ : ℂ)) B]
    simp
  exact he.symm.le.trans (single_le_sum (f := f) (fun _ _ => by unfold f; positivity)
    (mem_univ ∅))

lemma charge_union (hr : ∀ γ ∈ P, 0 ≤ r γ) (A B : Finset D) :
    C (A ∪ B) ≤ C A * C B := by
  let s := P.filter fun γ => Disjoint (Q γ) A
  let H := mkDartGas s F (fun γ hγ => hf γ (mem_filter.mp hγ).1) Q (fun γ => -(r γ : ℂ))
  have he (E) : (N).Zavoid (A ∪ E) = H.Zavoid E :=
    funext (cut_dartPartSum_union_eq_filter P F Q (fun γ => -(r γ : ℂ)) A E)
  have ha : (N).Zavoid A = H.Z := by
    have h0 := he ∅
    rw [union_empty, show H.Zavoid ∅ = H.Z from funext H.hZavoid_empty] at h0
    exact h0
  rw [mul_comm]
  have hH : H.P ⊆ P := filter_subset _ _
  have hs := cost_le_charge P F hf Q r δ hr H hH rfl rfl (by
    intro γ hγ
    change ‖-(r γ : ℂ)‖ ≤ _
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (hr γ (hH hγ))]) B
  unfold charge
  rw [he B, ha]
  exact (cost_trans_le _ H.Z _ (N).hZ H.hZ δ).trans
    (mul_le_mul_of_nonneg_right hs (Connected.cost_nonneg _ _ _))


omit [DecidableEq Ω] in
/-- The empty coefficient costs exactly one. Removing it isolates the
cost of the difference of the two partition functions. -/
lemma diff_cost_eq (G : DartGas ι D Ω) (B : Finset D) (hB : G.Zavoid B ∅ = 1) :
    Connected.cost G.Z (fun S => G.Z S - G.Zavoid B S) δ =
      Connected.cost G.Z (G.Zavoid B) δ - 1 := by
  rw [eq_sub_iff_add_eq, ← Decomp.cost_self G.Z G.hZ δ]
  unfold Connected.cost
  rw [← sum_add_distrib]
  refine sum_congr rfl fun T _ => ?_
  rw [required_sub _ _ _ G.hZ, Decomp.required_self G.Z G.hZ T]
  by_cases hT : T = ∅
  · subst T
    simp [required_nil, hB]
  · simp [hT]

/-- Radius price of a single component before the dart correction. -/
def base (γ : Ω) : ℝ := r γ * Real.exp (δ * ((F γ).card : ℝ))

/-- First-order correction paid only on nonempty exclusion supports. -/
def excess : ℝ := ∑ γ ∈ P, base F r δ γ * (C (Q γ) - 1)

/-- Absolute time-site load, including exclusion supports. -/
def site (i : ι) : ℝ :=
  ∑ γ ∈ P.filter (fun γ => i ∈ F γ), base F r δ γ * C (Q γ)

variable (w : Ω → ℂ)
local notation "M" => (mkDartGas P F hf Q w)

lemma shift_charge (hw : ∀ γ ∈ P, ‖w γ‖ ≤ r γ) (γ : Ω) (hγ : γ ∈ P) :
    ‖w γ‖ * Connected.cost (M).Z (shiftDiff M (F γ) (Q γ)) δ ≤
      base F r δ γ * (C (Q γ) - 1) := by
  have hform : altCore.CondForm ({γ} : Finset Ω) F (fun _ => (1 : ℂ))
      (fun b S => (M).Z S - (M).Zavoid (Q b) S) (shiftDiff M (F γ) (Q γ)) := by
    intro S
    simp only [Finset.sum_filter, sum_singleton, one_mul, shiftDiff, shiftAvoid, (M).hZavoid_empty]
    split <;> simp
  have hc := cost_le_condCost (M).hZ hform δ
  rw [sum_singleton, norm_one, one_mul] at hc
  have hr (b) (hb : b ∈ P) := (norm_nonneg _).trans (hw b hb)
  have hi := cost_le_charge P F hf Q r δ hr M subset_rfl rfl rfl hw (Q γ)
  refine (mul_le_mul (hw γ hγ) hc (Connected.cost_nonneg _ _ _) (hr γ hγ)).trans ?_
  rw [diff_cost_eq δ M _ (mkDartGas_Zavoid_empty P F hf Q w (Q γ)), ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right hi 1)
    (mul_nonneg (hr γ hγ) (Real.exp_pos _).le)

theorem exponent_le_charge (hw : ∀ γ ∈ P, ‖w γ‖ ≤ r γ) (hδ : 0 < δ) :
    Connected.exponent (M).Z δ ≤
      (∑ γ ∈ P, w γ).re + excess P F hf Q r δ +
        SCCube.b20C δ * ∑ i, site P F hf Q r δ i ^ 2 := by
  have he : Erase M := erase_mk _ _ _ _ _
  have hr (b) (hb : b ∈ P) := (norm_nonneg _).trans (hw b hb)
  unfold Connected.exponent
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ ?_)
  · have hs : ‖(∑ A : Connected.Piece ι, Connected.coeff (M).Z A.val) - ∑ γ ∈ P, w γ‖ ≤
        excess P F hf Q r δ :=
      (signed_error_cost M δ he hδ.le).trans (sum_le_sum (shift_charge P F hf Q r δ w hw))
    have ht := (Complex.re_le_norm _).trans hs
    rw [Complex.sub_re] at ht
    exact sub_le_iff_le_add'.mp ht
  · refine sum_le_sum fun i _ => pow_le_pow_left₀ ?_ ?_ _
    · exact sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
    rw [load_eq_cost_erase_site (M).Z (M).hZ δ i]
    refine (cost_le_condCost (M).hZ (he i) δ).trans (sum_le_sum fun γ hγ => ?_)
    have ha := (mem_filter.mp hγ).1
    have hb := mul_le_mul_of_nonneg_right (hw γ ha) (Real.exp_pos (δ * ((F γ).card : ℝ))).le
    exact mul_le_mul hb (cost_le_charge P F hf Q r δ hr M subset_rfl rfl rfl hw (Q γ))
      (Connected.cost_nonneg _ _ _) (mul_nonneg (hr γ ha) (Real.exp_pos _).le)
  · unfold SCCube.b20C
    have : 0 < min (1 / 8 : ℝ) (δ / 4) := lt_min (by norm_num) (by positivity)
    positivity

end Comparison
end CritFPTAS.CA1V2J.P16.P16K.P3acx
end
