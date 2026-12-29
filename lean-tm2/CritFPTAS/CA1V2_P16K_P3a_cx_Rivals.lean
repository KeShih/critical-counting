import CritFPTAS.CA1V2_P16K_P3a_cx_Forecast
import CritFPTAS.CA1V2_P16K_P3a_cx_Packing

/-!
# A finite recursion for the two optional corrections

In the peeling formula a dart that is already used by a component can
only exclude components with disjoint time supports. Retain this condition
at each peeling step. For the cut gas, each recursive call spends two
pads. Thus there is a finite stopping rule even at arbitrarily large dart
loads. No partition functions enter the price recursion.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K.P3acx.Rivals
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words Predict P16
open altAgy altAgy.DartHardCore altOpusPI Classical
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

section Iteration
variable {ι D Ω : Type} [DecidableEq ι] [DecidableEq D]
  (P : Finset Ω) (F : Ω → Finset ι) (Q : Ω → Finset D) (b : Ω → ℝ)

def rivals (p : Ω → ℝ) (A : Finset ι) (q : D) : ℝ :=
  ∑ γ ∈ P.filter (fun γ => q ∈ Q γ ∧ Disjoint A (F γ)), p γ

def factor (p : Ω → ℝ) (A : Finset ι) (B : Finset D) : ℝ :=
  ∏ q ∈ B, (1 + rivals P F Q p A q)

def step (p : Ω → ℝ) (γ : Ω) := b γ * factor P F Q p (F γ) (Q γ)

def layers : ℕ → Ω → ℝ
  | 0 => 0
  | n+1 => step P F Q b (layers n)

lemma rivals_nn {p : Ω → ℝ} (hp : 0 ≤ p) (A : Finset ι) (q : D) :
    0 ≤ rivals P F Q p A q := sum_nonneg fun γ _ => hp γ

lemma factor_nn {p : Ω → ℝ} (hp : 0 ≤ p) (A : Finset ι) (B : Finset D) :
    0 ≤ factor P F Q p A B :=
  prod_nonneg fun q _ => add_nonneg zero_le_one (rivals_nn P F Q hp A q)

lemma factor_mono {p p' : Ω → ℝ} (hp : 0 ≤ p) (hp' : p ≤ p') {A A' : Finset ι}
    (hA : A' ⊆ A) (B : Finset D) :
    factor P F Q p A B ≤ factor P F Q p' A' B := by
  refine prod_le_prod₀ (fun q _ => add_nonneg zero_le_one (rivals_nn P F Q hp A q))
    fun q _ => add_le_add_right ?_ _
  unfold rivals
  refine (sum_le_sum fun γ _ => hp' γ).trans (sum_le_sum_of_subset_of_nonneg ?_
    (fun γ _ _ => (hp.trans hp') γ))
  exact monotone_filter_right _ fun γ _ h => ⟨h.1,h.2.mono_left hA⟩

lemma layers_nn (hb : 0 ≤ b) (n : ℕ) : 0 ≤ layers P F Q b n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact fun γ => mul_nonneg (hb γ) (factor_nn P F Q ih _ _)

lemma layers_mono (hb : 0 ≤ b) : Monotone (layers P F Q b) := by
  refine monotone_nat_of_le_succ fun n => ?_
  induction n with
  | zero => exact layers_nn P F Q b hb 1
  | succ n ih =>
    exact fun γ => mul_le_mul_of_nonneg_left
      (factor_mono P F Q (layers_nn P F Q b hb n) ih Subset.rfl _) (hb γ)

/-- A supersolution is optional. Its check only involves disjoint rivals. -/
lemma layers_le (hb : 0 ≤ b) {p : Ω → ℝ} (hp : 0 ≤ p) (hs : step P F Q b p ≤ p)
    (n : ℕ) : layers P F Q b n ≤ p := by
  induction n with
  | zero => exact hp
  | succ n ih => exact fun γ => le_trans (mul_le_mul_of_nonneg_left
      (factor_mono P F Q (layers_nn P F Q b hb n) ih Subset.rfl _) (hb γ)) (hs γ)

lemma factor_split {p p' : Ω → ℝ} (hp : 0 ≤ p) (hp' : p ≤ p')
    (A : Finset ι) (B : Finset D) (γ : Ω) (hd : Disjoint (Q γ) B) :
    factor P F Q p (A ∪ F γ) (B ∪ Q γ) ≤
      factor P F Q p' A B * factor P F Q p (F γ) (Q γ) := by
  unfold factor
  rw [prod_union hd.symm]
  exact mul_le_mul (factor_mono P F Q hp hp' subset_union_left _)
    (factor_mono P F Q hp le_rfl subset_union_right _)
    (factor_nn P F Q hp _ _) (factor_nn P F Q (hp.trans hp') _ _)

end Iteration

section Cost
variable {ι D Ω : Type} [Fintype ι] [DecidableEq ι] [DecidableEq D]
  (G : DartGas ι D Ω) (δ : ℝ) (b : Ω → ℝ) (depth : Finset ι → ℕ)
local notation:max "E" A:max => (Real.exp (δ * ((Finset.card A) : ℝ)))
local notation:max "W" n:max => (layers G.P G.F G.Q b n)
local notation "Z" => (factor G.P G.F G.Q)
local notation "R" => (rivals G.P G.F G.Q)

lemma restore (A : Finset ι) (B : Finset D) (c : ℝ)
    (h : Connected.cost G.Z (shiftDiff G A B) δ ≤ E A * (c - 1)) :
    Connected.cost G.Z (shiftAvoid G A B) δ ≤ E A * c := by
  have he : shiftAvoid G A B = fun S => shiftAvoid G A ∅ S - shiftDiff G A B S := by
    funext S
    simp [shiftDiff]
  rw [he]
  exact (cost_sub_le G.Z _ _ G.hZ δ).trans
    ((add_le_add (shiftAvoid_empty_cost G A δ) h).trans_eq (by ring))

/-- For each set of reserved sites, use the number of further dart
components that can still fit. No smallness condition occurs. -/
theorem shifted (hb : 0 ≤ b) (hw : ∀ γ ∈ G.P, ‖G.w γ‖ * E (G.F γ) ≤ b γ)
    (hd : ∀ A γ, γ ∈ G.P → (G.Q γ).Nonempty → Disjoint A (G.F γ) →
      depth (A ∪ G.F γ) < depth A)
    (A : Finset ι) (B : Finset D) :
    Connected.cost G.Z (shiftDiff G A B) δ ≤ E A * (Z (W (depth A)) A B - 1) := by
  generalize he : depth A = n
  induction n using Nat.strongRecOn generalizing A B with
  | ind n ih =>
    induction B using Finset.induction_on with
    | empty =>
      have hz : shiftDiff G A ∅ = 0 := by funext S; simp [shiftDiff]
      rw [hz, cost_zero G.Z G.hZ]
      simp [factor]
    | @insert q B hq ihB =>
      let S := G.P.filter (fun γ => q ∈ G.Q γ ∧ Disjoint (G.Q γ) B ∧ Disjoint A (G.F γ))
      have hstep : shiftDiff G A (insert q B) =
          shiftDiff G A B + fun T => ∑ γ ∈ S,
            G.w γ * shiftAvoid G (A ∪ G.F γ) (B ∪ G.Q γ) T := by
        funext T
        simp only [Pi.add_apply, shiftDiff, shiftAvoid_peel G A hq, S]
        ring
      have hp := layers_nn G.P G.F G.Q b hb
      have hm := layers_mono G.P G.F G.Q b hb
      have hterm (γ) (hγ : γ ∈ S) :
          Connected.cost G.Z (fun T =>
            G.w γ * shiftAvoid G (A ∪ G.F γ) (B ∪ G.Q γ) T) δ ≤
            E A * Z (W n) A B * W n γ := by
        obtain ⟨hg,hqγ,hQ,hA⟩ := mem_filter.mp hγ
        let j := depth (A ∪ G.F γ)
        have hj : j < n := he ▸ hd A γ hg ⟨q,hqγ⟩ hA
        have hi := restore G δ _ _ _ (ih j hj (A ∪ G.F γ) (B ∪ G.Q γ) rfl)
        have hs := factor_split G.P G.F G.Q (hp j) (hm hj.le) A B γ hQ
        rw [cost_smul G.Z _ G.hZ]
        refine (mul_le_mul_of_nonneg_left (hi.trans (mul_le_mul_of_nonneg_left hs
          (Real.exp_pos _).le)) (norm_nonneg _)).trans ?_
        rw [card_union_of_disjoint hA, Nat.cast_add, mul_add, Real.exp_add]
        calc
          _ = E A * Z (W n) A B * (‖G.w γ‖ * E (G.F γ) * Z (W j) (G.F γ) (G.Q γ)) := by ring
          _ ≤ E A * Z (W n) A B * W (j+1) γ :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hw γ hg)
              (factor_nn G.P G.F G.Q (hp j) _ _))
              (mul_nonneg (Real.exp_pos _).le (factor_nn G.P G.F G.Q (hp n) _ _))
          _ ≤ _ := mul_le_mul_of_nonneg_left (hm hj γ)
            (mul_nonneg (Real.exp_pos _).le (factor_nn G.P G.F G.Q (hp n) _ _))
      have hsum : (∑ γ ∈ S, W n γ) ≤ R (W n) A q :=
        sum_le_sum_of_subset_of_nonneg
          (monotone_filter_right _ (fun γ _ h => ⟨h.1, h.2.2⟩))
          (fun γ _ _ => hp n γ)
      rw [hstep]
      refine (Decomp.cost_add_le G.Z _ _ G.hZ δ).trans ((add_le_add ihB
        ((cost_sum_le G.Z G.hZ S _ δ).trans (sum_le_sum hterm))).trans ?_)
      rw [← Finset.mul_sum]
      have hv : Z (W n) A (insert q B) = (1 + R (W n) A q) * Z (W n) A B := prod_insert hq
      rw [hv]
      exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum
        (mul_nonneg (Real.exp_pos _).le (factor_nn G.P G.F G.Q (hp n) _ _)))).trans_eq (by ring)

/-- Price after reserving precisely the support of the issuing component. -/
def localPrice (γ : Ω) : ℝ :=
  b γ * Z (W (depth (G.F γ))) (G.F γ) (G.Q γ)

def correction (P : Finset Ω) (F : Ω → Finset ι) (b p : Ω → ℝ) (δ : ℝ) : ℝ :=
  (∑ γ ∈ P, (p γ - b γ)) +
    SCCube.b20C δ * ∑ i, (∑ γ ∈ P.filter (fun γ => i ∈ F γ), p γ) ^ 2

lemma shifted_load (he : Erase G) (i : ι) :
    (Connected.system ι).load δ (fun C => ‖Connected.coeff G.Z C.val‖) univ i ≤
      ∑ γ ∈ G.P.filter (fun γ => i ∈ G.F γ),
        ‖G.w γ‖ * Connected.cost G.Z (shiftAvoid G (G.F γ) (G.Q γ)) δ := by
  let s := G.P.filter (fun γ => i ∈ G.F γ)
  have hform : (fun S => G.Z S - G.Z (S.erase i)) =
      fun S => ∑ γ ∈ s, G.w γ * shiftAvoid G (G.F γ) (G.Q γ) S := by
    funext S
    refine (he i S).trans ?_
    rw [sum_filter]
    simp only [s, shiftAvoid, mul_ite, mul_zero]
  rw [load_eq_cost_erase_site G.Z G.hZ δ i, hform]
  refine (cost_sum_le G.Z G.hZ s _ δ).trans ?_
  exact sum_le_sum fun γ _ => (cost_smul G.Z _ G.hZ _ δ).le

/-- Pay only the increment over the bare price for the signed part. -/
theorem exponent_local (he : Erase G) (hδ : 0 < δ)
    (hb : 0 ≤ b) (hw : ∀ γ ∈ G.P, ‖G.w γ‖ * E (G.F γ) ≤ b γ)
    (hd : ∀ A γ, γ ∈ G.P → (G.Q γ).Nonempty → Disjoint A (G.F γ) →
      depth (A ∪ G.F γ) < depth A) :
    Connected.exponent G.Z δ ≤ (∑ γ ∈ G.P, G.w γ).re +
      correction G.P G.F b (localPrice G b depth) δ := by
  have hs (γ) := shifted G δ b depth hb hw hd (G.F γ) (G.Q γ)
  have hge (n A B) : 1 ≤ Z (W n) A B :=
    Finset.one_le_prod₀ (fun q _ => le_add_of_nonneg_right
      (rivals_nn G.P G.F G.Q (layers_nn G.P G.F G.Q b hb n) _ _))
  unfold Connected.exponent correction
  rw [← add_assoc]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (b20_nonneg hδ))
  · have hlin := (Complex.re_le_norm _).trans (signed_error_cost G δ he hδ.le)
    rw [Complex.sub_re] at hlin
    refine sub_le_iff_le_add'.mp (hlin.trans (sum_le_sum fun γ hγ => ?_))
    refine (mul_le_mul_of_nonneg_left (hs γ) (norm_nonneg _)).trans ?_
    rw [← mul_assoc, localPrice, ← mul_sub_one]
    exact mul_le_mul_of_nonneg_right (hw γ hγ) (sub_nonneg.mpr (hge _ _ _))
  · refine sum_le_sum fun i _ => pow_le_pow_left₀ ?_ ?_ _
    · exact sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
    refine (shifted_load G δ he i).trans (sum_le_sum fun γ hγ => ?_)
    refine (mul_le_mul_of_nonneg_left (restore G δ _ _ _ (hs γ)) (norm_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hw γ (mem_filter.mp hγ).1) (zero_le_one.trans (hge _ _ _))

lemma correction_mono (P : Finset Ω) (F : Ω → Finset ι) (b : Ω → ℝ) {p q : Ω → ℝ}
    (hδ : 0 < δ) (hp : 0 ≤ p) (hpq : p ≤ q) :
    correction P F b p δ ≤ correction P F b q δ :=
  add_le_add (sum_le_sum fun γ _ => sub_le_sub (hpq γ) le_rfl)
    (mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => pow_le_pow_left₀
      (sum_nonneg fun γ _ => hp γ) (sum_le_sum fun γ _ => hpq γ) 2) (b20_nonneg hδ))

omit [Fintype ι] in
theorem local_le (hb : 0 ≤ b) {p : Ω → ℝ} (hp : 0 ≤ p) (hs : step G.P G.F G.Q b p ≤ p) :
    localPrice G b depth ≤ p :=
  fun γ => layers_le G.P G.F G.Q b hb hp hs (depth (G.F γ) + 1) γ

end Cost

section Packing

def remaining {t : ℕ} (U : Finset ℕ) (k : ℕ) (A : Finset (Fin t)) : ℕ :=
  (U \ A.image Fin.val).card / k

theorem less_remaining {t : ℕ} {U : Finset ℕ} {A B : Finset (Fin t)} {k : ℕ}
    (hk : 0 < k) (hd : Disjoint A B) (hb : k ≤ (U ∩ B.image Fin.val).card) :
    remaining U k (A ∪ B) < remaining U k A := by
  have h : (U \ (A ∪ B).image Fin.val).card + k ≤ (U \ A.image Fin.val).card := by
    refine (Nat.add_le_add_left hb _).trans ?_
    have h₁ : Disjoint (U \ (A ∪ B).image Fin.val) (U ∩ B.image Fin.val) :=
      sdiff_disjoint.mono_right (inter_subset_right.trans (Finset.image_mono Fin.val subset_union_right))
    rw [← card_union_of_disjoint h₁]
    refine card_le_card (union_subset (sdiff_subset_sdiff Subset.rfl (Finset.image_mono Fin.val subset_union_left)) ?_)
    intro i hi
    obtain ⟨hu,hb'⟩ := mem_inter.mp hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb'
    refine mem_sdiff.mpr ⟨hu, fun ha => ?_⟩
    obtain ⟨l,hl,hlj⟩ := mem_image.mp ha
    exact disjoint_left.mp hd ((Fin.ext hlj : l = j) ▸ hl) hj
  unfold remaining
  have hdiv : ((U \ (A ∪ B).image Fin.val).card + k) / k ≤ (U \ A.image Fin.val).card / k :=
    Nat.div_le_div_right h
  rw [Nat.add_div_right _ hk] at hdiv
  exact hdiv

end Packing
end CritFPTAS.CA1V2J.P16.P16K.P3acx.Rivals
end
