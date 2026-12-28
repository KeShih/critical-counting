import CritFPTAS.CA1V2_P16K_P2_Local
import CritFPTAS.AHCutoff

/-!
# Dart removal as a polynomial in the common activity parameter

At degrees below twice the minimum marked degree, the coefficient of a
nonempty support is exactly the negative signed sum of the single components
on that support. No assumption about what else fits on a support is needed.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K.P2cx.Series
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words Predict P16
open altAgy.DartHardCore Classical Polynomial

set_option maxHeartbeats 600000
set_option maxRecDepth 1800

section Peel
variable {ι D Ω : Type} [DecidableEq ι] [DecidableEq D]

/-- Peel one more forbidden dart after taking the connected quotient. -/
lemma required_insert [Fintype ι] (G : DartGas ι D Ω) {B : Finset D} {q : D}
    (hq : q ∉ B) (T : Finset ι) :
    Connected.required G.Z (G.Zavoid (insert q B)) T =
      Connected.required G.Z (G.Zavoid B) T -
      ∑ γ ∈ G.P.filter (fun γ => q ∈ G.Q γ ∧ Disjoint (G.Q γ) B ∧ G.F γ ⊆ T),
        G.w γ * Connected.required G.Z (G.Zavoid (B ∪ G.Q γ)) (T \ G.F γ) := by
  have hfun : G.Zavoid (insert q B) = fun U => G.Zavoid B U -
      ∑ γ ∈ G.P.filter (fun γ => q ∈ G.Q γ ∧ Disjoint (G.Q γ) B),
        G.w γ * shiftAvoid G (G.F γ) (B ∪ G.Q γ) U := by
    funext U
    rw [G.peel (insert q B) q (mem_insert_self ..) U, erase_insert hq]
    congr 1
    rw [sum_filter, sum_filter]
    refine sum_congr rfl fun γ _ => ?_
    by_cases h : q ∈ G.Q γ <;> by_cases hd : Disjoint (G.Q γ) B <;>
      by_cases hs : G.F γ ⊆ U <;> simp [shiftAvoid, h, hd, hs]
  rw [hfun, required_sub G.Z _ _ G.hZ, required_sum G.Z G.hZ _
    (fun γ U => G.w γ * shiftAvoid G (G.F γ) (B ∪ G.Q γ) U)]
  congr 1
  rw [sum_filter, sum_filter]
  refine sum_congr rfl fun γ _ => ?_
  rw [required_smul G.Z _ G.hZ, show
      Connected.required G.Z (shiftAvoid G (G.F γ) (B ∪ G.Q γ)) T =
        _ from required_shift G.Z (G.Zavoid (B ∪ G.Q γ)) G.hZ (G.F γ) T]
  by_cases h : q ∈ G.Q γ <;> by_cases hd : Disjoint (G.Q γ) B <;>
    by_cases hs : G.F γ ⊆ T <;> simp [h, hd, hs]

/-- The atom picked up by a set of forbidden darts at a specified degree.
A component hit at several darts contributes just once. -/
def atom (P : Finset Ω) (F : Ω → Finset ι) (Q : Ω → Finset D)
    (n : Ω → ℕ) (b : Ω → ℂ) (B : Finset D) (T : Finset ι) (k : ℕ) : ℂ :=
  ∑ γ ∈ P.filter (fun γ => ¬Disjoint (Q γ) B ∧ F γ = T ∧ n γ = k), b γ

variable (P : Finset Ω) (F : Ω → Finset ι) (Q : Ω → Finset D) (n : Ω → ℕ) (b : Ω → ℂ)

lemma atom_insert (B : Finset D) (q : D) (T : Finset ι) (k : ℕ) :
    atom P F Q n b (insert q B) T k = atom P F Q n b B T k +
      ∑ γ ∈ P.filter (fun γ => q ∈ Q γ ∧ Disjoint (Q γ) B ∧ F γ ⊆ T),
        if F γ = T ∧ n γ = k then b γ else 0 := by
  unfold atom
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun γ _ => ?_
  by_cases he : F γ = T
  · by_cases hq : q ∈ Q γ <;> by_cases hd : Disjoint (Q γ) B <;>
      simp [disjoint_insert_right, hq, hd, he]
  · simp [he]

/-- A graded gas has an exact polynomial for the connected quotient. Its
first coefficients involve only the bare activities. -/
theorem polynomial [Fintype ι] (G : ℂ → DartGas ι D Ω)
    (hP : ∀ s, (G s).P = P) (hF : ∀ s, (G s).F = F) (hQ : ∀ s, (G s).Q = Q)
    (hw : ∀ s γ, (G s).w γ = b γ * s ^ n γ)
    (m : ℕ) (hn : ∀ γ ∈ P, (Q γ).Nonempty → m ≤ n γ)
    (T : Finset ι) (B : Finset D) :
    ∃ p : ℂ[X], (∀ s, p.eval s = Connected.required (G s).Z ((G s).Zavoid B) T) ∧
      ∀ k < 2*m, p.coeff k =
        (if T = ∅ ∧ k = 0 then 1 else 0) - atom P F Q n b B T k := by
  induction T using Finset.strongInductionOn generalizing B with
  | _ T ih =>
    induction B using Finset.induction_on with
    | empty =>
      refine ⟨if T = ∅ then 1 else 0, ?_, ?_⟩
      · intro s
        rw [show (G s).Zavoid ∅ = (G s).Z from funext (G s).hZavoid_empty,
          altOpusPI.Decomp.required_self _ (G s).hZ]
        split <;> simp
      · intro k _
        by_cases ht : T = ∅ <;> simp [atom, ht, Polynomial.coeff_one]
    | @insert q B hq ihB =>
      obtain ⟨p, hp, hpc⟩ := ihB
      let S := P.filter (fun γ => q ∈ Q γ ∧ Disjoint (Q γ) B ∧ F γ ⊆ T)
      have hsub (γ : Ω) (hγ : γ ∈ S) : T \ F γ ⊂ T := by
        have hne := (G 0).hF
        rw [hP, hF] at hne
        exact sdiff_ssubset (mem_filter.mp hγ).2.2.2 (hne γ (mem_filter.mp hγ).1)
      have hdeg (γ : Ω) (hγ : γ ∈ S) : m ≤ n γ :=
        hn γ (mem_filter.mp hγ).1 ⟨q, (mem_filter.mp hγ).2.1⟩
      have hrec (γ : Ω) : ∃ f : ℂ[X], γ ∈ S →
          (∀ s, f.eval s =
            Connected.required (G s).Z ((G s).Zavoid (B ∪ Q γ)) (T \ F γ)) ∧
          ∀ k < m, f.coeff k = if F γ = T ∧ k = 0 then 1 else 0 := by
        by_cases hγ : γ ∈ S
        · obtain ⟨f, hf, hfc⟩ := ih _ (hsub γ hγ) (B ∪ Q γ)
          refine ⟨f, fun _ => ⟨hf, ?_⟩⟩
          intro k hk
          have haz : atom P F Q n b (B ∪ Q γ) (T \ F γ) k = 0 := by
            refine sum_eq_zero fun η hη => ?_
            obtain ⟨hη, hd, -, he⟩ := mem_filter.mp hη
            have hne : (Q η).Nonempty := by
              by_contra h
              exact hd (by simp [not_nonempty_iff_eq_empty.mp h])
            exact (hk.not_ge (he ▸ hn η hη hne)).elim
          have he : T \ F γ = ∅ ↔ F γ = T :=
            ⟨fun h => Subset.antisymm (mem_filter.mp hγ).2.2.2 (sdiff_eq_empty_iff_subset.mp h),
              fun h => by rw [h, Finset.sdiff_self]⟩
          rw [hfc k (by omega), haz, sub_zero]
          simp only [he]
        · exact ⟨0, fun h => (hγ h).elim⟩
      choose f hf using hrec
      refine ⟨p - ∑ γ ∈ S, C (b γ) * (X ^ n γ * f γ), ?_, ?_⟩
      · intro s
        rw [eval_sub, hp, required_insert _ hq, hP, hF, hQ, eval_finsetSum]
        congr 1
        refine sum_congr rfl fun γ hγ => ?_
        rw [eval_mul, eval_mul, eval_C, eval_pow, eval_X, (hf γ hγ).1, hw, mul_assoc]
      · intro k hk
        rw [coeff_sub, hpc k hk, atom_insert, ← sub_sub, finsetSum_coeff]
        congr 1
        refine sum_congr rfl fun γ hγ => ?_
        rw [coeff_C_mul, coeff_X_pow_mul']
        have := hdeg γ hγ
        by_cases hle : n γ ≤ k
        · rw [if_pos hle, (hf γ hγ).2 _ (by omega)]
          by_cases he : n γ = k
          · simp [he]
          · simp [he, show k - n γ ≠ 0 by omega]
        · simp [hle, show n γ ≠ k by omega]

end Peel

/-! ## Simultaneous coefficient bounds on all nonempty supports -/

section Cauchy

private lemma eval_coeff_bound (p : ℂ[X]) {R B : ℝ} (hR : 0 < R)
    (hB : ∀ s : ℂ, ‖s‖ = R → ‖p.eval s‖ ≤ B) (k : ℕ) :
    ‖p.coeff k‖ ≤ B / R ^ k := by
  let N := max p.natDegree k
  refine AH.norm_poly_coeff_le N p.coeff hR ?_ k (le_max_right ..)
  intro s hs
  apply le_trans _ (hB s hs)
  refine le_of_eq (congrArg norm ?_)
  have hn : p.natDegree < N + 1 := Nat.lt_succ_of_le (le_max_left ..)
  conv_rhs => rw [p.as_sum_range' _ hn, eval_finsetSum]
  exact sum_congr rfl fun i _ => by rw [smul_eq_mul, eval_monomial, mul_comm]

/-- Use one functional supporting the weighted sum of norms at the requested
coefficient. Taking bounds term by term would lose the number of supports. -/
lemma weighted_cauchy {α : Type*} (S : Finset α) (p : α → ℂ[X]) (w : α → ℝ)
    (hw : ∀ i, 0 ≤ w i) {R B : ℝ} (hR : 0 < R)
    (hB : ∀ s : ℂ, ‖s‖ = R → ∑ i ∈ S, ‖(p i).eval s‖ * w i ≤ B) (k : ℕ) :
    ∑ i ∈ S, ‖(p i).coeff k‖ * w i ≤ B / R ^ k := by
  let a (i : α) := (p i).coeff k
  let f (i : α) : ℂ := ((‖a i‖ * w i : ℝ) : ℂ) / a i
  have hf (i : α) : ‖f i‖ ≤ w i := by
    by_cases hi : a i = 0
    · simp [f, hi, hw i]
    · unfold f
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hw i)),
        mul_comm, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hi)]
  let g := ∑ i ∈ S, C (f i) * p i
  have hg : g.coeff k = ((∑ i ∈ S, ‖a i‖ * w i : ℝ) : ℂ) := by
    unfold g
    rw [finsetSum_coeff, Complex.ofReal_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [coeff_C_mul]
    change f i * a i = _
    by_cases hi : a i = 0
    · simp [hi]
    · exact div_mul_cancel₀ _ hi
  have hnorm (s : ℂ) (hs : ‖s‖ = R) : ‖g.eval s‖ ≤ B := by
    unfold g
    rw [eval_finsetSum]
    refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans (hB s hs))
    intro i _
    rw [eval_mul, eval_C, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hf i) (norm_nonneg _)
  have he := eval_coeff_bound g hR hnorm k
  rw [hg, Complex.norm_real,
    Real.norm_of_nonneg (sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (hw i))] at he
  exact he

end Cauchy

section Necessary
variable {ι D Ω : Type} [DecidableEq ι] [DecidableEq D] [Fintype ι]
variable (P : Finset Ω) (F : Ω → Finset ι) (Q : Ω → Finset D) (n : Ω → ℕ) (b : Ω → ℂ)

/-- A one-variable bound for the leading signed sums. -/
theorem atom_bound (G : ℂ → DartGas ι D Ω)
    (hP : ∀ s, (G s).P = P) (hF : ∀ s, (G s).F = F) (hQ : ∀ s, (G s).Q = Q)
    (hw : ∀ s γ, (G s).w γ = b γ * s ^ n γ)
    (m : ℕ) (hn : ∀ γ ∈ P, (Q γ).Nonempty → m ≤ n γ)
    (B : Finset D) (δ : ℝ) {R M : ℝ} (hR : 0 < R)
    (hnil : ∀ s, (G s).Zavoid B ∅ = 1)
    (hB : ∀ s : ℂ, ‖s‖ = R → Connected.cost (G s).Z ((G s).Zavoid B) δ ≤ M)
    {k : ℕ} (hk : k < 2*m) :
    ∑ T ∈ (univ : Finset (Finset ι)).erase ∅,
      ‖atom P F Q n b B T k‖ * Real.exp (δ * T.card) ≤ (M - 1) / R ^ k := by
  choose p hp hpc using fun T => polynomial P F Q n b G hP hF hQ hw m hn T B
  let S := (univ : Finset (Finset ι)).erase ∅
  have hC : ∀ s : ℂ, ‖s‖ = R →
      ∑ T ∈ S, ‖(p T).eval s‖ * Real.exp (δ * T.card) ≤ M - 1 := by
    intro s hs
    have he := hB s hs
    unfold Connected.cost at he
    rw [← add_sum_erase _ _ (mem_univ ∅), required_nil, hnil] at he
    simp only [norm_one, card_empty, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at he
    simp_rw [hp]
    exact le_sub_iff_add_le.mpr ((add_comm _ _).trans_le he)
  refine le_trans ?_ (weighted_cauchy S p (fun T => Real.exp (δ * T.card))
    (fun _ => (Real.exp_pos _).le) hR hC k)
  exact le_of_eq (sum_congr rfl fun T hT => by
    rw [hpc T k hk, if_neg (fun he => (mem_erase.mp hT).1 he.1), zero_sub, norm_neg])

/-- Separate one further nonnegative integral grading, here the cost in z. -/
theorem slice_bound (B : Finset D) (δ : ℝ) (k : ℕ) (r : Ω → ℕ)
    {R M : ℝ} (hR : 0 < R)
    (hB : ∀ z : ℂ, ‖z‖ = R →
      ∑ T ∈ (univ : Finset (Finset ι)).erase ∅,
        ‖atom P F Q n (fun γ => b γ * z ^ r γ) B T k‖ * Real.exp (δ * T.card) ≤ M)
    (j : ℕ) :
    ∑ T ∈ (univ : Finset (Finset ι)).erase ∅,
      ‖atom P F Q n (fun γ => if r γ = j then b γ else 0) B T k‖ *
        Real.exp (δ * T.card) ≤ M / R ^ j := by
  let p (T : Finset ι) : ℂ[X] :=
    ∑ γ ∈ P.filter (fun γ => ¬Disjoint (Q γ) B ∧ F γ = T ∧ n γ = k), C (b γ) * X ^ r γ
  have hp (s : ℂ) (T : Finset ι) :
      (p T).eval s = atom P F Q n (fun γ => b γ * s ^ r γ) B T k := by
    simp only [p, atom, eval_finsetSum, eval_mul, eval_pow, eval_C, eval_X]
  have hpc (T : Finset ι) :
      (p T).coeff j = atom P F Q n (fun γ => if r γ = j then b γ else 0) B T k := by
    simp only [p, atom, finsetSum_coeff, coeff_C_mul_X_pow]
    refine sum_congr rfl fun γ _ => ?_
    by_cases h : r γ = j
    · simp [h]
    · simp [h, Ne.symm h]
  simp_rw [← hpc]
  refine weighted_cauchy _ p (fun T => Real.exp (δ * T.card))
    (fun _ => (Real.exp_pos _).le) hR ?_ j
  intro z hz
  simp_rw [hp]
  exact hB z hz

end Necessary

end CritFPTAS.CA1V2J.P16.P16K.P2cx.Series
